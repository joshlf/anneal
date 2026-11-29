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
import Init.Data.List.Basic
import Init.SimpLemmas
import Trusted.Sequence
import Trusted.Rustc.V2026_06_01.Layout
import Trusted.Rustc.V2026_06_01.MirAst.Types
import Trusted.Rustc.V2026_06_01.MirAst.Body
import Trusted.Rustc.V2026_06_01.MirSemantics.State
import Trusted.Rustc.V2026_06_01.MirSemantics.Bytes
import Anneal.ParametricCore.ByteSubLens
import Anneal.PureLift.SpatialMemV2026
import Anneal.SepAC.RangeSpanV2026
import Anneal.RepAlgebra.Core
import Anneal.RepAlgebra.RoundUp
import Anneal.RepAlgebra.Dst
import Anneal.RepAlgebra.SubobjectSpan

set_option autoImplicit false

/-!
# `V2026_06_01` Memory, `ByteSubLens`, and `SepAC` Bridge (`MemoryBridgeV2026`)

Bridges `Anneal.RepAlgebra.{Core, RoundUp, Dst, SubobjectSpan}` directly to
unmodified `Trusted.Rustc.V2026_06_01.MirSemantics`,
`Anneal.ParametricCore.ByteSubLens`, `Anneal.SepAC.RangeSpanV2026`, and
`Anneal.PureLift.SpatialMemV2026` without modifying `trusted/`:

1. **Part I — Direct `V2026_06_01` Alignment & Bounds Bridges:**
   - `symbolicOffsetAlignOk_eq_v2026Aligned`: bridges `symbolicOffsetAlignOk`
     to `v2026Aligned` whenever `a.alignBytes = Nat.pow 2 alignLog2`.
   - `v2026Aligned_mono_le` & `subobject_v2026Aligned_of_offset`: alignment
     monotonicity and preservation under subobject projection.
   - `subobjectContainsRange_zero_eq_v2026InBounds`: root-subobject bounds
     agree identically with `v2026InBounds` across all `off, sz : Nat`
     (including ZST `sz = 0`), plus `CapturedAllocation` bridges via
     `capturedAllocToByteAlloc` and `memGlobalsToByteMem`.
2. **Part II — `SparseAllocV2026` Coverage (`0` `._unsafe_rec`):**
   - `SparseAllocV2026` over `List (Option AbstractByte)`, `cellPresentAtV2026`
     (`List.foldr`), `allocCoversRangeV2026` (`@Nat.rec`),
     `v2026AllocToSparseAlloc`, and `capturedAllocToSparseAlloc`.
   - Proves `allocCoversRangeV2026_toSparse_zero`,
     `allocCoversRangeV2026_toSparse_eq_v2026InBounds`,
     `subobjectContainsRange_of_allocCoversRangeV2026`,
     `allocCoversRangeV2026_split_iff`,
     `allocCoversRangeV2026_mono_subrange`,
     `endpoint_bounds_not_storage_coverage`, and
     `zst_oob_rejected_by_coverage`.
3. **Part III — `ParametricCore.ByteSubLens`, `SepAC.RangeSpanV2026`, Partial
   Overlap, & `DstSplitAt` Disjointness:**
   - `mkFieldSubLensV2026` (`ByteSubLens Nat`) and
     `byteSubLensToSepByteRangeV2026` (`RangeSpanV2026.ByteRange`).
   - Exact disjointness and containment bridges
     (`natLensSeparatedBool_eq_rangeDisjointBool`,
     `natLensSeparatedBool_iff_rangeDisjoint`, `mkFieldSubLensV2026_contained`,
     `subobjectContainsRange_of_containedIn`,
     `allocSpansOverlapPartial_false_of_separated`,
     `allocSpansOverlapPartial_false_of_rangeDisjoint`,
     `mkFieldSubLensV2026_separated_of_rangesDisjoint`).
   - `dstSplitAt_lenses_separated_iff_padding_zero`,
     `dstSplitAt_mut_valid_iff_lenses_separated`,
     `dstSplitAt_interior_mut_shared_valid_iff_lenses_separated`, and
     `dstSplitAt_partial_overlap_of_pos_padding`: exact `.mut` and `!Immutable`
     `.shared` lens contracts plus general partial-overlap witness on nonzero
     padding (`[]` zero axioms), plus `dstSplitAt_padded_halves_alias_v2026`,
     `dstSplitAt_padded_halves_alias_elemAlign_v2026`, and
     `dstSplitAt_padded_halves_writes_noncomm_v2026` (Part IV): on real
     `V2026ByteMem`, padded halves alias at element alignment and fail to
     commute.
   - `dstSplitAt_mut_disjoint_v2026` & `dstSplitAt_bounds_and_align_v2026`:
     lifts `DstSplitAtValid` to contained, aligned, separated
     `ByteSubLens Nat` halves, disjoint `ByteRange` halves, and
     `AllocBytesAtByteMem` / `AllocBytesAtV2026` ownership splits.
4. **Part IV — Read-Only `ByteSubGetterV2026` & `V2026ByteMem` Frame Laws:**
   - `ByteSubGetterV2026` and `byteSubGetterReadV2026` delegating to
     `readV2026Bytes`, with `byteSubGetterReadV2026_zst_ok`,
     `byteSubGetterReadV2026_subslice_of_read`, and
     `byteSubGetterReadV2026_writeV2026_disjoint`.
   - `readV2026Bytes_subslice_of_read_v26` re-derives the exact upstream
     `readV2026Bytes_subslice_of_read` statement without `Classical.choice`;
     `byteSubGetterReadV2026_memGlobals_of_allocBytesAtV2026`, its converse
     `allocBytesAtV2026_of_byteSubGetterReadV2026_memGlobals`, and fail-closed
     `byteSubGetterReadV2026_memGlobals_none_of_misaligned` bridge unmodified
     `Memory` globals bidirectionally; `v2026MemAlignedAt`,
     `v2026ByteStoreOps_writePreserves_alignedAt`,
     `lensSetIf_eq_writeV2026Bytes`, `lensGetIf_eq_byteSubGetterReadV2026`,
     `lensGet_of_byteSubGetterReadV2026`, and
     `byteSubGetterReadV2026_of_lensGet` connect guarded
     `ParametricCore.ByteSubLens` ops bidirectionally to `V2026ByteMem`.
   - `allocV2026Stack_read_eq_symbolic`,
     `packed_field_forbids_aligned_ref_yet_allows_unaligned_v2026`, and
     `byteStoreOps_v2026_disjoint_frame` / `byteStoreOps_v2026_disjoint_comm`.
   - Read-after-write (`byteSubGetterReadV2026_writeV2026_self`,
     `byteSubGetterReadV2026_writeV2026_self_of_le`,
     `byteSubGetterReadV2026_writeV2026_sub`), full lens/zoom laws
     (`writeV2026Bytes_read_self`, `writeV2026Bytes_write_same`,
     `byteSubGetterReadV2026_zoom_writeV2026`), `deallocateV2026Stack`
     lifecycle and fail-closed laws
     (`byteSubGetterReadV2026_deallocateV2026Stack_self`,
     `byteSubGetterReadV2026_deallocateV2026Stack_other`,
     `writeV2026Bytes_deallocateV2026Stack_self`,
     `deallocateV2026Stack_double_free_none`,
     `deallocateV2026Stack_none_of_not_mut`,
     `deallocateV2026Stack_none_of_nonzero_offset`,
     `deallocateV2026Stack_allocV2026Stack_fresh`), `writeV2026Uninit` laws,
     and typed `loadV2026Typed` / `storeV2026Typed` bridges.

All definitions are computable (`0` `noncomputable`, `0` `._unsafe_rec`), and
every theorem uses at most `[propext]` (`0` `Classical.choice`, `0`
`Quot.sound`).
-/

namespace Anneal.RepAlgebra

open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.ParametricCore
open Anneal.PureLift.SpatialMemV2026
open Anneal.SepAC.RangeSpanV2026

/-! ## Private Constructive Helpers -/

private theorem natBeq_zero_false_of_pos_v26 {n : Nat} (hPos : 0 < n) :
    (n == 0) = false := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ _ => rfl

private theorem pos_of_beq_zero_false_v26 {n : Nat} (h : (n == 0) = false) :
    0 < n := by
  cases n with
  | zero => exact Bool.noConfusion h
  | succ _ => exact Nat.zero_lt_succ _

private theorem natBle_false_of_lt_v26 {a b : Nat} (hLt : b < a) :
    Nat.ble a b = false := by
  cases h : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge ((natBle_iff_le a b).mp h) hLt)

private theorem natBeq_false_of_ne_v26 {a b : Nat} (hNe : a ≠ b) :
    Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hNe (natEq_of_beq h))

private theorem band_true_split_v26 {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

private theorem ite_true_v26 {α : Type} {t e : α} :
    (if true = true then t else e) = t := rfl

private theorem ite_false_v26 {α : Type} {t e : α} :
    (if false = true then t else e) = e := rfl

private theorem ite_bool_true_v26 {α : Type} {b : Bool} {t e : α}
    (hb : b = true) : (if b then t else e) = t := by
  subst hb
  rfl

private theorem ite_bool_false_v26 {α : Type} {b : Bool} {t e : α}
    (hb : b = false) : (if b then t else e) = e := by
  subst hb
  rfl

private theorem seqGet?_some_of_lt_v26 :
    ∀ (xs : List (Option UInt8)) (i : Nat),
      i < xs.length → ∃ v, Trusted.Sequence.get? xs i = some v
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | hd :: _, 0, _ => ⟨hd, rfl⟩
  | _ :: tl, k + 1, h => seqGet?_some_of_lt_v26 tl k (Nat.lt_of_succ_lt_succ h)

private theorem globalAllocBytesAux_total_v26
    (bytes : List (Option UInt8)) (relocs : List (Nat × ProvenancePtr)) :
    ∀ (start len : Nat), start + len ≤ bytes.length →
      ∃ out : List AbstractByte,
        globalAllocBytesAux bytes relocs start len = some out ∧
          out.length = len
  | _, 0, _ => ⟨[], rfl, rfl⟩
  | start, len + 1, hLe => by
    have hStLt : start < bytes.length :=
      Nat.lt_of_lt_of_le
        (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le len)) start) hLe
    have hNextLe : (start + 1) + len ≤ bytes.length := by
      rw [Nat.add_assoc, Nat.add_comm 1 len]
      exact hLe
    let ⟨rest, hRest, hRestLen⟩ :=
      globalAllocBytesAux_total_v26 bytes relocs (start + 1) len hNextLe
    let ⟨optB, hGet⟩ := seqGet?_some_of_lt_v26 bytes start hStLt
    let absB : AbstractByte :=
      match optB with
      | .none => AbstractByte.uninit
      | .some b =>
        let prov :=
          match lookupRelocAllocId relocs start with
          | .some targetPtr => .some (targetPtr.allocId, targetPtr.tag)
          | .none => .none
        AbstractByte.init b prov
    refine ⟨absB :: rest, ?_, congrArg Nat.succ hRestLen⟩
    unfold globalAllocBytesAux
    rw [hGet]
    dsimp only
    rw [hRest]
    dsimp only [absB]
    cases optB <;> rfl

/-! ## Part I: Direct `V2026_06_01` Alignment and Bounds Bridges -/

/-- Exact alignment bridge (`[]` zero axioms): whenever
`a.alignBytes = Nat.pow 2 declAlignLog2`, `symbolicOffsetAlignOk` agrees
identically with `SpatialMemV2026.v2026Aligned` at `2^accessAlignLog2`. -/
theorem symbolicOffsetAlignOk_eq_v2026Aligned (a : V2026ByteAlloc)
    (declAlignLog2 off accessAlignLog2 : Nat)
    (hAlign : a.alignBytes = Nat.pow 2 declAlignLog2) :
    symbolicOffsetAlignOk declAlignLog2 off accessAlignLog2 =
      v2026Aligned a off (Nat.pow 2 accessAlignLog2) := by
  unfold symbolicOffsetAlignOk symbolicDeclAlignOk v2026Aligned
  have hNz : (Nat.pow 2 accessAlignLog2 == 0) = false :=
    natBeq_zero_false_of_pos_v26 (pow2_pos accessAlignLog2)
  rw [hAlign, ite_bool_false_v26 hNz]
  have hBleEq :
      Nat.ble accessAlignLog2 declAlignLog2 =
        Nat.ble (Nat.pow 2 accessAlignLog2) (Nat.pow 2 declAlignLog2) := by
    cases hExp : Nat.ble accessAlignLog2 declAlignLog2 with
    | true =>
      have hLe : accessAlignLog2 ≤ declAlignLog2 :=
        (natBle_iff_le accessAlignLog2 declAlignLog2).mp hExp
      have hPowLe : Nat.pow 2 accessAlignLog2 ≤ Nat.pow 2 declAlignLog2 :=
        le_of_isDvd_pos (pow2_pos declAlignLog2) (isDvd_pow2_of_le hLe)
      exact ((natBle_iff_le _ _).mpr hPowLe).symm
    | false =>
      have hLt : declAlignLog2 < accessAlignLog2 := natLt_of_ble_false hExp
      have hPowLt : Nat.pow 2 declAlignLog2 < Nat.pow 2 accessAlignLog2 :=
        pow2_lt_pow2_of_lt hLt
      exact (natBle_false_of_lt_v26 hPowLt).symm
  rw [hBleEq]
  rfl

/-- General divisibility monotonicity of `v2026Aligned` (`[]` zero axioms). -/
theorem v2026Aligned_mono_dvd (a : V2026ByteAlloc) (off : Nat)
    {al₁ al₂ : Nat} (hPos₁ : 0 < al₁) (hDvd : IsDvd al₁ al₂)
    (hAligned : v2026Aligned a off al₂ = true) :
    v2026Aligned a off al₁ = true := by
  unfold v2026Aligned at hAligned ⊢
  cases hZero₂ : (al₂ == 0) with
  | true =>
    rw [ite_bool_true_v26 hZero₂] at hAligned
    exact Bool.noConfusion hAligned
  | false =>
    rw [ite_bool_false_v26 hZero₂] at hAligned
    have hPos₂ : 0 < al₂ := pos_of_beq_zero_false_v26 hZero₂
    have hParts := band_true_split_v26 hAligned
    have hLe₂ : al₂ ≤ a.alignBytes :=
      (natBle_iff_le al₂ a.alignBytes).mp hParts.1
    have hAl₁Le : al₁ ≤ a.alignBytes :=
      Nat.le_trans (le_of_isDvd_pos hPos₂ hDvd) hLe₂
    have hDvdOff₂ : IsDvd al₂ off :=
      isDvd_of_natMod_eq_zero (natEq_of_beq hParts.2)
    have hMod₁ : off % al₁ = 0 :=
      natMod_eq_zero_of_isDvd (isDvd_trans hDvd hDvdOff₂)
    rw [ite_bool_false_v26 (natBeq_zero_false_of_pos_v26 hPos₁),
      (natBle_iff_le al₁ a.alignBytes).mpr hAl₁Le,
      natBeq_of_eq hMod₁]
    rfl

/-- Power-of-two exponent monotonicity of `v2026Aligned` (`[]` zero axioms). -/
theorem v2026Aligned_mono_le (a : V2026ByteAlloc) (off : Nat)
    {e₁ e₂ : Nat} (hLe : e₁ ≤ e₂)
    (hAligned : v2026Aligned a off (Nat.pow 2 e₂) = true) :
    v2026Aligned a off (Nat.pow 2 e₁) = true :=
  v2026Aligned_mono_dvd a off (pow2_pos e₁) (isDvd_pow2_of_le hLe) hAligned

/-- Subobject alignment preservation from exponent ordering and offset
divisibility (`[]` zero axioms). -/
theorem subobject_v2026Aligned_of_dvd (a : V2026ByteAlloc)
    (baseOff relOff parentAlignLog2 fieldAlignLog2 : Nat)
    (hBase : v2026Aligned a baseOff (Nat.pow 2 parentAlignLog2) = true)
    (hExpLe : fieldAlignLog2 ≤ parentAlignLog2)
    (hRelDvd : IsDvd (Nat.pow 2 fieldAlignLog2) relOff) :
    v2026Aligned a (baseOff + relOff) (Nat.pow 2 fieldAlignLog2) = true := by
  have hBaseField : v2026Aligned a baseOff (Nat.pow 2 fieldAlignLog2) = true :=
    v2026Aligned_mono_le a baseOff hExpLe hBase
  unfold v2026Aligned at hBaseField ⊢
  have hNz : (Nat.pow 2 fieldAlignLog2 == 0) = false :=
    natBeq_zero_false_of_pos_v26 (pow2_pos fieldAlignLog2)
  rw [ite_bool_false_v26 hNz] at hBaseField ⊢
  have hParts := band_true_split_v26 hBaseField
  have hDvdBase : IsDvd (Nat.pow 2 fieldAlignLog2) baseOff :=
    isDvd_of_natMod_eq_zero (natEq_of_beq hParts.2)
  have hModSum : (baseOff + relOff) % (Nat.pow 2 fieldAlignLog2) = 0 :=
    natMod_eq_zero_of_isDvd (isDvd_add hDvdBase hRelDvd)
  rw [hParts.1, natBeq_of_eq hModSum]
  rfl

/-- Alignment preservation under subobject projection (`[]` zero axioms): if a
parent subobject at `baseOff` is `v2026Aligned` to `2^parentAlignLog2` and a
child at relative offset `relOff` satisfies `symbolicOffsetAlignOk`, then
`baseOff + relOff` is `v2026Aligned` to `2^fieldAlignLog2`. -/
theorem subobject_v2026Aligned_of_offset (a : V2026ByteAlloc)
    (baseOff relOff parentAlignLog2 fieldAlignLog2 : Nat)
    (hBase : v2026Aligned a baseOff (Nat.pow 2 parentAlignLog2) = true)
    (hSym :
      symbolicOffsetAlignOk parentAlignLog2 relOff fieldAlignLog2 = true) :
    v2026Aligned a (baseOff + relOff) (Nat.pow 2 fieldAlignLog2) = true := by
  unfold symbolicOffsetAlignOk symbolicDeclAlignOk at hSym
  have hParts := band_true_split_v26 hSym
  exact subobject_v2026Aligned_of_dvd a baseOff relOff parentAlignLog2
    fieldAlignLog2 hBase
    ((natBle_iff_le fieldAlignLog2 parentAlignLog2).mp hParts.1)
    (isDvd_of_natMod_eq_zero (natEq_of_beq hParts.2))

/-- Struct field alignment preservation for any field in a
`ValidStructFieldSpans` layout (`[]` zero axioms). -/
theorem structField_v2026Aligned_of_valid (a : V2026ByteAlloc)
    (baseOff extent parentAlignLog2 : Nat)
    (spans : List StructFieldSpan) (i : FieldIdx) (sp : StructFieldSpan)
    (hBase : v2026Aligned a baseOff (Nat.pow 2 parentAlignLog2) = true)
    (hValid : ValidStructFieldSpans extent parentAlignLog2 spans)
    (hField : listGet? spans i = some sp) :
    v2026Aligned a (baseOff + sp.offset) (Nat.pow 2 sp.alignLog2) = true :=
  let hSp := hValid.fieldValid i sp hField
  subobject_v2026Aligned_of_dvd a baseOff sp.offset parentAlignLog2
    sp.alignLog2 hBase hSp.2.2.1 hSp.2.2.2

/-- Root-allocation `subobjectContainsRange 0 a.bytes.length` agrees
identically with `SpatialMemV2026.v2026InBounds` across all `off, sz : Nat`,
including zero-sized `sz = 0` (`[]` zero axioms). -/
theorem subobjectContainsRange_zero_eq_v2026InBounds (a : V2026ByteAlloc)
    (off sz : Nat) :
    subobjectContainsRange 0 a.bytes.length off sz =
      v2026InBounds a off sz := by
  rw [subobjectContainsRange_zero_subobjOff]
  rfl

/-- Constructive length preservation of `capturedAllocToByteAlloc` (`[propext]`
only). -/
theorem capturedAllocToByteAlloc_bytes_length (alloc : CapturedAllocation) :
    (capturedAllocToByteAlloc alloc).bytes.length = alloc.bytes.length := by
  let ⟨fullOut, hAux, hLen⟩ :=
    globalAllocBytesAux_total_v26 alloc.bytes alloc.relocations 0
      alloc.bytes.length (by rw [Nat.zero_add]; exact Nat.le_refl _)
  have hGlob :
      globalAllocSliceToAbstractBytes alloc 0 alloc.bytes.length =
        some fullOut := by
    unfold globalAllocSliceToAbstractBytes
    exact hAux
  unfold capturedAllocToByteAlloc
  rw [hGlob]
  exact hLen

/-- `CapturedAllocation` bounds bridge via `capturedAllocToByteAlloc`
(`[propext]` only), uniform across `sz > 0` and ZST `sz = 0`. -/
theorem subobjectContainsRange_zero_eq_capturedAlloc_v2026InBounds
    (alloc : CapturedAllocation) (off sz : Nat) :
    subobjectContainsRange 0 alloc.bytes.length off sz =
      v2026InBounds (capturedAllocToByteAlloc alloc) off sz := by
  rw [← capturedAllocToByteAlloc_bytes_length alloc]
  exact subobjectContainsRange_zero_eq_v2026InBounds
    (capturedAllocToByteAlloc alloc) off sz

/-- `CapturedAllocation` alignment bridge via `capturedAllocToByteAlloc`
(`[propext]` only). -/
theorem symbolicOffsetAlignOk_eq_capturedAlloc_v2026Aligned
    (alloc : CapturedAllocation) (declAlignLog2 off accessAlignLog2 : Nat)
    (hAlign : alloc.align.bytes = Nat.pow 2 declAlignLog2) :
    symbolicOffsetAlignOk declAlignLog2 off accessAlignLog2 =
      v2026Aligned (capturedAllocToByteAlloc alloc) off
        (Nat.pow 2 accessAlignLog2) :=
  symbolicOffsetAlignOk_eq_v2026Aligned (capturedAllocToByteAlloc alloc)
    declAlignLog2 off accessAlignLog2 hAlign

/-- `findV2026Alloc` on `memGlobalsToByteMem m` is exactly
`lookupGlobalAlloc m.globals` mapped through `capturedAllocToByteAlloc`
(`[propext]` only). -/
theorem findV2026Alloc_memGlobalsToByteMem (m : Memory) (aid : AllocId) :
    findV2026Alloc aid (memGlobalsToByteMem m).allocs =
      (lookupGlobalAlloc m.globals aid).map capturedAllocToByteAlloc := by
  have hMapFind :
      ∀ gs : List CapturedAllocation,
        findV2026Alloc aid (gs.map capturedAllocToByteAlloc) =
          (lookupGlobalAlloc gs aid).map capturedAllocToByteAlloc := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g rest ih =>
      unfold lookupGlobalAlloc List.map findV2026Alloc
        capturedAllocToByteAlloc
      cases Nat.beq g.allocId aid with
      | true => rfl
      | false => exact ih
  exact hMapFind m.globals

/-- Bridges `AllocBytesAtV2026` on unmodified `V2026_06_01.MirSemantics.Memory`
to `readV2026Bytes` on `memGlobalsToByteMem m` (`[propext]` only). -/
theorem readV2026Bytes_memGlobals_of_allocBytesAtV2026
    {m : Memory} {r : ByteRange} {bs : List AbstractByte}
    (hAt : AllocBytesAtV2026 m r bs)
    (hAlign : ∀ a, lookupGlobalAlloc m.globals r.allocId = some a →
      1 ≤ a.align.bytes) :
    readV2026Bytes (memGlobalsToByteMem m) ⟨r.allocId, r.start⟩ r.len 1 =
      some bs := by
  have hBm : AllocBytesAtByteMem (memGlobalsToByteMem m) r bs :=
    allocBytesAtByteMem_of_allocBytesAtV2026 hAt
  refine readV2026Bytes_of_allocBytesAtByteMem hBm ?_
  intro aB hFindB
  cases hAt with
  | intro a ha =>
    rw [findV2026Alloc_memGlobalsToByteMem m r.allocId, ha.1] at hFindB
    dsimp only [Option.map] at hFindB
    injection hFindB with hEq
    rw [← hEq]
    exact hAlign a ha.1

/-! ## Part II: `SparseAllocV2026` Coverage (`0` `._unsafe_rec`) -/

/-- Sparse byte-cell projection over unmodified `V2026_06_01` `AbstractByte`:
`none` models an unmapped address hole and `some b` a mapped byte cell. -/
structure SparseAllocV2026 where
  extent     : Nat
  alignBytes : Nat
  cells      : List (Option AbstractByte)

/-- Combinator-based `List.foldr` presence lookup (`0` `._unsafe_rec`). -/
def cellPresentAtV2026 (cells : List (Option AbstractByte))
    (idx : Nat) : Bool :=
  (cells.foldr
    (fun hd go i =>
      match i with
      | 0 =>
        match hd with
        | some _ => true
        | none => false
      | j + 1 => go j)
    (fun _ => false)) idx

/-- Structural `@Nat.rec` range-coverage check (`0` `._unsafe_rec`): enforces
`off ≤ a.extent` when `len = 0` and checks every byte in `[off, off + len)` is
mapped when `len > 0`. -/
def allocCoversRangeV2026 (a : SparseAllocV2026) (off len : Nat) : Bool :=
  (@Nat.rec (fun _ => Nat → Bool)
    (fun curOff => Nat.ble curOff a.extent)
    (fun rem ih curOff =>
      Nat.ble (curOff + (rem + 1)) a.extent &&
      cellPresentAtV2026 a.cells curOff &&
      ih (curOff + 1))
    len) off

/-- Embeds a contiguous `V2026ByteAlloc` into `SparseAllocV2026` via
`List.foldr` (`0` `._unsafe_rec`). -/
def v2026AllocToSparseAlloc (a : V2026ByteAlloc) : SparseAllocV2026 :=
  { extent := a.bytes.length
    alignBytes := a.alignBytes
    cells := a.bytes.foldr (fun b acc => some b :: acc) [] }

/-- Embeds an unmodified `CapturedAllocation` into `SparseAllocV2026` via
`capturedAllocToByteAlloc` (`0` `._unsafe_rec`). -/
def capturedAllocToSparseAlloc (alloc : CapturedAllocation) :
    SparseAllocV2026 :=
  v2026AllocToSparseAlloc (capturedAllocToByteAlloc alloc)

/-- Zero-length coverage on `v2026AllocToSparseAlloc a` reduces definitionally
to `Nat.ble off a.bytes.length` (`[]` zero axioms). -/
theorem allocCoversRangeV2026_toSparse_zero (a : V2026ByteAlloc) (off : Nat) :
    allocCoversRangeV2026 (v2026AllocToSparseAlloc a) off 0 =
      Nat.ble off a.bytes.length :=
  rfl

private theorem cellPresentAtV2026_mapSome :
    ∀ (bs : List AbstractByte) (idx : Nat),
      cellPresentAtV2026 (bs.foldr (fun b acc => some b :: acc) []) idx =
        Nat.blt idx bs.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, j + 1 => cellPresentAtV2026_mapSome rest j

private theorem allocCoversRangeV2026_toSparse_aux (a : V2026ByteAlloc) :
    ∀ (sz off : Nat),
      allocCoversRangeV2026 (v2026AllocToSparseAlloc a) off sz =
        Nat.ble (off + sz) a.bytes.length
  | 0, off => by
    rw [Nat.add_zero]
    rfl
  | rem + 1, off => by
    change
      (Nat.ble (off + (rem + 1)) a.bytes.length &&
        cellPresentAtV2026
          (a.bytes.foldr (fun b acc => some b :: acc) []) off &&
        allocCoversRangeV2026 (v2026AllocToSparseAlloc a) (off + 1) rem) =
      Nat.ble (off + (rem + 1)) a.bytes.length
    rw [cellPresentAtV2026_mapSome a.bytes off,
      allocCoversRangeV2026_toSparse_aux a rem (off + 1)]
    have hAddEq : (off + 1) + rem = off + (rem + 1) := by
      rw [Nat.succ_add, Nat.add_succ]
    rw [hAddEq]
    cases hB : Nat.ble (off + (rem + 1)) a.bytes.length with
    | false => rfl
    | true =>
      have hLe : off + (rem + 1) ≤ a.bytes.length :=
        (natBle_iff_le _ _).mp hB
      have hOffSucc : off + 1 ≤ a.bytes.length :=
        Nat.le_trans
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) off) hLe
      have hBlt : Nat.blt off a.bytes.length = true :=
        (natBlt_iff_lt off a.bytes.length).mpr hOffSucc
      rw [hBlt]
      rfl

/-- Unconditional equivalence (`∀ off sz : Nat`, including ZST `sz = 0`, `[]`
zero axioms): `allocCoversRangeV2026` on `v2026AllocToSparseAlloc a` agrees
identically with `SpatialMemV2026.v2026InBounds a off sz`. -/
theorem allocCoversRangeV2026_toSparse_eq_v2026InBounds (a : V2026ByteAlloc)
    (off sz : Nat) :
    allocCoversRangeV2026 (v2026AllocToSparseAlloc a) off sz =
      v2026InBounds a off sz :=
  allocCoversRangeV2026_toSparse_aux a sz off

/-- `CapturedAllocation` sparse coverage equals root `subobjectContainsRange`
across all `off, sz : Nat`, including ZST `sz = 0` (`[propext]` only). -/
theorem allocCoversRangeV2026_captured_eq_subobject
    (alloc : CapturedAllocation) (off sz : Nat) :
    allocCoversRangeV2026 (capturedAllocToSparseAlloc alloc) off sz =
      subobjectContainsRange 0 alloc.bytes.length off sz := by
  unfold capturedAllocToSparseAlloc
  rw [allocCoversRangeV2026_toSparse_eq_v2026InBounds,
    ← subobjectContainsRange_zero_eq_capturedAlloc_v2026InBounds]

/-- Soundness of sparse storage coverage (`[]` zero axioms): any range covered
by `allocCoversRangeV2026` lies within the root allocation extent
`subobjectContainsRange 0 a.extent` (including ZST `len = 0`). -/
theorem subobjectContainsRange_of_allocCoversRangeV2026
    (a : SparseAllocV2026) (off len : Nat)
    (hCov : allocCoversRangeV2026 a off len = true) :
    subobjectContainsRange 0 a.extent off len = true := by
  rw [subobjectContainsRange_zero_subobjOff]
  cases len with
  | zero =>
    rw [Nat.add_zero]
    exact hCov
  | succ rem =>
    change
      (Nat.ble (off + (rem + 1)) a.extent &&
        cellPresentAtV2026 a.cells off &&
        allocCoversRangeV2026 a (off + 1) rem) = true at hCov
    exact (band_true_split_v26 (band_true_split_v26 hCov).1).1

private theorem allocCoversRangeV2026_split_aux (a : SparseAllocV2026) :
    ∀ (k len off : Nat), k ≤ len →
      (allocCoversRangeV2026 a off len = true ↔
        allocCoversRangeV2026 a off k = true ∧
        allocCoversRangeV2026 a (off + k) (len - k) = true)
  | 0, len, off, _ => by
    rw [Nat.add_zero, Nat.sub_zero]
    refine ⟨fun h => ⟨?_, h⟩, fun ⟨_, h⟩ => h⟩
    have hSub := subobjectContainsRange_of_allocCoversRangeV2026 a off len h
    rw [subobjectContainsRange_zero_subobjOff] at hSub
    have hLe : off + len ≤ a.extent := (natBle_iff_le _ _).mp hSub
    exact (natBle_iff_le off a.extent).mpr
      (Nat.le_trans (Nat.le_add_right off len) hLe)
  | k + 1, 0, _, hLe => False.elim (Nat.not_succ_le_zero k hLe)
  | k + 1, len + 1, off, hLe => by
    have hLe' : k ≤ len := Nat.le_of_succ_le_succ hLe
    have hAdd : (off + 1) + k = off + (k + 1) := by
      rw [Nat.succ_add, Nat.add_succ]
    have hAddLen : (off + 1) + len = off + (len + 1) := by
      rw [Nat.succ_add, Nat.add_succ]
    have hSubEq : (len + 1) - (k + 1) = len - k := Nat.succ_sub_succ len k
    have hIh := allocCoversRangeV2026_split_aux a k len (off + 1) hLe'
    rw [hSubEq, ← hAdd]
    refine ⟨fun hCov => ?_, fun ⟨hL, hR⟩ => ?_⟩
    · change
        (Nat.ble (off + (len + 1)) a.extent &&
          cellPresentAtV2026 a.cells off &&
          allocCoversRangeV2026 a (off + 1) len) = true at hCov
      have h12 := band_true_split_v26 hCov
      have h1 := band_true_split_v26 h12.1
      have hTail := hIh.mp h12.2
      have hLenLe : off + (len + 1) ≤ a.extent := (natBle_iff_le _ _).mp h1.1
      have hKLe : off + (k + 1) ≤ a.extent :=
        Nat.le_trans (Nat.add_le_add_left hLe off) hLenLe
      have hKBle : Nat.ble (off + (k + 1)) a.extent = true :=
        (natBle_iff_le _ _).mpr hKLe
      refine ⟨?_, hTail.2⟩
      change
        (Nat.ble (off + (k + 1)) a.extent &&
          cellPresentAtV2026 a.cells off &&
          allocCoversRangeV2026 a (off + 1) k) = true
      rw [hKBle, h1.2, hTail.1]
      rfl
    · change
        (Nat.ble (off + (k + 1)) a.extent &&
          cellPresentAtV2026 a.cells off &&
          allocCoversRangeV2026 a (off + 1) k) = true at hL
      have hL12 := band_true_split_v26 hL
      have hL1 := band_true_split_v26 hL12.1
      have hTail := hIh.mpr ⟨hL12.2, hR⟩
      have hSub :=
        subobjectContainsRange_of_allocCoversRangeV2026 a (off + 1) len hTail
      rw [subobjectContainsRange_zero_subobjOff, hAddLen] at hSub
      change
        (Nat.ble (off + (len + 1)) a.extent &&
          cellPresentAtV2026 a.cells off &&
          allocCoversRangeV2026 a (off + 1) len) = true
      rw [hSub, hL1.2, hTail]
      rfl

/-- Exact range-splitting law for `SparseAllocV2026` (`[]` zero axioms): for
any split point `k ≤ len` (including `k = 0` and `k = len`), a range is
storage-covered iff both contiguous halves `[off, off + k)` and
`[off + k, off + len)` are storage-covered. -/
theorem allocCoversRangeV2026_split_iff (a : SparseAllocV2026)
    {off len k : Nat} (hLe : k ≤ len) :
    allocCoversRangeV2026 a off len = true ↔
      allocCoversRangeV2026 a off k = true ∧
      allocCoversRangeV2026 a (off + k) (len - k) = true :=
  allocCoversRangeV2026_split_aux a k len off hLe

/-- Subrange monotonicity of sparse storage coverage (`[]` zero axioms): any
subrange contained in a storage-covered range of `SparseAllocV2026` (even when
unmapped holes exist elsewhere in `a.cells`, and including ZST `subLen = 0`) is
also storage-covered. -/
theorem allocCoversRangeV2026_mono_subrange (a : SparseAllocV2026)
    {off len subOff subLen : Nat}
    (hCov : allocCoversRangeV2026 a off len = true)
    (hSub : subobjectContainsRange off len subOff subLen = true) :
    allocCoversRangeV2026 a subOff subLen = true := by
  have ⟨hLo, hHi⟩ := (subobjectContainsRange_iff off len subOff subLen).mp hSub
  have hOffAdd : off + (subOff - off) = subOff := natSub_add_cancel hLo
  have hDiffLe : subOff - off ≤ len := by
    have h1 : off + (subOff - off) ≤ off + len := by
      rw [hOffAdd]
      exact Nat.le_trans (Nat.le_add_right subOff subLen) hHi
    exact natLe_of_add_le_add_left h1
  have hTail :
      allocCoversRangeV2026 a subOff (len - (subOff - off)) = true := by
    have hSp := (allocCoversRangeV2026_split_iff a hDiffLe).mp hCov
    rw [hOffAdd] at hSp
    exact hSp.2
  have hSubLenLe : subLen ≤ len - (subOff - off) := by
    have h1 : (subOff - off) + subLen ≤ len := by
      have h2 : off + ((subOff - off) + subLen) ≤ off + len := by
        rw [← Nat.add_assoc, hOffAdd]
        exact hHi
      exact natLe_of_add_le_add_left h2
    have h2 :
        (subOff - off) + subLen ≤ (subOff - off) + (len - (subOff - off)) := by
      rw [natSub_add_cancel hDiffLe]
      exact h1
    exact natLe_of_add_le_add_left h2
  exact ((allocCoversRangeV2026_split_iff a hSubLenLe).mp hTail).1

/-- Sample sparse allocation with an unmapped hole (`none`) at offset `2`. -/
def sparseHoleAllocV2026 : SparseAllocV2026 :=
  ⟨4, 4,
   [some (.init (UInt8.ofNat 10) none), some .uninit, none,
    some (.init (UInt8.ofNat 20) none)]⟩

/-- Sample dense allocation matching `sparseHoleAllocV2026`'s extent. -/
def denseSampleAllocV2026 : SparseAllocV2026 :=
  ⟨4, 4,
   [some (.init (UInt8.ofNat 10) none), some .uninit, some .uninit,
    some (.init (UInt8.ofNat 20) none)]⟩

/-- Negative control (`[]` zero axioms): endpoint bounds `0 + 4 ≤ extent` do
not imply storage coverage when an allocation contains a sparse hole. -/
theorem endpoint_bounds_not_storage_coverage :
    0 + 4 ≤ sparseHoleAllocV2026.extent ∧
    allocCoversRangeV2026 sparseHoleAllocV2026 0 4 = false ∧
    allocCoversRangeV2026 denseSampleAllocV2026 0 4 = true :=
  ⟨Nat.le_refl 4, rfl, rfl⟩

/-- ZST boundary check (`[]` zero axioms): `len = 0` accepts `off = extent`
(one-past-the-end pointer range) and rejects `off > extent`. -/
theorem zst_oob_rejected_by_coverage :
    allocCoversRangeV2026 denseSampleAllocV2026 4 0 = true ∧
    allocCoversRangeV2026 denseSampleAllocV2026 5 0 = false :=
  ⟨rfl, rfl⟩

/-! ## Part III: `ParametricCore.ByteSubLens`, `SepAC`, Overlap, & `SplitAt` -/

/-- Projects a contiguous subobject at relative offset `off` and width `span`
inside parent `(allocId, baseOff)` into an
`Anneal.ParametricCore.ByteSubLens Nat`. -/
def mkFieldSubLensV2026 (allocId : AllocId) (baseOff off span : Nat) :
    ByteSubLens Nat :=
  { addr := allocId, offset := baseOff + off, len := span }

/-- `mkFieldSubLensV2026` agrees definitionally (`rfl`) with
`ByteSubLens.zoom` on a parent lens at `(allocId, baseOff)`. -/
theorem mkFieldSubLensV2026_eq_zoom (allocId : AllocId)
    (baseOff parentSpan off span : Nat) :
    mkFieldSubLensV2026 allocId baseOff off span =
      (ByteSubLens.mk allocId baseOff parentSpan).zoom off span :=
  rfl

/-- Converts a `ParametricCore.ByteSubLens Nat` to an
`Anneal.SepAC.RangeSpanV2026.ByteRange`. -/
def byteSubLensToSepByteRangeV2026 (L : ByteSubLens Nat) : ByteRange :=
  ⟨L.addr, L.offset, L.len⟩

/-- Exact boolean disjointness equivalence (`[]` zero axioms) between
`ParametricCore.ByteSubLens.natLensSeparatedBool` and
`SepAC.RangeSpanV2026.rangeDisjointBool`. -/
theorem natLensSeparatedBool_eq_rangeDisjointBool
    (L1 L2 : ByteSubLens Nat) :
    ByteSubLens.natLensSeparatedBool L1 L2 =
      rangeDisjointBool
        (byteSubLensToSepByteRangeV2026 L1)
        (byteSubLensToSepByteRangeV2026 L2) :=
  (Bool.or_assoc (!Nat.beq L1.addr L2.addr)
    (Nat.ble (L1.offset + L1.len) L2.offset)
    (Nat.ble (L2.offset + L2.len) L1.offset)).symm

/-- Logical disjointness bridge (`[]` zero axioms) between
`natLensSeparatedBool` and `SepAC.RangeSpanV2026.RangeDisjoint`. -/
theorem natLensSeparatedBool_iff_rangeDisjoint
    (L1 L2 : ByteSubLens Nat) :
    ByteSubLens.natLensSeparatedBool L1 L2 = true ↔
      RangeDisjoint
        (byteSubLensToSepByteRangeV2026 L1)
        (byteSubLensToSepByteRangeV2026 L2) := by
  rw [natLensSeparatedBool_eq_rangeDisjointBool]
  exact rangeDisjointBool_iff _ _

/-- `ByteSubLens.Separated` agrees definitionally (`Iff.rfl`) with
`RangeDisjoint` on `byteSubLensToSepByteRangeV2026` (`[]` zero axioms). -/
theorem separated_iff_rangeDisjoint (L1 L2 : ByteSubLens Nat) :
    ByteSubLens.Separated L1 L2 ↔
      RangeDisjoint
        (byteSubLensToSepByteRangeV2026 L1)
        (byteSubLensToSepByteRangeV2026 L2) :=
  Iff.rfl

/-- Boolean reflection equivalence (`[]` zero axioms) for
`natLensSeparatedBool` and `ByteSubLens.Separated`. -/
theorem natLensSeparatedBool_iff_separated (L1 L2 : ByteSubLens Nat) :
    ByteSubLens.natLensSeparatedBool L1 L2 = true ↔
      ByteSubLens.Separated L1 L2 :=
  natLensSeparatedBool_iff_rangeDisjoint L1 L2

/-- Any contiguous field fitting in `[0, parentSpan]` (including ZST
`span = 0`) satisfies both computable `subLensContainedBool` and logical
`ContainedIn` inside the parent `ByteSubLens Nat` (`[]` zero axioms). -/
theorem mkFieldSubLensV2026_contained (allocId : AllocId)
    (baseOff parentSpan off span : Nat)
    (hFit : off + span ≤ parentSpan) :
    ByteSubLens.subLensContainedBool Nat.beq
      (mkFieldSubLensV2026 allocId baseOff off span)
      ⟨allocId, baseOff, parentSpan⟩ = true ∧
    ByteSubLens.ContainedIn
      (mkFieldSubLensV2026 allocId baseOff off span)
      ⟨allocId, baseOff, parentSpan⟩ := by
  have hBool :
      ByteSubLens.subLensContainedBool Nat.beq
        (mkFieldSubLensV2026 allocId baseOff off span)
        ⟨allocId, baseOff, parentSpan⟩ = true := by
    dsimp only [ByteSubLens.subLensContainedBool, mkFieldSubLensV2026]
    have hLo : baseOff ≤ baseOff + off := Nat.le_add_right baseOff off
    rw [natBeq_refl allocId, (natBle_iff_le baseOff (baseOff + off)).mpr hLo]
    have hEnd : baseOff + off + span ≤ baseOff + parentSpan := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left hFit baseOff
    rw [(natBle_iff_le _ _).mpr hEnd]
    rfl
  exact ⟨hBool,
    ByteSubLens.containedIn_of_subLensContainedBool
      (fun _ _ h => natEq_of_beq h) hBool⟩

/-- `ByteSubLens.ContainedIn child parent` implies matching `allocId`s and
`subobjectContainsRange` for `child` inside `parent` (`[]` zero axioms). -/
theorem subobjectContainsRange_of_containedIn
    {child parent : ByteSubLens Nat}
    (h : ByteSubLens.ContainedIn child parent) :
    child.addr = parent.addr ∧
      subobjectContainsRange
        parent.offset parent.len child.offset child.len = true :=
  ⟨h.1, (subobjectContainsRange_iff _ _ _ _).mpr ⟨h.2.1, h.2.2⟩⟩

/-- Exact equivalence between `ByteSubLens.ContainedIn` and
`subobjectContainsRange` (`[]` zero axioms). -/
theorem containedIn_iff_subobjectContainsRange
    (child parent : ByteSubLens Nat) :
    ByteSubLens.ContainedIn child parent ↔
      child.addr = parent.addr ∧
        subobjectContainsRange
          parent.offset parent.len child.offset child.len = true :=
  ⟨subobjectContainsRange_of_containedIn,
   fun ⟨hAddr, hSub⟩ =>
     let hBounds := (subobjectContainsRange_iff _ _ _ _).mp hSub
     ⟨hAddr, hBounds.1, hBounds.2⟩⟩

/-- Disjoint `SepAC.RangeSpanV2026.ByteRange`s never overlap partially (`[]`
zero axioms). -/
theorem allocSpansOverlapPartial_false_of_rangeDisjoint
    {r1 r2 : ByteRange} (hDisj : RangeDisjoint r1 r2) :
    allocSpansOverlapPartial
      r1.allocId r1.start r1.len r2.allocId r2.start r2.len = false := by
  unfold allocSpansOverlapPartial
  cases hId : Nat.beq r1.allocId r2.allocId with
  | false => rfl
  | true =>
    have hEqId : r1.allocId = r2.allocId := natEq_of_beq hId
    cases hDisj with
    | inl hNe => exact False.elim (hNe hEqId)
    | inr hInt =>
      unfold spansOverlapPartial spansIntersect spansDisjoint
      cases hInt with
      | inl h12 =>
        rw [(natBle_iff_le _ _).mpr h12]
        cases Nat.beq r1.len 0 <;> cases Nat.beq r2.len 0 <;>
          cases Nat.ble (r2.start + r2.len) r1.start <;> rfl
      | inr h21 =>
        rw [(natBle_iff_le _ _).mpr h21]
        cases Nat.beq r1.len 0 <;> cases Nat.beq r2.len 0 <;>
          cases Nat.ble (r1.start + r1.len) r2.start <;> rfl

/-- Separated `ParametricCore.ByteSubLens Nat`s never overlap partially (`[]`
zero axioms). -/
theorem allocSpansOverlapPartial_false_of_separated
    {L1 L2 : ByteSubLens Nat} (hSep : ByteSubLens.Separated L1 L2) :
    allocSpansOverlapPartial
      L1.addr L1.offset L1.len L2.addr L2.offset L2.len = false :=
  allocSpansOverlapPartial_false_of_rangeDisjoint
    (r1 := byteSubLensToSepByteRangeV2026 L1)
    (r2 := byteSubLensToSepByteRangeV2026 L2) hSep

/-- Two sibling fields projected from the same parent with disjoint relative
spans (`ByteSubLens.rangesDisjointBool`) yield separated `ByteSubLens Nat`s
(`[]` zero axioms). -/
theorem mkFieldSubLensV2026_separated_of_rangesDisjoint (allocId : AllocId)
    (baseOff off1 span1 off2 span2 : Nat)
    (hDisj : ByteSubLens.rangesDisjointBool off1 span1 off2 span2 = true) :
    ByteSubLens.natLensSeparatedBool
      (mkFieldSubLensV2026 allocId baseOff off1 span1)
      (mkFieldSubLensV2026 allocId baseOff off2 span2) = true ∧
    ByteSubLens.Separated
      (mkFieldSubLensV2026 allocId baseOff off1 span1)
      (mkFieldSubLensV2026 allocId baseOff off2 span2) := by
  have hSep :
      ByteSubLens.Separated
        (mkFieldSubLensV2026 allocId baseOff off1 span1)
        (mkFieldSubLensV2026 allocId baseOff off2 span2) := by
    cases ByteSubLens.rangesDisjoint_of_bool hDisj with
    | inl h12 =>
      refine Or.inr (Or.inl ?_)
      dsimp only [mkFieldSubLensV2026]
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left h12 baseOff
    | inr h21 =>
      refine Or.inr (Or.inr ?_)
      dsimp only [mkFieldSubLensV2026]
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left h21 baseOff
  exact ⟨(natLensSeparatedBool_iff_separated _ _).mpr hSep, hSep⟩

/-- Mutable `DstSplitAtValid` lifts simultaneously (`[propext]` only) to:
1. Separated `ParametricCore.ByteSubLens Nat` halves (`natLensSeparatedBool`
   and `Separated`) with zero partial overlap (`allocSpansOverlapPartial`);
2. Disjoint `SepAC.RangeSpanV2026.ByteRange` halves (`rangeDisjointBool` and
   `RangeDisjoint`) whose checked merge equals the active combined range;
3. Exact `AllocBytesAtByteMem` (`allocBytesAtByteMem_split_iff`) and
   `AllocBytesAtV2026` (`ownRange_split_iff`) ownership splits on both
   `V2026ByteMem` and unmodified `V2026_06_01.MirSemantics.Memory`. -/
theorem dstSplitAt_mut_disjoint_v2026 {s : TrailingSliceSpec}
    {elemAlignLog2 : Nat} {isImmutable : Bool} {totalElems l_len : Nat}
    (hSplit :
      DstSplitAtValid s elemAlignLog2 isImmutable .mut totalElems l_len)
    (allocId : AllocId) (baseOff : Nat) :
    let leftLens :=
      mkFieldSubLensV2026 allocId baseOff 0 (splitAtPrefixExtent s l_len)
    let rightLens :=
      mkFieldSubLensV2026 allocId baseOff
        (splitAtSuffixOffset s l_len)
        (splitAtSuffixExtent s totalElems l_len)
    let leftRange := byteSubLensToSepByteRangeV2026 leftLens
    let rightRange := byteSubLensToSepByteRangeV2026 rightLens
    let mergedRange : ByteRange :=
      ⟨allocId, baseOff,
        splitAtPrefixExtent s l_len +
          splitAtSuffixExtent s totalElems l_len⟩
    ByteSubLens.natLensSeparatedBool leftLens rightLens = true ∧
    ByteSubLens.Separated leftLens rightLens ∧
    rangeDisjointBool leftRange rightRange = true ∧
    RangeDisjoint leftRange rightRange ∧
    allocSpansOverlapPartial
      leftLens.addr leftLens.offset leftLens.len
      rightLens.addr rightLens.offset rightLens.len = false ∧
    rangeMergeChecked leftRange rightRange = some mergedRange ∧
    (∀ (bm : V2026ByteMem) (bs : List AbstractByte),
      AllocBytesAtByteMem bm mergedRange bs ↔
        AllocBytesAtByteMem bm leftRange (bs.take leftRange.len) ∧
        AllocBytesAtByteMem bm rightRange (bs.drop leftRange.len)) ∧
    (∀ (m : Memory) (bs : List AbstractByte),
      AllocBytesAtV2026 m mergedRange bs ↔
        AllocBytesAtV2026 m leftRange (bs.take leftRange.len) ∧
        AllocBytesAtV2026 m rightRange (bs.drop leftRange.len)) := by
  have hLe : splitAtPrefixExtent s l_len ≤ splitAtSuffixOffset s l_len :=
    dstSplitAt_mut_disjoint hSplit
  have hGe : splitAtSuffixOffset s l_len ≤ splitAtPrefixExtent s l_len :=
    validTrailingSlice_contains_slice s hSplit.validTail l_len
  have hEqMid : splitAtPrefixExtent s l_len = splitAtSuffixOffset s l_len :=
    Nat.le_antisymm hLe hGe
  have hDisjRel :
      ByteSubLens.rangesDisjointBool
        0 (splitAtPrefixExtent s l_len)
        (splitAtSuffixOffset s l_len)
        (splitAtSuffixExtent s totalElems l_len) = true := by
    unfold ByteSubLens.rangesDisjointBool
    rw [Nat.zero_add, (natBle_iff_le _ _).mpr hLe]
    rfl
  have hLensPair :=
    mkFieldSubLensV2026_separated_of_rangesDisjoint allocId baseOff
      0 (splitAtPrefixExtent s l_len)
      (splitAtSuffixOffset s l_len) (splitAtSuffixExtent s totalElems l_len)
      hDisjRel
  let leftLens :=
    mkFieldSubLensV2026 allocId baseOff 0 (splitAtPrefixExtent s l_len)
  let rightLens :=
    mkFieldSubLensV2026 allocId baseOff
      (splitAtSuffixOffset s l_len)
      (splitAtSuffixExtent s totalElems l_len)
  let leftRange := byteSubLensToSepByteRangeV2026 leftLens
  let rightRange := byteSubLensToSepByteRangeV2026 rightLens
  let mergedRange : ByteRange :=
    ⟨allocId, baseOff,
      splitAtPrefixExtent s l_len + splitAtSuffixExtent s totalElems l_len⟩
  have hkLe : splitAtPrefixExtent s l_len ≤ mergedRange.len :=
    Nat.le_add_right _ _
  have hSplit1 :
      (rangeSplit mergedRange (splitAtPrefixExtent s l_len)).1 = leftRange := by
    dsimp only [rangeSplit, mergedRange, leftRange,
      byteSubLensToSepByteRangeV2026, leftLens, mkFieldSubLensV2026]
    rw [Nat.add_zero]
  have hSplit2 :
      (rangeSplit mergedRange (splitAtPrefixExtent s l_len)).2 =
        rightRange := by
    dsimp only [rangeSplit, mergedRange, rightRange,
      byteSubLensToSepByteRangeV2026, rightLens, mkFieldSubLensV2026]
    rw [hEqMid, Nat.add_sub_cancel_left]
  have hMerge : rangeMergeChecked leftRange rightRange = some mergedRange := by
    rw [← hSplit1, ← hSplit2]
    exact rangeMergeChecked_split mergedRange hkLe
  have hRngBool : rangeDisjointBool leftRange rightRange = true := by
    rw [← natLensSeparatedBool_eq_rangeDisjointBool]
    exact hLensPair.1
  have hRngProp : RangeDisjoint leftRange rightRange := hLensPair.2
  have hNoPart := allocSpansOverlapPartial_false_of_separated hLensPair.2
  refine ⟨hLensPair.1, hLensPair.2, hRngBool, hRngProp, hNoPart, hMerge, ?_, ?_⟩
  · intro bm bs
    have hSp :=
      allocBytesAtByteMem_split_iff bm mergedRange bs hkLe
    rw [hSplit1, hSplit2] at hSp
    exact hSp
  · intro m bs
    have hSp := ownRange_split_iff m mergedRange bs hkLe
    rw [hSplit1, hSplit2] at hSp
    exact hSp

/-- Full-extent DST ownership split (`[propext]` only): splits ownership of the
entire DST extent `[baseOff, baseOff + evalTrailingSliceSize s totalElems)`
into the disjoint left prefix, right suffix, and outer trailing padding slice
`[baseOff + usedLen, baseOff + evalTrailingSliceSize s totalElems)`. -/
theorem dstSplitAt_mut_fullRange_split_v2026 {s : TrailingSliceSpec}
    {elemAlignLog2 : Nat} {isImmutable : Bool} {totalElems l_len : Nat}
    (hSplit :
      DstSplitAtValid s elemAlignLog2 isImmutable .mut totalElems l_len)
    (allocId : AllocId) (baseOff : Nat) (bm : V2026ByteMem)
    (bs : List AbstractByte)
    (hFull :
      AllocBytesAtByteMem bm
        ⟨allocId, baseOff, evalTrailingSliceSize s totalElems⟩ bs) :
    let leftLen := splitAtPrefixExtent s l_len
    let rightLen := splitAtSuffixExtent s totalElems l_len
    let leftRange : ByteRange := ⟨allocId, baseOff, leftLen⟩
    let rightRange : ByteRange :=
      ⟨allocId, baseOff + splitAtSuffixOffset s l_len, rightLen⟩
    let tailPadRange : ByteRange :=
      ⟨allocId, baseOff + (leftLen + rightLen),
        evalTrailingSliceSize s totalElems - (leftLen + rightLen)⟩
    AllocBytesAtByteMem bm leftRange (bs.take leftLen) ∧
    AllocBytesAtByteMem bm rightRange
      ((bs.take (leftLen + rightLen)).drop leftLen) ∧
    AllocBytesAtByteMem bm tailPadRange (bs.drop (leftLen + rightLen)) := by
  have hEqMid : splitAtPrefixExtent s l_len = splitAtSuffixOffset s l_len :=
    Nat.le_antisymm (dstSplitAt_mut_disjoint hSplit)
      (validTrailingSlice_contains_slice s hSplit.validTail l_len)
  have hUsedLe :
      splitAtPrefixExtent s l_len + splitAtSuffixExtent s totalElems l_len ≤
        evalTrailingSliceSize s totalElems := by
    rw [hEqMid]
    exact splitAt_suffix_fits_total s hSplit.validTail hSplit.lenBounded
  have hOuter :=
    (allocBytesAtByteMem_split_iff bm
      ⟨allocId, baseOff, evalTrailingSliceSize s totalElems⟩ bs
      hUsedLe).mp hFull
  have hDisj := dstSplitAt_mut_disjoint_v2026 hSplit allocId baseOff
  have hInner := (hDisj.2.2.2.2.2.2.1 bm _).mp hOuter.1
  have hTakeL :
      (bs.take (splitAtPrefixExtent s l_len +
        splitAtSuffixExtent s totalElems l_len)).take
          (splitAtPrefixExtent s l_len) =
        bs.take (splitAtPrefixExtent s l_len) :=
    listTake_take_of_le (splitAtPrefixExtent s l_len)
      (splitAtPrefixExtent s l_len + splitAtSuffixExtent s totalElems l_len)
      bs (Nat.le_add_right _ _)
  have hL :
      AllocBytesAtByteMem bm
        ⟨allocId, baseOff, splitAtPrefixExtent s l_len⟩
        (bs.take (splitAtPrefixExtent s l_len)) := by
    have hL0 := hInner.1
    dsimp only [byteSubLensToSepByteRangeV2026, mkFieldSubLensV2026] at hL0
    rw [Nat.add_zero, hTakeL] at hL0
    exact hL0
  exact ⟨hL, hInner.2, hOuter.2⟩

/-- Containment and alignment of `DstSplitAtValid` prefix and suffix halves
across both `.shared` and `.mut` aliasing modes (`[propext]` only): both halves
lie inside the full DST `ByteSubLens Nat`, and whenever the parent DST at
`baseOff` is `v2026Aligned` to `2^s.outerAlignLog2`, the left prefix is aligned
to `2^s.outerAlignLog2` and the right slice is aligned to `2^elemAlignLog2`. -/
theorem dstSplitAt_bounds_and_align_v2026 {s : TrailingSliceSpec}
    {elemAlignLog2 : Nat} {isImmutable : Bool} {aliasing : SplitAliasing}
    {totalElems l_len : Nat}
    (hSplit :
      DstSplitAtValid s elemAlignLog2 isImmutable aliasing totalElems l_len)
    (allocId : AllocId) (baseOff : Nat) :
    let fullLens : ByteSubLens Nat :=
      ⟨allocId, baseOff, evalTrailingSliceSize s totalElems⟩
    let leftLens :=
      mkFieldSubLensV2026 allocId baseOff 0 (splitAtPrefixExtent s l_len)
    let rightLens :=
      mkFieldSubLensV2026 allocId baseOff
        (splitAtSuffixOffset s l_len)
        (splitAtSuffixExtent s totalElems l_len)
    ByteSubLens.subLensContainedBool Nat.beq leftLens fullLens = true ∧
    ByteSubLens.ContainedIn leftLens fullLens ∧
    ByteSubLens.subLensContainedBool Nat.beq rightLens fullLens = true ∧
    ByteSubLens.ContainedIn rightLens fullLens ∧
    (∀ a : V2026ByteAlloc,
      v2026Aligned a baseOff (Nat.pow 2 s.outerAlignLog2) = true →
      v2026Aligned a leftLens.offset (Nat.pow 2 s.outerAlignLog2) = true ∧
      v2026Aligned a rightLens.offset (Nat.pow 2 elemAlignLog2) = true) := by
  have hPreFit :
      0 + splitAtPrefixExtent s l_len ≤ evalTrailingSliceSize s totalElems :=
    (Nat.zero_add (splitAtPrefixExtent s l_len)).symm ▸
      splitAt_prefix_fits_total s hSplit.lenBounded
  have hSufFit :
      splitAtSuffixOffset s l_len + splitAtSuffixExtent s totalElems l_len ≤
        evalTrailingSliceSize s totalElems :=
    splitAt_suffix_fits_total s hSplit.validTail hSplit.lenBounded
  have hLeftC :=
    mkFieldSubLensV2026_contained allocId baseOff
      (evalTrailingSliceSize s totalElems) 0 (splitAtPrefixExtent s l_len)
      hPreFit
  have hRightC :=
    mkFieldSubLensV2026_contained allocId baseOff
      (evalTrailingSliceSize s totalElems)
      (splitAtSuffixOffset s l_len) (splitAtSuffixExtent s totalElems l_len)
      hSufFit
  refine ⟨hLeftC.1, hLeftC.2, hRightC.1, hRightC.2, fun a hBase => ?_⟩
  have hSufDvd :
      IsDvd (Nat.pow 2 elemAlignLog2) (splitAtSuffixOffset s l_len) :=
    splitAt_suffix_offset_aligned s elemAlignLog2 l_len
      hSplit.offsetAligned hSplit.strideAligned
  refine ⟨hBase, ?_⟩
  exact subobject_v2026Aligned_of_dvd a baseOff (splitAtSuffixOffset s l_len)
    s.outerAlignLog2 elemAlignLog2 hBase hSplit.elemAlignBound hSufDvd

private theorem splitAt_nonDeg_of_offset_or_total (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) {totalElems l_len : Nat}
    (hLen : l_len ≤ totalElems) (hNonDeg : 0 < s.offset ∨ 0 < totalElems) :
    0 < splitAtSuffixOffset s l_len ∨
      0 < splitAtSuffixExtent s totalElems l_len := by
  cases hNonDeg with
  | inl hOff =>
    exact Or.inl (Nat.lt_of_lt_of_le hOff (Nat.le_add_right s.offset _))
  | inr hTot =>
    cases l_len with
    | zero =>
      refine Or.inr ?_
      unfold splitAtSuffixExtent
      rw [Nat.sub_zero]
      exact Nat.mul_pos hTot hs.elemSizePos
    | succ k =>
      refine Or.inl ?_
      unfold splitAtSuffixOffset
      exact Nat.lt_of_lt_of_le
        (Nat.mul_pos (Nat.zero_lt_succ k) hs.elemSizePos)
        (Nat.le_add_left _ s.offset)

/-- Exact lens-level characterization of `DstSplitAt` overlap (`[]` zero
axioms): whenever the right slice does not collapse to a zero-length span at
the DST base (`0 < splitAtSuffixOffset s l_len` or
`0 < splitAtSuffixExtent s totalElems l_len`, covering both nonzero-header DSTs
and non-empty pure slices `[T]` at `l_len = 0`), the left and right
`ParametricCore.ByteSubLens Nat` halves are `Separated` IFF
`paddingForElems s l_len = 0`. -/
theorem dstSplitAt_lenses_separated_iff_padding_zero (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) (totalElems l_len : Nat)
    (allocId : AllocId) (baseOff : Nat)
    (hNonDeg :
      0 < splitAtSuffixOffset s l_len ∨
        0 < splitAtSuffixExtent s totalElems l_len) :
    ByteSubLens.Separated
        (mkFieldSubLensV2026 allocId baseOff 0 (splitAtPrefixExtent s l_len))
        (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
          (splitAtSuffixExtent s totalElems l_len)) ↔
      paddingForElems s l_len = 0 := by
  refine Iff.trans ?_ (splitAt_disjoint_iff_padding_zero s hs l_len)
  constructor
  · intro hSep
    cases hSep with
    | inl hNe => exact False.elim (hNe rfl)
    | inr hOrd =>
      cases hOrd with
      | inl hLe =>
        dsimp only [mkFieldSubLensV2026] at hLe
        rw [Nat.add_zero] at hLe
        exact natLe_of_add_le_add_left hLe
      | inr hLe =>
        dsimp only [mkFieldSubLensV2026] at hLe
        have h2 :
            baseOff +
                (splitAtSuffixOffset s l_len +
                  splitAtSuffixExtent s totalElems l_len) ≤
              baseOff + 0 := by
          rw [← Nat.add_assoc]
          exact hLe
        have h3 := natLe_of_add_le_add_left h2
        cases hNonDeg with
        | inl hOffPos =>
          exact False.elim (Nat.lt_irrefl 0
            (Nat.lt_of_lt_of_le hOffPos
              (Nat.le_trans (Nat.le_add_right _ _) h3)))
        | inr hExtPos =>
          exact False.elim (Nat.lt_irrefl 0
            (Nat.lt_of_lt_of_le hExtPos
              (Nat.le_trans (Nat.le_add_left _ _) h3)))
  · intro hLe
    refine Or.inr (Or.inl ?_)
    dsimp only [mkFieldSubLensV2026]
    rw [Nat.add_zero]
    exact Nat.add_le_add_left hLe baseOff

/-- Exact `.mut` `DstSplitAt` contract on `ParametricCore.ByteSubLens Nat`
(`[]` zero axioms): under the structural side conditions of `DstSplitAtValid`
and `0 < s.offset ∨ 0 < totalElems` (covering both nonzero-header DSTs and
non-empty pure slices `[T]` across all `l_len ≤ totalElems`), a mutable split
is valid IFF its two `mkFieldSubLensV2026` halves are `Separated`. -/
theorem dstSplitAt_mut_valid_iff_lenses_separated (s : TrailingSliceSpec)
    (elemAlignLog2 : Nat) (isImmutable : Bool) (totalElems l_len : Nat)
    (hs : ValidTrailingSliceSpec s) (hLen : l_len ≤ totalElems)
    (hOffAl : IsDvd (Nat.pow 2 elemAlignLog2) s.offset)
    (hStrAl : IsDvd (Nat.pow 2 elemAlignLog2) s.elemSize)
    (hAlBnd : elemAlignLog2 ≤ s.outerAlignLog2)
    (allocId : AllocId) (baseOff : Nat)
    (hNonDeg : 0 < s.offset ∨ 0 < totalElems) :
    DstSplitAtValid s elemAlignLog2 isImmutable .mut totalElems l_len ↔
      ByteSubLens.Separated
        (mkFieldSubLensV2026 allocId baseOff 0 (splitAtPrefixExtent s l_len))
        (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
          (splitAtSuffixExtent s totalElems l_len)) := by
  have hIff :=
    dstSplitAt_lenses_separated_iff_padding_zero s hs totalElems l_len
      allocId baseOff (splitAt_nonDeg_of_offset_or_total s hs hLen hNonDeg)
  constructor
  · intro hSplit
    exact hIff.mpr
      ((splitAt_disjoint_iff_padding_zero s hs l_len).mp
        (dstSplitAt_mut_disjoint hSplit))
  · intro hSep
    exact ⟨hs, hLen, hOffAl, hStrAl, hAlBnd,
      Or.inl ((splitAt_disjoint_iff_padding_zero s hs l_len).mpr
        (hIff.mp hSep))⟩

/-- Exact interior-mutability (`isImmutable = false`) `.shared` `DstSplitAt`
contract on `ParametricCore.ByteSubLens Nat` (`[]` zero axioms): when `T` is
not `Immutable` (e.g., contains `UnsafeCell`), even a `.shared` split requires
disjoint, `Separated` halves (zero trailing padding), closing the third arm of
`zerocopy/src/split_at.rs` alongside `.mut` and `.shared` + `Immutable`. -/
theorem dstSplitAt_interior_mut_shared_valid_iff_lenses_separated
    (s : TrailingSliceSpec) (elemAlignLog2 : Nat) (totalElems l_len : Nat)
    (hs : ValidTrailingSliceSpec s) (hLen : l_len ≤ totalElems)
    (hOffAl : IsDvd (Nat.pow 2 elemAlignLog2) s.offset)
    (hStrAl : IsDvd (Nat.pow 2 elemAlignLog2) s.elemSize)
    (hAlBnd : elemAlignLog2 ≤ s.outerAlignLog2)
    (allocId : AllocId) (baseOff : Nat)
    (hNonDeg : 0 < s.offset ∨ 0 < totalElems) :
    DstSplitAtValid s elemAlignLog2 false .shared totalElems l_len ↔
      ByteSubLens.Separated
        (mkFieldSubLensV2026 allocId baseOff 0 (splitAtPrefixExtent s l_len))
        (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
          (splitAtSuffixExtent s totalElems l_len)) := by
  have hIff :=
    dstSplitAt_lenses_separated_iff_padding_zero s hs totalElems l_len
      allocId baseOff (splitAt_nonDeg_of_offset_or_total s hs hLen hNonDeg)
  constructor
  · intro hSplit
    cases hSplit.disjointOrImm with
    | inl hDisj =>
      exact hIff.mpr
        ((splitAt_disjoint_iff_padding_zero s hs l_len).mp hDisj)
    | inr hBad => exact Bool.noConfusion hBad.2
  · intro hSep
    exact ⟨hs, hLen, hOffAl, hStrAl, hAlBnd,
      Or.inl ((splitAt_disjoint_iff_padding_zero s hs l_len).mpr
        (hIff.mp hSep))⟩

/-- General partial-overlap witness for padded `DstSplitAt` (`[]` zero axioms):
whenever the right slice starts past the DST base and has positive extent, any
positive left-prefix trailing padding causes the two `mkFieldSubLensV2026`
halves to trigger `SubobjectSpan.allocSpansOverlapPartial = true`. -/
theorem dstSplitAt_partial_overlap_of_pos_padding (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) (totalElems l_len : Nat)
    (allocId : AllocId) (baseOff : Nat)
    (hOffPos : 0 < splitAtSuffixOffset s l_len)
    (hSufPos : 0 < splitAtSuffixExtent s totalElems l_len)
    (hPadPos : 0 < paddingForElems s l_len) :
    let leftLens :=
      mkFieldSubLensV2026 allocId baseOff 0 (splitAtPrefixExtent s l_len)
    let rightLens :=
      mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
        (splitAtSuffixExtent s totalElems l_len)
    allocSpansOverlapPartial
      leftLens.addr leftLens.offset leftLens.len
      rightLens.addr rightLens.offset rightLens.len = true := by
  have hDecomp :
      splitAtSuffixOffset s l_len + paddingForElems s l_len =
        splitAtPrefixExtent s l_len :=
    evalTrailingSliceSize_sub_add_cancel s hs l_len
  have hLPos : 0 < splitAtPrefixExtent s l_len := by
    rw [← hDecomp]
    exact Nat.lt_of_lt_of_le hPadPos (Nat.le_add_left _ _)
  unfold allocSpansOverlapPartial
  dsimp only [mkFieldSubLensV2026]
  rw [Nat.add_zero, natBeq_refl allocId,
    spansOverlapPartial_pos_eq hLPos hSufPos]
  have hLt1 :
      baseOff + splitAtSuffixOffset s l_len <
        baseOff + splitAtPrefixExtent s l_len := by
    rw [← hDecomp, ← Nat.add_assoc]
    exact Nat.lt_add_of_pos_right hPadPos
  have hLt2 :
      baseOff <
        baseOff + splitAtSuffixOffset s l_len +
          splitAtSuffixExtent s totalElems l_len :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hOffPos) (Nat.le_add_right _ _)
  have hNeStart : baseOff ≠ baseOff + splitAtSuffixOffset s l_len :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_right hOffPos)
  rw [natBle_false_of_lt_v26 hLt1, natBle_false_of_lt_v26 hLt2,
    natBeq_false_of_ne_v26 hNeStart]
  rfl

/-! ## Part IV: Read-Only `ByteSubGetterV2026` & `V2026ByteMem` Frame Laws -/

/-- Read-only sub-allocation byte getter over `V2026ByteMem` supporting
`.not` (shared), `.mut`, and zero-sized `size = 0` aligned places via
`SpatialMemV2026.readV2026Bytes`. -/
structure ByteSubGetterV2026 where
  allocId   : AllocId
  offset    : Nat
  size      : Nat
  alignLog2 : Nat

/-- Demotes a `ParametricCore.ByteSubLens Nat` with alignment `2^alignLog2` to
a read-only `ByteSubGetterV2026`. -/
def ByteSubGetterV2026.ofSubLens (L : ByteSubLens Nat) (alignLog2 : Nat) :
    ByteSubGetterV2026 :=
  ⟨L.addr, L.offset, L.len, alignLog2⟩

/-- Extracts the `ParametricCore.ByteSubLens Nat` footprint of a getter. -/
def ByteSubGetterV2026.toSubLens (G : ByteSubGetterV2026) : ByteSubLens Nat :=
  ⟨G.allocId, G.offset, G.size⟩

/-- Extracts the `SepAC.RangeSpanV2026.ByteRange` footprint of a getter. -/
def ByteSubGetterV2026.toByteRange (G : ByteSubGetterV2026) : ByteRange :=
  ⟨G.allocId, G.offset, G.size⟩

/-- Computable read-only byte-slice read backed directly by
`SpatialMemV2026.readV2026Bytes` (`0` `noncomputable`, `0` `._unsafe_rec`). -/
def byteSubGetterReadV2026 (G : ByteSubGetterV2026) (bm : V2026ByteMem) :
    Option (List AbstractByte) :=
  readV2026Bytes bm ⟨G.allocId, G.offset⟩ G.size (Nat.pow 2 G.alignLog2)

/-- `byteSubGetterReadV2026` succeeds on any live, in-bounds, aligned
allocation (both `.not` shared and `.mut` mutable, `[]` zero axioms). -/
theorem byteSubGetterReadV2026_ok (G : ByteSubGetterV2026)
    (bm : V2026ByteMem) (a : V2026ByteAlloc)
    (hFind : findV2026Alloc G.allocId bm.allocs = some a)
    (hLive : a.live = true)
    (hBounds : v2026InBounds a G.offset G.size = true)
    (hAlign : v2026Aligned a G.offset (Nat.pow 2 G.alignLog2) = true) :
    byteSubGetterReadV2026 G bm =
      some ((a.bytes.drop G.offset).take G.size) := by
  unfold byteSubGetterReadV2026 readV2026Bytes
  rw [hFind]
  dsimp only
  rw [hLive, hBounds, hAlign]
  rfl

/-- `byteSubGetterReadV2026` succeeds with `some []` on any live, in-bounds
(`off ≤ a.bytes.length`), aligned zero-sized (`size = 0`) place (`[]` zero
axioms). -/
theorem byteSubGetterReadV2026_zst_ok (aid off alignLog2 : Nat)
    (bm : V2026ByteMem) (a : V2026ByteAlloc)
    (hFind : findV2026Alloc aid bm.allocs = some a)
    (hLive : a.live = true)
    (hBounds : off ≤ a.bytes.length)
    (hAlign : v2026Aligned a off (Nat.pow 2 alignLog2) = true) :
    byteSubGetterReadV2026 ⟨aid, off, 0, alignLog2⟩ bm = some [] := by
  have hIb : v2026InBounds a off 0 = true := by
    unfold v2026InBounds
    rw [Nat.add_zero]
    exact (natBle_iff_le off a.bytes.length).mpr hBounds
  exact byteSubGetterReadV2026_ok ⟨aid, off, 0, alignLog2⟩ bm a hFind hLive
    hIb hAlign

/-- `byteSubGetterReadV2026` from `AllocBytesAtByteMem` at arbitrary
`G.alignLog2` (`[]` zero axioms), reducing directly to
`readV2026Bytes_of_allocBytesAtByteMem` when `G.alignLog2 = 0`. -/
theorem byteSubGetterReadV2026_of_allocBytesAtByteMem
    {bm : V2026ByteMem} {G : ByteSubGetterV2026} {bs : List AbstractByte}
    (hAt : AllocBytesAtByteMem bm G.toByteRange bs)
    (hAlign : ∀ a, findV2026Alloc G.allocId bm.allocs = some a →
      v2026Aligned a G.offset (Nat.pow 2 G.alignLog2) = true) :
    byteSubGetterReadV2026 G bm = some bs := by
  cases hAt with
  | intro a ha =>
    dsimp only [ByteSubGetterV2026.toByteRange] at ha
    have hIb : v2026InBounds a G.offset G.size = true :=
      (natBle_iff_le _ _).mpr ha.2.2.1
    rw [byteSubGetterReadV2026_ok G bm a ha.1 ha.2.1 hIb (hAlign a ha.1),
      ha.2.2.2.2]

/-- Constructive inversion of a successful `readV2026Bytes` at an arbitrary
required alignment `reqAlign` (`[]` zero axioms). -/
theorem readV2026Bytes_inv_v26 {bm : V2026ByteMem} {place : V2026MemPlace}
    {len reqAlign : Nat} {bs : List AbstractByte}
    (hRead : readV2026Bytes bm place len reqAlign = some bs) :
    ∃ a : V2026ByteAlloc,
      findV2026Alloc place.allocId bm.allocs = some a ∧
      a.live = true ∧
      place.offset + len ≤ a.bytes.length ∧
      v2026Aligned a place.offset reqAlign = true ∧
      bs = (a.bytes.drop place.offset).take len := by
  unfold readV2026Bytes at hRead
  cases hFind : findV2026Alloc place.allocId bm.allocs with
  | none => rw [hFind] at hRead; nomatch hRead
  | some a =>
    rw [hFind] at hRead
    dsimp only at hRead
    cases hLive : a.live with
    | false => rw [hLive] at hRead; nomatch hRead
    | true =>
      rw [hLive] at hRead
      cases hIb : v2026InBounds a place.offset len with
      | false => rw [hIb] at hRead; nomatch hRead
      | true =>
        rw [hIb] at hRead
        cases hAl : v2026Aligned a place.offset reqAlign with
        | false => rw [hAl] at hRead; nomatch hRead
        | true =>
          rw [hAl] at hRead
          dsimp only [Bool.not, Bool.or] at hRead
          rw [ite_false_v26] at hRead
          injection hRead with hEq
          exact ⟨a, rfl, hLive, (natBle_iff_le _ _).mp hIb, hAl, hEq.symm⟩

/-- Constructive inversion of a successful `byteSubGetterReadV2026` (`[]` zero
axioms). -/
theorem byteSubGetterReadV2026_inv {G : ByteSubGetterV2026}
    {bm : V2026ByteMem} {bs : List AbstractByte}
    (hRead : byteSubGetterReadV2026 G bm = some bs) :
    ∃ a : V2026ByteAlloc,
      findV2026Alloc G.allocId bm.allocs = some a ∧
      a.live = true ∧
      G.offset + G.size ≤ a.bytes.length ∧
      v2026Aligned a G.offset (Nat.pow 2 G.alignLog2) = true ∧
      bs = (a.bytes.drop G.offset).take G.size :=
  readV2026Bytes_inv_v26 hRead

/-- Constructive sub-slice projection for `byteSubGetterReadV2026` (`[]` zero
axioms, strictly generalizing `readV2026Bytes_subslice_of_read` to arbitrary
base offsets and sub-alignments without `Classical.choice`). -/
theorem byteSubGetterReadV2026_subslice_of_read (bm : V2026ByteMem)
    (G : ByteSubGetterV2026) (subOff subLen subAlignLog2 : Nat)
    (bs : List AbstractByte)
    (hRead : byteSubGetterReadV2026 G bm = some bs)
    (hSub : subOff + subLen ≤ G.size)
    (hSym :
      symbolicOffsetAlignOk G.alignLog2 subOff subAlignLog2 = true) :
    byteSubGetterReadV2026
      ⟨G.allocId, G.offset + subOff, subLen, subAlignLog2⟩ bm =
      some ((bs.drop subOff).take subLen) := by
  let ⟨a, hFind, hLive, hBound, hAl, hBs⟩ := byteSubGetterReadV2026_inv hRead
  have hSubBound : (G.offset + subOff) + subLen ≤ a.bytes.length := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hSub G.offset) hBound
  have hSubIb : v2026InBounds a (G.offset + subOff) subLen = true :=
    (natBle_iff_le _ _).mpr hSubBound
  have hSubAl :
      v2026Aligned a (G.offset + subOff) (Nat.pow 2 subAlignLog2) = true :=
    subobject_v2026Aligned_of_offset a G.offset subOff G.alignLog2
      subAlignLog2 hAl hSym
  rw [byteSubGetterReadV2026_ok
        ⟨G.allocId, G.offset + subOff, subLen, subAlignLog2⟩ bm a hFind hLive
        hSubIb hSubAl,
      hBs, listSlice_slice a.bytes G.offset G.size subOff subLen hSub]

/-- 1-byte-aligned sub-slice projection for `byteSubGetterReadV2026` (`[]` zero
axioms), requiring no alignment side condition on `subOff`. -/
theorem byteSubGetterReadV2026_subslice_unaligned_of_read (bm : V2026ByteMem)
    (G : ByteSubGetterV2026) (subOff subLen : Nat) (bs : List AbstractByte)
    (hRead : byteSubGetterReadV2026 G bm = some bs)
    (hSub : subOff + subLen ≤ G.size) :
    byteSubGetterReadV2026 ⟨G.allocId, G.offset + subOff, subLen, 0⟩ bm =
      some ((bs.drop subOff).take subLen) :=
  byteSubGetterReadV2026_subslice_of_read bm G subOff subLen 0 bs hRead hSub
    (ptrCastOffsetAligned_byte_target G.alignLog2 subOff)

/-- Byte alignment is satisfied at every offset of any allocation with
positive `alignBytes` (`[]` zero axioms). -/
theorem v2026Aligned_one_of_pos (a : V2026ByteAlloc) (off : Nat)
    (hPos : 1 ≤ a.alignBytes) :
    v2026Aligned a off 1 = true := by
  unfold v2026Aligned
  rw [(natBle_iff_le 1 a.alignBytes).mpr hPos, Nat.mod_one]
  rfl

/-- The exact upstream `SpatialMemV2026.readV2026Bytes_subslice_of_read`
statement, re-derived constructively (`[]` zero axioms) from
`byteSubGetterReadV2026_subslice_unaligned_of_read`. The upstream proof
depends on `Classical.choice`; this module therefore never cites it. -/
theorem readV2026Bytes_subslice_of_read_v26 (mem : V2026ByteMem)
    (aid len align subOff subLen : Nat) (bs : List AbstractByte)
    (hRead : readV2026Bytes mem ⟨aid, 0⟩ len align = some bs)
    (hSub : subOff + subLen ≤ len) :
    readV2026Bytes mem ⟨aid, subOff⟩ subLen 1 =
      some ((bs.drop subOff).take subLen) := by
  let ⟨a, hFind, hLive, hBound, hAl, hBs⟩ := readV2026Bytes_inv_v26 hRead
  have hAl1 : v2026Aligned a 0 (Nat.pow 2 0) = true :=
    v2026Aligned_mono_dvd a 0 (pow2_pos 0) (isDvd_one_left align) hAl
  have hIb : v2026InBounds a 0 len = true := (natBle_iff_le _ _).mpr hBound
  have hG : byteSubGetterReadV2026 ⟨aid, 0, len, 0⟩ mem = some bs := by
    rw [byteSubGetterReadV2026_ok ⟨aid, 0, len, 0⟩ mem a hFind hLive hIb hAl1,
      hBs]
  have hSubRead :=
    byteSubGetterReadV2026_subslice_unaligned_of_read mem ⟨aid, 0, len, 0⟩
      subOff subLen bs hG hSub
  rw [Nat.zero_add] at hSubRead
  exact hSubRead

/-- Symbolic-alignment bridge from unmodified `V2026_06_01.MirSemantics`
`Memory` globals to `byteSubGetterReadV2026` on `memGlobalsToByteMem m`
(`[propext]` only): whenever every matching global has
`align.bytes = 2^declAlignLog2` and
`symbolicOffsetAlignOk declAlignLog2 r.start accessAlignLog2` holds, the getter
at `accessAlignLog2` returns exactly the `AllocBytesAtV2026` bytes (ZST
`r.len = 0` included). -/
theorem byteSubGetterReadV2026_memGlobals_of_allocBytesAtV2026
    {m : Memory} {r : ByteRange} {bs : List AbstractByte}
    (declAlignLog2 accessAlignLog2 : Nat)
    (hAt : AllocBytesAtV2026 m r bs)
    (hAlign : ∀ a, lookupGlobalAlloc m.globals r.allocId = some a →
      a.align.bytes = Nat.pow 2 declAlignLog2)
    (hSym :
      symbolicOffsetAlignOk declAlignLog2 r.start accessAlignLog2 = true) :
    byteSubGetterReadV2026 ⟨r.allocId, r.start, r.len, accessAlignLog2⟩
      (memGlobalsToByteMem m) = some bs := by
  have hBm : AllocBytesAtByteMem (memGlobalsToByteMem m) r bs :=
    allocBytesAtByteMem_of_allocBytesAtV2026 hAt
  refine byteSubGetterReadV2026_of_allocBytesAtByteMem hBm ?_
  intro aB hFindB
  cases hAt with
  | intro a ha =>
    rw [findV2026Alloc_memGlobalsToByteMem m r.allocId, ha.1] at hFindB
    dsimp only [Option.map] at hFindB
    injection hFindB with hEq
    rw [← hEq, ← symbolicOffsetAlignOk_eq_capturedAlloc_v2026Aligned a
      declAlignLog2 r.start accessAlignLog2 (hAlign a ha.1)]
    exact hSym

/-- Converse bridge from `byteSubGetterReadV2026` on `memGlobalsToByteMem m`
back to `AllocBytesAtV2026` on unmodified `V2026_06_01.MirSemantics.Memory`
(`[propext]` only). -/
theorem allocBytesAtV2026_of_byteSubGetterReadV2026_memGlobals
    {m : Memory} {G : ByteSubGetterV2026} {bs : List AbstractByte}
    (hRead : byteSubGetterReadV2026 G (memGlobalsToByteMem m) = some bs) :
    AllocBytesAtV2026 m G.toByteRange bs := by
  let ⟨a, hFind, hLive, hBound, _, hBs⟩ := byteSubGetterReadV2026_inv hRead
  have hLen : bs.length = G.size := by
    rw [hBs]
    exact listSlice_length a.bytes G.offset G.size hBound
  have hBm : AllocBytesAtByteMem (memGlobalsToByteMem m) G.toByteRange bs :=
    ⟨a, hFind, hLive, hBound, hLen, hBs.symm⟩
  exact allocBytesAtV2026_of_allocBytesAtByteMem_memGlobals hBm

/-- Fail-closed alignment rejection on unmodified `V2026_06_01.MirSemantics`
`Memory` globals (`[propext]` only): when a captured global has
`align.bytes = 2^declAlignLog2` and `symbolicOffsetAlignOk` fails, reading
through `byteSubGetterReadV2026` returns `none`. -/
theorem byteSubGetterReadV2026_memGlobals_none_of_misaligned
    {m : Memory} {G : ByteSubGetterV2026} {a : CapturedAllocation}
    {declAlignLog2 : Nat}
    (hFind : lookupGlobalAlloc m.globals G.allocId = some a)
    (hAlign : a.align.bytes = Nat.pow 2 declAlignLog2)
    (hFail :
      symbolicOffsetAlignOk declAlignLog2 G.offset G.alignLog2 = false) :
    byteSubGetterReadV2026 G (memGlobalsToByteMem m) = none := by
  unfold byteSubGetterReadV2026 readV2026Bytes
  rw [findV2026Alloc_memGlobalsToByteMem m G.allocId, hFind]
  dsimp only [Option.map]
  have hAlFalse :
      v2026Aligned (capturedAllocToByteAlloc a) G.offset
        (Nat.pow 2 G.alignLog2) = false := by
    rw [← symbolicOffsetAlignOk_eq_capturedAlloc_v2026Aligned a declAlignLog2
      G.offset G.alignLog2 hAlign]
    exact hFail
  rw [hAlFalse]
  cases v2026InBounds (capturedAllocToByteAlloc a) G.offset G.size <;> rfl

/-! ### `ParametricCore.ByteStoreOps` Bridge for `V2026ByteMem` -/

/-- Writable guard for `V2026ByteAlloc` (`live` and `mutability = .mut`). -/
def v2026AllocWritable (a : V2026ByteAlloc) : Bool :=
  a.live &&
    match a.mutability with
    | .mut => true
    | .not => false

/-- Lawful `ParametricCore.AllocView` over `V2026ByteAlloc` and
`AbstractByte`. -/
def v2026AllocView : AllocView V2026ByteAlloc AbstractByte where
  allocId := V2026ByteAlloc.allocId
  bytes := V2026ByteAlloc.bytes
  setBytes := fun a bs => { a with bytes := bs }
  writable := v2026AllocWritable

/-- Lawfulness of `v2026AllocView` (`[]` zero axioms). -/
theorem v2026AllocView_lawful : v2026AllocView.Lawful where
  allocId_setBytes := fun _ _ => rfl
  bytes_setBytes := fun _ _ => rfl
  writable_setBytes := fun _ _ => rfl
  setBytes_bytes := fun a => by cases a; rfl
  setBytes_setBytes := fun _ _ _ => rfl

/-- `ParametricCore.ByteStoreOps` over `V2026ByteMem` addressed by `AllocId`. -/
@[instance_reducible]
def v2026ByteStoreOps : ByteStoreOps V2026ByteMem Nat AbstractByte :=
  ByteStoreOps.ofTable v2026AllocView V2026ByteMem.allocs
    (fun bm t => { bm with allocs := t })

/-- Lawfulness of `v2026ByteStoreOps` via `LawfulByteStoreOps.ofTable`
(`[propext]` only). -/
theorem v2026ByteStoreOps_lawful :
    @LawfulByteStoreOps V2026ByteMem Nat AbstractByte v2026ByteStoreOps :=
  LawfulByteStoreOps.ofTable v2026AllocView_lawful
    (fun _ _ => rfl)
    (fun bm => by cases bm; rfl)
    (fun _ _ _ => rfl)

/-- `findV2026Alloc` agrees identically with `tableFind v2026AllocView` (`[]`
zero axioms). -/
theorem findV2026Alloc_eq_tableFind (allocs : List V2026ByteAlloc)
    (aid : AllocId) :
    findV2026Alloc aid allocs = tableFind v2026AllocView aid allocs :=
  tableFind_eq_of_rec (view := v2026AllocView)
    (fun xs id => findV2026Alloc id xs)
    (fun _ => rfl)
    (fun a rest id => by
      change (if Nat.beq a.allocId id then some a else findV2026Alloc id rest) =
        match Nat.beq a.allocId id with
        | true => some a
        | false => findV2026Alloc id rest
      cases Nat.beq a.allocId id <;> rfl)
    allocs aid

/-- `replaceV2026Alloc` agrees identically with `tableReplace v2026AllocView`
(`[]` zero axioms). -/
theorem replaceV2026Alloc_eq_tableReplace (aNew : V2026ByteAlloc)
    (allocs : List V2026ByteAlloc) :
    replaceV2026Alloc aNew allocs = tableReplace v2026AllocView aNew allocs :=
  tableReplace_eq_of_rec (view := v2026AllocView) replaceV2026Alloc
    (fun _ => rfl)
    (fun aNew a rest => by
      change
        (if Nat.beq a.allocId aNew.allocId then aNew :: rest
         else a :: replaceV2026Alloc aNew rest) =
        match Nat.beq a.allocId aNew.allocId with
        | true => aNew :: rest
        | false => a :: replaceV2026Alloc aNew rest
      cases Nat.beq a.allocId aNew.allocId <;> rfl)
    aNew allocs

/-- `v2026ByteStoreOps` lens reads at arbitrary alignment `2^alignLog2` (`[]`
zero axioms): every successful `ByteSubLens.get` is reproduced by the aligned
`ByteSubGetterV2026` whenever `v2026Aligned` holds on the target allocation. -/
theorem byteSubGetterReadV2026_of_lensGet_aligned {L : ByteSubLens Nat}
    {bm : V2026ByteMem} {bs : List AbstractByte} (alignLog2 : Nat)
    (hGet :
      @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps L bm =
        some bs)
    (hAlign : ∀ a, findV2026Alloc L.addr bm.allocs = some a →
      v2026Aligned a L.offset (Nat.pow 2 alignLog2) = true) :
    byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens L alignLog2) bm =
      some bs := by
  let ⟨_, hRd⟩ :=
    @ByteSubLens.get_inv V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      L bm bs hGet
  let ⟨a, hFindT, hWr, hBound, hBs⟩ := tableRead_inv hRd
  have hFind : findV2026Alloc L.addr bm.allocs = some a := by
    rw [findV2026Alloc_eq_tableFind]
    exact hFindT
  have hLive : a.live = true := (band_true_split_v26 hWr).1
  have hIb : v2026InBounds a L.offset L.len = true :=
    (natBle_iff_le _ _).mpr hBound
  rw [byteSubGetterReadV2026_ok (ByteSubGetterV2026.ofSubLens L alignLog2) bm a
      hFind hLive hIb (hAlign a hFind), hBs]
  rfl

/-- `v2026ByteStoreOps` lens reads are strictly more restrictive than
`ByteSubGetterV2026` reads (`[]` zero axioms): every successful
`ByteSubLens.get` (which requires positive length and a live `.mut`
allocation) is reproduced by the byte-aligned getter on the same footprint
whenever the allocation's `alignBytes` is positive. The converse fails on
live `.not` (shared) allocations; see `Canaries`. -/
theorem byteSubGetterReadV2026_of_lensGet {L : ByteSubLens Nat}
    {bm : V2026ByteMem} {bs : List AbstractByte}
    (hGet :
      @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps L bm =
        some bs)
    (hAlign : ∀ a, findV2026Alloc L.addr bm.allocs = some a →
      1 ≤ a.alignBytes) :
    byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens L 0) bm =
      some bs :=
  byteSubGetterReadV2026_of_lensGet_aligned 0 hGet (fun a hF =>
    v2026Aligned_one_of_pos a L.offset (hAlign a hF))

/-- Converse lens-read bridge (`[]` zero axioms): every positive-length
`byteSubGetterReadV2026` on a `.mut` allocation yields an identical
`v2026ByteStoreOps` `ByteSubLens.get`. -/
theorem lensGet_of_byteSubGetterReadV2026 {G : ByteSubGetterV2026}
    {bm : V2026ByteMem} {bs : List AbstractByte}
    (hRead : byteSubGetterReadV2026 G bm = some bs)
    (hPos : 0 < G.size)
    (hMut : ∀ a, findV2026Alloc G.allocId bm.allocs = some a →
      a.mutability = .mut) :
    @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      G.toSubLens bm = some bs := by
  letI : ByteStoreOps V2026ByteMem Nat AbstractByte := v2026ByteStoreOps
  let ⟨a, hFind, hLive, hBound, _, hBs⟩ := byteSubGetterReadV2026_inv hRead
  have hFindT : tableFind v2026AllocView G.allocId bm.allocs = some a := by
    rw [← findV2026Alloc_eq_tableFind]
    exact hFind
  have hWr : v2026AllocView.writable a = true := by
    dsimp only [v2026AllocView, v2026AllocWritable]
    rw [hLive, hMut a hFind]
    rfl
  rw [ByteSubLens.get_of_pos bm hPos]
  change tableRead v2026AllocView bm.allocs G.allocId G.offset G.size = some bs
  rw [tableRead_of_find hFindT hWr hBound, hBs]
  rfl

/-- Computable alignment guard over `V2026ByteMem` (`0` `._unsafe_rec`), used
with `ParametricCore.ByteSubLens.{getIf, setIf}`. -/
def v2026MemAlignedAt (bm : V2026ByteMem) (aid off reqAlign : Nat) : Bool :=
  match findV2026Alloc aid bm.allocs with
  | none => false
  | some a => v2026Aligned a off reqAlign

/-- `v2026MemAlignedAt` is write-invariant across all `v2026ByteStoreOps`
writes via `ByteStoreOps.ofTable_writePreserves_find` (`[propext]` only). -/
theorem v2026ByteStoreOps_writePreserves_alignedAt (aid off reqAlign : Nat) :
    v2026ByteStoreOps.WritePreserves
      (fun bm => v2026MemAlignedAt bm aid off reqAlign) := by
  have hBase :=
    ByteStoreOps.ofTable_writePreserves_find v2026AllocView_lawful
      V2026ByteMem.allocs (fun bm t => { bm with allocs := t })
      (fun _ _ => rfl) (fun a => v2026Aligned a off reqAlign)
      (fun _ _ => rfl) aid
  have hComp := hBase.comp (fun opt => Option.getD opt false)
  intro bm bm' addr wOff bs hW
  have hEq := hComp bm bm' addr wOff bs hW
  dsimp only at hEq
  have hId : ∀ m : V2026ByteMem,
      v2026MemAlignedAt m aid off reqAlign =
        ((tableFind v2026AllocView aid m.allocs).map
          (fun a => v2026Aligned a off reqAlign)).getD false := by
    intro m
    unfold v2026MemAlignedAt
    rw [findV2026Alloc_eq_tableFind]
    cases tableFind v2026AllocView aid m.allocs <;> rfl
  dsimp only
  rw [hId bm', hId bm]
  exact hEq

private theorem listIsEmpty_false_pos_v26 {α : Type} :
    ∀ {xs : List α}, xs.isEmpty = false → 0 < xs.length
  | [], h => Bool.noConfusion h
  | _ :: _, _ => Nat.zero_lt_succ _

/-- Constructive inversion of `writeV2026Bytes` into a `v2026ByteStoreOps`
lens write plus preserved allocation metadata (`[]` zero axioms). -/
theorem writeV2026Bytes_inv_v26 {bm bm' : V2026ByteMem}
    {wPlace : V2026MemPlace} {wAlign : Nat} {newBytes : List AbstractByte}
    (hWrite : writeV2026Bytes bm wPlace wAlign newBytes = some bm') :
    0 < newBytes.length ∧
    ∃ a : V2026ByteAlloc,
      findV2026Alloc wPlace.allocId bm.allocs = some a ∧
      a.live = true ∧
      a.mutability = .mut ∧
      wPlace.offset + newBytes.length ≤ a.bytes.length ∧
      v2026Aligned a wPlace.offset wAlign = true ∧
      bm' =
        { bm with
          allocs :=
            replaceV2026Alloc
              { a with bytes := listSplice a.bytes wPlace.offset newBytes }
              bm.allocs } := by
  unfold writeV2026Bytes at hWrite
  cases hEmp : newBytes.isEmpty with
  | true =>
    rw [ite_bool_true_v26 hEmp] at hWrite
    nomatch hWrite
  | false =>
    rw [ite_bool_false_v26 hEmp] at hWrite
    cases hFind : findV2026Alloc wPlace.allocId bm.allocs with
    | none => rw [hFind] at hWrite; nomatch hWrite
    | some a =>
      rw [hFind] at hWrite
      dsimp only at hWrite
      cases hLive : a.live with
      | false =>
        rw [hLive] at hWrite
        dsimp only [Bool.not, Bool.or] at hWrite
        rw [ite_true_v26] at hWrite
        nomatch hWrite
      | true =>
        rw [hLive] at hWrite
        cases hMut : a.mutability with
        | not =>
          rw [hMut] at hWrite
          dsimp only [Bool.not, Bool.or] at hWrite
          rw [ite_true_v26] at hWrite
          nomatch hWrite
        | «mut» =>
          rw [hMut] at hWrite
          cases hIb : v2026InBounds a wPlace.offset newBytes.length with
          | false =>
            rw [hIb] at hWrite
            dsimp only [Bool.not, Bool.or] at hWrite
            rw [ite_true_v26] at hWrite
            nomatch hWrite
          | true =>
            rw [hIb] at hWrite
            cases hAl : v2026Aligned a wPlace.offset wAlign with
            | false =>
              rw [hAl] at hWrite
              dsimp only [Bool.not, Bool.or] at hWrite
              rw [ite_true_v26] at hWrite
              nomatch hWrite
            | true =>
              rw [hAl] at hWrite
              dsimp only [Bool.not, Bool.or] at hWrite
              rw [ite_false_v26] at hWrite
              injection hWrite with hEq
              refine ⟨listIsEmpty_false_pos_v26 hEmp, a, rfl, hLive, hMut,
                (natBle_iff_le _ _).mp hIb, hAl, ?_⟩
              rw [← hEq]
              cases a
              dsimp only [listSplice] at hLive hMut ⊢
              rw [hLive, hMut]

/-- Every successful `writeV2026Bytes` is a valid `ByteSubLens.set` over
`v2026ByteStoreOps` (`[propext]` only). -/
theorem writeV2026Bytes_implies_lensSet {L : ByteSubLens Nat}
    {bm bm' : V2026ByteMem} {wAlign : Nat} {newBytes : List AbstractByte}
    (hLen : newBytes.length = L.len)
    (hWrite :
      writeV2026Bytes bm ⟨L.addr, L.offset⟩ wAlign newBytes = some bm') :
    @ByteSubLens.set V2026ByteMem Nat AbstractByte v2026ByteStoreOps L bm
      newBytes = some bm' := by
  let ⟨hPos, a, hFind, hLive, hMut, hBound, _, hBm'⟩ :=
    writeV2026Bytes_inv_v26 hWrite
  have hPosL : 0 < L.len := by rw [← hLen]; exact hPos
  rw [@ByteSubLens.set_of_pos V2026ByteMem Nat AbstractByte v2026ByteStoreOps
        L bm newBytes hPosL hLen]
  have hFindT : tableFind v2026AllocView L.addr bm.allocs = some a := by
    rw [← findV2026Alloc_eq_tableFind]
    exact hFind
  have hWr : v2026AllocView.writable a = true := by
    dsimp only [v2026AllocView, v2026AllocWritable]
    rw [hLive, hMut]
    rfl
  have hTw := tableWrite_of_find hFindT hWr hBound
  have hOf :=
    ofTable_write_of (getTable := V2026ByteMem.allocs)
      (setTable := fun (m : V2026ByteMem) t => { m with allocs := t }) hTw
  rw [hOf, ← replaceV2026Alloc_eq_tableReplace]
  exact congrArg some hBm'.symm

/-- Converse bridge (`[]` zero axioms): when `v2026Aligned` holds at
`(L.addr, L.offset, wAlign)`, a successful `v2026ByteStoreOps` lens write
yields an identical `writeV2026Bytes` transition. -/
theorem lensSet_implies_writeV2026Bytes {L : ByteSubLens Nat}
    {bm bm' : V2026ByteMem} {wAlign : Nat} {newBytes : List AbstractByte}
    (hSet :
      @ByteSubLens.set V2026ByteMem Nat AbstractByte v2026ByteStoreOps L bm
        newBytes = some bm')
    (hAlign : ∀ a, findV2026Alloc L.addr bm.allocs = some a →
      v2026Aligned a L.offset wAlign = true) :
    writeV2026Bytes bm ⟨L.addr, L.offset⟩ wAlign newBytes = some bm' := by
  let ⟨hPos, hLen, hW⟩ :=
    @ByteSubLens.set_inv V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      L bm bm' newBytes hSet
  let ⟨t, hTw, hBm'⟩ := ofTable_write_inv hW
  let ⟨a, hFindT, hWr, hBound, hT⟩ := tableWrite_inv hTw
  have hFind : findV2026Alloc L.addr bm.allocs = some a := by
    rw [findV2026Alloc_eq_tableFind]
    exact hFindT
  have hWrParts := band_true_split_v26 hWr
  have hLive : a.live = true := hWrParts.1
  have hMut : a.mutability = .mut := by
    cases hm : a.mutability with
    | «mut» => rfl
    | not =>
      have hW2 := hWrParts.2
      rw [hm] at hW2
      exact Bool.noConfusion hW2
  have hNotEmp : newBytes.isEmpty = false := by
    cases hBs : newBytes with
    | nil =>
      rw [hBs] at hLen
      change 0 = L.len at hLen
      rw [← hLen] at hPos
      exact False.elim (Nat.lt_irrefl 0 hPos)
    | cons _ _ => rfl
  unfold writeV2026Bytes
  rw [ite_bool_false_v26 hNotEmp, hFind]
  dsimp only
  have hIb : v2026InBounds a L.offset newBytes.length = true :=
    (natBle_iff_le _ _).mpr hBound
  rw [hLive, hMut, hIb, hAlign a hFind]
  dsimp only [Bool.not, Bool.or]
  rw [ite_false_v26, hBm', hT, ← replaceV2026Alloc_eq_tableReplace]
  dsimp only [v2026AllocView, listSplice]
  rw [← hLive, ← hMut]

/-- Metadata preservation across `writeV2026Bytes` (`[propext]` only):
writing never creates or deletes allocations and preserves `allocId`,
`alignBytes`, `mutability`, `live`, and `bytes.length` for every allocation. -/
theorem writeV2026Bytes_preserves_meta {bm bm' : V2026ByteMem}
    {wPlace : V2026MemPlace} {wAlign : Nat} {newBytes : List AbstractByte}
    (hWrite : writeV2026Bytes bm wPlace wAlign newBytes = some bm')
    (aid : AllocId) :
    (findV2026Alloc aid bm.allocs = none →
      findV2026Alloc aid bm'.allocs = none) ∧
    (∀ a : V2026ByteAlloc, findV2026Alloc aid bm.allocs = some a →
      ∃ a' : V2026ByteAlloc,
        findV2026Alloc aid bm'.allocs = some a' ∧
        a'.allocId = a.allocId ∧
        a'.alignBytes = a.alignBytes ∧
        a'.mutability = a.mutability ∧
        a'.live = a.live ∧
        a'.bytes.length = a.bytes.length) := by
  let ⟨_, aW, hFindW, _, _, hBoundW, _, hBm'⟩ :=
    writeV2026Bytes_inv_v26 hWrite
  have hFindWT :
      tableFind v2026AllocView wPlace.allocId bm.allocs = some aW := by
    rw [← findV2026Alloc_eq_tableFind]
    exact hFindW
  have hAwId : aW.allocId = wPlace.allocId := tableFind_allocId hFindWT
  let aW' : V2026ByteAlloc :=
    { aW with bytes := listSplice aW.bytes wPlace.offset newBytes }
  have hAllocs' : bm'.allocs = tableReplace v2026AllocView aW' bm.allocs := by
    rw [hBm', replaceV2026Alloc_eq_tableReplace]
  refine ⟨?_, ?_⟩
  · intro hNone
    cases hEqId : Nat.beq aW'.allocId aid with
    | true =>
      have hSame : wPlace.allocId = aid := by
        rw [← hAwId]
        exact natEq_of_beq hEqId
      rw [← hSame, hFindW] at hNone
      nomatch hNone
    | false =>
      rw [findV2026Alloc_eq_tableFind, hAllocs',
        tableFind_replace_ne (view := v2026AllocView) (aNew := aW') hEqId,
        ← findV2026Alloc_eq_tableFind, hNone]
  · intro a hFindA
    cases hEqId : Nat.beq aW'.allocId aid with
    | false =>
      refine ⟨a, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [findV2026Alloc_eq_tableFind, hAllocs',
        tableFind_replace_ne (view := v2026AllocView) (aNew := aW') hEqId,
        ← findV2026Alloc_eq_tableFind, hFindA]
    | true =>
      have hSame : wPlace.allocId = aid := by
        rw [← hAwId]
        exact natEq_of_beq hEqId
      have hSomeEq : some aW = some a := by
        rw [← hFindW, hSame, hFindA]
      injection hSomeEq with hAEq
      subst hAEq
      have hFindW' : findV2026Alloc aid bm'.allocs = some aW' := by
        rw [findV2026Alloc_eq_tableFind, hAllocs', ← hSame, ← hAwId]
        exact tableFind_replace_same (view := v2026AllocView)
          (aOld := aW) (aNew := aW')
          (by dsimp only [v2026AllocView]; rw [hAwId]; exact hFindWT) rfl
      refine ⟨aW', hFindW', rfl, rfl, rfl, rfl, ?_⟩
      exact listSplice_length aW.bytes wPlace.offset newBytes hBoundW

/-- Unconditional disjoint-write commutation for read-only
`ByteSubGetterV2026` (`[propext]` only): reading through `G` commutes with ANY
disjoint `writeV2026Bytes`, supporting `.not` (shared), `.mut`, ZST
(`G.size = 0`), arbitrary `G.alignLog2`, and both `some` and `none` outcomes,
delegating positive-byte framing to
`RangeSpanV2026.allocBytesAtByteMem_frame_of_writeV2026Bytes_disjoint`. -/
theorem byteSubGetterReadV2026_writeV2026_disjoint
    (G : ByteSubGetterV2026) (bm bm' : V2026ByteMem)
    (wPlace : V2026MemPlace) (wAlign : Nat) (newBytes : List AbstractByte)
    (hDisj :
      RangeDisjoint ⟨wPlace.allocId, wPlace.offset, newBytes.length⟩
        G.toByteRange)
    (hWrite : writeV2026Bytes bm wPlace wAlign newBytes = some bm') :
    byteSubGetterReadV2026 G bm' = byteSubGetterReadV2026 G bm := by
  have hMeta := writeV2026Bytes_preserves_meta hWrite G.allocId
  cases hOrig : byteSubGetterReadV2026 G bm with
  | some bs =>
    let ⟨a, hFind, hLive, hBound, hAl, hBs⟩ := byteSubGetterReadV2026_inv hOrig
    have hBsLen : bs.length = G.size := by
      rw [hBs]
      exact listSlice_length a.bytes G.offset G.size hBound
    have hAt : AllocBytesAtByteMem bm G.toByteRange bs :=
      ⟨a, hFind, hLive, hBound, hBsLen, hBs.symm⟩
    have hAt' : AllocBytesAtByteMem bm' G.toByteRange bs :=
      allocBytesAtByteMem_frame_of_writeV2026Bytes_disjoint rfl hDisj hWrite hAt
    let ⟨a', hFind', _, hAlEq, _, _, _⟩ := hMeta.2 a hFind
    refine byteSubGetterReadV2026_of_allocBytesAtByteMem hAt' ?_
    intro aFound hFound
    have hEqF : some a' = some aFound := Eq.trans hFind'.symm hFound
    injection hEqF with hAeq
    rw [← hAeq]
    unfold v2026Aligned at hAl ⊢
    rw [hAlEq]
    exact hAl
  | none =>
    cases hFind : findV2026Alloc G.allocId bm.allocs with
    | none =>
      unfold byteSubGetterReadV2026 readV2026Bytes
      rw [hMeta.1 hFind]
    | some a =>
      let ⟨a', hFind', _, hAlEq, _, hLiveEq, hLenEq⟩ := hMeta.2 a hFind
      have hIbEq :
          v2026InBounds a' G.offset G.size =
            v2026InBounds a G.offset G.size := by
        unfold v2026InBounds
        rw [hLenEq]
      have hAlBoolEq :
          v2026Aligned a' G.offset (Nat.pow 2 G.alignLog2) =
            v2026Aligned a G.offset (Nat.pow 2 G.alignLog2) := by
        unfold v2026Aligned
        rw [hAlEq]
      unfold byteSubGetterReadV2026 readV2026Bytes at hOrig ⊢
      rw [hFind] at hOrig
      rw [hFind']
      dsimp only at hOrig ⊢
      rw [hLiveEq, hIbEq, hAlBoolEq]
      cases hGuard :
          (!a.live || !v2026InBounds a G.offset G.size ||
            !v2026Aligned a G.offset (Nat.pow 2 G.alignLog2)) with
      | true => rw [ite_bool_true_v26 rfl]
      | false =>
        rw [ite_bool_false_v26 hGuard] at hOrig
        nomatch hOrig

/-- Zero-sized getter reads (`size = 0`) are invariant across EVERY
`writeV2026Bytes`, even within the same allocation, because writes preserve
liveness, byte length, and alignment (`[propext]` only). -/
theorem byteSubGetterReadV2026_zst_writeV2026_inv
    (aid off alignLog2 : Nat) (bm bm' : V2026ByteMem)
    (wPlace : V2026MemPlace) (wAlign : Nat) (newBytes : List AbstractByte)
    (hWrite : writeV2026Bytes bm wPlace wAlign newBytes = some bm') :
    byteSubGetterReadV2026 ⟨aid, off, 0, alignLog2⟩ bm' =
      byteSubGetterReadV2026 ⟨aid, off, 0, alignLog2⟩ bm := by
  have hMeta := writeV2026Bytes_preserves_meta hWrite aid
  unfold byteSubGetterReadV2026 readV2026Bytes
  cases hFind : findV2026Alloc aid bm.allocs with
  | none => rw [hMeta.1 hFind]
  | some a =>
    let ⟨a', hFind', _, hAlEq, _, hLiveEq, hLenEq⟩ := hMeta.2 a hFind
    rw [hFind']
    dsimp only
    have hIbEq : v2026InBounds a' off 0 = v2026InBounds a off 0 := by
      unfold v2026InBounds
      rw [hLenEq]
    have hAlBoolEq :
        v2026Aligned a' off (Nat.pow 2 alignLog2) =
          v2026Aligned a off (Nat.pow 2 alignLog2) := by
      unfold v2026Aligned
      rw [hAlEq]
    rw [hLiveEq, hIbEq, hAlBoolEq]
    cases (!a.live || !v2026InBounds a off 0 ||
        !v2026Aligned a off (Nat.pow 2 alignLog2)) <;> rfl

/-- Connects `ParametricCore.ByteSubLens.Separated` and `LawfulByteStoreOps`
directly to `V2026ByteMem` disjoint writes (`[propext]` only): any
`writeV2026Bytes` along `L1` realizes `L1.set` on `v2026ByteStoreOps`, frames
`L2.get` via `ByteSubLens.get_set_disjoint`, and frames every
`byteSubGetterReadV2026` over `L2` at any `alignLog2`. -/
theorem byteStoreOps_v2026_disjoint_frame
    {L1 L2 : ByteSubLens Nat} (hSep : ByteSubLens.Separated L1 L2)
    {bm bm' : V2026ByteMem} {wAlign : Nat} {newBytes : List AbstractByte}
    (hLen : newBytes.length = L1.len)
    (hWrite :
      writeV2026Bytes bm ⟨L1.addr, L1.offset⟩ wAlign newBytes = some bm') :
    @ByteSubLens.set V2026ByteMem Nat AbstractByte v2026ByteStoreOps L1 bm
        newBytes = some bm' ∧
    @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps L2 bm' =
      @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps L2 bm ∧
    (∀ alignLog2 : Nat,
      byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens L2 alignLog2) bm' =
        byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens L2 alignLog2)
          bm) := by
  letI : ByteStoreOps V2026ByteMem Nat AbstractByte := v2026ByteStoreOps
  letI : LawfulByteStoreOps V2026ByteMem Nat AbstractByte :=
    v2026ByteStoreOps_lawful
  have hSet : L1.set bm newBytes = some bm' :=
    writeV2026Bytes_implies_lensSet hLen hWrite
  have hDisjStore : ByteSubLens.Disjoint V2026ByteMem L1 L2 :=
    ByteSubLens.disjoint_of_separated hSep
  have hGetFrame : L2.get bm' = L2.get bm :=
    ByteSubLens.get_set_disjoint hDisjStore hSet
  refine ⟨hSet, hGetFrame, fun alignLog2 => ?_⟩
  have hDisjRng :
      RangeDisjoint ⟨L1.addr, L1.offset, newBytes.length⟩
        (ByteSubGetterV2026.ofSubLens L2 alignLog2).toByteRange := by
    rw [hLen]
    exact hSep
  exact byteSubGetterReadV2026_writeV2026_disjoint
    (ByteSubGetterV2026.ofSubLens L2 alignLog2) bm bm' ⟨L1.addr, L1.offset⟩
    wAlign newBytes hDisjRng hWrite

/-- Disjoint-write commutation over `V2026ByteMem` via
`ParametricCore.ByteSubLens.set_set_comm_disjoint` (`[propext]` only). -/
theorem byteStoreOps_v2026_disjoint_comm
    {L1 L2 : ByteSubLens Nat} (hSep : ByteSubLens.Separated L1 L2)
    {bm bm1 bm2 : V2026ByteMem} {al1 al2 : Nat}
    {b1 b2 : List AbstractByte}
    (hLen1 : b1.length = L1.len) (hLen2 : b2.length = L2.len)
    (hW1 : writeV2026Bytes bm ⟨L1.addr, L1.offset⟩ al1 b1 = some bm1)
    (hW2 : writeV2026Bytes bm ⟨L2.addr, L2.offset⟩ al2 b2 = some bm2) :
    ∃ bm3 : V2026ByteMem,
      writeV2026Bytes bm1 ⟨L2.addr, L2.offset⟩ al2 b2 = some bm3 ∧
      writeV2026Bytes bm2 ⟨L1.addr, L1.offset⟩ al1 b1 = some bm3 := by
  letI : ByteStoreOps V2026ByteMem Nat AbstractByte := v2026ByteStoreOps
  letI : LawfulByteStoreOps V2026ByteMem Nat AbstractByte :=
    v2026ByteStoreOps_lawful
  have hS1 : L1.set bm b1 = some bm1 :=
    writeV2026Bytes_implies_lensSet hLen1 hW1
  have hS2 : L2.set bm b2 = some bm2 :=
    writeV2026Bytes_implies_lensSet hLen2 hW2
  let ⟨bm3, hS12, hS21⟩ :=
    ByteSubLens.set_set_comm_disjoint (ByteSubLens.disjoint_of_separated hSep)
      hS1 hS2
  have hAl1 : ∀ a, findV2026Alloc L1.addr bm2.allocs = some a →
      v2026Aligned a L1.offset al1 = true := by
    let ⟨_, a1, hF1, _, _, _, hA1, _⟩ := writeV2026Bytes_inv_v26 hW1
    let ⟨a1', hF1', _, hAlEq1, _, _, _⟩ :=
      (writeV2026Bytes_preserves_meta hW2 L1.addr).2 a1 hF1
    intro a hF
    have hEq : some a1' = some a := Eq.trans hF1'.symm hF
    injection hEq with hEqA
    rw [← hEqA]
    unfold v2026Aligned at hA1 ⊢
    rw [hAlEq1]
    exact hA1
  have hAl2 : ∀ a, findV2026Alloc L2.addr bm1.allocs = some a →
      v2026Aligned a L2.offset al2 = true := by
    let ⟨_, a2, hF2, _, _, _, hA2, _⟩ := writeV2026Bytes_inv_v26 hW2
    let ⟨a2', hF2', _, hAlEq2, _, _, _⟩ :=
      (writeV2026Bytes_preserves_meta hW1 L2.addr).2 a2 hF2
    intro a hF
    have hEq : some a2' = some a := Eq.trans hF2'.symm hF
    injection hEq with hEqA
    rw [← hEqA]
    unfold v2026Aligned at hA2 ⊢
    rw [hAlEq2]
    exact hA2
  exact ⟨bm3,
    lensSet_implies_writeV2026Bytes hS12 hAl2,
    lensSet_implies_writeV2026Bytes hS21 hAl1⟩

/-- Read-after-write lens law on real `V2026ByteMem` (`[propext]` only): after
any successful `writeV2026Bytes` of `newBytes` at `(aid, off)`, the getter over
exactly the written footprint returns `newBytes` at every access alignment
`2^alignLog2` that held on the target allocation before the write. Derived
from `ParametricCore.ByteSubLens.get_set` through
`writeV2026Bytes_implies_lensSet`. -/
theorem byteSubGetterReadV2026_writeV2026_self
    {bm bm' : V2026ByteMem} {aid off wAlign alignLog2 : Nat}
    {newBytes : List AbstractByte}
    (hWrite : writeV2026Bytes bm ⟨aid, off⟩ wAlign newBytes = some bm')
    (hAlign : ∀ a, findV2026Alloc aid bm.allocs = some a →
      v2026Aligned a off (Nat.pow 2 alignLog2) = true) :
    byteSubGetterReadV2026 ⟨aid, off, newBytes.length, alignLog2⟩ bm' =
      some newBytes := by
  letI : ByteStoreOps V2026ByteMem Nat AbstractByte := v2026ByteStoreOps
  letI : LawfulByteStoreOps V2026ByteMem Nat AbstractByte :=
    v2026ByteStoreOps_lawful
  have hSet :
      (⟨aid, off, newBytes.length⟩ : ByteSubLens Nat).set bm newBytes =
        some bm' :=
    writeV2026Bytes_implies_lensSet rfl hWrite
  have hGet := ByteSubLens.get_set hSet
  refine byteSubGetterReadV2026_of_lensGet_aligned alignLog2 hGet ?_
  intro a' hFind'
  let ⟨_, a, hFind, _, _, _, _, _⟩ := writeV2026Bytes_inv_v26 hWrite
  let ⟨a2, hFind2, _, hAlEq, _, _, _⟩ :=
    (writeV2026Bytes_preserves_meta hWrite aid).2 a hFind
  have hEq : some a2 = some a' := Eq.trans hFind2.symm hFind'
  injection hEq with hA
  rw [← hA]
  have hA0 := hAlign a hFind
  unfold v2026Aligned at hA0 ⊢
  rw [hAlEq]
  exact hA0

/-- Read-after-write at any power-of-two alignment `2^alignLog2` bounded by the
write's alignment `2^writeAlignLog2` (`[propext]` only), discharging the
alignment precondition automatically via `v2026Aligned_mono_le`. -/
theorem byteSubGetterReadV2026_writeV2026_self_of_le
    {bm bm' : V2026ByteMem} {aid off writeAlignLog2 alignLog2 : Nat}
    {newBytes : List AbstractByte}
    (hWrite :
      writeV2026Bytes bm ⟨aid, off⟩ (Nat.pow 2 writeAlignLog2) newBytes =
        some bm')
    (hLe : alignLog2 ≤ writeAlignLog2) :
    byteSubGetterReadV2026 ⟨aid, off, newBytes.length, alignLog2⟩ bm' =
      some newBytes := by
  refine byteSubGetterReadV2026_writeV2026_self hWrite ?_
  let ⟨_, a0, hFind0, _, _, _, hAl0, _⟩ := writeV2026Bytes_inv_v26 hWrite
  intro a hFind
  have hEq : some a0 = some a := Eq.trans hFind0.symm hFind
  injection hEq with hA
  rw [← hA]
  exact v2026Aligned_mono_le a0 off hLe hAl0

/-- Read-after-write for every aligned sub-window of the written footprint
(`[propext]` only): reading `[off + subOff, off + subOff + subLen)` at any
`subAlignLog2` compatible with `symbolicOffsetAlignOk` returns exactly the
corresponding slice of `newBytes`. -/
theorem byteSubGetterReadV2026_writeV2026_sub
    {bm bm' : V2026ByteMem} {aid off wAlign alignLog2 : Nat}
    {newBytes : List AbstractByte}
    (hWrite : writeV2026Bytes bm ⟨aid, off⟩ wAlign newBytes = some bm')
    (hAlign : ∀ a, findV2026Alloc aid bm.allocs = some a →
      v2026Aligned a off (Nat.pow 2 alignLog2) = true)
    (subOff subLen subAlignLog2 : Nat)
    (hSub : subOff + subLen ≤ newBytes.length)
    (hSym : symbolicOffsetAlignOk alignLog2 subOff subAlignLog2 = true) :
    byteSubGetterReadV2026 ⟨aid, off + subOff, subLen, subAlignLog2⟩ bm' =
      some ((newBytes.drop subOff).take subLen) :=
  byteSubGetterReadV2026_subslice_of_read bm'
    ⟨aid, off, newBytes.length, alignLog2⟩ subOff subLen subAlignLog2
    newBytes (byteSubGetterReadV2026_writeV2026_self hWrite hAlign) hSub hSym

private theorem replicate_drop_take_one_v26 {α : Type} (x : α) :
    ∀ (n k : Nat), k < n → ((List.replicate n x).drop k).take 1 = [x]
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, h =>
    replicate_drop_take_one_v26 x n k (Nat.lt_of_succ_lt_succ h)

/-- Positive alignment bytes follow from any successful `v2026Aligned` check
(`[]` zero axioms). -/
theorem one_le_alignBytes_of_v2026Aligned {a : V2026ByteAlloc}
    {off reqAlign : Nat} (hAl : v2026Aligned a off reqAlign = true) :
    1 ≤ a.alignBytes := by
  have hAl1 : v2026Aligned a off (Nat.pow 2 0) = true :=
    v2026Aligned_mono_dvd a off (pow2_pos 0) (isDvd_one_left reqAlign) hAl
  unfold v2026Aligned at hAl1
  rw [ite_bool_false_v26 (natBeq_zero_false_of_pos_v26 (pow2_pos 0))] at hAl1
  exact (natBle_iff_le 1 a.alignBytes).mp (band_true_split_v26 hAl1).1

private theorem writeV2026Bytes_isSome_of_live_mut
    {bm : V2026ByteMem} {a : V2026ByteAlloc} {aid off wAlign : Nat}
    {newBytes : List AbstractByte}
    (hFind : findV2026Alloc aid bm.allocs = some a)
    (hLive : a.live = true) (hMut : a.mutability = .mut)
    (hPos : 0 < newBytes.length)
    (hBound : off + newBytes.length ≤ a.bytes.length)
    (hAl : v2026Aligned a off wAlign = true) :
    ∃ bm' : V2026ByteMem,
      writeV2026Bytes bm ⟨aid, off⟩ wAlign newBytes = some bm' := by
  have hNotEmp : newBytes.isEmpty = false := by
    cases hBs : newBytes with
    | nil =>
      rw [hBs] at hPos
      exact False.elim (Nat.lt_irrefl 0 hPos)
    | cons _ _ => rfl
  have hIb : v2026InBounds a off newBytes.length = true :=
    (natBle_iff_le _ _).mpr hBound
  unfold writeV2026Bytes
  rw [ite_bool_false_v26 hNotEmp]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hLive, hMut, hIb, hAl]
  dsimp only [Bool.not, Bool.or]
  rw [ite_false_v26]
  exact ⟨_, rfl⟩

/-- Parameterized real-memory aliasing of padded `DstSplitAt` halves at
arbitrary right-half alignment `2^rightAlignLog2` (`[propext]` only): on ANY
live `.mut` `V2026ByteMem` allocation holding the whole DST at `baseOff`, when
the right slice is non-empty, aligned to `2^rightAlignLog2`, and overlapped by
positive left-prefix trailing padding, some left-width write succeeds and
changes the right half's `rightAlignLog2`-aligned getter read. -/
theorem dstSplitAt_padded_halves_alias_at_align_v2026 {s : TrailingSliceSpec}
    (hs : ValidTrailingSliceSpec s) {totalElems l_len : Nat}
    (hLen : l_len ≤ totalElems)
    (bm : V2026ByteMem) (a : V2026ByteAlloc)
    (allocId baseOff wAlign rightAlignLog2 : Nat)
    (hFind : findV2026Alloc allocId bm.allocs = some a)
    (hLive : a.live = true) (hMut : a.mutability = .mut)
    (hFit : baseOff + evalTrailingSliceSize s totalElems ≤ a.bytes.length)
    (hAl : v2026Aligned a baseOff wAlign = true)
    (hRightAl :
      v2026Aligned a (baseOff + splitAtSuffixOffset s l_len)
        (Nat.pow 2 rightAlignLog2) = true)
    (hSufPos : 0 < splitAtSuffixExtent s totalElems l_len)
    (hPadPos : 0 < paddingForElems s l_len) :
    ∃ (newBytes : List AbstractByte) (bm' : V2026ByteMem),
      newBytes.length = splitAtPrefixExtent s l_len ∧
      writeV2026Bytes bm ⟨allocId, baseOff⟩ wAlign newBytes = some bm' ∧
      byteSubGetterReadV2026
          (ByteSubGetterV2026.ofSubLens
            (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
              (splitAtSuffixExtent s totalElems l_len)) rightAlignLog2) bm' ≠
        byteSubGetterReadV2026
          (ByteSubGetterV2026.ofSubLens
            (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
              (splitAtSuffixExtent s totalElems l_len)) rightAlignLog2) bm := by
  have hDecomp :
      splitAtSuffixOffset s l_len + paddingForElems s l_len =
        splitAtPrefixExtent s l_len :=
    evalTrailingSliceSize_sub_add_cancel s hs l_len
  have hOLtP : splitAtSuffixOffset s l_len < splitAtPrefixExtent s l_len := by
    rw [← hDecomp]
    exact Nat.lt_add_of_pos_right hPadPos
  have hAlPos : 1 ≤ a.alignBytes := one_le_alignBytes_of_v2026Aligned hAl
  have hSufFit :
      splitAtSuffixOffset s l_len + splitAtSuffixExtent s totalElems l_len ≤
        evalTrailingSliceSize s totalElems :=
    splitAt_suffix_fits_total s hs hLen
  have hPreFit :
      splitAtPrefixExtent s l_len ≤ evalTrailingSliceSize s totalElems :=
    splitAt_prefix_fits_total s hLen
  have hRightBound :
      baseOff + splitAtSuffixOffset s l_len +
          splitAtSuffixExtent s totalElems l_len ≤ a.bytes.length := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hSufFit baseOff) hFit
  have hRead :=
    byteSubGetterReadV2026_ok
      (ByteSubGetterV2026.ofSubLens
        (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
          (splitAtSuffixExtent s totalElems l_len)) rightAlignLog2) bm a hFind
      hLive ((natBle_iff_le _ _).mpr hRightBound) hRightAl
  dsimp only [ByteSubGetterV2026.ofSubLens, mkFieldSubLensV2026] at hRead
  have hRsLen :
      ((a.bytes.drop (baseOff + splitAtSuffixOffset s l_len)).take
        (splitAtSuffixExtent s totalElems l_len)).length =
        splitAtSuffixExtent s totalElems l_len :=
    listSlice_length a.bytes _ _ hRightBound
  revert hRead hRsLen
  generalize
    (a.bytes.drop (baseOff + splitAtSuffixOffset s l_len)).take
      (splitAtSuffixExtent s totalElems l_len) = rs
  intro hRead hRsLen
  cases rs with
  | nil =>
    rw [← hRsLen] at hSufPos
    exact False.elim (Nat.lt_irrefl 0 hSufPos)
  | cons r0 rt =>
    let f : AbstractByte :=
      match r0 with
      | .uninit => .init (UInt8.ofNat 0) none
      | .init _ _ => .uninit
    have hFne : f ≠ r0 := by
      cases r0 with
      | uninit => intro h; injection h
      | init _ _ => intro h; injection h
    let newBytes := List.replicate (splitAtPrefixExtent s l_len) f
    have hNbLen : newBytes.length = splitAtPrefixExtent s l_len :=
      List.length_replicate
    have hNbPos : 0 < newBytes.length := by
      rw [hNbLen]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) hOLtP
    have hPreBound : baseOff + newBytes.length ≤ a.bytes.length := by
      rw [hNbLen]
      exact Nat.le_trans (Nat.add_le_add_left hPreFit baseOff) hFit
    let ⟨bm', hW⟩ :=
      writeV2026Bytes_isSome_of_live_mut hFind hLive hMut hNbPos hPreBound hAl
    refine ⟨newBytes, bm', hNbLen, hW, ?_⟩
    intro hEq
    have hAl0 : ∀ a', findV2026Alloc allocId bm.allocs = some a' →
        v2026Aligned a' baseOff (Nat.pow 2 0) = true := by
      intro a' hF'
      have hSame : some a = some a' := Eq.trans hFind.symm hF'
      injection hSame with hA
      rw [← hA]
      exact v2026Aligned_one_of_pos a baseOff hAlPos
    have hWin :=
      byteSubGetterReadV2026_writeV2026_sub hW hAl0
        (splitAtSuffixOffset s l_len) 1 0
        (by rw [hNbLen]; exact hOLtP)
        (ptrCastOffsetAligned_byte_target 0 (splitAtSuffixOffset s l_len))
    rw [replicate_drop_take_one_v26 f _ _ hOLtP] at hWin
    have hRight' := Eq.trans hEq hRead
    have hSub :=
      byteSubGetterReadV2026_subslice_unaligned_of_read bm'
        (ByteSubGetterV2026.ofSubLens
          (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
            (splitAtSuffixExtent s totalElems l_len)) rightAlignLog2)
        0 1 (r0 :: rt) hRight'
        (by
          show 0 + 1 ≤ splitAtSuffixExtent s totalElems l_len
          rw [Nat.zero_add]
          exact hSufPos)
    have hSub' :
        byteSubGetterReadV2026
            ⟨allocId, baseOff + splitAtSuffixOffset s l_len, 1, 0⟩ bm' =
          some [r0] := by
      have h0 := hSub
      dsimp only [ByteSubGetterV2026.ofSubLens, mkFieldSubLensV2026] at h0
      rw [Nat.add_zero] at h0
      exact h0
    have hFin : some [f] = some [r0] := Eq.trans hWin.symm hSub'
    injection hFin with hL
    injection hL with hHead
    exact hFne hHead

/-- Real-memory aliasing of padded `DstSplitAt` halves at byte alignment
(`[propext]` only): on ANY live `.mut` `V2026ByteMem` allocation holding the
whole DST at `baseOff`, some left-width write changes the byte-aligned read of
the non-empty right half whenever `paddingForElems s l_len > 0`. -/
theorem dstSplitAt_padded_halves_alias_v2026 {s : TrailingSliceSpec}
    (hs : ValidTrailingSliceSpec s) {totalElems l_len : Nat}
    (hLen : l_len ≤ totalElems)
    (bm : V2026ByteMem) (a : V2026ByteAlloc) (allocId baseOff wAlign : Nat)
    (hFind : findV2026Alloc allocId bm.allocs = some a)
    (hLive : a.live = true) (hMut : a.mutability = .mut)
    (hFit : baseOff + evalTrailingSliceSize s totalElems ≤ a.bytes.length)
    (hAl : v2026Aligned a baseOff wAlign = true)
    (hSufPos : 0 < splitAtSuffixExtent s totalElems l_len)
    (hPadPos : 0 < paddingForElems s l_len) :
    ∃ (newBytes : List AbstractByte) (bm' : V2026ByteMem),
      newBytes.length = splitAtPrefixExtent s l_len ∧
      writeV2026Bytes bm ⟨allocId, baseOff⟩ wAlign newBytes = some bm' ∧
      byteSubGetterReadV2026
          (ByteSubGetterV2026.ofSubLens
            (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
              (splitAtSuffixExtent s totalElems l_len)) 0) bm' ≠
        byteSubGetterReadV2026
          (ByteSubGetterV2026.ofSubLens
            (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
              (splitAtSuffixExtent s totalElems l_len)) 0) bm :=
  dstSplitAt_padded_halves_alias_at_align_v2026 hs hLen bm a allocId baseOff
    wAlign 0 hFind hLive hMut hFit hAl
    (v2026Aligned_one_of_pos a _ (one_le_alignBytes_of_v2026Aligned hAl))
    hSufPos hPadPos

/-- Real-memory aliasing of padded `DstSplitAt` halves at full element
alignment `2^elemAlignLog2` (`[propext]` only): directly covers aligned
`&mut [T]` trailing slices (`align_of::<T>() = 2^elemAlignLog2`). -/
theorem dstSplitAt_padded_halves_alias_elemAlign_v2026 {s : TrailingSliceSpec}
    (hs : ValidTrailingSliceSpec s) {elemAlignLog2 totalElems l_len : Nat}
    (hLen : l_len ≤ totalElems)
    (hOffAl : IsDvd (Nat.pow 2 elemAlignLog2) s.offset)
    (hStrAl : IsDvd (Nat.pow 2 elemAlignLog2) s.elemSize)
    (hAlBnd : elemAlignLog2 ≤ s.outerAlignLog2)
    (bm : V2026ByteMem) (a : V2026ByteAlloc) (allocId baseOff : Nat)
    (hFind : findV2026Alloc allocId bm.allocs = some a)
    (hLive : a.live = true) (hMut : a.mutability = .mut)
    (hFit : baseOff + evalTrailingSliceSize s totalElems ≤ a.bytes.length)
    (hBase : v2026Aligned a baseOff (Nat.pow 2 s.outerAlignLog2) = true)
    (hSufPos : 0 < splitAtSuffixExtent s totalElems l_len)
    (hPadPos : 0 < paddingForElems s l_len) :
    ∃ (newBytes : List AbstractByte) (bm' : V2026ByteMem),
      newBytes.length = splitAtPrefixExtent s l_len ∧
      writeV2026Bytes bm ⟨allocId, baseOff⟩ (Nat.pow 2 s.outerAlignLog2)
        newBytes = some bm' ∧
      byteSubGetterReadV2026
          (ByteSubGetterV2026.ofSubLens
            (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
              (splitAtSuffixExtent s totalElems l_len)) elemAlignLog2) bm' ≠
        byteSubGetterReadV2026
          (ByteSubGetterV2026.ofSubLens
            (mkFieldSubLensV2026 allocId baseOff (splitAtSuffixOffset s l_len)
              (splitAtSuffixExtent s totalElems l_len)) elemAlignLog2) bm :=
  dstSplitAt_padded_halves_alias_at_align_v2026 hs hLen bm a allocId baseOff
    (Nat.pow 2 s.outerAlignLog2) elemAlignLog2 hFind hLive hMut hFit hBase
    (subobject_v2026Aligned_of_dvd a baseOff (splitAtSuffixOffset s l_len)
      s.outerAlignLog2 elemAlignLog2 hBase hAlBnd
      (splitAt_suffix_offset_aligned s elemAlignLog2 l_len hOffAl hStrAl))
    hSufPos hPadPos

/-- Real-memory write-write non-commutativity of padded `DstSplitAt` halves
(`[propext]` only): refutes `byteStoreOps_v2026_disjoint_comm` whenever a
non-empty right slice is overlapped by positive left-prefix padding—there exist
left-width and right-width writes that both succeed in both orders yet leave
distinct `V2026ByteMem` states (`bmLR ≠ bmRL`). -/
theorem dstSplitAt_padded_halves_writes_noncomm_v2026 {s : TrailingSliceSpec}
    (hs : ValidTrailingSliceSpec s) {totalElems l_len : Nat}
    (hLen : l_len ≤ totalElems)
    (bm : V2026ByteMem) (a : V2026ByteAlloc)
    (allocId baseOff wAlignL wAlignR : Nat)
    (hFind : findV2026Alloc allocId bm.allocs = some a)
    (hLive : a.live = true) (hMut : a.mutability = .mut)
    (hFit : baseOff + evalTrailingSliceSize s totalElems ≤ a.bytes.length)
    (hAlL : v2026Aligned a baseOff wAlignL = true)
    (hAlR :
      v2026Aligned a (baseOff + splitAtSuffixOffset s l_len) wAlignR = true)
    (hSufPos : 0 < splitAtSuffixExtent s totalElems l_len)
    (hPadPos : 0 < paddingForElems s l_len) :
    ∃ (bL bR : List AbstractByte) (bmL bmR bmLR bmRL : V2026ByteMem),
      bL.length = splitAtPrefixExtent s l_len ∧
      bR.length = splitAtSuffixExtent s totalElems l_len ∧
      writeV2026Bytes bm ⟨allocId, baseOff⟩ wAlignL bL = some bmL ∧
      writeV2026Bytes bmL ⟨allocId, baseOff + splitAtSuffixOffset s l_len⟩
        wAlignR bR = some bmLR ∧
      writeV2026Bytes bm ⟨allocId, baseOff + splitAtSuffixOffset s l_len⟩
        wAlignR bR = some bmR ∧
      writeV2026Bytes bmR ⟨allocId, baseOff⟩ wAlignL bL = some bmRL ∧
      bmLR ≠ bmRL := by
  have hDecomp :
      splitAtSuffixOffset s l_len + paddingForElems s l_len =
        splitAtPrefixExtent s l_len :=
    evalTrailingSliceSize_sub_add_cancel s hs l_len
  have hOLtP : splitAtSuffixOffset s l_len < splitAtPrefixExtent s l_len := by
    rw [← hDecomp]
    exact Nat.lt_add_of_pos_right hPadPos
  have hAlPos : 1 ≤ a.alignBytes := one_le_alignBytes_of_v2026Aligned hAlL
  let bL : List AbstractByte :=
    List.replicate (splitAtPrefixExtent s l_len) (.init (UInt8.ofNat 0) none)
  let bR : List AbstractByte :=
    List.replicate (splitAtSuffixExtent s totalElems l_len) .uninit
  have hLenL : bL.length = splitAtPrefixExtent s l_len := List.length_replicate
  have hLenR : bR.length = splitAtSuffixExtent s totalElems l_len :=
    List.length_replicate
  have hPosL : 0 < bL.length := by
    rw [hLenL]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hOLtP
  have hPosR : 0 < bR.length := by
    rw [hLenR]
    exact hSufPos
  have hBoundL : baseOff + bL.length ≤ a.bytes.length := by
    rw [hLenL]
    exact Nat.le_trans
      (Nat.add_le_add_left (splitAt_prefix_fits_total s hLen) baseOff) hFit
  have hBoundR :
      baseOff + splitAtSuffixOffset s l_len + bR.length ≤ a.bytes.length := by
    rw [hLenR, Nat.add_assoc]
    exact Nat.le_trans
      (Nat.add_le_add_left (splitAt_suffix_fits_total s hs hLen) baseOff) hFit
  let ⟨bmL, hWL⟩ :=
    writeV2026Bytes_isSome_of_live_mut hFind hLive hMut hPosL hBoundL hAlL
  let ⟨bmR, hWR⟩ :=
    writeV2026Bytes_isSome_of_live_mut hFind hLive hMut hPosR hBoundR hAlR
  let ⟨aL, hFindL, _, hAlEqL, hMutEqL, hLiveEqL, hLenEqL⟩ :=
    (writeV2026Bytes_preserves_meta hWL allocId).2 a hFind
  let ⟨aR, hFindR, _, hAlEqR, hMutEqR, hLiveEqR, hLenEqR⟩ :=
    (writeV2026Bytes_preserves_meta hWR allocId).2 a hFind
  have hAlR_L :
      v2026Aligned aL (baseOff + splitAtSuffixOffset s l_len) wAlignR =
        true := by
    unfold v2026Aligned at hAlR ⊢
    rw [hAlEqL]
    exact hAlR
  have hAlL_R : v2026Aligned aR baseOff wAlignL = true := by
    unfold v2026Aligned at hAlL ⊢
    rw [hAlEqR]
    exact hAlL
  let ⟨bmLR, hWLR⟩ :=
    writeV2026Bytes_isSome_of_live_mut hFindL (Eq.trans hLiveEqL hLive)
      (Eq.trans hMutEqL hMut) hPosR (by rw [hLenEqL]; exact hBoundR) hAlR_L
  let ⟨bmRL, hWRL⟩ :=
    writeV2026Bytes_isSome_of_live_mut hFindR (Eq.trans hLiveEqR hLive)
      (Eq.trans hMutEqR hMut) hPosL (by rw [hLenEqR]; exact hBoundL) hAlL_R
  refine ⟨bL, bR, bmL, bmR, bmLR, bmRL, hLenL, hLenR, hWL, hWLR, hWR, hWRL, ?_⟩
  intro hEqMem
  have hAl0L : ∀ a', findV2026Alloc allocId bmL.allocs = some a' →
      v2026Aligned a' (baseOff + splitAtSuffixOffset s l_len) (Nat.pow 2 0) =
        true := by
    intro a' hF'
    have hSame : some aL = some a' := Eq.trans hFindL.symm hF'
    injection hSame with hA
    rw [← hA]
    exact v2026Aligned_one_of_pos aL _ (by rw [hAlEqL]; exact hAlPos)
  have hAl0R : ∀ a', findV2026Alloc allocId bmR.allocs = some a' →
      v2026Aligned a' baseOff (Nat.pow 2 0) = true := by
    intro a' hF'
    have hSame : some aR = some a' := Eq.trans hFindR.symm hF'
    injection hSame with hA
    rw [← hA]
    exact v2026Aligned_one_of_pos aR _ (by rw [hAlEqR]; exact hAlPos)
  have hReadLR :=
    byteSubGetterReadV2026_writeV2026_sub hWLR hAl0L 0 1 0
      (by rw [Nat.zero_add]; exact hPosR)
      (ptrCastOffsetAligned_byte_target 0 0)
  dsimp only [bR] at hReadLR
  rw [Nat.add_zero,
    replicate_drop_take_one_v26 AbstractByte.uninit _ 0 hSufPos] at hReadLR
  have hReadRL :=
    byteSubGetterReadV2026_writeV2026_sub hWRL hAl0R
      (splitAtSuffixOffset s l_len) 1 0
      (by rw [hLenL]; exact hOLtP)
      (ptrCastOffsetAligned_byte_target 0 (splitAtSuffixOffset s l_len))
  dsimp only [bL] at hReadRL
  rw [replicate_drop_take_one_v26
    (AbstractByte.init (UInt8.ofNat 0) none) _ _ hOLtP] at hReadRL
  rw [hEqMem] at hReadLR
  have hBad : some [AbstractByte.uninit] =
      some [AbstractByte.init (UInt8.ofNat 0) none] :=
    Eq.trans hReadLR.symm hReadRL
  injection hBad with hList
  injection hList with hHead
  injection hHead

/-- Constructive inversion of a successful `deallocateV2026Stack` (`[]` zero
axioms): the place is at offset `0` of a live `.mut` allocation, which is
replaced by its `live := false` copy. -/
theorem deallocateV2026Stack_inv_v26 {bm bm' : V2026ByteMem}
    {place : V2026MemPlace}
    (hDealloc : deallocateV2026Stack bm place = some bm') :
    place.offset = 0 ∧
    ∃ a : V2026ByteAlloc,
      findV2026Alloc place.allocId bm.allocs = some a ∧
      a.live = true ∧
      a.mutability = .mut ∧
      bm' =
        { bm with
          allocs := replaceV2026Alloc { a with live := false } bm.allocs } := by
  unfold deallocateV2026Stack at hDealloc
  cases hOff : (place.offset != 0) with
  | true =>
    rw [ite_bool_true_v26 hOff] at hDealloc
    nomatch hDealloc
  | false =>
    rw [ite_bool_false_v26 hOff] at hDealloc
    have hOff0 : place.offset = 0 := by
      cases hO : place.offset with
      | zero => rfl
      | succ k =>
        rw [hO] at hOff
        nomatch hOff
    cases hFind : findV2026Alloc place.allocId bm.allocs with
    | none => rw [hFind] at hDealloc; nomatch hDealloc
    | some a =>
      rw [hFind] at hDealloc
      dsimp only at hDealloc
      cases hLive : a.live with
      | false =>
        rw [hLive] at hDealloc
        dsimp only [Bool.not, Bool.or] at hDealloc
        rw [ite_true_v26] at hDealloc
        nomatch hDealloc
      | true =>
        rw [hLive] at hDealloc
        cases hMut : a.mutability with
        | not =>
          rw [hMut] at hDealloc
          dsimp only [Bool.not, Bool.or] at hDealloc
          rw [ite_true_v26] at hDealloc
          nomatch hDealloc
        | «mut» =>
          rw [hMut] at hDealloc
          dsimp only [Bool.not, Bool.or] at hDealloc
          rw [ite_false_v26] at hDealloc
          injection hDealloc with hEq
          refine ⟨hOff0, a, rfl, hLive, hMut, ?_⟩
          rw [← hEq]
          cases a
          dsimp only at hMut ⊢
          rw [hMut]

private theorem findV2026Alloc_deallocate_self
    {bm bm' : V2026ByteMem} {place : V2026MemPlace}
    (hDealloc : deallocateV2026Stack bm place = some bm') :
    ∃ a : V2026ByteAlloc,
      findV2026Alloc place.allocId bm'.allocs =
        some { a with live := false } := by
  let ⟨_, a, hFind, _, _, hBm'⟩ := deallocateV2026Stack_inv_v26 hDealloc
  have hFindT : tableFind v2026AllocView place.allocId bm.allocs = some a := by
    rw [← findV2026Alloc_eq_tableFind]
    exact hFind
  have hAId : a.allocId = place.allocId := tableFind_allocId hFindT
  refine ⟨a, ?_⟩
  rw [hBm', findV2026Alloc_eq_tableFind, replaceV2026Alloc_eq_tableReplace,
    ← hAId]
  exact tableFind_replace_same (view := v2026AllocView)
    (aOld := a) (aNew := { a with live := false })
    (by dsimp only [v2026AllocView]; rw [hAId]; exact hFindT) rfl

/-- Use-after-free rejection (`[propext]` only): after a successful
`deallocateV2026Stack`, EVERY `ByteSubGetterV2026` on the freed allocation
fails closed with `none`, at every offset, size (including ZST `size = 0`),
and alignment. -/
theorem byteSubGetterReadV2026_deallocateV2026Stack_self
    {bm bm' : V2026ByteMem} {place : V2026MemPlace}
    (hDealloc : deallocateV2026Stack bm place = some bm')
    (off size alignLog2 : Nat) :
    byteSubGetterReadV2026 ⟨place.allocId, off, size, alignLog2⟩ bm' =
      none := by
  let ⟨_, hFind'⟩ := findV2026Alloc_deallocate_self hDealloc
  unfold byteSubGetterReadV2026 readV2026Bytes
  rw [hFind']
  rfl

/-- Write-after-free rejection (`[propext]` only): after a successful
`deallocateV2026Stack`, EVERY `writeV2026Bytes` on the freed allocation fails
closed with `none` at every offset, alignment, and payload. -/
theorem writeV2026Bytes_deallocateV2026Stack_self
    {bm bm' : V2026ByteMem} {place : V2026MemPlace}
    (hDealloc : deallocateV2026Stack bm place = some bm')
    (off wAlign : Nat) (newBytes : List AbstractByte) :
    writeV2026Bytes bm' ⟨place.allocId, off⟩ wAlign newBytes = none := by
  let ⟨_, hFind'⟩ := findV2026Alloc_deallocate_self hDealloc
  unfold writeV2026Bytes
  cases newBytes.isEmpty with
  | true => rfl
  | false =>
    rw [ite_false_v26, hFind']
    rfl

/-- Double-free rejection (`[propext]` only): after a successful
`deallocateV2026Stack`, any subsequent `deallocateV2026Stack` targeting the
same allocation fails closed with `none` at every offset. -/
theorem deallocateV2026Stack_double_free_none
    {bm bm' : V2026ByteMem} {place : V2026MemPlace}
    (hDealloc : deallocateV2026Stack bm place = some bm')
    (off : Nat) :
    deallocateV2026Stack bm' ⟨place.allocId, off⟩ = none := by
  let ⟨_, hFind'⟩ := findV2026Alloc_deallocate_self hDealloc
  unfold deallocateV2026Stack
  cases (off != 0) with
  | true => rfl
  | false =>
    rw [ite_false_v26, hFind']
    rfl

/-- Immutable-free rejection (`[]` zero axioms): `deallocateV2026Stack` fails
closed with `none` on any `.not` (shared/immutable) allocation. -/
theorem deallocateV2026Stack_none_of_not_mut
    {bm : V2026ByteMem} {place : V2026MemPlace} {a : V2026ByteAlloc}
    (hFind : findV2026Alloc place.allocId bm.allocs = some a)
    (hNotMut : a.mutability = .not) :
    deallocateV2026Stack bm place = none := by
  unfold deallocateV2026Stack
  cases (place.offset != 0) with
  | true => rfl
  | false =>
    rw [ite_false_v26, hFind]
    dsimp only
    rw [hNotMut]
    cases a.live <;> rfl

/-- Interior-pointer free rejection (`[]` zero axioms): `deallocateV2026Stack`
fails closed with `none` whenever `place.offset ≠ 0`. -/
theorem deallocateV2026Stack_none_of_nonzero_offset
    (bm : V2026ByteMem) (place : V2026MemPlace) (hNe : place.offset ≠ 0) :
    deallocateV2026Stack bm place = none := by
  cases hO : place.offset with
  | zero => exact False.elim (hNe hO)
  | succ _ =>
    unfold deallocateV2026Stack
    rw [hO]
    rfl

/-- Stack allocation/deallocation lifecycle (`[propext]` only): any fresh
`allocV2026Stack` buffer (under `v2026AllocIdsLt`) can be deallocated cleanly
at its returned base place, marking its appended entry `live := false`. -/
theorem deallocateV2026Stack_allocV2026Stack_fresh
    (bm : V2026ByteMem) (size alignBytes : Nat)
    (hFresh : v2026AllocIdsLt bm.allocs bm.nextAllocId = true) :
    let res := allocV2026Stack bm size alignBytes
    let deadAlloc : V2026ByteAlloc :=
      { allocId := bm.nextAllocId
        alignBytes := alignBytes
        mutability := .mut
        bytes := List.replicate size .uninit
        live := false }
    deallocateV2026Stack res.2 res.1 =
      some { nextAllocId := bm.nextAllocId + 1
             allocs := bm.allocs ++ [deadAlloc] } := by
  let liveAlloc : V2026ByteAlloc :=
    { allocId := bm.nextAllocId
      alignBytes := alignBytes
      mutability := .mut
      bytes := List.replicate size .uninit
      live := true }
  let deadAlloc : V2026ByteAlloc := { liveAlloc with live := false }
  have hFindNew :
      findV2026Alloc bm.nextAllocId (bm.allocs ++ [liveAlloc]) =
        some liveAlloc :=
    findV2026Alloc_append_lt bm.allocs liveAlloc hFresh
  have hRepl :
      replaceV2026Alloc deadAlloc (bm.allocs ++ [liveAlloc]) =
        bm.allocs ++ [deadAlloc] :=
    replaceV2026Alloc_append_lt bm.allocs liveAlloc deadAlloc hFresh rfl
  unfold allocV2026Stack deallocateV2026Stack
  dsimp only
  change
    (match findV2026Alloc bm.nextAllocId (bm.allocs ++ [liveAlloc]) with
      | none => none
      | some a =>
        let isMut : Bool :=
          match a.mutability with
          | .mut => true
          | .not => false
        if !a.live || !isMut then none
        else
          some
            ({ nextAllocId := bm.nextAllocId + 1
               allocs :=
                 replaceV2026Alloc { a with live := false }
                   (bm.allocs ++ [liveAlloc]) } : V2026ByteMem)) = _
  rw [hFindNew]
  dsimp only
  change
    some
      ({ nextAllocId := bm.nextAllocId + 1
         allocs := replaceV2026Alloc deadAlloc (bm.allocs ++ [liveAlloc]) } :
        V2026ByteMem) = _
  rw [hRepl]

/-- Deallocation frame (`[]` zero axioms): freeing one allocation leaves
every `ByteSubGetterV2026` read on any OTHER allocation unchanged. -/
theorem byteSubGetterReadV2026_deallocateV2026Stack_other
    {bm bm' : V2026ByteMem} {place : V2026MemPlace}
    (hDealloc : deallocateV2026Stack bm place = some bm')
    (G : ByteSubGetterV2026) (hNe : G.allocId ≠ place.allocId) :
    byteSubGetterReadV2026 G bm' = byteSubGetterReadV2026 G bm := by
  let ⟨_, a, hFind, _, _, hBm'⟩ := deallocateV2026Stack_inv_v26 hDealloc
  have hFindT : tableFind v2026AllocView place.allocId bm.allocs = some a := by
    rw [← findV2026Alloc_eq_tableFind]
    exact hFind
  have hAId : a.allocId = place.allocId := tableFind_allocId hFindT
  have hNeB : Nat.beq a.allocId G.allocId = false :=
    natBeq_false_of_ne_v26 (fun hEq => hNe (Eq.trans hEq.symm hAId))
  have hFind' :
      findV2026Alloc G.allocId bm'.allocs =
        findV2026Alloc G.allocId bm.allocs := by
    rw [hBm', findV2026Alloc_eq_tableFind, findV2026Alloc_eq_tableFind,
      replaceV2026Alloc_eq_tableReplace]
    exact tableFind_replace_ne (view := v2026AllocView)
      (aNew := { a with live := false }) hNeB
  unfold byteSubGetterReadV2026 readV2026Bytes
  rw [hFind']

/-- Exact guarded-lens write equivalence (`[propext]` only): for any lens `L`
(including ZST `L.len = 0`) and matching byte payload `newBytes.length = L.len`,
`ParametricCore.ByteSubLens.setIf` guarded by `v2026MemAlignedAt` equals
`SpatialMemV2026.writeV2026Bytes` identically across both `some` and `none`
outcomes. -/
theorem lensSetIf_eq_writeV2026Bytes {L : ByteSubLens Nat}
    (bm : V2026ByteMem) (wAlign : Nat) (newBytes : List AbstractByte)
    (hLen : newBytes.length = L.len) :
    @ByteSubLens.setIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      (fun m => v2026MemAlignedAt m L.addr L.offset wAlign) L bm newBytes =
      writeV2026Bytes bm ⟨L.addr, L.offset⟩ wAlign newBytes := by
  cases hW : writeV2026Bytes bm ⟨L.addr, L.offset⟩ wAlign newBytes with
  | some bm' =>
    let ⟨_, a, hFind, _, _, _, hAl, _⟩ := writeV2026Bytes_inv_v26 hW
    have hOk : v2026MemAlignedAt bm L.addr L.offset wAlign = true := by
      unfold v2026MemAlignedAt
      rw [hFind]
      exact hAl
    rw [@ByteSubLens.setIf_of_ok V2026ByteMem Nat AbstractByte
          v2026ByteStoreOps
          (fun m => v2026MemAlignedAt m L.addr L.offset wAlign) L bm newBytes
          hOk]
    exact writeV2026Bytes_implies_lensSet hLen hW
  | none =>
    cases hS :
        @ByteSubLens.setIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
          (fun m => v2026MemAlignedAt m L.addr L.offset wAlign)
          L bm newBytes with
    | none => rfl
    | some bm' =>
      let ⟨hOk, hSet⟩ :=
        @ByteSubLens.setIf_inv V2026ByteMem Nat AbstractByte v2026ByteStoreOps
          (fun m => v2026MemAlignedAt m L.addr L.offset wAlign)
          L bm bm' newBytes hS
      have hAl : ∀ a, findV2026Alloc L.addr bm.allocs = some a →
          v2026Aligned a L.offset wAlign = true := by
        intro a hFind
        unfold v2026MemAlignedAt at hOk
        rw [hFind] at hOk
        exact hOk
      have hW' := lensSet_implies_writeV2026Bytes hSet hAl
      rw [hW] at hW'
      nomatch hW'

/-- Exact guarded-lens read equivalence (`[]` zero axioms): on any
positive-length lens targeting a `.mut` allocation,
`ParametricCore.ByteSubLens.getIf` guarded by `v2026MemAlignedAt` equals
`byteSubGetterReadV2026` identically across both `some` and `none` outcomes
(the symmetric read twin of `lensSetIf_eq_writeV2026Bytes`). -/
theorem lensGetIf_eq_byteSubGetterReadV2026 {L : ByteSubLens Nat}
    (bm : V2026ByteMem) (alignLog2 : Nat) (hPos : 0 < L.len)
    (hMut : ∀ a, findV2026Alloc L.addr bm.allocs = some a →
      a.mutability = .mut) :
    @ByteSubLens.getIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      (fun m => v2026MemAlignedAt m L.addr L.offset (Nat.pow 2 alignLog2))
      L bm =
      byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens L alignLog2) bm := by
  cases hR :
      byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens L alignLog2) bm with
  | some bs =>
    let ⟨a, hFind, _, _, hAl, _⟩ := byteSubGetterReadV2026_inv hR
    dsimp only [ByteSubGetterV2026.ofSubLens] at hFind hAl
    have hOk :
        v2026MemAlignedAt bm L.addr L.offset (Nat.pow 2 alignLog2) = true := by
      unfold v2026MemAlignedAt
      rw [hFind]
      exact hAl
    rw [@ByteSubLens.getIf_of_ok V2026ByteMem Nat AbstractByte
          v2026ByteStoreOps
          (fun m => v2026MemAlignedAt m L.addr L.offset (Nat.pow 2 alignLog2))
          L bm hOk]
    exact lensGet_of_byteSubGetterReadV2026
      (G := ByteSubGetterV2026.ofSubLens L alignLog2) hR hPos hMut
  | none =>
    cases hG :
        @ByteSubLens.getIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
          (fun m => v2026MemAlignedAt m L.addr L.offset (Nat.pow 2 alignLog2))
          L bm with
    | none => rfl
    | some bs =>
      let ⟨hOk, hGet⟩ :=
        @ByteSubLens.getIf_inv V2026ByteMem Nat AbstractByte v2026ByteStoreOps
          (fun m => v2026MemAlignedAt m L.addr L.offset (Nat.pow 2 alignLog2))
          L bm bs hG
      have hAl : ∀ a, findV2026Alloc L.addr bm.allocs = some a →
          v2026Aligned a L.offset (Nat.pow 2 alignLog2) = true := by
        intro a hFind
        unfold v2026MemAlignedAt at hOk
        rw [hFind] at hOk
        exact hOk
      have hR' := byteSubGetterReadV2026_of_lensGet_aligned alignLog2 hGet hAl
      rw [hR] at hR'
      nomatch hR'

/-- Write-after-read (`set_get`) lens law on real `V2026ByteMem` (`[propext]`
only): writing back the exact bytes read from a positive-length mutable getter
leaves `bm` unchanged, via `ParametricCore.ByteSubLens.set_get`. -/
theorem writeV2026Bytes_read_self
    {bm : V2026ByteMem} {G : ByteSubGetterV2026} {bs : List AbstractByte}
    (hRead : byteSubGetterReadV2026 G bm = some bs)
    (hPos : 0 < G.size)
    (hMut : ∀ a, findV2026Alloc G.allocId bm.allocs = some a →
      a.mutability = .mut) :
    writeV2026Bytes bm ⟨G.allocId, G.offset⟩ (Nat.pow 2 G.alignLog2) bs =
      some bm := by
  letI : ByteStoreOps V2026ByteMem Nat AbstractByte := v2026ByteStoreOps
  letI : LawfulByteStoreOps V2026ByteMem Nat AbstractByte :=
    v2026ByteStoreOps_lawful
  let ⟨a, hFind, _, _, hAl, _⟩ := byteSubGetterReadV2026_inv hRead
  have hGet : G.toSubLens.get bm = some bs :=
    lensGet_of_byteSubGetterReadV2026 hRead hPos hMut
  have hSet : G.toSubLens.set bm bs = some bm := ByteSubLens.set_get hGet
  refine lensSet_implies_writeV2026Bytes hSet ?_
  intro a' hFind'
  have hEq : some a = some a' := Eq.trans hFind.symm hFind'
  injection hEq with hA
  rw [← hA]
  exact hAl

/-- Overwrite-absorption (`set_set`) lens law on real `V2026ByteMem`
(`[propext]` only): a second equal-length write to the same place overwrites
the first, via `ParametricCore.ByteSubLens.set_set`,
`lensSetIf_eq_writeV2026Bytes`, and
`v2026ByteStoreOps_writePreserves_alignedAt`. -/
theorem writeV2026Bytes_write_same
    {bm bm1 : V2026ByteMem} {place : V2026MemPlace} {wAlign : Nat}
    {bs1 bs2 : List AbstractByte}
    (hW1 : writeV2026Bytes bm place wAlign bs1 = some bm1)
    (hLen : bs2.length = bs1.length) :
    writeV2026Bytes bm1 place wAlign bs2 =
      writeV2026Bytes bm place wAlign bs2 := by
  letI : ByteStoreOps V2026ByteMem Nat AbstractByte := v2026ByteStoreOps
  letI : LawfulByteStoreOps V2026ByteMem Nat AbstractByte :=
    v2026ByteStoreOps_lawful
  let L : ByteSubLens Nat := ⟨place.allocId, place.offset, bs1.length⟩
  let ⟨_, a, hFind, _, _, _, hAl, _⟩ := writeV2026Bytes_inv_v26 hW1
  have hSet1 : L.set bm bs1 = some bm1 :=
    writeV2026Bytes_implies_lensSet (L := L) rfl hW1
  have hOk0 :
      v2026MemAlignedAt bm place.allocId place.offset wAlign = true := by
    unfold v2026MemAlignedAt
    rw [hFind]
    exact hAl
  have hOk1 :
      v2026MemAlignedAt bm1 place.allocId place.offset wAlign = true := by
    have hPres :=
      ByteSubLens.set_preserves
        (v2026ByteStoreOps_writePreserves_alignedAt
          place.allocId place.offset wAlign)
        hSet1
    rw [hPres]
    exact hOk0
  rw [← lensSetIf_eq_writeV2026Bytes (L := L) bm1 wAlign bs2 hLen,
    ← lensSetIf_eq_writeV2026Bytes (L := L) bm wAlign bs2 hLen,
    @ByteSubLens.setIf_of_ok V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      (fun m => v2026MemAlignedAt m L.addr L.offset wAlign) L bm1 bs2 hOk1,
    @ByteSubLens.setIf_of_ok V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      (fun m => v2026MemAlignedAt m L.addr L.offset wAlign) L bm bs2 hOk0]
  exact ByteSubLens.set_set bs2 hSet1

/-- Zoomed parent-read after child-write (`get_zoom_set`) on real
`V2026ByteMem` (`[propext]` only): writing a sub-slice `sub` at relative offset
`rel` inside a readable parent getter `P` updates `P`'s read to
`listSplice old rel sub`, derived via `ParametricCore.ByteSubLens.get_zoom_set`
without extra mutability or positivity preconditions. -/
theorem byteSubGetterReadV2026_zoom_writeV2026
    {bm bm' : V2026ByteMem} {P : ByteSubGetterV2026}
    {old sub : List AbstractByte} {rel wAlign : Nat}
    (hRead : byteSubGetterReadV2026 P bm = some old)
    (hSub : rel + sub.length ≤ P.size)
    (hWrite :
      writeV2026Bytes bm ⟨P.allocId, P.offset + rel⟩ wAlign sub = some bm') :
    byteSubGetterReadV2026 P bm' = some (listSplice old rel sub) := by
  letI : ByteStoreOps V2026ByteMem Nat AbstractByte := v2026ByteStoreOps
  letI : LawfulByteStoreOps V2026ByteMem Nat AbstractByte :=
    v2026ByteStoreOps_lawful
  let ⟨hSubPos, aW, hFindW, _, hMutW, _, _, _⟩ :=
    writeV2026Bytes_inv_v26 hWrite
  let ⟨a, hFind, _, _, hAl, _⟩ := byteSubGetterReadV2026_inv hRead
  have hPosP : 0 < P.size :=
    Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le hSubPos (Nat.le_add_left sub.length rel)) hSub
  have hGetP : P.toSubLens.get bm = some old :=
    lensGet_of_byteSubGetterReadV2026 hRead hPosP (fun a' hFind' => by
      have hEq : some aW = some a' := Eq.trans hFindW.symm hFind'
      injection hEq with hA
      rw [← hA]
      exact hMutW)
  have hSetZoom :
      (P.toSubLens.zoom rel sub.length).set bm sub = some bm' :=
    writeV2026Bytes_implies_lensSet
      (L := P.toSubLens.zoom rel sub.length) rfl hWrite
  have hGetP' : P.toSubLens.get bm' = some (listSplice old rel sub) :=
    ByteSubLens.get_zoom_set hGetP hSub hSetZoom
  refine byteSubGetterReadV2026_of_lensGet_aligned P.alignLog2 hGetP' ?_
  intro a' hFind'
  let ⟨a2, hFind2, _, hAlEq, _, _, _⟩ :=
    (writeV2026Bytes_preserves_meta hWrite P.allocId).2 a hFind
  have hEq : some a2 = some a' := Eq.trans hFind2.symm hFind'
  injection hEq with hA
  rw [← hA]
  unfold v2026Aligned at hAl ⊢
  rw [hAlEq]
  exact hAl

/-- Zero-length `writeV2026Uninit` fails closed with `none` (`[]` axioms). -/
theorem writeV2026Uninit_zero_none (bm : V2026ByteMem)
    (place : V2026MemPlace) (reqAlign : Nat) :
    writeV2026Uninit bm place 0 reqAlign = none :=
  rfl

/-- Read-after-uninit (`[propext]` only): reading the uninitialized footprint
at any alignment `2^alignLog2 ≤ 2^writeAlignLog2` returns
`List.replicate len .uninit`. -/
theorem byteSubGetterReadV2026_writeV2026Uninit_self
    {bm bm' : V2026ByteMem} {aid off len writeAlignLog2 alignLog2 : Nat}
    (hWrite :
      writeV2026Uninit bm ⟨aid, off⟩ len (Nat.pow 2 writeAlignLog2) = some bm')
    (hLe : alignLog2 ≤ writeAlignLog2) :
    byteSubGetterReadV2026 ⟨aid, off, len, alignLog2⟩ bm' =
      some (List.replicate len .uninit) := by
  unfold writeV2026Uninit at hWrite
  have h := byteSubGetterReadV2026_writeV2026_self_of_le hWrite hLe
  rw [List.length_replicate] at h
  exact h

/-- Disjoint framing across `writeV2026Uninit` (`[propext]` only). -/
theorem byteSubGetterReadV2026_writeV2026Uninit_disjoint
    (G : ByteSubGetterV2026) (bm bm' : V2026ByteMem)
    (wPlace : V2026MemPlace) (len wAlign : Nat)
    (hDisj : RangeDisjoint ⟨wPlace.allocId, wPlace.offset, len⟩ G.toByteRange)
    (hWrite : writeV2026Uninit bm wPlace len wAlign = some bm') :
    byteSubGetterReadV2026 G bm' = byteSubGetterReadV2026 G bm := by
  unfold writeV2026Uninit at hWrite
  have hDisj' :
      RangeDisjoint
        ⟨wPlace.allocId, wPlace.offset,
          (List.replicate len AbstractByte.uninit).length⟩
        G.toByteRange := by
    rw [List.length_replicate]
    exact hDisj
  exact byteSubGetterReadV2026_writeV2026_disjoint G bm bm' wPlace wAlign
    (List.replicate len AbstractByte.uninit) hDisj' hWrite

/-- Definitional bridge (`rfl`, `[propext]` only via `decodeValueFromBytes`)
between `SpatialMemV2026.loadV2026Typed` and `byteSubGetterReadV2026`. -/
theorem loadV2026Typed_eq_getter (layouts : LayoutTable) (ty : Ty)
    (bm : V2026ByteMem) (G : ByteSubGetterV2026) :
    loadV2026Typed layouts ty bm ⟨G.allocId, G.offset⟩ G.size
      (Nat.pow 2 G.alignLog2) =
      match byteSubGetterReadV2026 G bm with
      | none => none
      | some bs => decodeValueFromBytes defaultCodecFuel layouts ty bs :=
  rfl

/-- Typed load framing across disjoint `writeV2026Bytes` (`[propext]` only). -/
theorem loadV2026Typed_writeV2026_disjoint (layouts : LayoutTable) (ty : Ty)
    (G : ByteSubGetterV2026) (bm bm' : V2026ByteMem)
    (wPlace : V2026MemPlace) (wAlign : Nat) (newBytes : List AbstractByte)
    (hDisj :
      RangeDisjoint ⟨wPlace.allocId, wPlace.offset, newBytes.length⟩
        G.toByteRange)
    (hWrite : writeV2026Bytes bm wPlace wAlign newBytes = some bm') :
    loadV2026Typed layouts ty bm' ⟨G.allocId, G.offset⟩ G.size
      (Nat.pow 2 G.alignLog2) =
      loadV2026Typed layouts ty bm ⟨G.allocId, G.offset⟩ G.size
        (Nat.pow 2 G.alignLog2) := by
  rw [loadV2026Typed_eq_getter, loadV2026Typed_eq_getter,
    byteSubGetterReadV2026_writeV2026_disjoint G bm bm' wPlace wAlign newBytes
      hDisj hWrite]

/-- Typed load use-after-free rejection (`[propext]` only): after
`deallocateV2026Stack`, EVERY `loadV2026Typed` on the freed allocation fails
closed with `none` (including ZST `size = 0` types such as `()`). -/
theorem loadV2026Typed_deallocateV2026Stack_self (layouts : LayoutTable)
    (ty : Ty) {bm bm' : V2026ByteMem} {place : V2026MemPlace}
    (hDealloc : deallocateV2026Stack bm place = some bm')
    (off size alignLog2 : Nat) :
    loadV2026Typed layouts ty bm' ⟨place.allocId, off⟩ size
      (Nat.pow 2 alignLog2) = none := by
  rw [loadV2026Typed_eq_getter (G := ⟨place.allocId, off, size, alignLog2⟩),
    byteSubGetterReadV2026_deallocateV2026Stack_self hDealloc off size
      alignLog2]

/-- Constructive inversion of `storeV2026Typed` (`[propext]` only). -/
theorem storeV2026Typed_inv_v26 {layouts : LayoutTable} {ty : Ty}
    {bm bm' : V2026ByteMem} {place : V2026MemPlace} {reqAlign : Nat}
    {v : Value}
    (hStore : storeV2026Typed layouts ty bm place reqAlign v = some bm') :
    ∃ bs : List AbstractByte,
      encodeValueToBytes defaultCodecFuel layouts ty v = some bs ∧
      writeV2026Bytes bm place reqAlign bs = some bm' := by
  unfold storeV2026Typed at hStore
  cases hEnc : encodeValueToBytes defaultCodecFuel layouts ty v with
  | none =>
    rw [hEnc] at hStore
    nomatch hStore
  | some bs =>
    rw [hEnc] at hStore
    exact ⟨bs, rfl, hStore⟩

/-- Disjoint framing for `storeV2026Typed` (`[propext]` only): frames both
raw `byteSubGetterReadV2026` and arbitrary typed `loadV2026Typed` on any
`ByteSubGetterV2026` disjoint from the encoded footprint. -/
theorem storeV2026Typed_disjoint_frame {layouts : LayoutTable} {ty : Ty}
    {bm bm' : V2026ByteMem} {wPlace : V2026MemPlace} {wLen reqAlign : Nat}
    {v : Value}
    (hStore : storeV2026Typed layouts ty bm wPlace reqAlign v = some bm')
    (hEncLen : ∀ bs,
      encodeValueToBytes defaultCodecFuel layouts ty v = some bs →
      bs.length = wLen)
    (G : ByteSubGetterV2026)
    (hDisj :
      RangeDisjoint ⟨wPlace.allocId, wPlace.offset, wLen⟩ G.toByteRange) :
    byteSubGetterReadV2026 G bm' = byteSubGetterReadV2026 G bm ∧
    ∀ (ty' : Ty),
      loadV2026Typed layouts ty' bm' ⟨G.allocId, G.offset⟩ G.size
        (Nat.pow 2 G.alignLog2) =
        loadV2026Typed layouts ty' bm ⟨G.allocId, G.offset⟩ G.size
          (Nat.pow 2 G.alignLog2) := by
  let ⟨bs, hEnc, hWrite⟩ := storeV2026Typed_inv_v26 hStore
  have hDisj' :
      RangeDisjoint ⟨wPlace.allocId, wPlace.offset, bs.length⟩
        G.toByteRange := by
    rw [hEncLen bs hEnc]
    exact hDisj
  refine ⟨byteSubGetterReadV2026_writeV2026_disjoint G bm bm' wPlace reqAlign
      bs hDisj' hWrite, fun ty' => ?_⟩
  exact loadV2026Typed_writeV2026_disjoint layouts ty' G bm bm' wPlace reqAlign
    bs hDisj' hWrite

/-- Uninitialized scalar decoding rejection (`[propext]` only): decoding any
unsigned integer type `.uint w` from bytes starting with `.uninit` returns
`none` at every fuel level. -/
theorem decodeValueFromBytes_uint_uninit_head (fuel : Nat)
    (layouts : LayoutTable) (ty : Ty) (w : UintTy)
    (rest : List AbstractByte) (hKind : ty.kind = .uint w) :
    decodeValueFromBytes fuel layouts ty (.uninit :: rest) = none := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    unfold decodeValueFromBytes
    rw [hKind]
    dsimp only
    cases intCastTargetBytes (.uint w) with
    | none => rfl
    | some expectedBytes =>
      dsimp only
      cases Nat.beq (Trusted.Sequence.length (.uninit :: rest)) expectedBytes
        with
      | false => rfl
      | true => rfl

/-- Typed unsigned-integer load rejection after `writeV2026Uninit` (`[propext]`
only): after uninitializing `len` bytes at `(aid, off)`, loading any `.uint w`
at `(aid, off, len)` fails closed with `none` for every write alignment and
read alignment exponent. -/
theorem loadV2026Typed_uint_writeV2026Uninit_none (layouts : LayoutTable)
    (ty : Ty) (w : UintTy) (hKind : ty.kind = .uint w)
    {bm bm' : V2026ByteMem} {aid off len wAlign : Nat}
    (hWrite : writeV2026Uninit bm ⟨aid, off⟩ len wAlign = some bm')
    (alignLog2 : Nat) :
    loadV2026Typed layouts ty bm' ⟨aid, off⟩ len (Nat.pow 2 alignLog2) =
      none := by
  unfold writeV2026Uninit at hWrite
  let ⟨hPos, a0, hFind0, _, _, _, hAl0, _⟩ := writeV2026Bytes_inv_v26 hWrite
  rw [List.length_replicate] at hPos
  have hAl1 : ∀ a, findV2026Alloc aid bm.allocs = some a →
      v2026Aligned a off (Nat.pow 2 0) = true := by
    intro a hFind
    have hEq : some a0 = some a := Eq.trans hFind0.symm hFind
    injection hEq with hA
    rw [← hA]
    exact v2026Aligned_mono_dvd a0 off (pow2_pos 0) (isDvd_one_left wAlign) hAl0
  have hRaw := byteSubGetterReadV2026_writeV2026_self hWrite hAl1
  rw [List.length_replicate] at hRaw
  let ⟨aR, hFindR, _, _, _, hBytesR⟩ := byteSubGetterReadV2026_inv hRaw
  rw [loadV2026Typed_eq_getter (G := ⟨aid, off, len, alignLog2⟩)]
  cases hRd : byteSubGetterReadV2026 ⟨aid, off, len, alignLog2⟩ bm' with
  | none => rfl
  | some bs =>
    let ⟨a2, hFind2, _, _, _, hBytes2⟩ := byteSubGetterReadV2026_inv hRd
    have hEqA : some aR = some a2 := Eq.trans hFindR.symm hFind2
    injection hEqA with hA
    have hBsEq : bs = List.replicate len .uninit := by
      rw [hBytes2, ← hA, ← hBytesR]
    cases len with
    | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
    | succ rem =>
      rw [hBsEq]
      exact decodeValueFromBytes_uint_uninit_head defaultCodecFuel layouts ty w
        (List.replicate rem .uninit) hKind

/-- Total symbolic specification of `allocV2026Stack` reads (`[propext]` only):
on a freshly stack-allocated buffer of size `size` and alignment
`2^declAlignLog2`, `byteSubGetterReadV2026` returns `some` of the uninitialized
slice iff both `subobjectContainsRange 0 size off sz` and
`symbolicOffsetAlignOk declAlignLog2 off accessAlignLog2` hold, and fails
closed with `none` otherwise. -/
theorem allocV2026Stack_read_eq_symbolic
    (bm : V2026ByteMem) (size declAlignLog2 : Nat)
    (hFresh : v2026AllocIdsLt bm.allocs bm.nextAllocId = true)
    (off sz accessAlignLog2 : Nat) :
    let res := allocV2026Stack bm size (Nat.pow 2 declAlignLog2)
    byteSubGetterReadV2026
      ⟨res.1.allocId, off, sz, accessAlignLog2⟩ res.2 =
      match subobjectContainsRange 0 size off sz &&
          symbolicOffsetAlignOk declAlignLog2 off accessAlignLog2 with
      | true => some (((List.replicate size .uninit).drop off).take sz)
      | false => none := by
  let aNew : V2026ByteAlloc :=
    { allocId := bm.nextAllocId
      alignBytes := Nat.pow 2 declAlignLog2
      mutability := .mut
      bytes := List.replicate size .uninit
      live := true }
  have hFindNew :
      findV2026Alloc bm.nextAllocId (bm.allocs ++ [aNew]) = some aNew :=
    findV2026Alloc_append_lt bm.allocs aNew hFresh
  have hLenNew : aNew.bytes.length = size := List.length_replicate
  have hIbEq :
      v2026InBounds aNew off sz = subobjectContainsRange 0 size off sz := by
    rw [← subobjectContainsRange_zero_eq_v2026InBounds, hLenNew]
  have hAlEq :
      v2026Aligned aNew off (Nat.pow 2 accessAlignLog2) =
        symbolicOffsetAlignOk declAlignLog2 off accessAlignLog2 :=
    (symbolicOffsetAlignOk_eq_v2026Aligned aNew declAlignLog2 off
      accessAlignLog2 rfl).symm
  unfold byteSubGetterReadV2026 readV2026Bytes allocV2026Stack
  dsimp only
  change
    (match findV2026Alloc bm.nextAllocId (bm.allocs ++ [aNew]) with
      | none => none
      | some a =>
        if !a.live || !v2026InBounds a off sz ||
            !v2026Aligned a off (Nat.pow 2 accessAlignLog2) then
          none
        else
          some ((a.bytes.drop off).take sz)) = _
  rw [hFindNew]
  dsimp only
  rw [hIbEq, hAlEq]
  cases subobjectContainsRange 0 size off sz <;>
    cases symbolicOffsetAlignOk declAlignLog2 off accessAlignLog2 <;> rfl

/-- Stack allocation bridge (`[propext]` only): `allocV2026Stack` frames every
existing `ByteSubGetterV2026` at `G.allocId ≠ bm.nextAllocId` and aligns the
fresh allocation to `symbolicOffsetAlignOk` and `subobjectContainsRange`. -/
theorem allocV2026Stack_frame_and_symbolic_spec
    (bm : V2026ByteMem) (size declAlignLog2 : Nat)
    (hFresh : v2026AllocIdsLt bm.allocs bm.nextAllocId = true) :
    let res := allocV2026Stack bm size (Nat.pow 2 declAlignLog2)
    (∀ G : ByteSubGetterV2026, G.allocId ≠ bm.nextAllocId →
      byteSubGetterReadV2026 G res.2 = byteSubGetterReadV2026 G bm) ∧
    (∀ off sz accessAlignLog2 : Nat,
      subobjectContainsRange 0 size off sz = true →
      symbolicOffsetAlignOk declAlignLog2 off accessAlignLog2 = true →
      byteSubGetterReadV2026
        ⟨res.1.allocId, off, sz, accessAlignLog2⟩ res.2 =
        some (((List.replicate size .uninit).drop off).take sz)) := by
  refine ⟨fun G hNe => ?_, fun off sz accessAlignLog2 hSub hSym => ?_⟩
  · exact readV2026Bytes_allocStack_other_alloc bm size
      (Nat.pow 2 declAlignLog2) ⟨G.allocId, G.offset⟩ G.size
      (Nat.pow 2 G.alignLog2) hNe
  · have hEq :=
      allocV2026Stack_read_eq_symbolic bm size declAlignLog2 hFresh off sz
        accessAlignLog2
    dsimp only at hEq
    rw [hSub, hSym] at hEq
    exact hEq

/-- Sample `1`-aligned (`#[repr(C, packed)]`) `9`-byte mutable
`V2026ByteAlloc`. -/
def packedOuterAllocV2026 : V2026ByteAlloc :=
  { allocId := 1
    alignBytes := 1
    mutability := .mut
    bytes := List.replicate 9 (.init (UInt8.ofNat 0) none)
    live := true }

/-- Sample `V2026ByteMem` containing `packedOuterAllocV2026`. -/
def packedOuterMemV2026 : V2026ByteMem :=
  { nextAllocId := 2, allocs := [packedOuterAllocV2026] }

/-- Packed field guard on real `V2026ByteMem` (`[]` zero axioms): accessing a
`4`-byte field at offset `1` inside a `1`-aligned packed allocation is in
bounds (`allocCoversRangeV2026` and `v2026InBounds`), fails `v2026Aligned`,
`readV2026Bytes`, and `byteSubGetterReadV2026` at `alignLog2 = 2` (`&mut u32`),
and succeeds at `alignLog2 = 0` (`ptr::read_unaligned`) with the exact bytes. -/
theorem packed_field_forbids_aligned_ref_yet_allows_unaligned_v2026 :
    allocCoversRangeV2026
      (v2026AllocToSparseAlloc packedOuterAllocV2026) 1 4 = true ∧
    v2026InBounds packedOuterAllocV2026 1 4 = true ∧
    v2026Aligned packedOuterAllocV2026 1 (Nat.pow 2 2) = false ∧
    v2026Aligned packedOuterAllocV2026 1 (Nat.pow 2 0) = true ∧
    readV2026Bytes packedOuterMemV2026 ⟨1, 1⟩ 4 (Nat.pow 2 2) = none ∧
    byteSubGetterReadV2026 ⟨1, 1, 4, 2⟩ packedOuterMemV2026 = none ∧
    readV2026Bytes packedOuterMemV2026 ⟨1, 1⟩ 4 (Nat.pow 2 0) =
      some (List.replicate 4 (.init (UInt8.ofNat 0) none)) ∧
    byteSubGetterReadV2026 ⟨1, 1, 4, 0⟩ packedOuterMemV2026 =
      some (List.replicate 4 (.init (UInt8.ofNat 0) none)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.RepAlgebra
