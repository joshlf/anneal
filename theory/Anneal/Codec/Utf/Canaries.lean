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
import Init.Data.UInt.BasicAux
import Init.Data.List.Basic
import Trusted.Rustc.V2026_06_01.MirSemantics.Bytes
import Trusted.Rustc.V2026_06_01.MirSemantics.Places
import Anneal.InitLemmas
import Anneal.BitValidity
import Anneal.Codec.Utf

/-!
# `Anneal.Codec.Utf` <-> `V2026_06_01` `Bytes` & `BitValidity` Canaries

Constructive bridge and canary module (`0` `._unsafe_rec`, `0` `_sparseCasesOn`,
`0` `sorryAx`, `0` `Classical.choice`, axioms `⊆ [propext]`) connecting
`Anneal.Codec.Utf` to `Trusted.Rustc.V2026_06_01.MirSemantics.Bytes` and
`Anneal.BitValidity`:

1. Exact scalar validity equivalence (`isUnicodeScalarNat_eq_isValidCharCode`)
   and scalar-validity transport for `decodeUtf8` and `encodeUtf8LossyFromUtf16`
   (including surrogate pairs and lone-surrogate `U+FFFD` replacement).
2. Structural `List.foldr` initialization extractor `initAbstractBytes?` over
   `V2026_06_01` `AbstractByte`, `strTryFromBytesCheck`,
   `zerocopy_str_isFromZeros`, `core::str::split_at_checked` bridges at both
   raw-byte and `AbstractByte` levels, and `sliceAbstractBytes` substring
   slicing soundness (`strTryFromBytesCheck_sliceAbstractBytes`).
3. Direct `Anneal.BitValidity` `char` bridges (`char_isIntoBytes`,
   `char_isFromZeros`, `char_not_isFromBytes`, `char_isTryFromBytes`,
   `ByteSeqValid`), 4-byte little-endian `encodeScalarBytes` /
   `decodeScalarBytes` / `decodeValueFromBytes` roundtrip and full
   arbitrary-byte inversion (`decodeValueFromBytes_char_eq_some_iff`),
   `Value`-universal `validateValueForTy?` / `encodeValueToBytes`
   characterizations, and the `str` -> `char` bridge
   (`strTryFromBytesCheck_charScalarOk`).
4. Exact `str` <-> `[char]` bijection and checked slicing decision procedures:
   `encodeUtf8_of_decodeUtf8`, `decodeUtf8_injective`, `encodeUtf8_injective`,
   `decodeUtf8_append`, `decodeUtf8_eq_some_iff`,
   `validUtf8Bytes_iff_eq_encodeUtf8`, `strTryFromBytesCheck_eq_true_iff_chars`,
   `strSplitAtChecked` (with byte reassembly and scalar-concatenation
   homomorphism), `strGetChecked` (soundness, non-empty subslice completeness,
   and interior empty-span rejection), universal UTF-16 lossy case lemmas with
   the `3×` `AbstractByte` capacity bound, and `ByteSeqValid` `.Initialized`
   vs. `.BitValid`/`.Valid` separation for `char`.
5. UTF-16 encoding (`encodeUtf16`, `char::encode_utf16`) and strict RFC 2781
   decoding (`decodeUtf16Strict` / `validUtf16Units`): lossless round-trip
   `decodeUtf16Lossy_encodeUtf16`, full strict bijection
   `decodeUtf16Strict_eq_some_iff` / `encodeUtf16_of_decodeUtf16Strict`,
   lossy-strict agreement `decodeUtf16Lossy_of_decodeUtf16Strict`, faithful
   transcoding, both capacity bounds, and the `AbstractByte`-level
   `str` -> UTF-16 -> `str` round-trip.
6. Direct `zerocopy` `char` <-> `u32` transmutation soundness
   (`char_to_u32_transmute_sound`, `u32_to_char_try_transmute_iff`) and the
   complete 5-trait `ValidForTrait` matrix for `char`.
7. Stage-1 typed (`decodeTypedValueFromBytes`) and provenance-faithful
   layout-level (`decodeScalarLayoutBytesNoForge` at `charScalarLayout`)
   `char` bridges: pointwise equality across all byte slices
   (`decodeTypedValueFromBytes_char_eq_decodeScalarLayoutBytesNoForge`),
   exact arbitrary-byte characterizations, combined Stage-1 and legacy
   Unicode-predicate trait matrix (`char_stage1_and_legacy_trait_matrix`), and
   `strTryFromBytesCheck` soundness into both Stage-1 decoders, proved
   constructively within `[propext]`.
8. Positive and negative RFC 3629 UTF-8, UTF-16 lossy/strict transcoding,
   `V2026_06_01` `char` bit-validity, `char` <-> `u32` transmutation,
   `str` <-> `[char]` bijection, checked slicing, and Stage-1 / `NoForge`
   `char` canaries.
-/

namespace Anneal.Codec.Utf.Canaries

set_option autoImplicit false

open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.InitLemmas
open Anneal.BitValidity
open Anneal.Codec.Utf

private abbrev leRfl {a b : Nat} (h : Nat.ble a b = true := by rfl) : a ≤ b :=
  (nat_ble_iff a b).mp h

private abbrev ltRfl {a b : Nat} (h : Nat.blt a b = true := by rfl) : a < b :=
  (nat_blt_iff a b).mp h

/-! ## 1. Scalar Validity Bridge (`isUnicodeScalarNat` / `isValidCharCode`) -/

/-- `Anneal.Codec.Utf.isUnicodeScalarNat` agrees identically with
`Trusted.Rustc.V2026_06_01.MirSemantics.isValidCharCode` for all `u : Nat`. -/
theorem isUnicodeScalarNat_eq_isValidCharCode (u : Nat) :
    isUnicodeScalarNat u = isValidCharCode u := by
  dsimp only [isUnicodeScalarNat, isValidCharCode]
  cases hLt : Nat.blt u 0xD800 with
  | true =>
    have hU : u < 55296 := (nat_blt_iff u 55296).mp hLt
    rw [(nat_ble_false_iff 55296 u).mpr hU]
    rfl
  | false =>
    have hGe : 55296 ≤ u := (nat_blt_false_iff u 55296).mp hLt
    rw [(nat_ble_iff 55296 u).mpr hGe]
    cases Nat.ble 57344 u <;> cases Nat.ble u 1114111 <;> rfl

/-- Boolean check that every element of `us` satisfies `isValidCharCode`. -/
def allValidCharCodeB (us : List Nat) : Bool :=
  us.foldr (fun u acc => isValidCharCode u && acc) true

/-- `allValidCharCodeB` agrees identically with `allUnicodeScalarB`. -/
theorem allValidCharCodeB_eq_allUnicodeScalarB :
    ∀ us : List Nat, allValidCharCodeB us = allUnicodeScalarB us
  | [] => rfl
  | u :: us => by
    dsimp only [allValidCharCodeB, allUnicodeScalarB, List.foldr]
    rw [isUnicodeScalarNat_eq_isValidCharCode u]
    exact congrArg (fun b => isValidCharCode u && b)
      (allValidCharCodeB_eq_allUnicodeScalarB us)

/-- `allUnicodeScalarB us = true` iff every member of `us` satisfies
`isUnicodeScalarNat`. -/
theorem allUnicodeScalarB_eq_true_iff_forall_mem :
    ∀ us : List Nat,
      allUnicodeScalarB us = true ↔ ∀ u, u ∈ us → isUnicodeScalarNat u = true
  | [] =>
    ⟨(fun _ _ hMem => nomatch hMem), (fun _ => rfl)⟩
  | x :: xs => by
    have ih := allUnicodeScalarB_eq_true_iff_forall_mem xs
    constructor
    · intro hAll u hMem
      cases hMem with
      | head => exact bool_and_left hAll
      | tail _ hTail => exact ih.mp (bool_and_right hAll) u hTail
    · intro hForall
      have hx : isUnicodeScalarNat x = true := hForall x (List.Mem.head xs)
      have hxs : allUnicodeScalarB xs = true :=
        ih.mpr (fun u hu => hForall u (List.Mem.tail x hu))
      change (isUnicodeScalarNat x && allUnicodeScalarB xs) = true
      rw [hx, hxs]
      rfl

/-- `allValidCharCodeB us = true` iff every member of `us` satisfies
`isValidCharCode`. -/
theorem allValidCharCodeB_eq_true_iff_forall_mem (us : List Nat) :
    allValidCharCodeB us = true ↔ ∀ u, u ∈ us → isValidCharCode u = true := by
  rw [allValidCharCodeB_eq_allUnicodeScalarB us,
      allUnicodeScalarB_eq_true_iff_forall_mem us]
  constructor
  · intro h u hu
    rw [← isUnicodeScalarNat_eq_isValidCharCode u]
    exact h u hu
  · intro h u hu
    rw [isUnicodeScalarNat_eq_isValidCharCode u]
    exact h u hu

/-- Every scalar list decoded by `decodeUtf8` satisfies `allValidCharCodeB`. -/
theorem decodeUtf8_allValidCharCode {bs : List UInt8} {us : List Nat}
    (hDec : decodeUtf8 bs = some us) :
    allValidCharCodeB us = true := by
  rw [allValidCharCodeB_eq_allUnicodeScalarB us]
  exact decodeUtf8_allUnicodeScalar hDec

/-- Every scalar `u` decoded by `decodeUtf8` satisfies `isValidCharCode u`. -/
theorem decodeUtf8_isValidCharCode {bs : List UInt8} {us : List Nat}
    (hDec : decodeUtf8 bs = some us) :
    ∀ u, u ∈ us → isValidCharCode u = true :=
  (allValidCharCodeB_eq_true_iff_forall_mem us).mp
    (decodeUtf8_allValidCharCode hDec)

/-- Every valid UTF-16 surrogate pair decodes to a Unicode scalar value. -/
theorem surrogatePairScalar_isUnicodeScalarNat {hi lo : Nat}
    (hHi : isHighSurrogate hi = true) (hLo : isLowSurrogate lo = true) :
    isUnicodeScalarNat (surrogatePairScalar hi lo) = true := by
  have hHS : hi - 0xD800 ≤ 0xDBFF - 0xD800 :=
    Nat.sub_le_sub_right ((nat_ble_iff _ _).mp (bool_and_right hHi)) 0xD800
  have hLS : lo - 0xDC00 ≤ 0xDFFF - 0xDC00 :=
    Nat.sub_le_sub_right ((nat_ble_iff _ _).mp (bool_and_right hLo)) 0xDC00
  have hGe : 0x10000 ≤ surrogatePairScalar hi lo := by
    dsimp only [surrogatePairScalar]
    rw [Nat.add_assoc]
    exact Nat.le_add_right 0x10000 _
  have hLe : surrogatePairScalar hi lo ≤ 0x10FFFF :=
    Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_right 0x400 hHS) 0x10000) hLS
  dsimp only [isUnicodeScalarNat]
  rw [(nat_ble_iff 0xE000 _).mpr (Nat.le_trans leRfl hGe),
      (nat_ble_iff _ 0x10FFFF).mpr hLe]
  cases Nat.blt (surrogatePairScalar hi lo) 0xD800 <;> rfl

/-- Every valid UTF-16 surrogate pair satisfies `isValidCharCode`. -/
theorem surrogatePairScalar_isValidCharCode {hi lo : Nat}
    (hHi : isHighSurrogate hi = true) (hLo : isLowSurrogate lo = true) :
    isValidCharCode (surrogatePairScalar hi lo) = true := by
  rw [← isUnicodeScalarNat_eq_isValidCharCode]
  exact surrogatePairScalar_isUnicodeScalarNat hHi hLo

/-- Lone-surrogate replacement `U+FFFD` satisfies `isValidCharCode`. -/
theorem replacementChar_isValidCharCode : isValidCharCode 0xFFFD = true := rfl

private theorem allScalar_cons {u : Nat} {us : List Nat}
    (hu : isUnicodeScalarNat u = true) (hus : allUnicodeScalarB us = true) :
    allUnicodeScalarB (u :: us) = true := by
  change (isUnicodeScalarNat u && allUnicodeScalarB us) = true
  rw [hu, hus]
  rfl

private theorem allScalar_reverseAux :
    ∀ (xs acc : List Nat),
      allUnicodeScalarB xs = true → allUnicodeScalarB acc = true →
      allUnicodeScalarB (List.reverseAux xs acc) = true
  | [], _, _, hAcc => hAcc
  | _ :: xs, _, hXs, hAcc =>
    allScalar_reverseAux xs _ (bool_and_right hXs)
      (allScalar_cons (bool_and_left hXs) hAcc)

private theorem bmp_nonSurrogate_isScalar (cu : UInt16)
    (hHi : isHighSurrogate cu.toNat = false)
    (hLo : isLowSurrogate cu.toNat = false) :
    isUnicodeScalarNat cu.toNat = true := by
  dsimp only [isUnicodeScalarNat]
  cases hLtD8 : Nat.blt cu.toNat 0xD800 with
  | true => rfl
  | false =>
    dsimp only [isHighSurrogate] at hHi
    rw [(nat_ble_iff _ _).mpr ((nat_blt_false_iff _ _).mp hLtD8),
        Bool.true_and] at hHi
    dsimp only [isLowSurrogate] at hLo
    rw [(nat_ble_iff _ _).mpr ((nat_ble_false_iff _ _).mp hHi),
        Bool.true_and] at hLo
    rw [(nat_ble_iff _ _).mpr ((nat_ble_false_iff _ _).mp hLo),
        (nat_ble_iff _ _).mpr (Nat.le_trans (Nat.le_of_lt (u16_toNat_lt cu))
          leRfl)]
    rfl

private def utf16LossyStateWf (st : Option Nat × List Nat) : Prop :=
  (match st.1 with | none => True | some hi => isHighSurrogate hi = true) ∧
    allUnicodeScalarB st.2 = true

private theorem utf16LossyStep_wf (st : Option Nat × List Nat) (cu : UInt16)
    (hWf : utf16LossyStateWf st) :
    utf16LossyStateWf (utf16LossyStep st cu) := by
  have hFFFD : isUnicodeScalarNat 0xFFFD = true := rfl
  cases hP : st.1 with
  | none =>
    dsimp only [utf16LossyStep, utf16LossyStateWf]
    rw [hP]
    dsimp only
    cases hHi : isHighSurrogate cu.toNat with
    | true => exact ⟨hHi, hWf.2⟩
    | false =>
      cases hLo : isLowSurrogate cu.toNat with
      | true => exact ⟨trivial, allScalar_cons hFFFD hWf.2⟩
      | false =>
        exact ⟨trivial, allScalar_cons (bmp_nonSurrogate_isScalar cu hHi hLo)
          hWf.2⟩
  | some hi =>
    have hHiValid : isHighSurrogate hi = true := by
      have h1 := hWf.1
      rw [hP] at h1
      exact h1
    dsimp only [utf16LossyStep, utf16LossyStateWf]
    rw [hP]
    dsimp only
    cases hLo : isLowSurrogate cu.toNat with
    | true =>
      exact ⟨trivial,
        allScalar_cons (surrogatePairScalar_isUnicodeScalarNat hHiValid hLo)
          hWf.2⟩
    | false =>
      cases hHi2 : isHighSurrogate cu.toNat with
      | true => exact ⟨hHi2, allScalar_cons hFFFD hWf.2⟩
      | false =>
        exact ⟨trivial,
          allScalar_cons (bmp_nonSurrogate_isScalar cu hHi2 hLo)
            (allScalar_cons hFFFD hWf.2)⟩

private theorem foldl_utf16LossyStep_wf :
    ∀ (u16 : List UInt16) (st : Option Nat × List Nat),
      utf16LossyStateWf st →
      utf16LossyStateWf (u16.foldl utf16LossyStep st)
  | [], _, hWf => hWf
  | cu :: rest, st, hWf =>
    foldl_utf16LossyStep_wf rest (utf16LossyStep st cu)
      (utf16LossyStep_wf st cu hWf)

/-- Every scalar emitted by `decodeUtf16Lossy` satisfies `AllUnicodeScalar`. -/
theorem allUnicodeScalar_decodeUtf16Lossy (u16 : List UInt16) :
    AllUnicodeScalar (decodeUtf16Lossy u16) := by
  have hWf := foldl_utf16LossyStep_wf u16 (none, []) ⟨trivial, rfl⟩
  dsimp only [AllUnicodeScalar, decodeUtf16Lossy]
  cases (u16.foldl utf16LossyStep (none, [])).1 with
  | none => exact allScalar_reverseAux _ [] hWf.2 rfl
  | some _ =>
    exact allScalar_reverseAux _ []
      (allScalar_cons (rfl : isUnicodeScalarNat 0xFFFD = true) hWf.2) rfl

/-- Decoding `encodeUtf8LossyFromUtf16 u16` always recovers
`decodeUtf16Lossy u16` verbatim. -/
theorem decodeUtf8_encodeUtf8LossyFromUtf16 (u16 : List UInt16) :
    decodeUtf8 (encodeUtf8LossyFromUtf16 u16) = some (decodeUtf16Lossy u16) :=
  decodeUtf8_encodeUtf8 (allUnicodeScalar_decodeUtf16Lossy u16)

/-- Every scalar emitted by `decodeUtf16Lossy` satisfies `isValidCharCode`. -/
theorem decodeUtf16Lossy_isValidCharCode (u16 : List UInt16) :
    ∀ u, u ∈ decodeUtf16Lossy u16 → isValidCharCode u = true :=
  decodeUtf8_isValidCharCode (decodeUtf8_encodeUtf8LossyFromUtf16 u16)

/-- Every scalar produced by decoding `encodeUtf8LossyFromUtf16 u16` satisfies
`isValidCharCode` (covering surrogate pairs and `U+FFFD` replacements). -/
theorem decodeUtf8_encodeUtf8LossyFromUtf16_isValidCharCode
    (u16 : List UInt16) {us : List Nat}
    (hDec : decodeUtf8 (encodeUtf8LossyFromUtf16 u16) = some us) :
    ∀ u, u ∈ us → isValidCharCode u = true :=
  decodeUtf8_isValidCharCode hDec

/-! ## 2. `V2026_06_01` `AbstractByte` / `str` `TryFromBytes` & `FromZeros` -/

/-- Extract raw `UInt8` bytes from a `List AbstractByte` iff every byte is
initialized (`.init b _`), defined via structural `List.foldr` (`0`
`._unsafe_rec`). -/
def initAbstractBytes? (bs : List AbstractByte) : Option (List UInt8) :=
  bs.foldr
    (fun ab acc =>
      match ab with
      | .uninit => none
      | .init b _ =>
        match acc with
        | none => none
        | some rest => some (b :: rest))
    (some [])

theorem initAbstractBytes?_nil : initAbstractBytes? [] = some [] := rfl

theorem initAbstractBytes?_uninit (rest : List AbstractByte) :
    initAbstractBytes? (.uninit :: rest) = none := rfl

theorem initAbstractBytes?_init (b : UInt8) (prov : Option (Nat × Nat))
    (rest : List AbstractByte) :
    initAbstractBytes? (.init b prov :: rest) =
      match initAbstractBytes? rest with
      | none => none
      | some raw => some (b :: raw) := rfl

/-- Boolean equality: `(initAbstractBytes? bs).isSome` equals
`allBytesInitialized bs`. -/
theorem initAbstractBytes?_isSome_eq_allBytesInitialized :
    ∀ bs : List AbstractByte,
      (initAbstractBytes? bs).isSome = allBytesInitialized bs
  | [] => rfl
  | .uninit :: _ => rfl
  | .init b prov :: rest => by
    rw [initAbstractBytes?_init b prov rest, allBytesInitialized_init]
    have ih := initAbstractBytes?_isSome_eq_allBytesInitialized rest
    cases hRest : initAbstractBytes? rest with
    | none =>
      rw [hRest] at ih
      exact ih
    | some raw =>
      rw [hRest] at ih
      exact ih

/-- `initAbstractBytes? bs` succeeds iff `allBytesInitialized bs = true`. -/
theorem initAbstractBytes?_isSome_iff_allBytesInitialized
    (bs : List AbstractByte) :
    (initAbstractBytes? bs).isSome = true ↔ allBytesInitialized bs = true := by
  rw [initAbstractBytes?_isSome_eq_allBytesInitialized bs]

/-- `zeroInitBytes n` extracts to `List.replicate n 0`. -/
theorem initAbstractBytes?_zeroInitBytes :
    ∀ n : Nat, initAbstractBytes? (zeroInitBytes n) = some (List.replicate n 0)
  | 0 => rfl
  | k + 1 => by
    dsimp only [zeroInitBytes, List.replicate]
    rw [initAbstractBytes?_init, initAbstractBytes?_zeroInitBytes k]
    rfl

/-- Initialized byte extraction preserves byte-slice length. -/
theorem initAbstractBytes?_length :
    ∀ {bs : List AbstractByte} {raw : List UInt8},
      initAbstractBytes? bs = some raw → raw.length = bs.length
  | [], raw, hInit => by
    injection hInit with hEq
    subst hEq
    rfl
  | .uninit :: _, _, hInit => nomatch hInit
  | .init b prov :: rest, raw, hInit => by
    rw [initAbstractBytes?_init b prov rest] at hInit
    cases hRest : initAbstractBytes? rest with
    | none =>
      rw [hRest] at hInit
      nomatch hInit
    | some rawRest =>
      rw [hRest] at hInit
      injection hInit with hEq
      subst hEq
      exact congrArg Nat.succ (initAbstractBytes?_length hRest)

/-- `initAbstractBytes?` commutes with `takeAbstractBytes` / `List.take`. -/
theorem initAbstractBytes?_takeAbstractBytes :
    ∀ (idx : Nat) {bs : List AbstractByte} {raw : List UInt8},
      initAbstractBytes? bs = some raw →
      initAbstractBytes? (takeAbstractBytes idx bs) = some (raw.take idx)
  | 0, _, _, _ => rfl
  | _ + 1, [], raw, hInit => by
    injection hInit with hEq
    subst hEq
    rfl
  | _ + 1, .uninit :: _, _, hInit => nomatch hInit
  | k + 1, .init b prov :: rest, raw, hInit => by
    rw [initAbstractBytes?_init b prov rest] at hInit
    cases hRest : initAbstractBytes? rest with
    | none =>
      rw [hRest] at hInit
      nomatch hInit
    | some rawRest =>
      rw [hRest] at hInit
      injection hInit with hEq
      subst hEq
      dsimp only [takeAbstractBytes, List.take]
      rw [initAbstractBytes?_init b prov,
          initAbstractBytes?_takeAbstractBytes k hRest]

/-- `initAbstractBytes?` commutes with `dropAbstractBytes` / `List.drop`. -/
theorem initAbstractBytes?_dropAbstractBytes :
    ∀ (idx : Nat) {bs : List AbstractByte} {raw : List UInt8},
      initAbstractBytes? bs = some raw →
      initAbstractBytes? (dropAbstractBytes idx bs) = some (raw.drop idx)
  | 0, _, _, hInit => hInit
  | _ + 1, [], raw, hInit => by
    injection hInit with hEq
    subst hEq
    rfl
  | _ + 1, .uninit :: _, _, hInit => nomatch hInit
  | k + 1, .init b prov :: rest, raw, hInit => by
    rw [initAbstractBytes?_init b prov rest] at hInit
    cases hRest : initAbstractBytes? rest with
    | none =>
      rw [hRest] at hInit
      nomatch hInit
    | some rawRest =>
      rw [hRest] at hInit
      injection hInit with hEq
      subst hEq
      dsimp only [dropAbstractBytes, List.drop]
      exact initAbstractBytes?_dropAbstractBytes k hRest

/-- `initAbstractBytes?` commutes with `appendAbstractBytes` / `List.append`. -/
theorem initAbstractBytes?_appendAbstractBytes :
    ∀ {xs ys : List AbstractByte} {rx ry : List UInt8},
      initAbstractBytes? xs = some rx →
      initAbstractBytes? ys = some ry →
      initAbstractBytes? (appendAbstractBytes xs ys) = some (rx ++ ry)
  | [], _, rx, _, hx, hy => by
    injection hx with hEq
    subst hEq
    exact hy
  | .uninit :: _, _, _, _, hx, _ => nomatch hx
  | .init b prov :: xs, ys, rx, ry, hx, hy => by
    rw [initAbstractBytes?_init b prov xs] at hx
    cases hRest : initAbstractBytes? xs with
    | none =>
      rw [hRest] at hx
      nomatch hx
    | some rxRest =>
      rw [hRest] at hx
      injection hx with hEq
      subst hEq
      dsimp only [appendAbstractBytes, List.cons_append]
      rw [initAbstractBytes?_init b prov,
          initAbstractBytes?_appendAbstractBytes hRest hy]

/-- Semantic byte-slice validator for `zerocopy`'s `TryFromBytes for str` over
`V2026_06_01` `AbstractByte`s: every byte must be initialized and form valid
RFC 3629 UTF-8. -/
def strTryFromBytesCheck (bs : List AbstractByte) : Bool :=
  match initAbstractBytes? bs with
  | some raw => validUtf8Bytes raw
  | none => false

/-- Characterization of `strTryFromBytesCheck bs = true`. -/
theorem strTryFromBytesCheck_eq_true_iff (bs : List AbstractByte) :
    strTryFromBytesCheck bs = true ↔
      ∃ raw, initAbstractBytes? bs = some raw ∧ validUtf8Bytes raw = true := by
  dsimp only [strTryFromBytesCheck]
  cases hInit : initAbstractBytes? bs with
  | none =>
    constructor
    · intro h
      nomatch h
    · intro h
      rcases h with ⟨_, hEq, _⟩
      nomatch hEq
  | some raw =>
    constructor
    · intro hValid
      exact ⟨raw, rfl, hValid⟩
    · intro h
      rcases h with ⟨raw', hEq, hValid⟩
      injection hEq with hRaw
      subst hRaw
      exact hValid

/-- Any byte slice passing `strTryFromBytesCheck` is fully initialized. -/
theorem strTryFromBytesCheck_implies_allBytesInitialized
    {bs : List AbstractByte} (hValid : strTryFromBytesCheck bs = true) :
    allBytesInitialized bs = true := by
  rcases (strTryFromBytesCheck_eq_true_iff bs).mp hValid with ⟨raw, hInit, _⟩
  rw [← initAbstractBytes?_isSome_eq_allBytesInitialized bs, hInit]
  rfl

private theorem runUtf8State_replicate_zero :
    ∀ n : Nat, runUtf8State .ready (List.replicate n (0 : UInt8)) = .ready
  | 0 => rfl
  | k + 1 => runUtf8State_replicate_zero k

/-- `zerocopy` `FromZeros for str`: `zeroInitBytes n` always passes
`strTryFromBytesCheck` for every byte length `n`. -/
theorem zerocopy_str_isFromZeros (n : Nat) :
    strTryFromBytesCheck (zeroInitBytes n) = true := by
  dsimp only [strTryFromBytesCheck]
  rw [initAbstractBytes?_zeroInitBytes n]
  dsimp only [validUtf8Bytes]
  rw [runUtf8State_replicate_zero n]
  rfl

/-- `core::str::split_at_checked` soundness & completeness on `TryFromBytes`-
validated `str` bytes: splitting at `idx ≤ raw.length` yields two valid UTF-8
byte slices iff `isUtf8CharBoundary raw idx`. -/
theorem core_str_split_at_checked_iff
    {bs : List AbstractByte} {raw : List UInt8} {idx : Nat}
    (hInit : initAbstractBytes? bs = some raw)
    (hValid : strTryFromBytesCheck bs = true) (hIdx : idx ≤ raw.length) :
    (validUtf8Bytes (raw.take idx) && validUtf8Bytes (raw.drop idx)) =
      isUtf8CharBoundary raw idx := by
  dsimp only [strTryFromBytesCheck] at hValid
  rw [hInit] at hValid
  exact validUtf8_take_drop_iff_charBoundary hValid hIdx

/-- Direct `AbstractByte`-level `core::str::split_at_checked` theorem over
`takeAbstractBytes` and `dropAbstractBytes`. -/
theorem core_str_split_at_checked_abstractBytes_iff
    {bs : List AbstractByte} {raw : List UInt8} {idx : Nat}
    (hInit : initAbstractBytes? bs = some raw)
    (hValid : strTryFromBytesCheck bs = true) (hIdx : idx ≤ bs.length) :
    (strTryFromBytesCheck (takeAbstractBytes idx bs) &&
      strTryFromBytesCheck (dropAbstractBytes idx bs)) =
      isUtf8CharBoundary raw idx := by
  have hIdxRaw : idx ≤ raw.length := by
    rw [initAbstractBytes?_length hInit]
    exact hIdx
  dsimp only [strTryFromBytesCheck]
  rw [initAbstractBytes?_takeAbstractBytes idx hInit,
      initAbstractBytes?_dropAbstractBytes idx hInit]
  exact core_str_split_at_checked_iff hInit hValid hIdxRaw

private theorem runUtf8State_append_local :
    ∀ (xs ys : List UInt8) (st : Utf8State),
      runUtf8State st (xs ++ ys) = runUtf8State (runUtf8State st xs) ys
  | [], _, _ => rfl
  | b :: xs, ys, st => runUtf8State_append_local xs ys (utf8StepState st b).1

private theorem runUtf8State_ready_of_valid {bs : List UInt8}
    (h : validUtf8Bytes bs = true) :
    runUtf8State .ready bs = .ready := by
  dsimp only [validUtf8Bytes, isReadyUtf8State] at h
  revert h
  cases runUtf8State .ready bs with
  | ready => intro _; rfl
  | need1 _ | need2 _ _ _ | need3 _ _ _ | err => intro hBad; nomatch hBad

/-- Concatenating two `strTryFromBytesCheck`-valid `AbstractByte` slices
preserves `strTryFromBytesCheck`. -/
theorem strTryFromBytesCheck_appendAbstractBytes
    {xs ys : List AbstractByte}
    (hx : strTryFromBytesCheck xs = true)
    (hy : strTryFromBytesCheck ys = true) :
    strTryFromBytesCheck (appendAbstractBytes xs ys) = true := by
  rcases (strTryFromBytesCheck_eq_true_iff xs).mp hx with ⟨rx, hIx, hVx⟩
  rcases (strTryFromBytesCheck_eq_true_iff ys).mp hy with ⟨ry, hIy, hVy⟩
  dsimp only [strTryFromBytesCheck]
  rw [initAbstractBytes?_appendAbstractBytes hIx hIy]
  dsimp only [validUtf8Bytes]
  rw [runUtf8State_append_local rx ry .ready, runUtf8State_ready_of_valid hVx,
      runUtf8State_ready_of_valid hVy]
  rfl

/-- `strTryFromBytesCheck` is invariant under provenance changes that preserve
the extracted raw byte sequence. -/
theorem strTryFromBytesCheck_of_initAbstractBytes?_eq
    {bs1 bs2 : List AbstractByte}
    (hEq : initAbstractBytes? bs1 = initAbstractBytes? bs2) :
    strTryFromBytesCheck bs1 = strTryFromBytesCheck bs2 := by
  dsimp only [strTryFromBytesCheck]
  rw [hEq]

/-- `initAbstractBytes?` commutes with `V2026_06_01` `sliceAbstractBytes` on
every in-bounds span `off + len ≤ bs.length`. -/
theorem initAbstractBytes?_sliceAbstractBytes
    {bs : List AbstractByte} {raw : List UInt8} (off len : Nat)
    (hInit : initAbstractBytes? bs = some raw)
    (hBound : off + len ≤ bs.length) :
    sliceAbstractBytes bs off len =
      some (takeAbstractBytes len (dropAbstractBytes off bs)) ∧
    initAbstractBytes? (takeAbstractBytes len (dropAbstractBytes off bs)) =
      some ((raw.drop off).take len) := by
  have hBle : Nat.ble (Nat.add off len) (length bs) = true :=
    (nat_ble_iff (off + len) bs.length).mpr hBound
  refine ⟨?_, ?_⟩
  · dsimp only [sliceAbstractBytes]
    rw [hBle]
  · exact initAbstractBytes?_takeAbstractBytes len
      (initAbstractBytes?_dropAbstractBytes off hInit)

private theorem nat_beq_false_of_ne_local {a b : Nat} (hNe : a ≠ b) :
    Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq h))

private theorem listNth_take_of_lt {α : Type} :
    ∀ (idx n : Nat) (xs : List α),
      idx < n → listNth (xs.take n) idx = listNth xs idx
  | 0, 0, _, h => nomatch h
  | 0, _ + 1, [], _ => rfl
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _, h => nomatch h
  | _ + 1, _ + 1, [], _ => rfl
  | k + 1, m + 1, _ :: rest, h =>
    listNth_take_of_lt k m rest (Nat.lt_of_succ_lt_succ h)

private theorem list_take_length_of_le {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => nomatch h
  | k + 1, _ :: rest, h =>
    congrArg Nat.succ (list_take_length_of_le k rest (Nat.le_of_succ_le_succ h))

private theorem list_drop_take_eq_take_drop {α : Type} :
    ∀ (off len : Nat) (xs : List α),
      (xs.drop off).take len = (xs.take (off + len)).drop off
  | 0, len, xs => by
    rw [Nat.zero_add]
    rfl
  | _ + 1, len, [] => by
    rw [Nat.succ_add]
    cases len <;> rfl
  | k + 1, len, _ :: rest => by
    rw [Nat.succ_add]
    exact list_drop_take_eq_take_drop k len rest

/-- `core::str::get` (`&s[off..off+len]`) substring slicing soundness over
`V2026_06_01` `sliceAbstractBytes`: slicing a `strTryFromBytesCheck`-valid
`AbstractByte` sequence between two UTF-8 character boundaries yields a
`strTryFromBytesCheck`-valid subslice. -/
theorem strTryFromBytesCheck_sliceAbstractBytes
    {bs : List AbstractByte} {raw : List UInt8} (off len : Nat)
    (hInit : initAbstractBytes? bs = some raw)
    (hValid : strTryFromBytesCheck bs = true)
    (hBound : off + len ≤ bs.length)
    (hStart : isUtf8CharBoundary raw off = true)
    (hEnd : isUtf8CharBoundary raw (off + len) = true) :
    ∃ sub,
      sliceAbstractBytes bs off len = some sub ∧
      initAbstractBytes? sub = some ((raw.drop off).take len) ∧
      strTryFromBytesCheck sub = true := by
  have hBoundRaw : off + len ≤ raw.length := by
    rw [initAbstractBytes?_length hInit]
    exact hBound
  have hEndSplit := core_str_split_at_checked_iff hInit hValid hBoundRaw
  rw [hEnd] at hEndSplit
  have hPrefValid : validUtf8Bytes (raw.take (off + len)) = true :=
    bool_and_left hEndSplit
  have hPrefLen : (raw.take (off + len)).length = off + len :=
    list_take_length_of_le (off + len) raw hBoundRaw
  have hOffLePref : off ≤ (raw.take (off + len)).length := by
    rw [hPrefLen]
    exact Nat.le_add_right off len
  have hStartPref : isUtf8CharBoundary (raw.take (off + len)) off = true := by
    cases len with
    | zero =>
      dsimp only [isUtf8CharBoundary]
      rw [hPrefLen, Nat.add_zero, nat_beq_refl]
    | succ m =>
      have hOffLtSum : off < off + (m + 1) :=
        Nat.lt_add_of_pos_right (Nat.zero_lt_succ m)
      have hOffLtRaw : off < raw.length :=
        Nat.lt_of_lt_of_le hOffLtSum hBoundRaw
      have hNeRaw : Nat.beq off raw.length = false :=
        nat_beq_false_of_ne_local (Nat.ne_of_lt hOffLtRaw)
      have hNePref :
          Nat.beq off (raw.take (off + (m + 1))).length = false := by
        rw [hPrefLen]
        exact nat_beq_false_of_ne_local (Nat.ne_of_lt hOffLtSum)
      dsimp only [isUtf8CharBoundary] at hStart ⊢
      rw [hNeRaw] at hStart
      rw [hNePref, listNth_take_of_lt off (off + (m + 1)) raw hOffLtSum]
      exact hStart
  have hSubSplit := validUtf8_take_drop_iff_charBoundary hPrefValid hOffLePref
  rw [hStartPref] at hSubSplit
  have hSubValid : validUtf8Bytes ((raw.drop off).take len) = true := by
    rw [list_drop_take_eq_take_drop off len raw]
    exact bool_and_right hSubSplit
  have hSlice := initAbstractBytes?_sliceAbstractBytes off len hInit hBound
  refine ⟨takeAbstractBytes len (dropAbstractBytes off bs), hSlice.1,
    hSlice.2, ?_⟩
  dsimp only [strTryFromBytesCheck]
  rw [hSlice.2]
  exact hSubValid

/-! ## 3. Direct `Anneal.BitValidity` `char` & 4-Byte Little-Endian Bridges -/

/-- Every Unicode scalar value satisfies `u ≤ 0x10FFFF`. -/
theorem le_maxUnicodeScalar_of_isUnicodeScalarNat {u : Nat}
    (h : isUnicodeScalarNat u = true) : u ≤ 0x10FFFF := by
  dsimp only [isUnicodeScalarNat] at h
  cases hLt : Nat.blt u 0xD800 with
  | true =>
    exact Nat.le_trans (Nat.le_of_lt ((nat_blt_iff u 0xD800).mp hLt)) leRfl
  | false =>
    rw [hLt, Bool.false_or] at h
    exact (nat_ble_iff u 0x10FFFF).mp (bool_and_right h)

/-- Every Unicode scalar value fits in a 32-bit unsigned word (`u < 2^32`). -/
theorem lt_u32_of_isUnicodeScalarNat {u : Nat}
    (h : isUnicodeScalarNat u = true) : u < 0x100000000 :=
  Nat.lt_of_le_of_lt (le_maxUnicodeScalar_of_isUnicodeScalarNat h) ltRfl

private theorem recons256 (x : Nat) :
    Nat.mod x 256 + 256 * Nat.div x 256 = x := by
  rw [Nat.add_comm]
  exact nat_div_add_mod x 256

/-- Constructive (`[propext]`-only) 4-byte little-endian roundtrip for any
32-bit unsigned value `u < 2^32`. -/
theorem decodeLittleEndianBytes_encode4_of_lt (u : Nat)
    (prov : Option (Nat × Nat)) (hLt : u < 0x100000000) :
    decodeLittleEndianBytes (encodeLittleEndianBytes u 4 prov) =
      some (u, prov) := by
  let u1 := Nat.div u 256
  let u2 := Nat.div u1 256
  let u3 := Nat.div u2 256
  have hU1 : u1 < 0x1000000 := nat_div_lt_of_lt_mul hLt
  have hU2 : u2 < 0x10000 := nat_div_lt_of_lt_mul hU1
  have hU3 : u3 < 256 := nat_div_lt_of_lt_mul hU2
  have hBits :
      Nat.add (UInt8.ofNat u).toNat
        (Nat.mul 256
          (Nat.add (UInt8.ofNat u1).toNat
            (Nat.mul 256
              (Nat.add (UInt8.ofNat u2).toNat
                (Nat.mul 256
                  (Nat.add (UInt8.ofNat u3).toNat (Nat.mul 256 0))))))) =
        u := by
    rw [u8_toNat_ofNat_of_lt hU3, u8_toNat_ofNat u2, u8_toNat_ofNat u1,
        u8_toNat_ofNat u]
    change
      Nat.mod u 256 +
        256 * (Nat.mod u1 256 + 256 * (Nat.mod u2 256 + 256 * u3)) = u
    rw [recons256 u2, recons256 u1, recons256 u]
  cases prov with
  | none =>
    exact congrArg (fun k => some (k, (none : Option (Nat × Nat)))) hBits
  | some p =>
    exact congrArg (fun k => some (k, some p)) hBits

/-- 4-byte `decodeScalarBytes` roundtrip for any `u < 2^32` (`[propext]`). -/
theorem decodeScalarBytes_encode4_of_lt (u : Nat)
    (prov : Option (Nat × Nat)) (signed : Bool) (hLt : u < 0x100000000) :
    decodeScalarBytes (encodeLittleEndianBytes u 4 prov) signed =
      some (⟨u, 4⟩, prov) := by
  unfold decodeScalarBytes
  rw [length_encodeLittleEndianBytes prov 4 u,
      decodeLittleEndianBytes_encode4_of_lt u prov hLt]

/-- Any Unicode scalar `u` roundtrips through 4-byte `encodeScalarBytes` and
`decodeScalarBytes`. -/
theorem unicodeScalar_encode_decode_scalarBytes {u : Nat}
    (hScalar : isUnicodeScalarNat u = true) (prov : Option (Nat × Nat))
    (signed : Bool) :
    ∃ cbs,
      encodeScalarBytes ⟨u, 4⟩ prov = some cbs ∧
      decodeScalarBytes cbs signed = some (⟨u, 4⟩, prov) :=
  ⟨encodeLittleEndianBytes u 4 prov, rfl,
   decodeScalarBytes_encode4_of_lt u prov signed
     (lt_u32_of_isUnicodeScalarNat hScalar)⟩

/-- Any Unicode scalar `u` encodes cleanly under `encodeValueToBytes` for
`char`. -/
theorem unicodeScalar_encodeValueToBytes_char {u : Nat}
    (hScalar : isUnicodeScalarNat u = true) (layouts : LayoutTable)
    (idx : LayoutIdx) :
    encodeValueToBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx } (.scalar ⟨u, 4⟩) =
      some (encodeLittleEndianBytes u 4 none) := by
  have hValid : isValidCharCode u = true := by
    rw [← isUnicodeScalarNat_eq_isValidCharCode u]
    exact hScalar
  dsimp only [defaultCodecFuel, encodeValueToBytes]
  rw [hValid]
  rfl

/-- Any Unicode scalar `u` decodes cleanly under `decodeValueFromBytes` for
`char` from its 4-byte little-endian representation. -/
theorem unicodeScalar_decodeValueFromBytes_char {u : Nat}
    (hScalar : isUnicodeScalarNat u = true) (layouts : LayoutTable)
    (idx : LayoutIdx) (prov : Option (Nat × Nat)) :
    decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx }
      (encodeLittleEndianBytes u 4 prov) =
      some (.scalar ⟨u, 4⟩) := by
  have hValid : isValidCharCode u = true := by
    rw [← isUnicodeScalarNat_eq_isValidCharCode u]
    exact hScalar
  dsimp only [defaultCodecFuel, decodeValueFromBytes]
  rw [length_encodeLittleEndianBytes prov 4 u,
      decodeScalarBytes_encode4_of_lt u prov false
        (lt_u32_of_isUnicodeScalarNat hScalar)]
  dsimp only
  rw [hValid]

/-- Combined scalar validity and 4-byte `char` codec roundtrip for any
`isUnicodeScalarNat u = true`. -/
theorem unicodeScalar_char_roundtrip {u : Nat}
    (hScalar : isUnicodeScalarNat u = true) (layouts : LayoutTable)
    (idx : LayoutIdx) (prov : Option (Nat × Nat)) :
    isValidCharCode u = true ∧
    ∃ cbs,
      encodeScalarBytes ⟨u, 4⟩ prov = some cbs ∧
      decodeScalarBytes cbs false = some (⟨u, 4⟩, prov) ∧
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } cbs =
        some (.scalar ⟨u, 4⟩) := by
  have hValid : isValidCharCode u = true := by
    rw [← isUnicodeScalarNat_eq_isValidCharCode u]
    exact hScalar
  exact ⟨hValid, encodeLittleEndianBytes u 4 prov, rfl,
    decodeScalarBytes_encode4_of_lt u prov false
      (lt_u32_of_isUnicodeScalarNat hScalar),
    unicodeScalar_decodeValueFromBytes_char hScalar layouts idx prov⟩

/-- Every scalar `u` decoded by `decodeUtf8` satisfies `isValidCharCode`,
roundtrips through `encodeScalarBytes` / `decodeScalarBytes`, and decodes under
`decodeValueFromBytes` for `char`. -/
theorem decodeUtf8_scalar_char_roundtrip {bs : List UInt8} {us : List Nat}
    {u : Nat} (hDec : decodeUtf8 bs = some us) (hMem : u ∈ us)
    (layouts : LayoutTable) (idx : LayoutIdx) (prov : Option (Nat × Nat)) :
    isValidCharCode u = true ∧
    ∃ cbs,
      encodeScalarBytes ⟨u, 4⟩ prov = some cbs ∧
      decodeScalarBytes cbs false = some (⟨u, 4⟩, prov) ∧
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } cbs =
        some (.scalar ⟨u, 4⟩) := by
  have hScalar : isUnicodeScalarNat u = true :=
    (allUnicodeScalarB_eq_true_iff_forall_mem us).mp
      (decodeUtf8_allUnicodeScalar hDec) u hMem
  exact unicodeScalar_char_roundtrip hScalar layouts idx prov

/-- Every scalar `u` produced by decoding `encodeUtf8LossyFromUtf16 u16`
satisfies `isValidCharCode`, roundtrips through `encodeScalarBytes` /
`decodeScalarBytes`, and decodes under `decodeValueFromBytes` for `char`. -/
theorem utf16Lossy_scalar_char_roundtrip (u16 : List UInt16) {us : List Nat}
    {u : Nat} (hDec : decodeUtf8 (encodeUtf8LossyFromUtf16 u16) = some us)
    (hMem : u ∈ us) (layouts : LayoutTable) (idx : LayoutIdx)
    (prov : Option (Nat × Nat)) :
    isValidCharCode u = true ∧
    ∃ cbs,
      encodeScalarBytes ⟨u, 4⟩ prov = some cbs ∧
      decodeScalarBytes cbs false = some (⟨u, 4⟩, prov) ∧
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } cbs =
        some (.scalar ⟨u, 4⟩) :=
  decodeUtf8_scalar_char_roundtrip hDec hMem layouts idx prov

/-- `Anneal.BitValidity.char_isTryFromBytes` transported directly to
`Anneal.Codec.Utf.isUnicodeScalarNat`. -/
theorem char_isTryFromBytes_isUnicodeScalarNat (layouts : LayoutTable)
    (idx : LayoutIdx) :
    IsTryFromBytes layouts { kind := .char, layoutIdx := idx }
      (fun v =>
        ∃ bits, isUnicodeScalarNat bits = true ∧ v = .scalar ⟨bits, 4⟩) := by
  rcases char_isTryFromBytes layouts idx with ⟨sz, hSz, hPred⟩
  refine ⟨sz, hSz, fun bs v hDec => ?_⟩
  rcases hPred bs v hDec with ⟨bits, hValid, hV⟩
  rw [← isUnicodeScalarNat_eq_isValidCharCode bits] at hValid
  exact ⟨bits, hValid, hV⟩

/-- Any value decoded at `char` by `decodeValueFromBytes` roundtrips through
`Anneal.Codec.Utf` UTF-8 encoding and decoding (bridging `char_isTryFromBytes`
back into RFC 3629 UTF-8). -/
theorem char_decodeValueFromBytes_utf8_roundtrip (layouts : LayoutTable)
    (idx : LayoutIdx) {bs : List AbstractByte} {v : Value}
    (hDec :
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } bs = some v) :
    ∃ u,
      isUnicodeScalarNat u = true ∧
      v = .scalar ⟨u, 4⟩ ∧
      decodeUtf8 (encodeUtf8 [u]) = some [u] ∧
      validUtf8Bytes (encodeUtf8 [u]) = true := by
  rcases char_isTryFromBytes_isUnicodeScalarNat layouts idx with ⟨_, _, hPred⟩
  rcases hPred bs v hDec with ⟨u, hScalar, hV⟩
  have hAll : AllUnicodeScalar [u] := by
    dsimp only [AllUnicodeScalar, allUnicodeScalarB, List.foldr]
    rw [hScalar]
    rfl
  exact ⟨u, hScalar, hV, decodeUtf8_encodeUtf8 hAll,
    validUtf8Bytes_encodeUtf8 hAll⟩

/-- Direct bridge to `Anneal.BitValidity.char_isIntoBytes`: encoding any
Unicode scalar at `char` yields 4 initialized bytes extractable by
`initAbstractBytes?`. -/
theorem char_isIntoBytes_unicodeScalar_bytes (layouts : LayoutTable)
    (idx : LayoutIdx) {u : Nat} (hScalar : isUnicodeScalarNat u = true) :
    ∃ bs raw,
      encodeValueToBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } (.scalar ⟨u, 4⟩) = some bs ∧
      length bs = 4 ∧
      allBytesInitialized bs = true ∧
      initAbstractBytes? bs = some raw ∧
      raw.length = 4 := by
  rcases char_isIntoBytes layouts idx with ⟨sz, hSz, hEncProps⟩
  have hSz4 : sz = 4 := by
    dsimp only [rigidTyByteSize, rigidTyKindByteSize] at hSz
    injection hSz with hEq
    exact hEq.symm
  have hEnc := unicodeScalar_encodeValueToBytes_char hScalar layouts idx
  have hProps :=
    hEncProps (.scalar ⟨u, 4⟩) (encodeLittleEndianBytes u 4 none) hEnc
  have hLen4 : length (encodeLittleEndianBytes u 4 none) = 4 := by
    rw [hProps.1, hSz4]
  have hIsSome :
      (initAbstractBytes? (encodeLittleEndianBytes u 4 none)).isSome = true :=
    (initAbstractBytes?_isSome_iff_allBytesInitialized _).mpr hProps.2
  cases hInit : initAbstractBytes? (encodeLittleEndianBytes u 4 none) with
  | none =>
    rw [hInit] at hIsSome
    nomatch hIsSome
  | some raw =>
    refine ⟨encodeLittleEndianBytes u 4 none, raw, hEnc, hLen4, hProps.2,
      hInit, ?_⟩
    rw [initAbstractBytes?_length hInit]
    exact hLen4

/-- Combined `FromZeros` bridge for both `char` (`char_isFromZeros`) and `str`
(`zerocopy_str_isFromZeros`). -/
theorem char_isFromZeros_and_str_isFromZeros (layouts : LayoutTable)
    (idx : LayoutIdx) (n : Nat) :
    IsFromZeros layouts { kind := .char, layoutIdx := idx } ∧
    strTryFromBytesCheck (zeroInitBytes n) = true :=
  ⟨char_isFromZeros layouts idx, zerocopy_str_isFromZeros n⟩

/-- Any 32-bit non-scalar (`u < 2^32`, `isUnicodeScalarNat u = false`) fails
both `isValidCharCode` and `decodeValueFromBytes` for `char`. -/
theorem decodeValueFromBytes_char_eq_none_of_invalid_scalar {u : Nat}
    (hLt : u < 0x100000000) (hInvalid : isUnicodeScalarNat u = false)
    (layouts : LayoutTable) (idx : LayoutIdx) (prov : Option (Nat × Nat)) :
    isValidCharCode u = false ∧
    decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx }
      (encodeLittleEndianBytes u 4 prov) = none := by
  have hCharFalse : isValidCharCode u = false := by
    rw [← isUnicodeScalarNat_eq_isValidCharCode u]
    exact hInvalid
  refine ⟨hCharFalse, ?_⟩
  dsimp only [defaultCodecFuel, decodeValueFromBytes]
  rw [length_encodeLittleEndianBytes prov 4 u,
      decodeScalarBytes_encode4_of_lt u prov false hLt]
  dsimp only
  rw [hCharFalse]

/-- Any 32-bit non-scalar fails `encodeValueToBytes` for `char`. -/
theorem encodeValueToBytes_char_eq_none_of_invalid_scalar {u : Nat}
    (hInvalid : isUnicodeScalarNat u = false) (layouts : LayoutTable)
    (idx : LayoutIdx) :
    encodeValueToBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx } (.scalar ⟨u, 4⟩) = none := by
  have hCharFalse : isValidCharCode u = false := by
    rw [← isUnicodeScalarNat_eq_isValidCharCode u]
    exact hInvalid
  dsimp only [defaultCodecFuel, encodeValueToBytes]
  rw [hCharFalse]
  rfl

/-- Any 32-bit non-scalar `u` constructively witnesses
`¬ IsFromBytes layouts { kind := .char, layoutIdx := idx }`. -/
theorem char_not_isFromBytes_of_invalid_scalar {u : Nat}
    (hLt : u < 0x100000000) (hInvalid : isUnicodeScalarNat u = false)
    (layouts : LayoutTable) (idx : LayoutIdx) :
    ¬ IsFromBytes layouts { kind := .char, layoutIdx := idx } := by
  intro hFrom
  rcases hFrom with ⟨sz, hSz, hDecAll⟩
  dsimp only [rigidTyByteSize, rigidTyKindByteSize] at hSz
  injection hSz with hSz4
  subst hSz4
  let hBytes := encodeLittleEndianBytes u 4 none
  rcases hDecAll hBytes (length_encodeLittleEndianBytes none 4 u)
    (allBytesInitialized_encodeLittleEndianBytes none 4 u) with ⟨v, hSome⟩
  have hNone :=
    (decodeValueFromBytes_char_eq_none_of_invalid_scalar hLt hInvalid
      layouts idx none).2
  rw [hNone] at hSome
  nomatch hSome

/-- Lower surrogate boundary `U+D800` fails `isUnicodeScalarNat`,
`isValidCharCode`, and `decodeValueFromBytes` for `char`, witnessing
`char_not_isFromBytes`. -/
theorem surrogate_lo_invalid_char (layouts : LayoutTable) (idx : LayoutIdx) :
    isUnicodeScalarNat 0xD800 = false ∧
    isValidCharCode 0xD800 = false ∧
    decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx }
      (encodeLittleEndianBytes 0xD800 4 none) = none ∧
    ¬ IsFromBytes layouts { kind := .char, layoutIdx := idx } :=
  ⟨rfl, rfl, rfl,
   char_not_isFromBytes_of_invalid_scalar (u := 0xD800) ltRfl rfl layouts idx⟩

/-- Upper surrogate boundary `U+DFFF` fails `isUnicodeScalarNat`,
`isValidCharCode`, and `decodeValueFromBytes` for `char`, witnessing
`char_not_isFromBytes`. -/
theorem surrogate_hi_invalid_char (layouts : LayoutTable) (idx : LayoutIdx) :
    isUnicodeScalarNat 0xDFFF = false ∧
    isValidCharCode 0xDFFF = false ∧
    decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx }
      (encodeLittleEndianBytes 0xDFFF 4 none) = none ∧
    ¬ IsFromBytes layouts { kind := .char, layoutIdx := idx } :=
  ⟨rfl, rfl, rfl,
   char_not_isFromBytes_of_invalid_scalar (u := 0xDFFF) ltRfl rfl layouts idx⟩

/-- First out-of-range code point `0x110000` fails `isUnicodeScalarNat`,
`isValidCharCode`, and `decodeValueFromBytes` for `char`, witnessing
`char_not_isFromBytes`. -/
theorem above_max_invalid_char (layouts : LayoutTable) (idx : LayoutIdx) :
    isUnicodeScalarNat 0x110000 = false ∧
    isValidCharCode 0x110000 = false ∧
    decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx }
      (encodeLittleEndianBytes 0x110000 4 none) = none ∧
    ¬ IsFromBytes layouts { kind := .char, layoutIdx := idx } :=
  ⟨rfl, rfl, rfl,
   char_not_isFromBytes_of_invalid_scalar (u := 0x110000) ltRfl rfl layouts idx⟩

/-! ## 3b. Exact `char` Characterizations & `str` -> `char` Bridges -/

/-- `V2026_06_01` `validateValueForTy?` at `char` on a 4-byte scalar agrees
identically with `isUnicodeScalarNat`. -/
theorem validateValueForTy?_char_eq_isUnicodeScalarNat (layouts : LayoutTable)
    (idx : LayoutIdx) (u : Nat) :
    validateValueForTy? layouts (some { kind := .char, layoutIdx := idx })
      (.scalar ⟨u, 4⟩) = isUnicodeScalarNat u := by
  rw [isUnicodeScalarNat_eq_isValidCharCode u]
  rfl

/-- `validateValueForTy?` at `char` rejects every scalar whose width is not
`4` bytes, even when its bits form a Unicode scalar value. -/
theorem validateValueForTy?_char_eq_false_of_width (layouts : LayoutTable)
    (idx : LayoutIdx) (u w : Nat) (hW : Nat.beq w 4 = false) :
    validateValueForTy? layouts (some { kind := .char, layoutIdx := idx })
      (.scalar ⟨u, w⟩) = false := by
  show Bool.and (Nat.beq w 4) (isValidCharCode u) = false
  rw [hW]
  rfl

/-- `Value`-universal exact characterization of `V2026_06_01`
`validateValueForTy?` at `char` (including non-scalar `Value` constructors). -/
theorem validateValueForTy?_char_eq_true_iff (layouts : LayoutTable)
    (idx : LayoutIdx) (v : Value) :
    validateValueForTy? layouts (some { kind := .char, layoutIdx := idx }) v =
      true ↔
      ∃ u, isUnicodeScalarNat u = true ∧ v = .scalar ⟨u, 4⟩ := by
  cases v with
  | unit =>
    exact ⟨(fun h => nomatch h), (fun ⟨_, _, hEq⟩ => nomatch hEq)⟩
  | ptr _ _ =>
    exact ⟨(fun h => nomatch h), (fun ⟨_, _, hEq⟩ => nomatch hEq)⟩
  | aggregate _ _ =>
    exact ⟨(fun h => nomatch h), (fun ⟨_, _, hEq⟩ => nomatch hEq)⟩
  | uninit =>
    exact ⟨(fun h => nomatch h), (fun ⟨_, _, hEq⟩ => nomatch hEq)⟩
  | scalar sv =>
    cases sv with
    | mk bits sz =>
      constructor
      · intro hVal
        change Bool.and (Nat.beq sz 4) (isValidCharCode bits) = true at hVal
        have hSz : sz = 4 := nat_eq_of_beq (bool_and_left hVal)
        have hChar : isValidCharCode bits = true := bool_and_right hVal
        rw [← isUnicodeScalarNat_eq_isValidCharCode bits] at hChar
        subst hSz
        exact ⟨bits, hChar, rfl⟩
      · intro hEx
        rcases hEx with ⟨u, hScalar, hEq⟩
        injection hEq with hSc
        injection hSc with hBits hSz
        subst hBits
        subst hSz
        rw [validateValueForTy?_char_eq_isUnicodeScalarNat layouts idx bits]
        exact hScalar

/-- `Value`-universal exact characterization of `encodeValueToBytes` at
`char`. -/
theorem encodeValueToBytes_char_eq_some_iff (layouts : LayoutTable)
    (idx : LayoutIdx) (v : Value) (bs : List AbstractByte) :
    encodeValueToBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx } v = some bs ↔
      ∃ u,
        isUnicodeScalarNat u = true ∧
        v = .scalar ⟨u, 4⟩ ∧
        bs = encodeLittleEndianBytes u 4 none := by
  cases v with
  | unit =>
    exact ⟨(fun h => nomatch h), (fun ⟨_, _, hEq, _⟩ => nomatch hEq)⟩
  | ptr _ _ =>
    exact ⟨(fun h => nomatch h), (fun ⟨_, _, hEq, _⟩ => nomatch hEq)⟩
  | aggregate _ _ =>
    exact ⟨(fun h => nomatch h), (fun ⟨_, _, hEq, _⟩ => nomatch hEq)⟩
  | uninit =>
    exact ⟨(fun h => nomatch h), (fun ⟨_, _, hEq, _⟩ => nomatch hEq)⟩
  | scalar sv =>
    cases sv with
    | mk bits sz =>
      constructor
      · intro hEnc
        dsimp only [defaultCodecFuel, encodeValueToBytes] at hEnc
        cases hCond : Bool.and (Nat.beq sz 4) (isValidCharCode bits) with
        | false =>
          rw [hCond] at hEnc
          nomatch hEnc
        | true =>
          rw [hCond] at hEnc
          have hSz : sz = 4 := nat_eq_of_beq (bool_and_left hCond)
          have hChar : isValidCharCode bits = true := bool_and_right hCond
          rw [← isUnicodeScalarNat_eq_isValidCharCode bits] at hChar
          subst hSz
          injection hEnc with hBs
          exact ⟨bits, hChar, rfl, hBs.symm⟩
      · intro hEx
        rcases hEx with ⟨u, hScalar, hV, hBs⟩
        injection hV with hSc
        injection hSc with hBits hSz
        subst hBits
        subst hSz
        subst hBs
        exact unicodeScalar_encodeValueToBytes_char hScalar layouts idx

/-- For every runtime `Value`, `encodeValueToBytes` at `char` succeeds iff
`validateValueForTy?` accepts `v` at `char`. -/
theorem encodeValueToBytes_char_isSome_eq_validateValueForTy?
    (layouts : LayoutTable) (idx : LayoutIdx) (v : Value) :
    (encodeValueToBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx } v).isSome =
      validateValueForTy? layouts (some { kind := .char, layoutIdx := idx })
        v := by
  cases hEnc :
      encodeValueToBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } v with
  | some bs =>
    rcases (encodeValueToBytes_char_eq_some_iff layouts idx v bs).mp hEnc with
      ⟨u, hScalar, hV, _⟩
    have hVal :=
      (validateValueForTy?_char_eq_true_iff layouts idx v).mpr ⟨u, hScalar, hV⟩
    rw [hVal]
    rfl
  | none =>
    cases hVal :
        validateValueForTy? layouts
          (some { kind := .char, layoutIdx := idx }) v with
    | false => rfl
    | true =>
      rcases (validateValueForTy?_char_eq_true_iff layouts idx v).mp hVal with
        ⟨u, hScalar, hV⟩
      have hSome :=
        (encodeValueToBytes_char_eq_some_iff layouts idx v
          (encodeLittleEndianBytes u 4 none)).mpr ⟨u, hScalar, hV, rfl⟩
      rw [hSome] at hEnc
      nomatch hEnc

/-- Every runtime `Value` decoded by `decodeValueFromBytes` at `char` passes
`validateValueForTy?` at `char`. -/
theorem decodeValueFromBytes_char_implies_validateValueForTy?
    (layouts : LayoutTable) (idx : LayoutIdx) {bs : List AbstractByte}
    {v : Value}
    (hDec :
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } bs = some v) :
    validateValueForTy? layouts (some { kind := .char, layoutIdx := idx }) v =
      true := by
  rcases char_isTryFromBytes_isUnicodeScalarNat layouts idx with ⟨_, _, hPred⟩
  rcases hPred bs v hDec with ⟨u, hScalar, hV⟩
  exact (validateValueForTy?_char_eq_true_iff layouts idx v).mpr
    ⟨u, hScalar, hV⟩

/-- Exact characterization: for every 32-bit `u`, `decodeValueFromBytes` at
`char` succeeds on the 4-byte little-endian encoding of `u` iff
`isUnicodeScalarNat u`. -/
theorem decodeValueFromBytes_char_encode4_isSome {u : Nat}
    (hLt : u < 0x100000000) (layouts : LayoutTable) (idx : LayoutIdx)
    (prov : Option (Nat × Nat)) :
    (decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx }
      (encodeLittleEndianBytes u 4 prov)).isSome = isUnicodeScalarNat u := by
  cases hS : isUnicodeScalarNat u with
  | true =>
    rw [unicodeScalar_decodeValueFromBytes_char hS layouts idx prov]
    rfl
  | false =>
    rw [(decodeValueFromBytes_char_eq_none_of_invalid_scalar hLt hS layouts
      idx prov).2]
    rfl

/-- Exact characterization: `encodeValueToBytes` at `char` succeeds on a
4-byte scalar iff `isUnicodeScalarNat u` (no width bound required). -/
theorem encodeValueToBytes_char_isSome (layouts : LayoutTable)
    (idx : LayoutIdx) (u : Nat) :
    (encodeValueToBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx } (.scalar ⟨u, 4⟩)).isSome =
      isUnicodeScalarNat u := by
  cases hS : isUnicodeScalarNat u with
  | true =>
    rw [unicodeScalar_encodeValueToBytes_char hS layouts idx]
    rfl
  | false =>
    rw [encodeValueToBytes_char_eq_none_of_invalid_scalar hS layouts idx]
    rfl

/-- `u` is accepted as a `char` by every `V2026_06_01` check: `isValidCharCode`,
`validateValueForTy?`, `encodeValueToBytes`, `decodeScalarBytes`, and
`decodeValueFromBytes` for arbitrary provenance. -/
def CharScalarOk (layouts : LayoutTable) (idx : LayoutIdx) (u : Nat) : Prop :=
  isValidCharCode u = true ∧
  validateValueForTy? layouts (some { kind := .char, layoutIdx := idx })
    (.scalar ⟨u, 4⟩) = true ∧
  encodeValueToBytes defaultCodecFuel layouts
    { kind := .char, layoutIdx := idx } (.scalar ⟨u, 4⟩) =
    some (encodeLittleEndianBytes u 4 none) ∧
  ∀ prov : Option (Nat × Nat),
    decodeScalarBytes (encodeLittleEndianBytes u 4 prov) false =
      some (⟨u, 4⟩, prov) ∧
    decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx }
      (encodeLittleEndianBytes u 4 prov) = some (.scalar ⟨u, 4⟩)

/-- `CharScalarOk` holds exactly on the Unicode scalar values. -/
theorem charScalarOk_iff_isUnicodeScalarNat (layouts : LayoutTable)
    (idx : LayoutIdx) (u : Nat) :
    CharScalarOk layouts idx u ↔ isUnicodeScalarNat u = true := by
  constructor
  · intro h
    rw [isUnicodeScalarNat_eq_isValidCharCode u]
    exact h.1
  · intro hS
    refine ⟨?_, ?_, unicodeScalar_encodeValueToBytes_char hS layouts idx,
      fun prov =>
        ⟨decodeScalarBytes_encode4_of_lt u prov false
           (lt_u32_of_isUnicodeScalarNat hS),
         unicodeScalar_decodeValueFromBytes_char hS layouts idx prov⟩⟩
    · rw [← isUnicodeScalarNat_eq_isValidCharCode u]
      exact hS
    · rw [validateValueForTy?_char_eq_isUnicodeScalarNat layouts idx u]
      exact hS

/-- Every scalar decoded by `decodeUtf8` is accepted as a `char`. -/
theorem decodeUtf8_charScalarOk {bs : List UInt8} {us : List Nat}
    (hDec : decodeUtf8 bs = some us) (layouts : LayoutTable)
    (idx : LayoutIdx) :
    ∀ u, u ∈ us → CharScalarOk layouts idx u := fun u hMem =>
  (charScalarOk_iff_isUnicodeScalarNat layouts idx u).mpr
    ((allUnicodeScalarB_eq_true_iff_forall_mem us).mp
      (decodeUtf8_allUnicodeScalar hDec) u hMem)

/-- Exact non-existential UTF-16 -> `char` validity: every scalar produced by
`decodeUtf16Lossy u16` satisfies `CharScalarOk`. -/
theorem decodeUtf16Lossy_charScalarOk (u16 : List UInt16)
    (layouts : LayoutTable) (idx : LayoutIdx) :
    ∀ u, u ∈ decodeUtf16Lossy u16 → CharScalarOk layouts idx u :=
  decodeUtf8_charScalarOk (decodeUtf8_encodeUtf8LossyFromUtf16 u16)
    layouts idx

/-- Unconditional: `encodeUtf8LossyFromUtf16 u16` always decodes, and every
decoded scalar (surrogate pairs and `U+FFFD` replacements alike) is accepted
as a `char`. -/
theorem encodeUtf8LossyFromUtf16_charScalarOk (u16 : List UInt16)
    (layouts : LayoutTable) (idx : LayoutIdx) :
    ∃ us,
      decodeUtf8 (encodeUtf8LossyFromUtf16 u16) = some us ∧
      ∀ u, u ∈ us → CharScalarOk layouts idx u :=
  ⟨decodeUtf16Lossy u16, decodeUtf8_encodeUtf8LossyFromUtf16 u16,
   decodeUtf16Lossy_charScalarOk u16 layouts idx⟩

/-- A byte slice passes `strTryFromBytesCheck` iff it is fully initialized
and its raw bytes decode under `decodeUtf8`. -/
theorem strTryFromBytesCheck_eq_true_iff_decodeUtf8 (bs : List AbstractByte) :
    strTryFromBytesCheck bs = true ↔
      ∃ raw us,
        initAbstractBytes? bs = some raw ∧ decodeUtf8 raw = some us := by
  rw [strTryFromBytesCheck_eq_true_iff bs]
  constructor
  · intro h
    rcases h with ⟨raw, hInit, hValid⟩
    rw [validUtf8Bytes_eq_isSome_decodeUtf8 raw] at hValid
    cases hDec : decodeUtf8 raw with
    | none =>
      rw [hDec] at hValid
      nomatch hValid
    | some us => exact ⟨raw, us, hInit, hDec⟩
  · intro h
    rcases h with ⟨raw, us, hInit, hDec⟩
    refine ⟨raw, hInit, ?_⟩
    rw [validUtf8Bytes_eq_isSome_decodeUtf8 raw, hDec]
    rfl

/-- `str` -> `char` bridge: every byte slice accepted by `zerocopy`'s
`TryFromBytes for str` check decodes to scalars that are each accepted as a
`char` by every `V2026_06_01` check (`core::str::chars` soundness). -/
theorem strTryFromBytesCheck_charScalarOk {bs : List AbstractByte}
    (hValid : strTryFromBytesCheck bs = true) (layouts : LayoutTable)
    (idx : LayoutIdx) :
    ∃ raw us,
      initAbstractBytes? bs = some raw ∧ decodeUtf8 raw = some us ∧
      ∀ u, u ∈ us → CharScalarOk layouts idx u := by
  rcases (strTryFromBytesCheck_eq_true_iff_decodeUtf8 bs).mp hValid with
    ⟨raw, us, hInit, hDec⟩
  exact ⟨raw, us, hInit, hDec, decodeUtf8_charScalarOk hDec layouts idx⟩

/-- Lift raw `UInt8`s to provenance-free initialized `AbstractByte`s. -/
def liftRawBytes (raw : List UInt8) : List AbstractByte :=
  raw.map (fun b => .init b none)

/-- `initAbstractBytes?` is a left inverse of `liftRawBytes`. -/
theorem initAbstractBytes?_liftRawBytes :
    ∀ raw : List UInt8, initAbstractBytes? (liftRawBytes raw) = some raw
  | [] => rfl
  | b :: rest => by
    change initAbstractBytes? (.init b none :: liftRawBytes rest) = _
    rw [initAbstractBytes?_init, initAbstractBytes?_liftRawBytes rest]

/-- On provenance-free initialized bytes, `strTryFromBytesCheck` is exactly
`validUtf8Bytes` (so it is complete as well as sound). -/
theorem strTryFromBytesCheck_liftRawBytes (raw : List UInt8) :
    strTryFromBytesCheck (liftRawBytes raw) = validUtf8Bytes raw := by
  unfold strTryFromBytesCheck
  rw [initAbstractBytes?_liftRawBytes raw]

/-- Every UTF-8 encoding of a Unicode scalar sequence passes
`strTryFromBytesCheck` once lifted to `AbstractByte`s. -/
theorem strTryFromBytesCheck_encodeUtf8 {us : List Nat}
    (hAll : AllUnicodeScalar us) :
    strTryFromBytesCheck (liftRawBytes (encodeUtf8 us)) = true := by
  rw [strTryFromBytesCheck_liftRawBytes]
  exact validUtf8Bytes_encodeUtf8 hAll

/-! ## 3c. Full Arbitrary-Byte `char` Inversion & `ByteSeqValid` Bridge -/

/-- Structural little-endian decoder on raw `UInt8` bytes (`List.foldr`,
`0` `._unsafe_rec`). -/
def decodeLittleEndianRaw (raw : List UInt8) : Nat :=
  raw.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Forward link: every initialized `AbstractByte` list decodes under
`decodeLittleEndianBytes` to `decodeLittleEndianRaw raw`. -/
theorem decodeLittleEndianBytes_some_of_initAbstractBytes? :
    ∀ {bs : List AbstractByte} {raw : List UInt8},
      initAbstractBytes? bs = some raw →
      ∃ prov,
        decodeLittleEndianBytes bs = some (decodeLittleEndianRaw raw, prov)
  | [], raw, hInit => by
    injection hInit with hEq
    subst hEq
    exact ⟨none, rfl⟩
  | .uninit :: _, _, hInit => nomatch hInit
  | .init b prov :: rest, raw, hInit => by
    rw [initAbstractBytes?_init b prov rest] at hInit
    cases hRest : initAbstractBytes? rest with
    | none =>
      rw [hRest] at hInit
      nomatch hInit
    | some rawRest =>
      rw [hRest] at hInit
      injection hInit with hEq
      subst hEq
      rcases decodeLittleEndianBytes_some_of_initAbstractBytes? hRest with
        ⟨restProv, hDecRest⟩
      refine ⟨mergeByteProvenance prov restProv, ?_⟩
      dsimp only [decodeLittleEndianBytes]
      rw [hDecRest]
      rfl

/-- Inverse link: any successful `decodeLittleEndianBytes` implies every byte
is initialized and its raw `UInt8` list decodes to the exact same `bits`. -/
theorem initAbstractBytes?_of_decodeLittleEndianBytes_some :
    ∀ {bs : List AbstractByte} {bits : Nat} {prov : Option (Nat × Nat)},
      decodeLittleEndianBytes bs = some (bits, prov) →
      ∃ raw, initAbstractBytes? bs = some raw ∧ bits = decodeLittleEndianRaw raw
  | [], bits, _, hDec => by
    injection hDec with hPair
    injection hPair with hBits _
    subst hBits
    exact ⟨[], rfl, rfl⟩
  | .uninit :: _, _, _, hDec => nomatch hDec
  | .init b prov :: rest, bits, outProv, hDec => by
    dsimp only [decodeLittleEndianBytes] at hDec
    cases hRest : decodeLittleEndianBytes rest with
    | none =>
      rw [hRest] at hDec
      nomatch hDec
    | some bp =>
      rcases bp with ⟨highBits, restProv⟩
      rw [hRest] at hDec
      injection hDec with hPair
      injection hPair with hBits _
      rcases initAbstractBytes?_of_decodeLittleEndianBytes_some hRest with
        ⟨rawRest, hInitRest, hHighEq⟩
      refine ⟨b :: rawRest, ?_, ?_⟩
      · rw [initAbstractBytes?_init b prov rest, hInitRest]
      · rw [← hBits, hHighEq]
        rfl

/-- Exact boolean equivalence: `decodeLittleEndianBytes` succeeds iff
`allBytesInitialized`. -/
theorem decodeLittleEndianBytes_isSome_eq_allBytesInitialized
    (bs : List AbstractByte) :
    (decodeLittleEndianBytes bs).isSome = allBytesInitialized bs := by
  rw [← initAbstractBytes?_isSome_eq_allBytesInitialized bs]
  cases hInit : initAbstractBytes? bs with
  | some raw =>
    rcases decodeLittleEndianBytes_some_of_initAbstractBytes? hInit with
      ⟨prov, hDec⟩
    rw [hDec]
    rfl
  | none =>
    cases hDec : decodeLittleEndianBytes bs with
    | none => rfl
    | some bp =>
      rcases bp with ⟨bits, prov⟩
      rcases initAbstractBytes?_of_decodeLittleEndianBytes_some hDec with
        ⟨raw, hRaw, _⟩
      rw [hRaw] at hInit
      nomatch hInit

private theorem div256_add_mul (b : UInt8) (q : Nat) :
    Nat.div (b.toNat + 256 * q) 256 = q := by
  rw [nat_add_mul_div_left b.toNat q ltRfl,
      nat_div_eq_of_lt (u8_toNat_lt b), Nat.zero_add]

private theorem u8_ofNat_add_mul256 (b : UInt8) (q : Nat) :
    UInt8.ofNat (b.toNat + 256 * q) = b := by
  apply u8_eq_of_toNat_eq
  rw [u8_toNat_ofNat]
  change Nat.mod (b.toNat + 256 * q) 256 = b.toNat
  rw [nat_add_mul_mod_self_left, nat_mod_eq_of_lt (u8_toNat_lt b)]

private theorem u8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b :=
  u8_eq_of_toNat_eq (u8_toNat_ofNat_of_lt (u8_toNat_lt b))

/-- Exact 4-byte raw LE re-encoding identity: encoding the decoded scalar of
any 4 bytes `[b0, b1, b2, b3]` recovers `liftRawBytes [b0, b1, b2, b3]`
verbatim. -/
theorem encodeLittleEndianBytes_decodeLittleEndianRaw_4
    (b0 b1 b2 b3 : UInt8) :
    encodeLittleEndianBytes (decodeLittleEndianRaw [b0, b1, b2, b3]) 4 none =
      liftRawBytes [b0, b1, b2, b3] := by
  let x3 := b3.toNat
  let x2 := b2.toNat + 256 * x3
  let x1 := b1.toNat + 256 * x2
  let x0 := b0.toNat + 256 * x1
  change
    ([.init (UInt8.ofNat x0) none,
      .init (UInt8.ofNat (Nat.div x0 256)) none,
      .init (UInt8.ofNat (Nat.div (Nat.div x0 256) 256)) none,
      .init (UInt8.ofNat (Nat.div (Nat.div (Nat.div x0 256) 256) 256)) none] :
      List AbstractByte) =
    [.init b0 none, .init b1 none, .init b2 none, .init b3 none]
  rw [u8_ofNat_add_mul256 b0 x1, div256_add_mul b0 x1,
      u8_ofNat_add_mul256 b1 x2, div256_add_mul b1 x2,
      u8_ofNat_add_mul256 b2 x3, div256_add_mul b2 x3,
      u8_ofNat_toNat_eq b3]

/-- Full arbitrary-byte inversion & completeness of `decodeValueFromBytes` at
`char`: `decodeValueFromBytes` succeeds on an arbitrary `List AbstractByte`
with `v` iff all bytes are initialized, there are exactly `4` bytes, their LE
word is a Unicode scalar, and `v` is that 4-byte scalar. -/
theorem decodeValueFromBytes_char_eq_some_iff (layouts : LayoutTable)
    (idx : LayoutIdx) (bs : List AbstractByte) (v : Value) :
    decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx } bs = some v ↔
      ∃ raw,
        initAbstractBytes? bs = some raw ∧
        raw.length = 4 ∧
        isUnicodeScalarNat (decodeLittleEndianRaw raw) = true ∧
        v = .scalar ⟨decodeLittleEndianRaw raw, 4⟩ := by
  constructor
  · intro hDec
    dsimp only [defaultCodecFuel, decodeValueFromBytes] at hDec
    cases hLen : Nat.beq (length bs) 4 with
    | false =>
      rw [hLen] at hDec
      nomatch hDec
    | true =>
      rw [hLen] at hDec
      have hBs4 : bs.length = 4 := nat_eq_of_beq hLen
      dsimp only at hDec
      cases hSc : decodeScalarBytes bs false with
      | none =>
        rw [hSc] at hDec
        nomatch hDec
      | some sp =>
        rcases sp with ⟨sv, prov⟩
        rw [hSc] at hDec
        dsimp only at hDec
        cases hValid : isValidCharCode sv.bits with
        | false =>
          rw [hValid] at hDec
          nomatch hDec
        | true =>
          rw [hValid] at hDec
          injection hDec with hV
          unfold decodeScalarBytes at hSc
          dsimp only at hSc
          have hNz : Nat.beq (length bs) 0 = false := by
            change Nat.beq bs.length 0 = false
            rw [hBs4]
            rfl
          rw [hNz] at hSc
          cases hLE : decodeLittleEndianBytes bs with
          | none =>
            rw [hLE] at hSc
            nomatch hSc
          | some bp =>
            rcases bp with ⟨bits, p⟩
            rw [hLE] at hSc
            injection hSc with hPair
            injection hPair with hSv _
            rcases initAbstractBytes?_of_decodeLittleEndianBytes_some hLE with
              ⟨raw, hInit, hBitsEq⟩
            have hRaw4 : raw.length = 4 := by
              rw [initAbstractBytes?_length hInit]
              exact hBs4
            have hSvEq : sv = ⟨decodeLittleEndianRaw raw, 4⟩ := by
              rw [← hSv, hBitsEq]
              change ScalarInt.mk (decodeLittleEndianRaw raw) bs.length = _
              rw [hBs4]
            have hScalar :
                isUnicodeScalarNat (decodeLittleEndianRaw raw) = true := by
              rw [isUnicodeScalarNat_eq_isValidCharCode]
              rw [hSvEq] at hValid
              exact hValid
            exact ⟨raw, hInit, hRaw4, hScalar, by rw [← hV, hSvEq]⟩
  · intro hEx
    rcases hEx with ⟨raw, hInit, hRaw4, hScalar, hV⟩
    have hBs4 : bs.length = 4 := by
      rw [← initAbstractBytes?_length hInit]
      exact hRaw4
    rcases decodeLittleEndianBytes_some_of_initAbstractBytes? hInit with
      ⟨prov, hLE⟩
    have hSc :
        decodeScalarBytes bs false =
          some (⟨decodeLittleEndianRaw raw, 4⟩, prov) := by
      unfold decodeScalarBytes
      dsimp only
      change
        (match Nat.beq bs.length 0 with
         | true => none
         | false =>
           match decodeLittleEndianBytes bs with
           | some (bits, p) => some (ScalarInt.mk bits bs.length, p)
           | none => none) = _
      rw [hBs4, hLE]
    have hValid : isValidCharCode (decodeLittleEndianRaw raw) = true := by
      rw [← isUnicodeScalarNat_eq_isValidCharCode]
      exact hScalar
    dsimp only [defaultCodecFuel, decodeValueFromBytes]
    have hLenEq : Nat.beq (length bs) 4 = true := by
      change Nat.beq bs.length 4 = true
      rw [hBs4]
      rfl
    rw [hLenEq]
    dsimp only
    rw [hSc]
    dsimp only
    rw [hValid, hV]

/-- Exact boolean formula for `(decodeValueFromBytes ... char bs).isSome` over
arbitrary `bs : List AbstractByte`. -/
theorem decodeValueFromBytes_char_isSome (layouts : LayoutTable)
    (idx : LayoutIdx) (bs : List AbstractByte) :
    (decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx } bs).isSome =
      match initAbstractBytes? bs with
      | some raw =>
        Nat.beq raw.length 4 && isUnicodeScalarNat (decodeLittleEndianRaw raw)
      | none => false := by
  cases hInit : initAbstractBytes? bs with
  | none =>
    cases hDec :
        decodeValueFromBytes defaultCodecFuel layouts
          { kind := .char, layoutIdx := idx } bs with
    | none => rfl
    | some v =>
      rcases (decodeValueFromBytes_char_eq_some_iff layouts idx bs v).mp hDec
        with ⟨raw, hRaw, _, _, _⟩
      rw [hRaw] at hInit
      nomatch hInit
  | some raw =>
    dsimp only
    cases hLen : Nat.beq raw.length 4 with
    | false =>
      cases hDec :
          decodeValueFromBytes defaultCodecFuel layouts
            { kind := .char, layoutIdx := idx } bs with
      | none => rfl
      | some v =>
        rcases (decodeValueFromBytes_char_eq_some_iff layouts idx bs v).mp hDec
          with ⟨raw', hRaw', hLen4, _, _⟩
        rw [hInit] at hRaw'
        injection hRaw' with hEq
        subst hEq
        rw [hLen4] at hLen
        nomatch hLen
    | true =>
      have hRaw4 : raw.length = 4 := nat_eq_of_beq hLen
      cases hSc : isUnicodeScalarNat (decodeLittleEndianRaw raw) with
      | true =>
        have hSome :=
          (decodeValueFromBytes_char_eq_some_iff layouts idx bs
            (.scalar ⟨decodeLittleEndianRaw raw, 4⟩)).mpr
            ⟨raw, hInit, hRaw4, hSc, rfl⟩
        rw [hSome]
        rfl
      | false =>
        cases hDec :
            decodeValueFromBytes defaultCodecFuel layouts
              { kind := .char, layoutIdx := idx } bs with
        | none => rfl
        | some v =>
          have hInv :=
            (decodeValueFromBytes_char_eq_some_iff layouts idx bs v).mp hDec
          rcases hInv with ⟨raw', hRaw', _, hSc', _⟩
          rw [hInit] at hRaw'
          injection hRaw' with hEq
          subst hEq
          rw [hSc'] at hSc
          nomatch hSc

/-- Decode-then-reencode byte preservation for `char`: re-encoding any value
decoded from `bs` recovers `liftRawBytes raw` (exact raw bytes with provenance
stripped). -/
theorem encodeValueToBytes_of_decodeValueFromBytes_char (layouts : LayoutTable)
    (idx : LayoutIdx) {bs : List AbstractByte} {v : Value}
    (hDec :
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } bs = some v) :
    ∃ raw,
      initAbstractBytes? bs = some raw ∧
      encodeValueToBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } v = some (liftRawBytes raw) := by
  rcases (decodeValueFromBytes_char_eq_some_iff layouts idx bs v).mp hDec with
    ⟨raw, hInit, hRaw4, hScalar, hV⟩
  cases raw with
  | nil => nomatch hRaw4
  | cons b0 r1 =>
    cases r1 with
    | nil => nomatch hRaw4
    | cons b1 r2 =>
      cases r2 with
      | nil => nomatch hRaw4
      | cons b2 r3 =>
        cases r3 with
        | nil => nomatch hRaw4
        | cons b3 r4 =>
          cases r4 with
          | cons _ _ => nomatch hRaw4
          | nil =>
            refine ⟨[b0, b1, b2, b3], hInit, ?_⟩
            rw [hV,
                unicodeScalar_encodeValueToBytes_char hScalar layouts idx,
                encodeLittleEndianBytes_decodeLittleEndianRaw_4 b0 b1 b2 b3]

/-- Exact bridge to `Anneal.BitValidity.ByteSeqValid` in `.BitValid` mode for
`char`. -/
theorem byteSeqValid_char_bitValid_iff (layouts : LayoutTable)
    (idx : LayoutIdx) (bs : List AbstractByte) :
    ByteSeqValid layouts { kind := .char, layoutIdx := idx } .BitValid bs ↔
      ∃ raw,
        initAbstractBytes? bs = some raw ∧
        raw.length = 4 ∧
        isUnicodeScalarNat (decodeLittleEndianRaw raw) = true := by
  constructor
  · intro hBV
    rcases hBV with ⟨_, v, _, _, hDec⟩
    rcases (decodeValueFromBytes_char_eq_some_iff layouts idx bs v).mp hDec
      with ⟨raw, hInit, hRaw4, hScalar, _⟩
    exact ⟨raw, hInit, hRaw4, hScalar⟩
  · intro hEx
    rcases hEx with ⟨raw, hInit, hRaw4, hScalar⟩
    have hBs4 : length bs = 4 := by
      change bs.length = 4
      rw [← initAbstractBytes?_length hInit]
      exact hRaw4
    refine ⟨4, .scalar ⟨decodeLittleEndianRaw raw, 4⟩, rfl, hBs4, ?_⟩
    exact (decodeValueFromBytes_char_eq_some_iff layouts idx bs
      (.scalar ⟨decodeLittleEndianRaw raw, 4⟩)).mpr
      ⟨raw, hInit, hRaw4, hScalar, rfl⟩

/-! ## 3d. Exact `str` <-> `[char]` Bijection (`encodeUtf8 ∘ decodeUtf8`) -/

private theorem reverseAux_reverse_local {α : Type} :
    ∀ xs acc : List α,
      (List.reverseAux xs acc).reverse = List.reverseAux acc xs
  | [], _ => rfl
  | x :: xs, acc => reverseAux_reverse_local xs (x :: acc)

private theorem divMod64_local (q c : Nat) (hc : c < 64) :
    Nat.div (q * 64 + c) 64 = q ∧ Nat.mod (q * 64 + c) 64 = c := by
  have hEq : q * 64 + c = c + 64 * q := by
    rw [Nat.add_comm, Nat.mul_comm]
  rw [hEq]
  refine ⟨?_, ?_⟩
  · rw [nat_add_mul_div_left c q (ltRfl : 0 < 64), nat_div_eq_of_lt hc,
      Nat.zero_add]
  · rw [nat_add_mul_mod_self_left c 64 q, nat_mod_eq_of_lt hc]

private theorem u8_ofNat_base_sub {x : UInt8} {base : Nat}
    (h : base ≤ x.toNat) : UInt8.ofNat (base + (x.toNat - base)) = x := by
  rw [Nat.add_comm, nat_sub_add_cancel h]
  exact u8_ofNat_toNat_eq x

private theorem contByte_lt64 {b : UInt8} (hHi : b.toNat ≤ 0xBF) :
    b.toNat - 0x80 < 64 :=
  Nat.lt_succ_of_le (Nat.sub_le_sub_right hHi 0x80)

private theorem succ_mul64_le {m k : Nat} (h : m ≤ k) :
    m * 64 + 64 ≤ (k + 1) * 64 := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right 64 (Nat.succ_le_succ h)

private theorem encodeUtf8Scalar_ascii {b : UInt8} (h : b.toNat < 0x80) :
    encodeUtf8Scalar b.toNat = [b] := by
  unfold encodeUtf8Scalar
  rw [(nat_blt_iff _ _).mpr h]
  exact congrArg (fun y => [y]) (u8_ofNat_toNat_eq b)

private theorem encodeUtf8Scalar_two (a c : Nat) (ha2 : 2 ≤ a) (ha : a ≤ 31)
    (hc : c < 64) :
    encodeUtf8Scalar (a * 64 + c) =
      [UInt8.ofNat (0xC0 + a), UInt8.ofNat (0x80 + c)] := by
  have hDM := divMod64_local a c hc
  have hGe : 0x80 ≤ a * 64 + c :=
    Nat.le_trans (Nat.mul_le_mul_right 64 ha2) (Nat.le_add_right _ c)
  have hLt : a * 64 + c < 0x800 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc (a * 64)) (succ_mul64_le ha)
  unfold encodeUtf8Scalar
  rw [(nat_blt_false_iff _ _).mpr hGe]
  dsimp only
  rw [(nat_blt_iff _ _).mpr hLt]
  dsimp only
  rw [hDM.1, hDM.2]

private theorem encodeUtf8Scalar_three (a c1 c2 : Nat) (ha : a ≤ 15)
    (hc1 : c1 < 64) (hc2 : c2 < 64) (hm : 32 ≤ a * 64 + c1) :
    encodeUtf8Scalar ((a * 64 + c1) * 64 + c2) =
      [UInt8.ofNat (0xE0 + a), UInt8.ofNat (0x80 + c1),
       UInt8.ofNat (0x80 + c2)] := by
  have hDM1 := divMod64_local (a * 64 + c1) c2 hc2
  have hDM2 := divMod64_local a c1 hc1
  have hGe : 0x800 ≤ (a * 64 + c1) * 64 + c2 :=
    Nat.le_trans (Nat.mul_le_mul_right 64 hm) (Nat.le_add_right _ c2)
  have hM : a * 64 + c1 ≤ 1023 :=
    Nat.le_of_lt_succ
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc1 (a * 64))
        (succ_mul64_le ha))
  have hLt : (a * 64 + c1) * 64 + c2 < 0x10000 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc2 _) (succ_mul64_le hM)
  unfold encodeUtf8Scalar
  rw [(nat_blt_false_iff _ _).mpr (Nat.le_trans leRfl hGe)]
  dsimp only
  rw [(nat_blt_false_iff _ _).mpr hGe]
  dsimp only
  rw [(nat_blt_iff _ _).mpr hLt]
  dsimp only
  rw [hDM1.1, hDM1.2, hDM2.1, hDM2.2]

private theorem encodeUtf8Scalar_four (a c1 c2 c3 : Nat) (hc1 : c1 < 64)
    (hc2 : c2 < 64) (hc3 : c3 < 64) (hm : 16 ≤ a * 64 + c1) :
    encodeUtf8Scalar (((a * 64 + c1) * 64 + c2) * 64 + c3) =
      [UInt8.ofNat (0xF0 + a), UInt8.ofNat (0x80 + c1),
       UInt8.ofNat (0x80 + c2), UInt8.ofNat (0x80 + c3)] := by
  have hDM1 := divMod64_local ((a * 64 + c1) * 64 + c2) c3 hc3
  have hDM2 := divMod64_local (a * 64 + c1) c2 hc2
  have hDM3 := divMod64_local a c1 hc1
  have hGe : 0x10000 ≤ ((a * 64 + c1) * 64 + c2) * 64 + c3 :=
    Nat.le_trans
      (Nat.mul_le_mul_right 64
        (Nat.le_trans (Nat.mul_le_mul_right 64 hm) (Nat.le_add_right _ c2)))
      (Nat.le_add_right _ c3)
  unfold encodeUtf8Scalar
  rw [(nat_blt_false_iff _ _).mpr (Nat.le_trans leRfl hGe)]
  dsimp only
  rw [(nat_blt_false_iff _ _).mpr (Nat.le_trans leRfl hGe)]
  dsimp only
  rw [(nat_blt_false_iff _ _).mpr hGe]
  dsimp only
  rw [hDM1.1, hDM1.2, hDM2.1, hDM2.2, hDM3.1, hDM3.2]

/-- Pending-prefix invariant for a decoder in state `.need1 acc` after
consuming the bytes `p` of the current character. -/
private def DecPend1 (acc : Nat) (p : List UInt8) : Prop :=
  ∀ b : UInt8, 0x80 ≤ b.toNat → b.toNat ≤ 0xBF →
    encodeUtf8Scalar (acc * 64 + (b.toNat - 0x80)) = p ++ [b]

private def DecPend2 (lo hi acc : Nat) (p : List UInt8) : Prop :=
  ∀ b : UInt8, lo ≤ b.toNat → b.toNat ≤ hi →
    DecPend1 (acc * 64 + (b.toNat - 0x80)) (p ++ [b])

private def DecPend3 (lo hi acc : Nat) (p : List UInt8) : Prop :=
  ∀ b : UInt8, lo ≤ b.toNat → b.toNat ≤ hi →
    DecPend2 0x80 0xBF (acc * 64 + (b.toNat - 0x80)) (p ++ [b])

private def DecPend : Utf8State → List UInt8 → Prop
  | .ready, p => p = []
  | .need1 acc, p => DecPend1 acc p
  | .need2 lo hi acc, p => DecPend2 lo hi acc p
  | .need3 lo hi acc, p => DecPend3 lo hi acc p
  | .err, _ => True

private theorem decPend_three (x : UInt8) (lo hi acc : Nat)
    (hLead : 0xE0 + acc = x.toNat) (hAcc : acc ≤ 15) (hLo : 0x80 ≤ lo)
    (hHi : hi ≤ 0xBF) (hMin : 32 ≤ acc * 64 + (lo - 0x80)) :
    DecPend2 lo hi acc [x] := by
  intro b1 hb1Lo hb1Hi b2 hb2Lo hb2Hi
  have h1Lo : 0x80 ≤ b1.toNat := Nat.le_trans hLo hb1Lo
  have h1Hi : b1.toNat ≤ 0xBF := Nat.le_trans hb1Hi hHi
  have hm : 32 ≤ acc * 64 + (b1.toNat - 0x80) :=
    Nat.le_trans hMin
      (Nat.add_le_add_left (Nat.sub_le_sub_right hb1Lo 0x80) _)
  rw [encodeUtf8Scalar_three acc (b1.toNat - 0x80) (b2.toNat - 0x80) hAcc
      (contByte_lt64 h1Hi) (contByte_lt64 hb2Hi) hm,
    hLead, u8_ofNat_toNat_eq x, u8_ofNat_base_sub h1Lo,
    u8_ofNat_base_sub hb2Lo]
  rfl

private theorem decPend_four (x : UInt8) (lo hi acc : Nat)
    (hLead : 0xF0 + acc = x.toNat) (hLo : 0x80 ≤ lo) (hHi : hi ≤ 0xBF)
    (hMin : 16 ≤ acc * 64 + (lo - 0x80)) :
    DecPend3 lo hi acc [x] := by
  intro b1 hb1Lo hb1Hi b2 hb2Lo hb2Hi b3 hb3Lo hb3Hi
  have h1Lo : 0x80 ≤ b1.toNat := Nat.le_trans hLo hb1Lo
  have h1Hi : b1.toNat ≤ 0xBF := Nat.le_trans hb1Hi hHi
  have hm : 16 ≤ acc * 64 + (b1.toNat - 0x80) :=
    Nat.le_trans hMin
      (Nat.add_le_add_left (Nat.sub_le_sub_right hb1Lo 0x80) _)
  rw [encodeUtf8Scalar_four acc (b1.toNat - 0x80) (b2.toNat - 0x80)
      (b3.toNat - 0x80) (contByte_lt64 h1Hi) (contByte_lt64 hb2Hi)
      (contByte_lt64 hb3Hi) hm,
    hLead, u8_ofNat_toNat_eq x, u8_ofNat_base_sub h1Lo,
    u8_ofNat_base_sub hb2Lo, u8_ofNat_base_sub hb3Lo]
  rfl

private theorem nat_succ_le_of_beq_false {c n : Nat} (hLe : c ≤ n)
    (hBeq : Nat.beq n c = false) : c + 1 ≤ n :=
  Nat.lt_of_le_of_ne hLe (fun hEq => by
    rw [hEq, nat_beq_refl n] at hBeq
    nomatch hBeq)

private theorem decPend_leadStep (x : UInt8) (hC2 : 0xC2 ≤ x.toNat) :
    DecPend (utf8LeadStep x.toNat) [x] := by
  unfold utf8LeadStep
  cases hDF : Nat.ble x.toNat 0xDF with
  | true =>
    have hDF' : x.toNat ≤ 0xDF := (nat_ble_iff _ _).mp hDF
    show DecPend1 (x.toNat - 0xC0) [x]
    intro b hbLo hbHi
    rw [encodeUtf8Scalar_two (x.toNat - 0xC0) (b.toNat - 0x80)
        (Nat.sub_le_sub_right hC2 0xC0) (Nat.sub_le_sub_right hDF' 0xC0)
        (contByte_lt64 hbHi),
      u8_ofNat_base_sub (Nat.le_trans leRfl hC2), u8_ofNat_base_sub hbLo]
    rfl
  | false =>
    have hE0Le : 0xE0 ≤ x.toNat := (nat_ble_false_iff _ _).mp hDF
    cases hE0 : Nat.beq x.toNat 0xE0 with
    | true =>
      have hX : x.toNat = 0xE0 := nat_eq_of_beq hE0
      show DecPend2 0xA0 0xBF 0 [x]
      exact decPend_three x 0xA0 0xBF 0 (by rw [hX]) leRfl leRfl leRfl leRfl
    | false =>
      have hE1Le : 0xE1 ≤ x.toNat := nat_succ_le_of_beq_false hE0Le hE0
      have hAcc1 : 1 ≤ x.toNat - 0xE0 := Nat.sub_le_sub_right hE1Le 0xE0
      have hLead : 0xE0 + (x.toNat - 0xE0) = x.toNat := by
        rw [Nat.add_comm, nat_sub_add_cancel hE0Le]
      have hMin : 32 ≤ (x.toNat - 0xE0) * 64 + (0x80 - 0x80) :=
        Nat.le_trans leRfl
          (Nat.le_trans (Nat.mul_le_mul_right 64 hAcc1) (Nat.le_add_right _ _))
      cases hEC : Nat.ble x.toNat 0xEC with
      | true =>
        have hEC' : x.toNat ≤ 0xEC := (nat_ble_iff _ _).mp hEC
        show DecPend2 0x80 0xBF (x.toNat - 0xE0) [x]
        exact decPend_three x 0x80 0xBF (x.toNat - 0xE0) hLead
          (Nat.le_trans (Nat.sub_le_sub_right hEC' 0xE0) leRfl) leRfl leRfl
          hMin
      | false =>
        have hEDLe : 0xED ≤ x.toNat := (nat_ble_false_iff _ _).mp hEC
        cases hED : Nat.beq x.toNat 0xED with
        | true =>
          have hX : x.toNat = 0xED := nat_eq_of_beq hED
          show DecPend2 0x80 0x9F 13 [x]
          exact decPend_three x 0x80 0x9F 13 (by rw [hX]) leRfl leRfl leRfl
            leRfl
        | false =>
          cases hEF : Nat.ble x.toNat 0xEF with
          | true =>
            have hEF' : x.toNat ≤ 0xEF := (nat_ble_iff _ _).mp hEF
            show DecPend2 0x80 0xBF (x.toNat - 0xE0) [x]
            exact decPend_three x 0x80 0xBF (x.toNat - 0xE0) hLead
              (Nat.sub_le_sub_right hEF' 0xE0) leRfl leRfl hMin
          | false =>
            have hF0Le : 0xF0 ≤ x.toNat := (nat_ble_false_iff _ _).mp hEF
            cases hF0 : Nat.beq x.toNat 0xF0 with
            | true =>
              have hX : x.toNat = 0xF0 := nat_eq_of_beq hF0
              show DecPend3 0x90 0xBF 0 [x]
              exact decPend_four x 0x90 0xBF 0 (by rw [hX]) leRfl leRfl leRfl
            | false =>
              have hF1Le : 0xF1 ≤ x.toNat := nat_succ_le_of_beq_false hF0Le hF0
              have hAccF : 1 ≤ x.toNat - 0xF0 := Nat.sub_le_sub_right hF1Le 0xF0
              cases hF3 : Nat.ble x.toNat 0xF3 with
              | true =>
                show DecPend3 0x80 0xBF (x.toNat - 0xF0) [x]
                exact decPend_four x 0x80 0xBF (x.toNat - 0xF0)
                  (by rw [Nat.add_comm, nat_sub_add_cancel hF0Le]) leRfl leRfl
                  (Nat.le_trans leRfl
                    (Nat.le_trans (Nat.mul_le_mul_right 64 hAccF)
                      (Nat.le_add_right _ _)))
              | false =>
                cases hF4 : Nat.beq x.toNat 0xF4 with
                | true =>
                  have hX : x.toNat = 0xF4 := nat_eq_of_beq hF4
                  show DecPend3 0x80 0x8F 4 [x]
                  exact decPend_four x 0x80 0x8F 4 (by rw [hX]) leRfl leRfl
                    leRfl
                | false => exact trivial

private theorem runDecodeUtf8_err_local :
    ∀ (bs : List UInt8) (rev : List Nat),
      runDecodeUtf8 .err rev bs = (.err, rev)
  | [], _ => rfl
  | _ :: rest, rev => runDecodeUtf8_err_local rest rev

private theorem runDecodeUtf8_cons_none {st st' : Utf8State} {b : UInt8}
    (rev : List Nat) (rest : List UInt8)
    (h : utf8StepState st b = (st', none)) :
    runDecodeUtf8 st rev (b :: rest) = runDecodeUtf8 st' rev rest := by
  dsimp only [runDecodeUtf8, List.foldl]
  rw [h]

private theorem runDecodeUtf8_cons_some {st st' : Utf8State} {b : UInt8}
    {u : Nat} (rev : List Nat) (rest : List UInt8)
    (h : utf8StepState st b = (st', some u)) :
    runDecodeUtf8 st rev (b :: rest) = runDecodeUtf8 st' (u :: rev) rest := by
  dsimp only [runDecodeUtf8, List.foldl]
  rw [h]

private theorem runDecodeUtf8_err_not_ready {rest : List UInt8}
    {rev out : List Nat}
    (h : runDecodeUtf8 .err rev rest = (.ready, out)) : False := by
  rw [runDecodeUtf8_err_local rest rev] at h
  injection h with hSt _
  nomatch hSt

private theorem runDecodeUtf8_encode_inv :
    ∀ (bs : List UInt8) (st : Utf8State) (p : List UInt8) (rev out : List Nat),
      DecPend st p → runDecodeUtf8 st rev bs = (.ready, out) →
      ∃ us, out = List.reverseAux us rev ∧ p ++ bs = encodeUtf8 us
  | [], st, p, rev, out, hP, hRun => by
    change (st, rev) = (Utf8State.ready, out) at hRun
    injection hRun with hSt hRev
    subst hSt
    have hp : p = [] := hP
    subst hp
    subst hRev
    exact ⟨[], rfl, rfl⟩
  | b :: rest, st, p, rev, out, hP, hRun => by
    cases st with
    | err =>
      rw [runDecodeUtf8_cons_none rev rest
        (rfl : utf8StepState .err b = (.err, none))] at hRun
      exact (runDecodeUtf8_err_not_ready hRun).elim
    | ready =>
      have hp : p = [] := hP
      subst hp
      cases h80 : Nat.blt b.toNat 0x80 with
      | true =>
        have hStep : utf8StepState .ready b = (.ready, some b.toNat) := by
          dsimp only [utf8StepState]
          rw [h80]
        rw [runDecodeUtf8_cons_some rev rest hStep] at hRun
        rcases runDecodeUtf8_encode_inv rest .ready [] (b.toNat :: rev) out
          rfl hRun with ⟨us, hOut, hEnc⟩
        refine ⟨b.toNat :: us, hOut, ?_⟩
        change b :: rest = encodeUtf8Scalar b.toNat ++ encodeUtf8 us
        rw [encodeUtf8Scalar_ascii ((nat_blt_iff _ _).mp h80), ← hEnc]
        rfl
      | false =>
        cases hC2 : Nat.blt b.toNat 0xC2 with
        | true =>
          have hStep : utf8StepState .ready b = (.err, none) := by
            dsimp only [utf8StepState]
            rw [h80, hC2]
          rw [runDecodeUtf8_cons_none rev rest hStep] at hRun
          exact (runDecodeUtf8_err_not_ready hRun).elim
        | false =>
          have hStep :
              utf8StepState .ready b = (utf8LeadStep b.toNat, none) := by
            dsimp only [utf8StepState]
            rw [h80, hC2]
          rw [runDecodeUtf8_cons_none rev rest hStep] at hRun
          exact runDecodeUtf8_encode_inv rest (utf8LeadStep b.toNat) [b] rev
            out (decPend_leadStep b ((nat_blt_false_iff _ _).mp hC2)) hRun
    | need1 acc =>
      cases hR : (Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF) with
      | false =>
        have hStep : utf8StepState (.need1 acc) b = (.err, none) := by
          dsimp only [utf8StepState]
          rw [hR]
        rw [runDecodeUtf8_cons_none rev rest hStep] at hRun
        exact (runDecodeUtf8_err_not_ready hRun).elim
      | true =>
        have hStep :
            utf8StepState (.need1 acc) b =
              (.ready, some (acc * 64 + (b.toNat - 0x80))) := by
          dsimp only [utf8StepState]
          rw [hR]
        rw [runDecodeUtf8_cons_some rev rest hStep] at hRun
        rcases runDecodeUtf8_encode_inv rest .ready [] _ out rfl hRun with
          ⟨us, hOut, hEnc⟩
        refine ⟨(acc * 64 + (b.toNat - 0x80)) :: us, hOut, ?_⟩
        have hP1 : DecPend1 acc p := hP
        have hEncB :
            encodeUtf8Scalar (acc * 64 + (b.toNat - 0x80)) = p ++ [b] :=
          hP1 b ((nat_ble_iff _ _).mp (bool_and_left hR))
            ((nat_ble_iff _ _).mp (bool_and_right hR))
        change p ++ b :: rest =
          encodeUtf8Scalar (acc * 64 + (b.toNat - 0x80)) ++ encodeUtf8 us
        rw [hEncB, ← hEnc, List.append_assoc]
        rfl
    | need2 lo hi acc =>
      cases hR : (Nat.ble lo b.toNat && Nat.ble b.toNat hi) with
      | false =>
        have hStep : utf8StepState (.need2 lo hi acc) b = (.err, none) := by
          dsimp only [utf8StepState]
          rw [hR]
        rw [runDecodeUtf8_cons_none rev rest hStep] at hRun
        exact (runDecodeUtf8_err_not_ready hRun).elim
      | true =>
        have hStep :
            utf8StepState (.need2 lo hi acc) b =
              (.need1 (acc * 64 + (b.toNat - 0x80)), none) := by
          dsimp only [utf8StepState]
          rw [hR]
        rw [runDecodeUtf8_cons_none rev rest hStep] at hRun
        have hP2 : DecPend2 lo hi acc p := hP
        rcases runDecodeUtf8_encode_inv rest
          (.need1 (acc * 64 + (b.toNat - 0x80))) (p ++ [b]) rev out
          (hP2 b ((nat_ble_iff _ _).mp (bool_and_left hR))
            ((nat_ble_iff _ _).mp (bool_and_right hR))) hRun with
          ⟨us, hOut, hEnc⟩
        refine ⟨us, hOut, ?_⟩
        rw [← hEnc, List.append_assoc]
        rfl
    | need3 lo hi acc =>
      cases hR : (Nat.ble lo b.toNat && Nat.ble b.toNat hi) with
      | false =>
        have hStep : utf8StepState (.need3 lo hi acc) b = (.err, none) := by
          dsimp only [utf8StepState]
          rw [hR]
        rw [runDecodeUtf8_cons_none rev rest hStep] at hRun
        exact (runDecodeUtf8_err_not_ready hRun).elim
      | true =>
        have hStep :
            utf8StepState (.need3 lo hi acc) b =
              (.need2 0x80 0xBF (acc * 64 + (b.toNat - 0x80)), none) := by
          dsimp only [utf8StepState]
          rw [hR]
        rw [runDecodeUtf8_cons_none rev rest hStep] at hRun
        have hP3 : DecPend3 lo hi acc p := hP
        rcases runDecodeUtf8_encode_inv rest
          (.need2 0x80 0xBF (acc * 64 + (b.toNat - 0x80))) (p ++ [b]) rev out
          (hP3 b ((nat_ble_iff _ _).mp (bool_and_left hR))
            ((nat_ble_iff _ _).mp (bool_and_right hR))) hRun with
          ⟨us, hOut, hEnc⟩
        refine ⟨us, hOut, ?_⟩
        rw [← hEnc, List.append_assoc]
        rfl

/-- `encodeUtf8` is a left inverse of `decodeUtf8`: every byte slice that
decodes is exactly the UTF-8 encoding of its decoded scalars (the
`s.chars().collect::<String>() == s` round-trip for `core::str`). -/
theorem encodeUtf8_of_decodeUtf8 {bs : List UInt8} {us : List Nat}
    (hDec : decodeUtf8 bs = some us) : encodeUtf8 us = bs := by
  dsimp only [decodeUtf8] at hDec
  cases hRun : runDecodeUtf8 .ready [] bs with
  | mk st out =>
    rw [hRun] at hDec
    cases st with
    | ready =>
      injection hDec with hUs
      rcases runDecodeUtf8_encode_inv bs .ready [] [] out rfl hRun with
        ⟨us', hOut, hEnc⟩
      rw [← hUs, hOut, reverseAux_reverse_local us' []]
      exact hEnc.symm
    | need1 _ | need2 _ _ _ | need3 _ _ _ | err => nomatch hDec

/-- `decodeUtf8` is injective: two byte slices that decode to the same scalar
sequence are equal (no overlong or alternative encodings). -/
theorem decodeUtf8_injective {bs1 bs2 : List UInt8} {us : List Nat}
    (h1 : decodeUtf8 bs1 = some us) (h2 : decodeUtf8 bs2 = some us) :
    bs1 = bs2 := by
  rw [← encodeUtf8_of_decodeUtf8 h1, encodeUtf8_of_decodeUtf8 h2]

/-- Exact bijection between valid UTF-8 and Unicode scalar sequences:
`decodeUtf8 bs = some us` iff `us` are scalars and `bs = encodeUtf8 us`. -/
theorem decodeUtf8_eq_some_iff (bs : List UInt8) (us : List Nat) :
    decodeUtf8 bs = some us ↔ AllUnicodeScalar us ∧ bs = encodeUtf8 us := by
  constructor
  · intro h
    exact ⟨decodeUtf8_allUnicodeScalar h, (encodeUtf8_of_decodeUtf8 h).symm⟩
  · intro h
    rcases h with ⟨hAll, hBs⟩
    rw [hBs]
    exact decodeUtf8_encodeUtf8 hAll

/-- `validUtf8Bytes bs` iff `bs` is the UTF-8 encoding of some scalar
sequence. -/
theorem validUtf8Bytes_iff_eq_encodeUtf8 (bs : List UInt8) :
    validUtf8Bytes bs = true ↔
      ∃ us, AllUnicodeScalar us ∧ bs = encodeUtf8 us := by
  rw [validUtf8Bytes_eq_isSome_decodeUtf8 bs]
  constructor
  · intro h
    cases hDec : decodeUtf8 bs with
    | none =>
      rw [hDec] at h
      nomatch h
    | some us => exact ⟨us, (decodeUtf8_eq_some_iff bs us).mp hDec⟩
  · intro h
    rcases h with ⟨us, hAll, hBs⟩
    rw [(decodeUtf8_eq_some_iff bs us).mpr ⟨hAll, hBs⟩]
    rfl

/-- Exact `str` <-> `[char]` correspondence: an `AbstractByte` slice passes
`zerocopy`'s `TryFromBytes for str` check iff it is fully initialized and its
raw bytes are exactly the UTF-8 encoding of a scalar sequence each of whose
elements is accepted as a `char` by every `V2026_06_01` check. -/
theorem strTryFromBytesCheck_eq_true_iff_chars (layouts : LayoutTable)
    (idx : LayoutIdx) (bs : List AbstractByte) :
    strTryFromBytesCheck bs = true ↔
      ∃ raw us,
        initAbstractBytes? bs = some raw ∧
        (∀ u, u ∈ us → CharScalarOk layouts idx u) ∧
        raw = encodeUtf8 us := by
  rw [strTryFromBytesCheck_eq_true_iff bs]
  constructor
  · intro h
    rcases h with ⟨raw, hInit, hValid⟩
    rcases (validUtf8Bytes_iff_eq_encodeUtf8 raw).mp hValid with
      ⟨us, hAll, hRaw⟩
    refine ⟨raw, us, hInit, fun u hu => ?_, hRaw⟩
    exact (charScalarOk_iff_isUnicodeScalarNat layouts idx u).mpr
      ((allUnicodeScalarB_eq_true_iff_forall_mem us).mp hAll u hu)
  · intro h
    rcases h with ⟨raw, us, hInit, hChars, hRaw⟩
    refine ⟨raw, hInit, (validUtf8Bytes_iff_eq_encodeUtf8 raw).mpr
      ⟨us, ?_, hRaw⟩⟩
    exact (allUnicodeScalarB_eq_true_iff_forall_mem us).mpr
      (fun u hu =>
        (charScalarOk_iff_isUnicodeScalarNat layouts idx u).mp (hChars u hu))

/-! ## 3e. Monoid Homomorphism, Checked `str` Slicing, & Universal UTF-16 -/

/-- `encodeUtf8` is injective on valid Unicode scalar sequences (completing
both halves of the bijection alongside `decodeUtf8_injective`). -/
theorem encodeUtf8_injective {us vs : List Nat}
    (hu : AllUnicodeScalar us) (hv : AllUnicodeScalar vs)
    (hEq : encodeUtf8 us = encodeUtf8 vs) : us = vs := by
  have h1 := decodeUtf8_encodeUtf8 hu
  have h2 := decodeUtf8_encodeUtf8 hv
  rw [hEq] at h1
  rw [h1] at h2
  injection h2

/-- `encodeUtf8` is a list-append homomorphism. -/
theorem encodeUtf8_append :
    ∀ (us vs : List Nat),
      encodeUtf8 (us ++ vs) = encodeUtf8 us ++ encodeUtf8 vs
  | [], _ => rfl
  | u :: us, vs => by
    change
      encodeUtf8Scalar u ++ encodeUtf8 (us ++ vs) =
        (encodeUtf8Scalar u ++ encodeUtf8 us) ++ encodeUtf8 vs
    rw [encodeUtf8_append us vs, List.append_assoc]

private theorem allUnicodeScalar_append {us vs : List Nat}
    (hu : AllUnicodeScalar us) (hv : AllUnicodeScalar vs) :
    AllUnicodeScalar (us ++ vs) := by
  induction us with
  | nil => exact hv
  | cons x xs ih =>
    exact allScalar_cons (bool_and_left hu) (ih (bool_and_right hu))

/-- `decodeUtf8` is a list-append homomorphism on valid UTF-8 byte slices. -/
theorem decodeUtf8_append {xs ys : List UInt8} {us vs : List Nat}
    (hx : decodeUtf8 xs = some us) (hy : decodeUtf8 ys = some vs) :
    decodeUtf8 (xs ++ ys) = some (us ++ vs) := by
  have hAll :=
    allUnicodeScalar_append (decodeUtf8_allUnicodeScalar hx)
      (decodeUtf8_allUnicodeScalar hy)
  rw [← encodeUtf8_of_decodeUtf8 hx, ← encodeUtf8_of_decodeUtf8 hy,
      ← encodeUtf8_append us vs]
  exact decodeUtf8_encodeUtf8 hAll

private theorem appendAbstractBytes_take_drop :
    ∀ (idx : Nat) (bs : List AbstractByte),
      appendAbstractBytes (takeAbstractBytes idx bs)
        (dropAbstractBytes idx bs) = bs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: rest =>
    congrArg (b :: ·) (appendAbstractBytes_take_drop k rest)

private theorem list_take_append_drop_local {α : Type} :
    ∀ (idx : Nat) (xs : List α), xs.take idx ++ xs.drop idx = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: rest =>
    congrArg (x :: ·) (list_take_append_drop_local k rest)

/-- Computable `AbstractByte`-level decision procedure modeling Rust's
`core::str::split_at_checked`. -/
def strSplitAtChecked (bs : List AbstractByte) (idx : Nat) :
    Option (List AbstractByte × List AbstractByte) :=
  match initAbstractBytes? bs with
  | none => none
  | some raw =>
    match Nat.ble idx raw.length && isUtf8CharBoundary raw idx with
    | true => some (takeAbstractBytes idx bs, dropAbstractBytes idx bs)
    | false => none

/-- Computable `AbstractByte`-level decision procedure modeling Rust's
`core::str::get(off..off+len)` over `V2026_06_01` `sliceAbstractBytes`. -/
def strGetChecked (bs : List AbstractByte) (off len : Nat) :
    Option (List AbstractByte) :=
  match initAbstractBytes? bs with
  | none => none
  | some raw =>
    match Nat.ble (off + len) raw.length &&
          isUtf8CharBoundary raw off &&
          isUtf8CharBoundary raw (off + len) with
    | true => sliceAbstractBytes bs off len
    | false => none

/-- Exact characterization of `strSplitAtChecked` on initialized bytes. -/
theorem strSplitAtChecked_eq_some_iff
    {bs : List AbstractByte} {raw : List UInt8} (idx : Nat)
    (l r : List AbstractByte) (hInit : initAbstractBytes? bs = some raw) :
    strSplitAtChecked bs idx = some (l, r) ↔
      idx ≤ bs.length ∧
      isUtf8CharBoundary raw idx = true ∧
      l = takeAbstractBytes idx bs ∧
      r = dropAbstractBytes idx bs := by
  have hLenEq : raw.length = bs.length := initAbstractBytes?_length hInit
  dsimp only [strSplitAtChecked]
  rw [hInit]
  dsimp only
  constructor
  · intro h
    cases hCond : Nat.ble idx raw.length && isUtf8CharBoundary raw idx with
    | false =>
      rw [hCond] at h
      nomatch h
    | true =>
      rw [hCond] at h
      injection h with hPair
      injection hPair with hL hR
      have hLe : idx ≤ bs.length := by
        rw [← hLenEq]
        exact (nat_ble_iff idx raw.length).mp (bool_and_left hCond)
      exact ⟨hLe, bool_and_right hCond, hL.symm, hR.symm⟩
  · intro h
    rcases h with ⟨hLe, hBnd, hL, hR⟩
    have hBle : Nat.ble idx raw.length = true :=
      (nat_ble_iff idx raw.length).mpr (by rw [hLenEq]; exact hLe)
    rw [hBle, hBnd, hL, hR]
    rfl

/-- `strSplitAtChecked` soundness, exact byte reassembly (preserving
provenance), and `decodeUtf8` scalar-concatenation homomorphism. -/
theorem strSplitAtChecked_valid_rejoin_and_chars
    {bs l r : List AbstractByte} {idx : Nat} {raw : List UInt8}
    {us : List Nat} (hInit : initAbstractBytes? bs = some raw)
    (hDec : decodeUtf8 raw = some us)
    (hSplit : strSplitAtChecked bs idx = some (l, r)) :
    strTryFromBytesCheck l = true ∧
    strTryFromBytesCheck r = true ∧
    appendAbstractBytes l r = bs ∧
    ∃ usL usR,
      decodeUtf8 (raw.take idx) = some usL ∧
      decodeUtf8 (raw.drop idx) = some usR ∧
      usL ++ usR = us := by
  rcases (strSplitAtChecked_eq_some_iff idx l r hInit).mp hSplit with
    ⟨hLe, hBnd, hL, hR⟩
  have hValidRaw : validUtf8Bytes raw = true := by
    rw [validUtf8Bytes_eq_isSome_decodeUtf8 raw, hDec]
    rfl
  have hValidBs : strTryFromBytesCheck bs = true := by
    dsimp only [strTryFromBytesCheck]
    rw [hInit]
    exact hValidRaw
  have hAbs := core_str_split_at_checked_abstractBytes_iff hInit hValidBs hLe
  rw [hBnd] at hAbs
  have hValidL : strTryFromBytesCheck l = true := by
    rw [hL]
    exact bool_and_left hAbs
  have hValidR : strTryFromBytesCheck r = true := by
    rw [hR]
    exact bool_and_right hAbs
  have hRejoin : appendAbstractBytes l r = bs := by
    rw [hL, hR]
    exact appendAbstractBytes_take_drop idx bs
  have hIdxRaw : idx ≤ raw.length := by
    rw [initAbstractBytes?_length hInit]
    exact hLe
  have hRawSplit := core_str_split_at_checked_iff hInit hValidBs hIdxRaw
  rw [hBnd] at hRawSplit
  have hVL : validUtf8Bytes (raw.take idx) = true := bool_and_left hRawSplit
  have hVR : validUtf8Bytes (raw.drop idx) = true := bool_and_right hRawSplit
  rw [validUtf8Bytes_eq_isSome_decodeUtf8] at hVL hVR
  cases hDecL : decodeUtf8 (raw.take idx) with
  | none =>
    rw [hDecL] at hVL
    nomatch hVL
  | some usL =>
    cases hDecR : decodeUtf8 (raw.drop idx) with
    | none =>
      rw [hDecR] at hVR
      nomatch hVR
    | some usR =>
      have hApp := decodeUtf8_append hDecL hDecR
      rw [list_take_append_drop_local idx raw, hDec] at hApp
      injection hApp with hCat
      exact ⟨hValidL, hValidR, hRejoin, usL, usR, rfl, rfl, hCat.symm⟩

/-- Exact characterization of `strGetChecked` on initialized bytes. -/
theorem strGetChecked_eq_some_iff
    {bs : List AbstractByte} {raw : List UInt8} (off len : Nat)
    (sub : List AbstractByte) (hInit : initAbstractBytes? bs = some raw) :
    strGetChecked bs off len = some sub ↔
      off + len ≤ bs.length ∧
      isUtf8CharBoundary raw off = true ∧
      isUtf8CharBoundary raw (off + len) = true ∧
      sub = takeAbstractBytes len (dropAbstractBytes off bs) := by
  have hLenEq : raw.length = bs.length := initAbstractBytes?_length hInit
  dsimp only [strGetChecked]
  rw [hInit]
  dsimp only
  constructor
  · intro h
    cases hC :
        Nat.ble (off + len) raw.length &&
          isUtf8CharBoundary raw off &&
          isUtf8CharBoundary raw (off + len) with
    | false =>
      rw [hC] at h
      nomatch h
    | true =>
      rw [hC] at h
      have hEnd : isUtf8CharBoundary raw (off + len) = true :=
        bool_and_right hC
      have hLeft := bool_and_left hC
      have hStart : isUtf8CharBoundary raw off = true := bool_and_right hLeft
      have hBound : off + len ≤ bs.length := by
        rw [← hLenEq]
        exact (nat_ble_iff (off + len) raw.length).mp (bool_and_left hLeft)
      have hSlice := (initAbstractBytes?_sliceAbstractBytes off len hInit
        hBound).1
      rw [hSlice] at h
      injection h with hSub
      exact ⟨hBound, hStart, hEnd, hSub.symm⟩
  · intro h
    rcases h with ⟨hBound, hStart, hEnd, hSub⟩
    have hBle : Nat.ble (off + len) raw.length = true :=
      (nat_ble_iff (off + len) raw.length).mpr (by rw [hLenEq]; exact hBound)
    rw [hBle, hStart, hEnd]
    rw [(initAbstractBytes?_sliceAbstractBytes off len hInit hBound).1, hSub]
    rfl

/-- Soundness of `strGetChecked`: every subslice returned from a valid `str`
passes `strTryFromBytesCheck`, and every decoded scalar satisfies
`CharScalarOk`. -/
theorem strGetChecked_valid_and_chars
    {bs sub : List AbstractByte} {off len : Nat}
    (hValid : strTryFromBytesCheck bs = true)
    (hGet : strGetChecked bs off len = some sub) (layouts : LayoutTable)
    (idx : LayoutIdx) :
    strTryFromBytesCheck sub = true ∧
    ∃ subRaw us,
      initAbstractBytes? sub = some subRaw ∧
      decodeUtf8 subRaw = some us ∧
      ∀ u, u ∈ us → CharScalarOk layouts idx u := by
  rcases (strTryFromBytesCheck_eq_true_iff bs).mp hValid with ⟨raw, hInit, _⟩
  rcases (strGetChecked_eq_some_iff off len sub hInit).mp hGet with
    ⟨hBound, hStart, hEnd, hSubEq⟩
  rcases strTryFromBytesCheck_sliceAbstractBytes off len hInit hValid hBound
    hStart hEnd with ⟨sub', hSlice, _, hSubValid⟩
  have hSliceEq :=
    (initAbstractBytes?_sliceAbstractBytes off len hInit hBound).1
  rw [hSliceEq] at hSlice
  injection hSlice with hEq
  have hSubValid' : strTryFromBytesCheck sub = true := by
    rw [hSubEq, hEq]
    exact hSubValid
  exact ⟨hSubValid', strTryFromBytesCheck_charScalarOk hSubValid' layouts idx⟩

private theorem runUtf8State_err_local :
    ∀ bs : List UInt8, runUtf8State .err bs = .err
  | [] => rfl
  | _ :: rest => runUtf8State_err_local rest

private theorem not_isUtf8ContByte_of_validUtf8Bytes_cons {b : UInt8}
    {rest : List UInt8} (hValid : validUtf8Bytes (b :: rest) = true) :
    isUtf8ContByte b = false := by
  have hRun := runUtf8State_ready_of_valid hValid
  cases hC : isUtf8ContByte b with
  | false => rfl
  | true =>
    have hGe80 : 0x80 ≤ b.toNat := (nat_ble_iff _ _).mp (bool_and_left hC)
    have hLtC0 : b.toNat < 0xC0 := (nat_blt_iff _ _).mp (bool_and_right hC)
    have hLtC2 : b.toNat < 0xC2 := Nat.lt_trans hLtC0 ltRfl
    have hStep : (utf8StepState .ready b).1 = .err := by
      dsimp only [utf8StepState]
      rw [(nat_blt_false_iff _ _).mpr hGe80, (nat_blt_iff _ _).mpr hLtC2]
    dsimp only [runUtf8State, List.foldl] at hRun
    rw [hStep] at hRun
    have hErr := runUtf8State_err_local rest
    dsimp only [runUtf8State] at hErr
    rw [hErr] at hRun
    nomatch hRun

private theorem drop_cons_and_listNth_of_lt {α : Type} :
    ∀ (idx : Nat) (xs : List α),
      idx < xs.length →
      ∃ b rest, xs.drop idx = b :: rest ∧ listNth xs idx = some b
  | _, [], h => nomatch h
  | 0, b :: rest, _ => ⟨b, rest, rfl, rfl⟩
  | k + 1, _ :: rest, h =>
    drop_cons_and_listNth_of_lt k rest (Nat.lt_of_succ_lt_succ h)

private theorem list_take_add_local {α : Type} :
    ∀ (off len : Nat) (xs : List α),
      xs.take (off + len) = xs.take off ++ (xs.drop off).take len
  | 0, len, xs => by
    rw [Nat.zero_add]
    rfl
  | _ + 1, len, [] => by
    rw [Nat.succ_add]
    cases len <;> rfl
  | k + 1, len, x :: rest => by
    rw [Nat.succ_add]
    exact congrArg (x :: ·) (list_take_add_local k len rest)

/-- Completeness of `strGetChecked` on non-empty subslices (`0 < len`): if an
in-bounds non-empty `sliceAbstractBytes` of a valid `str` passes
`strTryFromBytesCheck`, both endpoints are UTF-8 character boundaries and
`strGetChecked` returns that exact subslice. (For `len = 0`, `strGetChecked`
additionally rejects interior non-boundary offsets, matching `core::str::get`
on `&"€"[1..1]`.) -/
theorem strGetChecked_complete_of_nonempty_valid
    {bs sub : List AbstractByte} {off len : Nat}
    (hValid : strTryFromBytesCheck bs = true) (hPos : 0 < len)
    (hSlice : sliceAbstractBytes bs off len = some sub)
    (hSubValid : strTryFromBytesCheck sub = true) :
    strGetChecked bs off len = some sub := by
  rcases (strTryFromBytesCheck_eq_true_iff bs).mp hValid with
    ⟨raw, hInit, hValidRaw⟩
  have hBound : off + len ≤ bs.length := by
    dsimp only [sliceAbstractBytes] at hSlice
    cases hBle : Nat.ble (Nat.add off len) (length bs) with
    | false =>
      rw [hBle] at hSlice
      nomatch hSlice
    | true =>
      exact (nat_ble_iff (off + len) bs.length).mp hBle
  have hSliceEq := initAbstractBytes?_sliceAbstractBytes off len hInit hBound
  rw [hSliceEq.1] at hSlice
  injection hSlice with hSubEq
  have hSubRawValid : validUtf8Bytes ((raw.drop off).take len) = true := by
    dsimp only [strTryFromBytesCheck] at hSubValid
    rw [← hSubEq, hSliceEq.2] at hSubValid
    exact hSubValid
  have hBoundRaw : off + len ≤ raw.length := by
    rw [initAbstractBytes?_length hInit]
    exact hBound
  have hOffLtSum : off < off + len := Nat.lt_add_of_pos_right hPos
  have hOffLtRaw : off < raw.length := Nat.lt_of_lt_of_le hOffLtSum hBoundRaw
  rcases drop_cons_and_listNth_of_lt off raw hOffLtRaw with
    ⟨b, dropRest, hDropEq, hNth⟩
  cases len with
  | zero => nomatch hPos
  | succ m =>
    have hConsValid : validUtf8Bytes (b :: dropRest.take m) = true := by
      rw [hDropEq] at hSubRawValid
      exact hSubRawValid
    have hNotCont := not_isUtf8ContByte_of_validUtf8Bytes_cons hConsValid
    have hStart : isUtf8CharBoundary raw off = true := by
      dsimp only [isUtf8CharBoundary]
      rw [nat_beq_false_of_ne_local (Nat.ne_of_lt hOffLtRaw), hNth]
      dsimp only
      rw [hNotCont]
      rfl
    have hOffSplit :=
      validUtf8_take_drop_iff_charBoundary hValidRaw (Nat.le_of_lt hOffLtRaw)
    rw [hStart] at hOffSplit
    have hTakeOffValid : validUtf8Bytes (raw.take off) = true :=
      bool_and_left hOffSplit
    have hTakeEndReady :
        runUtf8State .ready (raw.take (off + (m + 1))) = .ready := by
      rw [list_take_add_local off (m + 1) raw, runUtf8State_append_local,
          runUtf8State_ready_of_valid hTakeOffValid,
          runUtf8State_ready_of_valid hSubRawValid]
    have hDropEndReady :
        runUtf8State .ready (raw.drop (off + (m + 1))) = .ready := by
      have hRawReady := runUtf8State_ready_of_valid hValidRaw
      rw [← list_take_append_drop_local (off + (m + 1)) raw,
          runUtf8State_append_local, hTakeEndReady] at hRawReady
      exact hRawReady
    have hTakeEndValid : validUtf8Bytes (raw.take (off + (m + 1))) = true := by
      dsimp only [validUtf8Bytes]
      rw [hTakeEndReady]
      rfl
    have hDropEndValid : validUtf8Bytes (raw.drop (off + (m + 1))) = true := by
      dsimp only [validUtf8Bytes]
      rw [hDropEndReady]
      rfl
    have hEnd : isUtf8CharBoundary raw (off + (m + 1)) = true := by
      have hSplit := validUtf8_take_drop_iff_charBoundary hValidRaw hBoundRaw
      rw [hTakeEndValid, hDropEndValid] at hSplit
      exact hSplit.symm
    exact (strGetChecked_eq_some_iff off (m + 1) sub hInit).mpr
      ⟨hBound, hStart, hEnd, hSubEq.symm⟩

/-- `ByteSeqValid` in `.Valid` mode for `char` agrees identically with
`.BitValid` mode. -/
theorem byteSeqValid_char_valid_iff (layouts : LayoutTable) (idx : LayoutIdx)
    (bs : List AbstractByte) :
    ByteSeqValid layouts { kind := .char, layoutIdx := idx } .Valid bs ↔
      ∃ raw,
        initAbstractBytes? bs = some raw ∧
        raw.length = 4 ∧
        isUnicodeScalarNat (decodeLittleEndianRaw raw) = true :=
  byteSeqValid_char_bitValid_iff layouts idx bs

/-- `ByteSeqValid` in `.Initialized` mode for `char` requires only 4
initialized bytes (no Unicode scalar check), exposing the exact gap between
`.Initialized` and `.BitValid` that witnesses `¬ IsFromBytes` for `char`. -/
theorem byteSeqValid_char_initialized_iff (layouts : LayoutTable)
    (idx : LayoutIdx) (bs : List AbstractByte) :
    ByteSeqValid layouts { kind := .char, layoutIdx := idx } .Initialized bs ↔
      ∃ raw, initAbstractBytes? bs = some raw ∧ raw.length = 4 := by
  constructor
  · intro hI
    rcases hI with ⟨sz, hSz, hLen, hInitB⟩
    dsimp only [rigidTyByteSize, rigidTyKindByteSize] at hSz
    injection hSz with hSz4
    subst hSz4
    have hSome := (initAbstractBytes?_isSome_iff_allBytesInitialized bs).mpr
      hInitB
    cases hInit : initAbstractBytes? bs with
    | none =>
      rw [hInit] at hSome
      nomatch hSome
    | some raw =>
      refine ⟨raw, rfl, ?_⟩
      rw [initAbstractBytes?_length hInit]
      exact hLen
  · intro hEx
    rcases hEx with ⟨raw, hInit, hRaw4⟩
    have hBs4 : length bs = 4 := by
      change bs.length = 4
      rw [← initAbstractBytes?_length hInit]
      exact hRaw4
    have hInitB : allBytesInitialized bs = true := by
      rw [← initAbstractBytes?_isSome_eq_allBytesInitialized bs, hInit]
      rfl
    exact ⟨4, rfl, hBs4, hInitB⟩

/-- Universal UTF-16 surrogate-pair decoding across all `1,048,576` `(hi, lo)`
pairs: emits `[surrogatePairScalar hi.toNat lo.toNat]` and satisfies
`isValidCharCode`. -/
theorem decodeUtf16Lossy_pair (hi lo : UInt16)
    (hHi : isHighSurrogate hi.toNat = true)
    (hLo : isLowSurrogate lo.toNat = true) :
    decodeUtf16Lossy [hi, lo] = [surrogatePairScalar hi.toNat lo.toNat] ∧
    isValidCharCode (surrogatePairScalar hi.toNat lo.toNat) = true := by
  refine ⟨?_, surrogatePairScalar_isValidCharCode hHi hLo⟩
  dsimp only [decodeUtf16Lossy, List.foldl, utf16LossyStep]
  rw [hHi]
  dsimp only
  rw [hLo]
  rfl

/-- Universal UTF-16 lone high-surrogate decoding: emits `[0xFFFD]`. -/
theorem decodeUtf16Lossy_lone_high (hi : UInt16)
    (hHi : isHighSurrogate hi.toNat = true) :
    decodeUtf16Lossy [hi] = [0xFFFD] := by
  dsimp only [decodeUtf16Lossy, List.foldl, utf16LossyStep]
  rw [hHi]
  rfl

/-- Universal UTF-16 lone low-surrogate decoding: emits `[0xFFFD]`. -/
theorem decodeUtf16Lossy_lone_low (lo : UInt16)
    (hLo : isLowSurrogate lo.toNat = true) :
    decodeUtf16Lossy [lo] = [0xFFFD] := by
  have hNotHi : isHighSurrogate lo.toNat = false := by
    have hGeDC : 0xDC00 ≤ lo.toNat := (nat_ble_iff _ _).mp (bool_and_left hLo)
    have hGtDB : 0xDBFF < lo.toNat := Nat.lt_of_lt_of_le ltRfl hGeDC
    dsimp only [isHighSurrogate]
    rw [(nat_ble_false_iff lo.toNat 0xDBFF).mpr hGtDB]
    cases Nat.ble 0xD800 lo.toNat <;> rfl
  dsimp only [decodeUtf16Lossy, List.foldl, utf16LossyStep]
  rw [hNotHi]
  dsimp only
  rw [hLo]
  rfl

/-- Universal UTF-16 BMP non-surrogate decoding: preserves `[cu.toNat]` and
satisfies `isValidCharCode`. -/
theorem decodeUtf16Lossy_bmp (cu : UInt16)
    (hHi : isHighSurrogate cu.toNat = false)
    (hLo : isLowSurrogate cu.toNat = false) :
    decodeUtf16Lossy [cu] = [cu.toNat] ∧
    isValidCharCode cu.toNat = true := by
  refine ⟨?_, ?_⟩
  · dsimp only [decodeUtf16Lossy, List.foldl, utf16LossyStep]
    rw [hHi]
    dsimp only
    rw [hLo]
    rfl
  · rw [← isUnicodeScalarNat_eq_isValidCharCode]
    exact bmp_nonSurrogate_isScalar cu hHi hLo

/-- Combined `V2026_06_01` `AbstractByte` UTF-16 lossy transcoding bridge:
valid `strTryFromBytesCheck`, tight `3×` byte capacity bound
(`length bs ≤ 3 * u16.length`), exact `decodeUtf8` recovery, and `CharScalarOk`
for every emitted scalar. -/
theorem strTryFromBytesCheck_utf16Lossy_len_and_chars (u16 : List UInt16)
    (layouts : LayoutTable) (idx : LayoutIdx) :
    let bs := liftRawBytes (encodeUtf8LossyFromUtf16 u16)
    strTryFromBytesCheck bs = true ∧
    length bs ≤ 3 * u16.length ∧
    initAbstractBytes? bs = some (encodeUtf8LossyFromUtf16 u16) ∧
    decodeUtf8 (encodeUtf8LossyFromUtf16 u16) = some (decodeUtf16Lossy u16) ∧
    ∀ u, u ∈ decodeUtf16Lossy u16 → CharScalarOk layouts idx u := by
  have hInit := initAbstractBytes?_liftRawBytes (encodeUtf8LossyFromUtf16 u16)
  have hLenEq :
      length (liftRawBytes (encodeUtf8LossyFromUtf16 u16)) =
        (encodeUtf8LossyFromUtf16 u16).length :=
    (initAbstractBytes?_length hInit).symm
  refine ⟨?_, ?_, hInit, decodeUtf8_encodeUtf8LossyFromUtf16 u16,
    decodeUtf16Lossy_charScalarOk u16 layouts idx⟩
  · rw [strTryFromBytesCheck_liftRawBytes]
    exact validUtf8Bytes_encodeUtf8LossyFromUtf16 u16
  · rw [hLenEq]
    exact utf8_len_le_three_mul_utf16_len u16

/-! ## 3f. UTF-16 Encoding & Lossless `str` <-> UTF-16 Round-Trip -/

/-- Encode one Unicode scalar as UTF-16 code units (`char::encode_utf16`):
BMP scalars as one unit, supplementary scalars as a surrogate pair. -/
def encodeUtf16Scalar (u : Nat) : List UInt16 :=
  match Nat.blt u 0x10000 with
  | true => [UInt16.ofNat u]
  | false =>
    [UInt16.ofNat (0xD800 + Nat.div (u - 0x10000) 0x400),
     UInt16.ofNat (0xDC00 + Nat.mod (u - 0x10000) 0x400)]

/-- Encode a scalar sequence as UTF-16 (`str::encode_utf16`, `List.foldr`). -/
def encodeUtf16 (us : List Nat) : List UInt16 :=
  us.foldr (fun u acc => encodeUtf16Scalar u ++ acc) []

private theorem list_foldl_append_local {α β : Type} (f : β → α → β) :
    ∀ (xs ys : List α) (init : β),
      (xs ++ ys).foldl f init = ys.foldl f (xs.foldl f init)
  | [], _, _ => rfl
  | x :: xs, ys, init => list_foldl_append_local f xs ys (f init x)

private theorem not_surrogate_of_isUnicodeScalarNat {u : Nat}
    (h : isUnicodeScalarNat u = true) :
    isHighSurrogate u = false ∧ isLowSurrogate u = false := by
  dsimp only [isUnicodeScalarNat] at h
  cases hD8 : Nat.blt u 0xD800 with
  | true =>
    have hLt : u < 0xD800 := (nat_blt_iff _ _).mp hD8
    have h1 : Nat.ble 0xD800 u = false := (nat_ble_false_iff _ _).mpr hLt
    have h2 : Nat.ble 0xDC00 u = false :=
      (nat_ble_false_iff _ _).mpr (Nat.lt_trans hLt ltRfl)
    dsimp only [isHighSurrogate, isLowSurrogate]
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  | false =>
    rw [hD8, Bool.false_or] at h
    have hGe : 0xE000 ≤ u := (nat_ble_iff _ _).mp (bool_and_left h)
    have h1 : Nat.ble u 0xDBFF = false :=
      (nat_ble_false_iff _ _).mpr (Nat.lt_of_lt_of_le ltRfl hGe)
    have h2 : Nat.ble u 0xDFFF = false :=
      (nat_ble_false_iff _ _).mpr (Nat.lt_of_lt_of_le ltRfl hGe)
    dsimp only [isHighSurrogate, isLowSurrogate]
    rw [h1, h2]
    cases Nat.ble 0xD800 u <;> cases Nat.ble 0xDC00 u <;> exact ⟨rfl, rfl⟩

private theorem utf16LossyStep_none_high {cu : UInt16} (acc : List Nat)
    (h : isHighSurrogate cu.toNat = true) :
    utf16LossyStep (none, acc) cu = (some cu.toNat, acc) := by
  dsimp only [utf16LossyStep]
  rw [h]

private theorem utf16LossyStep_some_low {cu : UInt16} (hi : Nat)
    (acc : List Nat) (h : isLowSurrogate cu.toNat = true) :
    utf16LossyStep (some hi, acc) cu =
      (none, surrogatePairScalar hi cu.toNat :: acc) := by
  dsimp only [utf16LossyStep]
  rw [h]

private theorem encodeUtf16Scalar_of_lt {u : Nat} (h : u < 0x10000) :
    encodeUtf16Scalar u = [UInt16.ofNat u] := by
  unfold encodeUtf16Scalar
  rw [(nat_blt_iff _ _).mpr h]

private theorem encodeUtf16Scalar_of_ge {u : Nat} (h : 0x10000 ≤ u) :
    encodeUtf16Scalar u =
      [UInt16.ofNat (0xD800 + Nat.div (u - 0x10000) 0x400),
       UInt16.ofNat (0xDC00 + Nat.mod (u - 0x10000) 0x400)] := by
  unfold encodeUtf16Scalar
  rw [(nat_blt_false_iff _ _).mpr h]

private theorem list_foldl_single_local {α β : Type} (f : β → α → β)
    (init : β) (a : α) : [a].foldl f init = f init a := rfl

private theorem list_foldl_pair_local {α β : Type} (f : β → α → β)
    (init : β) (a b : α) : [a, b].foldl f init = f (f init a) b := rfl

private theorem utf16LossyStep_none_bmp {cu : UInt16} (acc : List Nat)
    (hHi : isHighSurrogate cu.toNat = false)
    (hLo : isLowSurrogate cu.toNat = false) :
    utf16LossyStep (none, acc) cu = (none, cu.toNat :: acc) := by
  dsimp only [utf16LossyStep]
  rw [hHi]
  dsimp only
  rw [hLo]

private theorem utf16Step_encodeUtf16Scalar_bmp {u : Nat}
    (hScalar : isUnicodeScalarNat u = true) (hLt : u < 0x10000)
    (acc : List Nat) :
    (encodeUtf16Scalar u).foldl utf16LossyStep (none, acc) =
      (none, u :: acc) := by
  have hNS := not_surrogate_of_isUnicodeScalarNat hScalar
  rw [encodeUtf16Scalar_of_lt hLt, list_foldl_single_local]
  generalize hCuDef : UInt16.ofNat u = cu
  have hTo : cu.toNat = u := by
    rw [← hCuDef]
    exact u16_toNat_ofNat_of_lt hLt
  have hHi : isHighSurrogate cu.toNat = false := by
    rw [hTo]
    exact hNS.1
  have hLo : isLowSurrogate cu.toNat = false := by
    rw [hTo]
    exact hNS.2
  rw [utf16LossyStep_none_bmp acc hHi hLo, hTo]

private theorem utf16Step_encodeUtf16Scalar_supp {u : Nat}
    (hGe : 0x10000 ≤ u) (hLe : u ≤ 0x10FFFF) (acc : List Nat) :
    (encodeUtf16Scalar u).foldl utf16LossyStep (none, acc) =
      (none, u :: acc) := by
  have hV : u - 0x10000 < 0x400 * 0x400 :=
    Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hLe 0x10000) ltRfl
  have hQ : Nat.div (u - 0x10000) 0x400 < 0x400 := nat_div_lt_of_lt_mul hV
  have hR : Nat.mod (u - 0x10000) 0x400 < 0x400 := nat_mod_lt _ ltRfl
  have hDM :
      0x400 * Nat.div (u - 0x10000) 0x400 + Nat.mod (u - 0x10000) 0x400 =
        u - 0x10000 :=
    nat_div_add_mod _ _
  rw [encodeUtf16Scalar_of_ge hGe, list_foldl_pair_local]
  generalize Nat.div (u - 0x10000) 0x400 = q at hQ hDM ⊢
  generalize Nat.mod (u - 0x10000) 0x400 = r at hR hDM ⊢
  have hHiLt : 0xD800 + q < 0x10000 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hQ 0xD800) leRfl
  have hLoLt : 0xDC00 + r < 0x10000 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hR 0xDC00) leRfl
  have hHiLe : 0xD800 + q ≤ 0xDBFF :=
    Nat.le_of_lt_succ (Nat.add_lt_add_left hQ 0xD800)
  have hLoLe : 0xDC00 + r ≤ 0xDFFF :=
    Nat.le_of_lt_succ (Nat.add_lt_add_left hR 0xDC00)
  have hHiS : isHighSurrogate (0xD800 + q) = true := by
    dsimp only [isHighSurrogate]
    rw [(nat_ble_iff _ _).mpr (Nat.le_add_right 0xD800 q),
      (nat_ble_iff _ _).mpr hHiLe]
    rfl
  have hLoS : isLowSurrogate (0xDC00 + r) = true := by
    dsimp only [isLowSurrogate]
    rw [(nat_ble_iff _ _).mpr (Nat.le_add_right 0xDC00 r),
      (nat_ble_iff _ _).mpr hLoLe]
    rfl
  have hPair : surrogatePairScalar (0xD800 + q) (0xDC00 + r) = u := by
    dsimp only [surrogatePairScalar]
    rw [nat_add_sub_cancel_left, nat_add_sub_cancel_left, Nat.add_assoc,
      Nat.mul_comm q 0x400, hDM, Nat.add_comm, nat_sub_add_cancel hGe]
  generalize hHiDef : UInt16.ofNat (0xD800 + q) = hiU
  generalize hLoDef : UInt16.ofNat (0xDC00 + r) = loU
  have hHiTo : hiU.toNat = 0xD800 + q := by
    rw [← hHiDef]
    exact u16_toNat_ofNat_of_lt hHiLt
  have hLoTo : loU.toNat = 0xDC00 + r := by
    rw [← hLoDef]
    exact u16_toNat_ofNat_of_lt hLoLt
  have hHiS' : isHighSurrogate hiU.toNat = true := by
    rw [hHiTo]
    exact hHiS
  have hLoS' : isLowSurrogate loU.toNat = true := by
    rw [hLoTo]
    exact hLoS
  rw [utf16LossyStep_none_high acc hHiS',
    utf16LossyStep_some_low _ acc hLoS', hHiTo, hLoTo, hPair]

private theorem utf16Step_encodeUtf16Scalar {u : Nat}
    (hScalar : isUnicodeScalarNat u = true) (acc : List Nat) :
    (encodeUtf16Scalar u).foldl utf16LossyStep (none, acc) =
      (none, u :: acc) := by
  cases hBmp : Nat.blt u 0x10000 with
  | true =>
    exact utf16Step_encodeUtf16Scalar_bmp hScalar
      ((nat_blt_iff _ _).mp hBmp) acc
  | false =>
    exact utf16Step_encodeUtf16Scalar_supp
      ((nat_blt_false_iff _ _).mp hBmp)
      (le_maxUnicodeScalar_of_isUnicodeScalarNat hScalar) acc

private theorem foldl_utf16_encodeUtf16 :
    ∀ (us acc : List Nat), AllUnicodeScalar us →
      (encodeUtf16 us).foldl utf16LossyStep (none, acc) =
        (none, List.reverseAux us acc)
  | [], _, _ => rfl
  | u :: us, acc, hAll => by
    change
      (encodeUtf16Scalar u ++ encodeUtf16 us).foldl utf16LossyStep
        (none, acc) = _
    rw [list_foldl_append_local,
      utf16Step_encodeUtf16Scalar (bool_and_left hAll) acc]
    exact foldl_utf16_encodeUtf16 us (u :: acc) (bool_and_right hAll)

/-- Lossless UTF-16 round-trip on scalar sequences:
`decodeUtf16Lossy (encodeUtf16 us) = us` (no `U+FFFD` is ever introduced). -/
theorem decodeUtf16Lossy_encodeUtf16 {us : List Nat}
    (hAll : AllUnicodeScalar us) : decodeUtf16Lossy (encodeUtf16 us) = us := by
  dsimp only [decodeUtf16Lossy]
  rw [foldl_utf16_encodeUtf16 us [] hAll]
  exact reverseAux_reverse_local us []

/-- UTF-16 -> UTF-8 transcoding is faithful on well-formed UTF-16:
`encodeUtf8LossyFromUtf16 (encodeUtf16 us) = encodeUtf8 us`. -/
theorem encodeUtf8LossyFromUtf16_encodeUtf16 {us : List Nat}
    (hAll : AllUnicodeScalar us) :
    encodeUtf8LossyFromUtf16 (encodeUtf16 us) = encodeUtf8 us := by
  unfold encodeUtf8LossyFromUtf16
  rw [decodeUtf16Lossy_encodeUtf16 hAll]

/-- `encodeUtf16` is injective on Unicode scalar sequences. -/
theorem encodeUtf16_injective {us vs : List Nat}
    (hu : AllUnicodeScalar us) (hv : AllUnicodeScalar vs)
    (hEq : encodeUtf16 us = encodeUtf16 vs) : us = vs := by
  rw [← decodeUtf16Lossy_encodeUtf16 hu, hEq, decodeUtf16Lossy_encodeUtf16 hv]

private theorem encodeUtf16Scalar_len_le (u : Nat) :
    (encodeUtf16Scalar u).length ≤ (encodeUtf8Scalar u).length := by
  unfold encodeUtf16Scalar encodeUtf8Scalar
  cases hB : Nat.blt u 0x10000 with
  | true =>
    cases Nat.blt u 0x80 with
    | true => exact Nat.le_refl _
    | false => cases Nat.blt u 0x800 <;> exact leRfl
  | false =>
    have hGe : 0x10000 ≤ u := (nat_blt_false_iff _ _).mp hB
    rw [(nat_blt_false_iff _ _).mpr (Nat.le_trans leRfl hGe)]
    dsimp only
    rw [(nat_blt_false_iff _ _).mpr (Nat.le_trans leRfl hGe)]
    exact leRfl

/-- `str::encode_utf16().count() ≤ str::len()`: the UTF-16 unit count never
exceeds the UTF-8 byte count. -/
theorem encodeUtf16_len_le_encodeUtf8_len :
    ∀ us : List Nat, (encodeUtf16 us).length ≤ (encodeUtf8 us).length
  | [] => Nat.le_refl 0
  | u :: us => by
    change
      (encodeUtf16Scalar u ++ encodeUtf16 us).length ≤
        (encodeUtf8Scalar u ++ encodeUtf8 us).length
    rw [List.length_append, List.length_append]
    exact Nat.add_le_add (encodeUtf16Scalar_len_le u)
      (encodeUtf16_len_le_encodeUtf8_len us)

/-- Converse capacity bound on scalar sequences: the UTF-8 byte count is at
most `3×` the UTF-16 unit count. -/
theorem encodeUtf8_len_le_three_mul_encodeUtf16_len {us : List Nat}
    (hAll : AllUnicodeScalar us) :
    (encodeUtf8 us).length ≤ 3 * (encodeUtf16 us).length := by
  rw [← encodeUtf8LossyFromUtf16_encodeUtf16 hAll]
  exact utf8_len_le_three_mul_utf16_len (encodeUtf16 us)

/-- `str` -> UTF-16 -> `str` round-trip at the `V2026_06_01` `AbstractByte`
level: for every slice accepted by `strTryFromBytesCheck`, re-encoding its
chars as UTF-16 is lossless and transcoding back recovers the exact raw bytes
(`String::from_utf16_lossy(&s.encode_utf16().collect::<Vec<_>>()) == s`). -/
theorem strTryFromBytesCheck_utf16_roundtrip {bs : List AbstractByte}
    (hValid : strTryFromBytesCheck bs = true) :
    ∃ raw us,
      initAbstractBytes? bs = some raw ∧ decodeUtf8 raw = some us ∧
      decodeUtf16Lossy (encodeUtf16 us) = us ∧
      encodeUtf8LossyFromUtf16 (encodeUtf16 us) = raw ∧
      (encodeUtf16 us).length ≤ raw.length ∧
      raw.length ≤ 3 * (encodeUtf16 us).length := by
  rcases (strTryFromBytesCheck_eq_true_iff_decodeUtf8 bs).mp hValid with
    ⟨raw, us, hInit, hDec⟩
  have hAll := decodeUtf8_allUnicodeScalar hDec
  have hRaw : encodeUtf8 us = raw := encodeUtf8_of_decodeUtf8 hDec
  refine ⟨raw, us, hInit, hDec, decodeUtf16Lossy_encodeUtf16 hAll, ?_, ?_,
    ?_⟩
  · rw [encodeUtf8LossyFromUtf16_encodeUtf16 hAll]
    exact hRaw
  · rw [← hRaw]
    exact encodeUtf16_len_le_encodeUtf8_len us
  · rw [← hRaw]
    exact encodeUtf8_len_le_three_mul_encodeUtf16_len hAll

/-! ## 3g. Strict RFC 2781 UTF-16 Bijection & Lossy-Strict Agreement -/

/-- States of the strict RFC 2781 UTF-16 validator and decoder DFA
(`String::from_utf16` without `U+FFFD` replacement). -/
inductive Utf16StrictState : Type where
  | ready : Utf16StrictState
  | needLow (hi : Nat) : Utf16StrictState
  | err : Utf16StrictState

/-- Single code-unit step of strict RFC 2781 UTF-16 decoding. -/
def utf16StrictStep (st : Utf16StrictState × List Nat) (cu : UInt16) :
    Utf16StrictState × List Nat :=
  let w := cu.toNat
  match st.1 with
  | .ready =>
    match isHighSurrogate w with
    | true => (.needLow w, st.2)
    | false =>
      match isLowSurrogate w with
      | true => (.err, st.2)
      | false => (.ready, w :: st.2)
  | .needLow hi =>
    match isLowSurrogate w with
    | true => (.ready, surrogatePairScalar hi w :: st.2)
    | false => (.err, st.2)
  | .err => (.err, st.2)

/-- Run the strict UTF-16 decoder (`List.foldl`, `0` `._unsafe_rec`). -/
def runUtf16Strict (st : Utf16StrictState) (rev : List Nat)
    (u16 : List UInt16) : Utf16StrictState × List Nat :=
  u16.foldl utf16StrictStep (st, rev)

/-- Strict RFC 2781 UTF-16 decoder (`String::from_utf16`), returning `none` on
any unpaired high or low surrogate. -/
def decodeUtf16Strict (u16 : List UInt16) : Option (List Nat) :=
  let r := runUtf16Strict .ready [] u16
  match r.1 with
  | .ready => some r.2.reverse
  | .needLow _ => none
  | .err => none

/-- Strict RFC 2781 UTF-16 validity predicate on `List UInt16`. -/
def validUtf16Units (u16 : List UInt16) : Bool :=
  (decodeUtf16Strict u16).isSome

theorem validUtf16Units_eq_isSome_decodeUtf16Strict (u16 : List UInt16) :
    validUtf16Units u16 = (decodeUtf16Strict u16).isSome := rfl

private theorem u16_ofNat_toNat_eq (cu : UInt16) : UInt16.ofNat cu.toNat = cu :=
  u16_eq_of_toNat_eq (u16_toNat_ofNat_of_lt (u16_toNat_lt cu))

private theorem u16_ofNat_base_sub {cu : UInt16} {base : Nat}
    (h : base ≤ cu.toNat) : UInt16.ofNat (base + (cu.toNat - base)) = cu := by
  rw [Nat.add_comm, nat_sub_add_cancel h]
  exact u16_ofNat_toNat_eq cu

private theorem divMod1024_local (q c : Nat) (hc : c < 0x400) :
    Nat.div (q * 0x400 + c) 0x400 = q ∧ Nat.mod (q * 0x400 + c) 0x400 = c := by
  have hEq : q * 0x400 + c = c + 0x400 * q := by
    rw [Nat.add_comm, Nat.mul_comm]
  rw [hEq]
  refine ⟨?_, ?_⟩
  · rw [nat_add_mul_div_left c q (ltRfl : 0 < 0x400), nat_div_eq_of_lt hc,
      Nat.zero_add]
  · rw [nat_add_mul_mod_self_left c 0x400 q, nat_mod_eq_of_lt hc]

private theorem encodeUtf16Scalar_bmp (cu : UInt16) :
    encodeUtf16Scalar cu.toNat = [cu] := by
  rw [encodeUtf16Scalar_of_lt (u16_toNat_lt cu), u16_ofNat_toNat_eq cu]

private theorem encodeUtf16Scalar_surrogatePair (hi lo : UInt16)
    (hHi : isHighSurrogate hi.toNat = true)
    (hLo : isLowSurrogate lo.toNat = true) :
    encodeUtf16Scalar (surrogatePairScalar hi.toNat lo.toNat) = [hi, lo] := by
  have hHiGe : 0xD800 ≤ hi.toNat := (nat_ble_iff _ _).mp (bool_and_left hHi)
  have hLoGe : 0xDC00 ≤ lo.toNat := (nat_ble_iff _ _).mp (bool_and_left hLo)
  have hLoLe : lo.toNat ≤ 0xDFFF := (nat_ble_iff _ _).mp (bool_and_right hLo)
  have hLoSubLt : lo.toNat - 0xDC00 < 0x400 :=
    Nat.lt_succ_of_le (Nat.sub_le_sub_right hLoLe 0xDC00)
  have hSpGe : 0x10000 ≤ surrogatePairScalar hi.toNat lo.toNat := by
    dsimp only [surrogatePairScalar]
    rw [Nat.add_assoc]
    exact Nat.le_add_right 0x10000 _
  have hSub :
      surrogatePairScalar hi.toNat lo.toNat - 0x10000 =
        (hi.toNat - 0xD800) * 0x400 + (lo.toNat - 0xDC00) := by
    dsimp only [surrogatePairScalar]
    rw [Nat.add_assoc, nat_add_sub_cancel_left]
  have hDM :=
    divMod1024_local (hi.toNat - 0xD800) (lo.toNat - 0xDC00) hLoSubLt
  rw [encodeUtf16Scalar_of_ge hSpGe, hSub, hDM.1, hDM.2,
      u16_ofNat_base_sub hHiGe, u16_ofNat_base_sub hLoGe]

private theorem utf16StrictStep_ready_high {cu : UInt16} (acc : List Nat)
    (h : isHighSurrogate cu.toNat = true) :
    utf16StrictStep (.ready, acc) cu = (.needLow cu.toNat, acc) := by
  dsimp only [utf16StrictStep]
  rw [h]

private theorem utf16StrictStep_needLow_low {cu : UInt16} (hi : Nat)
    (acc : List Nat) (h : isLowSurrogate cu.toNat = true) :
    utf16StrictStep (.needLow hi, acc) cu =
      (.ready, surrogatePairScalar hi cu.toNat :: acc) := by
  dsimp only [utf16StrictStep]
  rw [h]

private theorem utf16StrictStep_ready_bmp {cu : UInt16} (acc : List Nat)
    (hHi : isHighSurrogate cu.toNat = false)
    (hLo : isLowSurrogate cu.toNat = false) :
    utf16StrictStep (.ready, acc) cu = (.ready, cu.toNat :: acc) := by
  dsimp only [utf16StrictStep]
  rw [hHi]
  dsimp only
  rw [hLo]

private theorem utf16StrictStep_encodeUtf16Scalar_bmp {u : Nat}
    (hScalar : isUnicodeScalarNat u = true) (hLt : u < 0x10000)
    (acc : List Nat) :
    (encodeUtf16Scalar u).foldl utf16StrictStep (.ready, acc) =
      (.ready, u :: acc) := by
  have hNS := not_surrogate_of_isUnicodeScalarNat hScalar
  rw [encodeUtf16Scalar_of_lt hLt, list_foldl_single_local]
  generalize hCuDef : UInt16.ofNat u = cu
  have hTo : cu.toNat = u := by
    rw [← hCuDef]
    exact u16_toNat_ofNat_of_lt hLt
  have hHi : isHighSurrogate cu.toNat = false := by
    rw [hTo]
    exact hNS.1
  have hLo : isLowSurrogate cu.toNat = false := by
    rw [hTo]
    exact hNS.2
  rw [utf16StrictStep_ready_bmp acc hHi hLo, hTo]

private theorem utf16StrictStep_encodeUtf16Scalar_supp {u : Nat}
    (hGe : 0x10000 ≤ u) (hLe : u ≤ 0x10FFFF) (acc : List Nat) :
    (encodeUtf16Scalar u).foldl utf16StrictStep (.ready, acc) =
      (.ready, u :: acc) := by
  have hV : u - 0x10000 < 0x400 * 0x400 :=
    Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hLe 0x10000) ltRfl
  have hQ : Nat.div (u - 0x10000) 0x400 < 0x400 := nat_div_lt_of_lt_mul hV
  have hR : Nat.mod (u - 0x10000) 0x400 < 0x400 := nat_mod_lt _ ltRfl
  have hDM :
      0x400 * Nat.div (u - 0x10000) 0x400 + Nat.mod (u - 0x10000) 0x400 =
        u - 0x10000 :=
    nat_div_add_mod _ _
  rw [encodeUtf16Scalar_of_ge hGe, list_foldl_pair_local]
  generalize Nat.div (u - 0x10000) 0x400 = q at hQ hDM ⊢
  generalize Nat.mod (u - 0x10000) 0x400 = r at hR hDM ⊢
  have hHiLt : 0xD800 + q < 0x10000 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hQ 0xD800) leRfl
  have hLoLt : 0xDC00 + r < 0x10000 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hR 0xDC00) leRfl
  have hHiLe : 0xD800 + q ≤ 0xDBFF :=
    Nat.le_of_lt_succ (Nat.add_lt_add_left hQ 0xD800)
  have hLoLe : 0xDC00 + r ≤ 0xDFFF :=
    Nat.le_of_lt_succ (Nat.add_lt_add_left hR 0xDC00)
  have hHiS : isHighSurrogate (0xD800 + q) = true := by
    dsimp only [isHighSurrogate]
    rw [(nat_ble_iff _ _).mpr (Nat.le_add_right 0xD800 q),
      (nat_ble_iff _ _).mpr hHiLe]
    rfl
  have hLoS : isLowSurrogate (0xDC00 + r) = true := by
    dsimp only [isLowSurrogate]
    rw [(nat_ble_iff _ _).mpr (Nat.le_add_right 0xDC00 r),
      (nat_ble_iff _ _).mpr hLoLe]
    rfl
  have hPair : surrogatePairScalar (0xD800 + q) (0xDC00 + r) = u := by
    dsimp only [surrogatePairScalar]
    rw [nat_add_sub_cancel_left, nat_add_sub_cancel_left, Nat.add_assoc,
      Nat.mul_comm q 0x400, hDM, Nat.add_comm, nat_sub_add_cancel hGe]
  generalize hHiDef : UInt16.ofNat (0xD800 + q) = hiU
  generalize hLoDef : UInt16.ofNat (0xDC00 + r) = loU
  have hHiTo : hiU.toNat = 0xD800 + q := by
    rw [← hHiDef]
    exact u16_toNat_ofNat_of_lt hHiLt
  have hLoTo : loU.toNat = 0xDC00 + r := by
    rw [← hLoDef]
    exact u16_toNat_ofNat_of_lt hLoLt
  have hHiS' : isHighSurrogate hiU.toNat = true := by
    rw [hHiTo]
    exact hHiS
  have hLoS' : isLowSurrogate loU.toNat = true := by
    rw [hLoTo]
    exact hLoS
  rw [utf16StrictStep_ready_high acc hHiS',
    utf16StrictStep_needLow_low _ acc hLoS', hHiTo, hLoTo, hPair]

private theorem utf16StrictStep_encodeUtf16Scalar {u : Nat}
    (hScalar : isUnicodeScalarNat u = true) (acc : List Nat) :
    (encodeUtf16Scalar u).foldl utf16StrictStep (.ready, acc) =
      (.ready, u :: acc) := by
  cases hBmp : Nat.blt u 0x10000 with
  | true =>
    exact utf16StrictStep_encodeUtf16Scalar_bmp hScalar
      ((nat_blt_iff _ _).mp hBmp) acc
  | false =>
    exact utf16StrictStep_encodeUtf16Scalar_supp
      ((nat_blt_false_iff _ _).mp hBmp)
      (le_maxUnicodeScalar_of_isUnicodeScalarNat hScalar) acc

private theorem foldl_utf16Strict_encodeUtf16 :
    ∀ (us acc : List Nat), AllUnicodeScalar us →
      runUtf16Strict .ready acc (encodeUtf16 us) =
        (.ready, List.reverseAux us acc)
  | [], _, _ => rfl
  | u :: us, acc, hAll => by
    change
      (encodeUtf16Scalar u ++ encodeUtf16 us).foldl utf16StrictStep
        (.ready, acc) = _
    rw [list_foldl_append_local,
      utf16StrictStep_encodeUtf16Scalar (bool_and_left hAll) acc]
    exact foldl_utf16Strict_encodeUtf16 us (u :: acc) (bool_and_right hAll)

/-- Strict UTF-16 decoding round-trips `encodeUtf16` on every scalar list. -/
theorem decodeUtf16Strict_encodeUtf16 {us : List Nat}
    (hAll : AllUnicodeScalar us) :
    decodeUtf16Strict (encodeUtf16 us) = some us := by
  dsimp only [decodeUtf16Strict]
  rw [foldl_utf16Strict_encodeUtf16 us [] hAll]
  exact congrArg some (reverseAux_reverse_local us [])

/-- Every `encodeUtf16 us` of Unicode scalars passes `validUtf16Units`. -/
theorem validUtf16Units_encodeUtf16 {us : List Nat}
    (hAll : AllUnicodeScalar us) :
    validUtf16Units (encodeUtf16 us) = true := by
  rw [validUtf16Units_eq_isSome_decodeUtf16Strict,
      decodeUtf16Strict_encodeUtf16 hAll]
  rfl

private def Utf16StrictInv : Utf16StrictState → List UInt16 → Prop
  | .ready, p => p = []
  | .needLow hi, p =>
    ∃ hiU : UInt16, p = [hiU] ∧ hiU.toNat = hi ∧ isHighSurrogate hi = true
  | .err, _ => True

private def toLossyPending : Utf16StrictState → Option Nat
  | .ready => none
  | .needLow hi => some hi
  | .err => none

private theorem runUtf16Strict_err_local :
    ∀ (u16 : List UInt16) (rev : List Nat),
      runUtf16Strict .err rev u16 = (.err, rev)
  | [], _ => rfl
  | _ :: rest, rev => runUtf16Strict_err_local rest rev

private theorem runUtf16Strict_err_not_ready {u16 : List UInt16}
    {rev out : List Nat}
    (h : runUtf16Strict .err rev u16 = (.ready, out)) : False := by
  rw [runUtf16Strict_err_local u16 rev] at h
  injection h with hSt _
  nomatch hSt

private theorem runUtf16Strict_cons {st st' : Utf16StrictState}
    {rev rev' : List Nat} {cu : UInt16} (rest : List UInt16)
    (h : utf16StrictStep (st, rev) cu = (st', rev')) :
    runUtf16Strict st rev (cu :: rest) = runUtf16Strict st' rev' rest := by
  dsimp only [runUtf16Strict, List.foldl]
  rw [h]

private theorem encodeUtf16_cons (u : Nat) (us : List Nat) :
    encodeUtf16 (u :: us) = encodeUtf16Scalar u ++ encodeUtf16 us := rfl

private theorem foldl_utf16Lossy_cons {st st' : Option Nat × List Nat}
    {cu : UInt16} (rest : List UInt16) (h : utf16LossyStep st cu = st') :
    (cu :: rest).foldl utf16LossyStep st = rest.foldl utf16LossyStep st' := by
  dsimp only [List.foldl]
  rw [h]

private theorem runUtf16Strict_inv :
    ∀ (u16 : List UInt16) (st : Utf16StrictState) (p : List UInt16)
      (rev out : List Nat),
      Utf16StrictInv st p → runUtf16Strict st rev u16 = (.ready, out) →
      ∃ us,
        out = List.reverseAux us rev ∧
        AllUnicodeScalar us ∧
        p ++ u16 = encodeUtf16 us ∧
        u16.foldl utf16LossyStep (toLossyPending st, rev) = (none, out)
  | [], st, p, rev, out, hInv, hRun => by
    change (st, rev) = (.ready, out) at hRun
    injection hRun with hSt hRev
    subst hSt
    subst hRev
    have hp : p = [] := hInv
    subst hp
    exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cu :: rest, st, p, rev, out, hInv, hRun => by
    cases st with
    | err =>
      exact (runUtf16Strict_err_not_ready hRun).elim
    | ready =>
      have hp : p = [] := hInv
      subst hp
      cases hHi : isHighSurrogate cu.toNat with
      | true =>
        rw [runUtf16Strict_cons rest (utf16StrictStep_ready_high rev hHi)]
          at hRun
        rcases runUtf16Strict_inv rest (.needLow cu.toNat) [cu] rev out
          ⟨cu, rfl, rfl, hHi⟩ hRun with ⟨us, hOut, hAll, hEnc, hLossy⟩
        refine ⟨us, hOut, hAll, hEnc, ?_⟩
        dsimp only [toLossyPending]
        rw [foldl_utf16Lossy_cons rest (utf16LossyStep_none_high rev hHi)]
        exact hLossy
      | false =>
        cases hLo : isLowSurrogate cu.toNat with
        | true =>
          have hErr : utf16StrictStep (.ready, rev) cu = (.err, rev) := by
            dsimp only [utf16StrictStep]
            rw [hHi]
            dsimp only
            rw [hLo]
          rw [runUtf16Strict_cons rest hErr] at hRun
          exact (runUtf16Strict_err_not_ready hRun).elim
        | false =>
          rw [runUtf16Strict_cons rest (utf16StrictStep_ready_bmp rev hHi hLo)]
            at hRun
          rcases runUtf16Strict_inv rest .ready [] (cu.toNat :: rev) out rfl
            hRun with ⟨us, hOut, hAll, hEnc, hLossy⟩
          have hCuSc : isUnicodeScalarNat cu.toNat = true :=
            bmp_nonSurrogate_isScalar cu hHi hLo
          refine ⟨cu.toNat :: us, hOut, allScalar_cons hCuSc hAll, ?_, ?_⟩
          · rw [encodeUtf16_cons, encodeUtf16Scalar_bmp cu, ← hEnc]
            rfl
          · dsimp only [toLossyPending]
            rw [foldl_utf16Lossy_cons rest
              (utf16LossyStep_none_bmp rev hHi hLo)]
            exact hLossy
    | needLow hi =>
      rcases hInv with ⟨hiU, hp, hHiTo, hHiS⟩
      subst hp
      subst hHiTo
      cases hLo : isLowSurrogate cu.toNat with
      | false =>
        have hErr :
            utf16StrictStep (.needLow hiU.toNat, rev) cu = (.err, rev) := by
          dsimp only [utf16StrictStep]
          rw [hLo]
        rw [runUtf16Strict_cons rest hErr] at hRun
        exact (runUtf16Strict_err_not_ready hRun).elim
      | true =>
        rw [runUtf16Strict_cons rest
          (utf16StrictStep_needLow_low hiU.toNat rev hLo)] at hRun
        rcases runUtf16Strict_inv rest .ready []
          (surrogatePairScalar hiU.toNat cu.toNat :: rev) out rfl hRun with
          ⟨us, hOut, hAll, hEnc, hLossy⟩
        have hPairSc :
            isUnicodeScalarNat (surrogatePairScalar hiU.toNat cu.toNat) =
              true :=
          surrogatePairScalar_isUnicodeScalarNat hHiS hLo
        refine ⟨surrogatePairScalar hiU.toNat cu.toNat :: us, hOut,
          allScalar_cons hPairSc hAll, ?_, ?_⟩
        · rw [encodeUtf16_cons,
            encodeUtf16Scalar_surrogatePair hiU cu hHiS hLo, ← hEnc]
          rfl
        · dsimp only [toLossyPending]
          rw [foldl_utf16Lossy_cons rest
            (utf16LossyStep_some_low hiU.toNat rev hLo)]
          exact hLossy

private theorem decodeUtf16Strict_inv {u16 : List UInt16} {us : List Nat}
    (hDec : decodeUtf16Strict u16 = some us) :
    AllUnicodeScalar us ∧
    encodeUtf16 us = u16 ∧
    decodeUtf16Lossy u16 = us := by
  dsimp only [decodeUtf16Strict] at hDec
  cases hRun : runUtf16Strict .ready [] u16 with
  | mk st out =>
    rw [hRun] at hDec
    cases st with
    | needLow _ => nomatch hDec
    | err => nomatch hDec
    | ready =>
      injection hDec with hUs
      rcases runUtf16Strict_inv u16 .ready [] [] out rfl hRun with
        ⟨us', hOut, hAll, hEnc, hLossy⟩
      have hUsEq : us' = us := by
        rw [← hUs, hOut]
        exact (reverseAux_reverse_local us' []).symm
      subst hUsEq
      refine ⟨hAll, hEnc.symm, ?_⟩
      dsimp only [decodeUtf16Lossy]
      dsimp only [toLossyPending] at hLossy
      rw [hLossy]
      exact hUs

/-- Every scalar list decoded by `decodeUtf16Strict` satisfies
`AllUnicodeScalar`. -/
theorem decodeUtf16Strict_allUnicodeScalar {u16 : List UInt16} {us : List Nat}
    (hDec : decodeUtf16Strict u16 = some us) : AllUnicodeScalar us :=
  (decodeUtf16Strict_inv hDec).1

/-- `encodeUtf16` is a left inverse of `decodeUtf16Strict` (converse of the
UTF-16 bijection). -/
theorem encodeUtf16_of_decodeUtf16Strict {u16 : List UInt16} {us : List Nat}
    (hDec : decodeUtf16Strict u16 = some us) : encodeUtf16 us = u16 :=
  (decodeUtf16Strict_inv hDec).2.1

/-- Lossy and strict UTF-16 decoding agree identically on every well-formed
UTF-16 unit sequence (`String::from_utf16_lossy` matches `String::from_utf16`
whenever `from_utf16` succeeds). -/
theorem decodeUtf16Lossy_of_decodeUtf16Strict {u16 : List UInt16}
    {us : List Nat} (hDec : decodeUtf16Strict u16 = some us) :
    decodeUtf16Lossy u16 = us :=
  (decodeUtf16Strict_inv hDec).2.2

/-- `decodeUtf16Strict` is injective on well-formed UTF-16 sequences. -/
theorem decodeUtf16Strict_injective {u1 u2 : List UInt16} {us : List Nat}
    (h1 : decodeUtf16Strict u1 = some us)
    (h2 : decodeUtf16Strict u2 = some us) : u1 = u2 := by
  rw [← encodeUtf16_of_decodeUtf16Strict h1,
      encodeUtf16_of_decodeUtf16Strict h2]

/-- Exact RFC 2781 UTF-16 bijection: `decodeUtf16Strict u16 = some us` iff
`AllUnicodeScalar us ∧ u16 = encodeUtf16 us`. -/
theorem decodeUtf16Strict_eq_some_iff (u16 : List UInt16) (us : List Nat) :
    decodeUtf16Strict u16 = some us ↔
      AllUnicodeScalar us ∧ u16 = encodeUtf16 us := by
  constructor
  · intro h
    exact ⟨decodeUtf16Strict_allUnicodeScalar h,
      (encodeUtf16_of_decodeUtf16Strict h).symm⟩
  · intro h
    rcases h with ⟨hAll, hU16⟩
    rw [hU16]
    exact decodeUtf16Strict_encodeUtf16 hAll

/-- `validUtf16Units u16 = true` iff `u16` is the UTF-16 encoding of some
Unicode scalar sequence. -/
theorem validUtf16Units_iff_eq_encodeUtf16 (u16 : List UInt16) :
    validUtf16Units u16 = true ↔
      ∃ us, AllUnicodeScalar us ∧ u16 = encodeUtf16 us := by
  rw [validUtf16Units_eq_isSome_decodeUtf16Strict]
  constructor
  · intro h
    cases hDec : decodeUtf16Strict u16 with
    | none =>
      rw [hDec] at h
      nomatch h
    | some us => exact ⟨us, (decodeUtf16Strict_eq_some_iff u16 us).mp hDec⟩
  · intro h
    rcases h with ⟨us, hAll, hU16⟩
    rw [(decodeUtf16Strict_eq_some_iff u16 us).mpr ⟨hAll, hU16⟩]
    rfl

/-- `encodeUtf16` is a list-append homomorphism. -/
theorem encodeUtf16_append :
    ∀ (us vs : List Nat),
      encodeUtf16 (us ++ vs) = encodeUtf16 us ++ encodeUtf16 vs
  | [], _ => rfl
  | u :: us, vs => by
    change
      encodeUtf16Scalar u ++ encodeUtf16 (us ++ vs) =
        (encodeUtf16Scalar u ++ encodeUtf16 us) ++ encodeUtf16 vs
    rw [encodeUtf16_append us vs, List.append_assoc]

/-- `decodeUtf16Strict` is a list-append homomorphism on well-formed UTF-16. -/
theorem decodeUtf16Strict_append {u1 u2 : List UInt16} {us vs : List Nat}
    (h1 : decodeUtf16Strict u1 = some us)
    (h2 : decodeUtf16Strict u2 = some vs) :
    decodeUtf16Strict (u1 ++ u2) = some (us ++ vs) := by
  have hAll :=
    allUnicodeScalar_append (decodeUtf16Strict_allUnicodeScalar h1)
      (decodeUtf16Strict_allUnicodeScalar h2)
  rw [← encodeUtf16_of_decodeUtf16Strict h1,
      ← encodeUtf16_of_decodeUtf16Strict h2,
      ← encodeUtf16_append us vs]
  exact decodeUtf16Strict_encodeUtf16 hAll

/-- Full strict UTF-16 -> UTF-8 -> UTF-16 round-trip and `CharScalarOk`
bridge. -/
theorem utf16Strict_to_utf8_roundtrip {u16 : List UInt16} {us : List Nat}
    (hDec : decodeUtf16Strict u16 = some us) (layouts : LayoutTable)
    (idx : LayoutIdx) :
    encodeUtf8LossyFromUtf16 u16 = encodeUtf8 us ∧
    decodeUtf8 (encodeUtf8LossyFromUtf16 u16) = some us ∧
    encodeUtf16 (decodeUtf16Lossy u16) = u16 ∧
    strTryFromBytesCheck (liftRawBytes (encodeUtf8LossyFromUtf16 u16)) = true ∧
    ∀ u, u ∈ us → CharScalarOk layouts idx u := by
  have hLossy := decodeUtf16Lossy_of_decodeUtf16Strict hDec
  have hAll := decodeUtf16Strict_allUnicodeScalar hDec
  have hUtf8 : encodeUtf8LossyFromUtf16 u16 = encodeUtf8 us := by
    unfold encodeUtf8LossyFromUtf16
    rw [hLossy]
  refine ⟨hUtf8, ?_, ?_, ?_, ?_⟩
  · rw [hUtf8]
    exact decodeUtf8_encodeUtf8 hAll
  · rw [hLossy]
    exact encodeUtf16_of_decodeUtf16Strict hDec
  · rw [hUtf8]
    exact strTryFromBytesCheck_encodeUtf8 hAll
  · exact decodeUtf8_charScalarOk (decodeUtf8_encodeUtf8 hAll) layouts idx

/-! ## 3h. `char` <-> `u32` Transmutation & Complete `ValidForTrait` Matrix -/

/-- Safe `zerocopy::transmute::<char, u32>` soundness directly via
`Anneal.BitValidity.transmute_sound_of_into_from_bytes`, `char_isIntoBytes`,
and `u32_isFromBytes`, plus exact 32-bit scalar value preservation. -/
theorem char_to_u32_transmute_sound (layouts : LayoutTable)
    (idxSrc idxDst : LayoutIdx) {v : Value} {bs : List AbstractByte}
    (hEnc :
      encodeValueToBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idxSrc } v = some bs) :
    (∃ v',
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .uint .u32, layoutIdx := idxDst } bs = some v') ∧
    ∃ u,
      isUnicodeScalarNat u = true ∧
      v = .scalar ⟨u, 4⟩ ∧
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .uint .u32, layoutIdx := idxDst } bs =
        some (.scalar ⟨u, 4⟩) := by
  have hTrans :=
    transmute_sound_of_into_from_bytes layouts
      { kind := .char, layoutIdx := idxSrc }
      { kind := .uint .u32, layoutIdx := idxDst }
      (char_isIntoBytes layouts idxSrc) (u32_isFromBytes layouts idxDst)
      rfl v bs hEnc
  rcases (encodeValueToBytes_char_eq_some_iff layouts idxSrc v bs).mp hEnc with
    ⟨u, hScalar, hV, hBs⟩
  have hDecU32 :
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .uint .u32, layoutIdx := idxDst } bs =
        some (.scalar ⟨u, 4⟩) := by
    rw [hBs]
    dsimp only [defaultCodecFuel, decodeValueFromBytes, intCastTargetBytes]
    rw [length_encodeLittleEndianBytes none 4 u,
        decodeScalarBytes_encode4_of_lt u none false
          (lt_u32_of_isUnicodeScalarNat hScalar)]
  exact ⟨hTrans, u, hScalar, hV, hDecU32⟩

/-- `zerocopy::try_transmute::<u32, char>` exact characterization: encoding any
32-bit `u` as `u32` and decoding as `char` succeeds iff `isUnicodeScalarNat u`,
preserving `.scalar ⟨u, 4⟩` when valid and returning `none` on surrogates and
values above `0x10FFFF`. -/
theorem u32_to_char_try_transmute_iff (layouts : LayoutTable)
    (idxSrc idxDst : LayoutIdx) {u : Nat} (hLt : u < 0x100000000) :
    encodeValueToBytes defaultCodecFuel layouts
      { kind := .uint .u32, layoutIdx := idxSrc } (.scalar ⟨u, 4⟩) =
      some (encodeLittleEndianBytes u 4 none) ∧
    (decodeValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idxDst }
      (encodeLittleEndianBytes u 4 none)).isSome = isUnicodeScalarNat u :=
  ⟨rfl, decodeValueFromBytes_char_encode4_isSome hLt layouts idxDst none⟩

/-- Under default architectural alignment (when `LayoutTable.lookup` returns
`none`), `char` has 4-byte alignment and does not satisfy `IsUnaligned`. -/
theorem char_not_isUnaligned_of_no_layout (layouts : LayoutTable)
    (idx : LayoutIdx) (hNone : LayoutTable.lookup layouts idx = none) :
    ¬ IsUnaligned layouts { kind := .char, layoutIdx := idx } := by
  intro hUn
  dsimp only [IsUnaligned, tyAlignmentBytes] at hUn
  rw [hNone] at hUn
  nomatch hUn

/-- Unified 5-trait `Anneal.BitValidity.ValidForTrait` matrix for `char`:
`TryFromBytes`, `FromZeros`, `¬ FromBytes`, `IntoBytes`, and (under default
architectural alignment) `¬ Unaligned`. -/
theorem char_validForTrait_matrix (layouts : LayoutTable) (idx : LayoutIdx) :
    let charTy : Ty := { kind := .char, layoutIdx := idx }
    ValidForTrait .tryFromBytes layouts charTy ∧
    ValidForTrait .fromZeros layouts charTy ∧
    ¬ ValidForTrait .fromBytes layouts charTy ∧
    ValidForTrait .intoBytes layouts charTy ∧
    (LayoutTable.lookup layouts idx = none →
      ¬ ValidForTrait .unaligned layouts charTy) := by
  refine ⟨?_, char_isFromZeros layouts idx, char_not_isFromBytes layouts idx,
    char_isIntoBytes layouts idx,
    char_not_isUnaligned_of_no_layout layouts idx⟩
  rcases char_isTryFromBytes layouts idx with ⟨sz, hSz, _⟩
  exact ⟨sz, hSz, fun _ _ _ => trivial⟩

/-! ## 3i. Stage-1 Typed & Layout-Level (`NoForge`) `char` Bridges -/

/-- `V2026_06_01` Stage-1 `decodeTypedValueFromBytes` at `char` rejects any
byte image carrying pointer provenance and otherwise defers to
`decodeValueFromBytes`. -/
theorem decodeTypedValueFromBytes_char_eq (fuel : Nat) (layouts : LayoutTable)
    (idx : LayoutIdx) (bs : List AbstractByte) :
    decodeTypedValueFromBytes (fuel + 1) layouts
        { kind := .char, layoutIdx := idx } bs =
      match abstractBytesHaveProv bs with
      | true => none
      | false =>
        decodeValueFromBytes (fuel + 1) layouts
          { kind := .char, layoutIdx := idx } bs := rfl

/-- Provenance-free 4-byte little-endian images carry no provenance. -/
theorem abstractBytesHaveProv_encode4_none (u : Nat) :
    abstractBytesHaveProv (encodeLittleEndianBytes u 4 none) = false := rfl

/-- Exact arbitrary-byte characterization of the Stage-1 typed decoder at
`char`: success iff the image is provenance-free, consists of exactly 4
initialized bytes, and its little-endian word is a Unicode scalar value. -/
theorem decodeTypedValueFromBytes_char_eq_some_iff (layouts : LayoutTable)
    (idx : LayoutIdx) (bs : List AbstractByte) (v : Value) :
    decodeTypedValueFromBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } bs = some v ↔
      abstractBytesHaveProv bs = false ∧
      ∃ raw,
        initAbstractBytes? bs = some raw ∧
        raw.length = 4 ∧
        isUnicodeScalarNat (decodeLittleEndianRaw raw) = true ∧
        v = .scalar ⟨decodeLittleEndianRaw raw, 4⟩ := by
  rw [show defaultCodecFuel = 15 + 1 from rfl,
    decodeTypedValueFromBytes_char_eq]
  cases hP : abstractBytesHaveProv bs with
  | true =>
    constructor
    · intro h
      nomatch h
    · intro h
      nomatch h.1
  | false =>
    exact ⟨fun h => ⟨rfl, (decodeValueFromBytes_char_eq_some_iff layouts idx
        bs v).mp h⟩,
      fun h => (decodeValueFromBytes_char_eq_some_iff layouts idx bs v).mpr
        h.2⟩

/-- Stage-1 `TryFromBytes` for `char` with the exact Unicode-scalar validity
predicate. -/
theorem char_isTryFromBytesTyped_isUnicodeScalarNat (layouts : LayoutTable)
    (idx : LayoutIdx) :
    IsTryFromBytesTyped layouts { kind := .char, layoutIdx := idx }
      (fun v => ∃ u, isUnicodeScalarNat u = true ∧ v = .scalar ⟨u, 4⟩) := by
  refine ⟨4, rfl, fun bs v hDec => ?_⟩
  rcases (decodeTypedValueFromBytes_char_eq_some_iff layouts idx bs v).mp
    hDec with ⟨_, raw, _, _, hS, hV⟩
  exact ⟨decodeLittleEndianRaw raw, hS, hV⟩

/-- Stage-1 `FromZeros` for `char`. -/
theorem char_isFromZerosTyped (layouts : LayoutTable) (idx : LayoutIdx) :
    IsFromZerosTyped layouts { kind := .char, layoutIdx := idx } :=
  ⟨4, .scalar ⟨0, 4⟩, rfl, rfl⟩

/-- Stage-1 `¬ FromBytes` for `char`: the provenance-free, fully initialized
surrogate image `0xD800` is rejected by the typed decoder. -/
theorem char_not_isFromBytesTyped (layouts : LayoutTable) (idx : LayoutIdx) :
    ¬ IsFromBytesTyped layouts { kind := .char, layoutIdx := idx } := by
  intro hFrom
  rcases hFrom with ⟨sz, hSz, hAll⟩
  dsimp only [rigidTyByteSize, rigidTyKindByteSize] at hSz
  injection hSz with hSz4
  subst hSz4
  rcases hAll (encodeLittleEndianBytes 0xD800 4 none) rfl rfl rfl with
    ⟨v, hDec⟩
  rcases (decodeTypedValueFromBytes_char_eq_some_iff layouts idx _ v).mp hDec
    with ⟨_, raw, hInit, _, hS, _⟩
  have hRaw : raw = [0x00, 0xD8, 0x00, 0x00] := by
    change some [0x00, 0xD8, 0x00, 0x00] = some raw at hInit
    injection hInit with hR
    exact hR.symm
  subst hRaw
  nomatch hS

/-- Every scalar decoded by `decodeUtf8` is accepted by the Stage-1 typed
decoder at `char` from its provenance-free 4-byte image. -/
theorem decodeUtf8_decodeTypedValueFromBytes_char {bs : List UInt8}
    {us : List Nat} (hDec : decodeUtf8 bs = some us) (layouts : LayoutTable)
    (idx : LayoutIdx) :
    ∀ u, u ∈ us →
      decodeTypedValueFromBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx }
        (encodeLittleEndianBytes u 4 none) = some (.scalar ⟨u, 4⟩) := by
  intro u hu
  have hOk := decodeUtf8_charScalarOk hDec layouts idx u hu
  rw [show defaultCodecFuel = 15 + 1 from rfl,
    decodeTypedValueFromBytes_char_eq, abstractBytesHaveProv_encode4_none]
  exact (hOk.2.2.2 none).2

/-- `rustc`'s `char` scalar layout: an unsigned 32-bit integer with valid range
`0..=0x10FFFF`. -/
def charScalarLayout : ScalarLayout :=
  .initialized (.int 32 false) ⟨0, 0x10FFFF⟩

private theorem wrappingRangeContains_char (u : Nat) :
    wrappingRangeContains ⟨0, 0x10FFFF⟩ u = Nat.ble u 0x10FFFF := by
  unfold wrappingRangeContains
  rw [(nat_ble_iff 0 0x10FFFF).mpr (Nat.zero_le _)]
  dsimp only
  rw [(nat_ble_iff 0 u).mpr (Nat.zero_le u)]
  rfl

/-- Exact layout-level characterization: the provenance-faithful
`decodeScalarLayoutBytesNoForge` at `charScalarLayout` accepts the 4-byte
image of a 32-bit `u` iff `isUnicodeScalarNat u`. -/
theorem decodeScalarLayoutBytesNoForge_char_encode4 {u : Nat}
    (hLt : u < 0x100000000) :
    decodeScalarLayoutBytesNoForge charScalarLayout
        (encodeLittleEndianBytes u 4 none) =
      match isUnicodeScalarNat u with
      | true => some (.scalar ⟨u, 4⟩)
      | false => none := by
  have hSc := decodeScalarBytes_encode4_of_lt u none false hLt
  have hLen : Nat.beq (length (encodeLittleEndianBytes u 4 none)) 4 = true := by
    rw [length_encodeLittleEndianBytes none 4 u]
    rfl
  unfold decodeScalarLayoutBytesNoForge
  dsimp only [charScalarLayout, scalarLayoutByteWidth, primitiveKindByteWidth]
  rw [hLen]
  dsimp only
  rw [hSc]
  dsimp only
  rw [wrappingRangeContains_char u, isUnicodeScalarNat_eq_isValidCharCode u]
  cases hR : Nat.ble u 0x10FFFF with
  | true => cases isValidCharCode u <;> rfl
  | false =>
    have hNot : isValidCharCode u = false := by
      rw [← isUnicodeScalarNat_eq_isValidCharCode u]
      cases hS : isUnicodeScalarNat u with
      | false => rfl
      | true =>
        rw [(nat_ble_iff u 0x10FFFF).mpr
          (le_maxUnicodeScalar_of_isUnicodeScalarNat hS)] at hR
        nomatch hR
    rw [hNot]

/-- Every scalar decoded by `decodeUtf8` is accepted at the layout level by
`decodeScalarLayoutBytesNoForge charScalarLayout`. -/
theorem decodeUtf8_decodeScalarLayoutBytesNoForge_char {bs : List UInt8}
    {us : List Nat} (hDec : decodeUtf8 bs = some us) :
    ∀ u, u ∈ us →
      decodeScalarLayoutBytesNoForge charScalarLayout
        (encodeLittleEndianBytes u 4 none) = some (.scalar ⟨u, 4⟩) := by
  intro u hu
  have hS : isUnicodeScalarNat u = true :=
    (allUnicodeScalarB_eq_true_iff_forall_mem us).mp
      (decodeUtf8_allUnicodeScalar hDec) u hu
  rw [decodeScalarLayoutBytesNoForge_char_encode4
    (lt_u32_of_isUnicodeScalarNat hS), hS]

private theorem decodeScalarBytes_sizeBytes_eq_length
    {bs : List AbstractByte} {signed : Bool} {sv : ScalarVal}
    {prov : Option (Nat × Nat)}
    (h : decodeScalarBytes bs signed = some (sv, prov)) :
    sv.sizeBytes = length bs := by
  unfold decodeScalarBytes at h
  dsimp only at h
  cases hZ : Nat.beq (length bs) 0 with
  | true =>
    rw [hZ] at h
    nomatch h
  | false =>
    rw [hZ] at h
    cases hLE : decodeLittleEndianBytes bs with
    | none =>
      rw [hLE] at h
      nomatch h
    | some bp =>
      rcases bp with ⟨bits, p⟩
      rw [hLE] at h
      injection h with hPair
      injection hPair with hSv _
      rw [← hSv]

/-- Pointwise equivalence across all `bs : List AbstractByte`: Stage-1
`decodeTypedValueFromBytes` at `char` and layout-level
`decodeScalarLayoutBytesNoForge charScalarLayout` return identical results
(covering arbitrary lengths, `.uninit`, provenance, surrogates, out-of-range
words, and valid Unicode scalars). -/
theorem decodeTypedValueFromBytes_char_eq_decodeScalarLayoutBytesNoForge
    (layouts : LayoutTable) (idx : LayoutIdx) (bs : List AbstractByte) :
    decodeTypedValueFromBytes defaultCodecFuel layouts
        { kind := .char, layoutIdx := idx } bs =
      decodeScalarLayoutBytesNoForge charScalarLayout bs := by
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeTypedValueFromBytes_char_eq]
  unfold decodeScalarLayoutBytesNoForge
  dsimp only [charScalarLayout, scalarLayoutByteWidth, primitiveKindByteWidth]
  cases hLen : Nat.beq (length bs) 4 with
  | false =>
    cases hP : abstractBytesHaveProv bs with
    | true => rfl
    | false =>
      dsimp only [decodeValueFromBytes]
      rw [hLen]
  | true =>
    cases hP : abstractBytesHaveProv bs with
    | true => rfl
    | false =>
      dsimp only [decodeValueFromBytes]
      rw [hLen]
      dsimp only
      cases hSc : decodeScalarBytes bs false with
      | none => rfl
      | some sp =>
        rcases sp with ⟨sv, prov⟩
        dsimp only
        have hSz4 : sv.sizeBytes = 4 := by
          rw [decodeScalarBytes_sizeBytes_eq_length hSc]
          exact nat_eq_of_beq hLen
        have hBeqSz : Nat.beq sv.sizeBytes 4 = true := by
          rw [hSz4]
          rfl
        rw [wrappingRangeContains_char sv.bits, hBeqSz]
        cases hR : Nat.ble sv.bits 0x10FFFF with
        | true => rfl
        | false =>
          have hNot : isValidCharCode sv.bits = false := by
            rw [← isUnicodeScalarNat_eq_isValidCharCode sv.bits]
            cases hS : isUnicodeScalarNat sv.bits with
            | false => rfl
            | true =>
              rw [(nat_ble_iff sv.bits 0x10FFFF).mpr
                (le_maxUnicodeScalar_of_isUnicodeScalarNat hS)] at hR
              nomatch hR
          rw [hNot]

/-- Exact arbitrary-byte characterization of `decodeScalarLayoutBytesNoForge`
at `charScalarLayout`. -/
theorem decodeScalarLayoutBytesNoForge_char_eq_some_iff
    (bs : List AbstractByte) (v : Value) :
    decodeScalarLayoutBytesNoForge charScalarLayout bs = some v ↔
      abstractBytesHaveProv bs = false ∧
      ∃ raw,
        initAbstractBytes? bs = some raw ∧
        raw.length = 4 ∧
        isUnicodeScalarNat (decodeLittleEndianRaw raw) = true ∧
        v = .scalar ⟨decodeLittleEndianRaw raw, 4⟩ := by
  let emptyL : LayoutTable :=
    { pointerBits := 64, isLittleEndian := true, entries := [] }
  rw [← decodeTypedValueFromBytes_char_eq_decodeScalarLayoutBytesNoForge
    emptyL 0 bs]
  exact decodeTypedValueFromBytes_char_eq_some_iff emptyL 0 bs v

/-- `decodeScalarLayoutBytesNoForge charScalarLayout` rejects every byte
slice carrying pointer provenance. -/
theorem decodeScalarLayoutBytesNoForge_char_none_of_prov
    {bs : List AbstractByte} (hProv : abstractBytesHaveProv bs = true) :
    decodeScalarLayoutBytesNoForge charScalarLayout bs = none := by
  let emptyL : LayoutTable :=
    { pointerBits := 64, isLittleEndian := true, entries := [] }
  rw [← decodeTypedValueFromBytes_char_eq_decodeScalarLayoutBytesNoForge
    emptyL 0 bs, show defaultCodecFuel = 15 + 1 from rfl,
    decodeTypedValueFromBytes_char_eq, hProv]

/-- `str` -> Stage-1 `char` bridge: every byte slice accepted by
`strTryFromBytesCheck` decodes to scalars accepted by BOTH Stage-1
`decodeTypedValueFromBytes` and layout-level
`decodeScalarLayoutBytesNoForge charScalarLayout`. -/
theorem strTryFromBytesCheck_stage1_char_sound {bs : List AbstractByte}
    (hValid : strTryFromBytesCheck bs = true) (layouts : LayoutTable)
    (idx : LayoutIdx) :
    ∃ raw us,
      initAbstractBytes? bs = some raw ∧
      decodeUtf8 raw = some us ∧
      ∀ u, u ∈ us →
        decodeTypedValueFromBytes defaultCodecFuel layouts
          { kind := .char, layoutIdx := idx }
          (encodeLittleEndianBytes u 4 none) = some (.scalar ⟨u, 4⟩) ∧
        decodeScalarLayoutBytesNoForge charScalarLayout
          (encodeLittleEndianBytes u 4 none) = some (.scalar ⟨u, 4⟩) := by
  rcases (strTryFromBytesCheck_eq_true_iff_decodeUtf8 bs).mp hValid with
    ⟨raw, us, hInit, hDec⟩
  refine ⟨raw, us, hInit, hDec, fun u hu => ?_⟩
  exact ⟨decodeUtf8_decodeTypedValueFromBytes_char hDec layouts idx u hu,
    decodeUtf8_decodeScalarLayoutBytesNoForge_char hDec u hu⟩

/-- Combined legacy and Stage-1 `zerocopy` trait matrix for `char`, carrying
the non-trivial Unicode-scalar `TryFromBytes` predicates alongside `FromZeros`,
`¬ FromBytes`, `IntoBytes`, and default-layout `¬ Unaligned`. -/
theorem char_stage1_and_legacy_trait_matrix (layouts : LayoutTable)
    (idx : LayoutIdx) :
    let charTy : Ty := { kind := .char, layoutIdx := idx }
    IsTryFromBytes layouts charTy
      (fun v =>
        ∃ u, isUnicodeScalarNat u = true ∧ v = .scalar ⟨u, 4⟩) ∧
    IsTryFromBytesTyped layouts charTy
      (fun v =>
        ∃ u, isUnicodeScalarNat u = true ∧ v = .scalar ⟨u, 4⟩) ∧
    IsFromZeros layouts charTy ∧
    IsFromZerosTyped layouts charTy ∧
    ¬ IsFromBytes layouts charTy ∧
    ¬ IsFromBytesTyped layouts charTy ∧
    IsIntoBytes layouts charTy ∧
    (LayoutTable.lookup layouts idx = none →
      ¬ IsUnaligned layouts charTy) :=
  ⟨char_isTryFromBytes_isUnicodeScalarNat layouts idx,
   char_isTryFromBytesTyped_isUnicodeScalarNat layouts idx,
   char_isFromZeros layouts idx,
   char_isFromZerosTyped layouts idx,
   char_not_isFromBytes layouts idx,
   char_not_isFromBytesTyped layouts idx,
   char_isIntoBytes layouts idx,
   char_not_isUnaligned_of_no_layout layouts idx⟩

/-! ## 4. Kernel-Checked Positive & Negative Canaries -/

/-- Positive 1/2/3/4-byte scalar round-trip, `core::str::is_char_boundary`
checks on `U+20AC` (`[0xE2, 0x82, 0xAC]`: `0, 3` pass; `1, 2` fail), and
`AbstractByte` `strTryFromBytesCheck` splitting and zero-init checks. -/
theorem canary_utf8_roundtrip_and_split_at :
    let scalars := [0x41, 0x00A2, 0x20AC, 0x10348]
    let euro := encodeUtf8Scalar 0x20AC
    let euroAbs : List AbstractByte :=
      [.init 0xE2 none, .init 0x82 none, .init 0xAC none]
    decodeUtf8 (encodeUtf8 scalars) = some scalars ∧
    euro = [0xE2, 0x82, 0xAC] ∧
    isUtf8CharBoundary euro 0 = true ∧
    isUtf8CharBoundary euro 1 = false ∧
    isUtf8CharBoundary euro 2 = false ∧
    isUtf8CharBoundary euro 3 = true ∧
    (validUtf8Bytes (euro.take 1) && validUtf8Bytes (euro.drop 1)) = false ∧
    strTryFromBytesCheck euroAbs = true ∧
    (strTryFromBytesCheck (takeAbstractBytes 1 euroAbs) &&
      strTryFromBytesCheck (dropAbstractBytes 1 euroAbs)) = false ∧
    (strTryFromBytesCheck (takeAbstractBytes 3 euroAbs) &&
      strTryFromBytesCheck (dropAbstractBytes 3 euroAbs)) = true ∧
    strTryFromBytesCheck (zeroInitBytes 4) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative RFC 3629 canaries: rejects 2/3/4-byte overlongs, high/low UTF-16
surrogates (`U+D800`, `U+DFFF`), above-max `U+110000` (`0xF4 0x90 0x80 0x80`)
and `0xF5`, bare continuation `0x80`, truncated multi-byte sequences, and
uninitialized `AbstractByte.uninit` in `strTryFromBytesCheck`. -/
theorem canary_utf8_rejects_ill_formed_and_uninit :
    validUtf8Bytes [0xC0, 0xAF] = false ∧
    validUtf8Bytes [0xC1, 0xBF] = false ∧
    validUtf8Bytes [0xE0, 0x80, 0x80] = false ∧
    validUtf8Bytes [0xE0, 0x9F, 0xBF] = false ∧
    validUtf8Bytes [0xF0, 0x80, 0x80, 0x80] = false ∧
    validUtf8Bytes [0xF0, 0x8F, 0xBF, 0xBF] = false ∧
    validUtf8Bytes [0xED, 0xA0, 0x80] = false ∧
    validUtf8Bytes [0xED, 0xBF, 0xBF] = false ∧
    validUtf8Bytes [0xF4, 0x90, 0x80, 0x80] = false ∧
    validUtf8Bytes [0xF5, 0x80, 0x80, 0x80] = false ∧
    validUtf8Bytes [0x80] = false ∧
    validUtf8Bytes [0xE2, 0x82] = false ∧
    initAbstractBytes? [.init 0x41 none, .uninit] = none ∧
    strTryFromBytesCheck [.init 0x41 none, .uninit] = false ∧
    strTryFromBytesCheck
      [.init 0xED none, .init 0xA0 none, .init 0x80 none] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- UTF-16 transcoding canaries: surrogate pair `[0xD83D, 0xDE00]` (`U+1F600`)
emits `4` bytes (`4 ≤ 3 * 2 = 6`), BMP `[0xFFFF]` emits `3` bytes (witnessing
exact `3 * 1 = 3` bound tightness), and lone surrogates `[0xD800]` and
`[0xDC00]` each emit `U+FFFD` (`[0xEF, 0xBF, 0xBD]`, `3` bytes). -/
theorem canary_utf16_surrogate_pair_lone_and_3x_tightness :
    encodeUtf8LossyFromUtf16 [0xD83D, 0xDE00] = [0xF0, 0x9F, 0x98, 0x80] ∧
    decodeUtf8 (encodeUtf8LossyFromUtf16 [0xD83D, 0xDE00]) = some [0x1F600] ∧
    (encodeUtf8LossyFromUtf16 [0xFFFF]).length =
      3 * ([0xFFFF] : List UInt16).length ∧
    encodeUtf8LossyFromUtf16 [0xD800] = [0xEF, 0xBF, 0xBD] ∧
    encodeUtf8LossyFromUtf16 [0xDC00] = [0xEF, 0xBF, 0xBD] ∧
    encodeUtf8LossyFromUtf16 [0xD800, 0xD83D, 0xDE00] =
      [0xEF, 0xBF, 0xBD, 0xF0, 0x9F, 0x98, 0x80] ∧
    decodeUtf8 (encodeUtf8LossyFromUtf16 [0xD800, 0xD83D, 0xDE00]) =
      some [0xFFFD, 0x1F600] ∧
    isValidCharCode 0x1F600 = true ∧
    isValidCharCode 0xFFFD = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Direct `Anneal.BitValidity` `char` and `V2026_06_01` `decodeValueFromBytes`
canary exercising all four `char` trait theorems alongside the universal
`isUnicodeScalarNat_eq_isValidCharCode` and
`validateValueForTy?_char_eq_isUnicodeScalarNat` laws, boundary
positive/negative `decodeValueFromBytes` / `encodeValueToBytes` checks, and
width-mismatch rejection by `validateValueForTy?`. -/
theorem canary_char_bitvalidity_v2026_bridge (layouts : LayoutTable)
    (idx : LayoutIdx) :
    let charTy : Ty := { kind := .char, layoutIdx := idx }
    IsIntoBytes layouts charTy ∧
    IsFromZeros layouts charTy ∧
    ¬ IsFromBytes layouts charTy ∧
    IsTryFromBytes layouts charTy
      (fun v => ∃ bits, isValidCharCode bits = true ∧ v = .scalar ⟨bits, 4⟩) ∧
    IsTryFromBytes layouts charTy
      (fun v =>
        ∃ bits, isUnicodeScalarNat bits = true ∧ v = .scalar ⟨bits, 4⟩) ∧
    (∀ u, isUnicodeScalarNat u = isValidCharCode u) ∧
    (∀ u, validateValueForTy? layouts (some charTy) (.scalar ⟨u, 4⟩) =
      isUnicodeScalarNat u) ∧
    validateValueForTy? layouts (some charTy) (.scalar ⟨0x1F600, 4⟩) = true ∧
    validateValueForTy? layouts (some charTy) (.scalar ⟨0xD800, 4⟩) = false ∧
    validateValueForTy? layouts (some charTy) (.scalar ⟨0x110000, 4⟩) = false ∧
    validateValueForTy? layouts (some charTy) (.scalar ⟨0x41, 1⟩) = false ∧
    encodeValueToBytes defaultCodecFuel layouts charTy
      (.scalar ⟨0xDFFF, 4⟩) = none ∧
    encodeValueToBytes defaultCodecFuel layouts charTy
      (.scalar ⟨0x10FFFF, 4⟩) = some (encodeLittleEndianBytes 0x10FFFF 4 none) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy (zeroInitBytes 4) =
      some (.scalar ⟨0, 4⟩) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0x41 4 none) = some (.scalar ⟨0x41, 4⟩) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0x20AC 4 none) = some (.scalar ⟨0x20AC, 4⟩) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0xD7FF 4 none) = some (.scalar ⟨0xD7FF, 4⟩) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0xE000 4 none) = some (.scalar ⟨0xE000, 4⟩) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0x10FFFF 4 none) = some (.scalar ⟨0x10FFFF, 4⟩) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0xD800 4 none) = none ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0xDFFF 4 none) = none ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0x110000 4 none) = none ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      [.init 0x41 none, .uninit, .init 0 none, .init 0 none] = none ∧
    validateValueForTy? layouts (some charTy) .unit = false ∧
    validateValueForTy? layouts (some charTy) .uninit = false ∧
    encodeValueToBytes defaultCodecFuel layouts charTy .unit = none ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      [.init 0x41 none, .init 0 none, .init 0 none] = none ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (zeroInitBytes 5) = none ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0x20AC 4 (some (7, 1))) =
      some (.scalar ⟨0x20AC, 4⟩) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0xD800 4 (some (7, 1))) = none ∧
    ByteSeqValid layouts charTy .BitValid
      (encodeLittleEndianBytes 0x20AC 4 (some (7, 1))) ∧
    ¬ ByteSeqValid layouts charTy .BitValid
      (encodeLittleEndianBytes 0xD800 4 none) := by
  have hBvOk :
      ByteSeqValid layouts { kind := .char, layoutIdx := idx } .BitValid
        (encodeLittleEndianBytes 0x20AC 4 (some (7, 1))) :=
    (byteSeqValid_char_bitValid_iff layouts idx _).mpr
      ⟨[0xAC, 0x20, 0x00, 0x00], rfl, rfl, rfl⟩
  have hBvBad :
      ¬ ByteSeqValid layouts { kind := .char, layoutIdx := idx } .BitValid
        (encodeLittleEndianBytes 0xD800 4 none) := by
    intro hBV
    rcases (byteSeqValid_char_bitValid_iff layouts idx _).mp hBV with
      ⟨raw, hInit, _, hScalar⟩
    have hEq : raw = [0x00, 0xD8, 0x00, 0x00] := by
      change some [0x00, 0xD8, 0x00, 0x00] = some raw at hInit
      injection hInit with hR
      exact hR.symm
    subst hEq
    nomatch hScalar
  exact ⟨char_isIntoBytes layouts idx,
   char_isFromZeros layouts idx,
   char_not_isFromBytes layouts idx,
   char_isTryFromBytes layouts idx,
   char_isTryFromBytes_isUnicodeScalarNat layouts idx,
   isUnicodeScalarNat_eq_isValidCharCode,
   validateValueForTy?_char_eq_isUnicodeScalarNat layouts idx,
   rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, hBvOk, hBvBad⟩

/-- `str` -> `char` canary: exercises `strTryFromBytesCheck_charScalarOk` and
`strTryFromBytesCheck_sliceAbstractBytes` on `"A€😀"`, provenance-carrying
initialized UTF-8 bytes, interior split rejections, negative `¬ CharScalarOk`
at `0xD800`/`0xDFFF`/`0x110000`, ill-formed lifted UTF-8 rejections, and lossy
UTF-16 replacement `U+FFFD`. -/
theorem canary_str_to_char_v2026_bridge (layouts : LayoutTable)
    (idx : LayoutIdx) :
    let raw := encodeUtf8 [0x41, 0x20AC, 0x1F600]
    let bs := liftRawBytes raw
    let provBs : List AbstractByte :=
      [.init 0x41 (some (1, 0)), .init 0xE2 (some (1, 0)),
       .init 0x82 (some (1, 0)), .init 0xAC (some (1, 0))]
    strTryFromBytesCheck bs = true ∧
    decodeUtf8 raw = some [0x41, 0x20AC, 0x1F600] ∧
    (∃ r us, initAbstractBytes? bs = some r ∧ decodeUtf8 r = some us ∧
      ∀ u, u ∈ us → CharScalarOk layouts idx u) ∧
    (∃ sub, sliceAbstractBytes bs 1 3 = some sub ∧
      initAbstractBytes? sub = some [0xE2, 0x82, 0xAC] ∧
      strTryFromBytesCheck sub = true) ∧
    (∃ sub, sliceAbstractBytes bs 4 4 = some sub ∧
      initAbstractBytes? sub = some [0xF0, 0x9F, 0x98, 0x80] ∧
      strTryFromBytesCheck sub = true) ∧
    isUtf8CharBoundary raw 2 = false ∧
    isUtf8CharBoundary raw 5 = false ∧
    strTryFromBytesCheck provBs = true ∧
    ¬ CharScalarOk layouts idx 0xD800 ∧
    ¬ CharScalarOk layouts idx 0xDFFF ∧
    ¬ CharScalarOk layouts idx 0x110000 ∧
    strTryFromBytesCheck (liftRawBytes (encodeUtf8Scalar 0xD800)) = false ∧
    strTryFromBytesCheck (liftRawBytes [0xF0, 0x9F, 0x98]) = false ∧
    strTryFromBytesCheck
      (liftRawBytes (encodeUtf8LossyFromUtf16 [0xDC00])) = true ∧
    decodeUtf8 (encodeUtf8LossyFromUtf16 [0xDC00]) = some [0xFFFD] ∧
    CharScalarOk layouts idx 0xFFFD := by
  intro raw bs provBs
  have hNegLo : ¬ CharScalarOk layouts idx 0xD800 := fun h =>
    nomatch (charScalarOk_iff_isUnicodeScalarNat layouts idx 0xD800).mp h
  have hNegHi : ¬ CharScalarOk layouts idx 0xDFFF := fun h =>
    nomatch (charScalarOk_iff_isUnicodeScalarNat layouts idx 0xDFFF).mp h
  have hNegMax : ¬ CharScalarOk layouts idx 0x110000 := fun h =>
    nomatch (charScalarOk_iff_isUnicodeScalarNat layouts idx 0x110000).mp h
  exact ⟨rfl, rfl,
    strTryFromBytesCheck_charScalarOk (bs := bs) rfl layouts idx,
    strTryFromBytesCheck_sliceAbstractBytes (bs := bs) (raw := raw) 1 3
      (initAbstractBytes?_liftRawBytes raw) rfl leRfl rfl rfl,
    strTryFromBytesCheck_sliceAbstractBytes (bs := bs) (raw := raw) 4 4
      (initAbstractBytes?_liftRawBytes raw) rfl leRfl rfl rfl,
    rfl, rfl, rfl, hNegLo, hNegHi, hNegMax, rfl, rfl, rfl, rfl,
    (charScalarOk_iff_isUnicodeScalarNat layouts idx 0xFFFD).mpr rfl⟩

/-- `str` <-> `[char]` bijection canary: `"A€😀"` has exactly one UTF-8
encoding (every byte slice decoding to `[0x41, 0x20AC, 0x1F600]` is that
encoding), `U+002F` has no overlong alternative (`[0xC0, 0xAF]` is excluded
universally, not just by testing), the empty `str` is unique, each decoded
scalar is a valid `char`, and the `str` check accepts the lifted encoding via
the exact `strTryFromBytesCheck_eq_true_iff_chars` characterization. -/
theorem canary_str_char_bijection (layouts : LayoutTable)
    (idx : LayoutIdx) :
    let euroEmoji : List UInt8 :=
      [0x41, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80]
    encodeUtf8 [0x41, 0x20AC, 0x1F600] = euroEmoji ∧
    (∀ bs, decodeUtf8 bs = some [0x41, 0x20AC, 0x1F600] → bs = euroEmoji) ∧
    (∀ bs, decodeUtf8 bs = some [0x2F] → bs = [0x2F]) ∧
    (∀ bs, decodeUtf8 bs = some [0x2F] → bs ≠ [0xC0, 0xAF]) ∧
    (∀ bs, decodeUtf8 bs = some [] → bs = []) ∧
    CharScalarOk layouts idx 0x41 ∧
    CharScalarOk layouts idx 0x20AC ∧
    CharScalarOk layouts idx 0x1F600 ∧
    strTryFromBytesCheck (liftRawBytes euroEmoji) = true ∧
    ¬ (∃ us, AllUnicodeScalar us ∧
      ([0xED, 0xA0, 0x80] : List UInt8) = encodeUtf8 us) := by
  intro euroEmoji
  have hOk : ∀ u, isUnicodeScalarNat u = true → CharScalarOk layouts idx u :=
    fun u h => (charScalarOk_iff_isUnicodeScalarNat layouts idx u).mpr h
  have hChars : ∀ u, u ∈ [0x41, 0x20AC, 0x1F600] → CharScalarOk layouts idx u :=
    fun u hu =>
      hOk u ((allUnicodeScalarB_eq_true_iff_forall_mem _).mp rfl u hu)
  have hSlash : ∀ bs, decodeUtf8 bs = some [0x2F] → bs = [0x2F] :=
    fun bs h => (encodeUtf8_of_decodeUtf8 h).symm
  refine ⟨rfl, fun bs h => (encodeUtf8_of_decodeUtf8 h).symm, hSlash,
    fun bs h hBad => ?_, fun bs h => (encodeUtf8_of_decodeUtf8 h).symm,
    hOk 0x41 rfl, hOk 0x20AC rfl, hOk 0x1F600 rfl,
    (strTryFromBytesCheck_eq_true_iff_chars layouts idx _).mpr
      ⟨euroEmoji, [0x41, 0x20AC, 0x1F600], initAbstractBytes?_liftRawBytes _,
        hChars, rfl⟩,
    fun hEx => ?_⟩
  · rw [hSlash bs h] at hBad
    nomatch hBad
  · have hValid : validUtf8Bytes [0xED, 0xA0, 0x80] = true :=
      (validUtf8Bytes_iff_eq_encodeUtf8 _).mpr hEx
    nomatch hValid

/-- Checked `strSplitAtChecked` / `strGetChecked` (including interior
empty-span `&"€"[1..1]` rejection, non-empty subslice completeness, and
scalar-concatenation homomorphism), universal UTF-16 `3×` `AbstractByte`
bridge, and `ByteSeqValid` `.Initialized` vs. `.BitValid` separation canary. -/
theorem canary_str_get_and_utf16_universal (layouts : LayoutTable)
    (idx : LayoutIdx) :
    let raw := encodeUtf8 [0x41, 0x20AC, 0x1F600]
    let bs := liftRawBytes raw
    let euroBs := liftRawBytes [0xE2, 0x82, 0xAC]
    let d800Bs := encodeLittleEndianBytes 0xD800 4 none
    (strSplitAtChecked bs 4 =
      some (takeAbstractBytes 4 bs, dropAbstractBytes 4 bs)) ∧
    strSplitAtChecked bs 2 = none ∧
    strSplitAtChecked bs 9 = none ∧
    strSplitAtChecked [.init 0x41 none, .uninit] 1 = none ∧
    strGetChecked bs 1 3 = some euroBs ∧
    strGetChecked euroBs 0 0 = some [] ∧
    strGetChecked euroBs 3 0 = some [] ∧
    strGetChecked euroBs 1 0 = none ∧
    strGetChecked euroBs 1 2 = none ∧
    strGetChecked bs 5 4 = none ∧
    decodeUtf8 ([0x41, 0xE2, 0x82, 0xAC] ++ [0xF0, 0x9F, 0x98, 0x80]) =
      some ([0x41, 0x20AC] ++ [0x1F600]) ∧
    (∀ us, AllUnicodeScalar us → encodeUtf8 us = raw →
      us = [0x41, 0x20AC, 0x1F600]) ∧
    ByteSeqValid layouts { kind := .char, layoutIdx := idx } .Initialized
      d800Bs ∧
    ¬ ByteSeqValid layouts { kind := .char, layoutIdx := idx } .Valid
      d800Bs ∧
    length (liftRawBytes (encodeUtf8LossyFromUtf16 [0xD83D, 0xDE00])) ≤
      3 * ([0xD83D, 0xDE00] : List UInt16).length := by
  intro raw bs euroBs d800Bs
  have hInitD800 :
      ByteSeqValid layouts { kind := .char, layoutIdx := idx } .Initialized
        d800Bs :=
    (byteSeqValid_char_initialized_iff layouts idx d800Bs).mpr
      ⟨[0x00, 0xD8, 0x00, 0x00], rfl, rfl⟩
  have hNotValidD800 :
      ¬ ByteSeqValid layouts { kind := .char, layoutIdx := idx } .Valid
        d800Bs := by
    intro hV
    rcases (byteSeqValid_char_valid_iff layouts idx d800Bs).mp hV with
      ⟨r, hI, _, hSc⟩
    change some [0x00, 0xD8, 0x00, 0x00] = some r at hI
    injection hI with hEq
    subst hEq
    nomatch hSc
  have hUtf16 :=
    strTryFromBytesCheck_utf16Lossy_len_and_chars [0xD83D, 0xDE00] layouts idx
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    decodeUtf8_append (xs := [0x41, 0xE2, 0x82, 0xAC])
      (ys := [0xF0, 0x9F, 0x98, 0x80]) (us := [0x41, 0x20AC]) (vs := [0x1F600])
      rfl rfl,
    fun us hAll hEq => encodeUtf8_injective hAll rfl hEq,
    hInitD800, hNotValidD800, hUtf16.2.1⟩

/-- UTF-16 encoding canary: `"A€😀"` encodes to
`[0x41, 0x20AC, 0xD83D, 0xDE00]`, boundary scalars `U+FFFF` / `U+10000` /
`U+10FFFF` encode to one unit / the first pair / the last pair, the lossless
round-trip and faithful UTF-16 -> UTF-8 transcoding hold, the UTF-16 encoding
is unique, the `str` -> UTF-16 -> `str` round-trip recovers the exact
`AbstractByte`-level raw bytes with both capacity bounds, and the scalar
hypothesis is necessary (`encodeUtf16 [0xD800]` decodes to `U+FFFD`). -/
theorem canary_utf16_encode_roundtrip :
    let us := [0x41, 0x20AC, 0x1F600]
    let units : List UInt16 := [0x41, 0x20AC, 0xD83D, 0xDE00]
    encodeUtf16 us = units ∧
    encodeUtf16Scalar 0xFFFF = [0xFFFF] ∧
    encodeUtf16Scalar 0x10000 = [0xD800, 0xDC00] ∧
    encodeUtf16Scalar 0x10FFFF = [0xDBFF, 0xDFFF] ∧
    decodeUtf16Lossy (encodeUtf16 us) = us ∧
    encodeUtf8LossyFromUtf16 (encodeUtf16 us) = encodeUtf8 us ∧
    (∀ vs, AllUnicodeScalar vs → encodeUtf16 vs = units → vs = us) ∧
    (∃ raw vs,
      initAbstractBytes? (liftRawBytes (encodeUtf8 us)) = some raw ∧
      decodeUtf8 raw = some vs ∧
      decodeUtf16Lossy (encodeUtf16 vs) = vs ∧
      encodeUtf8LossyFromUtf16 (encodeUtf16 vs) = raw ∧
      (encodeUtf16 vs).length ≤ raw.length ∧
      raw.length ≤ 3 * (encodeUtf16 vs).length) ∧
    (encodeUtf16 us).length = 4 ∧
    (encodeUtf8 us).length = 8 ∧
    decodeUtf16Lossy (encodeUtf16 [0xD800]) = [0xFFFD] := by
  intro us units
  have hAll : AllUnicodeScalar us := rfl
  exact ⟨rfl, rfl, rfl, rfl, decodeUtf16Lossy_encodeUtf16 hAll,
    encodeUtf8LossyFromUtf16_encodeUtf16 hAll,
    fun vs hv hEq => encodeUtf16_injective hv hAll hEq,
    strTryFromBytesCheck_utf16_roundtrip
      (strTryFromBytesCheck_encodeUtf8 hAll),
    rfl, rfl, rfl⟩

/-- Strict RFC 2781 UTF-16 bijection, `char` <-> `u32` transmutation soundness,
and unified 5-trait `ValidForTrait` matrix canary. -/
theorem canary_utf16_strict_and_char_u32_transmute (layouts : LayoutTable)
    (idx : LayoutIdx) :
    let units : List UInt16 := [0x41, 0x20AC, 0xD83D, 0xDE00]
    let us := [0x41, 0x20AC, 0x1F600]
    let charTy : Ty := { kind := .char, layoutIdx := idx }
    validUtf16Units units = true ∧
    decodeUtf16Strict units = some us ∧
    validUtf16Units [0xD800, 0xDC00] = true ∧
    validUtf16Units [0xDBFF, 0xDFFF] = true ∧
    validUtf16Units [0xD800] = false ∧
    validUtf16Units [0xDC00] = false ∧
    validUtf16Units [0xDC00, 0xD800] = false ∧
    validUtf16Units [0xD800, 0xD83D, 0xDE00] = false ∧
    validUtf16Units [0xD800, 0x0041] = false ∧
    decodeUtf16Strict [0xD800] = none ∧
    decodeUtf16Lossy [0xD800] = [0xFFFD] ∧
    (∀ u16, decodeUtf16Strict u16 = some us → u16 = units) ∧
    (decodeValueFromBytes defaultCodecFuel layouts
      { kind := .uint .u32, layoutIdx := idx }
      (encodeLittleEndianBytes 0x1F600 4 none) =
      some (.scalar ⟨0x1F600, 4⟩)) ∧
    ((decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0x1F600 4 none)).isSome = true) ∧
    ((decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0xD800 4 none)).isSome = false) ∧
    ((decodeValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0x110000 4 none)).isSome = false) ∧
    ValidForTrait .tryFromBytes layouts charTy ∧
    ValidForTrait .fromZeros layouts charTy ∧
    ¬ ValidForTrait .fromBytes layouts charTy ∧
    ValidForTrait .intoBytes layouts charTy ∧
    ¬ ValidForTrait .unaligned
      { pointerBits := 64, isLittleEndian := true, entries := [] }
      { kind := .char, layoutIdx := 0 } := by
  intro units us charTy
  have hTrans :=
    (char_to_u32_transmute_sound layouts idx idx
      (v := .scalar ⟨0x1F600, 4⟩)
      (bs := encodeLittleEndianBytes 0x1F600 4 none) rfl).2
  have hU32Eq :
      decodeValueFromBytes defaultCodecFuel layouts
        { kind := .uint .u32, layoutIdx := idx }
        (encodeLittleEndianBytes 0x1F600 4 none) =
        some (.scalar ⟨0x1F600, 4⟩) := by
    rcases hTrans with ⟨u, _, hV, hDec⟩
    injection hV with hSc
    injection hSc with hU _
    subst hU
    exact hDec
  have hTryOk :=
    (u32_to_char_try_transmute_iff layouts idx idx (u := 0x1F600) ltRfl).2
  have hTrySurr :=
    (u32_to_char_try_transmute_iff layouts idx idx (u := 0xD800) ltRfl).2
  have hTryOob :=
    (u32_to_char_try_transmute_iff layouts idx idx (u := 0x110000) ltRfl).2
  have hMat := char_validForTrait_matrix layouts idx
  have hMatEmpty :=
    char_validForTrait_matrix
      { pointerBits := 64, isLittleEndian := true, entries := [] } 0
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun u16 h => (encodeUtf16_of_decodeUtf16Strict h).symm,
    hU32Eq, hTryOk, hTrySurr, hTryOob,
    hMat.1, hMat.2.1, hMat.2.2.1, hMat.2.2.2.1, hMatEmpty.2.2.2.2 rfl⟩

/-- Stage-1 typed and layout-level `char` canary: Stage-1 `TryFromBytes` with
the exact Unicode predicate, `FromZeros`, and `¬ FromBytes`; a
provenance-carrying `U+20AC` image accepted by the legacy codec but rejected
by the Stage-1 typed decoder; and the provenance-faithful
`decodeScalarLayoutBytesNoForge` at `charScalarLayout` accepting `U+10FFFF`
and every scalar of `"A€😀"` while rejecting the surrogate `0xD800` (which the
legacy `decodeScalarLayoutBytes` accepts) and `0x110000`. -/
theorem canary_char_typed_and_layout_noForge (layouts : LayoutTable)
    (idx : LayoutIdx) :
    let charTy : Ty := { kind := .char, layoutIdx := idx }
    let provEuro := encodeLittleEndianBytes 0x20AC 4 (some (7, 1))
    IsTryFromBytesTyped layouts charTy
      (fun v => ∃ u, isUnicodeScalarNat u = true ∧ v = .scalar ⟨u, 4⟩) ∧
    IsFromZerosTyped layouts charTy ∧
    ¬ IsFromBytesTyped layouts charTy ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0x1F600 4 none) = some (.scalar ⟨0x1F600, 4⟩) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy provEuro =
      some (.scalar ⟨0x20AC, 4⟩) ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts charTy provEuro = none ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts charTy
      (encodeLittleEndianBytes 0xDFFF 4 none) = none ∧
    decodeScalarLayoutBytesNoForge charScalarLayout
      (encodeLittleEndianBytes 0x10FFFF 4 none) =
      some (.scalar ⟨0x10FFFF, 4⟩) ∧
    decodeScalarLayoutBytesNoForge charScalarLayout
      (encodeLittleEndianBytes 0xD800 4 none) = none ∧
    decodeScalarLayoutBytes charScalarLayout
      (encodeLittleEndianBytes 0xD800 4 none) = some (.scalar ⟨0xD800, 4⟩) ∧
    decodeScalarLayoutBytesNoForge charScalarLayout
      (encodeLittleEndianBytes 0x110000 4 none) = none ∧
    (∀ u, u ∈ [0x41, 0x20AC, 0x1F600] →
      decodeScalarLayoutBytesNoForge charScalarLayout
        (encodeLittleEndianBytes u 4 none) = some (.scalar ⟨u, 4⟩)) ∧
    (∀ bs,
      decodeTypedValueFromBytes defaultCodecFuel layouts charTy bs =
        decodeScalarLayoutBytesNoForge charScalarLayout bs) ∧
    decodeScalarLayoutBytesNoForge charScalarLayout provEuro = none ∧
    decodeScalarLayoutBytesNoForge charScalarLayout
      [.init 0x41 none, .uninit, .init 0 none, .init 0 none] = none ∧
    decodeScalarLayoutBytesNoForge charScalarLayout (zeroInitBytes 3) = none ∧
    (∃ raw us,
      initAbstractBytes?
        (liftRawBytes (encodeUtf8 [0x41, 0x20AC, 0x1F600])) = some raw ∧
      decodeUtf8 raw = some us ∧
      ∀ u, u ∈ us →
        decodeTypedValueFromBytes defaultCodecFuel layouts charTy
          (encodeLittleEndianBytes u 4 none) = some (.scalar ⟨u, 4⟩) ∧
        decodeScalarLayoutBytesNoForge charScalarLayout
          (encodeLittleEndianBytes u 4 none) = some (.scalar ⟨u, 4⟩)) := by
  intro charTy provEuro
  have hEmoji :=
    decodeUtf8_decodeTypedValueFromBytes_char
      (bs := encodeUtf8 [0x1F600]) rfl layouts idx 0x1F600
      (List.Mem.head [])
  have hMat := char_stage1_and_legacy_trait_matrix layouts idx
  exact ⟨hMat.2.1, hMat.2.2.2.1, hMat.2.2.2.2.2.1,
    hEmoji, rfl, rfl, rfl,
    decodeScalarLayoutBytesNoForge_char_encode4 (u := 0x10FFFF) ltRfl,
    decodeScalarLayoutBytesNoForge_char_encode4 (u := 0xD800) ltRfl, rfl,
    decodeScalarLayoutBytesNoForge_char_encode4 (u := 0x110000) ltRfl,
    decodeUtf8_decodeScalarLayoutBytesNoForge_char
      (bs := encodeUtf8 [0x41, 0x20AC, 0x1F600]) rfl,
    decodeTypedValueFromBytes_char_eq_decodeScalarLayoutBytesNoForge
      layouts idx,
    decodeScalarLayoutBytesNoForge_char_none_of_prov rfl,
    rfl, rfl,
    strTryFromBytesCheck_stage1_char_sound
      (bs := liftRawBytes (encodeUtf8 [0x41, 0x20AC, 0x1F600])) rfl
      layouts idx⟩

end Anneal.Codec.Utf.Canaries
