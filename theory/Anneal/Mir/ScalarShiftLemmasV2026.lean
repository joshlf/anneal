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
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Int.Basic
import Trusted.Rustc.V2026_06_01.MirSemantics.Scalars
import Anneal.InitLemmas

/-!
# Width-Parametric Arithmetic & Signed Shift-Amount Scalar Lemmas
(`Anneal.Mir.ScalarShiftLemmasV2026`)

Converges `google/zerocopy:main`'s width-parametric scalar closed forms
(`#4453`) and signed shift-amount lemmas (`#4521`) directly against unmodified
`Trusted.Rustc.V2026_06_01.MirSemantics.Scalars`:

1. **Abstract-modulus two's-complement codec (`decodeSignedScalar`,
   `decodeScalar`, `encodeScalarBits`, `intEmodNat`, `intShiftLeft`,
   `intShiftRight`)**: parameterized over abstract `scalarModulus sz` and
   `signedHalfModulus sz` so signed arithmetic and shifts at 64-bit / 128-bit
   widths never unfold concrete `2^128` literals (`Int.subNatNat (2^128) k`).
2. **Width- and signedness-parametric `evalScalarBinOp` equations**:
   `evalScalarBinOp_{add,sub,mul,shl,shr}_eq` (plus signed specializations
   `evalScalarBinOp_{add,sub,mul,shl,shr}_signed_eq`). The trusted `.shl` /
   `.shr` reduce the raw bits `b` of the shift amount modulo the bit width, so
   the shift equations hold for every shift-amount operand;
   `evalScalarBinOp_{shl,shr}_decode_eq` (and `_of_dvd` / `_std`) restate the
   amount as Rust's `rem_euclid` of the decoded operand, negative amounts
   included.
3. **Closed forms & signed shift-amount lemmas (`#4521`)**:
   `evalScalarBinOp_{add,sub,mul,shl,shr}_unsigned_eq`,
   `evalScalarBinOp_{shl,shr}_unsigned_of_decode_eq`, and
   `evalScalarBinOp_{shl,shr}_unsigned_signed_rhs_eq` (covering untyped Rust
   shift literals such as `i32` `4` applied to `u8`/`u16`/`u32`/`u64`/`u128`),
   their hypothesis-free generalizations `evalScalarBinOp_shl_bits_eq` and
   `evalScalarBinOp_shr_unsigned_bits_eq`, and the arithmetic-shift closed
   forms `evalScalarBinOp_shr_signed_of_{lt,ge}_half`.
4. **Wrapping, unchecked, checked (`*WithOverflow`), saturating, sign-extension,
   and signed-comparison closed forms**:
   `evalWrapping{Add,Sub,Mul}_{eq,unsigned_eq}`,
   `evalScalarBinOp_{add,sub,mul,shl,shr}Unchecked_{unsigned,signed}_*`,
   `evalUnchecked{Add,Sub,Mul,Shl,Shr}_{unsigned,signed}_*`, overflow/shift UB
   lemmas (`evalUnchecked{Shl,Shr}_ub_of_{neg_rhs,ge}`,
   `signedOverflow{Add,Sub,Mul}_eq_true_of_not_inSignedRange`,
   `evalScalarBinOp_{add,sub,mul}Unchecked_*_ub_*`),
   `evalScalarBinOp_{add,sub,mul}WithOverflow_{unsigned,signed}_*`,
   `evalSaturating{Add,Sub}_{unsigned,signed}_*`,
   `signExtendBits_of_*` / `decodeScalar_signExtendBits_of_le`, and exact
   signed comparison bridges (`signedLt_eq_decide_decode_lt`,
   `signedLe_eq_decide_decode_le`, `evalScalarBinOp_{lt,le,gt,ge}_signed_eq`).
5. **Pass-1 / kernel hygiene**: `prelude` + targeted `Init.*` only (no blanket
   `Init` import), no decision-procedure or classical case-splitting tactics,
   no native evaluation, no unsafe recursive auxiliaries, strictly `[propext]` /
   `[]` axioms only (zero `Quot.sound`, zero `Classical.choice`).
-/

namespace Anneal.Mir.ScalarShiftLemmasV2026

open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.InitLemmas

/-! ## 1. Abstract-Modulus `Nat` Helpers -/

theorem nat_beq_zero_false_of_ne {n : Nat} (h : n ≠ 0) :
    Nat.beq n 0 = false := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ _ => rfl

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) :
    Nat.beq a b = false := by
  cases hEq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_eq_of_beq hEq))

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => nomatch ha
  | succ a' =>
    rw [Nat.succ_mul]
    exact Nat.lt_of_lt_of_le hb (Nat.le_add_left b (a' * b))

theorem scalarModulus_zero : scalarModulus 0 = 1 := rfl

theorem scalarModulus_succ (k : Nat) :
    scalarModulus (k + 1) = 256 * scalarModulus k := rfl

theorem scalarModulus_pos : ∀ sz : Nat, 0 < scalarModulus sz
  | 0 => Nat.zero_lt_one
  | k + 1 => nat_mul_pos (by decide : 0 < 256) (scalarModulus_pos k)

theorem scalarModulus_ne_zero (sz : Nat) : scalarModulus sz ≠ 0 :=
  Nat.ne_of_gt (scalarModulus_pos sz)

theorem signedHalfModulus_succ (k : Nat) :
    signedHalfModulus (k + 1) = 128 * scalarModulus k := by
  dsimp only [signedHalfModulus]
  rw [scalarModulus_succ]
  have h256 : 256 * scalarModulus k = 2 * (128 * scalarModulus k) := by
    rw [← Nat.mul_assoc]
  rw [h256]
  exact nat_mul_div_cancel_left (128 * scalarModulus k) (by decide : 0 < 2)

theorem scalarModulus_eq_two_mul_half {sz : Nat} (hsz : sz ≠ 0) :
    scalarModulus sz = 2 * signedHalfModulus sz := by
  cases sz with
  | zero => exact False.elim (hsz rfl)
  | succ k =>
    rw [scalarModulus_succ, signedHalfModulus_succ, ← Nat.mul_assoc]

theorem signedHalfModulus_pos {sz : Nat} (hsz : sz ≠ 0) :
    0 < signedHalfModulus sz := by
  cases sz with
  | zero => exact False.elim (hsz rfl)
  | succ k =>
    rw [signedHalfModulus_succ]
    exact nat_mul_pos (by decide : 0 < 128) (scalarModulus_pos k)

theorem signedHalfModulus_lt_modulus {sz : Nat} (hsz : sz ≠ 0) :
    signedHalfModulus sz < scalarModulus sz := by
  rw [scalarModulus_eq_two_mul_half hsz, Nat.two_mul]
  exact Nat.lt_add_of_pos_right (signedHalfModulus_pos hsz)

theorem scalarPow2_zero : scalarPow2 0 = 1 := rfl

theorem scalarPow2_succ (k : Nat) :
    scalarPow2 (k + 1) = 2 * scalarPow2 k := rfl

theorem scalarPow2_pos : ∀ k : Nat, 0 < scalarPow2 k
  | 0 => Nat.zero_lt_one
  | k + 1 => nat_mul_pos (by decide : 0 < 2) (scalarPow2_pos k)

theorem scalarPow2_eq_nat_pow : ∀ k : Nat, scalarPow2 k = Nat.pow 2 k
  | 0 => rfl
  | k + 1 => by
    rw [scalarPow2_succ, scalarPow2_eq_nat_pow k, nat_pow_succ, Nat.mul_comm]

theorem scalarPow2_add (a b : Nat) :
    scalarPow2 (a + b) = scalarPow2 a * scalarPow2 b := by
  rw [scalarPow2_eq_nat_pow, scalarPow2_eq_nat_pow, scalarPow2_eq_nat_pow, nat_pow_add]

theorem scalarModulus_eq_nat_pow : ∀ sz : Nat, scalarModulus sz = Nat.pow 2 (8 * sz)
  | 0 => rfl
  | k + 1 => by
    rw [scalarModulus_succ, scalarModulus_eq_nat_pow k]
    have h256 : (256 : Nat) = Nat.pow 2 8 := by decide
    rw [h256, ← nat_pow_add, Nat.mul_succ, Nat.add_comm]

theorem scalarModulus_eq_scalarPow2 (sz : Nat) :
    scalarModulus sz = scalarPow2 (Nat.mul sz 8) := by
  rw [scalarModulus_eq_nat_pow, scalarPow2_eq_nat_pow]
  exact congrArg (Nat.pow 2) (Nat.mul_comm 8 sz)

theorem scalarModulus_mod_256 {sz : Nat} (hsz : sz ≠ 0) :
    Nat.mod (scalarModulus sz) 256 = 0 := by
  cases sz with
  | zero => exact False.elim (hsz rfl)
  | succ k =>
    rw [scalarModulus_succ]
    exact nat_mul_mod_right 256 (scalarModulus k)

theorem scalarModulus_mod_of_dvd_256 {sz w : Nat} (hsz : sz ≠ 0)
    (hdvd : Nat.mod 256 w = 0) :
    Nat.mod (scalarModulus sz) w = 0 := by
  have h1 : Nat.mod (Nat.mod (scalarModulus sz) 256) w = Nat.mod (scalarModulus sz) w :=
    nat_mod_mod_of_dvd hdvd
  rw [scalarModulus_mod_256 hsz, nat_zero_mod] at h1
  exact h1.symm

/-- Standard Rust byte widths (`u8`/`i8` = 1, `u16`/`i16` = 2, `u32`/`i32` = 4,
`u64`/`i64`/`usize`/`isize` = 8, `u128`/`i128` = 16) have bit width dividing
`scalarModulus szR` for every nonzero `szR`. -/
theorem scalarModulus_mod_bitWidth_std {szL szR : Nat} (hszR : szR ≠ 0)
    (hStd : szL = 1 ∨ szL = 2 ∨ szL = 4 ∨ szL = 8 ∨ szL = 16) :
    Nat.mod (scalarModulus szR) (Nat.mul szL 8) = 0 := by
  rcases hStd with rfl | rfl | rfl | rfl | rfl
  · exact scalarModulus_mod_of_dvd_256 hszR (by decide)
  · exact scalarModulus_mod_of_dvd_256 hszR (by decide)
  · exact scalarModulus_mod_of_dvd_256 hszR (by decide)
  · exact scalarModulus_mod_of_dvd_256 hszR (by decide)
  · exact scalarModulus_mod_of_dvd_256 hszR (by decide)

/-- The bit width `8 * sz` of a nonzero byte width is nonzero. -/
theorem bitWidth_ne_zero {sz : Nat} (hsz : sz ≠ 0) : Nat.mul sz 8 ≠ 0 :=
  Nat.ne_of_gt (nat_mul_pos (Nat.pos_of_ne_zero hsz) (by decide : 0 < 8))

/-- Standard Rust byte widths are nonzero. -/
theorem stdWidth_ne_zero {sz : Nat}
    (hStd : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 ∨ sz = 16) : sz ≠ 0 := by
  rcases hStd with rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_ne_zero _

theorem wrapScalarBits_eq_mod (v m : Nat) :
    wrapScalarBits v m = Nat.mod v m := by
  unfold wrapScalarBits
  cases h : Nat.ble m v with
  | true => rfl
  | false => exact (nat_mod_eq_of_lt ((nat_ble_false_iff m v).mp h)).symm

theorem wrapScalarBits_of_lt {v m : Nat} (h : v < m) :
    wrapScalarBits v m = v := by
  unfold wrapScalarBits
  rw [(nat_ble_false_iff m v).mpr h]

theorem wrapScalarBits_lt (v : Nat) {m : Nat} (hm : 0 < m) :
    wrapScalarBits v m < m := by
  rw [wrapScalarBits_eq_mod]
  exact nat_mod_lt v hm

theorem wrapScalarBits_idem (v m : Nat) :
    wrapScalarBits (wrapScalarBits v m) m = wrapScalarBits v m := by
  rw [wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, nat_mod_mod]

theorem nat_shiftLeft_eq_mul_pow : ∀ (a s : Nat), Nat.shiftLeft a s = a * Nat.pow 2 s
  | a, 0 => by
    change a = a * 1
    exact (Nat.mul_one a).symm
  | a, s + 1 => by
    change Nat.shiftLeft (2 * a) s = a * Nat.pow 2 (s + 1)
    rw [nat_shiftLeft_eq_mul_pow (2 * a) s, nat_pow_succ, Nat.mul_comm 2 a,
      Nat.mul_assoc a 2 (Nat.pow 2 s), Nat.mul_comm 2 (Nat.pow 2 s)]

theorem nat_shiftRight_eq_div_pow : ∀ (a s : Nat), Nat.shiftRight a s = Nat.div a (Nat.pow 2 s)
  | a, 0 => by
    change a = Nat.div a 1
    exact (nat_div_one a).symm
  | a, s + 1 => by
    change Nat.div (Nat.shiftRight a s) 2 = Nat.div a (Nat.pow 2 (s + 1))
    rw [nat_shiftRight_eq_div_pow a s, nat_pow_succ]
    exact Nat.div_div_eq_div_mul a (Nat.pow 2 s) 2

theorem shiftLeftBits_eq_nat_shiftLeft (a shift modulus : Nat) :
    shiftLeftBits a shift modulus = Nat.mod (Nat.shiftLeft a shift) modulus := by
  unfold shiftLeftBits
  rw [wrapScalarBits_eq_mod, scalarPow2_eq_nat_pow, nat_shiftLeft_eq_mul_pow]
  rfl

theorem shiftRightUnsignedBits_eq_nat_shiftRight (a shift : Nat) :
    shiftRightUnsignedBits a shift = Nat.shiftRight a shift := by
  unfold shiftRightUnsignedBits
  rw [scalarPow2_eq_nat_pow, nat_shiftRight_eq_div_pow]

theorem shiftRightUnsignedBits_lt {a shift m : Nat} (ha : a < m) :
    shiftRightUnsignedBits a shift < m :=
  Nat.lt_of_le_of_lt (nat_div_le_self a (scalarPow2 shift)) ha

theorem isSignedNegative_zero (bits : Nat) : isSignedNegative bits 0 = false := rfl

theorem isSignedNegative_eq_false_of_lt_half {bits sz : Nat}
    (h : bits < signedHalfModulus sz) :
    isSignedNegative bits sz = false := by
  cases sz with
  | zero => rfl
  | succ k =>
    have hsz : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hLtM : bits < scalarModulus (k + 1) :=
      Nat.lt_trans h (signedHalfModulus_lt_modulus hsz)
    dsimp only [isSignedNegative]
    rw [wrapScalarBits_of_lt hLtM]
    exact (nat_ble_false_iff (signedHalfModulus (k + 1)) bits).mpr h

theorem isSignedNegative_eq_true_of_ge_half {bits sz : Nat} (hsz : sz ≠ 0)
    (hGe : signedHalfModulus sz ≤ bits) (hLt : bits < scalarModulus sz) :
    isSignedNegative bits sz = true := by
  unfold isSignedNegative
  rw [nat_beq_zero_false_of_ne hsz]
  dsimp only
  rw [wrapScalarBits_of_lt hLt]
  exact Nat.ble_eq_true_of_le hGe

/-! ### Pure `Nat` Modular Arithmetic Helpers -/

private theorem nat_mul_mod_left_reduce (a b m : Nat) :
    Nat.mod (Nat.mod a m * b) m = Nat.mod (a * b) m := by
  have hDiv : Nat.mod a m + m * Nat.div a m = a := by
    rw [Nat.add_comm]; exact nat_div_add_mod a m
  have hStep :
      Nat.mod (Nat.mod a m * b) m =
        Nat.mod (Nat.mod a m * b + m * (Nat.div a m * b)) m :=
    (nat_add_mul_mod_self_left (Nat.mod a m * b) m (Nat.div a m * b)).symm
  rw [← Nat.mul_assoc m (Nat.div a m) b, ← Nat.add_mul, hDiv] at hStep
  exact hStep

private theorem nat_mul_mod_right_reduce (a b m : Nat) :
    Nat.mod (a * Nat.mod b m) m = Nat.mod (a * b) m := by
  rw [Nat.mul_comm a (Nat.mod b m), nat_mul_mod_left_reduce, Nat.mul_comm b a]

private theorem nat_mod_add_cancel_right {a b c m : Nat} (hm : 0 < m)
    (h : Nat.mod (a + c) m = Nat.mod (b + c) m) :
    Nat.mod a m = Nat.mod b m := by
  have hcm : Nat.mod c m ≤ m := Nat.le_of_lt (nat_mod_lt c hm)
  let d := m - Nat.mod c m
  have hcd : Nat.mod c m + d = m := by
    rw [Nat.add_comm]; exact nat_sub_add_cancel hcm
  have h1 := congrArg (fun z => Nat.mod (z + d) m) h
  rw [nat_mod_add_mod, nat_mod_add_mod] at h1
  have hL : Nat.mod (a + c + d) m = Nat.mod a m := by
    rw [Nat.add_assoc, ← nat_add_mod_mod a (c + d) m, ← nat_mod_add_mod c d m,
      hcd, nat_mod_self, Nat.add_zero]
  have hR : Nat.mod (b + c + d) m = Nat.mod b m := by
    rw [Nat.add_assoc, ← nat_add_mod_mod b (c + d) m, ← nat_mod_add_mod c d m,
      hcd, nat_mod_self, Nat.add_zero]
  rw [hL, hR] at h1
  exact h1

private theorem nat_mod_sub_add_cancel {a b m : Nat} (hb : b ≤ m) :
    Nat.mod (a + (m - b) + b) m = Nat.mod a m := by
  rw [Nat.add_assoc, nat_sub_add_cancel hb, nat_add_mod_self_right]

private theorem nat_eq_of_lt_of_mod_add_eq {a b c m : Nat}
    (ha : a < m) (hb : b < m)
    (h : Nat.mod (a + c) m = Nat.mod (b + c) m) : a = b := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hMod := nat_mod_add_cancel_right hm h
  rw [nat_mod_eq_of_lt ha, nat_mod_eq_of_lt hb] at hMod
  exact hMod

private theorem nat_mul_dist_ident (ex ey nx ny : Nat) :
    ex * ey + (ex + nx) * ny + nx * (ey + ny) = (ex + nx) * (ey + ny) + nx * ny := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-! ## 2. Abstract-Modulus Two's-Complement Decoding & Encoding -/

/-- Decode a `ScalarInt` as a signed two's-complement integer over its abstract
modulus `scalarModulus sc.sizeBytes` and `signedHalfModulus sc.sizeBytes`,
without unfolding concrete `2^128` literals (`Int.subNatNat (2^128) k`). -/
def decodeSignedScalar (sc : ScalarInt) : Int :=
  match Nat.beq sc.sizeBytes 0 with
  | true => Int.ofNat 0
  | false =>
    let modulus := scalarModulus sc.sizeBytes
    let half := signedHalfModulus sc.sizeBytes
    let c := wrapScalarBits sc.bits modulus
    match Nat.ble half c with
    | false => Int.ofNat c
    | true => Int.negSucc (Nat.sub (Nat.sub modulus c) 1)

/-- Width- and signedness-parametric decoding of a `ScalarInt` into `Int`. -/
def decodeScalar (isSigned : Bool) (sc : ScalarInt) : Int :=
  match isSigned with
  | false => Int.ofNat (wrapScalarBits sc.bits (scalarModulus sc.sizeBytes))
  | true => decodeSignedScalar sc

/-- Euclidean remainder of `a : Int` modulo `m : Nat` into `[0, m)` (`0` when
`m = 0`), defined directly on `Int.ofNat` / `Int.negSucc` so it reduces cleanly
without `Int.subNatNat` recursion. -/
def intEmodNat (a : Int) (m : Nat) : Nat :=
  match m with
  | 0 => 0
  | _ + 1 =>
    match a with
    | .ofNat n => Nat.mod n m
    | .negSucc k =>
      let r := Nat.mod (Nat.succ k) m
      match Nat.beq r 0 with
      | true => 0
      | false => Nat.sub m r

/-- Abstract-modulus two's-complement / modular bit encoding of an arbitrary
integer `x : Int` into `[0, scalarModulus sz)` without ever mentioning `2^128`. -/
def encodeScalarBits (sz : Nat) (x : Int) : Nat :=
  intEmodNat x (scalarModulus sz)

/-- Mathematical integer left shift `x * 2^shift`. -/
def intShiftLeft (x : Int) (shift : Nat) : Int :=
  x * Int.ofNat (scalarPow2 shift)

/-- Mathematical arithmetic right shift `floor (x / 2^shift)` on `Int`. -/
def intShiftRight (x : Int) (shift : Nat) : Int :=
  match x with
  | .ofNat n => Int.ofNat (Nat.div n (scalarPow2 shift))
  | .negSucc k => Int.negSucc (Nat.div k (scalarPow2 shift))

/-- Abstract-modulus signed range predicate: `x ∈ [-signedHalfModulus sz, signedHalfModulus sz)`
expressed directly on `Int.ofNat` / `Int.negSucc` without unfolding `2^128`. -/
def inSignedRange (sz : Nat) (x : Int) : Prop :=
  match x with
  | .ofNat n => n < signedHalfModulus sz
  | .negSucc k => k < signedHalfModulus sz

theorem decodeScalar_wrapScalarBits (isSigned : Bool) (sz bits : Nat) :
    decodeScalar isSigned ⟨wrapScalarBits bits (scalarModulus sz), sz⟩ =
      decodeScalar isSigned ⟨bits, sz⟩ := by
  cases isSigned with
  | false =>
    dsimp only [decodeScalar]
    rw [wrapScalarBits_idem]
  | true =>
    unfold decodeScalar decodeSignedScalar
    cases Nat.beq sz 0 with
    | true => rfl
    | false =>
      dsimp only
      rw [wrapScalarBits_idem]

/-! ### Abstract-Modulus `decodeScalar` Closed Forms -/

theorem decodeScalar_unsigned (sc : ScalarInt) :
    decodeScalar false sc = Int.ofNat (wrapScalarBits sc.bits (scalarModulus sc.sizeBytes)) :=
  rfl

theorem decodeScalar_unsigned_of_lt {sz bits : Nat} (h : bits < scalarModulus sz) :
    decodeScalar false ⟨bits, sz⟩ = Int.ofNat bits := by
  dsimp only [decodeScalar]
  rw [wrapScalarBits_of_lt h]

theorem decodeSignedScalar_of_lt_half {sz bits : Nat} (hsz : sz ≠ 0)
    (h : bits < signedHalfModulus sz) :
    decodeSignedScalar ⟨bits, sz⟩ = Int.ofNat bits := by
  have hLtM : bits < scalarModulus sz := Nat.lt_trans h (signedHalfModulus_lt_modulus hsz)
  unfold decodeSignedScalar
  rw [nat_beq_zero_false_of_ne hsz]
  dsimp only
  rw [wrapScalarBits_of_lt hLtM, (nat_ble_false_iff (signedHalfModulus sz) bits).mpr h]

theorem decodeScalar_signed_of_lt_half {sz bits : Nat} (hsz : sz ≠ 0)
    (h : bits < signedHalfModulus sz) :
    decodeScalar true ⟨bits, sz⟩ = Int.ofNat bits :=
  decodeSignedScalar_of_lt_half hsz h

theorem decodeSignedScalar_of_ge_half {sz bits : Nat} (hsz : sz ≠ 0)
    (hGe : signedHalfModulus sz ≤ bits) (hLt : bits < scalarModulus sz) :
    decodeSignedScalar ⟨bits, sz⟩ = Int.negSucc (scalarModulus sz - bits - 1) := by
  unfold decodeSignedScalar
  rw [nat_beq_zero_false_of_ne hsz]
  dsimp only
  rw [wrapScalarBits_of_lt hLt, Nat.ble_eq_true_of_le hGe]
  rfl

theorem decodeScalar_signed_of_ge_half {sz bits : Nat} (hsz : sz ≠ 0)
    (hGe : signedHalfModulus sz ≤ bits) (hLt : bits < scalarModulus sz) :
    decodeScalar true ⟨bits, sz⟩ = Int.negSucc (scalarModulus sz - bits - 1) :=
  decodeSignedScalar_of_ge_half hsz hGe hLt

theorem decodeScalar_eq_ofNat_implies_lt {sz bits k : Nat} {rs : Bool}
    (hsz : sz ≠ 0) (h : decodeScalar rs ⟨bits, sz⟩ = Int.ofNat k) :
    k < scalarModulus sz := by
  cases rs with
  | false =>
    dsimp only [decodeScalar] at h
    injection h with hk
    rw [← hk]
    exact wrapScalarBits_lt bits (scalarModulus_pos sz)
  | true =>
    dsimp only [decodeScalar, decodeSignedScalar] at h
    rw [nat_beq_zero_false_of_ne hsz] at h
    dsimp only at h
    cases hBle : Nat.ble (signedHalfModulus sz) (wrapScalarBits bits (scalarModulus sz)) with
    | true => rw [hBle] at h; nomatch h
    | false =>
      rw [hBle] at h
      injection h with hk
      rw [← hk]
      exact wrapScalarBits_lt bits (scalarModulus_pos sz)

theorem decodeScalar_signed_eq_ofNat_implies_lt_half {sz bits k : Nat}
    (hsz : sz ≠ 0) (h : decodeScalar true ⟨bits, sz⟩ = Int.ofNat k) :
    k < signedHalfModulus sz := by
  dsimp only [decodeScalar, decodeSignedScalar] at h
  rw [nat_beq_zero_false_of_ne hsz] at h
  dsimp only at h
  cases hBle : Nat.ble (signedHalfModulus sz) (wrapScalarBits bits (scalarModulus sz)) with
  | true => rw [hBle] at h; nomatch h
  | false =>
    rw [hBle] at h
    injection h with hk
    rw [← hk]
    exact (nat_ble_false_iff _ _).mp hBle

theorem eq_of_decodeScalar_eq_ofNat {sz bits k : Nat} {rs : Bool}
    (hsz : sz ≠ 0) (hLt : bits < scalarModulus sz)
    (h : decodeScalar rs ⟨bits, sz⟩ = Int.ofNat k) :
    bits = k := by
  cases rs with
  | false =>
    rw [decodeScalar_unsigned_of_lt hLt] at h
    injection h
  | true =>
    cases Nat.lt_or_ge bits (signedHalfModulus sz) with
    | inl hHalf =>
      rw [decodeScalar_signed_of_lt_half hsz hHalf] at h
      injection h
    | inr hGe =>
      rw [decodeScalar_signed_of_ge_half hsz hGe hLt] at h
      nomatch h

/-! ### `intEmodNat` and `encodeScalarBits` Algebraic Laws -/

theorem intEmodNat_ofNat {n m : Nat} (hm : m ≠ 0) :
    intEmodNat (Int.ofNat n) m = Nat.mod n m := by
  cases m with
  | zero => exact False.elim (hm rfl)
  | succ _ => rfl

theorem intEmodNat_lt (a : Int) {m : Nat} (hm : 0 < m) :
    intEmodNat a m < m := by
  cases m with
  | zero => nomatch hm
  | succ m' =>
    cases a with
    | ofNat n => exact nat_mod_lt n hm
    | negSucc k =>
      dsimp only [intEmodNat]
      cases hEq : Nat.beq (Nat.mod (Nat.succ k) (m' + 1)) 0 with
      | true => exact hm
      | false =>
        have hNe : Nat.mod (Nat.succ k) (m' + 1) ≠ 0 := by
          intro h0; rw [h0] at hEq; nomatch hEq
        exact Nat.sub_lt hm (Nat.pos_of_ne_zero hNe)

theorem intEmodNat_char (a : Int) {m : Nat} (hm : 0 < m) :
    Nat.mod (intEmodNat a m + intNeg a) m = Nat.mod (intPos a) m := by
  cases m with
  | zero => nomatch hm
  | succ m' =>
    cases a with
    | ofNat n =>
      dsimp only [intEmodNat, intPos, intNeg]
      rw [Nat.add_zero, nat_mod_mod]
    | negSucc k =>
      dsimp only [intEmodNat, intPos, intNeg]
      cases hEq : Nat.beq (Nat.mod (Nat.succ k) (m' + 1)) 0 with
      | true =>
        rw [Nat.zero_add, nat_zero_mod]
        exact nat_eq_of_beq hEq
      | false =>
        have hLt : Nat.mod (k + 1) (m' + 1) < m' + 1 := nat_mod_lt _ hm
        dsimp only
        change Nat.mod ((m' + 1 - Nat.mod (k + 1) (m' + 1)) + (k + 1)) (m' + 1) = Nat.mod 0 (m' + 1)
        rw [nat_zero_mod, ← nat_add_mod_mod,
          nat_sub_add_cancel (Nat.le_of_lt hLt), nat_mod_self]

theorem eq_intEmodNat_of_mod_add {a : Nat} {x : Int} {m : Nat}
    (ha : a < m)
    (h : Nat.mod (a + intNeg x) m = Nat.mod (intPos x) m) :
    a = intEmodNat x m := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  exact nat_eq_of_lt_of_mod_add_eq ha (intEmodNat_lt x hm)
    (h.trans (intEmodNat_char x hm).symm)

theorem encodeScalarBits_lt (sz : Nat) (x : Int) :
    encodeScalarBits sz x < scalarModulus sz :=
  intEmodNat_lt x (scalarModulus_pos sz)

theorem encodeScalarBits_ofNat (sz n : Nat) :
    encodeScalarBits sz (Int.ofNat n) = Nat.mod n (scalarModulus sz) :=
  intEmodNat_ofNat (scalarModulus_ne_zero sz)

theorem encodeScalarBits_negSucc_of_lt {sz k : Nat} (hk : k < scalarModulus sz) :
    encodeScalarBits sz (Int.negSucc k) = scalarModulus sz - (k + 1) := by
  have hLe : k + 1 ≤ scalarModulus sz := hk
  cases Nat.eq_or_lt_of_le hLe with
  | inl hEq =>
    symm
    refine eq_intEmodNat_of_mod_add ?_ ?_
    · rw [hEq, Nat.sub_self]; exact scalarModulus_pos sz
    · dsimp only [intPos, intNeg]
      rw [hEq, Nat.sub_self, Nat.zero_add, nat_mod_self, nat_zero_mod]
  | inr hLt =>
    symm
    refine eq_intEmodNat_of_mod_add ?_ ?_
    · exact Nat.sub_lt (scalarModulus_pos sz) (Nat.zero_lt_succ k)
    · dsimp only [intPos, intNeg]
      rw [nat_sub_add_cancel hLe, nat_mod_self, nat_zero_mod]

theorem encodeScalarBits_decodeScalar (sz : Nat) (isSigned : Bool) (bits : Nat) :
    encodeScalarBits sz (decodeScalar isSigned ⟨bits, sz⟩) =
      wrapScalarBits bits (scalarModulus sz) := by
  cases isSigned with
  | false =>
    dsimp only [decodeScalar]
    rw [encodeScalarBits_ofNat, wrapScalarBits_eq_mod, nat_mod_mod]
  | true =>
    cases sz with
    | zero =>
      dsimp only [decodeScalar, decodeSignedScalar, encodeScalarBits, scalarModulus,
        wrapScalarBits]
      change 0 = match Nat.ble 1 bits with | true => Nat.mod bits 1 | false => bits
      cases h : Nat.ble 1 bits with
      | true => exact (Nat.mod_one bits).symm
      | false =>
        have h0 : bits < 1 := (nat_ble_false_iff 1 bits).mp h
        cases bits with
        | zero => rfl
        | succ _ => nomatch h0
    | succ k =>
      have hsz : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hcLt : wrapScalarBits bits (scalarModulus (k + 1)) < scalarModulus (k + 1) :=
        wrapScalarBits_lt bits (scalarModulus_pos (k + 1))
      cases Nat.lt_or_ge (wrapScalarBits bits (scalarModulus (k + 1)))
          (signedHalfModulus (k + 1)) with
      | inl hHalf =>
        have hDec : decodeScalar true ⟨bits, k + 1⟩ =
            Int.ofNat (wrapScalarBits bits (scalarModulus (k + 1))) := by
          unfold decodeScalar decodeSignedScalar
          rw [nat_beq_zero_false_of_ne hsz]
          dsimp only
          rw [(nat_ble_false_iff _ _).mpr hHalf]
        rw [hDec, encodeScalarBits_ofNat, nat_mod_eq_of_lt hcLt]
      | inr hGe =>
        have hDec : decodeScalar true ⟨bits, k + 1⟩ =
            Int.negSucc (scalarModulus (k + 1) -
              wrapScalarBits bits (scalarModulus (k + 1)) - 1) := by
          unfold decodeScalar decodeSignedScalar
          rw [nat_beq_zero_false_of_ne hsz]
          dsimp only
          rw [Nat.ble_eq_true_of_le hGe]
          rfl
        have hPosSub : 0 < scalarModulus (k + 1) - wrapScalarBits bits (scalarModulus (k + 1)) :=
          Nat.sub_pos_of_lt hcLt
        have hPosC : 0 < wrapScalarBits bits (scalarModulus (k + 1)) :=
          Nat.lt_of_lt_of_le (signedHalfModulus_pos hsz) hGe
        have hSubLt : scalarModulus (k + 1) - wrapScalarBits bits (scalarModulus (k + 1)) - 1 <
            scalarModulus (k + 1) :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.sub_lt (scalarModulus_pos (k + 1)) hPosC)
        rw [hDec, encodeScalarBits_negSucc_of_lt hSubLt,
          nat_sub_add_cancel hPosSub, nat_sub_sub_self (Nat.le_of_lt hcLt)]

theorem decodeScalar_unsigned_encodeScalarBits_of_lt {sz n : Nat}
    (h : n < scalarModulus sz) :
    decodeScalar false ⟨encodeScalarBits sz (Int.ofNat n), sz⟩ = Int.ofNat n := by
  rw [encodeScalarBits_ofNat, nat_mod_eq_of_lt h, decodeScalar_unsigned_of_lt h]

theorem decodeScalar_signed_encodeScalarBits_of_inSignedRange {sz : Nat} {x : Int}
    (hsz : sz ≠ 0) (hx : inSignedRange sz x) :
    decodeScalar true ⟨encodeScalarBits sz x, sz⟩ = x := by
  cases x with
  | ofNat n =>
    have hn : n < signedHalfModulus sz := hx
    have hLtM : n < scalarModulus sz := Nat.lt_trans hn (signedHalfModulus_lt_modulus hsz)
    rw [encodeScalarBits_ofNat, nat_mod_eq_of_lt hLtM, decodeScalar_signed_of_lt_half hsz hn]
  | negSucc k =>
    have hk : k < signedHalfModulus sz := hx
    have hHalf : signedHalfModulus sz < scalarModulus sz := signedHalfModulus_lt_modulus hsz
    have hkM : k < scalarModulus sz := Nat.lt_trans hk hHalf
    have hkLeHalf : k + 1 ≤ signedHalfModulus sz := hk
    have hM2 : scalarModulus sz = signedHalfModulus sz + signedHalfModulus sz := by
      rw [scalarModulus_eq_two_mul_half hsz, Nat.two_mul]
    have hGeHalf : signedHalfModulus sz ≤ scalarModulus sz - (k + 1) := by
      rw [hM2, Nat.add_sub_assoc hkLeHalf]
      exact Nat.le_add_right _ _
    have hLtM : scalarModulus sz - (k + 1) < scalarModulus sz :=
      Nat.sub_lt (scalarModulus_pos sz) (Nat.zero_lt_succ k)
    rw [encodeScalarBits_negSucc_of_lt hkM, decodeScalar_signed_of_ge_half hsz hGeHalf hLtM]
    have hEq : scalarModulus sz - (scalarModulus sz - (k + 1)) - 1 = k := by
      rw [nat_sub_sub_self (Nat.le_of_lt (Nat.lt_of_le_of_lt hkLeHalf hHalf))]
      exact Nat.add_sub_cancel k 1
    rw [hEq]

/-! ### `IntBalance` Arithmetic Closure (Constructive) -/

private theorem intBalance_add (x y : Int) :
    IntBalance (x + y) (intPos x + intPos y) (intNeg x + intNeg y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      dsimp only [IntBalance, intPos, intNeg]
      rw [int_ofNat_add, Nat.zero_add, Nat.add_zero]
      exact Nat.zero_add (a + b) |>.symm
    | negSucc b =>
      have hSub : Int.ofNat a + Int.negSucc b = Int.subNatNat a (b + 1) := rfl
      rw [hSub]
      dsimp only [IntBalance, intPos, intNeg]
      rw [Nat.zero_add, Nat.add_zero]
      exact intBalance_subNatNat a (b + 1)
  | negSucc a =>
    cases y with
    | ofNat b =>
      have hSub : Int.negSucc a + Int.ofNat b = Int.subNatNat b (a + 1) := rfl
      rw [hSub]
      dsimp only [IntBalance, intPos, intNeg]
      rw [Nat.zero_add, Nat.add_zero]
      exact intBalance_subNatNat b (a + 1)
    | negSucc b =>
      have hNeg : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := rfl
      rw [hNeg]
      dsimp only [IntBalance, intPos, intNeg]
      rw [Nat.zero_add, Nat.add_zero]
      exact congrArg (fun z => z) (by
        rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1),
          ← Nat.add_assoc a (b + 1) 1, ← Nat.add_assoc a b 1])

private theorem intBalance_neg (x : Int) :
    IntBalance (-x) (intNeg x) (intPos x) := by
  cases x with
  | ofNat a =>
    cases a with
    | zero => rfl
    | succ a' =>
      change intPos (Int.negSucc a') + (a' + 1) = intNeg (Int.negSucc a') + 0
      dsimp only [intPos, intNeg]
      rw [Nat.zero_add, Nat.add_zero]
  | negSucc a =>
    change intPos (Int.ofNat (a + 1)) + 0 = intNeg (Int.ofNat (a + 1)) + (a + 1)
    dsimp only [intPos, intNeg]
    rw [Nat.zero_add, Nat.add_zero]

private theorem intBalance_sub (x y : Int) :
    IntBalance (x - y) (intPos x + intNeg y) (intNeg x + intPos y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      rw [int_ofNat_sub_eq_subNatNat]
      dsimp only [IntBalance, intPos, intNeg]
      rw [Nat.add_zero, Nat.zero_add]
      exact intBalance_subNatNat a b
    | negSucc b =>
      have h : Int.ofNat a - Int.negSucc b = Int.ofNat (a + (b + 1)) := rfl
      rw [h]
      dsimp only [IntBalance, intPos, intNeg]
      rw [Nat.add_zero, Nat.zero_add]
  | negSucc a =>
    cases y with
    | ofNat b =>
      cases b with
      | zero =>
        have h : Int.negSucc a - Int.ofNat 0 = Int.negSucc a := rfl
        rw [h]
        dsimp only [IntBalance, intPos, intNeg]
        rw [Nat.zero_add, Nat.add_zero, Nat.add_zero]
      | succ b' =>
        have h : Int.negSucc a - Int.ofNat (b' + 1) = Int.negSucc (a + b' + 1) := rfl
        rw [h]
        dsimp only [IntBalance, intPos, intNeg]
        rw [Nat.zero_add, Nat.add_zero]
        rw [Nat.add_assoc a 1 (b' + 1), Nat.add_comm 1 (b' + 1),
          ← Nat.add_assoc a (b' + 1) 1, ← Nat.add_assoc a b' 1]
    | negSucc b =>
      have h : Int.negSucc a - Int.negSucc b = Int.subNatNat (b + 1) (a + 1) := rfl
      rw [h]
      dsimp only [IntBalance, intPos, intNeg]
      rw [Nat.zero_add, Nat.add_zero]
      exact intBalance_subNatNat (b + 1) (a + 1)

private theorem intBalance_mul (x y : Int) :
    IntBalance (x * y)
      (intPos x * intPos y + intNeg x * intNeg y)
      (intPos x * intNeg y + intNeg x * intPos y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      rw [int_ofNat_mul]
      simp only [IntBalance, intPos, intNeg, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    | negSucc b =>
      cases a with
      | zero =>
        have h : Int.ofNat 0 * Int.negSucc b = Int.ofNat 0 := by
          change Int.negOfNat (0 * (b + 1)) = Int.ofNat 0
          rw [Nat.zero_mul]
          rfl
        rw [h]
        simp only [IntBalance, intPos, intNeg, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
      | succ a' =>
        have h : Int.ofNat (a' + 1) * Int.negSucc b =
            Int.negSucc ((a' + 1) * (b + 1) - 1) := by
          change Int.negOfNat ((a' + 1) * (b + 1)) = _
          have hPos : 0 < (a' + 1) * (b + 1) :=
            nat_mul_pos (Nat.zero_lt_succ a') (Nat.zero_lt_succ b)
          cases hM : (a' + 1) * (b + 1) with
          | zero => rw [hM] at hPos; nomatch hPos
          | succ k => rfl
        rw [h]
        have hPos : 0 < (a' + 1) * (b + 1) :=
          nat_mul_pos (Nat.zero_lt_succ a') (Nat.zero_lt_succ b)
        simp only [IntBalance, intPos, intNeg, Nat.mul_zero, Nat.zero_mul, Nat.add_zero,
          Nat.zero_add, nat_sub_add_cancel hPos]
  | negSucc a =>
    cases y with
    | ofNat b =>
      cases b with
      | zero =>
        have h : Int.negSucc a * Int.ofNat 0 = Int.ofNat 0 := by
          change Int.negOfNat ((a + 1) * 0) = Int.ofNat 0
          rw [Nat.mul_zero]
          rfl
        rw [h]
        simp only [IntBalance, intPos, intNeg, Nat.mul_zero, Nat.add_zero]
      | succ b' =>
        have h : Int.negSucc a * Int.ofNat (b' + 1) =
            Int.negSucc ((a + 1) * (b' + 1) - 1) := by
          change Int.negOfNat ((a + 1) * (b' + 1)) = _
          have hPos : 0 < (a + 1) * (b' + 1) :=
            nat_mul_pos (Nat.zero_lt_succ a) (Nat.zero_lt_succ b')
          cases hM : (a + 1) * (b' + 1) with
          | zero => rw [hM] at hPos; nomatch hPos
          | succ k => rfl
        rw [h]
        have hPos : 0 < (a + 1) * (b' + 1) :=
          nat_mul_pos (Nat.zero_lt_succ a) (Nat.zero_lt_succ b')
        simp only [IntBalance, intPos, intNeg, Nat.zero_mul, Nat.mul_zero, Nat.zero_add,
          Nat.add_zero, nat_sub_add_cancel hPos]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := rfl
      rw [h]
      simp only [IntBalance, intPos, intNeg, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]

/-! ### `encodeScalarBits` Ring Homomorphism Laws -/

theorem encodeScalarBits_add (sz : Nat) (x y : Int) :
    encodeScalarBits sz (x + y) =
      Nat.mod (encodeScalarBits sz x + encodeScalarBits sz y) (scalarModulus sz) := by
  let m := scalarModulus sz
  have hm : 0 < m := scalarModulus_pos sz
  symm
  refine eq_intEmodNat_of_mod_add (nat_mod_lt _ hm) ?_
  apply nat_mod_add_cancel_right hm (c := intNeg x + intNeg y)
  have hx := intEmodNat_char x hm
  have hy := intEmodNat_char y hm
  have hBal := intBalance_add x y
  dsimp only [IntBalance] at hBal
  change Nat.mod (Nat.mod (encodeScalarBits sz x + encodeScalarBits sz y) m +
      intNeg (x + y) + (intNeg x + intNeg y)) m =
    Nat.mod (intPos (x + y) + (intNeg x + intNeg y)) m
  rw [Nat.add_assoc, nat_mod_add_mod, ← Nat.add_assoc]
  have hRearr :
      encodeScalarBits sz x + encodeScalarBits sz y + intNeg (x + y) + (intNeg x + intNeg y) =
        (encodeScalarBits sz x + intNeg x) + (encodeScalarBits sz y + intNeg y) +
          intNeg (x + y) := by
    rw [Nat.add_assoc (encodeScalarBits sz x + encodeScalarBits sz y) (intNeg (x + y))
        (intNeg x + intNeg y),
      Nat.add_comm (intNeg (x + y)) (intNeg x + intNeg y),
      ← Nat.add_assoc (encodeScalarBits sz x + encodeScalarBits sz y)
        (intNeg x + intNeg y) (intNeg (x + y)),
      add_four_rearrange]
  rw [hRearr, ← nat_mod_add_mod ((encodeScalarBits sz x + intNeg x) +
      (encodeScalarBits sz y + intNeg y)) (intNeg (x + y)) m,
    ← nat_mod_add_mod (encodeScalarBits sz x + intNeg x)
      (encodeScalarBits sz y + intNeg y) m,
    ← nat_add_mod_mod (Nat.mod (encodeScalarBits sz x + intNeg x) m)
      (encodeScalarBits sz y + intNeg y) m]
  change Nat.mod (Nat.mod (Nat.mod (intEmodNat x m + intNeg x) m +
      Nat.mod (intEmodNat y m + intNeg y) m) m + intNeg (x + y)) m = _
  rw [hx, hy, nat_add_mod_mod, nat_mod_add_mod, Nat.add_assoc, nat_mod_add_mod,
    ← Nat.add_assoc, Nat.add_comm (intPos x + intPos y) (intNeg (x + y)), hBal]

theorem encodeScalarBits_sub (sz : Nat) (x y : Int) :
    encodeScalarBits sz (x - y) =
      Nat.mod (encodeScalarBits sz x + (scalarModulus sz - encodeScalarBits sz y))
        (scalarModulus sz) := by
  let m := scalarModulus sz
  have hm : 0 < m := scalarModulus_pos sz
  have heyLe : encodeScalarBits sz y ≤ m := Nat.le_of_lt (encodeScalarBits_lt sz y)
  symm
  refine eq_intEmodNat_of_mod_add (nat_mod_lt _ hm) ?_
  apply nat_mod_add_cancel_right hm (c := intNeg x + intPos y)
  have hx := intEmodNat_char x hm
  have hy := intEmodNat_char y hm
  have hBal := intBalance_sub x y
  dsimp only [IntBalance] at hBal
  change Nat.mod (Nat.mod (encodeScalarBits sz x + (m - encodeScalarBits sz y)) m +
      intNeg (x - y) + (intNeg x + intPos y)) m =
    Nat.mod (intPos (x - y) + (intNeg x + intPos y)) m
  rw [Nat.add_assoc, nat_mod_add_mod, ← Nat.add_assoc]
  have hPosY :
      Nat.mod (encodeScalarBits sz x + (m - encodeScalarBits sz y) + intNeg (x - y) +
          (intNeg x + intPos y)) m =
        Nat.mod (encodeScalarBits sz x + (m - encodeScalarBits sz y) + intNeg (x - y) +
          (intNeg x + (encodeScalarBits sz y + intNeg y))) m := by
    rw [← nat_add_mod_mod _ (intNeg x + intPos y) m,
      ← nat_add_mod_mod (intNeg x) (intPos y) m,
      ← hy, nat_add_mod_mod,
      ← Nat.add_assoc _ (intNeg x), nat_add_mod_mod, Nat.add_assoc _ (intNeg x)]
    rfl
  rw [hPosY]
  have hRearr :
      encodeScalarBits sz x + (m - encodeScalarBits sz y) + intNeg (x - y) +
          (intNeg x + (encodeScalarBits sz y + intNeg y)) =
        ((encodeScalarBits sz x + intNeg x) + (intNeg y + intNeg (x - y))) +
          ((m - encodeScalarBits sz y) + encodeScalarBits sz y) := by
    rw [Nat.add_assoc (encodeScalarBits sz x) (m - encodeScalarBits sz y) (intNeg (x - y)),
      Nat.add_comm (m - encodeScalarBits sz y) (intNeg (x - y)),
      ← Nat.add_assoc (encodeScalarBits sz x) (intNeg (x - y)) (m - encodeScalarBits sz y),
      Nat.add_assoc (encodeScalarBits sz x + intNeg (x - y)) (m - encodeScalarBits sz y) _,
      Nat.add_comm (intNeg x) (encodeScalarBits sz y + intNeg y),
      Nat.add_assoc (encodeScalarBits sz y) (intNeg y) (intNeg x),
      ← Nat.add_assoc (m - encodeScalarBits sz y) (encodeScalarBits sz y) (intNeg y + intNeg x),
      Nat.add_comm ((m - encodeScalarBits sz y) + encodeScalarBits sz y) (intNeg y + intNeg x),
      ← Nat.add_assoc (encodeScalarBits sz x + intNeg (x - y)) (intNeg y + intNeg x)
        ((m - encodeScalarBits sz y) + encodeScalarBits sz y)]
    exact congrArg (fun z => z + ((m - encodeScalarBits sz y) + encodeScalarBits sz y)) (by
      rw [Nat.add_comm (intNeg y) (intNeg x), add_four_rearrange,
        Nat.add_comm (intNeg (x - y)) (intNeg y)])
  rw [hRearr, nat_sub_add_cancel heyLe, nat_add_mod_self_right,
    ← nat_mod_add_mod (encodeScalarBits sz x + intNeg x) (intNeg y + intNeg (x - y)) m]
  change Nat.mod (Nat.mod (intEmodNat x m + intNeg x) m + (intNeg y + intNeg (x - y))) m = _
  rw [hx, nat_mod_add_mod, ← Nat.add_assoc, Nat.add_comm (intPos x + intNeg y) (intNeg (x - y)),
    hBal]

theorem encodeScalarBits_mul (sz : Nat) (x y : Int) :
    encodeScalarBits sz (x * y) =
      Nat.mod (encodeScalarBits sz x * encodeScalarBits sz y) (scalarModulus sz) := by
  let m := scalarModulus sz
  have hm : 0 < m := scalarModulus_pos sz
  symm
  refine eq_intEmodNat_of_mod_add (nat_mod_lt _ hm) ?_
  apply nat_mod_add_cancel_right hm (c := intPos x * intNeg y + intNeg x * intPos y)
  have hx := intEmodNat_char x hm
  have hy := intEmodNat_char y hm
  have hBal := intBalance_mul x y
  dsimp only [IntBalance] at hBal
  change Nat.mod (Nat.mod (encodeScalarBits sz x * encodeScalarBits sz y) m +
      intNeg (x * y) + (intPos x * intNeg y + intNeg x * intPos y)) m =
    Nat.mod (intPos (x * y) + (intPos x * intNeg y + intNeg x * intPos y)) m
  rw [Nat.add_assoc, nat_mod_add_mod, ← Nat.add_assoc]
  have hCore :
      Nat.mod (encodeScalarBits sz x * encodeScalarBits sz y +
          (intPos x * intNeg y + intNeg x * intPos y)) m =
        Nat.mod (intPos x * intPos y + intNeg x * intNeg y) m := by
    have hL :
        Nat.mod (encodeScalarBits sz x * encodeScalarBits sz y +
            (intPos x * intNeg y + intNeg x * intPos y)) m =
          Nat.mod (encodeScalarBits sz x * encodeScalarBits sz y +
            (encodeScalarBits sz x + intNeg x) * intNeg y +
            intNeg x * (encodeScalarBits sz y + intNeg y)) m := by
      rw [Nat.add_assoc (encodeScalarBits sz x * encodeScalarBits sz y)]
      rw [← nat_add_mod_mod (encodeScalarBits sz x * encodeScalarBits sz y)
          (intPos x * intNeg y + intNeg x * intPos y) m]
      rw [← nat_add_mod_mod (encodeScalarBits sz x * encodeScalarBits sz y)
          ((encodeScalarBits sz x + intNeg x) * intNeg y +
            intNeg x * (encodeScalarBits sz y + intNeg y)) m]
      apply congrArg (fun z => Nat.mod (encodeScalarBits sz x * encodeScalarBits sz y + z) m)
      rw [← nat_mod_add_mod (intPos x * intNeg y),
        ← nat_add_mod_mod (Nat.mod (intPos x * intNeg y) m),
        ← nat_mod_add_mod ((encodeScalarBits sz x + intNeg x) * intNeg y),
        ← nat_add_mod_mod (Nat.mod ((encodeScalarBits sz x + intNeg x) * intNeg y) m)]
      have hT1 : Nat.mod (intPos x * intNeg y) m =
          Nat.mod ((encodeScalarBits sz x + intNeg x) * intNeg y) m := by
        rw [← nat_mul_mod_left_reduce (intPos x) (intNeg y) m,
          ← nat_mul_mod_left_reduce (encodeScalarBits sz x + intNeg x) (intNeg y) m]
        exact congrArg (fun z => Nat.mod (z * intNeg y) m) hx.symm
      have hT2 : Nat.mod (intNeg x * intPos y) m =
          Nat.mod (intNeg x * (encodeScalarBits sz y + intNeg y)) m := by
        rw [← nat_mul_mod_right_reduce (intNeg x) (intPos y) m,
          ← nat_mul_mod_right_reduce (intNeg x) (encodeScalarBits sz y + intNeg y) m]
        exact congrArg (fun z => Nat.mod (intNeg x * z) m) hy.symm
      rw [hT1, hT2]
    have hR :
        Nat.mod ((encodeScalarBits sz x + intNeg x) * (encodeScalarBits sz y + intNeg y) +
            intNeg x * intNeg y) m =
          Nat.mod (intPos x * intPos y + intNeg x * intNeg y) m := by
      rw [← nat_mod_add_mod
          ((encodeScalarBits sz x + intNeg x) * (encodeScalarBits sz y + intNeg y)),
        ← nat_mod_add_mod (intPos x * intPos y)]
      apply congrArg (fun z => Nat.mod (z + intNeg x * intNeg y) m)
      rw [← nat_mul_mod_left_reduce (encodeScalarBits sz x + intNeg x),
        ← nat_mul_mod_right_reduce (Nat.mod (encodeScalarBits sz x + intNeg x) m),
        ← nat_mul_mod_left_reduce (intPos x),
        ← nat_mul_mod_right_reduce (Nat.mod (intPos x) m)]
      change Nat.mod (Nat.mod (intEmodNat x m + intNeg x) m *
        Nat.mod (intEmodNat y m + intNeg y) m) m = _
      rw [hx, hy]
    rw [hL, nat_mul_dist_ident, hR]
  rw [Nat.add_assoc (encodeScalarBits sz x * encodeScalarBits sz y) (intNeg (x * y)),
    Nat.add_comm (intNeg (x * y)) (intPos x * intNeg y + intNeg x * intPos y),
    ← Nat.add_assoc (encodeScalarBits sz x * encodeScalarBits sz y)
      (intPos x * intNeg y + intNeg x * intPos y) (intNeg (x * y)),
    ← nat_mod_add_mod _ (intNeg (x * y)) m, hCore, nat_mod_add_mod,
    Nat.add_comm (intPos x * intPos y + intNeg x * intNeg y) (intNeg (x * y)), hBal]

/-! ### `intEmodNat` & Shift-Amount Bridges -/

theorem intEmodNat_decodeScalar_of_decode_eq {szR b w : Nat} {rs : Bool}
    (hw : w ≠ 0) (hDec : decodeScalar rs ⟨b, szR⟩ = Int.ofNat b) :
    intEmodNat (decodeScalar rs ⟨b, szR⟩) w = Nat.mod b w := by
  rw [hDec, intEmodNat_ofNat hw]

theorem intEmodNat_decodeScalar_of_dvd {szR b w : Nat} (rs : Bool)
    (hszR : szR ≠ 0) (hw : w ≠ 0) (hb : b < scalarModulus szR)
    (hdvd : Nat.mod (scalarModulus szR) w = 0) :
    intEmodNat (decodeScalar rs ⟨b, szR⟩) w = Nat.mod b w := by
  cases rs with
  | false =>
    rw [decodeScalar_unsigned_of_lt hb, intEmodNat_ofNat hw]
  | true =>
    cases Nat.lt_or_ge b (signedHalfModulus szR) with
    | inl hHalf =>
      rw [decodeScalar_signed_of_lt_half hszR hHalf, intEmodNat_ofNat hw]
    | inr hGe =>
      rw [decodeScalar_signed_of_ge_half hszR hGe hb]
      have hwPos : 0 < w := Nat.pos_of_ne_zero hw
      have hSubPos : 0 < scalarModulus szR - b := Nat.sub_pos_of_lt hb
      symm
      refine eq_intEmodNat_of_mod_add (nat_mod_lt b hwPos) ?_
      dsimp only [intPos, intNeg]
      rw [nat_zero_mod, nat_sub_add_cancel hSubPos, nat_mod_add_mod,
        Nat.add_comm b (scalarModulus szR - b), nat_sub_add_cancel (Nat.le_of_lt hb), hdvd]

/-! ### Shift Encoding Identities (Logical & Two's-Complement Arithmetic Right Shift) -/

theorem encodeScalarBits_intShiftLeft (sz : Nat) (isSigned : Bool) (a shift : Nat) :
    encodeScalarBits sz (intShiftLeft (decodeScalar isSigned ⟨a, sz⟩) shift) =
      shiftLeftBits a shift (scalarModulus sz) := by
  unfold intShiftLeft shiftLeftBits
  rw [encodeScalarBits_mul, encodeScalarBits_decodeScalar, encodeScalarBits_ofNat,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
    nat_mul_mod_left_reduce, nat_mul_mod_right_reduce]
  rfl

private theorem nat_div_sub_succ_pow {p q c : Nat}
    (hp : 0 < p) (hc : c < p * q) :
    Nat.div (p * q - c - 1) p + 1 = q - Nat.div c p := by
  have hModLt : Nat.mod c p < p := nat_mod_lt c hp
  have hDivLt : Nat.div c p < q := nat_div_lt_of_lt_mul hc
  have hDivMod : p * Nat.div c p + Nat.mod c p = c := nat_div_add_mod c p
  have hQPos : 0 < q - Nat.div c p := Nat.sub_pos_of_lt hDivLt
  have hSubQ : (q - Nat.div c p - 1) + 1 = q - Nat.div c p := nat_sub_add_cancel hQPos
  have hSubP : (p - 1 - Nat.mod c p) + (Nat.mod c p + 1) = p := by
    have hLe : Nat.mod c p ≤ p - 1 := Nat.le_sub_one_of_lt hModLt
    rw [← Nat.add_assoc, nat_sub_add_cancel hLe, nat_sub_add_cancel hp]
  have hDecomp :
      p * q - c - 1 = (p - 1 - Nat.mod c p) + p * (q - Nat.div c p - 1) := by
    have hSum : ((p - 1 - Nat.mod c p) + p * (q - Nat.div c p - 1)) +
        ((p * Nat.div c p + Nat.mod c p) + 1) = p * q := by
      have hG : ((p - 1 - Nat.mod c p) + p * (q - Nat.div c p - 1)) +
          ((p * Nat.div c p + Nat.mod c p) + 1) =
          ((p - 1 - Nat.mod c p) + (Nat.mod c p + 1)) +
          (p * (q - Nat.div c p - 1) + p * Nat.div c p) := by
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [hG, hSubP, ← Nat.mul_add, Nat.add_comm p,
        ← Nat.mul_succ p (q - Nat.div c p - 1 + Nat.div c p),
        show (q - Nat.div c p - 1 + Nat.div c p).succ =
            (q - Nat.div c p - 1 + 1) + Nat.div c p from by
          change (q - Nat.div c p - 1 + Nat.div c p) + 1 = _
          simp only [Nat.add_comm, Nat.add_left_comm],
        hSubQ, nat_sub_add_cancel (Nat.le_of_lt hDivLt)]
    rw [hDivMod] at hSum
    have h1 := congrArg (fun z => z - (c + 1)) hSum.symm
    rw [Nat.add_sub_cancel, ← Nat.sub_sub] at h1
    exact h1
  rw [hDecomp, nat_add_mul_div_left _ _ hp,
    nat_div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le (p - 1) (Nat.mod c p))
      (Nat.sub_lt hp Nat.zero_lt_one)),
    Nat.zero_add, hSubQ]

theorem encodeScalarBits_intShiftRight_of_lt {sz a shift : Nat} (isSigned : Bool)
    (hsz : sz ≠ 0) (ha : a < scalarModulus sz) (hShift : shift < Nat.mul sz 8) :
    encodeScalarBits sz (intShiftRight (decodeScalar isSigned ⟨a, sz⟩) shift) =
      match isSigned with
      | false => wrapScalarBits (shiftRightUnsignedBits a shift) (scalarModulus sz)
      | true => arithmeticShrBits a sz shift := by
  cases isSigned with
  | false =>
    rw [decodeScalar_unsigned_of_lt ha]
    dsimp only [intShiftRight]
    rw [encodeScalarBits_ofNat, wrapScalarBits_eq_mod]
    rfl
  | true =>
    cases Nat.lt_or_ge a (signedHalfModulus sz) with
    | inl hHalf =>
      rw [decodeScalar_signed_of_lt_half hsz hHalf]
      dsimp only [intShiftRight, arithmeticShrBits]
      rw [wrapScalarBits_of_lt ha, isSignedNegative_eq_false_of_lt_half hHalf,
        encodeScalarBits_ofNat, wrapScalarBits_eq_mod]
      rfl
    | inr hGe =>
      rw [decodeScalar_signed_of_ge_half hsz hGe ha]
      dsimp only [intShiftRight, arithmeticShrBits]
      rw [wrapScalarBits_of_lt ha, isSignedNegative_eq_true_of_ge_half hsz hGe ha]
      dsimp only
      let p := scalarPow2 shift
      let q := scalarPow2 (Nat.sub (Nat.mul sz 8) shift)
      have hPQ : p * q = scalarModulus sz := by
        rw [← scalarPow2_add, Nat.add_comm shift]
        change scalarPow2 ((Nat.mul sz 8 - shift) + shift) = scalarModulus sz
        rw [nat_sub_add_cancel (Nat.le_of_lt hShift), scalarModulus_eq_scalarPow2]
      have haPQ : a < p * q := hPQ.symm ▸ ha
      have hDivEq : Nat.div (scalarModulus sz - a - 1) p + 1 = q - Nat.div a p := by
        rw [← hPQ]
        exact nat_div_sub_succ_pow (scalarPow2_pos shift) haPQ
      have hDivLtQ : Nat.div a p < q := nat_div_lt_of_lt_mul haPQ
      have hQLeM : q ≤ scalarModulus sz := by
        rw [← hPQ]
        have h1 : 1 * q ≤ p * q := Nat.mul_le_mul_right q (scalarPow2_pos shift)
        rw [Nat.one_mul] at h1
        exact h1
      have hKLtM : Nat.div (scalarModulus sz - a - 1) p < scalarModulus sz := by
        have h1 : Nat.div (scalarModulus sz - a - 1) p < q := by
          have hlt : Nat.div (scalarModulus sz - a - 1) p + 1 ≤ q - Nat.div a p :=
            hDivEq ▸ Nat.le_refl _
          exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hlt) (Nat.sub_le q (Nat.div a p))
        exact Nat.lt_of_lt_of_le h1 hQLeM
      rw [encodeScalarBits_negSucc_of_lt hKLtM, hDivEq]
      have hResLt : Nat.div a p + (scalarModulus sz - q) < scalarModulus sz := by
        have h1 : Nat.div a p + (scalarModulus sz - q) < q + (scalarModulus sz - q) :=
          Nat.add_lt_add_right hDivLtQ (scalarModulus sz - q)
        rw [Nat.add_comm q, nat_sub_add_cancel hQLeM] at h1
        exact h1
      change scalarModulus sz - (q - Nat.div a p) =
        wrapScalarBits (Nat.div a p + (scalarModulus sz - q)) (scalarModulus sz)
      rw [wrapScalarBits_of_lt hResLt]
      have hAdd : (Nat.div a p + (scalarModulus sz - q)) + (q - Nat.div a p) =
          scalarModulus sz := by
        rw [Nat.add_assoc, Nat.add_comm (scalarModulus sz - q) (q - Nat.div a p),
          ← Nat.add_assoc (Nat.div a p) (q - Nat.div a p) (scalarModulus sz - q),
          Nat.add_comm (Nat.div a p) (q - Nat.div a p),
          nat_sub_add_cancel (Nat.le_of_lt hDivLtQ),
          Nat.add_comm q, nat_sub_add_cancel hQLeM]
      have hSub := congrArg (fun z => z - (q - Nat.div a p)) hAdd
      rw [Nat.add_sub_cancel] at hSub
      exact hSub.symm

theorem arithmeticShrBits_wrapScalarBits (a sz shift : Nat) :
    arithmeticShrBits (wrapScalarBits a (scalarModulus sz)) sz shift =
      arithmeticShrBits a sz shift := by
  unfold arithmeticShrBits
  dsimp only
  rw [wrapScalarBits_idem]

theorem encodeScalarBits_intShiftRight_signed {sz a shift : Nat}
    (hsz : sz ≠ 0) (hShift : shift < Nat.mul sz 8) :
    encodeScalarBits sz (intShiftRight (decodeScalar true ⟨a, sz⟩) shift) =
      arithmeticShrBits a sz shift := by
  rw [← decodeScalar_wrapScalarBits true sz a, ← arithmeticShrBits_wrapScalarBits a sz shift]
  exact encodeScalarBits_intShiftRight_of_lt true hsz (wrapScalarBits_lt a (scalarModulus_pos sz))
    hShift

theorem encodeScalarBits_neg (sz : Nat) (x : Int) :
    encodeScalarBits sz (-x) =
      Nat.mod (scalarModulus sz - encodeScalarBits sz x) (scalarModulus sz) := by
  have hZero : Int.ofNat 0 - x = -x := by
    cases x with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k => rfl
    | negSucc k =>
      exact congrArg Int.ofNat (Nat.zero_add (k + 1))
  rw [← hZero, encodeScalarBits_sub, encodeScalarBits_ofNat, nat_zero_mod, Nat.zero_add]

/-! ## 3. Width- and Signedness-Parametric `evalScalarBinOp` Closed Forms -/

/-- Width- and signedness-parametric wrapping `.add` in terms of `decodeScalar`
and `encodeScalarBits`. -/
theorem evalScalarBinOp_add_eq {sz a b : Nat} (isSigned : Bool) (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .add ⟨a, sz⟩ ⟨b, sz⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits sz
        (decodeScalar isSigned ⟨a, sz⟩ + decodeScalar isSigned ⟨b, sz⟩), sz⟩)
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  apply congrArg (fun v => RvalueEvalResult.ok v locals mem)
  apply congrArg (fun sc => Value.scalar sc)
  apply congrArg (fun bits => ScalarInt.mk bits sz)
  rw [encodeScalarBits_add, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
    nat_mod_add_mod, nat_add_mod_mod]
  rfl

/-- Width- and signedness-parametric wrapping `.sub` in terms of `decodeScalar`
and `encodeScalarBits`. -/
theorem evalScalarBinOp_sub_eq {sz a b : Nat} (isSigned : Bool) (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .sub ⟨a, sz⟩ ⟨b, sz⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits sz
        (decodeScalar isSigned ⟨a, sz⟩ - decodeScalar isSigned ⟨b, sz⟩), sz⟩)
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [encodeScalarBits_sub, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar]
  let m := scalarModulus sz
  have hm : 0 < m := scalarModulus_pos sz
  have hbm : Nat.mod b m ≤ m := Nat.le_of_lt (nat_mod_lt b hm)
  cases hBle : Nat.ble b a with
  | true =>
    dsimp only
    apply congrArg (fun v => RvalueEvalResult.ok v locals mem)
    apply congrArg Value.scalar
    apply congrArg (fun bits => ScalarInt.mk bits sz)
    have hba : b ≤ a := Nat.le_of_ble_eq_true hBle
    rw [wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod]
    apply nat_mod_add_cancel_right hm (c := b)
    change Nat.mod ((a - b) + b) m =
      Nat.mod (Nat.mod a m + (m - Nat.mod b m) + b) m
    rw [nat_sub_add_cancel hba,
      ← nat_add_mod_mod (Nat.mod a m + (m - Nat.mod b m)) b m,
      nat_mod_sub_add_cancel hbm, nat_mod_mod]
  | false =>
    dsimp only
    apply congrArg (fun v => RvalueEvalResult.ok v locals mem)
    apply congrArg Value.scalar
    apply congrArg (fun bits => ScalarInt.mk bits sz)
    rw [wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod]
    have hEq : m + Nat.mod a m - Nat.mod b m = Nat.mod a m + (m - Nat.mod b m) := by
      rw [Nat.add_comm m (Nat.mod a m), Nat.add_sub_assoc hbm]
    exact congrArg (fun z => Nat.mod z m) hEq

/-- Width- and signedness-parametric wrapping `.mul` in terms of `decodeScalar`
and `encodeScalarBits`. -/
theorem evalScalarBinOp_mul_eq {sz a b : Nat} (isSigned : Bool) (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mul ⟨a, sz⟩ ⟨b, sz⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits sz
        (decodeScalar isSigned ⟨a, sz⟩ * decodeScalar isSigned ⟨b, sz⟩), sz⟩)
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  apply congrArg (fun v => RvalueEvalResult.ok v locals mem)
  apply congrArg Value.scalar
  apply congrArg (fun bits => ScalarInt.mk bits sz)
  rw [encodeScalarBits_mul, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
    nat_mul_mod_left_reduce, nat_mul_mod_right_reduce]
  rfl

/-- Width- and signedness-parametric `.shl` in terms of `decodeScalar`,
`intShiftLeft`, and `encodeScalarBits`. `evalScalarBinOp` reduces the raw bits
`b` of the shift amount modulo the bit width `8 * szL`, whatever the width and
signedness of the shift-amount operand, so the equation needs no hypothesis on
`b`. -/
theorem evalScalarBinOp_shl_eq {szL szR a b : Nat} (isSigned : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftLeft (decodeScalar isSigned ⟨a, szL⟩) (Nat.mod b (Nat.mul szL 8))), szL⟩)
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [encodeScalarBits_intShiftLeft]

/-- `.shl` with the shift amount read through `decodeScalar`, as Rust defines it
(`RHS.rem_euclid(LHS::BITS)`): valid whenever the Euclidean remainder of the
decoded shift amount modulo `8 * szL` is `Nat.mod b (8 * szL)`
(`intEmodNat_decodeScalar_of_decode_eq`, `intEmodNat_decodeScalar_of_dvd`). -/
theorem evalScalarBinOp_shl_decode_eq {szL szR a b : Nat} (isSigned rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hShift : intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8) =
      Nat.mod b (Nat.mul szL 8))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftLeft (decodeScalar isSigned ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem := by
  rw [hShift]
  exact evalScalarBinOp_shl_eq isSigned hszL hszR locals mem

/-- `evalScalarBinOp_shl_decode_eq` for any in-range shift amount (negative
signed amounts included) whose modulus is divisible by `8 * szL`. -/
theorem evalScalarBinOp_shl_decode_eq_of_dvd {szL szR a b : Nat} (isSigned rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (hb : b < scalarModulus szR)
    (hdvd : Nat.mod (scalarModulus szR) (Nat.mul szL 8) = 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftLeft (decodeScalar isSigned ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shl_decode_eq isSigned rs hszL hszR
    (intEmodNat_decodeScalar_of_dvd rs hszR (bitWidth_ne_zero hszL) hb hdvd)
    locals mem

/-- `evalScalarBinOp_shl_decode_eq` for the standard Rust widths
(`szL ∈ {1, 2, 4, 8, 16}`) and any in-range shift amount of nonzero width. -/
theorem evalScalarBinOp_shl_decode_eq_std {szL szR a b : Nat} (isSigned rs : Bool)
    (hStd : szL = 1 ∨ szL = 2 ∨ szL = 4 ∨ szL = 8 ∨ szL = 16)
    (hszR : szR ≠ 0) (hb : b < scalarModulus szR)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftLeft (decodeScalar isSigned ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shl_decode_eq_of_dvd isSigned rs (stdWidth_ne_zero hStd) hszR hb
    (scalarModulus_mod_bitWidth_std hszR hStd) locals mem

/-- Width- and signedness-parametric `.shr` (logical when `isSigned = false`,
arithmetic two's-complement when `isSigned = true`) in terms of `decodeScalar`,
`intShiftRight`, and `encodeScalarBits`. As for `.shl`, the shift amount is the
raw `Nat.mod b (8 * szL)` for every shift-amount operand; `a` must be in range
because the unsigned shift does not canonicalize its left operand first. -/
theorem evalScalarBinOp_shr_eq {szL szR a b : Nat} (isSigned : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (ha : a < scalarModulus szL)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftRight (decodeScalar isSigned ⟨a, szL⟩) (Nat.mod b (Nat.mul szL 8))), szL⟩)
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [encodeScalarBits_intShiftRight_of_lt isSigned hszL ha
    (nat_mod_lt b (Nat.pos_of_ne_zero (bitWidth_ne_zero hszL)))]
  rfl

/-- `.shr` with the shift amount read through `decodeScalar`
(`RHS.rem_euclid(LHS::BITS)`); see `evalScalarBinOp_shl_decode_eq`. -/
theorem evalScalarBinOp_shr_decode_eq {szL szR a b : Nat} (isSigned rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (ha : a < scalarModulus szL)
    (hShift : intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8) =
      Nat.mod b (Nat.mul szL 8))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftRight (decodeScalar isSigned ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem := by
  rw [hShift]
  exact evalScalarBinOp_shr_eq isSigned hszL hszR ha locals mem

/-- `evalScalarBinOp_shr_decode_eq` for any in-range shift amount (negative
signed amounts included) whose modulus is divisible by `8 * szL`. -/
theorem evalScalarBinOp_shr_decode_eq_of_dvd {szL szR a b : Nat} (isSigned rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (ha : a < scalarModulus szL)
    (hb : b < scalarModulus szR)
    (hdvd : Nat.mod (scalarModulus szR) (Nat.mul szL 8) = 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftRight (decodeScalar isSigned ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shr_decode_eq isSigned rs hszL hszR ha
    (intEmodNat_decodeScalar_of_dvd rs hszR (bitWidth_ne_zero hszL) hb hdvd)
    locals mem

/-- `evalScalarBinOp_shr_decode_eq` for the standard Rust widths
(`szL ∈ {1, 2, 4, 8, 16}`) and any in-range shift amount of nonzero width. -/
theorem evalScalarBinOp_shr_decode_eq_std {szL szR a b : Nat} (isSigned rs : Bool)
    (hStd : szL = 1 ∨ szL = 2 ∨ szL = 4 ∨ szL = 8 ∨ szL = 16)
    (hszR : szR ≠ 0) (ha : a < scalarModulus szL) (hb : b < scalarModulus szR)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftRight (decodeScalar isSigned ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shr_decode_eq_of_dvd isSigned rs (stdWidth_ne_zero hStd) hszR ha hb
    (scalarModulus_mod_bitWidth_std hszR hStd) locals mem

/-! ### Signed Specializations via `decodeScalar` -/

theorem evalScalarBinOp_add_signed_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .add ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩), sz⟩)
        locals mem :=
  evalScalarBinOp_add_eq true hsz locals mem

theorem evalScalarBinOp_sub_signed_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .sub ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩), sz⟩)
        locals mem :=
  evalScalarBinOp_sub_eq true hsz locals mem

theorem evalScalarBinOp_mul_signed_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mul ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩), sz⟩)
        locals mem :=
  evalScalarBinOp_mul_eq true hsz locals mem

theorem evalScalarBinOp_shl_signed_eq {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftLeft (decodeScalar true ⟨a, szL⟩) (Nat.mod b (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shl_eq true hszL hszR locals mem

/-- Signed `.shl` with the shift amount read through `decodeScalar`
(`RHS.rem_euclid(LHS::BITS)`), needing no range bound on `a`. -/
theorem evalScalarBinOp_shl_signed_decode_eq {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hShift : intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8) =
      Nat.mod b (Nat.mul szL 8))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftLeft (decodeScalar true ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shl_decode_eq true rs hszL hszR hShift locals mem

/-- `evalScalarBinOp_shl_signed_decode_eq` for any in-range shift amount
(negative signed amounts included) whose modulus is divisible by `8 * szL`. -/
theorem evalScalarBinOp_shl_signed_decode_eq_of_dvd {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (hb : b < scalarModulus szR)
    (hdvd : Nat.mod (scalarModulus szR) (Nat.mul szL 8) = 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftLeft (decodeScalar true ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shl_decode_eq_of_dvd true rs hszL hszR hb hdvd locals mem

/-- `evalScalarBinOp_shl_signed_decode_eq` for standard Rust widths
(`szL ∈ {1, 2, 4, 8, 16}`), needing no range bound on `a`. -/
theorem evalScalarBinOp_shl_signed_decode_eq_std {szL szR a b : Nat} (rs : Bool)
    (hStd : szL = 1 ∨ szL = 2 ∨ szL = 4 ∨ szL = 8 ∨ szL = 16)
    (hszR : szR ≠ 0) (hb : b < scalarModulus szR)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftLeft (decodeScalar true ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shl_decode_eq_std true rs hStd hszR hb locals mem

/-- Signed arithmetic `.shr` in terms of `decodeScalar`, `intShiftRight`, and
`encodeScalarBits`. Unlike unsigned logical `.shr`, `arithmeticShrBits`
canonicalizes `a` via `wrapScalarBits` first, so no range bound on `a` is
required. -/
theorem evalScalarBinOp_shr_signed_eq {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftRight (decodeScalar true ⟨a, szL⟩) (Nat.mod b (Nat.mul szL 8))), szL⟩)
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [encodeScalarBits_intShiftRight_signed hszL
    (nat_mod_lt b (Nat.pos_of_ne_zero (bitWidth_ne_zero hszL)))]

/-- Signed arithmetic `.shr` with the shift amount read through `decodeScalar`
(`RHS.rem_euclid(LHS::BITS)`), needing no range bound on `a`. -/
theorem evalScalarBinOp_shr_signed_decode_eq {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hShift : intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8) =
      Nat.mod b (Nat.mul szL 8))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftRight (decodeScalar true ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem := by
  rw [hShift]
  exact evalScalarBinOp_shr_signed_eq hszL hszR locals mem

/-- `evalScalarBinOp_shr_signed_decode_eq` for any in-range shift amount
(negative signed amounts included) whose modulus is divisible by `8 * szL`. -/
theorem evalScalarBinOp_shr_signed_decode_eq_of_dvd {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (hb : b < scalarModulus szR)
    (hdvd : Nat.mod (scalarModulus szR) (Nat.mul szL 8) = 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftRight (decodeScalar true ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shr_signed_decode_eq rs hszL hszR
    (intEmodNat_decodeScalar_of_dvd rs hszR (bitWidth_ne_zero hszL) hb hdvd)
    locals mem

/-- `evalScalarBinOp_shr_signed_decode_eq` for standard Rust widths
(`szL ∈ {1, 2, 4, 8, 16}`), needing no range bound on `a`. -/
theorem evalScalarBinOp_shr_signed_decode_eq_std {szL szR a b : Nat} (rs : Bool)
    (hStd : szL = 1 ∨ szL = 2 ∨ szL = 4 ∨ szL = 8 ∨ szL = 16)
    (hszR : szR ≠ 0) (hb : b < scalarModulus szR)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftRight (decodeScalar true ⟨a, szL⟩)
          (intEmodNat (decodeScalar rs ⟨b, szR⟩) (Nat.mul szL 8))), szL⟩)
        locals mem :=
  evalScalarBinOp_shr_signed_decode_eq_of_dvd rs (stdWidth_ne_zero hStd) hszR hb
    (scalarModulus_mod_bitWidth_std hszR hStd) locals mem

/-! ## 4. Unsigned Closed Forms & Signed Shift-Amount Lemmas (`#4521`) -/

/-- Width-parametric unsigned wrapping `.add` closed form (abstract `scalarModulus sz`). -/
theorem evalScalarBinOp_add_unsigned_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .add ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (a + b) (scalarModulus sz), sz⟩) locals mem := by
  rw [evalScalarBinOp_add_eq false hsz, decodeScalar_unsigned_of_lt ha,
    decodeScalar_unsigned_of_lt hb, int_ofNat_add, encodeScalarBits_ofNat]

/-- Width-parametric unsigned wrapping `.sub` closed form across all nonzero
widths (including `u128` without unfolding `2^128`): `a - b` wraps to
`(a + (M - b)) mod M` with `M = scalarModulus sz`. -/
theorem evalScalarBinOp_sub_unsigned_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .sub ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (a + (scalarModulus sz - b)) (scalarModulus sz), sz⟩)
        locals mem := by
  rw [evalScalarBinOp_sub_eq false hsz, decodeScalar_unsigned_of_lt ha,
    decodeScalar_unsigned_of_lt hb, encodeScalarBits_sub,
    encodeScalarBits_ofNat, encodeScalarBits_ofNat,
    nat_mod_eq_of_lt ha, nat_mod_eq_of_lt hb]

/-- Width-parametric unsigned wrapping `.mul` closed form (abstract `scalarModulus sz`). -/
theorem evalScalarBinOp_mul_unsigned_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mul ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (a * b) (scalarModulus sz), sz⟩) locals mem := by
  rw [evalScalarBinOp_mul_eq false hsz, decodeScalar_unsigned_of_lt ha,
    decodeScalar_unsigned_of_lt hb, int_ofNat_mul, encodeScalarBits_ofNat]

/-- Closed form of `.shl` on raw bits, for every width and signedness of both
operands: `evalScalarBinOp` shifts `a` by `Nat.mod b (8 * szL)` and wraps,
reading neither the signedness of `a` nor the width or signedness of the shift
amount. The `_of_decode_eq` and `_signed_rhs_eq` forms below are instances. -/
theorem evalScalarBinOp_shl_bits_eq {szL szR a b : Nat} (isSigned : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a (Nat.mod b (Nat.mul szL 8)))
        (scalarModulus szL), szL⟩) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [shiftLeftBits_eq_nat_shiftLeft]

/-- Closed form of logical `.shr` for an in-range unsigned left operand and
every shift-amount operand, of any width and signedness. -/
theorem evalScalarBinOp_shr_unsigned_bits_eq {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (h₁ : a < scalarModulus szL)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.shiftRight a (Nat.mod b (Nat.mul szL 8)), szL⟩)
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [wrapScalarBits_of_lt (shiftRightUnsignedBits_lt h₁),
    shiftRightUnsignedBits_eq_nat_shiftRight]

/-- Arithmetic `.shr` of a non-negative signed left operand
(`a < signedHalfModulus szL`) is the logical shift, for every shift-amount
operand. -/
theorem evalScalarBinOp_shr_signed_of_lt_half {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (ha : a < signedHalfModulus szL)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨Nat.shiftRight a (Nat.mod b (Nat.mul szL 8)), szL⟩)
        locals mem := by
  have haM : a < scalarModulus szL :=
    Nat.lt_trans ha (signedHalfModulus_lt_modulus hszL)
  rw [evalScalarBinOp_shr_eq true hszL hszR haM, decodeScalar_signed_of_lt_half hszL ha]
  dsimp only [intShiftRight]
  rw [encodeScalarBits_ofNat, scalarPow2_eq_nat_pow, ← nat_shiftRight_eq_div_pow,
    nat_mod_eq_of_lt (by
      rw [nat_shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (nat_div_le_self a _) haM)]

/-- Arithmetic `.shr` of a negative signed left operand
(`signedHalfModulus szL ≤ a`), as a closed `Nat` form over the abstract modulus
`M = scalarModulus szL`: with `s = Nat.mod b (8 * szL)`, the result is
`M - ((M - a - 1) / 2 ^ s + 1)`, the encoding of `floor (-(M - a) / 2 ^ s)`. -/
theorem evalScalarBinOp_shr_signed_of_ge_half {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hGe : signedHalfModulus szL ≤ a) (hLt : a < scalarModulus szL)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨scalarModulus szL -
        (Nat.div (scalarModulus szL - a - 1) (scalarPow2 (Nat.mod b (Nat.mul szL 8))) + 1),
        szL⟩) locals mem := by
  have hK : Nat.div (scalarModulus szL - a - 1) (scalarPow2 (Nat.mod b (Nat.mul szL 8))) <
      scalarModulus szL :=
    Nat.lt_of_le_of_lt (nat_div_le_self _ _)
      (Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.sub_le _ a) 1)
        (Nat.sub_lt (scalarModulus_pos szL) Nat.zero_lt_one))
  rw [evalScalarBinOp_shr_eq true hszL hszR hLt, decodeScalar_signed_of_ge_half hszL hGe hLt]
  dsimp only [intShiftRight]
  rw [encodeScalarBits_negSucc_of_lt hK]

/-- Width-parametric unsigned wrapping `.shl` closed form for ANY shift-amount
operand (signed or unsigned) that decodes to `Int.ofNat b` (`#4521`). -/
theorem evalScalarBinOp_shl_unsigned_of_decode_eq {szL szR a b : Nat} (_rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (_h₁ : a < scalarModulus szL)
    (_h₂ : decodeScalar _rs ⟨b, szR⟩ = Int.ofNat b)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a (Nat.mod b (Nat.mul szL 8)))
        (scalarModulus szL), szL⟩) locals mem :=
  evalScalarBinOp_shl_bits_eq false hszL hszR locals mem

/-- Width-parametric unsigned wrapping `.shl` closed form when both operands
are unsigned (`#4453` / `#4521`). -/
theorem evalScalarBinOp_shl_unsigned_eq {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (h₁ : a < scalarModulus szL) (h₂ : b < scalarModulus szR)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a (Nat.mod b (Nat.mul szL 8)))
        (scalarModulus szL), szL⟩) locals mem :=
  evalScalarBinOp_shl_unsigned_of_decode_eq false hszL hszR h₁
    (decodeScalar_unsigned_of_lt h₂) locals mem

/-- Width-parametric unsigned wrapping `.shl` closed form for a non-negative
signed shift amount (`b < signedHalfModulus szR`), such as an untyped Rust
`i32` literal in `x << 4` (`#4521`). -/
theorem evalScalarBinOp_shl_unsigned_signed_rhs_eq {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (h₁ : a < scalarModulus szL) (h₂ : b < signedHalfModulus szR)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a (Nat.mod b (Nat.mul szL 8)))
        (scalarModulus szL), szL⟩) locals mem :=
  evalScalarBinOp_shl_unsigned_of_decode_eq true hszL hszR h₁
    (decodeScalar_signed_of_lt_half hszR h₂) locals mem

/-- Width-parametric unsigned logical `.shr` closed form for ANY shift-amount
operand (signed or unsigned) that decodes to `Int.ofNat b` (`#4521`). -/
theorem evalScalarBinOp_shr_unsigned_of_decode_eq {szL szR a b : Nat} (_rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (h₁ : a < scalarModulus szL)
    (_h₂ : decodeScalar _rs ⟨b, szR⟩ = Int.ofNat b)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.shiftRight a (Nat.mod b (Nat.mul szL 8)), szL⟩)
        locals mem :=
  evalScalarBinOp_shr_unsigned_bits_eq hszL hszR h₁ locals mem

/-- Width-parametric unsigned logical `.shr` closed form when both operands are
unsigned (`#4453` / `#4521`). -/
theorem evalScalarBinOp_shr_unsigned_eq {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (h₁ : a < scalarModulus szL) (h₂ : b < scalarModulus szR)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.shiftRight a (Nat.mod b (Nat.mul szL 8)), szL⟩)
        locals mem :=
  evalScalarBinOp_shr_unsigned_of_decode_eq false hszL hszR h₁
    (decodeScalar_unsigned_of_lt h₂) locals mem

/-- Width-parametric unsigned logical `.shr` closed form for a non-negative
signed shift amount (`b < signedHalfModulus szR`), such as an untyped Rust
`i32` literal in `b >> 4` (`#4521`). -/
theorem evalScalarBinOp_shr_unsigned_signed_rhs_eq {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (h₁ : a < scalarModulus szL) (h₂ : b < signedHalfModulus szR)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.shiftRight a (Nat.mod b (Nat.mul szL 8)), szL⟩)
        locals mem :=
  evalScalarBinOp_shr_unsigned_of_decode_eq true hszL hszR h₁
    (decodeScalar_signed_of_lt_half hszR h₂) locals mem

/-- Variant of `evalScalarBinOp_shl_unsigned_of_decode_eq` accepting an
arbitrary target natural `k` when `b < scalarModulus szR` and
`decodeScalar rs ⟨b, szR⟩ = Int.ofNat k`. -/
theorem evalScalarBinOp_shl_unsigned_of_decode_eq_nat {szL szR a b k : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (h₁ : a < scalarModulus szL) (hb : b < scalarModulus szR)
    (h₂ : decodeScalar rs ⟨b, szR⟩ = Int.ofNat k)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shl ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a (Nat.mod k (Nat.mul szL 8)))
        (scalarModulus szL), szL⟩) locals mem := by
  have hbk : b = k := eq_of_decodeScalar_eq_ofNat hszR hb h₂
  subst hbk
  exact evalScalarBinOp_shl_unsigned_of_decode_eq rs hszL hszR h₁ h₂ locals mem

/-- Variant of `evalScalarBinOp_shr_unsigned_of_decode_eq` accepting an
arbitrary target natural `k` when `b < scalarModulus szR` and
`decodeScalar rs ⟨b, szR⟩ = Int.ofNat k`. -/
theorem evalScalarBinOp_shr_unsigned_of_decode_eq_nat {szL szR a b k : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (h₁ : a < scalarModulus szL) (hb : b < scalarModulus szR)
    (h₂ : decodeScalar rs ⟨b, szR⟩ = Int.ofNat k)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.shiftRight a (Nat.mod k (Nat.mul szL 8)), szL⟩)
        locals mem := by
  have hbk : b = k := eq_of_decodeScalar_eq_ofNat hszR hb h₂
  subst hbk
  exact evalScalarBinOp_shr_unsigned_of_decode_eq rs hszL hszR h₁ h₂ locals mem

/-! ## 5. Unchecked Unsigned Closed Forms (`evalScalarBinOp` & `evalUnchecked*`) -/

/-- Unsigned `evalScalarBinOp .addUnchecked` without overflow across all nonzero widths. -/
theorem evalScalarBinOp_addUnchecked_unsigned_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (h : a + b < scalarModulus sz)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .addUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.scalar ⟨a + b, sz⟩) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  change (match Nat.ble (scalarModulus sz) (a + b) with
    | true => RvalueEvalResult.ub
    | false => RvalueEvalResult.ok (.scalar ⟨a + b, sz⟩) locals mem) = _
  rw [(nat_ble_false_iff (scalarModulus sz) (a + b)).mpr h]

/-- Unsigned `evalScalarBinOp .subUnchecked` without underflow across all nonzero widths. -/
theorem evalScalarBinOp_subUnchecked_unsigned_of_le {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (h : b ≤ a)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.scalar ⟨a - b, sz⟩) locals mem := by
  have hDiffLt : a - b < scalarModulus sz := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [Nat.ble_eq_true_of_le h]
  dsimp only
  change (match Nat.ble (scalarModulus sz) (a - b) with
    | true => RvalueEvalResult.ub
    | false => RvalueEvalResult.ok (.scalar ⟨a - b, sz⟩) locals mem) = _
  rw [(nat_ble_false_iff (scalarModulus sz) (a - b)).mpr hDiffLt]

/-- Unsigned `evalScalarBinOp .mulUnchecked` without overflow across all nonzero widths. -/
theorem evalScalarBinOp_mulUnchecked_unsigned_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (h : a * b < scalarModulus sz)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.scalar ⟨a * b, sz⟩) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  change (match Nat.ble (scalarModulus sz) (a * b) with
    | true => RvalueEvalResult.ub
    | false => RvalueEvalResult.ok (.scalar ⟨a * b, sz⟩) locals mem) = _
  rw [(nat_ble_false_iff (scalarModulus sz) (a * b)).mpr h]

/-- Unsigned `evalScalarBinOp .shlUnchecked` when `b < 8 * szL`. -/
theorem evalScalarBinOp_shlUnchecked_unsigned_of_lt {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (hb : b < Nat.mul szL 8)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shlUnchecked ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a b) (scalarModulus szL), szL⟩)
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [(nat_ble_false_iff (Nat.mul szL 8) b).mpr hb, shiftLeftBits_eq_nat_shiftLeft]

/-- Unsigned `evalScalarBinOp .shrUnchecked` when `a < scalarModulus szL` and `b < 8 * szL`. -/
theorem evalScalarBinOp_shrUnchecked_unsigned_of_lt {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (ha : a < scalarModulus szL) (hb : b < Nat.mul szL 8)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shrUnchecked ⟨a, szL⟩ ⟨b, szR⟩ locals mem false =
      .ok (.scalar ⟨Nat.shiftRight a b, szL⟩) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [(nat_ble_false_iff (Nat.mul szL 8) b).mpr hb,
    wrapScalarBits_of_lt (shiftRightUnsignedBits_lt ha),
    shiftRightUnsignedBits_eq_nat_shiftRight]

/-! ### Intrinsic `evalUnchecked{Add,Sub,Mul,Shl,Shr}` Closed Forms -/

/-- Unsigned `evalUncheckedAdd` without overflow across all nonzero widths. -/
theorem evalUncheckedAdd_unsigned_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (h : a + b < scalarModulus sz) :
    evalUncheckedAdd ⟨a, sz⟩ ⟨b, sz⟩ false = some ⟨a + b, sz⟩ := by
  have ha : a < scalarModulus sz := Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
  have hb : b < scalarModulus sz := Nat.lt_of_le_of_lt (Nat.le_add_left b a) h
  unfold evalUncheckedAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb]
  change (match Nat.ble (scalarModulus sz) (a + b) with
    | true => none | false => some (ScalarInt.mk (a + b) sz)) = _
  rw [(nat_ble_false_iff (scalarModulus sz) (a + b)).mpr h]

/-- Unsigned `evalUncheckedSub` without underflow across all nonzero widths. -/
theorem evalUncheckedSub_unsigned_of_le {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (h : b ≤ a) :
    evalUncheckedSub ⟨a, sz⟩ ⟨b, sz⟩ false = some ⟨a - b, sz⟩ := by
  have hb : b < scalarModulus sz := Nat.lt_of_le_of_lt h ha
  have hDiffLt : a - b < scalarModulus sz := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  unfold evalUncheckedSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb, Nat.ble_eq_true_of_le h]
  change (match Nat.ble (scalarModulus sz) (a - b) with
    | true => none | false => some (ScalarInt.mk (a - b) sz)) = _
  rw [(nat_ble_false_iff (scalarModulus sz) (a - b)).mpr hDiffLt]

/-- Unsigned `evalUncheckedMul` without overflow across all nonzero widths. -/
theorem evalUncheckedMul_unsigned_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz)
    (h : a * b < scalarModulus sz) :
    evalUncheckedMul ⟨a, sz⟩ ⟨b, sz⟩ false = some ⟨a * b, sz⟩ := by
  unfold evalUncheckedMul
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb]
  change (match Nat.ble (scalarModulus sz) (a * b) with
    | true => none | false => some (ScalarInt.mk (a * b) sz)) = _
  rw [(nat_ble_false_iff (scalarModulus sz) (a * b)).mpr h]

/-- Unsigned `evalUncheckedShl` for any shift-amount operand (signed or
unsigned) decoding to `Int.ofNat b` with `b < 8 * szL`. -/
theorem evalUncheckedShl_unsigned_of_decode_eq {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (ha : a < scalarModulus szL) (hb : b < Nat.mul szL 8)
    (hDec : decodeScalar rs ⟨b, szR⟩ = Int.ofNat b) :
    evalUncheckedShl ⟨a, szL⟩ ⟨b, szR⟩ rs =
      some ⟨Nat.mod (Nat.shiftLeft a b) (scalarModulus szL), szL⟩ := by
  have hbM : b < scalarModulus szR := decodeScalar_eq_ofNat_implies_lt hszR hDec
  have hNeg : Bool.and rs (isSignedNegative b szR) = false := by
    cases rs with
    | false => rfl
    | true =>
      have hHalf : b < signedHalfModulus szR :=
        decodeScalar_signed_eq_ofNat_implies_lt_half hszR hDec
      rw [isSignedNegative_eq_false_of_lt_half hHalf]
      rfl
  unfold evalUncheckedShl
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hbM, hNeg,
    (nat_ble_false_iff (Nat.mul szL 8) b).mpr hb, shiftLeftBits_eq_nat_shiftLeft]
  rfl

/-- Unsigned `evalUncheckedShl` with an unsigned shift amount `b < 8 * szL`. -/
theorem evalUncheckedShl_unsigned_of_lt {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (ha : a < scalarModulus szL) (hbM : b < scalarModulus szR) (hb : b < Nat.mul szL 8) :
    evalUncheckedShl ⟨a, szL⟩ ⟨b, szR⟩ false =
      some ⟨Nat.mod (Nat.shiftLeft a b) (scalarModulus szL), szL⟩ :=
  evalUncheckedShl_unsigned_of_decode_eq false hszL hszR ha hb
    (decodeScalar_unsigned_of_lt hbM)

/-- Unsigned `evalUncheckedShl` with a non-negative signed shift amount
(`b < signedHalfModulus szR` and `b < 8 * szL`, e.g. `i32` literal `4`). -/
theorem evalUncheckedShl_unsigned_signed_rhs_of_lt {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (ha : a < scalarModulus szL) (hbHalf : b < signedHalfModulus szR)
    (hb : b < Nat.mul szL 8) :
    evalUncheckedShl ⟨a, szL⟩ ⟨b, szR⟩ true =
      some ⟨Nat.mod (Nat.shiftLeft a b) (scalarModulus szL), szL⟩ :=
  evalUncheckedShl_unsigned_of_decode_eq true hszL hszR ha hb
    (decodeScalar_signed_of_lt_half hszR hbHalf)

/-- Unsigned `evalUncheckedShr` for any shift-amount operand (signed or
unsigned) decoding to `Int.ofNat b` with `b < 8 * szL`. -/
theorem evalUncheckedShr_unsigned_of_decode_eq {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (ha : a < scalarModulus szL) (hb : b < Nat.mul szL 8)
    (hDec : decodeScalar rs ⟨b, szR⟩ = Int.ofNat b) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ false rs =
      some ⟨Nat.shiftRight a b, szL⟩ := by
  have hbM : b < scalarModulus szR := decodeScalar_eq_ofNat_implies_lt hszR hDec
  have hNeg : Bool.and rs (isSignedNegative b szR) = false := by
    cases rs with
    | false => rfl
    | true =>
      have hHalf : b < signedHalfModulus szR :=
        decodeScalar_signed_eq_ofNat_implies_lt_half hszR hDec
      rw [isSignedNegative_eq_false_of_lt_half hHalf]
      rfl
  unfold evalUncheckedShr
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hbM, hNeg,
    (nat_ble_false_iff (Nat.mul szL 8) b).mpr hb,
    wrapScalarBits_of_lt (shiftRightUnsignedBits_lt ha),
    shiftRightUnsignedBits_eq_nat_shiftRight]
  rfl

/-- Unsigned `evalUncheckedShr` with an unsigned shift amount `b < 8 * szL`. -/
theorem evalUncheckedShr_unsigned_of_lt {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (ha : a < scalarModulus szL) (hbM : b < scalarModulus szR) (hb : b < Nat.mul szL 8) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ false false =
      some ⟨Nat.shiftRight a b, szL⟩ :=
  evalUncheckedShr_unsigned_of_decode_eq false hszL hszR ha hb
    (decodeScalar_unsigned_of_lt hbM)

/-- Unsigned `evalUncheckedShr` with a non-negative signed shift amount
(`b < signedHalfModulus szR` and `b < 8 * szL`, e.g. `i32` literal `4`). -/
theorem evalUncheckedShr_unsigned_signed_rhs_of_lt {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (ha : a < scalarModulus szL) (hbHalf : b < signedHalfModulus szR)
    (hb : b < Nat.mul szL 8) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ false true =
      some ⟨Nat.shiftRight a b, szL⟩ :=
  evalUncheckedShr_unsigned_of_decode_eq true hszL hszR ha hb
    (decodeScalar_signed_of_lt_half hszR hbHalf)

/-! ### Wrapping Intrinsics (`evalWrapping{Add,Sub,Mul}`) Closed Forms -/

/-- Width- and signedness-parametric `evalWrappingAdd` via `decodeScalar` and
`encodeScalarBits`. -/
theorem evalWrappingAdd_eq {sz a b : Nat} (isSigned : Bool) (hsz : sz ≠ 0) :
    evalWrappingAdd ⟨a, sz⟩ ⟨b, sz⟩ =
      some ⟨encodeScalarBits sz
        (decodeScalar isSigned ⟨a, sz⟩ + decodeScalar isSigned ⟨b, sz⟩), sz⟩ := by
  unfold evalWrappingAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  apply congrArg some
  apply congrArg (fun bits => ScalarInt.mk bits sz)
  rw [encodeScalarBits_add, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod]
  rfl

/-- Width-parametric unsigned `evalWrappingAdd` closed form. -/
theorem evalWrappingAdd_unsigned_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz) :
    evalWrappingAdd ⟨a, sz⟩ ⟨b, sz⟩ =
      some ⟨Nat.mod (a + b) (scalarModulus sz), sz⟩ := by
  rw [evalWrappingAdd_eq false hsz, decodeScalar_unsigned_of_lt ha,
    decodeScalar_unsigned_of_lt hb, int_ofNat_add, encodeScalarBits_ofNat]

/-- Width- and signedness-parametric `evalWrappingSub` via `decodeScalar` and
`encodeScalarBits`. -/
theorem evalWrappingSub_eq {sz a b : Nat} (isSigned : Bool) (hsz : sz ≠ 0) :
    evalWrappingSub ⟨a, sz⟩ ⟨b, sz⟩ =
      some ⟨encodeScalarBits sz
        (decodeScalar isSigned ⟨a, sz⟩ - decodeScalar isSigned ⟨b, sz⟩), sz⟩ := by
  unfold evalWrappingSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [encodeScalarBits_sub, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar]
  let m := scalarModulus sz
  have hm : 0 < m := scalarModulus_pos sz
  have hbm : wrapScalarBits b m ≤ m := Nat.le_of_lt (wrapScalarBits_lt b hm)
  cases hBle : Nat.ble (wrapScalarBits b m) (wrapScalarBits a m) with
  | true =>
    dsimp only
    apply congrArg some
    apply congrArg (fun bits => ScalarInt.mk bits sz)
    have hba : wrapScalarBits b m ≤ wrapScalarBits a m := Nat.le_of_ble_eq_true hBle
    rw [wrapScalarBits_eq_mod]
    apply nat_mod_add_cancel_right hm (c := wrapScalarBits b m)
    change Nat.mod ((wrapScalarBits a m - wrapScalarBits b m) + wrapScalarBits b m) m =
      Nat.mod (wrapScalarBits a m + (m - wrapScalarBits b m) + wrapScalarBits b m) m
    rw [nat_sub_add_cancel hba, nat_mod_sub_add_cancel hbm]
  | false =>
    dsimp only
    apply congrArg some
    apply congrArg (fun bits => ScalarInt.mk bits sz)
    rw [wrapScalarBits_eq_mod]
    have hEq : m + wrapScalarBits a m - wrapScalarBits b m =
        wrapScalarBits a m + (m - wrapScalarBits b m) := by
      rw [Nat.add_comm m (wrapScalarBits a m), Nat.add_sub_assoc hbm]
    exact congrArg (fun z => Nat.mod z m) hEq

/-- Width-parametric unsigned `evalWrappingSub` closed form. -/
theorem evalWrappingSub_unsigned_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz) :
    evalWrappingSub ⟨a, sz⟩ ⟨b, sz⟩ =
      some ⟨Nat.mod (a + (scalarModulus sz - b)) (scalarModulus sz), sz⟩ := by
  rw [evalWrappingSub_eq false hsz, decodeScalar_unsigned_of_lt ha,
    decodeScalar_unsigned_of_lt hb, encodeScalarBits_sub,
    encodeScalarBits_ofNat, encodeScalarBits_ofNat,
    nat_mod_eq_of_lt ha, nat_mod_eq_of_lt hb]

/-- Width- and signedness-parametric `evalWrappingMul` via `decodeScalar` and
`encodeScalarBits`. -/
theorem evalWrappingMul_eq {sz a b : Nat} (isSigned : Bool) (hsz : sz ≠ 0) :
    evalWrappingMul ⟨a, sz⟩ ⟨b, sz⟩ =
      some ⟨encodeScalarBits sz
        (decodeScalar isSigned ⟨a, sz⟩ * decodeScalar isSigned ⟨b, sz⟩), sz⟩ := by
  unfold evalWrappingMul
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  apply congrArg some
  apply congrArg (fun bits => ScalarInt.mk bits sz)
  rw [encodeScalarBits_mul, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod]
  rfl

/-- Width-parametric unsigned `evalWrappingMul` closed form. -/
theorem evalWrappingMul_unsigned_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz) :
    evalWrappingMul ⟨a, sz⟩ ⟨b, sz⟩ =
      some ⟨Nat.mod (a * b) (scalarModulus sz), sz⟩ := by
  rw [evalWrappingMul_eq false hsz, decodeScalar_unsigned_of_lt ha,
    decodeScalar_unsigned_of_lt hb, int_ofNat_mul, encodeScalarBits_ofNat]

/-! ### Signed Unchecked Arithmetic & Shift Closed Forms + Shift-UB Lemmas -/

private theorem isSignedNegative_wrapScalarBits (bits sz : Nat) :
    isSignedNegative (wrapScalarBits bits (scalarModulus sz)) sz =
      isSignedNegative bits sz := by
  unfold isSignedNegative
  cases Nat.beq sz 0 with
  | true => rfl
  | false =>
    dsimp only
    rw [wrapScalarBits_idem]

/-- Abstract-modulus signed addition never overflows when the mathematical sum
lies in `inSignedRange sz` (`[-signedHalfModulus sz, signedHalfModulus sz)`). -/
theorem signedOverflowAdd_eq_false_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩)) :
    signedOverflowAdd a b sz = false := by
  have hm : 0 < scalarModulus sz := scalarModulus_pos sz
  have hM2 : scalarModulus sz = signedHalfModulus sz + signedHalfModulus sz := by
    rw [scalarModulus_eq_two_mul_half hsz, Nat.two_mul]
  let ca := wrapScalarBits a (scalarModulus sz)
  let cb := wrapScalarBits b (scalarModulus sz)
  have hcaLt : ca < scalarModulus sz := wrapScalarBits_lt a hm
  have hcbLt : cb < scalarModulus sz := wrapScalarBits_lt b hm
  have hWrapSum : wrapScalarBits (Nat.add a b) (scalarModulus sz) =
      wrapScalarBits (ca + cb) (scalarModulus sz) := by
    dsimp only [ca, cb]
    rw [wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
      wrapScalarBits_eq_mod, nat_mod_add_mod, nat_add_mod_mod]
    rfl
  unfold signedOverflowAdd
  dsimp only
  rw [← isSignedNegative_wrapScalarBits a sz, ← isSignedNegative_wrapScalarBits b sz, hWrapSum]
  change (match isSignedNegative ca sz, isSignedNegative cb sz,
      isSignedNegative (wrapScalarBits (ca + cb) (scalarModulus sz)) sz with
    | true, true, false => true | false, false, true => true | _, _, _ => false) = false
  rw [← decodeScalar_wrapScalarBits true sz a, ← decodeScalar_wrapScalarBits true sz b] at hRange
  change inSignedRange sz (decodeScalar true ⟨ca, sz⟩ + decodeScalar true ⟨cb, sz⟩) at hRange
  cases Nat.lt_or_ge ca (signedHalfModulus sz) with
  | inl haHalf =>
    rw [isSignedNegative_eq_false_of_lt_half haHalf]
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      rw [isSignedNegative_eq_false_of_lt_half hbHalf]
      rw [decodeScalar_signed_of_lt_half hsz haHalf, decodeScalar_signed_of_lt_half hsz hbHalf,
        int_ofNat_add] at hRange
      have hSumHalf : ca + cb < signedHalfModulus sz := hRange
      have hSumM : ca + cb < scalarModulus sz :=
        Nat.lt_trans hSumHalf (signedHalfModulus_lt_modulus hsz)
      rw [wrapScalarBits_of_lt hSumM, isSignedNegative_eq_false_of_lt_half hSumHalf]
    | inr hbGe =>
      rw [isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt]
  | inr haGe =>
    rw [isSignedNegative_eq_true_of_ge_half hsz haGe hcaLt]
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      rw [isSignedNegative_eq_false_of_lt_half hbHalf]
    | inr hbGe =>
      rw [isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt]
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt] at hRange
      change (scalarModulus sz - ca - 1) + (scalarModulus sz - cb - 1) + 1 <
        signedHalfModulus sz at hRange
      have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
      have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
      have hSumNeg : (scalarModulus sz - ca) + (scalarModulus sz - cb) ≤ signedHalfModulus sz := by
        have h1 : (scalarModulus sz - ca - 1) + 1 = scalarModulus sz - ca :=
          nat_sub_add_cancel hPosA
        have h2 : (scalarModulus sz - cb - 1) + 1 = scalarModulus sz - cb :=
          nat_sub_add_cancel hPosB
        have hEq : ((scalarModulus sz - ca - 1) + (scalarModulus sz - cb - 1) + 1) + 1 =
            (scalarModulus sz - ca) + (scalarModulus sz - cb) := by
          calc
            ((scalarModulus sz - ca - 1) + (scalarModulus sz - cb - 1) + 1) + 1
              = ((scalarModulus sz - ca - 1) + 1) + ((scalarModulus sz - cb - 1) + 1) := by
                  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            _ = (scalarModulus sz - ca) + (scalarModulus sz - cb) := by rw [h1, h2]
        rw [← hEq]
        exact hRange
      have hSumGeM : scalarModulus sz ≤ ca + cb := by
        rw [hM2]
        exact Nat.add_le_add haGe hbGe
      have hSumLt2M : ca + cb < scalarModulus sz + scalarModulus sz := Nat.add_lt_add hcaLt hcbLt
      have hSubLt : ca + cb - scalarModulus sz < scalarModulus sz := by
        have h1 : (ca + cb - scalarModulus sz) + scalarModulus sz <
            scalarModulus sz + scalarModulus sz := by
          rw [nat_sub_add_cancel hSumGeM]; exact hSumLt2M
        exact Nat.lt_of_add_lt_add_right h1
      have hWrapEq : wrapScalarBits (ca + cb) (scalarModulus sz) = ca + cb - scalarModulus sz := by
        have hMod : Nat.mod (ca + cb) (scalarModulus sz) =
            Nat.mod (ca + cb - scalarModulus sz) (scalarModulus sz) := by
          have h := nat_add_mod_self_right (ca + cb - scalarModulus sz) (scalarModulus sz)
          rw [nat_sub_add_cancel hSumGeM] at h
          exact h
        rw [wrapScalarBits_eq_mod, hMod, nat_mod_eq_of_lt hSubLt]
      have hGeHalf : signedHalfModulus sz ≤ ca + cb - scalarModulus sz := by
        have hTot : (ca + cb - scalarModulus sz) +
            ((scalarModulus sz - ca) + (scalarModulus sz - cb)) = scalarModulus sz := by
          have hTot2 : ((ca + cb - scalarModulus sz) +
              ((scalarModulus sz - ca) + (scalarModulus sz - cb))) + scalarModulus sz =
              scalarModulus sz + scalarModulus sz := by
            have h1 : ((ca + cb - scalarModulus sz) +
                ((scalarModulus sz - ca) + (scalarModulus sz - cb))) + scalarModulus sz =
                ((ca + cb - scalarModulus sz) + scalarModulus sz) +
                ((scalarModulus sz - ca) + (scalarModulus sz - cb)) := by
              simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            rw [h1, nat_sub_add_cancel hSumGeM]
            have h2 : (ca + cb) + ((scalarModulus sz - ca) + (scalarModulus sz - cb)) =
                (ca + (scalarModulus sz - ca)) + (cb + (scalarModulus sz - cb)) := by
              simp only [Nat.add_assoc, Nat.add_left_comm]
            rw [h2, Nat.add_comm ca, nat_sub_add_cancel (Nat.le_of_lt hcaLt),
              Nat.add_comm cb, nat_sub_add_cancel (Nat.le_of_lt hcbLt)]
          exact Nat.add_right_cancel hTot2
        have hLe : signedHalfModulus sz + ((scalarModulus sz - ca) + (scalarModulus sz - cb)) ≤
            (ca + cb - scalarModulus sz) + ((scalarModulus sz - ca) + (scalarModulus sz - cb)) := by
          rw [hTot]
          exact hM2 ▸ Nat.add_le_add_left hSumNeg (signedHalfModulus sz)
        exact Nat.le_of_add_le_add_right hLe
      rw [hWrapEq, isSignedNegative_eq_true_of_ge_half hsz hGeHalf hSubLt]

/-- Abstract-modulus signed subtraction never overflows when the mathematical
difference lies in `inSignedRange sz`. -/
theorem signedOverflowSub_eq_false_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩)) :
    signedOverflowSub a b sz = false := by
  have hm : 0 < scalarModulus sz := scalarModulus_pos sz
  have hM2 : scalarModulus sz = signedHalfModulus sz + signedHalfModulus sz := by
    rw [scalarModulus_eq_two_mul_half hsz, Nat.two_mul]
  let ca := wrapScalarBits a (scalarModulus sz)
  let cb := wrapScalarBits b (scalarModulus sz)
  have hcaLt : ca < scalarModulus sz := wrapScalarBits_lt a hm
  have hcbLt : cb < scalarModulus sz := wrapScalarBits_lt b hm
  unfold signedOverflowSub
  dsimp only
  change (match isSignedNegative ca sz, isSignedNegative cb sz,
      isSignedNegative (match Nat.ble cb ca with
        | true => wrapScalarBits (ca - cb) (scalarModulus sz)
        | false => wrapScalarBits (scalarModulus sz + ca - cb) (scalarModulus sz)) sz with
    | true, false, false => true | false, true, true => true | _, _, _ => false) = false
  rw [← decodeScalar_wrapScalarBits true sz a, ← decodeScalar_wrapScalarBits true sz b] at hRange
  change inSignedRange sz (decodeScalar true ⟨ca, sz⟩ - decodeScalar true ⟨cb, sz⟩) at hRange
  cases Nat.lt_or_ge ca (signedHalfModulus sz) with
  | inl haHalf =>
    rw [isSignedNegative_eq_false_of_lt_half haHalf]
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      rw [isSignedNegative_eq_false_of_lt_half hbHalf]
    | inr hbGe =>
      rw [isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt]
      rw [decodeScalar_signed_of_lt_half hsz haHalf,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt] at hRange
      have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
      have hDiffHalf : ca + (scalarModulus sz - cb) < signedHalfModulus sz := by
        have hEq : ca + ((scalarModulus sz - cb - 1) + 1) = ca + (scalarModulus sz - cb) := by
          rw [nat_sub_add_cancel hPosB]
        exact hEq ▸ hRange
      have hCaLtCb : ca < cb := Nat.lt_of_lt_of_le haHalf hbGe
      rw [(nat_ble_false_iff cb ca).mpr hCaLtCb]
      dsimp only
      have hWrapEq : wrapScalarBits (scalarModulus sz + ca - cb) (scalarModulus sz) =
          ca + (scalarModulus sz - cb) := by
        have hEq : scalarModulus sz + ca - cb = ca + (scalarModulus sz - cb) := by
          rw [Nat.add_comm (scalarModulus sz) ca, Nat.add_sub_assoc (Nat.le_of_lt hcbLt)]
        rw [hEq, wrapScalarBits_of_lt (Nat.lt_trans hDiffHalf (signedHalfModulus_lt_modulus hsz))]
      rw [hWrapEq, isSignedNegative_eq_false_of_lt_half hDiffHalf]
  | inr haGe =>
    rw [isSignedNegative_eq_true_of_ge_half hsz haGe hcaLt]
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inr hbGe =>
      rw [isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt]
    | inl hbHalf =>
      rw [isSignedNegative_eq_false_of_lt_half hbHalf]
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_lt_half hsz hbHalf] at hRange
      have hCbLeCa : cb ≤ ca := Nat.le_of_lt (Nat.lt_of_lt_of_le hbHalf haGe)
      rw [Nat.ble_eq_true_of_le hCbLeCa]
      dsimp only
      have hSubLtM : ca - cb < scalarModulus sz := Nat.lt_of_le_of_lt (Nat.sub_le ca cb) hcaLt
      have hGeHalf : signedHalfModulus sz ≤ ca - cb := by
        cases hCb : cb with
        | zero =>
          rw [Nat.sub_zero]; exact haGe
        | succ cb' =>
          rw [hCb] at hRange hCbLeCa
          change (scalarModulus sz - ca - 1) + cb' + 1 < signedHalfModulus sz at hRange
          have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
          have hSumLe : (scalarModulus sz - ca) + (cb' + 1) ≤ signedHalfModulus sz := by
            have h1 : (scalarModulus sz - ca - 1) + 1 = scalarModulus sz - ca :=
              nat_sub_add_cancel hPosA
            have hEq : ((scalarModulus sz - ca - 1) + cb' + 1) + 1 =
                (scalarModulus sz - ca) + (cb' + 1) := by
              calc
                ((scalarModulus sz - ca - 1) + cb' + 1) + 1
                  = ((scalarModulus sz - ca - 1) + 1) + (cb' + 1) := by
                      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                _ = (scalarModulus sz - ca) + (cb' + 1) := by rw [h1]
            rw [← hEq]; exact hRange
          have hTot : (ca - (cb' + 1)) + ((scalarModulus sz - ca) + (cb' + 1)) =
              scalarModulus sz := by
            have h1 : (ca - (cb' + 1)) + ((scalarModulus sz - ca) + (cb' + 1)) =
                ((ca - (cb' + 1)) + (cb' + 1)) + (scalarModulus sz - ca) := by
              simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            rw [h1, nat_sub_add_cancel hCbLeCa, Nat.add_comm ca,
              nat_sub_add_cancel (Nat.le_of_lt hcaLt)]
          have hLe : signedHalfModulus sz + ((scalarModulus sz - ca) + (cb' + 1)) ≤
              (ca - (cb' + 1)) + ((scalarModulus sz - ca) + (cb' + 1)) := by
            rw [hTot]
            exact hM2 ▸ Nat.add_le_add_left hSumLe (signedHalfModulus sz)
          exact Nat.le_of_add_le_add_right hLe
      rw [wrapScalarBits_of_lt hSubLtM, isSignedNegative_eq_true_of_ge_half hsz hGeHalf hSubLtM]

/-- Abstract-modulus signed multiplication never overflows when the mathematical
product lies in `inSignedRange sz`. -/
theorem signedOverflowMul_eq_false_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩)) :
    signedOverflowMul a b sz = false := by
  have hm : 0 < scalarModulus sz := scalarModulus_pos sz
  have hcaLt : wrapScalarBits a (scalarModulus sz) < scalarModulus sz := wrapScalarBits_lt a hm
  have hcbLt : wrapScalarBits b (scalarModulus sz) < scalarModulus sz := wrapScalarBits_lt b hm
  unfold signedOverflowMul
  rw [nat_beq_zero_false_of_ne hsz]
  dsimp only
  rw [← decodeScalar_wrapScalarBits true sz a, ← decodeScalar_wrapScalarBits true sz b] at hRange
  generalize hCaDef : wrapScalarBits a (scalarModulus sz) = ca at hcaLt hRange ⊢
  generalize hCbDef : wrapScalarBits b (scalarModulus sz) = cb at hcbLt hRange ⊢
  cases Nat.lt_or_ge ca (signedHalfModulus sz) with
  | inl haHalf =>
    rw [isSignedNegative_eq_false_of_lt_half haHalf]
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      rw [isSignedNegative_eq_false_of_lt_half hbHalf]
      dsimp only
      rw [decodeScalar_signed_of_lt_half hsz haHalf, decodeScalar_signed_of_lt_half hsz hbHalf,
        int_ofNat_mul] at hRange
      cases Nat.beq (Nat.mul ca cb) 0 with
      | true => rfl
      | false =>
        exact (nat_ble_false_iff (signedHalfModulus sz) (Nat.mul ca cb)).mpr hRange
    | inr hbGe =>
      rw [isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt]
      dsimp only
      rw [decodeScalar_signed_of_lt_half hsz haHalf,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt] at hRange
      cases ca with
      | zero =>
        change (match Nat.beq (0 * (scalarModulus sz - cb)) 0 with
          | true => false | false => _) = false
        rw [Nat.zero_mul]
      | succ ca' =>
        have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
        have hProdPos : 0 < (ca' + 1) * (scalarModulus sz - cb) :=
          nat_mul_pos (Nat.zero_lt_succ ca') hPosB
        have hProdEq : Int.ofNat (ca' + 1) * Int.negSucc (scalarModulus sz - cb - 1) =
            Int.negSucc ((ca' + 1) * (scalarModulus sz - cb) - 1) := by
          change Int.negOfNat ((ca' + 1) * ((scalarModulus sz - cb - 1) + 1)) = _
          rw [nat_sub_add_cancel hPosB]
          cases hP : (ca' + 1) * (scalarModulus sz - cb) with
          | zero => rw [hP] at hProdPos; nomatch hProdPos
          | succ k => rfl
        rw [hProdEq] at hRange
        have hProdLe : (ca' + 1) * (scalarModulus sz - cb) ≤ signedHalfModulus sz := by
          rw [← nat_sub_add_cancel hProdPos]; exact hRange
        change (match Nat.beq ((ca' + 1) * (scalarModulus sz - cb)) 0 with
          | true => false
          | false => Bool.not (Nat.ble ((ca' + 1) * (scalarModulus sz - cb))
              (signedHalfModulus sz))) = false
        cases Nat.beq ((ca' + 1) * (scalarModulus sz - cb)) 0 with
        | true => rfl
        | false =>
          rw [Nat.ble_eq_true_of_le hProdLe]; rfl
  | inr haGe =>
    rw [isSignedNegative_eq_true_of_ge_half hsz haGe hcaLt]
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      rw [isSignedNegative_eq_false_of_lt_half hbHalf]
      dsimp only
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_lt_half hsz hbHalf] at hRange
      cases cb with
      | zero =>
        change (match Nat.beq ((scalarModulus sz - ca) * 0) 0 with
          | true => false
          | false => Bool.not (Nat.ble ((scalarModulus sz - ca) * 0)
              (signedHalfModulus sz))) = false
        rw [Nat.mul_zero]
      | succ cb' =>
        have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
        have hProdPos : 0 < (scalarModulus sz - ca) * (cb' + 1) :=
          nat_mul_pos hPosA (Nat.zero_lt_succ cb')
        have hProdEq : Int.negSucc (scalarModulus sz - ca - 1) * Int.ofNat (cb' + 1) =
            Int.negSucc ((scalarModulus sz - ca) * (cb' + 1) - 1) := by
          change Int.negOfNat (((scalarModulus sz - ca - 1) + 1) * (cb' + 1)) = _
          rw [nat_sub_add_cancel hPosA]
          cases hP : (scalarModulus sz - ca) * (cb' + 1) with
          | zero => rw [hP] at hProdPos; nomatch hProdPos
          | succ k => rfl
        rw [hProdEq] at hRange
        have hProdLe : (scalarModulus sz - ca) * (cb' + 1) ≤ signedHalfModulus sz := by
          rw [← nat_sub_add_cancel hProdPos]; exact hRange
        change (match Nat.beq ((scalarModulus sz - ca) * (cb' + 1)) 0 with
          | true => false
          | false => Bool.not (Nat.ble ((scalarModulus sz - ca) * (cb' + 1))
              (signedHalfModulus sz))) = false
        cases Nat.beq ((scalarModulus sz - ca) * (cb' + 1)) 0 with
        | true => rfl
        | false =>
          rw [Nat.ble_eq_true_of_le hProdLe]; rfl
    | inr hbGe =>
      rw [isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt]
      dsimp only
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt] at hRange
      have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
      have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
      have hProdLt : (scalarModulus sz - ca) * (scalarModulus sz - cb) < signedHalfModulus sz := by
        have hEq : ((scalarModulus sz - ca - 1) + 1) * ((scalarModulus sz - cb - 1) + 1) =
            (scalarModulus sz - ca) * (scalarModulus sz - cb) := by
          rw [nat_sub_add_cancel hPosA, nat_sub_add_cancel hPosB]
        exact hEq ▸ hRange
      cases Nat.beq (Nat.mul (scalarModulus sz - ca) (scalarModulus sz - cb)) 0 with
      | true => rfl
      | false =>
        exact (nat_ble_false_iff (signedHalfModulus sz)
          (Nat.mul (scalarModulus sz - ca) (scalarModulus sz - cb))).mpr hProdLt

/-- Signed `evalScalarBinOp .addUnchecked` closed form when the mathematical sum
lies in `inSignedRange sz`. -/
theorem evalScalarBinOp_addUnchecked_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .addUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩), sz⟩) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowAdd_eq_false_of_inSignedRange hsz hRange]
  dsimp only
  apply congrArg (fun v => RvalueEvalResult.ok v locals mem)
  apply congrArg Value.scalar
  apply congrArg (fun bits => ScalarInt.mk bits sz)
  rw [encodeScalarBits_add, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
    nat_mod_add_mod, nat_add_mod_mod]
  rfl

/-- Signed `evalScalarBinOp .subUnchecked` closed form when the mathematical
difference lies in `inSignedRange sz`. -/
theorem evalScalarBinOp_subUnchecked_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩), sz⟩) locals mem := by
  have hWrap := evalWrappingSub_eq true hsz (a := a) (b := b)
  unfold evalWrappingSub at hWrap
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz] at hWrap
  dsimp only at hWrap
  injection hWrap with hSc
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowSub_eq_false_of_inSignedRange hsz hRange]
  dsimp only
  exact congrArg (fun sc => RvalueEvalResult.ok (.scalar sc) locals mem) hSc

/-- Signed `evalScalarBinOp .mulUnchecked` closed form when the mathematical
product lies in `inSignedRange sz`. -/
theorem evalScalarBinOp_mulUnchecked_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩), sz⟩) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowMul_eq_false_of_inSignedRange hsz hRange]
  dsimp only
  apply congrArg (fun v => RvalueEvalResult.ok v locals mem)
  apply congrArg Value.scalar
  apply congrArg (fun bits => ScalarInt.mk bits sz)
  rw [encodeScalarBits_mul, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
    nat_mul_mod_left_reduce, nat_mul_mod_right_reduce]
  rfl

/-- Signed `evalUncheckedAdd` closed form when the mathematical sum lies in
`inSignedRange sz`. -/
theorem evalUncheckedAdd_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩)) :
    evalUncheckedAdd ⟨a, sz⟩ ⟨b, sz⟩ true =
      some ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩), sz⟩ := by
  have hRangeW :
      inSignedRange sz (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ +
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]
    exact hRange
  unfold evalUncheckedAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowAdd_eq_false_of_inSignedRange hsz hRangeW]
  dsimp only
  apply congrArg some
  apply congrArg (fun bits => ScalarInt.mk bits sz)
  rw [encodeScalarBits_add, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod]
  rfl

/-- Signed `evalUncheckedSub` closed form when the mathematical difference lies
in `inSignedRange sz`. -/
theorem evalUncheckedSub_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩)) :
    evalUncheckedSub ⟨a, sz⟩ ⟨b, sz⟩ true =
      some ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩), sz⟩ := by
  have hRangeW :
      inSignedRange sz (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ -
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]
    exact hRange
  have hWrap := evalWrappingSub_eq true hsz (a := a) (b := b)
  unfold evalWrappingSub at hWrap
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz] at hWrap
  dsimp only at hWrap
  unfold evalUncheckedSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowSub_eq_false_of_inSignedRange hsz hRangeW]
  exact hWrap

/-- Signed `evalUncheckedMul` closed form when the mathematical product lies in
`inSignedRange sz`. -/
theorem evalUncheckedMul_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩)) :
    evalUncheckedMul ⟨a, sz⟩ ⟨b, sz⟩ true =
      some ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩), sz⟩ := by
  have hRangeW :
      inSignedRange sz (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ *
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]
    exact hRange
  unfold evalUncheckedMul
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowMul_eq_false_of_inSignedRange hsz hRangeW]
  dsimp only
  apply congrArg some
  apply congrArg (fun bits => ScalarInt.mk bits sz)
  rw [encodeScalarBits_mul, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod]
  rfl

/-- Signedness-parametric `evalScalarBinOp .shlUnchecked` when `b < 8 * szL`. -/
theorem evalScalarBinOp_shlUnchecked_of_lt {szL szR a b : Nat} (isSigned : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (hb : b < Nat.mul szL 8)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shlUnchecked ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a b) (scalarModulus szL), szL⟩)
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [(nat_ble_false_iff (Nat.mul szL 8) b).mpr hb, shiftLeftBits_eq_nat_shiftLeft]

/-- Signed `evalScalarBinOp .shrUnchecked` via `decodeScalar` / `intShiftRight`
when `b < 8 * szL`. -/
theorem evalScalarBinOp_shrUnchecked_signed_eq {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (hb : b < Nat.mul szL 8)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shrUnchecked ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits szL
        (intShiftRight (decodeScalar true ⟨a, szL⟩) b), szL⟩) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [(nat_ble_false_iff (Nat.mul szL 8) b).mpr hb,
    encodeScalarBits_intShiftRight_signed hszL hb]

/-- Signed `evalScalarBinOp .shrUnchecked` for a non-negative left operand
(`a < signedHalfModulus szL`) and `b < 8 * szL`. -/
theorem evalScalarBinOp_shrUnchecked_signed_of_lt_half {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (ha : a < signedHalfModulus szL) (hb : b < Nat.mul szL 8)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shrUnchecked ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨Nat.shiftRight a b, szL⟩) locals mem := by
  have haM : a < scalarModulus szL := Nat.lt_trans ha (signedHalfModulus_lt_modulus hszL)
  rw [evalScalarBinOp_shrUnchecked_signed_eq hszL hszR hb, decodeScalar_signed_of_lt_half hszL ha]
  dsimp only [intShiftRight]
  rw [encodeScalarBits_ofNat, scalarPow2_eq_nat_pow, ← nat_shiftRight_eq_div_pow,
    nat_mod_eq_of_lt (by
      rw [nat_shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (nat_div_le_self a _) haM)]

/-- Signed `evalScalarBinOp .shrUnchecked` for a negative left operand
(`signedHalfModulus szL ≤ a < scalarModulus szL`) and `b < 8 * szL`. -/
theorem evalScalarBinOp_shrUnchecked_signed_of_ge_half {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hGe : signedHalfModulus szL ≤ a) (hLt : a < scalarModulus szL) (hb : b < Nat.mul szL 8)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shrUnchecked ⟨a, szL⟩ ⟨b, szR⟩ locals mem true =
      .ok (.scalar ⟨scalarModulus szL -
        (Nat.div (scalarModulus szL - a - 1) (scalarPow2 b) + 1), szL⟩) locals mem := by
  have hK : Nat.div (scalarModulus szL - a - 1) (scalarPow2 b) < scalarModulus szL :=
    Nat.lt_of_le_of_lt (nat_div_le_self _ _)
      (Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.sub_le _ a) 1)
        (Nat.sub_lt (scalarModulus_pos szL) Nat.zero_lt_one))
  rw [evalScalarBinOp_shrUnchecked_signed_eq hszL hszR hb,
    decodeScalar_signed_of_ge_half hszL hGe hLt]
  dsimp only [intShiftRight]
  rw [encodeScalarBits_negSucc_of_lt hK]

/-- Signed `evalUncheckedShr` for any shift-amount operand (signed or unsigned)
decoding to `Int.ofNat b` with `b < 8 * szL`. -/
theorem evalUncheckedShr_signed_of_decode_eq {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (hb : b < Nat.mul szL 8)
    (hDec : decodeScalar rs ⟨b, szR⟩ = Int.ofNat b) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ true rs =
      some ⟨encodeScalarBits szL (intShiftRight (decodeScalar true ⟨a, szL⟩) b), szL⟩ := by
  have hbM : b < scalarModulus szR := decodeScalar_eq_ofNat_implies_lt hszR hDec
  have hNeg : Bool.and rs (isSignedNegative b szR) = false := by
    cases rs with
    | false => rfl
    | true =>
      have hHalf : b < signedHalfModulus szR :=
        decodeScalar_signed_eq_ofNat_implies_lt_half hszR hDec
      rw [isSignedNegative_eq_false_of_lt_half hHalf]
      rfl
  unfold evalUncheckedShr
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [wrapScalarBits_of_lt hbM, hNeg, (nat_ble_false_iff (Nat.mul szL 8) b).mpr hb,
    arithmeticShrBits_wrapScalarBits, encodeScalarBits_intShiftRight_signed hszL hb]
  rfl

/-- Signed `evalUncheckedShr` with an unsigned shift amount `b < 8 * szL`. -/
theorem evalUncheckedShr_signed_of_lt {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hbM : b < scalarModulus szR) (hb : b < Nat.mul szL 8) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ true false =
      some ⟨encodeScalarBits szL (intShiftRight (decodeScalar true ⟨a, szL⟩) b), szL⟩ :=
  evalUncheckedShr_signed_of_decode_eq false hszL hszR hb (decodeScalar_unsigned_of_lt hbM)

/-- Signed `evalUncheckedShr` with a non-negative signed shift amount
(`b < signedHalfModulus szR` and `b < 8 * szL`, e.g. `i32` literal `4`). -/
theorem evalUncheckedShr_signed_signed_rhs_of_lt {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hbHalf : b < signedHalfModulus szR) (hb : b < Nat.mul szL 8) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ true true =
      some ⟨encodeScalarBits szL (intShiftRight (decodeScalar true ⟨a, szL⟩) b), szL⟩ :=
  evalUncheckedShr_signed_of_decode_eq true hszL hszR hb
    (decodeScalar_signed_of_lt_half hszR hbHalf)

/-- Signed `evalUncheckedShr` closed form for a non-negative left operand
(`a < signedHalfModulus szL`) and a shift amount decoding to `Int.ofNat b`. -/
theorem evalUncheckedShr_signed_of_lt_half {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (ha : a < signedHalfModulus szL) (hb : b < Nat.mul szL 8)
    (hDec : decodeScalar rs ⟨b, szR⟩ = Int.ofNat b) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ true rs = some ⟨Nat.shiftRight a b, szL⟩ := by
  have haM : a < scalarModulus szL := Nat.lt_trans ha (signedHalfModulus_lt_modulus hszL)
  rw [evalUncheckedShr_signed_of_decode_eq rs hszL hszR hb hDec,
    decodeScalar_signed_of_lt_half hszL ha]
  dsimp only [intShiftRight]
  rw [encodeScalarBits_ofNat, scalarPow2_eq_nat_pow, ← nat_shiftRight_eq_div_pow,
    nat_mod_eq_of_lt (by
      rw [nat_shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (nat_div_le_self a _) haM)]

/-- Signed `evalUncheckedShr` closed form for a negative left operand
(`signedHalfModulus szL ≤ a < scalarModulus szL`) and a shift amount decoding
to `Int.ofNat b`. -/
theorem evalUncheckedShr_signed_of_ge_half {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hGe : signedHalfModulus szL ≤ a) (hLt : a < scalarModulus szL) (hb : b < Nat.mul szL 8)
    (hDec : decodeScalar rs ⟨b, szR⟩ = Int.ofNat b) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ true rs =
      some ⟨scalarModulus szL -
        (Nat.div (scalarModulus szL - a - 1) (scalarPow2 b) + 1), szL⟩ := by
  have hK : Nat.div (scalarModulus szL - a - 1) (scalarPow2 b) < scalarModulus szL :=
    Nat.lt_of_le_of_lt (nat_div_le_self _ _)
      (Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.sub_le _ a) 1)
        (Nat.sub_lt (scalarModulus_pos szL) Nat.zero_lt_one))
  rw [evalUncheckedShr_signed_of_decode_eq rs hszL hszR hb hDec,
    decodeScalar_signed_of_ge_half hszL hGe hLt]
  dsimp only [intShiftRight]
  rw [encodeScalarBits_negSucc_of_lt hK]

/-- `evalUncheckedShl` returns `none` (UB) for any negative signed shift amount
(`signedHalfModulus szR ≤ b < scalarModulus szR`). -/
theorem evalUncheckedShl_ub_of_neg_rhs {szL szR a b : Nat}
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hGe : signedHalfModulus szR ≤ b) (hLt : b < scalarModulus szR) :
    evalUncheckedShl ⟨a, szL⟩ ⟨b, szR⟩ true = none := by
  unfold evalUncheckedShl
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [wrapScalarBits_of_lt hLt, isSignedNegative_eq_true_of_ge_half hszR hGe hLt]
  rfl

/-- `evalUncheckedShr` returns `none` (UB) for any negative signed shift amount
(`signedHalfModulus szR ≤ b < scalarModulus szR`). -/
theorem evalUncheckedShr_ub_of_neg_rhs {szL szR a b : Nat} (ls : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hGe : signedHalfModulus szR ≤ b) (hLt : b < scalarModulus szR) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ ls true = none := by
  unfold evalUncheckedShr
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [wrapScalarBits_of_lt hLt, isSignedNegative_eq_true_of_ge_half hszR hGe hLt]
  rfl

/-- `evalUncheckedShl` returns `none` (UB) when the in-range shift amount
satisfies `8 * szL ≤ b`. -/
theorem evalUncheckedShl_ub_of_ge {szL szR a b : Nat} (rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hbM : b < scalarModulus szR) (hGe : Nat.mul szL 8 ≤ b) :
    evalUncheckedShl ⟨a, szL⟩ ⟨b, szR⟩ rs = none := by
  unfold evalUncheckedShl
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [wrapScalarBits_of_lt hbM, Nat.ble_eq_true_of_le hGe]
  cases Bool.and rs (isSignedNegative b szR) <;> rfl

/-- `evalUncheckedShr` returns `none` (UB) when the in-range shift amount
satisfies `8 * szL ≤ b`. -/
theorem evalUncheckedShr_ub_of_ge {szL szR a b : Nat} (ls rs : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0)
    (hbM : b < scalarModulus szR) (hGe : Nat.mul szL 8 ≤ b) :
    evalUncheckedShr ⟨a, szL⟩ ⟨b, szR⟩ ls rs = none := by
  unfold evalUncheckedShr
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [wrapScalarBits_of_lt hbM, Nat.ble_eq_true_of_le hGe]
  cases Bool.and rs (isSignedNegative b szR) <;> rfl

/-- `evalScalarBinOp .shlUnchecked` returns `.ub` when `8 * szL ≤ b`. -/
theorem evalScalarBinOp_shlUnchecked_ub_of_ge {szL szR a b : Nat} (isSigned : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (hGe : Nat.mul szL 8 ≤ b)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shlUnchecked ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned = .ub := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [Nat.ble_eq_true_of_le hGe]

/-- `evalScalarBinOp .shrUnchecked` returns `.ub` when `8 * szL ≤ b`. -/
theorem evalScalarBinOp_shrUnchecked_ub_of_ge {szL szR a b : Nat} (isSigned : Bool)
    (hszL : szL ≠ 0) (hszR : szR ≠ 0) (hGe : Nat.mul szL 8 ≤ b)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shrUnchecked ⟨a, szL⟩ ⟨b, szR⟩ locals mem isSigned = .ub := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hszL, nat_beq_zero_false_of_ne hszR]
  dsimp only
  rw [Nat.ble_eq_true_of_le hGe]

/-! ### Signed Overflow Converses, Unchecked-Arithmetic UB, `*WithOverflow`,
`signExtendBits`, & Signed Comparisons -/

private theorem sub_le_half_of_ge_half {sz c : Nat} (hsz : sz ≠ 0)
    (hGe : signedHalfModulus sz ≤ c) (hLt : c < scalarModulus sz) :
    scalarModulus sz - c ≤ signedHalfModulus sz := by
  have hM2 : scalarModulus sz = signedHalfModulus sz + signedHalfModulus sz := by
    rw [scalarModulus_eq_two_mul_half hsz, Nat.two_mul]
  have h1 : (scalarModulus sz - c) + c = scalarModulus sz :=
    nat_sub_add_cancel (Nat.le_of_lt hLt)
  have h2 : (scalarModulus sz - c) + signedHalfModulus sz ≤
      signedHalfModulus sz + signedHalfModulus sz := by
    calc
      (scalarModulus sz - c) + signedHalfModulus sz
        ≤ (scalarModulus sz - c) + c := Nat.add_le_add_left hGe _
      _ = scalarModulus sz := h1
      _ = signedHalfModulus sz + signedHalfModulus sz := hM2
  exact Nat.le_of_add_le_add_right h2

/-- Converse of `signedOverflowAdd_eq_false_of_inSignedRange`: signed addition
overflows whenever the mathematical sum falls outside `inSignedRange sz`. -/
theorem signedOverflowAdd_eq_true_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩)) :
    signedOverflowAdd a b sz = true := by
  have hm : 0 < scalarModulus sz := scalarModulus_pos sz
  have hM2 : scalarModulus sz = signedHalfModulus sz + signedHalfModulus sz := by
    rw [scalarModulus_eq_two_mul_half hsz, Nat.two_mul]
  let ca := wrapScalarBits a (scalarModulus sz)
  let cb := wrapScalarBits b (scalarModulus sz)
  have hcaLt : ca < scalarModulus sz := wrapScalarBits_lt a hm
  have hcbLt : cb < scalarModulus sz := wrapScalarBits_lt b hm
  have hWrapSum : wrapScalarBits (Nat.add a b) (scalarModulus sz) =
      wrapScalarBits (ca + cb) (scalarModulus sz) := by
    dsimp only [ca, cb]
    rw [wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
      wrapScalarBits_eq_mod, nat_mod_add_mod, nat_add_mod_mod]
    rfl
  unfold signedOverflowAdd
  dsimp only
  rw [← isSignedNegative_wrapScalarBits a sz, ← isSignedNegative_wrapScalarBits b sz, hWrapSum]
  change (match isSignedNegative ca sz, isSignedNegative cb sz,
      isSignedNegative (wrapScalarBits (ca + cb) (scalarModulus sz)) sz with
    | true, true, false => true | false, false, true => true | _, _, _ => false) = true
  rw [← decodeScalar_wrapScalarBits true sz a, ← decodeScalar_wrapScalarBits true sz b] at hOut
  change ¬ inSignedRange sz (decodeScalar true ⟨ca, sz⟩ + decodeScalar true ⟨cb, sz⟩) at hOut
  cases Nat.lt_or_ge ca (signedHalfModulus sz) with
  | inl haHalf =>
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      rw [decodeScalar_signed_of_lt_half hsz haHalf, decodeScalar_signed_of_lt_half hsz hbHalf,
        int_ofNat_add] at hOut
      have hSumGeHalf : signedHalfModulus sz ≤ ca + cb := Nat.le_of_not_lt hOut
      have hSumLtM : ca + cb < scalarModulus sz := by
        rw [hM2]; exact Nat.add_lt_add haHalf hbHalf
      rw [isSignedNegative_eq_false_of_lt_half haHalf,
        isSignedNegative_eq_false_of_lt_half hbHalf,
        wrapScalarBits_of_lt hSumLtM,
        isSignedNegative_eq_true_of_ge_half hsz hSumGeHalf hSumLtM]
    | inr hbGe =>
      exfalso; apply hOut
      rw [decodeScalar_signed_of_lt_half hsz haHalf,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt]
      have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
      have hMagBLe : scalarModulus sz - cb ≤ signedHalfModulus sz :=
        sub_le_half_of_ge_half hsz hbGe hcbLt
      have hSubEq : Int.ofNat ca + Int.negSucc (scalarModulus sz - cb - 1) =
          Int.subNatNat ca (scalarModulus sz - cb) := by
        change Int.subNatNat ca ((scalarModulus sz - cb - 1) + 1) = _
        rw [nat_sub_add_cancel hPosB]
      rw [hSubEq]
      cases Nat.lt_or_ge ca (scalarModulus sz - cb) with
      | inl hlt =>
        have hDiffPos : 0 < (scalarModulus sz - cb) - ca := Nat.sub_pos_of_lt hlt
        have hEq : Int.subNatNat ca (scalarModulus sz - cb) =
            Int.negSucc ((scalarModulus sz - cb) - ca - 1) := by
          unfold Int.subNatNat
          cases hD : (scalarModulus sz - cb) - ca with
          | zero => rw [hD] at hDiffPos; nomatch hDiffPos
          | succ k => rfl
        rw [hEq]
        show (scalarModulus sz - cb) - ca - 1 < signedHalfModulus sz
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hDiffPos Nat.zero_lt_one)
          (Nat.le_trans (Nat.sub_le _ ca) hMagBLe)
      | inr hge =>
        have hEq : Int.subNatNat ca (scalarModulus sz - cb) =
            Int.ofNat (ca - (scalarModulus sz - cb)) := by
          unfold Int.subNatNat
          rw [Nat.sub_eq_zero_of_le hge]
        rw [hEq]
        show ca - (scalarModulus sz - cb) < signedHalfModulus sz
        exact Nat.lt_of_le_of_lt (Nat.sub_le ca _) haHalf
  | inr haGe =>
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      exfalso; apply hOut
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_lt_half hsz hbHalf]
      have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
      have hMagALe : scalarModulus sz - ca ≤ signedHalfModulus sz :=
        sub_le_half_of_ge_half hsz haGe hcaLt
      have hSubEq : Int.negSucc (scalarModulus sz - ca - 1) + Int.ofNat cb =
          Int.subNatNat cb (scalarModulus sz - ca) := by
        change Int.subNatNat cb ((scalarModulus sz - ca - 1) + 1) = _
        rw [nat_sub_add_cancel hPosA]
      rw [hSubEq]
      cases Nat.lt_or_ge cb (scalarModulus sz - ca) with
      | inl hlt =>
        have hDiffPos : 0 < (scalarModulus sz - ca) - cb := Nat.sub_pos_of_lt hlt
        have hEq : Int.subNatNat cb (scalarModulus sz - ca) =
            Int.negSucc ((scalarModulus sz - ca) - cb - 1) := by
          unfold Int.subNatNat
          cases hD : (scalarModulus sz - ca) - cb with
          | zero => rw [hD] at hDiffPos; nomatch hDiffPos
          | succ k => rfl
        rw [hEq]
        show (scalarModulus sz - ca) - cb - 1 < signedHalfModulus sz
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hDiffPos Nat.zero_lt_one)
          (Nat.le_trans (Nat.sub_le _ cb) hMagALe)
      | inr hge =>
        have hEq : Int.subNatNat cb (scalarModulus sz - ca) =
            Int.ofNat (cb - (scalarModulus sz - ca)) := by
          unfold Int.subNatNat
          rw [Nat.sub_eq_zero_of_le hge]
        rw [hEq]
        show cb - (scalarModulus sz - ca) < signedHalfModulus sz
        exact Nat.lt_of_le_of_lt (Nat.sub_le cb _) hbHalf
    | inr hbGe =>
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt] at hOut
      change ¬ ((scalarModulus sz - ca - 1) + (scalarModulus sz - cb - 1) + 1 <
        signedHalfModulus sz) at hOut
      have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
      have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
      have hSumNegGt :
          signedHalfModulus sz < (scalarModulus sz - ca) + (scalarModulus sz - cb) := by
        have h1 : (scalarModulus sz - ca - 1) + 1 = scalarModulus sz - ca :=
          nat_sub_add_cancel hPosA
        have h2 : (scalarModulus sz - cb - 1) + 1 = scalarModulus sz - cb :=
          nat_sub_add_cancel hPosB
        have hEq : ((scalarModulus sz - ca - 1) + (scalarModulus sz - cb - 1) + 1) + 1 =
            (scalarModulus sz - ca) + (scalarModulus sz - cb) := by
          calc
            ((scalarModulus sz - ca - 1) + (scalarModulus sz - cb - 1) + 1) + 1
              = ((scalarModulus sz - ca - 1) + 1) + ((scalarModulus sz - cb - 1) + 1) := by
                  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            _ = (scalarModulus sz - ca) + (scalarModulus sz - cb) := by rw [h1, h2]
        rw [← hEq]
        exact Nat.lt_succ_of_le (Nat.le_of_not_lt hOut)
      have hSumGeM : scalarModulus sz ≤ ca + cb := by
        rw [hM2]; exact Nat.add_le_add haGe hbGe
      have hSumLt2M : ca + cb < scalarModulus sz + scalarModulus sz := Nat.add_lt_add hcaLt hcbLt
      have hSubLt : ca + cb - scalarModulus sz < scalarModulus sz := by
        have h1 : (ca + cb - scalarModulus sz) + scalarModulus sz <
            scalarModulus sz + scalarModulus sz := by
          rw [nat_sub_add_cancel hSumGeM]; exact hSumLt2M
        exact Nat.lt_of_add_lt_add_right h1
      have hWrapEq : wrapScalarBits (ca + cb) (scalarModulus sz) = ca + cb - scalarModulus sz := by
        have hMod : Nat.mod (ca + cb) (scalarModulus sz) =
            Nat.mod (ca + cb - scalarModulus sz) (scalarModulus sz) := by
          have h := nat_add_mod_self_right (ca + cb - scalarModulus sz) (scalarModulus sz)
          rw [nat_sub_add_cancel hSumGeM] at h
          exact h
        rw [wrapScalarBits_eq_mod, hMod, nat_mod_eq_of_lt hSubLt]
      have hLtHalf : ca + cb - scalarModulus sz < signedHalfModulus sz := by
        have hTot : (ca + cb - scalarModulus sz) +
            ((scalarModulus sz - ca) + (scalarModulus sz - cb)) = scalarModulus sz := by
          have hTot2 : ((ca + cb - scalarModulus sz) +
              ((scalarModulus sz - ca) + (scalarModulus sz - cb))) + scalarModulus sz =
              scalarModulus sz + scalarModulus sz := by
            have h1 : ((ca + cb - scalarModulus sz) +
                ((scalarModulus sz - ca) + (scalarModulus sz - cb))) + scalarModulus sz =
                ((ca + cb - scalarModulus sz) + scalarModulus sz) +
                ((scalarModulus sz - ca) + (scalarModulus sz - cb)) := by
              simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            rw [h1, nat_sub_add_cancel hSumGeM]
            have h2 : (ca + cb) + ((scalarModulus sz - ca) + (scalarModulus sz - cb)) =
                (ca + (scalarModulus sz - ca)) + (cb + (scalarModulus sz - cb)) := by
              simp only [Nat.add_assoc, Nat.add_left_comm]
            rw [h2, Nat.add_comm ca, nat_sub_add_cancel (Nat.le_of_lt hcaLt),
              Nat.add_comm cb, nat_sub_add_cancel (Nat.le_of_lt hcbLt)]
          exact Nat.add_right_cancel hTot2
        have hLt : (ca + cb - scalarModulus sz) + signedHalfModulus sz <
            signedHalfModulus sz + signedHalfModulus sz := by
          calc
            (ca + cb - scalarModulus sz) + signedHalfModulus sz
              < (ca + cb - scalarModulus sz) +
                  ((scalarModulus sz - ca) + (scalarModulus sz - cb)) :=
                Nat.add_lt_add_left hSumNegGt _
            _ = scalarModulus sz := hTot
            _ = signedHalfModulus sz + signedHalfModulus sz := hM2
        exact Nat.lt_of_add_lt_add_right hLt
      rw [isSignedNegative_eq_true_of_ge_half hsz haGe hcaLt,
        isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt,
        hWrapEq, isSignedNegative_eq_false_of_lt_half hLtHalf]

/-- Converse of `signedOverflowSub_eq_false_of_inSignedRange`: signed
subtraction overflows whenever the mathematical difference falls outside
`inSignedRange sz`. -/
theorem signedOverflowSub_eq_true_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩)) :
    signedOverflowSub a b sz = true := by
  have hm : 0 < scalarModulus sz := scalarModulus_pos sz
  have hM2 : scalarModulus sz = signedHalfModulus sz + signedHalfModulus sz := by
    rw [scalarModulus_eq_two_mul_half hsz, Nat.two_mul]
  let ca := wrapScalarBits a (scalarModulus sz)
  let cb := wrapScalarBits b (scalarModulus sz)
  have hcaLt : ca < scalarModulus sz := wrapScalarBits_lt a hm
  have hcbLt : cb < scalarModulus sz := wrapScalarBits_lt b hm
  unfold signedOverflowSub
  dsimp only
  change (match isSignedNegative ca sz, isSignedNegative cb sz,
      isSignedNegative (match Nat.ble cb ca with
        | true => wrapScalarBits (ca - cb) (scalarModulus sz)
        | false => wrapScalarBits (scalarModulus sz + ca - cb) (scalarModulus sz)) sz with
    | true, false, false => true | false, true, true => true | _, _, _ => false) = true
  rw [← decodeScalar_wrapScalarBits true sz a, ← decodeScalar_wrapScalarBits true sz b] at hOut
  change ¬ inSignedRange sz (decodeScalar true ⟨ca, sz⟩ - decodeScalar true ⟨cb, sz⟩) at hOut
  cases Nat.lt_or_ge ca (signedHalfModulus sz) with
  | inl haHalf =>
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      exfalso; apply hOut
      rw [decodeScalar_signed_of_lt_half hsz haHalf, decodeScalar_signed_of_lt_half hsz hbHalf]
      have hSubEq : Int.ofNat ca - Int.ofNat cb = Int.subNatNat ca cb := by
        cases cb with
        | zero =>
          unfold Int.subNatNat
          rw [Nat.zero_sub]
          show Int.ofNat (ca + 0) = Int.ofNat (ca - 0)
          rw [Nat.add_zero, Nat.sub_zero]
        | succ k => rfl
      rw [hSubEq]
      cases Nat.lt_or_ge ca cb with
      | inl hlt =>
        have hPos : 0 < cb - ca := Nat.sub_pos_of_lt hlt
        have hEq : Int.subNatNat ca cb = Int.negSucc (cb - ca - 1) := by
          unfold Int.subNatNat
          cases hD : cb - ca with
          | zero => rw [hD] at hPos; nomatch hPos
          | succ k => rfl
        rw [hEq]
        show cb - ca - 1 < signedHalfModulus sz
        exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ 1) (Nat.sub_le cb ca)) hbHalf
      | inr hge =>
        have hEq : Int.subNatNat ca cb = Int.ofNat (ca - cb) := by
          unfold Int.subNatNat; rw [Nat.sub_eq_zero_of_le hge]
        rw [hEq]
        show ca - cb < signedHalfModulus sz
        exact Nat.lt_of_le_of_lt (Nat.sub_le ca cb) haHalf
    | inr hbGe =>
      rw [decodeScalar_signed_of_lt_half hsz haHalf,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt] at hOut
      have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
      have hMagBLe : scalarModulus sz - cb ≤ signedHalfModulus sz :=
        sub_le_half_of_ge_half hsz hbGe hcbLt
      have hDiffGeHalf : signedHalfModulus sz ≤ ca + (scalarModulus sz - cb) := by
        have hEq : ca + ((scalarModulus sz - cb - 1) + 1) = ca + (scalarModulus sz - cb) := by
          rw [nat_sub_add_cancel hPosB]
        change ¬ (ca + ((scalarModulus sz - cb - 1) + 1) < signedHalfModulus sz) at hOut
        rw [hEq] at hOut
        exact Nat.le_of_not_lt hOut
      have hDiffLtM : ca + (scalarModulus sz - cb) < scalarModulus sz := by
        calc
          ca + (scalarModulus sz - cb)
            < signedHalfModulus sz + signedHalfModulus sz :=
              Nat.add_lt_add_of_lt_of_le haHalf hMagBLe
          _ = scalarModulus sz := hM2.symm
      have hCaLtCb : ca < cb := Nat.lt_of_lt_of_le haHalf hbGe
      have hWrapEq : wrapScalarBits (scalarModulus sz + ca - cb) (scalarModulus sz) =
          ca + (scalarModulus sz - cb) := by
        have hEq : scalarModulus sz + ca - cb = ca + (scalarModulus sz - cb) := by
          rw [Nat.add_comm (scalarModulus sz) ca, Nat.add_sub_assoc (Nat.le_of_lt hcbLt)]
        rw [hEq, wrapScalarBits_of_lt hDiffLtM]
      rw [isSignedNegative_eq_false_of_lt_half haHalf,
        isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt,
        (nat_ble_false_iff cb ca).mpr hCaLtCb]
      dsimp only
      rw [hWrapEq, isSignedNegative_eq_true_of_ge_half hsz hDiffGeHalf hDiffLtM]
  | inr haGe =>
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inr hbGe =>
      exfalso; apply hOut
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt]
      have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
      have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
      have hMagALe : scalarModulus sz - ca ≤ signedHalfModulus sz :=
        sub_le_half_of_ge_half hsz haGe hcaLt
      have hMagBLe : scalarModulus sz - cb ≤ signedHalfModulus sz :=
        sub_le_half_of_ge_half hsz hbGe hcbLt
      have hSubEq : Int.negSucc (scalarModulus sz - ca - 1) -
            Int.negSucc (scalarModulus sz - cb - 1) =
          Int.subNatNat (scalarModulus sz - cb) (scalarModulus sz - ca) := by
        change Int.subNatNat ((scalarModulus sz - cb - 1) + 1)
            ((scalarModulus sz - ca - 1) + 1) = _
        rw [nat_sub_add_cancel hPosB, nat_sub_add_cancel hPosA]
      rw [hSubEq]
      cases Nat.lt_or_ge (scalarModulus sz - cb) (scalarModulus sz - ca) with
      | inl hlt =>
        have hPos : 0 < (scalarModulus sz - ca) - (scalarModulus sz - cb) := Nat.sub_pos_of_lt hlt
        have hEq : Int.subNatNat (scalarModulus sz - cb) (scalarModulus sz - ca) =
            Int.negSucc ((scalarModulus sz - ca) - (scalarModulus sz - cb) - 1) := by
          unfold Int.subNatNat
          cases hD : (scalarModulus sz - ca) - (scalarModulus sz - cb) with
          | zero => rw [hD] at hPos; nomatch hPos
          | succ k => rfl
        rw [hEq]
        show (scalarModulus sz - ca) - (scalarModulus sz - cb) - 1 < signedHalfModulus sz
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.zero_lt_one)
          (Nat.le_trans (Nat.sub_le _ _) hMagALe)
      | inr hge =>
        have hEq : Int.subNatNat (scalarModulus sz - cb) (scalarModulus sz - ca) =
            Int.ofNat ((scalarModulus sz - cb) - (scalarModulus sz - ca)) := by
          unfold Int.subNatNat; rw [Nat.sub_eq_zero_of_le hge]
        rw [hEq]
        show (scalarModulus sz - cb) - (scalarModulus sz - ca) < signedHalfModulus sz
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hPosB hPosA) hMagBLe
    | inl hbHalf =>
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_lt_half hsz hbHalf] at hOut
      have hCbLeCa : cb ≤ ca := Nat.le_of_lt (Nat.lt_of_lt_of_le hbHalf haGe)
      have hSubLtM : ca - cb < scalarModulus sz := Nat.lt_of_le_of_lt (Nat.sub_le ca cb) hcaLt
      have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
      have hSumGt : signedHalfModulus sz < (scalarModulus sz - ca) + cb := by
        cases hCb : cb with
        | zero =>
          rw [hCb] at hOut
          exfalso; apply hOut
          show scalarModulus sz - ca - 1 < signedHalfModulus sz
          have hMagALe : scalarModulus sz - ca ≤ signedHalfModulus sz :=
            sub_le_half_of_ge_half hsz haGe hcaLt
          exact Nat.lt_of_lt_of_le (Nat.sub_lt hPosA Nat.zero_lt_one) hMagALe
        | succ cb' =>
          rw [hCb] at hOut
          change ¬ ((scalarModulus sz - ca - 1) + cb' + 1 < signedHalfModulus sz) at hOut
          have h1 : (scalarModulus sz - ca - 1) + 1 = scalarModulus sz - ca :=
            nat_sub_add_cancel hPosA
          have hEq : ((scalarModulus sz - ca - 1) + cb' + 1) + 1 =
              (scalarModulus sz - ca) + (cb' + 1) := by
            calc
              ((scalarModulus sz - ca - 1) + cb' + 1) + 1
                = ((scalarModulus sz - ca - 1) + 1) + (cb' + 1) := by
                    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
              _ = (scalarModulus sz - ca) + (cb' + 1) := by rw [h1]
          rw [← hEq]
          exact Nat.lt_succ_of_le (Nat.le_of_not_lt hOut)
      have hLtHalf : ca - cb < signedHalfModulus sz := by
        have hTot : (ca - cb) + ((scalarModulus sz - ca) + cb) = scalarModulus sz := by
          have h1 : (ca - cb) + ((scalarModulus sz - ca) + cb) =
              ((ca - cb) + cb) + (scalarModulus sz - ca) := by
            simp only [Nat.add_assoc, Nat.add_comm]
          rw [h1, nat_sub_add_cancel hCbLeCa, Nat.add_comm ca,
            nat_sub_add_cancel (Nat.le_of_lt hcaLt)]
        have hLt : (ca - cb) + signedHalfModulus sz <
            signedHalfModulus sz + signedHalfModulus sz := by
          calc
            (ca - cb) + signedHalfModulus sz
              < (ca - cb) + ((scalarModulus sz - ca) + cb) := Nat.add_lt_add_left hSumGt _
            _ = scalarModulus sz := hTot
            _ = signedHalfModulus sz + signedHalfModulus sz := hM2
        exact Nat.lt_of_add_lt_add_right hLt
      rw [isSignedNegative_eq_true_of_ge_half hsz haGe hcaLt,
        isSignedNegative_eq_false_of_lt_half hbHalf,
        Nat.ble_eq_true_of_le hCbLeCa]
      dsimp only
      rw [wrapScalarBits_of_lt hSubLtM, isSignedNegative_eq_false_of_lt_half hLtHalf]

/-- Converse of `signedOverflowMul_eq_false_of_inSignedRange`: signed
multiplication overflows whenever the mathematical product falls outside
`inSignedRange sz`. -/
theorem signedOverflowMul_eq_true_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩)) :
    signedOverflowMul a b sz = true := by
  have hm : 0 < scalarModulus sz := scalarModulus_pos sz
  have hHalfPos : 0 < signedHalfModulus sz := signedHalfModulus_pos hsz
  have hcaLt : wrapScalarBits a (scalarModulus sz) < scalarModulus sz := wrapScalarBits_lt a hm
  have hcbLt : wrapScalarBits b (scalarModulus sz) < scalarModulus sz := wrapScalarBits_lt b hm
  unfold signedOverflowMul
  rw [nat_beq_zero_false_of_ne hsz]
  dsimp only
  rw [← decodeScalar_wrapScalarBits true sz a, ← decodeScalar_wrapScalarBits true sz b] at hOut
  generalize hCaDef : wrapScalarBits a (scalarModulus sz) = ca at hcaLt hOut ⊢
  generalize hCbDef : wrapScalarBits b (scalarModulus sz) = cb at hcbLt hOut ⊢
  cases Nat.lt_or_ge ca (signedHalfModulus sz) with
  | inl haHalf =>
    rw [isSignedNegative_eq_false_of_lt_half haHalf]
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      rw [isSignedNegative_eq_false_of_lt_half hbHalf]
      dsimp only
      rw [decodeScalar_signed_of_lt_half hsz haHalf, decodeScalar_signed_of_lt_half hsz hbHalf,
        int_ofNat_mul] at hOut
      have hGe : signedHalfModulus sz ≤ Nat.mul ca cb := Nat.le_of_not_lt hOut
      have hNe : Nat.mul ca cb ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hHalfPos hGe)
      rw [nat_beq_zero_false_of_ne hNe]
      exact Nat.ble_eq_true_of_le hGe
    | inr hbGe =>
      rw [isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt]
      dsimp only
      rw [decodeScalar_signed_of_lt_half hsz haHalf,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt] at hOut
      cases ca with
      | zero =>
        exfalso; apply hOut
        have hZ : Int.ofNat 0 * Int.negSucc (scalarModulus sz - cb - 1) = Int.ofNat 0 := by
          change Int.negOfNat (0 * _) = _; rw [Nat.zero_mul]; rfl
        rw [hZ]; exact hHalfPos
      | succ ca' =>
        have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
        have hProdPos : 0 < (ca' + 1) * (scalarModulus sz - cb) :=
          nat_mul_pos (Nat.zero_lt_succ ca') hPosB
        have hProdEq : Int.ofNat (ca' + 1) * Int.negSucc (scalarModulus sz - cb - 1) =
            Int.negSucc ((ca' + 1) * (scalarModulus sz - cb) - 1) := by
          change Int.negOfNat ((ca' + 1) * ((scalarModulus sz - cb - 1) + 1)) = _
          rw [nat_sub_add_cancel hPosB]
          cases hP : (ca' + 1) * (scalarModulus sz - cb) with
          | zero => rw [hP] at hProdPos; nomatch hProdPos
          | succ k => rfl
        rw [hProdEq] at hOut
        have hGt : signedHalfModulus sz < (ca' + 1) * (scalarModulus sz - cb) := by
          have h1 : signedHalfModulus sz ≤ (ca' + 1) * (scalarModulus sz - cb) - 1 :=
            Nat.le_of_not_lt hOut
          have h2 : signedHalfModulus sz < ((ca' + 1) * (scalarModulus sz - cb) - 1) + 1 :=
            Nat.lt_succ_of_le h1
          rwa [nat_sub_add_cancel hProdPos] at h2
        change (match Nat.beq ((ca' + 1) * (scalarModulus sz - cb)) 0 with
          | true => false
          | false => Bool.not (Nat.ble ((ca' + 1) * (scalarModulus sz - cb))
              (signedHalfModulus sz))) = true
        rw [nat_beq_zero_false_of_ne (Nat.ne_of_gt hProdPos),
          (nat_ble_false_iff ((ca' + 1) * (scalarModulus sz - cb)) (signedHalfModulus sz)).mpr hGt]
        rfl
  | inr haGe =>
    rw [isSignedNegative_eq_true_of_ge_half hsz haGe hcaLt]
    cases Nat.lt_or_ge cb (signedHalfModulus sz) with
    | inl hbHalf =>
      rw [isSignedNegative_eq_false_of_lt_half hbHalf]
      dsimp only
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_lt_half hsz hbHalf] at hOut
      cases cb with
      | zero =>
        exfalso; apply hOut
        have hZ : Int.negSucc (scalarModulus sz - ca - 1) * Int.ofNat 0 = Int.ofNat 0 := by
          change Int.negOfNat (((scalarModulus sz - ca - 1) + 1) * 0) = _
          rw [Nat.mul_zero]; rfl
        rw [hZ]; exact hHalfPos
      | succ cb' =>
        have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
        have hProdPos : 0 < (scalarModulus sz - ca) * (cb' + 1) :=
          nat_mul_pos hPosA (Nat.zero_lt_succ cb')
        have hProdEq : Int.negSucc (scalarModulus sz - ca - 1) * Int.ofNat (cb' + 1) =
            Int.negSucc ((scalarModulus sz - ca) * (cb' + 1) - 1) := by
          change Int.negOfNat (((scalarModulus sz - ca - 1) + 1) * (cb' + 1)) = _
          rw [nat_sub_add_cancel hPosA]
          cases hP : (scalarModulus sz - ca) * (cb' + 1) with
          | zero => rw [hP] at hProdPos; nomatch hProdPos
          | succ k => rfl
        rw [hProdEq] at hOut
        have hGt : signedHalfModulus sz < (scalarModulus sz - ca) * (cb' + 1) := by
          have h1 : signedHalfModulus sz ≤ (scalarModulus sz - ca) * (cb' + 1) - 1 :=
            Nat.le_of_not_lt hOut
          have h2 : signedHalfModulus sz < ((scalarModulus sz - ca) * (cb' + 1) - 1) + 1 :=
            Nat.lt_succ_of_le h1
          rwa [nat_sub_add_cancel hProdPos] at h2
        change (match Nat.beq ((scalarModulus sz - ca) * (cb' + 1)) 0 with
          | true => false
          | false => Bool.not (Nat.ble ((scalarModulus sz - ca) * (cb' + 1))
              (signedHalfModulus sz))) = true
        rw [nat_beq_zero_false_of_ne (Nat.ne_of_gt hProdPos),
          (nat_ble_false_iff ((scalarModulus sz - ca) * (cb' + 1)) (signedHalfModulus sz)).mpr hGt]
        rfl
    | inr hbGe =>
      rw [isSignedNegative_eq_true_of_ge_half hsz hbGe hcbLt]
      dsimp only
      rw [decodeScalar_signed_of_ge_half hsz haGe hcaLt,
        decodeScalar_signed_of_ge_half hsz hbGe hcbLt] at hOut
      have hPosA : 0 < scalarModulus sz - ca := Nat.sub_pos_of_lt hcaLt
      have hPosB : 0 < scalarModulus sz - cb := Nat.sub_pos_of_lt hcbLt
      have hGe : signedHalfModulus sz ≤ (scalarModulus sz - ca) * (scalarModulus sz - cb) := by
        have hEq : ((scalarModulus sz - ca - 1) + 1) * ((scalarModulus sz - cb - 1) + 1) =
            (scalarModulus sz - ca) * (scalarModulus sz - cb) := by
          rw [nat_sub_add_cancel hPosA, nat_sub_add_cancel hPosB]
        change ¬ (((scalarModulus sz - ca - 1) + 1) * ((scalarModulus sz - cb - 1) + 1) <
          signedHalfModulus sz) at hOut
        rw [hEq] at hOut
        exact Nat.le_of_not_lt hOut
      have hNe : Nat.mul (scalarModulus sz - ca) (scalarModulus sz - cb) ≠ 0 :=
        Nat.ne_of_gt (nat_mul_pos hPosA hPosB)
      change (match Nat.beq (Nat.mul (scalarModulus sz - ca) (scalarModulus sz - cb)) 0 with
        | true => false
        | false => Nat.ble (signedHalfModulus sz)
            (Nat.mul (scalarModulus sz - ca) (scalarModulus sz - cb))) = true
      rw [nat_beq_zero_false_of_ne hNe]
      exact Nat.ble_eq_true_of_le hGe

/-! #### Unchecked Arithmetic UB Lemmas (Unsigned & Signed) -/

theorem evalScalarBinOp_addUnchecked_unsigned_ub_of_ge {sz a b : Nat} (hsz : sz ≠ 0)
    (hGe : scalarModulus sz ≤ a + b) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .addUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem false = .ub := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  change (match Nat.ble (scalarModulus sz) (a + b) with
    | true => RvalueEvalResult.ub | false => _) = .ub
  rw [Nat.ble_eq_true_of_le hGe]

theorem evalScalarBinOp_subUnchecked_unsigned_ub_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (hLt : a < b) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem false = .ub := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [(nat_ble_false_iff b a).mpr hLt]

theorem evalScalarBinOp_mulUnchecked_unsigned_ub_of_ge {sz a b : Nat} (hsz : sz ≠ 0)
    (hGe : scalarModulus sz ≤ a * b) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem false = .ub := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  change (match Nat.ble (scalarModulus sz) (a * b) with
    | true => RvalueEvalResult.ub | false => _) = .ub
  rw [Nat.ble_eq_true_of_le hGe]

theorem evalUncheckedAdd_unsigned_ub_of_ge {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz) (hGe : scalarModulus sz ≤ a + b) :
    evalUncheckedAdd ⟨a, sz⟩ ⟨b, sz⟩ false = none := by
  unfold evalUncheckedAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb]
  change (match Nat.ble (scalarModulus sz) (a + b) with | true => none | false => _) = none
  rw [Nat.ble_eq_true_of_le hGe]

theorem evalUncheckedSub_unsigned_ub_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz) (hLt : a < b) :
    evalUncheckedSub ⟨a, sz⟩ ⟨b, sz⟩ false = none := by
  unfold evalUncheckedSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb, (nat_ble_false_iff b a).mpr hLt]
  rfl

theorem evalUncheckedMul_unsigned_ub_of_ge {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz) (hGe : scalarModulus sz ≤ a * b) :
    evalUncheckedMul ⟨a, sz⟩ ⟨b, sz⟩ false = none := by
  unfold evalUncheckedMul
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb]
  change (match Nat.ble (scalarModulus sz) (a * b) with | true => none | false => _) = none
  rw [Nat.ble_eq_true_of_le hGe]

theorem evalScalarBinOp_addUnchecked_signed_ub_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .addUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem true = .ub := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowAdd_eq_true_of_not_inSignedRange hsz hOut]

theorem evalScalarBinOp_subUnchecked_signed_ub_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem true = .ub := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowSub_eq_true_of_not_inSignedRange hsz hOut]

theorem evalScalarBinOp_mulUnchecked_signed_ub_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulUnchecked ⟨a, sz⟩ ⟨b, sz⟩ locals mem true = .ub := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowMul_eq_true_of_not_inSignedRange hsz hOut]

theorem evalUncheckedAdd_signed_ub_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩)) :
    evalUncheckedAdd ⟨a, sz⟩ ⟨b, sz⟩ true = none := by
  have hOutW :
      ¬ inSignedRange sz (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ +
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]; exact hOut
  unfold evalUncheckedAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowAdd_eq_true_of_not_inSignedRange hsz hOutW]
  rfl

theorem evalUncheckedSub_signed_ub_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩)) :
    evalUncheckedSub ⟨a, sz⟩ ⟨b, sz⟩ true = none := by
  have hOutW :
      ¬ inSignedRange sz (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ -
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]; exact hOut
  unfold evalUncheckedSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowSub_eq_true_of_not_inSignedRange hsz hOutW]
  rfl

theorem evalUncheckedMul_signed_ub_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩)) :
    evalUncheckedMul ⟨a, sz⟩ ⟨b, sz⟩ true = none := by
  have hOutW :
      ¬ inSignedRange sz (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ *
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]; exact hOut
  unfold evalUncheckedMul
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowMul_eq_true_of_not_inSignedRange hsz hOutW]
  rfl

/-! #### Checked `*WithOverflow` Closed Forms (`evalScalarBinOp .{add,sub,mul}WithOverflow`) -/

theorem evalScalarBinOp_addWithOverflow_unsigned_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (h : a + b < scalarModulus sz) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .addWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.aggregate 0 [.scalar ⟨a + b, sz⟩, .scalar ⟨0, 1⟩]) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  change RvalueEvalResult.ok (.aggregate 0
    [.scalar ⟨wrapScalarBits (a + b) (scalarModulus sz), sz⟩,
     .scalar ⟨match Nat.ble (scalarModulus sz) (a + b) with | true => 1 | false => 0, 1⟩])
    locals mem = _
  rw [wrapScalarBits_of_lt h, (nat_ble_false_iff (scalarModulus sz) (a + b)).mpr h]

theorem evalScalarBinOp_addWithOverflow_unsigned_of_ge {sz a b : Nat} (hsz : sz ≠ 0)
    (hGe : scalarModulus sz ≤ a + b) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .addWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.aggregate 0 [.scalar ⟨Nat.mod (a + b) (scalarModulus sz), sz⟩, .scalar ⟨1, 1⟩])
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  change RvalueEvalResult.ok (.aggregate 0
    [.scalar ⟨wrapScalarBits (a + b) (scalarModulus sz), sz⟩,
     .scalar ⟨match Nat.ble (scalarModulus sz) (a + b) with | true => 1 | false => 0, 1⟩])
    locals mem = _
  rw [wrapScalarBits_eq_mod, Nat.ble_eq_true_of_le hGe]

theorem evalScalarBinOp_subWithOverflow_unsigned_of_le {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hLe : b ≤ a) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.aggregate 0 [.scalar ⟨a - b, sz⟩, .scalar ⟨0, 1⟩]) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [Nat.ble_eq_true_of_le hLe]
  change RvalueEvalResult.ok (.aggregate 0
    [.scalar ⟨wrapScalarBits (a - b) (scalarModulus sz), sz⟩, .scalar ⟨0, 1⟩]) locals mem = _
  rw [wrapScalarBits_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

theorem evalScalarBinOp_subWithOverflow_unsigned_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz) (hLt : a < b)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.aggregate 0
        [.scalar ⟨Nat.mod (a + (scalarModulus sz - b)) (scalarModulus sz), sz⟩,
         .scalar ⟨1, 1⟩]) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [(nat_ble_false_iff b a).mpr hLt]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb, wrapScalarBits_eq_mod]
  change RvalueEvalResult.ok (.aggregate 0
    [.scalar ⟨Nat.mod (scalarModulus sz + a - b) (scalarModulus sz), sz⟩,
     .scalar ⟨1, 1⟩]) locals mem = _
  have hEq : scalarModulus sz + a - b = a + (scalarModulus sz - b) := by
    rw [Nat.add_comm (scalarModulus sz) a, Nat.add_sub_assoc (Nat.le_of_lt hb)]
  rw [hEq]

theorem evalScalarBinOp_mulWithOverflow_unsigned_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (h : a * b < scalarModulus sz) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.aggregate 0 [.scalar ⟨a * b, sz⟩, .scalar ⟨0, 1⟩]) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  change RvalueEvalResult.ok (.aggregate 0
    [.scalar ⟨wrapScalarBits (a * b) (scalarModulus sz), sz⟩,
     .scalar ⟨match Nat.ble (scalarModulus sz) (a * b) with | true => 1 | false => 0, 1⟩])
    locals mem = _
  rw [wrapScalarBits_of_lt h, (nat_ble_false_iff (scalarModulus sz) (a * b)).mpr h]

theorem evalScalarBinOp_mulWithOverflow_unsigned_of_ge {sz a b : Nat} (hsz : sz ≠ 0)
    (hGe : scalarModulus sz ≤ a * b) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.aggregate 0 [.scalar ⟨Nat.mod (a * b) (scalarModulus sz), sz⟩, .scalar ⟨1, 1⟩])
        locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  change RvalueEvalResult.ok (.aggregate 0
    [.scalar ⟨wrapScalarBits (a * b) (scalarModulus sz), sz⟩,
     .scalar ⟨match Nat.ble (scalarModulus sz) (a * b) with | true => 1 | false => 0, 1⟩])
    locals mem = _
  rw [wrapScalarBits_eq_mod, Nat.ble_eq_true_of_le hGe]

theorem evalScalarBinOp_addWithOverflow_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .addWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.aggregate 0
        [.scalar ⟨encodeScalarBits sz
          (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩), sz⟩,
         .scalar ⟨0, 1⟩]) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowAdd_eq_false_of_inSignedRange hsz hRange]
  dsimp only
  apply congrArg (fun bits => RvalueEvalResult.ok
    (.aggregate 0 [.scalar ⟨bits, sz⟩, .scalar ⟨0, 1⟩]) locals mem)
  rw [encodeScalarBits_add, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
    nat_mod_add_mod, nat_add_mod_mod]
  rfl

theorem evalScalarBinOp_addWithOverflow_signed_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .addWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.aggregate 0
        [.scalar ⟨encodeScalarBits sz
          (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩), sz⟩,
         .scalar ⟨1, 1⟩]) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowAdd_eq_true_of_not_inSignedRange hsz hOut]
  dsimp only
  apply congrArg (fun bits => RvalueEvalResult.ok
    (.aggregate 0 [.scalar ⟨bits, sz⟩, .scalar ⟨1, 1⟩]) locals mem)
  rw [encodeScalarBits_add, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
    nat_mod_add_mod, nat_add_mod_mod]
  rfl

theorem evalScalarBinOp_subWithOverflow_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.aggregate 0
        [.scalar ⟨encodeScalarBits sz
          (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩), sz⟩,
         .scalar ⟨0, 1⟩]) locals mem := by
  have hWrap := evalWrappingSub_eq true hsz (a := a) (b := b)
  unfold evalWrappingSub at hWrap
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz] at hWrap
  dsimp only at hWrap
  injection hWrap with hSc
  injection hSc with hBits
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowSub_eq_false_of_inSignedRange hsz hRange]
  exact congrArg (fun bits => RvalueEvalResult.ok
    (.aggregate 0 [.scalar ⟨bits, sz⟩, .scalar ⟨0, 1⟩]) locals mem) hBits

theorem evalScalarBinOp_subWithOverflow_signed_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.aggregate 0
        [.scalar ⟨encodeScalarBits sz
          (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩), sz⟩,
         .scalar ⟨1, 1⟩]) locals mem := by
  have hWrap := evalWrappingSub_eq true hsz (a := a) (b := b)
  unfold evalWrappingSub at hWrap
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz] at hWrap
  dsimp only at hWrap
  injection hWrap with hSc
  injection hSc with hBits
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowSub_eq_true_of_not_inSignedRange hsz hOut]
  exact congrArg (fun bits => RvalueEvalResult.ok
    (.aggregate 0 [.scalar ⟨bits, sz⟩, .scalar ⟨1, 1⟩]) locals mem) hBits

theorem evalScalarBinOp_mulWithOverflow_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.aggregate 0
        [.scalar ⟨encodeScalarBits sz
          (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩), sz⟩,
         .scalar ⟨0, 1⟩]) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowMul_eq_false_of_inSignedRange hsz hRange]
  dsimp only
  apply congrArg (fun bits => RvalueEvalResult.ok
    (.aggregate 0 [.scalar ⟨bits, sz⟩, .scalar ⟨0, 1⟩]) locals mem)
  rw [encodeScalarBits_mul, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
    nat_mul_mod_left_reduce, nat_mul_mod_right_reduce]
  rfl

theorem evalScalarBinOp_mulWithOverflow_signed_of_not_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.aggregate 0
        [.scalar ⟨encodeScalarBits sz
          (decodeScalar true ⟨a, sz⟩ * decodeScalar true ⟨b, sz⟩), sz⟩,
         .scalar ⟨1, 1⟩]) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowMul_eq_true_of_not_inSignedRange hsz hOut]
  dsimp only
  apply congrArg (fun bits => RvalueEvalResult.ok
    (.aggregate 0 [.scalar ⟨bits, sz⟩, .scalar ⟨1, 1⟩]) locals mem)
  rw [encodeScalarBits_mul, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar,
    wrapScalarBits_eq_mod, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod,
    nat_mul_mod_left_reduce, nat_mul_mod_right_reduce]
  rfl

/-! #### Sign-Extension Casts (`signExtendBits`) & Signed Comparisons (`signedLt` / `signedLe`) -/

theorem scalarModulus_le_of_le : ∀ {s d : Nat}, s ≤ d → scalarModulus s ≤ scalarModulus d := by
  intro s d h
  have hDiff : s + (d - s) = d := by rw [Nat.add_comm]; exact nat_sub_add_cancel h
  rw [← hDiff]
  induction (d - s) with
  | zero => rw [Nat.add_zero]; exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.add_succ, scalarModulus_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by decide))

theorem signedHalfModulus_le_of_le {s d : Nat} (hs : s ≠ 0) (h : s ≤ d) :
    signedHalfModulus s ≤ signedHalfModulus d := by
  have hd : d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hs) h)
  have hMod : 2 * signedHalfModulus s ≤ 2 * signedHalfModulus d := by
    rw [← scalarModulus_eq_two_mul_half hs, ← scalarModulus_eq_two_mul_half hd]
    exact scalarModulus_le_of_le h
  exact Nat.le_of_mul_le_mul_left hMod (by decide)

theorem signExtendBits_of_ge {a src dst : Nat} (h : dst ≤ src) :
    signExtendBits a src dst =
      Nat.mod (Nat.mod a (scalarModulus src)) (scalarModulus dst) := by
  unfold signExtendBits
  dsimp only
  rw [Nat.ble_eq_true_of_le h, wrapScalarBits_eq_mod, wrapScalarBits_eq_mod]

theorem signExtendBits_of_lt_half {a src dst : Nat}
    (ha : a < signedHalfModulus src) (hLe : src ≤ dst) :
    signExtendBits a src dst = a := by
  have hsrc : src ≠ 0 := by
    intro h0; rw [h0] at ha; nomatch ha
  have haM : a < scalarModulus src := Nat.lt_trans ha (signedHalfModulus_lt_modulus hsrc)
  unfold signExtendBits
  dsimp only
  rw [wrapScalarBits_of_lt haM]
  cases Nat.lt_or_eq_of_le hLe with
  | inl hlt =>
    rw [(nat_ble_false_iff dst src).mpr hlt]
    dsimp only
    rw [isSignedNegative_eq_false_of_lt_half ha]
  | inr heq =>
    subst heq
    rw [Nat.ble_eq_true_of_le (Nat.le_refl src), wrapScalarBits_of_lt haM]

theorem signExtendBits_of_ge_half {a src dst : Nat} (hsrc : src ≠ 0)
    (hGe : signedHalfModulus src ≤ a) (hLt : a < scalarModulus src) (hLe : src ≤ dst) :
    signExtendBits a src dst = (scalarModulus dst - scalarModulus src) + a := by
  unfold signExtendBits
  dsimp only
  rw [wrapScalarBits_of_lt hLt]
  cases Nat.lt_or_eq_of_le hLe with
  | inl hlt =>
    rw [(nat_ble_false_iff dst src).mpr hlt]
    dsimp only
    rw [isSignedNegative_eq_true_of_ge_half hsrc hGe hLt]
    rfl
  | inr heq =>
    subst heq
    rw [Nat.ble_eq_true_of_le (Nat.le_refl src), wrapScalarBits_of_lt hLt,
      Nat.sub_self, Nat.zero_add]

/-- Widening two's-complement sign extension (`0 < src ≤ dst`) preserves
`decodeScalar true` exactly, over abstract moduli (zero `2^128` unfolding). -/
theorem decodeScalar_signExtendBits_of_le {a src dst : Nat} (hsrc : src ≠ 0) (hLe : src ≤ dst) :
    decodeScalar true ⟨signExtendBits a src dst, dst⟩ = decodeScalar true ⟨a, src⟩ := by
  have hdst : dst ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hsrc) hLe)
  have hmSrc : 0 < scalarModulus src := scalarModulus_pos src
  let ca := wrapScalarBits a (scalarModulus src)
  have hcaLt : ca < scalarModulus src := wrapScalarBits_lt a hmSrc
  have hSE : signExtendBits a src dst = signExtendBits ca src dst := by
    unfold signExtendBits; dsimp only [ca]; rw [wrapScalarBits_idem]
  rw [hSE, ← decodeScalar_wrapScalarBits true src a]
  change decodeScalar true ⟨signExtendBits ca src dst, dst⟩ = decodeScalar true ⟨ca, src⟩
  cases Nat.lt_or_ge ca (signedHalfModulus src) with
  | inl haHalf =>
    rw [signExtendBits_of_lt_half haHalf hLe,
      decodeScalar_signed_of_lt_half hsrc haHalf,
      decodeScalar_signed_of_lt_half hdst
        (Nat.lt_of_lt_of_le haHalf (signedHalfModulus_le_of_le hsrc hLe))]
  | inr haGe =>
    rw [signExtendBits_of_ge_half hsrc haGe hcaLt hLe,
      decodeScalar_signed_of_ge_half hsrc haGe hcaLt]
    have hModLe : scalarModulus src ≤ scalarModulus dst := scalarModulus_le_of_le hLe
    have hExtLt : (scalarModulus dst - scalarModulus src) + ca < scalarModulus dst := by
      have h1 : (scalarModulus dst - scalarModulus src) + ca <
          (scalarModulus dst - scalarModulus src) + scalarModulus src :=
        Nat.add_lt_add_left hcaLt _
      rwa [nat_sub_add_cancel hModLe] at h1
    have hExtGe : signedHalfModulus dst ≤ (scalarModulus dst - scalarModulus src) + ca := by
      have hM2d : scalarModulus dst = signedHalfModulus dst + signedHalfModulus dst := by
        rw [scalarModulus_eq_two_mul_half hdst, Nat.two_mul]
      have hM2s : scalarModulus src = signedHalfModulus src + signedHalfModulus src := by
        rw [scalarModulus_eq_two_mul_half hsrc, Nat.two_mul]
      have hHalfLe : signedHalfModulus src ≤ signedHalfModulus dst :=
        signedHalfModulus_le_of_le hsrc hLe
      have hAdd : signedHalfModulus dst + scalarModulus src ≤
          ((scalarModulus dst - scalarModulus src) + ca) + scalarModulus src := by
        have h1 : ((scalarModulus dst - scalarModulus src) + ca) + scalarModulus src =
            scalarModulus dst + ca := by
          rw [Nat.add_assoc, Nat.add_comm ca, ← Nat.add_assoc, nat_sub_add_cancel hModLe]
        rw [h1, hM2d, hM2s]
        have h2 : signedHalfModulus dst + (signedHalfModulus src + signedHalfModulus src) ≤
            (signedHalfModulus dst + signedHalfModulus dst) + ca := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left (Nat.add_le_add hHalfLe haGe) _
        exact h2
      exact Nat.le_of_add_le_add_right hAdd
    rw [decodeScalar_signed_of_ge_half hdst hExtGe hExtLt]
    have hDiffEq : scalarModulus dst - ((scalarModulus dst - scalarModulus src) + ca) =
        scalarModulus src - ca := by
      have h1 : ((scalarModulus dst - scalarModulus src) + ca) + (scalarModulus src - ca) =
          scalarModulus dst := by
        rw [Nat.add_assoc, Nat.add_comm ca, nat_sub_add_cancel (Nat.le_of_lt hcaLt),
          nat_sub_add_cancel hModLe]
      have hSub := congrArg (fun z => z - ((scalarModulus dst - scalarModulus src) + ca)) h1
      rw [Nat.add_comm ((scalarModulus dst - scalarModulus src) + ca), Nat.add_sub_cancel] at hSub
      exact hSub.symm
    rw [hDiffEq]

/-- Abstract-modulus signed `<` between a negative and a non-negative scalar is `true`. -/
theorem signedLt_of_neg_nonneg {sz a b : Nat} (hsz : sz ≠ 0)
    (haGe : signedHalfModulus sz ≤ a) (haLt : a < scalarModulus sz)
    (hbHalf : b < signedHalfModulus sz) :
    signedLt a b sz = true := by
  have hbLt : b < scalarModulus sz := Nat.lt_trans hbHalf (signedHalfModulus_lt_modulus hsz)
  unfold signedLt
  dsimp only
  rw [wrapScalarBits_of_lt haLt, wrapScalarBits_of_lt hbLt,
    isSignedNegative_eq_true_of_ge_half hsz haGe haLt,
    isSignedNegative_eq_false_of_lt_half hbHalf]

/-- Abstract-modulus signed `<` between a non-negative and a negative scalar is `false`. -/
theorem signedLt_of_nonneg_neg {sz a b : Nat} (hsz : sz ≠ 0)
    (haHalf : a < signedHalfModulus sz)
    (hbGe : signedHalfModulus sz ≤ b) (hbLt : b < scalarModulus sz) :
    signedLt a b sz = false := by
  have haLt : a < scalarModulus sz := Nat.lt_trans haHalf (signedHalfModulus_lt_modulus hsz)
  unfold signedLt
  dsimp only
  rw [wrapScalarBits_of_lt haLt, wrapScalarBits_of_lt hbLt,
    isSignedNegative_eq_false_of_lt_half haHalf,
    isSignedNegative_eq_true_of_ge_half hsz hbGe hbLt]

/-- Abstract-modulus signed `<` between two non-negative scalars reduces to `Nat` `<`. -/
theorem signedLt_of_nonneg_nonneg {sz a b : Nat} (hsz : sz ≠ 0)
    (haHalf : a < signedHalfModulus sz) (hbHalf : b < signedHalfModulus sz) :
    signedLt a b sz = Bool.not (Nat.ble b a) := by
  have haLt : a < scalarModulus sz := Nat.lt_trans haHalf (signedHalfModulus_lt_modulus hsz)
  have hbLt : b < scalarModulus sz := Nat.lt_trans hbHalf (signedHalfModulus_lt_modulus hsz)
  unfold signedLt
  dsimp only
  rw [wrapScalarBits_of_lt haLt, wrapScalarBits_of_lt hbLt,
    isSignedNegative_eq_false_of_lt_half haHalf,
    isSignedNegative_eq_false_of_lt_half hbHalf]

/-- Abstract-modulus signed `<` between two negative scalars reduces to unsigned bit order. -/
theorem signedLt_of_neg_neg {sz a b : Nat} (hsz : sz ≠ 0)
    (haGe : signedHalfModulus sz ≤ a) (haLt : a < scalarModulus sz)
    (hbGe : signedHalfModulus sz ≤ b) (hbLt : b < scalarModulus sz) :
    signedLt a b sz = Bool.not (Nat.ble b a) := by
  unfold signedLt
  dsimp only
  rw [wrapScalarBits_of_lt haLt, wrapScalarBits_of_lt hbLt,
    isSignedNegative_eq_true_of_ge_half hsz haGe haLt,
    isSignedNegative_eq_true_of_ge_half hsz hbGe hbLt]

/-- Width-parametric signed `evalScalarBinOp .lt` closed form when `lhs` is
negative and `rhs` is non-negative (`boolToScalar true = ⟨1, 1⟩`). -/
theorem evalScalarBinOp_lt_signed_of_neg_nonneg {sz a b : Nat} (hsz : sz ≠ 0)
    (haGe : signedHalfModulus sz ≤ a) (haLt : a < scalarModulus sz)
    (hbHalf : b < signedHalfModulus sz)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .lt ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar ⟨1, 1⟩) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedLt_of_neg_nonneg hsz haGe haLt hbHalf]
  rfl

/-- Width-parametric signed `evalScalarBinOp .le` closed form when `lhs` is
negative and `rhs` is non-negative (`boolToScalar true = ⟨1, 1⟩`). -/
theorem evalScalarBinOp_le_signed_of_neg_nonneg {sz a b : Nat} (hsz : sz ≠ 0)
    (haGe : signedHalfModulus sz ≤ a) (haLt : a < scalarModulus sz)
    (hbHalf : b < signedHalfModulus sz)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .le ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar ⟨1, 1⟩) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  unfold signedLe
  rw [signedLt_of_nonneg_neg hsz hbHalf haGe haLt]
  rfl

private theorem nat_lt_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le fun hle => by
    rw [Nat.ble_eq_true_of_le hle] at h
    nomatch h

private theorem nat_ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_le_of_gt h (Nat.le_of_ble_eq_true hb))

private theorem int_ofNat_lt_ofNat_of_lt {m n : Nat} (h : m < n) :
    Int.ofNat m < Int.ofNat n := by
  change Int.NonNeg (Int.ofNat n - (Int.ofNat m + 1))
  change Int.NonNeg (Int.subNatNat n (m + 1))
  rw [Int.subNatNat_of_le h]
  exact Int.NonNeg.mk (n - (m + 1))

private theorem int_not_ofNat_lt_ofNat_of_le {m n : Nat} (h : n ≤ m) :
    ¬ (Int.ofNat m < Int.ofNat n) := by
  intro hLt
  change Int.NonNeg (Int.subNatNat n (m + 1)) at hLt
  have hSub : Int.subNatNat n (m + 1) = Int.negSucc (m - n) := by
    unfold Int.subNatNat
    rw [Nat.succ_sub h]
  rw [hSub] at hLt
  cases hLt

private theorem int_negSucc_lt_ofNat (m n : Nat) :
    Int.negSucc m < Int.ofNat n := by
  change Int.NonNeg (Int.ofNat n - (Int.negSucc m + 1))
  cases m with
  | zero =>
    change Int.NonNeg (Int.ofNat n)
    exact Int.NonNeg.mk n
  | succ m' =>
    change Int.NonNeg (Int.ofNat (n + (m' + 1)))
    exact Int.NonNeg.mk (n + (m' + 1))

private theorem int_not_ofNat_lt_negSucc (m n : Nat) :
    ¬ (Int.ofNat m < Int.negSucc n) := by
  intro hLt
  change Int.NonNeg (Int.negSucc n - Int.ofNat (m + 1)) at hLt
  change Int.NonNeg (Int.negSucc (n + (m + 1))) at hLt
  cases hLt

private theorem int_negSucc_lt_negSucc_of_gt {m n : Nat} (h : n < m) :
    Int.negSucc m < Int.negSucc n := by
  change Int.NonNeg (Int.negSucc n - (Int.negSucc m + 1))
  cases m with
  | zero => nomatch h
  | succ m' =>
    have hLe : n ≤ m' := Nat.le_of_lt_succ h
    change Int.NonNeg (Int.subNatNat (m' + 1) (n + 1))
    rw [Int.subNatNat_of_le (Nat.succ_le_succ hLe)]
    exact Int.NonNeg.mk ((m' + 1) - (n + 1))

private theorem int_not_negSucc_lt_negSucc_of_le {m n : Nat} (h : m ≤ n) :
    ¬ (Int.negSucc m < Int.negSucc n) := by
  intro hLt
  change Int.NonNeg (Int.negSucc n - (Int.negSucc m + 1)) at hLt
  cases m with
  | zero =>
    change Int.NonNeg (Int.negSucc n) at hLt
    cases hLt
  | succ m' =>
    change Int.NonNeg (Int.subNatNat (m' + 1) (n + 1)) at hLt
    have hSub' : Int.subNatNat (m' + 1) (n + 1) = Int.negSucc (n - m' - 1) := by
      unfold Int.subNatNat
      have hPos : 0 < n - m' := Nat.sub_pos_of_lt h
      rw [Nat.succ_sub_succ]
      generalize n - m' = d at hPos ⊢
      cases d with
      | zero => nomatch hPos
      | succ d' => rfl
    rw [hSub'] at hLt
    cases hLt

private theorem int_ofNat_le_ofNat_of_le {m n : Nat} (h : m ≤ n) :
    Int.ofNat m ≤ Int.ofNat n := by
  cases m with
  | zero =>
    change Int.NonNeg (Int.ofNat n)
    exact Int.NonNeg.mk n
  | succ m' =>
    change Int.NonNeg (Int.subNatNat n (m' + 1))
    rw [Int.subNatNat_of_le h]
    exact Int.NonNeg.mk (n - (m' + 1))

private theorem int_not_ofNat_le_ofNat_of_gt {m n : Nat} (h : n < m) :
    ¬ (Int.ofNat m ≤ Int.ofNat n) := by
  intro hLe
  cases m with
  | zero => nomatch h
  | succ m' =>
    change Int.NonNeg (Int.subNatNat n (m' + 1)) at hLe
    have hSub : Int.subNatNat n (m' + 1) = Int.negSucc (m' - n) := by
      unfold Int.subNatNat
      rw [Nat.succ_sub (Nat.le_of_lt_succ h)]
    rw [hSub] at hLe
    cases hLe

private theorem int_not_ofNat_le_negSucc (m n : Nat) :
    ¬ (Int.ofNat m ≤ Int.negSucc n) := by
  intro hLe
  cases m with
  | zero =>
    change Int.NonNeg (Int.negSucc n) at hLe
    cases hLe
  | succ m' =>
    change Int.NonNeg (Int.negSucc (n + (m' + 1))) at hLe
    cases hLe

private theorem int_le_iff_not_lt (x y : Int) :
    decide (x ≤ y) = Bool.not (decide (y < x)) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      cases h : Nat.ble m n with
      | true =>
        have hLe : m ≤ n := Nat.le_of_ble_eq_true h
        rw [decide_eq_true (int_ofNat_le_ofNat_of_le hLe),
          decide_eq_false (int_not_ofNat_lt_ofNat_of_le hLe)]
        rfl
      | false =>
        have hGt : n < m := nat_lt_of_ble_false h
        rw [decide_eq_false (int_not_ofNat_le_ofNat_of_gt hGt),
          decide_eq_true (int_ofNat_lt_ofNat_of_lt hGt)]
        rfl
    | negSucc n =>
      rw [decide_eq_false (int_not_ofNat_le_negSucc m n),
        decide_eq_true (int_negSucc_lt_ofNat n m)]
      rfl
  | negSucc m =>
    cases y with
    | ofNat n =>
      have hLe : Int.negSucc m ≤ Int.ofNat n := by
        change Int.NonNeg (Int.ofNat (n + (m + 1)))
        exact Int.NonNeg.mk (n + (m + 1))
      rw [decide_eq_true hLe, decide_eq_false (int_not_ofNat_lt_negSucc n m)]
      rfl
    | negSucc n =>
      cases h : Nat.ble n m with
      | true =>
        have hLe : n ≤ m := Nat.le_of_ble_eq_true h
        have h1 : Int.negSucc m ≤ Int.negSucc n := by
          change Int.NonNeg (Int.subNatNat (m + 1) (n + 1))
          rw [Int.subNatNat_of_le (Nat.succ_le_succ hLe)]
          exact Int.NonNeg.mk ((m + 1) - (n + 1))
        rw [decide_eq_true h1, decide_eq_false (int_not_negSucc_lt_negSucc_of_le hLe)]
        rfl
      | false =>
        have hGt : m < n := nat_lt_of_ble_false h
        have hNotLe : ¬ (Int.negSucc m ≤ Int.negSucc n) := by
          intro hLe
          change Int.NonNeg (Int.subNatNat (m + 1) (n + 1)) at hLe
          have hSub : Int.subNatNat (m + 1) (n + 1) = Int.negSucc (n - m - 1) := by
            unfold Int.subNatNat
            have hPos : 0 < n - m := Nat.sub_pos_of_lt hGt
            rw [Nat.succ_sub_succ]
            generalize n - m = d at hPos ⊢
            cases d with
            | zero => nomatch hPos
            | succ d' => rfl
          rw [hSub] at hLe
          cases hLe
        rw [decide_eq_false hNotLe, decide_eq_true (int_negSucc_lt_negSucc_of_gt hGt)]
        rfl

/-- Abstract-modulus exact equivalence between trusted `signedLt a b sz` and
`decide (decodeScalar true ⟨a, sz⟩ < decodeScalar true ⟨b, sz⟩)`, holding for
all raw bit patterns `a b : Nat` and nonzero byte widths `sz` with zero
`2^128` unfolding. -/
theorem signedLt_eq_decide_decode_lt {sz a b : Nat} (hsz : sz ≠ 0) :
    signedLt a b sz = decide (decodeScalar true ⟨a, sz⟩ < decodeScalar true ⟨b, sz⟩) := by
  have hcaLt : wrapScalarBits a (scalarModulus sz) < scalarModulus sz :=
    wrapScalarBits_lt a (scalarModulus_pos sz)
  have hcbLt : wrapScalarBits b (scalarModulus sz) < scalarModulus sz :=
    wrapScalarBits_lt b (scalarModulus_pos sz)
  have hda : decodeScalar true ⟨a, sz⟩ =
      decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ :=
    (decodeScalar_wrapScalarBits true sz a).symm
  have hdb : decodeScalar true ⟨b, sz⟩ =
      decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩ :=
    (decodeScalar_wrapScalarBits true sz b).symm
  have hLtWrap : signedLt a b sz =
      signedLt (wrapScalarBits a (scalarModulus sz))
        (wrapScalarBits b (scalarModulus sz)) sz := by
    unfold signedLt
    dsimp only
    rw [wrapScalarBits_of_lt hcaLt, wrapScalarBits_of_lt hcbLt]
  rw [hLtWrap, hda, hdb]
  cases haH : Nat.ble (signedHalfModulus sz) (wrapScalarBits a (scalarModulus sz)) with
  | false =>
    have haLtH : wrapScalarBits a (scalarModulus sz) < signedHalfModulus sz :=
      nat_lt_of_ble_false haH
    rw [decodeScalar_signed_of_lt_half hsz haLtH]
    cases hbH : Nat.ble (signedHalfModulus sz) (wrapScalarBits b (scalarModulus sz)) with
    | false =>
      have hbLtH : wrapScalarBits b (scalarModulus sz) < signedHalfModulus sz :=
        nat_lt_of_ble_false hbH
      rw [signedLt_of_nonneg_nonneg hsz haLtH hbLtH,
        decodeScalar_signed_of_lt_half hsz hbLtH]
      cases hCmp : Nat.ble (wrapScalarBits b (scalarModulus sz))
          (wrapScalarBits a (scalarModulus sz)) with
      | true =>
        rw [decide_eq_false (int_not_ofNat_lt_ofNat_of_le (Nat.le_of_ble_eq_true hCmp))]
        rfl
      | false =>
        rw [decide_eq_true (int_ofNat_lt_ofNat_of_lt (nat_lt_of_ble_false hCmp))]
        rfl
    | true =>
      have hbGeH : signedHalfModulus sz ≤ wrapScalarBits b (scalarModulus sz) :=
        Nat.le_of_ble_eq_true hbH
      rw [signedLt_of_nonneg_neg hsz haLtH hbGeH hcbLt,
        decodeScalar_signed_of_ge_half hsz hbGeH hcbLt,
        decide_eq_false (int_not_ofNat_lt_negSucc _ _)]
  | true =>
    have haGeH : signedHalfModulus sz ≤ wrapScalarBits a (scalarModulus sz) :=
      Nat.le_of_ble_eq_true haH
    rw [decodeScalar_signed_of_ge_half hsz haGeH hcaLt]
    cases hbH : Nat.ble (signedHalfModulus sz) (wrapScalarBits b (scalarModulus sz)) with
    | false =>
      have hbLtH : wrapScalarBits b (scalarModulus sz) < signedHalfModulus sz :=
        nat_lt_of_ble_false hbH
      rw [signedLt_of_neg_nonneg hsz haGeH hcaLt hbLtH,
        decodeScalar_signed_of_lt_half hsz hbLtH,
        decide_eq_true (int_negSucc_lt_ofNat _ _)]
    | true =>
      have hbGeH : signedHalfModulus sz ≤ wrapScalarBits b (scalarModulus sz) :=
        Nat.le_of_ble_eq_true hbH
      rw [signedLt_of_neg_neg hsz haGeH hcaLt hbGeH hcbLt,
        decodeScalar_signed_of_ge_half hsz hbGeH hcbLt]
      cases hCmp : Nat.ble (wrapScalarBits b (scalarModulus sz))
          (wrapScalarBits a (scalarModulus sz)) with
      | true =>
        have hba : wrapScalarBits b (scalarModulus sz) ≤
            wrapScalarBits a (scalarModulus sz) := Nat.le_of_ble_eq_true hCmp
        have hSubLe : scalarModulus sz - wrapScalarBits a (scalarModulus sz) - 1 ≤
            scalarModulus sz - wrapScalarBits b (scalarModulus sz) - 1 :=
          Nat.sub_le_sub_right (Nat.sub_le_sub_left hba (scalarModulus sz)) 1
        rw [decide_eq_false (int_not_negSucc_lt_negSucc_of_le hSubLe)]
        rfl
      | false =>
        have hab : wrapScalarBits a (scalarModulus sz) <
            wrapScalarBits b (scalarModulus sz) := nat_lt_of_ble_false hCmp
        have hPosB : 0 < scalarModulus sz - wrapScalarBits b (scalarModulus sz) :=
          Nat.sub_pos_of_lt hcbLt
        have hSubLt : scalarModulus sz - wrapScalarBits b (scalarModulus sz) <
            scalarModulus sz - wrapScalarBits a (scalarModulus sz) :=
          Nat.sub_lt_sub_left hcaLt hab
        have hSubLt1 : scalarModulus sz - wrapScalarBits b (scalarModulus sz) - 1 <
            scalarModulus sz - wrapScalarBits a (scalarModulus sz) - 1 := by
          have h1 : (scalarModulus sz - wrapScalarBits b (scalarModulus sz) - 1) + 1 =
              scalarModulus sz - wrapScalarBits b (scalarModulus sz) :=
            nat_sub_add_cancel hPosB
          have hPosA : 0 < scalarModulus sz - wrapScalarBits a (scalarModulus sz) :=
            Nat.sub_pos_of_lt hcaLt
          have h2 : (scalarModulus sz - wrapScalarBits a (scalarModulus sz) - 1) + 1 =
              scalarModulus sz - wrapScalarBits a (scalarModulus sz) :=
            nat_sub_add_cancel hPosA
          rw [← h1, ← h2] at hSubLt
          exact Nat.lt_of_succ_lt_succ hSubLt
        rw [decide_eq_true (int_negSucc_lt_negSucc_of_gt hSubLt1)]
        rfl

/-- Abstract-modulus exact equivalence between trusted `signedLe a b sz` and
`decide (decodeScalar true ⟨a, sz⟩ ≤ decodeScalar true ⟨b, sz⟩)`. -/
theorem signedLe_eq_decide_decode_le {sz a b : Nat} (hsz : sz ≠ 0) :
    signedLe a b sz = decide (decodeScalar true ⟨a, sz⟩ ≤ decodeScalar true ⟨b, sz⟩) := by
  unfold signedLe
  rw [signedLt_eq_decide_decode_lt hsz, int_le_iff_not_lt]

/-- Width-parametric signed `evalScalarBinOp .lt` closed form in terms of
`decodeScalar true`. -/
theorem evalScalarBinOp_lt_signed_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .lt ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar (boolToScalar
        (decide (decodeScalar true ⟨a, sz⟩ < decodeScalar true ⟨b, sz⟩)))) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedLt_eq_decide_decode_lt hsz]

/-- Width-parametric signed `evalScalarBinOp .le` closed form in terms of
`decodeScalar true`. -/
theorem evalScalarBinOp_le_signed_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .le ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar (boolToScalar
        (decide (decodeScalar true ⟨a, sz⟩ ≤ decodeScalar true ⟨b, sz⟩)))) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedLe_eq_decide_decode_le hsz]

/-- Width-parametric signed `evalScalarBinOp .gt` closed form in terms of
`decodeScalar true`. -/
theorem evalScalarBinOp_gt_signed_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .gt ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar (boolToScalar
        (decide (decodeScalar true ⟨b, sz⟩ < decodeScalar true ⟨a, sz⟩)))) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedLt_eq_decide_decode_lt hsz]

/-- Width-parametric signed `evalScalarBinOp .ge` closed form in terms of
`decodeScalar true`. -/
theorem evalScalarBinOp_ge_signed_eq {sz a b : Nat} (hsz : sz ≠ 0)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .ge ⟨a, sz⟩ ⟨b, sz⟩ locals mem true =
      .ok (.scalar (boolToScalar
        (decide (decodeScalar true ⟨b, sz⟩ ≤ decodeScalar true ⟨a, sz⟩)))) locals mem := by
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedLe_eq_decide_decode_le hsz]

/-! ### Saturating Arithmetic Closed Forms (`evalSaturatingAdd` / `evalSaturatingSub`) -/

/-- Width-parametric unsigned `evalSaturatingAdd` when `a + b < scalarModulus sz`. -/
theorem evalSaturatingAdd_unsigned_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz)
    (hLt : a + b < scalarModulus sz) :
    evalSaturatingAdd ⟨a, sz⟩ ⟨b, sz⟩ false = some ⟨a + b, sz⟩ := by
  unfold evalSaturatingAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb]
  have hBle : Nat.ble (scalarModulus sz) (Nat.add a b) = false := nat_ble_false_of_lt hLt
  rw [hBle]
  rfl

/-- Width-parametric unsigned `evalSaturatingAdd` clamping to `scalarModulus sz - 1`
when `scalarModulus sz ≤ a + b`. -/
theorem evalSaturatingAdd_unsigned_of_ge {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz)
    (hGe : scalarModulus sz ≤ a + b) :
    evalSaturatingAdd ⟨a, sz⟩ ⟨b, sz⟩ false = some ⟨scalarModulus sz - 1, sz⟩ := by
  unfold evalSaturatingAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb]
  have hBle : Nat.ble (scalarModulus sz) (Nat.add a b) = true := Nat.ble_eq_true_of_le hGe
  rw [hBle]
  rfl

/-- Width-parametric unsigned `evalSaturatingSub` when `b ≤ a`. -/
theorem evalSaturatingSub_unsigned_of_le {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz) (hLe : b ≤ a) :
    evalSaturatingSub ⟨a, sz⟩ ⟨b, sz⟩ false = some ⟨a - b, sz⟩ := by
  unfold evalSaturatingSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb, Nat.ble_eq_true_of_le hLe]
  rfl

/-- Width-parametric unsigned `evalSaturatingSub` clamping to `0` when `a < b`. -/
theorem evalSaturatingSub_unsigned_of_lt {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < scalarModulus sz) (hb : b < scalarModulus sz) (hLt : a < b) :
    evalSaturatingSub ⟨a, sz⟩ ⟨b, sz⟩ false = some ⟨0, sz⟩ := by
  unfold evalSaturatingSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [wrapScalarBits_of_lt ha, wrapScalarBits_of_lt hb, nat_ble_false_of_lt hLt]
  rfl

/-- Width-parametric signed `evalSaturatingAdd` when the signed sum fits in range. -/
theorem evalSaturatingAdd_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩)) :
    evalSaturatingAdd ⟨a, sz⟩ ⟨b, sz⟩ true =
      some ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩), sz⟩ := by
  have hRangeW : inSignedRange sz
      (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ +
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]
    exact hRange
  unfold evalSaturatingAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowAdd_eq_false_of_inSignedRange hsz hRangeW]
  dsimp only
  rw [encodeScalarBits_add, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar]
  show some (ScalarInt.mk (wrapScalarBits
      (Nat.add (wrapScalarBits a (scalarModulus sz)) (wrapScalarBits b (scalarModulus sz)))
      (scalarModulus sz)) sz) =
    some (ScalarInt.mk (Nat.mod
      (wrapScalarBits a (scalarModulus sz) + wrapScalarBits b (scalarModulus sz))
      (scalarModulus sz)) sz)
  rw [wrapScalarBits_eq_mod]
  rfl

/-- Width-parametric signed `evalSaturatingAdd` clamping to `T::MAX` on positive
overflow (`a < signedHalfModulus sz`). -/
theorem evalSaturatingAdd_signed_of_overflow_nonneg {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < signedHalfModulus sz)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩)) :
    evalSaturatingAdd ⟨a, sz⟩ ⟨b, sz⟩ true = some ⟨signedHalfModulus sz - 1, sz⟩ := by
  have haM : a < scalarModulus sz := Nat.lt_trans ha (signedHalfModulus_lt_modulus hsz)
  have hOutW : ¬ inSignedRange sz
      (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ +
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]
    exact hOut
  unfold evalSaturatingAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowAdd_eq_true_of_not_inSignedRange hsz hOutW]
  dsimp only
  rw [wrapScalarBits_of_lt haM, isSignedNegative_eq_false_of_lt_half ha]
  rfl

/-- Width-parametric signed `evalSaturatingAdd` clamping to `T::MIN` on negative
overflow (`signedHalfModulus sz ≤ a < scalarModulus sz`). -/
theorem evalSaturatingAdd_signed_of_overflow_neg {sz a b : Nat} (hsz : sz ≠ 0)
    (haGe : signedHalfModulus sz ≤ a) (haM : a < scalarModulus sz)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ + decodeScalar true ⟨b, sz⟩)) :
    evalSaturatingAdd ⟨a, sz⟩ ⟨b, sz⟩ true = some ⟨signedHalfModulus sz, sz⟩ := by
  have hOutW : ¬ inSignedRange sz
      (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ +
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]
    exact hOut
  unfold evalSaturatingAdd
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowAdd_eq_true_of_not_inSignedRange hsz hOutW]
  dsimp only
  rw [wrapScalarBits_of_lt haM, isSignedNegative_eq_true_of_ge_half hsz haGe haM]
  rfl

/-- Width-parametric signed `evalSaturatingSub` when the signed difference fits. -/
theorem evalSaturatingSub_signed_of_inSignedRange {sz a b : Nat} (hsz : sz ≠ 0)
    (hRange : inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩)) :
    evalSaturatingSub ⟨a, sz⟩ ⟨b, sz⟩ true =
      some ⟨encodeScalarBits sz
        (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩), sz⟩ := by
  have hRangeW : inSignedRange sz
      (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ -
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]
    exact hRange
  unfold evalSaturatingSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowSub_eq_false_of_inSignedRange hsz hRangeW]
  dsimp only
  rw [encodeScalarBits_sub, encodeScalarBits_decodeScalar, encodeScalarBits_decodeScalar]
  show some (ScalarInt.mk (wrapScalarBits
      (Nat.add (wrapScalarBits a (scalarModulus sz))
        (Nat.sub (scalarModulus sz) (wrapScalarBits b (scalarModulus sz))))
      (scalarModulus sz)) sz) =
    some (ScalarInt.mk (Nat.mod (wrapScalarBits a (scalarModulus sz) +
      (scalarModulus sz - wrapScalarBits b (scalarModulus sz)))
      (scalarModulus sz)) sz)
  rw [wrapScalarBits_eq_mod]
  rfl

/-- Width-parametric signed `evalSaturatingSub` clamping to `T::MAX` on positive
overflow (`a < signedHalfModulus sz`). -/
theorem evalSaturatingSub_signed_of_overflow_nonneg {sz a b : Nat} (hsz : sz ≠ 0)
    (ha : a < signedHalfModulus sz)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩)) :
    evalSaturatingSub ⟨a, sz⟩ ⟨b, sz⟩ true = some ⟨signedHalfModulus sz - 1, sz⟩ := by
  have haM : a < scalarModulus sz := Nat.lt_trans ha (signedHalfModulus_lt_modulus hsz)
  have hOutW : ¬ inSignedRange sz
      (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ -
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]
    exact hOut
  unfold evalSaturatingSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowSub_eq_true_of_not_inSignedRange hsz hOutW]
  dsimp only
  rw [wrapScalarBits_of_lt haM, isSignedNegative_eq_false_of_lt_half ha]
  rfl

/-- Width-parametric signed `evalSaturatingSub` clamping to `T::MIN` on negative
overflow (`signedHalfModulus sz ≤ a < scalarModulus sz`). -/
theorem evalSaturatingSub_signed_of_overflow_neg {sz a b : Nat} (hsz : sz ≠ 0)
    (haGe : signedHalfModulus sz ≤ a) (haM : a < scalarModulus sz)
    (hOut : ¬ inSignedRange sz (decodeScalar true ⟨a, sz⟩ - decodeScalar true ⟨b, sz⟩)) :
    evalSaturatingSub ⟨a, sz⟩ ⟨b, sz⟩ true = some ⟨signedHalfModulus sz, sz⟩ := by
  have hOutW : ¬ inSignedRange sz
      (decodeScalar true ⟨wrapScalarBits a (scalarModulus sz), sz⟩ -
        decodeScalar true ⟨wrapScalarBits b (scalarModulus sz), sz⟩) := by
    rw [decodeScalar_wrapScalarBits, decodeScalar_wrapScalarBits]
    exact hOut
  unfold evalSaturatingSub
  rw [nat_beq_zero_false_of_ne hsz, nat_beq_refl sz]
  dsimp only
  rw [signedOverflowSub_eq_true_of_not_inSignedRange hsz hOutW]
  dsimp only
  rw [wrapScalarBits_of_lt haM, isSignedNegative_eq_true_of_ge_half hsz haGe haM]
  rfl

/-! ## 6. Concrete & Symbolic Self-Check Canaries (Zero `2^128` Blowup) -/

set_option maxHeartbeats 5000 in
/-- Symbolic `u8` shifted right and left by an untyped Rust `i32` literal `4`
(`b >> 4`, `b << 4`, plus `unchecked_shr` / `unchecked_shl`). -/
theorem canary_symbolic_u8_shift_by_i32_literal {a : Nat}
    (ha : a < scalarModulus 1) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, 1⟩ ⟨4, 4⟩ locals mem false =
      .ok (.scalar ⟨Nat.shiftRight a 4, 1⟩) locals mem ∧
    evalScalarBinOp .shl ⟨a, 1⟩ ⟨4, 4⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a 4) (scalarModulus 1), 1⟩) locals mem ∧
    evalUncheckedShr ⟨a, 1⟩ ⟨4, 4⟩ false true = some ⟨Nat.shiftRight a 4, 1⟩ ∧
    evalUncheckedShl ⟨a, 1⟩ ⟨4, 4⟩ true =
      some ⟨Nat.mod (Nat.shiftLeft a 4) (scalarModulus 1), 1⟩ :=
  ⟨evalScalarBinOp_shr_unsigned_signed_rhs_eq (by decide) (by decide) ha (by decide) locals mem,
   evalScalarBinOp_shl_unsigned_signed_rhs_eq (by decide) (by decide) ha (by decide) locals mem,
   evalUncheckedShr_unsigned_signed_rhs_of_lt (by decide) (by decide) ha (by decide) (by decide),
   evalUncheckedShl_unsigned_signed_rhs_of_lt (by decide) (by decide) ha (by decide) (by decide)⟩

set_option maxHeartbeats 5000 in
/-- Symbolic `u128` wrapping `.sub` closed form over abstract `scalarModulus 16`
(zero `2^128` unfolding). -/
theorem canary_symbolic_u128_sub {a b : Nat}
    (ha : a < scalarModulus 16) (hb : b < scalarModulus 16)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .sub ⟨a, 16⟩ ⟨b, 16⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (a + (scalarModulus 16 - b)) (scalarModulus 16), 16⟩)
        locals mem :=
  evalScalarBinOp_sub_unsigned_eq (by decide) ha hb locals mem

set_option maxHeartbeats 5000 in
/-- Symbolic `usize` (`sizeBytes = 8`) `mulUnchecked` without overflow through
both `evalScalarBinOp .mulUnchecked` and `evalUncheckedMul`. -/
theorem canary_usize_mulUnchecked_of_lt {a b : Nat}
    (ha : a < scalarModulus 8) (hb : b < scalarModulus 8)
    (hab : a * b < scalarModulus 8)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulUnchecked ⟨a, 8⟩ ⟨b, 8⟩ locals mem false =
      .ok (.scalar ⟨a * b, 8⟩) locals mem ∧
    evalUncheckedMul ⟨a, 8⟩ ⟨b, 8⟩ false = some ⟨a * b, 8⟩ :=
  ⟨evalScalarBinOp_mulUnchecked_unsigned_of_lt (by decide) hab locals mem,
   evalUncheckedMul_unsigned_of_lt (by decide) ha hb hab⟩

set_option maxHeartbeats 5000 in
/-- Symbolic signed `i64` wrapping `.add` of a negative and a non-negative
operand via `evalScalarBinOp_add_signed_eq` and abstract-modulus `decodeScalar`,
with zero `2^128` subtraction. -/
theorem canary_symbolic_i64_add_neg {a b : Nat}
    (hGe : signedHalfModulus 8 ≤ a) (hLt : a < scalarModulus 8)
    (hb : b < signedHalfModulus 8)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .add ⟨a, 8⟩ ⟨b, 8⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits 8
        (Int.negSucc (scalarModulus 8 - a - 1) + Int.ofNat b), 8⟩)
        locals mem := by
  rw [evalScalarBinOp_add_signed_eq (by decide),
    decodeScalar_signed_of_ge_half (by decide) hGe hLt,
    decodeScalar_signed_of_lt_half (by decide) hb]

set_option maxHeartbeats 5000 in
/-- Symbolic signed `i128` wrapping `.add` of a negative and a non-negative
operand, verifying zero `Int.subNatNat (2^128) k` recursion at 128-bit width. -/
theorem canary_symbolic_i128_add_neg {a b : Nat}
    (hGe : signedHalfModulus 16 ≤ a) (hLt : a < scalarModulus 16)
    (hb : b < signedHalfModulus 16)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .add ⟨a, 16⟩ ⟨b, 16⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits 16
        (Int.negSucc (scalarModulus 16 - a - 1) + Int.ofNat b), 16⟩)
        locals mem := by
  rw [evalScalarBinOp_add_signed_eq (by decide),
    decodeScalar_signed_of_ge_half (by decide) hGe hLt,
    decodeScalar_signed_of_lt_half (by decide) hb]

set_option maxHeartbeats 5000 in
/-- Symbolic signed `i64` arithmetic right shift of a negative operand by an
`i32` literal `4`, as a closed `Nat` form over the abstract `scalarModulus 8`
(the sign-extending shift never subtracts from a literal `2^64`). -/
theorem canary_symbolic_i64_shr_neg {a : Nat}
    (hGe : signedHalfModulus 8 ≤ a) (hLt : a < scalarModulus 8)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, 8⟩ ⟨4, 4⟩ locals mem true =
      .ok (.scalar ⟨scalarModulus 8 -
        (Nat.div (scalarModulus 8 - a - 1) (scalarPow2 4) + 1), 8⟩) locals mem :=
  evalScalarBinOp_shr_signed_of_ge_half (by decide) (by decide) hGe hLt locals mem

set_option maxHeartbeats 5000 in
/-- Symbolic signed `i128` arithmetic right shift by a `u32` amount `7`: the
logical shift for a non-negative operand and the sign-extending closed form
for a negative one, both over the abstract `scalarModulus 16`. -/
theorem canary_symbolic_i128_shr {a : Nat} (locals : List LocalSlot) (mem : Memory) :
    (a < signedHalfModulus 16 →
      evalScalarBinOp .shr ⟨a, 16⟩ ⟨7, 4⟩ locals mem true =
        .ok (.scalar ⟨Nat.shiftRight a 7, 16⟩) locals mem) ∧
    (signedHalfModulus 16 ≤ a → a < scalarModulus 16 →
      evalScalarBinOp .shr ⟨a, 16⟩ ⟨7, 4⟩ locals mem true =
        .ok (.scalar ⟨scalarModulus 16 -
          (Nat.div (scalarModulus 16 - a - 1) (scalarPow2 7) + 1), 16⟩) locals mem) :=
  ⟨fun ha => evalScalarBinOp_shr_signed_of_lt_half (by decide) (by decide) ha locals mem,
   fun hGe hLt =>
    evalScalarBinOp_shr_signed_of_ge_half (by decide) (by decide) hGe hLt locals mem⟩

set_option maxHeartbeats 5000 in
/-- A negative signed shift amount is reduced by `rem_euclid`: the `i32` value
`-1` has raw bits `2^32 - 1`, decodes to `Int.negSucc 0`, has Euclidean
remainder `7` modulo the `8` bits of a `u8`, and `evalScalarBinOp` shifts a
symbolic `u8` by `7`. -/
theorem canary_symbolic_u8_shl_by_negative_i32 {a : Nat}
    (locals : List LocalSlot) (mem : Memory) :
    decodeScalar true ⟨4294967295, 4⟩ = Int.negSucc 0 ∧
    intEmodNat (decodeScalar true ⟨4294967295, 4⟩) (Nat.mul 1 8) = 7 ∧
    evalScalarBinOp .shl ⟨a, 1⟩ ⟨4294967295, 4⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a 7) (scalarModulus 1), 1⟩) locals mem :=
  ⟨decodeScalar_signed_of_ge_half (by decide) (by decide) (by decide),
   intEmodNat_decodeScalar_of_dvd true (by decide) (by decide) (by decide) (by decide),
   evalScalarBinOp_shl_bits_eq false (by decide) (by decide) locals mem⟩

set_option maxHeartbeats 5000 in
/-- Negative `i32` shift amount `-1` triggers UB in `evalUncheckedShl` and
`evalUncheckedShr`, while signed `i128` `unchecked_add` / `unchecked_shr` by
`i32` literal `4` and `u128` `wrapping_add` check cleanly under
`maxHeartbeats = 5000`. -/
theorem canary_symbolic_i128_unchecked_and_shift_ub {a b : Nat}
    (haM : a < scalarModulus 16) (hbM : b < scalarModulus 16)
    (hRange : inSignedRange 16 (decodeScalar true ⟨a, 16⟩ + decodeScalar true ⟨b, 16⟩))
    (hGe : signedHalfModulus 16 ≤ a)
    (locals : List LocalSlot) (mem : Memory) :
    evalUncheckedShl ⟨a, 1⟩ ⟨4294967295, 4⟩ true = none ∧
    evalUncheckedShr ⟨a, 1⟩ ⟨4294967295, 4⟩ true true = none ∧
    evalWrappingAdd ⟨a, 16⟩ ⟨b, 16⟩ =
      some ⟨Nat.mod (a + b) (scalarModulus 16), 16⟩ ∧
    evalScalarBinOp .addUnchecked ⟨a, 16⟩ ⟨b, 16⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits 16
        (decodeScalar true ⟨a, 16⟩ + decodeScalar true ⟨b, 16⟩), 16⟩) locals mem ∧
    evalUncheckedShr ⟨a, 16⟩ ⟨4, 4⟩ true true =
      some ⟨scalarModulus 16 -
        (Nat.div (scalarModulus 16 - a - 1) (scalarPow2 4) + 1), 16⟩ :=
  ⟨evalUncheckedShl_ub_of_neg_rhs (by decide) (by decide) (by decide) (by decide),
   evalUncheckedShr_ub_of_neg_rhs true (by decide) (by decide) (by decide) (by decide),
   evalWrappingAdd_unsigned_eq (by decide) haM hbM,
   evalScalarBinOp_addUnchecked_signed_of_inSignedRange (by decide) hRange locals mem,
   evalUncheckedShr_signed_of_ge_half true (by decide) (by decide) hGe haM (by decide)
     (decodeScalar_signed_of_lt_half (by decide) (by decide))⟩

set_option maxHeartbeats 5000 in
/-- Symbolic `i128` checked `addWithOverflow` (both in-range and overflowing),
`i64 -> i128` sign-extension preserving `decodeScalar true`, and signed `i128`
`<` between negative and non-negative operands, all under `maxHeartbeats = 5000`
with zero `2^128` unfolding. -/
theorem canary_symbolic_i128_overflow_sext_cmp {a b c : Nat}
    (hGe : signedHalfModulus 16 ≤ a) (haM : a < scalarModulus 16)
    (hbHalf : b < signedHalfModulus 16)
    (hRange : inSignedRange 16 (decodeScalar true ⟨a, 16⟩ + decodeScalar true ⟨b, 16⟩))
    (hOut : ¬ inSignedRange 16 (decodeScalar true ⟨a, 16⟩ + decodeScalar true ⟨a, 16⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .addWithOverflow ⟨a, 16⟩ ⟨b, 16⟩ locals mem true =
      .ok (.aggregate 0
        [.scalar ⟨encodeScalarBits 16
          (decodeScalar true ⟨a, 16⟩ + decodeScalar true ⟨b, 16⟩), 16⟩,
         .scalar ⟨0, 1⟩]) locals mem ∧
    evalScalarBinOp .addWithOverflow ⟨a, 16⟩ ⟨a, 16⟩ locals mem true =
      .ok (.aggregate 0
        [.scalar ⟨encodeScalarBits 16
          (decodeScalar true ⟨a, 16⟩ + decodeScalar true ⟨a, 16⟩), 16⟩,
         .scalar ⟨1, 1⟩]) locals mem ∧
    evalScalarBinOp .addUnchecked ⟨a, 16⟩ ⟨a, 16⟩ locals mem true = .ub ∧
    decodeScalar true ⟨signExtendBits c 8 16, 16⟩ = decodeScalar true ⟨c, 8⟩ ∧
    evalScalarBinOp .lt ⟨a, 16⟩ ⟨b, 16⟩ locals mem true =
      .ok (.scalar ⟨1, 1⟩) locals mem :=
  ⟨evalScalarBinOp_addWithOverflow_signed_of_inSignedRange (by decide) hRange locals mem,
   evalScalarBinOp_addWithOverflow_signed_of_not_inSignedRange (by decide) hOut locals mem,
   evalScalarBinOp_addUnchecked_signed_ub_of_not_inSignedRange (by decide) hOut locals mem,
   decodeScalar_signExtendBits_of_le (by decide) (by decide),
   evalScalarBinOp_lt_signed_of_neg_nonneg (by decide) hGe haM hbHalf locals mem⟩

set_option maxHeartbeats 5000 in
/-- Symbolic `u128`/`i128` saturating arithmetic (clamped), exact signed
`gt`/`ge` via `decodeScalar true`, and signed `i128` `shl` by negative `i32`
(`rem_euclid`) under `maxHeartbeats = 5000` with zero `2^128` unfolding. -/
theorem canary_symbolic_i128_sat_signed_cmp_and_shift {a b : Nat}
    (haM : a < scalarModulus 16) (hbM : b < scalarModulus 16)
    (hGeSum : scalarModulus 16 ≤ a + b) (hGeA : signedHalfModulus 16 ≤ a)
    (hOut : ¬ inSignedRange 16 (decodeScalar true ⟨a, 16⟩ + decodeScalar true ⟨a, 16⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalSaturatingAdd ⟨a, 16⟩ ⟨b, 16⟩ false = some ⟨scalarModulus 16 - 1, 16⟩ ∧
    evalSaturatingAdd ⟨a, 16⟩ ⟨a, 16⟩ true = some ⟨signedHalfModulus 16, 16⟩ ∧
    evalScalarBinOp .gt ⟨a, 16⟩ ⟨b, 16⟩ locals mem true =
      .ok (.scalar (boolToScalar
        (decide (decodeScalar true ⟨b, 16⟩ < decodeScalar true ⟨a, 16⟩)))) locals mem ∧
    evalScalarBinOp .ge ⟨a, 16⟩ ⟨b, 16⟩ locals mem true =
      .ok (.scalar (boolToScalar
        (decide (decodeScalar true ⟨b, 16⟩ ≤ decodeScalar true ⟨a, 16⟩)))) locals mem ∧
    evalScalarBinOp .shl ⟨a, 16⟩ ⟨4294967295, 4⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits 16
        (intShiftLeft (decodeScalar true ⟨a, 16⟩)
          (intEmodNat (decodeScalar true ⟨4294967295, 4⟩) (Nat.mul 16 8))), 16⟩)
        locals mem :=
  ⟨evalSaturatingAdd_unsigned_of_ge (by decide) haM hbM hGeSum,
   evalSaturatingAdd_signed_of_overflow_neg (by decide) hGeA haM hOut,
   evalScalarBinOp_gt_signed_eq (by decide) locals mem,
   evalScalarBinOp_ge_signed_eq (by decide) locals mem,
   evalScalarBinOp_shl_signed_decode_eq_std true (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
     (by decide) (by decide) locals mem⟩

end Anneal.Mir.ScalarShiftLemmasV2026
