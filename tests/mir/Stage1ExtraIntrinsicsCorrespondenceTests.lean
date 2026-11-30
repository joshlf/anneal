/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import Lean
import Anneal.Mir.Stage1ExtraIntrinsicsDualSpec
import MiniRustSpec.Stage1ExtraIntrinsicsMR

/-!
# Episode 2 Correspondence Canaries & Cross-Root 3-Way Kernel Closure
# (All 15 `Stage1ExtraIntrinsic` Ops, `rust#164472` `three_way_compare`
# Repeatability / Total-Order, `verus#3633` Raw-Pointer Copy Drop-Inertia,
# and `slice::from_raw_parts(_mut)` Wide-Pointer Closure)

1. **§1 Root-Lake concrete canaries (`decide +kernel`, independent of Episode 1
   table theorems)**:
   - `s1Codec` round-trip on every `S1Obs` constructor, distinct tags,
     `TightValidRep`, `s1ValidRep_iff_decode_isSome`, and malformed-wire
     rejection;
   - `D1` (`0..23`): direct kernel execution on `trustedVerdict` and `mrVerdict`
     across all 10 modular & UB-checked arithmetic/shift intrinsics plus flip
     guards;
   - `D2` (`24..30` + `char` validity companions): `u32`, signed `i8`
     (`-1 < 1`), `char` (`'A'` vs `'λ'`), `rust#164472` repeatability (`28`) vs
     stateful `Ord`-like `&mut u32` callee (`29`), malformed-arity UB (`30`),
     invalid surrogate/out-of-range `char` (`0xD800`, `0xDFFF`, `0x110000`) UB
     vs valid upper-plane `char` (`0xE000`, `0x10FFFF`) ok, a full Trusted +
     MiniRust (both modes) boundary sweep (`0x0000`/`0xD7FF`/`0xD800`/`0xDFFF`/
     `0xE000`/`0x10FFFF`/`0x110000`/`0xFFFFFFFF`, plus `Equal`/`Less` order
     witnesses) through an `rfl`-locked parametric twin of the shared
     `s1Case30InvalidCharMir`, and lifted total-order laws;
   - `D3` (`31..48` + nested-select companion): `ub_checks`, `const_eval_select`
     (runtime callee, runtime intrinsic `wrapping_add`, non-tuple UB, nested
     `const_eval_select` UB companion, and honest `.unsupported` opaque callee),
     `size_of_val` and `align_of_val` across thin/wide pointers, `isize::MAX`
     overflow UB (`40`, `46`), and honest `.unsupported` `extern type` /
     `dyn Trait` boundaries (`41`, `42`, `47`, `48`);
   - `D4` (`49..59` + drop companions): `verus#3633` raw-pointer copy
     drop-inertia (`49`), Tree Borrows inertia under `FnEntry`-protected
     `&Guarded` (`50`), unique mode-sensitivity flip on Case `51` (`basic`:
     `okScalar 88` vs `treeBorrows`: `.undefinedBehavior`), `TerminatorKind.drop`
     on `*mut Guarded` (`52`), non-vacuous `s1GuardedDropDirectMir` (`999`) &
     `s1MrProg52ReadDroppedUb` (UB) companions, and `slice::from_raw_parts(_mut)`
     positive (`53..55`) + negative UB controls (`56..59`);
   - Out-of-range fail-closed guards (`60`, `1000`), fuel non-vacuity
     (`fuel := 1`), exact `s1ClassOf` partition, the full `2 × 60` mode matrix
     (Trusted = MiniRust on EVERY cell in BOTH modes; mode-invariant IFF not
     Case `51`), unconditional `Mach` driver identity, lifted UB fault-site /
     reason locks, and root-side capstone instantiation.
2. **§2 Cross-root 3-way kernel closure (`run_cmd`)**: loads
   `.lake/build/lib/lean` (root) AND `examples/.lake/build/lib/lean`
   (`LeanMiriSpec.Stage1ExtraIntrinsicsLM`) into a fresh kernel `Environment`:
   - builds genuine `S1LmAuthority` over REAL `lmS1Observe` (translation via
     `LmS1Obs.rec.{1}`, zero mocks), kernel-evaluates `lmTableCheckOf` and
     direct `Eq.refl` domain side-checks (`d1`–`d4` + all 22 individual `D4`
     cells) on the loop-unrolled twin `lmS1ObserveU` and transports along
     `lmS1ObserveU.eq_src`, discharges `S1LmFailClosed` from
     `lmS1Observe_out_of_range`, closes all 5 `DualCorrespondenceBundle`
     witnesses (unified + `D1`–`D4`) plus direct `cert_transport` bundles
     locked by `Eq.refl`, all lifted dual theorems, the 15/15
     `S1ExtraIntrinsic ≃ Stage1ExtraIntrinsic` bijection & `CallLM4_2`
     alignment, and both capstones;
   - EXHAUSTIVELY locks ALL 157 symmetric `MR ↔ LM` shared top-level
     declarations (`150` `section Fixtures` defs by `Eq.refl` +
     `mrS1CaseCount = lmS1CaseCount` + `s1CaseModeSensitive = lmS1CaseModeSensitive`,
     constructor bijections for `S1TrustedOutcome`, `S1TrustedRun`, and
     `S1RetKind`, universal locks for `s1TrustedStep` and `s1RunTrustedRaw` via
     `s1Runner_copy_lock`, universal lock for `s1Combine` via
     `s1Combine_copy_lock`, universal lock for `s1RetKindOf`, and universal
     locks for `lmS1TrustedObsOf`/`lmS1TrustedObserve`), failing the build if
     any shared `MR ↔ LM` name lacks a lock, requiring EVERY shared multi-part
     / private auxiliary to hang off a locked root, and pinning the sole
     syntax-only `ParserDescr` to exact `tacticKernel_rfl`; MiniRust's own
     `mrS1Expected*` tables are locked onto `lmS1Expected*.map lmToMr` by
     `Eq.refl`;
   - verifies every forged control across all 4 domains, codec, REAL
     `lmAuthority`/`lmS1Observe`, mode-sensitivity, fixtures, universal locks,
     boundaries, fuel, and 15/15 intrinsics is rejected BY THE KERNEL
     (`(kernel)` + `type mismatch`) while its paired honest twin is accepted
     (`twinCount = rejectedCount`), gating every forged STATEMENT through a
     kernel well-formedness + `Prop`-sort check (so no control is rejected
     merely for being ill-typed or non-`Prop`) and rejecting duplicate names,
     duplicate `(type, value)` payloads, or forged≡honest pairs;
   - kernel-evaluates a 19-point symmetric (10 left- + 9 non-redundant
     right-operand) `char`-validity boundary sweep on vendored Miri
     (`Intrinsics.arithmetic` `BinOp.Cmp`), matching §1's Trusted values;
   - verifies transitive & per-cell reachability across Trusted, MiniRust, and
     vendored Miri, EXECUTION-PATH (definition-only, never via theorem
     statements/proofs) reachability of every positive edge for all three
     observers (`lmS1Observe`, `lmS1ObserveU`, `mrS1Observe`, both Trusted
     observers) and all 18 distinct-head LM per-cell runners (enforcing unique
     runner heads with walker self-tests), exact 1-to-1 `eq_src` equality
     certification (standard axioms, non-trivial, zero `_unsafe_rec`) of every
     `unroll_loops` twin standing in for a vendored Miri entry point inside the
     kernel-evaluated `lmS1ObserveU`, full-prefix mutual 3-way
     anti-contamination across `MR`, `LM`, and BOTH Trusted observers with
     self-tests, and exhaustive module-wide axiom, zero-`_unsafe_rec`, &
     non-triviality audits across `CrossRoot`, `MR`, and `LM`.
3. **§3 Constructive purity, axiom audit, and auditor self-tests**: exhaustive
   100% choice-free `[propext, Quot.sound]` + zero-`_unsafe_rec` + theorem
   non-triviality audit of EVERY constant of module
   `Anneal.Mir.Stage1ExtraIntrinsicsDualSpec` (no namespace filter, so private
   auxiliaries are included; zero allowlist entries), standard-3-axiom +
   zero-`_unsafe_rec` + non-triviality audit of this module (including safe
   helper definitions), and self-tests catching `Classical.choice`, `sorryAx`,
   `Lean.ofReduceBool`, `._unsafe_rec`, and trivial props (`True`, `1 = 1`,
   `∀ x : Nat, x = x`, `And`, `Or`, `False → P`, `P → P`, `∀ x, P x → P x`,
   `∀ P, P → P`, `HEq a a`).
-/

namespace Anneal.Mir.Stage1ExtraIntrinsicsCorrespondenceTests

set_option Elab.async false

open Anneal.DualCorrespondenceBundle
open Anneal.Mir.DropBinderAndSubtypeBundle
open Anneal.Mir.Stage1ExtraIntrinsicsDualSpec
open MiniRustSpec.Stage1ExtraIntrinsicsMR

/-! ## §1. Root-Lake Concrete Canaries (`decide +kernel`) -/

/-- Codec round-trip on every `S1Obs` constructor, distinct tags, tightness,
exact `s1ValidRep_iff_decode_isSome`, injectivity, and malformed-wire rejection. -/
theorem s1_codec_canaries :
    s1Codec.decode (s1Codec.encode (.scalar 42)) = some (.scalar 42) ∧
    s1Codec.decode (s1Codec.encode (.pair 5 9)) = some (.pair 5 9) ∧
    s1Codec.decode (s1Codec.encode (.slice 3 12 4 30)) = some (.slice 3 12 4 30) ∧
    s1Encode (.scalar 0) ≠ s1Encode (.pair 0 0) ∧
    s1Encode (.scalar 0) ≠ s1Encode (.slice 0 0 0 0) ∧
    s1Encode (.pair 0 0) ≠ s1Encode (.slice 0 0 0 0) ∧
    s1Decode (0, 7, 1, 0, 0) = none ∧ s1Decode (0, 7, 0, 1, 0) = none ∧
    s1Decode (0, 7, 0, 0, 1) = none ∧ s1Decode (1, 2, 3, 1, 0) = none ∧
    s1Decode (1, 2, 3, 0, 1) = none ∧ s1Decode (3, 0, 0, 0, 0) = none ∧
    s1Decode (99, 1, 2, 3, 4) = none ∧
    ¬ s1ValidRep (0, 7, 1, 0, 0) ∧ ¬ s1ValidRep (1, 2, 3, 0, 1) ∧
    ¬ s1ValidRep (3, 0, 0, 0, 0) ∧ s1ValidRep (2, 3, 12, 4, 30) ∧
    s1Codec.TightValidRep ∧
    (∀ b : S1ObsRep, s1ValidRep b ↔ (s1Decode b).isSome = true) ∧
    (∀ o₁ o₂ : S1Obs, s1Encode o₁ = s1Encode o₂ → o₁ = o₂) ∧
    (∀ b₁ b₂ : S1ObsRep, ∀ a : S1Obs, s1ValidRep b₁ → s1ValidRep b₂ →
      s1Decode b₁ = some a → s1Decode b₂ = some a → b₁ = b₂) :=
  ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   id, id, id, True.intro, s1Codec_tight, s1ValidRep_iff_decode_isSome,
   fun _ _ h => s1Codec_encode_injective h,
   fun _ _ _ hv₁ hv₂ h₁ h₂ => s1Codec_decode_injective_on_valid hv₁ hv₂ h₁ h₂⟩

/-- `D1` Part 1 (`0..11`, direct `decide +kernel` execution): `wrapping_{add,sub,mul}`
unsigned & signed wrap and `unchecked_{add,sub,mul}` ok & overflow/underflow UB
on BOTH Trusted and MiniRust, with flip guards (`ok ≠ ub`, `wrapping ≠ unchecked`). -/
theorem d1_wrapping_and_unchecked_arith_canaries :
    trustedVerdict false 0 = some (.returns (.pair 4 128)) ∧
    mrVerdict true 0 = some (.returns (.pair 4 128)) ∧
    trustedVerdict true 1 = some (.returns (.pair 254 127)) ∧
    mrVerdict false 1 = some (.returns (.pair 254 127)) ∧
    trustedVerdict false 2 = some (.returns (.pair 144 128)) ∧
    mrVerdict true 2 = some (.returns (.pair 144 128)) ∧
    trustedVerdict false 3 = some (.returns (.pair 127 226)) ∧
    mrVerdict true 3 = some (.returns (.pair 127 226)) ∧
    trustedVerdict false 4 = some .undefinedBehavior ∧
    mrVerdict true 4 = some .undefinedBehavior ∧
    trustedVerdict true 5 = some .undefinedBehavior ∧
    mrVerdict false 5 = some .undefinedBehavior ∧
    trustedVerdict true 6 = some (.returns (.pair 30 226)) ∧
    mrVerdict false 6 = some (.returns (.pair 30 226)) ∧
    trustedVerdict false 7 = some .undefinedBehavior ∧
    mrVerdict true 7 = some .undefinedBehavior ∧
    trustedVerdict true 8 = some .undefinedBehavior ∧
    mrVerdict false 8 = some .undefinedBehavior ∧
    trustedVerdict false 9 = some (.returns (.pair 120 214)) ∧
    mrVerdict true 9 = some (.returns (.pair 120 214)) ∧
    trustedVerdict false 10 = some .undefinedBehavior ∧
    mrVerdict true 10 = some .undefinedBehavior ∧
    trustedVerdict true 11 = some .undefinedBehavior ∧
    mrVerdict false 11 = some .undefinedBehavior ∧
    trustedVerdict false 0 ≠ trustedVerdict false 4 ∧
    mrVerdict false 3 ≠ mrVerdict false 4 ∧
    mrVerdict false 6 ≠ mrVerdict false 7 ∧
    mrVerdict false 9 ≠ mrVerdict false 10 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- `D1` Part 2 (`12..23`, direct `decide +kernel` execution): `unchecked_{div,rem}`
(truncation toward zero, zero-divisor UB, `i8::MIN / -1` & `% -1` UB) and
`unchecked_{shl,shr}` (mixed-signedness `u32 << i8`, logical vs arithmetic
sign-extending right shift, shift `== width` UB, and negative shift count `-1i8`
UB) on BOTH Trusted and MiniRust, with flip guards. -/
theorem d1_div_rem_and_shifts_canaries :
    trustedVerdict false 12 = some (.returns (.pair 253 25)) ∧
    mrVerdict true 12 = some (.returns (.pair 253 25)) ∧
    trustedVerdict true 13 = some .undefinedBehavior ∧
    mrVerdict false 13 = some .undefinedBehavior ∧
    trustedVerdict false 14 = some .undefinedBehavior ∧
    mrVerdict true 14 = some .undefinedBehavior ∧
    trustedVerdict true 15 = some (.returns (.pair 255 3)) ∧
    mrVerdict false 15 = some (.returns (.pair 255 3)) ∧
    trustedVerdict false 16 = some .undefinedBehavior ∧
    mrVerdict true 16 = some .undefinedBehavior ∧
    trustedVerdict true 17 = some .undefinedBehavior ∧
    mrVerdict false 17 = some .undefinedBehavior ∧
    trustedVerdict false 18 = some (.returns (.pair 48 32)) ∧
    mrVerdict true 18 = some (.returns (.pair 48 32)) ∧
    trustedVerdict true 19 = some .undefinedBehavior ∧
    mrVerdict false 19 = some .undefinedBehavior ∧
    trustedVerdict false 20 = some .undefinedBehavior ∧
    mrVerdict true 20 = some .undefinedBehavior ∧
    trustedVerdict true 21 = some (.returns (.pair 64 192)) ∧
    mrVerdict false 21 = some (.returns (.pair 64 192)) ∧
    trustedVerdict false 22 = some .undefinedBehavior ∧
    mrVerdict true 22 = some .undefinedBehavior ∧
    trustedVerdict true 23 = some .undefinedBehavior ∧
    mrVerdict false 23 = some .undefinedBehavior ∧
    trustedVerdict false 12 ≠ trustedVerdict false 14 ∧
    mrVerdict false 15 ≠ mrVerdict false 17 ∧
    mrVerdict false 18 ≠ mrVerdict false 20 ∧
    mrVerdict false 21 ≠ mrVerdict false 23 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- `D2` (`24..30` + `char` validity companions, direct `decide +kernel`
execution): `three_way_compare` across unsigned `u32`, signed `i8` (`-1 < 1`),
`char` (`'A'` vs `'λ'`), `rust#164472` pure repeatability (`28` → `(255, 255)`)
vs stateful `&mut u32` `Ord`-like callee (`29` → `(255, 1)`), flip guard
`28 ≠ 29`, malformed-arity UB (`30`), and `s1Case30InvalidCharMir` /
`s1MrProgTransmuteChar` (`0xD800`/`0xDFFF`/`0x110000` UB vs `0xE000`/`0x10FFFF`
ok). -/
theorem d2_threeWayCompare_and_char_canaries :
    trustedVerdict false 24 = some (.returns (.pair 255 0)) ∧
    mrVerdict true 24 = some (.returns (.pair 255 0)) ∧
    trustedVerdict true 25 = some (.returns (.pair 1 255)) ∧
    mrVerdict false 25 = some (.returns (.pair 1 255)) ∧
    trustedVerdict false 26 = some (.returns (.pair 255 1)) ∧
    mrVerdict true 26 = some (.returns (.pair 255 1)) ∧
    trustedVerdict true 27 = some (.returns (.pair 0 1)) ∧
    mrVerdict false 27 = some (.returns (.pair 0 1)) ∧
    trustedVerdict false 28 = some (.returns (.pair 255 255)) ∧
    trustedVerdict true 28 = some (.returns (.pair 255 255)) ∧
    mrVerdict false 28 = some (.returns (.pair 255 255)) ∧
    mrVerdict true 28 = some (.returns (.pair 255 255)) ∧
    trustedVerdict false 29 = some (.returns (.pair 255 1)) ∧
    trustedVerdict true 29 = some (.returns (.pair 255 1)) ∧
    mrVerdict false 29 = some (.returns (.pair 255 1)) ∧
    mrVerdict true 29 = some (.returns (.pair 255 1)) ∧
    trustedVerdict false 28 ≠ trustedVerdict false 29 ∧
    mrVerdict true 28 ≠ mrVerdict true 29 ∧
    trustedVerdict false 30 = some .undefinedBehavior ∧
    mrVerdict true 30 = some .undefinedBehavior ∧
    mrVerdict false 24 ≠ mrVerdict false 30 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw s1Case30InvalidCharMir []) = .ub ∧
    s1Run false s1MrProg30InvalidChar = .ub ∧
    s1Run true s1MrProg30InvalidChar = .ub ∧
    s1Run false (s1MrProgTransmuteChar 0xDFFF) = .ub ∧
    s1Run false (s1MrProgTransmuteChar 0x110000) = .ub ∧
    s1Run false (s1MrProgTransmuteChar 0xE000) = .okScalar 0xE000 ∧
    s1Run false (s1MrProgTransmuteChar 0x10FFFF) = .okScalar 0x10FFFF ∧
    s1Run false s1MrProg30InvalidChar ≠ s1Run false (s1MrProgTransmuteChar 0xE000) := by
  decide +kernel

/-- Operand-position-generic `char` comparison fixture: `transmute::<u32, char>(code)`
compared against `'A'` via `three_way_compare::<char>`, with the transmuted value in
the LEFT operand (`swap = false`) or the RIGHT operand (`swap = true`). Built ONLY
from shared fixture helpers; the two operand positions differ ONLY by the order of
the two call arguments (and the `defPath`), so the right-operand sweep cannot use a
different (mocked) body than the `rfl`-locked left-operand one. -/
def s1TestCharCmpMirGen (name : String) (swap : Bool) (code : Nat) :
    Trusted.Rustc.V2026_06_01.MirAst.CapturedMir :=
  s1Body name 0 [s1I8Ty, s1U32Ty, s1CharTy]
    [s1Bb [.storageLive 1, .storageLive 2,
           .assign (s1Loc 1) (.use (s1ConstU32 code)),
           .assign (s1Loc 2) (.cast .transmute (.copy (s1Loc 1)) s1CharTy)]
       (.call (s1FnOp "core::intrinsics::three_way_compare" [.char])
         (if swap then [s1ConstChar 0x41, .copy (s1Loc 2)]
          else [.copy (s1Loc 2), s1ConstChar 0x41]) (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Left-operand twin of the shared `section Fixtures` `s1Case30InvalidCharMir`,
locked back onto the real fixture at `0xD800` by `rfl` below, so the Trusted
`char`-validity canaries can sweep every boundary code point (not just `0xD800`). -/
def s1TestCharCmpMir (code : Nat) : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir :=
  s1TestCharCmpMirGen "s1::case30_cmp_invalid_char_ub" false code

/-- The parametric twin IS the shared fixture at `0xD800` (anti-mock lock). -/
theorem s1TestCharCmpMir_lock : s1TestCharCmpMir 0xD800 = s1Case30InvalidCharMir := rfl

/-- Right-operand symmetric twin: compares `'A'` (left) against
`transmute::<u32, char>(code)` (right), verifying Trusted validates BOTH operands
of `three_way_compare::<char>`; same generic body as the `rfl`-locked left twin. -/
def s1TestCharCmpRhsMir (code : Nat) : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir :=
  s1TestCharCmpMirGen "s1::case30_cmp_invalid_char_rhs_ub" true code

/-- `D2` `char`-validity boundary sweep on BOTH Trusted (left- AND right-operand
via `s1TestCharCmpMir` / `s1TestCharCmpRhsMir`) and MiniRust in BOTH modes
(direct `decide +kernel`): surrogate range endpoints `0xD800`/`0xDFFF` and
out-of-range `0x110000`/`0xFFFFFFFF` are UB in BOTH operand positions;
`0x0000`, `0xD7FF`, `0xE000`, `0x10FFFF` are valid and compare with exact
antisymmetry against `'A'` (`0x41`). -/
theorem d2_char_validity_boundary_sweep_canaries :
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0x0000) []) = .okScalar 255 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0xD800) []) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0xDFFF) []) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0x110000) []) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0xFFFFFFFF) []) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0xD7FF) []) = .okScalar 1 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0xE000) []) = .okScalar 1 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0x10FFFF) []) = .okScalar 1 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0x41) []) = .okScalar 0 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpMir 0x40) []) = .okScalar 255 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0xD800) []) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0xDFFF) []) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0x110000) []) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0xFFFFFFFF) []) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0xE000) []) = .okScalar 255 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0x0000) []) = .okScalar 1 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0xD7FF) []) = .okScalar 255 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0x10FFFF) []) = .okScalar 255 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0x41) []) = .okScalar 0 ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw (s1TestCharCmpRhsMir 0x40) []) = .okScalar 1 ∧
    s1MrProgTransmuteChar 0xD800 = s1MrProg30InvalidChar ∧
    s1Run false (s1MrProgTransmuteChar 0x0000) = .okScalar 0x0000 ∧
    s1Run true (s1MrProgTransmuteChar 0x0000) = .okScalar 0x0000 ∧
    s1Run true (s1MrProgTransmuteChar 0xD800) = .ub ∧
    s1Run true (s1MrProgTransmuteChar 0xDFFF) = .ub ∧
    s1Run true (s1MrProgTransmuteChar 0x110000) = .ub ∧
    s1Run false (s1MrProgTransmuteChar 0xFFFFFFFF) = .ub ∧
    s1Run true (s1MrProgTransmuteChar 0xFFFFFFFF) = .ub ∧
    s1Run false (s1MrProgTransmuteChar 0xD7FF) = .okScalar 0xD7FF ∧
    s1Run true (s1MrProgTransmuteChar 0xD7FF) = .okScalar 0xD7FF ∧
    s1Run true (s1MrProgTransmuteChar 0xE000) = .okScalar 0xE000 ∧
    s1Run true (s1MrProgTransmuteChar 0x10FFFF) = .okScalar 0x10FFFF := by
  repeat' apply And.intro
  all_goals first | decide +kernel | rfl

/-- Lifted `D2` universal total-order, `char`-validity, and `rust#164472`
pure-repeatability laws from `Stage1ExtraIntrinsicsMR`. -/
theorem d2_lifted_total_order_laws :
    type_of% @mr_evalThreeWayCompare_int_correspondence ∧
    type_of% @mr_evalThreeWayCompare_char_correspondence ∧
    type_of% @mr_threeWayCompare_total_order_laws ∧
    type_of% @mr_threeWayCompare_gt_transitive ∧
    type_of% @mr_threeWayCompare_char_total_order_laws ∧
    type_of% @mr_charTy_decode_iff ∧
    type_of% @mr_threeWayCompare_pure_repeatability :=
  ⟨@mr_evalThreeWayCompare_int_correspondence,
   @mr_evalThreeWayCompare_char_correspondence,
   @mr_threeWayCompare_total_order_laws,
   @mr_threeWayCompare_gt_transitive,
   @mr_threeWayCompare_char_total_order_laws,
   @mr_charTy_decode_iff,
   @mr_threeWayCompare_pure_repeatability⟩

/-- `D3` (`31..48` + nested-select companion, direct `decide +kernel`
execution): `ub_checks` (`31` ok, `32` arity UB), `const_eval_select` (`33`
runtime branch, `34` runtime intrinsic `wrapping_add`, `35` non-tuple UB,
`s1Case35NestedSelectMir` UB companion, `36` honest `.unsupported` opaque
callee), `size_of_val` (`37..42`) and `align_of_val` (`43..48`) on thin/wide
pointers, `isize::MAX` overflow UB (`40`, `46`), and honest `.unsupported`
`extern type` / `dyn Trait` boundaries (`41`, `42`, `47`, `48`). -/
theorem d3_runtime_mode_and_layout_canaries :
    trustedVerdict false 31 = some (.returns (.scalar 1)) ∧
    mrVerdict true 31 = some (.returns (.scalar 1)) ∧
    trustedVerdict true 32 = some .undefinedBehavior ∧
    mrVerdict false 32 = some .undefinedBehavior ∧
    trustedVerdict false 33 = some (.returns (.scalar 42)) ∧
    mrVerdict true 33 = some (.returns (.scalar 42)) ∧
    trustedVerdict true 34 = some (.returns (.scalar 4)) ∧
    mrVerdict false 34 = some (.returns (.scalar 4)) ∧
    trustedVerdict false 35 = some .undefinedBehavior ∧
    mrVerdict true 35 = some .undefinedBehavior ∧
    trustedVerdict false 36 = some .unsupported ∧
    trustedVerdict true 36 = some .unsupported ∧
    mrVerdict false 36 = some .unsupported ∧
    mrVerdict true 36 = some .unsupported ∧
    trustedVerdict false 37 = some (.returns (.pair 4 0)) ∧
    mrVerdict true 37 = some (.returns (.pair 4 0)) ∧
    trustedVerdict true 38 = some (.returns (.pair 8 5)) ∧
    mrVerdict false 38 = some (.returns (.pair 8 5)) ∧
    trustedVerdict false 39 = some (.returns (.pair 12 0)) ∧
    mrVerdict true 39 = some (.returns (.pair 12 0)) ∧
    trustedVerdict true 40 = some .undefinedBehavior ∧
    mrVerdict false 40 = some .undefinedBehavior ∧
    trustedVerdict false 41 = some .unsupported ∧
    mrVerdict true 41 = some .unsupported ∧
    trustedVerdict true 42 = some .unsupported ∧
    mrVerdict false 42 = some .unsupported ∧
    trustedVerdict false 43 = some (.returns (.pair 4 4)) ∧
    mrVerdict true 43 = some (.returns (.pair 4 4)) ∧
    trustedVerdict true 44 = some (.returns (.pair 8 1)) ∧
    mrVerdict false 44 = some (.returns (.pair 8 1)) ∧
    trustedVerdict false 45 = some (.returns (.pair 4 4)) ∧
    mrVerdict true 45 = some (.returns (.pair 4 4)) ∧
    trustedVerdict true 46 = some .undefinedBehavior ∧
    mrVerdict false 46 = some .undefinedBehavior ∧
    trustedVerdict false 47 = some .unsupported ∧
    mrVerdict true 47 = some .unsupported ∧
    trustedVerdict true 48 = some .unsupported ∧
    mrVerdict false 48 = some .unsupported ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw s1Case35NestedSelectMir [s1ConstFn999]) = .ub ∧
    s1Run false s1MrProg35NestedSelect = .ub ∧
    s1Run true s1MrProg35NestedSelect = .ub ∧
    mrVerdict false 31 ≠ mrVerdict false 32 ∧
    mrVerdict false 33 ≠ mrVerdict false 35 ∧
    mrVerdict false 33 ≠ mrVerdict false 36 ∧
    mrVerdict false 39 ≠ mrVerdict false 40 ∧
    mrVerdict false 45 ≠ mrVerdict false 48 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- `D4` (`49..59` + drop companions, direct `decide +kernel` execution):
`verus#3633` raw-pointer copy drop-inertia (`49`), Tree Borrows inertia under
`FnEntry`-protected `&Guarded` (`50`), unique mode-sensitivity contrast on Case
`51` (`basic`: `okScalar 88` vs `treeBorrows`: `.undefinedBehavior`, with flip
guards on BOTH Trusted and MiniRust), `TerminatorKind.drop` on `*mut Guarded`
(`52`), non-vacuous `s1GuardedDropDirectMir` (`999`) & `s1MrProg52ReadDroppedUb`
(UB) companions, `slice::from_raw_parts(_mut)` positive (`53..55`) + negative UB
controls (`56` null `len=0`, `57` misaligned `base+2`, `58` OOB `slice[3]`,
`59` `isize::MAX` overflow), and MiniRust `s1TerminatesCleanly` contrast on
Cases `50` vs `51`. -/
theorem d4_rawPtr_drop_inertia_and_slice_canaries :
    trustedVerdict false 49 = some (.returns (.pair 77 77)) ∧
    trustedVerdict true 49 = some (.returns (.pair 77 77)) ∧
    mrVerdict false 49 = some (.returns (.pair 77 77)) ∧
    mrVerdict true 49 = some (.returns (.pair 77 77)) ∧
    trustedVerdict false 50 = some (.returns (.scalar 77)) ∧
    trustedVerdict true 50 = some (.returns (.scalar 77)) ∧
    mrVerdict false 50 = some (.returns (.scalar 77)) ∧
    mrVerdict true 50 = some (.returns (.scalar 77)) ∧
    trustedVerdict false 51 = some (.returns (.scalar 88)) ∧
    trustedVerdict true 51 = some .undefinedBehavior ∧
    mrVerdict false 51 = some (.returns (.scalar 88)) ∧
    mrVerdict true 51 = some .undefinedBehavior ∧
    trustedVerdict false 51 ≠ trustedVerdict true 51 ∧
    mrVerdict false 51 ≠ mrVerdict true 51 ∧
    trustedVerdict true 50 ≠ trustedVerdict true 51 ∧
    mrVerdict true 50 ≠ mrVerdict true 51 ∧
    trustedVerdict false 52 = some (.returns (.scalar 77)) ∧
    trustedVerdict true 52 = some (.returns (.scalar 77)) ∧
    mrVerdict false 52 = some (.returns (.scalar 77)) ∧
    mrVerdict true 52 = some (.returns (.scalar 77)) ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw s1GuardedDropDirectMir [s1GuardedDrop]) = .okScalar 999 ∧
    s1Run false s1MrProgGuardedDropDirect = .okScalar 999 ∧
    s1Run true s1MrProgGuardedDropDirect = .okScalar 999 ∧
    s1Run false s1MrProg52ReadDroppedUb = .ub ∧
    s1Run true s1MrProg52ReadDroppedUb = .ub ∧
    mrS1TrustedObserve false 52 ≠
      mrS1TrustedObsOf .scalar (s1RunTrustedRaw s1GuardedDropDirectMir [s1GuardedDrop]) ∧
    trustedVerdict false 53 = some (.returns (.slice 3 12 4 30)) ∧
    mrVerdict true 53 = some (.returns (.slice 3 12 4 30)) ∧
    trustedVerdict true 54 = some (.returns (.slice 3 12 4 99)) ∧
    mrVerdict false 54 = some (.returns (.slice 3 12 4 99)) ∧
    trustedVerdict false 55 = some (.returns (.slice 0 0 4 0)) ∧
    mrVerdict true 55 = some (.returns (.slice 0 0 4 0)) ∧
    trustedVerdict false 56 = some .undefinedBehavior ∧
    mrVerdict true 56 = some .undefinedBehavior ∧
    trustedVerdict true 57 = some .undefinedBehavior ∧
    mrVerdict false 57 = some .undefinedBehavior ∧
    trustedVerdict false 58 = some .undefinedBehavior ∧
    mrVerdict true 58 = some .undefinedBehavior ∧
    trustedVerdict true 59 = some .undefinedBehavior ∧
    mrVerdict false 59 = some .undefinedBehavior ∧
    mrVerdict false 55 ≠ mrVerdict false 56 ∧
    mrVerdict false 53 ≠ mrVerdict false 58 ∧
    s1TerminatesCleanly false s1MrProg50 = true ∧
    s1TerminatesCleanly true s1MrProg50 = true ∧
    s1TerminatesCleanly false s1MrProg51 = true ∧
    s1TerminatesCleanly true s1MrProg51 = false := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Out-of-range fail-closed guards (`60`, `1000`), exact `s1ClassOf` layout
(`55` `threeWay`, `[36, 41, 42, 47, 48]` `honestUnsupported`, `[51]`
mode-sensitive), and direct fuel non-vacuity (`fuel := 1` fails cleanly on both
Trusted and MiniRust, while all 5 honest `.unsupported` cells carry Trusted tag
`2`, never tag `3` = `outOfFuel`). -/
theorem out_of_range_and_fuel_nonvacuity_canaries :
    trustedVerdict false 60 = some .unsupported ∧
    mrVerdict true 60 = some .unsupported ∧
    trustedVerdict true 1000 = some .unsupported ∧
    mrVerdict false 1000 = some .unsupported ∧
    ((List.range 60).filter (fun i => s1ClassOf i == .threeWay)).length = 55 ∧
    ((List.range 60).filter (fun i => s1ClassOf i == .honestUnsupported)) =
      [36, 41, 42, 47, 48] ∧
    ((List.range 60).filter s1CaseModeSensitive) = [51] ∧
    s1ClassOf 60 = .outOfRange ∧
    (trustedRawOutcome false 36).map s1OutcomeTag = some 2 ∧
    (trustedRawOutcome true 41).map s1OutcomeTag = some 2 ∧
    (trustedRawOutcome false 42).map s1OutcomeTag = some 2 ∧
    (trustedRawOutcome true 47).map s1OutcomeTag = some 2 ∧
    (trustedRawOutcome false 48).map s1OutcomeTag = some 2 ∧
    (trustedRawOutcome false 0).map s1OutcomeTag = some 0 ∧
    (trustedRawOutcome false 4).map s1OutcomeTag = some 1 ∧
    (trustedRawOutcome true 51).map s1OutcomeTag = some 1 ∧
    (trustedRawOutcome true 60).isNone = true ∧
    trustedRawCompanionOutcomes.length = 3 ∧
    (match Nat.repeat (s1TrustedStep s1Case0Mir) 1
        (.running (Trusted.Rustc.V2026_06_01.MirSemantics.initMachineStateWithCallees
          s1Case0Mir [] [])) with
      | .done _ => false
      | .running _ => true) = true ∧
    mrProgStopsWithinFuel false s1MrProg0 120 = true ∧
    mrProgStopsWithinFuel true s1MrProg51 120 = true ∧
    mrProgStopsWithinFuel false s1MrProg0 1 = false := by
  decide +kernel

/-! ### Full `2 × 60` mode matrix (direct `decide +kernel`, per domain)

The per-domain canaries above pin each cell's exact verdict in ONE mode per
authority. The four theorems below close the remaining matrix directly: for
EVERY cell and EVERY mode, Trusted and MiniRust agree exactly, and a cell is
mode-invariant IFF it is not Case `51` (so a regression that silently flips
any other cell under Tree Borrows, or makes `51` mode-invariant, is caught at
the root without consulting any Episode 1 table theorem). -/

theorem d1_full_mode_matrix_canaries :
    ∀ i : Fin 24, ∀ tb : Bool,
      trustedVerdict tb i.val = mrVerdict tb i.val ∧
      (trustedVerdict tb i.val = trustedVerdict (!tb) i.val ↔ i.val ≠ 51) := by
  decide +kernel

theorem d2_full_mode_matrix_canaries :
    ∀ i : Fin 7, ∀ tb : Bool,
      trustedVerdict tb (24 + i.val) = mrVerdict tb (24 + i.val) ∧
      (trustedVerdict tb (24 + i.val) = trustedVerdict (!tb) (24 + i.val) ↔
        24 + i.val ≠ 51) := by
  decide +kernel

theorem d3_full_mode_matrix_canaries :
    ∀ i : Fin 18, ∀ tb : Bool,
      trustedVerdict tb (31 + i.val) = mrVerdict tb (31 + i.val) ∧
      (trustedVerdict tb (31 + i.val) = trustedVerdict (!tb) (31 + i.val) ↔
        31 + i.val ≠ 51) := by
  decide +kernel

theorem d4_full_mode_matrix_canaries :
    ∀ i : Fin 11, ∀ tb : Bool,
      trustedVerdict tb (49 + i.val) = mrVerdict tb (49 + i.val) ∧
      (trustedVerdict tb (49 + i.val) = trustedVerdict (!tb) (49 + i.val) ↔
        49 + i.val ≠ 51) := by
  decide +kernel

/-- Unconditional `Mach` driver identity: on `BasicMemory`, the driver behind
`mrS1Observe false` is MiniRust's own `steps` for EVERY fuel and machine,
discharging `steps_eq_runToStopM_bm_of` with `MiniRustSpec.Correspondence.stepM_bm_eq`
(keeping `Classical.choice` strictly out of 100%-constructive `DualSpec`). -/
theorem bm_driver_is_minirust_steps (fuel : Nat) (m : MiniRustSpec.Interp.Mach) :
    MiniRustSpec.Interp.steps fuel m =
      stopProj (MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM
        (M := MiniRustSpec.Interp.BM) fuel m) :=
  steps_eq_runToStopM_bm_of MiniRustSpec.Correspondence.stepM_bm_eq fuel m

/-- Lifted Trusted UB fault-site locks, MiniRust UB & honest-boundary reason
locks, MiniRust UB-reason mode invariance, full symbolic universal capstone,
and root-side instantiation of `ep1_stage1_extra_intrinsics_dual_authority_capstone_nonvacuous`. -/
theorem reason_locks_and_root_capstone_canaries :
    type_of% mrS1Trusted_ub_fault_site_locks ∧
    type_of% mr_ub_and_boundary_reason_locks ∧
    type_of% mr_ub_reason_mode_invariance ∧
    type_of% mrS1Trusted_companions ∧
    type_of% mrS1_companions ∧
    type_of% ep1_minirust_stage1_extra_intrinsics_universal_capstone ∧
    lmTableCheckOf rootBackedLmAuthority = true ∧
    (∀ sel, lmCheckOf sel rootBackedLmAuthority = true) ∧
    type_of% (projectPositive rootBackedLmAuthority rootBackedLmAuthority_tableCheck) ∧
    type_of% (projectFault rootBackedLmAuthority rootBackedLmAuthority_tableCheck) ∧
    type_of% ep1_stage1_extra_intrinsics_dual_authority_capstone_nonvacuous :=
  ⟨mrS1Trusted_ub_fault_site_locks,
   mr_ub_and_boundary_reason_locks,
   mr_ub_reason_mode_invariance,
   mrS1Trusted_companions,
   mrS1_companions,
   ep1_minirust_stage1_extra_intrinsics_universal_capstone,
   rootBackedLmAuthority_tableCheck,
   fun sel => lmCheckOf_of_table sel _ rootBackedLmAuthority_tableCheck,
   projectPositive _ rootBackedLmAuthority_tableCheck,
   projectFault _ rootBackedLmAuthority_tableCheck,
   ep1_stage1_extra_intrinsics_dual_authority_capstone_nonvacuous⟩

/-! ## §2. Cross-Root 3-Way Kernel Closure (`MR` + `LM` + `Anneal`) -/

section CrossRootForgedControls
open Lean Meta

private structure CrossRootForgedArgs where
  authC : Expr
  authUC : Expr
  invAuth : Expr
  swapUbAuth : Expr
  swapPanicAuth : Expr
  mutatedAuthD1 : Expr
  mutatedAuthD2 : Expr
  mutatedAuthD3 : Expr
  mutatedAuthD4 : Expr
  lmToMr : Expr
  mrOutToLm : Expr
  mrRetKindToLm : Expr
  runnerTy : Expr
  runnerPf : Expr
  forgedRunnerTy : Expr
  forgedRunnerPf : Expr
  nilMir : Expr
  unsV : Expr
  noneV : Expr

private def crNs : Name :=
  `Anneal.Mir.Stage1ExtraIntrinsicsCorrespondenceTests.CrossRoot
private def crBNs : Name :=
  `Anneal.Mir.Stage1ExtraIntrinsicsDualSpec
private def crCNs : Name :=
  `Anneal.Mir.DropBinderAndSubtypeBundle.Corpus
private def crMrNs : Name :=
  `MiniRustSpec.Stage1ExtraIntrinsicsMR
private def crLmNs : Name :=
  `LeanMiriSpec.Stage1ExtraIntrinsicsLM

private def crThmD (name : Name) (ty pf : Expr) : Declaration :=
  .thmDecl { name, levelParams := [], type := ty, value := pf }

private def crDefD (name : Name) (ty val : Expr) : Declaration :=
  .defnDecl { name, levelParams := [], type := ty, value := val,
              hints := .regular 0, safety := .safe }

private def crMkEq (ty l r : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [1]) ty l r

private def crMkRefl (ty x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) ty x

private def crEqTrue (e : Expr) : Expr :=
  crMkEq (mkConst ``Bool) e (mkConst ``Bool.true)

private def crReflTrue : Expr :=
  crMkRefl (mkConst ``Bool) (mkConst ``Bool.true)

private def crEqFalse (e : Expr) : Expr :=
  crMkEq (mkConst ``Bool) e (mkConst ``Bool.false)

private def crReflFalse : Expr :=
  crMkRefl (mkConst ``Bool) (mkConst ``Bool.false)

private def buildForgedCore (a : CrossRootForgedArgs) :
    CoreM (List (String × Declaration × Declaration)) := do
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let obsTy := mkConst (crBNs ++ `S1Obs)
  let domNs := crBNs ++ `S1Domain
  let clsNs := crBNs ++ `S1Class
  let clsTy := mkConst clsNs
  let mrObsTy0 := mkConst (crMrNs ++ `MrS1Obs)
  let lmObsTy := mkConst (crLmNs ++ `LmS1Obs)
  let lmObsC (c : Name) : Expr := mkConst (crLmNs ++ `LmS1Obs ++ c)
  let lmObserve := mkConst (crLmNs ++ `lmS1Observe)
  let lmObserveU := mkConst (crLmNs ++ `lmS1ObserveU)
  let lmTrObserve := mkConst (crLmNs ++ `lmS1TrustedObserve)
  let optVerdTy :=
    mkApp (mkConst ``Option [0]) (mkApp (mkConst (crCNs ++ `Verdict)) obsTy)
  let listMrTy := mkApp (mkConst ``List [0]) mrObsTy0
  let tblCheck (x : Expr) := mkApp (mkConst (crBNs ++ `lmTableCheckOf)) x
  let mrObs (tb : Bool) (i : Nat) : Expr :=
    mkApp2 (mkConst (crMrNs ++ `mrS1Observe)) (toExpr tb) (mkNatLit i)
  let trObs (tb : Bool) (i : Nat) : Expr :=
    mkApp2 (mkConst (crMrNs ++ `mrS1TrustedObserve)) (toExpr tb) (mkNatLit i)
  let lmObs (tb : Bool) (i : Nat) : Expr :=
    mkApp2 lmObserve (toExpr tb) (mkNatLit i)
  let lmObsU (tb : Bool) (i : Nat) : Expr :=
    mkApp2 lmObserveU (toExpr tb) (mkNatLit i)
  let lmTrObs (tb : Bool) (i : Nat) : Expr :=
    mkApp2 lmTrObserve (toExpr tb) (mkNatLit i)
  let mrC (c : Name) : Expr := mkConst (crMrNs ++ `MrS1Obs ++ c)
  let mrSc (n : Nat) : Expr := mkApp (mrC `okScalar) (mkNatLit n)
  let lmSc (n : Nat) : Expr := mkApp (lmObsC `okScalar) (mkNatLit n)
  let mrPair (x y : Nat) : Expr :=
    mkApp2 (mrC `okPair) (mkNatLit x) (mkNatLit y)
  let lmPair (x y : Nat) : Expr :=
    mkApp2 (lmObsC `okPair) (mkNatLit x) (mkNatLit y)
  let mrSlice (l sz al el : Nat) : Expr :=
    mkApp4 (mrC `okSlice) (mkNatLit l) (mkNatLit sz) (mkNatLit al) (mkNatLit el)
  let lmSlice (l sz al el : Nat) : Expr :=
    mkApp4 (lmObsC `okSlice) (mkNatLit l) (mkNatLit sz) (mkNatLit al) (mkNatLit el)
  let repTy ← MetaM.run' <| inferType
    (mkApp (mkConst (crBNs ++ `s1Encode))
      (mkApp (mkConst (crBNs ++ `S1Obs.scalar)) (mkNatLit 0)))
  let optObsTy := mkApp (mkConst ``Option [0]) obsTy
  let noneObs := mkApp (mkConst ``Option.none [0]) obsTy
  let quint (t x y z w : Nat) : MetaM Expr := do
    let p4 ← mkAppM ``Prod.mk #[mkNatLit z, mkNatLit w]
    let p3 ← mkAppM ``Prod.mk #[mkNatLit y, p4]
    let p2 ← mkAppM ``Prod.mk #[mkNatLit x, p3]
    mkAppM ``Prod.mk #[mkNatLit t, p2]
  let scalarObs (n : Nat) :=
    mkApp (mkConst (crBNs ++ `S1Obs.scalar)) (mkNatLit n)
  let pairObs (x y : Nat) :=
    mkApp2 (mkConst (crBNs ++ `S1Obs.pair)) (mkNatLit x) (mkNatLit y)
  let someObs (e : Expr) := mkApp2 (mkConst ``Option.some [0]) obsTy e
  let decode (t : Expr) := mkApp (mkConst (crBNs ++ `s1Decode)) t
  let encode (o : Expr) := mkApp (mkConst (crBNs ++ `s1Encode)) o
  let q07100 ← MetaM.run' <| quint 0 7 1 0 0
  let q07000 ← MetaM.run' <| quint 0 7 0 0 0
  let q12310 ← MetaM.run' <| quint 1 2 3 1 0
  let q12301 ← MetaM.run' <| quint 1 2 3 0 1
  let q12300 ← MetaM.run' <| quint 1 2 3 0 0
  let q30000 ← MetaM.run' <| quint 3 0 0 0 0
  let lmVerd (x : Expr) (tb : Bool) (i : Nat) : Expr :=
    mkApp3 (mkConst (crBNs ++ `S1LmAuthority.verdict)) x (toExpr tb) (mkNatLit i)
  let isRet (e : Expr) : Expr := mkApp2 (mkConst (crCNs ++ `isReturn)) obsTy e
  let isFault (e : Expr) : Expr := mkApp2 (mkConst (crCNs ++ `isFaultV)) obsTy e
  let mrVerd (tb : Bool) (i : Nat) : Expr :=
    mkApp2 (mkConst (crBNs ++ `mrVerdict)) (toExpr tb) (mkNatLit i)
  let trVerd (tb : Bool) (i : Nat) : Expr :=
    mkApp2 (mkConst (crBNs ++ `trustedVerdict)) (toExpr tb) (mkNatLit i)
  let s1BundleTy := mkConst (crBNs ++ `S1Bundle)
  let selOf (d : Name) : Expr :=
    mkApp2 (mkConst ``Option.some [0]) (mkConst domNs) (mkConst (domNs ++ d))
  let domCheck (d : Name) (x : Expr) : Expr :=
    mkApp2 (mkConst (crBNs ++ `lmCheckOf)) (selOf d) x
  let some (.defnInfo lmChkInfo) := (← getEnv).find? (crBNs ++ `lmCheckOf)
    | throwError "cross-root: lmCheckOf definition missing"
  let checkOnS1Model := lmChkInfo.value.bindingBody!.bindingBody!.appFn!
  let allTrueGate ← MetaM.run' <|
    withLocalDeclD `sel (mkApp (mkConst ``Option [0]) (mkConst domNs)) fun sel =>
      withLocalDeclD `i (mkConst (crBNs ++ `S1Case)) fun i =>
        mkLambdaFVars #[sel, i] (mkConst ``Bool.true)
  let mrVerdictInvFn ← MetaM.run' <|
    withLocalDeclD `tb boolTy fun tb =>
      withLocalDeclD `i (mkConst (crBNs ++ `S1Case)) fun i =>
        mkLambdaFVars #[tb, i]
          (mkApp2 (mkConst (crBNs ++ `mrVerdictFn))
            (mkApp (mkConst ``Bool.not) tb) i)
  let mrSideInvD4 := mkApp3 (mkConst (crBNs ++ `sideOf))
    (selOf `d4) (mkConst (crBNs ++ `mrGate)) mrVerdictInvFn
  let mrSideInvD4Check := mkApp checkOnS1Model mrSideInvD4
  let lmVerdictFake36 ← MetaM.run' <|
    withLocalDeclD `tb boolTy fun tb =>
      withLocalDeclD `i (mkConst (crBNs ++ `S1Case)) fun i => do
        let iVal := mkApp2 (mkConst ``Fin.val) (mkNatLit 60) i
        let is36 := mkApp2 (mkConst ``Nat.beq) iVal (mkNatLit 36)
        let fake42 := mkApp2 (mkConst ``Option.some [0])
          (mkApp (mkConst (crCNs ++ `Verdict)) obsTy)
          (mkApp2 (mkConst (crCNs ++ `Verdict.returns)) obsTy (scalarObs 42))
        let body := mkApp4 (mkConst ``cond [1]) optVerdTy is36 fake42
          (mkApp3 (mkConst (crBNs ++ `lmVerdictFn)) a.authUC tb i)
        mkLambdaFVars #[tb, i] body
  let lmSideAllTrueFake36 := mkApp3 (mkConst (crBNs ++ `sideOf))
    (selOf `d3) allTrueGate lmVerdictFake36
  let lmSideAllTrueFake36Check := mkApp checkOnS1Model lmSideAllTrueFake36
  let fin36 : Expr :=
    mkApp3 (mkConst ``Fin.mk) (mkNatLit 60) (mkNatLit 36)
      (mkApp2 (mkConst ``Nat.le_add_left) (mkNatLit 37) (mkNatLit 23))
  let fin41 : Expr :=
    mkApp3 (mkConst ``Fin.mk) (mkNatLit 60) (mkNatLit 41)
      (mkApp2 (mkConst ``Nat.le_add_left) (mkNatLit 42) (mkNatLit 18))
  let lmMapBasic := mkApp4 (mkConst ``List.map [0, 0]) lmObsTy mrObsTy0 a.lmToMr
    (mkConst (crLmNs ++ `lmS1ExpectedBasic))
  let lmMapTb := mkApp4 (mkConst ``List.map [0, 0]) lmObsTy mrObsTy0 a.lmToMr
    (mkConst (crLmNs ++ `lmS1ExpectedTb))
  let eqCtl (what : String) (tag : Name) (ty lhs bad good : Expr) :
      String × Declaration × Declaration :=
    (what, crThmD (crNs ++ `forged ++ tag) (crMkEq ty lhs bad) (crMkRefl ty lhs),
      crThmD (crNs ++ `honest ++ tag) (crMkEq ty lhs good) (crMkRefl ty lhs))
  let verdTy := mkApp (mkConst (crCNs ++ `Verdict)) obsTy
  let someVerd (v : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) verdTy v
  let retVerd (o : Expr) : Expr := mkApp2 (mkConst (crCNs ++ `Verdict.returns)) obsTy o
  let ubVerd : Expr := someVerd (mkApp (mkConst (crCNs ++ `Verdict.undefinedBehavior)) obsTy)
  return [
      -- REAL-authority verdict controls: the kernel must push REAL (non-unrolled)
      -- `lmS1Observe` through `lmAuthority`'s `LmS1Obs.rec` translation. (They
      -- replace A1's `lmTableCheckOf authC = false` control proved by
      -- `lmAuthority_tableCheck`, which a bare `true ≠ false` constructor clash
      -- rejects without consulting the authority at all.)
      eqCtl "forged REAL lmAuthority verdict: D1 case 0 (wrapping_add) returns (4, 0) instead of (4, 128)"
        `realAuthCase0 optVerdTy (lmVerd a.authC false 0)
        (someVerd (retVerd (pairObs 4 0))) (someVerd (retVerd (pairObs 4 128))),
      eqCtl "forged REAL lmAuthority verdict: D1 case 4 (unchecked_add overflow) returns instead of ub"
        `realAuthCase4 optVerdTy (lmVerd a.authC true 4)
        (someVerd (retVerd (scalarObs 4))) ubVerd,
      eqCtl "forged REAL lmAuthority verdict: D2 case 25 (signed i8 -1<1) unsigned (1, 1) instead of (1, 255)"
        `realAuthCase25 optVerdTy (lmVerd a.authC false 25)
        (someVerd (retVerd (pairObs 1 1))) (someVerd (retVerd (pairObs 1 255))),
      eqCtl "forged REAL lmAuthority verdict: D2 case 28 (pure repeatability) returns (255, 1) instead of (255, 255)"
        `realAuthCase28 optVerdTy (lmVerd a.authC true 28)
        (someVerd (retVerd (pairObs 255 1))) (someVerd (retVerd (pairObs 255 255))),
      eqCtl "forged REAL lmAuthority verdict: D3 case 34 (const_eval_select intrinsic) returns 99 instead of 4"
        `realAuthCase34 optVerdTy (lmVerd a.authC false 34)
        (someVerd (retVerd (scalarObs 99))) (someVerd (retVerd (scalarObs 4))),
      eqCtl "forged REAL lmAuthority verdict: D3 case 41 (extern type) ub instead of unsupported"
        `realAuthCase41 optVerdTy (lmVerd a.authC false 41) ubVerd a.unsV,
      eqCtl "forged REAL lmAuthority verdict: OOB case 60 ub instead of fail-closed unsupported"
        `realAuthCase60 optVerdTy (lmVerd a.authC true 60) ubVerd a.unsV,
      ("ill-typed 0 = 1",
        crThmD (crNs ++ `forged.zeroEqOne)
          (crMkEq natTy (mkNatLit 0) (mkNatLit 1)) (crMkRefl natTy (mkNatLit 0)),
        crThmD (crNs ++ `honest.zeroEqZero)
          (crMkEq natTy (mkNatLit 0) (mkNatLit 0)) (crMkRefl natTy (mkNatLit 0))),
      ("negated D1 LM side certificate",
        crThmD (crNs ++ `forged.lmD1False) (crEqFalse (domCheck `d1 a.authUC)) crReflFalse,
        crThmD (crNs ++ `honest.lmD1True) (crEqTrue (domCheck `d1 a.authUC)) crReflTrue),
      ("negated D2 LM side certificate",
        crThmD (crNs ++ `forged.lmD2False) (crEqFalse (domCheck `d2 a.authUC)) crReflFalse,
        crThmD (crNs ++ `honest.lmD2True) (crEqTrue (domCheck `d2 a.authUC)) crReflTrue),
      ("negated D3 LM side certificate",
        crThmD (crNs ++ `forged.lmD3False) (crEqFalse (domCheck `d3 a.authUC)) crReflFalse,
        crThmD (crNs ++ `honest.lmD3True) (crEqTrue (domCheck `d3 a.authUC)) crReflTrue),
      ("negated D4 LM side certificate (direct Eq.refl)",
        crThmD (crNs ++ `forged.lmD4False) (crEqFalse (domCheck `d4 a.authUC)) crReflFalse,
        crThmD (crNs ++ `honest.lmD4True) (crEqTrue (domCheck `d4 a.authUC)) crReflTrue),
      ("mode-inverted D4 LM authority (Bool.not tb) certificate",
        crThmD (crNs ++ `forged.modeInverted) (crEqTrue (domCheck `d4 a.invAuth)) crReflTrue,
        crThmD (crNs ++ `honest.modeInvertedFalse) (crEqFalse (domCheck `d4 a.invAuth)) crReflFalse),
      ("mutated-cell D1 LM authority (case 0 overwritten with ub)",
        crThmD (crNs ++ `forged.mutatedD1) (crEqTrue (tblCheck a.mutatedAuthD1)) crReflTrue,
        crThmD (crNs ++ `honest.mutatedD1False) (crEqFalse (tblCheck a.mutatedAuthD1)) crReflFalse),
      ("mutated-cell D2 LM authority (case 25 overwritten with ub)",
        crThmD (crNs ++ `forged.mutatedD2) (crEqTrue (domCheck `d2 a.mutatedAuthD2)) crReflTrue,
        crThmD (crNs ++ `honest.mutatedD2False) (crEqFalse (domCheck `d2 a.mutatedAuthD2)) crReflFalse),
      ("mutated-cell D3 LM authority (case 33 overwritten with ub)",
        crThmD (crNs ++ `forged.mutatedD3) (crEqTrue (domCheck `d3 a.mutatedAuthD3)) crReflTrue,
        crThmD (crNs ++ `honest.mutatedD3False) (crEqFalse (domCheck `d3 a.mutatedAuthD3)) crReflFalse),
      ("mutated-cell D4 LM authority (case 53 overwritten with ub)",
        crThmD (crNs ++ `forged.mutatedD4) (crEqTrue (domCheck `d4 a.mutatedAuthD4)) crReflTrue,
        crThmD (crNs ++ `honest.mutatedD4False) (crEqFalse (domCheck `d4 a.mutatedAuthD4)) crReflFalse),
      ("ub/unsupported-swapped LM translation certificate",
        crThmD (crNs ++ `forged.swappedUbTranslation)
          (crEqTrue (tblCheck a.swapUbAuth)) crReflTrue,
        crThmD (crNs ++ `honest.swappedUbTranslationFalse)
          (crEqFalse (tblCheck a.swapUbAuth)) crReflFalse),
      ("specPanic/unsupported-swapped LM translation out-of-range verdict",
        crThmD (crNs ++ `forged.swappedPanicOutOfRange)
          (crMkEq optVerdTy (lmVerd a.swapPanicAuth false 60) a.unsV)
          (crMkRefl optVerdTy (lmVerd a.swapPanicAuth false 60)),
        crThmD (crNs ++ `honest.swappedPanicOutOfRangeNone)
          (crMkEq optVerdTy (lmVerd a.swapPanicAuth false 60) a.noneV)
          (crMkRefl optVerdTy (lmVerd a.swapPanicAuth false 60))),
      ("forged D4 DualCorrespondenceBundle from mode-inverted LM authority",
        crDefD (crNs ++ `forged.bundleModeInverted) s1BundleTy
          (mkApp3 (mkConst (crBNs ++ `bundleOfSel)) (selOf `d4) a.invAuth crReflTrue),
        crDefD (crNs ++ `honest.bundleFromUnrolledD1) s1BundleTy
          (mkApp3 (mkConst (crBNs ++ `bundleOfSel)) (selOf `d1) a.authUC crReflTrue)),
      ("forged unified LM table check on mode-inverted authority vs D1 mode-invariant acceptance",
        crThmD (crNs ++ `forged.modeInvertedUnified) (crEqTrue (tblCheck a.invAuth)) crReflTrue,
        crThmD (crNs ++ `honest.d1ModeInverted) (crEqTrue (domCheck `d1 a.invAuth)) crReflTrue),
      ("forged mode-inverted D4 MR side check (case 51 flips between basic & TB)",
        crThmD (crNs ++ `forged.mrSideInvD4)
          (crEqTrue mrSideInvD4Check) crReflTrue,
        crThmD (crNs ++ `honest.mrSideInvD4False)
          (crEqFalse mrSideInvD4Check) crReflFalse),
      ("forged all-true D3 LM side check with case 36 returning okScalar 42 vs Trusted unsupported",
        crThmD (crNs ++ `forged.lmSideFake36)
          (crEqTrue lmSideAllTrueFake36Check) crReflTrue,
        crThmD (crNs ++ `honest.lmSideFake36False)
          (crEqFalse lmSideAllTrueFake36Check) crReflFalse),
      eqCtl "forged mrGate admits honestUnsupported case 36"
        `mrGate36 boolTy
        (mkApp2 (mkConst (crBNs ++ `mrGate))
          (mkApp (mkConst ``Option.none [0]) (mkConst domNs)) fin36)
        (toExpr true) (toExpr false),
      eqCtl "forged lmGate (D3) admits honestUnsupported case 41 (extern type)"
        `lmGate41 boolTy
        (mkApp2 (mkConst (crBNs ++ `lmGate)) (selOf `d3) fin41)
        (toExpr true) (toExpr false),
      ("forged codec decode of non-zero padding (0,7,1,0,0)",
        crThmD (crNs ++ `forged.decodePadding0)
          (crMkEq optObsTy (decode q07100) (someObs (scalarObs 7)))
          (crMkRefl optObsTy (decode q07100)),
        crThmD (crNs ++ `honest.decodeCanonical0)
          (crMkEq optObsTy (decode q07000) (someObs (scalarObs 7)))
          (crMkRefl optObsTy (decode q07000))),
      ("forged codec decode of non-zero padding (1,2,3,1,0)",
        crThmD (crNs ++ `forged.decodePadding1a)
          (crMkEq optObsTy (decode q12310) (someObs (pairObs 2 3)))
          (crMkRefl optObsTy (decode q12310)),
        crThmD (crNs ++ `honest.decodeCanonical1a)
          (crMkEq optObsTy (decode q12300) (someObs (pairObs 2 3)))
          (crMkRefl optObsTy (decode q12300))),
      ("forged codec decode of non-zero padding (1,2,3,0,1)",
        crThmD (crNs ++ `forged.decodePadding1b)
          (crMkEq optObsTy (decode q12301) (someObs (pairObs 2 3)))
          (crMkRefl optObsTy (decode q12301)),
        crThmD (crNs ++ `honest.decodeCanonical1b)
          (crMkEq optObsTy (decode q12301) noneObs)
          (crMkRefl optObsTy (decode q12301))),
      ("forged codec decode of invalid wire tag 3",
        crThmD (crNs ++ `forged.decodeTag3)
          (crMkEq optObsTy (decode q30000) (someObs (scalarObs 0)))
          (crMkRefl optObsTy (decode q30000)),
        crThmD (crNs ++ `honest.decodeTag3None)
          (crMkEq optObsTy (decode q30000) noneObs)
          (crMkRefl optObsTy (decode q30000))),
      ("forged colliding codec encodings (scalar 0 = pair 0 0)",
        crThmD (crNs ++ `forged.encodeCollision)
          (crMkEq repTy (encode (scalarObs 0)) (encode (pairObs 0 0)))
          (crMkRefl repTy (encode (scalarObs 0))),
        crThmD (crNs ++ `honest.encodePair23)
          (crMkEq repTy (encode (pairObs 2 3)) q12300)
          (crMkRefl repTy (encode (pairObs 2 3)))),
      -- D1 arithmetic & shifts forgeries (Trusted, MiniRust, LeanMiri)
      eqCtl "forged D1 case 0 (wrapping_add): LM faults instead of wrapping to (4, 128)"
        `d1Case0LmUb lmObsTy (lmObsU false 0) (lmObsC `ub) (lmPair 4 128),
      eqCtl "forged D1 case 1 (wrapping_sub): Trusted wraps -128i8-1 to 129 instead of 127"
        `d1Case1TrWrong mrObsTy0 (trObs false 1) (mrPair 254 129) (mrPair 254 127),
      eqCtl "forged D1 case 2 (wrapping_mul): MiniRust wraps -128i8*-1 to 0 instead of 128"
        `d1Case2MrWrong mrObsTy0 (mrObs false 2) (mrPair 144 0) (mrPair 144 128),
      ("forged D1 case 4 (unchecked_add u8 overflow): Trusted accepts",
        crThmD (crNs ++ `forged.case4TrAccepts) (crEqTrue (isRet (trVerd false 4))) crReflTrue,
        crThmD (crNs ++ `honest.case4TrFaults) (crEqTrue (isFault (trVerd false 4))) crReflTrue),
      ("forged D1 case 4 (unchecked_add u8 overflow): MiniRust accepts",
        crThmD (crNs ++ `forged.case4MrAccepts) (crEqTrue (isRet (mrVerd false 4))) crReflTrue,
        crThmD (crNs ++ `honest.case4MrFaults) (crEqTrue (isFault (mrVerd false 4))) crReflTrue),
      ("forged D1 case 4 (unchecked_add u8 overflow): LeanMiri accepts",
        crThmD (crNs ++ `forged.case4LmAccepts) (crEqTrue (isRet (lmVerd a.authUC false 4))) crReflTrue,
        crThmD (crNs ++ `honest.case4LmFaults) (crEqTrue (isFault (lmVerd a.authUC false 4))) crReflTrue),
      eqCtl "forged D1 case 5 (unchecked_add i8 overflow): LM wraps to 128 instead of ub"
        `d1Case5LmWrap lmObsTy (lmObsU false 5) (lmSc 128) (lmObsC `ub),
      eqCtl "forged D1 case 7 (unchecked_sub u8 underflow): LM wraps to 254 instead of ub"
        `d1Case7LmWrap lmObsTy (lmObsU false 7) (lmSc 254) (lmObsC `ub),
      eqCtl "forged D1 case 11 (unchecked_mul i8 MIN*-1): MR wraps to 128 instead of ub"
        `d1Case11MrWrap mrObsTy0 (mrObs true 11) (mrSc 128) (mrC `ub),
      eqCtl "forged D1 case 12 (unchecked_div -7/2): LM floors to -4 (252) instead of truncating -3 (253)"
        `d1Case12LmFloor lmObsTy (lmObsU false 12) (lmPair 252 25) (lmPair 253 25),
      eqCtl "forged D1 case 13 (unchecked_div /0): LM returns 0 instead of ub"
        `d1Case13LmZero lmObsTy (lmObsU false 13) (lmSc 0) (lmObsC `ub),
      eqCtl "forged D1 case 14 (unchecked_div i8 MIN/-1): Trusted wraps to 128 instead of ub"
        `d1Case14TrMin mrObsTy0 (trObs false 14) (mrSc 128) (mrC `ub),
      eqCtl "forged D1 case 15 (unchecked_rem -7%2): MR gives positive rem 1 instead of -1 (255)"
        `d1Case15MrPos mrObsTy0 (mrObs false 15) (mrPair 1 3) (mrPair 255 3),
      eqCtl "forged D1 case 17 (unchecked_rem i8 MIN%-1): LM returns 0 instead of ub"
        `d1Case17LmMin lmObsTy (lmObsU true 17) (lmSc 0) (lmObsC `ub),
      eqCtl "forged D1 case 18 (unchecked_shl mixed u32<<i8): LM shifts wrong to (48, 1)"
        `d1Case18LmWrong lmObsTy (lmObsU false 18) (lmPair 48 1) (lmPair 48 32),
      eqCtl "forged D1 case 19 (unchecked_shl count==width): LM returns 0 instead of ub"
        `d1Case19LmWidth lmObsTy (lmObsU false 19) (lmSc 0) (lmObsC `ub),
      eqCtl "forged D1 case 20 (unchecked_shl negative -1i8): Trusted accepts instead of ub"
        `d1Case20TrNeg mrObsTy0 (trObs false 20) (mrSc 0) (mrC `ub),
      eqCtl "forged D1 case 20 (unchecked_shl negative -1i8): LM accepts instead of ub"
        `d1Case20LmNeg lmObsTy (lmObsU false 20) (lmSc 0) (lmObsC `ub),
      eqCtl "forged D1 case 21 (unchecked_shr arithmetic): LM logical-shifts -128i8 to 64 instead of 192"
        `d1Case21LmLogical lmObsTy (lmObsU false 21) (lmPair 64 64) (lmPair 64 192),
      eqCtl "forged D1 case 23 (unchecked_shr negative -1i8): LM accepts instead of ub"
        `d1Case23LmNeg lmObsTy (lmObsU true 23) (lmSc 192) (lmObsC `ub),
      -- D2 three_way_compare & rust#164472 forgeries
      eqCtl "forged D2 case 25 (signed i8 -1<1): LM misinterprets unsigned (1, 1) instead of (1, 255)"
        `d2Case25LmUnsigned lmObsTy (lmObsU false 25) (lmPair 1 1) (lmPair 1 255),
      eqCtl "forged D2 case 25 (signed i8 -1<1): Trusted misinterprets unsigned (1, 1)"
        `d2Case25TrUnsigned mrObsTy0 (trObs false 25) (mrPair 1 1) (mrPair 1 255),
      eqCtl "forged D2 case 26 (char 'A'<'λ'): LM reverses order to (1, 255)"
        `d2Case26LmRev lmObsTy (lmObsU false 26) (lmPair 1 255) (lmPair 255 1),
      eqCtl "forged D2 rust#164472: pure case 28 equals stateful case 29 on Trusted"
        `d2Case28Eq29Tr mrObsTy0 (trObs false 28) (trObs false 29) (mrPair 255 255),
      eqCtl "forged D2 rust#164472: pure case 28 equals stateful case 29 on MiniRust"
        `d2Case28Eq29Mr mrObsTy0 (mrObs true 28) (mrObs true 29) (mrPair 255 255),
      eqCtl "forged D2 rust#164472: pure case 28 equals stateful case 29 on LeanMiri"
        `d2Case28Eq29Lm lmObsTy (lmObsU false 28) (lmObsU false 29) (lmPair 255 255),
      eqCtl "forged D2 case 30 (arity UB): LM accepts instead of ub"
        `d2Case30LmOk lmObsTy (lmObsU false 30) (lmSc 0) (lmObsC `ub),
      -- D3 runtime mode & dynamic layout forgeries
      eqCtl "forged D3 case 31 (ub_checks): LM returns 0 (false) instead of 1 (true)"
        `d3Case31LmFalse lmObsTy (lmObsU false 31) (lmSc 0) (lmSc 1),
      eqCtl "forged D3 case 32 (ub_checks arity UB): LM returns 1 instead of ub"
        `d3Case32LmOk lmObsTy (lmObsU false 32) (lmSc 1) (lmObsC `ub),
      eqCtl "forged D3 case 33 (const_eval_select): Trusted picks const branch 999 instead of runtime 42"
        `d3Case33TrConst mrObsTy0 (trObs false 33) (mrSc 999) (mrSc 42),
      eqCtl "forged D3 case 33 (const_eval_select): MiniRust picks const branch 999 instead of runtime 42"
        `d3Case33MrConst mrObsTy0 (mrObs false 33) (mrSc 999) (mrSc 42),
      eqCtl "forged D3 case 33 (const_eval_select): LeanMiri picks const branch 999 instead of runtime 42"
        `d3Case33LmConst lmObsTy (lmObsU false 33) (lmSc 999) (lmSc 42),
      eqCtl "forged D3 case 34 (const_eval_select intrinsic): LM picks const branch 99 instead of 4"
        `d3Case34LmConst lmObsTy (lmObsU false 34) (lmSc 99) (lmSc 4),
      eqCtl "forged D3 case 35 (const_eval_select non-tuple UB): LM accepts instead of ub"
        `d3Case35LmOk lmObsTy (lmObsU false 35) (lmSc 42) (lmObsC `ub),
      eqCtl "forged D3 case 36 (opaque callee): Trusted returns ub instead of honest unsupported"
        `d3Case36TrUb mrObsTy0 (trObs false 36) (mrC `ub) (mrC `unsupported),
      eqCtl "forged D3 case 36 (opaque callee): LM returns okScalar 42 instead of honest unsupported"
        `d3Case36LmOk lmObsTy (lmObsU false 36) (lmSc 42) (lmObsC `unsupported),
      eqCtl "forged D3 case 37 (size_of_val u32/unit): LM claims size_of () = 1 instead of 0"
        `d3Case37LmWrong lmObsTy (lmObsU false 37) (lmPair 4 1) (lmPair 4 0),
      eqCtl "forged D3 case 39 (size_of_val [u32]): LM claims empty slice size = 4 instead of 0"
        `d3Case39LmWrong lmObsTy (lmObsU false 39) (lmPair 12 4) (lmPair 12 0),
      eqCtl "forged D3 case 40 (size_of_val isize::MAX overflow): Trusted accepts instead of ub"
        `d3Case40TrOk mrObsTy0 (trObs false 40) (mrSc 0) (mrC `ub),
      eqCtl "forged D3 case 40 (size_of_val isize::MAX overflow): LM accepts instead of ub"
        `d3Case40LmOk lmObsTy (lmObsU false 40) (lmSc 0) (lmObsC `ub),
      eqCtl "forged D3 case 41 (size_of_val extern): LM returns ub instead of honest unsupported"
        `d3Case41LmUb lmObsTy (lmObsU false 41) (lmObsC `ub) (lmObsC `unsupported),
      eqCtl "forged D3 case 42 (size_of_val dyn Trait): MR returns ub instead of honest unsupported"
        `d3Case42MrUb mrObsTy0 (mrObs false 42) (mrC `ub) (mrC `unsupported),
      eqCtl "forged D3 case 42 (size_of_val dyn Trait): LM returns okScalar 4 instead of unsupported"
        `d3Case42LmOk lmObsTy (lmObsU false 42) (lmSc 4) (lmObsC `unsupported),
      eqCtl "forged D3 case 44 (align_of_val u64/str): LM claims align_of str = 4 instead of 1"
        `d3Case44LmWrong lmObsTy (lmObsU false 44) (lmPair 8 4) (lmPair 8 1),
      eqCtl "forged D3 case 46 (align_of_val isize::MAX overflow): LM accepts instead of ub"
        `d3Case46LmOk lmObsTy (lmObsU true 46) (lmSc 4) (lmObsC `ub),
      eqCtl "forged D3 case 47 (align_of_val extern): LM returns okScalar 1 instead of unsupported"
        `d3Case47LmOk lmObsTy (lmObsU false 47) (lmSc 1) (lmObsC `unsupported),
      eqCtl "forged D3 case 48 (align_of_val dyn Trait): MR returns okScalar 4 instead of unsupported"
        `d3Case48MrOk mrObsTy0 (mrObs true 48) (mrSc 4) (mrC `unsupported),
      eqCtl "forged honestUnsupported set: s1ClassOf 36 = threeWay"
        `class36ThreeWay clsTy (mkApp (mkConst (crBNs ++ `s1ClassOf)) (mkNatLit 36))
        (mkConst (clsNs ++ `threeWay)) (mkConst (clsNs ++ `honestUnsupported)),
      eqCtl "forged honestUnsupported set: s1ClassOf 40 (UB) = honestUnsupported"
        `class40Uns clsTy (mkApp (mkConst (crBNs ++ `s1ClassOf)) (mkNatLit 40))
        (mkConst (clsNs ++ `honestUnsupported)) (mkConst (clsNs ++ `threeWay)),
      -- D4 verus#3633 & slice::from_raw_parts(_mut) forgeries
      eqCtl "forged D4 case 49 (raw-ptr copy drop-inertia): Trusted runs Guarded::drop (999)"
        `d4Case49TrDrop mrObsTy0 (trObs false 49) (mrPair 999 999) (mrPair 77 77),
      eqCtl "forged D4 case 49 (raw-ptr copy drop-inertia): LM runs Guarded::drop (999)"
        `d4Case49LmDrop lmObsTy (lmObsU true 49) (lmPair 999 999) (lmPair 77 77),
      eqCtl "forged D4 case 50 (TB inertia under FnEntry &Guarded): Trusted faults under TB"
        `d4Case50TrTbUb mrObsTy0 (trObs true 50) (mrC `ub) (mrSc 77),
      eqCtl "forged D4 case 50 (TB inertia under FnEntry &Guarded): MiniRust faults under TB"
        `d4Case50MrTbUb mrObsTy0 (mrObs true 50) (mrC `ub) (mrSc 77),
      eqCtl "forged D4 case 50 (TB inertia under FnEntry &Guarded): LeanMiri faults under TB"
        `d4Case50LmTbUb lmObsTy (lmObsU true 50) (lmObsC `ub) (lmSc 77),
      eqCtl "forged D4 case 51 mode invariance: Trusted basic = treeBorrows"
        `d4Case51TrInv mrObsTy0 (trObs false 51) (trObs true 51) (mrSc 88),
      eqCtl "forged D4 case 51 mode invariance: MiniRust basic = treeBorrows"
        `d4Case51MrInv mrObsTy0 (mrObs false 51) (mrObs true 51) (mrSc 88),
      eqCtl "forged D4 case 51 mode invariance: LeanMiri basic = treeBorrows"
        `d4Case51LmInv lmObsTy (lmObsU false 51) (lmObsU true 51) (lmSc 88),
      eqCtl "forged D4 case 51: LeanMiri returns 88 under Tree Borrows instead of ub"
        `d4Case51LmTbOk lmObsTy (lmObsU true 51) (lmSc 88) (lmObsC `ub),
      eqCtl "forged mode-sensitivity predicate: case 50 marked mode-sensitive"
        `modeSens50 boolTy (mkApp (mkConst (crMrNs ++ `s1CaseModeSensitive)) (mkNatLit 50))
        (toExpr true) (toExpr false),
      eqCtl "forged D4 case 52 (drop raw-ptr local): Trusted triggers Guarded::drop (999)"
        `d4Case52TrDrop mrObsTy0 (trObs false 52) (mrSc 999) (mrSc 77),
      eqCtl "forged D4 case 52 (drop raw-ptr local): LM faults with ub instead of 77"
        `d4Case52LmUb lmObsTy (lmObsU true 52) (lmObsC `ub) (lmSc 77),
      eqCtl "forged D4 case 53 (slice::from_raw_parts imm): LM returns wrong element 20 instead of 30"
        `d4Case53LmWrong lmObsTy (lmObsU false 53) (lmSlice 3 12 4 20) (lmSlice 3 12 4 30),
      eqCtl "forged D4 case 54 (slice::from_raw_parts_mut): MR fails to observe write 99 (reads 20)"
        `d4Case54MrStale mrObsTy0 (mrObs true 54) (mrSlice 3 12 4 20) (mrSlice 3 12 4 99),
      eqCtl "forged D4 case 55 (empty slice len=0): LM claims align=1 instead of 4"
        `d4Case55LmAlign lmObsTy (lmObsU false 55) (lmSlice 0 0 1 0) (lmSlice 0 0 4 0),
      eqCtl "forged D4 case 56 (null slice len=0): Trusted accepts as empty slice"
        `d4Case56TrOk mrObsTy0 (trObs false 56) (mrSlice 0 0 4 0) (mrC `ub),
      eqCtl "forged D4 case 56 (null slice len=0): MiniRust accepts as empty slice"
        `d4Case56MrOk mrObsTy0 (mrObs true 56) (mrSlice 0 0 4 0) (mrC `ub),
      eqCtl "forged D4 case 56 (null slice len=0): LeanMiri accepts as empty slice"
        `d4Case56LmOk lmObsTy (lmObsU false 56) (lmSlice 0 0 4 0) (lmObsC `ub),
      eqCtl "forged D4 case 57 (misaligned slice base+2): LeanMiri accepts instead of ub"
        `d4Case57LmOk lmObsTy (lmObsU true 57) (lmSlice 1 4 4 0) (lmObsC `ub),
      eqCtl "forged D4 case 58 (OOB slice[3]): LeanMiri accepts instead of ub"
        `d4Case58LmOk lmObsTy (lmObsU false 58) (lmSc 40) (lmObsC `ub),
      eqCtl "forged D4 case 59 (slice len=2^61 overflow): LeanMiri accepts instead of ub"
        `d4Case59LmOk lmObsTy (lmObsU true 59) (lmSc 0) (lmObsC `ub),
      -- Cross-mode table lock & out-of-range forgeries
      ("forged cross-mode frozen-table lock (s1LmExpectedBasic = lmS1ExpectedTb.map lmToMr)",
        crThmD (crNs ++ `forged.frozenTableCrossMode)
          (crMkEq listMrTy (mkConst (crBNs ++ `s1LmExpectedBasic)) lmMapTb)
          (crMkRefl listMrTy (mkConst (crBNs ++ `s1LmExpectedBasic))),
        crThmD (crNs ++ `honest.frozenTableBasic)
          (crMkEq listMrTy (mkConst (crBNs ++ `s1LmExpectedBasic)) lmMapBasic)
          (crMkRefl listMrTy (mkConst (crBNs ++ `s1LmExpectedBasic)))),
      ("forged cross-mode MiniRust expected-table lock (mrS1ExpectedBasic = lmS1ExpectedTb.map lmToMr)",
        crThmD (crNs ++ `forged.mrExpectedCrossMode)
          (crMkEq listMrTy (mkConst (crMrNs ++ `mrS1ExpectedBasic)) lmMapTb)
          (crMkRefl listMrTy (mkConst (crMrNs ++ `mrS1ExpectedBasic))),
        crThmD (crNs ++ `honest.mrExpectedTb)
          (crMkEq listMrTy (mkConst (crMrNs ++ `mrS1ExpectedTb)) lmMapTb)
          (crMkRefl listMrTy (mkConst (crMrNs ++ `mrS1ExpectedTb)))),
      eqCtl "forged LM out-of-range cell 60 returns okScalar 0 instead of unsupported"
        `lmOutOfRange60 lmObsTy (lmObsU false 60) (lmSc 0) (lmObsC `unsupported),
      eqCtl "forged observer-level out-of-range cell 100 returns ub instead of unsupported"
        `obsOob100 mrObsTy0 (mkApp a.lmToMr (lmObsU true 100)) (mrC `ub) (mrC `unsupported),
      -- Direct forged controls on REAL (non-unrolled) `lmS1Observe`, REAL
      -- `lmAuthority`, and REAL `lmS1TrustedObserve` across D1, D2, D3, D4, OOB!
      eqCtl "forged REAL lmS1Observe D1 case 0 (wrapping_add): returns ub instead of (4, 128)"
        `realLmCase0 lmObsTy (lmObs false 0) (lmObsC `ub) (lmPair 4 128),
      eqCtl "forged REAL lmS1Observe D1 case 4 (unchecked_add overflow): returns 4 instead of ub"
        `realLmCase4 lmObsTy (lmObs false 4) (lmSc 4) (lmObsC `ub),
      eqCtl "forged REAL lmS1Observe D1 case 12 (unchecked_div -7/2): floors to (252, 25)"
        `realLmCase12 lmObsTy (lmObs false 12) (lmPair 252 25) (lmPair 253 25),
      eqCtl "forged REAL lmS1Observe D1 case 20 (unchecked_shl neg -1i8): returns 0 instead of ub"
        `realLmCase20 lmObsTy (lmObs true 20) (lmSc 0) (lmObsC `ub),
      eqCtl "forged REAL lmS1Observe D2 case 25 (signed i8 -1<1): unsigned (1, 1)"
        `realLmCase25 lmObsTy (lmObs false 25) (lmPair 1 1) (lmPair 1 255),
      eqCtl "forged REAL lmS1Observe D2 case 28 (pure repeatability): non-repeatable (255, 1)"
        `realLmCase28 lmObsTy (lmObs true 28) (lmPair 255 1) (lmPair 255 255),
      eqCtl "forged REAL lmS1Observe D2 case 30 (arity UB): returns 0 instead of ub"
        `realLmCase30 lmObsTy (lmObs false 30) (lmSc 0) (lmObsC `ub),
      eqCtl "forged REAL lmS1Observe D3 case 31 (ub_checks): returns 0 instead of 1"
        `realLmCase31 lmObsTy (lmObs false 31) (lmSc 0) (lmSc 1),
      eqCtl "forged REAL lmS1Observe D3 case 34 (const_eval_select intrinsic): returns 99 instead of 4"
        `realLmCase34 lmObsTy (lmObs false 34) (lmSc 99) (lmSc 4),
      eqCtl "forged REAL lmS1Observe D3 case 35 (const_eval_select non-tuple UB): returns 42 instead of ub"
        `realLmCase35 lmObsTy (lmObs true 35) (lmSc 42) (lmObsC `ub),
      eqCtl "forged REAL lmS1Observe D3 case 40 (size_of_val overflow): returns 0 instead of ub"
        `realLmCase40 lmObsTy (lmObs false 40) (lmSc 0) (lmObsC `ub),
      eqCtl "forged REAL lmS1Observe D3 case 41 (extern type): returns ub instead of unsupported"
        `realLmCase41 lmObsTy (lmObs false 41) (lmObsC `ub) (lmObsC `unsupported),
      eqCtl "forged REAL lmS1Observe D3 case 42 (dyn Trait): returns 4 instead of unsupported"
        `realLmCase42 lmObsTy (lmObs true 42) (lmSc 4) (lmObsC `unsupported),
      eqCtl "forged REAL lmS1Observe out-of-range cell 60: returns ub instead of unsupported"
        `realLmCase60 lmObsTy (lmObs false 60) (lmObsC `ub) (lmObsC `unsupported),
      eqCtl "forged REAL lmS1TrustedObserve D4 case 51 TB: returns 88 instead of ub"
        `realLmTrCase51Tb lmObsTy (lmTrObs true 51) (lmSc 88) (lmObsC `ub) ]

private def buildForgedLocksAndCompanions (a : CrossRootForgedArgs) :
    CoreM (List (String × Declaration × Declaration)) := do
  let boolTy := mkConst ``Bool
  let natTy := mkConst ``Nat
  let mrObsTy0 := mkConst (crMrNs ++ `MrS1Obs)
  let lmObsC (c : Name) : Expr := mkConst (crLmNs ++ `LmS1Obs ++ c)
  let mrC (c : Name) : Expr := mkConst (crMrNs ++ `MrS1Obs ++ c)
  let mrSc (n : Nat) : Expr := mkApp (mrC `okScalar) (mkNatLit n)
  let lmSc (n : Nat) : Expr := mkApp (lmObsC `okScalar) (mkNatLit n)
  let lmOutTy := mkConst (crLmNs ++ `S1TrustedOutcome)
  let lmOutC (c : Name) : Expr := mkConst (crLmNs ++ `S1TrustedOutcome ++ c)
  let lmRkTy := mkConst (crLmNs ++ `S1RetKind)
  let lmRkC (c : Name) : Expr := mkConst (crLmNs ++ `S1RetKind ++ c)
  let capMirTy ← MetaM.run' <| inferType (mkConst (crMrNs ++ `s1Case0Mir))
  let layoutTy ← MetaM.run' <| inferType (mkConst (crMrNs ++ `s1U8Layout))
  let lmCombine12 := mkApp a.lmToMr
    (mkApp2 (mkConst (crLmNs ++ `s1Combine)) (lmSc 1) (lmSc 2))
  let optNatTy := mkApp (mkConst ``Option [0]) natTy
  let someNat (n : Nat) : Expr :=
    mkApp2 (mkConst ``Option.some [0]) natTy (mkNatLit n)
  let rawTag (tb : Bool) (i : Nat) : Expr :=
    mkApp4 (mkConst ``Option.map [0, 0])
      (mkConst (crMrNs ++ `S1TrustedOutcome)) natTy
      (mkConst (crBNs ++ `s1OutcomeTag))
      (mkApp2 (mkConst (crBNs ++ `trustedRawOutcome)) (toExpr tb) (mkNatLit i))
  let lmDropCompU := mkApp (mkConst (crLmNs ++ `lmS1Run))
    (mkApp (mkConst (crLmNs ++ `lmS1GuardedDropCompanionU)) (toExpr false))
  let optKindTy := mkApp (mkConst ``Option [0])
    (mkConst `Trusted.Rustc.V2026_06_01.MirSemantics.RustIntrinsicKind)
  let someKind (k : Name) : Expr :=
    mkApp2 (mkConst ``Option.some [0])
      (mkConst `Trusted.Rustc.V2026_06_01.MirSemantics.RustIntrinsicKind)
      (mkConst (`Trusted.Rustc.V2026_06_01.MirSemantics.RustIntrinsicKind ++ k))
  let clsWrapAdd := mkApp
    (mkConst `Trusted.Rustc.V2026_06_01.MirSemantics.classifyRustIntrinsic?)
    (mkApp (mkConst (crMrNs ++ `S1ExtraIntrinsic.defPath))
      (mkConst (crMrNs ++ `S1ExtraIntrinsic.wrappingAdd)))
  let intrLen := mkApp2 (mkConst ``List.length [0])
    (mkConst (crMrNs ++ `S1ExtraIntrinsic))
    (mkConst (crMrNs ++ `allS1ExtraIntrinsics))
  let termClean (tb : Bool) (prog : Name) : Expr :=
    mkApp3 (mkConst (crBNs ++ `s1TerminatesCleanly))
      (toExpr tb) (mkConst (crMrNs ++ prog)) (mkNatLit 120)
  let eqCtl (what : String) (tag : Name) (ty lhs bad good : Expr) :
      String × Declaration × Declaration :=
    (what, crThmD (crNs ++ `forged ++ tag) (crMkEq ty lhs bad) (crMkRefl ty lhs),
      crThmD (crNs ++ `honest ++ tag) (crMkEq ty lhs good) (crMkRefl ty lhs))
  -- Forged UNIVERSAL lock statements re-using the honest universal proof term:
  -- the kernel must reject the mutated statement while the honest statement is
  -- re-accepted verbatim.
  let univForged (lockTag : Name) (badRhs : Array Expr → MetaM Expr) :
      CoreM (Expr × Expr × Expr) := do
    let lockName := crNs ++ `fixtureLock ++ lockTag
    let some (.thmInfo info) := (← getEnv).find? lockName
      | throwError "cross-root: universal lock {lockName} missing"
    let forgedTy ← MetaM.run' <| forallTelescope info.type fun xs body => do
      let some (ty, lhs, _) := body.eq?
        | throwError "cross-root: universal lock {lockName} is not an equation"
      mkForallFVars xs (crMkEq ty lhs (← badRhs xs))
    return (forgedTy, info.type, mkConst lockName)
  let (combForgedTy, combTy, combPf) ← univForged `s1Combine fun xs =>
    pure (mkApp a.lmToMr xs[0]!)
  let (rkForgedTy, rkTy, rkPf) ← univForged `s1RetKindOf fun _ =>
    pure (lmRkC `scalar)
  let (stepForgedTy, stepTy, stepPf) ← univForged `s1TrustedStep fun xs =>
    pure (mkApp (mkConst (crNs ++ `mrRunToLm)) xs[1]!)
  let (obsOfForgedTy, obsOfTy, obsOfPf) ← univForged `trustedObsOf fun _ =>
    pure (mrC `unsupported)
  let (trObsForgedTy, trObsTy, trObsPf) ← univForged `trustedObserve fun _ =>
    pure (mrC `unsupported)
  let lmCharCmp (x y : Nat) : Expr :=
    mkApp (mkConst (crLmNs ++ `s1ObsOfStepNat)) <|
      mkAppN (mkConst (crLmNs ++ `s1RunArith))
        #[mkConst `Miri.MIR.BinOp.Cmp,
          mkConst (crLmNs ++ `s1LmLayChar),
          mkConst (crLmNs ++ `s1LmLayChar),
          mkConst (crLmNs ++ `s1LmLayOrdering),
          mkNatLit x, mkNatLit y]
  return [
      ("forged universal s1Combine lock (combine always returns its first half)",
        crThmD (crNs ++ `forged.combineUniversal) combForgedTy combPf,
        crThmD (crNs ++ `honest.combineUniversal) combTy combPf),
      ("forged universal s1RetKindOf lock (every case returns a scalar)",
        crThmD (crNs ++ `forged.retKindOfUniversal) rkForgedTy rkPf,
        crThmD (crNs ++ `honest.retKindOfUniversal) rkTy rkPf),
      ("forged universal s1TrustedStep lock (Trusted step is the identity)",
        crThmD (crNs ++ `forged.stepUniversal) stepForgedTy stepPf,
        crThmD (crNs ++ `honest.stepUniversal) stepTy stepPf),
      ("forged universal trustedObsOf lock (every outcome maps to unsupported)",
        crThmD (crNs ++ `forged.trustedObsOfUniversal) obsOfForgedTy obsOfPf,
        crThmD (crNs ++ `honest.trustedObsOfUniversal) obsOfTy obsOfPf),
      ("forged universal trustedObserve lock (every (tb, idx) maps to unsupported)",
        crThmD (crNs ++ `forged.trustedObserveUniversal) trObsForgedTy trObsPf,
        crThmD (crNs ++ `honest.trustedObserveUniversal) trObsTy trObsPf),
      eqCtl "forged LM char boundary: surrogate 0xDFFF succeeds instead of ub"
        `lmCharDfff mrObsTy0 (mkApp a.lmToMr (lmCharCmp 0xDFFF 0x41)) (mrSc 1) (mrC `ub),
      eqCtl "forged LM char boundary: out-of-range 0x110000 succeeds instead of ub"
        `lmChar110000 mrObsTy0 (mkApp a.lmToMr (lmCharCmp 0x110000 0x41)) (mrSc 1) (mrC `ub),
      eqCtl "forged LM char boundary: valid 0xE000 < 0x10FFFF reversed to Greater (1)"
        `lmCharE000 mrObsTy0 (mkApp a.lmToMr (lmCharCmp 0xE000 0x10FFFF)) (mrSc 1) (mrSc 255),
      eqCtl "forged LM char boundary (RHS): surrogate 0xD800 in right operand succeeds instead of ub"
        `lmCharRhsD800 mrObsTy0 (mkApp a.lmToMr (lmCharCmp 0x41 0xD800)) (mrSc 255) (mrC `ub),
      eqCtl "forged LM char boundary (RHS): valid 'A' < 0xE000 reversed to Greater (1)"
        `lmCharRhsE000 mrObsTy0 (mkApp a.lmToMr (lmCharCmp 0x41 0xE000)) (mrSc 1) (mrSc 255),
      ("forged universal runner lock (ub/unsupported-swapped outcome constructors)",
        crThmD (crNs ++ `forged.runnerUniversal) a.forgedRunnerTy a.forgedRunnerPf,
        crThmD (crNs ++ `honest.runnerUniversal) a.runnerTy a.runnerPf),
      eqCtl "forged outcome bijection (mrOutToLm ub = unsupported)"
        `outcomeBijection lmOutTy
        (mkApp a.mrOutToLm (mkConst (crMrNs ++ `S1TrustedOutcome.ub)))
        (lmOutC `unsupported) (lmOutC `ub),
      eqCtl "forged S1RetKind bijection (mrRetKindToLm pair = slice)"
        `retKindBijection lmRkTy
        (mkApp a.mrRetKindToLm (mkConst (crMrNs ++ `S1RetKind.pair)))
        (lmRkC `slice) (lmRkC `pair),
      eqCtl "forged s1Combine lock (disagreeing halves combine to first half)"
        `combineDisagree mrObsTy0 lmCombine12 (mrSc 1) (mrC `unsupported),
      ("swapped fixture lock (s1Case0Mir = s1Case1Mir)",
        crThmD (crNs ++ `forged.swappedFixture)
          (crMkEq capMirTy (mkConst (crMrNs ++ `s1Case0Mir))
            (mkConst (crLmNs ++ `s1Case1Mir)))
          (crMkRefl capMirTy (mkConst (crMrNs ++ `s1Case0Mir))),
        crThmD (crNs ++ `honest.fixture1)
          (crMkEq capMirTy (mkConst (crMrNs ++ `s1Case1Mir))
            (mkConst (crLmNs ++ `s1Case1Mir)))
          (crMkRefl capMirTy (mkConst (crMrNs ++ `s1Case1Mir)))),
      ("swapped layout fixture lock (s1U8Layout = s1U32Layout)",
        crThmD (crNs ++ `forged.swappedLayout)
          (crMkEq layoutTy (mkConst (crMrNs ++ `s1U8Layout))
            (mkConst (crLmNs ++ `s1U32Layout)))
          (crMkRefl layoutTy (mkConst (crMrNs ++ `s1U8Layout))),
        crThmD (crNs ++ `honest.layoutU32)
          (crMkEq layoutTy (mkConst (crMrNs ++ `s1U32Layout))
            (mkConst (crLmNs ++ `s1U32Layout)))
          (crMkRefl layoutTy (mkConst (crMrNs ++ `s1U32Layout)))),
      eqCtl "forged case count (mrS1CaseCount = 61)" `caseCount natTy
        (mkConst (crMrNs ++ `mrS1CaseCount)) (mkNatLit 61)
        (mkConst (crLmNs ++ `lmS1CaseCount)),
      -- Companion non-vacuity forgeries (char surrogate, nested select, Guarded::drop, read-dropped)
      eqCtl "forged companion: Trusted invalid char 0xD800 returns okScalar 0 instead of ub"
        `compTrInvalidChar mrObsTy0
        (mkApp2 (mkConst (crMrNs ++ `mrS1TrustedObsOf))
          (mkConst (crMrNs ++ `S1RetKind.scalar))
          (mkApp2 (mkConst (crMrNs ++ `s1RunTrustedRaw))
            (mkConst (crMrNs ++ `s1Case30InvalidCharMir)) a.nilMir))
        (mrSc 0) (mrC `ub),
      eqCtl "forged companion: MiniRust invalid char 0xD800 succeeds instead of ub"
        `compMrInvalidChar mrObsTy0
        (mkApp2 (mkConst (crMrNs ++ `s1Run)) (toExpr false)
          (mkConst (crMrNs ++ `s1MrProg30InvalidChar)))
        (mrSc 0xD800) (mrC `ub),
      eqCtl "forged companion: LeanMiri invalid char 0xD800 succeeds instead of ub"
        `compLmInvalidChar mrObsTy0
        (mkApp a.lmToMr
          (mkApp (mkConst (crLmNs ++ `s1ObsOfStepNat))
            (mkApp2 (mkConst (crLmNs ++ `s1RunFixArith))
              (mkConst (crLmNs ++ `s1Case30InvalidCharMir)) (mkNatLit 0))))
        (mrSc 0) (mrC `ub),
      eqCtl "forged companion: LeanMiri nested const_eval_select succeeds instead of ub"
        `compLmNestedSelect mrObsTy0
        (mkApp a.lmToMr
          (mkApp (mkConst (crLmNs ++ `s1RunFixNestedSelectArity))
            (mkConst (crLmNs ++ `s1Case35NestedSelectMir))))
        (mrSc 0) (mrC `ub),
      eqCtl "forged companion: LeanMiri Guarded::drop companion stays 77 instead of 999"
        `compLmGuardedDrop mrObsTy0
        (mkApp a.lmToMr lmDropCompU) (mrSc 77) (mrSc 999),
      eqCtl "forged companion: MiniRust read-dropped local returns 77 instead of ub"
        `compMrReadDropped mrObsTy0
        (mkApp2 (mkConst (crMrNs ++ `s1Run)) (toExpr false)
          (mkConst (crMrNs ++ `s1MrProg52ReadDroppedUb)))
        (mrSc 77) (mrC `ub),
      -- Clean termination, 15/15 intrinsic coverage, and fuel non-vacuity forgeries
      ("forged clean termination on TB-UB case 51 (Stop.ub must fail s1TerminatesCleanly)",
        crThmD (crNs ++ `forged.termClean51Tb) (crEqTrue (termClean true `s1MrProg51)) crReflTrue,
        crThmD (crNs ++ `honest.termNoClean51Tb) (crEqFalse (termClean true `s1MrProg51)) crReflFalse),
      eqCtl "forged 15/15 intrinsic classification (wrappingAdd -> uncheckedAdd)"
        `intrClassWrap optKindTy clsWrapAdd (someKind `uncheckedAdd) (someKind `wrappingAdd),
      eqCtl "forged 15/15 intrinsic count (allS1ExtraIntrinsics.length = 14)"
        `intrCount natTy intrLen (mkNatLit 14) (mkNatLit 15),
      eqCtl "forged Trusted case 36 unsupported is fuel exhaustion (tag 3)"
        `trCase36OutOfFuel optNatTy (rawTag false 36) (someNat 3) (someNat 2),
      eqCtl "forged Trusted outOfFuel tag collapses onto unsupported (tag 2)"
        `trOutOfFuelTag natTy
        (mkApp (mkConst (crBNs ++ `s1OutcomeTag))
          (mkConst (crMrNs ++ `S1TrustedOutcome.outOfFuel)))
        (mkNatLit 2) (mkNatLit 3),
      eqCtl "forged MiniRust case 0 stops within fuel := 1 (fuel non-vacuity)"
        `mrProg0Fuel1 boolTy
        (mkApp3 (mkConst (crBNs ++ `mrProgStopsWithinFuel))
          (toExpr false) (mkConst (crMrNs ++ `s1MrProg0)) (mkNatLit 1))
        (toExpr true) (toExpr false),
      eqCtl "forged MiniRust case 0 exhausts fuel := 120"
        `mrProg0Fuel120 boolTy
        (mkApp3 (mkConst (crBNs ++ `mrProgStopsWithinFuel))
          (toExpr false) (mkConst (crMrNs ++ `s1MrProg0)) (mkNatLit 120))
        (toExpr false) (toExpr true) ]

private def runCrossRootForgedControls (a : CrossRootForgedArgs) :
    CoreM (Nat × Nat) := do
  let saved ← getEnv
  let rejection (d : Declaration) : CoreM (Option String) := do
    let r ← try addDecl d; pure none
      catch ex => pure (some (← ex.toMessageData.toString))
    setEnv saved
    return r
  let pairs := (← buildForgedCore a) ++ (← buildForgedLocksAndCompanions a)
  let mut rejected : Nat := 0
  let mut twins : Nat := 0
  let mut seenForged : NameSet := {}
  let mut seenHonest : NameSet := {}
  let mut seenPayloads : Array (Expr × Expr) := #[]
  for (what, d, h) in pairs do
    -- Statement well-formedness & sort gate: the forged STATEMENT itself must
    -- be a kernel-well-typed proposition (for `.thmDecl`, strictly `Prop`) or
    -- type (checked by adding it as a scratch axiom that is immediately rolled
    -- back), so a rejection can only come from the forged VALUE failing to
    -- inhabit a well-formed claim, never from a malformed claim or sort mismatch.
    let (dName, dTy, dVal?, dIsThm) : Name × Expr × Option Expr × Bool := match d with
      | .thmDecl v => (v.name, v.type, some v.value, true)
      | .defnDecl v => (v.name, v.type, some v.value, false)
      | _ => (.anonymous, mkConst ``True, none, false)
    let (hName, hTy, hVal?) : Name × Expr × Option Expr := match h with
      | .thmDecl v => (v.name, v.type, some v.value)
      | .defnDecl v => (v.name, v.type, some v.value)
      | _ => (.anonymous, mkConst ``True, none)
    let some dVal := dVal?
      | throwError "cross-root negative control MALFORMED: {what} forged decl is not a thm/def"
    if dName.isAnonymous || hName.isAnonymous || hVal?.isNone then
      throwError "cross-root negative control MALFORMED: {what} is not a thm/def pair"
    if seenForged.contains dName then
      throwError "cross-root negative control DUPLICATE forged name: {dName}"
    seenForged := seenForged.insert dName
    if seenHonest.contains hName then
      throwError "cross-root negative control DUPLICATE honest name: {hName}"
    seenHonest := seenHonest.insert hName
    if seenPayloads.any (fun (ty', val') => ty' == dTy && val' == dVal) then
      throwError "cross-root negative control DUPLICATE forged payload: {what} ({dName})"
    seenPayloads := seenPayloads.push (dTy, dVal)
    if dTy == hTy && dVal? == hVal? then
      throwError "cross-root negative control VACUOUS: {what} forged and honest twins are identical"
    let wfAx : AxiomVal :=
      { name := dName ++ `wellFormed, levelParams := [], type := dTy, isUnsafe := false }
    if let some msg ← rejection (.axiomDecl wfAx) then
      throwError "cross-root negative control MALFORMED: forged statement of {what} is not kernel-well-typed: {msg}"
    if dIsThm then
      let isP ← MetaM.run' <| isProp dTy
      unless isP do
        throwError "cross-root negative control MALFORMED: forged theorem statement of {what} is not a Prop"
    match ← rejection d with
    | none =>
      throwError "cross-root negative control FAILED: kernel accepted {what}"
    | some msg =>
      -- Only `(kernel)` type mismatches count: never elaboration, unknown
      -- constant, or resource (`deep recursion`) accidents.
      unless msg.startsWith "(kernel)" &&
          (msg.splitOn "type mismatch").length > 1 do
        throwError "cross-root negative control VACUOUS: {what} was not rejected by a kernel type mismatch: {msg}"
    rejected := rejected + 1
    if let some msg ← rejection h then
      throwError "cross-root negative control VACUOUS: honest twin of {what} was rejected: {msg}"
    twins := twins + 1
  let natTy := mkConst ``Nat
  if let some msg ← rejection (crThmD (crNs ++ `honest.selfTest)
      (crMkEq natTy (mkNatLit 2) (mkNatLit 2)) (crMkRefl natTy (mkNatLit 2))) then
    throwError "cross-root control harness self-test failed: {msg}"
  -- Well-formedness & `Prop`-sort gate self-tests:
  -- (1) an ill-typed claim (`@Eq Nat 0 true`) must be caught by `axiomDecl`;
  -- (2) a well-typed non-`Prop` (`Nat`) must be caught by the `isProp` check.
  let illAx : AxiomVal :=
    { name := crNs ++ `selfTest.illTyped, levelParams := [],
      type := crMkEq natTy (mkNatLit 0) (mkConst ``Bool.true), isUnsafe := false }
  if (← rejection (.axiomDecl illAx)).isNone then
    throwError "cross-root control harness self-test failed: ill-typed statement passed the well-formedness gate"
  if ← MetaM.run' <| isProp natTy then
    throwError "cross-root control harness self-test failed: Nat passed the Prop-sort gate"
  return (rejected, twins)

end CrossRootForgedControls

set_option maxRecDepth 8192 in
open Lean Elab Command Meta in
run_cmd do
  let opts := (← getOptions).setBool `Elab.async false
  let sp : SearchPath :=
    [System.FilePath.mk ".lake/build/lib/lean",
     System.FilePath.mk "examples/.lake/build/lib/lean"]
  initSearchPath (← findSysroot) sp
  let baseEnv ← importModules
    #[{ module := `Anneal.Mir.Stage1ExtraIntrinsicsDualSpec },
      { module := `MiniRustSpec.Stage1ExtraIntrinsicsMR },
      { module := `LeanMiriSpec.Stage1ExtraIntrinsicsLM }]
    {} 0
  let ns := `Anneal.Mir.Stage1ExtraIntrinsicsCorrespondenceTests.CrossRoot
  let bNs := `Anneal.Mir.Stage1ExtraIntrinsicsDualSpec
  let cNs := `Anneal.Mir.DropBinderAndSubtypeBundle.Corpus
  let mrNs := `MiniRustSpec.Stage1ExtraIntrinsicsMR
  let lmNs := `LeanMiriSpec.Stage1ExtraIntrinsicsLM
  let act : CoreM (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Array Name) := do
    let addDef (name : Name) (val : Expr) : CoreM Expr := do
      let ty ← MetaM.run' <| inferType val
      addDecl <| .defnDecl {
        name, levelParams := [], type := ty, value := val,
        hints := .regular 0, safety := .safe }
      return ty
    let addThm (name : Name) (ty pf : Expr) : CoreM Unit := do
      addDecl <| .thmDecl { name, levelParams := [], type := ty, value := pf }
    let addThmInfer (name : Name) (pf : Expr) : CoreM Unit := do
      let ty ← MetaM.run' <| inferType pf
      addThm name ty pf
    let boolTy := mkConst ``Bool
    let natTy := mkConst ``Nat
    let eqTrue (e : Expr) : Expr :=
      mkApp3 (mkConst ``Eq [1]) boolTy e (mkConst ``Bool.true)
    let reflTrue : Expr :=
      mkApp2 (mkConst ``Eq.refl [1]) boolTy (mkConst ``Bool.true)
    let mkEq (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty a b
    let mkRefl (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty a

    -- 1. Genuine LeanMiri authority over REAL `lmS1Observe` (translation via
    -- `LmS1Obs.rec.{1}`, zero mocks).
    let obsTy := mkConst (bNs ++ `S1Obs)
    let verdTy := mkApp (mkConst (cNs ++ `Verdict)) obsTy
    let optVerdTy := mkApp (mkConst ``Option [0]) verdTy
    let someV (e : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) verdTy e
    let noneV : Expr := mkApp (mkConst ``Option.none [0]) verdTy
    let retV (e : Expr) : Expr :=
      mkApp2 (mkConst (cNs ++ `Verdict.returns)) obsTy e
    let ubV := someV (mkApp (mkConst (cNs ++ `Verdict.undefinedBehavior)) obsTy)
    let unsV := someV (mkApp (mkConst (cNs ++ `Verdict.unsupported)) obsTy)
    let lmObsTy := mkConst (lmNs ++ `LmS1Obs)
    let lmObsC (c : Name) : Expr := mkConst (lmNs ++ `LmS1Obs ++ c)
    let mkToVerdict (swapUbUns : Bool) (swapPanicUns : Bool) : MetaM Expr :=
      withLocalDeclD `o lmObsTy fun o => do
        let motive := mkLambda `x .default lmObsTy optVerdTy
        let m1 := mkLambda `v .default natTy
          (someV (retV (mkApp (mkConst (bNs ++ `S1Obs.scalar)) (.bvar 0))))
        let m2 := mkLambda `a .default natTy <| mkLambda `b .default natTy <|
          someV (retV (mkApp2 (mkConst (bNs ++ `S1Obs.pair)) (.bvar 1) (.bvar 0)))
        let m3 := mkLambda `l .default natTy <| mkLambda `sz .default natTy <|
          mkLambda `al .default natTy <| mkLambda `el .default natTy <|
          someV (retV (mkApp4 (mkConst (bNs ++ `S1Obs.slice))
            (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))
        let m4 := if swapUbUns then unsV else ubV
        let m5 := if swapUbUns then ubV else if swapPanicUns then noneV else unsV
        let m6 := if swapPanicUns then unsV else noneV
        mkLambdaFVars #[o] (mkAppN (mkConst (lmNs ++ `LmS1Obs.rec) [1])
          #[motive, m1, m2, m3, m4, m5, m6, o])
    let toVName := ns ++ `lmS1ToVerdict
    let _ ← addDef toVName (← MetaM.run' <| mkToVerdict false false)
    let toV := mkConst toVName
    let mkAuth (observe toVerdict : Expr) : Expr :=
      mkApp3 (mkConst (bNs ++ `S1LmAuthority.mk)) lmObsTy observe toVerdict
    let lmObserve := mkConst (lmNs ++ `lmS1Observe)
    let lmObserveU := mkConst (lmNs ++ `lmS1ObserveU)
    let authName := ns ++ `lmAuthority
    let _ ← addDef authName (mkAuth lmObserve toV)
    let authC := mkConst authName
    let authUName := ns ++ `lmAuthorityU
    let _ ← addDef authUName (mkAuth lmObserveU toV)
    let authUC := mkConst authUName
    let mut added : Array Name := #[toVName, authName, authUName]

    -- 2. Translation fidelity (anti-mock): 6-constructor bijection
    -- `LmS1Obs ≃ MrS1Obs`, `lmS1ToVerdict = s1VerdictOf ∘ lmToMr`, and `Eq.refl`
    -- locks on frozen expected & Trusted tables.
    let mrObsTy0 := mkConst (mrNs ++ `MrS1Obs)
    let ctorNames : List Name :=
      [`okScalar, `okPair, `okSlice, `ub, `unsupported, `specPanic]
    let mkCtorMap (srcInd dstInd : Name) (ctors : List Name) : MetaM Expr := do
      let srcTy := mkConst srcInd
      withLocalDeclD `o srcTy fun o => do
        let motive := mkLambda `x .default srcTy (mkConst dstInd)
        let mut minors : Array Expr := #[]
        for c in ctors do
          let cTy ← inferType (mkConst (srcInd ++ c))
          minors := minors.push (← forallTelescope cTy fun xs _ =>
            mkLambdaFVars xs (mkAppN (mkConst (dstInd ++ c)) xs))
        mkLambdaFVars #[o]
          (mkAppN (mkConst (srcInd ++ `rec) [1]) (#[motive] ++ minors ++ #[o]))
    let mkPointwise (ind : Name) (ctors : List Name) (resTy : Expr)
        (lhs rhs : Expr → Expr) : MetaM (Expr × Expr) := do
      withLocalDeclD `o (mkConst ind) fun o => do
        let motive ← mkLambdaFVars #[o] (mkEq resTy (lhs o) (rhs o))
        let mut minors : Array Expr := #[]
        for c in ctors do
          let cTy ← inferType (mkConst (ind ++ c))
          minors := minors.push (← forallTelescope cTy fun xs _ =>
            mkLambdaFVars xs
              (mkRefl resTy (lhs (mkAppN (mkConst (ind ++ c)) xs))))
        let pf ← mkLambdaFVars #[o]
          (mkAppN (mkConst (ind ++ `rec) [0]) (#[motive] ++ minors ++ #[o]))
        let ty ← mkForallFVars #[o] (mkEq resTy (lhs o) (rhs o))
        return (ty, pf)
    let lmToMrName := ns ++ `lmToMr
    let _ ← addDef lmToMrName
      (← MetaM.run' <| mkCtorMap (lmNs ++ `LmS1Obs) (mrNs ++ `MrS1Obs) ctorNames)
    let mrToLmName := ns ++ `mrToLm
    let _ ← addDef mrToLmName
      (← MetaM.run' <| mkCtorMap (mrNs ++ `MrS1Obs) (lmNs ++ `LmS1Obs) ctorNames)
    added := added.push lmToMrName |>.push mrToLmName
    let lmToMr := mkConst lmToMrName
    let mrToLm := mkConst mrToLmName
    let fidelity : List (Name × Name × Expr × (Expr → Expr) × (Expr → Expr)) :=
      [ (`translation_fidelity, lmNs ++ `LmS1Obs, optVerdTy,
          fun o => mkApp toV o,
          fun o => mkApp (mkConst (bNs ++ `s1VerdictOf)) (mkApp lmToMr o)),
        (`lmToMr_mrToLm, mrNs ++ `MrS1Obs, mrObsTy0,
          fun o => mkApp lmToMr (mkApp mrToLm o), fun o => o),
        (`mrToLm_lmToMr, lmNs ++ `LmS1Obs, lmObsTy,
          fun o => mkApp mrToLm (mkApp lmToMr o), fun o => o) ]
    for (tag, ind, resTy, lhs, rhs) in fidelity do
      let (ty, pf) ← MetaM.run' <| mkPointwise ind ctorNames resTy lhs rhs
      addThm (ns ++ tag) ty pf
      added := added.push (ns ++ tag)
    let listMrTy := mkApp (mkConst ``List [0]) mrObsTy0
    for (rootTbl, lmTbl) in
        [(`s1LmExpectedBasic, `lmS1ExpectedBasic),
         (`s1LmExpectedTb, `lmS1ExpectedTb)] do
      let lhs := mkConst (bNs ++ rootTbl)
      let rhs := mkApp4 (mkConst ``List.map [0, 0]) lmObsTy mrObsTy0 lmToMr
        (mkConst (lmNs ++ lmTbl))
      let n := ns ++ `frozenTableLock ++ rootTbl
      addThm n (mkEq listMrTy lhs rhs) (mkRefl listMrTy lhs)
      added := added.push n
    for (mrTbl, lmTbl) in
        [(`mrS1TrustedExpectedBasic, `lmS1TrustedExpectedBasic),
         (`mrS1TrustedExpectedTb, `lmS1TrustedExpectedTb)] do
      let lhs := mkConst (mrNs ++ mrTbl)
      let rhs := mkApp4 (mkConst ``List.map [0, 0]) lmObsTy mrObsTy0 lmToMr
        (mkConst (lmNs ++ lmTbl))
      let n := ns ++ `trustedTableLock ++ mrTbl
      addThm n (mkEq listMrTy lhs rhs) (mkRefl listMrTy lhs)
      added := added.push n
    -- MiniRust's OWN expected tables (`mrS1Expected*`, the RHS of
    -- `mrS1Observe_table`) locked onto LM's frozen tables by `Eq.refl`.
    for (mrTbl, lmTbl) in
        [(`mrS1ExpectedBasic, `lmS1ExpectedBasic),
         (`mrS1ExpectedTb, `lmS1ExpectedTb)] do
      let lhs := mkConst (mrNs ++ mrTbl)
      let rhs := mkApp4 (mkConst ``List.map [0, 0]) lmObsTy mrObsTy0 lmToMr
        (mkConst (lmNs ++ lmTbl))
      let n := ns ++ `expectedTableLock ++ mrTbl
      addThm n (mkEq listMrTy lhs rhs) (mkRefl listMrTy lhs)
      added := added.push n

    -- 2b. Certificates over REAL `lmS1Observe`:
    -- (a) `lmAuthority_eq_unrolled` via `lmS1ObserveU.eq_src`;
    -- (b) `lmAuthority_tableCheck : lmTableCheckOf lmAuthority = true` proved
    --     directly in the kernel from `lmS1Observe_table` + `translation_fidelity`
    --     + `frozenTableLock` (zero OOM, zero mocks!), plus `lmAuthorityU_tableCheck`
    --     transported along `lmAuthority_eq_unrolled.symm`;
    -- (c) Direct kernel `Eq.refl` evaluation of `lmS1ObserveU` covering ALL 120
    --     cells across `D1` (`lmSideCheckU.d1`), `D2` (`lmSideCheckU.d2`), `D3`
    --     (`lmSideCheckU.d3`), and all 22 `D4` cells `49..59 × {false, true}`
    --     (`lmCellU_d4_*`, evaluated individually so each cell frees its WHNF cache);
    -- (d) `S1LmFailClosed` from `lmS1Observe_out_of_range`.
    let eqName := ns ++ `lmAuthority_eq_unrolled
    let eqPf ← MetaM.run' do
      let g ← withLocalDeclD `g (← inferType lmObserve) fun g =>
        mkLambdaFVars #[g] (mkAuth g toV)
      mkAppM ``congrArg #[g, mkConst (lmNs ++ `lmS1ObserveU.eq_src)]
    addThmInfer eqName eqPf
    added := added.push eqName
    let tblName := ns ++ `lmAuthority_tableCheck
    let tblPf ← MetaM.run' do
      let range60 := mkApp (mkConst ``List.range) (mkConst (mrNs ++ `mrS1CaseCount))
      let some (.defnInfo tblInfo) := (← getEnv).find? (bNs ++ `lmTableCheckOf)
        | throwError "cross-root: lmTableCheckOf definition missing"
      let tblBody := tblInfo.value.bindingBody!.instantiate1 authC
      -- `List.all allTbModes outerPred`
      let outerPred := tblBody.appArg!
      let innerPredOf (tbE : Expr) : Expr :=
        (outerPred.bindingBody!.instantiate1 tbE).appArg!
      let decInstOf (tbE idxE : Expr) : Expr :=
        ((innerPredOf tbE).bindingBody!.instantiate1 idxE).appArg!
      let mkModeCell (tb : Bool) : MetaM Expr := do
        let tbE := toExpr tb
        let rawTbl ← mkAppM (if tb then ``And.right else ``And.left)
          #[mkConst (lmNs ++ `lmS1Observe_table)]
        let frzLock := mkConst (ns ++ `frozenTableLock ++
          if tb then `s1LmExpectedTb else `s1LmExpectedBasic)
        let obsTb := mkApp lmObserve tbE
        let mapMap ← mkAppOptM ``List.map_map
          #[some lmObsTy, some mrObsTy0, some natTy, some lmToMr, some obsTb, some range60]
        let p1 ← mkEqSymm mapMap
        let p2 ← mkCongrArg (mkApp3 (mkConst ``List.map [0, 0]) lmObsTy mrObsTy0 lmToMr) rawTbl
        let p3 ← mkEqSymm frzLock
        let hMap ← mkEqTrans p1 (← mkEqTrans p2 p3)
        let bodyFn ← withLocalDeclD `idx natTy fun idx => do
          let memTy := mkApp3 (mkConst ``List.Mem [0]) natTy idx range60
          withLocalDeclD `hmem memTy fun hmem => do
            let memIff ← mkAppOptM ``List.mem_range
              #[some idx, some (mkConst (mrNs ++ `mrS1CaseCount))]
            let hi ← mkAppM ``Iff.mp #[memIff, hmem]
            let compF ← mkAppM ``Function.comp #[lmToMr, obsTb]
            let hGet1 ← mkEqSymm <| mkAppN (mkConst (bNs ++ `range_map_getD))
              #[compF, mkConst (mrNs ++ `mrS1CaseCount), idx, hi]
            let getFn ← withLocalDeclD `l listMrTy fun l =>
              mkLambdaFVars #[l] (mkApp4 (mkConst ``List.getD [0]) mrObsTy0 l idx
                (mkConst (mrNs ++ `MrS1Obs.unsupported)))
            let hGet2 ← mkCongrArg getFn hMap
            let hObs ← mkEqTrans hGet1 hGet2
            let hFid := mkApp (mkConst (ns ++ `translation_fidelity)) (mkApp obsTb idx)
            let hVer ← mkEqTrans hFid (← mkCongrArg (mkConst (bNs ++ `s1VerdictOf)) hObs)
            let eqProp := mkEq optVerdTy
              (mkApp3 (mkConst (bNs ++ `S1LmAuthority.verdict)) authC tbE idx)
              (mkApp2 (mkConst (bNs ++ `cellOf))
                (mkApp (mkConst (bNs ++ `lmTable)) tbE) idx)
            let hDec := mkApp3 (mkConst ``decide_eq_true) eqProp (decInstOf tbE idx) hVer
            mkLambdaFVars #[idx, hmem] hDec
        let predTb := innerPredOf tbE
        let allIff ← mkAppOptM ``List.all_eq_true #[some natTy, some predTb, some range60]
        mkAppM ``Iff.mpr #[allIff, bodyFn]
      let hAllFalse ← mkModeCell false
      let hAllTrue ← mkModeCell true
      let outerFn ← withLocalDeclD `tb boolTy fun tb => do
        let memModes := mkApp3 (mkConst ``List.Mem [0]) boolTy tb (mkConst (bNs ++ `allTbModes))
        withLocalDeclD `hm memModes fun hm => do
          let motive ← withLocalDeclD `tb' boolTy fun tb' =>
            mkLambdaFVars #[tb'] (eqTrue (mkApp outerPred tb'))
          let body := mkApp4 (mkConst ``Bool.rec [0]) motive hAllFalse hAllTrue tb
          mkLambdaFVars #[tb, hm] body
      let outerIff ← mkAppOptM ``List.all_eq_true
        #[some boolTy, some outerPred, some (mkConst (bNs ++ `allTbModes))]
      mkAppM ``Iff.mpr #[outerIff, outerFn]
    addThm tblName (eqTrue (mkApp (mkConst (bNs ++ `lmTableCheckOf)) authC)) tblPf
    added := added.push tblName
    let hA := mkConst tblName
    let tblUName := ns ++ `lmAuthorityU_tableCheck
    addThm tblUName (eqTrue (mkApp (mkConst (bNs ++ `lmTableCheckOf)) authUC))
      (mkApp4 (mkConst (bNs ++ `lmTableCheckOf_of_eq))
        authUC authC (← MetaM.run' <| mkEqSymm (mkConst eqName)) hA)
    added := added.push tblUName
    let fcName := ns ++ `lmAuthority_failClosed
    let fcPf ← MetaM.run' do
      withLocalDeclD `tb boolTy fun tb => withLocalDeclD `idx natTy fun idx => do
        let le := mkApp4 (mkConst ``LE.le [0]) natTy (mkConst ``instLENat)
          (mkConst (mrNs ++ `mrS1CaseCount)) idx
        withLocalDeclD `h le fun h => do
          let oor := mkApp3 (mkConst (lmNs ++ `lmS1Observe_out_of_range))
            tb idx h
          mkLambdaFVars #[tb, idx, h] (← mkAppM ``congrArg #[toV, oor])
    addThm fcName (mkApp (mkConst (bNs ++ `S1LmFailClosed)) authC) fcPf
    added := added.push fcName
    let hOob := mkConst fcName

    -- Direct kernel `Eq.refl` evaluation of `lmS1ObserveU` across ALL 120 cells:
    -- `D1` (48 cells), `D2` (14 cells), `D3` (36 cells) via `lmCheckOf`, and
    -- every `D4` cell `49..59 × {false, true}` (22 cells) individually!
    let domNs := bNs ++ `S1Domain
    let domains : List Name := [`d1, `d2, `d3, `d4]
    let sels : List (Name × Expr) :=
      (`unified, mkApp (mkConst ``Option.none [0]) (mkConst domNs)) ::
        domains.map fun d =>
          (d, mkApp2 (mkConst ``Option.some [0]) (mkConst domNs)
            (mkConst (domNs ++ d)))
    for (tag, sel) in sels do
      let n := ns ++ `lmSideCheckU ++ tag
      if tag != `unified then
        addThm n (eqTrue (mkApp2 (mkConst (bNs ++ `lmCheckOf)) sel authUC))
          reflTrue
      else
        addThmInfer n
          (mkApp3 (mkConst (bNs ++ `lmCheckOf_of_table)) sel authUC (mkConst tblUName))
      added := added.push n
      let n' := ns ++ `lmSideCheck ++ tag
      addThmInfer n' (mkApp3 (mkConst (bNs ++ `lmCheckOf_of_table)) sel authC hA)
      added := added.push n'
    let mut d4DirectCellNames : Array Name := #[]
    for tb in [false, true] do
      for idx in List.range 11 do
        let cIdx := 49 + idx
        let lhs := mkApp lmToMr (mkApp2 lmObserveU (toExpr tb) (mkNatLit cIdx))
        let rhs := mkApp4 (mkConst ``List.getD [0]) mrObsTy0
          (mkApp (mkConst (bNs ++ `lmTable)) (toExpr tb)) (mkNatLit cIdx)
          (mkConst (mrNs ++ `MrS1Obs.unsupported))
        let cn := ns ++ `lmCellU_d4 ++
          Name.mkSimple s!"{if tb then "tb" else "basic"}_{cIdx}"
        addThm cn (mkEq mrObsTy0 lhs rhs) (mkRefl mrObsTy0 lhs)
        added := added.push cn
        d4DirectCellNames := d4DirectCellNames.push cn

    -- 3. Close unified + 4 per-domain `DualCorrespondenceBundle` witnesses,
    -- direct-certificate bundles, lifted dual theorems, and capstone.
    let unifiedName := ns ++ `unifiedDualBundle
    let uTy ← addDef unifiedName (mkApp2 (mkConst (bNs ++ `bundleOf)) authC hA)
    unless uTy.getAppFn.isConstOf
        ``Anneal.DualCorrespondenceBundle.DualCorrespondenceBundle ||
        uTy.isConstOf (bNs ++ `S1Bundle) do
      throwError "cross-root: {unifiedName} is not a DualCorrespondenceBundle"
    added := added.push unifiedName
    let mut bundleCount : Nat := 1
    for d in domains do
      let n := ns ++ `domainBundle ++ d
      let _ ← addDef n
        (mkApp3 (mkConst (bNs ++ `domainBundleOf)) (mkConst (domNs ++ d)) authC hA)
      added := added.push n
      bundleCount := bundleCount + 1
      addThmInfer (ns ++ `domainClaims ++ d)
        (mkApp3 (mkConst (bNs ++ `domain_bundle_claims))
          (mkConst (domNs ++ d)) authC hA)
      added := added.push (ns ++ `domainClaims ++ d)
      for proj in [``DualCorrespondenceBundle.projectPositive,
                   ``DualCorrespondenceBundle.projectFault] do
        let pv ← MetaM.run' <| mkAppM proj #[mkConst n]
        let pn := ns ++ `domainProjection ++ d ++ proj.getString!.toName
        addThmInfer pn pv
        added := added.push pn
    for proj in [``DualCorrespondenceBundle.projectPositive,
                 ``DualCorrespondenceBundle.projectFault] do
      let pv ← MetaM.run' <| mkAppM proj #[mkConst unifiedName]
      let pn := ns ++ `unifiedProjection ++ proj.getString!.toName
      addThmInfer pn pv
      added := added.push pn
    for thmName in [`threeWayNormalAgreement, `crossAuthorityFaultEquiv,
                    `exactBehaviorEq_both, `projectPositive, `projectFault,
                    `modeSensitivity_present, `bundle_gate_honestUnsupported,
                    `unified_bundle_witness_kinds,
                    `dual_exact_three_way_classification,
                    `dual_no_specPanic_all_cells,
                    `dual_mode_sensitivity_exact,
                    `dual_d1_arith_closure,
                    `dual_threeWayCompare_total_order_and_repeatability,
                    `dual_d3_runtime_mode_and_layout_closure,
                    `dual_d4_rawPtr_drop_inertia_and_slice_closure,
                    `dual_all_15_stage1_extra_intrinsics_covered,
                    `dual_fuel_and_unsupported_audit] do
      addThmInfer (ns ++ thmName) (mkApp2 (mkConst (bNs ++ thmName)) authC hA)
      added := added.push (ns ++ thmName)
    addThmInfer (ns ++ `dual_fail_closed_out_of_range)
      (mkApp2 (mkConst (bNs ++ `dual_fail_closed_out_of_range)) authC hOob)
    added := added.push (ns ++ `dual_fail_closed_out_of_range)
    let capName := ns ++ `ep1_stage1_extra_intrinsics_dual_authority_capstone
    addThmInfer capName
      (mkApp3 (mkConst (bNs ++ `ep1_stage1_extra_intrinsics_dual_authority_capstone))
        authC hA hOob)
    added := added.push capName

    -- Direct-certificate bundles via `cert_transport`, locked by `Eq.refl`.
    let directBundle := ns ++ `directUnifiedBundle
    for (tag, sel) in sels do
      let directChk := ns ++ `lmSideCheck_direct ++ tag
      let pFn ← MetaM.run' <|
        withLocalDeclD `a (mkConst (bNs ++ `S1LmAuthority)) fun a =>
          mkLambdaFVars #[a] (mkApp2 (mkConst (bNs ++ `lmCheckOf)) sel a)
      addThm directChk (eqTrue (mkApp2 (mkConst (bNs ++ `lmCheckOf)) sel authC))
        (mkAppN (mkConst (bNs ++ `cert_transport))
          #[authC, authUC, mkConst eqName, pFn,
            mkConst (ns ++ `lmSideCheckU ++ tag)])
      added := added.push directChk
      let dName := if tag == `unified then directBundle
                   else ns ++ `directDomainBundle ++ tag
      let origName := if tag == `unified then unifiedName
                      else ns ++ `domainBundle ++ tag
      let dTy ← addDef dName
        (mkApp3 (mkConst (bNs ++ `bundleOfSel)) sel authC (mkConst directChk))
      added := added.push dName
      let eqBName := ns ++ `directBundle_eq ++ tag
      addThm eqBName (mkEq dTy (mkConst dName) (mkConst origName))
        (mkRefl dTy (mkConst dName))
      added := added.push eqBName

    -- 3b. Observer-level all-Nat agreement & unconditional `Mach` driver identity.
    let olAllName := ns ++ `observer_level_exact_all_nat
    let fidSymm ← MetaM.run' <|
      withLocalDeclD `o lmObsTy fun o => do
        mkLambdaFVars #[o] (← mkEqSymm (mkApp (mkConst (ns ++ `translation_fidelity)) o))
    addThmInfer olAllName
      (mkApp5 (mkConst (bNs ++ `observer_level_exact_all_nat)) authC hA hOob
        lmToMr fidSymm)
    added := added.push olAllName
    -- Unconditional `Mach` driver identity inside `CrossRoot`.
    let bmDriverName := ns ++ `bm_driver_is_minirust_steps
    addThmInfer bmDriverName
      (mkApp (mkConst (bNs ++ `steps_eq_runToStopM_bm_of))
        (mkConst `MiniRustSpec.Correspondence.stepM_bm_eq))
    added := added.push bmDriverName

    -- 3c. Cross-root 15/15 `S1ExtraIntrinsic ≃ Stage1ExtraIntrinsic` bijection
    -- pinning MR's 15-intrinsic enumeration directly onto `CallLM4_2`'s
    -- `LeanMiriSpec.Correspondence.Stage1ExtraIntrinsic`.
    let mrIntrInd := mrNs ++ `S1ExtraIntrinsic
    let lmIntrInd := `LeanMiriSpec.Correspondence.Stage1ExtraIntrinsic
    let intrCtors : List Name :=
      [`ubChecks, `constEvalSelect, `wrappingAdd, `wrappingSub, `wrappingMul,
       `uncheckedShl, `uncheckedShr, `uncheckedAdd, `uncheckedSub, `uncheckedMul,
       `uncheckedDiv, `uncheckedRem, `threeWayCompare, `sizeOfVal, `alignOfVal]
    let mrIntrToLmName := ns ++ `mrIntrinsicToLm
    let _ ← addDef mrIntrToLmName
      (← MetaM.run' <| mkCtorMap mrIntrInd lmIntrInd intrCtors)
    let lmIntrToMrName := ns ++ `lmIntrinsicToMr
    let _ ← addDef lmIntrToMrName
      (← MetaM.run' <| mkCtorMap lmIntrInd mrIntrInd intrCtors)
    added := added.push mrIntrToLmName |>.push lmIntrToMrName
    let mrIntrToLm := mkConst mrIntrToLmName
    let lmIntrToMr := mkConst lmIntrToMrName
    let defPathTy ← MetaM.run' <| inferType
      (mkApp (mkConst (mrIntrInd ++ `defPath)) (mkConst (mrIntrInd ++ `ubChecks)))
    let rustKindTy := mkConst `Trusted.Rustc.V2026_06_01.MirSemantics.RustIntrinsicKind
    let listNatTy := mkApp (mkConst ``List [0]) natTy
    for (tag, ind, resTy, lhs, rhs) in
        [ (`mrIntr_lmIntr_rt, lmIntrInd, mkConst lmIntrInd,
            fun k => mkApp mrIntrToLm (mkApp lmIntrToMr k), fun k => k),
          (`lmIntr_mrIntr_rt, mrIntrInd, mkConst mrIntrInd,
            fun k => mkApp lmIntrToMr (mkApp mrIntrToLm k), fun k => k),
          (`intrinsic_defPath_lock, mrIntrInd, defPathTy,
            fun k => mkApp (mkConst (mrIntrInd ++ `defPath)) k,
            fun k => mkApp (mkConst (lmIntrInd ++ `defPath)) (mkApp mrIntrToLm k)),
          (`intrinsic_rustKind_lock, mrIntrInd, rustKindTy,
            fun k => mkApp (mkConst (mrIntrInd ++ `toRustIntrinsicKind)) k,
            fun k => mkApp (mkConst (lmIntrInd ++ `toRustIntrinsicKind)) (mkApp mrIntrToLm k)),
          (`intrinsic_matrixCases_lock, mrIntrInd, listNatTy,
            fun k => mkApp (mkConst (mrIntrInd ++ `matrixCases)) k,
            fun k => mkApp (mkConst (lmNs ++ `lmS1IntrinsicCases)) (mkApp mrIntrToLm k)) ] do
      let (ty, pf) ← MetaM.run' <| mkPointwise ind intrCtors resTy lhs rhs
      addThm (ns ++ tag) ty pf
      added := added.push (ns ++ tag)

    -- 3c'. LM `char`-validity boundary sweep through UNMODIFIED vendored
    -- `Miri.Interpreter.Intrinsics.arithmetic` (`BinOp.Cmp` on `char` layouts,
    -- validated by `Miri.Memory.Scalar.toChar`), covering BOTH left-operand
    -- (10 points) AND right-operand (5 points, incl. antisymmetry `'A' < 0xE000`),
    -- each cell kernel-evaluated by `Eq.refl` against the SAME literals that §1
    -- `d2_char_validity_boundary_sweep_canaries` pins for Trusted.
    let mut charSweepNames : Array Name := #[]
    for (tag, x, y, expected) in
        [ ("lhs_0x0000", 0x0000, 0x41, some 255),
          ("lhs_0xD7FF", 0xD7FF, 0x41, some 1),
          ("lhs_0xD800", 0xD800, 0x41, none),
          ("lhs_0xDFFF", 0xDFFF, 0x41, none),
          ("lhs_0xE000", 0xE000, 0x41, some 1),
          ("lhs_0x10FFFF", 0x10FFFF, 0x41, some 1),
          ("lhs_0x110000", 0x110000, 0x41, none),
          ("lhs_0xFFFFFFFF", 0xFFFFFFFF, 0x41, none),
          ("lhs_0x41", 0x41, 0x41, some 0),
          ("lhs_0x40", 0x40, 0x41, some 255),
          ("rhs_0xD800", 0x41, 0xD800, none),
          ("rhs_0xDFFF", 0x41, 0xDFFF, none),
          ("rhs_0x110000", 0x41, 0x110000, none),
          ("rhs_0xFFFFFFFF", 0x41, 0xFFFFFFFF, none),
          ("rhs_0xE000", 0x41, 0xE000, some 255),
          ("rhs_0x0000", 0x41, 0x0000, some 1),
          ("rhs_0x40", 0x41, 0x40, some 1),
          ("rhs_0xD7FF", 0x41, 0xD7FF, some 255),
          ("rhs_0x10FFFF", 0x41, 0x10FFFF, some 255) ] do
      let lhs := mkApp lmToMr <| mkApp (mkConst (lmNs ++ `s1ObsOfStepNat)) <|
        mkAppN (mkConst (lmNs ++ `s1RunArith))
          #[mkConst `Miri.MIR.BinOp.Cmp, mkConst (lmNs ++ `s1LmLayChar),
            mkConst (lmNs ++ `s1LmLayChar), mkConst (lmNs ++ `s1LmLayOrdering),
            mkNatLit x, mkNatLit y]
      let rhs := match expected with
        | some v => mkApp (mkConst (mrNs ++ `MrS1Obs.okScalar)) (mkNatLit v)
        | none => mkConst (mrNs ++ `MrS1Obs.ub)
      let cn := ns ++ `lmCharSweep ++ Name.mkSimple tag
      addThm cn (mkEq mrObsTy0 lhs rhs) (mkRefl mrObsTy0 lhs)
      added := added.push cn
      charSweepNames := charSweepNames.push cn
    unless charSweepNames.size = 19 do
      throwError "cross-root: LM char boundary sweep incomplete"

    -- 3d. 3-engine companions, diagnostics, reason locks & LM theorems.
    let rcName := ns ++ `three_engine_companions_and_diagnostics
    let rcPf ← MetaM.run' do
      let parts : List Expr :=
        [ mkConst (mrNs ++ `mrS1Trusted_companions),
          mkConst (lmNs ++ `lmS1Trusted_companions),
          mkConst (mrNs ++ `mrS1_companions),
          mkConst (lmNs ++ `lmS1_companions),
          mkConst (mrNs ++ `mrS1Trusted_ub_fault_site_locks),
          mkConst (mrNs ++ `mr_ub_and_boundary_reason_locks),
          mkConst (mrNs ++ `mr_ub_reason_mode_invariance),
          mkConst (lmNs ++ `lm_honest_unsupported_boundary_reasons),
          mkConst (lmNs ++ `lm_ub_failure_reason_locks),
          mkConst (lmNs ++ `lm_slice_ub_reason_mode_invariance),
          mkConst (mrNs ++ `ep1_minirust_stage1_extra_intrinsics_universal_capstone),
          mkConst (lmNs ++ `lm_all_15_stage1_extra_intrinsics_covered),
          mkConst (lmNs ++ `lm_stage1_extra_intrinsic_unlowered_step_fails_closed),
          mkConst (lmNs ++ `ep1_lean_miri_stage1_extra_intrinsics_capstone) ]
      let rec conjRc : List Expr → MetaM Expr
        | [] => return mkConst ``True.intro
        | [p] => return p
        | p :: ps => do mkAppM ``And.intro #[p, ← conjRc ps]
      conjRc parts
    addThmInfer rcName rcPf
    added := added.push rcName

    -- 4. EXHAUSTIVE Shared-Declaration Lock (MR vs LM):
    -- Lock ALL 150 identically-typed `section Fixtures` definitions by `Eq.refl`
    -- PLUS `mrS1CaseCount = lmS1CaseCount` and `s1CaseModeSensitive = lmS1CaseModeSensitive`,
    -- PLUS constructor bijections for `S1TrustedOutcome`, `S1TrustedRun`, and
    -- `S1RetKind`, PLUS universal locks for `s1TrustedStep` / `s1RunTrustedRaw`
    -- (`s1Runner_copy_lock`), `s1Combine` (`s1Combine_copy_lock`), and
    -- `s1RetKindOf`. Fail the build if ANY shared MR/LM top-level name is unlocked!
    let fixtureNames : List Name :=
      [ `s1FixtureCaseCount, `s1Span, `s1St, `s1Bb, `s1Decl, `s1Loc,
        `s1U8Layout, `s1U32Layout, `s1UnitLayout, `s1PtrLayout, `s1PairU32Layout,
        `s1U64Layout, `s1BoolLayout, `s1I8Layout, `s1CharLayout, `s1GuardedLayout,
        `s1PairU8Layout, `s1PairUsizeLayout, `s1SliceObsLayout, `s1Arr4U32Layout,
        `s1Arr5U8Layout, `s1WidePtrLayout, `s1PairU8U32Layout, `s1Layouts,
        `s1U8Ty, `s1I8Ty, `s1U32Ty, `s1U64Ty, `s1UsizeTy, `s1IsizeTy,
        `s1BoolTy, `s1CharTy, `s1UnitTy, `s1PairU8Ty, `s1PairI8Ty,
        `s1PairU8I8Ty, `s1PairI8U8Ty, `s1PairU8U32Ty, `s1PairU32Ty,
        `s1PairUsizeTy, `s1SliceObsTy, `s1Arr4U32Ty, `s1Arr5U8Ty, `s1GuardedTy,
        `s1RawConstU8Ty, `s1RawConstU32Ty, `s1RawMutU32Ty, `s1RawConstU64Ty,
        `s1RawConstUnitTy, `s1RawConstPairU32Ty, `s1MutRefU32Ty,
        `s1RawMutGuardedTy, `s1RawConstGuardedTy, `s1ShrRefGuardedTy,
        `s1MutRefGuardedTy, `s1SliceU32Rigid, `s1ExternRigid, `s1DynTraitRigid,
        `s1RawConstSliceU32Ty, `s1RawMutSliceU32Ty, `s1ShrRefSliceU32Ty,
        `s1MutRefSliceU32Ty, `s1RawConstStrTy, `s1RawConstExternTy, `s1RawConstDynTy,
        `s1ConstU8, `s1ConstI8, `s1ConstU32, `s1ConstChar, `s1ConstU64,
        `s1ConstUsize, `s1ConstIsize, `s1FnOp, `s1FnAbi, `s1Body,
        `s1PairIntrinsicMir, `s1SingleIntrinsicMir,
        `s1Case0Mir, `s1Case1Mir, `s1Case2Mir, `s1Case3Mir, `s1Case4Mir,
        `s1Case5Mir, `s1Case6Mir, `s1Case7Mir, `s1Case8Mir, `s1Case9Mir,
        `s1Case10Mir, `s1Case11Mir, `s1Case12Mir, `s1Case13Mir, `s1Case14Mir,
        `s1Case15Mir, `s1Case16Mir, `s1Case17Mir, `s1Case18Mir, `s1Case19Mir,
        `s1Case20Mir, `s1Case21Mir, `s1Case22Mir, `s1Case23Mir, `s1Case24Mir,
        `s1Case25Mir, `s1Case26Mir, `s1Case27Mir, `s1Case28Mir,
        `s1StatefulOrdCallee, `s1Case29Mir, `s1Case30Mir, `s1Case30InvalidCharMir,
        `s1Case31Mir, `s1Case32Mir, `s1ConstFn999, `s1RtFnAdd, `s1ConstFnU8,
        `s1Case33Mir, `s1Case34Mir, `s1Case35Mir, `s1Case35NestedSelectMir,
        `s1Case36Mir, `s1Case37Mir, `s1Case38Mir, `s1Case39Mir, `s1Case40Mir,
        `s1Case41Mir, `s1Case42Mir, `s1Case43Mir, `s1Case44Mir, `s1Case45Mir,
        `s1Case46Mir, `s1Case47Mir, `s1Case48Mir, `s1GuardedDrop,
        `s1GuardedDropDirectMir, `s1Case49Mir, `s1Case50Callee, `s1Case50Mir,
        `s1Case51Callee, `s1Case51Mir, `s1Case52Mir, `s1Case53Mir, `s1Case54Mir,
        `s1Case55Mir, `s1Case56Mir, `s1Case57Mir, `s1Case58Mir, `s1Case59Mir,
        `s1EraseRetags, `s1CaseFixture?, `s1TrustedFuel ]
    let mut eqLockCount : Nat := 0
    let mut lockNames : Array Name := #[]
    for tag in fixtureNames do
      let lhs := mkConst (mrNs ++ tag)
      let rhs := mkConst (lmNs ++ tag)
      let ty ← MetaM.run' <| inferType lhs
      let lockName := ns ++ `fixtureLock ++ tag
      addThm lockName (mkEq ty lhs rhs) (mkRefl ty lhs)
      added := added.push lockName
      lockNames := lockNames.push lockName
      eqLockCount := eqLockCount + 1
    let countLockName := ns ++ `fixtureLock ++ `caseCount
    addThm countLockName
      (mkEq natTy (mkConst (mrNs ++ `mrS1CaseCount))
        (mkConst (lmNs ++ `lmS1CaseCount)))
      (mkRefl natTy (mkConst (mrNs ++ `mrS1CaseCount)))
    added := added.push countLockName
    lockNames := lockNames.push countLockName
    eqLockCount := eqLockCount + 1
    let modeSensLockName := ns ++ `fixtureLock ++ `caseModeSensitive
    let natToBoolTy := mkForall `idx .default natTy boolTy
    addThm modeSensLockName
      (mkEq natToBoolTy (mkConst (mrNs ++ `s1CaseModeSensitive))
        (mkConst (lmNs ++ `lmS1CaseModeSensitive)))
      (mkRefl natToBoolTy (mkConst (mrNs ++ `s1CaseModeSensitive)))
    added := added.push modeSensLockName
    lockNames := lockNames.push modeSensLockName
    eqLockCount := eqLockCount + 1
    unless eqLockCount = 152 do
      throwError "cross-root: expected 152 Eq.refl fixture/meta locks, got {eqLockCount}"

    -- Runner inductives (`S1TrustedOutcome`, `S1TrustedRun`) constructor bijections
    let outCtors : List Name := [`ret, `ub, `unsupported, `outOfFuel]
    let mrOutToLmName := ns ++ `mrOutToLm
    let _ ← addDef mrOutToLmName
      (← MetaM.run' <|
        mkCtorMap (mrNs ++ `S1TrustedOutcome) (lmNs ++ `S1TrustedOutcome) outCtors)
    let lmOutToMrName := ns ++ `lmOutToMr
    let _ ← addDef lmOutToMrName
      (← MetaM.run' <|
        mkCtorMap (lmNs ++ `S1TrustedOutcome) (mrNs ++ `S1TrustedOutcome) outCtors)
    added := added.push mrOutToLmName |>.push lmOutToMrName
    let mrOutToLm := mkConst mrOutToLmName
    let lmOutToMr := mkConst lmOutToMrName
    let (outRtTy1, outRtPf1) ← MetaM.run' <|
      mkPointwise (mrNs ++ `S1TrustedOutcome) outCtors
        (mkConst (mrNs ++ `S1TrustedOutcome))
        (fun o => mkApp lmOutToMr (mkApp mrOutToLm o)) (fun o => o)
    let (outRtTy2, outRtPf2) ← MetaM.run' <|
      mkPointwise (lmNs ++ `S1TrustedOutcome) outCtors
        (mkConst (lmNs ++ `S1TrustedOutcome))
        (fun o => mkApp mrOutToLm (mkApp lmOutToMr o)) (fun o => o)
    addThm (ns ++ `fixtureLock ++ `S1TrustedOutcome_mr_lm) outRtTy1 outRtPf1
    addThm (ns ++ `fixtureLock ++ `S1TrustedOutcome_lm_mr) outRtTy2 outRtPf2
    added := added.push (ns ++ `fixtureLock ++ `S1TrustedOutcome_mr_lm)
      |>.push (ns ++ `fixtureLock ++ `S1TrustedOutcome_lm_mr)
    lockNames := lockNames.push (ns ++ `fixtureLock ++ `S1TrustedOutcome_mr_lm)
      |>.push (ns ++ `fixtureLock ++ `S1TrustedOutcome_lm_mr)
    let mrRunTy := mkConst (mrNs ++ `S1TrustedRun)
    let lmRunTy := mkConst (lmNs ++ `S1TrustedRun)
    let stTy := mkConst `Trusted.Rustc.V2026_06_01.MirSemantics.MachineState
    let lmOutTy := mkConst (lmNs ++ `S1TrustedOutcome)
    let mkRunMap (srcNs dstNs : Name) (outMap : Expr) : MetaM Expr :=
      withLocalDeclD `r (mkConst (srcNs ++ `S1TrustedRun)) fun r => do
        let motive := mkLambda `x .default (mkConst (srcNs ++ `S1TrustedRun))
          (mkConst (dstNs ++ `S1TrustedRun))
        let mRun := mkLambda `s .default stTy
          (mkApp (mkConst (dstNs ++ `S1TrustedRun.running)) (.bvar 0))
        let mDone := mkLambda `o .default (mkConst (srcNs ++ `S1TrustedOutcome))
          (mkApp (mkConst (dstNs ++ `S1TrustedRun.done)) (mkApp outMap (.bvar 0)))
        mkLambdaFVars #[r]
          (mkAppN (mkConst (srcNs ++ `S1TrustedRun.rec) [1])
            #[motive, mRun, mDone, r])
    let mrRunToLmName := ns ++ `mrRunToLm
    let _ ← addDef mrRunToLmName
      (← MetaM.run' <| mkRunMap mrNs lmNs mrOutToLm)
    let lmRunToMrName := ns ++ `lmRunToMr
    let _ ← addDef lmRunToMrName
      (← MetaM.run' <| mkRunMap lmNs mrNs lmOutToMr)
    added := added.push mrRunToLmName |>.push lmRunToMrName
    let mrRunToLm := mkConst mrRunToLmName
    let lmRunToMr := mkConst lmRunToMrName
    let mkRunRt (srcNs : Name) (f g : Expr) (outRt : Name) : MetaM (Expr × Expr) :=
      withLocalDeclD `r (mkConst (srcNs ++ `S1TrustedRun)) fun r => do
        let runTy := mkConst (srcNs ++ `S1TrustedRun)
        let motive ← mkLambdaFVars #[r] (mkEq runTy (mkApp g (mkApp f r)) r)
        let mRun ← withLocalDeclD `s stTy fun s =>
          mkLambdaFVars #[s]
            (mkRefl runTy (mkApp (mkConst (srcNs ++ `S1TrustedRun.running)) s))
        let mDone ← withLocalDeclD `o (mkConst (srcNs ++ `S1TrustedOutcome)) fun o => do
          let pf ← mkAppM ``congrArg
            #[mkConst (srcNs ++ `S1TrustedRun.done), mkApp (mkConst outRt) o]
          mkLambdaFVars #[o] pf
        let pf ← mkLambdaFVars #[r]
          (mkAppN (mkConst (srcNs ++ `S1TrustedRun.rec) [0])
            #[motive, mRun, mDone, r])
        let ty ← mkForallFVars #[r] (mkEq runTy (mkApp g (mkApp f r)) r)
        return (ty, pf)
    let (runRtTy1, runRtPf1) ← MetaM.run' <|
      mkRunRt mrNs mrRunToLm lmRunToMr
        (ns ++ `fixtureLock ++ `S1TrustedOutcome_mr_lm)
    let (runRtTy2, runRtPf2) ← MetaM.run' <|
      mkRunRt lmNs lmRunToMr mrRunToLm
        (ns ++ `fixtureLock ++ `S1TrustedOutcome_lm_mr)
    addThm (ns ++ `fixtureLock ++ `S1TrustedRun_mr_lm) runRtTy1 runRtPf1
    addThm (ns ++ `fixtureLock ++ `S1TrustedRun_lm_mr) runRtTy2 runRtPf2
    added := added.push (ns ++ `fixtureLock ++ `S1TrustedRun_mr_lm)
      |>.push (ns ++ `fixtureLock ++ `S1TrustedRun_lm_mr)
    lockNames := lockNames.push (ns ++ `fixtureLock ++ `S1TrustedRun_mr_lm)
      |>.push (ns ++ `fixtureLock ++ `S1TrustedRun_lm_mr)

    -- UNIVERSAL locks of `s1TrustedStep` and `s1RunTrustedRaw` via `s1Runner_copy_lock`
    -- (all 11 copy hypotheses discharged by `Eq.refl`).
    let lmOutC (c : Name) : Expr := mkConst (lmNs ++ `S1TrustedOutcome ++ c)
    let lmRunC (c : Name) : Expr := mkConst (lmNs ++ `S1TrustedRun ++ c)
    let finishLm : Expr :=
      mkLambda `r .default lmRunTy <|
        mkAppN (mkConst (lmNs ++ `S1TrustedRun.rec) [1])
          #[mkLambda `x .default lmRunTy lmOutTy,
            mkLambda `s .default stTy (lmOutC `outOfFuel),
            mkLambda `o .default lmOutTy (.bvar 0), .bvar 0]
    let dischargeRefl (head : Expr) (n : Nat) : MetaM Expr := do
      let mut e := head
      for _ in List.range n do
        let ty ← whnf (← inferType e)
        let .forallE _ dom _ _ := ty
          | throwError "cross-root: expected a hypothesis binder in {ty}"
        let pf ← forallTelescope dom fun xs body => do
          let some (α, lhs, _) := body.eq?
            | throwError "cross-root: expected an equality hypothesis: {body}"
          mkLambdaFVars xs (mkRefl α lhs)
        e := mkApp e pf
      return e
    let runnerHead (ubC : Expr) : Expr :=
      mkAppN (mkConst (bNs ++ `s1Runner_copy_lock))
        #[lmRunTy, lmOutTy, lmRunC `running, lmRunC `done, lmOutC `ret, ubC,
          lmOutC `unsupported, lmOutC `outOfFuel, mrRunToLm, mrOutToLm,
          mkConst (lmNs ++ `s1TrustedStep), finishLm,
          mkConst (lmNs ++ `s1RunTrustedRaw)]
    let runnerPf ← MetaM.run' <| dischargeRefl (runnerHead (lmOutC `ub)) 11
    let runnerUnivName := ns ++ `fixtureLock ++ `runner_universal
    addThmInfer runnerUnivName runnerPf
    added := added.push runnerUnivName
    let capMirTy0 := mkConst `Trusted.Rustc.V2026_06_01.MirAst.CapturedMir
    let (stepLockTy, runLockTy) ← MetaM.run' do
      let stepTy ← withLocalDeclD `body capMirTy0 fun body =>
        withLocalDeclD `r mrRunTy fun r =>
          mkForallFVars #[body, r] <| mkEq lmRunTy
            (mkApp mrRunToLm (mkApp2 (mkConst (mrNs ++ `s1TrustedStep)) body r))
            (mkApp2 (mkConst (lmNs ++ `s1TrustedStep)) body (mkApp mrRunToLm r))
      let runTy ← withLocalDeclD `body capMirTy0 fun body =>
        withLocalDeclD `callees (mkApp (mkConst ``List [0]) capMirTy0) fun cs =>
          mkForallFVars #[body, cs] <| mkEq lmOutTy
            (mkApp mrOutToLm
              (mkApp2 (mkConst (mrNs ++ `s1RunTrustedRaw)) body cs))
            (mkApp2 (mkConst (lmNs ++ `s1RunTrustedRaw)) body cs)
      return (stepTy, runTy)
    let stepLockName := ns ++ `fixtureLock ++ `s1TrustedStep
    addThm stepLockName stepLockTy
      (← MetaM.run' <| mkAppM ``And.left #[mkConst runnerUnivName])
    added := added.push stepLockName
    lockNames := lockNames.push stepLockName
    let runLockName := ns ++ `fixtureLock ++ `s1RunTrustedRaw
    addThm runLockName runLockTy
      (← MetaM.run' <| mkAppM ``And.right #[mkConst runnerUnivName])
    added := added.push runLockName
    lockNames := lockNames.push runLockName
    let nilMir := mkApp (mkConst ``List.nil [0]) capMirTy0

    -- UNIVERSAL lock of `s1Combine` via `s1Combine_copy_lock`.
    let combineLockName := ns ++ `fixtureLock ++ `s1Combine
    addThmInfer combineLockName <|
      mkAppN (mkConst (bNs ++ `s1Combine_copy_lock))
        #[lmObsTy, mkConst (lmNs ++ `instDecidableEqLmS1Obs), lmToMr, mrToLm,
          mkConst (ns ++ `mrToLm_lmToMr), lmObsC `unsupported,
          mkRefl mrObsTy0 (mkApp lmToMr (lmObsC `unsupported)),
          mkConst (lmNs ++ `s1Combine),
          mkLambda `a .default lmObsTy <| mkLambda `b .default lmObsTy <|
            mkRefl lmObsTy
              (mkApp2 (mkConst (lmNs ++ `s1Combine)) (.bvar 1) (.bvar 0))]
    added := added.push combineLockName
    lockNames := lockNames.push combineLockName

    -- `S1RetKind` 3-constructor bijection + UNIVERSAL lock of `s1RetKindOf`
    -- (for EVERY `idx : Nat`!).
    let rkCtors : List Name := [`scalar, `pair, `slice]
    let mrRkToLmName := ns ++ `mrRetKindToLm
    let _ ← addDef mrRkToLmName
      (← MetaM.run' <|
        mkCtorMap (mrNs ++ `S1RetKind) (lmNs ++ `S1RetKind) rkCtors)
    let lmRkToMrName := ns ++ `lmRetKindToMr
    let _ ← addDef lmRkToMrName
      (← MetaM.run' <|
        mkCtorMap (lmNs ++ `S1RetKind) (mrNs ++ `S1RetKind) rkCtors)
    added := added.push mrRkToLmName |>.push lmRkToMrName
    let mrRkToLm := mkConst mrRkToLmName
    let lmRkToMr := mkConst lmRkToMrName
    let (rkRtTy1, rkRtPf1) ← MetaM.run' <|
      mkPointwise (mrNs ++ `S1RetKind) rkCtors
        (mkConst (mrNs ++ `S1RetKind))
        (fun k => mkApp lmRkToMr (mkApp mrRkToLm k)) (fun k => k)
    let (rkRtTy2, rkRtPf2) ← MetaM.run' <|
      mkPointwise (lmNs ++ `S1RetKind) rkCtors
        (mkConst (lmNs ++ `S1RetKind))
        (fun k => mkApp mrRkToLm (mkApp lmRkToMr k)) (fun k => k)
    addThm (ns ++ `fixtureLock ++ `S1RetKind_mr_lm) rkRtTy1 rkRtPf1
    addThm (ns ++ `fixtureLock ++ `S1RetKind_lm_mr) rkRtTy2 rkRtPf2
    added := added.push (ns ++ `fixtureLock ++ `S1RetKind_mr_lm)
      |>.push (ns ++ `fixtureLock ++ `S1RetKind_lm_mr)
    lockNames := lockNames.push (ns ++ `fixtureLock ++ `S1RetKind_mr_lm)
      |>.push (ns ++ `fixtureLock ++ `S1RetKind_lm_mr)
    -- Universal lock `∀ idx : Nat, mrRetKindToLm (MR.s1RetKindOf idx) = LM.s1RetKindOf idx`
    -- via pure constructive `Decidable.casesOn` + `Eq.rec` over all 26 `dite` arms
    -- of `s1RetKindOf.match_1` (zero `simp`, zero `Classical.choice`).
    let rkOfLockName := ns ++ `fixtureLock ++ `s1RetKindOf
    let mrRkTy := mkConst (mrNs ++ `S1RetKind)
    let lmRkTy := mkConst (lmNs ++ `S1RetKind)
    let (rkOfTy, rkOfPf) ← MetaM.run' do
      let splitCases : List (Nat × Name) :=
        [(0, `pair), (1, `pair), (2, `pair), (3, `pair), (6, `pair), (9, `pair),
         (12, `pair), (15, `pair), (18, `pair), (21, `pair), (24, `pair), (25, `pair),
         (26, `pair), (27, `pair), (28, `pair), (29, `pair), (37, `pair), (38, `pair),
         (39, `pair), (43, `pair), (44, `pair), (45, `pair), (49, `pair), (53, `slice),
         (54, `slice), (55, `slice)]
      withLocalDeclD `idx natTy fun idx => do
        let lhs := mkApp mrRkToLm (mkApp (mkConst (mrNs ++ `s1RetKindOf)) idx)
        let rhs := mkApp (mkConst (lmNs ++ `s1RetKindOf)) idx
        let target := mkEq lmRkTy lhs rhs
        let rec buildTree (ks : List (Nat × Name)) :
            MetaM (Expr × Expr × Expr) := do
          match ks with
          | [] =>
            let mrE := mkConst (mrNs ++ `S1RetKind.scalar)
            let lmE := mkConst (lmNs ++ `S1RetKind.scalar)
            return (mrE, lmE, mkRefl lmRkTy lmE)
          | (k, ctor) :: rest =>
            let (mrRest, lmRest, pfRest) ← buildTree rest
            let kLit := mkNatLit k
            let cProp := mkEq natTy idx kLit
            let decInst := mkApp2 (mkConst ``instDecidableEqNat) idx kLit
            let mrCtor := mkConst (mrNs ++ `S1RetKind ++ ctor)
            let lmCtor := mkConst (lmNs ++ `S1RetKind ++ ctor)
            let mrMotive := mkLambda `_ .default natTy mrRkTy
            let lmMotive := mkLambda `_ .default natTy lmRkTy
            let mrThen := mkLambda `h .default cProp
              (mkAppN (mkConst ``Eq.ndrec_symm [1, 1])
                #[natTy, kLit, mrMotive, mrCtor, idx, .bvar 0])
            let lmThen := mkLambda `h .default cProp
              (mkAppN (mkConst ``Eq.ndrec_symm [1, 1])
                #[natTy, kLit, lmMotive, lmCtor, idx, .bvar 0])
            let mrElse := mkLambda `h .default (mkApp (mkConst ``Not) cProp) mrRest
            let lmElse := mkLambda `h .default (mkApp (mkConst ``Not) cProp) lmRest
            let mrDite := mkApp5 (mkConst ``dite [1]) mrRkTy cProp decInst mrThen mrElse
            let lmDite := mkApp5 (mkConst ``dite [1]) lmRkTy cProp decInst lmThen lmElse
            -- Proof for `isTrue h`: `Eq.rec` generalizing `y` in `idx = y`.
            let pfThen ← withLocalDeclD `h cProp fun h => do
              let eqMot ← withLocalDeclD `y natTy fun y =>
                withLocalDeclD `he (mkEq natTy idx y) fun he =>
                  mkLambdaFVars #[y, he] <|
                    mkEq lmRkTy
                      (mkApp mrRkToLm
                        (mkAppN (mkConst ``Eq.ndrec_symm [1, 1])
                          #[natTy, y, mrMotive, mrCtor, idx, he]))
                      (mkAppN (mkConst ``Eq.ndrec_symm [1, 1])
                        #[natTy, y, lmMotive, lmCtor, idx, he])
              let pfH := mkAppN (mkConst ``Eq.rec [0, 1])
                #[natTy, idx, eqMot, mkRefl lmRkTy lmCtor, kLit, h]
              mkLambdaFVars #[h] pfH
            let pfElse := mkLambda `h .default (mkApp (mkConst ``Not) cProp) pfRest
            let decMot := mkLambda `d .default (mkApp (mkConst ``Decidable) cProp) <|
              mkEq lmRkTy
                (mkApp mrRkToLm (mkApp5 (mkConst ``dite [1]) mrRkTy cProp (.bvar 0) mrThen mrElse))
                (mkApp5 (mkConst ``dite [1]) lmRkTy cProp (.bvar 0) lmThen lmElse)
            let pf := mkAppN (mkConst ``Decidable.casesOn [0])
              #[cProp, decMot, decInst, pfElse, pfThen]
            return (mrDite, lmDite, pf)
        let (_, _, pf) ← buildTree splitCases
        return (← mkForallFVars #[idx] target, ← mkLambdaFVars #[idx] pf)
    addThm rkOfLockName rkOfTy rkOfPf
    added := added.push rkOfLockName
    lockNames := lockNames.push rkOfLockName

    -- UNIVERSAL lock of `lmS1TrustedObsOf` vs `mrS1TrustedObsOf` for EVERY
    -- `(k : MR.S1RetKind)` and EVERY `(o : MR.S1TrustedOutcome)` (0 axioms,
    -- pure constructive `casesOn` splitting).
    let obsOfLockName := ns ++ `fixtureLock ++ `trustedObsOf
    let (obsOfTy, obsOfPf) ← MetaM.run' do
      let target ←
        withLocalDeclD `k mrRkTy fun k =>
          withLocalDeclD `o (mkConst (mrNs ++ `S1TrustedOutcome)) fun o =>
            mkForallFVars #[k, o] <| mkEq mrObsTy0
              (mkApp lmToMr
                (mkApp2 (mkConst (lmNs ++ `lmS1TrustedObsOf))
                  (mkApp mrRkToLm k) (mkApp mrOutToLm o)))
              (mkApp2 (mkConst (mrNs ++ `mrS1TrustedObsOf)) k o)
      let mvar ← mkFreshExprMVar (some target)
      let (fvs, g0) ← mvar.mvarId!.introN 2
      let kFv := fvs[0]!
      let oFv := fvs[1]!
      let solveScalar (g : MVarId) (fv : FVarId) (tl? : Option FVarId)
          (cont : MVarId → Option FVarId → MetaM Unit) : MetaM Unit := do
        for sg in ← g.cases fv do
          let tl1 := tl?.map fun t => (sg.subst.apply (.fvar t)).fvarId!
          if sg.ctorName == `Trusted.Rustc.V2026_06_01.MirSemantics.Value.scalar then
            for ssg in ← sg.mvarId.cases sg.fields[0]!.fvarId! do
              let tl2 := tl1.map fun t => (ssg.subst.apply (.fvar t)).fvarId!
              cont ssg.mvarId tl2
          else
            sg.mvarId.refl
      let rec solveScalarList (n : Nat) (g : MVarId) (listFv : FVarId) :
          MetaM Unit := do
        match n with
        | 0 =>
          for sg in ← g.cases listFv do sg.mvarId.refl
        | n' + 1 =>
          for sg in ← g.cases listFv do
            if sg.ctorName == ``List.cons then
              let hd := sg.fields[0]!.fvarId!
              let tl := sg.fields[1]!.fvarId!
              solveScalar sg.mvarId hd (some tl) fun g' tl'? => do
                solveScalarList n' g' tl'?.get!
            else
              sg.mvarId.refl
      for kg in ← g0.cases kFv do
        let oFv' := (kg.subst.apply (.fvar oFv)).fvarId!
        for og in ← kg.mvarId.cases oFv' do
          if og.ctorName == mrNs ++ `S1TrustedOutcome.ret then
            let vFv := og.fields[0]!.fvarId!
            if kg.ctorName == mrNs ++ `S1RetKind.scalar then
              solveScalar og.mvarId vFv none fun g' _ => g'.refl
            else
              let expectedLen :=
                if kg.ctorName == mrNs ++ `S1RetKind.pair then 2 else 4
              for vg in ← og.mvarId.cases vFv do
                if vg.ctorName == `Trusted.Rustc.V2026_06_01.MirSemantics.Value.aggregate then
                  let viFv := vg.fields[0]!.fvarId!
                  let fsFv := vg.fields[1]!.fvarId!
                  let gUnf ← vg.mvarId.withContext do
                    let some (α, l, r) := (← vg.mvarId.getType).eq?
                      | throwError "cross-root: expected Eq in trustedObsOf"
                    vg.mvarId.change (mkEq α (mkApp l.appFn! (← whnf l.appArg!)) (← whnf r))
                  let decExpr := mkApp2 (mkConst ``instDecidableEqNat) (.fvar viFv) (mkNatLit 0)
                  let (dFvs, gGen) ← gUnf.generalize #[{ expr := decExpr }]
                  for dg in ← gGen.cases dFvs[0]! do
                    if dg.ctorName == ``Decidable.isTrue then
                      let hEq := dg.fields[0]!.fvarId!
                      let (subst, gSub) ← substCore dg.mvarId hEq
                      let fsFv' := (subst.apply (dg.subst.apply (.fvar fsFv))).fvarId!
                      solveScalarList expectedLen gSub fsFv'
                    else
                      dg.mvarId.refl
                else
                  vg.mvarId.refl
          else
            og.mvarId.refl
      let pf ← instantiateMVars mvar
      return (target, pf)
    addThm obsOfLockName obsOfTy obsOfPf
    added := added.push obsOfLockName
    lockNames := lockNames.push obsOfLockName

    -- UNIVERSAL lock of `lmS1TrustedObserve` vs `mrS1TrustedObserve` for EVERY
    -- `(tb : Bool)` and EVERY `(idx : Nat)` (0 axioms, combining `s1CaseFixture?`,
    -- `s1EraseRetags`, `s1RetKindOf`, `s1RunTrustedRaw`, and `trustedObsOf`).
    let trObsLockName := ns ++ `fixtureLock ++ `trustedObserve
    let (trObsTy, trObsPf) ← MetaM.run' do
      let listMirTy := mkApp (mkConst ``List [0]) capMirTy0
      let pairMirTy := mkApp2 (mkConst ``Prod [0, 0]) capMirTy0 listMirTy
      let optPairTy := mkApp (mkConst ``Option [0]) pairMirTy
      withLocalDeclD `tb boolTy fun tb =>
        withLocalDeclD `idx natTy fun idx => do
          let mkForTb (tbVal : Bool) : MetaM Expr := do
            let mkCs (callees : Expr) (isLm : Bool) : Expr :=
              if tbVal then callees
              else mkApp4 (mkConst ``List.map [0, 0]) capMirTy0 capMirTy0
                (mkConst ((if isLm then lmNs else mrNs) ++ `s1EraseRetags)) callees
            let mkBranch (opt : Expr) (isLm : Bool) : Expr :=
              let resTy := if isLm then lmObsTy else mrObsTy0
              let noneRes :=
                if isLm then lmObsC `unsupported
                else mkConst (mrNs ++ `MrS1Obs.unsupported)
              let someBody :=
                mkLambda `p .default pairMirTy <|
                  let body := mkApp3 (mkConst ``Prod.fst [0, 0]) capMirTy0 listMirTy (.bvar 0)
                  let callees := mkApp3 (mkConst ``Prod.snd [0, 0]) capMirTy0 listMirTy (.bvar 0)
                  let cs := mkCs callees isLm
                  if isLm then
                    mkApp2 (mkConst (lmNs ++ `lmS1TrustedObsOf))
                      (mkApp (mkConst (lmNs ++ `s1RetKindOf)) idx)
                      (mkApp2 (mkConst (lmNs ++ `s1RunTrustedRaw)) body cs)
                  else
                    mkApp2 (mkConst (mrNs ++ `mrS1TrustedObsOf))
                      (mkApp (mkConst (mrNs ++ `s1RetKindOf)) idx)
                      (mkApp2 (mkConst (mrNs ++ `s1RunTrustedRaw)) body cs)
              let optRes := mkApp5 (mkConst ``Option.casesOn [1, 0]) pairMirTy
                (mkLambda `_ .default optPairTy resTy) opt noneRes someBody
              if isLm then mkApp lmToMr optRes else optRes
            let optMot ← withLocalDeclD `opt optPairTy fun opt =>
              mkLambdaFVars #[opt] (mkEq mrObsTy0 (mkBranch opt true) (mkBranch opt false))
            let pfNone := mkRefl mrObsTy0 (mkConst (mrNs ++ `MrS1Obs.unsupported))
            let pfSome ← withLocalDeclD `p pairMirTy fun p => do
              let body := mkApp3 (mkConst ``Prod.fst [0, 0]) capMirTy0 listMirTy p
              let callees := mkApp3 (mkConst ``Prod.snd [0, 0]) capMirTy0 listMirTy p
              let cs := mkCs callees false
              let hRk ← mkEqSymm (mkApp (mkConst rkOfLockName) idx)
              let hRun ← mkEqSymm (mkApp2 (mkConst runLockName) body cs)
              let fObs ← withLocalDeclD `k lmRkTy fun k =>
                withLocalDeclD `o lmOutTy fun o =>
                  mkLambdaFVars #[k, o]
                    (mkApp lmToMr (mkApp2 (mkConst (lmNs ++ `lmS1TrustedObsOf)) k o))
              let hArg1 ← mkCongrArg fObs hRk
              let hCong ← mkCongr hArg1 hRun
              let hObsOf := mkApp2 (mkConst obsOfLockName)
                (mkApp (mkConst (mrNs ++ `s1RetKindOf)) idx)
                (mkApp2 (mkConst (mrNs ++ `s1RunTrustedRaw)) body cs)
              mkLambdaFVars #[p] (← mkEqTrans hCong hObsOf)
            return mkApp5 (mkConst ``Option.casesOn [0, 0]) pairMirTy optMot
              (mkApp (mkConst (mrNs ++ `s1CaseFixture?)) idx) pfNone pfSome
          let tbMot ← withLocalDeclD `b boolTy fun b =>
            mkLambdaFVars #[b] <| mkEq mrObsTy0
              (mkApp lmToMr (mkApp2 (mkConst (lmNs ++ `lmS1TrustedObserve)) b idx))
              (mkApp2 (mkConst (mrNs ++ `mrS1TrustedObserve)) b idx)
          let pf := mkApp4 (mkConst ``Bool.casesOn [0]) tbMot tb
            (← mkForTb false) (← mkForTb true)
          let ty ← mkForallFVars #[tb, idx] <| mkEq mrObsTy0
            (mkApp lmToMr (mkApp2 (mkConst (lmNs ++ `lmS1TrustedObserve)) tb idx))
            (mkApp2 (mkConst (mrNs ++ `mrS1TrustedObserve)) tb idx)
          return (ty, ← mkLambdaFVars #[tb, idx] pf)
    addThm trObsLockName trObsTy trObsPf
    added := added.push trObsLockName
    lockNames := lockNames.push trObsLockName

    -- EXHAUSTIVE symmetric shared-name audit (`MR → LM` AND `LM → MR`): EVERY
    -- top-level declaration name (and every multi-part/private auxiliary) that
    -- BOTH `MiniRustSpec.Stage1ExtraIntrinsicsMR` and
    -- `LeanMiriSpec.Stage1ExtraIntrinsicsLM` declare MUST be covered above!
    let lockedShared : NameSet :=
      (fixtureNames ++ [`S1TrustedOutcome, `S1TrustedRun, `s1TrustedStep,
        `s1RunTrustedRaw, `s1Combine, `S1RetKind, `s1RetKindOf]).foldl
        (fun s n => s.insert n) {}
    let envNow ← getEnv
    let some mrModIdx := envNow.getModuleIdx? mrNs
      | throwError "cross-root: module {mrNs} not loaded"
    let some lmModIdx := envNow.getModuleIdx? lmNs
      | throwError "cross-root: module {lmNs} not loaded"
    let auditSharedDir (srcNs dstNs : Name) (srcModIdx : ModuleIdx) (dirTag : String) :
        CoreM (Nat × Nat × Nat) := do
      let mut topLevel : Nat := 0
      let mut aux : Nat := 0
      let mut syntaxOnly : Nat := 0
      let dstPrivPrefix : Name := .num (`_private ++ dstNs) 0
      for c in envNow.header.moduleData[srcModIdx.toNat]!.constNames do
        let user := (privateToUserName? c).getD c
        if srcNs.isPrefixOf user then
          let suffix := user.replacePrefix srcNs .anonymous
          let dstHas := envNow.contains (dstNs ++ suffix) ||
            envNow.contains (dstPrivPrefix ++ dstNs ++ suffix)
          let isSyntaxOnly := match envNow.find? c with
            | some ci => ci.type.isConstOf ``Lean.ParserDescr ||
                ci.type.isConstOf ``Lean.TrailingParserDescr
            | none => false
          if dstHas && isSyntaxOnly then
            unless suffix == `tacticKernel_rfl do
              throwError "cross-root ({dirTag}): unexpected syntax-only shared decl {suffix}"
            syntaxOnly := syntaxOnly + 1
          else if suffix.getNumParts == 1 && dstHas then
            unless lockedShared.contains suffix do
              throwError "cross-root ({dirTag}): shared MR/LM declaration {suffix} has no lock"
            if c == user then topLevel := topLevel + 1
            else aux := aux + 1
          else if dstHas then
            unless lockedShared.contains suffix.getRoot do
              throwError "cross-root ({dirTag}): shared MR/LM auxiliary {suffix} is not rooted in a locked declaration"
            aux := aux + 1
      return (topLevel, aux, syntaxOnly)
    let (sharedTopLevel, sharedAux, sharedSyntax) ←
      auditSharedDir mrNs lmNs mrModIdx "MR→LM"
    let (sharedTopLevelLm, sharedAuxLm, sharedSyntaxLm) ←
      auditSharedDir lmNs mrNs lmModIdx "LM→MR"
    unless sharedTopLevel = 157 && sharedTopLevelLm = 157 && lockedShared.size = 157 do
      throwError "cross-root: expected 157 shared top-level MR↔LM names, got MR→LM={sharedTopLevel}, LM→MR={sharedTopLevelLm} (locked {lockedShared.size})"
    unless sharedAux ≥ 139 && sharedAuxLm = sharedAux &&
        sharedSyntax = 1 && sharedSyntaxLm = 1 do
      throwError "cross-root: shared auxiliary/syntax audit mismatch (MR→LM aux={sharedAux}/syn={sharedSyntax}, LM→MR aux={sharedAuxLm}/syn={sharedSyntaxLm})"

    -- 4b. Unified cross-root 3-engine capstone.
    let crossName := ns ++ `ep2_cross_root_three_engine_capstone
    let crossPf ← MetaM.run' do
      let parts : List Expr :=
        [ mkConst capName,
          mkConst (ns ++ `translation_fidelity),
          mkConst olAllName,
          mkConst (ns ++ `lmToMr_mrToLm),
          mkConst (ns ++ `mrToLm_lmToMr),
          mkConst (ns ++ `frozenTableLock ++ `s1LmExpectedBasic),
          mkConst (ns ++ `frozenTableLock ++ `s1LmExpectedTb),
          mkConst (ns ++ `trustedTableLock ++ `mrS1TrustedExpectedBasic),
          mkConst (ns ++ `trustedTableLock ++ `mrS1TrustedExpectedTb),
          mkConst (ns ++ `expectedTableLock ++ `mrS1ExpectedBasic),
          mkConst (ns ++ `expectedTableLock ++ `mrS1ExpectedTb),
          mkConst (mrNs ++ `mrS1Observe_table),
          mkConst (ns ++ `directBundle_eq ++ `unified),
          mkConst (ns ++ `directBundle_eq ++ `d1),
          mkConst (ns ++ `directBundle_eq ++ `d2),
          mkConst (ns ++ `directBundle_eq ++ `d3),
          mkConst (ns ++ `directBundle_eq ++ `d4),
          mkConst (ns ++ `mrIntr_lmIntr_rt),
          mkConst (ns ++ `lmIntr_mrIntr_rt),
          mkConst (ns ++ `intrinsic_defPath_lock),
          mkConst (ns ++ `intrinsic_rustKind_lock),
          mkConst (ns ++ `intrinsic_matrixCases_lock),
          mkConst rcName,
          mkConst bmDriverName,
          mkConst (bNs ++ `stepsTB_eq_runToStopM),
          mkConst (bNs ++ `stepsM_eq_runToStopM),
          mkConst (lmNs ++ `lmS1Observe_table),
          mkConst (lmNs ++ `lmS1Observe_out_of_range),
          mkConst (lmNs ++ `lmS1Observe_mode_sensitivity),
          mkConst (lmNs ++ `lmS1_trusted_agreement),
          mkConst runnerUnivName ] ++
        (d4DirectCellNames.toList.map mkConst) ++
        (charSweepNames.toList.map mkConst) ++
        (lockNames.toList.map mkConst)
      let rec conj : List Expr → MetaM Expr
        | [] => return mkConst ``True.intro
        | [p] => return p
        | p :: ps => do mkAppM ``And.intro #[p, ← conj ps]
      conj parts
    addThmInfer crossName crossPf
    added := added.push crossName

    -- 5. Negative forgery controls on scratch environment copies: EVERY forged
    -- declaration MUST be rejected BY THE KERNEL (`(kernel)` + `type mismatch`)
    -- AND paired 1-for-1 with an accepted honest twin (`twins = rejected`).
    let invObserve ← MetaM.run' <|
      withLocalDeclD `tb boolTy fun tb => withLocalDeclD `idx natTy fun idx =>
        mkLambdaFVars #[tb, idx]
          (mkApp2 lmObserveU (mkApp (mkConst ``Bool.not) tb) idx)
    let invAuth := mkAuth invObserve toV
    let mkMutatedAuth (badIdx : Nat) : MetaM Expr :=
      withLocalDeclD `tb boolTy fun tb => withLocalDeclD `idx natTy fun idx => do
        let cond := mkApp2 (mkConst ``Nat.beq) idx (mkNatLit badIdx)
        let body := mkApp4 (mkConst ``cond [1]) lmObsTy cond
          (lmObsC `ub) (mkApp2 lmObserveU tb idx)
        let obs ← mkLambdaFVars #[tb, idx] body
        return mkAuth obs toV
    let mutatedAuthD1 ← MetaM.run' <| mkMutatedAuth 0
    let mutatedAuthD2 ← MetaM.run' <| mkMutatedAuth 25
    let mutatedAuthD3 ← MetaM.run' <| mkMutatedAuth 33
    let mutatedAuthD4 ← MetaM.run' <| mkMutatedAuth 53
    let swapUbAuth := mkAuth lmObserveU (← MetaM.run' <| mkToVerdict true false)
    let swapPanicAuth := mkAuth lmObserveU (← MetaM.run' <| mkToVerdict false true)
    let runnerTy ← MetaM.run' <| inferType runnerPf
    let forgedRunnerPf ← MetaM.run' <|
      dischargeRefl (runnerHead (lmOutC `unsupported)) 11
    let forgedRunnerTy ← MetaM.run' <| inferType forgedRunnerPf
    let (rejected, twins) ← runCrossRootForgedControls
      { authC, authUC, invAuth, swapUbAuth, swapPanicAuth,
        mutatedAuthD1, mutatedAuthD2, mutatedAuthD3, mutatedAuthD4,
        lmToMr, mrOutToLm, mrRetKindToLm := mrRkToLm,
        runnerTy, runnerPf, forgedRunnerTy, forgedRunnerPf,
        nilMir, unsV, noneV }

    -- 6. Axiom, zero-`_unsafe_rec`, & non-triviality audit of EVERY added
    -- cross-root declaration AND EVERY public theorem in `MR` and `LM`.
    let env ← getEnv
    let isStdAx (a : Name) : Bool :=
      a == ``propext || a == ``Classical.choice || a == ``Quot.sound
    let isUnsafeRecName (n : Name) : Bool :=
      match n with | .str _ "_unsafe_rec" => true | _ => false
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
    let mut crAxioms : NameSet := {}
    for n in added do
      if isUnsafeRecName n then
        throwError "cross-root: {n} is an _unsafe_rec declaration"
      let some ci := env.find? n | throwError "cross-root: {n} missing"
      match ci with
      | .defnInfo v =>
        if v.safety != .safe then throwError "cross-root: {n} is not safe"
      | .thmInfo v =>
        if isTrivialProp v.type then throwError "cross-root: {n} is a trivial theorem"
      | _ => throwError "cross-root: {n} is not a defn or thm"
      for a in ← collectAxioms n do
        unless isStdAx a do
          throwError "cross-root: {n} depends on non-standard axiom {a}"
        crAxioms := crAxioms.insert a
    let lmDeepThms : List Name :=
      [ `lmS1Observe_table, `lmS1Observe_out_of_range,
        `lmS1Observe_mode_sensitivity, `lmS1TrustedObserve_table,
        `lmS1TrustedObserve_out_of_range, `lmS1TrustedObserve_mode_sensitivity,
        `lmS1_trusted_agreement, `lmS1Trusted_companions, `lmS1_companions,
        `lm_honest_unsupported_boundary_reasons, `lm_ub_failure_reason_locks,
        `lm_slice_ub_reason_mode_invariance,
        `lm_d1_all_10_ops_universal_correspondence,
        `lm_threeWayCompare_int_correspondence,
        `lm_threeWayCompare_char_correspondence, `lm_scalar_toChar_iff,
        `lm_threeWayCompare_total_order_and_repeatability,
        `lm_threeWayCompare_int_total_order_laws,
        `lm_threeWayCompare_char_total_order_laws,
        `lm_dynamicLayout_slice_and_foreign_correspondence,
        `lm_dynamicLayout_str_and_dyn_correspondence,
        `lm_d4_rawPtr_and_slice_universal,
        `lm_d4_null_slice_ptr_and_runtime_checks,
        `lm_all_15_stage1_extra_intrinsics_covered,
        `lm_stage1_extra_intrinsic_unlowered_step_fails_closed,
        `ep1_lean_miri_stage1_extra_intrinsics_capstone ]
    for t in lmDeepThms do
      let n := lmNs ++ t
      let some (.thmInfo _) := env.find? n
        | throwError "cross-root: required LM theorem {n} missing"
    -- Exhaustive module-wide audit of EVERY public theorem in BOTH
    -- `MiniRustSpec.Stage1ExtraIntrinsicsMR` and `LeanMiriSpec.Stage1ExtraIntrinsicsLM`.
    let mut mrPublicThms : Array Name := #[]
    let mut lmPublicThms : Array Name := #[]
    for (modNs, modIdx, isMr) in [(mrNs, mrModIdx, true), (lmNs, lmModIdx, false)] do
      for c in env.header.moduleData[modIdx.toNat]!.constNames do
        if let some (.thmInfo v) := env.find? c then
          if modNs.isPrefixOf c && !c.isInternal then
            if isTrivialProp v.type then
              throwError "cross-root: module theorem {c} is trivial"
            for a in ← collectAxioms c do
              unless isStdAx a do
                throwError "cross-root: module theorem {c} depends on non-standard axiom {a}"
              crAxioms := crAxioms.insert a
            if isMr then mrPublicThms := mrPublicThms.push c
            else lmPublicThms := lmPublicThms.push c
    unless mrPublicThms.size ≥ 105 && lmPublicThms.size ≥ 115 do
      throwError "cross-root: module-wide theorem audit vacuous (MR={mrPublicThms.size}, LM={lmPublicThms.size})"
    unless !(← collectAxioms ``sorryAx).all isStdAx do
      throwError "cross-root self-test: sorryAx was not detected"
    unless !(← collectAxioms ``Lean.ofReduceBool).all isStdAx do
      throwError "cross-root self-test: Lean.ofReduceBool was not detected"
    unless isUnsafeRecName (`Foo._unsafe_rec) && !isUnsafeRecName (`Foo.rec) do
      throwError "cross-root self-test: _unsafe_rec detector failed"
    let trivEq := mkEq natTy (mkNatLit 1) (mkNatLit 1)
    let forallEq := Expr.forallE `x natTy (mkEq natTy (.bvar 0) (.bvar 0)) .default
    let eq12 := mkEq natTy (mkNatLit 1) (mkNatLit 2)
    let andTriv := mkApp2 (mkConst ``And) (mkConst ``True) trivEq
    let andMixed := mkApp2 (mkConst ``And) (mkConst ``True) eq12
    let orTrivL := mkApp2 (mkConst ``Or) (mkConst ``True) eq12
    let orTrivR := mkApp2 (mkConst ``Or) eq12 trivEq
    let orNonTriv := mkApp2 (mkConst ``Or) eq12 eq12
    let implSelf := Expr.forallE `h eq12 eq12 .default
    let falseImpl := Expr.forallE `h (mkConst ``False) eq12 .default
    let quantSelf := Expr.forallE `x natTy
      (Expr.forallE `h (mkEq natTy (.bvar 0) (mkNatLit 0))
        (mkEq natTy (.bvar 1) (mkNatLit 0)) .default) .default
    let quantNonTriv := Expr.forallE `x natTy
      (Expr.forallE `h (mkEq natTy (.bvar 0) (mkNatLit 0))
        (mkEq natTy (.bvar 1) (mkNatLit 1)) .default) .default
    let polySelf := Expr.forallE `P (mkSort 0)
      (Expr.forallE `h (.bvar 0) (.bvar 1) .default) .default
    let heqSelf := mkApp4 (mkConst ``HEq [1]) natTy (mkNatLit 1) natTy (mkNatLit 1)
    let heq12 := mkApp4 (mkConst ``HEq [1]) natTy (mkNatLit 1) natTy (mkNatLit 2)
    unless isTrivialProp (mkConst ``True) && isTrivialProp trivEq &&
        isTrivialProp forallEq && !isTrivialProp eq12 &&
        isTrivialProp andTriv && !isTrivialProp andMixed &&
        isTrivialProp orTrivL && isTrivialProp orTrivR && !isTrivialProp orNonTriv &&
        isTrivialProp implSelf && isTrivialProp falseImpl &&
        isTrivialProp quantSelf && !isTrivialProp quantNonTriv &&
        isTrivialProp polySelf &&
        isTrivialProp heqSelf && !isTrivialProp heq12 do
      throwError "cross-root self-test: trivial theorem detector failed"

    -- 7. Transitive & per-cell 3-engine reachability + anti-contamination audit
    -- across Trusted + MiniRust + Vendored Miri.
    let reachFrom (root : Name) : NameSet := Id.run do
      let mut seen : NameSet := {}
      let mut todo : Array Name := #[root]
      while !todo.isEmpty do
        let n := todo.back!
        todo := todo.pop
        if seen.contains n then continue
        seen := seen.insert n
        if let some ci := env.find? n then
          for d in ci.getUsedConstantsAsSet do
            if !seen.contains d then todo := todo.push d
      return seen
    let reachFromExpr (e : Expr) : NameSet := Id.run do
      let mut seen : NameSet := {}
      let mut todo : Array Name := e.getUsedConstants
      while !todo.isEmpty do
        let n := todo.back!
        todo := todo.pop
        if seen.contains n then continue
        seen := seen.insert n
        if let some ci := env.find? n then
          for d in ci.getUsedConstantsAsSet do
            if !seen.contains d then todo := todo.push d
      return seen
    let stepMirFnName := `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn
    let mrStepMName := `MiniRustSpec.Interp.stepM
    let trustedCore : List Name :=
      [ stepMirFnName,
        `Trusted.Rustc.V2026_06_01.MirSemantics.classifyRustIntrinsic?,
        `Trusted.Rustc.V2026_06_01.MirSemantics.evalNonSelectIntrinsicCall,
        `Trusted.Rustc.V2026_06_01.MirSemantics.evalDirectRustIntrinsic?,
        `Trusted.Rustc.V2026_06_01.MirSemantics.evalThreeWayCompare,
        `Trusted.Rustc.V2026_06_01.MirSemantics.evalSliceSizeOfVal ]
    let miriCore : List Name :=
      [ `Miri.Interpreter.Intrinsics.arithmetic,
        `Miri.Interpreter.Intrinsics.eval,
        `Miri.Interpreter.IntegerOps.binary,
        `Miri.Interpreter.IntegerOps.binaryChar,
        `Miri.Interpreter.DynamicLayout.sizeAndAlignFromMeta,
        `Miri.Interpreter.Step.step,
        `Miri.Interpreter.ControlFlow.evalTerminator,
        `Miri.Memory.Validity.checkScalar,
        `Miri.Interpreter.ValidityMachine.checkPointerAccess,
        `Miri.Interpreter.ValidityMachine.checkPointerAlign,
        `Miri.TreeBorrows.RetagPipeline.retagPointerValue,
        `Miri.TreeBorrows.MachineMemoryHooks.beforeMemoryWrite,
        `Miri.Memory.Allocation.writeScalar,
        `Miri.Memory.Allocation.readScalar,
        `Miri.Interpreter.ScalarOps.binary,
        `Miri.Interpreter.evalOperand,
        `Miri.Interpreter.Call.initStackFrame,
        `Miri.Interpreter.OpTy.len,
        `Miri.Interpreter.projectIndex,
        `Miri.Memory.Allocation.writeUninit,
        `Miri.TreeBorrows.GlobalState.endCall,
        `LeanMiriSpec.Stage1ExtraIntrinsicsLM.lmS1Observe ]
    let mrCore : List Name :=
      [ `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1TrustedObserve,
        `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1Observe,
        mrStepMName,
        `MiniRustSpec.Interp.evalUnOpM,
        `MiniRustSpec.Interp.checkPtrM ]
    let bundleCore : List Name := trustedCore ++ mrCore ++ miriCore
    let runnerReach : List Name :=
      [ stepMirFnName,
        `MiniRustSpec.Stage1ExtraIntrinsicsMR.s1TrustedStep,
        `MiniRustSpec.Stage1ExtraIntrinsicsMR.s1RunTrustedRaw,
        `LeanMiriSpec.Stage1ExtraIntrinsicsLM.s1TrustedStep,
        `LeanMiriSpec.Stage1ExtraIntrinsicsLM.s1RunTrustedRaw ]
    let crossReach : List Name := bundleCore ++
      [ `MiniRustSpec.Interp.steps,
        `MiniRustSpec.Interp.stepsTB,
        `MiniRustSpec.Interp.evalIntBinOp,
        `MiniRustSpec.Interp.evalIntBinOpWithOverflow,
        `MiniRustSpec.Interp.evalRelOp,
        `MiniRustSpec.Interp.LayoutStrategy.compute_size_and_align,
        `MiniRustSpec.Interp.Type.layout,
        `MiniRustSpec.Interp.Type.decodeM,
        `MiniRustSpec.Interp.TreeBorrowsMemory.retag_ptr,
        `MiniRustSpec.Correspondence.stepM_bm_eq,
        `Miri.Memory.Scalar.toChar,
        `LeanMiriSpec.Correspondence.Stage1ExtraIntrinsic.classify_eq,
        `LeanMiriSpec.Correspondence.step_call_nonAnnealIntrinsic_miri_unsupported,
        `LeanMiriSpec.Stage1ExtraIntrinsicsLM.ep1_lean_miri_stage1_extra_intrinsics_capstone ]
    let twinU : List Name :=
      [ `LeanMiriSpec.Stage1ExtraIntrinsicsLM.lmS1ObserveU ]
    let reqs : List (Name × List Name) :=
      [ (unifiedName, bundleCore ++ twinU),
        (directBundle, bundleCore ++ twinU),
        (ns ++ `domainBundle ++ `d1, bundleCore),
        (ns ++ `domainBundle ++ `d2, bundleCore),
        (ns ++ `domainBundle ++ `d3, bundleCore),
        (ns ++ `domainBundle ++ `d4, bundleCore),
        (bmDriverName,
          [ `MiniRustSpec.Interp.steps,
            mrStepMName,
            `MiniRustSpec.Correspondence.stepM_bm_eq ]),
        (ns ++ `dual_fuel_and_unsupported_audit,
          [ stepMirFnName,
            `MiniRustSpec.Stage1ExtraIntrinsicsMR.s1RunTrustedRaw,
            `MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM ]),
        (runnerUnivName, runnerReach),
        (crossName, crossReach) ]
    let mut reachChecked : Nat := 0
    for (root, rs) in reqs do
      let seen := reachFrom root
      for r in rs do
        unless env.contains r do
          throwError "cross-root reachability: {r} is not a constant"
        unless seen.contains r do
          throwError "cross-root reachability failure: {root} does not reach {r}"
        reachChecked := reachChecked + 1

    -- Zero transitive `._unsafe_rec` reachability across ALL added cross-root
    -- declarations PLUS ALL public theorems in `MR` and `LM` (fast single-BFS
    -- check over the combined roots, with per-root blame on failure).
    let reachFromMany (roots : Array Name) : NameSet := Id.run do
      let mut seen : NameSet := {}
      let mut todo : Array Name := roots
      while !todo.isEmpty do
        let n := todo.back!
        todo := todo.pop
        if seen.contains n then continue
        seen := seen.insert n
        if let some ci := env.find? n then
          for d in ci.getUsedConstantsAsSet do
            if !seen.contains d then todo := todo.push d
      return seen
    let allAuditRoots := added ++ mrPublicThms ++ lmPublicThms
    for dep in (reachFromMany allAuditRoots).toList do
      if isUnsafeRecName dep then
        for n in allAuditRoots do
          if (reachFrom n).contains dep then
            throwError "cross-root: {n} transitively reaches _unsafe_rec constant {dep}"
        throwError "cross-root: transitively reaches _unsafe_rec constant {dep}"

    -- Per-runner LM execution-path reachability + anti-contamination: EVERY
    -- distinct LM runner function across all 4 domains MUST have a unique head
    -- constant (no padded duplicate-head entries!), MUST execute its specific
    -- vendored Miri entry point(s), AND MUST NOT reach Trusted `trustedCore`
    -- or `MiniRustSpec.Interp.*`.
    let locLayTy := mkConst `Miri.Interpreter.LocalLayout
    let u32Arr2 := mkApp2 (mkConst ``Array.mk [0]) locLayTy <|
      mkApp3 (mkConst ``List.cons [0]) locLayTy (mkConst (lmNs ++ `s1LmLayU32)) <|
        mkApp3 (mkConst ``List.cons [0]) locLayTy (mkConst (lmNs ++ `s1LmLayU32)) <|
          mkApp (mkConst ``List.nil [0]) locLayTy
    let perCellReqs : List (Name × Expr × List Name) :=
      [ (`d1_arith,
          mkApp2 (mkConst (lmNs ++ `s1RunFixArith))
            (mkConst (lmNs ++ `s1Case0Mir)) (mkNatLit 0),
          [ `Miri.Interpreter.Intrinsics.arithmetic,
            `Miri.Interpreter.ScalarOps.binary,
            `Miri.Interpreter.IntegerOps.binary ]),
        (`d2_char_cmp,
          mkAppN (mkConst (lmNs ++ `s1RunArith))
            #[mkConst `Miri.MIR.BinOp.Cmp, mkConst (lmNs ++ `s1LmLayChar),
              mkConst (lmNs ++ `s1LmLayChar), mkConst (lmNs ++ `s1LmLayOrdering),
              mkNatLit 0x41, mkNatLit 0x3BB],
          [ `Miri.Interpreter.Intrinsics.arithmetic,
            `Miri.Interpreter.IntegerOps.binaryChar,
            `Miri.Memory.Scalar.toChar ]),
        (`d2_stateful_ord,
          mkApp (mkConst (lmNs ++ `lmS1Case29StatefulOrd)) (toExpr false),
          [ `Miri.Interpreter.Step.step,
            `Miri.Interpreter.ControlFlow.evalTerminator ]),
        (`d2_arity_ub,
          mkApp4 (mkConst (lmNs ++ `s1RunFixArityCheck))
            (mkConst (lmNs ++ `s1Case30Mir)) u32Arr2
            (mkConst (lmNs ++ `s1LmLayOrdering)) (toExpr false),
          [ `Miri.Interpreter.Call.initStackFrame ]),
        (`d3_ub_checks,
          mkApp (mkConst (lmNs ++ `s1RunFixUbChecks)) (mkConst (lmNs ++ `s1Case31Mir)),
          [ `Miri.Interpreter.evalOperand ]),
        (`d3_const_eval_select,
          mkConst (lmNs ++ `s1RunCase33),
          [ `Miri.Interpreter.Step.step ]),
        (`d3_select_intrinsic,
          mkApp (mkConst (lmNs ++ `s1RunFixSelectIntrinsic))
            (mkConst (lmNs ++ `s1Case34Mir)),
          [ `Miri.Interpreter.Intrinsics.arithmetic ]),
        (`d3_select_arity_ub,
          mkConst (lmNs ++ `s1RunCase35),
          [ `Miri.Interpreter.Call.initStackFrame ]),
        (`d3_nested_select_ub,
          mkApp (mkConst (lmNs ++ `s1RunFixNestedSelectArity))
            (mkConst (lmNs ++ `s1Case35NestedSelectMir)),
          [ `Miri.Interpreter.Call.initStackFrame ]),
        (`d3_select_opaque,
          mkApp2 (mkConst `LeanMiriSpec.OpaqueCastAndFnEntryProtectorLM.ocRunStep)
            (mkConst (lmNs ++ `s1Case36RtStepMir)) (mkConst (lmNs ++ `s1U32Ty)),
          [ `Miri.Interpreter.Step.step ]),
        (`d3_dynamic_layout,
          mkApp2 (mkConst (lmNs ++ `s1RunFixSizeAlign))
            (mkConst (lmNs ++ `s1Case39Mir)) (mkNatLit 0),
          [ `Miri.Interpreter.Intrinsics.eval,
            `Miri.Interpreter.DynamicLayout.sizeAndAlignFromMeta ]),
        (`d4_rawPtr_copy,
          mkApp (mkConst (lmNs ++ `lmS1Case49RawPtrCopy)) (toExpr false),
          [ `Miri.Memory.Allocation.writeScalar,
            `Miri.Memory.Allocation.readScalar ]),
        (`d4_tb_protected_copy,
          mkApp (mkConst (lmNs ++ `lmS1Case50ProtectedCopy)) (toExpr true),
          [ `Miri.TreeBorrows.RetagPipeline.retagPointerValue,
            `Miri.Memory.Allocation.readScalar ]),
        (`d4_tb_protected_write,
          mkApp (mkConst (lmNs ++ `lmS1Case51ProtectedWrite)) (toExpr true),
          [ `Miri.TreeBorrows.RetagPipeline.retagPointerValue,
            `Miri.TreeBorrows.MachineMemoryHooks.beforeMemoryWrite ]),
        (`d4_drop_rawPtr_local,
          mkApp (mkConst (lmNs ++ `lmS1Case52DropRawPtrLocal)) (toExpr false),
          [ `Miri.Memory.Allocation.writeUninit ]),
        (`d4_needs_drop,
          mkApp (mkConst (lmNs ++ `s1RunNeedsDrop)) (mkConst (lmNs ++ `s1LmTyGuarded)),
          [ `Miri.Interpreter.Intrinsics.eval ]),
        (`d4_slice_from_raw_parts,
          mkApp2 (mkConst (lmNs ++ `lmS1SliceCase)) (toExpr false) (mkNatLit 53),
          [ `Miri.Memory.Validity.checkScalar,
            `Miri.Interpreter.ValidityMachine.checkPointerAccess,
            `Miri.Interpreter.ValidityMachine.checkPointerAlign,
            `Miri.Interpreter.OpTy.len,
            `Miri.Interpreter.projectIndex ]),
        (`d4_guarded_drop_companion,
          mkApp (mkConst (lmNs ++ `lmS1GuardedDropCompanion)) (toExpr false),
          [ `Miri.TreeBorrows.RetagPipeline.retagPointerValue,
            `Miri.Memory.Allocation.writeScalar,
            `Miri.Memory.Allocation.readScalar ]) ]
    -- EXECUTION-PATH reachability: walk ONLY through definitions (never into
    -- theorem statements or proofs), so a positive edge proves the observer
    -- actually EXECUTES the engine entry point rather than merely mentioning it
    -- in some correspondence theorem. Negative (anti-contamination) checks keep
    -- using the full closure (strictly stronger).
    let reachDefsFrom (roots : Array Name) : NameSet := Id.run do
      let mut seen : NameSet := {}
      let mut todo : Array Name := roots
      while !todo.isEmpty do
        let n := todo.back!
        todo := todo.pop
        if seen.contains n then continue
        seen := seen.insert n
        if let some ci := env.find? n then
          unless ci matches .thmInfo _ do
            for d in ci.getUsedConstantsAsSet do
              if !seen.contains d then todo := todo.push d
      return seen
    let hasMiriPrefix (s : NameSet) : Bool :=
      s.toList.any fun n => (`Miri).isPrefixOf n
    let hasMrInterpPrefix (s : NameSet) : Bool :=
      s.toList.any fun n => (`MiniRustSpec.Interp).isPrefixOf n
    let hasMirSemPrefix (s : NameSet) : Bool :=
      s.toList.any fun n => (`Trusted.Rustc.V2026_06_01.MirSemantics).isPrefixOf n
    let mut seenRunnerHeads : NameSet := {}
    for (cellTag, expr, reqsC) in perCellReqs do
      let .const headFn _ := expr.getAppFn
        | throwError "per-runner reachability: {cellTag} expression has non-constant head"
      if seenRunnerHeads.contains headFn then
        throwError "per-runner reachability PADDED: duplicate head runner {headFn} in {cellTag}"
      seenRunnerHeads := seenRunnerHeads.insert headFn
      let seen := reachFromExpr expr
      for tc in trustedCore do
        if seen.contains tc then
          throwError "per-cell anti-contamination FAILED: LM {cellTag} reaches Trusted {tc}"
      if hasMrInterpPrefix seen then
        throwError "per-cell anti-contamination FAILED: LM {cellTag} reaches MiniRustSpec.Interp.*"
      let execSeen := reachDefsFrom expr.getUsedConstants
      for r in reqsC do
        unless execSeen.contains r do
          throwError "per-cell EXECUTION-PATH reachability FAILED: LM {cellTag} does not execute {r}"
        reachChecked := reachChecked + 1
    unless seenRunnerHeads.size = 18 do
      throwError "per-runner reachability: expected 18 distinct LM runner heads, got {seenRunnerHeads.size}"
    -- Observer-level execution-path reachability for ALL THREE authorities
    -- (plus the loop-unrolled evaluator `lmS1ObserveU` across all 18
    -- non-unrolled vendored Miri entry points + `Scalar.toChar`).
    let mrExecCore : List Name :=
      [ mrStepMName,
        `MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM,
        `MiniRustSpec.Interp.evalUnOpM,
        `MiniRustSpec.Interp.checkPtrM,
        `MiniRustSpec.Interp.evalBinOpM,
        `MiniRustSpec.Interp.evalRelOpM,
        `MiniRustSpec.Interp.evalIntBinOp,
        `MiniRustSpec.Interp.evalIntBinOpWithOverflow,
        `MiniRustSpec.Interp.LayoutStrategy.compute_size_and_align,
        `MiniRustSpec.Interp.Type.layout,
        `MiniRustSpec.Interp.Type.decodeM,
        `MiniRustSpec.Interp.TreeBorrowsMemory.retag_ptr ]
    let miriLoopUnrolled : List Name :=
      [ `Miri.Interpreter.ValidityMachine.checkPointerAccess,
        `Miri.Interpreter.ValidityMachine.checkPointerAlign,
        `Miri.TreeBorrows.RetagPipeline.retagPointerValue,
        `Miri.TreeBorrows.MachineMemoryHooks.beforeMemoryWrite ]
    let miriExecAll : List Name :=
      miriCore.filter (· != lmNs ++ `lmS1Observe) ++ [`Miri.Memory.Scalar.toChar]
    let execReqs : List (Name × List Name) :=
      [ (mrNs ++ `mrS1TrustedObserve, trustedCore),
        (lmNs ++ `lmS1TrustedObserve, trustedCore),
        (mrNs ++ `mrS1Observe, mrExecCore),
        (mrNs ++ `s1EvalDynUnOp, [`MiniRustSpec.Interp.evalUnOpM]),
        (lmNs ++ `lmS1Observe, miriExecAll),
        (lmNs ++ `lmS1ObserveU, miriExecAll.filter (!miriLoopUnrolled.contains ·)) ]
    for (root, rs) in execReqs do
      let execSeen := reachDefsFrom #[root]
      for r in rs do
        unless env.contains r do
          throwError "execution-path reachability: {r} is not a constant"
        unless execSeen.contains r do
          throwError "execution-path reachability FAILED: {root} does not execute {r}"
        reachChecked := reachChecked + 1
    -- Exact 1-to-1 unrolled-twin certification: for EACH vendored Miri entry
    -- point `f ∈ miriLoopUnrolled` that the kernel-evaluated twin `lmS1ObserveU`
    -- does NOT execute directly, `lmS1ObserveU` MUST execute a dedicated twin `x`
    -- (`x ≠ lmS1ObserveU`, `x ≠ lmS1CaseU`) whose `x.eq_src` THEOREM is a
    -- genuine non-trivial equality `∀ ..., f ... = x ...` (or `x ... = f ...`)
    -- depending ONLY on standard axioms with ZERO transitive `._unsafe_rec`
    -- reachability (preventing a monolithic `lmS1ObserveU.eq_src` match or a
    -- non-equation theorem from falsely passing the per-function check!).
    let rec stripForalls : Expr → Expr
      | .forallE _ _ b _ => stripForalls b
      | e => e
    let uExec := reachDefsFrom #[lmNs ++ `lmS1ObserveU]
    let mut eqSrcTwins : Array (Name × Expr) := #[]
    for x in uExec.toList do
      if let some (.thmInfo src) := env.find? (x ++ `eq_src) then
        eqSrcTwins := eqSrcTwins.push (x, src.type)
    unless eqSrcTwins.size ≥ 70 do
      throwError "unrolled-twin certification vacuous: only {eqSrcTwins.size} eq_src twins executed by lmS1ObserveU"
    let mut directEqSrcNames : Array Name := #[]
    for f in miriLoopUnrolled do
      if uExec.contains f then
        throwError "unrolled-twin certification: lmS1ObserveU unexpectedly executes {f} directly (update miriLoopUnrolled)"
      let some (x, ty) := eqSrcTwins.find? (fun (x, ty) =>
          x != lmNs ++ `lmS1ObserveU && x != lmNs ++ `lmS1CaseU &&
          match (stripForalls ty).eq? with
          | some (_, lhs, rhs) =>
            (lhs.getAppFn.isConstOf f && rhs.getAppFn.isConstOf x) ||
            (rhs.getAppFn.isConstOf f && lhs.getAppFn.isConstOf x)
          | none => false)
        | throwError "unrolled-twin certification FAILED: no direct 1-to-1 eq_src twin executed by lmS1ObserveU certifies vendored {f}"
      if isTrivialProp ty then
        throwError "unrolled-twin certification: {x}.eq_src is trivial"
      let eqSrcName := x ++ `eq_src
      for a in ← collectAxioms eqSrcName do
        unless isStdAx a do
          throwError "unrolled-twin certification: {eqSrcName} depends on non-standard axiom {a}"
      directEqSrcNames := directEqSrcNames.push eqSrcName
      reachChecked := reachChecked + 1
    for dep in (reachFromMany directEqSrcNames).toList do
      if isUnsafeRecName dep then
        throwError "unrolled-twin certification: direct eq_src twin reaches _unsafe_rec {dep}"
    -- Walker self-tests: the definition-only walker genuinely prunes theorem
    -- edges (MiniRust's `steps` / `stepsTB` and the non-monadic `evalRelOp` are
    -- linked to `mrS1Observe` ONLY through `bm_driver_is_minirust_steps`,
    -- `stepsTB_eq_runToStopM`, and `mr_evalRelOp_cmp_bits`, which the full closure
    -- of the cross-root capstone DOES reach).
    let mrExec := reachDefsFrom #[mrNs ++ `mrS1Observe]
    let crossFull := reachFrom crossName
    for (n, viaThm) in
        [ (`MiniRustSpec.Interp.steps, bmDriverName),
          (`MiniRustSpec.Interp.stepsTB, bNs ++ `stepsTB_eq_runToStopM),
          (`MiniRustSpec.Interp.evalRelOp, mrNs ++ `mr_evalRelOp_cmp_bits) ] do
      if mrExec.contains n then
        throwError "execution-path walker self-test: {n} unexpectedly executed by mrS1Observe"
      unless crossFull.contains n && crossFull.contains viaThm do
        throwError "execution-path walker self-test: capstone does not link {n} via {viaThm}"

    -- Full-prefix mutual 3-way anti-contamination + self-tests across LM, MR,
    -- AND BOTH Trusted observers (`mrS1TrustedObserve` and `lmS1TrustedObserve`).
    for (lmTag, lmExpr) in
        [ (`lmS1Observe, lmObserve),
          (`lmS1ObserveU, lmObserveU),
          (`lmS1GuardedDropCompanion, mkConst (lmNs ++ `lmS1GuardedDropCompanion)) ] do
      let seen := reachFromExpr lmExpr
      for tc in trustedCore do
        if seen.contains tc then
          throwError "anti-contamination FAILED: LM {lmTag} reaches Trusted {tc}"
      if hasMrInterpPrefix seen then
        throwError "anti-contamination FAILED: LM {lmTag} reaches MiniRustSpec.Interp.*"
    let mrSeen := reachFrom (mrNs ++ `mrS1Observe)
    if hasMirSemPrefix mrSeen then
      throwError "anti-contamination FAILED: mrS1Observe reaches Trusted MirSemantics.*"
    if hasMiriPrefix mrSeen then
      throwError "anti-contamination FAILED: mrS1Observe reaches vendored Miri.*"
    for (trTag, trRoot) in
        [ (`mrS1TrustedObserve, mrNs ++ `mrS1TrustedObserve),
          (`lmS1TrustedObserve, lmNs ++ `lmS1TrustedObserve) ] do
      let trSeen := reachFrom trRoot
      if hasMrInterpPrefix trSeen then
        throwError "anti-contamination FAILED: {trTag} reaches MiniRustSpec.Interp.*"
      if hasMiriPrefix trSeen then
        throwError "anti-contamination FAILED: {trTag} reaches vendored Miri.*"
    -- Detector self-tests:
    let mrTrSeen := reachFrom (mrNs ++ `mrS1TrustedObserve)
    let lmTrSeen := reachFrom (lmNs ++ `lmS1TrustedObserve)
    unless mrTrSeen.contains stepMirFnName && hasMirSemPrefix mrTrSeen do
      throwError "anti-Trusted self-test failed: mrS1TrustedObserve not caught"
    unless lmTrSeen.contains stepMirFnName && hasMirSemPrefix lmTrSeen do
      throwError "anti-Trusted self-test failed: lmS1TrustedObserve not caught"
    unless mrSeen.contains mrStepMName && hasMrInterpPrefix mrSeen do
      throwError "anti-MiniRust self-test failed: mrS1Observe not caught"
    unless hasMiriPrefix (reachFrom (lmNs ++ `lmS1Observe)) do
      throwError "anti-Miri self-test failed: lmS1Observe not caught"

    return (added.size, bundleCount, eqLockCount, sharedTopLevel, sharedAux,
      rejected, twins, reachChecked, mrPublicThms.size, lmPublicThms.size,
      crAxioms.toArray)

  let ctx : Core.Context :=
    { fileName := "<s1-extra-intrinsics-cross-root>", fileMap := default,
      options := opts, maxHeartbeats := 0 }
  let ((addedCount, bundleCount, eqLockCount, sharedCount, sharedAuxCount,
        rejectedCount, twinCount, reachCount, mrThmCount, lmThmCount, crAxioms), _) ←
    liftCoreM <| act.toIO ctx { env := baseEnv }
  unless addedCount ≥ 304 && bundleCount = 5 && eqLockCount = 152 &&
      sharedCount = 157 && rejectedCount ≥ 149 &&
      twinCount = rejectedCount && reachCount ≥ 360 &&
      mrThmCount ≥ 105 && lmThmCount ≥ 115 do
    throwError "cross-root: unexpected counts (added={addedCount}, bundles={bundleCount}, eqLocks={eqLockCount}, shared={sharedCount}, rejected={rejectedCount}, twins={twinCount}, reach={reachCount}, mrThms={mrThmCount}, lmThms={lmThmCount})"
  logInfo m!"s1 cross-root kernel bridge: added {addedCount} declarations ({bundleCount} bundles; {eqLockCount} Eq.refl + 3 bijection + 2 universal runner + 1 s1Combine + 1 universal s1RetKindOf + 2 universal trustedObsOf/trustedObserve locks covering {sharedCount}/157 symmetric MR↔LM shared declarations + {sharedAuxCount} shared auxiliaries rooted in locks + 1 exact tacticKernel_rfl), kernel-rejected {rejectedCount} forged controls ({twinCount}/{rejectedCount} honest twins accepted), {reachCount} reachability edges across Trusted+MiniRust+Miri, audited {mrThmCount} MR + {lmThmCount} LM public theorems non-trivial & zero _unsafe_rec, axioms {crAxioms}"

/-! ## §3. Constructive Purity, Axiom Audit, and Auditor Self-Tests -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let bNs := `Anneal.Mir.Stage1ExtraIntrinsicsDualSpec
  let constructiveDecls : List Name :=
    [ `s1Codec, `s1Encode_decode_of_valid, `s1Codec_tight,
      `s1Codec_encode_injective, `s1Codec_decode_injective_on_valid,
      `s1ValidRep_iff_decode_isSome, `s1Codec_rejects_malformed,
      `s1Model, `s1AnnealEval, `mrVerdict, `trustedVerdict,
      `lmTableCheckOf_sound, `lmTableCheckOf_of_eq, `cert_transport,
      `mrSide_check, `lmCheckOf_of_table, `bundleOfSel, `bundleOf,
      `domainBundleOf, `threeWayNormalAgreement, `crossAuthorityFaultEquiv,
      `exactBehaviorEq_both, `projectPositive, `projectFault,
      `modeSensitivity_present, `bundle_gate_honestUnsupported,
      `unified_bundle_witness_kinds, `domain_bundle_claims,
      `dual_exact_three_way_classification, `dual_no_specPanic_all_cells,
      `s1VerdictOf_injective, `dual_fail_closed_out_of_range,
      `observer_level_exact_all_nat, `dual_mode_sensitivity_exact,
      `dual_threeWayCompare_total_order_and_repeatability,
      `dual_d3_runtime_mode_and_layout_closure,
      `dual_all_15_stage1_extra_intrinsics_covered,
      `dual_d1_arith_closure,
      `dual_d4_rawPtr_drop_inertia_and_slice_closure,
      `stopProj, `stepsM_eq_runToStopM, `stepsTB_eq_runToStopM,
      `steps_eq_runToStopM_bm_of, `s1TerminatesCleanly,
      `dual_d4_machine_termination_contrast,
      `s1StepG, `s1TrustedStep_running_eq, `s1StepG_natural, `repeat_natural,
      `s1Runner_copy_lock, `s1Combine_copy_lock,
      `trustedRawOutcome, `s1OutcomeTag, `mrS1TrustedObserve_eq_raw,
      `trustedRawCompanionOutcomes, `mrProgStopsWithinFuel,
      `dual_fuel_and_unsupported_audit,
      `rootBackedLmAuthority, `rootBackedLmAuthority_tableCheck,
      `rootBackedLmAuthority_failClosed, `rootBacked_observer_level,
      `ep1_stage1_extra_intrinsics_dual_authority_capstone,
      `ep1_stage1_extra_intrinsics_dual_authority_capstone_nonvacuous ]
  let isChoiceFree (axs : Array Name) : Bool :=
    axs.all fun a => a == ``propext || a == ``Quot.sound
  for d in constructiveDecls do
    let axs ← liftCoreM <| Lean.collectAxioms (bNs ++ d)
    unless isChoiceFree axs do
      throwError "constructive audit failure: {d} uses non-constructive axiom ({axs})"
  let isUnsafeRecName (n : Name) : Bool :=
    match n with | .str _ "_unsafe_rec" => true | _ => false
  let reachFromLocalMany (roots : Array Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo : Array Name := roots
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for d in ci.getUsedConstantsAsSet do
          if !seen.contains d then todo := todo.push d
    return seen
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
  -- Exhaustive 100% choice-free + zero-`_unsafe_rec` + non-triviality audit across
  -- the ENTIRE `Anneal.Mir.Stage1ExtraIntrinsicsDualSpec` module (zero allowlist!).
  let some modIdx := env.getModuleIdx? bNs
    | throwError "constructive audit failure: module {bNs} not found"
  let modData := env.header.moduleData[modIdx.toNat]!
  -- NO namespace filter: private auxiliaries (`_private.<DualSpec>.0.…` matchers,
  -- splitters, equation lemmas) and any declaration outside `bNs` are audited too.
  let mut exhaustiveChoiceFree : Nat := 0
  let mut privateAux : Nat := 0
  let mut dualSpecThms : Nat := 0
  for c in modData.constNames do
    if isUnsafeRecName c then
      throwError "exhaustive audit failure: {c} is an _unsafe_rec declaration"
    if let some (.thmInfo v) := env.find? c then
      if bNs.isPrefixOf c && !c.isInternal then
        if isTrivialProp v.type then
          throwError "DualSpec theorem audit failure: {c} is a trivial theorem"
        dualSpecThms := dualSpecThms + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    unless isChoiceFree axs do
      throwError "exhaustive constructive audit failure: {c} uses non-constructive axiom ({axs})"
    exhaustiveChoiceFree := exhaustiveChoiceFree + 1
    unless bNs.isPrefixOf c do privateAux := privateAux + 1
  for dep in (reachFromLocalMany modData.constNames).toList do
    if isUnsafeRecName dep then
      for c in modData.constNames do
        if (reachFromLocalMany #[c]).contains dep then
          throwError "exhaustive audit failure: DualSpec {c} reaches _unsafe_rec {dep}"
      throwError "exhaustive audit failure: DualSpec reaches _unsafe_rec {dep}"
  unless exhaustiveChoiceFree = modData.constNames.size && exhaustiveChoiceFree ≥ 370 &&
      privateAux ≥ 1 && dualSpecThms ≥ 94 do
    throwError "exhaustive constructive audit vacuous: only {exhaustiveChoiceFree} decls checked ({privateAux} outside {bNs}, {dualSpecThms} public theorems)"
  -- Negative self-tests: constructive check rejects `Classical.choice`;
  -- standard-axiom check rejects `sorryAx` and `Lean.ofReduceBool`;
  -- `_unsafe_rec` check rejects `._unsafe_rec`;
  -- trivial-prop detector rejects `True`, `1 = 1`, `∀ x : Nat, x = x`, `And`,
  -- `Or`, `False → P`, `P → P`, `∀ x, P x → P x`, `∀ P, P → P`, `HEq`.
  unless !isChoiceFree (← liftCoreM <| Lean.collectAxioms ``Classical.em) do
    throwError "self-test: Classical.choice was not detected"
  unless !(← liftCoreM <| Lean.collectAxioms ``sorryAx).all
      (fun a => a == ``propext || a == ``Quot.sound || a == ``Classical.choice) do
    throwError "self-test: sorryAx was not detected"
  unless !(← liftCoreM <| Lean.collectAxioms ``Lean.ofReduceBool).all
      (fun a => a == ``propext || a == ``Quot.sound || a == ``Classical.choice) do
    throwError "self-test: Lean.ofReduceBool was not detected"
  unless isUnsafeRecName (`Foo._unsafe_rec) && !isUnsafeRecName (`Foo.rec) do
    throwError "self-test: _unsafe_rec detector failed in §3"
  let natTy := mkConst ``Nat
  let eq11 := mkApp3 (mkConst ``Eq [1]) natTy (mkNatLit 1) (mkNatLit 1)
  let eq12 := mkApp3 (mkConst ``Eq [1]) natTy (mkNatLit 1) (mkNatLit 2)
  let forallEq := Expr.forallE `x natTy
    (mkApp3 (mkConst ``Eq [1]) natTy (.bvar 0) (.bvar 0)) .default
  let andTriv := mkApp2 (mkConst ``And) (mkConst ``True) eq11
  let andMixed := mkApp2 (mkConst ``And) (mkConst ``True) eq12
  let orTrivL := mkApp2 (mkConst ``Or) (mkConst ``True) eq12
  let orTrivR := mkApp2 (mkConst ``Or) eq12 eq11
  let orNonTriv := mkApp2 (mkConst ``Or) eq12 eq12
  let implSelf := Expr.forallE `h eq12 eq12 .default
  let falseImpl := Expr.forallE `h (mkConst ``False) eq12 .default
  let quantSelf := Expr.forallE `x natTy
    (Expr.forallE `h (mkApp3 (mkConst ``Eq [1]) natTy (.bvar 0) (mkNatLit 0))
      (mkApp3 (mkConst ``Eq [1]) natTy (.bvar 1) (mkNatLit 0)) .default) .default
  let quantNonTriv := Expr.forallE `x natTy
    (Expr.forallE `h (mkApp3 (mkConst ``Eq [1]) natTy (.bvar 0) (mkNatLit 0))
      (mkApp3 (mkConst ``Eq [1]) natTy (.bvar 1) (mkNatLit 1)) .default) .default
  let polySelf := Expr.forallE `P (mkSort 0)
    (Expr.forallE `h (.bvar 0) (.bvar 1) .default) .default
  let heqSelf := mkApp4 (mkConst ``HEq [1]) natTy (mkNatLit 1) natTy (mkNatLit 1)
  let heq12 := mkApp4 (mkConst ``HEq [1]) natTy (mkNatLit 1) natTy (mkNatLit 2)
  unless isTrivialProp (mkConst ``True) && isTrivialProp eq11 &&
      isTrivialProp forallEq && !isTrivialProp eq12 &&
      isTrivialProp andTriv && !isTrivialProp andMixed &&
      isTrivialProp orTrivL && isTrivialProp orTrivR && !isTrivialProp orNonTriv &&
      isTrivialProp implSelf && isTrivialProp falseImpl &&
      isTrivialProp quantSelf && !isTrivialProp quantNonTriv &&
      isTrivialProp polySelf &&
      isTrivialProp heqSelf && !isTrivialProp heq12 do
    throwError "self-test: trivial theorem detector failed in §3"
  -- Standard-3-axiom + zero sorryAx/ofReduceBool/`._unsafe_rec` + non-triviality
  -- audit across EVERY declaration in `Anneal.Mir.Stage1ExtraIntrinsicsCorrespondenceTests`
  -- (including public helper definitions such as `s1TestCharCmpMir`).
  let tNs := `Anneal.Mir.Stage1ExtraIntrinsicsCorrespondenceTests
  let mut checked : Nat := 0
  let mut thmChecked : Nat := 0
  let mut defChecked : Nat := 0
  let mut testRoots : Array Name := #[]
  for (c, info) in env.constants.map₂.toList do
    if isUnsafeRecName c then
      throwError "test audit failure: {c} is an _unsafe_rec declaration"
    match info with
    | .thmInfo v =>
      if tNs.isPrefixOf c && !c.isInternal then
        if isTrivialProp v.type then
          throwError "test audit failure: {c} is a trivial theorem"
        testRoots := testRoots.push c
        thmChecked := thmChecked + 1
    | .defnInfo v =>
      if tNs.isPrefixOf c && !c.isInternal && !isPrivateName c then
        if v.safety != .safe then
          throwError "test audit failure: {c} is not safe"
        testRoots := testRoots.push c
        defChecked := defChecked + 1
    | _ => pure ()
    for a in ← liftCoreM <| Lean.collectAxioms c do
      if a == ``sorryAx then throwError "test audit failure: {c} uses sorryAx"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "test audit failure: {c} uses non-standard axiom {a}"
    if tNs.isPrefixOf c then checked := checked + 1
  for dep in (reachFromLocalMany testRoots).toList do
    if isUnsafeRecName dep then
      for c in testRoots do
        if (reachFromLocalMany #[c]).contains dep then
          throwError "test audit failure: {c} reaches _unsafe_rec {dep}"
      throwError "test audit failure: test decl reaches _unsafe_rec {dep}"
  unless checked ≥ 160 && thmChecked ≥ 16 && defChecked ≥ 4 do
    throwError "test audit vacuous: only {checked} test decls ({thmChecked} theorems, {defChecked} public defs)"
  logInfo m!"s1 constructive audit: {exhaustiveChoiceFree} DualSpec decls (ALL module constants, incl. {privateAux} private auxiliaries & {dualSpecThms} non-trivial public theorems; {constructiveDecls.length} spotlighted) 100% in [propext, Quot.sound] & zero _unsafe_rec; {checked} test decls ({thmChecked} theorems, {defChecked} safe public defs) non-trivial, zero _unsafe_rec & standard-axiom clean"

end Anneal.Mir.Stage1ExtraIntrinsicsCorrespondenceTests
