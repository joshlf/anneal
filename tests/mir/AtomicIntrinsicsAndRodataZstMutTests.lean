/-
Copyright 2026 The Fuchsia Authors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Lean
import Trusted
import Anneal.Mir.AtomicIntrinsicsDualSpec
import Anneal.Mir.AtomicTrustedTriangleBundle
import MiniRustSpec.AtomicIntrinsicsMR
import MiniRustSpec.RodataZstMutMR

/-!
# Episode 2 End-to-End Atomic Intrinsics & `.rodata` ZST `&mut` 3-Way Test Suite

End-to-end verification and cross-root 3-way kernel bridge uniting:
- `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn` (`V06`)
- `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn` (`V08`)
- `MiniRustSpec` (`d821c6e3`: `MiniRustSpec.AtomicIntrinsicsMR`, `MiniRustSpec.RodataZstMutMR`)
- `LeanMiriSpec` (cross-root loaded from `examples/.lake/build/lib/lean`:
  `LeanMiriSpec.AtomicIntrinsicsLM`, `LeanMiriSpec.RodataZstMutLM`)

Sections:
1. **§1. Root-Package Kernel-Checked Witnesses (`rfl` / `decide +kernel`)**:
   - All 28 canonical atomic cases (`0..27`) across `.basic` and `.treeBorrows` in strict
     `V06`/`V08` lockstep, pinning the 24 exact-agreement cases, wrapping-overflow divergence
     (`15, 16`), read-only `.not` divergence (`21, 22`), and Tree Borrows `Frozen` mode
     sensitivity (`23..27`), plus constructive `atomicOutcomeCodec` and Episode 1 universal laws.
   - All 9 extra atomic intrinsics (`atomic_xchg`, `atomic_nand`, `atomic_min`, `atomic_max`,
     `atomic_umin`, `atomic_umax`, `atomic_cxchgweak`, `atomic_fence`,
     `atomic_singlethreadfence`), invalid orderings, and in-bounds mutable `u128` load (`0..15`).
   - Real `zerocopy/src/impls.rs` (`mod atomics` lines 399–640) `!Freeze` -> `.cell` retag
     witnesses (`AtomicBool`, `AtomicU8`, `AtomicU16`, `AtomicU32`, `AtomicU64`, `AtomicUsize`,
     `AtomicPtr`) and `zerocopy/src/lib.rs:7442` (`<[()]>::mut_from_bytes_with_elems(&mut [][..], 3)`)
     promoted `.rodata` `&mut []` -> `&mut [()]` (`len = 3, elemSz = 0`) -> `*r = ()` in `V06` + `V08`.
   - All 14 `#4816` `.rodata` ZST `&mut` positive and negative controls across `V06`, `V08`, and
     `MiniRustSpec.RodataZstMutMR`, plus uninhabited `&mut [!; N]` (`observeUninhabitedSlice`).
2. **§2. Cross-Root 3-Way Kernel Bridge (`run_cmd`)**:
   - Loads both `.lake/build/lib/lean` and `examples/.lake/build/lib/lean`.
   - Closes `AtomicDualContract` with genuine `LmAtomicObs.rec` over `lmAtomicObserve` and
     instantiates all `AtomicIntrinsicsDualSpec` projections and all 6
     `AtomicTrustedTriangleBundle` 3-way triangle theorems.
   - Translates `LmRodataObs → MrRodataObs` via `LmRodataObs.rec`, kernel-proves 14/14 agreement
     between `lmRodataObserve` and `MiniRustSpec.RodataZstMutMR.{trustedV06RodataObserve,
     trustedV08RodataObserve}`, 13/14 agreement with `mrRodataObserve true` (`0..10, 12..13`),
     and pins the exact MiniRust divergences (`BasicMemory` `9, 10, 11, 13`; `TreeBorrowsMemory`
     lazy `Reserved` create-only on `11` vs `FnEntry` `.ub`).
   - Runs negative controls on scratch `Environment` copies and verifies transitive reachability
     to all real evaluators (`V06`/`V08` `stepMirFn`, `MiniRustSpec.Interp.{evalIntrinsic,
     evalIntrinsicM, stepM}`, `MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM`,
     `Miri.Interpreter.{IntrinsicAtomic.eval, AtomicMachine.bind}`, and
     `Miri.Memory.Validity.ctfeRecursionDecision`).
3. **§3. Trailing Trust-Boundary, Safety, & Zero-`._unsafe_rec` Audit (`run_cmd`)**.
-/

namespace Anneal.Mir.AtomicIntrinsicsAndRodataZstMutTests

set_option Elab.async false

open Anneal.Mir.AtomicIntrinsicsDualSpec
open Anneal.Mir.AtomicTrustedTriangleBundle

/-! ## §1. Root-Package Kernel-Checked Witnesses -/

/-- Constructive round-trip, invalid wire-tuple rejection, tightness, and injectivity
of `atomicOutcomeCodec` (zero `Classical.choice`). -/
theorem atomic_codec_constructive_laws :
    atomicOutcomeCodec.decode (atomicOutcomeCodec.encode (.okStore 9)) = some (.okStore 9) ∧
    atomicOutcomeCodec.decode (atomicOutcomeCodec.encode (.okScalar 5 8)) = some (.okScalar 5 8) ∧
    atomicOutcomeCodec.decode (atomicOutcomeCodec.encode (.okCas 5 true 9)) =
      some (.okCas 5 true 9) ∧
    atomicOutcomeCodec.decode (atomicOutcomeCodec.encode .ub) = some .ub ∧
    atomicOutcomeCodec.decode (atomicOutcomeCodec.encode .specPanic) = some .specPanic ∧
    atomicOutcomeCodec.decode (atomicOutcomeCodec.encode .invalidOrUnsupported) =
      some .invalidOrUnsupported ∧
    atomicOutcomeCodec.decode (6, 0, false, 0) = none ∧
    atomicOutcomeCodec.decode (0, 1, false, 0) = none ∧
    atomicOutcomeCodec.TightValidRep ∧
    (∀ a₁ a₂ : AtomicAccessOutcome,
      atomicOutcomeCodec.encode a₁ = atomicOutcomeCodec.encode a₂ → a₁ = a₂) ∧
    (∀ (b₁ b₂ : AtomicOutcomeRep) (a : AtomicAccessOutcome),
      atomicOutcomeCodec.ValidRep b₁ → atomicOutcomeCodec.ValidRep b₂ →
      atomicOutcomeCodec.decode b₁ = some a → atomicOutcomeCodec.decode b₂ = some a →
      b₁ = b₂) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, atomicOutcomeCodec_tight,
   fun _ _ h => atomicOutcomeCodec_encode_injective h,
   fun _ _ _ hv₁ hv₂ hd₁ hd₂ => atomicOutcomeCodec_decode_injective_on_valid hv₁ hv₂ hd₁ hd₂⟩

/-- All 28 canonical atomic cases (`0..27`) across `.basic` and `.treeBorrows` in strict
`Trusted V06`/`V08` lockstep, linked to `lmExpectedOutcome` and `mrAtomicObserve`. -/
theorem atomic_canonical_28_cases_v06_v08_lockstep :
    (∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      trustedV06AtomicObserve m idx = trustedV08AtomicObserve m idx ∧
      trustedV06AtomicObserve m idx = lmExpectedOutcome m idx ∧
      trustedV08AtomicObserve m idx = lmExpectedOutcome m idx) ∧
    (∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      (canonicalCaseMeta idx).comparisonClass = .exactAgreement →
      trustedV06AtomicObserve m idx = mrAtomicObserve m idx ∧
      trustedV08AtomicObserve m idx = mrAtomicObserve m idx ∧
      mrAtomicObserve m idx = lmExpectedOutcome m idx) := by
  refine ⟨fun m idx hIdx => ?_, fun m idx hIdx hAgree => ?_⟩
  · exact ⟨trusted_v06_v08_atomic_lockstep m idx hIdx,
      trusted_v06_atomic_matches_lmExpected m idx hIdx,
      trusted_v08_atomic_matches_lmExpected m idx hIdx⟩
  · have h6 := trusted_v06_atomic_matches_lmExpected m idx hIdx
    have h8 := trusted_v08_atomic_matches_lmExpected m idx hIdx
    have hMr := (mrAtomicObserve_table m idx hIdx).trans (expected_agreement_zone m idx hIdx hAgree)
    exact ⟨h6.trans hMr.symm, h8.trans hMr.symm, hMr⟩

private theorem canonical_agree_cell (m : AtomicMemoryMode) (idx : Nat)
    (hIdx : idx < canonicalCaseCount)
    (hAgree : (canonicalCaseMeta idx).comparisonClass = .exactAgreement)
    (expected : AtomicAccessOutcome)
    (hExp : lmExpectedOutcome m idx = expected) :
    trustedV06AtomicObserve m idx = expected ∧
    trustedV08AtomicObserve m idx = expected ∧
    mrAtomicObserve m idx = expected ∧
    lmExpectedOutcome m idx = expected := by
  have h6 := (trusted_v06_atomic_matches_lmExpected m idx hIdx).trans hExp
  have h8 := (trusted_v08_atomic_matches_lmExpected m idx hIdx).trans hExp
  have hMr := ((mrAtomicObserve_table m idx hIdx).trans
    (expected_agreement_zone m idx hIdx hAgree)).trans hExp
  exact ⟨h6, h8, hMr, hExp⟩

/-- Explicit concrete witnesses for the mode-invariant `.exactAgreement` atomic cases
(`0..14`, `17..20`, `23`, `24`) across `Trusted V06`, `Trusted V08`, `MiniRust`, and
`lmExpectedOutcome` (`25..27` follow in `atomic_divergences_and_tb_frozen_witness`). -/
theorem atomic_24_exact_agreement_witnesses (m : AtomicMemoryMode) :
    (trustedV06AtomicObserve m 0 = .okScalar 200 200 ∧ trustedV08AtomicObserve m 0 = .okScalar 200 200 ∧
     mrAtomicObserve m 0 = .okScalar 200 200 ∧ lmExpectedOutcome m 0 = .okScalar 200 200) ∧
    (trustedV06AtomicObserve m 1 = .okStore 200 ∧ trustedV08AtomicObserve m 1 = .okStore 200 ∧
     mrAtomicObserve m 1 = .okStore 200 ∧ lmExpectedOutcome m 1 = .okStore 200) ∧
    (trustedV06AtomicObserve m 2 = .okScalar 48879 48879 ∧ trustedV08AtomicObserve m 2 = .okScalar 48879 48879 ∧
     mrAtomicObserve m 2 = .okScalar 48879 48879 ∧ lmExpectedOutcome m 2 = .okScalar 48879 48879) ∧
    (trustedV06AtomicObserve m 3 = .okStore 48879 ∧ trustedV08AtomicObserve m 3 = .okStore 48879 ∧
     mrAtomicObserve m 3 = .okStore 48879 ∧ lmExpectedOutcome m 3 = .okStore 48879) ∧
    (trustedV06AtomicObserve m 4 = .okScalar 3735928559 3735928559 ∧
     trustedV08AtomicObserve m 4 = .okScalar 3735928559 3735928559 ∧
     mrAtomicObserve m 4 = .okScalar 3735928559 3735928559 ∧
     lmExpectedOutcome m 4 = .okScalar 3735928559 3735928559) ∧
    (trustedV06AtomicObserve m 5 = .okStore 3735928559 ∧ trustedV08AtomicObserve m 5 = .okStore 3735928559 ∧
     mrAtomicObserve m 5 = .okStore 3735928559 ∧ lmExpectedOutcome m 5 = .okStore 3735928559) ∧
    (trustedV06AtomicObserve m 6 = .okScalar 81985529216486895 81985529216486895 ∧
     trustedV08AtomicObserve m 6 = .okScalar 81985529216486895 81985529216486895 ∧
     mrAtomicObserve m 6 = .okScalar 81985529216486895 81985529216486895 ∧
     lmExpectedOutcome m 6 = .okScalar 81985529216486895 81985529216486895) ∧
    (trustedV06AtomicObserve m 7 = .okStore 81985529216486895 ∧
     trustedV08AtomicObserve m 7 = .okStore 81985529216486895 ∧
     mrAtomicObserve m 7 = .okStore 81985529216486895 ∧
     lmExpectedOutcome m 7 = .okStore 81985529216486895) ∧
    (trustedV06AtomicObserve m 8 = .okCas 5 true 9 ∧ trustedV08AtomicObserve m 8 = .okCas 5 true 9 ∧
     mrAtomicObserve m 8 = .okCas 5 true 9 ∧ lmExpectedOutcome m 8 = .okCas 5 true 9) ∧
    (trustedV06AtomicObserve m 9 = .okCas 5 false 5 ∧ trustedV08AtomicObserve m 9 = .okCas 5 false 5 ∧
     mrAtomicObserve m 9 = .okCas 5 false 5 ∧ lmExpectedOutcome m 9 = .okCas 5 false 5) ∧
    (trustedV06AtomicObserve m 10 = .okScalar 5 8 ∧ trustedV08AtomicObserve m 10 = .okScalar 5 8 ∧
     mrAtomicObserve m 10 = .okScalar 5 8 ∧ lmExpectedOutcome m 10 = .okScalar 5 8) ∧
    (trustedV06AtomicObserve m 11 = .okScalar 5 3 ∧ trustedV08AtomicObserve m 11 = .okScalar 5 3 ∧
     mrAtomicObserve m 11 = .okScalar 5 3 ∧ lmExpectedOutcome m 11 = .okScalar 5 3) ∧
    (trustedV06AtomicObserve m 12 = .okScalar 5 4 ∧ trustedV08AtomicObserve m 12 = .okScalar 5 4 ∧
     mrAtomicObserve m 12 = .okScalar 5 4 ∧ lmExpectedOutcome m 12 = .okScalar 5 4) ∧
    (trustedV06AtomicObserve m 13 = .okScalar 5 7 ∧ trustedV08AtomicObserve m 13 = .okScalar 5 7 ∧
     mrAtomicObserve m 13 = .okScalar 5 7 ∧ lmExpectedOutcome m 13 = .okScalar 5 7) ∧
    (trustedV06AtomicObserve m 14 = .okScalar 5 4 ∧ trustedV08AtomicObserve m 14 = .okScalar 5 4 ∧
     mrAtomicObserve m 14 = .okScalar 5 4 ∧ lmExpectedOutcome m 14 = .okScalar 5 4) ∧
    (trustedV06AtomicObserve m 17 = .ub ∧ trustedV08AtomicObserve m 17 = .ub ∧
     mrAtomicObserve m 17 = .ub ∧ lmExpectedOutcome m 17 = .ub) ∧
    (trustedV06AtomicObserve m 18 = .ub ∧ trustedV08AtomicObserve m 18 = .ub ∧
     mrAtomicObserve m 18 = .ub ∧ lmExpectedOutcome m 18 = .ub) ∧
    (trustedV06AtomicObserve m 19 = .ub ∧ trustedV08AtomicObserve m 19 = .ub ∧
     mrAtomicObserve m 19 = .ub ∧ lmExpectedOutcome m 19 = .ub) ∧
    (trustedV06AtomicObserve m 20 = .okScalar 5 5 ∧ trustedV08AtomicObserve m 20 = .okScalar 5 5 ∧
     mrAtomicObserve m 20 = .okScalar 5 5 ∧ lmExpectedOutcome m 20 = .okScalar 5 5) ∧
    (trustedV06AtomicObserve m 23 = .okScalar 5 5 ∧ trustedV08AtomicObserve m 23 = .okScalar 5 5 ∧
     mrAtomicObserve m 23 = .okScalar 5 5 ∧ lmExpectedOutcome m 23 = .okScalar 5 5) ∧
    (trustedV06AtomicObserve m 24 = .okCas 5 false 5 ∧ trustedV08AtomicObserve m 24 = .okCas 5 false 5 ∧
     mrAtomicObserve m 24 = .okCas 5 false 5 ∧ lmExpectedOutcome m 24 = .okCas 5 false 5) :=
  ⟨canonical_agree_cell m 0 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 1 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 2 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 3 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 4 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 5 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 6 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 7 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 8 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 9 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 10 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 11 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 12 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 13 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 14 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 17 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 18 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 19 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 20 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 23 (by decide) (by decide) _ rfl,
   canonical_agree_cell m 24 (by decide) (by decide) _ rfl⟩

/-- Wrapping-overflow divergence (`15, 16`: `Trusted` V06/V08 wraps like Rust vs. MiniRust
`specPanic`), read-only `.not` divergence (`21, 22`: `Trusted` V06/V08 `.ub` vs. MiniRust `.basic`
`.okStore`/`.okCas`), and full Tree Borrows `Frozen` mode sensitivity (`23..27`). -/
theorem atomic_divergences_and_tb_frozen_witness :
    (∀ m : AtomicMemoryMode,
      trustedV06AtomicObserve m 15 = .okScalar 4294967295 0 ∧
      trustedV08AtomicObserve m 15 = .okScalar 4294967295 0 ∧
      lmExpectedOutcome m 15 = .okScalar 4294967295 0 ∧
      mrAtomicObserve m 15 = .specPanic ∧
      trustedV06AtomicObserve m 16 = .okScalar 0 4294967295 ∧
      trustedV08AtomicObserve m 16 = .okScalar 0 4294967295 ∧
      lmExpectedOutcome m 16 = .okScalar 0 4294967295 ∧
      mrAtomicObserve m 16 = .specPanic) ∧
    (trustedV06AtomicObserve .basic 21 = .ub ∧ trustedV08AtomicObserve .basic 21 = .ub ∧
     lmExpectedOutcome .basic 21 = .ub ∧ mrAtomicObserve .basic 21 = .okStore 9 ∧
     trustedV06AtomicObserve .treeBorrows 21 = .ub ∧ trustedV08AtomicObserve .treeBorrows 21 = .ub ∧
     lmExpectedOutcome .treeBorrows 21 = .ub ∧ mrAtomicObserve .treeBorrows 21 = .ub) ∧
    (∀ m : AtomicMemoryMode,
      trustedV06AtomicObserve m 22 = .ub ∧ trustedV08AtomicObserve m 22 = .ub ∧
      lmExpectedOutcome m 22 = .ub ∧ mrAtomicObserve m 22 = .okCas 5 false 5) ∧
    ((trustedV06AtomicObserve .basic 23 = .okScalar 5 5 ∧
      trustedV08AtomicObserve .basic 23 = .okScalar 5 5 ∧
      mrAtomicObserve .basic 23 = .okScalar 5 5 ∧
      lmExpectedOutcome .basic 23 = .okScalar 5 5) ∧
     (trustedV06AtomicObserve .treeBorrows 23 = .okScalar 5 5 ∧
      trustedV08AtomicObserve .treeBorrows 23 = .okScalar 5 5 ∧
      mrAtomicObserve .treeBorrows 23 = .okScalar 5 5 ∧
      lmExpectedOutcome .treeBorrows 23 = .okScalar 5 5) ∧
     (trustedV06AtomicObserve .basic 24 = .okCas 5 false 5 ∧
      trustedV08AtomicObserve .basic 24 = .okCas 5 false 5 ∧
      mrAtomicObserve .basic 24 = .okCas 5 false 5 ∧
      lmExpectedOutcome .basic 24 = .okCas 5 false 5) ∧
     (trustedV06AtomicObserve .treeBorrows 24 = .okCas 5 false 5 ∧
      trustedV08AtomicObserve .treeBorrows 24 = .okCas 5 false 5 ∧
      mrAtomicObserve .treeBorrows 24 = .okCas 5 false 5 ∧
      lmExpectedOutcome .treeBorrows 24 = .okCas 5 false 5) ∧
     (trustedV06AtomicObserve .basic 25 = .okStore 9 ∧
      trustedV08AtomicObserve .basic 25 = .okStore 9 ∧
      mrAtomicObserve .basic 25 = .okStore 9 ∧
      lmExpectedOutcome .basic 25 = .okStore 9) ∧
     (trustedV06AtomicObserve .treeBorrows 25 = .ub ∧
      trustedV08AtomicObserve .treeBorrows 25 = .ub ∧
      mrAtomicObserve .treeBorrows 25 = .ub ∧
      lmExpectedOutcome .treeBorrows 25 = .ub) ∧
     (trustedV06AtomicObserve .basic 26 = .okScalar 5 6 ∧
      trustedV08AtomicObserve .basic 26 = .okScalar 5 6 ∧
      mrAtomicObserve .basic 26 = .okScalar 5 6 ∧
      lmExpectedOutcome .basic 26 = .okScalar 5 6) ∧
     (trustedV06AtomicObserve .treeBorrows 26 = .ub ∧
      trustedV08AtomicObserve .treeBorrows 26 = .ub ∧
      mrAtomicObserve .treeBorrows 26 = .ub ∧
      lmExpectedOutcome .treeBorrows 26 = .ub) ∧
     (trustedV06AtomicObserve .basic 27 = .okCas 5 true 9 ∧
      trustedV08AtomicObserve .basic 27 = .okCas 5 true 9 ∧
      mrAtomicObserve .basic 27 = .okCas 5 true 9 ∧
      lmExpectedOutcome .basic 27 = .okCas 5 true 9) ∧
     (trustedV06AtomicObserve .treeBorrows 27 = .ub ∧
      trustedV08AtomicObserve .treeBorrows 27 = .ub ∧
      mrAtomicObserve .treeBorrows 27 = .ub ∧
      lmExpectedOutcome .treeBorrows 27 = .ub)) := by
  refine ⟨fun m => ?_, ?_, fun m => ?_, ?_⟩
  · exact
      ⟨ (trusted_v06_atomic_matches_lmExpected m 15 (by decide)).trans rfl
      , (trusted_v08_atomic_matches_lmExpected m 15 (by decide)).trans rfl
      , rfl
      , (mr_wrapping_overflow_specPanic m).1
      , (trusted_v06_atomic_matches_lmExpected m 16 (by decide)).trans rfl
      , (trusted_v08_atomic_matches_lmExpected m 16 (by decide)).trans rfl
      , rfl
      , (mr_wrapping_overflow_specPanic m).2 ⟩
  · exact
      ⟨ (trusted_v06_atomic_matches_lmExpected .basic 21 (by decide)).trans rfl
      , (trusted_v08_atomic_matches_lmExpected .basic 21 (by decide)).trans rfl
      , rfl
      , (mrAtomicObserve_table .basic 21 (by decide)).trans rfl
      , (trusted_v06_atomic_matches_lmExpected .treeBorrows 21 (by decide)).trans rfl
      , (trusted_v08_atomic_matches_lmExpected .treeBorrows 21 (by decide)).trans rfl
      , rfl
      , (mrAtomicObserve_table .treeBorrows 21 (by decide)).trans rfl ⟩
  · exact
      ⟨ (trusted_v06_atomic_matches_lmExpected m 22 (by decide)).trans rfl
      , (trusted_v08_atomic_matches_lmExpected m 22 (by decide)).trans rfl
      , rfl
      , (mrAtomicObserve_table m 22 (by decide)).trans rfl ⟩
  · exact
      ⟨ canonical_agree_cell .basic 23 (by decide) (by decide) _ rfl
      , canonical_agree_cell .treeBorrows 23 (by decide) (by decide) _ rfl
      , canonical_agree_cell .basic 24 (by decide) (by decide) _ rfl
      , canonical_agree_cell .treeBorrows 24 (by decide) (by decide) _ rfl
      , canonical_agree_cell .basic 25 (by decide) (by decide) _ rfl
      , canonical_agree_cell .treeBorrows 25 (by decide) (by decide) _ rfl
      , canonical_agree_cell .basic 26 (by decide) (by decide) _ rfl
      , canonical_agree_cell .treeBorrows 26 (by decide) (by decide) _ rfl
      , canonical_agree_cell .basic 27 (by decide) (by decide) _ rfl
      , canonical_agree_cell .treeBorrows 27 (by decide) (by decide) _ rfl ⟩

section MiniRustUniversalLaws
open MiniRustSpec MiniRustSpec.Gen MiniRustSpec.Interp
open MiniRustSpec.LibSpecr hiding Name
open MiniRustSpec.AtomicIntrinsicsMR

/-- Root-package linkage to Episode 1's universal MiniRust atomic laws and capstone. -/
theorem atomic_mr_universal_laws_linked :
    (∀ (m : Mach) (op : IntrinsicOp) (args : List (Val × «Type»)) (retTy : «Type»),
      isAtomicOp op = true →
      evalIntrinsicM (M := BM) m op args retTy = evalIntrinsic m op args retTy) ∧
    (∀ (m m' : MachTB) (op : IntrinsicOp) (args : List (Value TBM × «Type»))
      (retTy : «Type») (val : Value TBM),
      isAtomicOp op = true →
      MiniRustSpec.Correspondence.MachTB.wfLive m →
      evalIntrinsicM m op args retTy = .ok (val, m') →
      MiniRustSpec.Correspondence.MachTB.wfLive m') ∧
    (MiniRustSpec.Correspondence.MachTB.wfLive (tbWith []) ∧
      scalarAgrees BM evalIntrinsic bmFive bmPtr = true ∧
      scalarAgrees TBM evalIntrinsicM tbFive tbPtr = true) :=
  ⟨mr_universal_bm_eq_atomic,
   fun _ _ _ _ _ _ hop hwf h => mr_universal_tb_wfLive hop hwf h,
   mr_universal_ep1_capstone_bridge⟩

end MiniRustUniversalLaws

/-- All 9 extra atomic intrinsics (`atomic_xchg`, `atomic_nand`, `atomic_min`, `atomic_max`,
`atomic_umin`, `atomic_umax`, `atomic_cxchgweak`, `atomic_fence`, `atomic_singlethreadfence`),
invalid orderings (`atomic_load::<Release>`, `atomic_store::<Acquire>`), and in-bounds mutable
16-aligned `u128` load (`0..15`) in strict `V06` + `V08` lockstep. -/
theorem atomic_extra_9_intrinsics_invalid_ord_u128_v06_v08 :
    (∀ idx : Nat, idx < extraAtomicCaseCount →
      trustedV06ExtraAtomicObserve idx = extraAtomicExpected idx ∧
      trustedV08ExtraAtomicObserve idx = extraAtomicExpected idx ∧
      trustedV06ExtraAtomicObserve idx = trustedV08ExtraAtomicObserve idx) ∧
    (trustedV06ExtraAtomicObserve 0 = .okScalar 5 9 ∧ trustedV08ExtraAtomicObserve 0 = .okScalar 5 9) ∧
    (trustedV06ExtraAtomicObserve 1 = .okScalar 19 4294967278 ∧
     trustedV08ExtraAtomicObserve 1 = .okScalar 19 4294967278) ∧
    (trustedV06ExtraAtomicObserve 2 = .okScalar 3 4294967291 ∧
     trustedV08ExtraAtomicObserve 2 = .okScalar 3 4294967291) ∧
    (trustedV06ExtraAtomicObserve 3 = .okScalar 4294967291 3 ∧
     trustedV08ExtraAtomicObserve 3 = .okScalar 4294967291 3) ∧
    (trustedV06ExtraAtomicObserve 4 = .okScalar 3 3 ∧ trustedV08ExtraAtomicObserve 4 = .okScalar 3 3) ∧
    (trustedV06ExtraAtomicObserve 5 = .okScalar 3 4294967291 ∧
     trustedV08ExtraAtomicObserve 5 = .okScalar 3 4294967291) ∧
    (trustedV06ExtraAtomicObserve 6 = .okCas 5 false 5 ∧ trustedV08ExtraAtomicObserve 6 = .okCas 5 false 5) ∧
    (trustedV06ExtraAtomicObserve 7 = .ub ∧ trustedV08ExtraAtomicObserve 7 = .ub) ∧
    (trustedV06ExtraAtomicObserve 8 = .unsupported ∧ trustedV08ExtraAtomicObserve 8 = .unsupported) ∧
    (trustedV06ExtraAtomicObserve 9 = .okUnit ∧ trustedV08ExtraAtomicObserve 9 = .okUnit) ∧
    (trustedV06ExtraAtomicObserve 10 = .unsupported ∧ trustedV08ExtraAtomicObserve 10 = .unsupported) ∧
    (trustedV06ExtraAtomicObserve 11 = .okUnit ∧ trustedV08ExtraAtomicObserve 11 = .okUnit) ∧
    (trustedV06ExtraAtomicObserve 12 = .unsupported ∧ trustedV08ExtraAtomicObserve 12 = .unsupported) ∧
    (trustedV06ExtraAtomicObserve 13 = .unsupported ∧ trustedV08ExtraAtomicObserve 13 = .unsupported) ∧
    (trustedV06ExtraAtomicObserve 14 = .unsupported ∧ trustedV08ExtraAtomicObserve 14 = .unsupported) ∧
    (trustedV06ExtraAtomicObserve 15 = .unsupported ∧ trustedV08ExtraAtomicObserve 15 = .unsupported) :=
  ⟨fun idx hIdx =>
    ⟨trusted_v06_extra_atomic_matches_expected idx hIdx,
     trusted_v08_extra_atomic_matches_expected idx hIdx,
     trusted_v06_v08_extra_atomic_lockstep idx hIdx⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 0 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 0 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 1 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 1 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 2 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 2 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 3 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 3 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 4 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 4 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 5 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 5 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 6 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 6 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 7 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 7 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 8 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 8 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 9 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 9 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 10 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 10 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 11 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 11 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 12 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 12 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 13 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 13 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 14 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 14 (by decide)).trans rfl⟩,
   ⟨(trusted_v06_extra_atomic_matches_expected 15 (by decide)).trans rfl,
    (trusted_v08_extra_atomic_matches_expected 15 (by decide)).trans rfl⟩⟩

/-- Real `zerocopy/src/{impls,lib}.rs` first-customer witnesses in `V06` and `V08`:
1. `zerocopy/src/impls.rs` (`mod atomics` lines 399–640): `AtomicBool`, `AtomicU8`, `AtomicU16`,
   `AtomicU32`, `AtomicU64`, `AtomicUsize`, `AtomicPtr`, and `Atomic<T>` all have
   `rigidTyIsFreeze = false` -> `.cell` retag permitting interior-mutable atomic store + load
   through `&Atomic*`.
2. `zerocopy/src/lib.rs:7442` (`<[()]>::mut_from_bytes_with_elems(&mut [][..], 3)`): promoted
   `.rodata` `&mut []` (`UnSize` Site 1) -> retag (Site 6) -> `&mut [()]` (`len = 3, elemSz = 0`,
   Sites 3 & 6) -> `*r = ()` zero-byte store in both `V06` and `V08` (and `MiniRust`). -/
theorem zerocopy_first_customer_atomics_and_rodata_v06_v08 :
    ((Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicBool" .nil) = false ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicU8" .nil) = false ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicU16" .nil) = false ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicU32" .nil) = false ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicU64" .nil) = false ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicUsize" .nil) = false ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicPtr" [.uint .u8]) = false) ∧
     (Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicBool" .nil) = false ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicU8" .nil) = false ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicU16" .nil) = false ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicU32" .nil) = false ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicU64" .nil) = false ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicUsize" .nil) = false ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
        (.adt "core::sync::atomic::AtomicPtr" [.uint .u8]) = false)) ∧
    (∀ k : ZerocopyCellKind,
      trustedV06ZerocopyCellObserve k = zerocopyCellExpected k ∧
      trustedV08ZerocopyCellObserve k = zerocopyCellExpected k ∧
      trustedV06ZerocopyCellObserve k = trustedV08ZerocopyCellObserve k) ∧
    (trustedV06ZerocopyCellObserve .atomicU32 = .okCellScalar 9 9 ∧
     trustedV08ZerocopyCellObserve .atomicU32 = .okCellScalar 9 9 ∧
     trustedV06ZerocopyCellObserve .atomicBool = .okCellScalar 1 1 ∧
     trustedV08ZerocopyCellObserve .atomicBool = .okCellScalar 1 1 ∧
     trustedV06ZerocopyCellObserve .atomicPtrU8 = .okCellPtr 50 4 ∧
     trustedV08ZerocopyCellObserve .atomicPtrU8 = .okCellPtr 50 4) ∧
    (trustedV06RodataObserve 1 = .okSlice 3 ∧
     trustedV08RodataObserve 1 = .okSlice 3 ∧
     trustedV06RodataObserve 2 = .okZst ∧
     trustedV08RodataObserve 2 = .okZst ∧
     trustedV06RodataObserve 4 = .okZst ∧
     trustedV08RodataObserve 4 = .okZst ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve false 1 = .ok ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve true 1 = .ok ∧
     MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 1 = .ok ∧
     MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 1 = .ok ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve false 2 = .ok ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve true 2 = .ok ∧
     MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 2 = .ok ∧
     MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 2 = .ok) := by
  have hFreeze :
      (Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicBool" .nil) = false ∧
       Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicU8" .nil) = false ∧
       Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicU16" .nil) = false ∧
       Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicU32" .nil) = false ∧
       Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicU64" .nil) = false ∧
       Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicUsize" .nil) = false ∧
       Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicPtr" [.uint .u8]) = false) ∧
      (Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicBool" .nil) = false ∧
       Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicU8" .nil) = false ∧
       Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicU16" .nil) = false ∧
       Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicU32" .nil) = false ∧
       Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicU64" .nil) = false ∧
       Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicUsize" .nil) = false ∧
       Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
         (.adt "core::sync::atomic::AtomicPtr" [.uint .u8]) = false) := by
    have hz := zerocopy_atomic_not_freeze_v06_v08
    refine ⟨⟨hz.1.2.2.2.2.1, ?_, ?_, hz.1.2.2.2.1, ?_, ?_, hz.1.2.2.2.2.2.1⟩,
            ⟨hz.2.2.2.2.2.1, ?_, ?_, hz.2.2.2.2.1, ?_, ?_, hz.2.2.2.2.2.2.1⟩⟩ <;>
      decide +kernel
  have hMr1 := MiniRustSpec.RodataZstMutMR.rodata_mr_trusted_correspondence_summary 1 (by decide)
  have hMr1Ok :
      MiniRustSpec.RodataZstMutMR.mrRodataObserve false 1 = .ok ∧
      MiniRustSpec.RodataZstMutMR.mrRodataObserve true 1 = .ok ∧
      MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 1 = .ok ∧
      MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 1 = .ok := by
    rcases hMr1 with ⟨_, h⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
    · exact h
    · omega
    · omega
    · omega
  have hMr2 := MiniRustSpec.RodataZstMutMR.rodata_mr_trusted_correspondence_summary 2 (by decide)
  have hMr2Ok :
      MiniRustSpec.RodataZstMutMR.mrRodataObserve false 2 = .ok ∧
      MiniRustSpec.RodataZstMutMR.mrRodataObserve true 2 = .ok ∧
      MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 2 = .ok ∧
      MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 2 = .ok := by
    rcases hMr2 with ⟨_, h⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
    · exact h
    · omega
    · omega
    · omega
  exact ⟨hFreeze,
   fun k =>
     ⟨trusted_v06_zerocopy_cell_matches_expected k,
      trusted_v08_zerocopy_cell_matches_expected k,
      zerocopy_atomic_cell_v06_v08_lockstep k⟩,
   ⟨(trusted_v06_zerocopy_cell_matches_expected .atomicU32).trans rfl,
    (trusted_v08_zerocopy_cell_matches_expected .atomicU32).trans rfl,
    (trusted_v06_zerocopy_cell_matches_expected .atomicBool).trans rfl,
    (trusted_v08_zerocopy_cell_matches_expected .atomicBool).trans rfl,
    (trusted_v06_zerocopy_cell_matches_expected .atomicPtrU8).trans rfl,
    (trusted_v08_zerocopy_cell_matches_expected .atomicPtrU8).trans rfl⟩,
   ⟨rodata_zerocopy_mut_from_bytes_witness.1.1,
    rodata_zerocopy_mut_from_bytes_witness.1.2,
    rodata_zerocopy_mut_from_bytes_witness.2.1.1,
    rodata_zerocopy_mut_from_bytes_witness.2.1.2,
    (trusted_v06_rodata_matches_expected 4 (by decide)).trans rfl,
    (trusted_v08_rodata_matches_expected 4 (by decide)).trans rfl,
    hMr1Ok.1, hMr1Ok.2.1, hMr1Ok.2.2.1, hMr1Ok.2.2.2,
    hMr2Ok.1, hMr2Ok.2.1, hMr2Ok.2.2.1, hMr2Ok.2.2.2⟩⟩

private theorem mr_rodata_cell_ok (idx : Nat) (hLt : idx < 8) :
    MiniRustSpec.RodataZstMutMR.mrRodataObserve false idx = .ok ∧
    MiniRustSpec.RodataZstMutMR.mrRodataObserve true idx = .ok ∧
    MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve idx = .ok ∧
    MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve idx = .ok := by
  have hBound : idx < MiniRustSpec.RodataZstMutMR.mrRodataCaseCount :=
    Nat.lt_trans hLt (by decide)
  rcases MiniRustSpec.RodataZstMutMR.rodata_mr_trusted_correspondence_summary idx hBound with
    ⟨_, h⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
  · exact h
  · omega
  · omega
  · omega

private theorem mr_rodata_cell_null_misalign (idx : Nat) (hEq : idx = 8 ∨ idx = 12) :
    MiniRustSpec.RodataZstMutMR.mrRodataObserve false idx = .ub ∧
    MiniRustSpec.RodataZstMutMR.mrRodataObserve true idx = .ub ∧
    MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve idx = .ub ∧
    MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve idx = .ub := by
  have hBound : idx < MiniRustSpec.RodataZstMutMR.mrRodataCaseCount := by
    rcases hEq with rfl | rfl <;> decide
  rcases MiniRustSpec.RodataZstMutMR.rodata_mr_trusted_correspondence_summary idx hBound with
    ⟨hF, _⟩ | ⟨_, h⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
  · omega
  · exact h
  · omega
  · omega

private theorem mr_rodata_cell_write_div (idx : Nat) (hEq : idx = 9 ∨ idx = 10 ∨ idx = 13) :
    MiniRustSpec.RodataZstMutMR.mrRodataObserve false idx = .ok ∧
    MiniRustSpec.RodataZstMutMR.mrRodataObserve true idx = .ub ∧
    MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve idx = .ub ∧
    MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve idx = .ub := by
  have hBound : idx < MiniRustSpec.RodataZstMutMR.mrRodataCaseCount := by
    rcases hEq with rfl | rfl | rfl <;> decide
  rcases MiniRustSpec.RodataZstMutMR.rodata_mr_trusted_correspondence_summary idx hBound with
    ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨_, h⟩ | ⟨hF, _⟩
  · omega
  · omega
  · exact h
  · omega

private theorem mr_rodata_cell_11 :
    MiniRustSpec.RodataZstMutMR.mrRodataObserve false 11 = .ok ∧
    MiniRustSpec.RodataZstMutMR.mrRodataObserve true 11 = .ok ∧
    MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 11 = .ub ∧
    MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 11 = .ub := by
  rcases MiniRustSpec.RodataZstMutMR.rodata_mr_trusted_correspondence_summary 11 (by decide) with
    ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨_, h⟩
  · omega
  · omega
  · omega
  · exact h

/-- All 14 `#4816` `.rodata` ZST `&mut` cases in `MiniRustSpec.RodataZstMutMR` (`0..13`) linked
to `mrRodataObserve_table`, `trustedV06RodataObserve_table`, `trustedV08RodataObserve_table`,
`mr_case11_fnentry_vs_default_retag_tb`, and `ep2_minirust_rodata_zst_mut_capstone`:
- `0..7`: positive ZST cases `.ok` across all 4 observers (`Mach`, `MachTB`, `V06`, `V08`);
- `8`: null `&mut []` `.ub` across all 4;
- `9, 10, 13`: non-zero `.rodata` writes `.ub` in `MachTB`/`V06`/`V08` and `.ok` in `Mach`;
- `11`: `&mut u32` in `.rodata` `.ub` in `V06`/`V08` (and `FnEntry` `MachTB` `.ub`), `.ok` in
  default create-only `Mach`/`MachTB`;
- `12`: misaligned `Align8Zst` `.ub` across all 4. -/
theorem rodata_zst_mut_minirust_14_cases_and_capstone :
    ((List.range MiniRustSpec.RodataZstMutMR.mrRodataCaseCount).map
       (MiniRustSpec.RodataZstMutMR.mrRodataObserve false) =
       MiniRustSpec.RodataZstMutMR.mrRodataExpectedBasic ∧
     (List.range MiniRustSpec.RodataZstMutMR.mrRodataCaseCount).map
       (MiniRustSpec.RodataZstMutMR.mrRodataObserve true) =
       MiniRustSpec.RodataZstMutMR.mrRodataExpectedTb ∧
     (List.range MiniRustSpec.RodataZstMutMR.mrRodataCaseCount).map
       MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve =
       MiniRustSpec.RodataZstMutMR.trustedRodataExpected ∧
     (List.range MiniRustSpec.RodataZstMutMR.mrRodataCaseCount).map
       MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve =
       MiniRustSpec.RodataZstMutMR.trustedRodataExpected) ∧
    (∀ idx, idx < 8 →
      MiniRustSpec.RodataZstMutMR.mrRodataObserve false idx = .ok ∧
      MiniRustSpec.RodataZstMutMR.mrRodataObserve true idx = .ok ∧
      MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve idx = .ok ∧
      MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve idx = .ok) ∧
    (MiniRustSpec.RodataZstMutMR.mrRodataObserve false 8 = .ub ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve true 8 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 8 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 8 = .ub) ∧
    (MiniRustSpec.RodataZstMutMR.mrRodataObserve false 9 = .ok ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve true 9 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 9 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 9 = .ub) ∧
    (MiniRustSpec.RodataZstMutMR.mrRodataObserve false 10 = .ok ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve true 10 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 10 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 10 = .ub) ∧
    (MiniRustSpec.RodataZstMutMR.mrRodataObserve false 11 = .ok ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve true 11 = .ok ∧
     MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 11 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 11 = .ub ∧
     MiniRustSpec.RodataZstMutMR.rzRun true MiniRustSpec.RodataZstMutMR.mrRzProg11FnEntry = .ub) ∧
    (MiniRustSpec.RodataZstMutMR.mrRodataObserve false 12 = .ub ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve true 12 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 12 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 12 = .ub) ∧
    (MiniRustSpec.RodataZstMutMR.mrRodataObserve false 13 = .ok ∧
     MiniRustSpec.RodataZstMutMR.mrRodataObserve true 13 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve 13 = .ub ∧
     MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve 13 = .ub) ∧
    type_of% MiniRustSpec.RodataZstMutMR.ep2_minirust_rodata_zst_mut_capstone :=
  ⟨⟨MiniRustSpec.RodataZstMutMR.mrRodataObserve_table.1,
    MiniRustSpec.RodataZstMutMR.mrRodataObserve_table.2,
    MiniRustSpec.RodataZstMutMR.trustedV06RodataObserve_table,
    MiniRustSpec.RodataZstMutMR.trustedV08RodataObserve_table⟩,
   mr_rodata_cell_ok,
   mr_rodata_cell_null_misalign 8 (Or.inl rfl),
   mr_rodata_cell_write_div 9 (Or.inl rfl),
   mr_rodata_cell_write_div 10 (Or.inr (Or.inl rfl)),
   ⟨mr_rodata_cell_11.1, mr_rodata_cell_11.2.1, mr_rodata_cell_11.2.2.1, mr_rodata_cell_11.2.2.2,
    MiniRustSpec.RodataZstMutMR.mr_case11_fnentry_vs_default_retag_tb.2.2.2.1⟩,
   mr_rodata_cell_null_misalign 12 (Or.inr rfl),
   mr_rodata_cell_write_div 13 (Or.inr (Or.inr rfl)),
   MiniRustSpec.RodataZstMutMR.ep2_minirust_rodata_zst_mut_capstone⟩

/-- All 14 `#4816` `.rodata` ZST `&mut` witnesses (`0..13`) and uninhabited `&mut [!; N]` checks
(`observeUninhabitedSlice`) in `AtomicTrustedTriangleBundle` (`V06` + `V08` lockstep). -/
theorem rodata_zst_mut_trusted_v06_v08_14_cases_and_uninhabited :
    (∀ idx : Nat, idx < rodataCaseCount →
      trustedV06RodataObserve idx = rodataExpectedOutcome idx ∧
      trustedV08RodataObserve idx = rodataExpectedOutcome idx ∧
      trustedV06RodataObserve idx = trustedV08RodataObserve idx) ∧
    (trustedV06RodataObserve 0 = .okSlice 0 ∧ trustedV08RodataObserve 0 = .okSlice 0) ∧
    (trustedV06RodataObserve 1 = .okSlice 3 ∧ trustedV08RodataObserve 1 = .okSlice 3) ∧
    (trustedV06RodataObserve 2 = .okZst ∧ trustedV08RodataObserve 2 = .okZst) ∧
    (trustedV06RodataObserve 3 = .okSlice 3 ∧ trustedV08RodataObserve 3 = .okSlice 3) ∧
    (trustedV06RodataObserve 4 = .okZst ∧ trustedV08RodataObserve 4 = .okZst) ∧
    (trustedV06RodataObserve 5 = .okZst ∧ trustedV08RodataObserve 5 = .okZst) ∧
    (trustedV06RodataObserve 6 = .okZst ∧ trustedV08RodataObserve 6 = .okZst) ∧
    (trustedV06RodataObserve 7 = .ub ∧ trustedV08RodataObserve 7 = .ub) ∧
    (trustedV06RodataObserve 8 = .ub ∧ trustedV08RodataObserve 8 = .ub) ∧
    (trustedV06RodataObserve 9 = .ub ∧ trustedV08RodataObserve 9 = .ub) ∧
    (trustedV06RodataObserve 10 = .ub ∧ trustedV08RodataObserve 10 = .ub) ∧
    (trustedV06RodataObserve 11 = .ub ∧ trustedV08RodataObserve 11 = .ub) ∧
    (trustedV06RodataObserve 12 = .ub ∧ trustedV08RodataObserve 12 = .ub) ∧
    (trustedV06RodataObserve 13 = .ub ∧ trustedV08RodataObserve 13 = .ub) ∧
    (V06Runner.observeUninhabitedSlice 0 = .okSlice 0 ∧
     V08Runner.observeUninhabitedSlice 0 = .okSlice 0 ∧
     V06Runner.observeUninhabitedSlice 1 = .ub ∧
     V08Runner.observeUninhabitedSlice 1 = .ub ∧
     V06Runner.observeUninhabitedSlice 3 = .ub ∧
     V08Runner.observeUninhabitedSlice 3 = .ub) := by
  refine
    ⟨ fun idx hIdx =>
        ⟨trusted_v06_rodata_matches_expected idx hIdx,
         trusted_v08_rodata_matches_expected idx hIdx,
         trusted_v06_v08_rodata_lockstep idx hIdx⟩
    , ⟨(trusted_v06_rodata_matches_expected 0 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 0 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 1 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 1 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 2 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 2 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 3 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 3 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 4 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 4 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 5 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 5 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 6 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 6 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 7 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 7 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 8 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 8 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 9 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 9 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 10 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 10 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 11 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 11 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 12 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 12 (by decide)).trans rfl⟩
    , ⟨(trusted_v06_rodata_matches_expected 13 (by decide)).trans rfl,
       (trusted_v08_rodata_matches_expected 13 (by decide)).trans rfl⟩
    , ?_ ⟩
  exact ⟨rodata_zerocopy_mut_from_bytes_witness.2.2.2.2.2.2.1.1,
    rodata_zerocopy_mut_from_bytes_witness.2.2.2.2.2.2.1.2,
    rodata_zerocopy_mut_from_bytes_witness.2.2.2.2.2.2.2.1,
    rodata_zerocopy_mut_from_bytes_witness.2.2.2.2.2.2.2.2,
    by decide +kernel,
    by decide +kernel⟩

/-! ## §2. Cross-Root 3-Way Kernel Bridge (`Trusted V06/V08` + `MiniRustSpec` + `LeanMiriSpec`) -/

set_option maxRecDepth 4096 in
open Lean Elab Command Meta in
run_cmd do
  let opts := (← getOptions).setBool `Elab.async false
  let sp : SearchPath := [System.FilePath.mk ".lake/build/lib/lean",
                          System.FilePath.mk "examples/.lake/build/lib/lean"]
  initSearchPath (← findSysroot) sp
  let baseEnv ← importModules
    #[{ module := `Anneal.Mir.AtomicIntrinsicsDualSpec },
      { module := `Anneal.Mir.AtomicTrustedTriangleBundle },
      { module := `MiniRustSpec.AtomicIntrinsicsMR },
      { module := `MiniRustSpec.RodataZstMutMR },
      { module := `LeanMiriSpec.AtomicIntrinsicsLM },
      { module := `LeanMiriSpec.RodataZstMutLM }]
    {} 0

  let ns := `Anneal.Mir.AtomicIntrinsicsAndRodataZstMutTests.CrossRoot
  let dsNs := `Anneal.Mir.AtomicIntrinsicsDualSpec
  let tbNs := `Anneal.Mir.AtomicTrustedTriangleBundle
  let lmNs := `LeanMiriSpec.AtomicIntrinsicsLM
  let mrRoNs := `MiniRustSpec.RodataZstMutMR
  let lmRoNs := `LeanMiriSpec.RodataZstMutLM

  let act : CoreM (Nat × Nat × Array Lean.Name) := do
    let addDef (name : Lean.Name) (val : Expr) : CoreM Expr := do
      let ty ← MetaM.run' <| inferType val
      addDecl <| .defnDecl {
        name, levelParams := [], type := ty, value := val,
        hints := .regular 0, safety := .safe }
      return ty
    let addThm (name : Lean.Name) (ty pf : Expr) : CoreM Unit := do
      addDecl <| .thmDecl { name, levelParams := [], type := ty, value := pf }

    let boolTy := mkConst ``Bool
    let boolTrue := mkConst ``Bool.true
    let boolFalse := mkConst ``Bool.false
    let natTy := mkConst ``Nat
    let eqTrue (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) boolTy e boolTrue
    let reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) boolTy boolTrue
    let eqFalse (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) boolTy e boolFalse
    let reflFalse : Expr := mkApp2 (mkConst ``Eq.refl [1]) boolTy boolFalse

    let mut added : Array Lean.Name := #[]

    -- =========================================================================
    -- §2.1: 3-Way Atomic Triangle Closure (Trusted V06/V08 + MiniRust + LeanMiri)
    -- =========================================================================
    let lmObsTy := mkConst (lmNs ++ `LmAtomicObs)
    let outcomeTy := mkConst (dsNs ++ `AtomicAccessOutcome)

    let mkTranslateLmObs (invertCas : Bool := false) (forgeUbToStore : Bool := false) :
        MetaM Expr := do
      let motive := mkLambda `x .default lmObsTy outcomeTy
      let brOkStore ← withLocalDeclD `post natTy fun post =>
        mkLambdaFVars #[post] (mkApp (mkConst (dsNs ++ `AtomicAccessOutcome.okStore)) post)
      let brOkScalar ← withLocalDeclD `ret natTy fun ret =>
        withLocalDeclD `post natTy fun post =>
          mkLambdaFVars #[ret, post]
            (mkApp2 (mkConst (dsNs ++ `AtomicAccessOutcome.okScalar)) ret post)
      let brOkCas ← withLocalDeclD `ret natTy fun ret =>
        withLocalDeclD `succ boolTy fun succ =>
          withLocalDeclD `post natTy fun post =>
            let succ' := if invertCas then mkApp (mkConst ``Bool.not) succ else succ
            mkLambdaFVars #[ret, succ, post]
              (mkApp3 (mkConst (dsNs ++ `AtomicAccessOutcome.okCas)) ret succ' post)
      let brUb :=
        if forgeUbToStore then
          mkApp (mkConst (dsNs ++ `AtomicAccessOutcome.okStore)) (mkNatLit 0)
        else
          mkConst (dsNs ++ `AtomicAccessOutcome.ub)
      let brInvalid := mkConst (dsNs ++ `AtomicAccessOutcome.invalidOrUnsupported)
      withLocalDeclD `o lmObsTy fun o => do
        let recApp := mkAppN (mkConst (lmNs ++ `LmAtomicObs.rec) [1])
          #[motive, brOkStore, brOkScalar, brOkCas, brUb, brInvalid, o]
        mkLambdaFVars #[o] recApp

    let mkCrossRootObs (translator : Expr) (invertMode : Bool := false)
        (shiftCase : Bool := false) : MetaM Expr := do
      withLocalDeclD `tb boolTy fun tb =>
        withLocalDeclD `idx natTy fun idx => do
          let tb' := if invertMode then mkApp (mkConst ``Bool.not) tb else tb
          let idx' := if shiftCase then mkApp2 (mkConst ``Nat.add) idx (mkNatLit 1) else idx
          let raw := mkApp2 (mkConst (lmNs ++ `lmAtomicObserve)) tb' idx'
          mkLambdaFVars #[tb, idx] (mkApp translator raw)

    let translateName := ns ++ `translateLmObs
    let _ ← addDef translateName (← MetaM.run' <| mkTranslateLmObs false false)
    let crossObsName := ns ++ `crossRootLmAtomicObs
    let _ ← addDef crossObsName (← MetaM.run' <| mkCrossRootObs (mkConst translateName) false false)
    let crossObsC := mkConst crossObsName

    let checkName := ns ++ `crossRootLmCheck
    let checkExpr := mkApp (mkConst (dsNs ++ `lmAuthorityCheck)) crossObsC
    addThm checkName (eqTrue checkExpr) reflTrue

    let fastObs ← MetaM.run' <| withLocalDeclD `tb boolTy fun tb =>
      withLocalDeclD `idx natTy fun idx =>
        mkLambdaFVars #[tb, idx] (mkApp (mkConst translateName)
          (mkApp3 (mkConst (lmNs ++ `lmAtomicObserveWith)) boolTrue tb idx))
    let fastObsName := ns ++ `crossRootLmObsFastPath
    let _ ← addDef fastObsName fastObs
    let fastCheckName := ns ++ `crossRootLmCheckFastPath
    addThm fastCheckName
      (eqTrue (mkApp (mkConst (dsNs ++ `lmAuthorityCheck)) (mkConst fastObsName))) reflTrue

    let traceObs ← MetaM.run' <| withLocalDeclD `tb boolTy fun tb =>
      mkLambdaFVars #[tb] (mkApp4 (mkConst ``List.map [.zero, .zero]) lmObsTy outcomeTy
        (mkConst translateName) (mkApp (mkConst (lmNs ++ `lmAtomicTrace)) tb))
    let traceObsName := ns ++ `crossRootLmTrace
    let _ ← addDef traceObsName traceObs
    let traceCheckName := ns ++ `crossRootLmTraceCheck
    addThm traceCheckName
      (eqTrue (mkApp (mkConst (dsNs ++ `lmTraceAuthorityCheck)) (mkConst traceObsName))) reflTrue
    let traceEqVal := mkApp2 (mkConst (dsNs ++ `lmTraceAuthorityCheck_sound))
      (mkConst traceObsName) (mkConst traceCheckName)
    let traceEqName := ns ++ `crossRootLmTraceEq
    addThm traceEqName (← MetaM.run' <| inferType traceEqVal) traceEqVal

    let frozenTraceObs ← MetaM.run' <| withLocalDeclD `tb boolTy fun tb =>
      mkLambdaFVars #[tb] (mkApp4 (mkConst ``List.map [.zero, .zero]) lmObsTy outcomeTy
        (mkConst translateName)
        (mkApp2 (mkConst (lmNs ++ `lmTagTrace)) (mkConst (lmNs ++ `CellTagMode.frozenChild)) tb))
    let frozenTraceObsName := ns ++ `crossRootLmFrozenTrace
    let _ ← addDef frozenTraceObsName frozenTraceObs
    let frozenTraceCheckName := ns ++ `crossRootLmFrozenTraceCheck
    addThm frozenTraceCheckName
      (eqTrue (mkApp (mkConst (dsNs ++ `lmFrozenTraceAuthorityCheck))
        (mkConst frozenTraceObsName))) reflTrue
    let frozenTraceEqVal := mkApp2 (mkConst (dsNs ++ `lmFrozenTraceAuthorityCheck_sound))
      (mkConst frozenTraceObsName) (mkConst frozenTraceCheckName)
    let frozenTraceEqName := ns ++ `crossRootLmFrozenTraceEq
    addThm frozenTraceEqName (← MetaM.run' <| inferType frozenTraceEqVal) frozenTraceEqVal

    let signedObs ← MetaM.run' <| withLocalDeclD `tb boolTy fun tb =>
      mkLambdaFVars #[tb] (mkApp4 (mkConst ``List.map [.zero, .zero]) lmObsTy outcomeTy
        (mkConst translateName) (mkApp (mkConst (lmNs ++ `lmSignedBoundaryObs)) tb))
    let signedObsName := ns ++ `crossRootLmSignedBoundary
    let _ ← addDef signedObsName signedObs
    let signedCheckName := ns ++ `crossRootLmSignedBoundaryCheck
    addThm signedCheckName
      (eqTrue (mkApp (mkConst (dsNs ++ `lmSignedBoundaryAuthorityCheck))
        (mkConst signedObsName))) reflTrue
    let signedEqVal := mkApp2 (mkConst (dsNs ++ `lmSignedBoundaryAuthorityCheck_sound))
      (mkConst signedObsName) (mkConst signedCheckName)
    let signedEqName := ns ++ `crossRootLmSignedBoundaryEq
    addThm signedEqName (← MetaM.run' <| inferType signedEqVal) signedEqVal

    let resTraceObs ← MetaM.run' <| withLocalDeclD `tb boolTy fun tb =>
      mkLambdaFVars #[tb] (mkApp4 (mkConst ``List.map [.zero, .zero]) lmObsTy outcomeTy
        (mkConst translateName)
        (mkApp2 (mkConst (lmNs ++ `lmTagTrace)) (mkConst (lmNs ++ `CellTagMode.reservedChild)) tb))
    let resTraceObsName := ns ++ `crossRootLmReservedTrace
    let _ ← addDef resTraceObsName resTraceObs
    let resTraceCheckName := ns ++ `crossRootLmReservedTraceCheck
    addThm resTraceCheckName
      (eqTrue (mkApp (mkConst (dsNs ++ `lmReservedTraceAuthorityCheck))
        (mkConst resTraceObsName))) reflTrue
    let resTraceEqVal := mkApp2 (mkConst (dsNs ++ `lmReservedTraceAuthorityCheck_sound))
      (mkConst resTraceObsName) (mkConst resTraceCheckName)
    let resTraceEqName := ns ++ `crossRootLmReservedTraceEq
    addThm resTraceEqName (← MetaM.run' <| inferType resTraceEqVal) resTraceEqVal

    let wireAt (mC : Expr) (idx : Nat) : Expr :=
      mkApp3 (mkConst (dsNs ++ `wireAgreesAt)) crossObsC mC (mkNatLit idx)
    let wireOkName := ns ++ `crossRootWireAgreesCell0
    addThm wireOkName (eqTrue (wireAt (mkConst (dsNs ++ `AtomicMemoryMode.basic)) 0)) reflTrue

    let contractName := ns ++ `closedAtomicDualContract
    let contractTy ← addDef contractName
      (mkApp2 (mkConst (dsNs ++ `atomicDualContractOfCheck)) crossObsC (mkConst checkName))
    unless contractTy.isConstOf (dsNs ++ `AtomicDualContract) do
      throwError "cross-root: {contractName} is not an AtomicDualContract"
    let contractC := mkConst contractName

    added := added ++
      #[translateName, crossObsName, checkName, fastObsName, fastCheckName, contractName,
        traceObsName, traceCheckName, traceEqName, frozenTraceObsName, frozenTraceCheckName,
        frozenTraceEqName, signedObsName, signedCheckName, signedEqName, resTraceObsName,
        resTraceCheckName, resTraceEqName, wireOkName]

    for projName in [`contract_agreement_zone_exact,
                     `contract_overflow_divergence,
                     `contract_readonly_alloc_divergence,
                     `contract_mode_sensitivity_joint,
                     `contract_mr_universal_laws,
                     `contract_cas_return_shape,
                     `contract_divergence_set_exact,
                     `contract_tcb_codec_bridge,
                     `contract_tcb_codec_divergence_exact,
                     `ep2_atomic_intrinsics_dual_authority_capstone] do
      let val := mkApp (mkConst (dsNs ++ projName)) contractC
      let ty ← MetaM.run' <| inferType val
      let outName := ns ++ projName
      addThm outName ty val
      added := added.push outName

    -- Instantiate ALL 6 3-way triangle theorems from `AtomicTrustedTriangleBundle`
    -- on `closedAtomicDualContract`.
    for (srcName, dstName) in
        [ (`triangle_trusted_eq_leanmiri_all_56, `closed_triangle_trusted_eq_leanmiri_all_56),
          (`triangle_3way_agreement_exact, `closed_triangle_3way_agreement_exact),
          (`triangle_agreement_24_cases, `closed_triangle_agreement_24_cases),
          (`triangle_3way_divergences_pinned, `closed_triangle_3way_divergences_pinned),
          (`triangle_tcb_codec_3way, `closed_triangle_tcb_codec_3way),
          (`ep2_atomic_trusted_triangle_capstone, `closed_ep2_atomic_trusted_triangle_capstone) ] do
      let val := mkApp (mkConst (tbNs ++ srcName)) contractC
      let ty ← MetaM.run' <| inferType val
      let outName := ns ++ dstName
      addThm outName ty val
      added := added.push outName

    -- =========================================================================
    -- §2.2: 3-Way `.rodata` ZST `&mut` Cross-Root Closure
    -- =========================================================================
    let lmRoObsTy := mkConst (lmRoNs ++ `LmRodataObs)
    let mrRoObsTy := mkConst (mrRoNs ++ `MrRodataObs)
    let mrRoCtor (i : Nat) : Expr :=
      match i with
      | 0 => mkConst (mrRoNs ++ `MrRodataObs.ok)
      | 1 => mkConst (mrRoNs ++ `MrRodataObs.ub)
      | 2 => mkConst (mrRoNs ++ `MrRodataObs.unsupported)
      | _ => mkConst (mrRoNs ++ `MrRodataObs.specPanic)
    let mrOk := mrRoCtor 0
    let mrUb := mrRoCtor 1
    let mrUns := mrRoCtor 2
    let mrPanic := mrRoCtor 3

    let mkTranslateLmRodataObs (forgeUbToOk : Bool := false) : MetaM Expr := do
      let motive := mkLambda `x .default lmRoObsTy mrRoObsTy
      let brUb := if forgeUbToOk then mrOk else mrUb
      withLocalDeclD `o lmRoObsTy fun o => do
        let recApp := mkAppN (mkConst (lmRoNs ++ `LmRodataObs.rec) [1])
          #[motive, mrOk, brUb, mrUns, mrPanic, o]
        mkLambdaFVars #[o] recApp

    let trRoName := ns ++ `translateLmRodataObs
    let _ ← addDef trRoName (← MetaM.run' <| mkTranslateLmRodataObs false)
    let trRoC := mkConst trRoName
    added := added.push trRoName

    -- Predicate constructors and constructive `mrRodataObsEq : MrRodataObs → MrRodataObs → Bool`
    -- via `MrRodataObs.rec [1]` (zero typeclass assumptions).
    let predNames := [`mrRodataIsOk, `mrRodataIsUb, `mrRodataIsUns, `mrRodataIsPanic]
    for i in [:4] do
      let pName := ns ++ predNames[i]!
      let pVal ← MetaM.run' <| withLocalDeclD `x mrRoObsTy fun x => do
        let motive := mkLambda `y .default mrRoObsTy boolTy
        let b0 := if i == 0 then boolTrue else boolFalse
        let b1 := if i == 1 then boolTrue else boolFalse
        let b2 := if i == 2 then boolTrue else boolFalse
        let b3 := if i == 3 then boolTrue else boolFalse
        mkLambdaFVars #[x]
          (mkAppN (mkConst (mrRoNs ++ `MrRodataObs.rec) [1]) #[motive, b0, b1, b2, b3, x])
      let _ ← addDef pName pVal
      added := added.push pName

    let mrObsEqName := ns ++ `mrRodataObsEq
    let mrObsEqVal ← MetaM.run' <| withLocalDeclD `a mrRoObsTy fun a =>
      withLocalDeclD `b mrRoObsTy fun b => do
        let motive := mkLambda `y .default mrRoObsTy boolTy
        let brs := predNames.toArray.map fun pn => mkApp (mkConst (ns ++ pn)) b
        let recApp := mkAppN (mkConst (mrRoNs ++ `MrRodataObs.rec) [1])
          #[motive, brs[0]!, brs[1]!, brs[2]!, brs[3]!, a]
        mkLambdaFVars #[a, b] recApp
    let _ ← addDef mrObsEqName mrObsEqVal
    let mrObsEqC := mkConst mrObsEqName
    added := added.push mrObsEqName

    -- Soundness: `∀ a b : MrRodataObs, mrRodataObsEq a b = true → a = b`.
    let mrObsEqSoundName := ns ++ `mrRodataObsEq_sound
    let (mrObsEqSoundTy, mrObsEqSoundPf) ← MetaM.run' <| do
      let mkImplEq (aExpr bExpr : Expr) : MetaM Expr :=
        withLocalDeclD `h (eqTrue (mkApp2 mrObsEqC aExpr bExpr)) fun h =>
          mkForallFVars #[h] (mkApp3 (mkConst ``Eq [1]) mrRoObsTy aExpr bExpr)
      let motiveA ← withLocalDeclD `a mrRoObsTy fun a =>
        withLocalDeclD `b mrRoObsTy fun b => do
          let body ← mkImplEq a b
          mkLambdaFVars #[a] (← mkForallFVars #[b] body)
      let mut outerBranches : Array Expr := #[]
      for i in [:4] do
        let ca := mrRoCtor i
        let motiveB ← withLocalDeclD `b mrRoObsTy fun b => do
          mkLambdaFVars #[b] (← mkImplEq ca b)
        let mut innerBranches : Array Expr := #[]
        for j in [:4] do
          let cb := mrRoCtor j
          let br ← withLocalDeclD `h (eqTrue (mkApp2 mrObsEqC ca cb)) fun h => do
            let pf :=
              if i == j then
                mkApp2 (mkConst ``Eq.refl [1]) mrRoObsTy ca
              else
                let abs := mkApp (mkConst ``Bool.false_ne_true) h
                mkApp2 (mkConst ``False.elim [0])
                  (mkApp3 (mkConst ``Eq [1]) mrRoObsTy ca cb) abs
            mkLambdaFVars #[h] pf
          innerBranches := innerBranches.push br
        let outerBr ← withLocalDeclD `b mrRoObsTy fun b => do
          mkLambdaFVars #[b]
            (mkAppN (mkConst (mrRoNs ++ `MrRodataObs.rec) [0])
              #[motiveB, innerBranches[0]!, innerBranches[1]!, innerBranches[2]!,
                innerBranches[3]!, b])
        outerBranches := outerBranches.push outerBr
      withLocalDeclD `a mrRoObsTy fun a =>
        withLocalDeclD `b mrRoObsTy fun b => do
          let pf ← mkLambdaFVars #[a]
            (mkAppN (mkConst (mrRoNs ++ `MrRodataObs.rec) [0])
              #[motiveA, outerBranches[0]!, outerBranches[1]!, outerBranches[2]!,
                outerBranches[3]!, a])
          let ty ← mkForallFVars #[a, b] (← mkImplEq a b)
          pure (ty, pf)
    addThm mrObsEqSoundName mrObsEqSoundTy mrObsEqSoundPf
    added := added.push mrObsEqSoundName

    -- Constructive boolean conjunction projections via `Bool.rec [0]`.
    let projLName := ns ++ `boolAndProjL
    let projRName := ns ++ `boolAndProjR
    let (projLTy, projLPf) ← MetaM.run' <| do
      let ty ← withLocalDeclD `a boolTy fun a => withLocalDeclD `b boolTy fun b =>
        withLocalDeclD `h (eqTrue (mkApp2 (mkConst ``Bool.and) a b)) fun h =>
          mkForallFVars #[a, b, h] (eqTrue a)
      let pf ← withLocalDeclD `a boolTy fun a => withLocalDeclD `b boolTy fun b => do
        let motive ← withLocalDeclD `x boolTy fun x =>
          withLocalDeclD `h (eqTrue (mkApp2 (mkConst ``Bool.and) x b)) fun h => do
            mkLambdaFVars #[x] (← mkForallFVars #[h] (eqTrue x))
        let brFalse ← withLocalDeclD `h (eqTrue (mkApp2 (mkConst ``Bool.and) boolFalse b)) fun h =>
          mkLambdaFVars #[h]
            (mkApp2 (mkConst ``False.elim [0]) (eqTrue boolFalse)
              (mkApp (mkConst ``Bool.false_ne_true) h))
        let brTrue ← withLocalDeclD `h (eqTrue (mkApp2 (mkConst ``Bool.and) boolTrue b)) fun h =>
          mkLambdaFVars #[h] reflTrue
        mkLambdaFVars #[a, b] (mkApp4 (mkConst ``Bool.rec [0]) motive brFalse brTrue a)
      pure (ty, pf)
    addThm projLName projLTy projLPf
    let (projRTy, projRPf) ← MetaM.run' <| do
      let ty ← withLocalDeclD `a boolTy fun a => withLocalDeclD `b boolTy fun b =>
        withLocalDeclD `h (eqTrue (mkApp2 (mkConst ``Bool.and) a b)) fun h =>
          mkForallFVars #[a, b, h] (eqTrue b)
      let pf ← withLocalDeclD `a boolTy fun a => withLocalDeclD `b boolTy fun b => do
        let motive ← withLocalDeclD `x boolTy fun x =>
          withLocalDeclD `h (eqTrue (mkApp2 (mkConst ``Bool.and) x b)) fun h => do
            mkLambdaFVars #[x] (← mkForallFVars #[h] (eqTrue b))
        let brFalse ← withLocalDeclD `h (eqTrue (mkApp2 (mkConst ``Bool.and) boolFalse b)) fun h =>
          mkLambdaFVars #[h]
            (mkApp2 (mkConst ``False.elim [0]) (eqTrue b)
              (mkApp (mkConst ``Bool.false_ne_true) h))
        let brTrue ← withLocalDeclD `h (eqTrue (mkApp2 (mkConst ``Bool.and) boolTrue b)) fun h =>
          mkLambdaFVars #[h] h
        mkLambdaFVars #[a, b] (mkApp4 (mkConst ``Bool.rec [0]) motive brFalse brTrue a)
      pure (ty, pf)
    addThm projRName projRTy projRPf
    added := added ++ #[projLName, projRName]

    -- Helper: build right-nested `Bool.and` and a proof-peeling continuation returning
    -- `[h₀, ..., hₙ₋₁]` with zero re-evaluation.
    let rec buildConj (xs : List Expr) : Expr × (Expr → Array Expr) :=
      match xs with
      | [] => (boolTrue, fun _ => #[])
      | [x] => (x, fun h => #[h])
      | x :: rest =>
        let (rExpr, rPeel) := buildConj rest
        let conj := mkApp2 (mkConst ``Bool.and) x rExpr
        let peel (h : Expr) : Array Expr :=
          let hL := mkApp3 (mkConst projLName) x rExpr h
          let hR := mkApp3 (mkConst projRName) x rExpr h
          #[hL] ++ rPeel hR
        (conj, peel)

    -- Helper: prove `∀ idx : Nat, LT.lt idx 14 → P idx` by 14-step `Nat.rec [0]` plus
    -- `Nat.le_of_succ_le_succ` / `Nat.not_succ_le_zero`.
    let lt14 (e : Expr) : Expr :=
      mkApp4 (mkConst ``LT.lt [0]) natTy (mkConst ``instLTNat) e (mkNatLit 14)
    let rec natSuccs : Nat → Expr → Expr
      | 0, e => e
      | k + 1, e => mkApp (mkConst ``Nat.succ) (natSuccs k e)
    let proveForAllLt14 (mkP : Expr → MetaM Expr) (pfs : Array Expr) : MetaM Expr := do
      let rec go (k : Nat) (wrap : Expr → Expr) : MetaM Expr := do
        if k == 14 then
          withLocalDeclD `n natTy fun n => do
            let wn := wrap n
            withLocalDeclD `h (lt14 wn) fun h => do
              let mut cur := h
              for i in [:14] do
                let nArg := natSuccs (14 - i) n
                let mArg := mkNatLit (13 - i)
                cur := mkApp3 (mkConst ``Nat.le_of_succ_le_succ) nArg mArg cur
              let bot := mkApp2 (mkConst ``Nat.not_succ_le_zero) n cur
              let elim := mkApp2 (mkConst ``False.elim [0]) (← mkP wn) bot
              mkLambdaFVars #[n, h] elim
        else
          let motive ← withLocalDeclD `m natTy fun m => do
            let wm := wrap m
            let body ← withLocalDeclD `h (lt14 wm) fun h => do
              mkForallFVars #[h] (← mkP wm)
            mkLambdaFVars #[m] body
          let zeroBr ← withLocalDeclD `h (lt14 (wrap (mkConst ``Nat.zero))) fun h =>
            mkLambdaFVars #[h] (pfs[k]!)
          let tail ← go (k + 1) (fun y => wrap (mkApp (mkConst ``Nat.succ) y))
          let succBr ← withLocalDeclD `m natTy fun m => do
            let wm := wrap m
            let ihTy ← withLocalDeclD `h (lt14 wm) fun h => do
              mkForallFVars #[h] (← mkP wm)
            withLocalDeclD `_ih ihTy fun _ih =>
              mkLambdaFVars #[m, _ih] (mkApp tail m)
          withLocalDeclD `x natTy fun x =>
            mkLambdaFVars #[x] (mkAppN (mkConst ``Nat.rec [0]) #[motive, zeroBr, succBr, x])
      go 0 id

    -- Cross-root `.rodata` observers (`crossRootLmRodataObsU` and source `crossRootLmRodataObs`).
    let mkCrossRoObs (tr lmFn : Expr) : MetaM Expr :=
      withLocalDeclD `tb boolTy fun tb => withLocalDeclD `idx natTy fun idx =>
        mkLambdaFVars #[tb, idx] (mkApp tr (mkApp2 lmFn tb idx))
    let roObsUName := ns ++ `crossRootLmRodataObsU
    let _ ← addDef roObsUName
      (← MetaM.run' <| mkCrossRoObs trRoC (mkConst (lmRoNs ++ `lmRodataObserveU)))
    let roObsName := ns ++ `crossRootLmRodataObs
    let _ ← addDef roObsName
      (← MetaM.run' <| mkCrossRoObs trRoC (mkConst (lmRoNs ++ `lmRodataObserve)))
    let roObsUC := mkConst roObsUName
    let roObsC := mkConst roObsName
    added := added ++ #[roObsUName, roObsName]

    let obsTy := mkForall `tb .default boolTy (mkForall `idx .default natTy mrRoObsTy)
    let mrTv06 := mkConst (mrRoNs ++ `trustedV06RodataObserve)
    let mrTv08 := mkConst (mrRoNs ++ `trustedV08RodataObserve)
    let mrRoObs := mkConst (mrRoNs ++ `mrRodataObserve)
    let lmTv06 := mkConst (lmRoNs ++ `trustedV06RodataObserve)
    let lmTv08 := mkConst (lmRoNs ++ `trustedV08RodataObserve)

    -- 1. `rodataLmEqTrustedV06Check`: checks `obs false k == trustedV06 k ∧ obs true k == trustedV06 k`
    -- across all 14 cases (`0..13`), evaluating `lmRodataObserveU` exactly ONCE per `(tb, k)`!
    let mkRoLmEqTv06Elems (obs : Expr) : List Expr :=
      (List.range 14).map fun k =>
        let kLit := mkNatLit k
        let lhs0 := mkApp2 mrObsEqC (mkApp2 obs boolFalse kLit) (mkApp mrTv06 kLit)
        let lhs1 := mkApp2 mrObsEqC (mkApp2 obs boolTrue kLit) (mkApp mrTv06 kLit)
        mkApp2 (mkConst ``Bool.and) lhs0 lhs1
    let roLmTv06ChkName := ns ++ `rodataLmEqTrustedV06Check
    let _ ← addDef roLmTv06ChkName (← MetaM.run' <| withLocalDeclD `obs obsTy fun obs =>
      mkLambdaFVars #[obs] (buildConj (mkRoLmEqTv06Elems obs)).1)
    let roLmTv06ChkC := mkConst roLmTv06ChkName
    let roLmTv06UName := ns ++ `rodataLmEqTrustedV06CheckU
    addThm roLmTv06UName (eqTrue (mkApp roLmTv06ChkC roObsUC)) reflTrue
    let roLmTv06SrcName := ns ++ `rodataLmEqTrustedV06CheckSrc
    let lmRoSrcTy ← MetaM.run' <| inferType (mkConst (lmRoNs ++ `lmRodataObserve))
    let roLmTv06F ← MetaM.run' <| withLocalDeclD `g lmRoSrcTy fun g => do
      mkLambdaFVars #[g] (mkApp roLmTv06ChkC (← mkCrossRoObs trRoC g))
    let roLmTv06Congr := mkApp6 (mkConst ``congrArg [1, 1]) lmRoSrcTy boolTy
      (mkConst (lmRoNs ++ `lmRodataObserve)) (mkConst (lmRoNs ++ `lmRodataObserveU))
      roLmTv06F (mkConst (lmRoNs ++ `lmRodataObserveU.eq_src))
    let roLmTv06SrcPf := mkApp6 (mkConst ``Eq.trans [1]) boolTy
      (mkApp roLmTv06ChkC roObsC) (mkApp roLmTv06ChkC roObsUC) boolTrue
      roLmTv06Congr (mkConst roLmTv06UName)
    addThm roLmTv06SrcName (eqTrue (mkApp roLmTv06ChkC roObsC)) roLmTv06SrcPf
    added := added ++ #[roLmTv06ChkName, roLmTv06UName, roLmTv06SrcName]

    -- 2. `rodataTrustedV06EqV08Check`: `trustedV06RodataObserve k == trustedV08RodataObserve k` (0..13).
    let roTv06Eq08Elems : List Expr :=
      (List.range 14).map fun k =>
        let kLit := mkNatLit k
        mkApp2 mrObsEqC (mkApp mrTv06 kLit) (mkApp mrTv08 kLit)
    let (roTv06Eq08Body, roTv06Eq08Peel) := buildConj roTv06Eq08Elems
    let roTv06Eq08Name := ns ++ `rodataTrustedV06EqV08Check
    let _ ← addDef roTv06Eq08Name roTv06Eq08Body
    let roTv06Eq08Thm := ns ++ `rodataTrustedV06EqV08CheckTrue
    addThm roTv06Eq08Thm (eqTrue (mkConst roTv06Eq08Name)) reflTrue
    added := added ++ #[roTv06Eq08Name, roTv06Eq08Thm]

    -- 3. `rodataMrTbVsTrustedCheck`: `trustedV06 k == mrRodataObserve true k` for `k ≠ 11`,
    -- and `(trustedV06 11 == .ub) && (mrRodataObserve true 11 == .ok)`.
    let roMrTbElems : List Expr :=
      (List.range 14).map fun k =>
        let kLit := mkNatLit k
        if k == 11 then
          mkApp2 (mkConst ``Bool.and)
            (mkApp2 mrObsEqC (mkApp mrTv06 kLit) mrUb)
            (mkApp2 mrObsEqC (mkApp2 mrRoObs boolTrue kLit) mrOk)
        else
          mkApp2 mrObsEqC (mkApp mrTv06 kLit) (mkApp2 mrRoObs boolTrue kLit)
    let (roMrTbBody, roMrTbPeel) := buildConj roMrTbElems
    let roMrTbName := ns ++ `rodataMrTbVsTrustedCheck
    let _ ← addDef roMrTbName roMrTbBody
    let roMrTbThm := ns ++ `rodataMrTbVsTrustedCheckTrue
    addThm roMrTbThm (eqTrue (mkConst roMrTbName)) reflTrue
    added := added ++ #[roMrTbName, roMrTbThm]

    -- 4. `rodataMrBasicVsTrustedCheck`: `trustedV06 k == mrRodataObserve false k` for `k ∈ 0..8, 12`,
    -- and `(trustedV06 k == .ub) && (mrRodataObserve false k == .ok)` for `k ∈ {9, 10, 11, 13}`.
    let isBasicDiv (k : Nat) : Bool := k == 9 || k == 10 || k == 11 || k == 13
    let roMrBasicElems : List Expr :=
      (List.range 14).map fun k =>
        let kLit := mkNatLit k
        if isBasicDiv k then
          mkApp2 (mkConst ``Bool.and)
            (mkApp2 mrObsEqC (mkApp mrTv06 kLit) mrUb)
            (mkApp2 mrObsEqC (mkApp2 mrRoObs boolFalse kLit) mrOk)
        else
          mkApp2 mrObsEqC (mkApp mrTv06 kLit) (mkApp2 mrRoObs boolFalse kLit)
    let (roMrBasicBody, roMrBasicPeel) := buildConj roMrBasicElems
    let roMrBasicName := ns ++ `rodataMrBasicVsTrustedCheck
    let _ ← addDef roMrBasicName roMrBasicBody
    let roMrBasicThm := ns ++ `rodataMrBasicVsTrustedCheckTrue
    addThm roMrBasicThm (eqTrue (mkConst roMrBasicName)) reflTrue
    added := added ++ #[roMrBasicName, roMrBasicThm]

    -- 5. `rodataLmTrustedEqMrTrustedCheck`: both roots' `trustedV06RodataObserve` and
    -- `trustedV08RodataObserve` agree 14/14 (`0..13`).
    let roLmTvMrTvElems : List Expr :=
      (List.range 14).map fun k =>
        let kLit := mkNatLit k
        mkApp2 (mkConst ``Bool.and)
          (mkApp2 mrObsEqC (mkApp trRoC (mkApp lmTv06 kLit)) (mkApp mrTv06 kLit))
          (mkApp2 mrObsEqC (mkApp trRoC (mkApp lmTv08 kLit)) (mkApp mrTv08 kLit))
    let (roLmTvMrTvBody, roLmTvMrTvPeel) := buildConj roLmTvMrTvElems
    let roLmTvMrTvName := ns ++ `rodataLmTrustedEqMrTrustedCheck
    let _ ← addDef roLmTvMrTvName roLmTvMrTvBody
    let roLmTvMrTvThm := ns ++ `rodataLmTrustedEqMrTrustedCheckTrue
    addThm roLmTvMrTvThm (eqTrue (mkConst roLmTvMrTvName)) reflTrue
    added := added ++ #[roLmTvMrTvName, roLmTvMrTvThm]

    -- 6. Naive all-14 MR agreement predicate (used in negative controls to prove `Bool.false`
    -- on both `true` [Case 11] and `false` [Cases 9, 10, 11, 13]).
    let mkRoAll14MrElems (tb : Expr) (obs : Expr) : List Expr :=
      (List.range 14).map fun k =>
        let kLit := mkNatLit k
        mkApp2 mrObsEqC (mkApp2 obs tb kLit) (mkApp2 mrRoObs tb kLit)
    let roAll14MrChkName := ns ++ `rodataAll14EqMrCheck
    let _ ← addDef roAll14MrChkName (← MetaM.run' <| withLocalDeclD `tb boolTy fun tb =>
      withLocalDeclD `obs obsTy fun obs =>
        mkLambdaFVars #[tb, obs] (buildConj (mkRoAll14MrElems tb obs)).1)
    let roAll14MrChkC := mkConst roAll14MrChkName
    added := added.push roAll14MrChkName

    -- Peel the 14-element boolean checks into per-case `Eq` proofs with ZERO extra reductions.
    let (_, roLmTv06Peel) := buildConj (mkRoLmEqTv06Elems roObsC)
    let roLmPairPfs := roLmTv06Peel (mkConst roLmTv06SrcName)
    let tv06Eq08Pfs := roTv06Eq08Peel (mkConst roTv06Eq08Thm)
    let mrTbPfs := roMrTbPeel (mkConst roMrTbThm)
    let mrBasicPfs := roMrBasicPeel (mkConst roMrBasicThm)
    let lmTvMrTvPairPfs := roLmTvMrTvPeel (mkConst roLmTvMrTvThm)

    let mut lmEqV06Basic : Array Expr := #[]
    let mut lmEqV06Tb : Array Expr := #[]
    let mut lmEqV08Basic : Array Expr := #[]
    let mut lmEqV08Tb : Array Expr := #[]
    for k in [:14] do
      let kLit := mkNatLit k
      let obs0 := mkApp2 roObsC boolFalse kLit
      let obs1 := mkApp2 roObsC boolTrue kLit
      let t6 := mkApp mrTv06 kLit
      let t8 := mkApp mrTv08 kLit
      let e0 := mkApp2 mrObsEqC obs0 t6
      let e1 := mkApp2 mrObsEqC obs1 t6
      let hPair := roLmPairPfs[k]!
      let h0 := mkApp3 (mkConst mrObsEqSoundName) obs0 t6 (mkApp3 (mkConst projLName) e0 e1 hPair)
      let h1 := mkApp3 (mkConst mrObsEqSoundName) obs1 t6 (mkApp3 (mkConst projRName) e0 e1 hPair)
      let h68 := mkApp3 (mkConst mrObsEqSoundName) t6 t8 (tv06Eq08Pfs[k]!)
      lmEqV06Basic := lmEqV06Basic.push h0
      lmEqV06Tb := lmEqV06Tb.push h1
      lmEqV08Basic := lmEqV08Basic.push (mkApp6 (mkConst ``Eq.trans [1]) mrRoObsTy obs0 t6 t8 h0 h68)
      lmEqV08Tb := lmEqV08Tb.push (mkApp6 (mkConst ``Eq.trans [1]) mrRoObsTy obs1 t6 t8 h1 h68)

    -- Closed theorem A: `∀ (tb : Bool) (idx : Nat), idx < 14 →
    --   crossRootLmRodataObs tb idx = trustedV06RodataObserve idx ∧
    --   crossRootLmRodataObs tb idx = trustedV08RodataObserve idx`.
    let closedRoEqTrustedName := ns ++ `closed_rodata_lm_eq_trusted_v06_v08
    let (closedRoEqTrustedTy, closedRoEqTrustedPf) ← MetaM.run' <| do
      let mkProp (tbExpr idxExpr : Expr) : Expr :=
        mkApp2 (mkConst ``And)
          (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsC tbExpr idxExpr) (mkApp mrTv06 idxExpr))
          (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsC tbExpr idxExpr) (mkApp mrTv08 idxExpr))
      let pfsFalse := (Array.range 14).map fun k =>
        let kLit := mkNatLit k
        let obs0 := mkApp2 roObsC boolFalse kLit
        mkApp4 (mkConst ``And.intro)
          (mkApp3 (mkConst ``Eq [1]) mrRoObsTy obs0 (mkApp mrTv06 kLit))
          (mkApp3 (mkConst ``Eq [1]) mrRoObsTy obs0 (mkApp mrTv08 kLit))
          lmEqV06Basic[k]! lmEqV08Basic[k]!
      let pfsTrue := (Array.range 14).map fun k =>
        let kLit := mkNatLit k
        let obs1 := mkApp2 roObsC boolTrue kLit
        mkApp4 (mkConst ``And.intro)
          (mkApp3 (mkConst ``Eq [1]) mrRoObsTy obs1 (mkApp mrTv06 kLit))
          (mkApp3 (mkConst ``Eq [1]) mrRoObsTy obs1 (mkApp mrTv08 kLit))
          lmEqV06Tb[k]! lmEqV08Tb[k]!
      let pfFalse ← proveForAllLt14 (fun idx => pure (mkProp boolFalse idx)) pfsFalse
      let pfTrue ← proveForAllLt14 (fun idx => pure (mkProp boolTrue idx)) pfsTrue
      let motive ← withLocalDeclD `tb boolTy fun tb =>
        withLocalDeclD `idx natTy fun idx =>
          withLocalDeclD `h (lt14 idx) fun h => do
            mkLambdaFVars #[tb] (← mkForallFVars #[idx, h] (mkProp tb idx))
      let pf ← withLocalDeclD `tb boolTy fun tb =>
        mkLambdaFVars #[tb] (mkApp4 (mkConst ``Bool.rec [0]) motive pfFalse pfTrue tb)
      let ty ← withLocalDeclD `tb boolTy fun tb =>
        withLocalDeclD `idx natTy fun idx =>
          withLocalDeclD `h (lt14 idx) fun h =>
            mkForallFVars #[tb, idx, h] (mkProp tb idx)
      pure (ty, pf)
    addThm closedRoEqTrustedName closedRoEqTrustedTy closedRoEqTrustedPf
    added := added.push closedRoEqTrustedName

    -- Closed theorem B: `∀ idx : Nat, idx < 14 → idx ≠ 11 → crossRootLmRodataObs true idx = mrRodataObserve true idx`.
    let closedRoTbNon11Name := ns ++ `closed_rodata_lm_eq_mr_tb_non11
    let mkNe11Prop (idxExpr : Expr) : MetaM Expr :=
      withLocalDeclD `heq (mkApp3 (mkConst ``Eq [1]) natTy idxExpr (mkNatLit 11)) fun heq => do
        let hNeTy ← mkForallFVars #[heq] (mkConst ``False)
        withLocalDeclD `hne hNeTy fun hne =>
          mkForallFVars #[hne]
            (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsC boolTrue idxExpr)
              (mkApp2 mrRoObs boolTrue idxExpr))
    let (closedRoTbNon11Ty, closedRoTbNon11Pf) ← MetaM.run' <| do
      let mut pfs : Array Expr := #[]
      for k in [:14] do
        let kLit := mkNatLit k
        let br ← withLocalDeclD `heq (mkApp3 (mkConst ``Eq [1]) natTy kLit (mkNatLit 11)) fun heq => do
          let hNeTy ← mkForallFVars #[heq] (mkConst ``False)
          withLocalDeclD `hne hNeTy fun hne => do
            if k == 11 then
              let bot := mkApp hne (mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit 11))
              mkLambdaFVars #[hne] (mkApp2 (mkConst ``False.elim [0])
                (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsC boolTrue kLit)
                  (mkApp2 mrRoObs boolTrue kLit)) bot)
            else
              let h6mr := mkApp3 (mkConst mrObsEqSoundName)
                (mkApp mrTv06 kLit) (mkApp2 mrRoObs boolTrue kLit) (mrTbPfs[k]!)
              let pf := mkApp6 (mkConst ``Eq.trans [1]) mrRoObsTy
                (mkApp2 roObsC boolTrue kLit) (mkApp mrTv06 kLit) (mkApp2 mrRoObs boolTrue kLit)
                lmEqV06Tb[k]! h6mr
              mkLambdaFVars #[hne] pf
        pfs := pfs.push br
      let pf ← proveForAllLt14 mkNe11Prop pfs
      let ty ← withLocalDeclD `idx natTy fun idx =>
        withLocalDeclD `h (lt14 idx) fun h => do
          mkForallFVars #[idx, h] (← mkNe11Prop idx)
      pure (ty, pf)
    addThm closedRoTbNon11Name closedRoTbNon11Ty closedRoTbNon11Pf
    added := added.push closedRoTbNon11Name

    -- Closed theorem C: Case 11 TB divergence (`crossRootLmRodataObs true 11 = .ub ∧ mrRodataObserve true 11 = .ok ∧ ...`).
    let closedRoCase11DivName := ns ++ `closed_rodata_case11_tb_divergence
    let k11 := mkNatLit 11
    let e11A := mkApp2 mrObsEqC (mkApp mrTv06 k11) mrUb
    let e11B := mkApp2 mrObsEqC (mkApp2 mrRoObs boolTrue k11) mrOk
    let hT06_11_ub := mkApp3 (mkConst mrObsEqSoundName) (mkApp mrTv06 k11) mrUb
      (mkApp3 (mkConst projLName) e11A e11B (mrTbPfs[11]!))
    let hMrTb_11_ok := mkApp3 (mkConst mrObsEqSoundName) (mkApp2 mrRoObs boolTrue k11) mrOk
      (mkApp3 (mkConst projRName) e11A e11B (mrTbPfs[11]!))
    let hLmTb_11_ub := mkApp6 (mkConst ``Eq.trans [1]) mrRoObsTy
      (mkApp2 roObsC boolTrue k11) (mkApp mrTv06 k11) mrUb lmEqV06Tb[11]! hT06_11_ub
    let hT06_eq_08_11 := mkApp3 (mkConst mrObsEqSoundName) (mkApp mrTv06 k11) (mkApp mrTv08 k11)
      (tv06Eq08Pfs[11]!)
    let hT08_11_ub := mkApp6 (mkConst ``Eq.trans [1]) mrRoObsTy
      (mkApp mrTv08 k11) (mkApp mrTv06 k11) mrUb
      (mkApp4 (mkConst ``Eq.symm [1]) mrRoObsTy (mkApp mrTv06 k11) (mkApp mrTv08 k11) hT06_eq_08_11)
      hT06_11_ub
    let mkAndIntro4 (pa pb pc pd : Expr) : CoreM Expr := MetaM.run' do
      let ta ← inferType pa
      let tb ← inferType pb
      let tc ← inferType pc
      let td ← inferType pd
      let cd := mkApp4 (mkConst ``And.intro) tc td pc pd
      let bcd := mkApp4 (mkConst ``And.intro) tb (mkApp2 (mkConst ``And) tc td) pb cd
      pure (mkApp4 (mkConst ``And.intro) ta
        (mkApp2 (mkConst ``And) tb (mkApp2 (mkConst ``And) tc td)) pa bcd)
    let case11DivPf ← mkAndIntro4 hLmTb_11_ub hMrTb_11_ok hT06_11_ub hT08_11_ub
    addThm closedRoCase11DivName (← MetaM.run' <| inferType case11DivPf) case11DivPf
    added := added.push closedRoCase11DivName

    -- Closed theorem D: `BasicMemory` 10 agreeing cells (`0..8, 12`) + 4 exact divergences (`9, 10, 11, 13`).
    let closedRoBasicDivName := ns ++ `closed_rodata_basic_divergences_pinned
    let mkNeq (idxExpr : Expr) (n : Nat) : MetaM Expr :=
      withLocalDeclD `e (mkApp3 (mkConst ``Eq [1]) natTy idxExpr (mkNatLit n)) fun e =>
        mkForallFVars #[e] (mkConst ``False)
    let mkBasicAgreeProp (idxExpr : Expr) : MetaM Expr := do
      withLocalDeclD `h9 (← mkNeq idxExpr 9) fun h9 => do
        withLocalDeclD `h10 (← mkNeq idxExpr 10) fun h10 => do
          withLocalDeclD `h11 (← mkNeq idxExpr 11) fun h11 => do
            withLocalDeclD `h13 (← mkNeq idxExpr 13) fun h13 =>
              mkForallFVars #[h9, h10, h11, h13]
                (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsC boolFalse idxExpr)
                  (mkApp2 mrRoObs boolFalse idxExpr))
    let basicAgreePf ← MetaM.run' <| do
      let mut pfs : Array Expr := #[]
      for k in [:14] do
        let kLit := mkNatLit k
        let goal := mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsC boolFalse kLit)
          (mkApp2 mrRoObs boolFalse kLit)
        let br ← withLocalDeclD `h9 (← mkNeq kLit 9) fun h9 => do
          withLocalDeclD `h10 (← mkNeq kLit 10) fun h10 => do
          withLocalDeclD `h11 (← mkNeq kLit 11) fun h11 => do
          withLocalDeclD `h13 (← mkNeq kLit 13) fun h13 => do
            let body :=
              if k == 9 then
                mkApp2 (mkConst ``False.elim [0]) goal
                  (mkApp h9 (mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit 9)))
              else if k == 10 then
                mkApp2 (mkConst ``False.elim [0]) goal
                  (mkApp h10 (mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit 10)))
              else if k == 11 then
                mkApp2 (mkConst ``False.elim [0]) goal
                  (mkApp h11 (mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit 11)))
              else if k == 13 then
                mkApp2 (mkConst ``False.elim [0]) goal
                  (mkApp h13 (mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit 13)))
              else
                let h6mr := mkApp3 (mkConst mrObsEqSoundName)
                  (mkApp mrTv06 kLit) (mkApp2 mrRoObs boolFalse kLit) (mrBasicPfs[k]!)
                mkApp6 (mkConst ``Eq.trans [1]) mrRoObsTy
                  (mkApp2 roObsC boolFalse kLit) (mkApp mrTv06 kLit)
                  (mkApp2 mrRoObs boolFalse kLit) lmEqV06Basic[k]! h6mr
            mkLambdaFVars #[h9, h10, h11, h13] body
        pfs := pfs.push br
      proveForAllLt14 mkBasicAgreeProp pfs
    let mkBasicDivPair (k : Nat) : CoreM Expr := MetaM.run' do
      let kLit := mkNatLit k
      let eA := mkApp2 mrObsEqC (mkApp mrTv06 kLit) mrUb
      let eB := mkApp2 mrObsEqC (mkApp2 mrRoObs boolFalse kLit) mrOk
      let hT_ub := mkApp3 (mkConst mrObsEqSoundName) (mkApp mrTv06 kLit) mrUb
        (mkApp3 (mkConst projLName) eA eB (mrBasicPfs[k]!))
      let hMr_ok := mkApp3 (mkConst mrObsEqSoundName) (mkApp2 mrRoObs boolFalse kLit) mrOk
        (mkApp3 (mkConst projRName) eA eB (mrBasicPfs[k]!))
      let hLm_ub := mkApp6 (mkConst ``Eq.trans [1]) mrRoObsTy
        (mkApp2 roObsC boolFalse kLit) (mkApp mrTv06 kLit) mrUb lmEqV06Basic[k]! hT_ub
      pure (mkApp4 (mkConst ``And.intro)
        (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsC boolFalse kLit) mrUb)
        (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 mrRoObs boolFalse kLit) mrOk)
        hLm_ub hMr_ok)
    let div9 ← mkBasicDivPair 9
    let div10 ← mkBasicDivPair 10
    let div11 ← mkBasicDivPair 11
    let div13 ← mkBasicDivPair 13
    let basicDivPf ← MetaM.run' do
      let mkPair (p q : Expr) : MetaM Expr := do
        pure (mkApp4 (mkConst ``And.intro) (← inferType p) (← inferType q) p q)
      let p11_13 ← mkPair div11 div13
      let p10_13 ← mkPair div10 p11_13
      let p9_13 ← mkPair div9 p10_13
      mkPair basicAgreePf p9_13
    addThm closedRoBasicDivName (← MetaM.run' <| inferType basicDivPf) basicDivPf
    added := added.push closedRoBasicDivName

    -- Closed theorem E: both roots' Trusted V06/V08 `.rodata` observers agree 14/14 (`0..13`).
    let closedRoLmTvEqMrTvName := ns ++ `closed_rodata_lm_trusted_eq_mr_trusted
    let lmTvMrTvProp (idxExpr : Expr) : Expr :=
      mkApp2 (mkConst ``And)
        (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp trRoC (mkApp lmTv06 idxExpr)) (mkApp mrTv06 idxExpr))
        (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp trRoC (mkApp lmTv08 idxExpr)) (mkApp mrTv08 idxExpr))
    let (closedRoLmTvEqMrTvTy, closedRoLmTvEqMrTvPf) ← MetaM.run' <| do
      let mut pfs : Array Expr := #[]
      for k in [:14] do
        let kLit := mkNatLit k
        let a := mkApp trRoC (mkApp lmTv06 kLit)
        let b := mkApp mrTv06 kLit
        let c := mkApp trRoC (mkApp lmTv08 kLit)
        let d := mkApp mrTv08 kLit
        let eA := mkApp2 mrObsEqC a b
        let eB := mkApp2 mrObsEqC c d
        let hPair := lmTvMrTvPairPfs[k]!
        let h6 := mkApp3 (mkConst mrObsEqSoundName) a b (mkApp3 (mkConst projLName) eA eB hPair)
        let h8 := mkApp3 (mkConst mrObsEqSoundName) c d (mkApp3 (mkConst projRName) eA eB hPair)
        pfs := pfs.push (mkApp4 (mkConst ``And.intro)
          (mkApp3 (mkConst ``Eq [1]) mrRoObsTy a b)
          (mkApp3 (mkConst ``Eq [1]) mrRoObsTy c d) h6 h8)
      let pf ← proveForAllLt14 (fun idx => pure (lmTvMrTvProp idx)) pfs
      let ty ← withLocalDeclD `idx natTy fun idx =>
        withLocalDeclD `h (lt14 idx) fun h =>
          mkForallFVars #[idx, h] (lmTvMrTvProp idx)
      pure (ty, pf)
    addThm closedRoLmTvEqMrTvName closedRoLmTvEqMrTvTy closedRoLmTvEqMrTvPf
    added := added.push closedRoLmTvEqMrTvName

    -- Closed theorem F: Case 11 `FnEntry` 3-way `.ub` agreement across LM, MR `MachTB`, V06, V08
    -- (transported from `lmRodataCase11FnEntryRetagU` along `lmRodataCase11FnEntryRetagU.eq_src`).
    let closedFnEntryName := ns ++ `closed_rodata_case11_fnEntry_3way_ub
    let fnEntrySrc := mkConst (lmRoNs ++ `lmRodataCase11FnEntryRetag)
    let fnEntryU := mkConst (lmRoNs ++ `lmRodataCase11FnEntryRetagU)
    let fnEntryEqSrc := mkConst (lmRoNs ++ `lmRodataCase11FnEntryRetagU.eq_src)
    let fnEntryObs (fn : Expr) : Expr :=
      mkApp trRoC (mkApp (mkConst (lmRoNs ++ `lmRodataRun)) (mkApp fn boolTrue))
    let fnEntrySrcTy ← MetaM.run' <| inferType fnEntrySrc
    let fnEntryF ← MetaM.run' <| withLocalDeclD `g fnEntrySrcTy fun g =>
      mkLambdaFVars #[g] (fnEntryObs g)
    let fnEntryLmUCheckName := ns ++ `case11FnEntryLmCheckU
    addThm fnEntryLmUCheckName (eqTrue (mkApp2 mrObsEqC (fnEntryObs fnEntryU) mrUb)) reflTrue
    let hFnEntryU := mkApp3 (mkConst mrObsEqSoundName)
      (fnEntryObs fnEntryU) mrUb (mkConst fnEntryLmUCheckName)
    let hFnEntryCongr := mkApp6 (mkConst ``congrArg [1, 1]) fnEntrySrcTy mrRoObsTy
      fnEntrySrc fnEntryU fnEntryF fnEntryEqSrc
    let hFnEntryLm := mkApp6 (mkConst ``Eq.trans [1]) mrRoObsTy
      (fnEntryObs fnEntrySrc) (fnEntryObs fnEntryU) mrUb hFnEntryCongr hFnEntryU
    let mrRz11FnObs := mkApp2 (mkConst (mrRoNs ++ `rzRun)) boolTrue (mkConst (mrRoNs ++ `mrRzProg11FnEntry))
    let fnEntryMrChkName := ns ++ `case11FnEntryMrCheck
    let _ ← addDef fnEntryMrChkName (mkApp2 mrObsEqC mrRz11FnObs mrUb)
    let fnEntryMrChkTrueName := ns ++ `case11FnEntryMrCheckTrue
    addThm fnEntryMrChkTrueName (eqTrue (mkConst fnEntryMrChkName)) reflTrue
    let hMrFnEntryEq := mkApp3 (mkConst mrObsEqSoundName)
      mrRz11FnObs mrUb (mkConst fnEntryMrChkTrueName)
    let fnEntryPf ← mkAndIntro4 hFnEntryLm hMrFnEntryEq hT06_11_ub hT08_11_ub
    addThm closedFnEntryName (← MetaM.run' <| inferType fnEntryPf) fnEntryPf
    added := added ++ #[fnEntryLmUCheckName, fnEntryMrChkName, fnEntryMrChkTrueName, closedFnEntryName]

    -- Closed `.rodata` 3-way capstone bundling all 6 closed `.rodata` theorems + CTFE distinction +
    -- both root capstones (`ep2_minirust_rodata_zst_mut_capstone`, `ep2_lean_miri_rodata_zst_mut_capstone`).
    let closedRoCapName := ns ++ `closed_ep2_rodata_3way_capstone
    let closedRoCapPf ← MetaM.run' do
      let parts : Array Expr :=
        #[ mkConst closedRoEqTrustedName,
           mkConst closedRoTbNon11Name,
           mkConst closedRoCase11DivName,
           mkConst closedRoBasicDivName,
           mkConst closedRoLmTvEqMrTvName,
           mkConst closedFnEntryName,
           mkConst (lmRoNs ++ `lm_ctfe_vs_runtime_rodata_zst_distinction),
           mkConst (mrRoNs ++ `ep2_minirust_rodata_zst_mut_capstone),
           mkConst (lmRoNs ++ `ep2_lean_miri_rodata_zst_mut_capstone) ]
      let mut acc := parts[parts.size - 1]!
      let mut accTy ← inferType acc
      for idxRev in [:(parts.size - 1)] do
        let p := parts[parts.size - 2 - idxRev]!
        let pTy ← inferType p
        acc := mkApp4 (mkConst ``And.intro) pTy accTy p acc
        accTy := mkApp2 (mkConst ``And) pTy accTy
      pure acc
    addThm closedRoCapName (← MetaM.run' <| inferType closedRoCapPf) closedRoCapPf
    added := added.push closedRoCapName

    -- =========================================================================
    -- §2.3: Negative Controls on Scratch Copies (`Environment` rollback)
    -- =========================================================================
    let saved ← getEnv
    let accepts (d : Declaration) : CoreM Bool := do
      let r ← try addDecl d; pure true catch _ => pure false
      setEnv saved
      return r
    let rejects (d : Declaration) : CoreM Bool := do
      let r ← try addDecl d; pure false catch _ => pure true
      setEnv saved
      return r

    let modeInvertedObs ← MetaM.run' <| mkCrossRootObs (mkConst translateName) true false
    let caseShiftedObs ← MetaM.run' <| mkCrossRootObs (mkConst translateName) false true
    let casInvertedTr ← MetaM.run' <| mkTranslateLmObs true false
    let casInvertedObs ← MetaM.run' <| mkCrossRootObs casInvertedTr false false
    let ubForgedTr ← MetaM.run' <| mkTranslateLmObs false true
    let ubForgedObs ← MetaM.run' <| mkCrossRootObs ubForgedTr false false
    let frozenModeInv ← MetaM.run' <| withLocalDeclD `tb boolTy fun tb =>
      mkLambdaFVars #[tb] (mkApp (mkConst frozenTraceObsName) (mkApp (mkConst ``Bool.not) tb))
    let signedCasInv ← MetaM.run' <| withLocalDeclD `tb boolTy fun tb =>
      mkLambdaFVars #[tb] (mkApp4 (mkConst ``List.map [.zero, .zero]) lmObsTy outcomeTy casInvertedTr
        (mkApp (mkConst (lmNs ++ `lmSignedBoundaryObs)) tb))
    let forgedRoTr ← MetaM.run' <| mkTranslateLmRodataObs true
    let forgedRoObsU ← MetaM.run' <| mkCrossRoObs forgedRoTr (mkConst (lmRoNs ++ `lmRodataObserveU))

    let modeBasicC := mkConst (dsNs ++ `AtomicMemoryMode.basic)
    let modeTbC := mkConst (dsNs ++ `AtomicMemoryMode.treeBorrows)
    let thmDecl (tag : String) (ty pf : Expr) : Declaration :=
      .thmDecl { name := ns ++ `forged ++ Lean.Name.mkSimple tag,
                 levelParams := [], type := ty, value := pf }

    let boolForgeries : List (String × String × Expr) :=
      [ ("mode-inverted crossRootLmAtomicObs (Bool.not tb)", "modeInverted",
          mkApp (mkConst (dsNs ++ `lmAuthorityCheck)) modeInvertedObs),
        ("case-shifted crossRootLmAtomicObs (idx + 1)", "caseShifted",
          mkApp (mkConst (dsNs ++ `lmAuthorityCheck)) caseShiftedObs),
        ("CAS-succeeded-inverted LmAtomicObs translator", "casInverted",
          mkApp (mkConst (dsNs ++ `lmAuthorityCheck)) casInvertedObs),
        ("UB-to-okStore forged LmAtomicObs translator", "ubForged",
          mkApp (mkConst (dsNs ++ `lmAuthorityCheck)) ubForgedObs),
        ("mode-inverted Frozen trace (Bool.not tb)", "frozenTraceModeInv",
          mkApp (mkConst (dsNs ++ `lmFrozenTraceAuthorityCheck)) frozenModeInv),
        ("CAS-succeeded-inverted signed boundary cells", "signedCasInv",
          mkApp (mkConst (dsNs ++ `lmSignedBoundaryAuthorityCheck)) signedCasInv),
        ("Frozen trace passed to lmReservedTraceAuthorityCheck", "frozenAsReserved",
          mkApp (mkConst (dsNs ++ `lmReservedTraceAuthorityCheck)) (mkConst frozenTraceObsName)),
        ("Reserved trace passed to lmFrozenTraceAuthorityCheck", "reservedAsFrozen",
          mkApp (mkConst (dsNs ++ `lmFrozenTraceAuthorityCheck)) (mkConst resTraceObsName)),
        ("wire tuples forged equal on diverging cell (basic, 15)", "wireBasic15",
          wireAt modeBasicC 15),
        ("wire tuples forged equal on diverging cell (treeBorrows, 15)", "wireTb15",
          wireAt modeTbC 15),
        ("wire tuples forged equal on diverging cell (basic, 21)", "wireBasic21",
          wireAt modeBasicC 21),
        ("wire tuples forged equal on diverging cell (basic, 22)", "wireBasic22",
          wireAt modeBasicC 22),
        ("wire tuples forged equal on diverging cell (treeBorrows, 22)", "wireTb22",
          wireAt modeTbC 22),
        ("UB-to-ok forged LmRodataObs translator", "roUbToOkForged",
          mkApp roLmTv06ChkC forgedRoObsU),
        ("forged .rodata TB all-14 agreement claiming Case 11 matches MR TB", "roAll14TbForged",
          mkApp2 roAll14MrChkC boolTrue roObsUC),
        ("forged .rodata Basic all-14 agreement claiming 9/10/11/13 match MR Basic",
          "roAll14BasicForged", mkApp2 roAll14MrChkC boolFalse roObsUC) ]

    let mut rejected : Nat := 0
    for (what, tag, expr) in boolForgeries do
      unless ← accepts (thmDecl (tag ++ "IsFalse") (eqFalse expr) reflFalse) do
        throwError "cross-root negative control VACUOUS: {what} did not kernel-reduce to Bool.false"
      unless ← rejects (thmDecl tag (eqTrue expr) reflTrue) do
        throwError "cross-root negative control FAILED: kernel accepted {what}"
      rejected := rejected + 1

    let tV06At (mC : Expr) (k : Nat) : Expr :=
      mkApp2 (mkConst (tbNs ++ `trustedV06AtomicObserve)) mC (mkNatLit k)
    let mrAt (mC : Expr) (k : Nat) : Expr :=
      mkApp2 (mkConst (dsNs ++ `mrAtomicObserve)) mC (mkNatLit k)
    let extraForged : List (String × Option Declaration × Declaration) :=
      [ ("ill-typed 0 = 1 theorem", none,
          thmDecl "zeroEqOne" (mkApp3 (mkConst ``Eq [1]) natTy (mkNatLit 0) (mkNatLit 1))
            (mkApp2 (mkConst ``Eq.refl [1]) natTy (mkNatLit 0))),
        ("negated lmAuthorityCheck certificate (= false)", none,
          thmDecl "lmCheckFalse" (eqFalse checkExpr) reflFalse),
        ("negated lmTraceAuthorityCheck certificate (= false)", none,
          thmDecl "traceCheckFalse"
            (eqFalse (mkApp (mkConst (dsNs ++ `lmTraceAuthorityCheck)) (mkConst traceObsName)))
            reflFalse),
        ("negated rodataLmEqTrustedV06CheckU certificate (= false)", none,
          thmDecl "roCheckFalse" (eqFalse (mkApp roLmTv06ChkC roObsUC)) reflFalse),
        ("forged 3-way agreement on diverging cell (basic, 15)",
          some (thmDecl "v06Basic15Ok"
            (mkApp3 (mkConst ``Eq [1]) outcomeTy (tV06At modeBasicC 15)
              (mkApp2 (mkConst (dsNs ++ `AtomicAccessOutcome.okScalar))
                (mkNatLit 4294967295) (mkNatLit 0)))
            (mkApp2 (mkConst ``Eq.refl [1]) outcomeTy (tV06At modeBasicC 15))),
          thmDecl "forgedAgreeBasic15"
            (mkApp3 (mkConst ``Eq [1]) outcomeTy (tV06At modeBasicC 15) (mrAt modeBasicC 15))
            (mkApp2 (mkConst ``Eq.refl [1]) outcomeTy (tV06At modeBasicC 15))),
        ("forged 3-way agreement on diverging cell (basic, 22)",
          some (thmDecl "v06Basic22Ub"
            (mkApp3 (mkConst ``Eq [1]) outcomeTy (tV06At modeBasicC 22)
              (mkConst (dsNs ++ `AtomicAccessOutcome.ub)))
            (mkApp2 (mkConst ``Eq.refl [1]) outcomeTy (tV06At modeBasicC 22))),
          thmDecl "forgedAgreeBasic22"
            (mkApp3 (mkConst ``Eq [1]) outcomeTy (tV06At modeBasicC 22) (mrAt modeBasicC 22))
            (mkApp2 (mkConst ``Eq.refl [1]) outcomeTy (tV06At modeBasicC 22))),
        ("forged .rodata Case 11 TB equality (crossRootLmRodataObsU true 11 = mrRodataObserve true 11)",
          some (thmDecl "roLmTb11IsUb"
            (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsUC boolTrue k11) mrUb)
            (mkApp2 (mkConst ``Eq.refl [1]) mrRoObsTy mrUb)),
          thmDecl "forgedRoCase11TbEq"
            (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsUC boolTrue k11)
              (mkApp2 mrRoObs boolTrue k11))
            (mkApp2 (mkConst ``Eq.refl [1]) mrRoObsTy (mkApp2 roObsUC boolTrue k11))),
        ("forged .rodata Case 9 Basic equality (crossRootLmRodataObsU false 9 = mrRodataObserve false 9)",
          some (thmDecl "roLmBasic9IsUb"
            (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsUC boolFalse (mkNatLit 9)) mrUb)
            (mkApp2 (mkConst ``Eq.refl [1]) mrRoObsTy mrUb)),
          thmDecl "forgedRoCase9BasicEq"
            (mkApp3 (mkConst ``Eq [1]) mrRoObsTy (mkApp2 roObsUC boolFalse (mkNatLit 9))
              (mkApp2 mrRoObs boolFalse (mkNatLit 9)))
            (mkApp2 (mkConst ``Eq.refl [1]) mrRoObsTy (mkApp2 roObsUC boolFalse (mkNatLit 9)))) ]

    for (what, baseOpt, d) in extraForged do
      if let some baseDecl := baseOpt then
        unless ← accepts baseDecl do
          throwError "cross-root negative control VACUOUS: baseline for {what} failed"
      unless ← rejects d do
        throwError "cross-root negative control FAILED: kernel accepted {what}"
      rejected := rejected + 1

    -- =========================================================================
    -- §2.4: Safety, Purity, Zero-`._unsafe_rec`, Self-Tests & Reachability Audit
    -- =========================================================================
    let env ← getEnv
    let isStdAx (a : Lean.Name) : Bool :=
      a == ``propext || a == ``Classical.choice || a == ``Quot.sound
    let rec isUnsafeRecName : Lean.Name → Bool
      | .str p s => s == "_" ++ "unsafe_rec" || isUnsafeRecName p
      | .num p _ => isUnsafeRecName p
      | .anonymous => false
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
        throwError "cross-root: {n} has _unsafe_rec name"
      let some ci := env.find? n | throwError "cross-root: {n} missing"
      if ci.isUnsafe || ci.isPartial then
        throwError "cross-root: {n} is not safe/total"
      match ci with
      | .defnInfo v =>
        if v.safety != DefinitionSafety.safe then throwError "cross-root: {n} is not safe"
      | .thmInfo _ =>
        if isTrivialProp ci.type then throwError "cross-root: {n} is a trivial theorem"
      | _ => throwError "cross-root: {n} is not a defn or thm"
      for u in ci.type.getUsedConstants do
        if isUnsafeRecName u then
          throwError "cross-root: {n} type references _unsafe_rec {u}"
      if let some v := ci.value? then
        for u in v.getUsedConstants do
          if isUnsafeRecName u then
            throwError "cross-root: {n} body references _unsafe_rec {u}"
      for a in ← collectAxioms n do
        if a == ``sorryAx || a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
          throwError "cross-root: {n} depends on forbidden kernel assumption {a}"
        unless isStdAx a do
          throwError "cross-root: {n} depends on non-standard kernel assumption {a}"
        crAxioms := crAxioms.insert a

    let keyThms : List Lean.Name :=
      [ lmNs ++ `lmAtomicHooks_bind_eq_exec,
        lmNs ++ `atomic_tb_check_bridges_vendored_performBorrowAccessRange,
        lmNs ++ `eval_store_load_roundtrip_all_widths,
        lmNs ++ `eval_all_rmw_intrinsics,
        lmNs ++ `eval_rmw_wrapping_overflow,
        lmNs ++ `eval_cxchg_and_cxchgweak,
        lmNs ++ `eval_fault_witnesses,
        lmNs ++ `eval_tb_frozen_mode_sensitivity,
        lmNs ++ `lmAtomicObserve_table,
        lmNs ++ `lmAtomicObserve_fastPath_invariant,
        lmNs ++ `pointerBinary_laws,
        lmNs ++ `lmAtomicTrace_table,
        lmNs ++ `lmTagTrace_reserved_vs_frozen,
        lmNs ++ `lmSignedBoundaryObs_table,
        lmRoNs ++ `lmRodataObserve_table,
        lmRoNs ++ `lmRodataObserve_out_of_range,
        lmRoNs ++ `lmRodataObserve_mode_invariance,
        lmRoNs ++ `lm_rodata_exact_ub_diagnostics,
        lmRoNs ++ `lm_case11_create_only_default_retag_ok,
        lmRoNs ++ `lm_case11_fn_entry_retag_mode_sensitive,
        lmRoNs ++ `lm_case11_write_and_rawMut_reject_rodata,
        lmRoNs ++ `lm_ctfe_vs_runtime_rodata_zst_distinction,
        lmRoNs ++ `trusted_v06_v08_rodata_corresponds_to_lm,
        lmRoNs ++ `ep2_lean_miri_rodata_zst_mut_capstone,
        mrRoNs ++ `mrRodataObserve_table,
        mrRoNs ++ `mrRodataObserve_mode_sensitivity,
        mrRoNs ++ `mr_case11_fnentry_vs_default_retag_tb,
        mrRoNs ++ `rodata_mr_trusted_correspondence_summary,
        mrRoNs ++ `ep2_minirust_rodata_zst_mut_capstone,
        dsNs ++ `ep2_atomic_intrinsics_dual_authority_capstone,
        tbNs ++ `ep2_atomic_trusted_triangle_capstone ]
    for n in keyThms do
      let some (.thmInfo v) := env.find? n
        | throwError "cross-root: required theorem {n} missing"
      if isTrivialProp v.type then
        throwError "cross-root: theorem {n} is trivial"
      for a in ← collectAxioms n do
        if a == ``sorryAx || a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
          throwError "cross-root: theorem {n} depends on forbidden kernel assumption {a}"
        unless isStdAx a do
          throwError "cross-root: theorem {n} depends on non-standard kernel assumption {a}"
        crAxioms := crAxioms.insert a

    -- Self-tests.
    unless !(← collectAxioms ``sorryAx).all isStdAx do
      throwError "cross-root self-test: sorryAx was not detected"
    unless !(← collectAxioms ``Lean.ofReduceBool).all isStdAx do
      throwError "cross-root self-test: Lean.ofReduceBool was not detected"
    unless !(← collectAxioms ``Lean.trustCompiler).all isStdAx do
      throwError "cross-root self-test: Lean.trustCompiler was not detected"
    unless isUnsafeRecName (`Foo._unsafe_rec) && !isUnsafeRecName (`Foo.rec) do
      throwError "cross-root self-test: _unsafe_rec detector failed"
    let trivEq := mkApp3 (mkConst ``Eq [1]) natTy (mkNatLit 1) (mkNatLit 1)
    let nonTrivEq := mkApp3 (mkConst ``Eq [1]) natTy (mkNatLit 1) (mkNatLit 2)
    unless isTrivialProp (mkConst ``True) && isTrivialProp trivEq && !isTrivialProp nonTrivEq do
      throwError "cross-root self-test: trivial theorem detector failed"

    -- Transitive constant reachability helper.
    let reachFrom (root : Lean.Name) : NameSet := Id.run do
      let mut seen : NameSet := {}
      let mut worklist : Array Lean.Name := #[root]
      while !worklist.isEmpty do
        let n := worklist.back!
        worklist := worklist.pop
        if seen.contains n then continue
        seen := seen.insert n
        if let some ci := env.find? n then
          for d in ci.getUsedConstantsAsSet do
            if !seen.contains d then worklist := worklist.push d
      return seen

    -- Zero transitive `._unsafe_rec` reachability from all added cross-root declarations.
    for n in added do
      for dep in (reachFrom n).toList do
        if isUnsafeRecName dep then
          throwError "cross-root: {n} transitively reaches _unsafe_rec {dep}"

    -- Reachability from closed `ep2_atomic_intrinsics_dual_authority_capstone` AND closed
    -- `closed_ep2_atomic_trusted_triangle_capstone` to ALL FOUR atomic evaluators
    -- (`V06`, `V08`, `MiniRust`, `LeanMiri`).
    let dualReach := reachFrom (ns ++ `ep2_atomic_intrinsics_dual_authority_capstone)
    for req in [ contractName,
                 dsNs ++ `ep2_atomic_intrinsics_dual_authority_capstone,
                 `MiniRustSpec.Interp.evalIntrinsic,
                 `MiniRustSpec.Interp.evalIntrinsicM,
                 `MiniRustSpec.AtomicIntrinsicsMR.ep1_minirust_atomic_intrinsics_capstone,
                 dsNs ++ `mrAtomicObserve,
                 lmNs ++ `lmAtomicObserve,
                 `Miri.Interpreter.IntrinsicAtomic.eval,
                 `Miri.Interpreter.AtomicMachine.bind,
                 `Miri.Interpreter.PlaceMachine.memoryAccess,
                 `Miri.TreeBorrows.BorrowTree.performBorrowAccessRange ] do
      unless dualReach.contains req do
        throwError "cross-root atomic dual reachability failure: closed dual capstone does not reach {req}"

    let atomicReach := reachFrom (ns ++ `closed_ep2_atomic_trusted_triangle_capstone)
    let requiredAtomicReach : List Lean.Name :=
      [ contractName,
        dsNs ++ `ep2_atomic_intrinsics_dual_authority_capstone,
        tbNs ++ `ep2_atomic_trusted_triangle_capstone,
        `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
        `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn,
        `MiniRustSpec.Interp.evalIntrinsic,
        `MiniRustSpec.Interp.evalIntrinsicM,
        `MiniRustSpec.AtomicIntrinsicsMR.ep1_minirust_atomic_intrinsics_capstone,
        dsNs ++ `mrAtomicObserve,
        lmNs ++ `lmAtomicObserve,
        `Miri.Interpreter.IntrinsicAtomic.eval,
        `Miri.Interpreter.AtomicMachine.bind,
        `Miri.Interpreter.PlaceMachine.memoryAccess,
        `Miri.TreeBorrows.BorrowTree.performBorrowAccessRange ]
    for req in requiredAtomicReach do
      unless atomicReach.contains req do
        throwError "cross-root atomic reachability failure: closed triangle capstone does not reach {req}"

    -- Verify `pointerBinary_laws` reaches `IntrinsicAtomic.pointerBinary` and TB bridge statement.
    let pbReach := reachFrom (lmNs ++ `pointerBinary_laws)
    unless pbReach.contains `Miri.Interpreter.IntrinsicAtomic.pointerBinary do
      throwError "cross-root reachability failure: pointerBinary_laws does not reach IntrinsicAtomic.pointerBinary"
    let tbBridge := lmNs ++ `atomic_tb_check_bridges_vendored_performBorrowAccessRange
    let some tbCi := env.find? tbBridge | throwError "cross-root: {tbBridge} missing"
    for req in [`Miri.TreeBorrows.BorrowTree.performBorrowAccessRange,
                lmNs ++ `lmTreeBorrowsDiagnostic] do
      unless tbCi.type.getUsedConstants.contains req do
        throwError "cross-root: {tbBridge} statement does not mention {req}"

    -- Reachability from closed `closed_ep2_rodata_3way_capstone` to ALL FOUR `.rodata`
    -- evaluators (`V06`, `V08`, `MiniRust` `runToStopM`/`stepM`, `Miri` `ctfeRecursionDecision`).
    let roReach := reachFrom closedRoCapName
    let requiredRoReach : List Lean.Name :=
      [ roObsName,
        roObsUName,
        `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
        `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn,
        `MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM,
        `MiniRustSpec.Interp.stepM,
        `MiniRustSpec.Interp.TreeBorrowsMemory.store,
        `MiniRustSpec.Interp.TreeBorrowsMemory.reborrowInitAccess,
        `MiniRustSpec.Interp.UnsafeCellStrategy.freeze_mask,
        `MiniRustSpec.Interp.checkPtrM,
        mrRoNs ++ `mrRodataObserve,
        mrRoNs ++ `ep2_minirust_rodata_zst_mut_capstone,
        lmRoNs ++ `lmRodataObserve,
        lmRoNs ++ `lmRodataObserveU,
        lmRoNs ++ `ep2_lean_miri_rodata_zst_mut_capstone,
        `Miri.Memory.Validity.ctfeRecursionDecision,
        `Miri.TreeBorrows.RetagPipeline.retagPointerValue,
        `Miri.Memory.Allocation.writeBytes ]
    for req in requiredRoReach do
      unless roReach.contains req do
        throwError "cross-root .rodata reachability failure: closed capstone does not reach {req}"

    return (added.size, rejected, crAxioms.toArray)

  let ctx : Core.Context :=
    { fileName := "<atomics-rodata-3way-cross-root>",
      fileMap := default, options := opts, maxHeartbeats := 0 }
  let ((addedCount, rejectedCount, crAxioms), _) ←
    liftCoreM <| act.toIO ctx { env := baseEnv }
  unless addedCount = 68 && rejectedCount = 24 do
    throwError "cross-root: unexpected counts (added={addedCount}, rejected={rejectedCount})"
  logInfo m!"atomics+rodata 3-way cross-root kernel bridge: added {addedCount} declarations, rejected {rejectedCount} forged controls, reached V06+V08+MiniRust+Miri, kernel assumptions {crAxioms}"

/-! ## §3. Trailing Constructive-Codec, Safety, Trust-Boundary, & Zero-`._unsafe_rec` Audit -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let constructiveDecls : List Lean.Name :=
    [ ``Anneal.Mir.AtomicIntrinsicsDualSpec.atomicOutcomeCodec,
      ``Anneal.Mir.AtomicIntrinsicsDualSpec.atomicOutcomeCodec_tight,
      ``Anneal.Mir.AtomicIntrinsicsDualSpec.atomicOutcomeCodec_encode_injective,
      ``Anneal.Mir.AtomicIntrinsicsDualSpec.atomicOutcomeCodec_decode_injective_on_valid,
      ``Anneal.Mir.AtomicIntrinsicsDualSpec.AtomicMemoryMode.of_toLmTreeBorrows,
      ``Anneal.Mir.AtomicIntrinsicsDualSpec.AtomicMemoryMode.to_ofLmTreeBorrows,
      ``Anneal.Mir.AtomicIntrinsicsDualSpec.lmAuthorityCheck_sound,
      ``Anneal.Mir.AtomicIntrinsicsDualSpec.casOldProjection_casFlagSynth ]
  for d in constructiveDecls do
    let axs ← liftCoreM <| Lean.collectAxioms d
    for a in axs do
      unless a == ``propext || a == ``Quot.sound do
        throwError "constructive audit failure: {d} uses non-constructive kernel assumption {a}"
  let rec isUnsafeRecName : Lean.Name → Bool
    | .str p s => s == "_" ++ "unsafe_rec" || isUnsafeRecName p
    | .num p _ => isUnsafeRecName p
    | .anonymous => false
  let unsafeRecSuffix : String := "_" ++ "unsafe_rec"
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    if isUnsafeRecName c || env.contains (Lean.Name.str c unsafeRecSuffix) then
      throwError "test audit failure: {c} has _unsafe_rec declaration or companion"
    if info.isUnsafe || info.isPartial then
      throwError "test audit failure: {c} is not safe/total"
    match info with
    | .defnInfo v =>
      if v.safety != .safe then
        throwError "test audit failure: definition {c} is not safe"
    | .thmInfo _ => pure ()
    | _ => throwError "test audit failure: unexpected declaration kind for {c}"
    for u in info.type.getUsedConstants do
      if isUnsafeRecName u then
        throwError "test audit failure: {c} type references {u}"
    if let some v := info.value? then
      for u in v.getUsedConstants do
        if isUnsafeRecName u then
          throwError "test audit failure: {c} value references {u}"
    let axs ← liftCoreM <| Lean.collectAxioms c
    for a in axs do
      if a == ``sorryAx then throwError "test audit failure: {c} uses sorryAx"
      if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
        throwError "test audit failure: {c} uses {a}"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "test audit failure: {c} uses non-standard kernel assumption {a}"
    checked := checked + 1
    if (`Anneal.Mir.AtomicIntrinsicsAndRodataZstMutTests).isPrefixOf c then
      if let .thmInfo _ := info then theorems := theorems + 1
  if theorems < 6 then
    throwError "test audit is vacuous: only {theorems} test theorems seen"
  logInfo m!"atomics+rodata module audit: verified {checked} declarations ({theorems} test theorems) in [propext, Classical.choice, Quot.sound], zero _unsafe_rec, zero sorryAx, zero ofReduceBool"

end Anneal.Mir.AtomicIntrinsicsAndRodataZstMutTests
