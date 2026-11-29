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
import Init.Data.Int.Basic
import Init.Data.BitVec.BasicAux
import Init.Data.UInt.BasicAux
import Init.Data.List.Basic
import Trusted.Rustc.V2026_06_01.Layout
import Trusted.Rustc.V2026_06_01.MirAst.Types
import Trusted.Rustc.V2026_06_01.MirAst.Rvalues
import Trusted.Rustc.V2026_06_01.MirAst.Body
import Trusted.Rustc.V2026_06_01.MirSemantics.State
import Trusted.Rustc.V2026_06_01.MirSemantics.Scalars
import Trusted.Rustc.V2026_06_01.MirSemantics.Bytes
import Trusted.Rustc.V2026_06_01.MirSemantics.Places
import Anneal.InitLemmas
import Anneal.Framework.StepWp
import Anneal.PureLift.SpatialMemV2026
import Anneal.Mir.ScalarShiftLemmasV2026
import Anneal.Generic.FuelCut
import Anneal.Generic.MemFrameExtV2026
import Anneal.Generic.TraitCallFrameV2026

/-!
# Open-Generic Trait-Call Framing & Fuel-Cut Canaries
(`Anneal.Generic.TraitCallFrame.Canaries`)

Positive and negative kernel-checked canaries (complete proofs, trust base
`⊆ [propext]`) exercising `Anneal.Generic.FuelCut`,
`Anneal.Generic.MemFrameExtV2026`, and `Anneal.Generic.TraitCallFrameV2026`:

1. **Positive Arity-Generic Framing Canaries:**
   - `[&P]` unary shared open reference across stack local promotion
     (`promoteStackBytes`), `evalOpenRefReborrow`, read-only trait-call merge,
     and fresh `deallocateV2026Stack`.
   - `[&P, u64, usize, usize, usize]` 5-argument mixed open-reference + scalar
     signature discharged by the same list-generic theorems with zero per-arity
     duplication (plus aliasing `[&P, &P]` shared references).
   - `[&mut H, &[u8]]` mutable-head + shared-slice signature with arbitrary
     symbolic window write-back preserving unprojected caller allocations and
     post-call validity of both `&mut H` and `&[u8]`.
   - Global-allocation bridge from `CapturedAllocation` / `Memory.globals` via
     `lookupGlobalAlloc` and `globalAllocSliceToAbstractBytes`.
   - Callee-agnostic read-only trait call: for `[&P, &[u8], usize]` and ANY
     callee post-state accepted by `mergeTraitCallMem`, caller memory is a
     `MemFrameExtV2026 keepAll` extension with an unchanged caller snapshot
     (`canary_callee_agnostic_readonly_trait_call`).
   - Callee-agnostic mutable-head trait call: for `[&mut H, &[u8]]` and ANY
     callee post-state accepted by `mergeTraitCallMem`, caller memory is a
     `MemFrameExtV2026 (keepExcept 12)` extension, both arguments remain valid,
     and allocation `12` preserves every byte outside `[8, 24)`
     (`canary_callee_agnostic_mut_head_trait_call`).
   - Fresh callee allocation remapping: a callee allocation whose id collides
     with the caller namespace is relocated to `m₀.nextAllocId`, the returned
     pointer is rewritten, and the merge is a `MemFrameExtV2026 keepAll`
     extension (`canary_fresh_callee_alloc_remapped`).
2. **Synthetic Loop & Overflow-Check Insertion Canary (`ZcScanStep`):**
   - Defines a hand-written synthetic 8-constructor state machine
     (`ZcScanPc`, `ZcScanState`, `ZcScanOut`, `ZcScanStep`) with a read-only
     `[sharedParamRef, closedSliceRef, closedScalar]` call transition leaving
     projected caller memory unchanged (`callCm → callCm`), and proves identical
     `UniformWpWithinFuel` / `TerminatesWithinFuel` loop specifications whether
     V2026 `evalScalarBinOp .subWithOverflow` + `assert(!ovf)` guard steps are
     absent or inserted.
3. **All 6 Negative Guard-Refutation Canaries** (each paired with an
   accepting contrast witness differing only in the guarded feature):
   - `neg_aliasing_mut_and_slice_rejected`
   - `neg_shared_unsafeCell_and_ro_overlap_flagged`
   - `neg_mutating_readonly_span_rejected_by_merge`
   - `neg_mutating_outside_mut_window_rejected_by_merge`
   - `neg_memFrameExt_refuted_on_kept_mutation_or_dealloc`
   - `neg_subWithOverflow_underflow_refutes_non_abort_post`
-/

namespace Anneal.Generic.TraitCallFrame.Canaries

open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.InitLemmas
open Anneal.Framework.StepWp
open Anneal.PureLift.SpatialMemV2026
open Anneal.Mir.ScalarShiftLemmasV2026
open Anneal.Generic

/-! ## 1. Shared Test Fixtures -/

def sampleInitBytes (n : Nat) (fill : UInt8) : List AbstractByte :=
  List.replicate n (.init fill none)

def callerParamAlloc : V2026ByteAlloc :=
  { allocId := 10
  , alignBytes := 8
  , mutability := .not
  , bytes := sampleInitBytes 16 0xAA
  , live := true }

def callerSliceAlloc : V2026ByteAlloc :=
  { allocId := 11
  , alignBytes := 1
  , mutability := .not
  , bytes := sampleInitBytes 32 0x55
  , live := true }

def callerHasherAlloc : V2026ByteAlloc :=
  { allocId := 12
  , alignBytes := 8
  , mutability := .mut
  , bytes := sampleInitBytes 24 0x11
  , live := true }

def callerUnprojectedAlloc : V2026ByteAlloc :=
  { allocId := 13
  , alignBytes := 4
  , mutability := .mut
  , bytes := sampleInitBytes 8 0xEE
  , live := true }

def demoCallerMem : V2026CallerMem :=
  ⟨[callerParamAlloc, callerSliceAlloc, callerHasherAlloc,
    callerUnprojectedAlloc]⟩

theorem demoCallerMem_valid : validCallerMemV2026 demoCallerMem = true := rfl

def ptrParamP : ProvenancePtr := ⟨10, 0⟩
def ptrSliceB : ProvenancePtr := ⟨11, 4⟩
def ptrMutH : ProvenancePtr := ⟨12, 8⟩

def u64TyV2026 : Ty := { kind := .uint .u64, layoutIdx := 0 }
def usizeTyV2026 : Ty := { kind := .uint .usize, layoutIdx := 0 }

/-! ## 2. Positive Canaries: `[&P]`, `[&P, u64, usize, usize, usize]`,
`[&mut H, &[u8]]`, & Global-Alloc Bridge -/

/-- Positive Canary 1: `[&P]` unary shared open trait call composed with local
stack promotion (`promoteStackBytes`), open reborrow (`evalOpenRefReborrow`),
read-only `mergeTraitCallMem` identity, and fresh `deallocateV2026Stack`,
preserving `MemFrameExtV2026 (keepBelow m₀.nextAllocId)` and caller memory
end-to-end. -/
theorem canary_unary_shared_ref_frame_lifecycle :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let (m₁, placeTmp) := promoteStackBytes m₀ 8 (sampleInitBytes 8 0x01)
    let ds1 : List OpenCallArgDesc :=
      [.sharedParamRef 16 8 false ptrParamP]
    let spans := descListSpans ds1
    let callCm := projectTraitCallMem m₁ spans
    let retLen : Value := .scalar ⟨64, 8⟩
    evalOpenRefReborrow m₁ false 16 8 (.ptr ptrParamP 8) =
      some (.ptr ptrParamP 8) ∧
      extractDescListSpans m₁ ds1 = some spans ∧
      openTraitSpansCompatible spans = true ∧
      openTraitSpansHasWrRoOverlap spans = false ∧
      findV2026Alloc 13 callCm.allocs = none ∧
      mergeTraitCallMem m₁ spans callCm callCm retLen =
        some (m₁, callCm, retLen) ∧
      ∃ m₂,
        deallocateV2026Stack m₁ placeTmp = some m₂ ∧
        MemFrameExtV2026 (keepBelow m₀.nextAllocId) m₀ m₂ ∧
        extractCallerMemoryV2026 demoCallerMem m₂ = demoCallerMem ∧
        descListValidInMem m₂ ds1 = true := by
  intro m₀
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have ⟨hPlace, hExt₀₁, _⟩ :=
    promoteStackBytes_memFrameExt (keepBelow m₀.nextAllocId)
      (alignBytes := 8) (bs := sampleInitBytes 8 0x01)
      hCan₀ ((nat_blt_iff _ _).mp rfl) (by decide) (by decide)
  let m₁ := (promoteStackBytes m₀ 8 (sampleInitBytes 8 0x01)).1
  let placeTmp := (promoteStackBytes m₀ 8 (sampleInitBytes 8 0x01)).2
  let ds1 : List OpenCallArgDesc := [.sharedParamRef 16 8 false ptrParamP]
  have hValidP₀ : SizedRefValidInMem m₀ false 16 8 (.ptr ptrParamP 8) = true :=
    rfl
  have hKeepP :
      ∀ p sz, Value.ptr ptrParamP 8 = .ptr p sz → p.allocId ≠ 0 →
        keepBelow m₀.nextAllocId p.allocId = true := by
    intro p sz hEq _
    injection hEq with hp _
    subst hp
    rfl
  have ⟨hReb, hValidP₁⟩ :=
    evalOpenRefReborrow_ok_of_memFrameExt hExt₀₁ hKeepP (fun h => h) hValidP₀
  have hValidDs1 : descListValidInMem m₁ ds1 = true := by
    dsimp only [ds1, m₁, descListValidInMem, OpenCallArgDesc.validInMem, List.foldr]
    rw [hValidP₁]
    rfl
  have hExtract := extractDescListSpans_eq_of_valid hValidDs1
  have ⟨hCompat, hWrRo⟩ := descList_readOnly_compatible (ds := ds1) rfl
  have hHide13 :
      findV2026Alloc 13
        (projectTraitCallMem m₁ (descListSpans ds1)).allocs = none :=
    findAlloc_projectTraitCallMem_none rfl
  have ⟨hMerge, _, _⟩ :=
    mergeTraitCallMem_unchanged_of_descList (.scalar ⟨64, 8⟩)
      hExt₀₁.canonRight hValidDs1
  let m₂ : V2026ByteMem :=
    { m₁ with
      allocs :=
        replaceV2026Alloc
          { allocId := m₀.nextAllocId
          , alignBytes := 8
          , mutability := .mut
          , bytes := sampleInitBytes 8 0x01
          , live := false }
          m₁.allocs }
  have hDealloc : deallocateV2026Stack m₁ placeTmp = some m₂ := rfl
  have hFreshTmp : m₀.nextAllocId ≤ placeTmp.allocId := by
    dsimp only [placeTmp]
    rw [hPlace]
    exact Nat.le_refl m₀.nextAllocId
  have hExt₁₂ : MemFrameExtV2026 (keepBelow m₀.nextAllocId) m₁ m₂ :=
    deallocateV2026Stack_fresh_memFrameExt hExt₀₁.canonRight hFreshTmp hDealloc
  have hExt₀₂ : MemFrameExtV2026 (keepBelow m₀.nextAllocId) m₀ m₂ :=
    hExt₀₁.trans hExt₁₂
  have hKeptDemo :
      ∀ a, a ∈ demoCallerMem.allocs →
        keepBelow m₀.nextAllocId a.allocId = true ∧
          (findV2026Alloc a.allocId m₀.allocs).isSome = true := by
    intro a ha
    cases ha with
    | head _ => exact ⟨rfl, rfl⟩
    | tail _ h1 =>
      cases h1 with
      | head _ => exact ⟨rfl, rfl⟩
      | tail _ h2 =>
        cases h2 with
        | head _ => exact ⟨rfl, rfl⟩
        | tail _ h3 =>
          cases h3 with
          | head _ => exact ⟨rfl, rfl⟩
          | tail _ h4 => nomatch h4
  have hExtractCm :
      extractCallerMemoryV2026 demoCallerMem m₂ = demoCallerMem := by
    have hEq₀ : extractCallerMemoryV2026 demoCallerMem m₀ = demoCallerMem := rfl
    rw [hExt₀₂.extractCallerMemoryV2026_eq hKeptDemo, hEq₀]
  have hValidDs2 : descListValidInMem m₂ ds1 = true :=
    descListValidInMem_mono_memFrameExt hExt₁₂
      (fun aid hIn => by
        cases hIn with
        | head _ => rfl
        | tail _ ht => nomatch ht)
      hValidDs1
  exact ⟨hReb, hExtract, hCompat, hWrRo, hHide13, hMerge,
         m₂, hDealloc, hExt₀₂, hExtractCm, hValidDs2⟩

/-- Positive Canary 2: 5-argument signature `[&P, u64, usize, usize, usize]`
and aliasing shared `[&P, &P]` discharged directly via the list-generic
framing theorems with zero per-arity proof duplication. -/
theorem canary_five_arg_and_aliasing_shared_signatures :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let ds5 : List OpenCallArgDesc :=
      [ .sharedParamRef 16 8 false ptrParamP
      , .closedScalar u64TyV2026 (.scalar ⟨7, 8⟩)
      , .closedScalar usizeTyV2026 (.scalar ⟨0, 8⟩)
      , .closedScalar usizeTyV2026 (.scalar ⟨512, 8⟩)
      , .closedScalar usizeTyV2026 (.scalar ⟨1024, 8⟩) ]
    let dsAlias : List OpenCallArgDesc :=
      [ .sharedParamRef 16 8 false ptrParamP
      , .sharedParamRef 8 8 false ptrParamP ]
    extractDescListSpans m₀ ds5 = some (descListSpans ds5) ∧
      openTraitSpansCompatible (descListSpans ds5) = true ∧
      openTraitSpansHasWrRoOverlap (descListSpans ds5) = false ∧
      mergeTraitCallMem m₀ (descListSpans ds5)
          (projectTraitCallMem m₀ (descListSpans ds5))
          (projectTraitCallMem m₀ (descListSpans ds5)) .unit =
        some (m₀, projectTraitCallMem m₀ (descListSpans ds5), .unit) ∧
      openTraitSpansCompatible (descListSpans dsAlias) = true ∧
      mergeTraitCallMem m₀ (descListSpans dsAlias)
          (projectTraitCallMem m₀ (descListSpans dsAlias))
          (projectTraitCallMem m₀ (descListSpans dsAlias)) .unit =
        some (m₀, projectTraitCallMem m₀ (descListSpans dsAlias), .unit) := by
  intro m₀ ds5 dsAlias
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have hValid5 : descListValidInMem m₀ ds5 = true := rfl
  have hValidAlias : descListValidInMem m₀ dsAlias = true := rfl
  have ⟨hCompat5, hWrRo5⟩ := descList_readOnly_compatible (ds := ds5) rfl
  have ⟨hCompatAl, _⟩ := descList_readOnly_compatible (ds := dsAlias) rfl
  exact ⟨extractDescListSpans_eq_of_valid hValid5,
         hCompat5, hWrRo5,
         (mergeTraitCallMem_unchanged_of_descList .unit hCan₀ hValid5).1,
         hCompatAl,
         (mergeTraitCallMem_unchanged_of_descList .unit hCan₀ hValidAlias).1⟩

/-- Positive Canary 3: `[&mut H, &[u8]]` (`Hasher::update`-shaped) mutable
window write-back for an arbitrary symbolic `newWindow`
(`newWindow.length = 16`, pure data bytes), preserving
`MemFrameExtV2026 (keepExcept 12)`, unprojected allocation `13`, shared slice
`11`, and post-call `descListValidInMem`. -/
theorem canary_mut_hasher_and_slice_window_splice
    (newWindow : List AbstractByte)
    (hWinLen : newWindow.length = 16)
    (hWinProv : bytesProvInTraitAllocs [] newWindow = true) :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let dsMut : List OpenCallArgDesc :=
      [ .mutParamRef 16 8 ptrMutH
      , .closedSliceRef false 1 1 ptrSliceB 16 ]
    let spans := descListSpans dsMut
    let callCm := projectTraitCallMem m₀ spans
    let cm' := updateCallerAllocWindow callCm 12 8 newWindow
    openTraitSpansCompatible spans = true ∧
      openTraitSpansHasWrRoOverlap spans = false ∧
      ∃ m₂,
        mergeTraitCallMem m₀ spans callCm cm' .unit = some (m₂, cm', .unit) ∧
        MemFrameExtV2026 (keepExcept 12) m₀ m₂ ∧
        findV2026Alloc 13 m₂.allocs = some callerUnprojectedAlloc ∧
        descListValidInMem m₂ dsMut = true ∧
        ∃ aH₂,
          findV2026Alloc 12 m₂.allocs = some aH₂ ∧
          ((aH₂.bytes.drop 8).take 16) = newWindow := by
  intro m₀ dsMut spans callCm cm'
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have hValid : descListValidInMem m₀ dsMut = true := rfl
  have ⟨hCompat, hWrRo⟩ :=
    descList_mut_head_compatible
      (szH := 16) (alH := 8) (ptrH := ptrMutH)
      (dsRo := [.closedSliceRef false 1 1 ptrSliceB 16])
      rfl
      (fun sp hsp => by
        cases hsp with
        | head _ =>
          left
          intro hEq
          nomatch hEq
        | tail _ ht => nomatch ht)
  have ⟨m₂, aOrig, hFindOrig, hMerge, hExt, hFindM2, hValid2⟩ :=
    mergeTraitCallMem_mut_head_splice .unit hCan₀ (aidH := 12) rfl
      (by decide : (12 : AllocId) ≠ 0)
      (fun aid hIn => by
        cases hIn with
        | head _ => intro hEq; nomatch hEq
        | tail _ ht => nomatch ht)
      hValid hWinLen hWinProv
  have hOrigEq : aOrig = callerHasherAlloc := by
    have hF12 : findV2026Alloc 12 m₀.allocs = some callerHasherAlloc := rfl
    rw [hF12] at hFindOrig
    injection hFindOrig with hE
    exact hE.symm
  have hFind13 : findV2026Alloc 13 m₂.allocs = some callerUnprojectedAlloc :=
    hExt.findAlloc_eq rfl rfl
  have hWinRead :
      ((spliceWindowBytes aOrig.bytes 8 newWindow).drop 8).take 16 =
        newWindow := by
    have h16 : 16 = newWindow.length := hWinLen.symm
    rw [h16]
    apply spliceWindowBytes_drop_take 8 aOrig.bytes newWindow
    rw [hOrigEq, hWinLen]
    exact (nat_ble_iff _ _).mp rfl
  exact ⟨hCompat, hWrRo, m₂, hMerge, hExt, hFind13, hValid2,
         _, hFindM2, hWinRead⟩

/-- Positive Canary 4: Bridge from `CapturedAllocation` / `Memory.globals`
across `allocV2026Stack` via `MemFrameExtV2026.readV2026Bytes_of_lookupGlobalAlloc`. -/
theorem canary_global_alloc_bridge_frame_read :
    let g : CapturedAllocation :=
      { allocId := 5
      , bytes := [some 0x10, some 0x20, some 0x30, some 0x40]
      , relocations := []
      , align := { bytes := 4 }
      , mutability := .not }
    let mirMem : Memory := { emptyMemory with nextAllocId := 10, globals := [g] }
    let m₀ := memGlobalsToByteMem mirMem
    let (_, m₁) := allocV2026Stack m₀ 8 8
    MemFrameExtV2026 (keepBelow m₀.nextAllocId) m₀ m₁ ∧
      readV2026Bytes m₁ ⟨5, 1⟩ 2 1 =
        some [.init 0x20 none, .init 0x30 none] := by
  intro g mirMem m₀
  have hCan₀ : CanonicalMemV2026 m₀ := by
    refine ⟨by decide, rfl, ?_⟩
    intro a ha
    cases ha with
    | head _ => decide
    | tail _ ht => nomatch ht
  have ⟨_, hExt, _⟩ :=
    allocV2026Stack_memFrameExt (keepBelow m₀.nextAllocId)
      (size := 8) (alignBytes := 8) hCan₀ ((nat_blt_iff _ _).mp rfl)
      (by decide) (by decide)
  have hRead :
      readV2026Bytes (allocV2026Stack m₀ 8 8).2 ⟨5, 1⟩ 2 1 =
        some [.init 0x20 none, .init 0x30 none] :=
    hExt.readV2026Bytes_of_lookupGlobalAlloc (m := mirMem) (g := g)
      (fullBs := [.init 0x10 none, .init 0x20 none, .init 0x30 none,
                  .init 0x40 none])
      rfl rfl rfl (by decide) (by decide) (by decide) rfl
  exact ⟨hExt, hRead⟩

/-! ## 3. Synthetic Slice-Scan Loop & `FuelCut` Overflow-Check Canary -/

/-- Control-point tag for the hand-written synthetic loop state machine
`ZcScanStep` (a toy model testing `FuelCut` and `TraitCallFrameV2026`). -/
inductive ZcScanPc where
  | loopHead
  | afterSub (sv : ScalarInt) (ovf : Bool)
  | atTraitCall (nextRem : Nat)
  | doneOk

structure ZcScanState where
  pc : ZcScanPc
  remElems : Nat
  mem : V2026ByteMem

inductive ZcScanOut where
  | returned (val : Value) (cm : V2026CallerMem)
  | aborted (cm : V2026CallerMem)

/-- Hand-written synthetic 8-constructor step relation parameterized by
`overflowChecks : Bool`:
- When `overflowChecks = false`, `.loopHead` transitions directly to
  `.atTraitCall (rem - 1)` in 1 step.
- When `overflowChecks = true`, `.loopHead` executes V2026
  `evalScalarBinOp .subWithOverflow` (width 8 bytes = `usize`) into
  `.afterSub sv ovf` and then `assert(!ovf)` into `.atTraitCall sv.bits`
  (2 steps per iteration).
- At `.atTraitCall`, a synthetic read-only call transition projects
  `[sharedParamRef, closedSliceRef, closedScalar]`, merges unchanged projected
  caller memory (`callCm → callCm`), and nondeterministically either returns
  early (`.returned (.scalar ⟨0, 1⟩) ...`) or continues to `.loopHead`. -/
inductive ZcScanStep (overflowChecks : Bool) :
    ZcScanState → StepResult ZcScanState ZcScanOut Unit → Prop where
  | done_zero {m : V2026ByteMem} :
      ZcScanStep overflowChecks ⟨.loopHead, 0, m⟩
        (.step ⟨.doneOk, 0, m⟩)
  | return_true {m : V2026ByteMem} :
      ZcScanStep overflowChecks ⟨.doneOk, 0, m⟩
        (.done (.returned (.scalar ⟨1, 1⟩)
          (extractCallerMemoryV2026 demoCallerMem m)))
  | unchecked_dec {k : Nat} {m : V2026ByteMem}
      (hUnchecked : overflowChecks = false) :
      ZcScanStep overflowChecks ⟨.loopHead, k + 1, m⟩
        (.step ⟨.atTraitCall k, k + 1, m⟩)
  | checked_sub {rem : Nat} {m : V2026ByteMem} {sv : ScalarInt} {ovfBit : Nat}
      (hChecked : overflowChecks = true)
      (hPos : 0 < rem)
      (hArith :
        evalScalarBinOp .subWithOverflow ⟨rem, 8⟩ ⟨1, 8⟩ [] emptyMemory false =
          .ok (.aggregate 0 [.scalar sv, .scalar ⟨ovfBit, 1⟩]) [] emptyMemory) :
      ZcScanStep overflowChecks ⟨.loopHead, rem, m⟩
        (.step ⟨.afterSub sv (!Nat.beq ovfBit 0), rem, m⟩)
  | checked_assert_ok {rem : Nat} {m : V2026ByteMem} {sv : ScalarInt} :
      ZcScanStep overflowChecks ⟨.afterSub sv false, rem, m⟩
        (.step ⟨.atTraitCall sv.bits, rem, m⟩)
  | checked_assert_abort {rem : Nat} {m : V2026ByteMem} {sv : ScalarInt} :
      ZcScanStep overflowChecks ⟨.afterSub sv true, rem, m⟩
        (.done (.aborted (extractCallerMemoryV2026 demoCallerMem m)))
  | trait_is_bit_valid_pass {nextRem rem : Nat} {m m' : V2026ByteMem}
      {cmOut : V2026CallerMem} {retV : Value}
      (hMerge :
        let ds : List OpenCallArgDesc :=
          [ .sharedParamRef 16 8 false ptrParamP
          , .closedSliceRef false 1 1 ptrSliceB 16
          , .closedScalar usizeTyV2026 (.scalar ⟨nextRem, 8⟩) ]
        let spans := descListSpans ds
        let callCm := projectTraitCallMem m spans
        mergeTraitCallMem m spans callCm callCm (.scalar ⟨1, 1⟩) =
          some (m', cmOut, retV)) :
      ZcScanStep overflowChecks ⟨.atTraitCall nextRem, rem, m⟩
        (.step ⟨.loopHead, nextRem, m'⟩)
  | trait_is_bit_valid_reject {nextRem rem : Nat} {m : V2026ByteMem} :
      ZcScanStep overflowChecks ⟨.atTraitCall nextRem, rem, m⟩
        (.done (.returned (.scalar ⟨0, 1⟩)
          (extractCallerMemoryV2026 demoCallerMem m)))

def zcLoopInv (n : Nat) (s : ZcScanState) : Prop :=
  s.pc = .loopHead ∧
    s.remElems = n ∧
    n < scalarModulus 8 ∧
    s.mem = entryMemWithCallerV2026 demoCallerMem

def zcDoneInv (s : ZcScanState) : Prop :=
  s.pc = .doneOk ∧
    s.remElems = 0 ∧
    s.mem = entryMemWithCallerV2026 demoCallerMem

def zcPost (out : ZcScanOut) : Prop :=
  (∃ b : Bool, out = .returned (.scalar (boolToScalar b)) demoCallerMem) ∨
    out = .aborted demoCallerMem

/-- Synthetic `FuelCut` + `TraitCallFrameV2026` loop canary over the
hand-written `ZcScanStep` state machine: both `overflowChecks = false`
(2 steps/iteration) and `overflowChecks = true` (3 steps/iteration via V2026
`evalScalarBinOp .subWithOverflow` + `assert`) satisfy the exact same fuel-free
`UniformWpWithinFuel` and `TerminatesWithinFuel` statement. -/
theorem canary_zerocopy_try_from_bytes_overflow_insertion_invariance
    (overflowChecks : Bool) :
    (∀ n, UniformWpWithinFuel (ZcScanStep overflowChecks)
            (zcLoopInv n) zcDoneInv zcPost) ∧
      ∀ n, n < scalarModulus 8 →
        TerminatesWithinFuel (ZcScanStep overflowChecks) zcPost
          ⟨.loopHead, n, entryMemWithCallerV2026 demoCallerMem⟩ := by
  let m₀ := entryMemWithCallerV2026 demoCallerMem
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have hExtCm₀ : extractCallerMemoryV2026 demoCallerMem m₀ = demoCallerMem := rfl
  have hBase :
      UniformWpWithinFuel (ZcScanStep overflowChecks)
        (zcLoopInv 0) zcDoneInv zcPost := by
    refine ⟨1, fun s ⟨hPc, hRem, _, hMem⟩ => ?_⟩
    cases s with
    | mk pc rem mem =>
      dsimp only at hPc hRem hMem
      subst hPc hRem hMem
      refine .inr ⟨⟨_, .done_zero⟩, fun r hr => ?_⟩
      cases hr with
      | done_zero => exact ⟨rfl, rfl, rfl⟩
      | checked_sub _ hPos _ => nomatch hPos
  have hAtCall :
      ∀ k, k < scalarModulus 8 →
        WpUntilFuel (ZcScanStep overflowChecks)
          (fun s' => zcLoopInv k s' ∨ zcDoneInv s') zcPost 1
          ⟨.atTraitCall k, k + 1, m₀⟩ := by
    intro k hkLt
    let ds : List OpenCallArgDesc :=
      [ .sharedParamRef 16 8 false ptrParamP
      , .closedSliceRef false 1 1 ptrSliceB 16
      , .closedScalar usizeTyV2026 (.scalar ⟨k, 8⟩) ]
    have hV3 : checkScalarValV2026 (.scalar ⟨k, 8⟩) usizeTyV2026 = true := by
      change (Nat.beq 8 8 && Nat.blt k (scalarModulus 8)) = true
      rw [(nat_blt_iff k (scalarModulus 8)).mpr hkLt]
      rfl
    have hValidK : descListValidInMem m₀ ds = true := by
      change
        (SizedRefValidInMem m₀ false 16 8 (.ptr ptrParamP 8) &&
          ((OpenCallArgDesc.closedSliceRef false 1 1 ptrSliceB
              16).validInMem m₀ &&
            (checkScalarValV2026 (.scalar ⟨k, 8⟩) usizeTyV2026 && true))) = true
      rw [hV3]
      rfl
    have ⟨hMergeSelf, _, _⟩ :=
      mergeTraitCallMem_unchanged_of_descList (.scalar ⟨1, 1⟩) hCan₀ hValidK
    refine .inr ⟨⟨_, .trait_is_bit_valid_pass hMergeSelf⟩, fun r hr => ?_⟩
    cases hr with
    | trait_is_bit_valid_pass hM =>
      dsimp only at hM
      rw [hMergeSelf] at hM
      injection hM with hTup
      injection hTup with hMemEq _
      rw [← hMemEq]
      exact .inl ⟨rfl, rfl, hkLt, rfl⟩
    | trait_is_bit_valid_reject =>
      rw [hExtCm₀]
      exact .inl ⟨false, rfl⟩
  have hLoopAll :
      ∀ n, UniformWpWithinFuel (ZcScanStep overflowChecks)
        (zcLoopInv n) zcDoneInv zcPost := by
    apply UniformWpWithinFuel.loop_nat hBase
    cases overflowChecks with
    | false =>
      refine ⟨2, fun k s ⟨hPc, hRem, hLt, hMem⟩ => ?_⟩
      cases s with
      | mk pc rem mem =>
        dsimp only at hPc hRem hMem
        subst hPc hRem hMem
        have hkLt : k < scalarModulus 8 :=
          Nat.lt_trans (Nat.lt_succ_self k) hLt
        refine .inr ⟨⟨_, .unchecked_dec rfl⟩, fun r hr => ?_⟩
        cases hr with
        | unchecked_dec _ => exact hAtCall k hkLt
        | checked_sub hC _ _ => nomatch hC
    | true =>
      refine ⟨3, fun k s ⟨hPc, hRem, hLt, hMem⟩ => ?_⟩
      cases s with
      | mk pc rem mem =>
        dsimp only at hPc hRem hMem
        subst hPc hRem hMem
        have hkLt : k < scalarModulus 8 :=
          Nat.lt_trans (Nat.lt_succ_self k) hLt
        have hSubOk :=
          evalScalarBinOp_subWithOverflow_unsigned_ok
            (by decide : 0 < 8) (Nat.succ_le_succ (Nat.zero_le k)) hLt
            [] emptyMemory
        have hSubSimp : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
        rw [hSubSimp] at hSubOk
        refine .inr ⟨⟨_, .checked_sub rfl (Nat.zero_lt_succ k) hSubOk⟩,
          fun r hr => ?_⟩
        cases hr with
        | unchecked_dec hU => nomatch hU
        | checked_sub _ _ hA =>
          rw [hSubOk] at hA
          injection hA with hValEq _ _
          injection hValEq with _ hListEq
          injection hListEq with hSvEq hTailEq
          injection hTailEq with hFlagEq _
          injection hSvEq with hSv
          injection hFlagEq with hFlagSc
          injection hFlagSc with hOvf _
          subst hSv hOvf
          refine .inr ⟨⟨_, .checked_assert_ok⟩, fun r2 hr2 => ?_⟩
          cases hr2 with
          | checked_assert_ok => exact hAtCall k hkLt
  refine ⟨hLoopAll, fun n hnLt => ?_⟩
  have hDoneToRet :
      UniformWpWithinFuel (ZcScanStep overflowChecks)
        zcDoneInv (fun _ => False) zcPost := by
    refine ⟨1, fun s ⟨hPc, hRem, hMem⟩ => ?_⟩
    cases s with
    | mk pc rem mem =>
      dsimp only at hPc hRem hMem
      subst hPc hRem hMem
      refine .inr ⟨⟨_, .return_true⟩, fun r hr => ?_⟩
      cases hr with
      | return_true =>
        rw [hExtCm₀]
        exact .inl ⟨true, rfl⟩
  have ⟨fTotal, hfTotal⟩ := (hLoopAll n).bind_block hDoneToRet
  exact (terminatesWithinFuel_iff _ _ _).mpr
    ⟨fTotal, hfTotal _ ⟨rfl, rfl, hnLt, rfl⟩⟩

/-! ## 4. Fresh Callee Allocation Remapping Canary -/

/-- Fresh callee-side allocation whose id `3` collides with the caller's
low allocation-id namespace (`3 < m₀.nextAllocId = 14`). -/
def calleeFreshAlloc : V2026ByteAlloc :=
  { allocId := 3
  , alignBytes := 8
  , mutability := .mut
  , bytes := sampleInitBytes 4 0x42
  , live := true }

/-- Positive Canary 5: a `[&mut H]` callee that leaves `H` untouched but
returns a pointer (and an aggregate fat-slice value) into a *fresh* callee
allocation whose id `3` lies below the caller's `nextAllocId`.
`mergeTraitCallMem` remaps the allocation to the fresh caller id
`14 = m₀.nextAllocId`, rewrites both thin pointers and nested aggregate
pointers `⟨3, 0⟩ → ⟨14, 0⟩`, leaves no allocation at the colliding id `3`, and
produces a canonical `MemFrameExtV2026 keepAll` extension (also verified via
the general `mergeTraitCallMem_memFrameExt_unprojected` theorem). -/
theorem canary_fresh_callee_alloc_remapped :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let dsMut : List OpenCallArgDesc := [.mutParamRef 16 8 ptrMutH]
    let spans := descListSpans dsMut
    let callCm := projectTraitCallMem m₀ spans
    let cm' : V2026CallerMem := ⟨callCm.allocs ++ [calleeFreshAlloc]⟩
    let m₂ : V2026ByteMem :=
      { nextAllocId := m₀.nextAllocId + 1
        allocs := m₀.allocs ++ [{ calleeFreshAlloc with allocId := 14 }] }
    m₀.nextAllocId = 14 ∧
      (∃ cm₂,
        mergeTraitCallMem m₀ spans callCm cm' (.ptr ⟨3, 0⟩ 8) =
          some (m₂, cm₂, .ptr ⟨14, 0⟩ 8) ∧
        mergeTraitCallMem m₀ spans callCm cm'
          (.aggregate 0 [.ptr ⟨3, 0⟩ 8, .scalar ⟨4, 8⟩]) =
          some (m₂, cm₂, .aggregate 0 [.ptr ⟨14, 0⟩ 8, .scalar ⟨4, 8⟩])) ∧
      findV2026Alloc 14 m₂.allocs = some { calleeFreshAlloc with allocId := 14 } ∧
      findV2026Alloc 3 m₂.allocs = none ∧
      CanonicalMemV2026 m₂ ∧
      MemFrameExtV2026 keepAll m₀ m₂ := by
  intro m₀ dsMut spans callCm cm' m₂
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have ⟨hExt, hFind⟩ :=
    append_fresh_alloc_memFrameExt keepAll (alignBytes := 8)
      (mutability := .mut) (bs := sampleInitBytes 4 0x42) hCan₀
      ((nat_blt_iff _ _).mp rfl) (by decide) (by decide)
  exact ⟨rfl, ⟨_, rfl, rfl⟩, hFind, rfl, hExt.canonRight, hExt⟩

/-- Positive Canary 6: callee-agnostic read-only trait call. For the
read-only signature `[&P, &[u8], usize]` and ANY callee post-state `cm'` and
return value accepted by `mergeTraitCallMem` (via the general
`mergeTraitCallMem_readOnly_descList_memFrameExt_keepAll`), the caller memory
is a `MemFrameExtV2026 keepAll` extension, the caller-visible snapshot is
unchanged, and all three arguments remain valid. Non-vacuity: both the
identity callee and a callee that allocates a fresh (colliding-id) buffer are
accepted. -/
theorem canary_callee_agnostic_readonly_trait_call :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let dsRo : List OpenCallArgDesc :=
      [ .sharedParamRef 16 8 false ptrParamP
      , .closedSliceRef false 1 1 ptrSliceB 16
      , .closedScalar usizeTyV2026 (.scalar ⟨512, 8⟩) ]
    let spans := descListSpans dsRo
    let callCm := projectTraitCallMem m₀ spans
    (∀ (cm' cm₂ : V2026CallerMem) (retVal ret₂ : Value) (m₂ : V2026ByteMem),
      mergeTraitCallMem m₀ spans callCm cm' retVal = some (m₂, cm₂, ret₂) →
      MemFrameExtV2026 keepAll m₀ m₂ ∧
        extractCallerMemoryV2026 demoCallerMem m₂ = demoCallerMem ∧
        descListValidInMem m₂ dsRo = true) ∧
      (∃ m₂ cm₂, mergeTraitCallMem m₀ spans callCm callCm .unit =
        some (m₂, cm₂, .unit)) ∧
      (∃ m₂ cm₂, mergeTraitCallMem m₀ spans callCm
          ⟨callCm.allocs ++ [calleeFreshAlloc]⟩ (.ptr ⟨3, 0⟩ 8) =
        some (m₂, cm₂, .ptr ⟨14, 0⟩ 8)) := by
  intro m₀ dsRo spans callCm
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have hValid : descListValidInMem m₀ dsRo = true := rfl
  have hKeptDemo :
      ∀ a, a ∈ demoCallerMem.allocs →
        keepAll a.allocId = true ∧
          (findV2026Alloc a.allocId m₀.allocs).isSome = true := by
    intro a ha
    cases ha with
    | head _ => exact ⟨rfl, rfl⟩
    | tail _ h1 =>
      cases h1 with
      | head _ => exact ⟨rfl, rfl⟩
      | tail _ h2 =>
        cases h2 with
        | head _ => exact ⟨rfl, rfl⟩
        | tail _ h3 =>
          cases h3 with
          | head _ => exact ⟨rfl, rfl⟩
          | tail _ h4 => nomatch h4
  refine ⟨fun cm' cm₂ retVal ret₂ m₂ hM => ?_, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  have hExt : MemFrameExtV2026 keepAll m₀ m₂ :=
    mergeTraitCallMem_readOnly_descList_memFrameExt_keepAll hCan₀ hValid rfl hM
  have hEq₀ : extractCallerMemoryV2026 demoCallerMem m₀ = demoCallerMem := rfl
  exact ⟨hExt,
         (hExt.extractCallerMemoryV2026_eq hKeptDemo).trans hEq₀,
         descListValidInMem_mono_memFrameExt hExt (fun _ _ => rfl) hValid⟩

/-- Positive Canary 7: callee-agnostic mutable-head trait call. For `[&mut H, &[u8]]`
and ANY callee post-state `cm'` accepted by `mergeTraitCallMem` (via Theorem 6h
`mergeTraitCallMem_mut_head_descList_memFrameExt_keepExcept`), caller memory is
a `MemFrameExtV2026 (keepExcept 12)` extension, both arguments remain valid, and
every byte of allocation `12` outside `[8, 24)` is preserved verbatim.
Non-vacuity: both a window-mutating callee and a window-mutating callee that
also allocates a colliding fresh buffer (`id = 3 → 14`) are accepted. -/
theorem canary_callee_agnostic_mut_head_trait_call :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let dsMut : List OpenCallArgDesc :=
      [ .mutParamRef 16 8 ptrMutH
      , .closedSliceRef false 1 1 ptrSliceB 16 ]
    let spans := descListSpans dsMut
    let callCm := projectTraitCallMem m₀ spans
    let cmMut := updateCallerAllocWindow callCm 12 8 (sampleInitBytes 16 0x7E)
    (∀ (cm' cm₂ : V2026CallerMem) (retVal ret₂ : Value) (m₂ : V2026ByteMem),
      mergeTraitCallMem m₀ spans callCm cm' retVal = some (m₂, cm₂, ret₂) →
      MemFrameExtV2026 (keepExcept 12) m₀ m₂ ∧
        descListValidInMem m₂ dsMut = true ∧
        ∃ aH2,
          findV2026Alloc 12 m₂.allocs = some aH2 ∧
          aH2.bytes.length = 24 ∧
          ∀ i : Nat, (i < 8 ∨ 24 ≤ i) →
            (aH2.bytes.drop i).head? = (callerHasherAlloc.bytes.drop i).head?) ∧
      (∃ m₂ cm₂, mergeTraitCallMem m₀ spans callCm cmMut .unit =
        some (m₂, cm₂, .unit)) ∧
      (∃ m₂ cm₂, mergeTraitCallMem m₀ spans callCm
          ⟨cmMut.allocs ++ [calleeFreshAlloc]⟩ (.ptr ⟨3, 0⟩ 8) =
        some (m₂, cm₂, .ptr ⟨14, 0⟩ 8)) := by
  intro m₀ dsMut spans callCm cmMut
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have hValid : descListValidInMem m₀ dsMut = true := rfl
  refine ⟨fun cm' cm₂ retVal ret₂ m₂ hM => ?_, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  have ⟨hExt, hV2, hH⟩ :=
    mergeTraitCallMem_mut_head_descList_memFrameExt_keepExcept hCan₀ hValid rfl hM
  have ⟨aH2, hFH2, _, _, _, hLen, hOut⟩ := hH callerHasherAlloc rfl
  exact ⟨hExt, hV2, aH2, hFH2, hLen.trans rfl, hOut⟩

/-! ## 5. Negative Non-Vacuity Canaries (All 6 Guard Refutations) -/

/-- Negative Canary 1: Passing `[&mut H, &[u8]]` with overlapping non-empty byte
ranges on the same allocation `12` (`[8, 24)` vs. `[16, 20)`) is rejected by
`openTraitSpansCompatible`, while the adjacent disjoint slice `[24, 28)` on the
same allocation is accepted (the rejection is caused by the overlap alone). -/
theorem neg_aliasing_mut_and_slice_rejected :
    let dsBad : List OpenCallArgDesc :=
      [ .mutParamRef 16 8 ⟨12, 8⟩
      , .closedSliceRef false 1 1 ⟨12, 16⟩ 4 ]
    let dsAdj : List OpenCallArgDesc :=
      [ .mutParamRef 16 8 ⟨12, 8⟩
      , .closedSliceRef false 1 1 ⟨12, 24⟩ 4 ]
    openTraitSpansCompatible (descListSpans dsBad) = false ∧
      openTraitSpansCompatible (descListSpans dsAdj) = true := by
  intro dsBad dsAdj
  exact ⟨rfl, rfl⟩

/-- Negative Canary 2: Overlapping a shared interior-mutable `&CellP`
(`hasUnsafeCell = true`) with a read-only `&[u8]` on the same allocation sets
`openTraitSpansHasWrRoOverlap = true`, while the identical layout with a plain
`&P` (`hasUnsafeCell = false`) is not flagged. -/
theorem neg_shared_unsafeCell_and_ro_overlap_flagged :
    let dsWrRo : List OpenCallArgDesc :=
      [ .sharedParamRef 16 8 true ⟨10, 0⟩
      , .closedSliceRef false 1 1 ⟨10, 8⟩ 4 ]
    let dsRoRo : List OpenCallArgDesc :=
      [ .sharedParamRef 16 8 false ⟨10, 0⟩
      , .closedSliceRef false 1 1 ⟨10, 8⟩ 4 ]
    openTraitSpansHasWrRoOverlap (descListSpans dsWrRo) = true ∧
      openTraitSpansHasWrRoOverlap (descListSpans dsRoRo) = false := by
  intro dsWrRo dsRoRo
  exact ⟨rfl, rfl⟩

/-- Negative Canary 3: Mutating a byte inside a read-only `&P`
(`hasUnsafeCell = false`) span in `cm'` causes `mergeTraitCallMem` to reject
the post-state with `none`, while re-writing the identical byte `0xAA` at the
same position is accepted as the identity merge. -/
theorem neg_mutating_readonly_span_rejected_by_merge :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let dsRo : List OpenCallArgDesc := [.sharedParamRef 16 8 false ptrParamP]
    let spans := descListSpans dsRo
    let callCm := projectTraitCallMem m₀ spans
    let cmBad := updateCallerAllocWindow callCm 10 0 [.init 0xFF none]
    let cmSame := updateCallerAllocWindow callCm 10 0 [.init 0xAA none]
    mergeTraitCallMem m₀ spans callCm cmBad .unit = none ∧
      mergeTraitCallMem m₀ spans callCm cmSame .unit =
        some (m₀, cmSame, .unit) := by
  intro m₀ dsRo spans callCm cmBad cmSame
  exact ⟨rfl, rfl⟩

/-- Negative Canary 4: Mutating a byte of `aidH = 12` *outside* the `[8, 24)`
window of `&mut H` (at offset `0`) causes `mergeTraitCallMem` to reject the
post-state with `none`, while the identical byte write at offset `8` (inside
the window) is accepted. -/
theorem neg_mutating_outside_mut_window_rejected_by_merge :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let dsMut : List OpenCallArgDesc := [.mutParamRef 16 8 ptrMutH]
    let spans := descListSpans dsMut
    let callCm := projectTraitCallMem m₀ spans
    let cmOutOfWindow := updateCallerAllocWindow callCm 12 0 [.init 0x99 none]
    let cmInWindow := updateCallerAllocWindow callCm 12 8 [.init 0x99 none]
    mergeTraitCallMem m₀ spans callCm cmOutOfWindow .unit = none ∧
      ∃ m₂, mergeTraitCallMem m₀ spans callCm cmInWindow .unit =
        some (m₂, cmInWindow, .unit) := by
  intro m₀ dsMut spans callCm cmOutOfWindow cmInWindow
  exact ⟨rfl, _, rfl⟩

/-- Negative Canary 5: Mutating or deallocating allocation `12` refutes
`MemFrameExtV2026 keepAll`, while the very same post-states satisfy
`MemFrameExtV2026 (keepExcept 12)` (the refutation is caused exactly by
keeping `12`). -/
theorem neg_memFrameExt_refuted_on_kept_mutation_or_dealloc :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    (∃ mWrite,
      writeV2026Bytes m₀ ⟨12, 0⟩ 1 [.init 0x77 none] = some mWrite ∧
        ¬ MemFrameExtV2026 keepAll m₀ mWrite ∧
        MemFrameExtV2026 (keepExcept 12) m₀ mWrite) ∧
    (∃ mDead,
      deallocateV2026Stack m₀ ⟨12, 0⟩ = some mDead ∧
        ¬ MemFrameExtV2026 keepAll m₀ mDead ∧
        MemFrameExtV2026 (keepExcept 12) m₀ mDead) := by
  intro m₀
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  let mWrite : V2026ByteMem :=
    { m₀ with
      allocs :=
        replaceV2026Alloc
          { callerHasherAlloc with
            bytes := [.init 0x77 none] ++
              callerHasherAlloc.bytes.drop 1 }
          m₀.allocs }
  let mDead : V2026ByteMem :=
    { m₀ with
      allocs :=
        replaceV2026Alloc { callerHasherAlloc with live := false }
          m₀.allocs }
  have hWrite : writeV2026Bytes m₀ ⟨12, 0⟩ 1 [.init 0x77 none] = some mWrite :=
    rfl
  have hDead : deallocateV2026Stack m₀ ⟨12, 0⟩ = some mDead := rfl
  have hUnkept : keepExcept 12 12 = false := rfl
  refine ⟨⟨mWrite, hWrite, fun hExt => ?_,
           writeV2026Bytes_unkept_memFrameExt hCan₀ hUnkept hWrite⟩,
          ⟨mDead, hDead, fun hExt => ?_,
           deallocateV2026Stack_unkept_memFrameExt hCan₀ hUnkept hDead⟩⟩
  · have hEq := hExt.findAlloc_eq rfl
      (rfl : findV2026Alloc 12 m₀.allocs = some callerHasherAlloc)
    have hFindW :
        findV2026Alloc 12 mWrite.allocs =
          some { callerHasherAlloc with
                 bytes := [.init 0x77 none] ++
                   callerHasherAlloc.bytes.drop 1 } := rfl
    rw [hFindW] at hEq
    injection hEq with hAllocEq
    have hHeadEq :
        (callerHasherAlloc.bytes.head?) =
          (([AbstractByte.init 0x77 none] ++
            callerHasherAlloc.bytes.drop 1).head?) :=
      congrArg (fun a => a.bytes.head?) hAllocEq.symm
    nomatch hHeadEq
  · have hEq := hExt.findAlloc_eq rfl
      (rfl : findV2026Alloc 12 m₀.allocs = some callerHasherAlloc)
    have hFindD :
        findV2026Alloc 12 mDead.allocs =
          some { callerHasherAlloc with live := false } := rfl
    rw [hFindD] at hEq
    injection hEq with hAllocEq
    have hLiveEq : callerHasherAlloc.live = false :=
      congrArg V2026ByteAlloc.live hAllocEq.symm
    nomatch hLiveEq

/-- Negative Canary 6: When `rem = 0`, the underflowing checked subtraction
`evalScalarBinOp .subWithOverflow ⟨0, 8⟩ ⟨1, 8⟩` sets `overflow = 1`, and the
`ZcScanStep true` state whose overflow flag is *derived from that evaluation*
(exactly as `checked_sub` computes it, `!Nat.beq ovfBit 0`) refutes
`TerminatesWithinFuel` against any postcondition forbidding `.aborted`. -/
theorem neg_subWithOverflow_underflow_refutes_non_abort_post :
    (∃ wrapped : ScalarInt,
      wrapped.sizeBytes = 8 ∧
      evalScalarBinOp .subWithOverflow ⟨0, 8⟩ ⟨1, 8⟩ [] emptyMemory false =
        .ok (.aggregate 0 [.scalar wrapped, .scalar ⟨1, 1⟩]) [] emptyMemory) ∧
    ∀ (sv : ScalarInt) (ovfBit : Nat),
      evalScalarBinOp .subWithOverflow ⟨0, 8⟩ ⟨1, 8⟩ [] emptyMemory false =
          .ok (.aggregate 0 [.scalar sv, .scalar ⟨ovfBit, 1⟩]) [] emptyMemory →
      ¬ TerminatesWithinFuel (ZcScanStep true)
          (fun out => ∃ v cm, out = .returned v cm)
          ⟨.afterSub sv (!Nat.beq ovfBit 0), 0,
            entryMemWithCallerV2026 demoCallerMem⟩ := by
  have hUnder :=
    evalScalarBinOp_subWithOverflow_unsigned_underflow
      (by decide : 0 < 8) (by decide : 0 < 1) [] emptyMemory
  refine ⟨hUnder, fun sv ovfBit hEval ⟨fuel, hFuel⟩ => ?_⟩
  have ⟨_, _, hW⟩ := hUnder
  rw [hW] at hEval
  injection hEval with hValEq _ _
  injection hValEq with _ hListEq
  injection hListEq with _ hTailEq
  injection hTailEq with hFlagEq _
  injection hFlagEq with hFlagSc
  injection hFlagSc with hOvf _
  subst hOvf
  cases fuel with
  | zero => nomatch hFuel
  | succ _ =>
    have hAb := hFuel.2 _ .checked_assert_abort
    cases hAb with
    | intro v hv =>
      cases hv with
      | intro cm hEq => nomatch hEq

end Anneal.Generic.TraitCallFrame.Canaries
