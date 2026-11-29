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
import Init.Data.BitVec.BasicAux
import Init.Data.UInt.BasicAux
import Init.Data.List.Basic
import Trusted.Rustc.V2026_06_01.Layout
import Trusted.Rustc.V2026_06_01.MirAst.Types
import Trusted.Rustc.V2026_06_01.MirAst.Body
import Trusted.Rustc.V2026_06_01.MirSemantics.State
import Trusted.Rustc.V2026_06_01.MirSemantics.Bytes
import Trusted.Rustc.V2026_06_01.MirSemantics.Places
import Anneal.InitLemmas
import Anneal.PureLift.SpatialMemV2026

/-!
# Kripke Memory-Frame Extension Preorder (`Anneal.Generic.MemFrameExtV2026`)

Standalone `theory/` (`prelude` + targeted `Init.*` +
`Trusted.Rustc.V2026_06_01.MirSemantics.{State,Bytes,Places}` +
`Anneal.PureLift.SpatialMemV2026`, trust base `⊆ [propext]`) Kripke
memory-extension preorder `MemFrameExtV2026 keep m m'` over `V2026ByteMem`:

1. **Canonical Memory & Preorder (`allocIdsValidV2026`, `CanonicalMemV2026`,
   `MemFrameExtV2026`):** Bundles positive `nextAllocId`, pairwise-distinct
   valid allocation metadata (`allocIdsValidV2026 []`), and strict
   `allocId < nextAllocId` freshness with byte-exact preservation of every
   allocation satisfying `keep aid = true`.
2. **Spatial Memory Preservation:** Proves `CanonicalMemV2026` and
   `MemFrameExtV2026` preservation across `allocV2026Stack`, fresh/unkept
   `deallocateV2026Stack`, and unkept `writeV2026Bytes` / `writeV2026Uninit` /
   `storeV2026Typed`, plus standalone `clearPaddingByMask` and
   `promoteStackBytes`.
3. **Read, Typed-Load, Slice, Global-Alloc Bridge, & Open-Reference
   Monotonicity:** Lifts `readV2026Bytes`, `loadV2026Typed`,
   `sliceRefCheckV2026`, `sliceFromRawPartsCheckV2026`,
   `extractCallerMemoryV2026` (with exact bridge from `CapturedAllocation` /
   `Memory.globals` via `lookupGlobalAlloc` and
   `globalAllocSliceToAbstractBytes`), `SizedRefValidInMem`, and
   `evalOpenRefReborrow` across `MemFrameExtV2026`.
-/

namespace Anneal.Generic

open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.InitLemmas
open Anneal.PureLift.SpatialMemV2026

/-! ## 1. Layout Bounds, Canonical Memory State, & Allocation-Id Filters -/

/-- Upper bound `2^63` (`isize::MAX + 1`) on 64-bit allocation byte sizes. -/
def isizeMaxBytesV2026 : Nat := 9223372036854775808

/-- Maximum Rust alignment in bytes (`2^29 = 536870912`). -/
def maxAlignBytesV2026 : Nat := 536870912

/-- Boolean membership negation on `List AllocId`. -/
def natNotElem (x : AllocId) (xs : List AllocId) : Bool :=
  List.foldr (fun y ih => !Nat.beq x y && ih) true xs

/-- Structural Boolean equality on `Trusted.Rustc.V2026_06_01.MirAst.Mutability`. -/
def mutabilityBeq : Mutability → Mutability → Bool
  | .not, .not => true
  | .mut, .mut => true
  | _, _ => false

theorem mutabilityBeq_refl : ∀ m : Mutability, mutabilityBeq m m = true
  | .not => rfl
  | .mut => rfl

/-- Validity predicate on `List V2026ByteAlloc`: non-zero, pairwise-distinct
allocation ids, `< isizeMaxBytesV2026` byte sizes, and alignments in
`[1, maxAlignBytesV2026]`. -/
def allocIdsValidV2026 (seen : List AllocId) (allocs : List V2026ByteAlloc) : Bool :=
  List.foldr
    (fun a ih seen =>
      !Nat.beq a.allocId 0 &&
        natNotElem a.allocId seen &&
        Nat.blt a.bytes.length isizeMaxBytesV2026 &&
        Nat.ble 1 a.alignBytes &&
        Nat.ble a.alignBytes maxAlignBytesV2026 &&
        ih (a.allocId :: seen))
    (fun _ => true)
    allocs seen

/-- Caller-visible snapshot of `V2026ByteAlloc` allocations. -/
structure V2026CallerMem where
  allocs : List V2026ByteAlloc

/-- Validity predicate on a `V2026CallerMem` snapshot. -/
def validCallerMemV2026 (cm : V2026CallerMem) : Bool :=
  allocIdsValidV2026 [] cm.allocs

/-- Maximum `allocId` appearing in `allocs` (`0` when empty). -/
def maxAllocIdV2026 (allocs : List V2026ByteAlloc) : AllocId :=
  List.foldr (fun a ih => Nat.max a.allocId ih) 0 allocs

/-- Maximum provenance `AllocId` embedded in `AbstractByte`s (`0` when none). -/
def maxByteProvAllocIdV2026 (bs : List AbstractByte) : AllocId :=
  List.foldr
    (fun b ih =>
      match b with
      | .uninit => ih
      | .init _ none => ih
      | .init _ (some (aid, _)) => Nat.max aid ih)
    0 bs

/-- Maximum byte-provenance `AllocId` across all allocations in `allocs`. -/
def maxAllocBytesProvIdV2026 (allocs : List V2026ByteAlloc) : AllocId :=
  List.foldr (fun a ih => Nat.max (maxByteProvAllocIdV2026 a.bytes) ih) 0 allocs

/-- Combined upper bound over allocation ids and embedded byte provenances. -/
def maxAllocAndProvIdV2026 (allocs : List V2026ByteAlloc) : AllocId :=
  Nat.max (maxAllocIdV2026 allocs) (maxAllocBytesProvIdV2026 allocs)

/-- Construct a canonical entry `V2026ByteMem` initialized from caller memory
`cm` with `nextAllocId` strictly above all allocation and provenance ids. -/
def entryMemWithCallerV2026 (cm : V2026CallerMem) : V2026ByteMem :=
  { nextAllocId := Nat.max 2 (maxAllocAndProvIdV2026 cm.allocs + 1)
    allocs := cm.allocs }

/-- Extract updated caller allocations from `m` in `orig` order (marking any
missing allocation dead). -/
def extractCallerAllocationsV2026 (m : V2026ByteMem)
    (allocs : List V2026ByteAlloc) : List V2026ByteAlloc :=
  List.foldr
    (fun a ih =>
      let updated :=
        match findV2026Alloc a.allocId m.allocs with
        | some a' => a'
        | none => { a with live := false }
      updated :: ih)
    [] allocs

/-- Extract post-execution `V2026CallerMem` for `orig` from `m`. -/
def extractCallerMemoryV2026 (orig : V2026CallerMem) (m : V2026ByteMem) :
    V2026CallerMem :=
  ⟨extractCallerAllocationsV2026 m orig.allocs⟩

/-- Embed a list of `CapturedAllocation`s into a `V2026CallerMem` using
`capturedAllocToByteAlloc`. -/
def callerMemOfGlobalsV2026 (globals : List CapturedAllocation) :
    V2026CallerMem :=
  ⟨globals.map capturedAllocToByteAlloc⟩

/-- Embed `Memory.globals` into a `V2026CallerMem`. -/
def callerMemOfMemoryV2026 (m : Memory) : V2026CallerMem :=
  callerMemOfGlobalsV2026 m.globals

/-- Well-formedness invariant on `V2026ByteMem`: `nextAllocId ≥ 1`,
`allocs` satisfies `allocIdsValidV2026 []`, and every recorded allocation id
lies strictly below `nextAllocId`. -/
structure CanonicalMemV2026 (m : V2026ByteMem) : Prop where
  nextAllocPos : 1 ≤ m.nextAllocId
  validAllocs : allocIdsValidV2026 [] m.allocs = true
  idsBelowNext : ∀ a, a ∈ m.allocs → a.allocId < m.nextAllocId

/-- Keep every allocation id (`MemFrameExtV2026 keepAll` forbids mutating or
deallocating any existing allocation while still permitting fresh appends). -/
def keepAll : AllocId → Bool := fun _ => true

/-- Keep no allocation ids (`MemFrameExtV2026 keepNone` tracks only
`CanonicalMemV2026` and `nextAllocId` monotonicity). -/
def keepNone : AllocId → Bool := fun _ => false

/-- Keep allocation ids strictly below `bound` (e.g., `keepBelow m₀.nextAllocId`
preserves all entry/caller allocations while letting callee stack promotions
at `≥ m₀.nextAllocId` be mutated and deallocated freely). -/
def keepBelow (bound : AllocId) : AllocId → Bool :=
  fun aid => Nat.blt aid bound

/-- Keep every allocation id except a single mutable target `targetId`. -/
def keepExcept (targetId : AllocId) : AllocId → Bool :=
  fun aid => !Nat.beq aid targetId

/-- Keep every allocation id currently present in `allocs`. -/
def keepInAllocs (allocs : List V2026ByteAlloc) : AllocId → Bool :=
  fun aid => (findV2026Alloc aid allocs).isSome

/-- Kripke memory-frame extension preorder parameterized by `keep`: both states
are canonical, `nextAllocId` advances monotonically, and every allocation in `m`
with `keep aid = true` resolves to the identical `V2026ByteAlloc` record in
`m'`. -/
structure MemFrameExtV2026 (keep : AllocId → Bool) (m m' : V2026ByteMem) :
    Prop where
  canonLeft : CanonicalMemV2026 m
  canonRight : CanonicalMemV2026 m'
  nextLe : m.nextAllocId ≤ m'.nextAllocId
  frameEq :
    ∀ aid a,
      keep aid = true →
      findV2026Alloc aid m.allocs = some a →
      findV2026Alloc aid m'.allocs = some a

theorem MemFrameExtV2026.refl (keep : AllocId → Bool) {m : V2026ByteMem}
    (hCan : CanonicalMemV2026 m) : MemFrameExtV2026 keep m m :=
  ⟨hCan, hCan, Nat.le_refl m.nextAllocId, fun _ _ _ hFind => hFind⟩

theorem MemFrameExtV2026.trans {keep : AllocId → Bool}
    {m₁ m₂ m₃ : V2026ByteMem}
    (h₁₂ : MemFrameExtV2026 keep m₁ m₂)
    (h₂₃ : MemFrameExtV2026 keep m₂ m₃) :
    MemFrameExtV2026 keep m₁ m₃ :=
  ⟨h₁₂.canonLeft,
   h₂₃.canonRight,
   Nat.le_trans h₁₂.nextLe h₂₃.nextLe,
   fun aid a hKeep hFind =>
     h₂₃.frameEq aid a hKeep (h₁₂.frameEq aid a hKeep hFind)⟩

theorem MemFrameExtV2026.antitone_keep {keep₁ keep₂ : AllocId → Bool}
    {m m' : V2026ByteMem}
    (hImpl : ∀ aid, keep₂ aid = true → keep₁ aid = true)
    (hExt : MemFrameExtV2026 keep₁ m m') :
    MemFrameExtV2026 keep₂ m m' :=
  ⟨hExt.canonLeft,
   hExt.canonRight,
   hExt.nextLe,
   fun aid a hKeep hFind => hExt.frameEq aid a (hImpl aid hKeep) hFind⟩

theorem MemFrameExtV2026.findAlloc_eq {keep : AllocId → Bool}
    {m m' : V2026ByteMem} {aid : AllocId} {a : V2026ByteAlloc}
    (hExt : MemFrameExtV2026 keep m m') (hKeep : keep aid = true)
    (hFind : findV2026Alloc aid m.allocs = some a) :
    findV2026Alloc aid m'.allocs = some a :=
  hExt.frameEq aid a hKeep hFind

/-! ## 2. `findV2026Alloc`, `allocIdsValidV2026`, & Entry-Memory Helpers -/

theorem nat_beq_false_of_ne_v2026 {a b : Nat} (hNe : a ≠ b) :
    Nat.beq a b = false := by
  cases hEq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hEq))

theorem nat_le_max_left_v2026 (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt =>
    rw [ite_false_of (Nat.not_le_of_gt hLt)]
    exact Nat.le_refl a
  | inr hLe =>
    rw [ite_true_of hLe]
    exact hLe

theorem nat_le_max_right_v2026 (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt =>
    rw [ite_false_of (Nat.not_le_of_gt hLt)]
    exact Nat.le_of_lt hLt
  | inr hLe =>
    rw [ite_true_of hLe]
    exact Nat.le_refl b

theorem natNotElem_cons_iff (x y : Nat) (ys : List Nat) :
    natNotElem x (y :: ys) = true ↔ (x ≠ y ∧ natNotElem x ys = true) := by
  change (!Nat.beq x y && natNotElem x ys) = true ↔
    (x ≠ y ∧ natNotElem x ys = true)
  constructor
  · intro h
    cases hEq : Nat.beq x y with
    | true => rw [hEq] at h; nomatch h
    | false =>
      rw [hEq] at h
      exact ⟨(fun hxy => by rw [hxy, nat_beq_refl] at hEq; nomatch hEq), h⟩
  · intro ⟨hNe, hTail⟩
    rw [nat_beq_false_of_ne_v2026 hNe]
    exact hTail

theorem natNotElem_iff_forall_ne (x : Nat) :
    ∀ xs : List Nat, natNotElem x xs = true ↔ ∀ y, y ∈ xs → x ≠ y
  | [] => ⟨(fun _ _ h => by nomatch h), (fun _ => rfl)⟩
  | y :: ys => by
    constructor
    · intro h z hz
      have ⟨hNe, hTail⟩ := (natNotElem_cons_iff x y ys).mp h
      cases hz with
      | head _ => exact hNe
      | tail _ hm => exact (natNotElem_iff_forall_ne x ys).mp hTail z hm
    · intro hAll
      exact (natNotElem_cons_iff x y ys).mpr
        ⟨hAll y (.head _),
         (natNotElem_iff_forall_ne x ys).mpr
           (fun z hz => hAll z (.tail _ hz))⟩

/-- Any allocation returned by `findV2026Alloc aid allocs` has
`a.allocId = aid` and belongs to `allocs`. -/
theorem findV2026Alloc_some_mem {aid : AllocId} :
    ∀ {allocs : List V2026ByteAlloc} {a : V2026ByteAlloc},
      findV2026Alloc aid allocs = some a → a.allocId = aid ∧ a ∈ allocs
  | [], _, h => by nomatch h
  | x :: xs, a, h => by
    unfold findV2026Alloc at h
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h
      injection h with hA
      subst hA
      exact ⟨Nat.eq_of_beq_eq_true hEq, .head _⟩
    | false =>
      rw [hEq] at h
      have ⟨hId, hIn⟩ := findV2026Alloc_some_mem h
      exact ⟨hId, .tail _ hIn⟩

theorem findV2026Alloc_none_of_forall_ne {aid : AllocId} :
    ∀ {allocs : List V2026ByteAlloc},
      (∀ a, a ∈ allocs → a.allocId ≠ aid) →
      findV2026Alloc aid allocs = none
  | [], _ => rfl
  | x :: xs, hNe => by
    unfold findV2026Alloc
    rw [nat_beq_false_of_ne_v2026 (hNe x (.head _))]
    exact findV2026Alloc_none_of_forall_ne (fun a ha => hNe a (.tail _ ha))

/-- In a canonical memory state, every id `≥ m.nextAllocId` is absent. -/
theorem findV2026Alloc_none_of_canonicalMem_ge {m : V2026ByteMem}
    {aid : AllocId} (hCan : CanonicalMemV2026 m) (hGe : m.nextAllocId ≤ aid) :
    findV2026Alloc aid m.allocs = none :=
  findV2026Alloc_none_of_forall_ne (fun a ha hEq => by
    have hLt := hCan.idsBelowNext a ha
    rw [hEq] at hLt
    exact Nat.not_lt_of_ge hGe hLt)

theorem findV2026Alloc_append_left {aid : AllocId} :
    ∀ {xs ys : List V2026ByteAlloc} {a : V2026ByteAlloc},
      findV2026Alloc aid xs = some a →
      findV2026Alloc aid (xs ++ ys) = some a
  | [], _, _, h => by nomatch h
  | x :: xs, ys, a, h => by
    unfold findV2026Alloc at h
    unfold findV2026Alloc
    dsimp only [List.cons_append]
    cases hEq : Nat.beq x.allocId aid with
    | true => rw [hEq] at h; exact h
    | false => rw [hEq] at h; exact findV2026Alloc_append_left h

theorem findV2026Alloc_append_of_none {aid : AllocId} :
    ∀ {xs ys : List V2026ByteAlloc},
      findV2026Alloc aid xs = none →
      findV2026Alloc aid (xs ++ ys) = findV2026Alloc aid ys
  | [], _, _ => rfl
  | x :: xs, ys, hNone => by
    change (if Nat.beq x.allocId aid then some x else findV2026Alloc aid xs) =
      none at hNone
    change (if Nat.beq x.allocId aid then some x
            else findV2026Alloc aid (xs ++ ys)) = findV2026Alloc aid ys
    cases hEq : Nat.beq x.allocId aid with
    | true => rw [hEq] at hNone; nomatch hNone
    | false =>
      rw [hEq] at hNone
      exact findV2026Alloc_append_of_none hNone

theorem findV2026Alloc_append_singleton_self {xs : List V2026ByteAlloc}
    {a : V2026ByteAlloc} (hNone : findV2026Alloc a.allocId xs = none) :
    findV2026Alloc a.allocId (xs ++ [a]) = some a := by
  rw [findV2026Alloc_append_of_none hNone]
  change (if Nat.beq a.allocId a.allocId then some a else none) = some a
  rw [nat_beq_refl a.allocId]
  rfl

theorem maxAllocIdV2026_le_of_mem :
    ∀ (allocs : List V2026ByteAlloc) (a : V2026ByteAlloc),
      a ∈ allocs → a.allocId ≤ maxAllocIdV2026 allocs
  | [], _, h => by nomatch h
  | x :: xs, _, .head _ => nat_le_max_left_v2026 x.allocId (maxAllocIdV2026 xs)
  | x :: xs, a, .tail _ hm =>
    Nat.le_trans (maxAllocIdV2026_le_of_mem xs a hm)
      (nat_le_max_right_v2026 x.allocId (maxAllocIdV2026 xs))

/-- `entryMemWithCallerV2026 cm` satisfies `CanonicalMemV2026` for every valid
`V2026CallerMem`. -/
theorem canonicalMemV2026_entryMemWithCallerV2026 {cm : V2026CallerMem}
    (hValid : validCallerMemV2026 cm = true) :
    CanonicalMemV2026 (entryMemWithCallerV2026 cm) := by
  unfold entryMemWithCallerV2026
  refine ⟨?_, hValid, ?_⟩
  · exact Nat.le_trans (by decide : 1 ≤ 2)
      (nat_le_max_left_v2026 2 (maxAllocAndProvIdV2026 cm.allocs + 1))
  · intro a ha
    have h1 : a.allocId ≤ maxAllocIdV2026 cm.allocs :=
      maxAllocIdV2026_le_of_mem cm.allocs a ha
    have h2 : maxAllocIdV2026 cm.allocs ≤ maxAllocAndProvIdV2026 cm.allocs :=
      nat_le_max_left_v2026 (maxAllocIdV2026 cm.allocs)
        (maxAllocBytesProvIdV2026 cm.allocs)
    have hLt : a.allocId < maxAllocAndProvIdV2026 cm.allocs + 1 :=
      Nat.lt_succ_of_le (Nat.le_trans h1 h2)
    exact Nat.lt_of_lt_of_le hLt
      (nat_le_max_right_v2026 2 (maxAllocAndProvIdV2026 cm.allocs + 1))

theorem allocIdsValidV2026_head_props {seen : List AllocId}
    {x : V2026ByteAlloc} {xs : List V2026ByteAlloc}
    (h : allocIdsValidV2026 seen (x :: xs) = true) :
    (!Nat.beq x.allocId 0) = true ∧
      natNotElem x.allocId seen = true ∧
      Nat.blt x.bytes.length isizeMaxBytesV2026 = true ∧
      Nat.ble 1 x.alignBytes = true ∧
      Nat.ble x.alignBytes maxAlignBytesV2026 = true ∧
      allocIdsValidV2026 (x.allocId :: seen) xs = true := by
  unfold allocIdsValidV2026 at h
  have hL5 := bool_and_left h
  have hTail := bool_and_right h
  have hL4 := bool_and_left hL5
  have hAlHi := bool_and_right hL5
  have hL3 := bool_and_left hL4
  have hAlLo := bool_and_right hL4
  have hL2 := bool_and_left hL3
  have hSz := bool_and_right hL3
  exact ⟨bool_and_left hL2, bool_and_right hL2, hSz, hAlLo, hAlHi, hTail⟩

theorem allocIdsValidV2026_mk_cons {seen : List AllocId}
    {x : V2026ByteAlloc} {xs : List V2026ByteAlloc}
    (hNz : (!Nat.beq x.allocId 0) = true)
    (hNot : natNotElem x.allocId seen = true)
    (hSz : Nat.blt x.bytes.length isizeMaxBytesV2026 = true)
    (hAlLo : Nat.ble 1 x.alignBytes = true)
    (hAlHi : Nat.ble x.alignBytes maxAlignBytesV2026 = true)
    (hTail : allocIdsValidV2026 (x.allocId :: seen) xs = true) :
    allocIdsValidV2026 seen (x :: xs) = true := by
  dsimp only [allocIdsValidV2026, List.foldr]
  rw [hNz, hNot, hSz, hAlLo, hAlHi]
  exact hTail

theorem allocIdsValidV2026_append_singleton :
    ∀ (seen : List AllocId) (xs : List V2026ByteAlloc) (a : V2026ByteAlloc),
      allocIdsValidV2026 seen xs = true →
      a.allocId ≠ 0 →
      natNotElem a.allocId seen = true →
      (∀ x, x ∈ xs → a.allocId ≠ x.allocId) →
      a.bytes.length < isizeMaxBytesV2026 →
      1 ≤ a.alignBytes →
      a.alignBytes ≤ maxAlignBytesV2026 →
      allocIdsValidV2026 seen (xs ++ [a]) = true
  | seen, [], a, _, hNz, hNotSeen, _, hSz, hAlLo, hAlHi => by
    dsimp only [List.nil_append]
    exact allocIdsValidV2026_mk_cons
      (by rw [nat_beq_false_of_ne_v2026 hNz]; rfl)
      hNotSeen
      ((nat_blt_iff a.bytes.length isizeMaxBytesV2026).mpr hSz)
      ((nat_ble_iff 1 a.alignBytes).mpr hAlLo)
      ((nat_ble_iff a.alignBytes maxAlignBytesV2026).mpr hAlHi)
      rfl
  | seen, x :: xs, a, hValid, hNz, hNotSeen, hDisj, hSz, hAlLo, hAlHi => by
    dsimp only [List.cons_append]
    have ⟨hxNz, hxNot, hxSz, hxAlLo, hxAlHi, hTail⟩ :=
      allocIdsValidV2026_head_props hValid
    have hNeHead : a.allocId ≠ x.allocId := hDisj x (.head _)
    have hNotCons : natNotElem a.allocId (x.allocId :: seen) = true :=
      (natNotElem_cons_iff a.allocId x.allocId seen).mpr ⟨hNeHead, hNotSeen⟩
    exact allocIdsValidV2026_mk_cons hxNz hxNot hxSz hxAlLo hxAlHi
      (allocIdsValidV2026_append_singleton (x.allocId :: seen) xs a hTail hNz
        hNotCons (fun y hy => hDisj y (.tail _ hy)) hSz hAlLo hAlHi)

theorem findV2026Alloc_replaceV2026Alloc_ne {aid : AllocId}
    {a' : V2026ByteAlloc} (hNe : aid ≠ a'.allocId) :
    ∀ xs : List V2026ByteAlloc,
      findV2026Alloc aid (replaceV2026Alloc a' xs) = findV2026Alloc aid xs
  | [] => rfl
  | x :: xs => by
    unfold replaceV2026Alloc
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      change findV2026Alloc aid (a' :: xs) = findV2026Alloc aid (x :: xs)
      have hxEq : x.allocId = a'.allocId := Nat.eq_of_beq_eq_true hEq
      have hBeqA' : Nat.beq a'.allocId aid = false :=
        nat_beq_false_of_ne_v2026 (fun h => hNe h.symm)
      have hBeqX : Nat.beq x.allocId aid = false := by rw [hxEq]; exact hBeqA'
      change (if Nat.beq a'.allocId aid then some a'
              else findV2026Alloc aid xs) =
        (if Nat.beq x.allocId aid then some x else findV2026Alloc aid xs)
      rw [hBeqA', hBeqX]
      rfl
    | false =>
      change findV2026Alloc aid (x :: replaceV2026Alloc a' xs) =
        findV2026Alloc aid (x :: xs)
      change (if Nat.beq x.allocId aid then some x
              else findV2026Alloc aid (replaceV2026Alloc a' xs)) =
        (if Nat.beq x.allocId aid then some x else findV2026Alloc aid xs)
      cases Nat.beq x.allocId aid with
      | true => rfl
      | false => exact findV2026Alloc_replaceV2026Alloc_ne hNe xs

theorem findV2026Alloc_replaceV2026Alloc_self {a' : V2026ByteAlloc} :
    ∀ {xs : List V2026ByteAlloc} {a : V2026ByteAlloc},
      findV2026Alloc a'.allocId xs = some a →
      findV2026Alloc a'.allocId (replaceV2026Alloc a' xs) = some a'
  | [], _, h => by nomatch h
  | x :: xs, a, h => by
    change (if Nat.beq x.allocId a'.allocId then some x
            else findV2026Alloc a'.allocId xs) = some a at h
    unfold replaceV2026Alloc
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      change (if Nat.beq a'.allocId a'.allocId then some a'
              else findV2026Alloc a'.allocId xs) = some a'
      rw [nat_beq_refl a'.allocId]
      rfl
    | false =>
      rw [hEq] at h
      change (if Nat.beq x.allocId a'.allocId then some x
              else findV2026Alloc a'.allocId (replaceV2026Alloc a' xs)) =
        some a'
      rw [hEq]
      exact findV2026Alloc_replaceV2026Alloc_self h

theorem mem_replaceV2026Alloc_or {a' : V2026ByteAlloc} :
    ∀ {xs : List V2026ByteAlloc} {y : V2026ByteAlloc},
      y ∈ replaceV2026Alloc a' xs → y = a' ∨ y ∈ xs
  | [], _, h => by nomatch h
  | x :: xs, y, h => by
    unfold replaceV2026Alloc at h
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      rw [hEq] at h
      cases h with
      | head _ => exact .inl rfl
      | tail _ hm => exact .inr (.tail _ hm)
    | false =>
      rw [hEq] at h
      cases h with
      | head _ => exact .inr (.head _)
      | tail _ hm =>
        cases mem_replaceV2026Alloc_or hm with
        | inl hA => exact .inl hA
        | inr hm' => exact .inr (.tail _ hm')

theorem allocIdsValidV2026_replaceV2026Alloc {a' : V2026ByteAlloc}
    (hSz : a'.bytes.length < isizeMaxBytesV2026)
    (hAlLo : 1 ≤ a'.alignBytes)
    (hAlHi : a'.alignBytes ≤ maxAlignBytesV2026) :
    ∀ (seen : List AllocId) (xs : List V2026ByteAlloc),
      allocIdsValidV2026 seen xs = true →
      allocIdsValidV2026 seen (replaceV2026Alloc a' xs) = true
  | _, [], _ => rfl
  | seen, x :: xs, hValid => by
    have ⟨hxNz, hxNot, hxSz, hxAlLo, hxAlHi, hTail⟩ :=
      allocIdsValidV2026_head_props hValid
    unfold replaceV2026Alloc
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      change allocIdsValidV2026 seen (a' :: xs) = true
      have hxId : x.allocId = a'.allocId := Nat.eq_of_beq_eq_true hEq
      rw [hxId] at hxNz hxNot hTail
      exact allocIdsValidV2026_mk_cons hxNz hxNot
        ((nat_blt_iff a'.bytes.length isizeMaxBytesV2026).mpr hSz)
        ((nat_ble_iff 1 a'.alignBytes).mpr hAlLo)
        ((nat_ble_iff a'.alignBytes maxAlignBytesV2026).mpr hAlHi)
        hTail
    | false =>
      change allocIdsValidV2026 seen (x :: replaceV2026Alloc a' xs) = true
      exact allocIdsValidV2026_mk_cons hxNz hxNot hxSz hxAlLo hxAlHi
        (allocIdsValidV2026_replaceV2026Alloc hSz hAlLo hAlHi
          (x.allocId :: seen) xs hTail)

theorem allocIdsValidV2026_bounds_of_mem :
    ∀ (seen : List AllocId) (xs : List V2026ByteAlloc) (a : V2026ByteAlloc),
      allocIdsValidV2026 seen xs = true →
      a ∈ xs →
      a.bytes.length < isizeMaxBytesV2026 ∧
        1 ≤ a.alignBytes ∧ a.alignBytes ≤ maxAlignBytesV2026
  | _, [], _, _, ha => by nomatch ha
  | seen, x :: xs, _, hValid, .head _ => by
    have ⟨_, _, hSz, hAlLo, hAlHi, _⟩ := allocIdsValidV2026_head_props hValid
    exact ⟨(nat_blt_iff x.bytes.length isizeMaxBytesV2026).mp hSz,
           (nat_ble_iff 1 x.alignBytes).mp hAlLo,
           (nat_ble_iff x.alignBytes maxAlignBytesV2026).mp hAlHi⟩
  | seen, x :: xs, a, hValid, .tail _ hm => by
    have ⟨_, _, _, _, _, hTail⟩ := allocIdsValidV2026_head_props hValid
    exact allocIdsValidV2026_bounds_of_mem (x.allocId :: seen) xs a hTail hm

/-! ## 3. Stack Allocation, Local Promotion, Deallocation, & Unkept Writes -/

theorem list_replicate_length_v2026 {α : Type} :
    ∀ (n : Nat) (v : α), (List.replicate n v).length = n
  | 0, _ => rfl
  | n + 1, v => congrArg Nat.succ (list_replicate_length_v2026 n v)

/-- Appending a fresh allocation at `m.nextAllocId` preserves `CanonicalMemV2026`
and `MemFrameExtV2026 keep` for every predicate `keep`. -/
theorem append_fresh_alloc_memFrameExt (keep : AllocId → Bool)
    {m : V2026ByteMem} {alignBytes : Nat} {mutability : Mutability}
    {bs : List AbstractByte}
    (hCan : CanonicalMemV2026 m)
    (hSz : bs.length < isizeMaxBytesV2026)
    (hAlLo : 1 ≤ alignBytes)
    (hAlHi : alignBytes ≤ maxAlignBytesV2026) :
    let alloc : V2026ByteAlloc := {
      allocId := m.nextAllocId
      alignBytes := alignBytes
      mutability := mutability
      bytes := bs
      live := true
    }
    let m' : V2026ByteMem := {
      nextAllocId := m.nextAllocId + 1
      allocs := m.allocs ++ [alloc]
    }
    MemFrameExtV2026 keep m m' ∧
      findV2026Alloc m.nextAllocId m'.allocs = some alloc := by
  intro alloc m'
  have hNz : m.nextAllocId ≠ 0 := by
    intro hZero
    have hPos := hCan.nextAllocPos
    rw [hZero] at hPos
    nomatch hPos
  have hDisj : ∀ x, x ∈ m.allocs → m.nextAllocId ≠ x.allocId := by
    intro x hx hEq
    have hLt := hCan.idsBelowNext x hx
    rw [← hEq] at hLt
    exact Nat.lt_irrefl m.nextAllocId hLt
  have hValid' : allocIdsValidV2026 [] m'.allocs = true :=
    allocIdsValidV2026_append_singleton [] m.allocs alloc hCan.validAllocs
      hNz rfl hDisj hSz hAlLo hAlHi
  have hBelow' : ∀ a, a ∈ m'.allocs → a.allocId < m'.nextAllocId := by
    intro a ha
    have hMemAppend :
        ∀ (xs : List V2026ByteAlloc),
          a ∈ xs ++ [alloc] → a ∈ xs ∨ a = alloc := by
      intro xs hIn
      induction xs with
      | nil =>
        cases hIn with
        | head _ => exact .inr rfl
        | tail _ ht => nomatch ht
      | cons y ys ih =>
        cases hIn with
        | head _ => exact .inl (.head _)
        | tail _ ht =>
          cases ih ht with
          | inl hInYs => exact .inl (.tail _ hInYs)
          | inr hEqA => exact .inr hEqA
    cases hMemAppend m.allocs ha with
    | inl hOld =>
      exact Nat.lt_trans (hCan.idsBelowNext a hOld)
        (Nat.lt_succ_self m.nextAllocId)
    | inr hNew =>
      rw [hNew]
      exact Nat.lt_succ_self m.nextAllocId
  have hCan' : CanonicalMemV2026 m' :=
    ⟨Nat.le_trans hCan.nextAllocPos (Nat.le_succ m.nextAllocId),
     hValid', hBelow'⟩
  have hNone : findV2026Alloc alloc.allocId m.allocs = none :=
    findV2026Alloc_none_of_canonicalMem_ge hCan (Nat.le_refl m.nextAllocId)
  exact ⟨⟨hCan, hCan', Nat.le_succ m.nextAllocId,
          fun _ _ _ hFind => findV2026Alloc_append_left hFind⟩,
         findV2026Alloc_append_singleton_self hNone⟩

/-- `allocV2026Stack m size alignBytes` preserves `MemFrameExtV2026 keep` for
every `keep` and resolves the fresh place `⟨m.nextAllocId, 0⟩` in the
post-state. -/
theorem allocV2026Stack_memFrameExt (keep : AllocId → Bool)
    {m : V2026ByteMem} {size alignBytes : Nat}
    (hCan : CanonicalMemV2026 m)
    (hSz : size < isizeMaxBytesV2026)
    (hAlLo : 1 ≤ alignBytes)
    (hAlHi : alignBytes ≤ maxAlignBytesV2026) :
    (allocV2026Stack m size alignBytes).1 = ⟨m.nextAllocId, 0⟩ ∧
      MemFrameExtV2026 keep m (allocV2026Stack m size alignBytes).2 ∧
      findV2026Alloc m.nextAllocId (allocV2026Stack m size alignBytes).2.allocs =
        some {
          allocId := m.nextAllocId
          alignBytes := alignBytes
          mutability := .mut
          bytes := List.replicate size .uninit
          live := true
        } := by
  have hSzRep : (List.replicate size AbstractByte.uninit).length <
      isizeMaxBytesV2026 := by
    rw [list_replicate_length_v2026]
    exact hSz
  have ⟨hExt, hFind⟩ :=
    append_fresh_alloc_memFrameExt keep (mutability := .mut) hCan hSzRep
      hAlLo hAlHi
  exact ⟨rfl, hExt, hFind⟩

/-- Standalone theory helper masking positions marked `false` in a boolean mask
to `AbstractByte.uninit` while leaving `true` positions and any trailing tail
unchanged. -/
def clearPaddingByMask (ms : List Bool) (bs : List AbstractByte) :
    List AbstractByte :=
  List.foldr
    (fun m ih bs =>
      match bs with
      | [] => []
      | b :: rest => (if m then b else .uninit) :: ih rest)
    (fun bs => bs)
    ms bs

theorem clearPaddingByMask_length :
    ∀ (ms : List Bool) (bs : List AbstractByte),
      (clearPaddingByMask ms bs).length = bs.length
  | [], _ => rfl
  | true :: _, [] => rfl
  | false :: _, [] => rfl
  | true :: ms, _ :: bs => congrArg Nat.succ (clearPaddingByMask_length ms bs)
  | false :: ms, _ :: bs => congrArg Nat.succ (clearPaddingByMask_length ms bs)

/-- Standalone theory helper appending a fresh mutable allocation initialized to
`bs` at `⟨m.nextAllocId, 0⟩`. -/
def promoteStackBytes (m : V2026ByteMem) (alignBytes : Nat)
    (bs : List AbstractByte) : V2026ByteMem × V2026MemPlace :=
  let id := m.nextAllocId
  let alloc : V2026ByteAlloc := {
    allocId := id
    alignBytes := alignBytes
    mutability := .mut
    bytes := bs
    live := true
  }
  ({ nextAllocId := id + 1, allocs := m.allocs ++ [alloc] }, ⟨id, 0⟩)

/-- `promoteStackBytes` preserves `MemFrameExtV2026` for every `keep` and
resolves the fresh allocation at `⟨m.nextAllocId, 0⟩`. -/
theorem promoteStackBytes_memFrameExt (keep : AllocId → Bool)
    {m : V2026ByteMem} {alignBytes : Nat} {bs : List AbstractByte}
    (hCan : CanonicalMemV2026 m)
    (hSz : bs.length < isizeMaxBytesV2026)
    (hAlLo : 1 ≤ alignBytes)
    (hAlHi : alignBytes ≤ maxAlignBytesV2026) :
    (promoteStackBytes m alignBytes bs).2 = ⟨m.nextAllocId, 0⟩ ∧
      MemFrameExtV2026 keep m (promoteStackBytes m alignBytes bs).1 ∧
      findV2026Alloc m.nextAllocId
          (promoteStackBytes m alignBytes bs).1.allocs =
        some {
          allocId := m.nextAllocId
          alignBytes := alignBytes
          mutability := .mut
          bytes := bs
          live := true
        } := by
  have ⟨hExt, hFind⟩ :=
    append_fresh_alloc_memFrameExt keep (mutability := .mut) hCan hSz
      hAlLo hAlHi
  exact ⟨rfl, hExt, hFind⟩

/-- Replacing an allocation in `m` with a same-id, valid-layout allocation `a'`
when `keep a'.allocId = false` preserves `CanonicalMemV2026` and
`MemFrameExtV2026`. -/
theorem replace_unkept_memFrameExt {keep : AllocId → Bool} {m : V2026ByteMem}
    {a a' : V2026ByteAlloc}
    (hCan : CanonicalMemV2026 m)
    (hFindA : findV2026Alloc a.allocId m.allocs = some a)
    (hIdEq : a'.allocId = a.allocId)
    (hSz : a'.bytes.length < isizeMaxBytesV2026)
    (hAlLo : 1 ≤ a'.alignBytes)
    (hAlHi : a'.alignBytes ≤ maxAlignBytesV2026)
    (hUnkept : keep a.allocId = false) :
    MemFrameExtV2026 keep m
      { m with allocs := replaceV2026Alloc a' m.allocs } := by
  have ⟨_, hMemA⟩ := findV2026Alloc_some_mem hFindA
  have hValid' :
      allocIdsValidV2026 [] (replaceV2026Alloc a' m.allocs) = true :=
    allocIdsValidV2026_replaceV2026Alloc hSz hAlLo hAlHi [] m.allocs
      hCan.validAllocs
  have hBelow' :
      ∀ b, b ∈ replaceV2026Alloc a' m.allocs →
        b.allocId < m.nextAllocId := by
    intro b hb
    cases mem_replaceV2026Alloc_or hb with
    | inl hEqB =>
      rw [hEqB, hIdEq]
      exact hCan.idsBelowNext a hMemA
    | inr hInM => exact hCan.idsBelowNext b hInM
  refine ⟨hCan, ⟨hCan.nextAllocPos, hValid', hBelow'⟩,
          Nat.le_refl m.nextAllocId, ?_⟩
  intro aid b hKeep hFind
  have hNe : aid ≠ a'.allocId := by
    intro hEq
    rw [hEq, hIdEq, hUnkept] at hKeep
    nomatch hKeep
  rw [findV2026Alloc_replaceV2026Alloc_ne hNe]
  exact hFind

/-- Deallocating an unkept stack allocation (`keep place.allocId = false`)
preserves `CanonicalMemV2026` and `MemFrameExtV2026 keep`. -/
theorem deallocateV2026Stack_unkept_memFrameExt {keep : AllocId → Bool}
    {m m' : V2026ByteMem} {place : V2026MemPlace}
    (hCan : CanonicalMemV2026 m) (hUnkept : keep place.allocId = false)
    (hDealloc : deallocateV2026Stack m place = some m') :
    MemFrameExtV2026 keep m m' := by
  unfold deallocateV2026Stack at hDealloc
  cases hOff : (place.offset != 0) with
  | true => rw [hOff] at hDealloc; nomatch hDealloc
  | false =>
    rw [hOff] at hDealloc
    dsimp only at hDealloc
    cases hFind : findV2026Alloc place.allocId m.allocs with
    | none => rw [hFind] at hDealloc; nomatch hDealloc
    | some a =>
      rw [hFind] at hDealloc
      dsimp only at hDealloc
      cases hMut : a.mutability with
      | not =>
        rw [hMut] at hDealloc
        dsimp only at hDealloc
        rw [Bool.not_false, Bool.or_true] at hDealloc
        nomatch hDealloc
      | «mut» =>
        rw [hMut] at hDealloc
        dsimp only at hDealloc
        cases hLive : a.live with
        | false => rw [hLive] at hDealloc; nomatch hDealloc
        | true =>
          rw [hLive] at hDealloc
          injection hDealloc with hM'
          rw [← hM']
          have ⟨hIdEq, hMemA⟩ := findV2026Alloc_some_mem hFind
          have ⟨hSz, hAlLo, hAlHi⟩ :=
            allocIdsValidV2026_bounds_of_mem [] m.allocs a hCan.validAllocs
              hMemA
          rw [← hIdEq] at hFind hUnkept
          exact replace_unkept_memFrameExt hCan hFind rfl hSz hAlLo hAlHi
            hUnkept

/-- Deallocating a fresh stack allocation (`bound ≤ place.allocId`) preserves
`MemFrameExtV2026 (keepBelow bound)`. -/
theorem deallocateV2026Stack_fresh_memFrameExt {bound : AllocId}
    {m m' : V2026ByteMem} {place : V2026MemPlace}
    (hCan : CanonicalMemV2026 m) (hFresh : bound ≤ place.allocId)
    (hDealloc : deallocateV2026Stack m place = some m') :
    MemFrameExtV2026 (keepBelow bound) m m' := by
  have hUnkept : keepBelow bound place.allocId = false :=
    (nat_blt_false_iff place.allocId bound).mpr hFresh
  exact deallocateV2026Stack_unkept_memFrameExt hCan hUnkept hDealloc

private theorem take_append_drop_len_v2026 {α : Type} :
    ∀ (off : Nat) (xs patch : List α),
      off + patch.length ≤ xs.length →
      (xs.take off ++ patch ++ xs.drop (off + patch.length)).length = xs.length
  | 0, xs, patch, hLe => by
    dsimp only [List.take, List.nil_append]
    rw [List.length_append]
    have hDrop :
        ∀ (n : Nat) (ys : List α), (ys.drop n).length = ys.length - n := by
      intro n ys
      induction n generalizing ys with
      | zero => exact (Nat.sub_zero ys.length).symm
      | succ k ih =>
        cases ys with
        | nil =>
          change ([] : List α).length = 0 - (k + 1)
          exact (Nat.zero_sub (k + 1)).symm
        | cons _ rest =>
          dsimp only [List.drop, List.length]
          rw [ih rest]
          exact (Nat.succ_sub_succ_eq_sub rest.length k).symm
    rw [Nat.zero_add] at hLe
    rw [Nat.zero_add, hDrop patch.length xs]
    exact Nat.add_sub_of_le hLe
  | _ + 1, [], _, hLe => by
    rw [Nat.succ_add] at hLe
    nomatch hLe
  | off + 1, x :: xs, patch, hLe => by
    dsimp only [List.take]
    have hLe' : off + patch.length ≤ xs.length := by
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe
    have hAssoc :
        (x :: xs.take off) ++ patch ++ (x :: xs).drop (off + 1 + patch.length) =
          x :: (xs.take off ++ patch ++ xs.drop (off + patch.length)) := by
      have hOff : off + 1 + patch.length = (off + patch.length) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 patch.length, ← Nat.add_assoc]
      rw [hOff]
      rfl
    rw [hAssoc]
    dsimp only [List.length]
    exact congrArg Nat.succ (take_append_drop_len_v2026 off xs patch hLe')

/-- Writing bytes into an unkept allocation (`keep place.allocId = false`)
preserves `CanonicalMemV2026` and `MemFrameExtV2026 keep`. -/
theorem writeV2026Bytes_unkept_memFrameExt {keep : AllocId → Bool}
    {m m' : V2026ByteMem} {place : V2026MemPlace} {reqAlign : Nat}
    {bytes : List AbstractByte}
    (hCan : CanonicalMemV2026 m) (hUnkept : keep place.allocId = false)
    (hWrite : writeV2026Bytes m place reqAlign bytes = some m') :
    MemFrameExtV2026 keep m m' := by
  unfold writeV2026Bytes at hWrite
  cases hEmp : bytes.isEmpty with
  | true => rw [hEmp] at hWrite; nomatch hWrite
  | false =>
    rw [hEmp] at hWrite
    dsimp only at hWrite
    cases hFind : findV2026Alloc place.allocId m.allocs with
    | none => rw [hFind] at hWrite; nomatch hWrite
    | some a =>
      rw [hFind] at hWrite
      dsimp only at hWrite
      cases hMut : a.mutability with
      | not =>
        rw [hMut] at hWrite
        dsimp only at hWrite
        rw [Bool.not_false, Bool.or_true, Bool.true_or, Bool.true_or] at hWrite
        nomatch hWrite
      | «mut» =>
        rw [hMut] at hWrite
        dsimp only at hWrite
        cases hGuard :
            (!a.live || !true ||
              !v2026InBounds a place.offset bytes.length ||
              !v2026Aligned a place.offset reqAlign) with
        | true => rw [hGuard] at hWrite; nomatch hWrite
        | false =>
          rw [hGuard] at hWrite
          injection hWrite with hEqM
          rw [← hEqM]
          have ⟨hG1, _⟩ := (bool_or_eq_false_iff _ _).mp hGuard
          have ⟨_, hNotOob⟩ := (bool_or_eq_false_iff _ _).mp hG1
          have hBounds : place.offset + bytes.length ≤ a.bytes.length :=
            (nat_ble_iff _ _).mp (bool_not_false_eq_true hNotOob)
          have ⟨hIdEq, hMemA⟩ := findV2026Alloc_some_mem hFind
          have ⟨hSzA, hAlLo, hAlHi⟩ :=
            allocIdsValidV2026_bounds_of_mem [] m.allocs a hCan.validAllocs
              hMemA
          have hNewLen :
              (a.bytes.take place.offset ++ bytes ++
                a.bytes.drop (place.offset + bytes.length)).length <
                  isizeMaxBytesV2026 := by
            rw [take_append_drop_len_v2026 place.offset a.bytes bytes hBounds]
            exact hSzA
          rw [← hIdEq] at hFind hUnkept
          exact replace_unkept_memFrameExt hCan hFind rfl hNewLen hAlLo hAlHi
            hUnkept

/-- `writeV2026Uninit` into an unkept allocation preserves
`MemFrameExtV2026 keep`. -/
theorem writeV2026Uninit_unkept_memFrameExt {keep : AllocId → Bool}
    {m m' : V2026ByteMem} {place : V2026MemPlace} {len reqAlign : Nat}
    (hCan : CanonicalMemV2026 m) (hUnkept : keep place.allocId = false)
    (hWrite : writeV2026Uninit m place len reqAlign = some m') :
    MemFrameExtV2026 keep m m' :=
  writeV2026Bytes_unkept_memFrameExt hCan hUnkept hWrite

/-- `storeV2026Typed` into an unkept allocation preserves
`MemFrameExtV2026 keep`. -/
theorem storeV2026Typed_unkept_memFrameExt {keep : AllocId → Bool}
    {layouts : LayoutTable} {ty : Ty} {m m' : V2026ByteMem}
    {place : V2026MemPlace} {reqAlign : Nat} {v : Value}
    (hCan : CanonicalMemV2026 m) (hUnkept : keep place.allocId = false)
    (hStore : storeV2026Typed layouts ty m place reqAlign v = some m') :
    MemFrameExtV2026 keep m m' := by
  unfold storeV2026Typed at hStore
  cases hEnc : encodeValueToBytes defaultCodecFuel layouts ty v with
  | none => rw [hEnc] at hStore; nomatch hStore
  | some bs =>
    rw [hEnc] at hStore
    exact writeV2026Bytes_unkept_memFrameExt hCan hUnkept hStore

/-! ## 4. Read, Typed-Load, Slice, CallerMemory, & Global-Alloc Bridge -/

theorem MemFrameExtV2026.readV2026Bytes_some {keep : AllocId → Bool}
    {m m' : V2026ByteMem} {place : V2026MemPlace} {len reqAlign : Nat}
    {bs : List AbstractByte}
    (hExt : MemFrameExtV2026 keep m m') (hKeep : keep place.allocId = true)
    (hRead : readV2026Bytes m place len reqAlign = some bs) :
    readV2026Bytes m' place len reqAlign = some bs := by
  unfold readV2026Bytes at hRead
  unfold readV2026Bytes
  cases hFind : findV2026Alloc place.allocId m.allocs with
  | none => rw [hFind] at hRead; nomatch hRead
  | some a =>
    rw [hFind] at hRead
    rw [hExt.findAlloc_eq hKeep hFind]
    exact hRead

theorem MemFrameExtV2026.loadV2026Typed_some {keep : AllocId → Bool}
    {layouts : LayoutTable} {ty : Ty} {m m' : V2026ByteMem}
    {place : V2026MemPlace} {len reqAlign : Nat} {v : Value}
    (hExt : MemFrameExtV2026 keep m m') (hKeep : keep place.allocId = true)
    (hLoad : loadV2026Typed layouts ty m place len reqAlign = some v) :
    loadV2026Typed layouts ty m' place len reqAlign = some v := by
  unfold loadV2026Typed at hLoad
  unfold loadV2026Typed
  cases hRead : readV2026Bytes m place len reqAlign with
  | none => rw [hRead] at hLoad; nomatch hLoad
  | some bs =>
    rw [hRead] at hLoad
    rw [hExt.readV2026Bytes_some hKeep hRead]
    exact hLoad

/-- Slice pointer validity check in `V2026ByteMem`:
- When `p.allocId = 0` (provenance-less dangling address): valid only for
  zero-byte slices (`len * elemSize = 0`) with non-null, `elemAlign`-aligned
  offset (`some none`).
- When `p.allocId ≠ 0`: resolves a live, in-bounds, `elemAlign`-aligned
  allocation in `m` (and `.mut` when `isMut = true`), returning `some (some a)`. -/
def sliceRefCheckV2026 (m : V2026ByteMem) (isMut : Bool)
    (elemSize elemAlign : Nat) (p : ProvenancePtr) (len : Nat) :
    Option (Option V2026ByteAlloc) :=
  let totalBytes := len * elemSize
  if !Nat.blt totalBytes isizeMaxBytesV2026 ||
      !Nat.ble 1 elemAlign || !Nat.ble elemAlign maxAlignBytesV2026 then
    none
  else if Nat.beq p.allocId 0 then
    if Nat.beq totalBytes 0 && !Nat.beq p.offsetBytes 0 &&
        Nat.beq (Nat.mod p.offsetBytes elemAlign) 0 then
      some none
    else
      none
  else
    match findV2026Alloc p.allocId m.allocs with
    | none => none
    | some a =>
      if a.live && (!isMut || mutabilityBeq a.mutability .mut) &&
          v2026InBounds a p.offsetBytes totalBytes &&
          v2026Aligned a p.offsetBytes elemAlign then
        some (some a)
      else
        none

/-- Validate slice raw parts `(p, len)` in `m`, returning the V2026 fat-pointer
value `Value.aggregate 0 [.ptr p 8, .scalar ⟨len, 8⟩]`. -/
def sliceFromRawPartsCheckV2026 (m : V2026ByteMem) (isMut : Bool)
    (elemSize elemAlign : Nat) (p : ProvenancePtr) (len : Nat) :
    Option Value :=
  match sliceRefCheckV2026 m isMut elemSize elemAlign p len with
  | none => none
  | some _ => some (.aggregate 0 [.ptr p 8, .scalar ⟨len, 8⟩])

theorem MemFrameExtV2026.sliceRefCheckV2026_some {keep : AllocId → Bool}
    {m m' : V2026ByteMem} {isMut : Bool} {elemSize elemAlign : Nat}
    {p : ProvenancePtr} {len : Nat} {optAlloc : Option V2026ByteAlloc}
    (hExt : MemFrameExtV2026 keep m m')
    (hKeep : p.allocId ≠ 0 → keep p.allocId = true)
    (hCheck : sliceRefCheckV2026 m isMut elemSize elemAlign p len =
      some optAlloc) :
    sliceRefCheckV2026 m' isMut elemSize elemAlign p len = some optAlloc := by
  dsimp only [sliceRefCheckV2026] at hCheck
  dsimp only [sliceRefCheckV2026]
  cases hLay :
      (!Nat.blt (len * elemSize) isizeMaxBytesV2026 ||
        !Nat.ble 1 elemAlign || !Nat.ble elemAlign maxAlignBytesV2026) with
  | true => rw [hLay] at hCheck; nomatch hCheck
  | false =>
    rw [hLay] at hCheck
    cases hZero : Nat.beq p.allocId 0 with
    | true => rw [hZero] at hCheck; exact hCheck
    | false =>
      rw [hZero] at hCheck
      have hNe : p.allocId ≠ 0 := by
        intro hEq
        rw [hEq] at hZero
        nomatch hZero
      cases hFind : findV2026Alloc p.allocId m.allocs with
      | none => rw [hFind] at hCheck; nomatch hCheck
      | some a =>
        rw [hFind] at hCheck
        rw [hExt.findAlloc_eq (hKeep hNe) hFind]
        exact hCheck

theorem MemFrameExtV2026.sliceFromRawPartsCheckV2026_some
    {keep : AllocId → Bool} {m m' : V2026ByteMem} {isMut : Bool}
    {elemSize elemAlign : Nat} {p : ProvenancePtr} {len : Nat} {v : Value}
    (hExt : MemFrameExtV2026 keep m m')
    (hKeep : p.allocId ≠ 0 → keep p.allocId = true)
    (hCheck : sliceFromRawPartsCheckV2026 m isMut elemSize elemAlign p len =
      some v) :
    sliceFromRawPartsCheckV2026 m' isMut elemSize elemAlign p len = some v := by
  unfold sliceFromRawPartsCheckV2026 at hCheck
  unfold sliceFromRawPartsCheckV2026
  cases hRaw : sliceRefCheckV2026 m isMut elemSize elemAlign p len with
  | none => rw [hRaw] at hCheck; nomatch hCheck
  | some optAlloc =>
    rw [hRaw] at hCheck
    rw [hExt.sliceRefCheckV2026_some hKeep hRaw]
    exact hCheck

/-- Extracting caller allocations yields identical results across
`MemFrameExtV2026` whenever every caller allocation is present in `m` and kept
by `keep`. -/
theorem MemFrameExtV2026.extractCallerMemoryV2026_eq {keep : AllocId → Bool}
    {m m' : V2026ByteMem} {orig : V2026CallerMem}
    (hExt : MemFrameExtV2026 keep m m')
    (hKept : ∀ a, a ∈ orig.allocs →
      keep a.allocId = true ∧
        (findV2026Alloc a.allocId m.allocs).isSome = true) :
    extractCallerMemoryV2026 orig m' = extractCallerMemoryV2026 orig m := by
  unfold extractCallerMemoryV2026
  have hList :
      ∀ xs : List V2026ByteAlloc,
        (∀ a, a ∈ xs →
          keep a.allocId = true ∧
            (findV2026Alloc a.allocId m.allocs).isSome = true) →
        extractCallerAllocationsV2026 m' xs =
          extractCallerAllocationsV2026 m xs := by
    intro xs hAll
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      dsimp only [extractCallerAllocationsV2026, List.foldr]
      have ⟨hKeepA, hSomeA⟩ := hAll a (.head _)
      cases hFind : findV2026Alloc a.allocId m.allocs with
      | none => rw [hFind] at hSomeA; nomatch hSomeA
      | some foundA =>
        rw [hExt.findAlloc_eq hKeepA hFind]
        exact congrArg (List.cons foundA)
          (ih (fun b hb => hAll b (.tail _ hb)))
  exact congrArg V2026CallerMem.mk (hList orig.allocs hKept)

/-- Bridge from `lookupGlobalAlloc` on `List CapturedAllocation` to
`findV2026Alloc` on `globals.map capturedAllocToByteAlloc`. -/
theorem findV2026Alloc_map_capturedAllocToByteAlloc (aid : AllocId) :
    ∀ globals : List CapturedAllocation,
      findV2026Alloc aid (globals.map capturedAllocToByteAlloc) =
        (lookupGlobalAlloc globals aid).map capturedAllocToByteAlloc
  | [] => rfl
  | g :: rest => by
    dsimp only [List.map, findV2026Alloc, lookupGlobalAlloc,
                capturedAllocToByteAlloc]
    cases hEq : Nat.beq g.allocId aid with
    | true => rfl
    | false => exact findV2026Alloc_map_capturedAllocToByteAlloc aid rest

/-- Exact lookup bridge between `memGlobalsToByteMem m` and
`lookupGlobalAlloc m.globals`. -/
theorem findV2026Alloc_memGlobalsToByteMem (m : Memory) (aid : AllocId) :
    findV2026Alloc aid (memGlobalsToByteMem m).allocs =
      (lookupGlobalAlloc m.globals aid).map capturedAllocToByteAlloc :=
  findV2026Alloc_map_capturedAllocToByteAlloc aid m.globals

/-- Reading from a `MemFrameExtV2026` extension of `memGlobalsToByteMem m`
at any kept global allocation `g` returns the exact slice of
`globalAllocSliceToAbstractBytes g 0 g.bytes.length`. -/
theorem MemFrameExtV2026.readV2026Bytes_of_lookupGlobalAlloc
    {keep : AllocId → Bool} {m : Memory} {m' : V2026ByteMem}
    {aid offset len reqAlign : Nat} {g : CapturedAllocation}
    {fullBs : List AbstractByte}
    (hExt : MemFrameExtV2026 keep (memGlobalsToByteMem m) m')
    (hKeep : keep aid = true)
    (hLookup : lookupGlobalAlloc m.globals aid = some g)
    (hFull : globalAllocSliceToAbstractBytes g 0 g.bytes.length = some fullBs)
    (hIb : offset + len ≤ fullBs.length)
    (hReqPos : 1 ≤ reqAlign)
    (hAlignLe : reqAlign ≤ g.align.bytes)
    (hMod : offset % reqAlign = 0) :
    readV2026Bytes m' ⟨aid, offset⟩ len reqAlign =
      some ((fullBs.drop offset).take len) := by
  have hFind0 :
      findV2026Alloc aid (memGlobalsToByteMem m).allocs =
        some (capturedAllocToByteAlloc g) := by
    rw [findV2026Alloc_memGlobalsToByteMem, hLookup]
    rfl
  have hFind1 :
      findV2026Alloc aid m'.allocs = some (capturedAllocToByteAlloc g) :=
    hExt.findAlloc_eq hKeep hFind0
  have hReqNe0 : (reqAlign == 0) = false := by
    cases reqAlign with
    | zero => nomatch hReqPos
    | succ _ => rfl
  have hA :
      capturedAllocToByteAlloc g =
        { allocId := g.allocId
        , alignBytes := g.align.bytes
        , mutability := g.mutability
        , bytes := fullBs
        , live := true } := by
    unfold capturedAllocToByteAlloc
    rw [hFull]
    rfl
  let a : V2026ByteAlloc :=
    { allocId := g.allocId
    , alignBytes := g.align.bytes
    , mutability := g.mutability
    , bytes := fullBs
    , live := true }
  have hFindA : findV2026Alloc aid m'.allocs = some a :=
    hFind1.trans (congrArg some hA)
  have hIbTrue : v2026InBounds a offset len = true :=
    (nat_ble_iff _ _).mpr hIb
  have hAlTrue : v2026Aligned a offset reqAlign = true := by
    unfold v2026Aligned
    rw [hReqNe0]
    change (Nat.ble reqAlign g.align.bytes && Nat.beq (offset % reqAlign) 0) = true
    rw [(nat_ble_iff _ _).mpr hAlignLe, hMod]
    rfl
  unfold readV2026Bytes
  rw [hFindA]
  change (if (!a.live || !v2026InBounds a offset len ||
            !v2026Aligned a offset reqAlign) = true then none
          else some ((a.bytes.drop offset).take len)) =
    some ((fullBs.drop offset).take len)
  rw [hIbTrue, hAlTrue]
  rfl

/-! ## 5. Parametric Open-Reference Validity & Reborrow (`SizedRefValidInMem`) -/

/-- Standalone theory predicate checking that `v` is an 8-byte thin pointer
valid in `m` for byte size `size`, alignment `alignBytes`, and mutability
`isMut` (dangling aligned non-null ZST when `p.allocId = 0`, or a live,
in-bounds, aligned allocation in `m` when `p.allocId ≠ 0`). -/
def SizedRefValidInMem (m : V2026ByteMem) (isMut : Bool)
    (size alignBytes : Nat) (v : Value) : Bool :=
  if !Nat.blt size isizeMaxBytesV2026 ||
      !Nat.ble 1 alignBytes || !Nat.ble alignBytes maxAlignBytesV2026 then
    false
  else
    match v with
    | .ptr p ptrSz =>
      if !Nat.beq ptrSz 8 then
        false
      else if Nat.beq p.allocId 0 then
        Nat.beq size 0 && !Nat.beq p.offsetBytes 0 &&
          Nat.beq (Nat.mod p.offsetBytes alignBytes) 0
      else
        match findV2026Alloc p.allocId m.allocs with
        | none => false
        | some a =>
          a.live &&
            (!isMut || mutabilityBeq a.mutability .mut) &&
            v2026InBounds a p.offsetBytes size &&
            v2026Aligned a p.offsetBytes alignBytes
    | _ => false

/-- Provenance-backed `SizedRefValidInMem` (`p.allocId ≠ 0`) resolves a live,
in-bounds, aligned allocation in `m` (and `.mut` when `isMut = true`). -/
theorem sizedRefValidInMem_some_props {m : V2026ByteMem} {isMut : Bool}
    {size alignBytes ptrSz : Nat} {p : ProvenancePtr}
    (hValid : SizedRefValidInMem m isMut size alignBytes (.ptr p ptrSz) = true)
    (hNe : p.allocId ≠ 0) :
    ptrSz = 8 ∧
      ∃ a,
        findV2026Alloc p.allocId m.allocs = some a ∧
          a.live = true ∧
          (!isMut || mutabilityBeq a.mutability .mut) = true ∧
          v2026InBounds a p.offsetBytes size = true ∧
          v2026Aligned a p.offsetBytes alignBytes = true := by
  unfold SizedRefValidInMem at hValid
  cases hLay :
      (!Nat.blt size isizeMaxBytesV2026 ||
        !Nat.ble 1 alignBytes || !Nat.ble alignBytes maxAlignBytesV2026) with
  | true => rw [hLay] at hValid; nomatch hValid
  | false =>
    rw [hLay] at hValid
    dsimp only at hValid
    cases hW : (!Nat.beq ptrSz 8) with
    | true => rw [hW] at hValid; nomatch hValid
    | false =>
      have hPtrSz : ptrSz = 8 :=
        Nat.eq_of_beq_eq_true (bool_not_false_eq_true hW)
      rw [hW, nat_beq_false_of_ne_v2026 hNe] at hValid
      cases hFind : findV2026Alloc p.allocId m.allocs with
      | none => rw [hFind] at hValid; nomatch hValid
      | some a =>
        rw [hFind] at hValid
        dsimp only at hValid
        have hL3 := bool_and_left hValid
        have hAl := bool_and_right hValid
        have hL2 := bool_and_left hL3
        have hIb := bool_and_right hL3
        exact ⟨hPtrSz, a, rfl, bool_and_left hL2, bool_and_right hL2, hIb, hAl⟩

/-- `SizedRefValidInMem` is monotonic along `MemFrameExtV2026 keep`. -/
theorem MemFrameExtV2026.sizedRefValidInMem_mono {keep : AllocId → Bool}
    {m m' : V2026ByteMem} {isMut : Bool} {size alignBytes : Nat} {v : Value}
    (hExt : MemFrameExtV2026 keep m m')
    (hKeep : ∀ p sz, v = .ptr p sz → p.allocId ≠ 0 → keep p.allocId = true)
    (hValid : SizedRefValidInMem m isMut size alignBytes v = true) :
    SizedRefValidInMem m' isMut size alignBytes v = true := by
  cases v with
  | ptr p ptrSz =>
    dsimp only [SizedRefValidInMem] at hValid
    dsimp only [SizedRefValidInMem]
    cases hLay :
        (!Nat.blt size isizeMaxBytesV2026 ||
          !Nat.ble 1 alignBytes || !Nat.ble alignBytes maxAlignBytesV2026) with
    | true => rw [hLay] at hValid; nomatch hValid
    | false =>
      rw [hLay] at hValid
      cases hW : (!Nat.beq ptrSz 8) with
      | true => rw [hW] at hValid; nomatch hValid
      | false =>
        rw [hW] at hValid
        cases hZero : Nat.beq p.allocId 0 with
        | true => rw [hZero] at hValid; exact hValid
        | false =>
          rw [hZero] at hValid
          have hNe : p.allocId ≠ 0 := by
            intro hEq; rw [hEq] at hZero; nomatch hZero
          cases hFind : findV2026Alloc p.allocId m.allocs with
          | none => rw [hFind] at hValid; nomatch hValid
          | some a =>
            rw [hFind] at hValid
            rw [hExt.findAlloc_eq (hKeep p ptrSz rfl hNe) hFind]
            exact hValid
  | unit | scalar _ | aggregate _ _ | uninit =>
    dsimp only [SizedRefValidInMem] at hValid
    cases hLay :
        (!Nat.blt size isizeMaxBytesV2026 ||
          !Nat.ble 1 alignBytes || !Nat.ble alignBytes maxAlignBytesV2026) with
    | true => rw [hLay] at hValid; nomatch hValid
    | false => rw [hLay] at hValid; nomatch hValid

/-- Weakening mutability (`&mut P → &P`, or reflexive `&P → &P` /
`&mut P → &mut P`) preserves `SizedRefValidInMem`. -/
theorem sizedRefValidInMem_weaken_mut {m : V2026ByteMem}
    {srcMut reqMut : Bool} {size alignBytes : Nat} {v : Value}
    (hImpl : reqMut = true → srcMut = true)
    (hValid : SizedRefValidInMem m srcMut size alignBytes v = true) :
    SizedRefValidInMem m reqMut size alignBytes v = true := by
  cases reqMut with
  | false =>
    cases v with
    | ptr p ptrSz =>
      dsimp only [SizedRefValidInMem] at hValid
      dsimp only [SizedRefValidInMem]
      cases hLay :
          (!Nat.blt size isizeMaxBytesV2026 ||
            !Nat.ble 1 alignBytes || !Nat.ble alignBytes maxAlignBytesV2026) with
      | true => rw [hLay] at hValid; nomatch hValid
      | false =>
        rw [hLay] at hValid
        cases hW : (!Nat.beq ptrSz 8) with
        | true => rw [hW] at hValid; nomatch hValid
        | false =>
          rw [hW] at hValid
          cases hZero : Nat.beq p.allocId 0 with
          | true => rw [hZero] at hValid; exact hValid
          | false =>
            rw [hZero] at hValid
            cases hFind : findV2026Alloc p.allocId m.allocs with
            | none => rw [hFind] at hValid; nomatch hValid
            | some a =>
              rw [hFind] at hValid
              dsimp only at hValid
              dsimp only
              have hL3 := bool_and_left hValid
              have hAl := bool_and_right hValid
              have hL2 := bool_and_left hL3
              have hIb := bool_and_right hL3
              have hLive := bool_and_left hL2
              rw [hLive, hIb, hAl]
              rfl
    | unit | scalar _ | aggregate _ _ | uninit =>
      unfold SizedRefValidInMem at hValid
      cases hLay :
          (!Nat.blt size isizeMaxBytesV2026 ||
            !Nat.ble 1 alignBytes || !Nat.ble alignBytes maxAlignBytesV2026) with
      | true => rw [hLay] at hValid; nomatch hValid
      | false => rw [hLay] at hValid; nomatch hValid
  | true =>
    rw [hImpl rfl] at hValid
    exact hValid

/-- Standalone theory helper modeling a thin-reference reborrow check: returns
`some v` if `SizedRefValidInMem m reqMut size alignBytes v` holds and `none`
otherwise. -/
def evalOpenRefReborrow (m : V2026ByteMem) (reqMut : Bool)
    (size alignBytes : Nat) (v : Value) : Option Value :=
  if SizedRefValidInMem m reqMut size alignBytes v then
    some v
  else
    none

/-- Reborrowing `&(*_k)` or `&mut (*_k)` from an open reference validated in an
earlier memory `m₀` succeeds in any `MemFrameExtV2026`-extended memory `m` and
yields a valid `SizedRefValidInMem m reqMut` reference. -/
theorem evalOpenRefReborrow_ok_of_memFrameExt {keep : AllocId → Bool}
    {m₀ m : V2026ByteMem} {srcMut reqMut : Bool} {size alignBytes : Nat}
    {v : Value}
    (hExt : MemFrameExtV2026 keep m₀ m)
    (hKeep : ∀ p sz, v = .ptr p sz → p.allocId ≠ 0 → keep p.allocId = true)
    (hImpl : reqMut = true → srcMut = true)
    (hValid₀ : SizedRefValidInMem m₀ srcMut size alignBytes v = true) :
    evalOpenRefReborrow m reqMut size alignBytes v = some v ∧
      SizedRefValidInMem m reqMut size alignBytes v = true := by
  have hValidM : SizedRefValidInMem m reqMut size alignBytes v = true :=
    sizedRefValidInMem_weaken_mut hImpl
      (hExt.sizedRefValidInMem_mono hKeep hValid₀)
  unfold evalOpenRefReborrow
  rw [hValidM]
  exact ⟨rfl, rfl⟩

end Anneal.Generic
