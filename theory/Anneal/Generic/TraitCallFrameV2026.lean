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
import Trusted.Rustc.V2026_06_01.MirSemantics.Scalars
import Trusted.Rustc.V2026_06_01.MirSemantics.Bytes
import Anneal.InitLemmas
import Anneal.PureLift.SpatialMemV2026
import Anneal.Generic.MemFrameExtV2026

/-!
# Signature-List-Generic Open Trait-Call Framing
(`Anneal.Generic.TraitCallFrameV2026`)

Standalone `theory/` (`prelude` + targeted `Init.*` +
`Trusted.Rustc.V2026_06_01.MirSemantics` + `Anneal.PureLift.SpatialMemV2026` +
`Anneal.Generic.MemFrameExtV2026`, trust base `⊆ [propext]`) framing model over
`V2026ByteMem` and `V2026CallerMem` for span-projected trait-call memory
updates:

1. **Access Spans, Compatibility, Projection, & Write-Back Merge:** Defines
   `OpenTraitCallSpan`, `spanDisjointV2026`, `openTraitSpansCompatible`
   (`spansCompatible`), `openTraitSpansHasWrRoOverlap`, `projectTraitCallMem`,
   and `mergeTraitCallMem` (shared-span invariance, writable-window bounds,
   byte provenance checks, fresh-id remapping, and unprojected frame
   preservation).
2. **Signature-List Argument Descriptors (`OpenCallArgDesc`):** Represents
   mixed open/closed argument lists via `sharedParamRef` (`&P`), `mutParamRef`
   (`&mut H`), `closedSliceRef` (`&[T]` / `&mut [T]`), and `closedScalar`
   (`u64`, `usize`, `bool`, etc.).
3. **Arity-Generic Structural-Induction Framing Theorems:** Proves span
   extraction (`extractSpans_eq_of_valid`, `extractDescListSpans_eq_of_valid`),
   liveness (`descListSpans_live_in_mem`), `MemFrameExtV2026` monotonicity
   (`descListValidInMem_mono_memFrameExt`), read-only and mutable-head
   compatibility (`descList_readOnly_compatible`, `descList_mut_head_compatible`),
   projected memory validity & lookup (`projectTraitCallMem_valid`,
   `findAlloc_projectTraitCallMem_of_any`, `findAlloc_projectTraitCallMem_none`),
   read-only/unchanged merge identity (`mergeTraitCallMem_unchanged`,
   `mergeTraitCallMem_unchanged_of_descList`), unprojected caller frame
   preservation (`mergeTraitCallMem_preserves_unprojected`), and
   single-mutable-window write-back (`mergeTraitCallMem_mut_head_splice`).
4. **Callee-Agnostic Merge Soundness:** For ANY callee post-state `cm'`, every
   successful merge preserves liveness and exact bytes of read-only spans
   (`mergeTraitCallMem_preserves_readonly_spans`, and the descriptor-level
   `mergeTraitCallMem_preserves_readonly_descList` without owned-heap side
   conditions), confines every byte mutation across ALL existing caller
   allocations to mutable allocations at indices inside writable spans
   (`mergeTraitCallMem_writes_confined_to_writable_spans`,
   `mergeTraitCallMem_writes_confined_descList`), and yields a
   `CanonicalMemV2026` post-state that is a `MemFrameExtV2026` extension on
   every unprojected allocation, including collision-free placement of remapped
   fresh callee allocations (`mergeTraitCallMem_memFrameExt_unprojected`).
   For all-read-only signatures these combine into the callee-agnostic frame
   rule `mergeTraitCallMem_readOnly_descList_memFrameExt_keepAll`: every
   accepted callee post-state yields a `MemFrameExtV2026 keepAll` extension.
   For any valid descriptor list `mergeTraitCallMem_preserves_descListValidInMem`
   preserves post-call validity across arbitrary accepted callees, and for
   mutable-head signatures `(.mutParamRef szH alH ptrH) :: dsRo`,
   `mergeTraitCallMem_mut_head_descList_memFrameExt_keepExcept` yields
   `MemFrameExtV2026 (keepExcept ptrH.allocId) mem1 mem2`, post-call signature
   validity, and byte-level confinement of writes on `ptrH.allocId` to
   `[ptrH.offsetBytes, ptrH.offsetBytes + szH)`.
-/

namespace Anneal.Generic

open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.InitLemmas
open Anneal.PureLift.SpatialMemV2026

/-! ## 1. Open Trait-Call Spans, Compatibility, Projection, & Merge -/

/-- Memory access span extracted from an open or closed trait-call argument:
`isMut` tracks exclusive borrow disjointness, `isWritable` tracks byte
mutability (`isMut || hasUnsafeCell`), and `isOwnedHeap` marks owned heap
buffers whose liveness the callee may consume. -/
structure OpenTraitCallSpan where
  isMut : Bool
  isWritable : Bool
  isOwnedHeap : Bool
  allocId : AllocId
  offset : Nat
  size : Nat

/-- Pairwise disjointness check on `(isMut, allocId, offset, size)` tuples:
two shared spans may alias freely; if either span is mutable and both are
non-empty on the same allocation, their half-open byte ranges must be disjoint. -/
def spanDisjointV2026 (a b : Bool × AllocId × Nat × Nat) : Bool :=
  let (mutA, idA, offA, szA) := a
  let (mutB, idB, offB, szB) := b
  if !(mutA || mutB) then
    true
  else if Nat.beq szA 0 || Nat.beq szB 0 || !Nat.beq idA idB then
    true
  else
    Nat.ble (offA + szA) offB || Nat.ble (offB + szB) offA

/-- Pairwise UB-aliasing and heap-ownership compatibility of two spans. -/
def openTraitSpanPairOk (a b : OpenTraitCallSpan) : Bool :=
  let rawOk :=
    spanDisjointV2026 (a.isMut, a.allocId, a.offset, a.size)
      (b.isMut, b.allocId, b.offset, b.size)
  let heapOk :=
    !(a.isOwnedHeap || b.isOwnedHeap) || !Nat.beq a.allocId b.allocId
  rawOk && heapOk

def openTraitSpanOkWith (a : OpenTraitCallSpan)
    (xs : List OpenTraitCallSpan) : Bool :=
  List.foldr (fun b ih => openTraitSpanPairOk a b && ih) true xs

private def openTraitSpansCompatibleGo (xs : List OpenTraitCallSpan) :
    Bool × List OpenTraitCallSpan :=
  List.foldr
    (fun a (acc : Bool × List OpenTraitCallSpan) =>
      (openTraitSpanOkWith a acc.2 && acc.1, a :: acc.2))
    (true, []) xs

/-- Pairwise compatibility across all argument spans at a trait call site. -/
def openTraitSpansCompatible (xs : List OpenTraitCallSpan) : Bool :=
  (openTraitSpansCompatibleGo xs).1

private theorem openTraitSpansCompatibleGo_snd :
    ∀ xs : List OpenTraitCallSpan, (openTraitSpansCompatibleGo xs).2 = xs
  | [] => rfl
  | a :: rest => congrArg (List.cons a) (openTraitSpansCompatibleGo_snd rest)

theorem openTraitSpansCompatible_cons (a : OpenTraitCallSpan)
    (rest : List OpenTraitCallSpan) :
    openTraitSpansCompatible (a :: rest) =
      (openTraitSpanOkWith a rest && openTraitSpansCompatible rest) := by
  change (openTraitSpanOkWith a (openTraitSpansCompatibleGo rest).2 &&
    (openTraitSpansCompatibleGo rest).1) = _
  rw [openTraitSpansCompatibleGo_snd rest]
  rfl

/-- Short alias for `openTraitSpansCompatible`. -/
abbrev spansCompatible : List OpenTraitCallSpan → Bool :=
  openTraitSpansCompatible

/-- Whether two shared spans overlap on a non-empty byte range while one is
writable (`UnsafeCell`) and the other is read-only. -/
def openTraitSpanPairWrRoOverlap (a b : OpenTraitCallSpan) : Bool :=
  !a.isMut && !b.isMut && (a.isWritable != b.isWritable) &&
    Nat.beq a.allocId b.allocId && !Nat.beq a.size 0 && !Nat.beq b.size 0 &&
    !(Nat.ble (a.offset + a.size) b.offset ||
      Nat.ble (b.offset + b.size) a.offset)

def openTraitSpanWrRoWith (a : OpenTraitCallSpan)
    (xs : List OpenTraitCallSpan) : Bool :=
  List.foldr (fun b ih => openTraitSpanPairWrRoOverlap a b || ih) false xs

private def openTraitSpansHasWrRoOverlapGo (xs : List OpenTraitCallSpan) :
    Bool × List OpenTraitCallSpan :=
  List.foldr
    (fun a (acc : Bool × List OpenTraitCallSpan) =>
      (openTraitSpanWrRoWith a acc.2 || acc.1, a :: acc.2))
    (false, []) xs

/-- Whether any pair of spans in the list has an unsupported shared
writable/read-only overlap. -/
def openTraitSpansHasWrRoOverlap (xs : List OpenTraitCallSpan) : Bool :=
  (openTraitSpansHasWrRoOverlapGo xs).1

private theorem openTraitSpansHasWrRoOverlapGo_snd :
    ∀ xs : List OpenTraitCallSpan, (openTraitSpansHasWrRoOverlapGo xs).2 = xs
  | [] => rfl
  | a :: rest =>
    congrArg (List.cons a) (openTraitSpansHasWrRoOverlapGo_snd rest)

theorem openTraitSpansHasWrRoOverlap_cons (a : OpenTraitCallSpan)
    (rest : List OpenTraitCallSpan) :
    openTraitSpansHasWrRoOverlap (a :: rest) =
      (openTraitSpanWrRoWith a rest || openTraitSpansHasWrRoOverlap rest) := by
  change (openTraitSpanWrRoWith a (openTraitSpansHasWrRoOverlapGo rest).2 ||
    (openTraitSpansHasWrRoOverlapGo rest).1) = _
  rw [openTraitSpansHasWrRoOverlapGo_snd rest]
  rfl

/-- Project caller memory for an open trait call: retain only allocations in
`mem` referenced by `spans`, in `mem.allocs` order. -/
def projectTraitCallMem (mem : V2026ByteMem)
    (spans : List OpenTraitCallSpan) : V2026CallerMem :=
  ⟨mem.allocs.filter (fun a =>
    spans.any (fun sp => Nat.beq sp.allocId a.allocId))⟩

/-- Structural equality on `AbstractByte` including `(allocId, tag)`
provenance. -/
def allocByteBeqV2026 : AbstractByte → AbstractByte → Bool
  | .uninit, .uninit => true
  | .init b1 p1, .init b2 p2 =>
    Nat.beq b1.toNat b2.toNat &&
      match p1, p2 with
      | none, none => true
      | some (a1, t1), some (a2, t2) => Nat.beq a1 a2 && Nat.beq t1 t2
      | _, _ => false
  | _, _ => false

/-- Structural equality on `List AbstractByte`. -/
def allocBytesBeqV2026 (xs ys : List AbstractByte) : Bool :=
  List.foldr
    (fun b1 ih ys =>
      match ys with
      | [] => false
      | b2 :: r2 => allocByteBeqV2026 b1 b2 && ih r2)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    xs ys

/-- Advance `cur` past `a.allocId` and every byte-provenance id in `allocs`. -/
def nextAllocIdAfterAllocs (cur : AllocId)
    (allocs : List V2026ByteAlloc) : AllocId :=
  List.foldr
    (fun a ih cur =>
      let hi := Nat.max a.allocId (maxByteProvAllocIdV2026 a.bytes)
      ih (Nat.max cur (hi + 1)))
    (fun cur => cur)
    allocs cur

def remapTraitAllocId (tbl : List (AllocId × AllocId))
    (aid : AllocId) : AllocId :=
  List.foldr
    (fun entry ih => if Nat.beq entry.1 aid then entry.2 else ih)
    aid tbl

def remapTraitAllocBytes (tbl : List (AllocId × AllocId))
    (bs : List AbstractByte) : List AbstractByte :=
  match tbl with
  | [] => bs
  | _ =>
    bs.map (fun b =>
      match b with
      | .uninit => .uninit
      | .init byte none => .init byte none
      | .init byte (some (aid, tag)) =>
        .init byte (some (remapTraitAllocId tbl aid, tag)))

def remapChangedTraitAllocBytes (tbl : List (AllocId × AllocId))
    (xs ys : List AbstractByte) : List AbstractByte :=
  List.foldr
    (fun b1 ih ys =>
      match ys with
      | [] => b1 :: ih []
      | b2 :: r2 =>
        let b' :=
          if allocByteBeqV2026 b1 b2 then b1
          else
            match b2 with
            | .uninit => .uninit
            | .init byte none => .init byte none
            | .init byte (some (aid, tag)) =>
              .init byte (some (remapTraitAllocId tbl aid, tag))
        b' :: ih r2)
    (fun _ => [])
    xs ys

def remapTraitPtr (tbl : List (AllocId × AllocId))
    (p : ProvenancePtr) : ProvenancePtr :=
  if Nat.beq p.allocId 0 then p
  else { p with allocId := remapTraitAllocId tbl p.allocId }

def remapTraitValFuel (fuel : Nat) (tbl : List (AllocId × AllocId)) :
    Value → Value :=
  @Nat.rec (fun _ => Value → Value)
    (fun v => v)
    (fun _ ih v =>
      match v with
      | .unit => .unit
      | .scalar sv => .scalar sv
      | .ptr p sz => .ptr (remapTraitPtr tbl p) sz
      | .aggregate vIdx fields => .aggregate vIdx (fields.map ih)
      | .uninit => .uninit)
    fuel

def remapTraitValCore (tbl : List (AllocId × AllocId)) (v : Value) : Value :=
  remapTraitValFuel defaultCodecFuel tbl v

def remapTraitVal (tbl : List (AllocId × AllocId)) (v : Value) : Value :=
  match tbl with
  | [] => v
  | _ => remapTraitValCore tbl v

def byteInWritableTraitSpan (spans : List OpenTraitCallSpan)
    (aid : AllocId) (i : Nat) : Bool :=
  spans.any (fun sp =>
    sp.isWritable && Nat.beq sp.allocId aid &&
      Nat.ble sp.offset i && Nat.blt i (sp.offset + sp.size))

def allocByteProvOk (allocs : List V2026ByteAlloc) : AbstractByte → Bool
  | .init _ (some (aid, _)) => (findV2026Alloc aid allocs).isSome
  | _ => true

def bytesProvInTraitAllocs (allocs : List V2026ByteAlloc)
    (bs : List AbstractByte) : Bool :=
  List.foldr (fun b ih => allocByteProvOk allocs b && ih) true bs

def checkTraitAllocByteUpdates (spans : List OpenTraitCallSpan)
    (cmAllocs : List V2026ByteAlloc) (aid : AllocId) (isAllocMut : Bool)
    (i : Nat) (xs ys : List AbstractByte) : Option Bool :=
  List.foldr
    (fun b1 ih i ys =>
      match ys with
      | [] => none
      | b2 :: r2 =>
        if allocByteBeqV2026 b1 b2 then
          ih (i + 1) r2
        else if isAllocMut && byteInWritableTraitSpan spans aid i &&
            allocByteProvOk cmAllocs b2 then
          match ih (i + 1) r2 with
          | some _ => some true
          | none => none
        else
          none)
    (fun _ ys => match ys with | [] => some false | _ :: _ => none)
    xs i ys

/-- Shared-span frame check: every non-writable span in `spans` must preserve
liveness and byte contents between `callCm` and `cm'`. -/
def sharedTraitSpansUnchanged (callCm cm' : V2026CallerMem)
    (spans : List OpenTraitCallSpan) : Bool :=
  List.foldr
    (fun sp ih =>
      let headOk :=
        if sp.isWritable then true
        else
          match findV2026Alloc sp.allocId callCm.allocs,
                findV2026Alloc sp.allocId cm'.allocs with
          | some a, some a' =>
            (a'.live == a.live) &&
              allocBytesBeqV2026 ((a.bytes.drop sp.offset).take sp.size)
                ((a'.bytes.drop sp.offset).take sp.size)
          | _, _ => false
      headOk && ih)
    true spans

def allocBytesHaveTraitProvId (aid : AllocId) (bs : List AbstractByte) : Bool :=
  List.foldr
    (fun b ih =>
      match b with
      | .init _ (some (pid, _)) => Nat.beq pid aid || ih
      | _ => ih)
    false bs

def allocsHaveTraitProvId (aid : AllocId) (allocs : List V2026ByteAlloc) : Bool :=
  List.foldr (fun a ih => allocBytesHaveTraitProvId aid a.bytes || ih)
    false allocs

def collectNewTraitAllocs (callCm cm' : V2026CallerMem)
    (freshMinId : AllocId) (nextRemap : Nat)
    (allocs : List V2026ByteAlloc) :
    Option (List V2026ByteAlloc × List (AllocId × AllocId)) :=
  List.foldr
    (fun a' ih nextRemap =>
      match findV2026Alloc a'.allocId callCm.allocs with
      | some _ => ih nextRemap
      | none =>
        if !mutabilityBeq a'.mutability .mut ||
            allocsHaveTraitProvId a'.allocId callCm.allocs ||
            !bytesProvInTraitAllocs cm'.allocs a'.bytes then
          none
        else if Nat.ble freshMinId a'.allocId then
          match ih nextRemap with
          | none => none
          | some (news, tbl) => some (a' :: news, tbl)
        else
          match ih (nextRemap + 1) with
          | none => none
          | some (news, tbl) =>
            some (a' :: news, (a'.allocId, nextRemap) :: tbl))
    (fun _ => some ([], []))
    allocs nextRemap

def collectProjectedOneUpdate (spans : List OpenTraitCallSpan)
    (cm' : V2026CallerMem) (tbl : List (AllocId × AllocId))
    (a : V2026ByteAlloc) : Option (Option V2026ByteAlloc × Bool) :=
  let isOwnedMutHeap :=
    spans.any (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId)
  match findV2026Alloc a.allocId cm'.allocs with
  | none =>
    if isOwnedMutHeap then some (some { a with live := false }, false)
    else none
  | some a' =>
    if !a'.live then
      if isOwnedMutHeap then
        some (some { a with live := false }, false)
      else if !a.live then
        some (none, false)
      else
        none
    else if !a.live || !Nat.beq a'.alignBytes a.alignBytes ||
        !mutabilityBeq a'.mutability a.mutability ||
        !Nat.beq a'.bytes.length a.bytes.length then
      none
    else
      match checkTraitAllocByteUpdates spans cm'.allocs a.allocId
          (mutabilityBeq a.mutability .mut) 0 a.bytes a'.bytes with
      | none => none
      | some false => some (none, false)
      | some true =>
        let bs' :=
          match tbl with
          | [] => a'.bytes
          | _ => remapChangedTraitAllocBytes tbl a.bytes a'.bytes
        some (some { a with bytes := bs' }, true)

def collectProjectedTraitUpdates (spans : List OpenTraitCallSpan)
    (cm' : V2026CallerMem) (tbl : List (AllocId × AllocId))
    (allocs : List V2026ByteAlloc) :
    Option (List V2026ByteAlloc × List V2026ByteAlloc) :=
  List.foldr
    (fun a ih =>
      match collectProjectedOneUpdate spans cm' tbl a, ih with
      | some (none, _), some (upds, muts) => some (upds, muts)
      | some (some u, false), some (upds, muts) => some (u :: upds, muts)
      | some (some u, true), some (upds, muts) => some (u :: upds, u :: muts)
      | _, _ => none)
    (some ([], []))
    allocs

def replaceTraitAllocationsList (allocs : List V2026ByteAlloc)
    (upds : List V2026ByteAlloc) : List V2026ByteAlloc :=
  List.foldr
    (fun a' ih allocs => ih (replaceV2026Alloc a' allocs))
    (fun allocs => allocs)
    upds allocs

def remapNewTraitAllocs (tbl : List (AllocId × AllocId))
    (news : List V2026ByteAlloc) : List V2026ByteAlloc :=
  match tbl with
  | [] => news
  | _ =>
    news.map (fun a =>
      { a with
        allocId := remapTraitAllocId tbl a.allocId
        bytes := remapTraitAllocBytes tbl a.bytes })

/-- Merge a trait call's post-state `cm'` and return value `retVal` back into
caller memory `mem1`, enforcing `validCallerMemV2026 cm'`, read-only span
invariance, writable-window bounds, fresh callee allocation remapping, and
byte-exact frame preservation on all unprojected caller allocations. -/
def mergeTraitCallMem (mem1 : V2026ByteMem)
    (spans : List OpenTraitCallSpan) (callCm cm' : V2026CallerMem)
    (retVal : Value) : Option (V2026ByteMem × V2026CallerMem × Value) :=
  if !validCallerMemV2026 cm' || !sharedTraitSpansUnchanged callCm cm' spans then
    none
  else
    let freshMinId :=
      Nat.max (Nat.max 2 mem1.nextAllocId)
        (maxAllocAndProvIdV2026 mem1.allocs + 1)
    let remapBase :=
      Nat.max freshMinId (maxAllocAndProvIdV2026 cm'.allocs + 1)
    match collectNewTraitAllocs callCm cm' freshMinId remapBase cm'.allocs with
    | none => none
    | some (newAllocs, tbl) =>
      match collectProjectedTraitUpdates spans cm' tbl callCm.allocs with
      | none => none
      | some (upds, muts) =>
        let newAllocs' := remapNewTraitAllocs tbl newAllocs
        let allocs1 := replaceTraitAllocationsList mem1.allocs upds
        let allocs2 :=
          match newAllocs' with
          | [] => allocs1
          | _ => allocs1 ++ newAllocs'
        let nextId :=
          nextAllocIdAfterAllocs mem1.nextAllocId (muts ++ newAllocs')
        let mem2 : V2026ByteMem :=
          { nextAllocId := nextId, allocs := allocs2 }
        let cmRemapped : V2026CallerMem :=
          match tbl with
          | [] => cm'
          | _ =>
            ⟨cm'.allocs.map (fun a =>
              match findV2026Alloc a.allocId callCm.allocs with
              | some orig =>
                { a with
                  bytes := remapChangedTraitAllocBytes tbl orig.bytes a.bytes }
              | none =>
                { a with
                  allocId := remapTraitAllocId tbl a.allocId
                  bytes := remapTraitAllocBytes tbl a.bytes })⟩
        some (mem2, cmRemapped, remapTraitVal tbl retVal)

/-! ## 2. Signature-List Argument Descriptors (`OpenCallArgDesc`) -/

/-- Check that a closed V2026 scalar/unit `Value` satisfies the validity
constraints of `ty` on a 64-bit target. -/
def checkScalarValV2026 (val : Value) (ty : Ty) : Bool :=
  match ty.kind, val with
  | .bool, .scalar sv => Nat.beq sv.sizeBytes 1 && Nat.ble sv.bits 1
  | .char, .scalar sv => Nat.beq sv.sizeBytes 4 && isValidCharCode sv.bits
  | .uint w, .scalar sv =>
    Nat.beq sv.sizeBytes (w.byteWidth 64) &&
      Nat.blt sv.bits (scalarModulus sv.sizeBytes)
  | .int w, .scalar sv =>
    Nat.beq sv.sizeBytes (w.byteWidth 64) &&
      Nat.blt sv.bits (scalarModulus sv.sizeBytes)
  | .tuple [], .unit => true
  | _, _ => false

/-- Descriptor for a single open or closed argument at a trait call site. -/
inductive OpenCallArgDesc where
  /-- Shared open reference `&P` (`hasUnsafeCell = false` gives a read-only
  span). -/
  | sharedParamRef (size alignBytes : Nat) (hasUnsafeCell : Bool)
      (ptr : ProvenancePtr)
  /-- Exclusive mutable open reference `&mut H`. -/
  | mutParamRef (size alignBytes : Nat) (ptr : ProvenancePtr)
  /-- Closed slice reference `&[T]` or `&mut [T]` with element layout
  `(elemSize, elemAlign)` and element count `len`. -/
  | closedSliceRef (isMut : Bool) (elemSize elemAlign : Nat)
      (ptr : ProvenancePtr) (len : Nat)
  /-- Closed scalar or non-reference value carrying no memory span. -/
  | closedScalar (ty : Ty) (val : Value)

/-- Runtime V2026 `Value` passed for `d`. -/
def OpenCallArgDesc.runtimeVal : OpenCallArgDesc → Value
  | .sharedParamRef _ _ _ ptr => .ptr ptr 8
  | .mutParamRef _ _ ptr => .ptr ptr 8
  | .closedSliceRef _ _ _ ptr len =>
    .aggregate 0 [.ptr ptr 8, .scalar ⟨len, 8⟩]
  | .closedScalar _ val => val

/-- Runtime argument value list for a descriptor signature `ds`. -/
def descListVals (ds : List OpenCallArgDesc) : List Value :=
  List.foldr (fun d ih => d.runtimeVal :: ih) [] ds

/-- Whether `d` carries no writable span (`&P` without `UnsafeCell`, `&[T]`,
or scalar). -/
def OpenCallArgDesc.isReadOnly : OpenCallArgDesc → Bool
  | .sharedParamRef _ _ hasUnsafeCell _ => !hasUnsafeCell
  | .mutParamRef _ _ _ => false
  | .closedSliceRef isMut _ _ _ _ => !isMut
  | .closedScalar _ _ => true

/-- Whether every argument descriptor in `ds` is read-only. -/
def descListAllReadOnly (ds : List OpenCallArgDesc) : Bool :=
  List.foldr (fun d ih => d.isReadOnly && ih) true ds

/-- Non-zero provenance `AllocId`s referenced by `d`. -/
def OpenCallArgDesc.allocIds : OpenCallArgDesc → List AllocId
  | .sharedParamRef _ _ _ ptr | .mutParamRef _ _ ptr
  | .closedSliceRef _ _ _ ptr _ =>
    if Nat.beq ptr.allocId 0 then [] else [ptr.allocId]
  | .closedScalar _ _ => []

/-- All non-zero provenance `AllocId`s referenced across `ds`. -/
def descListAllocIds (ds : List OpenCallArgDesc) : List AllocId :=
  List.foldr (fun d ih => d.allocIds ++ ih) [] ds

/-- Argument validity in `m` (`SizedRefValidInMem`,
`sliceFromRawPartsCheckV2026`, or `checkScalarValV2026`). -/
def OpenCallArgDesc.validInMem (m : V2026ByteMem) : OpenCallArgDesc → Bool
  | .sharedParamRef sz al _ ptr =>
    SizedRefValidInMem m false sz al (.ptr ptr 8)
  | .mutParamRef sz al ptr =>
    SizedRefValidInMem m true sz al (.ptr ptr 8)
  | .closedSliceRef isMut eSz eAl ptr len =>
    (sliceFromRawPartsCheckV2026 m isMut eSz eAl ptr len).isSome
  | .closedScalar ty val => checkScalarValV2026 val ty

/-- Conjunction of `OpenCallArgDesc.validInMem m` across `ds`. -/
def descListValidInMem (m : V2026ByteMem) (ds : List OpenCallArgDesc) : Bool :=
  List.foldr (fun d ih => d.validInMem m && ih) true ds

/-- Pure canonical span list for a validated argument descriptor `d`. -/
def OpenCallArgDesc.pureSpans : OpenCallArgDesc → List OpenTraitCallSpan
  | .sharedParamRef sz _ hasUnsafeCell ptr =>
    if Nat.beq ptr.allocId 0 then []
    else
      [{ isMut := false
       , isWritable := hasUnsafeCell
       , isOwnedHeap := false
       , allocId := ptr.allocId
       , offset := ptr.offsetBytes
       , size := sz }]
  | .mutParamRef sz _ ptr =>
    if Nat.beq ptr.allocId 0 then []
    else
      [{ isMut := true
       , isWritable := true
       , isOwnedHeap := false
       , allocId := ptr.allocId
       , offset := ptr.offsetBytes
       , size := sz }]
  | .closedSliceRef isMut eSz _ ptr len =>
    if Nat.beq ptr.allocId 0 then []
    else
      [{ isMut := isMut
       , isWritable := isMut
       , isOwnedHeap := false
       , allocId := ptr.allocId
       , offset := ptr.offsetBytes
       , size := len * eSz }]
  | .closedScalar _ _ => []

/-- Pure canonical span list concatenated across `ds`. -/
def descListSpans (ds : List OpenCallArgDesc) : List OpenTraitCallSpan :=
  List.foldr (fun d ih => d.pureSpans ++ ih) [] ds

/-- Fallible memory-checked span extraction for `d` in `m`: clamps
out-of-bounds `sharedParamRef` spans to `a.bytes.length - offset`, rejects
non-live, non-mutable, or out-of-bounds `mutParamRef` targets with `none`, and
agrees with `OpenCallArgDesc.pureSpans` whenever `d.validInMem m = true`. -/
def OpenCallArgDesc.extractSpans (m : V2026ByteMem) :
    OpenCallArgDesc → Option (List OpenTraitCallSpan)
  | .sharedParamRef sz _ hasUnsafeCell ptr =>
    if Nat.beq ptr.allocId 0 then some []
    else
      match findV2026Alloc ptr.allocId m.allocs with
      | none => some []
      | some a =>
        let effSz :=
          if Nat.ble (ptr.offsetBytes + sz) a.bytes.length then sz
          else a.bytes.length - ptr.offsetBytes
        some [{ isMut := false
              , isWritable := hasUnsafeCell
              , isOwnedHeap := false
              , allocId := ptr.allocId
              , offset := ptr.offsetBytes
              , size := effSz }]
  | .mutParamRef sz _ ptr =>
    if Nat.beq ptr.allocId 0 then some []
    else
      match findV2026Alloc ptr.allocId m.allocs with
      | none => some []
      | some a =>
        if !a.live || !mutabilityBeq a.mutability .mut ||
            !Nat.ble (ptr.offsetBytes + sz) a.bytes.length then
          none
        else
          some [{ isMut := true
                , isWritable := true
                , isOwnedHeap := false
                , allocId := ptr.allocId
                , offset := ptr.offsetBytes
                , size := sz }]
  | .closedSliceRef isMut eSz _ ptr len =>
    if Nat.beq ptr.allocId 0 then some []
    else
      some [{ isMut := isMut
            , isWritable := isMut
            , isOwnedHeap := false
            , allocId := ptr.allocId
            , offset := ptr.offsetBytes
            , size := len * eSz }]
  | .closedScalar _ _ => some []

/-- Fallible memory-checked span extraction across `ds`, returning `none` if
any descriptor fails. -/
def extractDescListSpans (m : V2026ByteMem)
    (ds : List OpenCallArgDesc) : Option (List OpenTraitCallSpan) :=
  List.foldr
    (fun d ih =>
      match d.extractSpans m, ih with
      | some s1, some s2 => some (s1 ++ s2)
      | _, _ => none)
    (some []) ds

/-! ## 3. Structural-Induction Theorems Over `List OpenCallArgDesc` -/

theorem extractSpans_eq_of_valid {m : V2026ByteMem} {d : OpenCallArgDesc}
    (hValid : d.validInMem m = true) :
    d.extractSpans m = some d.pureSpans := by
  cases d with
  | sharedParamRef sz al uc ptr =>
    dsimp only [OpenCallArgDesc.validInMem] at hValid
    dsimp only [OpenCallArgDesc.extractSpans, OpenCallArgDesc.pureSpans]
    cases hZero : Nat.beq ptr.allocId 0 with
    | true => rfl
    | false =>
      have hNe : ptr.allocId ≠ 0 := by
        intro hEq; rw [hEq] at hZero; nomatch hZero
      have ⟨_, a, hFind, _, _, hIb, _⟩ :=
        sizedRefValidInMem_some_props hValid hNe
      rw [hFind]
      dsimp only [v2026InBounds] at hIb
      dsimp only
      rw [hIb]
      rfl
  | mutParamRef sz al ptr =>
    dsimp only [OpenCallArgDesc.validInMem] at hValid
    dsimp only [OpenCallArgDesc.extractSpans, OpenCallArgDesc.pureSpans]
    cases hZero : Nat.beq ptr.allocId 0 with
    | true => rfl
    | false =>
      have hNe : ptr.allocId ≠ 0 := by
        intro hEq; rw [hEq] at hZero; nomatch hZero
      have ⟨_, a, hFind, hLive, hMut, hIb, _⟩ :=
        sizedRefValidInMem_some_props hValid hNe
      have hMutEq : mutabilityBeq a.mutability .mut = true := hMut
      rw [hFind]
      dsimp only [v2026InBounds] at hIb
      dsimp only
      rw [hLive, hMutEq, hIb]
      rfl
  | closedSliceRef isMut eSz eAl ptr len =>
    dsimp only [OpenCallArgDesc.extractSpans, OpenCallArgDesc.pureSpans]
    cases Nat.beq ptr.allocId 0 <;> rfl
  | closedScalar _ _ => rfl

/-- Theorem 1: Validated descriptor lists extract `some (descListSpans ds)`
without failing, for any arity `ds.length`. -/
theorem extractDescListSpans_eq_of_valid {m : V2026ByteMem} :
    ∀ {ds : List OpenCallArgDesc},
      descListValidInMem m ds = true →
      extractDescListSpans m ds = some (descListSpans ds)
  | [], _ => rfl
  | d :: ds, hValid => by
    change (d.validInMem m && descListValidInMem m ds) = true at hValid
    change (match d.extractSpans m, extractDescListSpans m ds with
      | some s1, some s2 => some (s1 ++ s2)
      | _, _ => none) = some (d.pureSpans ++ descListSpans ds)
    rw [extractSpans_eq_of_valid (bool_and_left hValid),
        extractDescListSpans_eq_of_valid (bool_and_right hValid)]

/-- Every span produced by a valid descriptor list resolves a live allocation
in `m` and has `isOwnedHeap = false`. -/
theorem descListSpans_live_in_mem {m : V2026ByteMem} :
    ∀ {ds : List OpenCallArgDesc},
      descListValidInMem m ds = true →
      ∀ sp, sp ∈ descListSpans ds →
        sp.isOwnedHeap = false ∧
          ∃ a, findV2026Alloc sp.allocId m.allocs = some a ∧ a.live = true
  | [], _, _, hMem => by nomatch hMem
  | d :: ds, hValid, sp, hMem => by
    unfold descListValidInMem at hValid
    have hVHead := bool_and_left hValid
    have hVTail := bool_and_right hValid
    have hSplit :
        ∀ (xs ys : List OpenTraitCallSpan),
          sp ∈ xs ++ ys → sp ∈ xs ∨ sp ∈ ys := by
      intro xs ys hIn
      induction xs with
      | nil => exact .inr hIn
      | cons _ rest ih =>
        cases hIn with
        | head _ => exact .inl (.head _)
        | tail _ ht =>
          cases ih ht with
          | inl hl => exact .inl (.tail _ hl)
          | inr hr => exact .inr hr
    cases hSplit d.pureSpans (descListSpans ds) hMem with
    | inr hInTail => exact descListSpans_live_in_mem hVTail sp hInTail
    | inl hInHead =>
      cases d with
      | sharedParamRef sz al uc ptr =>
        dsimp only [OpenCallArgDesc.validInMem] at hVHead
        dsimp only [OpenCallArgDesc.pureSpans] at hInHead
        cases hZero : Nat.beq ptr.allocId 0 with
        | true => rw [hZero] at hInHead; nomatch hInHead
        | false =>
          rw [hZero] at hInHead
          have hNe : ptr.allocId ≠ 0 := by
            intro hEq; rw [hEq] at hZero; nomatch hZero
          cases hInHead with
          | head _ =>
            have ⟨_, a, hFind, hLive, _, _, _⟩ :=
              sizedRefValidInMem_some_props hVHead hNe
            exact ⟨rfl, a, hFind, hLive⟩
          | tail _ ht => nomatch ht
      | mutParamRef sz al ptr =>
        dsimp only [OpenCallArgDesc.validInMem] at hVHead
        dsimp only [OpenCallArgDesc.pureSpans] at hInHead
        cases hZero : Nat.beq ptr.allocId 0 with
        | true => rw [hZero] at hInHead; nomatch hInHead
        | false =>
          rw [hZero] at hInHead
          have hNe : ptr.allocId ≠ 0 := by
            intro hEq; rw [hEq] at hZero; nomatch hZero
          cases hInHead with
          | head _ =>
            have ⟨_, a, hFind, hLive, _, _, _⟩ :=
              sizedRefValidInMem_some_props hVHead hNe
            exact ⟨rfl, a, hFind, hLive⟩
          | tail _ ht => nomatch ht
      | closedSliceRef isMut eSz eAl ptr len =>
        dsimp only [OpenCallArgDesc.pureSpans] at hInHead
        cases hZero : Nat.beq ptr.allocId 0 with
        | true => rw [hZero] at hInHead; nomatch hInHead
        | false =>
          rw [hZero] at hInHead
          cases hInHead with
          | head _ =>
            dsimp only [OpenCallArgDesc.validInMem] at hVHead
            cases hChk :
                sliceFromRawPartsCheckV2026 m isMut eSz eAl ptr len with
            | none => rw [hChk] at hVHead; nomatch hVHead
            | some _ =>
              unfold sliceFromRawPartsCheckV2026 at hChk
              cases hRaw : sliceRefCheckV2026 m isMut eSz eAl ptr len with
              | none => rw [hRaw] at hChk; nomatch hChk
              | some _ =>
                dsimp only [sliceRefCheckV2026] at hRaw
                cases hLay :
                    (!Nat.blt (len * eSz) isizeMaxBytesV2026 ||
                      !Nat.ble 1 eAl || !Nat.ble eAl maxAlignBytesV2026) with
                | true => rw [hLay] at hRaw; nomatch hRaw
                | false =>
                  rw [hLay, hZero] at hRaw
                  cases hFind : findV2026Alloc ptr.allocId m.allocs with
                  | none => rw [hFind] at hRaw; nomatch hRaw
                  | some a =>
                    rw [hFind] at hRaw
                    dsimp only at hRaw
                    cases hLive : a.live with
                    | false => rw [hLive] at hRaw; nomatch hRaw
                    | true => exact ⟨rfl, a, rfl, hLive⟩
          | tail _ ht => nomatch ht
      | closedScalar _ _ => nomatch hInHead

/-- `descListValidInMem` is monotonic along `MemFrameExtV2026 keep` for any
signature list `ds` whose referenced `AllocId`s satisfy `keep`. -/
theorem descListValidInMem_mono_memFrameExt {keep : AllocId → Bool}
    {m m' : V2026ByteMem} :
    ∀ {ds : List OpenCallArgDesc},
      MemFrameExtV2026 keep m m' →
      (∀ aid, aid ∈ descListAllocIds ds → keep aid = true) →
      descListValidInMem m ds = true →
      descListValidInMem m' ds = true
  | [], _, _, _ => rfl
  | d :: ds, hExt, hKeep, hValid => by
    unfold descListValidInMem at hValid
    unfold descListValidInMem
    have hHead := bool_and_left hValid
    have hTail := bool_and_right hValid
    have hMemAppendRight :
        ∀ (xs ys : List AllocId) (z : AllocId), z ∈ ys → z ∈ xs ++ ys := by
      intro xs ys z hz
      induction xs with
      | nil => exact hz
      | cons _ rest ih => exact .tail _ ih
    have hHead' : d.validInMem m' = true := by
      cases d with
      | sharedParamRef sz al uc ptr =>
        dsimp only [OpenCallArgDesc.validInMem] at hHead
        dsimp only [OpenCallArgDesc.validInMem]
        exact hExt.sizedRefValidInMem_mono
          (fun p pSz hEq hNe => by
            injection hEq with hP _
            subst hP
            apply hKeep ptr.allocId
            dsimp only [descListAllocIds, OpenCallArgDesc.allocIds, List.foldr]
            rw [nat_beq_false_of_ne_v2026 hNe]
            exact .head _)
          hHead
      | mutParamRef sz al ptr =>
        dsimp only [OpenCallArgDesc.validInMem] at hHead
        dsimp only [OpenCallArgDesc.validInMem]
        exact hExt.sizedRefValidInMem_mono
          (fun p pSz hEq hNe => by
            injection hEq with hP _
            subst hP
            apply hKeep ptr.allocId
            dsimp only [descListAllocIds, OpenCallArgDesc.allocIds, List.foldr]
            rw [nat_beq_false_of_ne_v2026 hNe]
            exact .head _)
          hHead
      | closedSliceRef isMut eSz eAl ptr len =>
        dsimp only [OpenCallArgDesc.validInMem] at hHead
        dsimp only [OpenCallArgDesc.validInMem]
        cases hChk : sliceFromRawPartsCheckV2026 m isMut eSz eAl ptr len with
        | none => rw [hChk] at hHead; nomatch hHead
        | some v =>
          rw [hExt.sliceFromRawPartsCheckV2026_some
                (fun hNe => by
                  apply hKeep ptr.allocId
                  dsimp only [descListAllocIds, OpenCallArgDesc.allocIds, List.foldr]
                  rw [nat_beq_false_of_ne_v2026 hNe]
                  exact .head _)
                hChk]
          rfl
      | closedScalar _ _ => exact hHead
    have hTail' : descListValidInMem m' ds = true :=
      descListValidInMem_mono_memFrameExt hExt
        (fun aid hIn =>
          hKeep aid (hMemAppendRight d.allocIds (descListAllocIds ds) aid hIn))
        hTail
    change (d.validInMem m' && descListValidInMem m' ds) = true
    rw [hHead', hTail']
    rfl

theorem readOnly_spans_props :
    ∀ {ds : List OpenCallArgDesc},
      descListAllReadOnly ds = true →
      ∀ sp, sp ∈ descListSpans ds →
        sp.isMut = false ∧ sp.isWritable = false ∧ sp.isOwnedHeap = false
  | [], _, _, hMem => by nomatch hMem
  | d :: ds, hRo, sp, hMem => by
    unfold descListAllReadOnly at hRo
    have hHeadRo := bool_and_left hRo
    have hTailRo := bool_and_right hRo
    have hSplit :
        ∀ (xs ys : List OpenTraitCallSpan),
          sp ∈ xs ++ ys → sp ∈ xs ∨ sp ∈ ys := by
      intro xs ys hIn
      induction xs with
      | nil => exact .inr hIn
      | cons _ rest ih =>
        cases hIn with
        | head _ => exact .inl (.head _)
        | tail _ ht =>
          cases ih ht with
          | inl hl => exact .inl (.tail _ hl)
          | inr hr => exact .inr hr
    cases hSplit d.pureSpans (descListSpans ds) hMem with
    | inr hTail => exact readOnly_spans_props hTailRo sp hTail
    | inl hHead =>
      cases d with
      | sharedParamRef sz al uc ptr =>
        dsimp only [OpenCallArgDesc.isReadOnly] at hHeadRo
        have hUc : uc = false := bool_not_true_eq_false hHeadRo
        dsimp only [OpenCallArgDesc.pureSpans] at hHead
        cases hZero : Nat.beq ptr.allocId 0 with
        | true => rw [hZero] at hHead; nomatch hHead
        | false =>
          rw [hZero] at hHead
          cases hHead with
          | head _ => exact ⟨rfl, hUc, rfl⟩
          | tail _ ht => nomatch ht
      | mutParamRef _ _ _ => nomatch hHeadRo
      | closedSliceRef isMut eSz eAl ptr len =>
        dsimp only [OpenCallArgDesc.isReadOnly] at hHeadRo
        have hMutF : isMut = false := bool_not_true_eq_false hHeadRo
        dsimp only [OpenCallArgDesc.pureSpans] at hHead
        cases hZero : Nat.beq ptr.allocId 0 with
        | true => rw [hZero] at hHead; nomatch hHead
        | false =>
          rw [hZero] at hHead
          cases hHead with
          | head _ => exact ⟨hMutF, hMutF, rfl⟩
          | tail _ ht => nomatch ht
      | closedScalar _ _ => nomatch hHead

theorem spans_all_readOnly_compat :
    ∀ {spans : List OpenTraitCallSpan},
      (∀ sp, sp ∈ spans →
        sp.isMut = false ∧ sp.isWritable = false ∧ sp.isOwnedHeap = false) →
      openTraitSpansCompatible spans = true ∧
        openTraitSpansHasWrRoOverlap spans = false
  | [], _ => ⟨rfl, rfl⟩
  | a :: rest, hAll => by
    have ⟨haMut, haWr, haHeap⟩ := hAll a (.head _)
    have ⟨hRestCompat, hRestWrRo⟩ :=
      spans_all_readOnly_compat (fun sp hsp => hAll sp (.tail _ hsp))
    have hWith :
        ∀ xs : List OpenTraitCallSpan,
          (∀ b, b ∈ xs →
            b.isMut = false ∧ b.isWritable = false ∧ b.isOwnedHeap = false) →
          openTraitSpanOkWith a xs = true ∧
            openTraitSpanWrRoWith a xs = false := by
      intro xs hXs
      induction xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons b bs ih =>
        have ⟨hbMut, hbWr, hbHeap⟩ := hXs b (.head _)
        have ⟨hIhOk, hIhWrRo⟩ := ih (fun c hc => hXs c (.tail _ hc))
        have hPairOk : openTraitSpanPairOk a b = true := by
          unfold openTraitSpanPairOk spanDisjointV2026
          rw [haMut, hbMut, haHeap, hbHeap]
          rfl
        have hPairWrRo : openTraitSpanPairWrRoOverlap a b = false := by
          unfold openTraitSpanPairWrRoOverlap
          rw [haMut, hbMut, haWr, hbWr]
          rfl
        change (openTraitSpanPairOk a b && openTraitSpanOkWith a bs) = true ∧
          (openTraitSpanPairWrRoOverlap a b || openTraitSpanWrRoWith a bs) = false
        rw [hPairOk, hIhOk, hPairWrRo, hIhWrRo]
        exact ⟨rfl, rfl⟩
    have ⟨hHeadOk, hHeadWrRo⟩ :=
      hWith rest (fun sp hsp => hAll sp (.tail _ hsp))
    rw [openTraitSpansCompatible_cons, openTraitSpansHasWrRoOverlap_cons,
        hHeadOk, hRestCompat, hHeadWrRo, hRestWrRo]
    exact ⟨rfl, rfl⟩

/-- Theorem 2: Any read-only signature list `ds` (such as `[&P]`,
`[&P, u64, usize, usize, usize]`, or `[&Self, &[u8], usize]`) has compatible
spans and zero writable/read-only overlap, even when shared spans alias. -/
theorem descList_readOnly_compatible {ds : List OpenCallArgDesc}
    (hRo : descListAllReadOnly ds = true) :
    openTraitSpansCompatible (descListSpans ds) = true ∧
      openTraitSpansHasWrRoOverlap (descListSpans ds) = false :=
  spans_all_readOnly_compat (readOnly_spans_props hRo)

/-- Theorem 3: A mutable-head signature `(.mutParamRef szH alH ptrH) :: dsRo`
with a read-only tail `dsRo` (such as `[&mut H, &[u8]]`) is span-compatible
with zero `WrRo` overlap whenever every span in `dsRo` is byte-disjoint from
`(ptrH, szH)`. -/
theorem descList_mut_head_compatible {szH alH : Nat} {ptrH : ProvenancePtr}
    {dsRo : List OpenCallArgDesc}
    (hRo : descListAllReadOnly dsRo = true)
    (hDisj : ∀ sp, sp ∈ descListSpans dsRo →
      ptrH.allocId ≠ sp.allocId ∨
        szH = 0 ∨ sp.size = 0 ∨
        ptrH.offsetBytes + szH ≤ sp.offset ∨
        sp.offset + sp.size ≤ ptrH.offsetBytes) :
    openTraitSpansCompatible
        (descListSpans (.mutParamRef szH alH ptrH :: dsRo)) = true ∧
      openTraitSpansHasWrRoOverlap
        (descListSpans (.mutParamRef szH alH ptrH :: dsRo)) = false := by
  have ⟨hTailCompat, hTailWrRo⟩ := descList_readOnly_compatible hRo
  change openTraitSpansCompatible
      ((OpenCallArgDesc.mutParamRef szH alH ptrH).pureSpans ++ descListSpans dsRo) = true ∧
    openTraitSpansHasWrRoOverlap
      ((OpenCallArgDesc.mutParamRef szH alH ptrH).pureSpans ++ descListSpans dsRo) = false
  dsimp only [OpenCallArgDesc.pureSpans]
  cases hZero : Nat.beq ptrH.allocId 0 with
  | true =>
    exact ⟨hTailCompat, hTailWrRo⟩
  | false =>
    let spH : OpenTraitCallSpan :=
      { isMut := true
      , isWritable := true
      , isOwnedHeap := false
      , allocId := ptrH.allocId
      , offset := ptrH.offsetBytes
      , size := szH }
    have hHeadWalk :
        ∀ (xs : List OpenTraitCallSpan),
          (∀ sp, sp ∈ xs →
            sp.isMut = false ∧ sp.isWritable = false ∧ sp.isOwnedHeap = false) →
          (∀ sp, sp ∈ xs →
            ptrH.allocId ≠ sp.allocId ∨
              szH = 0 ∨ sp.size = 0 ∨
              ptrH.offsetBytes + szH ≤ sp.offset ∨
              sp.offset + sp.size ≤ ptrH.offsetBytes) →
          openTraitSpanOkWith spH xs = true ∧
            openTraitSpanWrRoWith spH xs = false := by
      intro xs hProps hD
      induction xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons b bs ih =>
        have ⟨hbMut, _, hbHeap⟩ := hProps b (.head _)
        have ⟨hIhOk, hIhWrRo⟩ :=
          ih (fun c hc => hProps c (.tail _ hc))
             (fun c hc => hD c (.tail _ hc))
        have hPairWrRo : openTraitSpanPairWrRoOverlap spH b = false := rfl
        have hPairOk : openTraitSpanPairOk spH b = true := by
          dsimp only [openTraitSpanPairOk, spanDisjointV2026, spH]
          rw [hbMut, hbHeap]
          have hRaw :
              (if (Nat.beq szH 0 || Nat.beq b.size 0 ||
                    !Nat.beq ptrH.allocId b.allocId) = true then
                true
              else
                Nat.ble (ptrH.offsetBytes + szH) b.offset ||
                  Nat.ble (b.offset + b.size) ptrH.offsetBytes) = true := by
            cases hCond :
                (Nat.beq szH 0 || Nat.beq b.size 0 ||
                  !Nat.beq ptrH.allocId b.allocId) with
            | true => rfl
            | false =>
              have ⟨hC1, hIdNotF⟩ := (bool_or_eq_false_iff _ _).mp hCond
              have ⟨hSzHF, hSzBF⟩ := (bool_or_eq_false_iff _ _).mp hC1
              have hIdEq : ptrH.allocId = b.allocId :=
                Nat.eq_of_beq_eq_true (bool_not_false_eq_true hIdNotF)
              cases hD b (.head _) with
              | inl hNeId => exact False.elim (hNeId hIdEq)
              | inr hRest =>
                cases hRest with
                | inl hZ1 =>
                  rw [hZ1, nat_beq_refl 0] at hSzHF; nomatch hSzHF
                | inr hRest2 =>
                  cases hRest2 with
                  | inl hZ2 =>
                    rw [hZ2, nat_beq_refl 0] at hSzBF; nomatch hSzBF
                  | inr hOrd =>
                    cases hOrd with
                    | inl hL =>
                      rw [(nat_ble_iff _ _).mpr hL]; rfl
                    | inr hR =>
                      rw [(nat_ble_iff _ _).mpr hR, Bool.or_true]; rfl
          change
            ((if (Nat.beq szH 0 || Nat.beq b.size 0 ||
                    !Nat.beq ptrH.allocId b.allocId) = true then
                true
              else
                Nat.ble (ptrH.offsetBytes + szH) b.offset ||
                  Nat.ble (b.offset + b.size) ptrH.offsetBytes) && true) = true
          rw [hRaw]
          rfl
        change (openTraitSpanPairOk spH b && openTraitSpanOkWith spH bs) = true ∧
          (openTraitSpanPairWrRoOverlap spH b || openTraitSpanWrRoWith spH bs) = false
        rw [hPairOk, hIhOk, hPairWrRo, hIhWrRo]
        exact ⟨rfl, rfl⟩
    have ⟨hOkH, hWrRoH⟩ :=
      hHeadWalk (descListSpans dsRo) (readOnly_spans_props hRo) hDisj
    change openTraitSpansCompatible (spH :: descListSpans dsRo) = true ∧
      openTraitSpansHasWrRoOverlap (spH :: descListSpans dsRo) = false
    rw [openTraitSpansCompatible_cons, openTraitSpansHasWrRoOverlap_cons,
        hOkH, hTailCompat, hWrRoH, hTailWrRo]
    exact ⟨rfl, rfl⟩

/-! ## 4. Projected Memory Validity & Lookup Laws -/

theorem allocIdsValidV2026_weaken_seen :
    ∀ (xs : List V2026ByteAlloc) (s₁ s₂ : List AllocId),
      (∀ z, z ∈ s₂ → z ∈ s₁) →
      allocIdsValidV2026 s₁ xs = true →
      allocIdsValidV2026 s₂ xs = true
  | [], _, _, _, _ => rfl
  | x :: xs, s₁, s₂, hSub, hValid => by
    have ⟨hxNz, hxNot1, hxSz, hxAlLo, hxAlHi, hTail⟩ :=
      allocIdsValidV2026_head_props hValid
    have hAll1 := (natNotElem_iff_forall_ne x.allocId s₁).mp hxNot1
    have hxNot2 : natNotElem x.allocId s₂ = true :=
      (natNotElem_iff_forall_ne x.allocId s₂).mpr
        (fun z hz => hAll1 z (hSub z hz))
    exact allocIdsValidV2026_mk_cons hxNz hxNot2 hxSz hxAlLo hxAlHi
      (allocIdsValidV2026_weaken_seen xs (x.allocId :: s₁) (x.allocId :: s₂)
        (fun z hz => by
          cases hz with
          | head _ => exact .head _
          | tail _ hm => exact .tail _ (hSub z hm))
        hTail)

theorem allocIdsValidV2026_filter (pred : V2026ByteAlloc → Bool) :
    ∀ (seen : List AllocId) (xs : List V2026ByteAlloc),
      allocIdsValidV2026 seen xs = true →
      allocIdsValidV2026 seen (xs.filter pred) = true
  | _, [], _ => rfl
  | seen, x :: xs, hValid => by
    have ⟨hxNz, hxNot, hxSz, hxAlLo, hxAlHi, hTail⟩ :=
      allocIdsValidV2026_head_props hValid
    dsimp only [List.filter]
    cases pred x with
    | true =>
      exact allocIdsValidV2026_mk_cons hxNz hxNot hxSz hxAlLo hxAlHi
        (allocIdsValidV2026_filter pred (x.allocId :: seen) xs hTail)
    | false =>
      exact allocIdsValidV2026_filter pred seen xs
        (allocIdsValidV2026_weaken_seen xs (x.allocId :: seen) seen
          (fun _ hz => .tail _ hz) hTail)

/-- Theorem 4a: Projecting caller memory from any `CanonicalMemV2026` produces
a valid `V2026CallerMem`. -/
theorem projectTraitCallMem_valid {mem : V2026ByteMem}
    (spans : List OpenTraitCallSpan) (hCan : CanonicalMemV2026 mem) :
    validCallerMemV2026 (projectTraitCallMem mem spans) = true :=
  allocIdsValidV2026_filter _ [] mem.allocs hCan.validAllocs

theorem findV2026Alloc_filter_true {pred : V2026ByteAlloc → Bool}
    {aid : AllocId} (hPredId : ∀ a, a.allocId = aid → pred a = true) :
    ∀ {xs : List V2026ByteAlloc} {a : V2026ByteAlloc},
      findV2026Alloc aid xs = some a →
      findV2026Alloc aid (xs.filter pred) = some a
  | [], _, h => by nomatch h
  | x :: xs, a, h => by
    unfold findV2026Alloc at h
    dsimp only [List.filter]
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h
      injection h with hXA
      subst hXA
      rw [hPredId x (Nat.eq_of_beq_eq_true hEq)]
      change (if Nat.beq x.allocId aid then some x
              else findV2026Alloc aid (xs.filter pred)) = some x
      rw [hEq]
      rfl
    | false =>
      rw [hEq] at h
      cases pred x with
      | false => exact findV2026Alloc_filter_true hPredId h
      | true =>
        change (if Nat.beq x.allocId aid then some x
                else findV2026Alloc aid (xs.filter pred)) = some a
        rw [hEq]
        exact findV2026Alloc_filter_true hPredId h

theorem findV2026Alloc_filter_false {pred : V2026ByteAlloc → Bool}
    {aid : AllocId} (hPredId : ∀ a, a.allocId = aid → pred a = false) :
    ∀ xs : List V2026ByteAlloc,
      findV2026Alloc aid (xs.filter pred) = none
  | [] => rfl
  | x :: xs => by
    dsimp only [List.filter]
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hPredId x (Nat.eq_of_beq_eq_true hEq)]
      exact findV2026Alloc_filter_false hPredId xs
    | false =>
      cases pred x with
      | false => exact findV2026Alloc_filter_false hPredId xs
      | true =>
        unfold findV2026Alloc
        rw [hEq]
        exact findV2026Alloc_filter_false hPredId xs

/-- Theorem 4b: Every allocation referenced by `spans` resolves to the exact
same `V2026ByteAlloc` inside `projectTraitCallMem mem spans`. -/
theorem findAlloc_projectTraitCallMem_of_any {mem : V2026ByteMem}
    {spans : List OpenTraitCallSpan} {aid : AllocId} {a : V2026ByteAlloc}
    (hAny : spans.any (fun sp => Nat.beq sp.allocId aid) = true)
    (hFind : findV2026Alloc aid mem.allocs = some a) :
    findV2026Alloc aid (projectTraitCallMem mem spans).allocs = some a :=
  findV2026Alloc_filter_true (fun b hb => by rw [hb]; exact hAny) hFind

/-- Theorem 4c: Any allocation NOT referenced by `spans` is hidden (`none`) in
`projectTraitCallMem mem spans`. -/
theorem findAlloc_projectTraitCallMem_none {mem : V2026ByteMem}
    {spans : List OpenTraitCallSpan} {aid : AllocId}
    (hNotAny : spans.any (fun sp => Nat.beq sp.allocId aid) = false) :
    findV2026Alloc aid (projectTraitCallMem mem spans).allocs = none :=
  findV2026Alloc_filter_false (fun b hb => by rw [hb]; exact hNotAny) mem.allocs

/-! ## 5. Unchanged / Read-Only Call Merge Identity (`cm' = callCm`) -/

theorem allocByteBeqV2026_refl : ∀ b : AbstractByte, allocByteBeqV2026 b b = true
  | .uninit => rfl
  | .init byte none => by
    dsimp only [allocByteBeqV2026]
    rw [nat_beq_refl byte.toNat]
    rfl
  | .init byte (some (aid, tag)) => by
    dsimp only [allocByteBeqV2026]
    rw [nat_beq_refl byte.toNat, nat_beq_refl aid, nat_beq_refl tag]
    rfl

theorem eq_of_allocByteBeqV2026 :
    ∀ {b1 b2 : AbstractByte}, allocByteBeqV2026 b1 b2 = true → b1 = b2
  | .uninit, .uninit, _ => rfl
  | .uninit, .init _ _, h => by nomatch h
  | .init _ _, .uninit, h => by nomatch h
  | .init byte1 p1, .init byte2 p2, h => by
    unfold allocByteBeqV2026 at h
    have hb : byte1 = byte2 :=
      u8_eq_of_toNat_eq (Nat.eq_of_beq_eq_true (bool_and_left h))
    have hp := bool_and_right h
    subst hb
    cases p1 with
    | none =>
      cases p2 with
      | none => rfl
      | some _ => nomatch hp
    | some pair1 =>
      cases pair1 with
      | mk a1 t1 =>
        cases p2 with
        | none => nomatch hp
        | some pair2 =>
          cases pair2 with
          | mk a2 t2 =>
            rw [Nat.eq_of_beq_eq_true (bool_and_left hp),
                Nat.eq_of_beq_eq_true (bool_and_right hp)]

theorem allocBytesBeqV2026_refl :
    ∀ bs : List AbstractByte, allocBytesBeqV2026 bs bs = true
  | [] => rfl
  | b :: bs => by
    change (allocByteBeqV2026 b b && allocBytesBeqV2026 bs bs) = true
    rw [allocByteBeqV2026_refl b, allocBytesBeqV2026_refl bs]
    rfl

theorem checkTraitAllocByteUpdates_self (spans : List OpenTraitCallSpan)
    (cmAllocs : List V2026ByteAlloc) (aid : AllocId) (isAllocMut : Bool) :
    ∀ (i : Nat) (bs : List AbstractByte),
      checkTraitAllocByteUpdates spans cmAllocs aid isAllocMut i bs bs =
        some false
  | _, [] => rfl
  | i, b :: bs => by
    dsimp only [checkTraitAllocByteUpdates, List.foldr]
    rw [allocByteBeqV2026_refl b]
    exact checkTraitAllocByteUpdates_self spans cmAllocs aid isAllocMut
      (i + 1) bs

theorem any_span_of_mem {aid : AllocId} :
    ∀ {spans : List OpenTraitCallSpan} {sp : OpenTraitCallSpan},
      sp ∈ spans → sp.allocId = aid →
      spans.any (fun s => Nat.beq s.allocId aid) = true
  | [], _, h, _ => by nomatch h
  | s :: rest, _, .head _, hEq => by
    dsimp only [List.any]
    rw [hEq, nat_beq_refl aid]
    rfl
  | s :: rest, sp, .tail _ hm, hEq => by
    dsimp only [List.any]
    rw [any_span_of_mem hm hEq, Bool.or_true]

theorem sharedTraitSpansUnchanged_self {mem : V2026ByteMem}
    {spans : List OpenTraitCallSpan}
    (hPresent : ∀ sp, sp ∈ spans →
      ∃ a, findV2026Alloc sp.allocId mem.allocs = some a) :
    let callCm := projectTraitCallMem mem spans
    sharedTraitSpansUnchanged callCm callCm spans = true := by
  intro callCm
  have hWalk :
      ∀ rest : List OpenTraitCallSpan,
        (∀ sp, sp ∈ rest → sp ∈ spans) →
        sharedTraitSpansUnchanged callCm callCm rest = true := by
    intro rest hSub
    induction rest with
    | nil => rfl
    | cons sp tl ih =>
      change ((if sp.isWritable then true else
        match findV2026Alloc sp.allocId callCm.allocs,
              findV2026Alloc sp.allocId callCm.allocs with
        | some a, some a' =>
          (a'.live == a.live) &&
            allocBytesBeqV2026 ((a.bytes.drop sp.offset).take sp.size)
              ((a'.bytes.drop sp.offset).take sp.size)
        | _, _ => false) && sharedTraitSpansUnchanged callCm callCm tl) = true
      rw [ih (fun s hs => hSub s (.tail _ hs))]
      cases sp.isWritable with
      | true => rfl
      | false =>
        have ⟨a, hFindM⟩ := hPresent sp (hSub sp (.head _))
        have hFindCm : findV2026Alloc sp.allocId callCm.allocs = some a :=
          findAlloc_projectTraitCallMem_of_any
            (any_span_of_mem (hSub sp (.head _)) rfl) hFindM
        rw [hFindCm]
        dsimp only
        have hLiveRefl : (a.live == a.live) = true := by
          cases a.live <;> rfl
        rw [hLiveRefl,
            allocBytesBeqV2026_refl ((a.bytes.drop sp.offset).take sp.size)]
        rfl
  exact hWalk spans (fun _ h => h)

theorem findV2026Alloc_self_of_allocIdsValid (pref : List V2026ByteAlloc) :
    ∀ (xs : List V2026ByteAlloc) (seen : List AllocId),
      (∀ p, p ∈ pref → p.allocId ∈ seen) →
      allocIdsValidV2026 seen xs = true →
      ∀ a, a ∈ xs → findV2026Alloc a.allocId (pref ++ xs) = some a
  | [], _, _, _, _, ha => by nomatch ha
  | x :: xs, seen, hPrefSub, hValid, _, .head _ => by
    have ⟨_, hxNot, _, _, _, _⟩ := allocIdsValidV2026_head_props hValid
    have hAllNe := (natNotElem_iff_forall_ne x.allocId seen).mp hxNot
    have hNonePref : findV2026Alloc x.allocId pref = none :=
      findV2026Alloc_none_of_forall_ne
        (fun p hp hEq => hAllNe p.allocId (hPrefSub p hp) hEq.symm)
    rw [findV2026Alloc_append_of_none hNonePref]
    change (if Nat.beq x.allocId x.allocId then some x
            else findV2026Alloc x.allocId xs) = some x
    rw [nat_beq_refl x.allocId]
    rfl
  | x :: xs, seen, hPrefSub, hValid, a, .tail _ hm => by
    have ⟨_, _, _, _, _, hTail⟩ := allocIdsValidV2026_head_props hValid
    have hAssoc : pref ++ (x :: xs) = (pref ++ [x]) ++ xs := by
      rw [List.append_assoc]; rfl
    rw [hAssoc]
    exact findV2026Alloc_self_of_allocIdsValid (pref ++ [x]) xs
      (x.allocId :: seen)
      (fun p hp => by
        have hMemApp :
            ∀ (ys : List V2026ByteAlloc), p ∈ ys ++ [x] → p ∈ ys ∨ p = x := by
          intro ys hIn
          induction ys with
          | nil =>
            cases hIn with
            | head _ => exact .inr rfl
            | tail _ ht => nomatch ht
          | cons _ yr ih =>
            cases hIn with
            | head _ => exact .inl (.head _)
            | tail _ ht =>
              cases ih ht with
              | inl hl => exact .inl (.tail _ hl)
              | inr hr => exact .inr hr
        cases hMemApp pref hp with
        | inl hInP => exact .tail _ (hPrefSub p hInP)
        | inr hEqX => rw [hEqX]; exact .head _)
      hTail a hm

theorem collectNewTraitAllocs_self {callCm : V2026CallerMem}
    (hValid : validCallerMemV2026 callCm = true) (freshMinId : AllocId) :
    ∀ (nextRemap : Nat) (xs : List V2026ByteAlloc),
      (∀ a, a ∈ xs → a ∈ callCm.allocs) →
      collectNewTraitAllocs callCm callCm freshMinId nextRemap xs =
        some ([], [])
  | _, [], _ => rfl
  | nextRemap, a :: rest, hSub => by
    dsimp only [collectNewTraitAllocs, List.foldr]
    have hFind : findV2026Alloc a.allocId callCm.allocs = some a :=
      findV2026Alloc_self_of_allocIdsValid [] callCm.allocs []
        (fun _ hp => by nomatch hp) hValid a (hSub a (.head _))
    rw [hFind]
    exact collectNewTraitAllocs_self hValid freshMinId nextRemap rest
      (fun b hb => hSub b (.tail _ hb))

theorem collectProjectedTraitUpdates_self {spans : List OpenTraitCallSpan}
    {callCm : V2026CallerMem}
    (hValid : validCallerMemV2026 callCm = true)
    (hNoOwned : ∀ sp, sp ∈ spans → sp.isOwnedHeap = false) :
    ∀ xs : List V2026ByteAlloc,
      (∀ a, a ∈ xs → a ∈ callCm.allocs) →
      collectProjectedTraitUpdates spans callCm [] xs = some ([], [])
  | [], _ => rfl
  | a :: rest, hSub => by
    dsimp only [collectProjectedTraitUpdates, collectProjectedOneUpdate]
    have hFind : findV2026Alloc a.allocId callCm.allocs = some a :=
      findV2026Alloc_self_of_allocIdsValid [] callCm.allocs []
        (fun _ hp => by nomatch hp) hValid a (hSub a (.head _))
    have hNoOwnedAny :
        spans.any (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) =
          false := by
      have hWalk :
          ∀ ss : List OpenTraitCallSpan,
            (∀ sp, sp ∈ ss → sp.isOwnedHeap = false) →
            ss.any (fun sp =>
              sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) = false := by
        intro ss hAll
        induction ss with
        | nil => rfl
        | cons s sr ih =>
          dsimp only [List.any]
          rw [hAll s (.head _)]
          exact ih (fun t ht => hAll t (.tail _ ht))
      exact hWalk spans hNoOwned
    change (match collectProjectedOneUpdate spans callCm [] a,
                  collectProjectedTraitUpdates spans callCm [] rest with
      | some (none, _), some (upds, muts) => some (upds, muts)
      | some (some u, false), some (upds, muts) => some (u :: upds, muts)
      | some (some u, true), some (upds, muts) => some (u :: upds, u :: muts)
      | _, _ => none) = some ([], [])
    dsimp only [collectProjectedOneUpdate]
    rw [hFind, hNoOwnedAny,
        collectProjectedTraitUpdates_self hValid hNoOwned rest
          (fun b hb => hSub b (.tail _ hb))]
    dsimp only
    cases hLive : a.live with
    | false => rfl
    | true =>
      rw [nat_beq_refl a.alignBytes, mutabilityBeq_refl a.mutability,
          nat_beq_refl a.bytes.length]
      rw [checkTraitAllocByteUpdates_self spans callCm.allocs a.allocId
            (mutabilityBeq a.mutability .mut) 0 a.bytes]
      rfl

/-- Theorem 5a: Merging an unchanged projected memory (`cm' = callCm`) leaves
`mem1` completely identical (`mem2 = mem1`) for any non-owned span list. -/
theorem mergeTraitCallMem_unchanged {mem1 : V2026ByteMem}
    {spans : List OpenTraitCallSpan} (retVal : Value)
    (hCan : CanonicalMemV2026 mem1)
    (hSpans : ∀ sp, sp ∈ spans →
      sp.isOwnedHeap = false ∧
        ∃ a, findV2026Alloc sp.allocId mem1.allocs = some a) :
    let callCm := projectTraitCallMem mem1 spans
    mergeTraitCallMem mem1 spans callCm callCm retVal =
      some (mem1, callCm, retVal) := by
  intro callCm
  have hValidCm : validCallerMemV2026 callCm = true :=
    projectTraitCallMem_valid spans hCan
  have hShared : sharedTraitSpansUnchanged callCm callCm spans = true :=
    sharedTraitSpansUnchanged_self (fun sp hsp => (hSpans sp hsp).2)
  dsimp only [mergeTraitCallMem]
  rw [hValidCm, hShared]
  rw [collectNewTraitAllocs_self hValidCm _ _ callCm.allocs (fun _ h => h)]
  dsimp only
  rw [collectProjectedTraitUpdates_self hValidCm
        (fun sp hsp => (hSpans sp hsp).1) callCm.allocs (fun _ h => h)]
  cases mem1
  rfl

/-- Theorem 5b: Signature-list-generic read-only trait-call merge identity:
for ANY valid `ds : List OpenCallArgDesc`, an unchanged post-call memory
`cm' = callCm` merges to `some (mem1, callCm, retVal)` with
`MemFrameExtV2026 keepAll mem1 mem1` and preserves `descListValidInMem mem1 ds`. -/
theorem mergeTraitCallMem_unchanged_of_descList {mem1 : V2026ByteMem}
    {ds : List OpenCallArgDesc} (retVal : Value)
    (hCan : CanonicalMemV2026 mem1)
    (hValid : descListValidInMem mem1 ds = true) :
    let spans := descListSpans ds
    let callCm := projectTraitCallMem mem1 spans
    mergeTraitCallMem mem1 spans callCm callCm retVal =
      some (mem1, callCm, retVal) ∧
      MemFrameExtV2026 keepAll mem1 mem1 ∧
      descListValidInMem mem1 ds = true := by
  intro spans callCm
  have hLive := descListSpans_live_in_mem hValid
  exact ⟨mergeTraitCallMem_unchanged retVal hCan
          (fun sp hsp =>
            let ⟨hNo, a, hFind, _⟩ := hLive sp hsp
            ⟨hNo, a, hFind⟩),
         MemFrameExtV2026.refl keepAll hCan,
         hValid⟩

/-! ## 6. General Unprojected Frame Preservation & Mutable Window Write-Back -/

theorem nextAllocIdAfterAllocs_ge :
    ∀ (cur : AllocId) (xs : List V2026ByteAlloc),
      cur ≤ nextAllocIdAfterAllocs cur xs
  | cur, [] => Nat.le_refl cur
  | cur, a :: rest =>
    Nat.le_trans
      (nat_le_max_left_v2026 cur
        (Nat.max a.allocId (maxByteProvAllocIdV2026 a.bytes) + 1))
      (nextAllocIdAfterAllocs_ge _ rest)

theorem collectProjectedOneUpdate_allocId {spans : List OpenTraitCallSpan}
    {cm' : V2026CallerMem} {tbl : List (AllocId × AllocId)}
    {a u : V2026ByteAlloc} {b : Bool}
    (h : collectProjectedOneUpdate spans cm' tbl a = some (some u, b)) :
    u.allocId = a.allocId := by
  dsimp only [collectProjectedOneUpdate] at h
  cases hFind : findV2026Alloc a.allocId cm'.allocs with
  | none =>
    rw [hFind] at h
    dsimp only at h
    cases hOwn :
        spans.any
          (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) with
    | false => rw [hOwn] at h; nomatch h
    | true =>
      rw [hOwn] at h
      injection h with hp
      injection hp with hu _
      injection hu with hu'
      rw [← hu']
  | some a' =>
    rw [hFind] at h
    dsimp only at h
    cases hDead' : (!a'.live) with
    | true =>
      rw [hDead'] at h
      cases hOwn :
          spans.any
            (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) with
      | true =>
        rw [hOwn] at h
        injection h with hp
        injection hp with hu _
        injection hu with hu'
        rw [← hu']
      | false =>
        rw [hOwn] at h
        cases hDeadA : (!a.live) with
        | true => rw [hDeadA] at h; nomatch h
        | false => rw [hDeadA] at h; nomatch h
    | false =>
      rw [hDead'] at h
      cases hMeta :
          (!a.live || !Nat.beq a'.alignBytes a.alignBytes ||
            !mutabilityBeq a'.mutability a.mutability ||
            !Nat.beq a'.bytes.length a.bytes.length) with
      | true => rw [hMeta] at h; nomatch h
      | false =>
        rw [hMeta] at h
        cases hBytes :
            checkTraitAllocByteUpdates spans cm'.allocs a.allocId
              (mutabilityBeq a.mutability .mut) 0 a.bytes a'.bytes with
        | none => rw [hBytes] at h; nomatch h
        | some chg =>
          rw [hBytes] at h
          cases chg with
          | false => nomatch h
          | true =>
            injection h with hp
            injection hp with hu _
            injection hu with hu'
            rw [← hu']

theorem collectProjectedUpdates_sub_ids {spans : List OpenTraitCallSpan}
    {cm' : V2026CallerMem} {tbl : List (AllocId × AllocId)} :
    ∀ {xs upds muts : List V2026ByteAlloc},
      collectProjectedTraitUpdates spans cm' tbl xs = some (upds, muts) →
      ∀ u, u ∈ upds → ∃ a, a ∈ xs ∧ u.allocId = a.allocId
  | [], _, _, h, _, hu => by
    injection h with hEq
    injection hEq with hUpds _
    rw [← hUpds] at hu
    nomatch hu
  | a :: rest, upds, muts, h, v, hv => by
    change (match collectProjectedOneUpdate spans cm' tbl a,
                  collectProjectedTraitUpdates spans cm' tbl rest with
      | some (none, _), some (upds, muts) => some (upds, muts)
      | some (some u, false), some (upds, muts) => some (u :: upds, muts)
      | some (some u, true), some (upds, muts) => some (u :: upds, u :: muts)
      | _, _ => none) = some (upds, muts) at h
    cases hOne : collectProjectedOneUpdate spans cm' tbl a with
    | none => rw [hOne] at h; nomatch h
    | some onePair =>
      rw [hOne] at h
      cases hTail : collectProjectedTraitUpdates spans cm' tbl rest with
      | none =>
        rw [hTail] at h
        cases onePair with
        | mk optU b =>
          cases optU with
          | none => nomatch h
          | some _ => cases b <;> nomatch h
      | some tailPair =>
        rw [hTail] at h
        cases onePair with
        | mk optU b =>
          cases tailPair with
          | mk updsR mutsR =>
            cases optU with
            | none =>
              injection h with hp
              injection hp with hU _
              rw [← hU] at hv
              have ⟨src, hIn, hId⟩ := collectProjectedUpdates_sub_ids hTail v hv
              exact ⟨src, .tail _ hIn, hId⟩
            | some w =>
              cases b with
              | false =>
                injection h with hp
                injection hp with hU _
                rw [← hU] at hv
                cases hv with
                | head _ =>
                  exact ⟨a, .head _, collectProjectedOneUpdate_allocId hOne⟩
                | tail _ ht =>
                  have ⟨src, hIn, hId⟩ :=
                    collectProjectedUpdates_sub_ids hTail v ht
                  exact ⟨src, .tail _ hIn, hId⟩
              | true =>
                injection h with hp
                injection hp with hU _
                rw [← hU] at hv
                cases hv with
                | head _ =>
                  exact ⟨a, .head _, collectProjectedOneUpdate_allocId hOne⟩
                | tail _ ht =>
                  have ⟨src, hIn, hId⟩ :=
                    collectProjectedUpdates_sub_ids hTail v ht
                  exact ⟨src, .tail _ hIn, hId⟩

theorem findV2026Alloc_replaceTraitAllocationsList_ne {aid : AllocId} :
    ∀ (upds allocs : List V2026ByteAlloc),
      (∀ u, u ∈ upds → aid ≠ u.allocId) →
      findV2026Alloc aid (replaceTraitAllocationsList allocs upds) =
        findV2026Alloc aid allocs
  | [], _, _ => rfl
  | u :: rest, allocs, hNe => by
    change findV2026Alloc aid
        (replaceTraitAllocationsList (replaceV2026Alloc u allocs) rest) =
      findV2026Alloc aid allocs
    rw [findV2026Alloc_replaceTraitAllocationsList_ne rest
          (replaceV2026Alloc u allocs) (fun v hv => hNe v (.tail _ hv)),
        findV2026Alloc_replaceV2026Alloc_ne (hNe u (.head _))]

theorem mem_filter_pred_v2026 {α : Type} {pred : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs.filter pred → pred x = true
  | [], _, h => by nomatch h
  | y :: ys, x, h => by
    dsimp only [List.filter] at h
    cases hPy : pred y with
    | false => rw [hPy] at h; exact mem_filter_pred_v2026 h
    | true =>
      rw [hPy] at h
      cases h with
      | head _ => exact hPy
      | tail _ ht => exact mem_filter_pred_v2026 ht

/-- Theorem 6a: Every `some` outcome of `mergeTraitCallMem` monotonically
advances `nextAllocId` and preserves byte-for-byte every caller allocation in
`mem1` not referenced by `spans`. -/
theorem mergeTraitCallMem_preserves_unprojected {mem1 mem2 : V2026ByteMem}
    {spans : List OpenTraitCallSpan} {cm' cmRemapped : V2026CallerMem}
    {retVal retVal' : Value}
    (hMerge :
      mergeTraitCallMem mem1 spans (projectTraitCallMem mem1 spans) cm' retVal =
        some (mem2, cmRemapped, retVal')) :
    mem1.nextAllocId ≤ mem2.nextAllocId ∧
      ∀ aid a,
        spans.any (fun sp => Nat.beq sp.allocId aid) = false →
        findV2026Alloc aid mem1.allocs = some a →
        findV2026Alloc aid mem2.allocs = some a := by
  unfold mergeTraitCallMem at hMerge
  cases hG :
      (!validCallerMemV2026 cm' ||
        !sharedTraitSpansUnchanged
          (projectTraitCallMem mem1 spans) cm' spans) with
  | true => rw [hG] at hMerge; nomatch hMerge
  | false =>
    rw [hG] at hMerge
    dsimp only at hMerge
    cases hNew :
        collectNewTraitAllocs (projectTraitCallMem mem1 spans) cm' _ _
          cm'.allocs with
    | none => rw [hNew] at hMerge; nomatch hMerge
    | some newPair =>
      cases newPair with
      | mk newAllocs tbl =>
        rw [hNew] at hMerge
        dsimp only at hMerge
        cases hUpd :
            collectProjectedTraitUpdates spans cm' tbl
              (projectTraitCallMem mem1 spans).allocs with
        | none => rw [hUpd] at hMerge; nomatch hMerge
        | some updPair =>
          cases updPair with
          | mk upds muts =>
            rw [hUpd] at hMerge
            injection hMerge with hTup
            injection hTup with hMem2 _
            rw [← hMem2]
            refine ⟨nextAllocIdAfterAllocs_ge mem1.nextAllocId _, ?_⟩
            intro aid a hNotSpan hFind1
            have hAllNe : ∀ u, u ∈ upds → aid ≠ u.allocId := by
              intro u hu hEqId
              have ⟨src, hInProj, hUId⟩ :=
                collectProjectedUpdates_sub_ids hUpd u hu
              have hAnySrc := mem_filter_pred_v2026 hInProj
              rw [hEqId, hUId, hAnySrc] at hNotSpan
              nomatch hNotSpan
            have hFind1' :
                findV2026Alloc aid
                  (replaceTraitAllocationsList mem1.allocs upds) = some a := by
              rw [findV2026Alloc_replaceTraitAllocationsList_ne upds
                    mem1.allocs hAllNe]
              exact hFind1
            cases remapNewTraitAllocs tbl newAllocs with
            | nil => exact hFind1'
            | cons _ _ => exact findV2026Alloc_append_left hFind1'

/-! ## 6. General Soundness of `mergeTraitCallMem`: Read-Only Spans & Canonical Frame -/

theorem eq_of_allocBytesBeqV2026 :
    ∀ {xs ys : List AbstractByte}, allocBytesBeqV2026 xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by nomatch h
  | _ :: _, [], h => by nomatch h
  | b1 :: r1, b2 :: r2, h => by
    change (allocByteBeqV2026 b1 b2 && allocBytesBeqV2026 r1 r2) = true at h
    rw [eq_of_allocByteBeqV2026 (bool_and_left h),
        eq_of_allocBytesBeqV2026 (bool_and_right h)]

theorem remapChangedTraitAllocBytes_nil_right (tbl : List (AllocId × AllocId)) :
    ∀ xs : List AbstractByte, remapChangedTraitAllocBytes tbl xs [] = xs
  | [] => rfl
  | b :: bs => congrArg (List.cons b) (remapChangedTraitAllocBytes_nil_right tbl bs)

theorem remapChangedTraitAllocBytes_length (tbl : List (AllocId × AllocId)) :
    ∀ (xs ys : List AbstractByte),
      (remapChangedTraitAllocBytes tbl xs ys).length = xs.length
  | [], _ => rfl
  | b1 :: r1, [] => by
    change (b1 :: remapChangedTraitAllocBytes tbl r1 []).length = (b1 :: r1).length
    rw [remapChangedTraitAllocBytes_nil_right]
  | _ :: r1, _ :: r2 =>
    congrArg Nat.succ (remapChangedTraitAllocBytes_length tbl r1 r2)

theorem take_drop_remapChangedTraitAllocBytes (tbl : List (AllocId × AllocId)) :
    ∀ (off sz : Nat) (xs ys : List AbstractByte),
      (xs.drop off).take sz = (ys.drop off).take sz →
      ((remapChangedTraitAllocBytes tbl xs ys).drop off).take sz =
        (xs.drop off).take sz
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, [], _, _ => rfl
  | 0, sz + 1, b1 :: r1, [], _ => by
    rw [remapChangedTraitAllocBytes_nil_right]
  | 0, sz + 1, b1 :: r1, b2 :: r2, hEq => by
    dsimp only [List.drop, List.take] at hEq
    injection hEq with hB hRest
    subst hB
    change
      ((if allocByteBeqV2026 b1 b1 then b1
        else
          match b1 with
          | .uninit => .uninit
          | .init byte none => .init byte none
          | .init byte (some (aid, tag)) =>
            .init byte (some (remapTraitAllocId tbl aid, tag))) ::
        remapChangedTraitAllocBytes tbl r1 r2).take (sz + 1) =
      b1 :: r1.take sz
    rw [allocByteBeqV2026_refl b1]
    exact congrArg (List.cons b1)
      (take_drop_remapChangedTraitAllocBytes tbl 0 sz r1 r2 hRest)
  | _ + 1, _, [], _, _ => rfl
  | off + 1, sz, b1 :: r1, [], _ => by
    rw [remapChangedTraitAllocBytes_nil_right]
  | off + 1, sz, _ :: r1, _ :: r2, hEq => by
    dsimp only [List.drop] at hEq
    exact take_drop_remapChangedTraitAllocBytes tbl off sz r1 r2 hEq

theorem sharedTraitSpansUnchanged_mem {callCm cm' : V2026CallerMem} :
    ∀ {spans : List OpenTraitCallSpan},
      sharedTraitSpansUnchanged callCm cm' spans = true →
      ∀ sp, sp ∈ spans → sp.isWritable = false →
        ∃ a a',
          findV2026Alloc sp.allocId callCm.allocs = some a ∧
          findV2026Alloc sp.allocId cm'.allocs = some a' ∧
          a'.live = a.live ∧
          (a'.bytes.drop sp.offset).take sp.size =
            (a.bytes.drop sp.offset).take sp.size
  | [], _, _, hMem, _ => by nomatch hMem
  | hd :: tl, hUnch, sp, hMem, hRo => by
    change ((if hd.isWritable then true else
      match findV2026Alloc hd.allocId callCm.allocs,
            findV2026Alloc hd.allocId cm'.allocs with
      | some a, some a' =>
        (a'.live == a.live) &&
          allocBytesBeqV2026 ((a.bytes.drop hd.offset).take hd.size)
            ((a'.bytes.drop hd.offset).take hd.size)
      | _, _ => false) && sharedTraitSpansUnchanged callCm cm' tl) = true at hUnch
    have hHead := bool_and_left hUnch
    have hTail := bool_and_right hUnch
    cases hMem with
    | head _ =>
      rw [hRo] at hHead
      cases hF1 : findV2026Alloc hd.allocId callCm.allocs with
      | none => rw [hF1] at hHead; nomatch hHead
      | some a =>
        rw [hF1] at hHead
        cases hF2 : findV2026Alloc hd.allocId cm'.allocs with
        | none => rw [hF2] at hHead; nomatch hHead
        | some a' =>
          rw [hF2] at hHead
          have hLiveBool := bool_and_left hHead
          have hBytesBool := bool_and_right hHead
          have hLive : a'.live = a.live := by
            cases ha' : a'.live <;> cases ha : a.live
            · rfl
            · rw [ha', ha] at hLiveBool; nomatch hLiveBool
            · rw [ha', ha] at hLiveBool; nomatch hLiveBool
            · rfl
          exact ⟨a, a', rfl, rfl, hLive,
                 (eq_of_allocBytesBeqV2026 hBytesBool).symm⟩
    | tail _ hIn =>
      exact sharedTraitSpansUnchanged_mem hTail sp hIn hRo

private theorem findV2026Alloc_filter_some {pred : V2026ByteAlloc → Bool}
    {aid : AllocId} :
    ∀ {xs : List V2026ByteAlloc} {a : V2026ByteAlloc},
      allocIdsValidV2026 [] xs = true →
      findV2026Alloc aid (xs.filter pred) = some a →
      findV2026Alloc aid xs = some a := by
  intro xs a hVal hFind
  have ⟨hId, hMemF⟩ := findV2026Alloc_some_mem hFind
  have hMem : a ∈ xs := by
    have hSub : ∀ (ys : List V2026ByteAlloc) (z : V2026ByteAlloc),
        z ∈ ys.filter pred → z ∈ ys := by
      intro ys z
      induction ys with
      | nil => intro hz; nomatch hz
      | cons y yr ih =>
        intro hz
        dsimp only [List.filter] at hz
        cases hP : pred y with
        | false => rw [hP] at hz; exact .tail _ (ih hz)
        | true =>
          rw [hP] at hz
          cases hz with
          | head _ => exact .head _
          | tail _ ht => exact .tail _ (ih ht)
    exact hSub xs a hMemF
  rw [← hId]
  exact findV2026Alloc_self_of_allocIdsValid [] xs [] (fun _ h => by nomatch h) hVal a hMem

private theorem collectProjectedOneUpdate_props {spans : List OpenTraitCallSpan}
    {cm' : V2026CallerMem} {tbl : List (AllocId × AllocId)}
    {a u : V2026ByteAlloc} {chg : Bool}
    (h : collectProjectedOneUpdate spans cm' tbl a = some (some u, chg)) :
    u.allocId = a.allocId ∧
      u.alignBytes = a.alignBytes ∧
      u.mutability = a.mutability ∧
      u.bytes.length = a.bytes.length ∧
      (spans.any (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) = false →
        ∃ a',
          findV2026Alloc a.allocId cm'.allocs = some a' ∧
          u.live = a.live ∧
          a'.bytes.length = a.bytes.length ∧
          checkTraitAllocByteUpdates spans cm'.allocs a.allocId
            (mutabilityBeq a.mutability .mut) 0 a.bytes a'.bytes = some true ∧
          (u.bytes = a'.bytes ∨
            u.bytes = remapChangedTraitAllocBytes tbl a.bytes a'.bytes)) := by
  dsimp only [collectProjectedOneUpdate] at h
  cases hF : findV2026Alloc a.allocId cm'.allocs with
  | none =>
    rw [hF] at h
    cases hOwn :
        spans.any (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) with
    | false => rw [hOwn] at h; nomatch h
    | true =>
      rw [hOwn] at h
      injection h with hp
      injection hp with hu _
      injection hu with hu'
      rw [← hu']
      exact ⟨rfl, rfl, rfl, rfl, fun hF => by nomatch hF⟩
  | some a' =>
    rw [hF] at h
    dsimp only at h
    cases hDead' : (!a'.live) with
    | true =>
      rw [hDead'] at h
      cases hOwn :
          spans.any (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) with
      | true =>
        rw [hOwn] at h
        injection h with hp
        injection hp with hu _
        injection hu with hu'
        rw [← hu']
        exact ⟨rfl, rfl, rfl, rfl, fun hF => by nomatch hF⟩
      | false =>
        rw [hOwn] at h
        cases hDeadA : (!a.live) with
        | true => rw [hDeadA] at h; nomatch h
        | false => rw [hDeadA] at h; nomatch h
    | false =>
      rw [hDead'] at h
      cases hMeta :
          (!a.live || !Nat.beq a'.alignBytes a.alignBytes ||
            !mutabilityBeq a'.mutability a.mutability ||
            !Nat.beq a'.bytes.length a.bytes.length) with
      | true => rw [hMeta] at h; nomatch h
      | false =>
        rw [hMeta] at h
        have ⟨_, hLenNotF⟩ := (bool_or_eq_false_iff _ _).mp hMeta
        have hLenEq : a'.bytes.length = a.bytes.length :=
          Nat.eq_of_beq_eq_true (bool_not_false_eq_true hLenNotF)
        cases hBytes :
            checkTraitAllocByteUpdates spans cm'.allocs a.allocId
              (mutabilityBeq a.mutability .mut) 0 a.bytes a'.bytes with
        | none => rw [hBytes] at h; nomatch h
        | some chg' =>
          rw [hBytes] at h
          cases chg' with
          | false => nomatch h
          | true =>
            injection h with hp
            injection hp with hu _
            injection hu with hu'
            rw [← hu']
            cases tbl with
            | nil =>
              exact ⟨rfl, rfl, rfl, hLenEq,
                     fun _ => ⟨a', rfl, rfl, hLenEq, hBytes, .inl rfl⟩⟩
            | cons p ps =>
              exact ⟨rfl, rfl, rfl,
                     remapChangedTraitAllocBytes_length (p :: ps) a.bytes a'.bytes,
                     fun _ => ⟨a', rfl, rfl, hLenEq, hBytes, .inr rfl⟩⟩

private theorem collectProjectedUpdates_unique_hit {spans : List OpenTraitCallSpan}
    {cm' : V2026CallerMem} {tbl : List (AllocId × AllocId)} {aid : AllocId}
    {a : V2026ByteAlloc} :
    ∀ {seen : List AllocId} {xs upds muts allocs : List V2026ByteAlloc},
      allocIdsValidV2026 seen xs = true →
      collectProjectedTraitUpdates spans cm' tbl xs = some (upds, muts) →
      findV2026Alloc aid xs = some a →
      findV2026Alloc aid allocs = some a →
      (findV2026Alloc aid (replaceTraitAllocationsList allocs upds) = some a) ∨
        (∃ u chg,
          collectProjectedOneUpdate spans cm' tbl a = some (some u, chg) ∧
          findV2026Alloc aid (replaceTraitAllocationsList allocs upds) = some u)
  | _, [], _, _, _, _, _, hFindXs, _ => by nomatch hFindXs
  | seen, x :: xr, upds, muts, allocs, hVal, hCol, hFindXs, hFindA => by
    have ⟨_, _, _, _, _, hValR⟩ := allocIdsValidV2026_head_props hVal
    change (match collectProjectedOneUpdate spans cm' tbl x,
                  collectProjectedTraitUpdates spans cm' tbl xr with
      | some (none, _), some (upds, muts) => some (upds, muts)
      | some (some u, false), some (upds, muts) => some (u :: upds, muts)
      | some (some u, true), some (upds, muts) => some (u :: upds, u :: muts)
      | _, _ => none) = some (upds, muts) at hCol
    cases hOne : collectProjectedOneUpdate spans cm' tbl x with
    | none => rw [hOne] at hCol; nomatch hCol
    | some onePair =>
      rw [hOne] at hCol
      cases hTail : collectProjectedTraitUpdates spans cm' tbl xr with
      | none =>
        rw [hTail] at hCol
        cases onePair with
        | mk optU b => cases optU with | none => nomatch hCol | some _ => cases b <;> nomatch hCol
      | some tailPair =>
        rw [hTail] at hCol
        cases onePair with
        | mk optU b =>
          cases tailPair with
          | mk updsR mutsR =>
            have hNoDupR : ∀ z, z ∈ xr → z.allocId ≠ x.allocId := by
              intro z hz hEq
              have hNotIn : ∀ (ys : List V2026ByteAlloc) (sn : List AllocId),
                  allocIdsValidV2026 sn ys = true →
                  ∀ w, w ∈ ys → ∀ s, s ∈ sn → w.allocId ≠ s := by
                intro ys
                induction ys with
                | nil => intro _ _ _ hw; nomatch hw
                | cons y yr ihy =>
                  intro sn hV w hw s hs
                  have ⟨_, hNot, _, _, _, hTV⟩ := allocIdsValidV2026_head_props hV
                  cases hw with
                  | head _ =>
                    exact (natNotElem_iff_forall_ne y.allocId sn).mp hNot s hs
                  | tail _ ht => exact ihy (y.allocId :: sn) hTV w ht s (.tail _ hs)
              exact hNotIn xr (x.allocId :: seen) hValR z hz x.allocId (.head _) hEq
            have hTailNeX : ∀ v, v ∈ updsR → x.allocId ≠ v.allocId := by
              intro v hv hEq
              have ⟨src, hSrcIn, hVId⟩ := collectProjectedUpdates_sub_ids hTail v hv
              exact hNoDupR src hSrcIn (hVId.symm.trans hEq.symm)
            change (if Nat.beq x.allocId aid then some x else findV2026Alloc aid xr) =
              some a at hFindXs
            cases hEqX : Nat.beq x.allocId aid with
            | true =>
              rw [hEqX] at hFindXs
              injection hFindXs with hXA
              subst hXA
              have hAidEq : x.allocId = aid := Nat.eq_of_beq_eq_true hEqX
              cases optU with
              | none =>
                injection hCol with hp
                injection hp with hU _
                rw [← hU]
                left
                rw [findV2026Alloc_replaceTraitAllocationsList_ne updsR allocs
                      (by rw [← hAidEq]; exact hTailNeX)]
                exact hFindA
              | some u =>
                have hUId : u.allocId = aid :=
                  (collectProjectedOneUpdate_allocId hOne).trans hAidEq
                have hUpdsEq : upds = u :: updsR := by
                  cases b <;> (injection hCol with hp; injection hp with hU _; exact hU.symm)
                rw [hUpdsEq]
                right
                refine ⟨u, b, hOne, ?_⟩
                change findV2026Alloc aid
                    (replaceTraitAllocationsList (replaceV2026Alloc u allocs) updsR) =
                  some u
                rw [findV2026Alloc_replaceTraitAllocationsList_ne updsR
                      (replaceV2026Alloc u allocs)
                      (by rw [← hAidEq]; exact hTailNeX),
                    ← hUId]
                exact findV2026Alloc_replaceV2026Alloc_self (by rw [hUId]; exact hFindA)
            | false =>
              rw [hEqX] at hFindXs
              have hAidNeX : aid ≠ x.allocId := by
                intro hEq; rw [hEq, nat_beq_refl] at hEqX; nomatch hEqX
              cases optU with
              | none =>
                injection hCol with hp
                injection hp with hU _
                rw [← hU]
                exact collectProjectedUpdates_unique_hit hValR hTail hFindXs hFindA
              | some u =>
                have hAidNeU : aid ≠ u.allocId := by
                  rw [collectProjectedOneUpdate_allocId hOne]; exact hAidNeX
                have hUpdsEq : upds = u :: updsR := by
                  cases b <;> (injection hCol with hp; injection hp with hU _; exact hU.symm)
                rw [hUpdsEq]
                change (findV2026Alloc aid
                    (replaceTraitAllocationsList (replaceV2026Alloc u allocs) updsR) = some a) ∨
                  (∃ u' chg,
                    collectProjectedOneUpdate spans cm' tbl a = some (some u', chg) ∧
                    findV2026Alloc aid
                      (replaceTraitAllocationsList (replaceV2026Alloc u allocs) updsR) = some u')
                have hFindRepl : findV2026Alloc aid (replaceV2026Alloc u allocs) = some a := by
                  rw [findV2026Alloc_replaceV2026Alloc_ne hAidNeU]; exact hFindA
                exact collectProjectedUpdates_unique_hit hValR hTail hFindXs hFindRepl

/-- Theorem 6b (Read-Only Span Immutability Soundness): Whenever
`mergeTraitCallMem mem1 spans (projectTraitCallMem mem1 spans) cm' retVal`
returns `some (mem2, cmRemapped, retVal')` from a canonical memory `mem1`,
every non-writable span `sp ∈ spans` (`sp.isWritable = false`) whose allocation
is not transferred as an owned heap buffer preserves both its liveness and its
exact byte slice `(a.bytes.drop sp.offset).take sp.size` in `mem2` — even when
disjoint mutable spans mutate sibling bytes of the same allocation and even when
fresh callee allocations trigger id remapping (`tbl ≠ []`). -/
theorem mergeTraitCallMem_preserves_readonly_spans {mem1 mem2 : V2026ByteMem}
    {spans : List OpenTraitCallSpan} {cm' cmRemapped : V2026CallerMem}
    {retVal retVal' : Value}
    (hCan1 : CanonicalMemV2026 mem1)
    (hMerge :
      mergeTraitCallMem mem1 spans (projectTraitCallMem mem1 spans) cm' retVal =
        some (mem2, cmRemapped, retVal')) :
    ∀ sp, sp ∈ spans → sp.isWritable = false →
      (∀ sp2, sp2 ∈ spans → sp2.allocId = sp.allocId → sp2.isOwnedHeap = false) →
      ∃ a a2,
        findV2026Alloc sp.allocId mem1.allocs = some a ∧
        findV2026Alloc sp.allocId mem2.allocs = some a2 ∧
        a2.live = a.live ∧
        (a2.bytes.drop sp.offset).take sp.size =
          (a.bytes.drop sp.offset).take sp.size := by
  unfold mergeTraitCallMem at hMerge
  cases hG :
      (!validCallerMemV2026 cm' ||
        !sharedTraitSpansUnchanged
          (projectTraitCallMem mem1 spans) cm' spans) with
  | true => rw [hG] at hMerge; nomatch hMerge
  | false =>
    rw [hG] at hMerge
    dsimp only at hMerge
    have ⟨_, hSharedNotF⟩ := (bool_or_eq_false_iff _ _).mp hG
    have hShared :
        sharedTraitSpansUnchanged (projectTraitCallMem mem1 spans) cm' spans = true :=
      bool_not_false_eq_true hSharedNotF
    cases hNew :
        collectNewTraitAllocs (projectTraitCallMem mem1 spans) cm' _ _
          cm'.allocs with
    | none => rw [hNew] at hMerge; nomatch hMerge
    | some newPair =>
      cases newPair with
      | mk newAllocs tbl =>
        rw [hNew] at hMerge
        dsimp only at hMerge
        cases hUpd :
            collectProjectedTraitUpdates spans cm' tbl
              (projectTraitCallMem mem1 spans).allocs with
        | none => rw [hUpd] at hMerge; nomatch hMerge
        | some updPair =>
          cases updPair with
          | mk upds muts =>
            rw [hUpd] at hMerge
            injection hMerge with hTup
            injection hTup with hMem2 _
            rw [← hMem2]
            intro sp hSpIn hSpRo hNoOwned
            have ⟨a, a', hFindCm, hFindCm', _, hSliceEq⟩ :=
              sharedTraitSpansUnchanged_mem hShared sp hSpIn hSpRo
            have hFindM1 : findV2026Alloc sp.allocId mem1.allocs = some a :=
              findV2026Alloc_filter_some hCan1.validAllocs hFindCm
            have ⟨hAId, _⟩ := findV2026Alloc_some_mem hFindM1
            have hValCm :
                allocIdsValidV2026 [] (projectTraitCallMem mem1 spans).allocs = true :=
              projectTraitCallMem_valid spans hCan1
            have hLiftAppend :
                ∀ a2,
                  findV2026Alloc sp.allocId
                    (replaceTraitAllocationsList mem1.allocs upds) = some a2 →
                  findV2026Alloc sp.allocId
                    (match remapNewTraitAllocs tbl newAllocs with
                     | [] => replaceTraitAllocationsList mem1.allocs upds
                     | _ =>
                       replaceTraitAllocationsList mem1.allocs upds ++
                         remapNewTraitAllocs tbl newAllocs) = some a2 := by
              intro a2 hF
              cases remapNewTraitAllocs tbl newAllocs with
              | nil => exact hF
              | cons _ _ => exact findV2026Alloc_append_left hF
            cases collectProjectedUpdates_unique_hit hValCm hUpd hFindCm hFindM1 with
            | inl hSame =>
              exact ⟨a, a, hFindM1, hLiftAppend a hSame, rfl, rfl⟩
            | inr hHit =>
              have ⟨u, _, hOneU, hFindU⟩ := hHit
              have hNoOwnedAny :
                  spans.any (fun s => s.isOwnedHeap && Nat.beq s.allocId a.allocId) =
                    false := by
                have hWalk :
                    ∀ ss : List OpenTraitCallSpan,
                      (∀ s, s ∈ ss → s.allocId = sp.allocId → s.isOwnedHeap = false) →
                      ss.any (fun s => s.isOwnedHeap && Nat.beq s.allocId a.allocId) =
                        false := by
                  intro ss
                  induction ss with
                  | nil => intro _; rfl
                  | cons s sr ih =>
                    intro hAll
                    dsimp only [List.any]
                    cases hIdS : Nat.beq s.allocId a.allocId with
                    | false =>
                      rw [Bool.and_false]
                      exact ih (fun t ht => hAll t (.tail _ ht))
                    | true =>
                      have hSEq : s.allocId = sp.allocId :=
                        (Nat.eq_of_beq_eq_true hIdS).trans hAId
                      rw [hAll s (.head _) hSEq]
                      exact ih (fun t ht => hAll t (.tail _ ht))
                exact hWalk spans hNoOwned
              have hOwnedProps := (collectProjectedOneUpdate_props hOneU).2.2.2.2
              have ⟨a'', hFindCm'', hULive, _, _, hUBytes⟩ := hOwnedProps hNoOwnedAny
              rw [hAId, hFindCm'] at hFindCm''
              injection hFindCm'' with hA''Eq
              subst hA''Eq
              have hUSlice :
                  (u.bytes.drop sp.offset).take sp.size =
                    (a.bytes.drop sp.offset).take sp.size := by
                cases hUBytes with
                | inl hEqB => rw [hEqB]; exact hSliceEq
                | inr hRemapB =>
                  rw [hRemapB]
                  exact take_drop_remapChangedTraitAllocBytes tbl sp.offset sp.size
                    a.bytes a'.bytes hSliceEq.symm
              exact ⟨a, u, hFindM1, hLiftAppend u hFindU, hULive, hUSlice⟩

private theorem collectProjectedUpdates_all_props {spans : List OpenTraitCallSpan}
    {cm' : V2026CallerMem} {tbl : List (AllocId × AllocId)} :
    ∀ {xs upds muts : List V2026ByteAlloc},
      collectProjectedTraitUpdates spans cm' tbl xs = some (upds, muts) →
      ∀ u, u ∈ upds →
        ∃ a, a ∈ xs ∧ u.allocId = a.allocId ∧ u.alignBytes = a.alignBytes ∧
          u.bytes.length = a.bytes.length
  | [], _, _, h, _, hu => by
    injection h with hp; injection hp with hU _; rw [← hU] at hu; nomatch hu
  | a :: rest, upds, muts, h, v, hv => by
    change (match collectProjectedOneUpdate spans cm' tbl a,
                  collectProjectedTraitUpdates spans cm' tbl rest with
      | some (none, _), some (upds, muts) => some (upds, muts)
      | some (some u, false), some (upds, muts) => some (u :: upds, muts)
      | some (some u, true), some (upds, muts) => some (u :: upds, u :: muts)
      | _, _ => none) = some (upds, muts) at h
    cases hOne : collectProjectedOneUpdate spans cm' tbl a with
    | none => rw [hOne] at h; nomatch h
    | some onePair =>
      rw [hOne] at h
      cases hTail : collectProjectedTraitUpdates spans cm' tbl rest with
      | none =>
        rw [hTail] at h
        cases onePair with
        | mk optU b => cases optU with | none => nomatch h | some _ => cases b <;> nomatch h
      | some tailPair =>
        rw [hTail] at h
        cases onePair with
        | mk optU b =>
          cases tailPair with
          | mk updsR mutsR =>
            cases optU with
            | none =>
              injection h with hp; injection hp with hU _; rw [← hU] at hv
              have ⟨src, hIn, hProps⟩ := collectProjectedUpdates_all_props hTail v hv
              exact ⟨src, .tail _ hIn, hProps⟩
            | some w =>
              have hUpdsEq : upds = w :: updsR := by
                cases b <;> (injection h with hp; injection hp with hU _; exact hU.symm)
              rw [hUpdsEq] at hv
              cases hv with
              | head _ =>
                have hP := collectProjectedOneUpdate_props hOne
                exact ⟨a, .head _, hP.1, hP.2.1, hP.2.2.2.1⟩
              | tail _ ht =>
                have ⟨src, hIn, hProps⟩ := collectProjectedUpdates_all_props hTail v ht
                exact ⟨src, .tail _ hIn, hProps⟩

private theorem allocIdsValidV2026_replaceTraitAllocationsList :
    ∀ (upds allocs : List V2026ByteAlloc),
      allocIdsValidV2026 [] allocs = true →
      (∀ u, u ∈ upds →
        u.bytes.length < isizeMaxBytesV2026 ∧
        1 ≤ u.alignBytes ∧ u.alignBytes ≤ maxAlignBytesV2026) →
      allocIdsValidV2026 [] (replaceTraitAllocationsList allocs upds) = true
  | [], _, hVal, _ => hVal
  | u :: rest, allocs, hVal, hBounds => by
    have ⟨hSz, hAlLo, hAlHi⟩ := hBounds u (.head _)
    exact allocIdsValidV2026_replaceTraitAllocationsList rest (replaceV2026Alloc u allocs)
      (allocIdsValidV2026_replaceV2026Alloc hSz hAlLo hAlHi [] allocs hVal)
      (fun v hv => hBounds v (.tail _ hv))

private theorem mem_replaceTraitAllocationsList_or :
    ∀ (upds allocs : List V2026ByteAlloc) (b : V2026ByteAlloc),
      b ∈ replaceTraitAllocationsList allocs upds → b ∈ upds ∨ b ∈ allocs
  | [], _, _, hb => .inr hb
  | u :: rest, allocs, b, hb => by
    cases mem_replaceTraitAllocationsList_or rest (replaceV2026Alloc u allocs) b hb with
    | inl hR => exact .inl (.tail _ hR)
    | inr hA =>
      cases mem_replaceV2026Alloc_or hA with
      | inl hEq => rw [hEq]; exact .inl (.head _)
      | inr hIn => exact .inr hIn

private theorem nextAllocIdAfterAllocs_lt_of_mem :
    ∀ (cur : AllocId) (xs : List V2026ByteAlloc) (a : V2026ByteAlloc),
      a ∈ xs → a.allocId < nextAllocIdAfterAllocs cur xs
  | _, [], _, ha => by nomatch ha
  | cur, x :: rest, a, ha => by
    cases ha with
    | head _ =>
      have h1 : x.allocId ≤ Nat.max x.allocId (maxByteProvAllocIdV2026 x.bytes) :=
        nat_le_max_left_v2026 _ _
      have h2 : x.allocId < Nat.max x.allocId (maxByteProvAllocIdV2026 x.bytes) + 1 :=
        Nat.lt_succ_of_le h1
      have h3 :
          x.allocId <
            Nat.max cur (Nat.max x.allocId (maxByteProvAllocIdV2026 x.bytes) + 1) :=
        Nat.lt_of_lt_of_le h2 (nat_le_max_right_v2026 _ _)
      exact Nat.lt_of_lt_of_le h3 (nextAllocIdAfterAllocs_ge _ rest)
    | tail _ ht =>
      exact nextAllocIdAfterAllocs_lt_of_mem _ rest a ht

private theorem allocIdsValidV2026_append :
    ∀ (seen : List AllocId) (xs ys : List V2026ByteAlloc),
      allocIdsValidV2026 seen xs = true →
      allocIdsValidV2026 (xs.foldl (fun acc a => a.allocId :: acc) seen) ys = true →
      allocIdsValidV2026 seen (xs ++ ys) = true
  | _, [], _, _, hYs => hYs
  | seen, x :: xr, ys, hXs, hYs => by
    have ⟨hNz, hNot, hSz, hAlLo, hAlHi, hTail⟩ := allocIdsValidV2026_head_props hXs
    exact allocIdsValidV2026_mk_cons hNz hNot hSz hAlLo hAlHi
      (allocIdsValidV2026_append (x.allocId :: seen) xr ys hTail hYs)

private theorem foldl_cons_allocId_mem :
    ∀ (xs : List V2026ByteAlloc) (seen : List AllocId) (s : AllocId),
      s ∈ xs.foldl (fun acc a => a.allocId :: acc) seen →
      s ∈ seen ∨ ∃ a, a ∈ xs ∧ s = a.allocId
  | [], _, _, hs => .inl hs
  | x :: xr, seen, s, hs => by
    cases foldl_cons_allocId_mem xr (x.allocId :: seen) s hs with
    | inl hIn =>
      cases hIn with
      | head _ => exact .inr ⟨x, .head _, rfl⟩
      | tail _ ht => exact .inl ht
    | inr hEx =>
      have ⟨a, ha, hEq⟩ := hEx
      exact .inr ⟨a, .tail _ ha, hEq⟩

private theorem collectNewTraitAllocs_cons (callCm cm' : V2026CallerMem)
    (freshMinId : AllocId) (nextRemap : Nat)
    (a' : V2026ByteAlloc) (rest : List V2026ByteAlloc) :
    collectNewTraitAllocs callCm cm' freshMinId nextRemap (a' :: rest) =
      (match findV2026Alloc a'.allocId callCm.allocs with
       | some _ => collectNewTraitAllocs callCm cm' freshMinId nextRemap rest
       | none =>
         if !mutabilityBeq a'.mutability .mut ||
             allocsHaveTraitProvId a'.allocId callCm.allocs ||
             !bytesProvInTraitAllocs cm'.allocs a'.bytes then
           none
         else if Nat.ble freshMinId a'.allocId then
           match collectNewTraitAllocs callCm cm' freshMinId nextRemap rest with
           | none => none
           | some (news, tbl) => some (a' :: news, tbl)
         else
           match collectNewTraitAllocs callCm cm' freshMinId (nextRemap + 1) rest with
           | none => none
           | some (news, tbl) =>
             some (a' :: news, (a'.allocId, nextRemap) :: tbl)) := rfl

private theorem collectNewTraitAllocs_keys_and_vals {callCm cm' : V2026CallerMem}
    {freshMinId : AllocId} :
    ∀ {nextRemap : Nat} {xs news : List V2026ByteAlloc}
      {tbl : List (AllocId × AllocId)},
      collectNewTraitAllocs callCm cm' freshMinId nextRemap xs = some (news, tbl) →
      (∀ a, a ∈ news → a ∈ xs) ∧
      (∀ k r, (k, r) ∈ tbl →
        (∃ a, a ∈ news ∧ a.allocId = k ∧ k < freshMinId) ∧ nextRemap ≤ r) ∧
      (∀ a, a ∈ news → a.allocId < freshMinId →
        ∃ r, (a.allocId, r) ∈ tbl ∧ nextRemap ≤ r) ∧
      (∀ (k1 r1 k2 r2 : AllocId) (pre suf : List (AllocId × AllocId)),
        tbl = pre ++ (k1, r1) :: suf → (k2, r2) ∈ suf → r1 < r2)
  | _, [], _, _, h => by
    injection h with hp; injection hp with hN hT; rw [← hN, ← hT]
    exact ⟨(fun _ ha => by nomatch ha),
           (fun _ _ hIn => by nomatch hIn),
           (fun _ ha _ => by nomatch ha),
           (fun _ _ _ _ pre _ hEq _ => by cases pre <;> nomatch hEq)⟩
  | nextRemap, a' :: rest, news, tbl, h => by
    rw [collectNewTraitAllocs_cons] at h
    cases hFind : findV2026Alloc a'.allocId callCm.allocs with
    | some _ =>
      rw [hFind] at h
      have ⟨hSub, hTbl, hMap, hInc⟩ := collectNewTraitAllocs_keys_and_vals h
      exact ⟨fun b hb => .tail _ (hSub b hb), hTbl, hMap, hInc⟩
    | none =>
      rw [hFind] at h
      cases hBad :
          (!mutabilityBeq a'.mutability .mut ||
            allocsHaveTraitProvId a'.allocId callCm.allocs ||
            !bytesProvInTraitAllocs cm'.allocs a'.bytes) with
      | true => rw [hBad] at h; nomatch h
      | false =>
        rw [hBad] at h
        cases hGe : Nat.ble freshMinId a'.allocId with
        | true =>
          rw [hGe] at h
          cases hRec : collectNewTraitAllocs callCm cm' freshMinId nextRemap rest with
          | none => rw [hRec] at h; nomatch h
          | some pair =>
            cases pair with
            | mk newsR tblR =>
              rw [hRec] at h
              injection h with hp; injection hp with hN hT; rw [← hN, ← hT]
              have ⟨hSub, hTbl, hMap, hInc⟩ := collectNewTraitAllocs_keys_and_vals hRec
              refine ⟨?_, ?_, ?_, hInc⟩
              · intro b hb
                cases hb with
                | head _ => exact .head _
                | tail _ ht => exact .tail _ (hSub b ht)
              · intro k r hkr
                have ⟨⟨a, ha, hId, hLt⟩, hGeR⟩ := hTbl k r hkr
                exact ⟨⟨a, .tail _ ha, hId, hLt⟩, hGeR⟩
              · intro b hb hLt
                cases hb with
                | head _ =>
                  exact False.elim
                    (Nat.not_lt_of_ge ((nat_ble_iff freshMinId a'.allocId).mp hGe) hLt)
                | tail _ ht => exact hMap b ht hLt
        | false =>
          rw [hGe] at h
          have hLtFresh : a'.allocId < freshMinId :=
            (nat_ble_false_iff freshMinId a'.allocId).mp hGe
          cases hRec :
              collectNewTraitAllocs callCm cm' freshMinId (nextRemap + 1) rest with
          | none => rw [hRec] at h; nomatch h
          | some pair =>
            cases pair with
            | mk newsR tblR =>
              rw [hRec] at h
              injection h with hp; injection hp with hN hT; rw [← hN, ← hT]
              have ⟨hSub, hTbl, hMap, hInc⟩ := collectNewTraitAllocs_keys_and_vals hRec
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro b hb
                cases hb with
                | head _ => exact .head _
                | tail _ ht => exact .tail _ (hSub b ht)
              · intro k r hkr
                cases hkr with
                | head _ => exact ⟨⟨a', .head _, rfl, hLtFresh⟩, Nat.le_refl nextRemap⟩
                | tail _ ht =>
                  have ⟨⟨a, ha, hId, hLt⟩, hGeR⟩ := hTbl k r ht
                  exact ⟨⟨a, .tail _ ha, hId, hLt⟩,
                         Nat.le_trans (Nat.le_succ nextRemap) hGeR⟩
              · intro b hb hLt
                cases hb with
                | head _ => exact ⟨nextRemap, .head _, Nat.le_refl nextRemap⟩
                | tail _ ht =>
                  have ⟨r, hIn, hGeR⟩ := hMap b ht hLt
                  exact ⟨r, .tail _ hIn, Nat.le_trans (Nat.le_succ nextRemap) hGeR⟩
              · intro k1 r1 k2 r2 pre suf hEq hSuf
                cases pre with
                | nil =>
                  injection hEq with hHd hTl
                  injection hHd with _ hR1
                  subst hR1; subst hTl
                  have ⟨_, hGeR2⟩ := hTbl k2 r2 hSuf
                  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self nextRemap) hGeR2
                | cons p pr =>
                  injection hEq with _ hTl
                  exact hInc k1 r1 k2 r2 pr suf hTl hSuf

private theorem remapTraitAllocId_not_mem {aid : AllocId} :
    ∀ {tbl : List (AllocId × AllocId)},
      (∀ k r, (k, r) ∈ tbl → k ≠ aid) →
      remapTraitAllocId tbl aid = aid
  | [], _ => rfl
  | (k, r) :: rest, hNe => by
    dsimp only [remapTraitAllocId, List.foldr]
    rw [nat_beq_false_of_ne_v2026 (hNe k r (.head _))]
    exact remapTraitAllocId_not_mem (fun k' r' h => hNe k' r' (.tail _ h))

private theorem remapTraitAllocId_mem_of_nodup_keys {k r : AllocId} :
    ∀ {tbl : List (AllocId × AllocId)},
      (k, r) ∈ tbl →
      (∀ k' r1 r2, (k', r1) ∈ tbl → (k', r2) ∈ tbl → r1 = r2) →
      remapTraitAllocId tbl k = r
  | [], hIn, _ => by nomatch hIn
  | (k0, r0) :: rest, hIn, hUniq => by
    dsimp only [remapTraitAllocId, List.foldr]
    cases hEq : Nat.beq k0 k with
    | true =>
      have hk : k0 = k := Nat.eq_of_beq_eq_true hEq
      subst hk
      exact hUniq k0 r0 r (.head _) hIn
    | false =>
      cases hIn with
      | head _ => rw [nat_beq_refl] at hEq; nomatch hEq
      | tail _ ht =>
        exact remapTraitAllocId_mem_of_nodup_keys ht
          (fun k' r1 r2 h1 h2 => hUniq k' r1 r2 (.tail _ h1) (.tail _ h2))

private theorem mem_list_split {α : Type} :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∃ pre suf, xs = pre ++ x :: suf
  | [], _, h => by nomatch h
  | y :: yr, x, h => by
    cases h with
    | head _ => exact ⟨[], yr, rfl⟩
    | tail _ ht =>
      have ⟨pre, suf, hEq⟩ := mem_list_split ht
      exact ⟨y :: pre, suf, by rw [hEq]; rfl⟩

private theorem list_nodup_allocIds_of_valid :
    ∀ {seen : List AllocId} {xs : List V2026ByteAlloc},
      allocIdsValidV2026 seen xs = true →
      ∀ (a b : V2026ByteAlloc) (pre suf : List V2026ByteAlloc),
        xs = pre ++ a :: suf → b ∈ suf → a.allocId ≠ b.allocId
  | _, [], _, _, _, pre, _, hEq, _ => by cases pre <;> nomatch hEq
  | seen, x :: xr, hVal, a, b, pre, suf, hEq, hb => by
    have ⟨_, _, _, _, _, hValR⟩ := allocIdsValidV2026_head_props hVal
    cases pre with
    | nil =>
      injection hEq with hXA hSuf
      subst hXA; subst hSuf
      have hWalk :
          ∀ (ys : List V2026ByteAlloc) (sn : List AllocId),
            allocIdsValidV2026 sn ys = true →
            ∀ w, w ∈ ys → ∀ s, s ∈ sn → w.allocId ≠ s := by
        intro ys
        induction ys with
        | nil => intro _ _ _ hw; nomatch hw
        | cons y yr ih =>
          intro sn hV w hw s hs
          have ⟨_, hNot, _, _, _, hTV⟩ := allocIdsValidV2026_head_props hV
          cases hw with
          | head _ => exact (natNotElem_iff_forall_ne y.allocId sn).mp hNot s hs
          | tail _ ht => exact ih (y.allocId :: sn) hTV w ht s (.tail _ hs)
      exact fun hEqId => hWalk xr (x.allocId :: seen) hValR b hb x.allocId (.head _) hEqId.symm
    | cons p pr =>
      injection hEq with _ hTl
      exact list_nodup_allocIds_of_valid hValR a b pr suf hTl hb

private theorem collectNewTraitAllocs_sublist_nodup {callCm cm' : V2026CallerMem}
    {freshMinId : AllocId} :
    ∀ {seen : List AllocId} {nextRemap : Nat} {xs news : List V2026ByteAlloc}
      {tbl : List (AllocId × AllocId)},
      allocIdsValidV2026 seen xs = true →
      collectNewTraitAllocs callCm cm' freshMinId nextRemap xs = some (news, tbl) →
      (∀ (a b : V2026ByteAlloc) (pre suf : List V2026ByteAlloc),
        news = pre ++ a :: suf → b ∈ suf → a.allocId ≠ b.allocId) ∧
      (∀ k r1 r2, (k, r1) ∈ tbl → (k, r2) ∈ tbl → r1 = r2)
  | _, _, [], _, _, _, h => by
    injection h with hp; injection hp with hN hT; rw [← hN, ← hT]
    exact ⟨(fun _ _ pre _ hEq _ => by cases pre <;> nomatch hEq),
           (fun _ _ _ h1 => by nomatch h1)⟩
  | seen, nextRemap, x :: xr, news, tbl, hVal, h => by
    have ⟨_, _, _, _, _, hValR⟩ := allocIdsValidV2026_head_props hVal
    have hNeX : ∀ y, y ∈ xr → x.allocId ≠ y.allocId :=
      fun y hy => list_nodup_allocIds_of_valid hVal x y [] xr rfl hy
    rw [collectNewTraitAllocs_cons] at h
    cases hFind : findV2026Alloc x.allocId callCm.allocs with
    | some _ =>
      rw [hFind] at h
      exact collectNewTraitAllocs_sublist_nodup hValR h
    | none =>
      rw [hFind] at h
      cases hBad :
          (!mutabilityBeq x.mutability .mut ||
            allocsHaveTraitProvId x.allocId callCm.allocs ||
            !bytesProvInTraitAllocs cm'.allocs x.bytes) with
      | true => rw [hBad] at h; nomatch h
      | false =>
        rw [hBad] at h
        cases hGe : Nat.ble freshMinId x.allocId with
        | true =>
          rw [hGe] at h
          cases hRec : collectNewTraitAllocs callCm cm' freshMinId nextRemap xr with
          | none => rw [hRec] at h; nomatch h
          | some pair =>
            cases pair with
            | mk newsR tblR =>
              rw [hRec] at h
              injection h with hp; injection hp with hN hT; rw [← hN, ← hT]
              have ⟨hNodupR, hUniqR⟩ := collectNewTraitAllocs_sublist_nodup hValR hRec
              have ⟨hSubR, _, _, _⟩ := collectNewTraitAllocs_keys_and_vals hRec
              refine ⟨?_, hUniqR⟩
              intro a b pre suf hEq hb
              cases pre with
              | nil =>
                injection hEq with hXA hSuf
                subst hXA; subst hSuf
                exact hNeX b (hSubR b hb)
              | cons p pr =>
                injection hEq with _ hTl
                exact hNodupR a b pr suf hTl hb
        | false =>
          rw [hGe] at h
          cases hRec :
              collectNewTraitAllocs callCm cm' freshMinId (nextRemap + 1) xr with
          | none => rw [hRec] at h; nomatch h
          | some pair =>
            cases pair with
            | mk newsR tblR =>
              rw [hRec] at h
              injection h with hp; injection hp with hN hT; rw [← hN, ← hT]
              have ⟨hNodupR, hUniqR⟩ := collectNewTraitAllocs_sublist_nodup hValR hRec
              have ⟨hSubR, hTblR, _, _⟩ := collectNewTraitAllocs_keys_and_vals hRec
              refine ⟨?_, ?_⟩
              · intro a b pre suf hEq hb
                cases pre with
                | nil =>
                  injection hEq with hXA hSuf
                  subst hXA; subst hSuf
                  exact hNeX b (hSubR b hb)
                | cons p pr =>
                  injection hEq with _ hTl
                  exact hNodupR a b pr suf hTl hb
              · intro k r1 r2 h1 h2
                cases h1 with
                | head _ =>
                  cases h2 with
                  | head _ => rfl
                  | tail _ ht =>
                    have ⟨⟨a, ha, hId, _⟩, _⟩ := hTblR x.allocId r2 ht
                    exact False.elim (hNeX a (hSubR a ha) hId.symm)
                | tail _ ht1 =>
                  cases h2 with
                  | head _ =>
                    have ⟨⟨a, ha, hId, _⟩, _⟩ := hTblR x.allocId r1 ht1
                    exact False.elim (hNeX a (hSubR a ha) hId.symm)
                  | tail _ ht2 => exact hUniqR k r1 r2 ht1 ht2

private theorem allocIdsValidV2026_of_nodup_and_bounds :
    ∀ (seen : List AllocId) (xs : List V2026ByteAlloc),
      (∀ a, a ∈ xs →
        a.allocId ≠ 0 ∧
        (∀ s, s ∈ seen → a.allocId ≠ s) ∧
        a.bytes.length < isizeMaxBytesV2026 ∧
        1 ≤ a.alignBytes ∧ a.alignBytes ≤ maxAlignBytesV2026) →
      (∀ (a b : V2026ByteAlloc) (pre suf : List V2026ByteAlloc),
        xs = pre ++ a :: suf → b ∈ suf → a.allocId ≠ b.allocId) →
      allocIdsValidV2026 seen xs = true
  | _, [], _, _ => rfl
  | seen, x :: xr, hAll, hNodup => by
    have ⟨hNz, hSeen, hSz, hAlLo, hAlHi⟩ := hAll x (.head _)
    exact allocIdsValidV2026_mk_cons
      (by rw [nat_beq_false_of_ne_v2026 hNz]; rfl)
      ((natNotElem_iff_forall_ne x.allocId seen).mpr hSeen)
      ((nat_blt_iff _ _).mpr hSz)
      ((nat_ble_iff _ _).mpr hAlLo)
      ((nat_ble_iff _ _).mpr hAlHi)
      (allocIdsValidV2026_of_nodup_and_bounds (x.allocId :: seen) xr
        (fun a ha => by
          have ⟨h1, h2, h3, h4, h5⟩ := hAll a (.tail _ ha)
          refine ⟨h1, fun s hs => ?_, h3, h4, h5⟩
          cases hs with
          | head _ => exact fun hEq => hNodup x a [] xr rfl ha hEq.symm
          | tail _ ht => exact h2 s ht)
        (fun a b pre suf hEq hb => hNodup a b (x :: pre) suf (by rw [hEq]; rfl) hb))

private theorem list_map_split {α β : Type} (f : α → β) :
    ∀ {xs : List α} {pre suf : List β} {y : β},
      xs.map f = pre ++ y :: suf →
      ∃ preA a sufA,
        xs = preA ++ a :: sufA ∧ pre = preA.map f ∧ y = f a ∧ suf = sufA.map f
  | [], pre, _, _, h => by cases pre <;> nomatch h
  | x :: xr, [], suf, y, h => by
    dsimp only [List.map, List.nil_append] at h
    injection h with hY hSuf
    exact ⟨[], x, xr, rfl, rfl, hY.symm, hSuf.symm⟩
  | x :: xr, p :: pr, suf, y, h => by
    dsimp only [List.map, List.cons_append] at h
    injection h with hP hTl
    have ⟨preA, a, sufA, hXs, hPr, hY, hSuf⟩ := list_map_split f hTl
    exact ⟨x :: preA, a, sufA, (by rw [hXs]; rfl), (by rw [← hP, hPr]; rfl), hY, hSuf⟩

private theorem mem_of_mem_map {α β : Type} {f : α → β} :
    ∀ {xs : List α} {y : β}, y ∈ xs.map f → ∃ x, x ∈ xs ∧ y = f x
  | [], _, h => by nomatch h
  | x :: xr, y, h => by
    cases h with
    | head _ => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      have ⟨x', hx', hEq⟩ := mem_of_mem_map ht
      exact ⟨x', .tail _ hx', hEq⟩

private theorem list_length_map_v2026 {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xr => congrArg Nat.succ (list_length_map_v2026 f xr)

/-- Theorem 6c (Canonical-Memory & Unprojected Kripke Frame Soundness): Every
`some` outcome of `mergeTraitCallMem` from a canonical memory `mem1` produces a
canonical post-call memory `mem2` (`CanonicalMemV2026 mem2`) and a full
`MemFrameExtV2026` extension preserving every unprojected allocation. -/
theorem mergeTraitCallMem_memFrameExt_unprojected {mem1 mem2 : V2026ByteMem}
    {spans : List OpenTraitCallSpan} {cm' cmRemapped : V2026CallerMem}
    {retVal retVal' : Value}
    (hCan1 : CanonicalMemV2026 mem1)
    (hMerge :
      mergeTraitCallMem mem1 spans (projectTraitCallMem mem1 spans) cm' retVal =
        some (mem2, cmRemapped, retVal')) :
    CanonicalMemV2026 mem2 ∧
      MemFrameExtV2026
        (fun aid => !spans.any (fun sp => Nat.beq sp.allocId aid))
        mem1 mem2 := by
  have ⟨hNextLe, hPresUnproj⟩ := mergeTraitCallMem_preserves_unprojected hMerge
  unfold mergeTraitCallMem at hMerge
  cases hG :
      (!validCallerMemV2026 cm' ||
        !sharedTraitSpansUnchanged
          (projectTraitCallMem mem1 spans) cm' spans) with
  | true => rw [hG] at hMerge; nomatch hMerge
  | false =>
    rw [hG] at hMerge
    dsimp only at hMerge
    have ⟨hValidCm'NotF, _⟩ := (bool_or_eq_false_iff _ _).mp hG
    have hValidCm' : allocIdsValidV2026 [] cm'.allocs = true :=
      bool_not_false_eq_true hValidCm'NotF
    let freshMinId :=
      Nat.max (Nat.max 2 mem1.nextAllocId)
        (maxAllocAndProvIdV2026 mem1.allocs + 1)
    let remapBase :=
      Nat.max freshMinId (maxAllocAndProvIdV2026 cm'.allocs + 1)
    cases hNew :
        collectNewTraitAllocs (projectTraitCallMem mem1 spans) cm' freshMinId
          remapBase cm'.allocs with
    | none => rw [hNew] at hMerge; nomatch hMerge
    | some newPair =>
      cases newPair with
      | mk newAllocs tbl =>
        rw [hNew] at hMerge
        dsimp only at hMerge
        cases hUpd :
            collectProjectedTraitUpdates spans cm' tbl
              (projectTraitCallMem mem1 spans).allocs with
        | none => rw [hUpd] at hMerge; nomatch hMerge
        | some updPair =>
          cases updPair with
          | mk upds muts =>
            rw [hUpd] at hMerge
            injection hMerge with hTup
            injection hTup with hMem2 _
            rw [← hMem2] at hNextLe hPresUnproj ⊢
            let newAllocs' := remapNewTraitAllocs tbl newAllocs
            let allocs1 := replaceTraitAllocationsList mem1.allocs upds
            let nextId := nextAllocIdAfterAllocs mem1.nextAllocId (muts ++ newAllocs')
            have hSubProj :
                ∀ a, a ∈ (projectTraitCallMem mem1 spans).allocs → a ∈ mem1.allocs := by
              intro a ha
              have hWalk :
                  ∀ (ys : List V2026ByteAlloc) (p : V2026ByteAlloc → Bool)
                    (z : V2026ByteAlloc), z ∈ ys.filter p → z ∈ ys := by
                intro ys p z
                induction ys with
                | nil => intro hz; nomatch hz
                | cons y yr ih =>
                  intro hz
                  dsimp only [List.filter] at hz
                  cases hPy : p y with
                  | false => rw [hPy] at hz; exact .tail _ (ih hz)
                  | true =>
                    rw [hPy] at hz
                    cases hz with
                    | head _ => exact .head _
                    | tail _ ht => exact .tail _ (ih ht)
              exact hWalk mem1.allocs _ a ha
            have hUpdBounds :
                ∀ u, u ∈ upds →
                  u.bytes.length < isizeMaxBytesV2026 ∧
                  1 ≤ u.alignBytes ∧ u.alignBytes ≤ maxAlignBytesV2026 ∧
                  u.allocId < mem1.nextAllocId := by
              intro u hu
              have ⟨a, hInProj, hIdEq, hAlEq, hLenEq⟩ :=
                collectProjectedUpdates_all_props hUpd u hu
              have hInM1 := hSubProj a hInProj
              have ⟨hSz, hAlLo, hAlHi⟩ :=
                allocIdsValidV2026_bounds_of_mem [] mem1.allocs a hCan1.validAllocs hInM1
              rw [hLenEq, hAlEq, hIdEq]
              exact ⟨hSz, hAlLo, hAlHi, hCan1.idsBelowNext a hInM1⟩
            have hVal1 : allocIdsValidV2026 [] allocs1 = true :=
              allocIdsValidV2026_replaceTraitAllocationsList upds mem1.allocs
                hCan1.validAllocs
                (fun u hu => let ⟨h1, h2, h3, _⟩ := hUpdBounds u hu; ⟨h1, h2, h3⟩)
            have hBelow1 : ∀ b, b ∈ allocs1 → b.allocId < mem1.nextAllocId := by
              intro b hb
              cases mem_replaceTraitAllocationsList_or upds mem1.allocs b hb with
              | inl hU => exact (hUpdBounds b hU).2.2.2
              | inr hM => exact hCan1.idsBelowNext b hM
            have hFreshGe2 : 2 ≤ freshMinId :=
              Nat.le_trans (nat_le_max_left_v2026 2 mem1.nextAllocId)
                (nat_le_max_left_v2026 _ _)
            have hFreshGeNext1 : mem1.nextAllocId ≤ freshMinId :=
              Nat.le_trans (nat_le_max_right_v2026 2 mem1.nextAllocId)
                (nat_le_max_left_v2026 _ _)
            have hRemapGtCm' :
                ∀ a, a ∈ cm'.allocs → a.allocId < remapBase := by
              intro a ha
              have h1 := maxAllocIdV2026_le_of_mem cm'.allocs a ha
              have h2 := nat_le_max_left_v2026 (maxAllocIdV2026 cm'.allocs)
                (maxAllocBytesProvIdV2026 cm'.allocs)
              have h3 : a.allocId < maxAllocAndProvIdV2026 cm'.allocs + 1 :=
                Nat.lt_succ_of_le (Nat.le_trans h1 h2)
              exact Nat.lt_of_lt_of_le h3 (nat_le_max_right_v2026 _ _)
            have ⟨hNewsSub, hTblProps, hMapLow, hTblInc⟩ :=
              collectNewTraitAllocs_keys_and_vals hNew
            have ⟨hNewsNodup, hTblUniq⟩ :=
              collectNewTraitAllocs_sublist_nodup hValidCm' hNew
            have hRemapIdVal :
                ∀ a, a ∈ newAllocs →
                  (freshMinId ≤ a.allocId →
                    remapTraitAllocId tbl a.allocId = a.allocId ∧
                    a.allocId < remapBase) ∧
                  (a.allocId < freshMinId →
                    ∃ r, remapTraitAllocId tbl a.allocId = r ∧
                      (a.allocId, r) ∈ tbl ∧ remapBase ≤ r) := by
              intro a ha
              constructor
              · intro hGe
                refine ⟨remapTraitAllocId_not_mem (fun k r hkr hEq => ?_),
                        hRemapGtCm' a (hNewsSub a ha)⟩
                have ⟨⟨_, _, _, hLt⟩, _⟩ := hTblProps k r hkr
                rw [hEq] at hLt
                exact Nat.not_lt_of_ge hGe hLt
              · intro hLt
                have ⟨r, hInT, hGeR⟩ := hMapLow a ha hLt
                exact ⟨r, remapTraitAllocId_mem_of_nodup_keys hInT hTblUniq, hInT, hGeR⟩
            have hNewAllocsValid :
                allocIdsValidV2026
                  (allocs1.foldl (fun acc a => a.allocId :: acc) []) newAllocs' = true := by
              let seen1 := allocs1.foldl (fun acc a => a.allocId :: acc) []
              have hSeenLtFresh : ∀ s, s ∈ seen1 → s < freshMinId := by
                intro s hs
                cases foldl_cons_allocId_mem allocs1 [] s hs with
                | inl hN => nomatch hN
                | inr hEx =>
                  have ⟨b, hb, hEq⟩ := hEx
                  rw [hEq]
                  exact Nat.lt_of_lt_of_le (hBelow1 b hb) hFreshGeNext1
              cases hTblCases : tbl with
              | nil =>
                have hNewEq : newAllocs' = newAllocs := by
                  dsimp only [newAllocs', remapNewTraitAllocs]
                  rw [hTblCases]
                rw [hNewEq]
                apply allocIdsValidV2026_of_nodup_and_bounds seen1 newAllocs
                · intro a ha
                  have hGe : freshMinId ≤ a.allocId := by
                    cases Nat.lt_or_ge a.allocId freshMinId with
                    | inl hLt =>
                      have ⟨r, hInT, _⟩ := hMapLow a ha hLt
                      rw [hTblCases] at hInT; nomatch hInT
                    | inr hG => exact hG
                  have ⟨hSz, hAlLo, hAlHi⟩ :=
                    allocIdsValidV2026_bounds_of_mem [] cm'.allocs a hValidCm' (hNewsSub a ha)
                  refine ⟨fun hZ => by
                            rw [hZ] at hGe
                            exact Nat.not_lt_of_ge (Nat.le_trans hFreshGe2 hGe) (by decide),
                          fun s hs hEq => by
                            rw [← hEq] at hs
                            exact Nat.not_lt_of_ge hGe (hSeenLtFresh a.allocId hs),
                          hSz, hAlLo, hAlHi⟩
                · exact hNewsNodup
              | cons t0 ts =>
                let mapFn : V2026ByteAlloc → V2026ByteAlloc := fun a =>
                  { a with
                    allocId := remapTraitAllocId tbl a.allocId
                    bytes := remapTraitAllocBytes tbl a.bytes }
                have hNewEq : newAllocs' = newAllocs.map mapFn := by
                  dsimp only [newAllocs', remapNewTraitAllocs, mapFn]
                  rw [hTblCases]
                rw [hNewEq]
                apply allocIdsValidV2026_of_nodup_and_bounds seen1 (newAllocs.map mapFn)
                · intro b hb
                  have ⟨a, ha, hEqB⟩ := mem_of_mem_map hb
                  subst hEqB
                  have hGeFresh : freshMinId ≤ (mapFn a).allocId := by
                    dsimp only [mapFn]
                    cases Nat.lt_or_ge a.allocId freshMinId with
                    | inl hLt =>
                      have ⟨r, hEqR, _, hGeR⟩ := (hRemapIdVal a ha).2 hLt
                      rw [hEqR]
                      exact Nat.le_trans (nat_le_max_left_v2026 _ _) hGeR
                    | inr hG =>
                      rw [((hRemapIdVal a ha).1 hG).1]
                      exact hG
                  have ⟨hSz, hAlLo, hAlHi⟩ :=
                    allocIdsValidV2026_bounds_of_mem [] cm'.allocs a hValidCm' (hNewsSub a ha)
                  have hLenEq : (mapFn a).bytes.length = a.bytes.length := by
                    dsimp only [mapFn, remapTraitAllocBytes]
                    rw [hTblCases]
                    exact list_length_map_v2026 _ a.bytes
                  refine ⟨fun hZ => by
                            rw [hZ] at hGeFresh
                            exact Nat.not_lt_of_ge (Nat.le_trans hFreshGe2 hGeFresh) (by decide),
                          fun s hs hEq => by
                            rw [← hEq] at hs
                            exact Nat.not_lt_of_ge hGeFresh (hSeenLtFresh _ hs),
                          by rw [hLenEq]; exact hSz, hAlLo, hAlHi⟩
                · intro b1 b2 pre suf hSplit hb2
                  have ⟨preA, a1, sufA, hXs, _, hB1, hSuf⟩ := list_map_split mapFn hSplit
                  rw [hSuf] at hb2
                  have ⟨a2, ha2, hB2⟩ := mem_of_mem_map hb2
                  subst hB1; subst hB2
                  have ha1In : a1 ∈ newAllocs := by
                    rw [hXs]
                    have hInApp : ∀ (ps ss : List V2026ByteAlloc), a1 ∈ ps ++ a1 :: ss := by
                      intro ps ss
                      induction ps with
                      | nil => exact .head _
                      | cons _ pr ih => exact .tail _ ih
                    exact hInApp preA sufA
                  have ha2In : a2 ∈ newAllocs := by
                    rw [hXs]
                    have hInApp : ∀ (ps ss : List V2026ByteAlloc), a2 ∈ ss → a2 ∈ ps ++ a1 :: ss := by
                      intro ps ss h
                      induction ps with
                      | nil => exact .tail _ h
                      | cons _ pr ih => exact .tail _ ih
                    exact hInApp preA sufA ha2
                  have hNeOrig : a1.allocId ≠ a2.allocId :=
                    hNewsNodup a1 a2 preA sufA hXs ha2
                  dsimp only [mapFn]
                  cases Nat.lt_or_ge a1.allocId freshMinId with
                  | inl hLt1 =>
                    have ⟨r1, hEq1, hIn1, hGe1⟩ := (hRemapIdVal a1 ha1In).2 hLt1
                    rw [hEq1]
                    cases Nat.lt_or_ge a2.allocId freshMinId with
                    | inl hLt2 =>
                      have ⟨r2, hEq2, hIn2, _⟩ := (hRemapIdVal a2 ha2In).2 hLt2
                      rw [hEq2]
                      have ⟨p1, s1, hSp1⟩ := mem_list_split hIn1
                      have hWalkSplit :
                          ∀ (ps ss : List (AllocId × AllocId)),
                            tbl = ps ++ (a1.allocId, r1) :: ss →
                            (a2.allocId, r2) ∈ tbl →
                            (a2.allocId, r2) ∈ ps ∨ (a2.allocId, r2) ∈ ss := by
                        intro ps ss hSp hIn
                        rw [hSp] at hIn
                        have hAppOr :
                            ∀ (l1 l2 : List (AllocId × AllocId)) (e : AllocId × AllocId),
                              e ∈ l1 ++ l2 → e ∈ l1 ∨ e ∈ l2 := by
                          intro l1 l2 e
                          induction l1 with
                          | nil => intro h; exact .inr h
                          | cons hd tl ih =>
                            intro h
                            cases h with
                            | head _ => exact .inl (.head _)
                            | tail _ ht =>
                              cases ih ht with
                              | inl hl => exact .inl (.tail _ hl)
                              | inr hr => exact .inr hr
                        cases hAppOr ps ((a1.allocId, r1) :: ss) (a2.allocId, r2) hIn with
                        | inl hl => exact .inl hl
                        | inr hr =>
                          have hConsOr :
                              ∀ {e1 e2 : AllocId × AllocId} {l : List (AllocId × AllocId)},
                                e2 ∈ e1 :: l → e2 = e1 ∨ e2 ∈ l := by
                            intro e1 e2 l hM
                            cases hM with
                            | head _ => exact .inl rfl
                            | tail _ ht => exact .inr ht
                          cases hConsOr hr with
                          | inl hEqP =>
                            exact False.elim (hNeOrig (congrArg Prod.fst hEqP).symm)
                          | inr ht => exact .inr ht
                      cases hWalkSplit p1 s1 hSp1 hIn2 with
                      | inr hInS1 =>
                        have hLt := hTblInc a1.allocId r1 a2.allocId r2 p1 s1 hSp1 hInS1
                        exact Nat.ne_of_lt hLt
                      | inl hInP1 =>
                        have ⟨p2, s2, hSp2⟩ := mem_list_split hInP1
                        have hSp1' :
                            tbl = p2 ++ (a2.allocId, r2) :: (s2 ++ (a1.allocId, r1) :: s1) := by
                          rw [hSp1, hSp2, List.append_assoc]; rfl
                        have hInS2 : (a1.allocId, r1) ∈ s2 ++ (a1.allocId, r1) :: s1 := by
                          have hMemMid :
                              ∀ (ls rs : List (AllocId × AllocId)) (e : AllocId × AllocId),
                                e ∈ ls ++ e :: rs := by
                            intro ls rs e
                            induction ls with
                            | nil => exact .head _
                            | cons _ lr ih => exact .tail _ ih
                          exact hMemMid s2 s1 (a1.allocId, r1)
                        have hLt :=
                          hTblInc a2.allocId r2 a1.allocId r1 p2
                            (s2 ++ (a1.allocId, r1) :: s1) hSp1' hInS2
                        exact fun hEq => by
                          rw [hEq] at hLt
                          exact Nat.lt_irrefl r2 hLt
                    | inr hGe2 =>
                      have ⟨hEq2, hLt2⟩ := (hRemapIdVal a2 ha2In).1 hGe2
                      rw [hEq2]
                      exact fun hEq => by
                        rw [← hEq] at hLt2
                        exact Nat.not_lt_of_ge hGe1 hLt2
                  | inr hGe1 =>
                    have ⟨hEq1, hLt1⟩ := (hRemapIdVal a1 ha1In).1 hGe1
                    rw [hEq1]
                    cases Nat.lt_or_ge a2.allocId freshMinId with
                    | inl hLt2 =>
                      have ⟨r2, hEq2, _, hGe2⟩ := (hRemapIdVal a2 ha2In).2 hLt2
                      rw [hEq2]
                      exact fun hEq => by
                        rw [hEq] at hLt1
                        exact Nat.not_lt_of_ge hGe2 hLt1
                    | inr hGe2 =>
                      have ⟨hEq2, _⟩ := (hRemapIdVal a2 ha2In).1 hGe2
                      rw [hEq2]
                      exact hNeOrig
            have hAppVal : allocIdsValidV2026 [] (allocs1 ++ newAllocs') = true :=
              allocIdsValidV2026_append [] allocs1 newAllocs' hVal1 hNewAllocsValid
            have hMatchVal :
                ∀ xs : List V2026ByteAlloc,
                  allocIdsValidV2026 [] (allocs1 ++ xs) = true →
                  allocIdsValidV2026 []
                    (match xs with
                     | [] => allocs1
                     | _ => allocs1 ++ xs) = true := by
              intro xs hA
              cases xs with
              | nil => exact hVal1
              | cons _ _ => exact hA
            have hVal2 := hMatchVal newAllocs' hAppVal
            have hBelow2 :
                ∀ b,
                  b ∈ (match newAllocs' with
                       | [] => allocs1
                       | _ => allocs1 ++ newAllocs') →
                  b.allocId < nextId := by
              intro b hb
              have hMemAppRight :
                  ∀ (l1 l2 : List V2026ByteAlloc), b ∈ l2 → b ∈ l1 ++ l2 := by
                intro l1 l2 h
                induction l1 with
                | nil => exact h
                | cons _ tl ih => exact .tail _ ih
              cases hNA : newAllocs' with
              | nil =>
                rw [hNA] at hb
                exact Nat.lt_of_lt_of_le (hBelow1 b hb) hNextLe
              | cons x xr =>
                rw [hNA] at hb
                have hAppOr :
                    ∀ (l1 l2 : List V2026ByteAlloc), b ∈ l1 ++ l2 → b ∈ l1 ∨ b ∈ l2 := by
                  intro l1 l2
                  induction l1 with
                  | nil => intro h; exact .inr h
                  | cons _ tl ih =>
                    intro h
                    cases h with
                    | head _ => exact .inl (.head _)
                    | tail _ ht =>
                      cases ih ht with
                      | inl hl => exact .inl (.tail _ hl)
                      | inr hr => exact .inr hr
                cases hAppOr allocs1 (x :: xr) hb with
                | inl hIn1 => exact Nat.lt_of_lt_of_le (hBelow1 b hIn1) hNextLe
                | inr hInNew =>
                  have hInMutNew : b ∈ muts ++ newAllocs' := by
                    rw [hNA]
                    exact hMemAppRight muts (x :: xr) hInNew
                  exact nextAllocIdAfterAllocs_lt_of_mem mem1.nextAllocId (muts ++ newAllocs')
                    b hInMutNew
            have hCan2 :
                CanonicalMemV2026
                  { nextAllocId := nextId
                    allocs :=
                      match newAllocs' with
                      | [] => allocs1
                      | _ => allocs1 ++ newAllocs' } :=
              ⟨Nat.le_trans hCan1.nextAllocPos hNextLe, hVal2, hBelow2⟩
            refine ⟨hCan2, ⟨hCan1, hCan2, hNextLe, ?_⟩⟩
            intro aid a hKeep hFind1
            exact hPresUnproj aid a (bool_not_true_eq_false hKeep) hFind1

/-- Splice `newWindow` over `[off, off + newWindow.length)` inside `bs`. -/
def spliceWindowBytes (bs : List AbstractByte) (off : Nat)
    (newWindow : List AbstractByte) : List AbstractByte :=
  bs.take off ++ newWindow ++ bs.drop (off + newWindow.length)

/-- Functional helper producing post-call `V2026CallerMem` when a `&mut H`
callee updates `[off, off + newWindow.length)` of allocation `aid`. -/
def updateCallerAllocWindow (cm : V2026CallerMem) (aid : AllocId)
    (off : Nat) (newWindow : List AbstractByte) : V2026CallerMem :=
  match findV2026Alloc aid cm.allocs with
  | none => cm
  | some a =>
    ⟨replaceV2026Alloc
      { a with bytes := spliceWindowBytes a.bytes off newWindow }
      cm.allocs⟩

theorem spliceWindowBytes_length :
    ∀ (off : Nat) (bs patch : List AbstractByte),
      off + patch.length ≤ bs.length →
      (spliceWindowBytes bs off patch).length = bs.length
  | 0, bs, patch, hLe => by
    unfold spliceWindowBytes
    dsimp only [List.take, List.nil_append]
    rw [List.length_append, Nat.zero_add]
    have hDrop :
        ∀ (n : Nat) (ys : List AbstractByte),
          (ys.drop n).length = ys.length - n := by
      intro n ys
      induction n generalizing ys with
      | zero => exact (Nat.sub_zero ys.length).symm
      | succ k ih =>
        cases ys with
        | nil => exact (Nat.zero_sub (k + 1)).symm
        | cons _ rest =>
          dsimp only [List.drop, List.length]
          rw [ih rest]
          exact (Nat.succ_sub_succ_eq_sub rest.length k).symm
    rw [Nat.zero_add] at hLe
    rw [hDrop patch.length bs]
    exact Nat.add_sub_of_le hLe
  | _ + 1, [], _, hLe => by
    rw [Nat.succ_add] at hLe
    nomatch hLe
  | off + 1, b :: bs, patch, hLe => by
    unfold spliceWindowBytes
    have hLe' : off + patch.length ≤ bs.length := by
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe
    have hShift : off + 1 + patch.length = (off + patch.length) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 patch.length, ← Nat.add_assoc]
    rw [hShift]
    change
      (b :: (bs.take off ++ patch ++ bs.drop (off + patch.length))).length =
        (b :: bs).length
    exact congrArg Nat.succ (spliceWindowBytes_length off bs patch hLe')

theorem spliceWindowBytes_drop_take :
    ∀ (off : Nat) (bs patch : List AbstractByte),
      off + patch.length ≤ bs.length →
      ((spliceWindowBytes bs off patch).drop off).take patch.length = patch
  | 0, bs, patch, _ => by
    unfold spliceWindowBytes
    dsimp only [List.take, List.drop, List.nil_append]
    have hTakeApp :
        ∀ (xs ys : List AbstractByte), (xs ++ ys).take xs.length = xs := by
      intro xs ys
      induction xs with
      | nil => rfl
      | cons x xr ih =>
        dsimp only [List.cons_append, List.length, List.take]
        exact congrArg (List.cons x) ih
    exact hTakeApp patch (bs.drop (0 + patch.length))
  | _ + 1, [], _, hLe => by
    rw [Nat.succ_add] at hLe
    nomatch hLe
  | off + 1, b :: bs, patch, hLe => by
    unfold spliceWindowBytes
    have hLe' : off + patch.length ≤ bs.length := by
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe
    have hShift : off + 1 + patch.length = (off + patch.length) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 patch.length, ← Nat.add_assoc]
    rw [hShift]
    change
      ((b :: spliceWindowBytes bs off patch).drop (off + 1)).take patch.length =
        patch
    dsimp only [List.drop]
    exact spliceWindowBytes_drop_take off bs patch hLe'

theorem checkUpdates_prefix_eq (spans : List OpenTraitCallSpan)
    (cmAllocs : List V2026ByteAlloc) (aid : AllocId) :
    ∀ (i : Nat) (pref r1 r2 : List AbstractByte),
      checkTraitAllocByteUpdates spans cmAllocs aid true i
        (pref ++ r1) (pref ++ r2) =
      checkTraitAllocByteUpdates spans cmAllocs aid true (i + pref.length)
        r1 r2
  | i, [], _, _ => by
    dsimp only [List.nil_append, List.length]
    rw [Nat.add_zero]
  | i, b :: ps, r1, r2 => by
    dsimp only [List.cons_append, List.length, checkTraitAllocByteUpdates, List.foldr]
    rw [allocByteBeqV2026_refl b]
    change checkTraitAllocByteUpdates spans cmAllocs aid true (i + 1)
        (ps ++ r1) (ps ++ r2) = _
    rw [checkUpdates_prefix_eq spans cmAllocs aid (i + 1) ps r1 r2]
    have hAdd : i + 1 + ps.length = i + (ps.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 ps.length]
    rw [hAdd]
    rfl

theorem checkUpdates_window_ok {spans : List OpenTraitCallSpan}
    {cmAllocs : List V2026ByteAlloc} {aid : AllocId} {baseOff sz : Nat}
    (hHeadSpan :
      ∀ i, baseOff ≤ i → i < baseOff + sz →
        byteInWritableTraitSpan spans aid i = true) :
    ∀ (k : Nat) (oldW newW tail : List AbstractByte),
      k + newW.length = sz →
      oldW.length = newW.length →
      bytesProvInTraitAllocs cmAllocs newW = true →
      ∃ chg,
        checkTraitAllocByteUpdates spans cmAllocs aid true (baseOff + k)
          (oldW ++ tail) (newW ++ tail) = some chg ∧
        (chg = false → oldW = newW)
  | _, [], [], tail, _, _, _ => by
    dsimp only [List.nil_append]
    rw [checkTraitAllocByteUpdates_self]
    exact ⟨false, rfl, fun _ => rfl⟩
  | _, [], _ :: _, _, _, hLen, _ => by nomatch hLen
  | _, _ :: _, [], _, _, hLen, _ => by nomatch hLen
  | k, b1 :: r1, b2 :: r2, tail, hSum, hLen, hProv => by
    dsimp only [List.cons_append, List.length] at hSum hLen
    have hSum' : (k + 1) + r2.length = sz := by
      rw [Nat.add_assoc, Nat.add_comm 1 r2.length]
      exact hSum
    have hProvB2 : allocByteProvOk cmAllocs b2 = true := bool_and_left hProv
    have hProvTail : bytesProvInTraitAllocs cmAllocs r2 = true :=
      bool_and_right hProv
    have hShift : baseOff + k + 1 = baseOff + (k + 1) :=
      Nat.add_assoc baseOff k 1
    have ⟨chgTail, hTailChk, hEqTail⟩ :=
      checkUpdates_window_ok hHeadSpan (k + 1) r1 r2 tail hSum'
        (Nat.succ.inj hLen) hProvTail
    change ∃ chg,
      (if allocByteBeqV2026 b1 b2 then
        checkTraitAllocByteUpdates spans cmAllocs aid true (baseOff + k + 1) (r1 ++ tail) (r2 ++ tail)
       else if true && byteInWritableTraitSpan spans aid (baseOff + k) &&
           allocByteProvOk cmAllocs b2 then
         match checkTraitAllocByteUpdates spans cmAllocs aid true (baseOff + k + 1) (r1 ++ tail) (r2 ++ tail) with
         | some _ => some true
         | none => none
       else none) = some chg ∧ (chg = false → b1 :: r1 = b2 :: r2)
    cases hEqB : allocByteBeqV2026 b1 b2 with
    | true =>
      rw [hShift, hTailChk]
      exact ⟨chgTail, rfl,
             fun hF => by rw [eq_of_allocByteBeqV2026 hEqB, hEqTail hF]⟩
    | false =>
      have hInSpan :
          byteInWritableTraitSpan spans aid (baseOff + k) = true := by
        apply hHeadSpan (baseOff + k) (Nat.le_add_right baseOff k)
        have hKLt : k < sz := by
          rw [← hSum]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
            (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r2.length)) k)
        exact Nat.add_lt_add_left hKLt baseOff
      rw [hInSpan, hProvB2, hShift, hTailChk]
      exact ⟨true, rfl, fun hF => by nomatch hF⟩

theorem take_drop_len_split :
    ∀ (off sz : Nat) (bs : List AbstractByte),
      off + sz ≤ bs.length →
      (bs.take off).length = off ∧
        ((bs.drop off).take sz).length = sz ∧
        bs = bs.take off ++ (bs.drop off).take sz ++ bs.drop (off + sz)
  | 0, sz, bs, hLe => by
    dsimp only [List.take, List.drop, List.length, List.nil_append]
    rw [Nat.zero_add] at hLe
    rw [Nat.zero_add]
    have hSplit0 :
        ∀ (n : Nat) (xs : List AbstractByte),
          n ≤ xs.length →
          (xs.take n).length = n ∧ xs = xs.take n ++ xs.drop n := by
      intro n xs hN
      induction n generalizing xs with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih =>
        cases xs with
        | nil => nomatch hN
        | cons x xr =>
          dsimp only [List.take, List.drop, List.length] at hN
          dsimp only [List.take, List.drop, List.length]
          have ⟨hL, hE⟩ := ih xr (Nat.le_of_succ_le_succ hN)
          exact ⟨congrArg Nat.succ hL, congrArg (List.cons x) hE⟩
    have ⟨hL, hE⟩ := hSplit0 sz bs hLe
    exact ⟨rfl, hL, hE⟩
  | _ + 1, _, [], hLe => by
    rw [Nat.succ_add] at hLe
    nomatch hLe
  | off + 1, sz, b :: bs, hLe => by
    have hLe' : off + sz ≤ bs.length := by
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe
    have ⟨hL1, hL2, hE⟩ := take_drop_len_split off sz bs hLe'
    have hShift : off + 1 + sz = (off + sz) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 sz, ← Nat.add_assoc]
    dsimp only [List.take, List.drop, List.length]
    rw [hShift]
    dsimp only [List.drop, List.cons_append]
    exact ⟨congrArg Nat.succ hL1, hL2, congrArg (List.cons b) hE⟩

/-- Theorem 6b: Single-mutable-head trait-call merge (`[&mut H, ...]` such as
`Hasher::update(&mut self, data: &[u8])`): writing any `newWindow` of length
`szH` (with valid provenances) into `[off, off + szH)` of `aidH` succeeds in
`mergeTraitCallMem`, preserves `CanonicalMemV2026`, satisfies
`MemFrameExtV2026 (keepExcept aidH) mem1 mem2`, updates `aidH`'s window to
`newWindow`, and preserves `descListValidInMem mem2 (dMut :: dsRo)`. -/
theorem mergeTraitCallMem_mut_head_splice {mem1 : V2026ByteMem}
    {szH alH : Nat} {ptrH : ProvenancePtr} {aidH : AllocId}
    {dsRo : List OpenCallArgDesc} {newWindow : List AbstractByte}
    (retVal : Value)
    (hCan : CanonicalMemV2026 mem1)
    (hAidH : ptrH.allocId = aidH)
    (hAidNz : aidH ≠ 0)
    (hDisjId : ∀ aid, aid ∈ descListAllocIds dsRo → aid ≠ aidH)
    (hValid :
      descListValidInMem mem1 (.mutParamRef szH alH ptrH :: dsRo) = true)
    (hWinLen : newWindow.length = szH)
    (hWinProv : bytesProvInTraitAllocs [] newWindow = true) :
    let dMut := OpenCallArgDesc.mutParamRef szH alH ptrH
    let spans := descListSpans (dMut :: dsRo)
    let callCm := projectTraitCallMem mem1 spans
    let cm' := updateCallerAllocWindow callCm aidH ptrH.offsetBytes newWindow
    ∃ mem2 aOrig,
      findV2026Alloc aidH mem1.allocs = some aOrig ∧
      mergeTraitCallMem mem1 spans callCm cm' retVal =
        some (mem2, cm', retVal) ∧
      MemFrameExtV2026 (keepExcept aidH) mem1 mem2 ∧
      findV2026Alloc aidH mem2.allocs =
        some { aOrig with
               bytes :=
                 spliceWindowBytes aOrig.bytes ptrH.offsetBytes newWindow } ∧
      descListValidInMem mem2 (dMut :: dsRo) = true := by
  intro dMut spans callCm cm'
  have hPtrNz : ptrH.allocId ≠ 0 := by rw [hAidH]; exact hAidNz
  have hValidMut : dMut.validInMem mem1 = true := bool_and_left hValid
  have hValidRo : descListValidInMem mem1 dsRo = true := bool_and_right hValid
  have ⟨_, aOrig, hFindM1', hLiveA, hMutA, hIbA, hAlA⟩ :=
    sizedRefValidInMem_some_props hValidMut hPtrNz
  have hFindM1 : findV2026Alloc aidH mem1.allocs = some aOrig := by
    rw [← hAidH]; exact hFindM1'
  have ⟨hIdOrig, hMemOrig⟩ := findV2026Alloc_some_mem hFindM1
  have ⟨hSzOrig, hAlLoOrig, hAlHiOrig⟩ :=
    allocIdsValidV2026_bounds_of_mem [] mem1.allocs aOrig hCan.validAllocs
      hMemOrig
  have hBoundsWin :
      ptrH.offsetBytes + newWindow.length ≤ aOrig.bytes.length := by
    rw [hWinLen]
    exact (nat_ble_iff _ _).mp hIbA
  have hSpansHead :
      spans =
        { isMut := true
        , isWritable := true
        , isOwnedHeap := false
        , allocId := aidH
        , offset := ptrH.offsetBytes
        , size := szH } :: descListSpans dsRo := by
    change (dMut.pureSpans ++ descListSpans dsRo) = _
    dsimp only [dMut, OpenCallArgDesc.pureSpans]
    rw [nat_beq_false_of_ne_v2026 hPtrNz, hAidH]
    rfl
  have hFindCmH : findV2026Alloc aidH callCm.allocs = some aOrig := by
    apply findAlloc_projectTraitCallMem_of_any _ hFindM1
    rw [hSpansHead]
    dsimp only [List.any]
    rw [nat_beq_refl aidH]
    rfl
  let aUpd : V2026ByteAlloc :=
    { aOrig with
      bytes := spliceWindowBytes aOrig.bytes ptrH.offsetBytes newWindow }
  have hSpliceLen : aUpd.bytes.length = aOrig.bytes.length :=
    spliceWindowBytes_length ptrH.offsetBytes aOrig.bytes newWindow hBoundsWin
  have hCm'Eq : cm' = ⟨replaceV2026Alloc aUpd callCm.allocs⟩ := by
    change updateCallerAllocWindow callCm aidH ptrH.offsetBytes newWindow = _
    unfold updateCallerAllocWindow
    rw [hFindCmH]
  have hValidCallCm : validCallerMemV2026 callCm = true :=
    projectTraitCallMem_valid spans hCan
  have hValidCm' : validCallerMemV2026 cm' = true := by
    rw [hCm'Eq]
    exact allocIdsValidV2026_replaceV2026Alloc (a' := aUpd)
      (by rw [hSpliceLen]; exact hSzOrig) hAlLoOrig hAlHiOrig [] callCm.allocs
      hValidCallCm
  have hSpanRoNotH :
      ∀ sp, sp ∈ descListSpans dsRo → sp.allocId ≠ aidH := by
    intro sp hsp
    have hInIds :
        ∀ (ds : List OpenCallArgDesc),
          sp ∈ descListSpans ds → sp.allocId ∈ descListAllocIds ds := by
      intro ds hIn
      induction ds with
      | nil => nomatch hIn
      | cons d rest ih =>
        have hSplit :
            ∀ (xs ys : List OpenTraitCallSpan),
              sp ∈ xs ++ ys → sp ∈ xs ∨ sp ∈ ys := by
          intro xs ys hS
          induction xs with
          | nil => exact .inr hS
          | cons _ xr ihx =>
            cases hS with
            | head _ => exact .inl (.head _)
            | tail _ ht =>
              cases ihx ht with
              | inl hl => exact .inl (.tail _ hl)
              | inr hr => exact .inr hr
        have hMemAppR :
            ∀ (xs ys : List AllocId) (z : AllocId), z ∈ ys → z ∈ xs ++ ys := by
          intro xs ys z hz
          induction xs with
          | nil => exact hz
          | cons _ _ ihx => exact .tail _ ihx
        have hMemAppL :
            ∀ (xs ys : List AllocId) (z : AllocId), z ∈ xs → z ∈ xs ++ ys := by
          intro xs ys z hz
          induction xs with
          | nil => nomatch hz
          | cons _ _ ihx =>
            cases hz with
            | head _ => exact .head _
            | tail _ ht => exact .tail _ (ihx ht)
        cases hSplit d.pureSpans (descListSpans rest) hIn with
        | inr hr =>
          exact hMemAppR d.allocIds (descListAllocIds rest) sp.allocId (ih hr)
        | inl hl =>
          apply hMemAppL d.allocIds (descListAllocIds rest) sp.allocId
          cases d with
          | sharedParamRef _ _ _ p | mutParamRef _ _ p
          | closedSliceRef _ _ _ p _ =>
            dsimp only [OpenCallArgDesc.pureSpans] at hl
            dsimp only [OpenCallArgDesc.allocIds]
            cases hp : Nat.beq p.allocId 0 with
            | true => rw [hp] at hl; nomatch hl
            | false =>
              rw [hp] at hl
              cases hl with
              | head _ => exact .head _
              | tail _ ht => nomatch ht
          | closedScalar _ _ => nomatch hl
    exact hDisjId sp.allocId (hInIds dsRo hsp)
  have hSharedOk : sharedTraitSpansUnchanged callCm cm' spans = true := by
    rw [hSpansHead]
    unfold sharedTraitSpansUnchanged
    dsimp only [ite_true, Bool.true_and]
    have hLiveRo := descListSpans_live_in_mem hValidRo
    have hWalkRo :
        ∀ ss : List OpenTraitCallSpan,
          (∀ sp, sp ∈ ss → sp ∈ descListSpans dsRo) →
          sharedTraitSpansUnchanged callCm cm' ss = true := by
      intro ss hSub
      induction ss with
      | nil => rfl
      | cons sp sr ih =>
        change ((if sp.isWritable then true else
          match findV2026Alloc sp.allocId callCm.allocs,
                findV2026Alloc sp.allocId cm'.allocs with
          | some a, some a' =>
            (a'.live == a.live) &&
              allocBytesBeqV2026 ((a.bytes.drop sp.offset).take sp.size)
                ((a'.bytes.drop sp.offset).take sp.size)
          | _, _ => false) && sharedTraitSpansUnchanged callCm cm' sr) = true
        rw [ih (fun t ht => hSub t (.tail _ ht))]
        cases sp.isWritable with
        | true => rfl
        | false =>
          have ⟨_, aSp, hFindSpM, _⟩ := hLiveRo sp (hSub sp (.head _))
          have hInSpans : sp ∈ spans := by
            rw [hSpansHead]; exact .tail _ (hSub sp (.head _))
          have hFindSpCm :
              findV2026Alloc sp.allocId callCm.allocs = some aSp :=
            findAlloc_projectTraitCallMem_of_any
              (any_span_of_mem hInSpans rfl) hFindSpM
          have hNeAUpd : sp.allocId ≠ aUpd.allocId := by
            change sp.allocId ≠ aOrig.allocId
            rw [hIdOrig]
            exact hSpanRoNotH sp (hSub sp (.head _))
          have hFindSpCm' :
              findV2026Alloc sp.allocId cm'.allocs = some aSp := by
            rw [hCm'Eq, findV2026Alloc_replaceV2026Alloc_ne hNeAUpd]
            exact hFindSpCm
          rw [hFindSpCm, hFindSpCm']
          dsimp only
          have hLiveEq : (aSp.live == aSp.live) = true := by
            cases aSp.live <;> rfl
          rw [hLiveEq,
              allocBytesBeqV2026_refl ((aSp.bytes.drop sp.offset).take sp.size)]
          rfl
    exact hWalkRo (descListSpans dsRo) (fun _ h => h)
  have hNewAllocs :
      ∀ (fMin rBase : AllocId) (xs : List V2026ByteAlloc),
        (∀ x, x ∈ xs → ∃ y, y ∈ callCm.allocs ∧ x.allocId = y.allocId) →
        collectNewTraitAllocs callCm cm' fMin rBase xs = some ([], []) := by
    intro fMin rBase xs hIds
    induction xs with
    | nil => rfl
    | cons x xr ih =>
      unfold collectNewTraitAllocs
      have ⟨y, hyIn, hxyId⟩ := hIds x (.head _)
      have hFindY : findV2026Alloc x.allocId callCm.allocs = some y := by
        rw [hxyId]
        exact findV2026Alloc_self_of_allocIdsValid [] callCm.allocs []
          (fun _ hp => by nomatch hp) hValidCallCm y hyIn
      dsimp only [collectNewTraitAllocs, List.foldr]
      rw [hFindY]
      exact ih (fun z hz => hIds z (.tail _ hz))
  have hCm'IdsInCallCm :
      ∀ x, x ∈ cm'.allocs →
        ∃ y, y ∈ callCm.allocs ∧ x.allocId = y.allocId := by
    intro x hx
    rw [hCm'Eq] at hx
    cases mem_replaceV2026Alloc_or hx with
    | inl hEqUpd =>
      rw [hEqUpd]
      have ⟨_, hInCm⟩ := findV2026Alloc_some_mem hFindCmH
      exact ⟨aOrig, hInCm, rfl⟩
    | inr hInCm => exact ⟨x, hInCm, rfl⟩
  have hProvLift :
      ∀ bs : List AbstractByte,
        bytesProvInTraitAllocs [] bs = true →
        bytesProvInTraitAllocs cm'.allocs bs = true := by
    intro bs hP
    induction bs with
    | nil => rfl
    | cons b br ih =>
      cases b with
      | uninit => exact ih hP
      | init _ optP =>
        cases optP with
        | none => exact ih hP
        | some pair =>
          cases pair with
          | mk _ _ => nomatch hP
  have hHeadWritable :
      ∀ i, ptrH.offsetBytes ≤ i → i < ptrH.offsetBytes + szH →
        byteInWritableTraitSpan spans aidH i = true := by
    intro i hLo hHi
    unfold byteInWritableTraitSpan
    rw [hSpansHead]
    dsimp only [List.any, Bool.true_and]
    rw [nat_beq_refl aidH, (nat_ble_iff _ _).mpr hLo,
        (nat_blt_iff _ _).mpr hHi]
    rfl
  have ⟨hTakeLen, hMidLen, hOrigDecomp⟩ :=
    take_drop_len_split ptrH.offsetBytes szH aOrig.bytes
      (by rw [← hWinLen]; exact hBoundsWin)
  have ⟨chgH, hChkH, hChgFalseEq⟩ :=
    checkUpdates_window_ok hHeadWritable 0
      ((aOrig.bytes.drop ptrH.offsetBytes).take szH) newWindow
      (aOrig.bytes.drop (ptrH.offsetBytes + szH))
      (by rw [Nat.zero_add]; exact hWinLen)
      (by rw [hMidLen, hWinLen])
      (hProvLift newWindow hWinProv)
  have hFullChkH :
      checkTraitAllocByteUpdates spans cm'.allocs aOrig.allocId true 0
        aOrig.bytes aUpd.bytes = some chgH := by
    have hLhs :
        aOrig.bytes =
          aOrig.bytes.take ptrH.offsetBytes ++
            (((aOrig.bytes.drop ptrH.offsetBytes).take szH) ++
              aOrig.bytes.drop (ptrH.offsetBytes + szH)) := by
      rw [← List.append_assoc]
      exact hOrigDecomp
    have hRhs :
        aUpd.bytes =
          aOrig.bytes.take ptrH.offsetBytes ++
            (newWindow ++
              aOrig.bytes.drop (ptrH.offsetBytes + szH)) := by
      change spliceWindowBytes aOrig.bytes ptrH.offsetBytes newWindow = _
      unfold spliceWindowBytes
      rw [hWinLen, List.append_assoc]
    rw [hLhs, hRhs,
        checkUpdates_prefix_eq spans cm'.allocs aOrig.allocId 0
          (aOrig.bytes.take ptrH.offsetBytes),
        Nat.zero_add, hTakeLen, hIdOrig]
    exact hChkH
  have hNoOwnedSpans : ∀ sp, sp ∈ spans → sp.isOwnedHeap = false := by
    intro sp hsp
    exact (descListSpans_live_in_mem hValid sp hsp).1
  have hMutOrig : aOrig.mutability = .mut := by
    cases hm : aOrig.mutability with
    | not => rw [hm] at hMutA; nomatch hMutA
    | «mut» => rfl
  have hNotInSeen :
      ∀ (ys : List V2026ByteAlloc) (sn : List AllocId),
        allocIdsValidV2026 sn ys = true →
        ∀ w, w ∈ ys → ∀ s, s ∈ sn → w.allocId ≠ s := by
    intro ys sn hV w hw
    induction ys generalizing sn with
    | nil => nomatch hw
    | cons y ys' ihy =>
      have ⟨_, hyNot, _, _, _, hVT⟩ := allocIdsValidV2026_head_props hV
      cases hw with
      | head _ => exact (natNotElem_iff_forall_ne w.allocId sn).mp hyNot
      | tail _ hwt =>
        intro s hs
        exact ihy (y.allocId :: sn) hVT hwt s (.tail _ hs)
  have hCollectNone :
      ∀ (pref xs : List V2026ByteAlloc) (seen : List AllocId),
        callCm.allocs = pref ++ xs →
        (∀ p, p ∈ pref → p.allocId ∈ seen) →
        allocIdsValidV2026 seen xs = true →
        findV2026Alloc aidH xs = none →
        collectProjectedTraitUpdates spans cm' [] xs = some ([], []) := by
    intro pref xs seen hSplitCm hPrefSeen hValXs hNone
    induction xs generalizing pref seen with
    | nil => rfl
    | cons x xr ih =>
      have ⟨_, _, _, _, _, hTailV⟩ := allocIdsValidV2026_head_props hValXs
      unfold findV2026Alloc at hNone
      cases hBeqX : Nat.beq x.allocId aidH with
      | true => rw [hBeqX] at hNone; nomatch hNone
      | false =>
        rw [hBeqX] at hNone
        have hxNeH : x.allocId ≠ aidH := by
          intro hEq; rw [hEq, nat_beq_refl] at hBeqX; nomatch hBeqX
        have hNoOwnX :
            spans.any
              (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId x.allocId) =
                false := by
          have hW :
              ∀ ss : List OpenTraitCallSpan,
                (∀ sp, sp ∈ ss → sp.isOwnedHeap = false) →
                ss.any (fun sp =>
                  sp.isOwnedHeap && Nat.beq sp.allocId x.allocId) = false := by
            intro ss hAll
            induction ss with
            | nil => rfl
            | cons s sr ihs =>
              dsimp only [List.any]
              rw [hAll s (.head _)]
              exact ihs (fun t ht => hAll t (.tail _ ht))
          exact hW spans hNoOwnedSpans
        have hFindXCm :
            findV2026Alloc x.allocId callCm.allocs = some x := by
          rw [hSplitCm]
          exact findV2026Alloc_self_of_allocIdsValid pref (x :: xr) seen
            hPrefSeen hValXs x (.head _)
        have hFindXCm' :
            findV2026Alloc x.allocId cm'.allocs = some x := by
          rw [hCm'Eq,
              findV2026Alloc_replaceV2026Alloc_ne
                (by
                  change x.allocId ≠ aOrig.allocId
                  rw [hIdOrig]; exact hxNeH)]
          exact hFindXCm
        have hPrefNext :
            ∀ p, p ∈ pref ++ [x] → p.allocId ∈ x.allocId :: seen := by
          intro p hp
          have hApp :
              ∀ ys : List V2026ByteAlloc, p ∈ ys ++ [x] → p ∈ ys ∨ p = x := by
            intro ys hIn
            induction ys with
            | nil =>
              cases hIn with
              | head _ => exact .inr rfl
              | tail _ ht => nomatch ht
            | cons _ yr ihy =>
              cases hIn with
              | head _ => exact .inl (.head _)
              | tail _ ht =>
                cases ihy ht with
                | inl hl => exact .inl (.tail _ hl)
                | inr hr => exact .inr hr
          cases hApp pref hp with
          | inl hl => exact .tail _ (hPrefSeen p hl)
          | inr hr => rw [hr]; exact .head _
        have hTailEq := ih (pref ++ [x]) (x.allocId :: seen)
          (by rw [List.append_assoc]; exact hSplitCm) hPrefNext hTailV hNone
        change (match collectProjectedOneUpdate spans cm' [] x,
                      collectProjectedTraitUpdates spans cm' [] xr with
          | some (none, _), some (upds, muts) => some (upds, muts)
          | some (some u, false), some (upds, muts) => some (u :: upds, muts)
          | some (some u, true), some (upds, muts) => some (u :: upds, u :: muts)
          | _, _ => none) = some ([], [])
        dsimp only [collectProjectedOneUpdate]
        rw [hNoOwnX, hFindXCm', hTailEq]
        dsimp only
        cases hxLive : x.live with
        | false => rfl
        | true =>
          rw [nat_beq_refl x.alignBytes, mutabilityBeq_refl x.mutability,
              nat_beq_refl x.bytes.length, checkTraitAllocByteUpdates_self]
          rfl
  have hCollectSome :
      ∀ (pref xs : List V2026ByteAlloc) (seen : List AllocId),
        callCm.allocs = pref ++ xs →
        (∀ p, p ∈ pref → p.allocId ∈ seen) →
        allocIdsValidV2026 seen xs = true →
        findV2026Alloc aidH xs = some aOrig →
        collectProjectedTraitUpdates spans cm' [] xs =
          some (if chgH then [aUpd] else [], if chgH then [aUpd] else []) := by
    intro pref xs seen hSplitCm hPrefSeen hValXs hSome
    induction xs generalizing pref seen with
    | nil => nomatch hSome
    | cons x xr ih =>
      have ⟨_, _, _, _, _, hTailV⟩ := allocIdsValidV2026_head_props hValXs
      have hNoOwnX :
          spans.any
            (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId x.allocId) =
              false := by
        have hW :
            ∀ ss : List OpenTraitCallSpan,
              (∀ sp, sp ∈ ss → sp.isOwnedHeap = false) →
              ss.any (fun sp =>
                sp.isOwnedHeap && Nat.beq sp.allocId x.allocId) = false := by
          intro ss hAll
          induction ss with
          | nil => rfl
          | cons s sr ihs =>
            dsimp only [List.any]
            rw [hAll s (.head _)]
            exact ihs (fun t ht => hAll t (.tail _ ht))
        exact hW spans hNoOwnedSpans
      have hPrefNext :
          ∀ p, p ∈ pref ++ [x] → p.allocId ∈ x.allocId :: seen := by
        intro p hp
        have hApp :
            ∀ ys : List V2026ByteAlloc, p ∈ ys ++ [x] → p ∈ ys ∨ p = x := by
          intro ys hIn
          induction ys with
          | nil =>
            cases hIn with
            | head _ => exact .inr rfl
            | tail _ ht => nomatch ht
          | cons _ yr ihy =>
            cases hIn with
            | head _ => exact .inl (.head _)
            | tail _ ht =>
              cases ihy ht with
              | inl hl => exact .inl (.tail _ hl)
              | inr hr => exact .inr hr
        cases hApp pref hp with
        | inl hl => exact .tail _ (hPrefSeen p hl)
        | inr hr => rw [hr]; exact .head _
      unfold findV2026Alloc at hSome
      cases hBeqX : Nat.beq x.allocId aidH with
      | true =>
        rw [hBeqX] at hSome
        injection hSome with hXEq
        subst hXEq
        have hNoneXr : findV2026Alloc aidH xr = none :=
          findV2026Alloc_none_of_forall_ne (fun z hz hEqZ =>
            hNotInSeen xr (x.allocId :: seen) hTailV z hz x.allocId (.head _)
              (hEqZ.trans hIdOrig.symm))
        have hTailNone := hCollectNone (pref ++ [x]) xr (x.allocId :: seen)
          (by rw [List.append_assoc]; exact hSplitCm) hPrefNext hTailV hNoneXr
        have hFindUpdCm' :
            findV2026Alloc x.allocId cm'.allocs = some aUpd := by
          rw [hCm'Eq]
          have hFindSelf :
              findV2026Alloc aUpd.allocId callCm.allocs = some x := by
            change findV2026Alloc x.allocId callCm.allocs = some x
            rw [hIdOrig]
            exact hFindCmH
          exact findV2026Alloc_replaceV2026Alloc_self hFindSelf
        change (match collectProjectedOneUpdate spans cm' [] x,
                      collectProjectedTraitUpdates spans cm' [] xr with
          | some (none, _), some (upds, muts) => some (upds, muts)
          | some (some u, false), some (upds, muts) => some (u :: upds, muts)
          | some (some u, true), some (upds, muts) => some (u :: upds, u :: muts)
          | _, _ => none) = _
        dsimp only [collectProjectedOneUpdate, aUpd]
        rw [hNoOwnX, hFindUpdCm', hTailNone]
        dsimp only
        rw [hLiveA, nat_beq_refl x.alignBytes, mutabilityBeq_refl x.mutability,
            hSpliceLen, nat_beq_refl x.bytes.length, hMutOrig]
        dsimp only [mutabilityBeq]
        rw [hFullChkH]
        cases chgH <;> rfl
      | false =>
        rw [hBeqX] at hSome
        have hxNeH : x.allocId ≠ aidH := by
          intro hEq; rw [hEq, nat_beq_refl] at hBeqX; nomatch hBeqX
        have hFindXCm :
            findV2026Alloc x.allocId callCm.allocs = some x := by
          rw [hSplitCm]
          exact findV2026Alloc_self_of_allocIdsValid pref (x :: xr) seen
            hPrefSeen hValXs x (.head _)
        have hFindXCm' :
            findV2026Alloc x.allocId cm'.allocs = some x := by
          rw [hCm'Eq,
              findV2026Alloc_replaceV2026Alloc_ne
                (by
                  change x.allocId ≠ aOrig.allocId
                  rw [hIdOrig]; exact hxNeH)]
          exact hFindXCm
        have hTailSome := ih (pref ++ [x]) (x.allocId :: seen)
          (by rw [List.append_assoc]; exact hSplitCm) hPrefNext hTailV hSome
        change (match collectProjectedOneUpdate spans cm' [] x,
                      collectProjectedTraitUpdates spans cm' [] xr with
          | some (none, _), some (upds, muts) => some (upds, muts)
          | some (some u, false), some (upds, muts) => some (u :: upds, muts)
          | some (some u, true), some (upds, muts) => some (u :: upds, u :: muts)
          | _, _ => none) = _
        dsimp only [collectProjectedOneUpdate]
        rw [hNoOwnX, hFindXCm', hTailSome]
        dsimp only
        cases hxLive : x.live with
        | false => rfl
        | true =>
          rw [nat_beq_refl x.alignBytes, mutabilityBeq_refl x.mutability,
              nat_beq_refl x.bytes.length, checkTraitAllocByteUpdates_self]
          rfl
  have hProjRes := hCollectSome [] callCm.allocs [] rfl
    (fun _ hp => by nomatch hp) hValidCallCm hFindCmH
  cases chgH with
  | false =>
    have hWinSame :
        (aOrig.bytes.drop ptrH.offsetBytes).take szH = newWindow :=
      hChgFalseEq rfl
    have hUpdEqOrig :
        { aOrig with
          bytes :=
            spliceWindowBytes aOrig.bytes ptrH.offsetBytes newWindow } =
          aOrig := by
      cases aOrig with
      | mk id0 al0 mut0 bs0 lv0 =>
        dsimp only at hOrigDecomp hWinSame
        dsimp only
        have hBs :
            spliceWindowBytes bs0 ptrH.offsetBytes newWindow = bs0 := by
          unfold spliceWindowBytes
          rw [hWinLen, ← hWinSame]
          exact hOrigDecomp.symm
        rw [hBs]
    refine ⟨mem1, aOrig, hFindM1, ?_,
            MemFrameExtV2026.refl (keepExcept aidH) hCan,
            by rw [hUpdEqOrig]; exact hFindM1, hValid⟩
    dsimp only [mergeTraitCallMem]
    rw [hValidCm', hSharedOk, hNewAllocs _ _ cm'.allocs hCm'IdsInCallCm]
    dsimp only
    rw [hProjRes]
    cases mem1
    rfl
  | true =>
    let nextId := nextAllocIdAfterAllocs mem1.nextAllocId [aUpd]
    let mem2 : V2026ByteMem :=
      { nextAllocId := nextId
      , allocs := replaceV2026Alloc aUpd mem1.allocs }
    have hNextLe : mem1.nextAllocId ≤ nextId :=
      nextAllocIdAfterAllocs_ge mem1.nextAllocId [aUpd]
    have hValidM2 : allocIdsValidV2026 [] mem2.allocs = true :=
      allocIdsValidV2026_replaceV2026Alloc (a' := aUpd)
        (by rw [hSpliceLen]; exact hSzOrig) hAlLoOrig hAlHiOrig [] mem1.allocs
        hCan.validAllocs
    have hBelowM2 :
        ∀ b, b ∈ mem2.allocs → b.allocId < mem2.nextAllocId := by
      intro b hb
      cases mem_replaceV2026Alloc_or hb with
      | inl hEqB =>
        rw [hEqB]
        exact Nat.lt_of_lt_of_le (hCan.idsBelowNext aOrig hMemOrig) hNextLe
      | inr hInM1 =>
        exact Nat.lt_of_lt_of_le (hCan.idsBelowNext b hInM1) hNextLe
    have hCan2 : CanonicalMemV2026 mem2 :=
      ⟨Nat.le_trans hCan.nextAllocPos hNextLe, hValidM2, hBelowM2⟩
    have hExt12 : MemFrameExtV2026 (keepExcept aidH) mem1 mem2 := by
      refine ⟨hCan, hCan2, hNextLe, ?_⟩
      intro aid b hKeep hFindB
      unfold keepExcept at hKeep
      have hNeH : aid ≠ aidH := by
        intro hEq; rw [hEq, nat_beq_refl] at hKeep; nomatch hKeep
      have hNeUpd : aid ≠ aUpd.allocId := by
        change aid ≠ aOrig.allocId
        rw [hIdOrig]
        exact hNeH
      change findV2026Alloc aid (replaceV2026Alloc aUpd mem1.allocs) = some b
      rw [findV2026Alloc_replaceV2026Alloc_ne hNeUpd]
      exact hFindB
    have hFindM2H : findV2026Alloc aidH mem2.allocs = some aUpd := by
      change findV2026Alloc aidH (replaceV2026Alloc aUpd mem1.allocs) =
        some aUpd
      have hSelf :
          findV2026Alloc aUpd.allocId mem1.allocs = some aOrig := by
        change findV2026Alloc aOrig.allocId mem1.allocs = some aOrig
        rw [hIdOrig]
        exact hFindM1
      rw [← hIdOrig]
      exact findV2026Alloc_replaceV2026Alloc_self hSelf
    have hMutValidM2 : dMut.validInMem mem2 = true := by
      dsimp only [dMut, OpenCallArgDesc.validInMem,
                  SizedRefValidInMem] at hValidMut
      dsimp only [dMut, OpenCallArgDesc.validInMem, SizedRefValidInMem]
      cases hLay :
          (!Nat.blt szH isizeMaxBytesV2026 ||
            !Nat.ble 1 alH || !Nat.ble alH maxAlignBytesV2026) with
      | true => rw [hLay] at hValidMut; nomatch hValidMut
      | false =>
        rw [nat_beq_false_of_ne_v2026 hPtrNz, hAidH]
        rw [hFindM2H]
        dsimp only
        have hIbUpd : v2026InBounds aUpd ptrH.offsetBytes szH = true := by
          unfold v2026InBounds at hIbA
          unfold v2026InBounds
          rw [hSpliceLen]
          exact hIbA
        have hAlUpd : v2026Aligned aUpd ptrH.offsetBytes alH = true := hAlA
        rw [show aUpd.live = true from hLiveA,
            show aUpd.mutability = .mut from hMutOrig,
            hIbUpd, hAlUpd]
        rfl
    have hRoValidM2 : descListValidInMem mem2 dsRo = true :=
      descListValidInMem_mono_memFrameExt hExt12
        (fun aid hIn => by
          unfold keepExcept
          rw [nat_beq_false_of_ne_v2026 (hDisjId aid hIn)]
          rfl)
        hValidRo
    refine ⟨mem2, aOrig, hFindM1, ?_, hExt12, hFindM2H, ?_⟩
    · dsimp only [mergeTraitCallMem]
      rw [hValidCm', hSharedOk, hNewAllocs _ _ cm'.allocs hCm'IdsInCallCm]
      dsimp only
      rw [hProjRes]
      rfl
    · change (dMut.validInMem mem2 && descListValidInMem mem2 dsRo) = true
      rw [hMutValidM2, hRoValidM2]
      rfl

/-- Theorem 6d: Signature-list read-only frame soundness. For ANY valid
descriptor list `ds` and ANY callee post-state `cm'`, a successful
`mergeTraitCallMem` preserves liveness and the exact byte window of every
read-only argument span (`&P` without `UnsafeCell`, `&[T]`), whatever the callee
did to `&mut` siblings or fresh allocations. Unlike
`mergeTraitCallMem_preserves_readonly_spans`, no owned-heap side condition is
needed: descriptor spans are never owned heap buffers. -/
theorem mergeTraitCallMem_preserves_readonly_descList {mem1 mem2 : V2026ByteMem}
    {ds : List OpenCallArgDesc} {cm' cmRemapped : V2026CallerMem}
    {retVal retVal' : Value}
    (hCan1 : CanonicalMemV2026 mem1)
    (hValid : descListValidInMem mem1 ds = true)
    (hMerge :
      mergeTraitCallMem mem1 (descListSpans ds)
          (projectTraitCallMem mem1 (descListSpans ds)) cm' retVal =
        some (mem2, cmRemapped, retVal')) :
    ∀ sp, sp ∈ descListSpans ds → sp.isWritable = false →
      ∃ a a2,
        findV2026Alloc sp.allocId mem1.allocs = some a ∧
        findV2026Alloc sp.allocId mem2.allocs = some a2 ∧
        a.live = true ∧
        a2.live = true ∧
        (a2.bytes.drop sp.offset).take sp.size =
          (a.bytes.drop sp.offset).take sp.size := by
  intro sp hsp hRo
  have hLive := descListSpans_live_in_mem hValid
  have ⟨a, a2, hF1, hF2, hL, hB⟩ :=
    mergeTraitCallMem_preserves_readonly_spans hCan1 hMerge sp hsp hRo
      (fun sp2 hsp2 _ => (hLive sp2 hsp2).1)
  have ⟨_, a', hF1', hLiveA'⟩ := hLive sp hsp
  rw [hF1] at hF1'
  injection hF1' with hEq
  rw [← hEq] at hLiveA'
  exact ⟨a, a2, hF1, hF2, hLiveA', hL.trans hLiveA', hB⟩

/-! ## 7. Byte-Level Write-Confinement Soundness (`checkTraitAllocByteUpdates`) -/

private theorem checkTraitAllocByteUpdates_cons (spans : List OpenTraitCallSpan)
    (cmAllocs : List V2026ByteAlloc) (aid : AllocId) (isAllocMut : Bool)
    (i : Nat) (b1 : AbstractByte) (r1 : List AbstractByte)
    (b2 : AbstractByte) (r2 : List AbstractByte) :
    checkTraitAllocByteUpdates spans cmAllocs aid isAllocMut i (b1 :: r1) (b2 :: r2) =
      (if allocByteBeqV2026 b1 b2 then
        checkTraitAllocByteUpdates spans cmAllocs aid isAllocMut (i + 1) r1 r2
       else if isAllocMut && byteInWritableTraitSpan spans aid i &&
           allocByteProvOk cmAllocs b2 then
         match checkTraitAllocByteUpdates spans cmAllocs aid isAllocMut
             (i + 1) r1 r2 with
         | some _ => some true
         | none => none
       else
         none) := rfl

/-- Any successful `checkTraitAllocByteUpdates` preserves byte-list length and
guarantees that every byte index `base + k` either unchanged or authorized by
`isAllocMut = true` and `byteInWritableTraitSpan spans aid (base + k) = true`. -/
theorem checkTraitAllocByteUpdates_confined {spans : List OpenTraitCallSpan}
    {cmAllocs : List V2026ByteAlloc} {aid : AllocId} {isAllocMut : Bool} :
    ∀ (base : Nat) (xs ys : List AbstractByte) {chg : Bool},
      checkTraitAllocByteUpdates spans cmAllocs aid isAllocMut base xs ys =
        some chg →
      xs.length = ys.length ∧
      ∀ k : Nat,
        (isAllocMut = false ∨
          byteInWritableTraitSpan spans aid (base + k) = false) →
        (ys.drop k).head? = (xs.drop k).head?
  | _, [], [], _, _ => ⟨rfl, fun _ _ => rfl⟩
  | _, [], _ :: _, _, h => by nomatch h
  | _, _ :: _, [], _, h => by nomatch h
  | base, b1 :: r1, b2 :: r2, chg, h => by
    rw [checkTraitAllocByteUpdates_cons] at h
    cases hEqB : allocByteBeqV2026 b1 b2 with
    | true =>
      rw [hEqB] at h
      have hTail := checkTraitAllocByteUpdates_confined (base + 1) r1 r2 h
      refine ⟨congrArg Nat.succ hTail.1, fun k hGuard => ?_⟩
      cases k with
      | zero => exact congrArg some (eq_of_allocByteBeqV2026 hEqB).symm
      | succ k' =>
        have hShift : base + 1 + k' = base + (k' + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 k']
        rw [← hShift] at hGuard
        exact hTail.2 k' hGuard
    | false =>
      rw [hEqB] at h
      cases hAuth :
          (isAllocMut && byteInWritableTraitSpan spans aid base &&
            allocByteProvOk cmAllocs b2) with
      | false => rw [hAuth] at h; nomatch h
      | true =>
        rw [hAuth] at h
        have hMutAndSpan := bool_and_left hAuth
        have hMutTrue : isAllocMut = true := bool_and_left hMutAndSpan
        have hSpanTrue : byteInWritableTraitSpan spans aid base = true :=
          bool_and_right hMutAndSpan
        cases hRec :
            checkTraitAllocByteUpdates spans cmAllocs aid isAllocMut
              (base + 1) r1 r2 with
        | none => rw [hRec] at h; nomatch h
        | some chgR =>
          have hTail := checkTraitAllocByteUpdates_confined (base + 1) r1 r2 hRec
          refine ⟨congrArg Nat.succ hTail.1, fun k hGuard => ?_⟩
          cases k with
          | zero =>
            rw [Nat.add_zero] at hGuard
            cases hGuard with
            | inl hM => rw [hMutTrue] at hM; nomatch hM
            | inr hS => rw [hSpanTrue] at hS; nomatch hS
          | succ k' =>
            have hShift : base + 1 + k' = base + (k' + 1) := by
              rw [Nat.add_assoc, Nat.add_comm 1 k']
            rw [← hShift] at hGuard
            exact hTail.2 k' hGuard

private theorem head_drop_remapChangedTraitAllocBytes
    (tbl : List (AllocId × AllocId)) :
    ∀ (k : Nat) (xs ys : List AbstractByte),
      (ys.drop k).head? = (xs.drop k).head? →
      ((remapChangedTraitAllocBytes tbl xs ys).drop k).head? =
        (xs.drop k).head?
  | 0, [], _, _ => rfl
  | 0, b1 :: r1, [], _ => by
    rw [remapChangedTraitAllocBytes_nil_right]
  | 0, b1 :: r1, b2 :: r2, hEq => by
    dsimp only [List.drop, List.head?] at hEq
    injection hEq with hB
    subst hB
    change
      some (if allocByteBeqV2026 b2 b2 then b2 else
        match b2 with
        | .uninit => .uninit
        | .init byte none => .init byte none
        | .init byte (some (aid, tag)) =>
          .init byte (some (remapTraitAllocId tbl aid, tag))) = some b2
    rw [allocByteBeqV2026_refl b2]
    rfl
  | _ + 1, [], _, _ => rfl
  | k + 1, b1 :: r1, [], _ => by
    rw [remapChangedTraitAllocBytes_nil_right]
  | k + 1, _ :: r1, _ :: r2, hEq =>
    head_drop_remapChangedTraitAllocBytes tbl k r1 r2 hEq

/-- Theorem 6e (General Byte-Level Write-Confinement Soundness): For ANY
canonical memory `mem1`, ANY span list `spans`, and ANY callee post-state `cm'`
such that `mergeTraitCallMem` succeeds with `some (mem2, cmRemapped, retVal')`,
every pre-existing caller allocation `a` (projected or unprojected) that is not
transferred as an owned heap buffer survives in `mem2` as `a2` with identical
metadata (`allocId`, `alignBytes`, `mutability`, `live`, `bytes.length`), and
every byte at index `i` outside all writable spans (or in any immutable
allocation) is preserved verbatim (`(a2.bytes.drop i).head? = (a.bytes.drop i).head?`). -/
theorem mergeTraitCallMem_writes_confined_to_writable_spans
    {mem1 mem2 : V2026ByteMem} {spans : List OpenTraitCallSpan}
    {cm' cmRemapped : V2026CallerMem} {retVal retVal' : Value}
    (hCan1 : CanonicalMemV2026 mem1)
    (hMerge :
      mergeTraitCallMem mem1 spans (projectTraitCallMem mem1 spans) cm' retVal =
        some (mem2, cmRemapped, retVal')) :
    ∀ aid a,
      findV2026Alloc aid mem1.allocs = some a →
      (∀ sp, sp ∈ spans → sp.allocId = aid → sp.isOwnedHeap = false) →
      ∃ a2,
        findV2026Alloc aid mem2.allocs = some a2 ∧
        a2.allocId = a.allocId ∧
        a2.alignBytes = a.alignBytes ∧
        a2.mutability = a.mutability ∧
        a2.live = a.live ∧
        a2.bytes.length = a.bytes.length ∧
        ∀ i : Nat,
          (a.mutability = .not ∨ byteInWritableTraitSpan spans aid i = false) →
          (a2.bytes.drop i).head? = (a.bytes.drop i).head? := by
  intro aid a hFindM1 hNoOwned
  cases hProj : spans.any (fun sp => Nat.beq sp.allocId aid) with
  | false =>
    have hFindM2 :=
      (mergeTraitCallMem_preserves_unprojected hMerge).2 aid a hProj hFindM1
    exact ⟨a, hFindM2, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | true =>
    have hFindCm :
        findV2026Alloc aid (projectTraitCallMem mem1 spans).allocs = some a :=
      findAlloc_projectTraitCallMem_of_any hProj hFindM1
    have hAId : a.allocId = aid := (findV2026Alloc_some_mem hFindM1).1
    unfold mergeTraitCallMem at hMerge
    cases hG :
        (!validCallerMemV2026 cm' ||
          !sharedTraitSpansUnchanged
            (projectTraitCallMem mem1 spans) cm' spans) with
    | true => rw [hG] at hMerge; nomatch hMerge
    | false =>
      rw [hG] at hMerge
      dsimp only at hMerge
      cases hNew :
          collectNewTraitAllocs (projectTraitCallMem mem1 spans) cm' _ _
            cm'.allocs with
      | none => rw [hNew] at hMerge; nomatch hMerge
      | some newPair =>
        cases newPair with
        | mk newAllocs tbl =>
          rw [hNew] at hMerge
          dsimp only at hMerge
          cases hUpd :
              collectProjectedTraitUpdates spans cm' tbl
                (projectTraitCallMem mem1 spans).allocs with
          | none => rw [hUpd] at hMerge; nomatch hMerge
          | some updPair =>
            cases updPair with
            | mk upds muts =>
              rw [hUpd] at hMerge
              injection hMerge with hTup
              injection hTup with hMem2 _
              rw [← hMem2]
              have hValCm :
                  allocIdsValidV2026 [] (projectTraitCallMem mem1 spans).allocs = true :=
                projectTraitCallMem_valid spans hCan1
              have hLiftAppend :
                  ∀ a2,
                    findV2026Alloc aid
                      (replaceTraitAllocationsList mem1.allocs upds) = some a2 →
                    findV2026Alloc aid
                      (match remapNewTraitAllocs tbl newAllocs with
                       | [] => replaceTraitAllocationsList mem1.allocs upds
                       | _ =>
                         replaceTraitAllocationsList mem1.allocs upds ++
                           remapNewTraitAllocs tbl newAllocs) = some a2 := by
                intro a2 hF
                cases remapNewTraitAllocs tbl newAllocs with
                | nil => exact hF
                | cons _ _ => exact findV2026Alloc_append_left hF
              cases collectProjectedUpdates_unique_hit hValCm hUpd hFindCm hFindM1 with
              | inl hSame =>
                exact ⟨a, hLiftAppend a hSame, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
              | inr hHit =>
                have ⟨u, _, hOneU, hFindU⟩ := hHit
                have hNoOwnedAny :
                    spans.any (fun s => s.isOwnedHeap && Nat.beq s.allocId a.allocId) =
                      false := by
                  have hWalk :
                      ∀ ss : List OpenTraitCallSpan,
                        (∀ s, s ∈ ss → s.allocId = aid → s.isOwnedHeap = false) →
                        ss.any (fun s => s.isOwnedHeap && Nat.beq s.allocId a.allocId) =
                          false := by
                    intro ss
                    induction ss with
                    | nil => intro _; rfl
                    | cons s sr ih =>
                      intro hAll
                      dsimp only [List.any]
                      cases hIdS : Nat.beq s.allocId a.allocId with
                      | false =>
                        rw [Bool.and_false]
                        exact ih (fun t ht => hAll t (.tail _ ht))
                      | true =>
                        have hSEq : s.allocId = aid :=
                          (Nat.eq_of_beq_eq_true hIdS).trans hAId
                        rw [hAll s (.head _) hSEq]
                        exact ih (fun t ht => hAll t (.tail _ ht))
                  exact hWalk spans hNoOwned
                have hProps := collectProjectedOneUpdate_props hOneU
                have hOwned := hProps.2.2.2.2 hNoOwnedAny
                have ⟨a', _, hULive, _, hChk, hUBytes⟩ := hOwned
                have hConf :=
                  (checkTraitAllocByteUpdates_confined 0 a.bytes a'.bytes hChk).2
                refine ⟨u, hLiftAppend u hFindU,
                        hProps.1, hProps.2.1, hProps.2.2.1, hULive, hProps.2.2.2.1,
                        fun i hGuard => ?_⟩
                have hGuardBool :
                    mutabilityBeq a.mutability .mut = false ∨
                      byteInWritableTraitSpan spans a.allocId (0 + i) = false := by
                  rw [Nat.zero_add, hAId]
                  cases hGuard with
                  | inl hNot => rw [hNot]; exact .inl rfl
                  | inr hOut => exact .inr hOut
                have hByteEq : (a'.bytes.drop i).head? = (a.bytes.drop i).head? :=
                  hConf i hGuardBool
                cases hUBytes with
                | inl hEqB => rw [hEqB]; exact hByteEq
                | inr hRemapB =>
                  rw [hRemapB]
                  exact head_drop_remapChangedTraitAllocBytes tbl i a.bytes a'.bytes hByteEq

/-- Theorem 6f (Descriptor-List Byte-Level Write-Confinement Soundness):
Corollary of `mergeTraitCallMem_writes_confined_to_writable_spans` for any
valid `List OpenCallArgDesc` signature, with zero owned-heap side condition. -/
theorem mergeTraitCallMem_writes_confined_descList {mem1 mem2 : V2026ByteMem}
    {ds : List OpenCallArgDesc} {cm' cmRemapped : V2026CallerMem}
    {retVal retVal' : Value}
    (hCan1 : CanonicalMemV2026 mem1)
    (hValid : descListValidInMem mem1 ds = true)
    (hMerge :
      mergeTraitCallMem mem1 (descListSpans ds)
          (projectTraitCallMem mem1 (descListSpans ds)) cm' retVal =
        some (mem2, cmRemapped, retVal')) :
    ∀ aid a,
      findV2026Alloc aid mem1.allocs = some a →
      ∃ a2,
        findV2026Alloc aid mem2.allocs = some a2 ∧
        a2.allocId = a.allocId ∧
        a2.alignBytes = a.alignBytes ∧
        a2.mutability = a.mutability ∧
        a2.live = a.live ∧
        a2.bytes.length = a.bytes.length ∧
        ∀ i : Nat,
          (a.mutability = .not ∨
            byteInWritableTraitSpan (descListSpans ds) aid i = false) →
          (a2.bytes.drop i).head? = (a.bytes.drop i).head? := by
  intro aid a hFindM1
  have hLive := descListSpans_live_in_mem hValid
  exact mergeTraitCallMem_writes_confined_to_writable_spans hCan1 hMerge aid a hFindM1
    (fun sp hsp _ => (hLive sp hsp).1)

/-- Pointwise `head?`-after-`drop` extensionality for lists. -/
theorem list_eq_of_drop_head? {α : Type} :
    ∀ (xs ys : List α),
      (∀ i : Nat, (xs.drop i).head? = (ys.drop i).head?) → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by nomatch h 0
  | _ :: _, [], h => by nomatch h 0
  | x :: xs, y :: ys, h => by
    have hHd : some x = some y := h 0
    injection hHd with hXY
    rw [hXY, list_eq_of_drop_head? xs ys (fun i => h (i + 1))]

/-- No byte index is writable under an all-read-only descriptor list. -/
theorem byteInWritableTraitSpan_false_of_allReadOnly
    {ds : List OpenCallArgDesc} (hRo : descListAllReadOnly ds = true)
    (aid i : Nat) :
    byteInWritableTraitSpan (descListSpans ds) aid i = false := by
  have hSpans := readOnly_spans_props hRo
  have hAny :
      ∀ (l : List OpenTraitCallSpan),
        (∀ sp, sp ∈ l → sp.isWritable = false) →
        l.any (fun sp =>
          sp.isWritable && Nat.beq sp.allocId aid &&
            Nat.ble sp.offset i && Nat.blt i (sp.offset + sp.size)) = false := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons sp rest ih =>
      intro hW
      show (sp.isWritable && Nat.beq sp.allocId aid &&
          Nat.ble sp.offset i && Nat.blt i (sp.offset + sp.size) ||
        rest.any (fun sp =>
          sp.isWritable && Nat.beq sp.allocId aid &&
            Nat.ble sp.offset i && Nat.blt i (sp.offset + sp.size))) = false
      rw [hW sp (.head _), ih (fun sp' h' => hW sp' (.tail _ h'))]
      rfl
  exact hAny (descListSpans ds) (fun sp hsp => (hSpans sp hsp).2.1)

/-- Theorem 6g: Callee-agnostic read-only trait-call frame rule. For ANY valid
all-read-only descriptor list `ds` (`&P` without `UnsafeCell`, `&[T]`,
scalars) and ANY callee post-state `cm'` (including callees that allocate
fresh memory), a successful `mergeTraitCallMem` is a
`MemFrameExtV2026 keepAll` extension: every pre-existing caller allocation is
returned byte-for-byte identical, and only fresh allocations may be appended. -/
theorem mergeTraitCallMem_readOnly_descList_memFrameExt_keepAll
    {mem1 mem2 : V2026ByteMem} {ds : List OpenCallArgDesc}
    {cm' cmRemapped : V2026CallerMem} {retVal retVal' : Value}
    (hCan1 : CanonicalMemV2026 mem1)
    (hValid : descListValidInMem mem1 ds = true)
    (hRo : descListAllReadOnly ds = true)
    (hMerge :
      mergeTraitCallMem mem1 (descListSpans ds)
          (projectTraitCallMem mem1 (descListSpans ds)) cm' retVal =
        some (mem2, cmRemapped, retVal')) :
    MemFrameExtV2026 keepAll mem1 mem2 := by
  have ⟨hCan2, hExtU⟩ := mergeTraitCallMem_memFrameExt_unprojected hCan1 hMerge
  have hConf := mergeTraitCallMem_writes_confined_descList hCan1 hValid hMerge
  refine ⟨hCan1, hCan2, hExtU.nextLe, fun aid a _ hFind => ?_⟩
  have ⟨a2, hF2, hId, hAl, hMut, hLive, _, hB⟩ := hConf aid a hFind
  have hBytes : a2.bytes = a.bytes :=
    list_eq_of_drop_head? _ _ (fun i =>
      hB i (.inr (byteInWritableTraitSpan_false_of_allReadOnly hRo aid i)))
  have hEq : a2 = a := by
    cases a2 with
    | mk id2 al2 mu2 bs2 lv2 =>
      cases a with
      | mk id1 al1 mu1 bs1 lv1 =>
        dsimp only at hId hAl hMut hLive hBytes
        subst hId hAl hMut hLive hBytes
        rfl
  rw [hF2, hEq]

/-- Metadata-preserving lookup transfer preserves `SizedRefValidInMem` even when
an allocation's byte contents change. -/
private theorem sizedRefValidInMem_of_meta_preserved {m1 m2 : V2026ByteMem}
    {reqMut : Bool} {size alignBytes : Nat} {v : Value}
    (hMeta :
      ∀ aid a,
        findV2026Alloc aid m1.allocs = some a →
        ∃ a2,
          findV2026Alloc aid m2.allocs = some a2 ∧
          a2.alignBytes = a.alignBytes ∧
          a2.mutability = a.mutability ∧
          a2.live = a.live ∧
          a2.bytes.length = a.bytes.length)
    (hValid : SizedRefValidInMem m1 reqMut size alignBytes v = true) :
    SizedRefValidInMem m2 reqMut size alignBytes v = true := by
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
          cases hFind : findV2026Alloc p.allocId m1.allocs with
          | none => rw [hFind] at hValid; nomatch hValid
          | some a =>
            rw [hFind] at hValid
            have ⟨a2, hF2, hAl, hMut, hLive, hLen⟩ := hMeta p.allocId a hFind
            rw [hF2]
            dsimp only [v2026InBounds, v2026Aligned] at hValid ⊢
            rw [hLive, hMut, hLen, hAl]
            exact hValid
  | unit | scalar _ | aggregate _ _ | uninit =>
    dsimp only [SizedRefValidInMem] at hValid
    cases hLay :
        (!Nat.blt size isizeMaxBytesV2026 ||
          !Nat.ble 1 alignBytes || !Nat.ble alignBytes maxAlignBytesV2026) with
    | true => rw [hLay] at hValid; nomatch hValid
    | false => rw [hLay] at hValid; nomatch hValid

private theorem sliceFromRawPartsCheckV2026_isSome_of_meta_preserved
    {m1 m2 : V2026ByteMem} {isMut : Bool} {eSz eAl : Nat}
    {ptr : ProvenancePtr} {len : Nat}
    (hMeta :
      ∀ aid a,
        findV2026Alloc aid m1.allocs = some a →
        ∃ a2,
          findV2026Alloc aid m2.allocs = some a2 ∧
          a2.alignBytes = a.alignBytes ∧
          a2.mutability = a.mutability ∧
          a2.live = a.live ∧
          a2.bytes.length = a.bytes.length)
    (hValid : (sliceFromRawPartsCheckV2026 m1 isMut eSz eAl ptr len).isSome = true) :
    (sliceFromRawPartsCheckV2026 m2 isMut eSz eAl ptr len).isSome = true := by
  dsimp only [sliceFromRawPartsCheckV2026, sliceRefCheckV2026] at hValid ⊢
  cases hLay :
      (!Nat.blt (len * eSz) isizeMaxBytesV2026 ||
        !Nat.ble 1 eAl || !Nat.ble eAl maxAlignBytesV2026) with
  | true => rw [hLay] at hValid; nomatch hValid
  | false =>
    rw [hLay] at hValid
    cases hZero : Nat.beq ptr.allocId 0 with
    | true => rw [hZero] at hValid; exact hValid
    | false =>
      rw [hZero] at hValid
      cases hFind : findV2026Alloc ptr.allocId m1.allocs with
      | none => rw [hFind] at hValid; nomatch hValid
      | some a =>
        rw [hFind] at hValid
        have ⟨a2, hF2, hAl, hMut, hLive, hLen⟩ := hMeta ptr.allocId a hFind
        rw [hF2]
        have hCond :
            (a2.live && (!isMut || mutabilityBeq a2.mutability .mut) &&
              v2026InBounds a2 ptr.offsetBytes (len * eSz) &&
              v2026Aligned a2 ptr.offsetBytes eAl) =
            (a.live && (!isMut || mutabilityBeq a.mutability .mut) &&
              v2026InBounds a ptr.offsetBytes (len * eSz) &&
              v2026Aligned a ptr.offsetBytes eAl) := by
          dsimp only [v2026InBounds, v2026Aligned]
          rw [hLive, hMut, hLen, hAl]
        dsimp only at hValid ⊢
        cases hC :
            (a.live && (!isMut || mutabilityBeq a.mutability .mut) &&
              v2026InBounds a ptr.offsetBytes (len * eSz) &&
              v2026Aligned a ptr.offsetBytes eAl) with
        | false => rw [hC] at hValid; nomatch hValid
        | true =>
          rw [hCond, hC]
          rfl

/-- Any successful `mergeTraitCallMem` from a canonical memory preserves
`descListValidInMem` for EVERY argument in `ds` (both mutable and read-only),
for ANY callee post-state `cm'`, because merge preserves `(alignBytes,
mutability, live, bytes.length)` on all pre-existing caller allocations. -/
theorem mergeTraitCallMem_preserves_descListValidInMem
    {mem1 mem2 : V2026ByteMem} {ds : List OpenCallArgDesc}
    {cm' cmRemapped : V2026CallerMem} {retVal retVal' : Value}
    (hCan1 : CanonicalMemV2026 mem1)
    (hValid : descListValidInMem mem1 ds = true)
    (hMerge :
      mergeTraitCallMem mem1 (descListSpans ds)
          (projectTraitCallMem mem1 (descListSpans ds)) cm' retVal =
        some (mem2, cmRemapped, retVal')) :
    descListValidInMem mem2 ds = true := by
  have hConf := mergeTraitCallMem_writes_confined_descList hCan1 hValid hMerge
  have hMeta :
      ∀ aid a,
        findV2026Alloc aid mem1.allocs = some a →
        ∃ a2,
          findV2026Alloc aid mem2.allocs = some a2 ∧
          a2.alignBytes = a.alignBytes ∧
          a2.mutability = a.mutability ∧
          a2.live = a.live ∧
          a2.bytes.length = a.bytes.length := by
    intro aid a hF
    have ⟨a2, hF2, _, hAl, hMut, hLive, hLen, _⟩ := hConf aid a hF
    exact ⟨a2, hF2, hAl, hMut, hLive, hLen⟩
  have hWalk :
      ∀ xs : List OpenCallArgDesc,
        descListValidInMem mem1 xs = true → descListValidInMem mem2 xs = true := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro hV
      change (d.validInMem mem1 && descListValidInMem mem1 rest) = true at hV
      have hHead := bool_and_left hV
      have hTail := bool_and_right hV
      have hHead2 : d.validInMem mem2 = true := by
        cases d with
        | sharedParamRef _ _ _ _ =>
          dsimp only [OpenCallArgDesc.validInMem] at hHead ⊢
          exact sizedRefValidInMem_of_meta_preserved hMeta hHead
        | mutParamRef _ _ _ =>
          dsimp only [OpenCallArgDesc.validInMem] at hHead ⊢
          exact sizedRefValidInMem_of_meta_preserved hMeta hHead
        | closedSliceRef _ _ _ _ _ =>
          dsimp only [OpenCallArgDesc.validInMem] at hHead ⊢
          exact sliceFromRawPartsCheckV2026_isSome_of_meta_preserved hMeta hHead
        | closedScalar _ _ => exact hHead
      change (d.validInMem mem2 && descListValidInMem mem2 rest) = true
      rw [hHead2, ih hTail]
      rfl
  exact hWalk ds hValid

/-- Theorem 6h (Callee-Agnostic Mutable-Head Frame Rule): For ANY canonical
memory `mem1`, ANY valid mutable-head signature `(.mutParamRef szH alH ptrH) :: dsRo`
with a read-only tail `dsRo`, and ANY callee post-state `cm'` (including callees
that mutate arbitrary subsets of the `&mut H` window and/or allocate colliding
fresh buffers), a successful `mergeTraitCallMem` yields:
1. `MemFrameExtV2026 (keepExcept ptrH.allocId) mem1 mem2` (every caller
   allocation other than `ptrH.allocId` is returned byte-for-byte identical),
2. `descListValidInMem mem2 ((.mutParamRef szH alH ptrH) :: dsRo) = true`, and
3. Byte-level confinement on `ptrH.allocId`: if `findV2026Alloc ptrH.allocId mem1.allocs = some aH`,
   then `ptrH.allocId` survives as `aH2` with identical metadata and every byte
   outside `[ptrH.offsetBytes, ptrH.offsetBytes + szH)` preserved verbatim. -/
theorem mergeTraitCallMem_mut_head_descList_memFrameExt_keepExcept
    {mem1 mem2 : V2026ByteMem} {szH alH : Nat} {ptrH : ProvenancePtr}
    {dsRo : List OpenCallArgDesc} {cm' cmRemapped : V2026CallerMem}
    {retVal retVal' : Value}
    (hCan1 : CanonicalMemV2026 mem1)
    (hValid : descListValidInMem mem1 (.mutParamRef szH alH ptrH :: dsRo) = true)
    (hRo : descListAllReadOnly dsRo = true)
    (hMerge :
      mergeTraitCallMem mem1 (descListSpans (.mutParamRef szH alH ptrH :: dsRo))
          (projectTraitCallMem mem1
            (descListSpans (.mutParamRef szH alH ptrH :: dsRo))) cm' retVal =
        some (mem2, cmRemapped, retVal')) :
    MemFrameExtV2026 (keepExcept ptrH.allocId) mem1 mem2 ∧
      descListValidInMem mem2 (.mutParamRef szH alH ptrH :: dsRo) = true ∧
      ∀ aH,
        findV2026Alloc ptrH.allocId mem1.allocs = some aH →
        ∃ aH2,
          findV2026Alloc ptrH.allocId mem2.allocs = some aH2 ∧
          aH2.alignBytes = aH.alignBytes ∧
          aH2.mutability = aH.mutability ∧
          aH2.live = aH.live ∧
          aH2.bytes.length = aH.bytes.length ∧
          ∀ i : Nat,
            (i < ptrH.offsetBytes ∨ ptrH.offsetBytes + szH ≤ i) →
            (aH2.bytes.drop i).head? = (aH.bytes.drop i).head? := by
  have ⟨hCan2, hExtU⟩ := mergeTraitCallMem_memFrameExt_unprojected hCan1 hMerge
  have hConf := mergeTraitCallMem_writes_confined_descList hCan1 hValid hMerge
  have hValid2 := mergeTraitCallMem_preserves_descListValidInMem hCan1 hValid hMerge
  have hWrHeadSplit :
      ∀ aid i : Nat,
        byteInWritableTraitSpan
            (descListSpans (.mutParamRef szH alH ptrH :: dsRo)) aid i =
          (if Nat.beq ptrH.allocId 0 then false
           else
             Nat.beq ptrH.allocId aid &&
               Nat.ble ptrH.offsetBytes i &&
               Nat.blt i (ptrH.offsetBytes + szH)) := by
    intro aid i
    have hTailF : byteInWritableTraitSpan (descListSpans dsRo) aid i = false :=
      byteInWritableTraitSpan_false_of_allReadOnly hRo aid i
    change
      (((if Nat.beq ptrH.allocId 0 then ([] : List OpenTraitCallSpan)
         else [{ isMut := true, isWritable := true, isOwnedHeap := false
               , allocId := ptrH.allocId, offset := ptrH.offsetBytes, size := szH }]) ++
        descListSpans dsRo).any
        (fun sp =>
          sp.isWritable && Nat.beq sp.allocId aid &&
            Nat.ble sp.offset i && Nat.blt i (sp.offset + sp.size))) = _
    cases hZ : Nat.beq ptrH.allocId 0 with
    | true => exact hTailF
    | false =>
      change
        ((true && Nat.beq ptrH.allocId aid &&
            Nat.ble ptrH.offsetBytes i && Nat.blt i (ptrH.offsetBytes + szH)) ||
          byteInWritableTraitSpan (descListSpans dsRo) aid i) = _
      rw [hTailF, Bool.or_false, Bool.true_and]
      rfl
  refine ⟨⟨hCan1, hCan2, hExtU.nextLe, fun aid a hKeep hFind => ?_⟩, hValid2, ?_⟩
  · have ⟨a2, hF2, hId, hAl, hMut, hLive, _, hB⟩ := hConf aid a hFind
    have hNe : ptrH.allocId ≠ aid := by
      dsimp only [keepExcept] at hKeep
      intro hEq
      rw [hEq, nat_beq_refl] at hKeep
      nomatch hKeep
    have hBytes : a2.bytes = a.bytes :=
      list_eq_of_drop_head? _ _ (fun i => by
        apply hB i (.inr ?_)
        rw [hWrHeadSplit aid i]
        cases Nat.beq ptrH.allocId 0 with
        | true => rfl
        | false => rw [nat_beq_false_of_ne_v2026 hNe]; rfl)
    have hEq : a2 = a := by
      cases a2 with
      | mk id2 al2 mu2 bs2 lv2 =>
        cases a with
        | mk id1 al1 mu1 bs1 lv1 =>
          dsimp only at hId hAl hMut hLive hBytes
          subst hId hAl hMut hLive hBytes
          rfl
    rw [hF2, hEq]
  · intro aH hFindH
    have ⟨aH2, hF2, _, hAl, hMut, hLive, hLen, hB⟩ := hConf ptrH.allocId aH hFindH
    refine ⟨aH2, hF2, hAl, hMut, hLive, hLen, fun i hOut => ?_⟩
    apply hB i (.inr ?_)
    rw [hWrHeadSplit ptrH.allocId i]
    cases Nat.beq ptrH.allocId 0 with
    | true => rfl
    | false =>
      cases hOut with
      | inl hLt =>
        rw [(nat_ble_false_iff ptrH.offsetBytes i).mpr hLt, Bool.and_false, Bool.false_and]
        rfl
      | inr hGe =>
        have hBltF : Nat.blt i (ptrH.offsetBytes + szH) = false := by
          cases hC : Nat.blt i (ptrH.offsetBytes + szH) with
          | false => rfl
          | true =>
            exact False.elim (Nat.not_lt_of_ge hGe ((nat_blt_iff _ _).mp hC))
        rw [hBltF, Bool.and_false]
        rfl

end Anneal.Generic
