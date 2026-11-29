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

end Anneal.Generic
