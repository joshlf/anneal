/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import Trusted

/-!
# Symbolic & Operational Bridge for Volatile and Unaligned Raw-Pointer Accesses

Symbolic lift, fault-characterization, non-vacuity, and `V2026_06_01 ↔ V2026_08_01`
lockstep parity theorems over the ground operational semantics of:
- `Trusted.Rustc.V2026_06_01.MirSemantics` (`V06`), and
- `Trusted.Rustc.V2026_08_01.MirSemantics` (`V08`).

**Zero shadow evaluators**: every theorem reasons directly over `evalTerminator`,
`evalCoreMemPtrIntrinsicCall?`, `evalUnlinkedPtrAccessCall?`, `evalRawPtrLoadCall`,
`evalRawPtrStoreCall`, `evalVolatileCopyCall`, `evalVolatileSetMemoryCall`,
`validateTypedBytes`, `validateTypedBytesForLayoutIdx`,
`validateMultiVariantTagBytes`, `validateMultiVariantValue`,
`writeRawPtrIntrinsicReturn`, `checkKnownAllocAlign`, `volatileCopyDisjointCheck`,
`readRawPtrEndpointBytes`, `writeRawPtrEndpointBytes`, `rawPtrNullAccessStep?`,
`rawPtrIntAddrAccessStep?`, `divergingCallReturnStep`, and
`normalizeRawPtrLoadedValue?`.

**Zero uninhabited-type vacuity (Wave 2 P1-4)**:
1. Every load/store at an uninhabited type (`!`, `VariantsShape.empty`, or
   `isUninhabited = true`) is proved to step to `MirStepNode.fail .ub` (never
   `.tau` / `.ok`).
2. Every hypothesis-bearing universally quantified theorem in this module is paired
   with an explicit concrete non-vacuity instantiation witness on real
   `MachineState` / `CapturedMir` / `LayoutTable` inputs (hypothesis-free `:= rfl`
   classification equations are directly executable equations).

**Scope**:
1. All 7 `core::intrinsics::*volatile*` intrinsics (`volatile_load`,
   `unaligned_volatile_load`, `volatile_store`, `unaligned_volatile_store`,
   `volatile_copy_nonoverlapping_memory`, `volatile_copy_memory`,
   `volatile_set_memory`) and all 4 unlinked `core::ptr::{read,write}_{unaligned,volatile}`
   helpers.
2. `VariantsShape.multiple` byte-codec and validity soundness (P0-1): invalid
   discriminant/niche bytes -> `.ub` (lifted end-to-end from
   `validateMultiVariantTagBytes` -> `validateTypedBytes` -> `decodeRawPtrLoadValue`
   -> `evalRawPtrLoadCall` -> `evalTerminator`), fieldless enum exact encode
   (`encodeFieldlessEnumValue?`), decode (`decodeFieldlessEnumBytes?`), and
   validation (`validateMultiVariantTagBytes`) in V06 (failing closed on empty
   discriminant tables for non-dense ranges via `emptyDiscriminantTableDense`),
   dense-range tag validation with fail-closed `.unsupported` raw-pointer loading
   (`decodeFieldlessEnumBytes? = .none`) in V08, and payloaded multi-variant enum
   fail-closed `.unsupported`.
3. Live `static mut .global` read-after-write and immutable `static` write -> `.ub`
   (P0-2), plus `.deref` global return destinations (`writeRawPtrIntrinsicReturn`).
4. Zero-count / ZST alignment and null guards (including null 3-regime load/store
   lifts at `evalRawPtrLoadCall`/`evalRawPtrStoreCall` and `evalTerminator`) +
   `isize::MAX` + weak-aligned allocations (P1-1), exact-range Tree Borrows +
   active protectors + diverging calls (P1-2), overlap-safe `volatile_copy_memory`
   vs disjoint `volatile_copy_nonoverlapping_memory` + `(dst, src, count)` arg order
   (P1-3), and two-regime volatile MMIO `.unsupported` vs non-volatile `.ub` (lifted
   to `evalRawPtrLoadCall` and `evalTerminator`) + `MaybeUninit<u32>` `[0x42, U, U, U]`
   live `evalTerminator` load->store roundtrip preserving initialized/uninit bytes
   (full union suite in `tests/mir/UnalignedVolatilePtrTests.lean`) (P1-4).
-/

namespace Anneal.Mir.VolatileBridge

/-! ## Part 1. `Trusted.Rustc.V2026_06_01.MirSemantics` (`V06`) -/

namespace V06

open Trusted.Effect
open Trusted.ITree
open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics

/-! ### 1.1 Classification, Direct Equations & `evalTerminator` Dispatch -/

theorem classify_volatile_load :
    classifyRustIntrinsic? "core::intrinsics::volatile_load" = .some .volatileLoad := rfl

theorem classify_unaligned_volatile_load :
    classifyRustIntrinsic? "core::intrinsics::unaligned_volatile_load" = .some .unalignedVolatileLoad := rfl

theorem classify_volatile_store :
    classifyRustIntrinsic? "core::intrinsics::volatile_store" = .some .volatileStore := rfl

theorem classify_unaligned_volatile_store :
    classifyRustIntrinsic? "core::intrinsics::unaligned_volatile_store" = .some .unalignedVolatileStore := rfl

theorem classify_volatile_copy_nonoverlapping_memory :
    classifyRustIntrinsic? "core::intrinsics::volatile_copy_nonoverlapping_memory" =
      .some .volatileCopyNonOverlappingMemory := rfl

theorem classify_volatile_copy_memory :
    classifyRustIntrinsic? "core::intrinsics::volatile_copy_memory" =
      .some .volatileCopyMemory := rfl

theorem classify_volatile_set_memory :
    classifyRustIntrinsic? "core::intrinsics::volatile_set_memory" =
      .some .volatileSetMemory := rfl

theorem classify_unlinked_read_unaligned :
    classifyUnlinkedPtrAccess? "core::ptr::read_unaligned" = .some .readUnaligned := rfl

theorem classify_unlinked_write_unaligned :
    classifyUnlinkedPtrAccess? "core::ptr::write_unaligned" = .some .writeUnaligned := rfl

theorem classify_unlinked_read_volatile :
    classifyUnlinkedPtrAccess? "core::ptr::read_volatile" = .some .readVolatile := rfl

theorem classify_unlinked_write_volatile :
    classifyUnlinkedPtrAccess? "core::ptr::write_volatile" = .some .writeVolatile := rfl

/-- Constant function-item operand naming `defPath` with generic type arguments `typeArgs`. -/
@[reducible]
def fnItemOp (defPath : DefPath) (typeArgs : List RigidTy) : Operand :=
  .constant { ty := { kind := .fnDef defPath typeArgs, layoutIdx := 0 }, val := .zeroSized }

/-- Direct `ResolvedCallTarget` produced by `resolveCallTarget` for `fnItemOp`. -/
@[reducible]
def directTarget (defPath : DefPath) (typeArgs : List RigidTy) : ResolvedCallTarget :=
  { defPath := defPath, typeArgs := typeArgs, fnSig := .none, isIndirect := false }

/-- Exact dispatch equations for all 7 volatile intrinsics in `evalCoreMemPtrIntrinsicCall?`. -/
theorem evalCoreMemPtr_volatileLoad
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileLoad s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalRawPtrLoadCall true true s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_unalignedVolatileLoad
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .unalignedVolatileLoad s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalRawPtrLoadCall true false s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_volatileStore
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileStore s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalRawPtrStoreCall true true s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_unalignedVolatileStore
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .unalignedVolatileStore s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalRawPtrStoreCall true false s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_volatileCopyNonOverlapping
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileCopyNonOverlappingMemory s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalVolatileCopyCall true s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_volatileCopy
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileCopyMemory s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalVolatileCopyCall false s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_volatileSet
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileSetMemory s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalVolatileSetMemoryCall s target decls layouts argOps argVals locals' dest targetOpt) := rfl

/-- Exact dispatch equations for the 4 unlinked `core::ptr::{read,write}_{unaligned,volatile}` helpers. -/
theorem unlinked_read_unaligned_eq
    (s : MachineState) (typeArgs : List RigidTy) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalUnlinkedPtrAccessCall? s (directTarget "core::ptr::read_unaligned" typeArgs)
      decls layouts argOps argVals locals' dest targetOpt =
    .some (evalRawPtrLoadCall false false s (directTarget "core::ptr::read_unaligned" typeArgs)
      decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem unlinked_write_unaligned_eq
    (s : MachineState) (typeArgs : List RigidTy) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalUnlinkedPtrAccessCall? s (directTarget "core::ptr::write_unaligned" typeArgs)
      decls layouts argOps argVals locals' dest targetOpt =
    .some (evalRawPtrStoreCall false false s (directTarget "core::ptr::write_unaligned" typeArgs)
      decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem unlinked_read_volatile_eq_volatile_load
    (s : MachineState) (typeArgs : List RigidTy)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (destination : Place) (targetOpt : Option BasicBlockIdx) :
    evalUnlinkedPtrAccessCall? s (directTarget "core::ptr::read_volatile" typeArgs)
      bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
    evalCoreMemPtrIntrinsicCall? .volatileLoad s (directTarget "core::intrinsics::volatile_load" typeArgs)
      bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt := rfl

theorem unlinked_write_volatile_eq_volatile_store
    (s : MachineState) (typeArgs : List RigidTy)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (destination : Place) (targetOpt : Option BasicBlockIdx) :
    evalUnlinkedPtrAccessCall? s (directTarget "core::ptr::write_volatile" typeArgs)
      bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
    evalCoreMemPtrIntrinsicCall? .volatileStore s (directTarget "core::intrinsics::volatile_store" typeArgs)
      bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt := rfl

/-- Generic `evalTerminator` reduction for an unlinked direct call to any of the
7 volatile intrinsics (`evalCoreMemPtrIntrinsicCall?`), for both normal (`targetOpt = .some bb`)
and diverging (`targetOpt = .none`) call terminators. -/
theorem evalTerminator_direct_volatile_intrinsic
    (s : MachineState) (defPath : DefPath) (typeArgs : List RigidTy)
    (argOps : List Operand) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (unwind : UnwindAction) (span : String) (currentBody : Option CapturedMir)
    (argVals : List Value) (locals' : List LocalSlot)
    (kind : RustIntrinsicKind) (stepNode : MirStepNode)
    (hEvalArgs :
      evalOperandsWithBodyCast
        s.frame.locals argOps s.memory.borrows s.memory.globals
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        s.memory.callerLocals (bodyLocalDeclsOf currentBody) s.memory.callStack
      = .ok argVals locals')
    (hNoCallee :
      lookupCallee s.memory.callees
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        defPath typeArgs s.memory.traitImpls = .none)
    (hNotExactDiv : stringEq defPath "core::intrinsics::exact_div" = false)
    (hNotUnreach : isUnreachableCallTarget defPath = false)
    (hNotAbort : isAbortingPanicDefPath defPath = false)
    (hNotUnwind : isUnwindingPanicDefPath defPath = false)
    (hClassify : classifyRustIntrinsic? defPath = .some kind)
    (hNotSelect : kind ≠ .constEvalSelect)
    (hNotCopyNo : kind ≠ .copyNonOverlapping)
    (hNotWriteBytes : kind ≠ .writeBytes)
    (hCore :
      evalCoreMemPtrIntrinsicCall? kind s (directTarget defPath typeArgs)
        (bodyLocalDeclsOf currentBody)
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        argOps argVals locals' destination targetOpt = .some stepNode) :
    evalTerminator s
      { kind := .call (fnItemOp defPath typeArgs) argOps destination targetOpt unwind, span := span }
      currentBody = stepNode := by
  cases currentBody <;> cases targetOpt with
  | some targetBb =>
    unfold evalTerminator
    simp only [resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
      hEvalArgs, hNoCallee, isDirectExactDivTarget, hNotExactDiv, evalDirectRustIntrinsic?,
      hClassify]
    cases kind with
    | constEvalSelect => exact absurd rfl hNotSelect
    | copyNonOverlapping => exact absurd rfl hNotCopyNo
    | writeBytes => exact absurd rfl hNotWriteBytes
    | _ => simp only [directTarget] at hCore; rw [hCore]
  | none =>
    unfold evalTerminator
    simp only [resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
      hEvalArgs, hNoCallee, hNotUnreach, hNotAbort, hNotUnwind,
      evalDivergingRustIntrinsic?, isDirectExactDivTarget, hNotExactDiv, hClassify]
    cases kind with
    | constEvalSelect => exact absurd rfl hNotSelect
    | copyNonOverlapping => exact absurd rfl hNotCopyNo
    | writeBytes => exact absurd rfl hNotWriteBytes
    | _ => simp only [directTarget] at hCore; rw [hCore]

/-- Direct `evalTerminator` reduction for an unlinked direct call to any of the
4 `core::ptr::{read,write}_{unaligned,volatile}` helpers. -/
theorem evalTerminator_unlinked_ptr_access
    (s : MachineState) (defPath : DefPath) (typeArgs : List RigidTy)
    (argOps : List Operand) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (unwind : UnwindAction) (span : String) (currentBody : Option CapturedMir)
    (argVals : List Value) (locals' : List LocalSlot) (stepNode : MirStepNode)
    (hEvalArgs :
      evalOperandsWithBodyCast
        s.frame.locals argOps s.memory.borrows s.memory.globals
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        s.memory.callerLocals (bodyLocalDeclsOf currentBody) s.memory.callStack
      = .ok argVals locals')
    (hNoCallee :
      lookupCallee s.memory.callees
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        defPath typeArgs s.memory.traitImpls = .none)
    (hNotExactDiv : stringEq defPath "core::intrinsics::exact_div" = false)
    (hNotUnreach : isUnreachableCallTarget defPath = false)
    (hNotAbort : isAbortingPanicDefPath defPath = false)
    (hNotUnwind : isUnwindingPanicDefPath defPath = false)
    (hNotIntr : classifyRustIntrinsic? defPath = .none)
    (hPtr :
      evalUnlinkedPtrAccessCall? s (directTarget defPath typeArgs)
        (bodyLocalDeclsOf currentBody)
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        argOps argVals locals' destination targetOpt = .some stepNode) :
    evalTerminator s
      { kind := .call (fnItemOp defPath typeArgs) argOps destination targetOpt unwind, span := span }
      currentBody = stepNode := by
  cases currentBody <;> cases targetOpt with
  | some targetBb =>
    unfold evalTerminator
    simp only [resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
      hEvalArgs, hNoCallee, isDirectExactDivTarget, hNotExactDiv, evalDirectRustIntrinsic?,
      hNotIntr]
    simp only [directTarget] at hPtr
    rw [hPtr]
  | none =>
    unfold evalTerminator
    simp only [resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
      hEvalArgs, hNoCallee, hNotUnreach, hNotAbort, hNotUnwind,
      evalDivergingRustIntrinsic?, isDirectExactDivTarget, hNotExactDiv, hNotIntr]
    simp only [directTarget] at hPtr
    rw [hPtr]

/-- Linked bodies in `s.memory.callees` take precedence over `evalUnlinkedPtrAccessCall?`. -/
theorem evalTerminator_linked_callee_precedence
    (s : MachineState) (defPath : DefPath) (typeArgs : List RigidTy)
    (argOps : List Operand) (destination : Place) (targetBb : BasicBlockIdx)
    (unwind : UnwindAction) (span : String) (callerBody calleeBody : CapturedMir)
    (argVals : List Value) (locals' : List LocalSlot)
    (hEvalArgs :
      evalOperandsWithBodyCast
        s.frame.locals argOps s.memory.borrows s.memory.globals
        callerBody.layouts s.memory.callerLocals callerBody.localDecls s.memory.callStack
      = .ok argVals locals')
    (hCallee :
      lookupCallee s.memory.callees callerBody.layouts defPath typeArgs s.memory.traitImpls
      = .some calleeBody) :
    evalTerminator s
      { kind := .call (fnItemOp defPath typeArgs) argOps destination (.some targetBb) unwind, span := span }
      (.some callerBody) =
    MirStepNode.step
      (pushCalleeFrame s callerBody locals' destination targetBb calleeBody argVals unwind) := by
  unfold evalTerminator
  simp only [bodyLocalDeclsOf, resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
    hEvalArgs, hCallee, checkCalleeTargetCompatible_direct, calleeEntryArgs_direct]

/-! ### 1.2 Uninhabited-Type Faults (Zero Uninhabited-Type Vacuity — Wave 2 P1-4) -/

/-- Loading at any uninhabited type (`!`, `VariantsShape.empty`, `isUninhabited = true`)
ALWAYS faults with `MirStepNode.fail .ub` — NEVER `.tau` / `.ok`. -/
theorem evalRawPtrLoadCall_uninhabited_ub
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (srcVal : Value) (locals' : List LocalSlot)
    (destination : Place) (targetOpt : Option BasicBlockIdx)
    (srcNull : Bool) (elemTy : RigidTy)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some srcNull)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hUninh :
      isUninhabitedTy bodyLocalDecls bodyLayouts 8
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = true) :
    evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
      argOps [srcVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalRawPtrLoadCall
  simp only [hNull, hPt, hSized, hUninh]

/-- Storing at any uninhabited type ALWAYS faults with `MirStepNode.fail .ub` — NEVER `.tau` / `.ok`. -/
theorem evalRawPtrStoreCall_uninhabited_ub
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal storedVal : Value) (locals' : List LocalSlot)
    (destination : Place) (targetOpt : Option BasicBlockIdx)
    (dstNull : Bool) (elemTy : RigidTy)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some dstNull)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hUninh :
      isUninhabitedTy bodyLocalDecls bodyLayouts 8
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = true) :
    evalRawPtrStoreCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
      argOps [dstVal, storedVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalRawPtrStoreCall
  simp only [hNull, hPt, hSized, hUninh]

/-- `validateTypedBytes` on `!` (`RigidTy.never`) is always `.ub` on little-endian targets. -/
theorem validateTypedBytes_never_ub
    (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable)
    (fuel : Nat) (ty : Ty) (bytes : List AbstractByte)
    (hle : layouts.isLittleEndian = true) (hty : ty.kind = .never) :
    validateTypedBytes mem localDecls layouts (fuel + 1) ty bytes = .ub := by
  unfold validateTypedBytes
  simp only [hle, hty]

/-- `validateTypedBytesForLayoutIdx` on a well-formed layout with `isUninhabited = true` is `.ub`. -/
theorem validateTypedBytesForLayoutIdx_uninhabited_ub
    (mem : Memory) (layouts : LayoutTable) (fuel : Nat) (lIdx : LayoutIdx)
    (l : TypeLayout) (bytes : List AbstractByte)
    (hle : layouts.isLittleEndian = true)
    (hlook : LayoutTable.lookup layouts lIdx = .some l)
    (hwf : TypeLayout.isWellFormed l = true)
    (huninh : l.isUninhabited = true) :
    validateTypedBytesForLayoutIdx mem layouts (fuel + 1) lIdx bytes = .ub := by
  unfold validateTypedBytesForLayoutIdx
  simp only [hle, hlook, hwf, huninh]

/-- `validateTypedBytesForLayoutIdx` on a well-formed layout with `variants = .empty` is `.ub`. -/
theorem validateTypedBytesForLayoutIdx_empty_variants_ub
    (mem : Memory) (layouts : LayoutTable) (fuel : Nat) (lIdx : LayoutIdx)
    (l : TypeLayout) (bytes : List AbstractByte)
    (hle : layouts.isLittleEndian = true)
    (hlook : LayoutTable.lookup layouts lIdx = .some l)
    (hwf : TypeLayout.isWellFormed l = true)
    (hinh : l.isUninhabited = false)
    (hlen : Nat.beq (length bytes) l.size.bytes = true)
    (hempty : l.variants = .empty) :
    validateTypedBytesForLayoutIdx mem layouts (fuel + 1) lIdx bytes = .ub := by
  unfold validateTypedBytesForLayoutIdx
  simp only [hle, hlook, hwf, hinh, hlen, hempty]

/-! ### 1.3 `VariantsShape.multiple` Byte-Codec & Validity Soundness (P0-1) -/

/-- A `.union` tag in `VariantsShape.multiple` fails closed `.unsupported`. -/
theorem validateMultiVariantTagBytes_union_tag_unsupported
    (mem : Memory) (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind)
    (tagField : Nat) (variantShapes : List FieldsShape) (bytes : List AbstractByte) :
    validateMultiVariantTagBytes mem layouts l (.union pk) tagField variantShapes bytes =
      .unsupported := rfl

/-- Any tag byte slice violating `validateScalarLayoutBytes` (uninit, out-of-range niche/discriminant)
faults `.ub` for EVERY `VariantsShape.multiple` enum (fieldless or payloaded). -/
theorem validateMultiVariantTagBytes_invalid_tag_ub
    (mem : Memory) (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind)
    (vr : WrappingRange) (tagField : Nat) (variantShapes : List FieldsShape)
    (bytes tagSlice : List AbstractByte) (tagOff tagSz : Nat)
    (hSlice : multiVariantTagSlice? layouts l (.initialized pk vr) tagField bytes =
      .some (tagOff, tagSz, tagSlice))
    (hInvalid : validateScalarLayoutBytes mem layouts (.initialized pk vr) tagSlice = .ub) :
    validateMultiVariantTagBytes mem layouts l (.initialized pk vr) tagField variantShapes bytes =
      .ub := by
  unfold validateMultiVariantTagBytes
  simp only [hSlice, hInvalid]

/-- A payloaded multi-variant enum (`allVariantShapesFieldless variantShapes = false`) with a
range-valid tag fails closed `.unsupported` (never silently accepts unvalidated payload bytes). -/
theorem validateMultiVariantTagBytes_payload_unsupported
    (mem : Memory) (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind)
    (vr : WrappingRange) (tagField : Nat) (variantShapes : List FieldsShape)
    (bytes tagSlice : List AbstractByte) (tagOff tagSz : Nat)
    (hSlice : multiVariantTagSlice? layouts l (.initialized pk vr) tagField bytes =
      .some (tagOff, tagSz, tagSlice))
    (hTagValid : validateScalarLayoutBytes mem layouts (.initialized pk vr) tagSlice = .valid)
    (hPayload : allVariantShapesFieldless variantShapes = false) :
    validateMultiVariantTagBytes mem layouts l (.initialized pk vr) tagField variantShapes bytes =
      .unsupported := by
  unfold validateMultiVariantTagBytes
  simp only [hSlice, hTagValid, hPayload]

/-- A fieldless multi-variant enum whose tag bit pattern names no variant in `variantDiscriminants`
(e.g., gap discriminant `1` in sparse `[0, 2]`) faults `.ub`. -/
theorem validateMultiVariantTagBytes_fieldless_gap_ub
    (mem : Memory) (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind)
    (vr : WrappingRange) (tagField : Nat) (variantShapes : List FieldsShape)
    (bytes tagSlice : List AbstractByte) (tagOff tagSz : Nat)
    (tagSc : ScalarInt) (prov : Option (Nat × Nat))
    (hSlice : multiVariantTagSlice? layouts l (.initialized pk vr) tagField bytes =
      .some (tagOff, tagSz, tagSlice))
    (hTagValid : validateScalarLayoutBytes mem layouts (.initialized pk vr) tagSlice = .valid)
    (hFieldless : allVariantShapesFieldless variantShapes = true)
    (hConsistent :
      (match l.variantDiscriminants with
       | .nil => emptyDiscriminantTableDense (.initialized pk vr) (length variantShapes)
       | ds => Nat.beq (length ds) (length variantShapes)) = true)
    (hDec : decodeScalarBytes tagSlice false = .some (tagSc, prov))
    (hNoVar : resolveEnumVariantIdxByTag l.variantDiscriminants tagSc.bits = .none) :
    validateMultiVariantTagBytes mem layouts l (.initialized pk vr) tagField variantShapes bytes =
      .ub := by
  unfold validateMultiVariantTagBytes
  cases hd : l.variantDiscriminants with
  | nil =>
    rw [hd] at hNoVar
    cases hNoVar
  | cons d ds =>
    rw [hd] at hConsistent hNoVar
    simp only [hSlice, hTagValid, hFieldless, hConsistent, hDec, hNoVar]

/-- A fieldless multi-variant enum whose tag decodes to a valid variant `< length variantShapes`
both validates (`.valid`) and decodes via `decodeFieldlessEnumBytes?` to `.some (.aggregate varIdx .nil)`. -/
theorem validateMultiVariantTagBytes_fieldless_valid_and_decode
    (mem : Memory) (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind)
    (vr : WrappingRange) (tagField : Nat) (variantShapes : List FieldsShape)
    (bytes tagSlice : List AbstractByte) (tagOff tagSz varIdx : Nat)
    (tagSc : ScalarInt) (prov : Option (Nat × Nat))
    (hVars : l.variants = .multiple (.initialized pk vr) tagField variantShapes)
    (hSlice : multiVariantTagSlice? layouts l (.initialized pk vr) tagField bytes =
      .some (tagOff, tagSz, tagSlice))
    (hTagValid : validateScalarLayoutBytes mem layouts (.initialized pk vr) tagSlice = .valid)
    (hFieldless : allVariantShapesFieldless variantShapes = true)
    (hConsistent :
      (match l.variantDiscriminants with
       | .nil => emptyDiscriminantTableDense (.initialized pk vr) (length variantShapes)
       | ds => Nat.beq (length ds) (length variantShapes)) = true)
    (hDec : decodeScalarBytes tagSlice false = .some (tagSc, prov))
    (hVar : resolveEnumVariantIdxByTag l.variantDiscriminants tagSc.bits = .some varIdx)
    (hLt : Nat.blt varIdx (length variantShapes) = true) :
    validateMultiVariantTagBytes mem layouts l (.initialized pk vr) tagField variantShapes bytes = .valid ∧
    decodeFieldlessEnumBytes? layouts l bytes = .some (.aggregate varIdx .nil) := by
  constructor
  · unfold validateMultiVariantTagBytes
    cases hd : l.variantDiscriminants with
    | nil =>
      rw [hd] at hConsistent hVar
      cases hVar
      simp only [hSlice, hTagValid, hFieldless, hConsistent, hDec, hLt]
    | cons d ds =>
      rw [hd] at hConsistent hVar
      simp only [hSlice, hTagValid, hFieldless, hConsistent, hDec, hVar, hLt]
  · unfold decodeFieldlessEnumBytes?
    rw [hVars]
    cases hd : l.variantDiscriminants with
    | nil =>
      rw [hd] at hConsistent hVar
      cases hVar
      simp only [hFieldless, hConsistent, Bool.and_self, hSlice, hDec, hLt]
    | cons d ds =>
      rw [hd] at hConsistent hVar
      simp only [hFieldless, hConsistent, Bool.and_self, hSlice, hDec, hVar, hLt]

/-- `validateMultiVariantValue`: an out-of-range variant index is `.ub`, while a payloaded
in-range aggregate fails closed `.unsupported`. -/
theorem validateMultiVariantValue_oob_ub
    (layouts : LayoutTable) (l : TypeLayout) (tagLayout : ScalarLayout)
    (variantShapes : List FieldsShape) (varIdx : Nat) (fields : List Value)
    (hOob : Nat.blt varIdx (length variantShapes) = false) :
    validateMultiVariantValue layouts l tagLayout variantShapes (.aggregate varIdx fields) = .ub := by
  unfold validateMultiVariantValue
  simp only [hOob]

theorem validateMultiVariantValue_payload_unsupported
    (layouts : LayoutTable) (l : TypeLayout) (tagLayout : ScalarLayout)
    (variantShapes : List FieldsShape) (varIdx : Nat) (fields : List Value)
    (varOffsets : List Size) (memIdx : List Nat)
    (hLt : Nat.blt varIdx (length variantShapes) = true)
    (hGet : get? variantShapes varIdx = .some (.arbitrary varOffsets memIdx))
    (hLen : Nat.beq (length fields) (length varOffsets) = true)
    (hPay : allVariantShapesFieldless variantShapes = false) :
    validateMultiVariantValue layouts l tagLayout variantShapes (.aggregate varIdx fields) =
      .unsupported := by
  unfold validateMultiVariantValue
  simp only [hLt, hGet, hLen, hPay]

/-- Direct universal P0-1 bridge from `validateMultiVariantTagBytes` to `validateTypedBytes`
for any well-formed inhabited multi-variant ADT layout. -/
theorem validateTypedBytes_adt_multiple_tag_eq
    (mem : Memory) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (fuel' : Nat) (adtName : DefPath) (adtArgs : List RigidTy) (lIdx : LayoutIdx)
    (l : TypeLayout) (tagLayout : ScalarLayout) (tagField : Nat)
    (variantShapes : List FieldsShape) (bytes : List AbstractByte)
    (hLe : bodyLayouts.isLittleEndian = true)
    (hRes : resolveConsistentLayout? bodyLocalDecls bodyLayouts
      { kind := .adt adtName adtArgs, layoutIdx := lIdx } = .some (lIdx, l))
    (hLk : LayoutTable.lookup bodyLayouts lIdx = .some l)
    (hWf : TypeLayout.isWellFormed l = true)
    (hInh : l.isUninhabited = false)
    (hSz : Nat.beq (length bytes) l.size.bytes = true)
    (hVars : l.variants = .multiple tagLayout tagField variantShapes) :
    validateTypedBytes mem bodyLocalDecls bodyLayouts (.succ fuel')
      { kind := .adt adtName adtArgs, layoutIdx := lIdx } bytes =
    validateMultiVariantTagBytes mem bodyLayouts l tagLayout tagField variantShapes bytes := by
  unfold validateTypedBytes
  simp only [hLe, hRes]
  unfold validateTypedBytesForLayoutIdx
  simp only [hLe, hLk, hWf, hInh, hSz, hVars]

/-- Corollary: `validateMultiVariantTagBytes = .ub` implies `validateTypedBytes = .ub`. -/
theorem validateMultiVariantTagBytes_to_validateTypedBytes_ub
    (mem : Memory) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (fuel' : Nat) (adtName : DefPath) (adtArgs : List RigidTy) (lIdx : LayoutIdx)
    (l : TypeLayout) (tagLayout : ScalarLayout) (tagField : Nat)
    (variantShapes : List FieldsShape) (bytes : List AbstractByte)
    (hLe : bodyLayouts.isLittleEndian = true)
    (hRes : resolveConsistentLayout? bodyLocalDecls bodyLayouts
      { kind := .adt adtName adtArgs, layoutIdx := lIdx } = .some (lIdx, l))
    (hLk : LayoutTable.lookup bodyLayouts lIdx = .some l)
    (hWf : TypeLayout.isWellFormed l = true)
    (hInh : l.isUninhabited = false)
    (hSz : Nat.beq (length bytes) l.size.bytes = true)
    (hVars : l.variants = .multiple tagLayout tagField variantShapes)
    (hTagUb : validateMultiVariantTagBytes mem bodyLayouts l tagLayout tagField variantShapes bytes = .ub) :
    validateTypedBytes mem bodyLocalDecls bodyLayouts (.succ fuel')
      { kind := .adt adtName adtArgs, layoutIdx := lIdx } bytes = .ub := by
  rw [validateTypedBytes_adt_multiple_tag_eq mem bodyLocalDecls bodyLayouts fuel'
        adtName adtArgs lIdx l tagLayout tagField variantShapes bytes
        hLe hRes hLk hWf hInh hSz hVars, hTagUb]

/-- Direct P0-1 lift from `validateTypedBytes = .ub` to `decodeRawPtrLoadValue = .ub`. -/
theorem decodeRawPtrLoadValue_validate_ub
    (mem : Memory) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (ty : Ty) (bytes : List AbstractByte)
    (hVal : validateTypedBytes mem bodyLocalDecls bodyLayouts defaultCodecFuel ty bytes = .ub) :
    decodeRawPtrLoadValue mem bodyLocalDecls bodyLayouts ty bytes = .ub := by
  unfold decodeRawPtrLoadValue
  simp only [hVal]

/-- Direct lift of three-regime null handling (`rawPtrNullAccessStep?`) to `evalRawPtrLoadCall`:
- non-volatile null (any size, including ZST) -> `MirStepNode.fail .ub`,
- volatile non-ZST null -> `MirStepNode.unsupported`,
- volatile ZST null -> `writeRawPtrIntrinsicReturn ... zstVal`. -/
theorem evalRawPtrLoadCall_null_three_regime
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (srcVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (elemTy : RigidTy) (elemSize elemAlign : Nat)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some true)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hInh : isUninhabitedTy bodyLocalDecls bodyLayouts 8
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = false)
    (hLay : resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hIsize : Nat.ble elemSize (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true) :
    (isVolatile = false →
      evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [srcVal] locals' destination targetOpt = MirStepNode.fail .ub) ∧
    (isVolatile = true → Nat.beq elemSize 0 = false →
      evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [srcVal] locals' destination targetOpt = MirStepNode.unsupported) ∧
    (isVolatile = true → elemSize = 0 →
      ∀ zstVal,
        checkRawPtrAccessAligned s locals' bodyLocalDecls bodyLayouts srcVal
          (if requiresAlign then elemAlign else 1) false = .ok () →
        decodeRawPtrLoadValue s.memory bodyLocalDecls bodyLayouts
          (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) .nil = .ok zstVal →
        evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
          argOps [srcVal] locals' destination targetOpt =
          writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals' destination targetOpt zstVal) := by
  refine ⟨fun hNV => ?_, fun hV hNz => ?_, fun hV hZ zstVal hAl hDec => ?_⟩
  · subst hNV
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hInh, hLay, hIsize]
  · subst hV
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hNz, rawPtrNullAccessStep?]
  · subst hV; subst hZ
    cases requiresAlign <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
       unfold evalRawPtrLoadCall;
       simp only [hNull, hPt, hSized, hInh, hLay, hIsize,
         show Nat.beq 0 0 = true from rfl, Bool.not_true, hAl, hDec])

/-- Direct lift of null handling (`rawPtrNullAccessStep?`) to `evalRawPtrStoreCall` (for valid stored
values): non-volatile null -> `.fail .ub`; volatile non-ZST null -> `.unsupported`; volatile ZST null
-> `writeRawPtrIntrinsicReturn ... .unit`. -/
theorem evalRawPtrStoreCall_null_three_regime
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal storedVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (elemTy : RigidTy) (elemSize elemAlign : Nat) (encBytes : List AbstractByte)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some true)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hInh : isUninhabitedTy bodyLocalDecls bodyLayouts 8
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = false)
    (hLay : resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hIsize : Nat.ble elemSize (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true)
    (hEnc : encodeRawPtrStoreValue s.memory bodyLocalDecls bodyLayouts
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) elemSize storedVal = .ok encBytes) :
    (isVolatile = false →
      evalRawPtrStoreCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [dstVal, storedVal] locals' destination targetOpt = MirStepNode.fail .ub) ∧
    (isVolatile = true → Nat.beq elemSize 0 = false →
      evalRawPtrStoreCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [dstVal, storedVal] locals' destination targetOpt = MirStepNode.unsupported) ∧
    (isVolatile = true → elemSize = 0 →
      checkRawPtrAccessAligned s locals' bodyLocalDecls bodyLayouts dstVal
        (if requiresAlign then elemAlign else 1) false = .ok () →
      evalRawPtrStoreCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [dstVal, storedVal] locals' destination targetOpt =
        writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals' destination targetOpt .unit) := by
  refine ⟨fun hNV => ?_, fun hV hNz => ?_, fun hV hZ hAl => ?_⟩
  · subst hNV
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hEnc]
  · subst hV
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hEnc, hNz, rawPtrNullAccessStep?]
  · subst hV; subst hZ
    cases requiresAlign <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
       unfold evalRawPtrStoreCall;
       simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hEnc,
         show Nat.beq 0 0 = true from rfl, Bool.not_true, hAl])

/-- Direct P0-1 lift from `decodeRawPtrLoadValue = .ub` to `evalRawPtrLoadCall = MirStepNode.fail .ub`. -/
theorem evalRawPtrLoadCall_decode_ub
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (srcPtr : ProvenancePtr) (ptrBytes' : Nat)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (elemTy : RigidTy) (elemSize elemAlign : Nat)
    (borrows₁ : List BorrowEntry) (slice : List AbstractByte)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) (.ptr srcPtr ptrBytes') = .some false)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hInh : isUninhabitedTy bodyLocalDecls bodyLayouts 8
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = false)
    (hLay : resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hIsize : Nat.ble elemSize (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true)
    (hNz : Nat.beq elemSize 0 = false)
    (hAl : checkRawPtrAccessAligned s locals' bodyLocalDecls bodyLayouts (.ptr srcPtr ptrBytes')
      (if requiresAlign then elemAlign else 1) true = .ok ())
    (hInt : rawAccessIntAddr? s.memory (layoutPointerBytes bodyLayouts) (.ptr srcPtr ptrBytes') = .none)
    (hRead : readRawPtrEndpointBytes s locals' bodyLocalDecls bodyLayouts srcPtr elemSize =
      .ok (borrows₁, slice))
    (hDecUb : decodeRawPtrLoadValue s.memory bodyLocalDecls bodyLayouts
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) slice = .ub) :
    evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
      argOps [.ptr srcPtr ptrBytes'] locals' destination targetOpt = MirStepNode.fail .ub := by
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes bodyLayouts)
      (.ptr srcPtr ptrBytes') = .none := by
    unfold rawPtrIntAddrAccessStep?
    simp only [hInt]
  cases requiresAlign <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
     unfold evalRawPtrLoadCall;
     simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hNz, Bool.not_false,
       hAl, hIntStep, hRead, hDecUb])

/-- Direct lift of two-regime integer-address handling (`rawPtrIntAddrAccessStep?`) to
`evalRawPtrLoadCall` (volatile non-null aligned integer address -> `.unsupported`,
non-volatile with `exposedAllocIds = []` -> `.fail .ub`). -/
theorem evalRawPtrLoadCall_int_addr_two_regime
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (addr ptrBytes' : Nat)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (elemTy : RigidTy) (elemSize elemAlign : Nat)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) (.scalar ⟨addr, ptrBytes'⟩) = .some false)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hInh : isUninhabitedTy bodyLocalDecls bodyLayouts 8
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = false)
    (hLay : resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hIsize : Nat.ble elemSize (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true)
    (hNz : Nat.beq elemSize 0 = false)
    (hAl : checkRawPtrAccessAligned s locals' bodyLocalDecls bodyLayouts (.scalar ⟨addr, ptrBytes'⟩)
      (if requiresAlign then elemAlign else 1) true = .ok ())
    (hInt : rawAccessIntAddr? s.memory (layoutPointerBytes bodyLayouts) (.scalar ⟨addr, ptrBytes'⟩) = .some addr) :
    (isVolatile = true →
      evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [.scalar ⟨addr, ptrBytes'⟩] locals' destination targetOpt = MirStepNode.unsupported) ∧
    (isVolatile = false → s.memory.exposedAllocIds = .nil →
      evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [.scalar ⟨addr, ptrBytes'⟩] locals' destination targetOpt = MirStepNode.fail .ub) := by
  refine ⟨fun hV => ?_, fun hNV hExp => ?_⟩
  · subst hV
    cases requiresAlign <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
       unfold evalRawPtrLoadCall;
       simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hNz,
         Bool.not_false, hAl, rawPtrIntAddrAccessStep?, hInt])
  · subst hNV
    cases requiresAlign <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
       unfold evalRawPtrLoadCall;
       simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hNz,
         Bool.not_false, hAl, rawPtrIntAddrAccessStep?, hInt, hExp])

/-- V06 fieldless enum encoding (`encodeFieldlessEnumValue?`): given an explicit consistent
discriminant table `l.variantDiscriminants` mapping variant `varIdx` to an in-range 1-byte
`tagBits` at offset `0`, encoding `.aggregate varIdx []` emits `[.init (UInt8.ofNat tagBits) none]`. -/
theorem encodeFieldlessEnumValue_explicit_u8
    (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind) (vr : WrappingRange)
    (tagField : Nat) (variantShapes : List FieldsShape) (d : Nat) (ds : List Nat)
    (varIdx tagBits : Nat)
    (hVars : l.variants = .multiple (.initialized pk vr) tagField variantShapes)
    (hDiscrs : l.variantDiscriminants = d :: ds)
    (hFieldless : allVariantShapesFieldless variantShapes = true)
    (hLenDiscrs : Nat.beq (length (d :: ds)) (length variantShapes) = true)
    (hTagOffSz : multiVariantTagOffAndSz? layouts l (.initialized pk vr) tagField = .some (0, 1))
    (hLt : Nat.blt varIdx (length variantShapes) = true)
    (hTag : fieldlessEnumTagBits? (.initialized pk vr) 1 (d :: ds) varIdx = .some tagBits)
    (hSize1 : l.size.bytes = 1) :
    encodeFieldlessEnumValue? layouts l (.aggregate varIdx .nil) =
      .some [.init (UInt8.ofNat tagBits) none] := by
  unfold encodeFieldlessEnumValue?
  rw [hVars, hDiscrs]
  simp only [hFieldless, hLenDiscrs, Bool.and_self, hTagOffSz, hLt, hTag, hSize1]
  rfl

/-! ### 1.4 Live `static mut .global` & Immutable `static` Write-UB (P0-2) -/

/-- An immutable global endpoint is never writable (`rawPtrEndpointWritable = false`). -/
theorem rawPtrEndpointWritable_immutable_global
    (ep : ResolvedMemEndpoint) (g : CapturedAllocation)
    (hG : ep.globalAlloc? = .some g) (hMut : g.mutability = .not) :
    rawPtrEndpointWritable ep = false := by
  unfold rawPtrEndpointWritable
  simp only [hG, hMut]

/-- Writing non-empty bytes through a raw pointer to an immutable `static` faults `.ub`. -/
theorem writeRawPtrEndpointBytes_immutable_global_ub
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (p : ProvenancePtr) (newBytes : List AbstractByte)
    (ep : ResolvedMemEndpoint) (g : CapturedAllocation)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts p = .ok ep)
    (hChk : endpointAccessCheck ep (length newBytes) = .ok ())
    (hG : ep.globalAlloc? = .some g) (hMut : g.mutability = .not) :
    writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts p newBytes = .ub := by
  unfold writeRawPtrEndpointBytes
  simp only [hRes, hChk, rawPtrEndpointWritable_immutable_global ep g hG hMut]

/-- `commitRootAbstractBytes` rejects an immutable global with `.ub`. -/
theorem commitRootAbstractBytes_immutable_global_ub
    (mem : Memory) (locals : List LocalSlot) (ep : ResolvedMemEndpoint)
    (g : CapturedAllocation) (newRootBytes : List AbstractByte)
    (hLen : Nat.beq (length newRootBytes) ep.allocSize = true)
    (hG : ep.globalAlloc? = .some g) (hMut : g.mutability = .not) :
    commitRootAbstractBytes mem locals ep newRootBytes = .ub := by
  unfold commitRootAbstractBytes
  simp only [hLen, hG, hMut]

/-- `writeRawPtrIntrinsicReturn` on a `.deref` return destination targeting a global:
- non-zero-sized immutable `static` -> `.fail .ub`
- zero-sized immutable `static` -> `.unsupported` (no false `.ub`)
- mutable `static mut` -> `.unsupported` (no false `.ub`). -/
theorem writeRawPtrIntrinsicReturn_global_deref_imm_nonzero_ub
    (s : MachineState) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (locals' : List LocalSlot) (locIdx : Nat) (restProj : List ProjectionElem)
    (targetBb : BasicBlockIdx) (retVal ptrOrFatVal : Value) (p : ProvenancePtr)
    (gAlloc : CapturedAllocation) (destTy : Ty) (sz : Nat)
    (hGet : get? locals' locIdx = .some (.init ptrOrFatVal))
    (hPtr : extractDerefPtrVal? ptrOrFatVal = .some p)
    (hNoBor : lookupBorrow s.memory.borrows p.tag = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals p.allocId = .some gAlloc)
    (hImm : gAlloc.mutability = .not)
    (hTy : placeTyResolved bodyLocalDecls bodyLayouts { local_ := locIdx, projection := .deref :: restProj } = .some destTy)
    (hSz : exactTyByteSize? bodyLocalDecls bodyLayouts destTy = .some sz)
    (hPos : Nat.blt 0 sz = true) :
    writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals'
      { local_ := locIdx, projection := .deref :: restProj } (.some targetBb) retVal =
      MirStepNode.fail .ub := by
  unfold writeRawPtrIntrinsicReturn
  simp only [hGet, hPtr, hNoBor, hGlob, hImm, hTy, hSz, hPos]

theorem writeRawPtrIntrinsicReturn_global_deref_imm_zst_unsupported
    (s : MachineState) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (locals' : List LocalSlot) (locIdx : Nat) (restProj : List ProjectionElem)
    (targetBb : BasicBlockIdx) (retVal ptrOrFatVal : Value) (p : ProvenancePtr)
    (gAlloc : CapturedAllocation) (destTy : Ty)
    (hGet : get? locals' locIdx = .some (.init ptrOrFatVal))
    (hPtr : extractDerefPtrVal? ptrOrFatVal = .some p)
    (hNoBor : lookupBorrow s.memory.borrows p.tag = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals p.allocId = .some gAlloc)
    (hImm : gAlloc.mutability = .not)
    (hTy : placeTyResolved bodyLocalDecls bodyLayouts { local_ := locIdx, projection := .deref :: restProj } = .some destTy)
    (hSz : exactTyByteSize? bodyLocalDecls bodyLayouts destTy = .some 0) :
    writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals'
      { local_ := locIdx, projection := .deref :: restProj } (.some targetBb) retVal =
      MirStepNode.unsupported := by
  unfold writeRawPtrIntrinsicReturn
  simp only [hGet, hPtr, hNoBor, hGlob, hImm, hTy, hSz]
  rfl

theorem writeRawPtrIntrinsicReturn_global_deref_mut_unsupported
    (s : MachineState) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (locals' : List LocalSlot) (locIdx : Nat) (restProj : List ProjectionElem)
    (targetBb : BasicBlockIdx) (retVal ptrOrFatVal : Value) (p : ProvenancePtr)
    (gAlloc : CapturedAllocation)
    (hGet : get? locals' locIdx = .some (.init ptrOrFatVal))
    (hPtr : extractDerefPtrVal? ptrOrFatVal = .some p)
    (hNoBor : lookupBorrow s.memory.borrows p.tag = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals p.allocId = .some gAlloc)
    (hMut : gAlloc.mutability = .mut) :
    writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals'
      { local_ := locIdx, projection := .deref :: restProj } (.some targetBb) retVal =
      MirStepNode.unsupported := by
  unfold writeRawPtrIntrinsicReturn
  simp only [hGet, hPtr, hNoBor, hGlob, hMut]

/-! ### 1.5 Alignment, Null Guards, `isize::MAX`, Tree Borrows, Overlap & Two-Regime MMIO (P1-1..P1-4) -/

/-- Non-volatile null raw-pointer load/store is ALWAYS `.ub` (even for ZSTs). -/
theorem rawPtrNullAccessStep_nonvolatile_null_ub (isZeroSized : Bool) :
    rawPtrNullAccessStep? false isZeroSized true = .some (MirStepNode.fail .ub) := rfl

/-- Volatile ZST null access continues (`.none`), whereas volatile non-ZST null fails closed
`.unsupported` (target-defined MMIO address 0). -/
theorem rawPtrNullAccessStep_volatile_zst_null :
    rawPtrNullAccessStep? true true true = .none := rfl

theorem rawPtrNullAccessStep_volatile_nonzero_null :
    rawPtrNullAccessStep? true false true = .some MirStepNode.unsupported := rfl

/-- Two-regime `rawPtrIntAddrAccessStep?`:
- volatile provenance-free integer address -> `.unsupported` (MMIO outside Rust allocations),
- non-volatile with no exposed provenance -> `.fail .ub`,
- non-volatile after provenance exposure -> `.unsupported`. -/
theorem rawPtrIntAddrAccessStep_volatile_unsupported
    (mem : Memory) (ptrBytes : Nat) (ptrVal : Value) (addr : Nat)
    (hInt : rawAccessIntAddr? mem ptrBytes ptrVal = .some addr) :
    rawPtrIntAddrAccessStep? true mem ptrBytes ptrVal = .some MirStepNode.unsupported := by
  unfold rawPtrIntAddrAccessStep?
  simp only [hInt]

theorem rawPtrIntAddrAccessStep_nonvolatile_unexposed_ub
    (mem : Memory) (ptrBytes : Nat) (ptrVal : Value) (addr : Nat)
    (hInt : rawAccessIntAddr? mem ptrBytes ptrVal = .some addr)
    (hExp : mem.exposedAllocIds = .nil) :
    rawPtrIntAddrAccessStep? false mem ptrBytes ptrVal = .some (MirStepNode.fail .ub) := by
  unfold rawPtrIntAddrAccessStep?
  simp only [hInt, hExp]

theorem rawPtrIntAddrAccessStep_nonvolatile_exposed_unsupported
    (mem : Memory) (ptrBytes : Nat) (ptrVal : Value) (addr head : Nat) (tail : List Nat)
    (hInt : rawAccessIntAddr? mem ptrBytes ptrVal = .some addr)
    (hExp : mem.exposedAllocIds = head :: tail) :
    rawPtrIntAddrAccessStep? false mem ptrBytes ptrVal = .some MirStepNode.unsupported := by
  unfold rawPtrIntAddrAccessStep?
  simp only [hInt, hExp]

/-- `checkKnownAllocAlign` weak-aligned allocation soundness: when `0 < allocAlign < reqAlign`
and `effOff % allocAlign = 0`, returns `.unsupported` (never false `.ub`); when
`effOff % allocAlign ≠ 0`, returns `.ub` (definitely misaligned in every runtime placement). -/
theorem checkKnownAllocAlign_weak_indeterminate
    (allocAlign effOff reqAlign : Nat)
    (hPos : Nat.blt 0 allocAlign = true)
    (hWeak : Nat.ble reqAlign allocAlign = false)
    (hMod : Nat.beq (Nat.mod effOff allocAlign) 0 = true) :
    checkKnownAllocAlign allocAlign effOff reqAlign = .unsupported := by
  unfold checkKnownAllocAlign
  simp only [hPos, hWeak, hMod]

theorem checkKnownAllocAlign_weak_definitely_misaligned
    (allocAlign effOff reqAlign : Nat)
    (hPos : Nat.blt 0 allocAlign = true)
    (hWeak : Nat.ble reqAlign allocAlign = false)
    (hMod : Nat.beq (Nat.mod effOff allocAlign) 0 = false) :
    checkKnownAllocAlign allocAlign effOff reqAlign = .ub := by
  unfold checkKnownAllocAlign
  simp only [hPos, hWeak, hMod]

/-- `volatile_set_memory` on a null destination ALWAYS faults `.ub`, even when `count = 0` or ZST. -/
theorem evalVolatileSetMemoryCall_null_ub
    (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal byteVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some true) :
    evalVolatileSetMemoryCall s target bodyLocalDecls bodyLayouts
      argOps [dstVal, byteVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalVolatileSetMemoryCall
  simp only [hNull]
  cases decodeVolatileSetByte? byteVal <;> cases decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal <;> rfl

/-- `volatile_copy_memory` / `volatile_copy_nonoverlapping_memory`: `count * elemSize > isize::MAX`
ALWAYS faults `.ub` (on both 64-bit and 32-bit `pointerBits`). -/
theorem evalVolatileCopyCall_isize_overflow_ub
    (nonOverlapping : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal srcVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (dstNull srcNull : Bool) (count elemSize elemAlign : Nat) (elemTy : RigidTy)
    (hDstNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some dstNull)
    (hSrcNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some srcNull)
    (hCount : decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal = .ok count)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hLay :
      resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hNonZeroElem : Nat.beq elemSize 0 = false)
    (hOvf :
      Nat.ble (Nat.mul count elemSize)
        (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = false) :
    evalVolatileCopyCall nonOverlapping s target bodyLocalDecls bodyLayouts
      argOps [dstVal, srcVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalVolatileCopyCall
  simp only [hDstNull, hSrcNull, hCount, hPt, hSized, hLay, hNonZeroElem, hOvf]

/-- `volatile_copy_memory` / `volatile_copy_nonoverlapping_memory`: any non-zero byte copy with
null `dst` or null `src` ALWAYS faults `.ub` (independent of `exposedAllocIds`). -/
theorem evalVolatileCopyCall_nonzero_null_ub
    (nonOverlapping : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal srcVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (dstNull srcNull : Bool) (count elemSize elemAlign : Nat) (elemTy : RigidTy)
    (hDstNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some dstNull)
    (hSrcNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some srcNull)
    (hCount : decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal = .ok count)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hLay :
      resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hNonZeroElem : Nat.beq elemSize 0 = false)
    (hInBounds :
      Nat.ble (Nat.mul count elemSize)
        (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true)
    (hNonZeroBytes : Nat.beq (Nat.mul count elemSize) 0 = false)
    (hEitherNull : Bool.or dstNull srcNull = true) :
    evalVolatileCopyCall nonOverlapping s target bodyLocalDecls bodyLayouts
      argOps [dstVal, srcVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalVolatileCopyCall
  simp only [hDstNull, hSrcNull, hCount, hPt, hSized, hLay, hNonZeroElem, hInBounds,
    hNonZeroBytes, Bool.not_false, hEitherNull, Bool.and_self]

/-- `volatile_copy_memory` / `volatile_copy_nonoverlapping_memory`: even when `count = 0`,
misalignment of `dst` or `src` (`checkRawPtrAccessPairAligned = .ub`) ALWAYS faults `.ub`. -/
theorem evalVolatileCopyCall_zero_count_misaligned_ub
    (nonOverlapping : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal srcVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (dstNull srcNull : Bool) (elemSize elemAlign : Nat) (elemTy : RigidTy)
    (hDstNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some dstNull)
    (hSrcNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some srcNull)
    (hCount : decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal = .ok 0)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hLay :
      resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hNonZeroElem : Nat.beq elemSize 0 = false)
    (hMis :
      checkRawPtrAccessPairAligned s locals' bodyLocalDecls bodyLayouts dstVal srcVal elemAlign false = .ub) :
    evalVolatileCopyCall nonOverlapping s target bodyLocalDecls bodyLayouts
      argOps [dstVal, srcVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  have hmul : Nat.mul 0 elemSize = 0 := Nat.zero_mul elemSize
  have hle0 :
      Nat.ble 0 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true := rfl
  have hbeq0 : Nat.beq 0 0 = true := rfl
  unfold evalVolatileCopyCall
  simp only [hDstNull, hSrcNull, hCount, hPt, hSized, hLay, hNonZeroElem, hmul, hle0, hbeq0,
    Bool.not_true, Bool.false_and, hMis]

/-- `volatile_set_memory`: `count * elemSize > isize::MAX` ALWAYS faults `.ub`. -/
theorem evalVolatileSetMemoryCall_isize_overflow_ub
    (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal byteVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (byteValNat count elemSize elemAlign : Nat) (elemTy : RigidTy)
    (hDstNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some false)
    (hByte : decodeVolatileSetByte? byteVal = .ok byteValNat)
    (hCount : decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal = .ok count)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hLay :
      resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hNonZeroElem : Nat.beq elemSize 0 = false)
    (hOvf :
      Nat.ble (Nat.mul count elemSize)
        (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = false) :
    evalVolatileSetMemoryCall s target bodyLocalDecls bodyLayouts
      argOps [dstVal, byteVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalVolatileSetMemoryCall
  simp only [hDstNull, hByte, hCount, hPt, hSized, hLay, hNonZeroElem, hOvf]

/-- `volatile_copy_memory` (`nonOverlapping = false`) NEVER rejects overlapping ranges in
`volatileCopyDisjointCheck`, while `volatile_copy_nonoverlapping_memory` (`nonOverlapping = true`)
faults `.ub` when both endpoints resolve to the same allocation with overlapping ranges. -/
theorem volatileCopyDisjointCheck_overlap_allowed
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (dstPtr srcPtr : ProvenancePtr) (byteCount : Nat) :
    volatileCopyDisjointCheck false s locals bodyLocalDecls bodyLayouts dstPtr srcPtr byteCount =
      .ok () := rfl

theorem volatileCopyDisjointCheck_overlap_ub
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (dstPtr srcPtr : ProvenancePtr) (byteCount : Nat)
    (srcEp dstEp : ResolvedMemEndpoint)
    (hSrc : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts srcPtr = .ok srcEp)
    (hDst : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts dstPtr = .ok dstEp)
    (hSame : AllocKey.beq srcEp.allocKey dstEp.allocKey = true)
    (hOvl : rangesDisjoint srcEp.effOff byteCount dstEp.effOff byteCount = false) :
    volatileCopyDisjointCheck true s locals bodyLocalDecls bodyLayouts dstPtr srcPtr byteCount =
      .ub := by
  unfold volatileCopyDisjointCheck
  simp only [hSrc, hDst, hSame, hOvl]
  rfl

/-- Tree Borrows read / write rejection lifts directly to `readRawPtrEndpointBytes` /
`writeRawPtrEndpointBytes` -> `.ub`. -/
theorem readRawPtrEndpointBytes_tb_ub
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (p : ProvenancePtr) (accessLen : Nat)
    (ep : ResolvedMemEndpoint)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts p = .ok ep)
    (hChk : endpointAccessCheck ep accessLen = .ok ())
    (hTb : endpointBorrowsAfterRead s.memory ep accessLen = .none) :
    readRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts p accessLen = .ub := by
  unfold readRawPtrEndpointBytes
  simp only [hRes, hChk, hTb]

theorem writeRawPtrEndpointBytes_tb_ub
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (p : ProvenancePtr) (newBytes : List AbstractByte)
    (ep : ResolvedMemEndpoint)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts p = .ok ep)
    (hChk : endpointAccessCheck ep (length newBytes) = .ok ())
    (hWr : rawPtrEndpointWritable ep = true)
    (hTb : endpointBorrowsAfterWrite s.memory ep (length newBytes) = .none) :
    writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts p newBytes = .ub := by
  unfold writeRawPtrEndpointBytes
  simp only [hRes, hChk, hWr, hTb]

/-- `divergingCallReturnStep` turns any normal step into `.fail .ub` and preserves `.fail fk`. -/
theorem divergingCallReturnStep_step_ub (s' : MachineState) :
    divergingCallReturnStep (MirStepNode.step s') = MirStepNode.fail .ub := rfl

theorem divergingCallReturnStep_fail_preserved (fk : FailureKind) :
    divergingCallReturnStep (MirStepNode.fail fk) = MirStepNode.fail fk := rfl

/-- `normalizeRawPtrLoadedValue?` guarantees its output never satisfies `valueContainsUninit`
(preventing false `.ub` on subsequent copies/returns of `MaybeUninit<T>`). -/
theorem normalizeRawPtrLoadedValue_no_uninit
    (layouts : LayoutTable) (ty : Ty) (bytes : List AbstractByte) (v v' : Value)
    (h : normalizeRawPtrLoadedValue? layouts ty bytes v = .some v') :
    valueContainsUninit v' = false := by
  unfold normalizeRawPtrLoadedValue? at h
  cases hv : valueContainsUninit v with
  | false =>
    simp only [hv] at h
    cases h
    exact hv
  | true =>
    simp only [hv] at h
    cases hdec : decodeValueFromBytes defaultCodecFuel layouts ty bytes with
    | none =>
      simp only [hdec] at h
      cases h
    | some v0 =>
      simp only [hdec] at h
      cases hu0 : valueContainsUninit v0 with
      | false =>
        simp only [hu0] at h
        cases h
        exact hu0
      | true =>
        simp only [hu0] at h
        cases h

/-! ### 1.6 Concrete Non-Vacuity Fixtures & Instantiation Witnesses (`V06`) -/

def lay (sz al : Nat) (repr : BackendRepr) (f : FieldsShape)
    (vars : VariantsShape := .single 0) (uninh : Bool := false)
    (fl : List Nat := []) (discrs : List Nat := []) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨al⟩, backendRepr := repr, fields := f, variants := vars,
    isUninhabited := uninh, fieldLayouts := fl, variantDiscriminants := discrs }

def wLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true, entries :=
    [ lay 0 1 .memory (.arbitrary [] [])                                                 -- 0: ()
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive                -- 1: u8
    , lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive        -- 2: u32
    , lay 0 1 .memory (.arbitrary [] []) .empty true                                     -- 3: Empty / !
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false [] [0, 2]                                                                  -- 4: Sparse { A=0, B=2 }
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false [] [0, 1]                                                                  -- 5: Option<bool>
    , lay 4 4 (.scalar (.union (.int 32 false))) (.union 1)                              -- 6: MaybeUninit<u32>
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [2]                                                            -- 7: *mut u32
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [3]                                                            -- 8: *mut Empty
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [4]                                                            -- 9: *mut Sparse
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [6]                                                            -- 10: *mut MaybeUninit<u32>
    , lay 8 1 .memory (.array ⟨1⟩ 8) (.single 0) false [1]                               -- 11: [u8; 8]
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [0]                                                            -- 12: *mut ()
    , lay 8 8 (.scalar (.initialized (.int 64 false) ⟨0, 2 ^ 64 - 1⟩)) .primitive        -- 13: usize
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [1]                                                            -- 14: *mut u8
    ] }

def wMutGlobal (aid : Nat) (bs : List (Option UInt8)) (al : Nat := 4) : CapturedAllocation :=
  { allocId := aid, bytes := bs, relocations := [], align := ⟨al⟩, mutability := .mut }

def wImmGlobal (aid : Nat) (bs : List (Option UInt8)) (al : Nat := 4) : CapturedAllocation :=
  { allocId := aid, bytes := bs, relocations := [], align := ⟨al⟩, mutability := .not }

def wDecl (k : RigidTy) (lIdx : Nat) : LocalDecl :=
  { mutability := .mut, ty := { kind := k, layoutIdx := lIdx }, debugName := none }

def wUnitFnAbi : FnAbi :=
  { args := [], ret := { layout := lay 0 1 .memory (.arbitrary [] []), mode := .ignore },
    conv := .rust, canUnwind := true }

def wBody : CapturedMir :=
  { defPath := "vb::witness",
    phase := .runtimePostCleanup,
    role := .subject,
    argCount := 1,
    localDecls :=
      [ wDecl (.uint .u32) 2,
        wDecl (.rawPtr .mut (.uint .u32)) 7,
        wDecl (.rawPtr .mut (.adt "vb::Empty" [])) 8,
        wDecl (.rawPtr .mut (.adt "vb::Sparse" [])) 9,
        wDecl (.rawPtr .mut (.adt "vb::MaybeUninitU32" [])) 10,
        wDecl (.tuple []) 0,
        wDecl (.array (.uint .u8) 8) 11,
        wDecl (.rawPtr .mut (.uint .u32)) 7,
        wDecl (.rawPtr .mut (.tuple [])) 12,
        wDecl (.adt "vb::Sparse" []) 4,
        wDecl (.rawPtr .mut .never) 8,
        wDecl (.adt "vb::MaybeUninitU32" []) 6 ],
    basicBlocks := [],
    fnAbi := wUnitFnAbi,
    layouts := wLayouts,
    allocations :=
      [ wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
        wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
        wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 1,
        wMutGlobal 103 [some 1, some 2] 1,
        wMutGlobal 104 [some 0x42, none, none, none] 4,
        wMutGlobal 105 [some 0, some 0, some 0, some 0] 4 ] }

def wState : MachineState :=
  { frame :=
      { blockIdx := 0, stmtIdx := 0,
        locals :=
          [ .uninit,
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨103, 0⟩ 8),
            .init (.ptr ⟨104, 0⟩ 8),
            .uninit,
            .init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
                                 .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]),
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨101, 0⟩ 8),
            .uninit,
            .init (.ptr ⟨100, 0⟩ 8),
            .uninit ] },
    memory :=
      { emptyMemory with
        globals := wBody.allocations,
        borrows :=
          [ { tag := 1, targetLocal := 6, targetProjection := [], perm := .disabled,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 2, targetLocal := 6, targetProjection := [], perm := .frozen,
              rangeOffset := 0, rangeLen := 8, protector := .some 9,
              targetFrameDepth := 0, allocDead := false },
            { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
        activeProtectors := [9] } }

/-- Non-vacuity witness for `evalTerminator_direct_volatile_intrinsic` and P0-2 live `static mut`:
`volatile_store::<u32>(G100, 0x42)` updates live `memory.globals`, and a subsequent
`volatile_load::<u32>(G100)` returns `0x42` (NOT initializer `0x00`). -/
theorem witness_static_mut_volatile_store_then_load :
    ∃ s1 s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.copy { local_ := 1, projection := [] },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.copy { local_ := 1, projection := [] }]
            { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩)) := by
  refine ⟨_, _, rfl, rfl, rfl⟩

/-- Direct non-vacuity instantiation of `evalTerminator_direct_volatile_intrinsic` (both returning
`targetOpt = .some 1` AND diverging `targetOpt = .none` -> `.fail .ub`),
`evalTerminator_unlinked_ptr_access`, and `evalTerminator_linked_callee_precedence`, pinning
concrete post-states and loaded return values. -/
theorem witness_dispatch_theorems_non_vacuity :
    (∃ s1,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.copy { local_ := 1, projection := [] }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      get? s1.frame.locals 0 = .some (.init (.scalar ⟨0, 4⟩))) ∧
    (∃ s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.copy { local_ := 1, projection := [] }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0, 4⟩))) ∧
    (evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.copy { local_ := 1, projection := [] }]
          { local_ := 0, projection := [] } .none .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub) ∧
    (∃ sNext,
      let calleeBody : CapturedMir := { wBody with defPath := "core::ptr::read_unaligned" }
      let sLinked : MachineState := { wState with memory := { wState.memory with callees := [calleeBody] } }
      evalTerminator sLinked
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [])
            [.copy { local_ := 1, projection := [] }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step sNext) := by
  have h1 := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load"
      [.uint .u32] [.copy { local_ := 1, projection := [] }]
      { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals .volatileLoad _
      rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
  have h2 := evalTerminator_unlinked_ptr_access wState "core::ptr::read_unaligned"
      [.uint .u32] [.copy { local_ := 1, projection := [] }]
      { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals _
      rfl rfl rfl rfl rfl rfl rfl rfl
  have hDiv := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load"
      [.uint .u32] [.copy { local_ := 1, projection := [] }]
      { local_ := 0, projection := [] } .none .continue_ "" (.some wBody)
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals .volatileLoad _
      rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
  have hLinked := evalTerminator_linked_callee_precedence
      { wState with memory := { wState.memory with callees := [{ wBody with defPath := "core::ptr::read_unaligned" }] } }
      "core::ptr::read_unaligned" [] [.copy { local_ := 1, projection := [] }]
      { local_ := 0, projection := [] } 1 .continue_ "" wBody
      { wBody with defPath := "core::ptr::read_unaligned" }
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals rfl rfl
  refine ⟨?c1, ?c2, ?c3, ⟨_, hLinked⟩⟩
  case c1 =>
    rw [h1]
    refine ⟨?s1, ?hs1, ?hl1⟩
    case hs1 => rfl
    case hl1 => rfl
  case c2 =>
    rw [h2]
    refine ⟨?s2, ?hs2, ?hl2⟩
    case hs2 => rfl
    case hl2 => rfl
  case c3 =>
    rw [hDiv]
    rfl

/-- Non-vacuity witness for uninhabited load/store UB at BOTH `evalTerminator` AND evaluator /
`validateTypedBytes` levels (`volatile_load::<Empty>` / `volatile_store::<Empty>` through `_2 : *mut Empty`,
and `volatile_load::<!>` through `_10 : *mut !`). -/
theorem witness_uninhabited_non_vacuity :
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.adt "vb::Empty" []])
          [.copy { local_ := 2, projection := [] }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.adt "vb::Empty" []])
          [.copy { local_ := 2, projection := [] },
           .constant { ty := { kind := .adt "vb::Empty" [], layoutIdx := 3 }, val := .zeroSized }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.never])
          [.copy { local_ := 10, projection := [] }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    evalRawPtrLoadCall true true wState (directTarget "core::intrinsics::volatile_load" [.never])
      wBody.localDecls wLayouts [.copy { local_ := 10, projection := [] }]
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals
      { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalRawPtrStoreCall true true wState (directTarget "core::intrinsics::volatile_store" [.adt "vb::Empty" []])
      wBody.localDecls wLayouts [.copy { local_ := 2, projection := [] }]
      [.ptr ⟨100, 0⟩ 8, .unit] wState.frame.locals
      { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    validateTypedBytes wState.memory wBody.localDecls wLayouts 16 { kind := .never, layoutIdx := 3 } [] = .ub ∧
    validateTypedBytesForLayoutIdx wState.memory wLayouts 16 3 [] = .ub ∧
    validateTypedBytesForLayoutIdx wState.memory
      { wLayouts with entries := [lay 0 1 .memory (.arbitrary [] []) .empty false] } 16 0 [] = .ub := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact evalRawPtrLoadCall_uninhabited_ub true true wState
      (directTarget "core::intrinsics::volatile_load" [.never])
      wBody.localDecls wLayouts [.copy { local_ := 10, projection := [] }]
      (.ptr ⟨100, 0⟩ 8) wState.frame.locals
      { local_ := 5, projection := [] } (.some 1) false .never rfl rfl rfl rfl
  · exact evalRawPtrStoreCall_uninhabited_ub true true wState
      (directTarget "core::intrinsics::volatile_store" [.adt "vb::Empty" []])
      wBody.localDecls wLayouts [.copy { local_ := 2, projection := [] }]
      (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals
      { local_ := 5, projection := [] } (.some 1) false (.adt "vb::Empty" []) rfl rfl rfl rfl
  · exact validateTypedBytes_never_ub wState.memory wBody.localDecls wLayouts 15
      { kind := .never, layoutIdx := 3 } [] rfl rfl
  · exact validateTypedBytesForLayoutIdx_uninhabited_ub wState.memory wLayouts 15 3
      (lay 0 1 .memory (.arbitrary [] []) .empty true) [] rfl rfl rfl rfl
  · exact validateTypedBytesForLayoutIdx_empty_variants_ub wState.memory
      { wLayouts with entries := [lay 0 1 .memory (.arbitrary [] []) .empty false] } 15 0
      (lay 0 1 .memory (.arbitrary [] []) .empty false) [] rfl rfl rfl rfl rfl rfl

/-- Non-vacuity witness for P0-1 (`VariantsShape.multiple` invalid-tag `.ub`, fieldless gap `.ub`
lifted end-to-end from `validateMultiVariantTagBytes` -> `validateTypedBytes` ->
`decodeRawPtrLoadValue` -> `evalRawPtrLoadCall` -> `evalTerminator`, valid fieldless `Sparse::B`
(`G103+1`, byte `2`) control stepping to `.aggregate 1 []`, fieldless valid decode & encode,
payloaded fail-closed `.unsupported`, and `validateMultiVariantValue`). -/
theorem witness_multi_variant_non_vacuity :
    let lSparse := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
      false [] [0, 2]
    let lOptBool := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
      false [] [0, 1]
    validateMultiVariantTagBytes wState.memory wLayouts lOptBool (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init 3 none] = .ub ∧
    validateMultiVariantTagBytes wState.memory wLayouts lOptBool (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init 1 none] = .unsupported ∧
    validateMultiVariantTagBytes wState.memory wLayouts lSparse (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 1 none] = .ub ∧
    decodeRawPtrLoadValue wState.memory wBody.localDecls wLayouts
      { kind := .adt "vb::Sparse" [], layoutIdx := 4 } [.init 1 none] = .ub ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::ptr::read_unaligned" [.adt "vb::Sparse" []])
          [.copy { local_ := 3, projection := [] }]
          { local_ := 9, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ s1,
      evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [.adt "vb::Sparse" []])
            [.constant { ty := { kind := .rawPtr .not (.adt "vb::Sparse" []), layoutIdx := 9 },
                         val := .scalar (.ptr ⟨103, 1⟩ 8) }]
            { local_ := 9, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      get? s1.frame.locals 9 = .some (.init (.aggregate 1 .nil))) ∧
    (validateMultiVariantTagBytes wState.memory wLayouts lSparse (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 2 none] = .valid ∧
     decodeFieldlessEnumBytes? wLayouts lSparse [.init 2 none] = .some (.aggregate 1 .nil)) ∧
    decodeRawPtrLoadValue wState.memory wBody.localDecls wLayouts
      { kind := .adt "vb::Sparse" [], layoutIdx := 4 } [.init 2 none] = .ok (.aggregate 1 .nil) ∧
    encodeFieldlessEnumValue? wLayouts lSparse (.aggregate 1 .nil) = .some [.init 2 none] ∧
    validateMultiVariantValue wLayouts lOptBool (.initialized (.int 8 false) ⟨0, 2⟩)
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] (.aggregate 2 .nil) = .ub ∧
    validateMultiVariantValue wLayouts lOptBool (.initialized (.int 8 false) ⟨0, 2⟩)
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] (.aggregate 1 [.scalar ⟨1, 1⟩]) = .unsupported := by
  dsimp only
  have hTagGap : validateMultiVariantTagBytes wState.memory wLayouts
      (lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false [] [0, 2])
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []] [.init 1 none] = .ub :=
    validateMultiVariantTagBytes_fieldless_gap_ub wState.memory wLayouts _ (.int 8 false) ⟨0, 2⟩ 0
      [.arbitrary [] [], .arbitrary [] []] [.init 1 none] [.init 1 none] 0 1 ⟨1, 1⟩ none
      rfl rfl rfl rfl rfl rfl
  have hValGap : validateTypedBytes wState.memory wBody.localDecls wLayouts defaultCodecFuel
      { kind := .adt "vb::Sparse" [], layoutIdx := 4 } [.init 1 none] = .ub :=
    validateMultiVariantTagBytes_to_validateTypedBytes_ub wState.memory wBody.localDecls wLayouts
      15 "vb::Sparse" [] 4 _ (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 1 none]
      rfl rfl rfl rfl rfl rfl rfl hTagGap
  have hDecGap : decodeRawPtrLoadValue wState.memory wBody.localDecls wLayouts
      { kind := .adt "vb::Sparse" [], layoutIdx := 4 } [.init 1 none] = .ub :=
    decodeRawPtrLoadValue_validate_ub wState.memory wBody.localDecls wLayouts
      { kind := .adt "vb::Sparse" [], layoutIdx := 4 } [.init 1 none] hValGap
  have hTermGap : evalTerminator wState
      { kind := .call (fnItemOp "core::ptr::read_unaligned" [.adt "vb::Sparse" []])
          [.copy { local_ := 3, projection := [] }]
          { local_ := 9, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub := by
    have hUnl := evalTerminator_unlinked_ptr_access wState "core::ptr::read_unaligned"
      [.adt "vb::Sparse" []] [.copy { local_ := 3, projection := [] }]
      { local_ := 9, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.ptr ⟨103, 0⟩ 8] wState.frame.locals _ rfl rfl rfl rfl rfl rfl rfl rfl
    rw [hUnl]
    exact evalRawPtrLoadCall_decode_ub false false wState
      (directTarget "core::ptr::read_unaligned" [.adt "vb::Sparse" []])
      wBody.localDecls wLayouts [.copy { local_ := 3, projection := [] }] ⟨103, 0⟩ 8
      wState.frame.locals { local_ := 9, projection := [] } (.some 1)
      (.adt "vb::Sparse" []) 1 1 wState.memory.borrows [.init 1 none]
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hDecGap
  refine ⟨?_, ?_, hTagGap, hDecGap, hTermGap, ⟨_, rfl, rfl⟩, ?_, rfl, ?_, ?_, ?_⟩
  · exact validateMultiVariantTagBytes_invalid_tag_ub wState.memory wLayouts _ (.int 8 false) ⟨0, 2⟩ 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init 3 none] [.init 3 none] 0 1 rfl rfl
  · exact validateMultiVariantTagBytes_payload_unsupported wState.memory wLayouts _ (.int 8 false) ⟨0, 2⟩ 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init 1 none] [.init 1 none] 0 1 rfl rfl rfl
  · exact validateMultiVariantTagBytes_fieldless_valid_and_decode wState.memory wLayouts _ (.int 8 false) ⟨0, 2⟩ 0
      [.arbitrary [] [], .arbitrary [] []] [.init 2 none] [.init 2 none] 0 1 1 ⟨2, 1⟩ none
      rfl rfl rfl rfl rfl rfl rfl rfl
  · exact encodeFieldlessEnumValue_explicit_u8 wLayouts _ (.int 8 false) ⟨0, 2⟩ 0
      [.arbitrary [] [], .arbitrary [] []] 0 [2] 1 2 rfl rfl rfl rfl rfl rfl rfl rfl
  · exact validateMultiVariantValue_oob_ub wLayouts _ _ [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] 2 .nil rfl
  · exact validateMultiVariantValue_payload_unsupported wLayouts _ _
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] 1 [.scalar ⟨1, 1⟩] [⟨0⟩] [0] rfl rfl rfl rfl

/-- Non-vacuity witness instantiating EVERY P0-2 and P1-1..P1-4 quantified theorem in `V06`
(including `writeRawPtrEndpointBytes_immutable_global_ub`, `commitRootAbstractBytes_immutable_global_ub`,
`readRawPtrEndpointBytes_tb_ub`, `writeRawPtrEndpointBytes_tb_ub`, `volatileCopyDisjointCheck_overlap_ub`,
`rawPtrIntAddrAccessStep_nonvolatile_exposed_unsupported`, `evalRawPtrLoadCall_int_addr_two_regime`,
`volatile_set_memory` fill post-state, `unaligned_volatile_{load,store}` at odd offset `1`,
`MaybeUninit<u32>` `[0x42, U, U, U]` partial-init roundtrip, the null three-regime load/store lifts,
and the aligned-volatile controls at G102+1 (`.unsupported`, weak allocation alignment) and G100+1
(`.fail .ub`, provably misaligned)). -/
theorem witness_p0_2_and_p1_non_vacuity :
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.ptr ⟨101, 0⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    writeRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨101, 0⟩
      [.init 7 none, .init 0 none, .init 0 none, .init 0 none] = .ub ∧
    (∃ ep, resolveLiveMemEndpoint wState wState.frame.locals wBody.localDecls wLayouts ⟨101, 0⟩ = .ok ep ∧
      commitRootAbstractBytes wState.memory wState.frame.locals ep
        [.init 7 none, .init 0 none, .init 0 none, .init 0 none] = .ub) ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 7, projection := [.deref] } (.some 1) (.scalar ⟨1, 4⟩) = MirStepNode.fail .ub ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 8, projection := [.deref] } (.some 1) .unit = MirStepNode.unsupported ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 1, projection := [.deref] } (.some 1) (.scalar ⟨1, 4⟩) = MirStepNode.unsupported ∧
    evalVolatileSetMemoryCall wState (directTarget "core::intrinsics::volatile_set_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.scalar ⟨0, 8⟩, .scalar ⟨0, 1⟩, .scalar ⟨0, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalVolatileCopyCall false wState (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.ptr ⟨100, 0⟩ 8, .ptr ⟨100, 0⟩ 8, .scalar ⟨2 ^ 62, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalVolatileCopyCall false wState (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.scalar ⟨0, 8⟩, .ptr ⟨100, 0⟩ 8, .scalar ⟨1, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalVolatileCopyCall false wState (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.ptr ⟨100, 1⟩ 8, .ptr ⟨100, 0⟩ 8, .scalar ⟨0, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalVolatileSetMemoryCall wState (directTarget "core::intrinsics::volatile_set_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.ptr ⟨100, 0⟩ 8, .scalar ⟨0, 1⟩, .scalar ⟨2 ^ 62, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    checkKnownAllocAlign 2 0 4 = .unsupported ∧
    checkKnownAllocAlign 2 1 4 = .ub ∧
    readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨1, 0⟩ 1 = .ub ∧
    writeRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ [.init 9 none] = .ub ∧
    volatileCopyDisjointCheck true wState wState.frame.locals wBody.localDecls wLayouts ⟨102, 2⟩ ⟨102, 0⟩ 4 = .ub ∧
    volatileCopyDisjointCheck false wState wState.frame.locals wBody.localDecls wLayouts ⟨102, 2⟩ ⟨102, 0⟩ 4 = .ok () ∧
    rawPtrIntAddrAccessStep? true wState.memory 8 (.scalar ⟨0x1000, 8⟩) = .some MirStepNode.unsupported ∧
    rawPtrIntAddrAccessStep? false wState.memory 8 (.scalar ⟨0x1000, 8⟩) = .some (MirStepNode.fail .ub) ∧
    rawPtrIntAddrAccessStep? false { wState.memory with exposedAllocIds := [100] } 8 (.scalar ⟨0x1000, 8⟩) =
      .some MirStepNode.unsupported ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.int ⟨0x1000, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.unsupported ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.int ⟨0x1000, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ s1,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_set_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
             .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 100).map (·.bytes) =
        .some [some 0xAB, some 0xAB, some 0xAB, some 0xAB]) ∧
    (∃ s1 s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::unaligned_volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        { kind := .call (fnItemOp "core::intrinsics::unaligned_volatile_load" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
            { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.unsupported ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.fail .ub) ∧
    (evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.unsupported ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.fail .ub ∧
      (∃ sZst,
        evalTerminator wState
          { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.tuple []])
              [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
              { local_ := 5, projection := [] } (.some 1) .continue_,
            span := "" }
          (.some wBody) = MirStepNode.step sZst ∧
        get? sZst.frame.locals 5 = .some (.init .unit)) ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::write_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.fail .ub ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.unsupported ∧
      (∃ sZstS,
        evalTerminator wState
          { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.tuple []])
              [.constant { ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) },
               .constant { ty := { kind := .tuple [], layoutIdx := 0 }, val := .zeroSized }]
              { local_ := 5, projection := [] } (.some 1) .continue_,
            span := "" }
          (.some wBody) = MirStepNode.step sZstS)) ∧
    (∃ s1 s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.adt "vb::MaybeUninitU32" []])
            [.copy { local_ := 4, projection := [] }]
            { local_ := 11, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.adt "vb::MaybeUninitU32" []])
            [.constant { ty := { kind := .rawPtr .mut (.adt "vb::MaybeUninitU32" []), layoutIdx := 10 },
                         val := .scalar (.ptr ⟨105, 0⟩ 8) },
             .copy { local_ := 11, projection := [] }]
            { local_ := 5, projection := [] } (.some 2) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      (lookupGlobalAlloc s2.memory.globals 105).map (·.bytes) =
        .some [some 0x42, none, none, none] ∧
      let vLive : Value := .aggregate 0 [.unit,
        .aggregate 0 [.scalar ⟨0x42, 1⟩, .scalar ⟨0, 0⟩, .scalar ⟨0, 0⟩, .scalar ⟨0, 0⟩]]
      get? s1.frame.locals 11 = .some (.init vLive) ∧
      normalizeRawPtrLoadedValue? wLayouts { kind := .adt "vb::MaybeUninitU32" [], layoutIdx := 6 }
        [.init 0x42 none, .uninit, .uninit, .uninit] vLive = .some vLive ∧
      valueContainsUninit vLive = false) := by
  refine ⟨rfl,
          writeRawPtrEndpointBytes_immutable_global_ub wState wState.frame.locals wBody.localDecls wLayouts
            ⟨101, 0⟩ [.init 7 none, .init 0 none, .init 0 none, .init 0 none] _
            (wImmGlobal 101 [some 1, some 0, some 0, some 0] 4) rfl rfl rfl rfl,
          ⟨_, rfl,
           commitRootAbstractBytes_immutable_global_ub wState.memory wState.frame.locals _
             (wImmGlobal 101 [some 1, some 0, some 0, some 0] 4)
             [.init 7 none, .init 0 none, .init 0 none, .init 0 none] rfl rfl rfl⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          checkKnownAllocAlign_weak_indeterminate 2 0 4 rfl rfl rfl,
          checkKnownAllocAlign_weak_definitely_misaligned 2 1 4 rfl rfl rfl,
          readRawPtrEndpointBytes_tb_ub wState wState.frame.locals wBody.localDecls wLayouts ⟨1, 0⟩ 1 _
            rfl rfl rfl,
          writeRawPtrEndpointBytes_tb_ub wState wState.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩
            [.init 9 none] _ rfl rfl rfl rfl,
          volatileCopyDisjointCheck_overlap_ub wState wState.frame.locals wBody.localDecls wLayouts
            ⟨102, 2⟩ ⟨102, 0⟩ 4 _ _ rfl rfl rfl rfl,
          volatileCopyDisjointCheck_overlap_allowed wState wState.frame.locals wBody.localDecls wLayouts
            ⟨102, 2⟩ ⟨102, 0⟩ 4,
          rawPtrIntAddrAccessStep_volatile_unsupported wState.memory 8 (.scalar ⟨0x1000, 8⟩) 0x1000 rfl,
          rawPtrIntAddrAccessStep_nonvolatile_unexposed_ub wState.memory 8 (.scalar ⟨0x1000, 8⟩) 0x1000 rfl rfl,
          rawPtrIntAddrAccessStep_nonvolatile_exposed_unsupported
            { wState.memory with exposedAllocIds := [100] } 8 (.scalar ⟨0x1000, 8⟩) 0x1000 100 [] rfl rfl,
          ?hMmioVol, ?hMmioNv, ?hVolSet, ?hUnalVol, ?hNullLifts, ?hMaybe⟩
  case hNullLifts =>
    have hNullVolLoad : evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" } (.some wBody) = MirStepNode.unsupported := by
      have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩] wState.frame.locals .volatileLoad _
        rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
      rw [hD]
      exact (evalRawPtrLoadCall_null_three_regime true true wState
        (directTarget "core::intrinsics::volatile_load" [.uint .u32]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
        (.scalar ⟨0, 8⟩) wState.frame.locals { local_ := 0, projection := [] } (.some 1)
        (.uint .u32) 4 4 rfl rfl rfl rfl rfl rfl).2.1 rfl rfl
    have hNullNvLoad : evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" } (.some wBody) = MirStepNode.fail .ub := by
      have hU := evalTerminator_unlinked_ptr_access wState "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩] wState.frame.locals _ rfl rfl rfl rfl rfl rfl rfl rfl
      rw [hU]
      exact (evalRawPtrLoadCall_null_three_regime false false wState
        (directTarget "core::ptr::read_unaligned" [.uint .u32]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
        (.scalar ⟨0, 8⟩) wState.frame.locals { local_ := 0, projection := [] } (.some 1)
        (.uint .u32) 4 4 rfl rfl rfl rfl rfl rfl).1 rfl
    have hNullZstLoad : ∃ sZst,
        evalTerminator wState
          { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.tuple []])
              [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
              { local_ := 5, projection := [] } (.some 1) .continue_,
            span := "" } (.some wBody) = MirStepNode.step sZst ∧
        get? sZst.frame.locals 5 = .some (.init .unit) := by
      have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load" [.tuple []]
        [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 5, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩] wState.frame.locals .volatileLoad _
        rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
      have hL := (evalRawPtrLoadCall_null_three_regime true true wState
        (directTarget "core::intrinsics::volatile_load" [.tuple []]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
        (.scalar ⟨0, 8⟩) wState.frame.locals { local_ := 5, projection := [] } (.some 1)
        (.tuple []) 0 1 rfl rfl rfl rfl rfl rfl).2.2 rfl rfl .unit rfl rfl
      have hStep := hD.trans hL
      rw [hStep]
      exact ⟨_, rfl, rfl⟩
    have hNullNvStore : evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::write_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some wBody) = MirStepNode.fail .ub := by
      have hU := evalTerminator_unlinked_ptr_access wState "core::ptr::write_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        { local_ := 5, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩, .scalar ⟨1, 4⟩] wState.frame.locals _ rfl rfl rfl rfl rfl rfl rfl rfl
      rw [hU]
      exact (evalRawPtrStoreCall_null_three_regime false false wState
        (directTarget "core::ptr::write_unaligned" [.uint .u32]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        (.scalar ⟨0, 8⟩) (.scalar ⟨1, 4⟩) wState.frame.locals { local_ := 5, projection := [] } (.some 1)
        (.uint .u32) 4 4 [.init 1 none, .init 0 none, .init 0 none, .init 0 none]
        rfl rfl rfl rfl rfl rfl rfl).1 rfl
    have hNullVolStore : evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some wBody) = MirStepNode.unsupported := by
      have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_store" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        { local_ := 5, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩, .scalar ⟨1, 4⟩] wState.frame.locals .volatileStore _
        rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
      rw [hD]
      exact (evalRawPtrStoreCall_null_three_regime true true wState
        (directTarget "core::intrinsics::volatile_store" [.uint .u32]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        (.scalar ⟨0, 8⟩) (.scalar ⟨1, 4⟩) wState.frame.locals { local_ := 5, projection := [] } (.some 1)
        (.uint .u32) 4 4 [.init 1 none, .init 0 none, .init 0 none, .init 0 none]
        rfl rfl rfl rfl rfl rfl rfl).2.1 rfl rfl
    have hNullZstStore : ∃ sZstS,
        evalTerminator wState
          { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.tuple []])
              [.constant { ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) },
               .constant { ty := { kind := .tuple [], layoutIdx := 0 }, val := .zeroSized }]
              { local_ := 5, projection := [] } (.some 1) .continue_,
            span := "" } (.some wBody) = MirStepNode.step sZstS := by
      have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_store" [.tuple []]
        [.constant { ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .tuple [], layoutIdx := 0 }, val := .zeroSized }]
        { local_ := 5, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩, .unit] wState.frame.locals .volatileStore _
        rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
      have hS := (evalRawPtrStoreCall_null_three_regime true true wState
        (directTarget "core::intrinsics::volatile_store" [.tuple []]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .tuple [], layoutIdx := 0 }, val := .zeroSized }]
        (.scalar ⟨0, 8⟩) .unit wState.frame.locals { local_ := 5, projection := [] } (.some 1)
        (.tuple []) 0 1 [] rfl rfl rfl rfl rfl rfl rfl).2.2 rfl rfl rfl
      have hStep := hD.trans hS
      rw [hStep]
      exact ⟨_, rfl⟩
    exact ⟨hNullVolLoad, hNullNvLoad, hNullZstLoad, hNullNvStore, hNullVolStore, hNullZstStore⟩
  case hMaybe =>
    let vLive : Value := .aggregate 0 [.unit,
      .aggregate 0 [.scalar ⟨0x42, 1⟩, .scalar ⟨0, 0⟩, .scalar ⟨0, 0⟩, .scalar ⟨0, 0⟩]]
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl,
      normalizeRawPtrLoadedValue_no_uninit wLayouts { kind := .adt "vb::MaybeUninitU32" [], layoutIdx := 6 }
        [.init 0x42 none, .uninit, .uninit, .uninit] vLive vLive rfl⟩
  · exact writeRawPtrIntrinsicReturn_global_deref_imm_nonzero_ub wState wBody.localDecls wLayouts
      wState.frame.locals 7 [] 1 (.scalar ⟨1, 4⟩) (.ptr ⟨101, 0⟩ 8) ⟨101, 0⟩
      (wImmGlobal 101 [some 1, some 0, some 0, some 0] 4)
      { kind := .uint .u32, layoutIdx := 2 } 4 rfl rfl rfl rfl rfl rfl rfl rfl
  · exact writeRawPtrIntrinsicReturn_global_deref_imm_zst_unsupported wState wBody.localDecls wLayouts
      wState.frame.locals 8 [] 1 .unit (.ptr ⟨101, 0⟩ 8) ⟨101, 0⟩
      (wImmGlobal 101 [some 1, some 0, some 0, some 0] 4)
      { kind := .tuple [], layoutIdx := 0 } rfl rfl rfl rfl rfl rfl rfl
  · exact writeRawPtrIntrinsicReturn_global_deref_mut_unsupported wState wBody.localDecls wLayouts
      wState.frame.locals 1 [] 1 (.scalar ⟨1, 4⟩) (.ptr ⟨100, 0⟩ 8) ⟨100, 0⟩
      (wMutGlobal 100 [some 0, some 0, some 0, some 0] 4) rfl rfl rfl rfl rfl
  · exact evalVolatileSetMemoryCall_null_ub wState
      (directTarget "core::intrinsics::volatile_set_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.scalar ⟨0, 8⟩) (.scalar ⟨0, 1⟩) (.scalar ⟨0, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) rfl
  · exact evalVolatileCopyCall_isize_overflow_ub false wState
      (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.ptr ⟨100, 0⟩ 8) (.ptr ⟨100, 0⟩ 8) (.scalar ⟨2 ^ 62, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1)
      false false (2 ^ 62) 4 4 (.uint .u32) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact evalVolatileCopyCall_nonzero_null_ub false wState
      (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.scalar ⟨0, 8⟩) (.ptr ⟨100, 0⟩ 8) (.scalar ⟨1, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1)
      true false 1 4 4 (.uint .u32) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact evalVolatileCopyCall_zero_count_misaligned_ub false wState
      (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.ptr ⟨100, 1⟩ 8) (.ptr ⟨100, 0⟩ 8) (.scalar ⟨0, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1)
      false false 4 4 (.uint .u32) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact evalVolatileSetMemoryCall_isize_overflow_ub wState
      (directTarget "core::intrinsics::volatile_set_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.ptr ⟨100, 0⟩ 8) (.scalar ⟨0, 1⟩) (.scalar ⟨2 ^ 62, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1)
      0 (2 ^ 62) 4 4 (.uint .u32) rfl rfl rfl rfl rfl rfl rfl rfl
  case hMmioVol =>
    have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load"
      [.uint .u32]
      [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
      { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.scalar ⟨0x1000, 8⟩] wState.frame.locals .volatileLoad _
      rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
    rw [hD]
    exact (evalRawPtrLoadCall_int_addr_two_regime true true wState
      (directTarget "core::intrinsics::volatile_load" [.uint .u32]) wBody.localDecls wLayouts
      [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
      0x1000 8 wState.frame.locals { local_ := 0, projection := [] } (.some 1) (.uint .u32) 4 4
      rfl rfl rfl rfl rfl rfl rfl rfl rfl).1 rfl
  case hMmioNv =>
    have hU := evalTerminator_unlinked_ptr_access wState "core::ptr::read_unaligned"
      [.uint .u32]
      [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
      { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.scalar ⟨0x1000, 8⟩] wState.frame.locals _
      rfl rfl rfl rfl rfl rfl rfl rfl
    rw [hU]
    exact (evalRawPtrLoadCall_int_addr_two_regime false false wState
      (directTarget "core::ptr::read_unaligned" [.uint .u32]) wBody.localDecls wLayouts
      [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
      0x1000 8 wState.frame.locals { local_ := 0, projection := [] } (.some 1) (.uint .u32) 4 4
      rfl rfl rfl rfl rfl rfl rfl rfl rfl).2 rfl rfl
  case hVolSet =>
    exact ⟨_, rfl, rfl⟩
  case hUnalVol =>
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-vacuity witness for `(dst, src, count)` argument order and overlap-safe `memmove` on
`volatile_copy_memory(dst = G102+2, src = G102+0, count = 4)` over `[1,2,3,4,5,6,7,8]` -> `[1,2,1,2,3,4,7,8]`. -/
theorem witness_volatile_copy_memory_overlap_and_arg_order :
    ∃ s1,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_copy_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
             .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8] := by
  exact ⟨_, rfl, rfl⟩

/-- Non-vacuity witness for `evalTerminator_unlinked_ptr_access` (`read_unaligned` / `write_unaligned`). -/
theorem witness_unlinked_write_then_read_unaligned :
    ∃ s1 s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::write_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
            { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) := by
  exact ⟨_, _, rfl, rfl, rfl⟩

end V06

/-! ## Part 2. `Trusted.Rustc.V2026_08_01.MirSemantics` (`V08`) -/

namespace V08

open Trusted.Effect
open Trusted.ITree
open Trusted.Sequence
open Trusted.Rustc.V2026_08_01.Layout
open Trusted.Rustc.V2026_08_01.MirAst
open Trusted.Rustc.V2026_08_01.MirSemantics

/-! ### 2.1 Classification, Direct Equations & `evalTerminator` Dispatch -/

theorem classify_volatile_load :
    classifyRustIntrinsic? "core::intrinsics::volatile_load" = .some .volatileLoad := rfl

theorem classify_unaligned_volatile_load :
    classifyRustIntrinsic? "core::intrinsics::unaligned_volatile_load" = .some .unalignedVolatileLoad := rfl

theorem classify_volatile_store :
    classifyRustIntrinsic? "core::intrinsics::volatile_store" = .some .volatileStore := rfl

theorem classify_unaligned_volatile_store :
    classifyRustIntrinsic? "core::intrinsics::unaligned_volatile_store" = .some .unalignedVolatileStore := rfl

theorem classify_volatile_copy_nonoverlapping_memory :
    classifyRustIntrinsic? "core::intrinsics::volatile_copy_nonoverlapping_memory" =
      .some .volatileCopyNonOverlappingMemory := rfl

theorem classify_volatile_copy_memory :
    classifyRustIntrinsic? "core::intrinsics::volatile_copy_memory" =
      .some .volatileCopyMemory := rfl

theorem classify_volatile_set_memory :
    classifyRustIntrinsic? "core::intrinsics::volatile_set_memory" =
      .some .volatileSetMemory := rfl

theorem classify_unlinked_read_unaligned :
    classifyUnlinkedPtrAccess? "core::ptr::read_unaligned" = .some .readUnaligned := rfl

theorem classify_unlinked_write_unaligned :
    classifyUnlinkedPtrAccess? "core::ptr::write_unaligned" = .some .writeUnaligned := rfl

theorem classify_unlinked_read_volatile :
    classifyUnlinkedPtrAccess? "core::ptr::read_volatile" = .some .readVolatile := rfl

theorem classify_unlinked_write_volatile :
    classifyUnlinkedPtrAccess? "core::ptr::write_volatile" = .some .writeVolatile := rfl

@[reducible]
def fnItemOp (defPath : DefPath) (typeArgs : List RigidTy) : Operand :=
  .constant { ty := { kind := .fnDef defPath typeArgs, layoutIdx := 0 }, val := .zeroSized }

@[reducible]
def directTarget (defPath : DefPath) (typeArgs : List RigidTy) : ResolvedCallTarget :=
  { defPath := defPath, typeArgs := typeArgs, fnSig := .none, isIndirect := false }

theorem evalCoreMemPtr_volatileLoad
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileLoad s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalRawPtrLoadCall true true s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_unalignedVolatileLoad
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .unalignedVolatileLoad s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalRawPtrLoadCall true false s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_volatileStore
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileStore s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalRawPtrStoreCall true true s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_unalignedVolatileStore
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .unalignedVolatileStore s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalRawPtrStoreCall true false s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_volatileCopyNonOverlapping
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileCopyNonOverlappingMemory s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalVolatileCopyCall true s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_volatileCopy
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileCopyMemory s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalVolatileCopyCall false s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem evalCoreMemPtr_volatileSet
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalCoreMemPtrIntrinsicCall? .volatileSetMemory s target decls layouts argOps argVals locals' dest targetOpt =
      .some (evalVolatileSetMemoryCall s target decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem unlinked_read_unaligned_eq
    (s : MachineState) (typeArgs : List RigidTy) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalUnlinkedPtrAccessCall? s (directTarget "core::ptr::read_unaligned" typeArgs)
      decls layouts argOps argVals locals' dest targetOpt =
    .some (evalRawPtrLoadCall false false s (directTarget "core::ptr::read_unaligned" typeArgs)
      decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem unlinked_write_unaligned_eq
    (s : MachineState) (typeArgs : List RigidTy) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) :
    evalUnlinkedPtrAccessCall? s (directTarget "core::ptr::write_unaligned" typeArgs)
      decls layouts argOps argVals locals' dest targetOpt =
    .some (evalRawPtrStoreCall false false s (directTarget "core::ptr::write_unaligned" typeArgs)
      decls layouts argOps argVals locals' dest targetOpt) := rfl

theorem unlinked_read_volatile_eq_volatile_load
    (s : MachineState) (typeArgs : List RigidTy)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (destination : Place) (targetOpt : Option BasicBlockIdx) :
    evalUnlinkedPtrAccessCall? s (directTarget "core::ptr::read_volatile" typeArgs)
      bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
    evalCoreMemPtrIntrinsicCall? .volatileLoad s (directTarget "core::intrinsics::volatile_load" typeArgs)
      bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt := rfl

theorem unlinked_write_volatile_eq_volatile_store
    (s : MachineState) (typeArgs : List RigidTy)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (destination : Place) (targetOpt : Option BasicBlockIdx) :
    evalUnlinkedPtrAccessCall? s (directTarget "core::ptr::write_volatile" typeArgs)
      bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
    evalCoreMemPtrIntrinsicCall? .volatileStore s (directTarget "core::intrinsics::volatile_store" typeArgs)
      bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt := rfl

theorem evalTerminator_direct_volatile_intrinsic
    (s : MachineState) (defPath : DefPath) (typeArgs : List RigidTy)
    (argOps : List Operand) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (unwind : UnwindAction) (span : String) (currentBody : Option CapturedMir)
    (argVals : List Value) (locals' : List LocalSlot)
    (kind : RustIntrinsicKind) (stepNode : MirStepNode)
    (hEvalArgs :
      evalOperandsWithBodyCast
        s.frame.locals argOps s.memory.borrows s.memory.globals
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        s.memory.callerLocals (bodyLocalDeclsOf currentBody) s.memory.callStack
      = .ok argVals locals')
    (hNoCallee :
      lookupCallee s.memory.callees
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        defPath typeArgs s.memory.traitImpls = .none)
    (hNotExactDiv : stringEq defPath "core::intrinsics::exact_div" = false)
    (hNotUnreach : isUnreachableCallTarget defPath = false)
    (hNotAbort : isAbortingPanicDefPath defPath = false)
    (hNotUnwind : isUnwindingPanicDefPath defPath = false)
    (hClassify : classifyRustIntrinsic? defPath = .some kind)
    (hNotSelect : kind ≠ .constEvalSelect)
    (hNotCopyNo : kind ≠ .copyNonOverlapping)
    (hNotWriteBytes : kind ≠ .writeBytes)
    (hCore :
      evalCoreMemPtrIntrinsicCall? kind s (directTarget defPath typeArgs)
        (bodyLocalDeclsOf currentBody)
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        argOps argVals locals' destination targetOpt = .some stepNode) :
    evalTerminator s
      { kind := .call (fnItemOp defPath typeArgs) argOps destination targetOpt unwind, span := span }
      currentBody = stepNode := by
  cases currentBody <;> cases targetOpt with
  | some targetBb =>
    unfold evalTerminator
    simp only [resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
      hEvalArgs, hNoCallee, isDirectExactDivTarget, hNotExactDiv, evalDirectRustIntrinsic?,
      hClassify]
    cases kind with
    | constEvalSelect => exact absurd rfl hNotSelect
    | copyNonOverlapping => exact absurd rfl hNotCopyNo
    | writeBytes => exact absurd rfl hNotWriteBytes
    | _ => simp only [directTarget] at hCore; rw [hCore]
  | none =>
    unfold evalTerminator
    simp only [resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
      hEvalArgs, hNoCallee, hNotUnreach, hNotAbort, hNotUnwind,
      evalDivergingRustIntrinsic?, isDirectExactDivTarget, hNotExactDiv, hClassify]
    cases kind with
    | constEvalSelect => exact absurd rfl hNotSelect
    | copyNonOverlapping => exact absurd rfl hNotCopyNo
    | writeBytes => exact absurd rfl hNotWriteBytes
    | _ => simp only [directTarget] at hCore; rw [hCore]

theorem evalTerminator_unlinked_ptr_access
    (s : MachineState) (defPath : DefPath) (typeArgs : List RigidTy)
    (argOps : List Operand) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (unwind : UnwindAction) (span : String) (currentBody : Option CapturedMir)
    (argVals : List Value) (locals' : List LocalSlot) (stepNode : MirStepNode)
    (hEvalArgs :
      evalOperandsWithBodyCast
        s.frame.locals argOps s.memory.borrows s.memory.globals
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        s.memory.callerLocals (bodyLocalDeclsOf currentBody) s.memory.callStack
      = .ok argVals locals')
    (hNoCallee :
      lookupCallee s.memory.callees
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        defPath typeArgs s.memory.traitImpls = .none)
    (hNotExactDiv : stringEq defPath "core::intrinsics::exact_div" = false)
    (hNotUnreach : isUnreachableCallTarget defPath = false)
    (hNotAbort : isAbortingPanicDefPath defPath = false)
    (hNotUnwind : isUnwindingPanicDefPath defPath = false)
    (hNotIntr : classifyRustIntrinsic? defPath = .none)
    (hPtr :
      evalUnlinkedPtrAccessCall? s (directTarget defPath typeArgs)
        (bodyLocalDeclsOf currentBody)
        (match currentBody with | .some b => b.layouts | .none => emptyLayoutTable)
        argOps argVals locals' destination targetOpt = .some stepNode) :
    evalTerminator s
      { kind := .call (fnItemOp defPath typeArgs) argOps destination targetOpt unwind, span := span }
      currentBody = stepNode := by
  cases currentBody <;> cases targetOpt with
  | some targetBb =>
    unfold evalTerminator
    simp only [resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
      hEvalArgs, hNoCallee, isDirectExactDivTarget, hNotExactDiv, evalDirectRustIntrinsic?,
      hNotIntr]
    simp only [directTarget] at hPtr
    rw [hPtr]
  | none =>
    unfold evalTerminator
    simp only [resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
      hEvalArgs, hNoCallee, hNotUnreach, hNotAbort, hNotUnwind,
      evalDivergingRustIntrinsic?, isDirectExactDivTarget, hNotExactDiv, hNotIntr]
    simp only [directTarget] at hPtr
    rw [hPtr]

theorem evalTerminator_linked_callee_precedence
    (s : MachineState) (defPath : DefPath) (typeArgs : List RigidTy)
    (argOps : List Operand) (destination : Place) (targetBb : BasicBlockIdx)
    (unwind : UnwindAction) (span : String) (callerBody calleeBody : CapturedMir)
    (argVals : List Value) (locals' : List LocalSlot)
    (hEvalArgs :
      evalOperandsWithBodyCast
        s.frame.locals argOps s.memory.borrows s.memory.globals
        callerBody.layouts s.memory.callerLocals callerBody.localDecls s.memory.callStack
      = .ok argVals locals')
    (hCallee :
      lookupCallee s.memory.callees callerBody.layouts defPath typeArgs s.memory.traitImpls
      = .some calleeBody) :
    evalTerminator s
      { kind := .call (fnItemOp defPath typeArgs) argOps destination (.some targetBb) unwind, span := span }
      (.some callerBody) =
    MirStepNode.step
      (pushCalleeFrame s callerBody locals' destination targetBb calleeBody argVals unwind) := by
  unfold evalTerminator
  simp only [bodyLocalDeclsOf, resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
    hEvalArgs, hCallee, checkCalleeTargetCompatible_direct, calleeEntryArgs_direct]

/-! ### 2.2 Uninhabited-Type Faults (Zero Uninhabited-Type Vacuity — Wave 2 P1-4) -/

theorem evalRawPtrLoadCall_uninhabited_ub
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (srcVal : Value) (locals' : List LocalSlot)
    (destination : Place) (targetOpt : Option BasicBlockIdx)
    (srcNull : Bool) (elemTy : RigidTy)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some srcNull)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hUninh :
      isUninhabitedTy bodyLocalDecls bodyLayouts 8
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = true) :
    evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
      argOps [srcVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalRawPtrLoadCall
  simp only [hNull, hPt, hSized, hUninh]

theorem evalRawPtrStoreCall_uninhabited_ub
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal storedVal : Value) (locals' : List LocalSlot)
    (destination : Place) (targetOpt : Option BasicBlockIdx)
    (dstNull : Bool) (elemTy : RigidTy)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some dstNull)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hUninh :
      isUninhabitedTy bodyLocalDecls bodyLayouts 8
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = true) :
    evalRawPtrStoreCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
      argOps [dstVal, storedVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalRawPtrStoreCall
  simp only [hNull, hPt, hSized, hUninh]

theorem validateTypedBytes_never_ub
    (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable)
    (fuel : Nat) (ty : Ty) (bytes : List AbstractByte)
    (hle : layouts.isLittleEndian = true) (hty : ty.kind = .never) :
    validateTypedBytes mem localDecls layouts (fuel + 1) ty bytes = .ub := by
  unfold validateTypedBytes
  simp only [hle, hty]

theorem validateTypedBytesForLayoutIdx_uninhabited_ub
    (mem : Memory) (layouts : LayoutTable) (fuel : Nat) (lIdx : LayoutIdx)
    (l : TypeLayout) (bytes : List AbstractByte)
    (hle : layouts.isLittleEndian = true)
    (hlook : LayoutTable.lookup layouts lIdx = .some l)
    (hwf : TypeLayout.isWellFormed l = true)
    (huninh : l.isUninhabited = true) :
    validateTypedBytesForLayoutIdx mem layouts (fuel + 1) lIdx bytes = .ub := by
  unfold validateTypedBytesForLayoutIdx
  simp only [hle, hlook, hwf, huninh]

theorem validateTypedBytesForLayoutIdx_empty_variants_ub
    (mem : Memory) (layouts : LayoutTable) (fuel : Nat) (lIdx : LayoutIdx)
    (l : TypeLayout) (bytes : List AbstractByte)
    (hle : layouts.isLittleEndian = true)
    (hlook : LayoutTable.lookup layouts lIdx = .some l)
    (hwf : TypeLayout.isWellFormed l = true)
    (hinh : l.isUninhabited = false)
    (hlen : Nat.beq (length bytes) l.size.bytes = true)
    (hempty : l.variants = .empty) :
    validateTypedBytesForLayoutIdx mem layouts (fuel + 1) lIdx bytes = .ub := by
  unfold validateTypedBytesForLayoutIdx
  simp only [hle, hlook, hwf, hinh, hlen, hempty]

/-! ### 2.3 `VariantsShape.multiple` Byte-Codec & Validity Soundness (`V08` — P0-1) -/

theorem validateMultiVariantTagBytes_union_tag_unsupported
    (mem : Memory) (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind)
    (tagField : Nat) (variantShapes : List FieldsShape) (bytes : List AbstractByte) :
    validateMultiVariantTagBytes mem layouts l (.union pk) tagField variantShapes bytes =
      .unsupported := rfl

theorem validateMultiVariantTagBytes_invalid_tag_ub
    (mem : Memory) (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind)
    (vr : WrappingRange) (tagField : Nat) (variantShapes : List FieldsShape)
    (bytes tagSlice : List AbstractByte) (tagOff tagSz : Nat)
    (hSlice : multiVariantTagSlice? layouts l (.initialized pk vr) tagField bytes =
      .some (tagOff, tagSz, tagSlice))
    (hInvalid : validateScalarLayoutBytes mem layouts (.initialized pk vr) tagSlice = .ub) :
    validateMultiVariantTagBytes mem layouts l (.initialized pk vr) tagField variantShapes bytes =
      .ub := by
  unfold validateMultiVariantTagBytes
  simp only [hSlice, hInvalid]

theorem validateMultiVariantTagBytes_payload_unsupported
    (mem : Memory) (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind)
    (vr : WrappingRange) (tagField : Nat) (variantShapes : List FieldsShape)
    (bytes tagSlice : List AbstractByte) (tagOff tagSz : Nat)
    (hSlice : multiVariantTagSlice? layouts l (.initialized pk vr) tagField bytes =
      .some (tagOff, tagSz, tagSlice))
    (hTagValid : validateScalarLayoutBytes mem layouts (.initialized pk vr) tagSlice = .valid)
    (hPayload : allVariantShapesFieldless variantShapes = false) :
    validateMultiVariantTagBytes mem layouts l (.initialized pk vr) tagField variantShapes bytes =
      .unsupported := by
  unfold validateMultiVariantTagBytes
  simp only [hSlice, hTagValid, hPayload]

/-- In `V2026_08_01`, `TypeLayout` omits `variantDiscriminants`, so `decodeFieldlessEnumBytes?`
always fails closed `.none` and a non-dense tag range fails closed `.unsupported`. -/
theorem decodeFieldlessEnumBytes_v08_fail_closed
    (layouts : LayoutTable) (l : TypeLayout) (bytes : List AbstractByte) :
    decodeFieldlessEnumBytes? layouts l bytes = .none := rfl

theorem validateMultiVariantTagBytes_v08_dense_valid
    (mem : Memory) (layouts : LayoutTable) (l : TypeLayout) (pk : PrimitiveKind)
    (vr : WrappingRange) (tagField : Nat) (variantShapes : List FieldsShape)
    (bytes tagSlice : List AbstractByte) (tagOff tagSz : Nat)
    (hSlice : multiVariantTagSlice? layouts l (.initialized pk vr) tagField bytes =
      .some (tagOff, tagSz, tagSlice))
    (hTagValid : validateScalarLayoutBytes mem layouts (.initialized pk vr) tagSlice = .valid)
    (hFieldless : allVariantShapesFieldless variantShapes = true)
    (hDense :
      Bool.and (Nat.ble vr.start vr.end_)
        (Bool.and (Nat.blt vr.end_ (scalarModulus tagSz))
          (Nat.beq (Nat.add (Nat.sub vr.end_ vr.start) 1) (length variantShapes))) = true) :
    validateMultiVariantTagBytes mem layouts l (.initialized pk vr) tagField variantShapes bytes =
      .valid := by
  unfold validateMultiVariantTagBytes
  simp only [hSlice, hTagValid, hFieldless, hDense]

theorem validateMultiVariantValue_oob_ub
    (layouts : LayoutTable) (l : TypeLayout) (tagLayout : ScalarLayout)
    (variantShapes : List FieldsShape) (varIdx : Nat) (fields : List Value)
    (hOob : Nat.blt varIdx (length variantShapes) = false) :
    validateMultiVariantValue layouts l tagLayout variantShapes (.aggregate varIdx fields) = .ub := by
  unfold validateMultiVariantValue
  simp only [hOob]

theorem validateMultiVariantValue_payload_unsupported
    (layouts : LayoutTable) (l : TypeLayout) (tagLayout : ScalarLayout)
    (variantShapes : List FieldsShape) (varIdx : Nat) (fields : List Value)
    (varOffsets : List Size) (memIdx : List Nat)
    (hLt : Nat.blt varIdx (length variantShapes) = true)
    (hGet : get? variantShapes varIdx = .some (.arbitrary varOffsets memIdx))
    (hLen : Nat.beq (length fields) (length varOffsets) = true)
    (hPay : allVariantShapesFieldless variantShapes = false) :
    validateMultiVariantValue layouts l tagLayout variantShapes (.aggregate varIdx fields) =
      .unsupported := by
  unfold validateMultiVariantValue
  simp only [hLt, hGet, hLen, hPay]

/-- Direct universal P0-1 bridge from `validateMultiVariantTagBytes` to `validateTypedBytes`
for any well-formed inhabited multi-variant ADT layout. -/
theorem validateTypedBytes_adt_multiple_tag_eq
    (mem : Memory) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (fuel' : Nat) (adtName : DefPath) (adtArgs : List RigidTy) (lIdx : LayoutIdx)
    (l : TypeLayout) (tagLayout : ScalarLayout) (tagField : Nat)
    (variantShapes : List FieldsShape) (bytes : List AbstractByte)
    (hLe : bodyLayouts.isLittleEndian = true)
    (hRes : resolveConsistentLayout? bodyLocalDecls bodyLayouts
      { kind := .adt adtName adtArgs, layoutIdx := lIdx } = .some (lIdx, l))
    (hLk : LayoutTable.lookup bodyLayouts lIdx = .some l)
    (hWf : TypeLayout.isWellFormed l = true)
    (hInh : l.isUninhabited = false)
    (hSz : Nat.beq (length bytes) l.size.bytes = true)
    (hVars : l.variants = .multiple tagLayout tagField variantShapes) :
    validateTypedBytes mem bodyLocalDecls bodyLayouts (.succ fuel')
      { kind := .adt adtName adtArgs, layoutIdx := lIdx } bytes =
    validateMultiVariantTagBytes mem bodyLayouts l tagLayout tagField variantShapes bytes := by
  unfold validateTypedBytes
  simp only [hLe, hRes]
  unfold validateTypedBytesForLayoutIdx
  simp only [hLe, hLk, hWf, hInh, hSz, hVars]

/-- Corollary: `validateMultiVariantTagBytes = .ub` implies `validateTypedBytes = .ub`. -/
theorem validateMultiVariantTagBytes_to_validateTypedBytes_ub
    (mem : Memory) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (fuel' : Nat) (adtName : DefPath) (adtArgs : List RigidTy) (lIdx : LayoutIdx)
    (l : TypeLayout) (tagLayout : ScalarLayout) (tagField : Nat)
    (variantShapes : List FieldsShape) (bytes : List AbstractByte)
    (hLe : bodyLayouts.isLittleEndian = true)
    (hRes : resolveConsistentLayout? bodyLocalDecls bodyLayouts
      { kind := .adt adtName adtArgs, layoutIdx := lIdx } = .some (lIdx, l))
    (hLk : LayoutTable.lookup bodyLayouts lIdx = .some l)
    (hWf : TypeLayout.isWellFormed l = true)
    (hInh : l.isUninhabited = false)
    (hSz : Nat.beq (length bytes) l.size.bytes = true)
    (hVars : l.variants = .multiple tagLayout tagField variantShapes)
    (hTagUb : validateMultiVariantTagBytes mem bodyLayouts l tagLayout tagField variantShapes bytes = .ub) :
    validateTypedBytes mem bodyLocalDecls bodyLayouts (.succ fuel')
      { kind := .adt adtName adtArgs, layoutIdx := lIdx } bytes = .ub := by
  rw [validateTypedBytes_adt_multiple_tag_eq mem bodyLocalDecls bodyLayouts fuel'
        adtName adtArgs lIdx l tagLayout tagField variantShapes bytes
        hLe hRes hLk hWf hInh hSz hVars, hTagUb]

/-- Direct P0-1 lift from `validateTypedBytes = .ub` to `decodeRawPtrLoadValue = .ub`. -/
theorem decodeRawPtrLoadValue_validate_ub
    (mem : Memory) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (ty : Ty) (bytes : List AbstractByte)
    (hVal : validateTypedBytes mem bodyLocalDecls bodyLayouts defaultCodecFuel ty bytes = .ub) :
    decodeRawPtrLoadValue mem bodyLocalDecls bodyLayouts ty bytes = .ub := by
  unfold decodeRawPtrLoadValue
  simp only [hVal]

/-- Direct lift of three-regime null handling (`rawPtrNullAccessStep?`) to `evalRawPtrLoadCall`:
- non-volatile null (any size, including ZST) -> `MirStepNode.fail .ub`,
- volatile non-ZST null -> `MirStepNode.unsupported`,
- volatile ZST null -> `writeRawPtrIntrinsicReturn ... zstVal`. -/
theorem evalRawPtrLoadCall_null_three_regime
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (srcVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (elemTy : RigidTy) (elemSize elemAlign : Nat)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some true)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hInh : isUninhabitedTy bodyLocalDecls bodyLayouts 8
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = false)
    (hLay : resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hIsize : Nat.ble elemSize (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true) :
    (isVolatile = false →
      evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [srcVal] locals' destination targetOpt = MirStepNode.fail .ub) ∧
    (isVolatile = true → Nat.beq elemSize 0 = false →
      evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [srcVal] locals' destination targetOpt = MirStepNode.unsupported) ∧
    (isVolatile = true → elemSize = 0 →
      ∀ zstVal,
        checkRawPtrAccessAligned s locals' bodyLocalDecls bodyLayouts srcVal
          (if requiresAlign then elemAlign else 1) false = .ok () →
        decodeRawPtrLoadValue s.memory bodyLocalDecls bodyLayouts
          (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) .nil = .ok zstVal →
        evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
          argOps [srcVal] locals' destination targetOpt =
          writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals' destination targetOpt zstVal) := by
  refine ⟨fun hNV => ?_, fun hV hNz => ?_, fun hV hZ zstVal hAl hDec => ?_⟩
  · subst hNV
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hInh, hLay, hIsize]
  · subst hV
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hNz, rawPtrNullAccessStep?]
  · subst hV; subst hZ
    cases requiresAlign <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
       unfold evalRawPtrLoadCall;
       simp only [hNull, hPt, hSized, hInh, hLay, hIsize,
         show Nat.beq 0 0 = true from rfl, Bool.not_true, hAl, hDec])

/-- Direct lift of null handling (`rawPtrNullAccessStep?`) to `evalRawPtrStoreCall` (for valid stored
values): non-volatile null -> `.fail .ub`; volatile non-ZST null -> `.unsupported`; volatile ZST null
-> `writeRawPtrIntrinsicReturn ... .unit`. -/
theorem evalRawPtrStoreCall_null_three_regime
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal storedVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (elemTy : RigidTy) (elemSize elemAlign : Nat) (encBytes : List AbstractByte)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some true)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hInh : isUninhabitedTy bodyLocalDecls bodyLayouts 8
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = false)
    (hLay : resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hIsize : Nat.ble elemSize (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true)
    (hEnc : encodeRawPtrStoreValue s.memory bodyLocalDecls bodyLayouts
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) elemSize storedVal = .ok encBytes) :
    (isVolatile = false →
      evalRawPtrStoreCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [dstVal, storedVal] locals' destination targetOpt = MirStepNode.fail .ub) ∧
    (isVolatile = true → Nat.beq elemSize 0 = false →
      evalRawPtrStoreCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [dstVal, storedVal] locals' destination targetOpt = MirStepNode.unsupported) ∧
    (isVolatile = true → elemSize = 0 →
      checkRawPtrAccessAligned s locals' bodyLocalDecls bodyLayouts dstVal
        (if requiresAlign then elemAlign else 1) false = .ok () →
      evalRawPtrStoreCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [dstVal, storedVal] locals' destination targetOpt =
        writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals' destination targetOpt .unit) := by
  refine ⟨fun hNV => ?_, fun hV hNz => ?_, fun hV hZ hAl => ?_⟩
  · subst hNV
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hEnc]
  · subst hV
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hEnc, hNz, rawPtrNullAccessStep?]
  · subst hV; subst hZ
    cases requiresAlign <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
       unfold evalRawPtrStoreCall;
       simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hEnc,
         show Nat.beq 0 0 = true from rfl, Bool.not_true, hAl])

/-- Direct P0-1 lift from `decodeRawPtrLoadValue = .ub` to `evalRawPtrLoadCall = MirStepNode.fail .ub`. -/
theorem evalRawPtrLoadCall_decode_ub
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (srcPtr : ProvenancePtr) (ptrBytes' : Nat)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (elemTy : RigidTy) (elemSize elemAlign : Nat)
    (borrows₁ : List BorrowEntry) (slice : List AbstractByte)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) (.ptr srcPtr ptrBytes') = .some false)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hInh : isUninhabitedTy bodyLocalDecls bodyLayouts 8
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = false)
    (hLay : resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hIsize : Nat.ble elemSize (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true)
    (hNz : Nat.beq elemSize 0 = false)
    (hAl : checkRawPtrAccessAligned s locals' bodyLocalDecls bodyLayouts (.ptr srcPtr ptrBytes')
      (if requiresAlign then elemAlign else 1) true = .ok ())
    (hInt : rawAccessIntAddr? s.memory (layoutPointerBytes bodyLayouts) (.ptr srcPtr ptrBytes') = .none)
    (hRead : readRawPtrEndpointBytes s locals' bodyLocalDecls bodyLayouts srcPtr elemSize =
      .ok (borrows₁, slice))
    (hDecUb : decodeRawPtrLoadValue s.memory bodyLocalDecls bodyLayouts
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) slice = .ub) :
    evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
      argOps [.ptr srcPtr ptrBytes'] locals' destination targetOpt = MirStepNode.fail .ub := by
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes bodyLayouts)
      (.ptr srcPtr ptrBytes') = .none := by
    unfold rawPtrIntAddrAccessStep?
    simp only [hInt]
  cases requiresAlign <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
     unfold evalRawPtrLoadCall;
     simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hNz, Bool.not_false,
       hAl, hIntStep, hRead, hDecUb])

/-- Direct lift of two-regime integer-address handling (`rawPtrIntAddrAccessStep?`) to
`evalRawPtrLoadCall` (volatile non-null aligned integer address -> `.unsupported`,
non-volatile with `exposedAllocIds = []` -> `.fail .ub`). -/
theorem evalRawPtrLoadCall_int_addr_two_regime
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (addr ptrBytes' : Nat)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (elemTy : RigidTy) (elemSize elemAlign : Nat)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) (.scalar ⟨addr, ptrBytes'⟩) = .some false)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hInh : isUninhabitedTy bodyLocalDecls bodyLayouts 8
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = false)
    (hLay : resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
      (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hIsize : Nat.ble elemSize (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true)
    (hNz : Nat.beq elemSize 0 = false)
    (hAl : checkRawPtrAccessAligned s locals' bodyLocalDecls bodyLayouts (.scalar ⟨addr, ptrBytes'⟩)
      (if requiresAlign then elemAlign else 1) true = .ok ())
    (hInt : rawAccessIntAddr? s.memory (layoutPointerBytes bodyLayouts) (.scalar ⟨addr, ptrBytes'⟩) = .some addr) :
    (isVolatile = true →
      evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [.scalar ⟨addr, ptrBytes'⟩] locals' destination targetOpt = MirStepNode.unsupported) ∧
    (isVolatile = false → s.memory.exposedAllocIds = .nil →
      evalRawPtrLoadCall isVolatile requiresAlign s target bodyLocalDecls bodyLayouts
        argOps [.scalar ⟨addr, ptrBytes'⟩] locals' destination targetOpt = MirStepNode.fail .ub) := by
  refine ⟨fun hV => ?_, fun hNV hExp => ?_⟩
  · subst hV
    cases requiresAlign <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
       unfold evalRawPtrLoadCall;
       simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hNz,
         Bool.not_false, hAl, rawPtrIntAddrAccessStep?, hInt])
  · subst hNV
    cases requiresAlign <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at hAl;
       unfold evalRawPtrLoadCall;
       simp only [hNull, hPt, hSized, hInh, hLay, hIsize, hNz,
         Bool.not_false, hAl, rawPtrIntAddrAccessStep?, hInt, hExp])

/-- In `V2026_08_01`, `encodeFieldlessEnumValue?` fails closed `.none` on `.aggregate` enum values
(since `TypeLayout` omits `variantDiscriminants` to map `varIdx → tagBits`; dense `.scalar`
discriminants are encoded directly). -/
theorem encodeFieldlessEnumValue_v08_fail_closed
    (layouts : LayoutTable) (l : TypeLayout) (varIdx : Nat) (fields : List Value) :
    encodeFieldlessEnumValue? layouts l (.aggregate varIdx fields) = .none := by
  unfold encodeFieldlessEnumValue?
  cases l.variants with
  | multiple tag _ _ => cases tag <;> rfl
  | _ => rfl

/-! ### 2.4 Live `static mut .global` & Immutable `static` Write-UB (`V08` — P0-2) -/

theorem rawPtrEndpointWritable_immutable_global
    (ep : ResolvedMemEndpoint) (g : CapturedAllocation)
    (hG : ep.globalAlloc? = .some g) (hMut : g.mutability = .not) :
    rawPtrEndpointWritable ep = false := by
  unfold rawPtrEndpointWritable
  simp only [hG, hMut]

theorem writeRawPtrEndpointBytes_immutable_global_ub
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (p : ProvenancePtr) (newBytes : List AbstractByte)
    (ep : ResolvedMemEndpoint) (g : CapturedAllocation)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts p = .ok ep)
    (hChk : endpointAccessCheck ep (length newBytes) = .ok ())
    (hG : ep.globalAlloc? = .some g) (hMut : g.mutability = .not) :
    writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts p newBytes = .ub := by
  unfold writeRawPtrEndpointBytes
  simp only [hRes, hChk, rawPtrEndpointWritable_immutable_global ep g hG hMut]

theorem commitRootAbstractBytes_immutable_global_ub
    (mem : Memory) (locals : List LocalSlot) (ep : ResolvedMemEndpoint)
    (g : CapturedAllocation) (newRootBytes : List AbstractByte)
    (hLen : Nat.beq (length newRootBytes) ep.allocSize = true)
    (hG : ep.globalAlloc? = .some g) (hMut : g.mutability = .not) :
    commitRootAbstractBytes mem locals ep newRootBytes = .ub := by
  unfold commitRootAbstractBytes
  simp only [hLen, hG, hMut]

theorem writeRawPtrIntrinsicReturn_global_deref_imm_nonzero_ub
    (s : MachineState) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (locals' : List LocalSlot) (locIdx : Nat) (restProj : List ProjectionElem)
    (targetBb : BasicBlockIdx) (retVal ptrOrFatVal : Value) (p : ProvenancePtr)
    (gAlloc : CapturedAllocation) (destTy : Ty) (sz : Nat)
    (hGet : get? locals' locIdx = .some (.init ptrOrFatVal))
    (hPtr : extractDerefPtrVal? ptrOrFatVal = .some p)
    (hNoBor : lookupBorrow s.memory.borrows p.tag = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals p.allocId = .some gAlloc)
    (hImm : gAlloc.mutability = .not)
    (hTy : placeTyResolved bodyLocalDecls bodyLayouts { local_ := locIdx, projection := .deref :: restProj } = .some destTy)
    (hSz : exactTyByteSize? bodyLocalDecls bodyLayouts destTy = .some sz)
    (hPos : Nat.blt 0 sz = true) :
    writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals'
      { local_ := locIdx, projection := .deref :: restProj } (.some targetBb) retVal =
      MirStepNode.fail .ub := by
  unfold writeRawPtrIntrinsicReturn
  simp only [hGet, hPtr, hNoBor, hGlob, hImm, hTy, hSz, hPos]

theorem writeRawPtrIntrinsicReturn_global_deref_imm_zst_unsupported
    (s : MachineState) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (locals' : List LocalSlot) (locIdx : Nat) (restProj : List ProjectionElem)
    (targetBb : BasicBlockIdx) (retVal ptrOrFatVal : Value) (p : ProvenancePtr)
    (gAlloc : CapturedAllocation) (destTy : Ty)
    (hGet : get? locals' locIdx = .some (.init ptrOrFatVal))
    (hPtr : extractDerefPtrVal? ptrOrFatVal = .some p)
    (hNoBor : lookupBorrow s.memory.borrows p.tag = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals p.allocId = .some gAlloc)
    (hImm : gAlloc.mutability = .not)
    (hTy : placeTyResolved bodyLocalDecls bodyLayouts { local_ := locIdx, projection := .deref :: restProj } = .some destTy)
    (hSz : exactTyByteSize? bodyLocalDecls bodyLayouts destTy = .some 0) :
    writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals'
      { local_ := locIdx, projection := .deref :: restProj } (.some targetBb) retVal =
      MirStepNode.unsupported := by
  unfold writeRawPtrIntrinsicReturn
  simp only [hGet, hPtr, hNoBor, hGlob, hImm, hTy, hSz]
  rfl

theorem writeRawPtrIntrinsicReturn_global_deref_mut_unsupported
    (s : MachineState) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (locals' : List LocalSlot) (locIdx : Nat) (restProj : List ProjectionElem)
    (targetBb : BasicBlockIdx) (retVal ptrOrFatVal : Value) (p : ProvenancePtr)
    (gAlloc : CapturedAllocation)
    (hGet : get? locals' locIdx = .some (.init ptrOrFatVal))
    (hPtr : extractDerefPtrVal? ptrOrFatVal = .some p)
    (hNoBor : lookupBorrow s.memory.borrows p.tag = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals p.allocId = .some gAlloc)
    (hMut : gAlloc.mutability = .mut) :
    writeRawPtrIntrinsicReturn s bodyLocalDecls bodyLayouts locals'
      { local_ := locIdx, projection := .deref :: restProj } (.some targetBb) retVal =
      MirStepNode.unsupported := by
  unfold writeRawPtrIntrinsicReturn
  simp only [hGet, hPtr, hNoBor, hGlob, hMut]

/-! ### 2.5 Alignment, Null Guards, `isize::MAX`, Tree Borrows, Overlap & Two-Regime MMIO (`V08` — P1-1..P1-4) -/

theorem rawPtrNullAccessStep_nonvolatile_null_ub (isZeroSized : Bool) :
    rawPtrNullAccessStep? false isZeroSized true = .some (MirStepNode.fail .ub) := rfl

theorem rawPtrNullAccessStep_volatile_zst_null :
    rawPtrNullAccessStep? true true true = .none := rfl

theorem rawPtrNullAccessStep_volatile_nonzero_null :
    rawPtrNullAccessStep? true false true = .some MirStepNode.unsupported := rfl

theorem rawPtrIntAddrAccessStep_volatile_unsupported
    (mem : Memory) (ptrBytes : Nat) (ptrVal : Value) (addr : Nat)
    (hInt : rawAccessIntAddr? mem ptrBytes ptrVal = .some addr) :
    rawPtrIntAddrAccessStep? true mem ptrBytes ptrVal = .some MirStepNode.unsupported := by
  unfold rawPtrIntAddrAccessStep?
  simp only [hInt]

theorem rawPtrIntAddrAccessStep_nonvolatile_unexposed_ub
    (mem : Memory) (ptrBytes : Nat) (ptrVal : Value) (addr : Nat)
    (hInt : rawAccessIntAddr? mem ptrBytes ptrVal = .some addr)
    (hExp : mem.exposedAllocIds = .nil) :
    rawPtrIntAddrAccessStep? false mem ptrBytes ptrVal = .some (MirStepNode.fail .ub) := by
  unfold rawPtrIntAddrAccessStep?
  simp only [hInt, hExp]

theorem rawPtrIntAddrAccessStep_nonvolatile_exposed_unsupported
    (mem : Memory) (ptrBytes : Nat) (ptrVal : Value) (addr head : Nat) (tail : List Nat)
    (hInt : rawAccessIntAddr? mem ptrBytes ptrVal = .some addr)
    (hExp : mem.exposedAllocIds = head :: tail) :
    rawPtrIntAddrAccessStep? false mem ptrBytes ptrVal = .some MirStepNode.unsupported := by
  unfold rawPtrIntAddrAccessStep?
  simp only [hInt, hExp]

theorem checkKnownAllocAlign_weak_indeterminate
    (allocAlign effOff reqAlign : Nat)
    (hPos : Nat.blt 0 allocAlign = true)
    (hWeak : Nat.ble reqAlign allocAlign = false)
    (hMod : Nat.beq (Nat.mod effOff allocAlign) 0 = true) :
    checkKnownAllocAlign allocAlign effOff reqAlign = .unsupported := by
  unfold checkKnownAllocAlign
  simp only [hPos, hWeak, hMod]

theorem checkKnownAllocAlign_weak_definitely_misaligned
    (allocAlign effOff reqAlign : Nat)
    (hPos : Nat.blt 0 allocAlign = true)
    (hWeak : Nat.ble reqAlign allocAlign = false)
    (hMod : Nat.beq (Nat.mod effOff allocAlign) 0 = false) :
    checkKnownAllocAlign allocAlign effOff reqAlign = .ub := by
  unfold checkKnownAllocAlign
  simp only [hPos, hWeak, hMod]

theorem evalVolatileSetMemoryCall_null_ub
    (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal byteVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some true) :
    evalVolatileSetMemoryCall s target bodyLocalDecls bodyLayouts
      argOps [dstVal, byteVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalVolatileSetMemoryCall
  simp only [hNull]
  cases decodeVolatileSetByte? byteVal <;> cases decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal <;> rfl

theorem evalVolatileCopyCall_isize_overflow_ub
    (nonOverlapping : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal srcVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (dstNull srcNull : Bool) (count elemSize elemAlign : Nat) (elemTy : RigidTy)
    (hDstNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some dstNull)
    (hSrcNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some srcNull)
    (hCount : decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal = .ok count)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hLay :
      resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hNonZeroElem : Nat.beq elemSize 0 = false)
    (hOvf :
      Nat.ble (Nat.mul count elemSize)
        (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = false) :
    evalVolatileCopyCall nonOverlapping s target bodyLocalDecls bodyLayouts
      argOps [dstVal, srcVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalVolatileCopyCall
  simp only [hDstNull, hSrcNull, hCount, hPt, hSized, hLay, hNonZeroElem, hOvf]

theorem evalVolatileCopyCall_nonzero_null_ub
    (nonOverlapping : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal srcVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (dstNull srcNull : Bool) (count elemSize elemAlign : Nat) (elemTy : RigidTy)
    (hDstNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some dstNull)
    (hSrcNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some srcNull)
    (hCount : decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal = .ok count)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hLay :
      resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hNonZeroElem : Nat.beq elemSize 0 = false)
    (hInBounds :
      Nat.ble (Nat.mul count elemSize)
        (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true)
    (hNonZeroBytes : Nat.beq (Nat.mul count elemSize) 0 = false)
    (hEitherNull : Bool.or dstNull srcNull = true) :
    evalVolatileCopyCall nonOverlapping s target bodyLocalDecls bodyLayouts
      argOps [dstVal, srcVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalVolatileCopyCall
  simp only [hDstNull, hSrcNull, hCount, hPt, hSized, hLay, hNonZeroElem, hInBounds,
    hNonZeroBytes, Bool.not_false, hEitherNull, Bool.and_self]

theorem evalVolatileCopyCall_zero_count_misaligned_ub
    (nonOverlapping : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal srcVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (dstNull srcNull : Bool) (elemSize elemAlign : Nat) (elemTy : RigidTy)
    (hDstNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some dstNull)
    (hSrcNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) srcVal = .some srcNull)
    (hCount : decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal = .ok 0)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hLay :
      resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hNonZeroElem : Nat.beq elemSize 0 = false)
    (hMis :
      checkRawPtrAccessPairAligned s locals' bodyLocalDecls bodyLayouts dstVal srcVal elemAlign false = .ub) :
    evalVolatileCopyCall nonOverlapping s target bodyLocalDecls bodyLayouts
      argOps [dstVal, srcVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  have hmul : Nat.mul 0 elemSize = 0 := Nat.zero_mul elemSize
  have hle0 :
      Nat.ble 0 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = true := rfl
  have hbeq0 : Nat.beq 0 0 = true := rfl
  unfold evalVolatileCopyCall
  simp only [hDstNull, hSrcNull, hCount, hPt, hSized, hLay, hNonZeroElem, hmul, hle0, hbeq0,
    Bool.not_true, Bool.false_and, hMis]

theorem evalVolatileSetMemoryCall_isize_overflow_ub
    (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (dstVal byteVal countVal : Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx)
    (byteValNat count elemSize elemAlign : Nat) (elemTy : RigidTy)
    (hDstNull : isNullThinPtr s.memory (layoutPointerBytes bodyLayouts) dstVal = .some false)
    (hByte : decodeVolatileSetByte? byteVal = .ok byteValNat)
    (hCount : decodeUsizeArg? s.memory (layoutPointerBytes bodyLayouts) countVal = .ok count)
    (hPt : resolveIntrinsicPointeeTy? target bodyLocalDecls bodyLayouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hLay :
      resolveRawPtrElemLayout? bodyLocalDecls bodyLayouts elemTy
        (resolveIntrinsicPointeeFullTy bodyLocalDecls bodyLayouts argOps elemTy) = .some (elemSize, elemAlign))
    (hNonZeroElem : Nat.beq elemSize 0 = false)
    (hOvf :
      Nat.ble (Nat.mul count elemSize)
        (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes bodyLayouts)) 2) 1) = false) :
    evalVolatileSetMemoryCall s target bodyLocalDecls bodyLayouts
      argOps [dstVal, byteVal, countVal] locals' destination targetOpt = MirStepNode.fail .ub := by
  unfold evalVolatileSetMemoryCall
  simp only [hDstNull, hByte, hCount, hPt, hSized, hLay, hNonZeroElem, hOvf]

theorem volatileCopyDisjointCheck_overlap_allowed
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (dstPtr srcPtr : ProvenancePtr) (byteCount : Nat) :
    volatileCopyDisjointCheck false s locals bodyLocalDecls bodyLayouts dstPtr srcPtr byteCount =
      .ok () := rfl

theorem volatileCopyDisjointCheck_overlap_ub
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (dstPtr srcPtr : ProvenancePtr) (byteCount : Nat)
    (srcEp dstEp : ResolvedMemEndpoint)
    (hSrc : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts srcPtr = .ok srcEp)
    (hDst : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts dstPtr = .ok dstEp)
    (hSame : AllocKey.beq srcEp.allocKey dstEp.allocKey = true)
    (hOvl : rangesDisjoint srcEp.effOff byteCount dstEp.effOff byteCount = false) :
    volatileCopyDisjointCheck true s locals bodyLocalDecls bodyLayouts dstPtr srcPtr byteCount =
      .ub := by
  unfold volatileCopyDisjointCheck
  simp only [hSrc, hDst, hSame, hOvl]
  rfl

theorem readRawPtrEndpointBytes_tb_ub
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (p : ProvenancePtr) (accessLen : Nat)
    (ep : ResolvedMemEndpoint)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts p = .ok ep)
    (hChk : endpointAccessCheck ep accessLen = .ok ())
    (hTb : endpointBorrowsAfterRead s.memory ep accessLen = .none) :
    readRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts p accessLen = .ub := by
  unfold readRawPtrEndpointBytes
  simp only [hRes, hChk, hTb]

theorem writeRawPtrEndpointBytes_tb_ub
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (p : ProvenancePtr) (newBytes : List AbstractByte)
    (ep : ResolvedMemEndpoint)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts p = .ok ep)
    (hChk : endpointAccessCheck ep (length newBytes) = .ok ())
    (hWr : rawPtrEndpointWritable ep = true)
    (hTb : endpointBorrowsAfterWrite s.memory ep (length newBytes) = .none) :
    writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts p newBytes = .ub := by
  unfold writeRawPtrEndpointBytes
  simp only [hRes, hChk, hWr, hTb]

theorem divergingCallReturnStep_step_ub (s' : MachineState) :
    divergingCallReturnStep (MirStepNode.step s') = MirStepNode.fail .ub := rfl

theorem divergingCallReturnStep_fail_preserved (fk : FailureKind) :
    divergingCallReturnStep (MirStepNode.fail fk) = MirStepNode.fail fk := rfl

/-- In `V2026_08_01`, `Value` omits `.uninit` altogether, so `normalizeRawPtrLoadedValue?` is
unconditionally `.some v` (raw union/MaybeUninit bytes are carried inside `Value.aggregate`
raw-byte carriers). -/
theorem normalizeRawPtrLoadedValue_v08_id
    (layouts : LayoutTable) (ty : Ty) (bytes : List AbstractByte) (v : Value) :
    normalizeRawPtrLoadedValue? layouts ty bytes v = .some v := rfl

/-! ### 2.6 Concrete Non-Vacuity Fixtures & Instantiation Witnesses (`V08`) -/

def lay (sz al : Nat) (repr : BackendRepr) (f : FieldsShape)
    (vars : VariantsShape := .single 0) (uninh : Bool := false)
    (fl : List Nat := []) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨al⟩, backendRepr := repr, fields := f, variants := vars,
    isUninhabited := uninh, fieldLayouts := fl }

def wLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true, entries :=
    [ lay 0 1 .memory (.arbitrary [] [])                                                 -- 0: ()
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive                -- 1: u8
    , lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive        -- 2: u32
    , lay 0 1 .memory (.arbitrary [] []) .empty true                                     -- 3: Empty / !
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false []                                                                         -- 4: Dense2 { A=0, B=1 }
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false []                                                                         -- 5: Option<bool>
    , lay 4 4 (.scalar (.union (.int 32 false))) (.union 1)                              -- 6: MaybeUninit<u32>
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [2]                                                            -- 7: *mut u32
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [3]                                                            -- 8: *mut Empty
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [4]                                                            -- 9: *mut Dense2
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [6]                                                            -- 10: *mut MaybeUninit<u32>
    , lay 8 1 .memory (.array ⟨1⟩ 8) (.single 0) false [1]                               -- 11: [u8; 8]
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [0]                                                            -- 12: *mut ()
    , lay 8 8 (.scalar (.initialized (.int 64 false) ⟨0, 2 ^ 64 - 1⟩)) .primitive        -- 13: usize
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [1]                                                            -- 14: *mut u8
    ] }

def wMutGlobal (aid : Nat) (bs : List (Option UInt8)) (al : Nat := 4) : CapturedAllocation :=
  { allocId := aid, bytes := bs, relocations := [], align := ⟨al⟩, mutability := .mut }

def wImmGlobal (aid : Nat) (bs : List (Option UInt8)) (al : Nat := 4) : CapturedAllocation :=
  { allocId := aid, bytes := bs, relocations := [], align := ⟨al⟩, mutability := .not }

def wDecl (k : RigidTy) (lIdx : Nat) : LocalDecl :=
  { mutability := .mut, ty := { kind := k, layoutIdx := lIdx }, debugName := none }

def wUnitFnAbi : FnAbi :=
  { args := [], ret := { layout := lay 0 1 .memory (.arbitrary [] []), mode := .ignore },
    conv := .rust, canUnwind := true }

def wBody : CapturedMir :=
  { defPath := "vb::witness",
    phase := .runtimePostCleanup,
    role := .subject,
    argCount := 1,
    localDecls :=
      [ wDecl (.uint .u32) 2,
        wDecl (.rawPtr .mut (.uint .u32)) 7,
        wDecl (.rawPtr .mut (.adt "vb::Empty" [])) 8,
        wDecl (.rawPtr .mut (.adt "vb::Dense2" [])) 9,
        wDecl (.rawPtr .mut (.adt "vb::MaybeUninitU32" [])) 10,
        wDecl (.tuple []) 0,
        wDecl (.array (.uint .u8) 8) 11,
        wDecl (.rawPtr .mut (.uint .u32)) 7,
        wDecl (.rawPtr .mut (.tuple [])) 12,
        wDecl (.adt "vb::Dense2" []) 4,
        wDecl (.rawPtr .mut .never) 8,
        wDecl (.adt "vb::MaybeUninitU32" []) 6 ],
    basicBlocks := [],
    fnAbi := wUnitFnAbi,
    layouts := wLayouts,
    allocations :=
      [ wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
        wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
        wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 1,
        wMutGlobal 103 [some 2, some 1] 1,
        wMutGlobal 104 [some 0x42, none, none, none] 4,
        wMutGlobal 105 [some 0, some 0, some 0, some 0] 4 ] }

def wState : MachineState :=
  { frame :=
      { blockIdx := 0, stmtIdx := 0,
        locals :=
          [ .uninit,
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨103, 0⟩ 8),
            .init (.ptr ⟨104, 0⟩ 8),
            .uninit,
            .init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
                                 .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]),
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨101, 0⟩ 8),
            .uninit,
            .init (.ptr ⟨100, 0⟩ 8),
            .uninit ] },
    memory :=
      { emptyMemory with
        globals := wBody.allocations,
        borrows :=
          [ { tag := 1, targetLocal := 6, targetProjection := [], perm := .disabled,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 2, targetLocal := 6, targetProjection := [], perm := .frozen,
              rangeOffset := 0, rangeLen := 8, protector := .some 9,
              targetFrameDepth := 0, allocDead := false },
            { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
        activeProtectors := [9] } }

theorem witness_static_mut_volatile_store_then_load :
    ∃ s1 s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.copy { local_ := 1, projection := [] },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.copy { local_ := 1, projection := [] }]
            { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩)) := by
  refine ⟨_, _, rfl, rfl, rfl⟩

theorem witness_dispatch_theorems_non_vacuity :
    (∃ s1,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.copy { local_ := 1, projection := [] }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      get? s1.frame.locals 0 = .some (.init (.scalar ⟨0, 4⟩))) ∧
    (∃ s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.copy { local_ := 1, projection := [] }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0, 4⟩))) ∧
    (evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.copy { local_ := 1, projection := [] }]
          { local_ := 0, projection := [] } .none .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub) ∧
    (∃ sNext,
      let calleeBody : CapturedMir := { wBody with defPath := "core::ptr::read_unaligned" }
      let sLinked : MachineState := { wState with memory := { wState.memory with callees := [calleeBody] } }
      evalTerminator sLinked
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [])
            [.copy { local_ := 1, projection := [] }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step sNext) := by
  have h1 := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load"
      [.uint .u32] [.copy { local_ := 1, projection := [] }]
      { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals .volatileLoad _
      rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
  have h2 := evalTerminator_unlinked_ptr_access wState "core::ptr::read_unaligned"
      [.uint .u32] [.copy { local_ := 1, projection := [] }]
      { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals _
      rfl rfl rfl rfl rfl rfl rfl rfl
  have hDiv := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load"
      [.uint .u32] [.copy { local_ := 1, projection := [] }]
      { local_ := 0, projection := [] } .none .continue_ "" (.some wBody)
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals .volatileLoad _
      rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
  have hLinked := evalTerminator_linked_callee_precedence
      { wState with memory := { wState.memory with callees := [{ wBody with defPath := "core::ptr::read_unaligned" }] } }
      "core::ptr::read_unaligned" [] [.copy { local_ := 1, projection := [] }]
      { local_ := 0, projection := [] } 1 .continue_ "" wBody
      { wBody with defPath := "core::ptr::read_unaligned" }
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals rfl rfl
  refine ⟨?c1, ?c2, ?c3, ⟨_, hLinked⟩⟩
  case c1 =>
    rw [h1]
    refine ⟨?s1, ?hs1, ?hl1⟩
    case hs1 => rfl
    case hl1 => rfl
  case c2 =>
    rw [h2]
    refine ⟨?s2, ?hs2, ?hl2⟩
    case hs2 => rfl
    case hl2 => rfl
  case c3 =>
    rw [hDiv]
    rfl

theorem witness_uninhabited_non_vacuity :
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.adt "vb::Empty" []])
          [.copy { local_ := 2, projection := [] }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.adt "vb::Empty" []])
          [.copy { local_ := 2, projection := [] },
           .constant { ty := { kind := .adt "vb::Empty" [], layoutIdx := 3 }, val := .zeroSized }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.never])
          [.copy { local_ := 10, projection := [] }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    evalRawPtrLoadCall true true wState (directTarget "core::intrinsics::volatile_load" [.never])
      wBody.localDecls wLayouts [.copy { local_ := 10, projection := [] }]
      [.ptr ⟨100, 0⟩ 8] wState.frame.locals
      { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalRawPtrStoreCall true true wState (directTarget "core::intrinsics::volatile_store" [.adt "vb::Empty" []])
      wBody.localDecls wLayouts [.copy { local_ := 2, projection := [] }]
      [.ptr ⟨100, 0⟩ 8, .unit] wState.frame.locals
      { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    validateTypedBytes wState.memory wBody.localDecls wLayouts 16 { kind := .never, layoutIdx := 3 } [] = .ub ∧
    validateTypedBytesForLayoutIdx wState.memory wLayouts 16 3 [] = .ub ∧
    validateTypedBytesForLayoutIdx wState.memory
      { wLayouts with entries := [lay 0 1 .memory (.arbitrary [] []) .empty false] } 16 0 [] = .ub := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact evalRawPtrLoadCall_uninhabited_ub true true wState
      (directTarget "core::intrinsics::volatile_load" [.never])
      wBody.localDecls wLayouts [.copy { local_ := 10, projection := [] }]
      (.ptr ⟨100, 0⟩ 8) wState.frame.locals
      { local_ := 5, projection := [] } (.some 1) false .never rfl rfl rfl rfl
  · exact evalRawPtrStoreCall_uninhabited_ub true true wState
      (directTarget "core::intrinsics::volatile_store" [.adt "vb::Empty" []])
      wBody.localDecls wLayouts [.copy { local_ := 2, projection := [] }]
      (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals
      { local_ := 5, projection := [] } (.some 1) false (.adt "vb::Empty" []) rfl rfl rfl rfl
  · exact validateTypedBytes_never_ub wState.memory wBody.localDecls wLayouts 15
      { kind := .never, layoutIdx := 3 } [] rfl rfl
  · exact validateTypedBytesForLayoutIdx_uninhabited_ub wState.memory wLayouts 15 3
      (lay 0 1 .memory (.arbitrary [] []) .empty true) [] rfl rfl rfl rfl
  · exact validateTypedBytesForLayoutIdx_empty_variants_ub wState.memory
      { wLayouts with entries := [lay 0 1 .memory (.arbitrary [] []) .empty false] } 15 0
      (lay 0 1 .memory (.arbitrary [] []) .empty false) [] rfl rfl rfl rfl rfl rfl

theorem witness_multi_variant_non_vacuity :
    let lDense2 := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []])
      false []
    let lOptBool := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
      false []
    validateMultiVariantTagBytes wState.memory wLayouts lOptBool (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init 3 none] = .ub ∧
    validateMultiVariantTagBytes wState.memory wLayouts lOptBool (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init 1 none] = .unsupported ∧
    validateMultiVariantTagBytes wState.memory wLayouts lDense2 (.initialized (.int 8 false) ⟨0, 1⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 2 none] = .ub ∧
    decodeRawPtrLoadValue wState.memory wBody.localDecls wLayouts
      { kind := .adt "vb::Dense2" [], layoutIdx := 4 } [.init 2 none] = .ub ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::ptr::read_unaligned" [.adt "vb::Dense2" []])
          [.copy { local_ := 3, projection := [] }]
          { local_ := 9, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::ptr::read_unaligned" [.adt "vb::Dense2" []])
          [.constant { ty := { kind := .rawPtr .not (.adt "vb::Dense2" []), layoutIdx := 9 },
                       val := .scalar (.ptr ⟨103, 1⟩ 8) }]
          { local_ := 9, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.unsupported ∧
    validateMultiVariantTagBytes wState.memory wLayouts lDense2 (.initialized (.int 8 false) ⟨0, 1⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 1 none] = .valid ∧
    decodeFieldlessEnumBytes? wLayouts lDense2 [.init 1 none] = .none ∧
    encodeFieldlessEnumValue? wLayouts lDense2 (.aggregate 1 .nil) = .none ∧
    decodeRawPtrLoadValue wState.memory wBody.localDecls wLayouts
      { kind := .adt "vb::Dense2" [], layoutIdx := 4 } [.init 1 none] = .unsupported ∧
    validateMultiVariantValue wLayouts lOptBool (.initialized (.int 8 false) ⟨0, 2⟩)
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] (.aggregate 2 .nil) = .ub ∧
    validateMultiVariantValue wLayouts lOptBool (.initialized (.int 8 false) ⟨0, 2⟩)
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] (.aggregate 1 [.scalar ⟨1, 1⟩]) = .unsupported := by
  dsimp only
  have hTagOob : validateMultiVariantTagBytes wState.memory wLayouts
      (lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false [])
      (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []] [.init 2 none] = .ub :=
    validateMultiVariantTagBytes_invalid_tag_ub wState.memory wLayouts _ (.int 8 false) ⟨0, 1⟩ 0
      [.arbitrary [] [], .arbitrary [] []] [.init 2 none] [.init 2 none] 0 1 rfl rfl
  have hValOob : validateTypedBytes wState.memory wBody.localDecls wLayouts defaultCodecFuel
      { kind := .adt "vb::Dense2" [], layoutIdx := 4 } [.init 2 none] = .ub :=
    validateMultiVariantTagBytes_to_validateTypedBytes_ub wState.memory wBody.localDecls wLayouts
      15 "vb::Dense2" [] 4 _ (.initialized (.int 8 false) ⟨0, 1⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 2 none]
      rfl rfl rfl rfl rfl rfl rfl hTagOob
  have hDecOob : decodeRawPtrLoadValue wState.memory wBody.localDecls wLayouts
      { kind := .adt "vb::Dense2" [], layoutIdx := 4 } [.init 2 none] = .ub :=
    decodeRawPtrLoadValue_validate_ub wState.memory wBody.localDecls wLayouts
      { kind := .adt "vb::Dense2" [], layoutIdx := 4 } [.init 2 none] hValOob
  have hTermOob : evalTerminator wState
      { kind := .call (fnItemOp "core::ptr::read_unaligned" [.adt "vb::Dense2" []])
          [.copy { local_ := 3, projection := [] }]
          { local_ := 9, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub := by
    have hUnl := evalTerminator_unlinked_ptr_access wState "core::ptr::read_unaligned"
      [.adt "vb::Dense2" []] [.copy { local_ := 3, projection := [] }]
      { local_ := 9, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.ptr ⟨103, 0⟩ 8] wState.frame.locals _ rfl rfl rfl rfl rfl rfl rfl rfl
    rw [hUnl]
    exact evalRawPtrLoadCall_decode_ub false false wState
      (directTarget "core::ptr::read_unaligned" [.adt "vb::Dense2" []])
      wBody.localDecls wLayouts [.copy { local_ := 3, projection := [] }] ⟨103, 0⟩ 8
      wState.frame.locals { local_ := 9, projection := [] } (.some 1)
      (.adt "vb::Dense2" []) 1 1 wState.memory.borrows [.init 2 none]
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hDecOob
  refine ⟨?_, ?_, hTagOob, hDecOob, hTermOob, rfl, ?_, decodeFieldlessEnumBytes_v08_fail_closed wLayouts _ _,
          encodeFieldlessEnumValue_v08_fail_closed wLayouts _ 1 .nil, rfl, ?_, ?_⟩
  · exact validateMultiVariantTagBytes_invalid_tag_ub wState.memory wLayouts _ (.int 8 false) ⟨0, 2⟩ 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init 3 none] [.init 3 none] 0 1 rfl rfl
  · exact validateMultiVariantTagBytes_payload_unsupported wState.memory wLayouts _ (.int 8 false) ⟨0, 2⟩ 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init 1 none] [.init 1 none] 0 1 rfl rfl rfl
  · exact validateMultiVariantTagBytes_v08_dense_valid wState.memory wLayouts _ (.int 8 false) ⟨0, 1⟩ 0
      [.arbitrary [] [], .arbitrary [] []] [.init 1 none] [.init 1 none] 0 1 rfl rfl rfl rfl
  · exact validateMultiVariantValue_oob_ub wLayouts _ _ [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] 2 .nil rfl
  · exact validateMultiVariantValue_payload_unsupported wLayouts _ _
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] 1 [.scalar ⟨1, 1⟩] [⟨0⟩] [0] rfl rfl rfl rfl

theorem witness_p0_2_and_p1_non_vacuity :
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.ptr ⟨101, 0⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    writeRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨101, 0⟩
      [.init 7 none, .init 0 none, .init 0 none, .init 0 none] = .ub ∧
    (∃ ep, resolveLiveMemEndpoint wState wState.frame.locals wBody.localDecls wLayouts ⟨101, 0⟩ = .ok ep ∧
      commitRootAbstractBytes wState.memory wState.frame.locals ep
        [.init 7 none, .init 0 none, .init 0 none, .init 0 none] = .ub) ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 7, projection := [.deref] } (.some 1) (.scalar ⟨1, 4⟩) = MirStepNode.fail .ub ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 8, projection := [.deref] } (.some 1) .unit = MirStepNode.unsupported ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 1, projection := [.deref] } (.some 1) (.scalar ⟨1, 4⟩) = MirStepNode.unsupported ∧
    evalVolatileSetMemoryCall wState (directTarget "core::intrinsics::volatile_set_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.scalar ⟨0, 8⟩, .scalar ⟨0, 1⟩, .scalar ⟨0, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalVolatileCopyCall false wState (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.ptr ⟨100, 0⟩ 8, .ptr ⟨100, 0⟩ 8, .scalar ⟨2 ^ 62, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalVolatileCopyCall false wState (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.scalar ⟨0, 8⟩, .ptr ⟨100, 0⟩ 8, .scalar ⟨1, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalVolatileCopyCall false wState (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.ptr ⟨100, 1⟩ 8, .ptr ⟨100, 0⟩ 8, .scalar ⟨0, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    evalVolatileSetMemoryCall wState (directTarget "core::intrinsics::volatile_set_memory" [.uint .u32])
      wBody.localDecls wLayouts [] [.ptr ⟨100, 0⟩ 8, .scalar ⟨0, 1⟩, .scalar ⟨2 ^ 62, 8⟩]
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
    checkKnownAllocAlign 2 0 4 = .unsupported ∧
    checkKnownAllocAlign 2 1 4 = .ub ∧
    readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨1, 0⟩ 1 = .ub ∧
    writeRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ [.init 9 none] = .ub ∧
    volatileCopyDisjointCheck true wState wState.frame.locals wBody.localDecls wLayouts ⟨102, 2⟩ ⟨102, 0⟩ 4 = .ub ∧
    volatileCopyDisjointCheck false wState wState.frame.locals wBody.localDecls wLayouts ⟨102, 2⟩ ⟨102, 0⟩ 4 = .ok () ∧
    rawPtrIntAddrAccessStep? true wState.memory 8 (.scalar ⟨0x1000, 8⟩) = .some MirStepNode.unsupported ∧
    rawPtrIntAddrAccessStep? false wState.memory 8 (.scalar ⟨0x1000, 8⟩) = .some (MirStepNode.fail .ub) ∧
    rawPtrIntAddrAccessStep? false { wState.memory with exposedAllocIds := [100] } 8 (.scalar ⟨0x1000, 8⟩) =
      .some MirStepNode.unsupported ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.int ⟨0x1000, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.unsupported ∧
    evalTerminator wState
      { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.int ⟨0x1000, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" }
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ s1,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_set_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
             .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 100).map (·.bytes) =
        .some [some 0xAB, some 0xAB, some 0xAB, some 0xAB]) ∧
    (∃ s1 s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::unaligned_volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        { kind := .call (fnItemOp "core::intrinsics::unaligned_volatile_load" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
            { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.unsupported ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.fail .ub) ∧
    (evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.unsupported ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.fail .ub ∧
      (∃ sZst,
        evalTerminator wState
          { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.tuple []])
              [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
              { local_ := 5, projection := [] } (.some 1) .continue_,
            span := "" }
          (.some wBody) = MirStepNode.step sZst ∧
        get? sZst.frame.locals 5 = .some (.init .unit)) ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::write_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.fail .ub ∧
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.unsupported ∧
      (∃ sZstS,
        evalTerminator wState
          { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.tuple []])
              [.constant { ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) },
               .constant { ty := { kind := .tuple [], layoutIdx := 0 }, val := .zeroSized }]
              { local_ := 5, projection := [] } (.some 1) .continue_,
            span := "" }
          (.some wBody) = MirStepNode.step sZstS)) ∧
    (∃ s1 s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.adt "vb::MaybeUninitU32" []])
            [.copy { local_ := 4, projection := [] }]
            { local_ := 11, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.adt "vb::MaybeUninitU32" []])
            [.constant { ty := { kind := .rawPtr .mut (.adt "vb::MaybeUninitU32" []), layoutIdx := 10 },
                         val := .scalar (.ptr ⟨105, 0⟩ 8) },
             .copy { local_ := 11, projection := [] }]
            { local_ := 5, projection := [] } (.some 2) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      (lookupGlobalAlloc s2.memory.globals 105).map (·.bytes) =
        .some [some 0x42, none, none, none] ∧
      let vLive : Value := .aggregate 0 [.unit,
        .aggregate 0 [.scalar ⟨0x42, 1⟩, .scalar ⟨0, 0⟩, .scalar ⟨0, 0⟩, .scalar ⟨0, 0⟩]]
      get? s1.frame.locals 11 = .some (.init vLive) ∧
      normalizeRawPtrLoadedValue? wLayouts { kind := .adt "vb::MaybeUninitU32" [], layoutIdx := 6 }
        [.init 0x42 none, .uninit, .uninit, .uninit] vLive = .some vLive) := by
  refine ⟨rfl,
          writeRawPtrEndpointBytes_immutable_global_ub wState wState.frame.locals wBody.localDecls wLayouts
            ⟨101, 0⟩ [.init 7 none, .init 0 none, .init 0 none, .init 0 none] _
            (wImmGlobal 101 [some 1, some 0, some 0, some 0] 4) rfl rfl rfl rfl,
          ⟨_, rfl,
           commitRootAbstractBytes_immutable_global_ub wState.memory wState.frame.locals _
             (wImmGlobal 101 [some 1, some 0, some 0, some 0] 4)
             [.init 7 none, .init 0 none, .init 0 none, .init 0 none] rfl rfl rfl⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          checkKnownAllocAlign_weak_indeterminate 2 0 4 rfl rfl rfl,
          checkKnownAllocAlign_weak_definitely_misaligned 2 1 4 rfl rfl rfl,
          readRawPtrEndpointBytes_tb_ub wState wState.frame.locals wBody.localDecls wLayouts ⟨1, 0⟩ 1 _
            rfl rfl rfl,
          writeRawPtrEndpointBytes_tb_ub wState wState.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩
            [.init 9 none] _ rfl rfl rfl rfl,
          volatileCopyDisjointCheck_overlap_ub wState wState.frame.locals wBody.localDecls wLayouts
            ⟨102, 2⟩ ⟨102, 0⟩ 4 _ _ rfl rfl rfl rfl,
          volatileCopyDisjointCheck_overlap_allowed wState wState.frame.locals wBody.localDecls wLayouts
            ⟨102, 2⟩ ⟨102, 0⟩ 4,
          rawPtrIntAddrAccessStep_volatile_unsupported wState.memory 8 (.scalar ⟨0x1000, 8⟩) 0x1000 rfl,
          rawPtrIntAddrAccessStep_nonvolatile_unexposed_ub wState.memory 8 (.scalar ⟨0x1000, 8⟩) 0x1000 rfl rfl,
          rawPtrIntAddrAccessStep_nonvolatile_exposed_unsupported
            { wState.memory with exposedAllocIds := [100] } 8 (.scalar ⟨0x1000, 8⟩) 0x1000 100 [] rfl rfl,
          ?hMmioVol, ?hMmioNv, ?hVolSet, ?hUnalVol, ?hNullLifts, ?hMaybe⟩
  case hNullLifts =>
    have hNullVolLoad : evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" } (.some wBody) = MirStepNode.unsupported := by
      have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩] wState.frame.locals .volatileLoad _
        rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
      rw [hD]
      exact (evalRawPtrLoadCall_null_three_regime true true wState
        (directTarget "core::intrinsics::volatile_load" [.uint .u32]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
        (.scalar ⟨0, 8⟩) wState.frame.locals { local_ := 0, projection := [] } (.some 1)
        (.uint .u32) 4 4 rfl rfl rfl rfl rfl rfl).2.1 rfl rfl
    have hNullNvLoad : evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
            { local_ := 0, projection := [] } (.some 1) .continue_,
          span := "" } (.some wBody) = MirStepNode.fail .ub := by
      have hU := evalTerminator_unlinked_ptr_access wState "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩] wState.frame.locals _ rfl rfl rfl rfl rfl rfl rfl rfl
      rw [hU]
      exact (evalRawPtrLoadCall_null_three_regime false false wState
        (directTarget "core::ptr::read_unaligned" [.uint .u32]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
        (.scalar ⟨0, 8⟩) wState.frame.locals { local_ := 0, projection := [] } (.some 1)
        (.uint .u32) 4 4 rfl rfl rfl rfl rfl rfl).1 rfl
    have hNullZstLoad : ∃ sZst,
        evalTerminator wState
          { kind := .call (fnItemOp "core::intrinsics::volatile_load" [.tuple []])
              [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
              { local_ := 5, projection := [] } (.some 1) .continue_,
            span := "" } (.some wBody) = MirStepNode.step sZst ∧
        get? sZst.frame.locals 5 = .some (.init .unit) := by
      have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load" [.tuple []]
        [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 5, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩] wState.frame.locals .volatileLoad _
        rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
      have hL := (evalRawPtrLoadCall_null_three_regime true true wState
        (directTarget "core::intrinsics::volatile_load" [.tuple []]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
        (.scalar ⟨0, 8⟩) wState.frame.locals { local_ := 5, projection := [] } (.some 1)
        (.tuple []) 0 1 rfl rfl rfl rfl rfl rfl).2.2 rfl rfl .unit rfl rfl
      have hStep := hD.trans hL
      rw [hStep]
      exact ⟨_, rfl, rfl⟩
    have hNullNvStore : evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::write_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some wBody) = MirStepNode.fail .ub := by
      have hU := evalTerminator_unlinked_ptr_access wState "core::ptr::write_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        { local_ := 5, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩, .scalar ⟨1, 4⟩] wState.frame.locals _ rfl rfl rfl rfl rfl rfl rfl rfl
      rw [hU]
      exact (evalRawPtrStoreCall_null_three_regime false false wState
        (directTarget "core::ptr::write_unaligned" [.uint .u32]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        (.scalar ⟨0, 8⟩) (.scalar ⟨1, 4⟩) wState.frame.locals { local_ := 5, projection := [] } (.some 1)
        (.uint .u32) 4 4 [.init 1 none, .init 0 none, .init 0 none, .init 0 none]
        rfl rfl rfl rfl rfl rfl rfl).1 rfl
    have hNullVolStore : evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some wBody) = MirStepNode.unsupported := by
      have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_store" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        { local_ := 5, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩, .scalar ⟨1, 4⟩] wState.frame.locals .volatileStore _
        rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
      rw [hD]
      exact (evalRawPtrStoreCall_null_three_regime true true wState
        (directTarget "core::intrinsics::volatile_store" [.uint .u32]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        (.scalar ⟨0, 8⟩) (.scalar ⟨1, 4⟩) wState.frame.locals { local_ := 5, projection := [] } (.some 1)
        (.uint .u32) 4 4 [.init 1 none, .init 0 none, .init 0 none, .init 0 none]
        rfl rfl rfl rfl rfl rfl rfl).2.1 rfl rfl
    have hNullZstStore : ∃ sZstS,
        evalTerminator wState
          { kind := .call (fnItemOp "core::intrinsics::volatile_store" [.tuple []])
              [.constant { ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) },
               .constant { ty := { kind := .tuple [], layoutIdx := 0 }, val := .zeroSized }]
              { local_ := 5, projection := [] } (.some 1) .continue_,
            span := "" } (.some wBody) = MirStepNode.step sZstS := by
      have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_store" [.tuple []]
        [.constant { ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .tuple [], layoutIdx := 0 }, val := .zeroSized }]
        { local_ := 5, projection := [] } (.some 1) .continue_ "" (.some wBody)
        [.scalar ⟨0, 8⟩, .unit] wState.frame.locals .volatileStore _
        rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
      have hS := (evalRawPtrStoreCall_null_three_regime true true wState
        (directTarget "core::intrinsics::volatile_store" [.tuple []]) wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .tuple [], layoutIdx := 0 }, val := .zeroSized }]
        (.scalar ⟨0, 8⟩) .unit wState.frame.locals { local_ := 5, projection := [] } (.some 1)
        (.tuple []) 0 1 [] rfl rfl rfl rfl rfl rfl rfl).2.2 rfl rfl rfl
      have hStep := hD.trans hS
      rw [hStep]
      exact ⟨_, rfl⟩
    exact ⟨hNullVolLoad, hNullNvLoad, hNullZstLoad, hNullNvStore, hNullVolStore, hNullZstStore⟩
  case hMaybe =>
    exact ⟨_, _, rfl, rfl, rfl, rfl, normalizeRawPtrLoadedValue_v08_id _ _ _ _⟩
  · exact writeRawPtrIntrinsicReturn_global_deref_imm_nonzero_ub wState wBody.localDecls wLayouts
      wState.frame.locals 7 [] 1 (.scalar ⟨1, 4⟩) (.ptr ⟨101, 0⟩ 8) ⟨101, 0⟩
      (wImmGlobal 101 [some 1, some 0, some 0, some 0] 4)
      { kind := .uint .u32, layoutIdx := 2 } 4 rfl rfl rfl rfl rfl rfl rfl rfl
  · exact writeRawPtrIntrinsicReturn_global_deref_imm_zst_unsupported wState wBody.localDecls wLayouts
      wState.frame.locals 8 [] 1 .unit (.ptr ⟨101, 0⟩ 8) ⟨101, 0⟩
      (wImmGlobal 101 [some 1, some 0, some 0, some 0] 4)
      { kind := .tuple [], layoutIdx := 0 } rfl rfl rfl rfl rfl rfl rfl
  · exact writeRawPtrIntrinsicReturn_global_deref_mut_unsupported wState wBody.localDecls wLayouts
      wState.frame.locals 1 [] 1 (.scalar ⟨1, 4⟩) (.ptr ⟨100, 0⟩ 8) ⟨100, 0⟩
      (wMutGlobal 100 [some 0, some 0, some 0, some 0] 4) rfl rfl rfl rfl rfl
  · exact evalVolatileSetMemoryCall_null_ub wState
      (directTarget "core::intrinsics::volatile_set_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.scalar ⟨0, 8⟩) (.scalar ⟨0, 1⟩) (.scalar ⟨0, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1) rfl
  · exact evalVolatileCopyCall_isize_overflow_ub false wState
      (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.ptr ⟨100, 0⟩ 8) (.ptr ⟨100, 0⟩ 8) (.scalar ⟨2 ^ 62, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1)
      false false (2 ^ 62) 4 4 (.uint .u32) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact evalVolatileCopyCall_nonzero_null_ub false wState
      (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.scalar ⟨0, 8⟩) (.ptr ⟨100, 0⟩ 8) (.scalar ⟨1, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1)
      true false 1 4 4 (.uint .u32) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact evalVolatileCopyCall_zero_count_misaligned_ub false wState
      (directTarget "core::intrinsics::volatile_copy_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.ptr ⟨100, 1⟩ 8) (.ptr ⟨100, 0⟩ 8) (.scalar ⟨0, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1)
      false false 4 4 (.uint .u32) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact evalVolatileSetMemoryCall_isize_overflow_ub wState
      (directTarget "core::intrinsics::volatile_set_memory" [.uint .u32])
      wBody.localDecls wLayouts [] (.ptr ⟨100, 0⟩ 8) (.scalar ⟨0, 1⟩) (.scalar ⟨2 ^ 62, 8⟩)
      wState.frame.locals { local_ := 5, projection := [] } (.some 1)
      0 (2 ^ 62) 4 4 (.uint .u32) rfl rfl rfl rfl rfl rfl rfl rfl
  case hMmioVol =>
    have hD := evalTerminator_direct_volatile_intrinsic wState "core::intrinsics::volatile_load"
      [.uint .u32]
      [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
      { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.scalar ⟨0x1000, 8⟩] wState.frame.locals .volatileLoad _
      rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl
    rw [hD]
    exact (evalRawPtrLoadCall_int_addr_two_regime true true wState
      (directTarget "core::intrinsics::volatile_load" [.uint .u32]) wBody.localDecls wLayouts
      [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
      0x1000 8 wState.frame.locals { local_ := 0, projection := [] } (.some 1) (.uint .u32) 4 4
      rfl rfl rfl rfl rfl rfl rfl rfl rfl).1 rfl
  case hMmioNv =>
    have hU := evalTerminator_unlinked_ptr_access wState "core::ptr::read_unaligned"
      [.uint .u32]
      [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
      { local_ := 0, projection := [] } (.some 1) .continue_ "" (.some wBody)
      [.scalar ⟨0x1000, 8⟩] wState.frame.locals _
      rfl rfl rfl rfl rfl rfl rfl rfl
    rw [hU]
    exact (evalRawPtrLoadCall_int_addr_two_regime false false wState
      (directTarget "core::ptr::read_unaligned" [.uint .u32]) wBody.localDecls wLayouts
      [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
      0x1000 8 wState.frame.locals { local_ := 0, projection := [] } (.some 1) (.uint .u32) 4 4
      rfl rfl rfl rfl rfl rfl rfl rfl rfl).2 rfl rfl
  case hVolSet =>
    exact ⟨_, rfl, rfl⟩
  case hUnalVol =>
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

theorem witness_volatile_copy_memory_overlap_and_arg_order :
    ∃ s1,
      evalTerminator wState
        { kind := .call (fnItemOp "core::intrinsics::volatile_copy_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
             .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8] := by
  exact ⟨_, rfl, rfl⟩

theorem witness_unlinked_write_then_read_unaligned :
    ∃ s1 s2,
      evalTerminator wState
        { kind := .call (fnItemOp "core::ptr::write_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        { kind := .call (fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
            { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" }
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) := by
  exact ⟨_, _, rfl, rfl, rfl⟩

end V08

/-! ## Part 3. `V2026_06_01 ↔ V2026_08_01` Lockstep Parity -/

namespace Parity

/-- Shared classification tag across `V2026_06_01` and `V2026_08_01` for the 7 volatile
intrinsics and 4 unlinked `core::ptr` helpers. -/
inductive VolatileOpTag : Type where
  | volatileLoad | unalignedVolatileLoad
  | volatileStore | unalignedVolatileStore
  | volatileCopyNonOverlapping | volatileCopy | volatileSet
  | ptrReadUnaligned | ptrWriteUnaligned | ptrReadVolatile | ptrWriteVolatile
  deriving DecidableEq, Repr

def intrTag06 : Option Trusted.Rustc.V2026_06_01.MirSemantics.RustIntrinsicKind → Option VolatileOpTag
  | .some .volatileLoad => .some .volatileLoad
  | .some .unalignedVolatileLoad => .some .unalignedVolatileLoad
  | .some .volatileStore => .some .volatileStore
  | .some .unalignedVolatileStore => .some .unalignedVolatileStore
  | .some .volatileCopyNonOverlappingMemory => .some .volatileCopyNonOverlapping
  | .some .volatileCopyMemory => .some .volatileCopy
  | .some .volatileSetMemory => .some .volatileSet
  | _ => .none

def unlinkedTag06 : Option Trusted.Rustc.V2026_06_01.MirSemantics.UnlinkedPtrAccessKind → Option VolatileOpTag
  | .some .readUnaligned => .some .ptrReadUnaligned
  | .some .writeUnaligned => .some .ptrWriteUnaligned
  | .some .readVolatile => .some .ptrReadVolatile
  | .some .writeVolatile => .some .ptrWriteVolatile
  | .none => .none

def tag06 (defPath : String) : Option VolatileOpTag :=
  match intrTag06 (Trusted.Rustc.V2026_06_01.MirSemantics.classifyRustIntrinsic? defPath) with
  | .some t => .some t
  | .none => unlinkedTag06 (Trusted.Rustc.V2026_06_01.MirSemantics.classifyUnlinkedPtrAccess? defPath)

def intrTag08 : Option Trusted.Rustc.V2026_08_01.MirSemantics.RustIntrinsicKind → Option VolatileOpTag
  | .some .volatileLoad => .some .volatileLoad
  | .some .unalignedVolatileLoad => .some .unalignedVolatileLoad
  | .some .volatileStore => .some .volatileStore
  | .some .unalignedVolatileStore => .some .unalignedVolatileStore
  | .some .volatileCopyNonOverlappingMemory => .some .volatileCopyNonOverlapping
  | .some .volatileCopyMemory => .some .volatileCopy
  | .some .volatileSetMemory => .some .volatileSet
  | _ => .none

def unlinkedTag08 : Option Trusted.Rustc.V2026_08_01.MirSemantics.UnlinkedPtrAccessKind → Option VolatileOpTag
  | .some .readUnaligned => .some .ptrReadUnaligned
  | .some .writeUnaligned => .some .ptrWriteUnaligned
  | .some .readVolatile => .some .ptrReadVolatile
  | .some .writeVolatile => .some .ptrWriteVolatile
  | .none => .none

def tag08 (defPath : String) : Option VolatileOpTag :=
  match intrTag08 (Trusted.Rustc.V2026_08_01.MirSemantics.classifyRustIntrinsic? defPath) with
  | .some t => .some t
  | .none => unlinkedTag08 (Trusted.Rustc.V2026_08_01.MirSemantics.classifyUnlinkedPtrAccess? defPath)

private theorem listByteEq_parity : ∀ (xs ys : List UInt8),
    Trusted.Rustc.V2026_08_01.MirSemantics.listByteEq xs ys =
    Trusted.Rustc.V2026_06_01.MirSemantics.listByteEq xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    unfold Trusted.Rustc.V2026_08_01.MirSemantics.listByteEq
    unfold Trusted.Rustc.V2026_06_01.MirSemantics.listByteEq
    cases Nat.beq x.toBitVec.toNat y.toBitVec.toNat
    · rfl
    · exact listByteEq_parity xs ys

private theorem stringEq_parity (a b : String) :
    Trusted.Rustc.V2026_08_01.MirSemantics.stringEq a b =
    Trusted.Rustc.V2026_06_01.MirSemantics.stringEq a b :=
  listByteEq_parity _ _

/-- `V06` and `V08` classify every `DefPath` identically across all 11 volatile/raw-ptr paths. -/
theorem classify_lockstep_parity (defPath : String) : tag08 defPath = tag06 defPath := by
  have hIntr :
      intrTag08 (Trusted.Rustc.V2026_08_01.MirSemantics.classifyRustIntrinsic? defPath) =
      intrTag06 (Trusted.Rustc.V2026_06_01.MirSemantics.classifyRustIntrinsic? defPath) := by
    unfold Trusted.Rustc.V2026_08_01.MirSemantics.classifyRustIntrinsic?
    unfold Trusted.Rustc.V2026_06_01.MirSemantics.classifyRustIntrinsic?
    simp only [stringEq_parity]
    repeat (first | rfl | (split <;> (rename_i heq; rw [heq]; clear heq)))
  have hUnl :
      unlinkedTag08 (Trusted.Rustc.V2026_08_01.MirSemantics.classifyUnlinkedPtrAccess? defPath) =
      unlinkedTag06 (Trusted.Rustc.V2026_06_01.MirSemantics.classifyUnlinkedPtrAccess? defPath) := by
    unfold Trusted.Rustc.V2026_08_01.MirSemantics.classifyUnlinkedPtrAccess?
    unfold Trusted.Rustc.V2026_06_01.MirSemantics.classifyUnlinkedPtrAccess?
    simp only [stringEq_parity]
    repeat (first | rfl | (split <;> (rename_i heq; rw [heq]; clear heq)))
  unfold tag08 tag06
  rw [hIntr, hUnl]

/-- Shared 3-way verdict projection for `checkKnownAllocAlign`. -/
def alignVerdict06 : Trusted.Rustc.V2026_06_01.MirSemantics.MemOpRes Unit → Nat
  | .ok () => 0 | .ub => 1 | .unsupported => 2

def alignVerdict08 : Trusted.Rustc.V2026_08_01.MirSemantics.MemOpRes Unit → Nat
  | .ok () => 0 | .ub => 1 | .unsupported => 2

/-- `V06` and `V08` agree universally on `checkKnownAllocAlign`. -/
theorem checkKnownAllocAlign_lockstep_parity (allocAlign effOff reqAlign : Nat) :
    alignVerdict08 (Trusted.Rustc.V2026_08_01.MirSemantics.checkKnownAllocAlign allocAlign effOff reqAlign) =
    alignVerdict06 (Trusted.Rustc.V2026_06_01.MirSemantics.checkKnownAllocAlign allocAlign effOff reqAlign) := by
  unfold Trusted.Rustc.V2026_08_01.MirSemantics.checkKnownAllocAlign
  unfold Trusted.Rustc.V2026_06_01.MirSemantics.checkKnownAllocAlign
  cases Nat.blt 0 allocAlign
  · rfl
  · cases Nat.ble reqAlign allocAlign
    · cases Nat.beq (Nat.mod effOff allocAlign) 0 <;> rfl
    · cases Nat.beq (Nat.mod effOff reqAlign) 0 <;> rfl

/-- Shared step-outcome tag for `rawPtrNullAccessStep?`. -/
def optStepTag06 : Option Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode → Nat
  | .none => 0
  | .some (.vis (.inl (.fail .ub)) _) => 1
  | .some (.vis (.inl (.fail .unsupported)) _) => 2
  | .some _ => 3

def optStepTag08 : Option Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode → Nat
  | .none => 0
  | .some (.vis (.inl (.fail .ub)) _) => 1
  | .some (.vis (.inl (.fail .unsupported)) _) => 2
  | .some _ => 3

/-- `V06` and `V08` agree universally on `rawPtrNullAccessStep?`. -/
theorem rawPtrNullAccessStep_lockstep_parity (isVolatile isZeroSized isNull : Bool) :
    optStepTag08 (Trusted.Rustc.V2026_08_01.MirSemantics.rawPtrNullAccessStep? isVolatile isZeroSized isNull) =
    optStepTag06 (Trusted.Rustc.V2026_06_01.MirSemantics.rawPtrNullAccessStep? isVolatile isZeroSized isNull) := by
  cases isVolatile <;> cases isZeroSized <;> cases isNull <;> rfl

/-- Shared `evalTerminator` step-outcome class across `V2026_06_01` and `V2026_08_01`. -/
inductive StepClass : Type where
  | step | ub | unsupported | other
  deriving DecidableEq, Repr

def stepClass06 : Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode → StepClass
  | .tau _ => .step
  | .vis (.inl (.fail .ub)) _ => .ub
  | .vis (.inl (.fail .unsupported)) _ => .unsupported
  | _ => .other

def stepClass08 : Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode → StepClass
  | .tau _ => .step
  | .vis (.inl (.fail .ub)) _ => .ub
  | .vis (.inl (.fail .unsupported)) _ => .unsupported
  | _ => .other

/-- `V06` and `V08` agree in `evalTerminator` outcome class AND post-state values/bytes across ALL
15 shared volatile & raw-ptr fixtures:
1. `volatile_load::<u32>(G100)` (`.step`; outcome-class equality only),
2. `volatile_store::<u32>(G100, 0x42)` -> `volatile_load` (`.step`, loaded `0x42`),
3. `unaligned_volatile_store::<u32>(G102+1, 0x11223344)` -> `unaligned_volatile_load` (`.step`, loaded `0x11223344`),
4. `read_unaligned::<u32>(G100)` (`.step`; outcome-class equality only),
5. `write_unaligned::<u32>(G100, 0x99)` -> `read_unaligned` (`.step`, loaded `0x99`),
6. `volatile_copy_memory::<u8>(G102+2, G102+0, 4)` (`.step`, G102 bytes `[1,2,1,2,3,4,7,8]`),
7. `volatile_copy_nonoverlapping_memory::<u8>(G102+2, G102+0, 4)` (`.ub` overlap),
8. `volatile_copy_nonoverlapping_memory::<u8>(G102+4, G102+0, 4)` (`.step` disjoint, G102 bytes `[1,2,3,4,1,2,3,4]`),
9. `volatile_set_memory::<u8>(G100, 0xAB, 4)` (`.step`, G100 bytes `[0xAB,0xAB,0xAB,0xAB]`),
10. Immutable `static` write `volatile_store::<u32>(G101, 7)` (`.ub`),
11. Diverging call `volatile_load::<u32>(G100)` with `target = .none` (`.ub`),
12. Two-regime MMIO volatile `volatile_load::<u32>(0x1000)` (`.unsupported`) vs non-volatile `read_unaligned` (`.ub`),
13. Uninhabited `Empty` load & store and `!` load (`.ub`),
14. Null 3-regime: `volatile_load::<u32>(0)` (`.unsupported`), `read_unaligned::<u32>(0)` (`.ub`), `volatile_load::<()>(0)` (`.step`),
15. Partial-init `MaybeUninit<u32>` `G104` -> `G105` roundtrip preserving `[some 0x42, none, none, none]`. -/
theorem evalTerminator_outcome_class_lockstep_parity :
    -- 1. volatile_load (outcome class + value)
    (stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.copy { local_ := 1, projection := [] }] { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) =
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.copy { local_ := 1, projection := [] }] { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody))) ∧
    -- 2. volatile_store -> volatile_load (outcome class + loaded value 0x42)
    (∃ s8a s8b s6a s6b,
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
        { kind := .call (V08.fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.copy { local_ := 1, projection := [] },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8a ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator s8a
        { kind := .call (V08.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.copy { local_ := 1, projection := [] }] { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8b ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
        { kind := .call (V06.fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
            [.copy { local_ := 1, projection := [] },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6a ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator s6a
        { kind := .call (V06.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
            [.copy { local_ := 1, projection := [] }] { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6b ∧
      Trusted.Sequence.get? s8b.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩)) ∧
      Trusted.Sequence.get? s6b.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩))) ∧
    -- 3. unaligned_volatile_store -> unaligned_volatile_load at odd offset 1
    (∃ s8a s8b s6a s6b,
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
        { kind := .call (V08.fnItemOp "core::intrinsics::unaligned_volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8a ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator s8a
        { kind := .call (V08.fnItemOp "core::intrinsics::unaligned_volatile_load" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
            { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8b ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
        { kind := .call (V06.fnItemOp "core::intrinsics::unaligned_volatile_store" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6a ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator s6a
        { kind := .call (V06.fnItemOp "core::intrinsics::unaligned_volatile_load" [.uint .u32])
            [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
            { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6b ∧
      Trusted.Sequence.get? s8b.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      Trusted.Sequence.get? s6b.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    -- 4 & 5. read_unaligned and write_unaligned -> read_unaligned (value 0x99)
    (∃ s8a s8b s6a s6b,
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
        { kind := .call (V08.fnItemOp "core::ptr::write_unaligned" [.uint .u32])
            [.copy { local_ := 1, projection := [] },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x99, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8a ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator s8a
        { kind := .call (V08.fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.copy { local_ := 1, projection := [] }] { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8b ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
        { kind := .call (V06.fnItemOp "core::ptr::write_unaligned" [.uint .u32])
            [.copy { local_ := 1, projection := [] },
             .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x99, 4⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6a ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator s6a
        { kind := .call (V06.fnItemOp "core::ptr::read_unaligned" [.uint .u32])
            [.copy { local_ := 1, projection := [] }] { local_ := 0, projection := [] } (.some 2) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6b ∧
      Trusted.Sequence.get? s8b.frame.locals 0 = .some (.init (.scalar ⟨0x99, 4⟩)) ∧
      Trusted.Sequence.get? s6b.frame.locals 0 = .some (.init (.scalar ⟨0x99, 4⟩))) ∧
    -- 6. volatile_copy_memory overlap memmove + exact G102 bytes
    (∃ s8 s6,
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
        { kind := .call (V08.fnItemOp "core::intrinsics::volatile_copy_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
             .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8 ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
        { kind := .call (V06.fnItemOp "core::intrinsics::volatile_copy_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
             .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6 ∧
      (Trusted.Rustc.V2026_08_01.MirSemantics.lookupGlobalAlloc s8.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8] ∧
      (Trusted.Rustc.V2026_06_01.MirSemantics.lookupGlobalAlloc s6.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8]) ∧
    -- 7. volatile_copy_nonoverlapping_memory overlap (.ub)
    (stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8])
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .ub ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8])
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .ub) ∧
    -- 8. volatile_copy_nonoverlapping_memory disjoint (.step + exact G102 bytes)
    (∃ s8 s6,
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
        { kind := .call (V08.fnItemOp "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 4⟩ 8) },
             .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8 ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
        { kind := .call (V06.fnItemOp "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 4⟩ 8) },
             .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6 ∧
      (Trusted.Rustc.V2026_08_01.MirSemantics.lookupGlobalAlloc s8.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 3, some 4, some 1, some 2, some 3, some 4] ∧
      (Trusted.Rustc.V2026_06_01.MirSemantics.lookupGlobalAlloc s6.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 3, some 4, some 1, some 2, some 3, some 4]) ∧
    -- 9. volatile_set_memory fill + exact G100 bytes
    (∃ s8 s6,
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
        { kind := .call (V08.fnItemOp "core::intrinsics::volatile_set_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
             .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8 ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
        { kind := .call (V06.fnItemOp "core::intrinsics::volatile_set_memory" [.uint .u8])
            [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
             .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
             .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
            { local_ := 5, projection := [] } (.some 1) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6 ∧
      (Trusted.Rustc.V2026_08_01.MirSemantics.lookupGlobalAlloc s8.memory.globals 100).map (·.bytes) =
        .some [some 0xAB, some 0xAB, some 0xAB, some 0xAB] ∧
      (Trusted.Rustc.V2026_06_01.MirSemantics.lookupGlobalAlloc s6.memory.globals 100).map (·.bytes) =
        .some [some 0xAB, some 0xAB, some 0xAB, some 0xAB]) ∧
    -- 10. immutable static write (.ub)
    (stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .ub ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_store" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .ub) ∧
    -- 11. diverging call target = .none (.ub)
    (stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.copy { local_ := 1, projection := [] }] { local_ := 0, projection := [] } .none .continue_,
        span := "" } (.some V08.wBody)) = .ub ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.copy { local_ := 1, projection := [] }] { local_ := 0, projection := [] } .none .continue_,
        span := "" } (.some V06.wBody)) = .ub) ∧
    -- 12. two-regime MMIO volatile (.unsupported) vs non-volatile (.ub)
    (stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .unsupported ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .unsupported ∧
     stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::ptr::read_unaligned" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .ub ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::ptr::read_unaligned" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .ub) ∧
    -- 13. uninhabited Empty load/store and ! load (.ub)
    (stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_load" [.adt "vb::Empty" []])
          [.copy { local_ := 2, projection := [] }] { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .ub ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_load" [.adt "vb::Empty" []])
          [.copy { local_ := 2, projection := [] }] { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .ub ∧
     stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_store" [.adt "vb::Empty" []])
          [.copy { local_ := 2, projection := [] },
           .constant { ty := { kind := .adt "vb::Empty" [], layoutIdx := 3 }, val := .zeroSized }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .ub ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_store" [.adt "vb::Empty" []])
          [.copy { local_ := 2, projection := [] },
           .constant { ty := { kind := .adt "vb::Empty" [], layoutIdx := 3 }, val := .zeroSized }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .ub ∧
     stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_load" [.never])
          [.copy { local_ := 10, projection := [] }] { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .ub ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_load" [.never])
          [.copy { local_ := 10, projection := [] }] { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .ub) ∧
    -- 14. null 3-regime: volatile u32 (.unsupported), read_unaligned u32 (.ub), volatile () (.step)
    (stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .unsupported ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_load" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .unsupported ∧
     stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::ptr::read_unaligned" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .ub ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::ptr::read_unaligned" [.uint .u32])
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 0, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .ub ∧
     stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      { kind := .call (V08.fnItemOp "core::intrinsics::volatile_load" [.tuple []])
          [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V08.wBody)) = .step ∧
     stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      { kind := .call (V06.fnItemOp "core::intrinsics::volatile_load" [.tuple []])
          [.constant { ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 5, projection := [] } (.some 1) .continue_,
        span := "" } (.some V06.wBody)) = .step) ∧
    -- 15. MaybeUninit<u32> partial-init G104 -> G105 byte preservation
    (∃ s8a s8b s6a s6b,
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
        { kind := .call (V08.fnItemOp "core::intrinsics::volatile_load" [.adt "vb::MaybeUninitU32" []])
            [.copy { local_ := 4, projection := [] }] { local_ := 11, projection := [] } (.some 1) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8a ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator s8a
        { kind := .call (V08.fnItemOp "core::intrinsics::volatile_store" [.adt "vb::MaybeUninitU32" []])
            [.constant { ty := { kind := .rawPtr .mut (.adt "vb::MaybeUninitU32" []), layoutIdx := 10 },
                         val := .scalar (.ptr ⟨105, 0⟩ 8) },
             .copy { local_ := 11, projection := [] }] { local_ := 5, projection := [] } (.some 2) .continue_,
          span := "" } (.some V08.wBody) = Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode.step s8b ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
        { kind := .call (V06.fnItemOp "core::intrinsics::volatile_load" [.adt "vb::MaybeUninitU32" []])
            [.copy { local_ := 4, projection := [] }] { local_ := 11, projection := [] } (.some 1) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6a ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator s6a
        { kind := .call (V06.fnItemOp "core::intrinsics::volatile_store" [.adt "vb::MaybeUninitU32" []])
            [.constant { ty := { kind := .rawPtr .mut (.adt "vb::MaybeUninitU32" []), layoutIdx := 10 },
                         val := .scalar (.ptr ⟨105, 0⟩ 8) },
             .copy { local_ := 11, projection := [] }] { local_ := 5, projection := [] } (.some 2) .continue_,
          span := "" } (.some V06.wBody) = Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode.step s6b ∧
      (Trusted.Rustc.V2026_08_01.MirSemantics.lookupGlobalAlloc s8b.memory.globals 105).map (·.bytes) =
        .some [some 0x42, none, none, none] ∧
      (Trusted.Rustc.V2026_06_01.MirSemantics.lookupGlobalAlloc s6b.memory.globals 105).map (·.bytes) =
        .some [some 0x42, none, none, none]) := by
  refine ⟨?c1, ?c2, ?c3, ?c4, ?c6, ⟨rfl, rfl⟩, ?c8, ?c9, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?c15⟩
  case c1 =>
    obtain ⟨s8, h8, _⟩ := V08.witness_dispatch_theorems_non_vacuity.1
    obtain ⟨s6, h6, _⟩ := V06.witness_dispatch_theorems_non_vacuity.1
    rw [h8, h6]; rfl
  case c2 =>
    obtain ⟨s8a, s8b, h8a, h8b, h8v⟩ := V08.witness_static_mut_volatile_store_then_load
    obtain ⟨s6a, s6b, h6a, h6b, h6v⟩ := V06.witness_static_mut_volatile_store_then_load
    exact ⟨s8a, s8b, s6a, s6b, h8a, h8b, h6a, h6b, h8v, h6v⟩
  case c3 => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case c4 => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case c6 => exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  case c8 => exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  case c9 => exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  case c15 => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit `V06 ↔ V08` schema-divergence classification for fieldless-enum raw-pointer loading:
V06 decodes `Sparse` byte `2u8` to `.ok (.aggregate 1 [])` (explicit `variantDiscriminants = [0, 2]`),
whereas V08's `decodeFieldlessEnumBytes?` universally returns `.none` (so `decodeRawPtrLoadValue`
fails closed `.unsupported` on valid `Dense2` byte `1u8`), while both reject out-of-range tags with `.ub`. -/
theorem divergence_fieldless_enum_load :
    (∀ layouts l bs,
      Trusted.Rustc.V2026_08_01.MirSemantics.decodeFieldlessEnumBytes? layouts l bs = .none) ∧
    Trusted.Rustc.V2026_06_01.MirSemantics.decodeRawPtrLoadValue V06.wState.memory
      V06.wBody.localDecls V06.wLayouts { kind := .adt "vb::Sparse" [], layoutIdx := 4 }
      [.init 2 none] = .ok (.aggregate 1 .nil) ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.decodeRawPtrLoadValue V08.wState.memory
      V08.wBody.localDecls V08.wLayouts { kind := .adt "vb::Dense2" [], layoutIdx := 4 }
      [.init 1 none] = .unsupported ∧
    Trusted.Rustc.V2026_06_01.MirSemantics.decodeRawPtrLoadValue V06.wState.memory
      V06.wBody.localDecls V06.wLayouts { kind := .adt "vb::Sparse" [], layoutIdx := 4 }
      [.init 1 none] = .ub ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.decodeRawPtrLoadValue V08.wState.memory
      V08.wBody.localDecls V08.wLayouts { kind := .adt "vb::Dense2" [], layoutIdx := 4 }
      [.init 2 none] = .ub :=
  ⟨V08.decodeFieldlessEnumBytes_v08_fail_closed,
   V06.witness_multi_variant_non_vacuity.2.2.2.2.2.2.2.1,
   V08.witness_multi_variant_non_vacuity.2.2.2.2.2.2.2.2.2.1,
   V06.witness_multi_variant_non_vacuity.2.2.2.1,
   V08.witness_multi_variant_non_vacuity.2.2.2.1⟩

/-- Explicit `V06 ↔ V08` divergence classification for `normalizeRawPtrLoadedValue?`:
V06 has a `Value.uninit` constructor and normalizes `.uninit` for `MaybeUninit<u32>` to the
uninit-free `.aggregate 0 [.unit]` shell (re-decoding via `decodeValueFromBytes`), whereas
`V08.Value` has no `.uninit` constructor and `V08.normalizeRawPtrLoadedValue?` is universally
the identity (`∀ v, ... = .some v`). -/
theorem divergence_normalizeRawPtrLoadedValue :
    Trusted.Rustc.V2026_06_01.MirSemantics.normalizeRawPtrLoadedValue? V06.wLayouts
      { kind := .adt "vb::MaybeUninitU32" [], layoutIdx := 6 }
      [.init 0x42 none, .uninit, .uninit, .uninit] .uninit = .some (.aggregate 0 [.unit]) ∧
    (∀ v, Trusted.Rustc.V2026_08_01.MirSemantics.normalizeRawPtrLoadedValue? V08.wLayouts
      { kind := .adt "vb::MaybeUninitU32" [], layoutIdx := 6 }
      [.init 0x42 none, .uninit, .uninit, .uninit] v = .some v) :=
  ⟨rfl, fun v => V08.normalizeRawPtrLoadedValue_v08_id _ _ _ v⟩

/-- Concrete non-vacuity instantiation of all `Parity` lockstep theorems. -/
theorem parity_non_vacuity_instance :
    tag08 "core::intrinsics::volatile_load" = .some .volatileLoad ∧
    tag08 "core::ptr::read_unaligned" = .some .ptrReadUnaligned ∧
    tag08 "core::intrinsics::volatile_copy_memory" = tag06 "core::intrinsics::volatile_copy_memory" ∧
    alignVerdict08 (Trusted.Rustc.V2026_08_01.MirSemantics.checkKnownAllocAlign 2 1 4) =
      alignVerdict06 (Trusted.Rustc.V2026_06_01.MirSemantics.checkKnownAllocAlign 2 1 4) ∧
    optStepTag08 (Trusted.Rustc.V2026_08_01.MirSemantics.rawPtrNullAccessStep? false true true) =
      optStepTag06 (Trusted.Rustc.V2026_06_01.MirSemantics.rawPtrNullAccessStep? false true true) :=
  ⟨rfl, rfl, classify_lockstep_parity _,
   checkKnownAllocAlign_lockstep_parity 2 1 4,
   rawPtrNullAccessStep_lockstep_parity false true true⟩

end Parity

end Anneal.Mir.VolatileBridge
