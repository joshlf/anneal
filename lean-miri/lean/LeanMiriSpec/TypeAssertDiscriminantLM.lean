/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import Lean
import Miri.Interpreter.Intrinsics
import Miri.Interpreter.Discriminant
import Miri.Interpreter.ValidityVisitor
import Miri.Interpreter.MemoryOperand
import Miri.Interpreter.MemoryErrors
import Miri.Interpreter.IntrinsicFloat
import Miri.Interpreter.FloatOps
import Miri.Memory.AllocationAccess
import Miri.Memory.Validity
import Miri.TreeBorrows.MachineMemoryHooks
import LeanMiriSpec.HeapAllocAndWidePtrLM
import Anneal.Mir.TypeAssertDiscriminantBundle

/-!
# Episode 2 Shard B — LeanMiri Authority (`LeanMiriSpec.TypeAssertDiscriminantLM`)

Genuine LeanMiri correspondence authority over the frozen 116-case (`0..115`) × 2-mode
(`basic` / `treeBorrows`) catalog in `Anneal.Mir.TypeAssertDiscriminantBundle`, executing
**unmodified** vendored LeanMiri (`lean-miri/vendor/`, pinned in `lean-miri/UPSTREAM_PIN.json`
at commit `c92d1d9754c9dd585b6b9d6949ae67e5e4665d6a`, Miri `7fa591d7d4dd9af8154becbc8332f8096f8323b1`,
rustc `8144389c895da997dbdecaa635e41d6a50be6ffd`):

* `Miri.Interpreter.Intrinsics.eval` (`L353–374`, `L430–438` `arith_offset`, `L456–461`, `L498–499`, `L512–524`)
* `Miri.Interpreter.readImmediate` → `Miri.Interpreter.getPlaceAlloc` →
  `Miri.Memory.AllocationAccess.getPtrAlloc` → `Miri.TreeBorrows.BorrowTree.performBorrowAccessRange`
  (with a universal symbolic agreement theorem directly against
  `Miri.TreeBorrows.MachineMemoryHooks.beforeMemoryRead`!)
* `Miri.Interpreter.Discriminant.readDiscriminant` & `discriminantForVariant`
* `Miri.Interpreter.ValidityVisitor.visit` & `Miri.Memory.Validity.checkScalar`
* `Miri.Interpreter.FloatOps.readBits` & `Miri.Interpreter.IntrinsicFloat.toIntegerChecked`

Anti-fake-out evidence: `lmTad_case63_tree_borrows_causality` pins the case-`63` Tree Borrows UB
to the vendored `ProtectedDisabled Unique` transition and shows that the one-bit controls (child
read; unprotected foreign read) return `255` in BOTH modes; `lmTad_f2_assert_split_nonvacuity`
pins the exact `ValidityVisitor.visit` rejection reason on every `assertSplit` cell and shows the
same layouts are accepted under valid fills.
## Vendored Upstream Source Anchors (`lean-miri/UPSTREAM_PIN.json`)

```lean
-- @source-anchor lean-miri/vendor/Miri/Interpreter/Intrinsics.lean#353-374
  | "size_of" | "align_of" =>
    let layout ← h.layoutOf choice (← typeArg types)
    if !layout.layout.isSized then invalid "size_of/align_of requires sized type"
    let value ← if name == "size_of" then pure layout.layout.size.bytes
      else liftResult (layout.layout.align.abi.bytes |>.mapError fun e => .invalidProgram (toString e))
    writeUsize h choice value dest
  | "offset_of" =>
    let variant ← liftResult ((← scalar h choice (← arg args 0)).toUInt32 |>.mapError ScalarOps.scalarError)
    let field ← liftResult ((← scalar h choice (← arg args 1)).toUInt32 |>.mapError ScalarOps.scalarError)
    let layout ← h.layoutOf choice (← typeArg types)
    let layout ← h.variantLayout choice layout variant.toNat
    let offset ← liftResult (layout.layout.fields.offset field.toNat |>.mapError fun e => .invalidProgram s!"{repr e}")
    writeUsize h choice offset.bytes dest
  | "variant_count" => writeUsize h choice (UInt64.ofNat (← h.variantCount choice (← typeArg types))) dest
  | "type_name" =>
    let ty ← typeArg types
    h.ensureMonomorphic choice ty
    h.copyOp choice (← h.typeNameConstant choice ty (h.destLayout dest)) dest
  | "needs_drop" =>
    let ty ← typeArg types
    h.ensureMonomorphic choice ty
    writeScalar h choice (.fromBool (← h.needsDrop choice ty)) dest

-- @source-anchor lean-miri/vendor/Miri/Interpreter/Intrinsics.lean#430-438
  | "arith_offset" =>
    let ptr ← pointer h choice (← arg args 0)
    let count ← isize h choice (← arg args 1)
    let layout ← h.layoutOf choice (← typeArg types)
    if layout.layout.size.bytes.toNat >= 2^63 then invalid "pointee size exceeds i64"
    let offset := Int64.ofInt (count.toInt * Int.ofNat layout.layout.size.bytes.toNat)
    let result ← liftResult (ptr.wrappingSignedOffset offset ⟨Size.fromBits h.target.pointerWidth.bits⟩
      |>.mapError fun e => .invalidProgram s!"{repr e}")
    h.writePointer choice result dest

-- @source-anchor lean-miri/vendor/Miri/Interpreter/Intrinsics.lean#456-461
  | "discriminant_value" =>
    let place ← h.derefPointer choice (← arg args 0)
    let op ← h.placeToOp choice place
    let variant ← h.readDiscriminant choice op
    let result ← h.discriminantForVariant choice op.layout.ty variant
    h.writeImmediate choice result.imm dest

-- @source-anchor lean-miri/vendor/Miri/Interpreter/Intrinsics.lean#498-499
  | "abort_immediate" => throw (.machineStop "the program aborted execution")
  | "breakpoint" => arity args 0; throw (.machineStop "trace/breakpoint trap")

-- @source-anchor lean-miri/vendor/Miri/Interpreter/Intrinsics.lean#512-524
  | "assert_inhabited" | "assert_zero_valid" | "assert_mem_uninitialized_valid" => pure ()
  | "float_to_int_unchecked" =>
    arity args 1
    let source ← h.readImmediate choice (← arg args 0)
    let bits ← FloatOps.readBits h.floatOps choice source
    let target := h.destLayout dest
    let kind ← h.integerKind choice target.ty
    let width ← liftResult (target.layout.size.bitsNat |>.mapError fun e => .invalidProgram (toString e))
    let some result ← floatEngine (IntrinsicFloat.toIntegerChecked bits width kind.signed)
      | ub "float_to_int_unchecked value cannot be represented in target type"
    let scalar ← if kind.signed then liftResult (Memory.Scalar.fromInt result target.layout.size |>.mapError ScalarOps.scalarError)
      else liftResult (Memory.Scalar.fromUInt (BitVec.ofInt 128 result) target.layout.size |>.mapError ScalarOps.scalarError)
    writeScalar h choice scalar dest
```

Strict isolation: imports ONLY `Lean`, `Miri.*`, `LeanMiriSpec.HeapAllocAndWidePtrLM`, and
`Anneal.Mir.TypeAssertDiscriminantBundle` — ZERO `MiniRustSpec.*` imports (enforced by trailing
`run_cmd` audit).
-/

namespace LeanMiriSpec.TypeAssertDiscriminantLM

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Miri.ABI Miri.Memory Miri.TreeBorrows Miri.DataStructures Miri.Interpreter
open LeanMiriSpec.HeapAllocAndWidePtrLM
open Anneal.Mir.TypeAssertDiscriminantBundle

/-! ## §0. Observation Domain and Kernel Helpers -/

/-- Authority-specific observation type for LeanMiri execution. -/
inductive LmTadObs : Type where
  | okScalar (bits : Nat) (width : Nat)
  | okUnit
  | okAbort
  | ub
  | unsupported
  | invalidProgram
  deriving DecidableEq, Repr

/-- Map a LeanMiri observation to the frozen bundle verdict (`invalidProgram` never masks as UB or
`.unsupported`). -/
def lmTadToVerdict : LmTadObs → Option TadObs
  | .okScalar bits width => some (.returns (.scalar bits width))
  | .okUnit => some (.returns .unit)
  | .okAbort => some (.returns .abort)
  | .ub => some .undefinedBehavior
  | .unsupported => some .unsupported
  | .invalidProgram => none

/-- Close an equality goal via kernel definitional reduction (`Eq.refl`, zero `Lean.ofReduceBool`). -/
local elab "kernel_rfl" : tactic => do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt ← Lean.MVarId.getType' mvarId
  let some (ty, lhs, _) := tgt.eq?
    | Lean.Meta.throwTacticEx `kernel_rfl mvarId "expected equality goal"
  let u ← Lean.Meta.getLevel ty
  mvarId.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) ty lhs)
  Lean.Elab.Tactic.replaceMainGoal []

/-! ## §1. Target Layout, Type IDs, and Compiler Layout Table -/

def tadAlign1 : Align := Align.ONE
def tadAlign2 : Align := ⟨1⟩
def tadAlign4 : Align := ⟨2⟩
def tadAlign8 : Align := Align.EIGHT
def tadAlign16 : Align := ⟨4⟩
def tadAlign64 : Align := ⟨6⟩

def tadPtrSpec : PointerSpec :=
  { pointerSize := Size.ofBytes 8, pointerAlign := tadAlign8, pointerOffset := Size.ofBytes 8 }

/-- 64-bit little-endian `RuntimeTargetDataLayout` matching `lmLayout` (`rustc_abi`). -/
def tadRuntimeTarget : RuntimeTargetDataLayout :=
  { base := lmLayout
    i1Align := tadAlign1
    i8Align := tadAlign1
    i16Align := tadAlign2
    i32Align := tadAlign4
    i64Align := tadAlign8
    i128Align := tadAlign16
    f16Align := tadAlign2
    f32Align := tadAlign4
    f64Align := tadAlign8
    f128Align := tadAlign16
    aggregateAlign := tadAlign1
    vectorAlign := #[]
    defaultAddressSpace := AddressSpace.ZERO
    defaultAddressSpacePointerSpec := tadPtrSpec
    addressSpaceInfo := #[(AddressSpace.ZERO, tadPtrSpec)]
    instructionAddressSpace := AddressSpace.ZERO
    cEnumMinSize := .I32 }

-- Canonical `Miri.MIR.TyId` assignments for the TAD catalog.
def tyU8 : Miri.MIR.TyId := 1
def tyI8 : Miri.MIR.TyId := 2
def tyI16 : Miri.MIR.TyId := 3
def tyU32 : Miri.MIR.TyId := 4
def tyI32 : Miri.MIR.TyId := 5
def tyU64 : Miri.MIR.TyId := 6
def tyI64 : Miri.MIR.TyId := 7
def tyUsize : Miri.MIR.TyId := 8
def tyIsize : Miri.MIR.TyId := 9
def tyI128 : Miri.MIR.TyId := 10
def tyU128 : Miri.MIR.TyId := 11
def tyBool : Miri.MIR.TyId := 12
def tyChar : Miri.MIR.TyId := 13
def tyF32 : Miri.MIR.TyId := 14
def tyF64 : Miri.MIR.TyId := 15
def tyF16 : Miri.MIR.TyId := 16
def tyUnit : Miri.MIR.TyId := 17
def tyNever : Miri.MIR.TyId := 18

def tyGuarded : Miri.MIR.TyId := 20
def tyPairU8U32 : Miri.MIR.TyId := 21
def tyAlign64Zst : Miri.MIR.TyId := 22
def tyNonZeroU8 : Miri.MIR.TyId := 23
def tyU8NonZeroPat : Miri.MIR.TyId := 24
def tyPairU32NonZero : Miri.MIR.TyId := 25
def tyMaybeUninitU32 : Miri.MIR.TyId := 26
def tyMaybeUninitU8 : Miri.MIR.TyId := 27
def tyUnitMaybeUninitU8 : Miri.MIR.TyId := 28
def tyArrMaybeUninitU8x4 : Miri.MIR.TyId := 29
def tyReorderedTup : Miri.MIR.TyId := 30
def tyPairU8Never : Miri.MIR.TyId := 31
def tyZstUninhabited : Miri.MIR.TyId := 32
def tyOpaqueAdt : Miri.MIR.TyId := 33
def tyDynTrait : Miri.MIR.TyId := 34
def tyPairOpaqueDyn : Miri.MIR.TyId := 35
def tyArrOpaque0 : Miri.MIR.TyId := 36
def tySliceU8 : Miri.MIR.TyId := 37
def tyStr : Miri.MIR.TyId := 38
def tyArrParam0 : Miri.MIR.TyId := 39

def tyOrdering : Miri.MIR.TyId := 40
def tyNonZeroEnum : Miri.MIR.TyId := 41
def tyNeg16 : Miri.MIR.TyId := 42
def tyOptionU32 : Miri.MIR.TyId := 43
def tyOptionU32V0 : Miri.MIR.TyId := 44
def tyOptionU32V1 : Miri.MIR.TyId := 45
def tyPresentNever : Miri.MIR.TyId := 46
def tyPresentNeverV0 : Miri.MIR.TyId := 47
def tyPresentNeverV1 : Miri.MIR.TyId := 48
def tyOptionNever : Miri.MIR.TyId := 49
def tyTagAt4 : Miri.MIR.TyId := 50
def tyTagAt4V0 : Miri.MIR.TyId := 51
def tyTagAt4V1 : Miri.MIR.TyId := 52
def tyOrderingV : Miri.MIR.TyId := 53

def tyRawConstU8 : Miri.MIR.TyId := 60
def tyRawMutOpaque : Miri.MIR.TyId := 61
def tyRawConstNever : Miri.MIR.TyId := 62
def tyRefU32 : Miri.MIR.TyId := 63
def tyRefAlign64Zst : Miri.MIR.TyId := 64
def tyRefNever : Miri.MIR.TyId := 65
def tyBoxU32 : Miri.MIR.TyId := 66
def tyBoxNever : Miri.MIR.TyId := 67
def tyRefOrdering : Miri.MIR.TyId := 68
def tyRefNonZeroEnum : Miri.MIR.TyId := 69
def tyRefNeg16 : Miri.MIR.TyId := 70
def tyRefOptionU32 : Miri.MIR.TyId := 71
def tyRefGuarded : Miri.MIR.TyId := 72
def tyRefPresentNever : Miri.MIR.TyId := 73
def tyRefTagAt4 : Miri.MIR.TyId := 74
def tyRefOptionNever : Miri.MIR.TyId := 75
def tyRawConstOrdering : Miri.MIR.TyId := 76
def tyFnPtr : Miri.MIR.TyId := 77
def tyTagU32 : Miri.MIR.TyId := 78
def tyTagI8 : Miri.MIR.TyId := 79
def tyTagU8 : Miri.MIR.TyId := 80
def tyTagI16 : Miri.MIR.TyId := 81

-- ABI scalar descriptors.
def mkInitScalar (v : Miri.ABI.Primitive) (lo hi : Nat) : Miri.ABI.Scalar :=
  .Initialized (value := v) (validRange := ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩)

def sU8 : Miri.ABI.Scalar := mkInitScalar (.Int .I8 false) 0 255
def sI8 : Miri.ABI.Scalar := mkInitScalar (.Int .I8 true) 0 255
def sI16 : Miri.ABI.Scalar := mkInitScalar (.Int .I16 true) 0 65535
def sU32 : Miri.ABI.Scalar := mkInitScalar (.Int .I32 false) 0 4294967295
def sI32 : Miri.ABI.Scalar := mkInitScalar (.Int .I32 true) 0 4294967295
def sU64 : Miri.ABI.Scalar := mkInitScalar (.Int .I64 false) 0 0xFFFFFFFFFFFFFFFF
def sI64 : Miri.ABI.Scalar := mkInitScalar (.Int .I64 true) 0 0xFFFFFFFFFFFFFFFF
def sI128 : Miri.ABI.Scalar :=
  mkInitScalar (.Int .I128 true) 0 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
def sU128 : Miri.ABI.Scalar :=
  mkInitScalar (.Int .I128 false) 0 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
def sBool : Miri.ABI.Scalar := mkInitScalar (.Int .I8 false) 0 1
def sChar : Miri.ABI.Scalar := mkInitScalar (.Int .I32 false) 0 1114111
def sF32 : Miri.ABI.Scalar := mkInitScalar (.Float .F32) 0 4294967295
def sF64 : Miri.ABI.Scalar := mkInitScalar (.Float .F64) 0 0xFFFFFFFFFFFFFFFF
def sF16 : Miri.ABI.Scalar := mkInitScalar (.Float .F16) 0 65535
def sRawPtr : Miri.ABI.Scalar :=
  mkInitScalar (.Pointer AddressSpace.ZERO) 0 0xFFFFFFFFFFFFFFFF
def sNonNullPtr : Miri.ABI.Scalar :=
  mkInitScalar (.Pointer AddressSpace.ZERO) 1 0xFFFFFFFFFFFFFFFF
def sNonZeroU8 : Miri.ABI.Scalar := mkInitScalar (.Int .I8 false) 1 255
def sUnionU8 : Miri.ABI.Scalar := .Union (value := .Int .I8 false)
def sUnionU32 : Miri.ABI.Scalar := .Union (value := .Int .I32 false)
def sOrdTag : Miri.ABI.Scalar := mkInitScalar (.Int .I8 true) 255 1
def sNzEnumTag : Miri.ABI.Scalar := mkInitScalar (.Int .I8 false) 1 2
def sNeg16Tag : Miri.ABI.Scalar := mkInitScalar (.Int .I16 true) 65534 300
def sOptU32Tag : Miri.ABI.Scalar := mkInitScalar (.Int .I32 false) 0 1
def sPresNeverTag : Miri.ABI.Scalar := mkInitScalar (.Int .I8 false) 0 0

def mkLay (ty : Miri.MIR.TyId) (repr : BackendRepr) (fields : FieldsShape)
    (variants : Variants) (sizeBytes : UInt64) (align : Align)
    (uninhabited : Bool := false) : LocalLayout :=
  { ty := ty
    layout := {
      fields := fields
      variants := variants
      backendRepr := repr
      largestNiche := none
      uninhabited := uninhabited
      align := ⟨align⟩
      size := Size.ofBytes sizeBytes
      maxReprAlign := none
      unadjustedAbiAlign := align
      reprC := false
      randomizationSeed := 0 } }

def mkPrim (ty : Miri.MIR.TyId) (sc : Miri.ABI.Scalar) (sz : UInt64) (al : Align) : LocalLayout :=
  mkLay ty (.Scalar sc) .Primitive (.Single 0) sz al

def layU8 : LocalLayout := mkPrim tyU8 sU8 1 tadAlign1
def layI8 : LocalLayout := mkPrim tyI8 sI8 1 tadAlign1
def layI16 : LocalLayout := mkPrim tyI16 sI16 2 tadAlign2
def layU32 : LocalLayout := mkPrim tyU32 sU32 4 tadAlign4
def layI32 : LocalLayout := mkPrim tyI32 sI32 4 tadAlign4
def layU64 : LocalLayout := mkPrim tyU64 sU64 8 tadAlign8
def layI64 : LocalLayout := mkPrim tyI64 sI64 8 tadAlign8
def layUsize : LocalLayout := mkPrim tyUsize sU64 8 tadAlign8
def layIsize : LocalLayout := mkPrim tyIsize sI64 8 tadAlign8
def layI128 : LocalLayout := mkPrim tyI128 sI128 16 tadAlign16
def layU128 : LocalLayout := mkPrim tyU128 sU128 16 tadAlign16
def layBool : LocalLayout := mkPrim tyBool sBool 1 tadAlign1
def layChar : LocalLayout := mkPrim tyChar sChar 4 tadAlign4
def layF32 : LocalLayout := mkPrim tyF32 sF32 4 tadAlign4
def layF64 : LocalLayout := mkPrim tyF64 sF64 8 tadAlign8
def layF16 : LocalLayout := mkPrim tyF16 sF16 2 tadAlign2
def layUnit : LocalLayout := mkLay tyUnit (.Memory (sized := true)) (.Arbitrary #[] #[]) (.Single 0) 0 tadAlign1
def layNever : LocalLayout :=
  mkLay tyNever (.Memory (sized := true)) (.Arbitrary #[] #[]) .Empty 0 tadAlign1 true

def layGuarded : LocalLayout :=
  mkLay tyGuarded (.Scalar sU32) (.Arbitrary #[Size.ZERO] #[0]) (.Single 0) 4 tadAlign4
def layPairU8U32 : LocalLayout :=
  mkLay tyPairU8U32 (.ScalarPair (a := sU32) (b := sU8) (bOffset := Size.ofBytes 4))
    (.Arbitrary #[Size.ofBytes 4, Size.ZERO] #[1, 0]) (.Single 0) 8 tadAlign4
def layAlign64Zst : LocalLayout :=
  mkLay tyAlign64Zst (.Memory (sized := true)) (.Arbitrary #[] #[]) (.Single 0) 0 tadAlign64
def layU8NonZeroPat : LocalLayout := mkPrim tyU8NonZeroPat sNonZeroU8 1 tadAlign1
def layNonZeroU8 : LocalLayout :=
  mkLay tyNonZeroU8 (.Scalar sNonZeroU8) (.Arbitrary #[Size.ZERO] #[0]) (.Single 0) 1 tadAlign1
def layPairU32NonZero : LocalLayout :=
  mkLay tyPairU32NonZero (.ScalarPair (a := sU32) (b := sNonZeroU8) (bOffset := Size.ofBytes 4))
    (.Arbitrary #[Size.ZERO, Size.ofBytes 4] #[0, 1]) (.Single 0) 8 tadAlign4
def layMaybeUninitU32 : LocalLayout :=
  mkLay tyMaybeUninitU32 (.Scalar sUnionU32) (.Union 2) (.Single 0) 4 tadAlign4
def layMaybeUninitU8 : LocalLayout :=
  mkLay tyMaybeUninitU8 (.Scalar sUnionU8) (.Union 2) (.Single 0) 1 tadAlign1
def layUnitMaybeUninitU8 : LocalLayout :=
  mkLay tyUnitMaybeUninitU8 (.Scalar sUnionU8) (.Arbitrary #[Size.ZERO, Size.ZERO] #[0, 1])
    (.Single 0) 1 tadAlign1
def layArrMaybeUninitU8x4 : LocalLayout :=
  mkLay tyArrMaybeUninitU8x4 (.Memory (sized := true)) (.Array (Size.ofBytes 1) 4) (.Single 0) 4 tadAlign1
def layReorderedTup : LocalLayout :=
  mkLay tyReorderedTup (.Memory (sized := true))
    (.Arbitrary #[Size.ofBytes 4, Size.ZERO, Size.ofBytes 5] #[1, 0, 2]) (.Single 0) 8 tadAlign4
def layPairU8Never : LocalLayout :=
  mkLay tyPairU8Never (.Memory (sized := true)) (.Arbitrary #[Size.ZERO, Size.ofBytes 1] #[0, 1])
    (.Single 0) 1 tadAlign1 true
def layZstUninhabited : LocalLayout :=
  mkLay tyZstUninhabited (.Memory (sized := true)) (.Arbitrary #[Size.ZERO, Size.ZERO] #[0, 1])
    (.Single 0) 0 tadAlign1 true
def layDynTrait : LocalLayout :=
  mkLay tyDynTrait (.Memory (sized := false)) (.Arbitrary #[] #[]) (.Single 0) 0 tadAlign1
def laySliceU8 : LocalLayout :=
  mkLay tySliceU8 (.Memory (sized := false)) (.Array (Size.ofBytes 1) 0) (.Single 0) 0 tadAlign1
def layStr : LocalLayout :=
  mkLay tyStr (.Memory (sized := false)) (.Array (Size.ofBytes 1) 0) (.Single 0) 0 tadAlign1
def layArrOpaque0 : LocalLayout :=
  mkLay tyArrOpaque0 (.Memory (sized := true)) (.Array (Size.ofBytes 1) 0) (.Single 0) 0 tadAlign1

def emptyVarLay (sz : UInt64) (uninh : Bool := false) : VariantLayout :=
  { size := Size.ofBytes sz, backendRepr := .Memory (sized := true), fieldOffsets := #[],
    fieldsInMemoryOrder := #[], largestNiche := none, uninhabited := uninh }

def layOrdering : LocalLayout :=
  mkLay tyOrdering (.Scalar sOrdTag) (.Arbitrary #[Size.ZERO] #[0])
    (.Multiple sOrdTag .Direct 0 #[emptyVarLay 1, emptyVarLay 1, emptyVarLay 1])
    1 tadAlign1

def layNonZeroEnum : LocalLayout :=
  mkLay tyNonZeroEnum (.Scalar sNzEnumTag) (.Arbitrary #[Size.ZERO] #[0])
    (.Multiple sNzEnumTag .Direct 0 #[emptyVarLay 1, emptyVarLay 1])
    1 tadAlign1

def layNeg16 : LocalLayout :=
  mkLay tyNeg16 (.Scalar sNeg16Tag) (.Arbitrary #[Size.ZERO] #[0])
    (.Multiple sNeg16Tag .Direct 0 #[emptyVarLay 2, emptyVarLay 2])
    2 tadAlign2

def layOptionU32V0 : LocalLayout :=
  mkLay tyOptionU32V0 (.Memory (sized := true)) (.Arbitrary #[] #[]) (.Single 0) 8 tadAlign4
def layOptionU32V1 : LocalLayout :=
  mkLay tyOptionU32V1 (.Memory (sized := true)) (.Arbitrary #[Size.ofBytes 4] #[0]) (.Single 1) 8 tadAlign4
def layOptionU32 : LocalLayout :=
  mkLay tyOptionU32 (.ScalarPair (a := sOptU32Tag) (b := sUnionU32) (bOffset := Size.ofBytes 4))
    (.Arbitrary #[Size.ZERO] #[0])
    (.Multiple sOptU32Tag .Direct 0
      #[emptyVarLay 8,
        { size := Size.ofBytes 8, backendRepr := .Memory (sized := true),
          fieldOffsets := #[Size.ofBytes 4], fieldsInMemoryOrder := #[0],
          largestNiche := none, uninhabited := false }])
    8 tadAlign4

def layPresentNeverV0 : LocalLayout :=
  mkLay tyPresentNeverV0 (.Memory (sized := true)) (.Arbitrary #[Size.ofBytes 1] #[0]) (.Single 0) 8 tadAlign4
def layPresentNeverV1 : LocalLayout :=
  mkLay tyPresentNeverV1 (.Memory (sized := true)) (.Arbitrary #[Size.ofBytes 4, Size.ofBytes 8] #[0, 1])
    (.Single 1) 8 tadAlign4 true
def layPresentNever : LocalLayout :=
  mkLay tyPresentNever (.Memory (sized := true)) (.Arbitrary #[Size.ZERO] #[0])
    (.Multiple sPresNeverTag .Direct 0
      #[{ size := Size.ofBytes 8, backendRepr := .Memory (sized := true),
          fieldOffsets := #[Size.ofBytes 1], fieldsInMemoryOrder := #[0],
          largestNiche := none, uninhabited := false },
        { size := Size.ofBytes 8, backendRepr := .Memory (sized := true),
          fieldOffsets := #[Size.ofBytes 4, Size.ofBytes 8], fieldsInMemoryOrder := #[0, 1],
          largestNiche := none, uninhabited := true }])
    8 tadAlign4

def layOptionNever : LocalLayout :=
  mkLay tyOptionNever (.Memory (sized := true)) (.Arbitrary #[] #[]) (.Single 0) 0 tadAlign1

def layTagAt4V0 : LocalLayout :=
  mkLay tyTagAt4V0 (.Memory (sized := true)) (.Arbitrary #[] #[]) (.Single 0) 8 tadAlign4
def layTagAt4V1 : LocalLayout :=
  mkLay tyTagAt4V1 (.Memory (sized := true)) (.Arbitrary #[] #[]) (.Single 1) 8 tadAlign4
def layTagAt4 : LocalLayout :=
  mkLay tyTagAt4 (.Memory (sized := true)) (.Arbitrary #[Size.ofBytes 4] #[0])
    (.Multiple sOptU32Tag .Direct 0 #[emptyVarLay 8, emptyVarLay 8])
    8 tadAlign4

def layOrderingV : LocalLayout :=
  mkLay tyOrderingV (.Memory (sized := true)) (.Arbitrary #[] #[]) (.Single 0) 1 tadAlign1

def mkRefLay (ty : Miri.MIR.TyId) : LocalLayout := mkPrim ty sNonNullPtr 8 tadAlign8
def mkRawPtrLay (ty : Miri.MIR.TyId) : LocalLayout := mkPrim ty sRawPtr 8 tadAlign8

def layBoxU32 : LocalLayout :=
  mkLay tyBoxU32 (.Scalar sNonNullPtr) (.Arbitrary #[Size.ZERO, Size.ZERO] #[0, 1])
    (.Single 0) 8 tadAlign8
def layBoxNever : LocalLayout :=
  mkLay tyBoxNever (.Scalar sNonNullPtr) (.Arbitrary #[Size.ZERO, Size.ZERO] #[0, 1])
    (.Single 0) 8 tadAlign8
def layFnPtr : LocalLayout := mkPrim tyFnPtr sNonNullPtr 8 tadAlign8

def tadLayoutOf (ty : Miri.MIR.TyId) : Except StepError LocalLayout :=
  if ty == tyU8 then .ok layU8
  else if ty == tyI8 then .ok layI8
  else if ty == tyI16 then .ok layI16
  else if ty == tyU32 then .ok layU32
  else if ty == tyI32 then .ok layI32
  else if ty == tyU64 then .ok layU64
  else if ty == tyI64 then .ok layI64
  else if ty == tyUsize then .ok layUsize
  else if ty == tyIsize then .ok layIsize
  else if ty == tyI128 then .ok layI128
  else if ty == tyU128 then .ok layU128
  else if ty == tyBool then .ok layBool
  else if ty == tyChar then .ok layChar
  else if ty == tyF32 then .ok layF32
  else if ty == tyF64 then .ok layF64
  else if ty == tyF16 then .ok layF16
  else if ty == tyUnit then .ok layUnit
  else if ty == tyNever then .ok layNever
  else if ty == tyGuarded then .ok layGuarded
  else if ty == tyPairU8U32 then .ok layPairU8U32
  else if ty == tyAlign64Zst then .ok layAlign64Zst
  else if ty == tyNonZeroU8 then .ok layNonZeroU8
  else if ty == tyU8NonZeroPat then .ok layU8NonZeroPat
  else if ty == tyPairU32NonZero then .ok layPairU32NonZero
  else if ty == tyMaybeUninitU32 then .ok layMaybeUninitU32
  else if ty == tyMaybeUninitU8 then .ok layMaybeUninitU8
  else if ty == tyUnitMaybeUninitU8 then .ok layUnitMaybeUninitU8
  else if ty == tyArrMaybeUninitU8x4 then .ok layArrMaybeUninitU8x4
  else if ty == tyReorderedTup then .ok layReorderedTup
  else if ty == tyPairU8Never then .ok layPairU8Never
  else if ty == tyZstUninhabited then .ok layZstUninhabited
  else if ty == tyDynTrait then .ok layDynTrait
  else if ty == tySliceU8 then .ok laySliceU8
  else if ty == tyStr then .ok layStr
  else if ty == tyArrOpaque0 then .ok layArrOpaque0
  else if ty == tyOrdering then .ok layOrdering
  else if ty == tyNonZeroEnum then .ok layNonZeroEnum
  else if ty == tyNeg16 then .ok layNeg16
  else if ty == tyOptionU32 then .ok layOptionU32
  else if ty == tyOptionU32V0 then .ok layOptionU32V0
  else if ty == tyOptionU32V1 then .ok layOptionU32V1
  else if ty == tyPresentNever then .ok layPresentNever
  else if ty == tyPresentNeverV0 then .ok layPresentNeverV0
  else if ty == tyPresentNeverV1 then .ok layPresentNeverV1
  else if ty == tyOptionNever then .ok layOptionNever
  else if ty == tyTagAt4 then .ok layTagAt4
  else if ty == tyTagAt4V0 then .ok layTagAt4V0
  else if ty == tyTagAt4V1 then .ok layTagAt4V1
  else if ty == tyOrderingV then .ok layOrderingV
  else if ty == tyRawConstU8 then .ok (mkRawPtrLay tyRawConstU8)
  else if ty == tyRawMutOpaque then .ok (mkRawPtrLay tyRawMutOpaque)
  else if ty == tyRawConstNever then .ok (mkRawPtrLay tyRawConstNever)
  else if ty == tyRawConstOrdering then .ok (mkRawPtrLay tyRawConstOrdering)
  else if ty == tyRefU32 then .ok (mkRefLay tyRefU32)
  else if ty == tyRefAlign64Zst then .ok (mkRefLay tyRefAlign64Zst)
  else if ty == tyRefNever then .ok (mkRefLay tyRefNever)
  else if ty == tyBoxU32 then .ok layBoxU32
  else if ty == tyBoxNever then .ok layBoxNever
  else if ty == tyRefOrdering then .ok (mkRefLay tyRefOrdering)
  else if ty == tyRefNonZeroEnum then .ok (mkRefLay tyRefNonZeroEnum)
  else if ty == tyRefNeg16 then .ok (mkRefLay tyRefNeg16)
  else if ty == tyRefOptionU32 then .ok (mkRefLay tyRefOptionU32)
  else if ty == tyRefGuarded then .ok (mkRefLay tyRefGuarded)
  else if ty == tyRefPresentNever then .ok (mkRefLay tyRefPresentNever)
  else if ty == tyRefTagAt4 then .ok (mkRefLay tyRefTagAt4)
  else if ty == tyRefOptionNever then .ok (mkRefLay tyRefOptionNever)
  else if ty == tyFnPtr then .ok layFnPtr
  else if ty == tyTagU32 then .ok (mkPrim tyTagU32 sOptU32Tag 4 tadAlign4)
  else if ty == tyTagI8 then .ok (mkPrim tyTagI8 sOrdTag 1 tadAlign1)
  else if ty == tyTagU8 then .ok (mkPrim tyTagU8 sNzEnumTag 1 tadAlign1)
  else if ty == tyTagI16 then .ok (mkPrim tyTagI16 sNeg16Tag 2 tadAlign2)
  else .error (.unsupported "unknown TAD TyId")

def tadPointeeOf (ty : Miri.MIR.TyId) : Except StepError LocalLayout :=
  if ty == tyRefU32 then .ok layU32
  else if ty == tyRefAlign64Zst then .ok layAlign64Zst
  else if ty == tyRefNever then .ok layNever
  else if ty == tyBoxU32 then .ok layU32
  else if ty == tyBoxNever then .ok layNever
  else if ty == tyRefOrdering || ty == tyRawConstOrdering then .ok layOrdering
  else if ty == tyRefNonZeroEnum then .ok layNonZeroEnum
  else if ty == tyRefNeg16 then .ok layNeg16
  else if ty == tyRefOptionU32 then .ok layOptionU32
  else if ty == tyRefGuarded then .ok layGuarded
  else if ty == tyRefPresentNever then .ok layPresentNever
  else if ty == tyRefTagAt4 then .ok layTagAt4
  else if ty == tyRefOptionNever then .ok layOptionNever
  else if ty == tyRawConstU8 then .ok layU8
  else if ty == tyRawConstNever then .ok layNever
  else .error (.unsupported "not a TAD pointer TyId")

def tadIsSafeRefTy (ty : Miri.MIR.TyId) : Bool :=
  ty == tyRefU32 || ty == tyRefAlign64Zst || ty == tyRefNever ||
  ty == tyBoxU32 || ty == tyBoxNever ||
  ty == tyRefOrdering || ty == tyRefNonZeroEnum || ty == tyRefNeg16 ||
  ty == tyRefOptionU32 || ty == tyRefGuarded || ty == tyRefPresentNever ||
  ty == tyRefTagAt4 || ty == tyRefOptionNever

def tadVariantLayout (lay : LocalLayout) (v : Nat) : Except StepError LocalLayout :=
  if lay.ty == tyOptionU32 then
    match v with | 0 => .ok layOptionU32V0 | 1 => .ok layOptionU32V1 | _ => .error (.unsupported "bad Option variant")
  else if lay.ty == tyPresentNever then
    match v with | 0 => .ok layPresentNeverV0 | 1 => .ok layPresentNeverV1 | _ => .error (.unsupported "bad PresentNever variant")
  else if lay.ty == tyTagAt4 then
    match v with | 0 => .ok layTagAt4V0 | 1 => .ok layTagAt4V1 | _ => .error (.unsupported "bad TagAt4 variant")
  else if lay.ty == tyOrdering || lay.ty == tyNonZeroEnum || lay.ty == tyNeg16 then
    .ok layOrderingV
  else if v == 0 then .ok lay
  else .error (.unsupported "variant index out of bounds")

def tadFieldLayout (lay : LocalLayout) (idx : Nat) : Except StepError LocalLayout :=
  if lay.ty == tyGuarded && idx == 0 then .ok layU32
  else if lay.ty == tyPairU8U32 then
    match idx with | 0 => .ok layU8 | 1 => .ok layU32 | _ => .error (.invalidProgram "bad pair field")
  else if lay.ty == tyNonZeroU8 && idx == 0 then .ok layU8NonZeroPat
  else if lay.ty == tyPairU32NonZero then
    match idx with | 0 => .ok layU32 | 1 => .ok layNonZeroU8 | _ => .error (.invalidProgram "bad pair field")
  else if lay.ty == tyUnitMaybeUninitU8 then
    match idx with | 0 => .ok layUnit | 1 => .ok layMaybeUninitU8 | _ => .error (.invalidProgram "bad field")
  else if lay.ty == tyArrMaybeUninitU8x4 && idx == 0 then .ok layMaybeUninitU8
  else if lay.ty == tyPairU8Never then
    match idx with | 0 => .ok layU8 | 1 => .ok layNever | _ => .error (.invalidProgram "bad field")
  else if lay.ty == tyZstUninhabited then
    match idx with | 0 => .ok layUnit | 1 => .ok layNever | _ => .error (.invalidProgram "bad field")
  else if lay.ty == tyOrdering && idx == 0 then .ok (mkPrim tyTagI8 sOrdTag 1 tadAlign1)
  else if lay.ty == tyNonZeroEnum && idx == 0 then .ok (mkPrim tyTagU8 sNzEnumTag 1 tadAlign1)
  else if lay.ty == tyNeg16 && idx == 0 then .ok (mkPrim tyTagI16 sNeg16Tag 2 tadAlign2)
  else if lay.ty == tyOptionU32 && idx == 0 then .ok (mkPrim tyTagU32 sOptU32Tag 4 tadAlign4)
  else if lay.ty == tyOptionU32V1 && idx == 0 then .ok layU32
  else if lay.ty == tyPresentNever && idx == 0 then .ok (mkPrim tyU8 sPresNeverTag 1 tadAlign1)
  else if lay.ty == tyPresentNeverV0 && idx == 0 then .ok layU8
  else if lay.ty == tyPresentNeverV1 then
    match idx with | 0 => .ok layU32 | 1 => .ok layNever | _ => .error (.invalidProgram "bad field")
  else if lay.ty == tyTagAt4 && idx == 0 then .ok (mkPrim tyTagU32 sOptU32Tag 4 tadAlign4)
  else .error (.invalidProgram "unknown TAD field layout")

/-! ## §2. Unified Interpreter State, Vendored `readImmediate`, & Tree Borrows Read Hook -/

/-- Combined execution state: real vendored `LmState` (`MemoryState` + `BorrowTree` + `GlobalState`
+ `FrameState`) plus the written result immediate of an intrinsic call. -/
structure TadLmState where
  lm : LmState
  written : Option (Immediate Provenance) := none

private def tadLift {A : Type} (r : Except StepError A) : RvalueM TadLmState A :=
  match r with
  | .ok a => pure a
  | .error e => throw e

private def tadUnused {A : Type} : RvalueM TadLmState A :=
  throw (.unsupported "unused TAD hook")

/-- Convert a `LocalLayout` to `MemoryOperandLayout` for unmodified vendored
`Miri.Interpreter.readImmediate`. -/
def tadMemOpLayout (lay : LocalLayout) : MemoryOperandLayout :=
  { size := lay.layout.size
    align := lay.layout.align.abi
    backendRepr := lay.layout.backendRepr
    canonicalType := some lay.ty }

/-- `AllocationAccessHooks.beforeMemoryRead` wired directly to vendored
`BorrowTree.performBorrowAccessRange` (matching `MachineMemoryHooks.beforeMemoryRead`). -/
def tadBeforeMemoryRead (ctx : LmCtx) (tree : BorrowTree)
    (_ptr : Pointer (Option Provenance)) (_id : AllocId)
    (prov : ProvenanceExtra) (range : AllocRange) :
    AllocationExtraHookResult LmCtx BorrowTree :=
  if ctx.treeBorrows then
    let access := tree.performBorrowAccessRange prov range.start range.size
      .Read ctx.global.protectedTags .VisitChildrenOfAccessed
    if access.status != BorrowTree.BorrowTreeAccessStatus.Completed then
      ⟨{ ctx with pending := some (.treeAccess access.status) }, access.tree,
        .error s!"Tree Borrows read failed: {reprStr access.status}"⟩
    else
      ⟨ctx, access.tree, .ok ()⟩
  else
    ⟨ctx, tree, .ok ()⟩

unroll_loops tadFindSyncRangeU := Miri.TreeBorrows.MachineMemoryHooks.findSyncRange fuel 0
unroll_loops tadRunSyncRangeU := Miri.TreeBorrows.MachineMemoryHooks.runSyncRange fuel 0
  with tadFindSyncRangeU
unroll_loops tadBeforeMemoryReadMiriU := Miri.TreeBorrows.MachineMemoryHooks.beforeMemoryRead fuel 0
  with commitTreeAccessU, tadRunSyncRangeU

/-- **Universal symbolic agreement** between `tadBeforeMemoryRead` (used inside
`Miri.Memory.AllocationAccess.getPtrAlloc` → `Miri.Interpreter.readImmediate`) and unmodified
vendored `Miri.TreeBorrows.MachineMemoryHooks.beforeMemoryRead`: whenever Tree Borrows is enabled
on a live allocation with a valid range, BOTH produce the exact same `.ok ()` / `.error msg`
outcome! -/
theorem tadBeforeMemoryRead_agrees_with_vendored_beforeMemoryRead
    (mem : LmMem) (ctx : LmCtx) (htb : ctx.treeBorrows = true)
    (id : AllocId) (entry : LocalAllocation Provenance BorrowTree MiriMemoryKind)
    (hlive : mem.live.find? (fun row => row.1 == id) = some (id, entry))
    (ptr : Pointer (Option Provenance)) (prov : ProvenanceExtra) (range : AllocRange)
    (endOff : Size) (hend : range.endExclusive = .ok endOff) :
    (MachineMemoryHooks.beforeMemoryRead mem lmHookContext
        (lmMachineHooks ctx.global.protectedTags) entry.allocation ptr id prov range).outcome =
      (tadBeforeMemoryRead ctx entry.allocation.extra ptr id prov range).outcome := by
  rw [tadBeforeMemoryReadMiriU.eq_src]
  unfold tadBeforeMemoryReadMiriU commitTreeAccessU tadRunSyncRangeU tadFindSyncRangeU
    tadBeforeMemoryRead
  rw [← performBorrowAccessRangeU.eq_src]
  simp only [htb, ↓reduceIte, lmHookContext, lmMachineHooks, Id.run, bind, Bind.bind, pure, Pure.pure,
    Bool.false_and, Bool.false_eq_true]
  rw [MemoryState.setLiveAllocation_of_find mem id entry _ hlive]
  dsimp only [bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure, Except.mapError]
  split
  · rfl
  · simp only [MachineMemoryHooks.SyncObjectStore.get, MachineMemoryHooks.SyncObjectStore.empty,
      MachineMemoryHooks.SyncObjectMap.inRange, MachineMemoryHooks.SyncObjectMap.empty,
      Array.find?_empty, Option.map_none, Option.getD_none, hend, bind, Bind.bind, pure, Pure.pure,
      Except.bind, Except.pure, Array.filter_empty]
    rfl

/-- `AllocationAccessHooks` plugged into unmodified vendored `Miri.Interpreter.readImmediate` and
`Miri.Memory.AllocationAccess.getPtrAlloc`. -/
def tadAccessHooks :
    AllocationAccessHooks Provenance BorrowTree MiriMemoryKind LmCtx ProvenanceExtra where
  resolvePointer := fun _ ctx ptr _ => ⟨ctx, .ok (lmResolvePure ptr 0)⟩
  beforeAllocationAccess := fun ctx _ => ⟨ctx, .ok ()⟩
  beforeMemoryRead := tadBeforeMemoryRead
  beforeMemoryWrite := fun ctx tree _ _ _ _ => ⟨ctx, tree, .ok ()⟩

def tadGlobalHooks :
    GlobalAllocationHooks Provenance BorrowTree MiriMemoryKind LmCtx where
  synchronizeMemory := fun _ ctx => ctx
  evaluateStaticInitializer := fun mem ctx _ => ⟨mem, ctx, .error "no static initializer"⟩
  beforeAccessGlobal := fun mem ctx _ _ _ _ => ⟨mem, ctx, .ok ()⟩
  adjustGlobalAllocation := fun mem ctx _ _ => ⟨mem, ctx, .error "no global adjustment"⟩

def tadNoDynLayout : DynamicLayoutResolver Provenance BorrowTree MiriMemoryKind LmCtx :=
  fun mem ctx _ => ⟨mem, ctx, .ok none⟩

/-- Real vendored `Miri.Interpreter.readImmediate` adapter with exact `MemoryErrors.operand`
classification (and Tree Borrows read failure UB reporting). -/
def tadReadImmediate (op : OpTy Provenance) : RvalueM TadLmState (RvalueImmTy Provenance) := do
  match op.op with
  | .immediate imm =>
    match imm with
    | .uninit => throw (.undefinedBehavior "InvalidUninitBytes")
    | _ => pure ⟨imm, op.layout⟩
  | .indirect mplace =>
    let st ← get
    let res := Miri.Interpreter.readImmediate st.lm.mem st.lm.ctx (.indirect mplace)
      (tadMemOpLayout op.layout) tadRuntimeTarget false (some .global)
      tadGlobalHooks tadAccessHooks tadNoDynLayout
    set { st with lm := { mem := res.memory, ctx := res.hooks } }
    match res.outcome with
    | .ok iv => pure ⟨iv.value, op.layout⟩
    | .error err =>
      match res.hooks.pending with
      | some (.treeAccess status) =>
        throw (.undefinedBehavior s!"Tree Borrows read failed: {reprStr status}")
      | _ => throw (Miri.Interpreter.MemoryErrors.operand err)

/-- Checked `MemPlace` offset helper (`Size.add` + pointer offset update). -/
def tadMemoryOffset (mplace : MemPlace Provenance) (amount : Size)
    (metaValue : MemPlaceMeta Provenance) : Except StepError (MemPlace Provenance) := do
  let off ← (mplace.ptr.offset.add amount).mapError fun e => .invalidProgram (toString e)
  pure { mplace with ptr := { mplace.ptr with offset := off }, metadata := metaValue }

/-- Project a field of an `OpTy` (memory-backed indirect place). -/
def tadProjectRead (op : OpTy Provenance) (fieldIdx : Nat) : RvalueM TadLmState (OpTy Provenance) := do
  let off ← tadLift (op.layout.layout.fields.offset fieldIdx |>.mapError fun e => .invalidProgram (reprStr e))
  let fieldLay ← tadLift (tadFieldLayout op.layout fieldIdx)
  match op.op with
  | .indirect mplace =>
    let mp' ← tadLift (tadMemoryOffset mplace off .none)
    pure ⟨.indirect mp', fieldLay⟩
  | .immediate _ => throw (.invalidProgram "projectRead on immediate")

/-- `derefPointer` for `discriminant_value` (checking nullness on references, alignment via
unmodified vendored `Miri.Memory.checkPtrAlign`, and liveness/bounds via unmodified vendored
`Miri.Memory.getPtrAccess`, WITHOUT reading pointee bytes so `Option<u32>::Some(<uninit>)` and
`&u32` uninit only check pointer validity). -/
def tadDerefPointer (argOp : OpTy Provenance) : RvalueM TadLmState (OpTy Provenance) := do
  let ptrImm ← tadReadImmediate argOp
  let (sc, metaVal) ← tadLift (ptrImm.imm.toScalarAndMeta.mapError ScalarOps.immediateError)
  let ptr ← tadLift (sc.toPointer lmLayout |>.mapError ScalarOps.scalarError)
  let pointee ← tadLift (tadPointeeOf ptrImm.layout.ty)
  if tadIsSafeRefTy ptrImm.layout.ty && ptr.offset.bytes == 0 && ptr.provenance.isNone then
    throw (.undefinedBehavior "DanglingIntPointer (null reference)")
  let st ← get
  match checkPtrAlign ptr pointee.layout.align.abi true lmResolvePure
      st.lm.mem.getAllocInfo (fun _ _ _ _ _ => none) with
  | .error err => throw (Miri.Interpreter.MemoryErrors.access err)
  | .ok () => pure ()
  match getPtrAccess lmPtrArith ptr pointee.layout.size .memoryAccess
      lmResolvePure st.lm.mem.getAllocInfo with
  | .error err => throw (Miri.Interpreter.MemoryErrors.access err)
  | .ok _ => pure ⟨.indirect ⟨ptr, metaVal, none⟩, pointee⟩

/-! ## §3. Unmodified Vendored `DiscriminantHooks`, `FloatOpsHooks`, `IntrinsicHooks`, `ValidityVisitor.Hooks` -/

def tadDiscriminantLayout (ty : Miri.MIR.TyId) : Except StepError LocalLayout :=
  if ty == tyOrdering then .ok layI8
  else if ty == tyNonZeroEnum then .ok layU8
  else if ty == tyNeg16 then .ok layI16
  else if ty == tyOptionU32 || ty == tyPresentNever || ty == tyTagAt4 || ty == tyOptionNever then
    .ok layIsize
  else .ok layU8

def tadTagLayout (tag : Miri.ABI.Scalar) : Except StepError LocalLayout :=
  match tag with
  | .Initialized (value := .Int .I8 true) .. => .ok (mkPrim tyTagI8 tag 1 tadAlign1)
  | .Initialized (value := .Int .I8 false) .. => .ok (mkPrim tyTagU8 tag 1 tadAlign1)
  | .Initialized (value := .Int .I16 true) .. => .ok (mkPrim tyTagI16 tag 2 tadAlign2)
  | .Initialized (value := .Int .I32 false) .. => .ok (mkPrim tyTagU32 tag 4 tadAlign4)
  | _ => .error (.unsupported "unexpected TAD tag scalar")

def tadDiscriminantValue (ty : Miri.MIR.TyId) (variant : Nat) :
    Except StepError (Option (Miri.MIR.TyId × U128)) :=
  if ty == tyOrdering then
    match variant with
    | 0 => .ok (some (tyI8, BitVec.ofNat 128 255))
    | 1 => .ok (some (tyI8, BitVec.ofNat 128 0))
    | 2 => .ok (some (tyI8, BitVec.ofNat 128 1))
    | _ => .error (.invalidProgram "bad Ordering variant")
  else if ty == tyNonZeroEnum then
    match variant with
    | 0 => .ok (some (tyU8, BitVec.ofNat 128 1))
    | 1 => .ok (some (tyU8, BitVec.ofNat 128 2))
    | _ => .error (.invalidProgram "bad NonZeroEnum variant")
  else if ty == tyNeg16 then
    match variant with
    | 0 => .ok (some (tyI16, BitVec.ofNat 128 65534))
    | 1 => .ok (some (tyI16, BitVec.ofNat 128 300))
    | _ => .error (.invalidProgram "bad Neg16 variant")
  else if ty == tyOptionU32 || ty == tyPresentNever || ty == tyTagAt4 || ty == tyOptionNever then
    .ok (some (tyIsize, BitVec.ofNat 128 variant))
  else
    .ok none

def tadVariantForDiscriminant (ty : Miri.MIR.TyId) (bits : U128) : Except StepError (Option Nat) :=
  if ty == tyOrdering then
    if bits.toNat == 255 then .ok (some 0)
    else if bits.toNat == 0 then .ok (some 1)
    else if bits.toNat == 1 then .ok (some 2)
    else .ok none
  else if ty == tyNonZeroEnum then
    if bits.toNat == 1 then .ok (some 0)
    else if bits.toNat == 2 then .ok (some 1)
    else .ok none
  else if ty == tyNeg16 then
    if bits.toNat == 65534 then .ok (some 0)
    else if bits.toNat == 300 then .ok (some 1)
    else .ok none
  else if ty == tyOptionU32 || ty == tyPresentNever || ty == tyTagAt4 then
    if bits.toNat == 0 then .ok (some 0)
    else if bits.toNat == 1 then .ok (some 1)
    else .ok none
  else .ok none

def tadVariantCount (ty : Miri.MIR.TyId) : Except StepError Nat :=
  if ty == tyOrdering then .ok 3
  else if ty == tyNonZeroEnum || ty == tyNeg16 || ty == tyOptionU32 ||
      ty == tyPresentNever || ty == tyTagAt4 || ty == tyOptionNever then .ok 2
  else if ty == tyU32 then .ok 0
  else .error (.unsupported "variant_count outside TAD fragment")

def tadDiscriminantHooks : DiscriminantHooks Provenance TadLmState Unit (RuntimePlace Provenance) where
  runtimeTarget := tadRuntimeTarget
  discriminantLayout := fun _ ty => tadLift (tadDiscriminantLayout ty)
  tagLayout := fun _ tag => tadLift (tadTagLayout tag)
  discriminantValue := fun _ ty v => tadLift (tadDiscriminantValue ty v)
  variantForDiscriminant := fun _ ty bits => tadLift (tadVariantForDiscriminant ty bits)
  adtVariantCount := fun _ ty => tadLift (tadVariantCount ty)
  projectRead := fun _ op idx => tadProjectRead op idx
  readImmediate := fun _ op => tadReadImmediate op
  destLayout := fun p => p.layout
  projectWrite := fun _ _ _ => tadUnused
  writeScalar := fun _ _ _ => tadUnused
  toOp := fun _ _ => tadUnused
  scalarMayBeNull := fun _ sc => do
    let ptr ← tadLift (sc.toPointer lmLayout |>.mapError ScalarOps.scalarError)
    pure (ptr.offset.bytes == 0 && ptr.provenance.isNone)

def tadIntegerKind (ty : Miri.MIR.TyId) : Except StepError Miri.MIR.IntegerKind :=
  if ty == tyU8 then .ok .u8
  else if ty == tyI8 then .ok .i8
  else if ty == tyI16 then .ok .i16
  else if ty == tyU32 then .ok .u32
  else if ty == tyI32 then .ok .i32
  else if ty == tyU64 then .ok .u64
  else if ty == tyI64 then .ok .i64
  else if ty == tyUsize then .ok .usize
  else if ty == tyIsize then .ok .isize
  else if ty == tyI128 then .ok .i128
  else if ty == tyU128 then .ok .u128
  else .error (.invalidProgram "non-integer TyId")

def tadFloatFormat (ty : Miri.MIR.TyId) : Except StepError FloatFormat :=
  if ty == tyF32 then .ok .binary32
  else if ty == tyF64 then .ok .binary64
  else if ty == tyF16 then .ok .binary16
  else .error (.invalidProgram "non-float TyId")

def tadFloatOpsHooks : FloatOpsHooks Provenance TadLmState Unit where
  integerKindOf := fun _ ty => tadLift (tadIntegerKind ty)
  formatOf := fun _ ty => tadLift (tadFloatFormat ty)
  boolLayout := fun _ => pure layBool
  floatNondeterministic := false
  chooseNaN := fun _ _ => tadUnused

def tadScalarOpsHooks : ScalarOpsHooks Provenance TadLmState Unit where
  classify := fun _ ty => do
    if ty == tyBool then pure .boolean
    else if ty == tyChar then pure .character
    else pure (.integer (← tadLift (tadIntegerKind ty)))
  boolLayout := fun _ => pure layBool
  orderingLayout := fun _ => pure layOrdering
  overflowLayout := fun _ _ => tadUnused
  metadataLayout := fun _ _ => pure layUsize
  unitLayout := fun _ => pure layUnit
  floatBinary := fun _ _ _ _ => tadUnused
  pointerBinary := fun _ _ _ _ => tadUnused
  floatUnary := fun _ _ _ => tadUnused
  derefValidity := fun _ _ => tadUnused

private def tadCastHooksStub : CastHooks Provenance TadLmState Unit (OpTy Provenance) where
  target := lmLayout
  typeInfo := fun _ _ => tadUnused
  layoutOf := fun _ ty => tadLift (tadLayoutOf ty)
  destLayout := fun op => op.layout
  readImmediate := fun _ op => tadReadImmediate op
  writeImmediate := fun _ _ _ => tadUnused
  writePointer := fun _ _ _ => tadUnused
  enforceValidity := fun _ _ => tadUnused
  enforceValidityRecursively := fun _ _ => tadUnused
  validatePlace := fun _ _ _ _ => tadUnused
  derefPointer := fun _ _ => tadUnused
  checkFunctionPointer := fun _ _ => tadUnused
  exposeProvenance := fun _ _ => tadUnused
  pointerFromExposedAddress := fun _ _ => tadUnused
  usizeLayout := fun _ => pure layUsize
  floatOps := tadFloatOpsHooks
  ensureMonomorphic := fun _ _ => pure ()
  requireNoBoundVars := fun _ _ => pure ()
  resolveFunction := fun _ _ _ => tadUnused
  resolveClosureFnOnce := fun _ _ _ => tadUnused
  functionPointer := fun _ _ => tadUnused
  builtinDeref := fun _ _ _ => tadUnused
  boxLayout := fun _ _ => tadUnused
  validateImmediateABI := fun _ _ => .error (.unsupported "unused")
  copyAllowTransmute := fun _ _ _ => tadUnused
  copyNoValidate := fun _ _ _ _ => tadUnused
  projectRead := fun _ _ _ => tadUnused
  projectWrite := fun _ _ _ => tadUnused
  fieldLayout := fun _ _ _ => tadUnused
  lockstepTails := fun _ _ _ => tadUnused
  vtableType := fun _ _ _ => tadUnused
  vtablePointer := fun _ _ _ => tadUnused
  principal := fun _ _ => tadUnused
  vtableEntries := fun _ _ _ => tadUnused
  supertraitSlot := fun _ _ _ => tadUnused
  eraseSelfTraitRef := fun _ _ => tadUnused
  normalizePrincipal := fun _ _ => tadUnused

private def tadSimdHooksStub : IntrinsicSimdHooks Provenance TadLmState Unit (OpTy Provenance) where
  target := lmLayout
  boolTy := tyBool
  u8Ty := tyU8
  isSimd := fun _ _ => pure false
  simdSizeAndType := fun _ _ => tadUnused
  forceAllocation := fun _ _ => tadUnused
  placeLayout := fun op => op.layout
  placePointer := fun _ => .error (.unsupported "unused")
  fieldRead := fun _ _ _ => tadUnused
  fieldWrite := fun _ _ _ => tadUnused
  fieldLayout := fun _ _ _ => tadUnused
  indexRead := fun _ _ _ => tadUnused
  indexWrite := fun _ _ _ => tadUnused
  readImmediate := fun _ _ => tadUnused
  writeImmediate := fun _ _ _ => tadUnused
  copyOp := fun _ _ _ => tadUnused
  derefImmediate := fun _ _ => tadUnused
  readPlaceImmediate := fun _ _ => tadUnused
  unalignedPlace := fun _ _ _ => tadUnused
  checkAlign := fun _ _ _ => tadUnused
  readBytes := fun _ _ _ => tadUnused
  writeBytes := fun _ _ _ => tadUnused
  shuffleConst := fun _ _ => tadUnused
  alignmentConst := fun _ _ => tadUnused
  scalarOps := tadScalarOpsHooks
  floatOps := tadFloatOpsHooks
  castHooks := tadCastHooksStub
  chooseEqualFloatRight := fun _ _ _ => tadUnused
  fuseMulAdd := fun _ => tadUnused
  mathLane := fun _ _ _ _ => tadUnused
  returnToBlock := fun _ _ => pure ()

private def tadAtomicHooksStub : IntrinsicAtomicHooks Provenance TadLmState Unit (OpTy Provenance) where
  target := lmLayout
  getGlobal := fun _ => none
  setGlobal := fun st _ => st
  threads := fun _ => Miri.Concurrency.ThreadManager.initial true
  getAtomic := fun _ _ => .error (.unsupported "unused")
  setAtomic := fun _ _ => tadUnused
  placeLayout := fun op => op.layout
  placePointer := fun _ => .error (.unsupported "unused")
  physicalRead := fun _ _ => tadUnused
  physicalWrite := fun _ _ _ => tadUnused
  ghostRead := fun _ _ => tadUnused
  checkPointerAlign := fun _ _ _ => tadUnused
  resolveAllocation := fun _ _ => tadUnused
  mutability := fun _ _ => tadUnused
  scalarOps := tadScalarOpsHooks
  loadChoiceRank := fun _ _ => tadUnused
  weakPolicy := .neverFail
  weakSuccessChoice := fun _ => tadUnused
  diagnostic := fun _ _ => tadUnused
  classifyDispatchError := fun _ => .unsupported "unused"
  classifyGlobalError := fun _ => .unsupported "unused"
  orderingConst := fun _ _ => tadUnused
  volatileConst := fun _ _ => tadUnused
  derefPointer := fun _ _ => tadUnused
  readImmediate := fun _ _ => tadUnused
  writeImmediate := fun _ _ _ => tadUnused
  returnToBlock := fun _ _ => pure ()

private def tadTypeIdHooksStub : IntrinsicTypeIdHooks Provenance TadLmState Unit (OpTy Provenance) where
  target := lmLayout
  hasErasableRegions := fun _ _ => tadUnused
  typeHash := fun _ _ => tadUnused
  u128Layout := fun _ => tadUnused
  unitLayout := fun _ => pure layUnit
  reserveTypeId := fun _ _ => tadUnused
  globalRootPointer := fun _ _ _ => tadUnused
  resolvePointer := fun _ _ => tadUnused
  globalTypeId := fun _ _ => tadUnused
  placeLayout := fun op => op.layout
  copyAllowTransmute := fun _ _ _ => tadUnused
  projectFieldRead := fun _ _ _ => tadUnused
  projectFieldWrite := fun _ _ _ => tadUnused
  elementLayout := fun _ _ => tadUnused
  offsetRead := fun _ _ _ _ _ => tadUnused
  offsetWrite := fun _ _ _ _ _ => tadUnused
  readImmediate := fun _ _ => tadUnused
  readPlaceScalar := fun _ _ => tadUnused
  writeScalar := fun _ _ _ => tadUnused

private def tadVarArgsHooksStub : IntrinsicVarArgsHooks Provenance TadLmState Unit (OpTy Provenance) where
  getLists := fun _ => #[]
  setLists := fun st _ => st
  markDead := fun st _ _ _ => st
  reserveAllocId := fun _ => tadUnused
  globalRootPointer := fun _ _ => tadUnused
  resolvePointer := fun _ _ => tadUnused
  destLayout := fun op => op.layout
  layoutOf := fun _ _ => tadUnused
  typeInfo := fun _ _ => tadUnused
  identicalCTypes := fun _ _ _ => tadUnused
  isCVoid := fun _ _ => tadUnused
  vaListFields := fun _ _ => tadUnused
  isRawPointer := fun _ _ => tadUnused
  projectField := fun _ _ _ => tadUnused
  derefPointer := fun _ _ => tadUnused
  placePointer := fun _ => .error (.unsupported "unused")
  readPointer := fun _ _ => tadUnused
  readScalar := fun _ _ => tadUnused
  writePointer := fun _ _ _ => tadUnused
  forceAllocation := fun _ _ => tadUnused
  writeBytesPointer := fun _ _ _ _ => tadUnused
  copyAllowTransmute := fun _ _ _ => tadUnused

/-- Real vendored `IntrinsicHooks` executing unmodified `Miri.Interpreter.Intrinsics.eval` across
all eleven intrinsics (plus `arith_offset` for cases `113`/`114`). -/
def tadIntrinsicHooks : IntrinsicHooks Provenance TadLmState Unit (OpTy Provenance) where
  simdHooks := tadSimdHooksStub
  atomicHooks := tadAtomicHooksStub
  typeIdHooks := tadTypeIdHooksStub
  varArgsHooks := tadVarArgsHooksStub
  varArgsFuel := 0
  target := lmLayout
  pointerOffset := Size.ofBytes 8
  maxSizeOfVal := Size.ofBytes (UInt64.ofNat lmIsizeMax)
  destLayout := fun op => op.layout
  layoutOf := fun _ ty => tadLift (tadLayoutOf ty)
  pointeeType := fun _ ty => do
    let p ← tadLift (tadPointeeOf ty)
    pure p.ty
  integerKind := fun _ ty => tadLift (tadIntegerKind ty)
  usizeLayout := fun _ => pure layUsize
  isizeLayout := fun _ => pure layIsize
  readImmediate := fun _ op => tadReadImmediate op
  evalOperand := fun _ _ => tadUnused
  writeImmediate := fun _ imm _ => modify fun st => { st with written := some imm }
  writePointer := fun _ ptr _ => do
    let sc ← tadLift (Scalar.fromMaybePointer lmLayout ptr |>.mapError ScalarOps.scalarError)
    modify fun st => { st with written := some (.scalar sc) }
  copyOp := fun _ _ _ => tadUnused
  placeToOp := fun _ op => pure op
  placePointer := fun _ => .error (.unsupported "unused")
  derefPointer := fun _ op => tadDerefPointer op
  immPointerToPlace := fun _ _ => tadUnused
  dynamicSizeAlign := fun _ _ => tadUnused
  scalarOps := tadScalarOpsHooks
  floatOps := tadFloatOpsHooks
  applyFloatNondeterminism := fun _ _ => tadUnused
  chooseEqualFloatRight := fun _ _ _ => tadUnused
  fuseMulAdd := fun _ => tadUnused
  floatFastError := fun _ _ _ => tadUnused
  checkAlign := fun _ _ _ => tadUnused
  memCopy := fun _ _ _ _ _ => tadUnused
  writeBytes := fun _ _ _ _ => tadUnused
  readBytesStripProvenance := fun _ _ _ => tadUnused
  allocateStack := fun _ _ => tadUnused
  deallocateStack := fun _ _ => tadUnused
  enforceValidity := fun _ _ => tadUnused
  enforceValidityRecursively := fun _ _ => tadUnused
  validatePlace := fun _ _ _ _ => tadUnused
  tryAllocId := fun _ _ => tadUnused
  checkSignedAccess := fun _ _ _ => tadUnused
  vtableSizeAlign := fun _ _ _ => tadUnused
  readDiscriminant := fun _ op => Discriminant.readDiscriminant tadDiscriminantHooks () op
  discriminantForVariant := fun _ ty v => Discriminant.discriminantForVariant tadDiscriminantHooks () ty v
  variantLayout := fun _ lay v => tadLift (tadVariantLayout lay v)
  ensureMonomorphic := fun _ ty =>
    if ty == tyArrParam0 then throw (.unsupported "non-monomorphic generic type") else pure ()
  typeNameConstant := fun _ _ _ => tadUnused
  needsDrop := fun _ ty =>
    if ty == tyDynTrait || ty == tyPairOpaqueDyn then pure true
    else if ty == tyU32 || ty == tyArrOpaque0 || ty == tyRawMutOpaque then pure false
    else throw (.unsupported "needs_drop outside TAD fragment")
  variantCount := fun _ ty => tadLift (tadVariantCount ty)
  callerLocationConstant := fun _ _ => tadUnused
  chooseStaticKnown := fun _ => tadUnused
  catchUnwind := fun _ _ _ _ _ _ => tadUnused
  returnToBlock := fun _ ret =>
    match ret with
    | some _ => pure ()
    | none => throw (.undefinedBehavior "entering unreachable code after diverging intrinsic returned")

/-! ### Unmodified Vendored `ValidityVisitor.Hooks` (F2 Split & F18 Witnesses) -/

def tadValidityClassify (ty : Miri.MIR.TyId) : Except StepError ValidityVisitor.TypeKind :=
  if ty == tyNever then .ok .never
  else if ty == tyBool then .ok .boolean
  else if ty == tyChar then .ok .character
  else if ty == tyF32 || ty == tyF64 || ty == tyF16 then .ok .float
  else if ty == tyU8 || ty == tyI8 || ty == tyI16 || ty == tyU32 || ty == tyI32 ||
      ty == tyU64 || ty == tyI64 || ty == tyUsize || ty == tyIsize ||
      ty == tyI128 || ty == tyU128 then .ok .integer
  else if ty == tyU8NonZeroPat then .ok (.pattern tyU8)
  else if ty == tyFnPtr then .ok .functionPointer
  else if ty == tyRawConstU8 then .ok (.rawPointer tyU8 true)
  else if ty == tyRawConstNever then .ok (.rawPointer tyNever true)
  else if ty == tyRawConstOrdering then .ok (.rawPointer tyOrdering true)
  else if ty == tyRefU32 || ty == tyRefAlign64Zst || ty == tyRefNever then .ok (.reference false)
  else if ty == tyBoxU32 || ty == tyBoxNever then .ok .box
  else if ty == tyArrMaybeUninitU8x4 then .ok (.sequence tyMaybeUninitU8)
  else if ty == tyOptionU32 || ty == tyPresentNever || ty == tyTagAt4 ||
      ty == tyOrdering || ty == tyNonZeroEnum || ty == tyNeg16 then
    .ok (.aggregate false false true)
  else .ok (.aggregate false false false)

def tadOpsemInhabited (ty : Miri.MIR.TyId) : Bool :=
  !(ty == tyNever || ty == tyPairU8Never || ty == tyZstUninhabited || ty == tyPresentNeverV1)

private def tadPlaceHooks : PlaceHooks Provenance TadLmState Unit Unit where
  getFrame := tadUnused
  setFrame := fun _ => tadUnused
  debugAssertions := false
  frameIndex := pure 0
  resolveLayout := fun _ _ => tadUnused
  localToOp := fun _ _ => tadUnused
  projection := fun _ => tadUnused
  deref := fun _ _ _ => tadUnused
  checkPlaceType := fun _ _ _ => pure ()
  allocateStack := fun _ _ => tadUnused
  writeMemoryNoValidate := fun _ _ _ => tadUnused
  afterLocalMovedToMemory := fun _ _ _ => pure ()
  memoryOffset := fun _ mp amount _ metaVal => tadLift (tadMemoryOffset mp amount metaVal)
  writeLocalImmediate := fun _ _ _ _ => tadUnused
  enforceValidity := fun _ _ => pure true
  validate := fun _ _ => pure ()

private def tadDynHooksStub : DynamicLayoutHooks Provenance TadLmState Unit where
  target := lmLayout
  maxSizeOfVal := Size.ofBytes (UInt64.ofNat lmIsizeMax)
  classify := fun _ _ => tadUnused
  field := fun _ _ _ => tadUnused
  packedAlign := fun _ _ => pure none
  vtableSizeAndAlign := fun _ _ _ => tadUnused

private def tadProjectionHooks : PlaceProjectionHooks Provenance TadLmState Unit Unit where
  place := tadPlaceHooks
  target := lmLayout
  maxSizeOfVal := Size.ofBytes (UInt64.ofNat lmIsizeMax)
  dynamic := tadDynHooksStub
  dynamicFuel := 4
  isSliceOrStr := fun _ _ => pure false
  field := fun _ lay idx => tadLift (tadFieldLayout lay idx)
  variant := fun _ lay v => tadLift (tadVariantLayout lay v)
  packedAlign := fun _ _ => pure none
  subsliceLayout := fun _ _ _ => tadUnused
  layoutOf := fun _ ty => tadLift (tadLayoutOf ty)
  localIndex := fun _ _ => tadUnused

private def tadVTableHooksStub : VTableHooks Provenance TadLmState Unit Unit Unit where
  target := lmLayout
  isDynamic := fun _ _ => pure false
  memoryOffset := fun _ mp amount _ metaVal => tadLift (tadMemoryOffset mp amount metaVal)
  resolvePointer := fun _ _ => tadUnused
  globalVTable := fun _ _ => tadUnused
  globalFunction := fun _ _ => tadUnused
  predicates := fun _ _ => tadUnused
  normalizePredicate := fun _ _ => tadUnused
  layoutOf := fun _ ty => tadLift (tadLayoutOf ty)
  eraseAndAnonymize := fun _ _ _ => tadUnused
  ensureMonomorphicType := fun _ _ => pure ()
  ensureMonomorphicDyn := fun _ _ => pure ()
  globalSalt := fun _ => pure 0
  reserveVTable := fun _ _ _ _ => tadUnused
  globalRootPointer := fun _ _ => tadUnused
  entries := fun _ _ _ => tadUnused
  assertVirtualInstanceMatches := fun _ _ _ _ _ => pure ()

def tadRuntimePlaceToOp (place : RuntimePlace Provenance) : RvalueM TadLmState (OpTy Provenance) :=
  match place.ref with
  | .memory mp => pure ⟨.indirect mp, place.layout⟩
  | .local .. => throw (.invalidProgram "local place in memory validity test")

/-- Real vendored `ValidityVisitor.Hooks` with `debugAssertions := true` (reaching
`Miri.Memory.Validity.checkScalar`), `Discriminant.readDiscriminant`, `getPtrAccess`, and
`Miri.Interpreter.readImmediate`. -/
def tadValidityHooks :
    ValidityVisitor.Hooks Provenance TadLmState Unit Unit Unit Unit Unit where
  target := tadRuntimeTarget
  projection := tadProjectionHooks
  vtable := tadVTableHooksStub
  discriminant := tadDiscriminantHooks
  debugAssertions := true
  classify := fun _ ty => tadLift (tadValidityClassify ty)
  unitLayout := fun _ => pure layUnit
  typeName := fun _ ty => pure s!"ty#{ty}"
  opsemInhabited := fun _ ty => pure (tadOpsemInhabited ty)
  isFreeze := fun _ _ => pure true
  fieldPath := fun _ _ idx _ => pure (.field s!"{idx}")
  variantPath := fun _ _ v => pure (.variant s!"{v}")
  projectBox := fun _ place =>
    match place.ref with
    | .memory mp => do
      let ptrTy := if place.layout.ty == tyBoxNever then tyRefNever else tyRefU32
      let ptrLay ← tadLift (tadLayoutOf ptrTy)
      pure (⟨.memory mp, ptrLay⟩, ⟨.memory mp, layUnit⟩)
    | .local .. => throw (.invalidProgram "local box in validity test")
  toOp := fun _ place => tadRuntimePlaceToOp place
  readImmediate := fun _ place _ => do
    let op ← tadRuntimePlaceToOp place
    tadReadImmediate op
  clearProvenance := fun _ _ => pure ()
  writeNoValidate := fun _ _ _ => pure ()
  sizeAndAlign := fun _ place =>
    pure (some (place.layout.layout.size, place.layout.layout.align.abi))
  ptrToPlace := fun _ ptrImm => do
    let (sc, metaVal) ← tadLift (ptrImm.imm.toScalarAndMeta.mapError ScalarOps.immediateError)
    let ptr ← tadLift (sc.toPointer lmLayout |>.mapError ScalarOps.scalarError)
    let pointee ← tadLift (tadPointeeOf ptrImm.layout.ty)
    pure ⟨⟨ptr, metaVal, none⟩, pointee⟩
  metadataTail := fun _ _ => pure .sliceOrStr
  checkPointerAccess := fun _ ptr sz => do
    let st ← get
    match getPtrAccess lmPtrArith ptr sz .memoryAccess lmResolvePure st.lm.mem.getAllocInfo with
    | .ok _ => pure (.ok ())
    | .error err => pure (.error err)
  checkPointerAlign := fun _ ptr al => do
    let st ← get
    match checkPtrAlign ptr al true lmResolvePure st.lm.mem.getAllocInfo (fun _ _ _ _ _ => none) with
    | .ok () => pure ()
    | .error err => throw (Miri.Interpreter.MemoryErrors.access err)
  checkPointerAlignResult := fun _ ptr al => do
    let st ← get
    match isPtrMisaligned ptr al true lmResolvePure st.lm.mem.getAllocInfo (fun _ _ _ _ _ => none) with
    | .ok none => pure (.ok ())
    | .ok (some m) => pure (.error m)
    | .error err => throw (Miri.Interpreter.MemoryErrors.access err)
  scalarMayBeNull := fun _ sc => do
    let ptr ← tadLift (sc.toPointer lmLayout |>.mapError ScalarOps.scalarError)
    pure (ptr.offset.bytes == 0 && ptr.provenance.isNone)
  retagPointer := fun _ _ _ => pure none
  ctfePointerLookup := fun _ _ _ => pure .noAllocationId
  inMutableMemory := fun _ _ => pure true
  readBytes := fun _ _ _ _ => pure ()
  clearBytesProvenance := fun _ _ _ => pure ()
  beginPadding := fun _ _ _ => pure none
  writePadding := fun _ _ _ => pure ()
  cachedUnionRanges := fun _ _ compute => compute
  withGhostValidation := fun act => act

/-! ## §4. Real Execution Helpers & 116-Case LeanMiri Observer -/

/-- Construct an immediate scalar `OpTy` from raw bits and layout. -/
def tadScalarOp (lay : LocalLayout) (bits : Nat) : Except StepError (OpTy Provenance) := do
  let sc ← Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 bits) lay.layout.size
    |>.mapError ScalarOps.scalarError
  pure ⟨.immediate (.scalar sc), lay⟩

/-- Construct an immediate pointer `OpTy` from a `Pointer (Option Provenance)` and layout. -/
def tadPtrOp (lay : LocalLayout) (ptr : Pointer (Option Provenance)) :
    Except StepError (OpTy Provenance) := do
  let sc ← Scalar.fromMaybePointer lmLayout ptr |>.mapError ScalarOps.scalarError
  pure ⟨.immediate (.scalar sc), lay⟩

/-- Decode a written scalar immediate into `LmTadObs.okScalar`. -/
def tadDecodeWritten (destLay : LocalLayout) (st : TadLmState) : LmTadObs :=
  match st.written with
  | some (.scalar sc) =>
    match sc.toBits destLay.layout.size with
    | .ok bits => .okScalar bits.toNat destLay.layout.size.bytes.toNat
    | .error _ => .invalidProgram
  | _ => .invalidProgram

/-- Classify a `StepError` from `Intrinsics.eval` or `ValidityVisitor.visit`. -/
def tadObsOfStepError : StepError → LmTadObs
  | .machineStop _ => .okAbort
  | .undefinedBehavior _ => .ub
  | .retagWriteToReadOnly => .ub
  | .unsupported _ => .unsupported
  | _ => .invalidProgram

def tadDestOp (destLay : LocalLayout) : OpTy Provenance :=
  ⟨.immediate .uninit, destLay⟩

/-- Unified execution result carrying BOTH the classified observation `obs` and the raw vendored
`StepError` (if any) from the exact same `Miri.Interpreter.Intrinsics.eval` invocation, making
fixture drift between `lmTadObserve` and `lmTadRawErr` impossible by construction. -/
structure LmTadExecResult where
  obs : LmTadObs
  err? : Option StepError := none
  deriving DecidableEq, Repr

/-- Execute unmodified vendored `Miri.Interpreter.Intrinsics.eval` on a `TadLmState` and capture
BOTH the observation and any raw `StepError`. -/
def tadEvalIntrinsicRaw (st0 : TadLmState) (name : String) (types : Array Miri.MIR.TyId)
    (args : Array (OpTy Provenance)) (destLay : LocalLayout)
    (ret : Option Miri.MIR.BasicBlockId) (expectUnit : Bool := false) : LmTadExecResult :=
  match Intrinsics.eval tadIntrinsicHooks () name types args (tadDestOp destLay) ret st0 with
  -- A unit-returning intrinsic (`assert_*`) must not have written a destination value: a hook that
  -- wrote anything would be a harness/vendored mismatch, reported as `invalidProgram`, never `()`.
  | .ok true st1 => { obs := if expectUnit then (if st1.written.isNone then .okUnit else .invalidProgram)
                             else tadDecodeWritten destLay st1 }
  | .ok false _ => { obs := .unsupported }
  | .error err _ => { obs := tadObsOfStepError err, err? := some err }

/-- Execute unmodified vendored `Miri.Interpreter.Intrinsics.eval` on a `TadLmState` and decode the
resulting observation. -/
def tadEvalIntrinsic (st0 : TadLmState) (name : String) (types : Array Miri.MIR.TyId)
    (args : Array (OpTy Provenance)) (destLay : LocalLayout)
    (ret : Option Miri.MIR.BasicBlockId) (expectUnit : Bool := false) : LmTadObs :=
  (tadEvalIntrinsicRaw st0 name types args destLay ret expectUnit).obs

/-- Execute a `TadLmState` setup returning `(args, st)` followed by unmodified `Intrinsics.eval`,
capturing BOTH the observation and any raw `StepError`. -/
def tadRunWithSetupRaw (tb : Bool)
    (setup : LmState → Except LmFailure (Array (OpTy Provenance) × LmState))
    (name : String) (types : Array Miri.MIR.TyId) (destLay : LocalLayout)
    (ret : Option Miri.MIR.BasicBlockId := some 1) (expectUnit : Bool := false) : LmTadExecResult :=
  match setup (lmInit tb) with
  | .error (.step e) => { obs := tadObsOfStepError e, err? := some e }
  | .error (.treeAccess status) =>
    { obs := .ub, err? := some (.undefinedBehavior s!"Tree Borrows read failed: {reprStr status}") }
  | .error (.access e) =>
    let se := Miri.Interpreter.MemoryErrors.access e
    { obs := tadObsOfStepError se, err? := some se }
  | .error (.allocation e) =>
    let se := Miri.Interpreter.MemoryErrors.allocation e
    { obs := tadObsOfStepError se, err? := some se }
  | .error _ => { obs := .invalidProgram }
  | .ok (args, lm1) => tadEvalIntrinsicRaw ⟨lm1, none⟩ name types args destLay ret expectUnit

/-- Execute a `TadLmState` setup returning `(args, st)` followed by unmodified `Intrinsics.eval`. -/
def tadRunWithSetup (tb : Bool) (setup : LmState → Except LmFailure (Array (OpTy Provenance) × LmState))
    (name : String) (types : Array Miri.MIR.TyId) (destLay : LocalLayout)
    (ret : Option Miri.MIR.BasicBlockId := some 1) (expectUnit : Bool := false) : LmTadObs :=
  (tadRunWithSetupRaw tb setup name types destLay ret expectUnit).obs

/-- Allocate `sz` bytes (`align`), store optional byte-chunks `(offset, size, val)`, and return
`&T` pointing at `base + ptrOff`. -/
def tadSetupAllocPtr (sz align : Nat) (writes : List (UInt64 × UInt64 × Nat))
    (ptrOff : UInt64) (ptrLay : LocalLayout) (st0 : LmState) :
    Except LmFailure (Array (OpTy Provenance) × LmState) := do
  let (base, st) ← lmAllocate st0 sz align
  let st ← writes.foldlM (fun s (off, wSz, val) =>
    lmStore s { base with offset := Size.ofBytes (base.offset.bytes + off) } wSz val) st
  let ptr : Pointer (Option Provenance) := { base with offset := Size.ofBytes (base.offset.bytes + ptrOff) }
  match tadPtrOp ptrLay ptr with
  | .ok op => pure (#[op], st)
  | .error e => .error (.step e)

/-- **Case 63 (Tree Borrows mode-sensitivity flip)**:
1. Allocate 1 byte (`Ordering`), store `255` (`Ordering::Less`) via parent `raw`;
2. Retag `&mut Ordering` with `.FnEntry` protector via vendored `lmRetag`;
3. Write `255` through child `&mut Ordering` to activate the protected `Active` tag via `lmStore`;
4. Pass parent `raw` pointer to unmodified `Miri.Interpreter.Intrinsics.eval "discriminant_value"`:
   - `tb = false` (`basic`): returns `255` (1B);
   - `tb = true` (`treeBorrows`): `Miri.Interpreter.readImmediate` → `AllocationAccess.getPtrAlloc`
     → `tadBeforeMemoryRead` → `BorrowTree.performBorrowAccessRange` rejects the foreign read of
     the `FnEntry`-protected active `&mut Ordering` as UB! -/
def tadSetupCase63 (st0 : LmState) : Except LmFailure (Array (OpTy Provenance) × LmState) := do
  let (raw, st) ← lmAllocate st0 1 1
  let st ← lmStore st raw 1 255
  let (mutRef, st) ← lmRetag st raw .reference lmFrozenFacts .Mutable .FnEntry true
  let st ← lmStore st mutRef 1 255
  match tadPtrOp (mkRawPtrLay tyRawConstOrdering) raw with
  | .ok op => pure (#[op], st)
  | .error e => .error (.step e)

/-- **Cases 113 & 114 (`[Ordering; 2]` + `arith_offset` + `discriminant_value`)**:
Allocates `[Ordering::Less (255), Ordering::Greater (1)]`, computes the offset pointer via
unmodified `Miri.Interpreter.Intrinsics.eval "arith_offset"`, and then passes the resulting
pointer to unmodified `Miri.Interpreter.Intrinsics.eval "discriminant_value"`. -/
def tadRunArrOrderingRaw (tb : Bool) (count : Nat) : LmTadExecResult :=
  match (do
      let (base, st) ← lmAllocate (lmInit tb) 2 1
      let st ← lmStore st base 1 255
      let st ← lmStore st { base with offset := Size.ofBytes (base.offset.bytes + 1) } 1 1
      pure (base, st)) with
  | .error _ => { obs := .invalidProgram }
  | .ok (base, st) =>
    match tadPtrOp (mkRawPtrLay tyRawConstOrdering) base, tadScalarOp layIsize count with
    | .ok baseOp, .ok cntOp =>
      match Intrinsics.eval tadIntrinsicHooks () "arith_offset" #[tyOrdering]
          #[baseOp, cntOp] (tadDestOp (mkRawPtrLay tyRawConstOrdering)) (some 1) ⟨st, none⟩ with
      | .ok true st1 =>
        match st1.written with
        | some imm =>
          let ptrOp : OpTy Provenance := ⟨.immediate imm, mkRawPtrLay tyRawConstOrdering⟩
          tadEvalIntrinsicRaw { st1 with written := none } "discriminant_value" #[tyOrdering]
            #[ptrOp] layI8 (some 1)
        | none => { obs := .invalidProgram }
      | .ok false _ => { obs := .unsupported }
      | .error err _ => { obs := tadObsOfStepError err, err? := some err }
    | _, _ => { obs := .invalidProgram }

def tadRunArrOrdering (tb : Bool) (count : Nat) : LmTadObs :=
  (tadRunArrOrderingRaw tb count).obs

/-- Helper for `offset_of::<T>(variant, field)` with scalar constant operands. -/
def tadRunOffsetOfRaw (tb : Bool) (ty : Miri.MIR.TyId) (variant field : Nat) : LmTadExecResult :=
  match tadScalarOp layU32 variant, tadScalarOp layU32 field with
  | .ok vOp, .ok fOp =>
    tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "offset_of" #[ty] #[vOp, fOp] layUsize (some 1)
  | _, _ => { obs := .invalidProgram }

def tadRunOffsetOf (tb : Bool) (ty : Miri.MIR.TyId) (variant field : Nat) : LmTadObs :=
  (tadRunOffsetOfRaw tb ty variant field).obs

/-- Helper for `float_to_int_unchecked::<F, I>(bits)` through unmodified `Intrinsics.eval`. -/
def tadRunFloatToIntRaw (tb : Bool) (fLay iLay : LocalLayout) (bits : Nat) : LmTadExecResult :=
  match tadScalarOp fLay bits with
  | .ok fOp =>
    tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "float_to_int_unchecked" #[fLay.ty, iLay.ty] #[fOp] iLay (some 1)
  | .error e => { obs := tadObsOfStepError e, err? := some e }

def tadRunFloatToInt (tb : Bool) (fLay iLay : LocalLayout) (bits : Nat) : LmTadObs :=
  (tadRunFloatToIntRaw tb fLay iLay bits).obs

/-- Helper for `discriminant_value` on an integer pointer address (null or `1usize`). -/
def tadRunDiscrIntPtrRaw (tb : Bool) (tTy : Miri.MIR.TyId) (ptrLay destLay : LocalLayout)
    (addr : UInt64) : LmTadExecResult :=
  match tadPtrOp ptrLay (lmAddr addr) with
  | .ok op =>
    tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "discriminant_value" #[tTy] #[op] destLay (some 1)
  | .error e => { obs := tadObsOfStepError e, err? := some e }

def tadRunDiscrIntPtr (tb : Bool) (tTy : Miri.MIR.TyId) (ptrLay destLay : LocalLayout)
    (addr : UInt64) : LmTadObs :=
  (tadRunDiscrIntPtrRaw tb tTy ptrLay destLay addr).obs

/-- **Single-source-of-truth 116-case LeanMiri executor** running unmodified vendored
`Miri.Interpreter.Intrinsics.eval` (and its vendored `readImmediate`, `checkPtrAlign`,
`Discriminant`, `IntrinsicFloat`, and `BorrowTree` engines) on every `lmGateIdx` cell across both
modes, and failing closed with `.unsupported` on non-LM-gated and out-of-range cases. Both
`lmTadObserve` and `lmTadRawErr` project from this exact same definition. -/
def lmTadExec (tb : Bool) : Nat → LmTadExecResult
  -- Type queries (`size_of`, `align_of`, `offset_of`, `variant_count`, `needs_drop`)
  | 0 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "size_of" #[tyU32] #[] layUsize (some 1)
  | 1 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "size_of" #[tyPairU8U32] #[] layUsize (some 1)
  | 2 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "size_of" #[tyAlign64Zst] #[] layUsize (some 1)
  | 5 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "align_of" #[tyU64] #[] layUsize (some 1)
  | 6 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "align_of" #[tyAlign64Zst] #[] layUsize (some 1)
  | 7 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "align_of" #[tyPairU8U32] #[] layUsize (some 1)
  | 9 => tadRunOffsetOfRaw tb tyReorderedTup 0 2
  | 10 => tadRunOffsetOfRaw tb tyPairU8U32 0 0
  | 11 => tadRunOffsetOfRaw tb tyMaybeUninitU32 0 1
  | 14 => tadRunOffsetOfRaw tb tyOptionU32 1 0
  | 15 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "variant_count" #[tyU32] #[] layUsize (some 1)
  | 18 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "needs_drop" #[tyU32] #[] layBool (some 1)
  | 19 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "needs_drop" #[tyDynTrait] #[] layBool (some 1)
  | 20 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "needs_drop" #[tyPairOpaqueDyn] #[] layBool (some 1)
  | 21 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "needs_drop" #[tyArrOpaque0] #[] layBool (some 1)
  | 24 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "needs_drop" #[tyRawMutOpaque] #[] layBool (some 1)
  -- Passing assertions & diverging passing assertion (case 29)
  | 25 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_inhabited" #[tyU8] #[] layUnit (some 1) true
  | 27 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_inhabited" #[tyRefNever] #[] layUnit (some 1) true
  | 29 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_inhabited" #[tyU8] #[] layUnit none true
  | 32 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_zero_valid" #[tyU32] #[] layUnit (some 1) true
  | 33 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_zero_valid" #[tyBool] #[] layUnit (some 1) true
  | 34 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_zero_valid" #[tyChar] #[] layUnit (some 1) true
  | 41 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_zero_valid" #[tyMaybeUninitU32] #[] layUnit (some 1) true
  | 42 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_zero_valid" #[tyAlign64Zst] #[] layUnit (some 1) true
  | 44 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_zero_valid" #[tyRawConstU8] #[] layUnit (some 1) true
  | 45 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_zero_valid" #[tyF32] #[] layUnit (some 1) true
  | 51 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_mem_uninitialized_valid" #[tyMaybeUninitU8] #[] layUnit (some 1) true
  | 52 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_mem_uninitialized_valid" #[tyUnitMaybeUninitU8] #[] layUnit (some 1) true
  | 54 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_mem_uninitialized_valid" #[tyArrMaybeUninitU8x4] #[] layUnit (some 1) true
  | 96 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "assert_inhabited" #[tyBoxNever] #[] layUnit (some 1) true
  -- `discriminant_value`
  | 57 => tadRunWithSetupRaw tb (tadSetupAllocPtr 1 1 [(0, 1, 255)] 0 (mkRefLay tyRefOrdering))
            "discriminant_value" #[tyOrdering] layI8
  | 58 => tadRunWithSetupRaw tb (tadSetupAllocPtr 4 4 [(0, 4, 9)] 0 (mkRefLay tyRefU32))
            "discriminant_value" #[tyU32] layU8
  | 59 => tadRunWithSetupRaw tb (tadSetupAllocPtr 1 1 [(0, 1, 1)] 0 (mkRefLay tyRefNonZeroEnum))
            "discriminant_value" #[tyNonZeroEnum] layU8
  | 60 => tadRunWithSetupRaw tb (tadSetupAllocPtr 2 2 [(0, 2, 300)] 0 (mkRefLay tyRefNeg16))
            "discriminant_value" #[tyNeg16] layI16
  | 61 => tadRunWithSetupRaw tb (tadSetupAllocPtr 2 2 [(0, 2, 5)] 0 (mkRefLay tyRefNeg16))
            "discriminant_value" #[tyNeg16] layI16
  | 62 => tadRunWithSetupRaw tb (tadSetupAllocPtr 1 1 [(0, 1, 2)] 0 (mkRefLay tyRefOrdering))
            "discriminant_value" #[tyOrdering] layI8
  | 63 => tadRunWithSetupRaw tb tadSetupCase63 "discriminant_value" #[tyOrdering] layI8
  | 64 => tadRunWithSetupRaw tb (tadSetupAllocPtr 1 1 [(0, 1, 0)] 0 (mkRefLay tyRefNever))
            "discriminant_value" #[tyNever] layU8
  | 65 => tadRunWithSetupRaw tb (tadSetupAllocPtr 8 4 [(0, 4, 1), (4, 4, 7)] 0 (mkRefLay tyRefOptionU32))
            "discriminant_value" #[tyOptionU32] layIsize
  | 66 => tadRunWithSetupRaw tb (tadSetupAllocPtr 4 4 [(0, 4, 5)] 0 (mkRefLay tyRefGuarded))
            "discriminant_value" #[tyGuarded] layU8
  | 68 => tadRunWithSetupRaw tb (tadSetupAllocPtr 8 4 [(0, 1, 1), (4, 4, 7)] 0 (mkRefLay tyRefPresentNever))
            "discriminant_value" #[tyPresentNever] layIsize
  -- `abort_immediate` (and F1-mapped `core::intrinsics::abort`)
  | 69 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "abort_immediate" #[] #[] layUnit none true
  | 70 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "abort_immediate" #[] #[] layUnit (some 1) true
  | 71 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "abort_immediate" #[] #[] layUnit (some 1) true
  | 72 => tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "abort_immediate" #[] #[] layUnit none true
  -- `float_to_int_unchecked`
  | 74 => tadRunFloatToIntRaw tb layF32 layU8 0xBF666666
  | 75 => tadRunFloatToIntRaw tb layF32 layU8 0x437FFD71
  | 76 => tadRunFloatToIntRaw tb layF32 layI8 0xC300FD71
  | 77 => tadRunFloatToIntRaw tb layF32 layI32 0xCF000000
  | 78 => tadRunFloatToIntRaw tb layF32 layI32 0xCF000001
  | 79 => tadRunFloatToIntRaw tb layF32 layU8 0x43800000
  | 80 => tadRunFloatToIntRaw tb layF32 layU8 0xBF800000
  | 81 => tadRunFloatToIntRaw tb layF32 layU8 0x7FC00000
  | 82 => tadRunFloatToIntRaw tb layF32 layU8 0x7F800000
  | 83 => tadRunFloatToIntRaw tb layF64 layI128 0xC7E0000000000000
  | 84 => tadRunFloatToIntRaw tb layF64 layI128 0x47E0000000000000
  | 85 => tadRunFloatToIntRaw tb layF64 layU128 0x47E0000000000000
  | 87 =>
    match tadScalarOp layF32 0x3F800000 with
    | .ok fOp =>
      tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ "float_to_int_unchecked" #[tyF32, tyU8] #[fOp, fOp] layU8 (some 1)
    | .error e => { obs := tadObsOfStepError e, err? := some e }
  | 88 => tadRunFloatToIntRaw tb layF64 layI64 0x8000000000000000
  -- Case 89: `offset_of` with uninitialized `u32` variant operand read via `Miri.Interpreter.readImmediate`
  | 89 =>
    tadRunWithSetupRaw tb (fun st0 => do
        let (ptr, st) ← lmAllocate st0 4 4
        let uninitOp : OpTy Provenance := ⟨.indirect ⟨ptr, .none, none⟩, layU32⟩
        match tadScalarOp layU32 0 with
        | .ok fOp => pure (#[uninitOp, fOp], st)
        | .error e => .error (.step e))
      "offset_of" #[tyPairU8U32] layUsize
  -- Remaining `discriminant_value` cases (`97..101, 103, 104, 106..108, 111, 113, 114`)
  | 97 => tadRunWithSetupRaw tb (tadSetupAllocPtr 8 4 [(0, 4, 1)] 0 (mkRefLay tyRefOptionU32))
            "discriminant_value" #[tyOptionU32] layIsize
  | 98 => tadRunWithSetupRaw tb (tadSetupAllocPtr 8 4 [(4, 4, 7)] 0 (mkRefLay tyRefOptionU32))
            "discriminant_value" #[tyOptionU32] layIsize
  | 99 => tadRunWithSetupRaw tb (tadSetupAllocPtr 8 4 [(4, 4, 1)] 0 (mkRefLay tyRefTagAt4))
            "discriminant_value" #[tyTagAt4] layIsize
  | 100 => tadRunDiscrIntPtrRaw tb tyU32 (mkRefLay tyRefU32) layU8 0
  | 101 => tadRunDiscrIntPtrRaw tb tyOptionNever (mkRefLay tyRefOptionNever) layIsize 0
  | 103 => tadRunWithSetupRaw tb (tadSetupAllocPtr 12 4 [(0, 4, 0), (4, 4, 0)] 1 (mkRefLay tyRefOptionU32))
             "discriminant_value" #[tyOptionU32] layIsize
  | 104 => tadRunDiscrIntPtrRaw tb tyOrdering (mkRefLay tyRefOrdering) layI8 0
  | 106 => tadRunDiscrIntPtrRaw tb tyOptionNever (mkRefLay tyRefOptionNever) layIsize 1
  | 107 => tadRunWithSetupRaw tb (tadSetupAllocPtr 4 4 [] 0 (mkRefLay tyRefU32))
             "discriminant_value" #[tyU32] layU8
  | 108 => tadRunDiscrIntPtrRaw tb tyAlign64Zst (mkRefLay tyRefAlign64Zst) layU8 1
  | 111 =>
    tadRunWithSetupRaw tb (fun st0 => do
        let (ptr, st) ← lmAllocate st0 4 4
        let st ← lmStore st ptr 4 9
        let st ← lmDeallocate st ptr 4 4
        match tadPtrOp (mkRefLay tyRefU32) ptr with
        | .ok op => pure (#[op], st)
        | .error e => .error (.step e))
      "discriminant_value" #[tyU32] layU8
  | 113 => tadRunArrOrderingRaw tb 1
  | 114 => tadRunArrOrderingRaw tb 2
  | _ => { obs := .unsupported }

/-- **Real 116-case LeanMiri observer** projecting `.obs` from the unified `lmTadExec` engine. -/
def lmTadObserve (tb : Bool) (idx : Nat) : LmTadObs :=
  (lmTadExec tb idx).obs

/-- The real LeanMiri `TadLmAuthority` for Episode 2. -/
def lmTadAuthority : TadLmAuthority where
  Obs := LmTadObs
  observe := lmTadObserve
  toVerdict := lmTadToVerdict

/-! ## §5. F2 Intentional Split & F18 Witnesses via Unmodified `ValidityVisitor.visit` -/

/-- Fill mode for validating an allocation through unmodified `Miri.Interpreter.ValidityVisitor.visit`. -/
inductive LmFillMode where
  | oneByte    -- 0x01 bytes (non-zero, non-null) for `assert_inhabited` / F18
  | zeroByte   -- 0x00 bytes for `assert_zero_valid`
  | uninit     -- uninitialized allocation for `assert_mem_uninitialized_valid`
  deriving DecidableEq, Repr

/-- Allocate a live memory block of `lay.layout.size` bytes (at least 1 byte if ZST so an allocation
exists, aligned to `lay.layout.align.abi`), populate it with `fill`, and execute unmodified vendored
`Miri.Interpreter.ValidityVisitor.visit` with `debugAssertions := true`. -/
def lmTadValidateFill (tb : Bool) (lay : LocalLayout) (fill : LmFillMode) :
    Except StepError Unit :=
  let sz := max lay.layout.size.bytes.toNat 1
  let al := match lay.layout.align.abi.bytes with | .ok b => b.toNat | .error _ => 1
  let setup : Except LmFailure (Pointer (Option Provenance) × LmState) := do
    let (ptr, st) ← lmAllocate (lmInit tb) sz al
    let st ← match fill with
      | .uninit => pure st
      | .zeroByte =>
        (List.range sz).foldlM (fun s i =>
          lmStore s { ptr with offset := Size.ofBytes (ptr.offset.bytes + UInt64.ofNat i) } 1 0) st
      | .oneByte =>
        (List.range sz).foldlM (fun s i =>
          lmStore s { ptr with offset := Size.ofBytes (ptr.offset.bytes + UInt64.ofNat i) } 1 1) st
    pure (ptr, st)
  match setup with
  | .error _ => .error (.invalidProgram "validity fill setup failed")
  | .ok (ptr, lm1) =>
    let place : RuntimePlace Provenance := ⟨.memory ⟨ptr, .none, none⟩, lay⟩
    let session : ValidityVisitor.Session Provenance :=
      { path := ⟨s!"ty#{lay.ty}", #[]⟩
        flags := ⟨false, false⟩
        ctfeMode := none
        refTracking := none
        dataBytes := none }
    match ValidityVisitor.visit tadValidityHooks () 8 session place ⟨lm1, none⟩ with
    | .ok _ _ => .ok ()
    | .error err _ => .error err

/-- Map every one of the 13 `assertSplit` catalog cases to `(intrinsicName, tyLay, fillMode,
diverging)` (`diverging = true` on `fCallDiv` cases `28` and `43`). -/
def lmAssertSplitSpec : Nat → Option (String × LocalLayout × LmFillMode × Bool)
  | 26 => some ("assert_inhabited", layNever, .oneByte, false)
  | 28 => some ("assert_inhabited", layPairU8Never, .oneByte, true)
  | 31 => some ("assert_inhabited", layZstUninhabited, .oneByte, false)
  | 35 => some ("assert_zero_valid", layNonZeroU8, .zeroByte, false)
  | 36 => some ("assert_zero_valid", mkRefLay tyRefU32, .zeroByte, false)
  | 38 => some ("assert_zero_valid", layPairU32NonZero, .zeroByte, false)
  | 43 => some ("assert_zero_valid", mkRefLay tyRefU32, .zeroByte, true)
  | 48 => some ("assert_mem_uninitialized_valid", mkRefLay tyRefU32, .uninit, false)
  | 53 => some ("assert_mem_uninitialized_valid", layOptionU32, .uninit, false)
  | 56 => some ("assert_mem_uninitialized_valid", mkRefLay tyRefAlign64Zst, .uninit, false)
  | 92 => some ("assert_mem_uninitialized_valid", layPresentNever, .uninit, false)
  | 93 => some ("assert_mem_uninitialized_valid", layTagAt4, .uninit, false)
  | 94 => some ("assert_mem_uninitialized_valid", layBoxU32, .uninit, false)
  | _ => none

/-- Check BOTH halves of the F2 split on an `assertSplit` cell (faithful to `fCallDiv` diverging
call sites `28` and `43`!):
1. Unmodified `Miri.Interpreter.Intrinsics.eval` with `ret = some 1` returns `{ obs := .okUnit,
   err? := none }` (Miri's intentional NOP per `7fa591d7:src/intrinsics/mod.rs:144` /
   `Intrinsics.lean:512`, writing no destination);
2. On diverging `fCallDiv` cells (`28`, `43`, `diverging = true`), executing unmodified
   `Intrinsics.eval` at the ACTUAL catalog call site (`ret = none`) does NOT abort — it falls
   through into `returnToBlock none` UB (`"entering unreachable code after diverging intrinsic returned"`),
   contrasting directly with Trusted/MiniRust aborting before return; AND
3. Unmodified `Miri.Interpreter.ValidityVisitor.visit` rejects the corresponding fill with
   `.error (.undefinedBehavior _)`! -/
def lmCheckAssertSplitCell (tb : Bool) (idx : Nat) : Bool :=
  match lmAssertSplitSpec idx with
  | none => false
  | some (intrName, lay, fill, diverging) =>
    let miriNop :=
      tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ intrName #[lay.ty] #[] layUnit (some 1) true ==
        { obs := .okUnit, err? := none }
    let divCallSiteOk :=
      if diverging then
        tadEvalIntrinsicRaw ⟨lmInit tb, none⟩ intrName #[lay.ty] #[] layUnit none true ==
          { obs := .ub,
            err? := some (.undefinedBehavior "entering unreachable code after diverging intrinsic returned") }
      else true
    let validityRejects :=
      match lmTadValidateFill tb lay fill with
      | .error (.undefinedBehavior _) => true
      | _ => false
    miriNop && divCallSiteOk && validityRejects

/-! ### Causal Controls (evidence only — never reached from `lmTadObserve`) -/

/-- **Case `63` one-bit control family**: identical to `tadSetupCase63` except that the
`discriminant_value` operand is the child `&mut Ordering` (local access) when
`readThroughChild = true`, and the reborrow uses retag `mode` (`.FnEntry` = protected,
`.Default` = unprotected). `tadSetupCase63Control false .FnEntry` IS `tadSetupCase63`
(`tadSetupCase63Control_canonical`). -/
def tadSetupCase63Control (readThroughChild : Bool) (mode : RetagPolicy.RetagMode)
    (st0 : LmState) : Except LmFailure (Array (OpTy Provenance) × LmState) := do
  let (raw, st) ← lmAllocate st0 1 1
  let st ← lmStore st raw 1 255
  let (mutRef, st) ← lmRetag st raw .reference lmFrozenFacts .Mutable mode true
  let st ← lmStore st mutRef 1 255
  match tadPtrOp
      (if readThroughChild then mkRefLay tyRefOrdering else mkRawPtrLay tyRawConstOrdering)
      (if readThroughChild then mutRef else raw) with
  | .ok op => pure (#[op], st)
  | .error e => .error (.step e)

theorem tadSetupCase63Control_canonical : tadSetupCase63Control false .FnEntry = tadSetupCase63 :=
  rfl

/-- Structural Tree Borrows failure classifier for case `63`: runs unmodified
`Intrinsics.eval "discriminant_value"` and returns `true` iff it faults with UB AND the vendored
`BorrowTree` access status recorded by `tadBeforeMemoryRead` is
`AccessFailure _ (TransitionError _ (ProtectedDisabled Unique))` (a protected active `&mut` being
disabled by a foreign read). -/
def tadCase63ProtectedDisabled (setup : LmState → Except LmFailure (Array (OpTy Provenance) × LmState))
    (tb : Bool) : Bool :=
  match setup (lmInit tb) with
  | .ok (args, lm1) =>
    match Intrinsics.eval tadIntrinsicHooks () "discriminant_value" #[tyOrdering] args
        (tadDestOp layI8) (some 1) ⟨lm1, none⟩ with
    | .error (.undefinedBehavior _) st1 =>
      match st1.lm.ctx.pending with
      | some (.treeAccess (.AccessFailure _ (.TransitionError _ (.ProtectedDisabled .Unique)))) => true
      | _ => false
    | _ => false
  | .error _ => false

/-- Expected `ValidityVisitor.visit` rejection reason for each `assertSplit` cell:
- exact `never value` message at the exact `!` field path for `26/28/31`;
- exact `encountered a null reference` message for `36/43`;
- the exact `NonZero<u8>` FIELD PATH prefix (`validation.0: ` for `35`, `validation.1.0: ` for
  `38`). NOTE: the remainder of these messages is a `reprStr` of the structured
  `ValidityError.failure (.invalidScalarBits 0 …)` that the kernel cannot normalize, so it is a
  PREFIX check here; the structured `Validity.checkScalar` result itself is pinned separately (on a
  synthetic scalar) by `lmTad_nonzero_checkScalar_structured`;
- the `InvalidUninitBytes: ` PREFIX (vendored `readImmediate` uninit failure) for every uninit-fill
  cell (`48/53/56/92/93/94`), again because the `AllocError` payload is a `reprStr`. -/
def lmAssertSplitReasonOk (r : Except StepError Unit) : Nat → Bool
  | 26 => r == .error (.undefinedBehavior "validation: never value")
  | 28 | 31 => r == .error (.undefinedBehavior "validation.1: never value")
  | 36 | 43 => r == .error (.undefinedBehavior "validation: encountered a null reference")
  | 35 => match r with | .error (.undefinedBehavior s) => s.startsWith "validation.0: " | _ => false
  | 38 => match r with | .error (.undefinedBehavior s) => s.startsWith "validation.1.0: " | _ => false
  | 48 | 53 | 56 | 92 | 93 | 94 =>
    match r with | .error (.undefinedBehavior s) => s.startsWith "InvalidUninitBytes: " | _ => false
  | _ => false

/-- Store a genuine provenance-carrying pointer scalar into an 8-byte slot via unmodified vendored
`Allocation.writeScalar`, then validate `ptrLay` (`&u32`, `&Align64Zst`, `Box<u32>`) through
unmodified `Miri.Interpreter.ValidityVisitor.visit`. Closes valid-fill non-vacuity for ALL 5
safe-pointer `assertSplit` cells (`36, 43, 48, 56, 94`). -/
def lmTadValidateLivePtr (tb : Bool) (pointeeSz pointeeAlign : Nat) (ptrLay : LocalLayout) :
    Except StepError Unit :=
  let setup : Except LmFailure (Pointer (Option Provenance) × LmState) := do
    let (targetPtr, st) ← lmAllocate (lmInit tb) pointeeSz pointeeAlign
    let (slotPtr, st) ← lmAllocate st 8 8
    match Scalar.fromMaybePointer lmLayout targetPtr with
    | .error e => .error (.scalar e)
    | .ok ptrSc =>
      let (id, off, prov, allocation) ← lmAccessTarget st slotPtr 8
      let range : AllocRange := ⟨off, Size.ofBytes 8⟩
      let st ← lmTreeAccess st true allocation slotPtr id prov range
      match st.mem.live.find? (fun entry => entry.1 == id) with
      | none => .error (.access (.allocationLookup (.unavailable id)))
      | some (_, entry) =>
        match Allocation.writeScalar lmLayout range ptrSc entry.allocation with
        | .error e _ => .error (.allocation e)
        | .ok () written =>
          match st.mem.setLiveAllocation id written with
          | .error e => .error (.access (.allocationLookup e))
          | .ok mem => .ok (slotPtr, { st with mem := mem })
  match setup with
  | .error _ => .error (.invalidProgram "live-pointer validity setup failed")
  | .ok (slotPtr, lm1) =>
    let place : RuntimePlace Provenance := ⟨.memory ⟨slotPtr, .none, none⟩, ptrLay⟩
    let session : ValidityVisitor.Session Provenance :=
      { path := ⟨s!"ty#{ptrLay.ty}", #[]⟩
        flags := ⟨false, false⟩
        ctfeMode := none
        refTracking := none
        dataBytes := none }
    match ValidityVisitor.visit tadValidityHooks () 8 session place ⟨lm1, none⟩ with
    | .ok _ _ => .ok ()
    | .error err _ => .error err

/-- Valid-control kind for EVERY inhabited `assertSplit` layout (all 10 of 10: `35, 36, 38, 43, 48,
53, 56, 92, 93, 94` — zero skipped inhabited layouts!). -/
inductive LmValidControl where
  | fill (mode : LmFillMode)
  | livePtr (pointeeSz pointeeAlign : Nat)
  deriving DecidableEq, Repr

/-- Valid control for EVERY inhabited `assertSplit` layout (`none` strictly on the 3 genuinely
uninhabited types `26 = !`, `28 = (u8, !)`, `31 = ZstUninhabited`). -/
def lmAssertSplitValidControl? : Nat → Option LmValidControl
  | 35 | 38 => some (.fill .oneByte)
  | 53 | 92 | 93 => some (.fill .zeroByte)
  | 36 | 43 | 48 | 94 => some (.livePtr 4 4)
  | 56 => some (.livePtr 1 64)
  | _ => none

/-- Per-cell F2 non-vacuity: the split fill is rejected for the EXACT expected reason, AND for
EVERY ONE of the 10 inhabited `assertSplit` layouts the SAME layout under a valid representation
(valid byte fill OR genuine live provenance pointer) is ACCEPTED by `ValidityVisitor.visit`! -/
def lmAssertSplitNonVacuous (tb : Bool) (idx : Nat) : Bool :=
  match lmAssertSplitSpec idx with
  | none => false
  | some (_, lay, fill, _) =>
    lmAssertSplitReasonOk (lmTadValidateFill tb lay fill) idx &&
    (match lmAssertSplitValidControl? idx with
     | some (.fill f) => lmTadValidateFill tb lay f == .ok ()
     | some (.livePtr pSz pAl) => lmTadValidateLivePtr tb pSz pAl lay == .ok ()
     | none => true)

/-- Evidence-only raw `StepError` projection from `tadEvalIntrinsicRaw` (never reached from
`lmTadObserve`, verified by the trailing audit). -/
def tadEvalIntrinsicRawErr (st0 : TadLmState) (name : String) (types : Array Miri.MIR.TyId)
    (args : Array (OpTy Provenance)) (destLay : LocalLayout)
    (ret : Option Miri.MIR.BasicBlockId) : Option StepError :=
  (tadEvalIntrinsicRaw st0 name types args destLay ret).err?

/-- Evidence-only raw `StepError` projection from the SINGLE unified executor `lmTadExec`:
`lmTadObserve tb idx` and `lmTadRawErr tb idx` provably inspect the EXACT same `Intrinsics.eval`
execution (`lmTadObserve_rawErr_same_exec`), making fixture drift impossible by construction. -/
def lmTadRawErr (tb : Bool) (idx : Nat) : Option StepError :=
  (lmTadExec tb idx).err?

/-- Definitional proof that `lmTadObserve` and `lmTadRawErr` read from the EXACT SAME `lmTadExec`
execution on every `(tb, idx)`. -/
theorem lmTadObserve_rawErr_same_exec (tb : Bool) (idx : Nat) :
    lmTadObserve tb idx = (lmTadExec tb idx).obs ∧
    lmTadRawErr tb idx = (lmTadExec tb idx).err? :=
  ⟨rfl, rfl⟩

/-- Every LM-gated cell whose frozen verdict is UB in some mode (computed, not assumed: see
`lmTad_ub_reason_locks_complete`). -/
def lmUbCells : List Nat :=
  [29, 61, 62, 63, 64, 68, 78, 79, 80, 81, 82, 84, 87, 89, 98, 100, 101, 103, 104, 108, 111, 114]

/-- Expected vendored UB reason per LM UB cell, in EITHER mode (exact message where the message is
a literal; a fixed prefix where the vendored `MemoryErrors` message embeds a `reprStr` payload —
with structured `checkPtrAlign` misalignment also pinned directly by
`lmTad_align_checkPtrAlign_structured`; `63` basic is not UB and has no error). -/
def lmUbReasonOk (tb : Bool) (idx : Nat) (r : Option StepError) : Bool :=
  let exact (msg : String) : Bool := match r with | some (.undefinedBehavior s) => s == msg | _ => false
  let pre (p : String) : Bool := match r with | some (.undefinedBehavior s) => s.startsWith p | _ => false
  match idx with
  | 29 => exact "entering unreachable code after diverging intrinsic returned"
  | 61 => exact "InvalidTag(no declared discriminant)"
  | 62 | 68 => exact "InvalidTag(outside valid range)"
  | 63 => if tb then pre "Tree Borrows read failed: " else r.isNone
  | 64 => exact "UninhabitedEnumVariantRead(None)"
  | 78 | 79 | 80 | 81 | 82 | 84 => exact "float_to_int_unchecked value cannot be represented in target type"
  | 87 => exact "intrinsic argument count mismatch"
  | 89 | 98 => pre "InvalidUninitBytes: "
  | 100 | 101 | 104 => exact "DanglingIntPointer (null reference)"
  | 103 | 108 => pre "AlignmentCheckFailed: "
  | 111 => pre "PointerUseAfterFree: "
  | 114 => pre "PointerOutOfBounds: "
  | _ => false

/-- Per-cell check directly on the SINGLE unified execution `lmTadExec tb idx`: verifies the
expected vendored UB reason AND that `obs` classifies `err?` identically (`tadObsOfStepError`),
with zero fixture duplication between `lmTadObserve` and `lmTadRawErr`. -/
def lmUbCellOk (tb : Bool) (idx : Nat) : Bool :=
  let r := lmTadExec tb idx
  lmUbReasonOk tb idx r.err? &&
  (match r.err? with
   | some e => tadObsOfStepError e == r.obs
   | none => r.obs != .ub)

/-! ## §6. Kernel-Checked `unroll_loops` Twins (`eq_src` Back to Unmodified Vendored Miri) -/

/-- Construct a singleton `ProvenanceMap` directly via `constructor`, matching the RHS of
vendored `ProvenanceMap.insertPtr_new` definitionally without well-founded `sortedKeys`. -/
private def tadMkSingletonProv {Prov : Type} (offset : Size) (prov : Prov) :
    ProvenanceMap Prov := by
  constructor
  · exact #[(offset, prov)]
  · exact none

/-- Structural twin of `ProvenanceMap.insertPtr` on empty maps (kernel-certified via vendored
`ProvenanceMap.insertPtr_new`), avoiding well-founded recursion when writing live provenance
pointers in `lmTadValidateLivePtr`. -/
def tadInsertPtrU {Prov : Type} (offset : Size) (prov : Prov) (pointerSize : Size)
    (m : ProvenanceMap Prov) : EStateM.Result ProvenanceMapError (ProvenanceMap Prov) Unit :=
  if m.ptrs.isEmpty && m.byteFragments.isNone && pointerSize.bytes != 0 then
    match (allocRange offset pointerSize).endExclusive with
    | .ok _ => .ok () (tadMkSingletonProv offset prov)
    | .error _ => ProvenanceMap.insertPtr offset prov pointerSize m
  else
    ProvenanceMap.insertPtr offset prov pointerSize m

theorem tadInsertPtrU.eq_src :
    @Miri.Memory.ProvenanceMap.insertPtr = @tadInsertPtrU := by
  funext Prov offset prov pointerSize m
  rcases m with ⟨⟨l⟩, frags⟩
  cases l with
  | cons _ _ => rfl
  | nil =>
    cases frags with
    | some _ => rfl
    | none =>
      cases hP : (pointerSize.bytes != 0) with
      | false =>
        unfold tadInsertPtrU
        simp [hP]
      | true =>
        have hNe : pointerSize.bytes ≠ 0 := bne_iff_ne.mp hP
        cases hEnd : (allocRange offset pointerSize).endExclusive with
        | error _ =>
          unfold tadInsertPtrU
          simp [hP, hEnd]
        | ok finish =>
          change ProvenanceMap.insertPtr offset prov pointerSize ProvenanceMap.new = _
          have hNew := ProvenanceMap.insertPtr_new (P := Prov) offset pointerSize finish prov hNe hEnd
          unfold tadInsertPtrU
          simp only [Array.isEmpty, Array.size, List.length_nil, decide_true,
            Option.isNone_none, hP, Bool.true_and, ↓reduceIte, hEnd]
          exact hNew

unroll_loops tadWriteScalarU := Miri.Memory.Allocation.writeScalar fuel 0 with tadInsertPtrU

unroll_loops tadGetAllocRawU := Miri.Memory.MemoryLifecycle.getAllocRaw fuel 0 with findGlobalU
unroll_loops tadGetPtrAllocationU := Miri.Memory.AllocationAccess.getPtrAllocation fuel 0
  with tadGetAllocRawU
unroll_loops tadGetPtrAllocU := Miri.Memory.AllocationAccess.getPtrAlloc fuel 0
  with tadGetPtrAllocationU
unroll_loops tadGetPlaceAllocU := Miri.Interpreter.getPlaceAlloc fuel 0 with tadGetPtrAllocU
unroll_loops tadReadImmediateFromMplaceRawU := Miri.Interpreter.readImmediateFromMplaceRaw fuel 0
  with tadGetPlaceAllocU
unroll_loops tadReadImmediateRawU := Miri.Interpreter.readImmediateRaw fuel 0
  with tadReadImmediateFromMplaceRawU
unroll_loops tadReadImmediateMiriU := Miri.Interpreter.readImmediate fuel 0
  with tadReadImmediateRawU

unroll_loops tadBeforeMemoryReadU := tadBeforeMemoryRead fuel 0 with performBorrowAccessRangeU
unroll_loops tadAccessHooksU := tadAccessHooks fuel 0 with tadBeforeMemoryReadU
unroll_loops tadReadImmediateU := tadReadImmediate fuel 0 with tadReadImmediateMiriU, tadAccessHooksU
unroll_loops tadDerefPointerU := tadDerefPointer fuel 0 with tadReadImmediateU, getAllocInfoU
unroll_loops tadDiscriminantHooksU := tadDiscriminantHooks fuel 0 with tadReadImmediateU
unroll_loops tadCastHooksStubU := tadCastHooksStub fuel 0 with tadReadImmediateU
unroll_loops tadSimdHooksStubU := tadSimdHooksStub fuel 0 with tadCastHooksStubU
unroll_loops tadIntrinsicHooksU := tadIntrinsicHooks fuel 0
  with tadSimdHooksStubU, tadReadImmediateU, tadDerefPointerU, tadDiscriminantHooksU
unroll_loops tadEvalIntrinsicRawU := tadEvalIntrinsicRaw fuel 0 with tadIntrinsicHooksU
unroll_loops tadEvalIntrinsicU := tadEvalIntrinsic fuel 0 with tadEvalIntrinsicRawU
unroll_loops tadRunWithSetupRawU := tadRunWithSetupRaw fuel 0 with tadEvalIntrinsicRawU
unroll_loops tadRunWithSetupU := tadRunWithSetup fuel 0 with tadRunWithSetupRawU
unroll_loops tadSetupAllocPtrU := tadSetupAllocPtr fuel 0 with lmAllocateU, lmStoreU
unroll_loops tadSetupCase63U := tadSetupCase63 fuel 0 with lmAllocateU, lmStoreU, lmRetagU
unroll_loops tadRunArrOrderingRawU := tadRunArrOrderingRaw fuel 0
  with lmAllocateU, lmStoreU, tadIntrinsicHooksU, tadEvalIntrinsicRawU
unroll_loops tadRunOffsetOfRawU := tadRunOffsetOfRaw fuel 0 with tadEvalIntrinsicRawU
unroll_loops tadRunFloatToIntRawU := tadRunFloatToIntRaw fuel 0 with tadEvalIntrinsicRawU
unroll_loops tadRunFloatToIntU := tadRunFloatToInt fuel 0 with tadRunFloatToIntRawU
unroll_loops tadRunDiscrIntPtrRawU := tadRunDiscrIntPtrRaw fuel 0 with tadEvalIntrinsicRawU

unroll_loops lmTadExecU := lmTadExec fuel 0
  with tadEvalIntrinsicRawU, tadRunWithSetupRawU, tadSetupAllocPtrU, tadSetupCase63U,
    tadRunArrOrderingRawU, tadRunOffsetOfRawU, tadRunFloatToIntRawU, tadRunDiscrIntPtrRawU,
    lmAllocateU, lmStoreU, lmDeallocateU
unroll_loops lmTadObserveU := lmTadObserve fuel 0 with lmTadExecU
unroll_loops lmTadRawErrU := lmTadRawErr fuel 0 with lmTadExecU
unroll_loops tadEvalIntrinsicRawErrU := tadEvalIntrinsicRawErr fuel 0 with tadEvalIntrinsicRawU

unroll_loops tadValidityHooksU := tadValidityHooks fuel 0
  with tadDiscriminantHooksU, tadReadImmediateU, getAllocInfoU
unroll_loops lmTadValidateFillU := lmTadValidateFill fuel 0
  with lmAllocateU, lmStoreU, tadValidityHooksU
unroll_loops lmTadValidateLivePtrU := lmTadValidateLivePtr fuel 0
  with lmAllocateU, lmAccessTargetU, lmTreeAccessU, tadWriteScalarU, tadValidityHooksU
unroll_loops lmCheckAssertSplitCellU := lmCheckAssertSplitCell fuel 0
  with tadEvalIntrinsicRawU, lmTadValidateFillU
unroll_loops tadSetupCase63ControlU := tadSetupCase63Control fuel 0 with lmAllocateU, lmStoreU, lmRetagU
unroll_loops tadCase63ProtectedDisabledU := tadCase63ProtectedDisabled fuel 0 with tadIntrinsicHooksU
unroll_loops lmAssertSplitNonVacuousU := lmAssertSplitNonVacuous fuel 0
  with lmTadValidateFillU, lmTadValidateLivePtrU
unroll_loops lmUbCellOkU := lmUbCellOk fuel 0 with lmTadExecU

/-! ## §7. Correspondence Theorems, Side Checks, Mode Sensitivity, & F1/F2/F10/F18 Companions -/

private theorem list_range_all_split (p : Nat → Bool) (a b : Nat)
    (ha : (List.range a).all p = true)
    (hb : (List.range b).all (fun k => p (a + k)) = true) :
    (List.range (a + b)).all p = true := by
  rw [List.all_eq_true]
  intro x hx
  have hlt := List.mem_range.mp hx
  by_cases hxa : x < a
  · exact List.all_eq_true.mp ha x (List.mem_range.mpr hxa)
  · have hk : x - a < b := by omega
    have h := List.all_eq_true.mp hb (x - a) (List.mem_range.mpr hk)
    have heq : a + (x - a) = x := by omega
    rw [heq] at h
    exact h

-- Chunked kernel verification of all 116 × 2 = 232 cells via `lmTadObserveU`, then transported
-- back to unmodified vendored Miri (`lmTadAuthority`) via `lmTadObserveU.eq_src`.
private theorem lmTad_chunk0U :
    (allTbModes.all fun tb => (List.range 30).all fun idx =>
      !lmGateIdx idx || decide (lmTadToVerdict (lmTadObserveU tb idx) = some (cellOf (tadExpectedV06 tb) idx))) = true := by
  kernel_rfl

private theorem lmTad_chunk1U :
    (allTbModes.all fun tb => (List.range 30).all fun k =>
      let idx := 30 + k
      !lmGateIdx idx || decide (lmTadToVerdict (lmTadObserveU tb idx) = some (cellOf (tadExpectedV06 tb) idx))) = true := by
  kernel_rfl

private theorem lmTad_chunk2U :
    (allTbModes.all fun tb => (List.range 30).all fun k =>
      let idx := 60 + k
      !lmGateIdx idx || decide (lmTadToVerdict (lmTadObserveU tb idx) = some (cellOf (tadExpectedV06 tb) idx))) = true := by
  kernel_rfl

private theorem lmTad_chunk3U :
    (allTbModes.all fun tb => (List.range 26).all fun k =>
      let idx := 90 + k
      !lmGateIdx idx || decide (lmTadToVerdict (lmTadObserveU tb idx) = some (cellOf (tadExpectedV06 tb) idx))) = true := by
  kernel_rfl

/-- **Main LeanMiri gated correspondence certificate**: unmodified vendored Miri (`lmTadAuthority`)
agrees with the frozen Trusted table on EVERY `lmGateIdx` cell (`threeWay` + `trustedLm`) in BOTH
`basic` and `treeBorrows` modes. -/
theorem lmTadAuthority_tableCheck : lmTableCheckOf lmTadAuthority = true := by
  change (allTbModes.all fun tb => (List.range 116).all fun idx =>
    !lmGateIdx idx || decide (lmTadToVerdict (lmTadObserve tb idx) = some (cellOf (tadExpectedV06 tb) idx))) = true
  rw [lmTadObserveU.eq_src]
  have h0 := List.all_eq_true.mp lmTad_chunk0U
  have h1 := List.all_eq_true.mp lmTad_chunk1U
  have h2 := List.all_eq_true.mp lmTad_chunk2U
  have h3 := List.all_eq_true.mp lmTad_chunk3U
  have combine : ∀ tb : Bool,
      ((List.range 116).all fun idx =>
        !lmGateIdx idx || decide (lmTadToVerdict (lmTadObserveU tb idx) = some (cellOf (tadExpectedV06 tb) idx))) = true := by
    intro tb
    have hmem : tb ∈ allTbModes := allTbModes_complete tb
    have c0 := h0 tb hmem
    have c1 := h1 tb hmem
    have c2 := h2 tb hmem
    have c3 := h3 tb hmem
    exact list_range_all_split _ 90 26
      (list_range_all_split _ 60 30 (list_range_all_split _ 30 30 c0 c1) c2) c3
  exact List.all_eq_true.mpr fun tb _ => combine tb

/-- **Fail-closed out-of-range obligation**: `lmTadAuthority` returns `some .unsupported` for every
`idx ≥ tadCaseCount` in both modes. -/
theorem lmTadAuthority_failClosed : TadLmFailClosed lmTadAuthority := by
  intro tb idx hge
  unfold tadCaseCount at hge
  change lmTadToVerdict (lmTadObserve tb idx) = some .unsupported
  unfold lmTadObserve lmTadExec
  split <;> first | rfl | omega

/-- **Honest fail-closed boundary INSIDE the catalog**: on EVERY cell that is not LM-gated
(`assertSplit`, `trustedOnly`, `honestUnsupported`) and in BOTH modes, the real observer reports
`.unsupported` — LeanMiri never asserts an uncertified verdict (e.g. it does NOT report the
`assertSplit` NOP `()` as if it matched Trusted's abort). -/
theorem lmTad_ungated_failClosed :
    ∀ tb idx, idx < tadCaseCount → lmGateIdx idx = false → lmTadObserve tb idx = .unsupported := by
  rw [lmTadObserveU.eq_src]
  have hT : (allTbModes.all fun tb => (List.range tadCaseCount).all fun idx =>
      lmGateIdx idx || decide (lmTadObserveU tb idx = .unsupported)) = true := by kernel_rfl
  intro tb idx hi hg
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hT tb (allTbModes_complete tb)) idx
    (List.mem_range.mpr hi)
  rw [hg, Bool.false_or] at h2
  exact of_decide_eq_true h2

/-- **LeanMiri `typeQuery` domain side check** (via `lmTypeQuerySide_check`). -/
theorem lmTad_typeQuery_sideCheck :
    (lmSideOf (some .typeQuery) lmTadAuthority).check tadModel = true :=
  lmTypeQuerySide_check lmTadAuthority lmTadAuthority_tableCheck

/-- **LeanMiri `abortAndFloat` domain side check** (via `lmAbortAndFloatSide_check`). -/
theorem lmTad_abortAndFloat_sideCheck :
    (lmSideOf (some .abortAndFloat) lmTadAuthority).check tadModel = true :=
  lmAbortAndFloatSide_check lmTadAuthority lmTadAuthority_tableCheck

/-- **Tree Borrows mode-sensitivity witness on case `63`** directly through unmodified vendored
`Miri.Interpreter.Intrinsics.eval "discriminant_value"` → `Miri.Interpreter.readImmediate` →
`AllocationAccess.getPtrAlloc` → `BorrowTree.performBorrowAccessRange`. -/
theorem lmTad_mode_sensitivity_case63 :
    lmTadObserve false 63 = .okScalar 255 1 ∧
    lmTadObserve true 63 = .ub ∧
    lmTadAuthority.verdict false 63 = some (.returns (.scalar 255 1)) ∧
    lmTadAuthority.verdict true 63 = some .undefinedBehavior ∧
    lmTadObserve false 63 ≠ lmTadObserve true 63 := by
  change lmTadObserve false 63 = .okScalar 255 1 ∧
    lmTadObserve true 63 = .ub ∧
    lmTadToVerdict (lmTadObserve false 63) = some (.returns (.scalar 255 1)) ∧
    lmTadToVerdict (lmTadObserve true 63) = some .undefinedBehavior ∧
    lmTadObserve false 63 ≠ lmTadObserve true 63
  rw [lmTadObserveU.eq_src]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | kernel_rfl | decide +kernel

/-- **Exact LeanMiri mode-sensitivity `↔`**: across ALL `116` cases, `lmTadObserve false idx ≠
lmTadObserve true idx` holds if and only if `idx = 63`. -/
theorem lmTad_mode_sensitivity_exact :
    ∀ idx, idx < tadCaseCount →
      (lmTadObserve false idx ≠ lmTadObserve true idx ↔ tadCaseModeSensitive idx = true) := by
  rw [lmTadObserveU.eq_src]
  have hAll :
      ((List.range 30).all fun i => decide ((lmTadObserveU false i ≠ lmTadObserveU true i) ↔ tadCaseModeSensitive i = true)) = true ∧
      ((List.range 30).all fun k => let i := 30 + k; decide ((lmTadObserveU false i ≠ lmTadObserveU true i) ↔ tadCaseModeSensitive i = true)) = true ∧
      ((List.range 30).all fun k => let i := 60 + k; decide ((lmTadObserveU false i ≠ lmTadObserveU true i) ↔ tadCaseModeSensitive i = true)) = true ∧
      ((List.range 26).all fun k => let i := 90 + k; decide ((lmTadObserveU false i ≠ lmTadObserveU true i) ↔ tadCaseModeSensitive i = true)) = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl
  have hFull := list_range_all_split _ 90 26
    (list_range_all_split _ 60 30 (list_range_all_split _ 30 30 hAll.1 hAll.2.1) hAll.2.2.1) hAll.2.2.2
  intro idx hi
  exact of_decide_eq_true (List.all_eq_true.mp hFull idx (List.mem_range.mpr hi))

/-- **F2 Intentional Split Witness across ALL 13 `assertSplit` cells**
(`26, 28, 31, 35, 36, 38, 43, 48, 53, 56, 92, 93, 94`):
On EVERY `assertSplit` cell in BOTH `basic` and `treeBorrows` modes:
1. Unmodified `Miri.Interpreter.Intrinsics.eval` returns `.okUnit` (Miri's intentional NOP per
   `7fa591d7:src/intrinsics/mod.rs:144` / `Intrinsics.lean:512`), AND
2. Unmodified `Miri.Interpreter.ValidityVisitor.visit` (with `debugAssertions := true`, reaching
   `Miri.Memory.Validity.checkScalar`) rejects the corresponding fill with `.undefinedBehavior`!
Also proves non-vacuity: `ValidityVisitor.visit` accepts valid zero-filled `u32`, `bool`, `char`,
`*const u8`, `MaybeUninit<u32>`, and uninit `MaybeUninit<u8>`. -/
theorem lmTad_f2_assert_split_witness :
    (∀ tb idx, idx < tadCaseCount → tadClassOf idx = .assertSplit →
      lmCheckAssertSplitCell tb idx = true) ∧
    lmTadValidateFill false layU32 .zeroByte = .ok () ∧
    lmTadValidateFill false layBool .zeroByte = .ok () ∧
    lmTadValidateFill false layChar .zeroByte = .ok () ∧
    lmTadValidateFill false (mkRawPtrLay tyRawConstU8) .zeroByte = .ok () ∧
    lmTadValidateFill false layMaybeUninitU32 .zeroByte = .ok () ∧
    lmTadValidateFill false layMaybeUninitU8 .uninit = .ok () := by
  rw [lmCheckAssertSplitCellU.eq_src, lmTadValidateFillU.eq_src]
  have hTable :
      (allTbModes.all fun tb => (List.range tadCaseCount).all fun idx =>
        !(tadClassOf idx == .assertSplit) || lmCheckAssertSplitCellU tb idx) = true := by
    kernel_rfl
  refine ⟨fun tb idx hi hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := List.all_eq_true.mp hTable tb (allTbModes_complete tb)
    have h2 := List.all_eq_true.mp h1 idx (List.mem_range.mpr hi)
    rw [hc] at h2
    exact h2
  all_goals kernel_rfl

/-- **F2 split non-vacuity across ALL 13 `assertSplit` cells, BOTH modes**: unmodified
`ValidityVisitor.visit` rejects each split fill for the EXPECTED reason (`lmAssertSplitReasonOk`:
`never value` at the exact `!` field path for `26/28/31`, null reference for `36/43`, `NonZero<u8>`
field path for `35/38`, vendored `readImmediate` `InvalidUninitBytes` for `48/53/56/92/93/94`), and
for ALL 10/10 inhabited `assertSplit` layouts (uniform byte fills on `35, 38, 53, 92, 93` AND
genuine live provenance pointers via `lmTadValidateLivePtr` on `36, 43, 48, 56, 94`) the SAME
layout under a valid representation is ACCEPTED — so rejection is caused by the invalid fill, never
a broken layout or harness. -/
theorem lmTad_f2_assert_split_nonvacuity :
    ∀ tb idx, idx < tadCaseCount → tadClassOf idx = .assertSplit →
      lmAssertSplitNonVacuous tb idx = true := by
  rw [lmAssertSplitNonVacuousU.eq_src]
  have hTable :
      (allTbModes.all fun tb => (List.range tadCaseCount).all fun idx =>
        !(tadClassOf idx == .assertSplit) || lmAssertSplitNonVacuousU tb idx) = true := by
    kernel_rfl
  intro tb idx hi hc
  have h1 := List.all_eq_true.mp hTable tb (allTbModes_complete tb)
  have h2 := List.all_eq_true.mp h1 idx (List.mem_range.mpr hi)
  rw [hc] at h2
  exact h2

/-- **Case `63` Tree Borrows causality (anti-fake-out)**: the `treeBorrows` UB on case `63` is
caused SPECIFICALLY by vendored `BorrowTree` rejecting a foreign read of the `FnEntry`-protected
`Unique` child:
1. the recorded vendored access status is `TransitionError _ (ProtectedDisabled Unique)`;
2. reading through the child `&mut` instead returns `255` in BOTH modes;
3. the same foreign read with an UNPROTECTED (`.Default`) reborrow returns `255` in BOTH modes.
A boolean `if tb then .ub` shortcut cannot satisfy (2)/(3). -/
theorem lmTad_case63_tree_borrows_causality :
    tadCase63ProtectedDisabled tadSetupCase63 true = true ∧
    tadRunWithSetup true (tadSetupCase63Control true .FnEntry) "discriminant_value" #[tyOrdering] layI8 =
      .okScalar 255 1 ∧
    tadRunWithSetup false (tadSetupCase63Control true .FnEntry) "discriminant_value" #[tyOrdering] layI8 =
      .okScalar 255 1 ∧
    tadRunWithSetup true (tadSetupCase63Control false .Default) "discriminant_value" #[tyOrdering] layI8 =
      .okScalar 255 1 ∧
    tadRunWithSetup false (tadSetupCase63Control false .Default) "discriminant_value" #[tyOrdering] layI8 =
      .okScalar 255 1 := by
  rw [tadCase63ProtectedDisabledU.eq_src, tadSetupCase63U.eq_src, tadRunWithSetupU.eq_src,
    tadSetupCase63ControlU.eq_src]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **F18 Companion — `&!` and `Box<!>` layout-inhabitedness vs `ValidityVisitor.visit`** (BOTH
`basic` and `treeBorrows` modes):
1. Unmodified `Intrinsics.eval "assert_inhabited"` succeeds on `&!` (`27`) and `Box<!>` (`96`)
   (`uninhabited = false`),
2. Unmodified `ValidityVisitor.visit` rejects BOTH `&!` and `Box<!>` even on non-null `0x01` bytes
   with `"validation: safe pointer to uninhabited type"`, while accepting `*const !`! -/
theorem lmTad_f18_ref_and_box_never_split (tb : Bool) :
    lmTadObserve tb 27 = .okUnit ∧
    lmTadObserve tb 96 = .okUnit ∧
    lmTadValidateFill tb (mkRefLay tyRefNever) .oneByte =
      .error (.undefinedBehavior "validation: safe pointer to uninhabited type") ∧
    lmTadValidateFill tb layBoxNever .oneByte =
      .error (.undefinedBehavior "validation: safe pointer to uninhabited type") ∧
    lmTadValidateFill tb (mkRawPtrLay tyRawConstNever) .oneByte = .ok () := by
  rw [lmTadObserveU.eq_src, lmTadValidateFillU.eq_src]
  cases tb <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **F1 & F10 Upstream Companions**:
- **F1 (`abort` vs `abort_immediate`)**: pinned vendored `Intrinsics.eval` handles `"abort_immediate"`
  (`.machineStop "the program aborted execution"`) and returns `.ok false` (unhandled) for the
  legacy `"abort"` name removed in rustc `8144389c`;
- **F10 (`f16` float-to-int)**: vendored `IntrinsicFloat.toIntegerChecked` natively decodes `f16`
  (`0x3C00 = 1.0_f16 -> 1i16`), documenting why case `86` is honest `.unsupported` in Trusted. -/
theorem lmTad_f1_abort_and_f10_f16_companions :
    (match Intrinsics.eval tadIntrinsicHooks () "abort" #[] #[] (tadDestOp layUnit) none ⟨lmInit false, none⟩ with
     | .ok false _ => true
     | _ => false) = true ∧
    (match Intrinsics.eval tadIntrinsicHooks () "abort_immediate" #[] #[] (tadDestOp layUnit) none ⟨lmInit false, none⟩ with
     | .error (.machineStop "the program aborted execution") _ => true
     | _ => false) = true ∧
    tadRunFloatToInt false layF16 layI16 0x3C00 = .okScalar 1 2 ∧
    lmTadObserve false 86 = .unsupported := by
  rw [lmTadObserveU.eq_src, tadRunFloatToIntU.eq_src]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **Anti-masking LeanMiri UB reason locks across ALL 22 LM UB cells**: pins the EXACT upstream
vendored `StepError.undefinedBehavior` reason on every LM UB cell (`29, 61, 62, 63, 64, 68,
78..82, 84, 87, 89, 98, 100, 101, 103, 104, 108, 111, 114`) so no unrelated error can mask a UB. -/
theorem lmTad_ub_reason_locks :
    lmTadRawErr false 29 = some (.undefinedBehavior "entering unreachable code after diverging intrinsic returned") ∧
    lmTadRawErr false 61 = some (.undefinedBehavior "InvalidTag(no declared discriminant)") ∧
    lmTadRawErr false 62 = some (.undefinedBehavior "InvalidTag(outside valid range)") ∧
    lmTadRawErr false 63 = none ∧
    (match lmTadRawErr true 63 with
     | some (.undefinedBehavior s) => s.startsWith "Tree Borrows read failed: "
     | _ => false) = true ∧
    lmTadRawErr false 64 = some (.undefinedBehavior "UninhabitedEnumVariantRead(None)") ∧
    lmTadRawErr false 68 = some (.undefinedBehavior "InvalidTag(outside valid range)") ∧
    lmTadRawErr false 78 = some (.undefinedBehavior "float_to_int_unchecked value cannot be represented in target type") ∧
    lmTadRawErr false 79 = some (.undefinedBehavior "float_to_int_unchecked value cannot be represented in target type") ∧
    lmTadRawErr false 80 = some (.undefinedBehavior "float_to_int_unchecked value cannot be represented in target type") ∧
    lmTadRawErr false 81 = some (.undefinedBehavior "float_to_int_unchecked value cannot be represented in target type") ∧
    lmTadRawErr false 82 = some (.undefinedBehavior "float_to_int_unchecked value cannot be represented in target type") ∧
    lmTadRawErr false 84 = some (.undefinedBehavior "float_to_int_unchecked value cannot be represented in target type") ∧
    lmTadRawErr false 87 = some (.undefinedBehavior "intrinsic argument count mismatch") ∧
    (match lmTadRawErr false 89 with
     | some (.undefinedBehavior s) => s.startsWith "InvalidUninitBytes: "
     | _ => false) = true ∧
    (match lmTadRawErr false 98 with
     | some (.undefinedBehavior s) => s.startsWith "InvalidUninitBytes: "
     | _ => false) = true ∧
    lmTadRawErr false 100 = some (.undefinedBehavior "DanglingIntPointer (null reference)") ∧
    lmTadRawErr false 101 = some (.undefinedBehavior "DanglingIntPointer (null reference)") ∧
    (match lmTadRawErr false 103 with
     | some (.undefinedBehavior s) => s.startsWith "AlignmentCheckFailed: "
     | _ => false) = true ∧
    lmTadRawErr false 104 = some (.undefinedBehavior "DanglingIntPointer (null reference)") ∧
    (match lmTadRawErr false 108 with
     | some (.undefinedBehavior s) => s.startsWith "AlignmentCheckFailed: "
     | _ => false) = true ∧
    (match lmTadRawErr false 111 with
     | some (.undefinedBehavior s) => s.startsWith "PointerUseAfterFree: "
     | _ => false) = true ∧
    (match lmTadRawErr false 114 with
     | some (.undefinedBehavior s) => s.startsWith "PointerOutOfBounds: "
     | _ => false) = true := by
  rw [lmTadRawErrU.eq_src]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals kernel_rfl

/-- **Complete LeanMiri UB reason locks (BOTH modes) with observer consistency**:
(1) every LM-gated cell whose frozen verdict is UB in either mode is in `lmUbCells`;
(2) on every such cell, in BOTH `basic` and `treeBorrows`, unmodified vendored Miri raises the
expected UB reason (`lmUbReasonOk`), and the evidence-only raw-error fixture classifies exactly as
the REAL observer `lmTadObserve` (no fixture drift between the reason locks and the authority). -/
theorem lmTad_ub_reason_locks_complete :
    (∀ tb idx, idx < tadCaseCount → lmGateIdx idx = true →
      cellOf (tadExpectedV06 tb) idx = .undefinedBehavior → idx ∈ lmUbCells) ∧
    (∀ tb idx, idx ∈ lmUbCells → lmUbCellOk tb idx = true) := by
  have hC : (allTbModes.all fun tb => (List.range tadCaseCount).all fun idx =>
      !(lmGateIdx idx && decide (cellOf (tadExpectedV06 tb) idx = .undefinedBehavior)) ||
        decide (idx ∈ lmUbCells)) = true := by decide +kernel
  rw [lmUbCellOkU.eq_src]
  have hR : (allTbModes.all fun tb => lmUbCells.all fun idx => lmUbCellOkU tb idx) = true := by
    kernel_rfl
  refine ⟨fun tb idx hi hg hu => ?_, fun tb idx hm => ?_⟩
  · have h1 := List.all_eq_true.mp hC tb (allTbModes_complete tb)
    have h2 := List.all_eq_true.mp h1 idx (List.mem_range.mpr hi)
    simp only [hg, hu, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h2
    exact of_decide_eq_true h2
  · exact List.all_eq_true.mp (List.all_eq_true.mp hR tb (allTbModes_complete tb)) idx hm

/-- **Exact structured `Validity.checkScalar` witness for `NonZero<u8>` (`35`/`38`)**:
Directly executes unmodified vendored `Miri.Memory.Validity.checkScalar` on `0` vs `1` against
`1..=255`, proving `0` produces the exact structured `ValidityError.failure (.invalidScalarBits 0 …)`
(not merely a `"validation.0: "` message prefix) while `1` succeeds! -/
theorem lmTad_nonzero_checkScalar_structured :
    let lay : ScalarValidityLayout :=
      ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 1, BitVec.ofNat 128 255⟩⟩
    let cb : Scalar Provenance → Unit → EStateM.Result StepError Unit Bool := fun _ u => .ok false u
    (match Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 0) (Size.ofBytes 1),
           Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 1) (Size.ofBytes 1) with
     | .ok s0, .ok s1 =>
       Miri.Memory.Validity.checkScalar lay s0 cb () =
         .error (.failure (.invalidScalarBits (BitVec.ofNat 128 0) lay)) () ∧
       Miri.Memory.Validity.checkScalar lay s1 cb () = .ok () ()
     | _, _ => False) := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl

/-- **Exact structured `Miri.Memory.checkPtrAlign` witness for cases `103` and `108`**:
Directly invokes unmodified vendored `Miri.Memory.checkPtrAlign`, proving:
1. Case `108` (`&Align64Zst` at integer address `1`) returns the exact structured
   `AccessError.alignmentCheckFailed ⟨Align.ONE, tadAlign64⟩` (while aligned address `64` succeeds);
2. Case `103` (`&Option<u32>` at offset `1` in a live align-4 allocation) returns the exact
   structured `AccessError.alignmentCheckFailed ⟨Align.ONE, tadAlign4⟩` (while offset `0` succeeds). -/
theorem lmTad_align_checkPtrAlign_structured :
    let emptyLookup : AllocId → Except AllocationLookupError AllocationInfo :=
      fun id => .error (.unavailable id)
    let noMach : AllocId → Align → AllocationKind → Size → Align → Option Misalignment :=
      fun _ _ _ _ _ => none
    checkPtrAlign (lmAddr 1) tadAlign64 true lmResolvePure emptyLookup noMach =
      .error (.alignmentCheckFailed ⟨Align.ONE, tadAlign64⟩) ∧
    checkPtrAlign (lmAddr 64) tadAlign64 true lmResolvePure emptyLookup noMach = .ok () ∧
    (match lmAllocate (lmInit false) 12 4 with
     | .ok (base, st) =>
       let misPtr : Pointer (Option Provenance) := { base with offset := Size.ofBytes (base.offset.bytes + 1) }
       checkPtrAlign misPtr tadAlign4 true lmResolvePure st.mem.getAllocInfo noMach =
         .error (.alignmentCheckFailed ⟨Align.ONE, tadAlign4⟩) ∧
       checkPtrAlign base tadAlign4 true lmResolvePure st.mem.getAllocInfo noMach = .ok ()
     | .error _ => False) := by
  rw [lmAllocateU.eq_src, getAllocInfoU.eq_src]
  refine ⟨by kernel_rfl, by kernel_rfl, ?_⟩
  have h1 : (match lmAllocateU (lmInit false) 12 4 with
    | .ok (base, st) =>
      let misPtr : Pointer (Option Provenance) := { base with offset := Size.ofBytes (base.offset.bytes + 1) }
      (checkPtrAlign misPtr tadAlign4 true lmResolvePure (getAllocInfoU st.mem) (fun _ _ _ _ _ => none) ==
          .error (.alignmentCheckFailed ⟨Align.ONE, tadAlign4⟩)) &&
      (checkPtrAlign base tadAlign4 true lmResolvePure (getAllocInfoU st.mem) (fun _ _ _ _ _ => none) == .ok ())
    | .error _ => false) = true := by kernel_rfl
  cases h : lmAllocateU (lmInit false) 12 4 with
  | error e => rw [h] at h1; cases h1
  | ok p =>
    rw [h] at h1
    rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨ha, hb⟩
    exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩

/-- **Honest unsized / OOB-field / monomorphism / opaque-ADT companions** executed directly through
unmodified vendored `Miri.Interpreter.Intrinsics.eval` (plus exact structured `LayoutError.fieldOutOfBounds`
on `layPairU8U32.layout.fields.offset 5`), proving our hooks reject invalid/unsupported queries
themselves rather than only via the catch-all branch of `lmTadObserve`. -/
theorem lmTad_honest_unsupported_hook_companions :
    tadEvalIntrinsicRawErr ⟨lmInit false, none⟩ "size_of" #[tySliceU8] #[] layUsize (some 1) =
      some (.invalidProgram "size_of/align_of requires sized type") ∧
    tadEvalIntrinsicRawErr ⟨lmInit false, none⟩ "align_of" #[tyStr] #[] layUsize (some 1) =
      some (.invalidProgram "size_of/align_of requires sized type") ∧
    layPairU8U32.layout.fields.offset 5 = .error (.fieldOutOfBounds 5 2) ∧
    (match tadScalarOp layU32 0, tadScalarOp layU32 5 with
     | .ok vOp, .ok fOp =>
       match tadEvalIntrinsicRawErr ⟨lmInit false, none⟩ "offset_of" #[tyPairU8U32] #[vOp, fOp] layUsize (some 1) with
       | some (.invalidProgram _) => true
       | _ => false
     | _, _ => false) = true ∧
    tadEvalIntrinsicRawErr ⟨lmInit false, none⟩ "needs_drop" #[tyOpaqueAdt] #[] layBool (some 1) =
      some (.unsupported "needs_drop outside TAD fragment") ∧
    tadEvalIntrinsicRawErr ⟨lmInit false, none⟩ "needs_drop" #[tyArrParam0] #[] layBool (some 1) =
      some (.unsupported "non-monomorphic generic type") := by
  rw [tadEvalIntrinsicRawErrU.eq_src]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-! ## §8. Strict Import-Isolation, `eq_src` Twin Certification, Execution-Path Reachability, & Axiom Audit -/

section Audit
open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- 1. Strict import isolation: ZERO `MiniRustSpec.*` imports, even transitively.
  for modName in env.header.moduleNames do
    if (`MiniRustSpec).isPrefixOf modName then
      throwError "import-isolation violation: {modName} must not be imported by LeanMiriSpec.TypeAssertDiscriminantLM"
  -- Direct imports must be strictly within `Init`, `Lean`, `Trusted`, `Miri.*`, `LeanMiriSpec.*`,
  -- and `Anneal.Mir.TypeAssertDiscriminantBundle`.
  for imp in env.header.imports do
    let m := imp.module
    unless m == `Init || m == `Lean || m == `Trusted ||
        (`Miri).isPrefixOf m || (`LeanMiriSpec).isPrefixOf m ||
        m == `Anneal.Mir.TypeAssertDiscriminantBundle do
      throwError "import-isolation violation: unexpected direct import {m}"
  let ns := `LeanMiriSpec.TypeAssertDiscriminantLM
  -- 2. Definition-only execution-path reachability walker (NEVER follows theorem proofs/types!).
  let defReachFrom (root : Lean.Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo : Array Lean.Name := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some (.defnInfo v) := env.find? n then
        for d in v.value.getUsedConstants do
          if !seen.contains d then todo := todo.push d
    return seen
  let lmReach := defReachFrom (ns ++ `lmTadObserve)
  let valReach := defReachFrom (ns ++ `lmTadValidateFill)
  let livePtrReach := defReachFrom (ns ++ `lmTadValidateLivePtr)
  for req in [
      `Miri.Interpreter.Intrinsics.eval,
      `Miri.Interpreter.readImmediate,
      `Miri.Interpreter.getPlaceAlloc,
      `Miri.Memory.AllocationAccess.getPtrAlloc,
      `Miri.Memory.getPtrAccess,
      `Miri.Memory.checkPtrAlign,
      `Miri.TreeBorrows.BorrowTree.performBorrowAccessRange,
      `Miri.TreeBorrows.RetagPipeline.retagPointerValue,
      `Miri.Interpreter.Discriminant.readDiscriminant,
      `Miri.Interpreter.Discriminant.discriminantForVariant,
      `Miri.Interpreter.IntrinsicFloat.toIntegerChecked,
      `Miri.Interpreter.FloatOps.readBits,
      `Miri.Interpreter.MemoryErrors.operand,
      `Miri.Interpreter.MemoryErrors.access] do
    unless lmReach.contains req do
      throwError "execution-path reachability failure: lmTadObserve does not reach {req}"
  for req in [
      `Miri.Interpreter.ValidityVisitor.visit,
      `Miri.Memory.Validity.checkScalar,
      `Miri.Memory.checkPtrAlign,
      `Miri.Memory.isPtrMisaligned,
      `Miri.Interpreter.Discriminant.readDiscriminant,
      `Miri.Interpreter.readImmediate] do
    unless valReach.contains req do
      throwError "execution-path reachability failure: lmTadValidateFill does not reach {req}"
  for req in [
      `Miri.Memory.Allocation.writeScalar,
      `Miri.Interpreter.ValidityVisitor.visit,
      `Miri.Memory.Validity.checkScalar] do
    unless livePtrReach.contains req do
      throwError "execution-path reachability failure: lmTadValidateLivePtr does not reach {req}"
  -- 3. Anti-contamination: `lmTadObserve`, `lmTadValidateFill`, & `lmTadValidateLivePtr` MUST NOT
  --    reference `tadExpectedV06*`, `tadTrustedObserve`, `tadClassOf`, `lmGateIdx`, or Trusted `stepMirFn`!
  for forbidden in [
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadExpectedV06,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadExpectedV06Basic,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadExpectedV06Tb,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadTrustedObserve,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadTrustedV08Observe,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadClassOf,
      `Anneal.Mir.TypeAssertDiscriminantBundle.lmGateIdx,
      `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
      `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn] do
    if lmReach.contains forbidden then
      throwError "anti-contamination violation: lmTadObserve references forbidden {forbidden}"
    if valReach.contains forbidden then
      throwError "anti-contamination violation: lmTadValidateFill references forbidden {forbidden}"
    if livePtrReach.contains forbidden then
      throwError "anti-contamination violation: lmTadValidateLivePtr references forbidden {forbidden}"
  -- Causal controls / expected-reason tables / raw-error extractors are evidence only and must never feed the observer.
  for forbidden in [ns ++ `tadSetupCase63Control, ns ++ `tadCase63ProtectedDisabled,
      ns ++ `lmAssertSplitReasonOk, ns ++ `lmAssertSplitValidControl?, ns ++ `lmAssertSplitNonVacuous,
      ns ++ `lmTadValidateLivePtr, ns ++ `lmTadRawErr, ns ++ `tadEvalIntrinsicRawErr,
      ns ++ `lmUbReasonOk, ns ++ `lmUbCellOk, ns ++ `lmUbCells,
      ns ++ `lmCheckAssertSplitCell, ns ++ `lmAssertSplitSpec] do
    if lmReach.contains forbidden then
      throwError "anti-contamination violation: lmTadObserve references evidence-only {forbidden}"
  -- Every LM fixture setup and unified executor on the observation path must be reached (no silent bypass).
  for req in [ns ++ `lmTadExec, ns ++ `tadSetupCase63, ns ++ `tadRunArrOrderingRaw, ns ++ `tadDerefPointer,
      ns ++ `tadBeforeMemoryRead, ns ++ `tadIntrinsicHooks] do
    unless lmReach.contains req do
      throwError "execution-path reachability failure: lmTadObserve does not reach {req}"
  -- Walker self-test: `lmTadToVerdict` does NOT reach `Intrinsics.eval`.
  if (defReachFrom (ns ++ `lmTadToVerdict)).contains `Miri.Interpreter.Intrinsics.eval then
    throwError "reachability self-test failed: lmTadToVerdict reaches Intrinsics.eval"
  -- 4. Certify EVERY local `*U` unrolled twin carries a genuine kernel-checked `.eq_src` theorem
  --    whose type is a non-trivial equality `src = twin` with `src ≠ twin`!
  let mut certifiedTwins : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    if ns.isPrefixOf c && !c.isInternal then
      if let .defnInfo _ := info then
        if c.toString.endsWith "U" then
          let eqName := c ++ `eq_src
          match env.find? eqName with
          | some (.thmInfo tv) =>
            match tv.type.eq? with
            | some (_, lhs, rhs) =>
              match lhs.getAppFn, rhs.getAppFn with
              | .const src _, .const dst _ =>
                unless dst == c && src != c do
                  throwError "bogus eq_src theorem {eqName}: expected `src = {c}` with src ≠ {c}, got {lhs} = {rhs}"
                certifiedTwins := certifiedTwins + 1
              | _, _ =>
                throwError "bogus eq_src theorem {eqName}: endpoints are not constants ({lhs} = {rhs})"
            | none =>
              throwError "bogus eq_src theorem {eqName}: type is not an Eq ({tv.type})"
          | _ => throwError "uncertified unrolled twin {c}: missing theorem {eqName}"
  if certifiedTwins < 25 then
    throwError "twin certification audit vacuous: only {certifiedTwins} twins checked"
  -- 5. Standard-3-axiom purity & zero `_unsafe_rec` across EVERY constant in this module
  --    (no namespace filter, so `_private.*` auxiliaries are audited too!).
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    if c.toString.endsWith "_unsafe_rec" then
      throwError "{c} is an `_unsafe_rec` auxiliary"
    for a in ← liftCoreM <| Lean.collectAxioms c do
      if a == ``sorryAx then throwError "{c} depends on sorryAx"
      if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
        throwError "{c} depends on forbidden axiom {a}"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "{c} depends on non-standard axiom {a}"
    checked := checked + 1
    if ns.isPrefixOf c && !c.isInternal then
      if let .thmInfo _ := info then
        theorems := theorems + 1
  if checked < 60 || theorems < 14 then
    throwError "axiom audit vacuous: checked={checked}, theorems={theorems}"

end Audit

end LeanMiriSpec.TypeAssertDiscriminantLM
