/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import Lean
import Trusted
import Miri.Interpreter.Intrinsics
import Miri.Interpreter.Discriminant
import Miri.Interpreter.IntrinsicFloat
import Miri.Interpreter.ValidityVisitor
import Miri.Interpreter.DynamicLayout
import Miri.Interpreter.MemoryOperand
import Miri.Interpreter.Math.Dispatch
import Miri.Memory.Validity
import MiniRustSpec.Interp
import LeanMiriSpec.HeapAllocAndWidePtrLM
import LeanMiriSpec.Stage1ExtraIntrinsicsLM

/-!
# Prototype: type-query, validity-assertion, discriminant, abort and float-to-int intrinsics

Prototype-only spike (no trusted-boundary edits) that pins the semantics of 11
compiler intrinsics which `Trusted.Rustc.*.MirSemantics.classifyRustIntrinsic?`
does not model yet:

`size_of`, `align_of`, `offset_of`, `variant_count`, `needs_drop`,
`discriminant_value`, `assert_inhabited`, `assert_zero_valid`,
`assert_mem_uninitialized_valid`, `abort_immediate`, `float_to_int_unchecked`.

Elaborated with `lake --dir examples env lean` (the `examples` Lake workspace
hosts `Trusted`, the vendored `Miri` library, `LeanMiriSpec` and
`MiniRustSpec`). The umbrella `Miri` module is deliberately not imported.

Every observation of the vendored interpreter goes through the unmodified
`Miri.Interpreter.Intrinsics.eval` dispatcher (and, where the dispatcher
delegates, `Miri.Interpreter.Discriminant.{readDiscriminant,
discriminantForVariant}`, `Miri.Interpreter.IntrinsicFloat.toIntegerChecked`,
`Miri.Interpreter.DynamicLayout.sizeAndAlignOfVal`,
`Miri.Interpreter.ValidityVisitor.visit` and `Miri.Memory.Validity.checkScalar`).
The harness only supplies what the vendored interface leaves to the machine:

* compiler facts (layouts, field types, discriminants, drop glue, variant
  counts) from one explicit type table `pBaseTypes`, and
* memory accesses, which run through unmodified vendored
  `Miri.Interpreter.readImmediate` and `Miri.Memory.AllocationAccess.getPtrAlloc`
  over the `MemoryState` / Tree Borrows harness of
  `LeanMiriSpec.HeapAllocAndWidePtrLM`.

Sections:

* §0 observation type, type table, compiler-fact queries, hooks;
* §1 `size_of` / `align_of`; §2 `offset_of`; §3 `variant_count`; §4 `needs_drop`;
* §5 `discriminant_value` (memory, niches, Tree Borrows, CTFE pointer niche);
* §6 `assert_inhabited` / `assert_zero_valid` / `assert_mem_uninitialized_valid`
  (dispatcher no-op, strict byte-validity matrix, lax layout model);
* §7 `abort_immediate`; §8 `float_to_int_unchecked`;
* §9 `Trusted` building blocks and dialect boundary; §10 `MiniRustSpec`
  primitives; §11 axiom and coverage audit.
-/

namespace Anneal.Mir.TypeAssertDiscriminantProtoTests

set_option Elab.async false

open Miri.ABI Miri.Memory Miri.TreeBorrows Miri.Interpreter
open LeanMiriSpec.HeapAllocAndWidePtrLM

/-! ## §0. Harness -/

/-- Compiler type identity used by the vendored interpreter. -/
abbrev PTyId := Miri.MIR.TyId

/-- What a run of the vendored dispatcher did. Messages are kept where the
vendored code produces a literal; `memUb` carries the typed memory failure
recorded by the harness when a vendored memory primitive rejected an access. -/
inductive PObs where
  /-- Handled; a scalar with these bits was written to the return place and
  control returned to the target block. -/
  | ok (bits : Nat)
  /-- Handled; nothing was written. -/
  | okUnit
  /-- The dispatcher returned `false`: the intrinsic is not intercepted and the
  caller must run its MIR fallback body. -/
  | unhandled
  | ub (msg : String)
  | invalidProgram (msg : String)
  | unsupported (msg : String)
  | machineStop (msg : String)
  /-- Undefined behavior reported by a vendored memory primitive. -/
  | memUb (failure : LmFailure)
  | other
  deriving DecidableEq

/-- Undefined behavior of any kind. -/
def PObs.isUb : PObs → Bool
  | .ub _ | .memUb _ => true
  | _ => false

/-- The interpreter rejected the program as ill-formed (rustc `span_bug!` /
`throw_inval!`); Anneal maps this class to `.unsupported`. -/
def PObs.isInvalid : PObs → Bool
  | .invalidProgram _ => true
  | _ => false

def PObs.isUnsupported : PObs → Bool
  | .unsupported _ => true
  | _ => false

/-! ### Type table (compiler facts) -/

inductive PAdtKind where
  | struct | enum | union
  deriving DecidableEq

/-- What the compiler knows about an ADT beyond its layout. -/
structure PAdt where
  kind : PAdtKind
  /-- Variants in declaration order: discriminant bits (at the width of
  `discrTy`) and field types. Structs and unions have exactly one variant. -/
  variants : List (Nat × List PTyId)
  /-- `<T as DiscriminantKind>::Discriminant` (enums only). -/
  discrTy : PTyId := 0
  /-- The ADT has a `Drop` impl. -/
  hasDrop : Bool := false
  /-- `ManuallyDrop<T>` (lang item): drop glue is suppressed. -/
  manuallyDrop : Bool := false
  /-- Whether drop-glue facts are available at all. Without them `needs_drop`
  must not be answered. -/
  dropMeta : Bool := true
  deriving DecidableEq

inductive PKind where
  | int (kind : Miri.MIR.IntegerKind)
  | bool | char
  | float (format : FloatFormat)
  | never
  | rawPtr (pointee : PTyId)
  | ref (mutable : Bool) (pointee : PTyId)
  /-- `alloc::boxed::Box<T>` (lang item: `builtin_deref(false)` + unconditional `Drop`). -/
  | box (pointee : PTyId)
  | fnPtr
  /-- A pattern type `base is lo..=hi` (the field of `NonZero<T>`). -/
  | pattern (base : PTyId)
  | tuple (fields : List PTyId)
  | array (elem : PTyId) (len : Nat)
  | slice (elem : PTyId)
  | str | dyn | foreign
  | adt (info : PAdt)
  /-- A generic parameter: the type is not monomorphic. -/
  | param
  deriving DecidableEq

structure PTy where
  id : PTyId
  kind : PKind
  layout : LayoutData

/-! #### Layout builders -/

def pAl : Nat → Align
  | 2 => ⟨1⟩ | 4 => ⟨2⟩ | 8 => ⟨3⟩ | 16 => ⟨4⟩ | 64 => ⟨6⟩ | _ => ⟨0⟩

def pSz (bytes : Nat) : Size := Size.ofBytes (UInt64.ofNat bytes)

def pLay (fields : FieldsShape) (variants : Variants) (repr : BackendRepr)
    (size align : Nat) (uninhabited : Bool := false) : LayoutData :=
  { fields := fields, variants := variants, backendRepr := repr, largestNiche := none
    uninhabited := uninhabited, align := ⟨pAl align⟩, size := pSz size
    maxReprAlign := none, unadjustedAbiAlign := pAl align, reprC := false
    randomizationSeed := 0 }

def pIntPrim (bytes : Nat) (signed : Bool) : Primitive :=
  .Int (match bytes with | 1 => .I8 | 2 => .I16 | 4 => .I32 | 8 => .I64 | _ => .I128) signed

def pPtrPrim : Primitive := .Pointer AddressSpace.ZERO

def pRange (lo hi : Nat) : WrappingRange := ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩

def pInit (prim : Primitive) (lo hi : Nat) : Miri.ABI.Scalar :=
  .Initialized (value := prim) (validRange := pRange lo hi)

def pFull (bytes : Nat) (signed : Bool) : Miri.ABI.Scalar :=
  pInit (pIntPrim bytes signed) 0 (2 ^ (8 * bytes) - 1)

/-- A scalar with valid range `lo..=hi` (wrapping when `lo > hi`). -/
def pScalarLay (prim : Primitive) (bytes lo hi : Nat) : LayoutData :=
  pLay .Primitive (.Single 0) (.Scalar (pInit prim lo hi)) bytes bytes

def pIntLay (bytes : Nat) (signed : Bool) : LayoutData :=
  pScalarLay (pIntPrim bytes signed) bytes 0 (2 ^ (8 * bytes) - 1)

def pFloatLay (bytes : Nat) : LayoutData :=
  let prim : Miri.ABI.Float :=
    match bytes with | 2 => .F16 | 4 => .F32 | 8 => .F64 | _ => .F128
  pScalarLay (.Float prim) bytes 0 (2 ^ (8 * bytes) - 1)

def pPtrLay (nonNull : Bool) : LayoutData :=
  pScalarLay pPtrPrim 8 (if nonNull then 1 else 0) (2 ^ 64 - 1)

def pOffsets (offsets : List Nat) : Array Size := (offsets.map pSz).toArray

/-- A struct or tuple: field offsets in declaration order and the
increasing-offset permutation. -/
def pStructLay (offsets order : List Nat) (size align : Nat) (uninhabited : Bool := false)
    (repr : BackendRepr := .Memory (sized := true)) : LayoutData :=
  pLay (.Arbitrary (pOffsets offsets) order.toArray) (.Single 0) repr size align uninhabited

def pZstLay (uninhabited : Bool := false) : LayoutData := pStructLay [] [] 0 1 uninhabited

def pArrayLay (stride count size align : Nat) (uninhabited : Bool := false)
    (sized : Bool := true) : LayoutData :=
  pLay (.Array (pSz stride) (UInt64.ofNat count)) (.Single 0) (.Memory (sized := sized))
    size align uninhabited

/-- A union of `fieldCount` fields. -/
def pUnionLay (fieldCount size align : Nat) (repr : BackendRepr) : LayoutData :=
  pLay (.Union fieldCount) (.Single 0) repr size align

def pVariant (size : Nat) (offsets : List Nat) (uninhabited : Bool := false)
    (repr : BackendRepr := .Memory (sized := true)) : VariantLayout :=
  { size := pSz size, backendRepr := repr, fieldOffsets := pOffsets offsets
    fieldsInMemoryOrder := (List.range offsets.length).toArray, largestNiche := none
    uninhabited := uninhabited }

/-- A multi-variant enum whose tag is field `0` at offset `0`. -/
def pEnumLay (tag : Miri.ABI.Scalar) (encoding : TagEncoding) (variants : List VariantLayout)
    (size align : Nat) (repr : BackendRepr) : LayoutData :=
  pLay (.Arbitrary #[Size.ZERO] #[0]) (.Multiple tag encoding 0 variants.toArray) repr size align

/-! #### Type identities -/

def tU8 : PTyId := 1
def tU16 : PTyId := 2
def tU32 : PTyId := 3
def tU64 : PTyId := 4
def tU128 : PTyId := 5
def tUsize : PTyId := 6
def tI8 : PTyId := 7
def tI16 : PTyId := 8
def tI32 : PTyId := 9
def tI64 : PTyId := 10
def tI128 : PTyId := 11
def tIsize : PTyId := 12
def tBool : PTyId := 13
def tChar : PTyId := 14
def tF32 : PTyId := 15
def tF64 : PTyId := 16
def tUnit : PTyId := 17
def tNever : PTyId := 18
/-- `*const u32` -/
def tConstPtrU32 : PTyId := 20
/-- `*mut u32` -/
def tMutPtrU32 : PTyId := 21
/-- `&u32` -/
def tRefU32 : PTyId := 22
/-- `&mut u32` -/
def tRefMutU32 : PTyId := 23
/-- `fn()` -/
def tFnPtr : PTyId := 24
/-- `&u8` -/
def tRefU8 : PTyId := 25
/-- `#[repr(C)] struct Padded(u8, u32)` -/
def tPadded : PTyId := 30
/-- `[u32; 4]` -/
def tArrU32x4 : PTyId := 31
/-- `MaybeUninit<u32>` -/
def tMuU32 : PTyId := 32
/-- `#[repr(align(64))] struct Align64(u8)` -/
def tAlign64 : PTyId := 33
/-- `[u32]` -/
def tSliceU32 : PTyId := 34
def tStr : PTyId := 35
/-- `dyn Trait` -/
def tDyn : PTyId := 36
/-- `extern { type Opaque; }` -/
def tForeign : PTyId := 37
/-- A layout whose size is `2^63` bytes (`isize::MAX + 1`); rustc rejects such
a type, the vendored dispatcher trusts whatever `layoutOf` answers. -/
def tHuge : PTyId := 38
/-- A generic parameter `T`. -/
def tParam : PTyId := 39
/-- `enum Empty {}` -/
def tEmpty : PTyId := 40
/-- `enum One { A }` -/
def tOne : PTyId := 41
/-- `Option<u32>` -/
def tOptU32 : PTyId := 42
/-- `core::cmp::Ordering` (`#[repr(i8)]`, `Less = -1`, `Equal = 0`, `Greater = 1`) -/
def tOrdering : PTyId := 43
/-- `#[repr(i16)] enum Neg16 { A = -2, B = 300, C = 7 }` -/
def tNeg16 : PTyId := 45
/-- `struct Guarded(u32)` with `impl Drop for Guarded` -/
def tGuarded : PTyId := 46
/-- `*const Guarded` -/
def tConstPtrGuarded : PTyId := 47
/-- `*mut Guarded` -/
def tMutPtrGuarded : PTyId := 48
/-- `MaybeUninit<Guarded>` -/
def tMuGuarded : PTyId := 49
/-- `[Guarded; 0]` -/
def tArrGuardedx0 : PTyId := 50
/-- `PhantomData<Guarded>` -/
def tPhantomGuarded : PTyId := 51
/-- `(u8, Guarded)` -/
def tTupU8Guarded : PTyId := 52
/-- `[Guarded; 2]` -/
def tArrGuardedx2 : PTyId := 53
/-- `enum WithGuarded { A, B(Guarded) }` -/
def tEnumGuarded : PTyId := 54
/-- An ADT for which the compiler facts carry no drop-glue information. -/
def tOpaqueAdt : PTyId := 55
/-- `ManuallyDrop<Guarded>` -/
def tManuallyDropGuarded : PTyId := 56
/-- `&Guarded` -/
def tRefGuarded : PTyId := 57
/-- `&mut Guarded` -/
def tRefMutGuarded : PTyId := 58
/-- `struct Plain(u32)` -/
def tPlain : PTyId := 59
/-- The pattern type `u8 is 1..=255`, the field of `NonZero<u8>`. -/
def tNzU8Inner : PTyId := 60
/-- `NonZero<u8>` -/
def tNzU8 : PTyId := 61
/-- `Option<NonZero<u8>>` (niche `0`) -/
def tOptNzU8 : PTyId := 62
/-- `Option<bool>` (niche `2`) -/
def tOptBool : PTyId := 63
/-- `Option<&u32>` (pointer niche `0`) -/
def tOptRefU32 : PTyId := 64
/-- `Option<NonNull<u32>>` (pointer niche `0`) -/
def tOptNonNull : PTyId := 65
/-- `Option<!>` -/
def tOptNever : PTyId := 66
/-- `MaybeUninit<!>` -/
def tMuNever : PTyId := 67
/-- `[!; 0]` -/
def tArrNeverx0 : PTyId := 68
/-- `[!; 1]` -/
def tArrNeverx1 : PTyId := 69
/-- `(u8, !)` -/
def tTupU8Never : PTyId := 70
/-- `((), !)` -/
def tTupUnitNever : PTyId := 71
/-- `struct ZstWrapper(!)` -/
def tZstWrapper : PTyId := 72
/-- `MaybeUninit<NonZero<u8>>` -/
def tMuNzU8 : PTyId := 73
/-- `MaybeUninit<&u8>` -/
def tMuRefU8 : PTyId := 74
/-- `[NonZero<u8>; 0]` -/
def tArrNzx0 : PTyId := 75
/-- `[NonZero<u8>; 1]` -/
def tArrNzx1 : PTyId := 76
/-- `(u32, NonZero<u8>)` -/
def tTupU32Nz : PTyId := 77
/-- `#[repr(u8)] enum NonZeroEnum { A = 1, B = 2 }` -/
def tNonZeroEnum : PTyId := 78
/-- `Result<NonZero<u8>, NonZero<u8>>` -/
def tResNzNz : PTyId := 79
/-- `[u8; 0]` -/
def tArrU8x0 : PTyId := 80
/-- `[u8; 1]` -/
def tArrU8x1 : PTyId := 81
/-- `MaybeUninit<u8>` -/
def tMuU8 : PTyId := 82
/-- `MaybeUninit<bool>` -/
def tMuBool : PTyId := 83
/-- `PhantomData<u32>` -/
def tPhantomU32 : PTyId := 84
/-- `((), MaybeUninit<u8>)` -/
def tTupUnitMuU8 : PTyId := 85
/-- `[MaybeUninit<u8>; 4]` -/
def tArrMuU8x4 : PTyId := 86
/-- `((), u8)` -/
def tTupUnitU8 : PTyId := 87
/-- `NonNull<u32>` -/
def tNonNull : PTyId := 88
/-- `ManuallyDrop<!>`, the second field of `MaybeUninit<!>`. -/
def tManuallyDropNever : PTyId := 89
/-- `#[repr(u64)] enum Tag64 { A = 0, B = 1 }` -/
def tTag64 : PTyId := 90
/-- The pattern type `*const u32 is !null`, the field of `NonNull<u32>`. -/
def tNonNullInner : PTyId := 91
/-- A layout whose alignment exponent is `64` (`2^64` bytes does not fit `u64`). -/
def tBadAlign : PTyId := 92
/-- `f16` (`binary16`) -/
def tF16 : PTyId := 93
/-- `f128` (`binary128`) -/
def tF128 : PTyId := 94
/-- `struct ZstUninhabited((), !)` -/
def tZstUninhabited : PTyId := 95
/-- `&()` (ZST reference with `size == 0`, `align == 1`) -/
def tRefUnit : PTyId := 96
/-- `#[repr(align(64))] struct Align64Zst;` (ZST with `align == 64 > 1`) -/
def tAlign64Zst : PTyId := 97
/-- `&Align64Zst` (ZST reference with `size == 0`, `align == 64 > 1`) -/
def tRefAlign64Zst : PTyId := 98
/-- `enum LargeZeroBad { A(NonZero<u8>, u64, u64), B(u8) }`: `Memory` ABI and a
direct `u8` tag (the niche-filled alternative has the same size and a smaller
remaining niche, so rustc keeps the tag); tag `0` leads to a `NonZero<u8>`. -/
def tLargeZeroBad : PTyId := 99
/-- A pattern type over `Ordering`. This type is hypothetical: rustc accepts
range patterns over integers and `char` only, and `!null` is meant for raw
pointers. The fixture pins the `ty::Pat` unwrapping in `variant_count` and
`needs_drop`. -/
def tPatOrdering : PTyId := 100
/-- `#[repr(C, u8)] enum PartialEmpty { A(u8), B(!) }`. `repr(C)` keeps the
uninhabited variant in the layout and its tag `1` in the tag's valid range.
With the default representation the same enum has the single-variant layout
of `A` alone (as `Option<!>` has that of `None`), and `PresentNever` shows what
happens to an uninhabited variant that is kept. -/
def tPartialEmpty : PTyId := 101
/-- A synthetic layout: a direct tag at byte offset `4`, after a 4-byte
payload. rustc puts the direct tag of an enum at offset `0` (only a
coroutine's state tag follows other fields); `tOptTupU32Nz` is an enum whose
niche tag is at offset `4`. -/
def tTagAt4 : PTyId := 102
/-- `[OpaqueAdt; 0]` (zero-length array of an ADT lacking drop-glue facts). -/
def tArrOpaque0 : PTyId := 103
/-- `[OpaqueAdt; 2]` -/
def tArrOpaque2 : PTyId := 104
/-- `(u8, OpaqueAdt)` -/
def tTupU8Opaque : PTyId := 105
/-- `(Guarded, OpaqueAdt)` -/
def tTupGuardedOpaque : PTyId := 106
/-- `MaybeUninit<OpaqueAdt>` -/
def tMuOpaque : PTyId := 107
/-- `*mut OpaqueAdt` -/
def tMutPtrOpaque : PTyId := 108
/-- `enum WithOpaque { A, B(OpaqueAdt) }` -/
def tEnumOpaque : PTyId := 109
/-- `#[repr(C)] struct NestedPadded(u8, Padded)` for multi-hop
`resolveOffsetOfPath` cross-checks. -/
def tNestedPadded : PTyId := 110
/-- `Option<(u32, NonZero<u8>)>`: the tag is the niche of the `NonZero<u8>` at
byte offset `4`, after the `u32`. -/
def tOptTupU32Nz : PTyId := 111
/-- `enum PresentNever { A(u8), B(u32, !) }`. Variant `B` is uninhabited but
not zero-sized, so the layout keeps it; rustc leaves its tag `1` out of the
tag's valid range `0..=0`. -/
def tPresentNever : PTyId := 112
/-- `Box<u32>` (dereferenceable non-null pointer with unconditional `Drop`). -/
def tBoxU32 : PTyId := 113
/-- `Box<()>` (ZST pointee with `align == 1`; passes lax `0x01` check, still needs drop). -/
def tBoxUnit : PTyId := 114
/-- `Box<Align64Zst>` (ZST pointee with `align == 64 > 1`; rejected by lax `0x01` check). -/
def tBoxAlign64Zst : PTyId := 115
/-- `Option<Box<u32>>` (null pointer niche `0`, unconditional drop glue). -/
def tOptBoxU32 : PTyId := 116
/-- `enum AllAbsent { A(!), B((), !) }`: two declared variants, both absent
(uninhabited with only 1-ZST fields, `rustc_abi/src/layout.rs:85–100`), so
rustc gives the enum the `Variants::Empty` layout of `!`; `for_variant` still
reconstitutes each variant as `LayoutData::uninhabited_variant`, with every
field at offset `0`. -/
def tAllAbsent : PTyId := 117
/-- `enum NeverWithByte { A(!), B(u8, !) }`: both variants uninhabited, but `B`
has a non-zero-sized field, so it is not absent. rustc lays the enum out as
the struct `B` (`Variants::Single { index: 1 }`, size `1`, fields at `[0, 1]`),
like `Option<!>` is laid out as `None`. -/
def tNeverWithByte : PTyId := 118
/-- `&!`: layout is `Scalar(Pointer, 1..=u64::MAX)` with `uninhabited = false`
(so `assert_inhabited` and lax `assert_mem_uninitialized_valid` return in rustc),
yet no valid value exists in Miri or MiniRust (`ValidityVisitor` rejects every
bit pattern as "safe pointer to uninhabited type"). -/
def tRefNever : PTyId := 119
/-- `Box<!>`: same layout-vs-validity split as `&!`, with unconditional `Drop`. -/
def tBoxNever : PTyId := 120
/-- `*const !`: raw pointer to `!` IS inhabited and valid (null or non-null). -/
def tConstPtrNever : PTyId := 121
/-- `(u8, Guarded, u8)`: genuinely reordered by rustc to offsets `[4, 0, 5]`
(`in_memory_order = [1, 0, 2]`, size `8`, align `4`), unlike `(u8, Guarded)`
which rustc keeps at `[0, 4]`. -/
def tReorderedTup : PTyId := 122
/-- `&Option<u32>` and friends: one reference type per enum the discriminant
fixtures point at. -/
def tRefOf (pointee : PTyId) : PTyId := 1000 + pointee

/-! #### The table -/

def pStructAdt (fields : List PTyId) (hasDrop : Bool := false) : PKind :=
  .adt { kind := .struct, variants := [(0, fields)], hasDrop := hasDrop }

def pUnionAdt (fields : List PTyId) : PKind :=
  .adt { kind := .union, variants := [(0, fields)] }

def pEnumAdt (discrTy : PTyId) (variants : List (Nat × List PTyId)) : PKind :=
  .adt { kind := .enum, variants := variants, discrTy := discrTy }

/-- `ScalarPair` ABI of a two-scalar aggregate. -/
def pPair (a b : Miri.ABI.Scalar) (bOffset : Nat) : BackendRepr :=
  .ScalarPair (a := a) (b := b) (bOffset := pSz bOffset)

def pUnionScalar (prim : Primitive) : Miri.ABI.Scalar := .Union (value := prim)

/-- Types other than references to fixtures. Layouts follow rustc on a 64-bit
little-endian target (empirically verified against `rustc +nightly-2026-06-01`
and `rustc_abi/src/layout.rs` at `8144389c`). Per-variant by-value ABIs are
populated on every multi-variant enum (`layout.rs:623,1029-1043`) and audited
by running vendored `ValidityVisitor.visit` with `debugAssertions := true`
(`abiRanges`). `largestNiche` is not populated; nothing run here reads it.

The `ScalarPair` ABI of a direct-tagged enum is (tag, payload scalar), where
the payload scalar has the full range when every variant initializes it and
is a union otherwise; it never keeps a field's niche. -/
def pBaseTypes : List PTy := [
  ⟨tU8, .int .u8, pIntLay 1 false⟩,
  ⟨tU16, .int .u16, pIntLay 2 false⟩,
  ⟨tU32, .int .u32, pIntLay 4 false⟩,
  ⟨tU64, .int .u64, pIntLay 8 false⟩,
  ⟨tU128, .int .u128, pIntLay 16 false⟩,
  ⟨tUsize, .int .usize, pIntLay 8 false⟩,
  ⟨tI8, .int .i8, pIntLay 1 true⟩,
  ⟨tI16, .int .i16, pIntLay 2 true⟩,
  ⟨tI32, .int .i32, pIntLay 4 true⟩,
  ⟨tI64, .int .i64, pIntLay 8 true⟩,
  ⟨tI128, .int .i128, pIntLay 16 true⟩,
  ⟨tIsize, .int .isize, pIntLay 8 true⟩,
  ⟨tBool, .bool, pScalarLay (pIntPrim 1 false) 1 0 1⟩,
  ⟨tChar, .char, pScalarLay (pIntPrim 4 false) 4 0 0x10FFFF⟩,
  ⟨tF32, .float .binary32, pFloatLay 4⟩,
  ⟨tF64, .float .binary64, pFloatLay 8⟩,
  ⟨tUnit, .tuple [], pZstLay⟩,
  ⟨tNever, .never, pLay .Primitive .Empty (.Memory (sized := true)) 0 1 true⟩,
  ⟨tConstPtrU32, .rawPtr tU32, pPtrLay false⟩,
  ⟨tMutPtrU32, .rawPtr tU32, pPtrLay false⟩,
  ⟨tRefU32, .ref false tU32, pPtrLay true⟩,
  ⟨tRefMutU32, .ref true tU32, pPtrLay true⟩,
  ⟨tFnPtr, .fnPtr, pPtrLay true⟩,
  ⟨tRefU8, .ref false tU8, pPtrLay true⟩,
  ⟨tPadded, pStructAdt [tU8, tU32],
    pStructLay [0, 4] [0, 1] 8 4 false (pPair (pFull 1 false) (pFull 4 false) 4)⟩,
  ⟨tArrU32x4, .array tU32 4, pArrayLay 4 4 16 4⟩,
  ⟨tMuU32, pUnionAdt [tUnit, tU32],
    pUnionLay 2 4 4 (.Scalar (pUnionScalar (pIntPrim 4 false)))⟩,
  ⟨tAlign64, pStructAdt [tU8],
    { pStructLay [0] [0] 64 64 with maxReprAlign := some (pAl 64) }⟩,
  ⟨tSliceU32, .slice tU32, pArrayLay 4 0 0 4 false false⟩,
  ⟨tStr, .str, pArrayLay 1 0 0 1 false false⟩,
  ⟨tDyn, .dyn, pLay .Primitive (.Single 0) (.Memory (sized := false)) 0 1⟩,
  ⟨tForeign, .foreign, pLay .Primitive (.Single 0) (.Memory (sized := false)) 0 1⟩,
  ⟨tHuge, .array tU8 (2 ^ 63), pArrayLay 1 (2 ^ 63) (2 ^ 63) 1⟩,
  ⟨tParam, .param, pZstLay⟩,
  ⟨tEmpty, pEnumAdt tIsize [], pLay .Primitive .Empty (.Memory (sized := true)) 0 1 true⟩,
  ⟨tOne, pEnumAdt tIsize [(0, [])], pZstLay⟩,
  ⟨tOptU32, pEnumAdt tIsize [(0, []), (1, [tU32])],
    let repr := pPair (pInit (pIntPrim 4 false) 0 1) (pUnionScalar (pIntPrim 4 false)) 4
    pEnumLay (pInit (pIntPrim 4 false) 0 1) .Direct
      [pVariant 4 [], pVariant 8 [4] false repr] 8 4 repr⟩,
  ⟨tOrdering, pEnumAdt tI8 [(255, []), (0, []), (1, [])],
    pEnumLay (pInit (pIntPrim 1 true) 255 1) .Direct [pVariant 1 [], pVariant 1 [], pVariant 1 []]
      1 1 (.Scalar (pInit (pIntPrim 1 true) 255 1))⟩,
  ⟨tNeg16, pEnumAdt tI16 [(65534, []), (300, []), (7, [])],
    pEnumLay (pInit (pIntPrim 2 true) 65534 300) .Direct
      [pVariant 2 [], pVariant 2 [], pVariant 2 []] 2 2
      (.Scalar (pInit (pIntPrim 2 true) 65534 300))⟩,
  ⟨tGuarded, pStructAdt [tU32] true,
    pStructLay [0] [0] 4 4 false (.Scalar (pFull 4 false))⟩,
  ⟨tConstPtrGuarded, .rawPtr tGuarded, pPtrLay false⟩,
  ⟨tMutPtrGuarded, .rawPtr tGuarded, pPtrLay false⟩,
  ⟨tMuGuarded, pUnionAdt [tUnit, tManuallyDropGuarded],
    pUnionLay 2 4 4 (.Scalar (pUnionScalar (pIntPrim 4 false)))⟩,
  ⟨tArrGuardedx0, .array tGuarded 0, pArrayLay 4 0 0 4⟩,
  ⟨tPhantomGuarded, pStructAdt [], pZstLay⟩,
  ⟨tTupU8Guarded, .tuple [tU8, tGuarded],
    pStructLay [0, 4] [0, 1] 8 4 false (pPair (pFull 1 false) (pFull 4 false) 4)⟩,
  ⟨tArrGuardedx2, .array tGuarded 2, pArrayLay 4 2 8 4⟩,
  ⟨tEnumGuarded, pEnumAdt tIsize [(0, []), (1, [tGuarded])],
    let repr := pPair (pInit (pIntPrim 4 false) 0 1) (pUnionScalar (pIntPrim 4 false)) 4
    pEnumLay (pInit (pIntPrim 4 false) 0 1) .Direct
      [pVariant 4 [], pVariant 8 [4] false repr] 8 4 repr⟩,
  ⟨tOpaqueAdt, .adt { kind := .struct, variants := [(0, [tU32])], dropMeta := false },
    pStructLay [0] [0] 4 4 false (.Scalar (pFull 4 false))⟩,
  ⟨tManuallyDropGuarded,
    .adt { kind := .struct, variants := [(0, [tGuarded])], manuallyDrop := true },
    pStructLay [0] [0] 4 4 false (.Scalar (pFull 4 false))⟩,
  ⟨tRefGuarded, .ref false tGuarded, pPtrLay true⟩,
  ⟨tRefMutGuarded, .ref true tGuarded, pPtrLay true⟩,
  ⟨tPlain, pStructAdt [tU32], pStructLay [0] [0] 4 4 false (.Scalar (pFull 4 false))⟩,
  ⟨tNzU8Inner, .pattern tU8, pScalarLay (pIntPrim 1 false) 1 1 255⟩,
  ⟨tNzU8, pStructAdt [tNzU8Inner],
    pStructLay [0] [0] 1 1 false (.Scalar (pInit (pIntPrim 1 false) 1 255))⟩,
  ⟨tOptNzU8, pEnumAdt tIsize [(0, []), (1, [tNzU8])],
    pEnumLay (pFull 1 false) (.Niche 1 0 0 0)
      [pVariant 0 [], pVariant 1 [0] false (.Scalar (pInit (pIntPrim 1 false) 1 255))] 1 1
      (.Scalar (pFull 1 false))⟩,
  ⟨tOptBool, pEnumAdt tIsize [(0, []), (1, [tBool])],
    pEnumLay (pInit (pIntPrim 1 false) 0 2) (.Niche 1 0 0 2)
      [pVariant 0 [], pVariant 1 [0] false (.Scalar (pInit (pIntPrim 1 false) 0 1))] 1 1
      (.Scalar (pInit (pIntPrim 1 false) 0 2))⟩,
  ⟨tOptRefU32, pEnumAdt tIsize [(0, []), (1, [tRefU32])],
    pEnumLay (pInit pPtrPrim 0 (2 ^ 64 - 1)) (.Niche 1 0 0 0)
      [pVariant 0 [], pVariant 8 [0] false (.Scalar (pInit pPtrPrim 1 (2 ^ 64 - 1)))] 8 8
      (.Scalar (pInit pPtrPrim 0 (2 ^ 64 - 1)))⟩,
  ⟨tOptNonNull, pEnumAdt tIsize [(0, []), (1, [tNonNull])],
    pEnumLay (pInit pPtrPrim 0 (2 ^ 64 - 1)) (.Niche 1 0 0 0)
      [pVariant 0 [], pVariant 8 [0] false (.Scalar (pInit pPtrPrim 1 (2 ^ 64 - 1)))] 8 8
      (.Scalar (pInit pPtrPrim 0 (2 ^ 64 - 1)))⟩,
  ⟨tOptNever, pEnumAdt tIsize [(0, []), (1, [tNever])], pZstLay⟩,
  ⟨tMuNever, pUnionAdt [tUnit, tManuallyDropNever],
    pUnionLay 2 0 1 (.Memory (sized := true))⟩,
  ⟨tArrNeverx0, .array tNever 0, pArrayLay 0 0 0 1⟩,
  ⟨tArrNeverx1, .array tNever 1, pArrayLay 0 1 0 1 true⟩,
  ⟨tTupU8Never, .tuple [tU8, tNever], pStructLay [0, 1] [0, 1] 1 1 true⟩,
  ⟨tTupUnitNever, .tuple [tUnit, tNever], pStructLay [0, 0] [0, 1] 0 1 true⟩,
  ⟨tZstWrapper, pStructAdt [tNever], pStructLay [0] [0] 0 1 true⟩,
  ⟨tMuNzU8, pUnionAdt [tUnit, tNzU8],
    pUnionLay 2 1 1 (.Scalar (pUnionScalar (pIntPrim 1 false)))⟩,
  ⟨tMuRefU8, pUnionAdt [tUnit, tRefU8], pUnionLay 2 8 8 (.Scalar (pUnionScalar pPtrPrim))⟩,
  ⟨tArrNzx0, .array tNzU8 0, pArrayLay 1 0 0 1⟩,
  ⟨tArrNzx1, .array tNzU8 1, pArrayLay 1 1 1 1⟩,
  ⟨tTupU32Nz, .tuple [tU32, tNzU8],
    pStructLay [0, 4] [0, 1] 8 4 false
      (pPair (pFull 4 false) (pInit (pIntPrim 1 false) 1 255) 4)⟩,
  ⟨tNonZeroEnum, pEnumAdt tU8 [(1, []), (2, [])],
    pEnumLay (pInit (pIntPrim 1 false) 1 2) .Direct [pVariant 1 [], pVariant 1 []] 1 1
      (.Scalar (pInit (pIntPrim 1 false) 1 2))⟩,
  ⟨tResNzNz, pEnumAdt tIsize [(0, [tNzU8]), (1, [tNzU8])],
    let repr := pPair (pInit (pIntPrim 1 false) 0 1) (pFull 1 false) 1
    pEnumLay (pInit (pIntPrim 1 false) 0 1) .Direct
      [pVariant 2 [1] false repr, pVariant 2 [1] false repr] 2 1 repr⟩,
  ⟨tArrU8x0, .array tU8 0, pArrayLay 1 0 0 1⟩,
  ⟨tArrU8x1, .array tU8 1, pArrayLay 1 1 1 1⟩,
  ⟨tMuU8, pUnionAdt [tUnit, tU8],
    pUnionLay 2 1 1 (.Scalar (pUnionScalar (pIntPrim 1 false)))⟩,
  ⟨tMuBool, pUnionAdt [tUnit, tBool],
    pUnionLay 2 1 1 (.Scalar (pUnionScalar (pIntPrim 1 false)))⟩,
  ⟨tPhantomU32, pStructAdt [], pZstLay⟩,
  ⟨tTupUnitMuU8, .tuple [tUnit, tMuU8],
    pStructLay [0, 0] [0, 1] 1 1 false (.Scalar (pUnionScalar (pIntPrim 1 false)))⟩,
  ⟨tArrMuU8x4, .array tMuU8 4, pArrayLay 1 4 4 1⟩,
  ⟨tTupUnitU8, .tuple [tUnit, tU8],
    pStructLay [0, 0] [0, 1] 1 1 false (.Scalar (pFull 1 false))⟩,
  ⟨tNonNullInner, .pattern tConstPtrU32, pPtrLay true⟩,
  ⟨tNonNull, pStructAdt [tNonNullInner],
    pStructLay [0] [0] 8 8 false (.Scalar (pInit pPtrPrim 1 (2 ^ 64 - 1)))⟩,
  ⟨tManuallyDropNever,
    .adt { kind := .struct, variants := [(0, [tNever])], manuallyDrop := true },
    pStructLay [0] [0] 0 1 true⟩,
  ⟨tTag64, pEnumAdt tU64 [(0, []), (1, [])],
    pEnumLay (pInit (pIntPrim 8 false) 0 1) .Direct [pVariant 8 [], pVariant 8 []] 8 8
      (.Scalar (pInit (pIntPrim 8 false) 0 1))⟩,
  ⟨tBadAlign, .int .u8, { pIntLay 1 false with align := ⟨⟨64⟩⟩ }⟩,
  ⟨tF16, .float .binary16, pFloatLay 2⟩,
  ⟨tF128, .float .binary128, pFloatLay 16⟩,
  ⟨tZstUninhabited, pStructAdt [tUnit, tNever], pStructLay [0, 0] [0, 1] 0 1 true⟩,
  ⟨tRefUnit, .ref false tUnit, pPtrLay true⟩,
  ⟨tAlign64Zst, pStructAdt [],
    { pStructLay [] [] 0 64 with maxReprAlign := some (pAl 64) }⟩,
  ⟨tRefAlign64Zst, .ref false tAlign64Zst, pPtrLay true⟩,
  ⟨tLargeZeroBad, pEnumAdt tIsize [(0, [tNzU8, tU64, tU64]), (1, [tU8])],
    pEnumLay (pInit (pIntPrim 1 false) 0 1) .Direct [pVariant 24 [1, 8, 16], pVariant 24 [1]]
      24 8 (.Memory (sized := true))⟩,
  ⟨tPatOrdering, .pattern tOrdering, pScalarLay (pIntPrim 1 true) 1 0 1⟩,
  ⟨tPartialEmpty, pEnumAdt tU8 [(0, [tU8]), (1, [tNever])],
    let repr := pPair (pInit (pIntPrim 1 false) 0 1) (pUnionScalar (pIntPrim 1 false)) 1
    pEnumLay (pInit (pIntPrim 1 false) 0 1) .Direct
      [pVariant 2 [1] false repr, pVariant 2 [1] true repr] 2 1 repr⟩,
  ⟨tTagAt4, pEnumAdt tU32 [(0, [tU32]), (1, [tU32])],
    let repr := pPair (pFull 4 false) (pInit (pIntPrim 4 false) 0 1) 4
    pLay (.Arbitrary (pOffsets [4]) #[0])
      (.Multiple (pInit (pIntPrim 4 false) 0 1) .Direct 0
        [pVariant 8 [0] false repr, pVariant 8 [0] false repr].toArray)
      repr 8 4⟩,
  ⟨tArrOpaque0, .array tOpaqueAdt 0, pArrayLay 4 0 0 4⟩,
  ⟨tArrOpaque2, .array tOpaqueAdt 2, pArrayLay 4 2 8 4⟩,
  ⟨tTupU8Opaque, .tuple [tU8, tOpaqueAdt],
    pStructLay [0, 4] [0, 1] 8 4 false (pPair (pFull 1 false) (pFull 4 false) 4)⟩,
  ⟨tTupGuardedOpaque, .tuple [tGuarded, tOpaqueAdt],
    pStructLay [0, 4] [0, 1] 8 4 false (pPair (pFull 4 false) (pFull 4 false) 4)⟩,
  ⟨tMuOpaque, pUnionAdt [tUnit, tOpaqueAdt],
    pUnionLay 2 4 4 (.Scalar (pUnionScalar (pIntPrim 4 false)))⟩,
  ⟨tMutPtrOpaque, .rawPtr tOpaqueAdt, pPtrLay false⟩,
  ⟨tEnumOpaque, pEnumAdt tIsize [(0, []), (1, [tOpaqueAdt])],
    let repr := pPair (pInit (pIntPrim 4 false) 0 1) (pUnionScalar (pIntPrim 4 false)) 4
    pEnumLay (pInit (pIntPrim 4 false) 0 1) .Direct
      [pVariant 4 [], pVariant 8 [4] false repr] 8 4 repr⟩,
  ⟨tNestedPadded, pStructAdt [tU8, tPadded], pStructLay [0, 4] [0, 1] 12 4⟩,
  ⟨tOptTupU32Nz, pEnumAdt tIsize [(0, []), (1, [tTupU32Nz])],
    let v1Repr := pPair (pFull 4 false) (pInit (pIntPrim 1 false) 1 255) 4
    pLay (.Arbitrary (pOffsets [4]) #[0])
      (.Multiple (pFull 1 false) (.Niche 1 0 0 0) 0
        [pVariant 0 [], pVariant 8 [0] false v1Repr].toArray)
      (pPair (pUnionScalar (pIntPrim 4 false)) (pFull 1 false) 4) 8 4⟩,
  ⟨tPresentNever, pEnumAdt tIsize [(0, [tU8]), (1, [tU32, tNever])],
    pEnumLay (pInit (pIntPrim 1 false) 0 0) .Direct
      [pVariant 2 [1], { pVariant 8 [4, 1] true with fieldsInMemoryOrder := #[1, 0] }]
      8 4 (.Memory (sized := true))⟩,
  ⟨tBoxU32, .box tU32, pPtrLay true⟩,
  ⟨tBoxUnit, .box tUnit, pPtrLay true⟩,
  ⟨tBoxAlign64Zst, .box tAlign64Zst, pPtrLay true⟩,
  ⟨tOptBoxU32, pEnumAdt tIsize [(0, []), (1, [tBoxU32])],
    pEnumLay (pInit pPtrPrim 0 (2 ^ 64 - 1)) (.Niche 1 0 0 0)
      [pVariant 0 [], pVariant 8 [0] false (.Scalar (pInit pPtrPrim 1 (2 ^ 64 - 1)))] 8 8
      (.Scalar (pInit pPtrPrim 0 (2 ^ 64 - 1)))⟩,
  ⟨tAllAbsent, pEnumAdt tIsize [(0, [tNever]), (1, [tUnit, tNever])],
    pLay .Primitive .Empty (.Memory (sized := true)) 0 1 true⟩,
  ⟨tNeverWithByte, pEnumAdt tIsize [(0, [tNever]), (1, [tU8, tNever])],
    pLay (.Arbitrary (pOffsets [0, 1]) #[0, 1]) (.Single 1) (.Memory (sized := true)) 1 1 true⟩,
  ⟨tRefNever, .ref false tNever, pPtrLay true⟩,
  ⟨tBoxNever, .box tNever, pPtrLay true⟩,
  ⟨tConstPtrNever, .rawPtr tNever, pPtrLay false⟩,
  ⟨tReorderedTup, .tuple [tU8, tGuarded, tU8], pStructLay [4, 0, 5] [1, 0, 2] 8 4⟩ ]

def pFindBase (ty : PTyId) : Option PTy := pBaseTypes.find? (fun t => t.id == ty)

/-- The whole table: the base types and a shared reference `&T` (id
`tRefOf T`) to each of them. -/
def pFind (ty : PTyId) : Option PTy :=
  match pFindBase ty with
  | some t => some t
  | none =>
    if ty ≥ 1000 then
      match pFindBase (ty - 1000) with
      | some _ => some ⟨ty, .ref false (ty - 1000), pPtrLay true⟩
      | none => none
    else none

/-! ### Compiler-fact queries

These are the queries the vendored interpreter leaves to the compiler. Each is
derived from the table by the rule rustc uses, not listed per fixture. -/

def pLayoutOf (ty : PTyId) : Except StepError LocalLayout :=
  match pFind ty with
  | some t => .ok ⟨ty, t.layout⟩
  | none => .error (.unsupported "proto: unknown type")

def pKindOf (ty : PTyId) : Except StepError PKind :=
  match pFind ty with
  | some t => .ok t.kind
  | none => .error (.unsupported "proto: unknown type")

/-- `Ty::builtin_deref`: the pointee of a reference, `Box<T>`, or raw pointer. -/
def pPointeeOf (ty : PTyId) : Except StepError PTyId :=
  match pFind ty with
  | some ⟨_, .ref _ pointee, _⟩ | some ⟨_, .box pointee, _⟩ | some ⟨_, .rawPtr pointee, _⟩ =>
    .ok pointee
  | some _ => .error (.invalidProgram "proto: not a pointer type")
  | none => .error (.unsupported "proto: unknown type")

def pIntegerKind (ty : PTyId) : Except StepError Miri.MIR.IntegerKind :=
  match pFind ty with
  | some ⟨_, .int kind, _⟩ => .ok kind
  | some _ => .error (.invalidProgram "proto: not an integer type")
  | none => .error (.unsupported "proto: unknown type")

def pFloatFormat (ty : PTyId) : Except StepError FloatFormat :=
  match pFind ty with
  | some ⟨_, .float format, _⟩ => .ok format
  | some _ => .error (.invalidProgram "proto: not a float type")
  | none => .error (.unsupported "proto: unknown type")

/-- `ensure_monomorphic_enough`: a generic parameter is `TooGeneric`. -/
def pEnsureMonomorphic (ty : PTyId) : Except StepError Unit :=
  match pFind ty with
  | some ⟨_, .param, _⟩ => .error (.invalidProgram "TooGeneric")
  | some _ => .ok ()
  | none => .error (.unsupported "proto: unknown type")

/-- Three-valued (Kleene) disjunction: `some true` dominates `none` (an
aggregate with one known `Drop` component or one known uninhabited field is
already decided), while `some false` combined with `none` stays `none`. -/
def pAnyOpt {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some false
  | a :: rest =>
    match f a, pAnyOpt f rest with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none

/-- `Ty::needs_drop` (pinned rustc `rustc_middle/src/ty/util.rs`
`needs_drop_components_with_async` and `rustc_ty_utils/src/needs_drop.rs`):
scalars, references, raw pointers, function pointers, `str`, and `extern type`
never need drop; `dyn Trait` always does; `ty::Pat(base, _)` and `[T]` recurse
into their inner type; a zero-length array `[T; 0]` never needs drop even when
`T`'s drop glue is unknown; `ManuallyDrop` and unions suppress drop glue; an
ADT with a `Drop` impl always needs drop; other aggregates need drop when any
component does. `none` when the facts are missing (unknown type, generic
parameter, ADT without drop-glue information). -/
def pNeedsDrop : Nat → PTyId → Option Bool
  | 0, _ => none
  | gas + 1, ty =>
    match pFind ty with
    | none => none
    | some t =>
      match t.kind with
      | .int _ | .bool | .char | .float _ | .never | .rawPtr _ | .ref _ _ | .fnPtr | .str
      | .foreign => some false
      | .dyn | .box _ => some true
      | .param => none
      | .pattern base => pNeedsDrop gas base
      | .slice elem => pNeedsDrop gas elem
      | .array elem len => if len == 0 then some false else pNeedsDrop gas elem
      | .tuple fields => pAnyOpt (pNeedsDrop gas) fields
      | .adt info =>
        if !info.dropMeta then none
        else if info.manuallyDrop then some false
        else if info.hasDrop then some true
        else if info.kind == .union then some false
        else pAnyOpt (fun variant => pAnyOpt (pNeedsDrop gas) variant.2) info.variants

/-- Pinned rustc `variant_count` (`rustc_const_eval/src/interpret/intrinsics.rs`):
replace a pattern type `ty::Pat(base, _)` by its base, once; then return the
declared variant count of an ADT (one for structs, unions, and `Box<T>`),
`TooGeneric` for a type parameter, and `0` for every other monomorphic type. A
pattern type whose base is again a pattern type is `unreachable!()` upstream. -/
def pVariantCount (ty : PTyId) : Except StepError Nat :=
  let count (ty : PTyId) : Except StepError Nat :=
    match pFind ty with
    | some ⟨_, .adt info, _⟩ => .ok info.variants.length
    | some ⟨_, .box _, _⟩ => .ok 1
    | some ⟨_, .param, _⟩ => .error (.invalidProgram "TooGeneric")
    | some ⟨_, .pattern _, _⟩ => .error (.invalidProgram "variant_count: nested pattern type")
    | some _ => .ok 0
    | none => .error (.unsupported "proto: unknown type")
  match pFind ty with
  | some ⟨_, .pattern base, _⟩ => count base
  | _ => count ty

/-- `LayoutData::uninhabited_variant` (`rustc_abi/src/layout/simple.rs:132-155`):
reconstitutes a zero-sized, align-1, uninhabited layout for a pruned variant
with `fieldCount` fields (`FieldsShape::Union(fieldCount)` when non-empty, so
every field offset is `0`). -/
def pUninhabitedVariantLay (variant fieldCount : Nat) : LayoutData :=
  let fields := if fieldCount == 0 then .Arbitrary #[] #[] else .Union fieldCount
  pLay fields (.Single variant) (.Memory (sized := true)) 0 1 true

/-- `TyAndLayout::for_variant` (`rustc_middle/src/ty/layout.rs:803-845`):
returns the layout itself for the single active variant of `Variants::Single`,
the per-variant record of `Variants::Multiple`, and
`LayoutData::uninhabited_variant` when `Variants::Single` or `Variants::Empty`
belongs to a non-empty ADT and `variant` names a pruned uninhabited variant.
Any other variant index (or a zero-variant enum like `Empty`) is a compiler
bug upstream. -/
def pVariantLayout (layout : LocalLayout) (variant : Nat) : Except StepError LocalLayout :=
  match layout.layout.variants with
  | .Single index =>
    if variant == index then .ok layout
    else
      match pFind layout.ty with
      | some ⟨_, .adt info, _⟩ =>
        match info.variants[variant]? with
        | some (_, fields) => .ok ⟨layout.ty, pUninhabitedVariantLay variant fields.length⟩
        | none => .error (.invalidProgram "for_variant: variant index out of range")
      | _ => .error (.invalidProgram "for_variant: variant index out of range")
  | .Empty =>
    match pFind layout.ty with
    | some ⟨_, .adt info, _⟩ =>
      if info.variants.isEmpty then .error (.invalidProgram "for_variant: zero-variant enum")
      else
        match info.variants[variant]? with
        | some (_, fields) => .ok ⟨layout.ty, pUninhabitedVariantLay variant fields.length⟩
        | none => .error (.invalidProgram "for_variant: variant index out of range")
    | _ => .error (.invalidProgram "for_variant: zero-variant enum")
  | .Multiple _ _ _ variants =>
    match variants[variant]? with
    | some v =>
      .ok ⟨layout.ty,
        { layout.layout with
          fields := .Arbitrary v.fieldOffsets v.fieldsInMemoryOrder
          variants := .Single variant, backendRepr := v.backendRepr, size := v.size
          uninhabited := v.uninhabited, largestNiche := v.largestNiche }⟩
    | none => .error (.invalidProgram "for_variant: variant index out of range")

/-- The type of field `index` of `layout` (variant `variant` for enums). -/
def pFieldTy (ty : PTyId) (variant index : Nat) : Except StepError PTyId :=
  match pFind ty with
  | none => .error (.unsupported "proto: unknown type")
  | some t =>
    match t.kind with
    | .tuple fields =>
      match fields[index]? with
      | some f => .ok f
      | none => .error (.invalidProgram "proto: field index out of range")
    | .array elem _ | .slice elem => .ok elem
    | .str => .ok tU8
    | .adt info =>
      match info.variants[variant]? with
      | some (_, fields) =>
        match fields[index]? with
        | some f => .ok f
        | none => .error (.invalidProgram "proto: field index out of range")
      | none => .error (.invalidProgram "proto: variant index out of range")
    | _ => .error (.invalidProgram "proto: type has no fields")

/-- The integer or pointer type of an ABI scalar read on its own. -/
def pTagTy (tag : Miri.ABI.Scalar) : Except StepError PTyId :=
  match tag with
  | .Initialized (value := .Int .I8 signed) .. => .ok (if signed then tI8 else tU8)
  | .Initialized (value := .Int .I16 signed) .. => .ok (if signed then tI16 else tU16)
  | .Initialized (value := .Int .I32 signed) .. => .ok (if signed then tI32 else tU32)
  | .Initialized (value := .Int .I64 signed) .. => .ok (if signed then tI64 else tU64)
  | .Initialized (value := .Pointer _) .. => .ok tConstPtrU32
  | _ => .error (.invalidProgram "proto: unsupported tag scalar")

/-- rustc `tag_layout`: the layout of an enum's tag field. Its type is the
tag's primitive type; its scalar ABI is the tag scalar itself, so it keeps
the tag's valid range. -/
def pTagLayout (tag : Miri.ABI.Scalar) : Except StepError LocalLayout := do
  let layout ← pLayoutOf (← pTagTy tag)
  pure ⟨layout.ty, { layout.layout with backendRepr := .Scalar tag }⟩

/-- `Ty::discriminant_ty`: the declared discriminant type of an enum, `u8` for
every type without discriminants. -/
def pDiscrLayout (ty : PTyId) : Except StepError LocalLayout :=
  match pFind ty with
  | some ⟨_, .adt ⟨.enum, _, discrTy, _, _, _⟩, _⟩ => pLayoutOf discrTy
  | some _ => pLayoutOf tU8
  | none => .error (.unsupported "proto: unknown type")

/-- `Ty::discriminant_for_variant`: `none` for types without discriminants. -/
def pDiscrValue (ty : PTyId) (variant : Nat) : Except StepError (Option (PTyId × U128)) :=
  match pFind ty with
  | some ⟨_, .adt ⟨.enum, variants, discrTy, _, _, _⟩, _⟩ =>
    match variants[variant]? with
    | some (bits, _) => .ok (some (discrTy, BitVec.ofNat 128 bits))
    | none => .error (.invalidProgram "proto: variant index out of range")
  | some _ => .ok none
  | none => .error (.unsupported "proto: unknown type")

/-- The declaration index of the variant with discriminant `bits`. -/
def pVariantForDiscr (ty : PTyId) (bits : U128) : Except StepError (Option Nat) :=
  match pFind ty with
  | some ⟨_, .adt ⟨.enum, variants, _, _, _, _⟩, _⟩ =>
    .ok (variants.findIdx? (fun v => BitVec.ofNat 128 v.1 == bits))
  | some _ => .ok none
  | none => .error (.unsupported "proto: unknown type")

/-! ### Machine state and memory accesses -/

/-- Little-endian 64-bit runtime target. -/
def pRuntime : RuntimeTargetDataLayout := { RuntimeTargetDataLayout.default with base := lmLayout }

/-- The machine state threaded through the vendored dispatcher: the vendored
memory with Tree Borrows, the immediate written to the return place, whether
control returned to the target block, and the typed failure of the last
rejected memory access. -/
structure PState where
  mem : LmState
  out : Option (Immediate Provenance) := none
  returned : Bool := false
  failure : Option LmFailure := none

/-- A place the dispatcher writes to or reads from. -/
inductive PDest where
  /-- The call's return place; a write is recorded in `PState.out`. -/
  | ret (layout : LocalLayout)
  /-- A dereferenced memory place. -/
  | mem (place : MemPlace Provenance) (layout : LocalLayout)

def PDest.layout : PDest → LocalLayout
  | .ret layout | .mem _ layout => layout

/-- The interpreter error class of a typed memory failure (vendored
`MemoryErrors.{access, allocation}`; a rejected Tree Borrows access is
undefined behavior). -/
def pStepOfFailure : LmFailure → StepError
  | .access e => MemoryErrors.access e
  | .allocation e => MemoryErrors.allocation e
  | .treeAccess status =>
    if lmAccessIsUb status then .undefinedBehavior "Tree Borrows: access rejected"
    else .invalidProgram "Tree Borrows: malformed access"
  | .scalar e => ScalarOps.scalarError e
  | .step e => e
  | _ => .unsupported "proto: harness failure"

def pLift {A : Type} (r : Except StepError A) : RvalueM PState A :=
  match r with
  | .ok a => pure a
  | .error e => throw e

def pUnused {A : Type} : RvalueM PState A := throw (.unsupported "proto: unused hook")

/-- Fail with the interpreter error of `f`, recording `f` itself. -/
def pFail {A : Type} (f : LmFailure) : RvalueM PState A := fun st =>
  .error (pStepOfFailure f) { st with failure := some f }

/-- `ref_to_mplace`: the place a pointer denotes, with the misalignment that
vendored `is_ptr_misaligned` computes for the pointee's alignment. -/
def pDeref (st : LmState) (ptr : Pointer (Option Provenance)) (pointee : LocalLayout) :
    Except LmFailure (MemPlace Provenance) :=
  match isPtrMisaligned ptr pointee.layout.align.abi true lmResolvePure st.mem.getAllocInfo
      (fun _ _ _ _ _ => none) with
  | .ok misaligned => .ok ⟨ptr, .none, misaligned⟩
  | .error e => .error (.access e)

/-- Global allocation hooks for vendored `Miri.Memory.AllocationAccess.getPtrAlloc`:
the prototype runs only stack/heap allocations in `MemoryState.live`, so any
missing allocation reports `.notFound` (which `MemoryErrors.global` classifies
as `PointerUseAfterFree`). -/
def pGlobalAllocHooks : GlobalAllocationHooks Provenance BorrowTree MiriMemoryKind LmCtx where
  synchronizeMemory := fun _ ctx => ctx
  evaluateStaticInitializer := fun mem ctx _ => ⟨mem, ctx, .error "proto: no statics"⟩
  beforeAccessGlobal := fun mem ctx _ _ _ _ => ⟨mem, ctx, .ok ()⟩
  adjustGlobalAllocation := fun mem ctx _ _ => ⟨mem, ctx, .error "proto: no globals"⟩

/-- Allocation access hooks for vendored `Miri.Memory.AllocationAccess.getPtrAlloc`:
pointer resolution via `lmResolvePure`, and Tree Borrows read checks via
vendored `BorrowTree.performBorrowAccessRange` (recording the exact
`BorrowTreeAccessStatus` in `ctx.pending` on failure while `getPtrAlloc` commits
the updated `BorrowTree` back into `MemoryState.live`). -/
def pAccessHooks :
    AllocationAccessHooks Provenance BorrowTree MiriMemoryKind LmCtx ProvenanceExtra where
  resolvePointer := fun _ ctx ptr signedSize => ⟨ctx, .ok (lmResolvePure ptr signedSize)⟩
  beforeAllocationAccess := fun ctx _ => ⟨ctx, .ok ()⟩
  beforeMemoryRead := fun ctx extra _ _ prov range =>
    if ctx.treeBorrows then
      let access := extra.performBorrowAccessRange prov range.start range.size .Read
        ctx.global.protectedTags .VisitChildrenOfAccessed
      match access.status with
      | .Completed => ⟨ctx, access.tree, .ok ()⟩
      | status =>
        ⟨{ ctx with pending := some (.treeAccess status) }, access.tree,
          .error s!"Tree Borrows read failed: {reprStr status}"⟩
    else ⟨ctx, extra, .ok ()⟩
  beforeMemoryWrite := fun ctx extra _ _ _ _ =>
    ⟨ctx, extra, .error "proto: unexpected write in readImmediate"⟩

def pDynResolver : DynamicLayoutResolver Provenance BorrowTree MiriMemoryKind LmCtx :=
  fun mem ctx _ => ⟨mem, ctx, .ok none⟩

def pMemLayout (layout : LocalLayout) : MemoryOperandLayout :=
  ⟨layout.layout.size, layout.layout.align.abi, layout.layout.backendRepr, some layout.ty⟩

/-- `read_immediate` directly through unmodified vendored
`Miri.Interpreter.readImmediate` (`MemoryOperand.lean` → `getPlaceAlloc` →
`AllocationAccess.getPtrAlloc` → `readPlan` → `Allocation.readScalar`): handles
both `.Scalar` and `.ScalarPair` ABIs, runs Tree Borrows read hooks and cached
misalignment checks in source order, and rejects `.immediate .uninit` as
`InvalidUninitBytes` UB rather than forwarding uninitialized immediates to
scalar operators. -/
def pReadImmediate (op : OpTy Provenance) : RvalueM PState (RvalueImmTy Provenance) := fun st =>
  let res := Miri.Interpreter.readImmediate st.mem.mem { st.mem.ctx with pending := none }
    op.op (pMemLayout op.layout) pRuntime false (some .global)
    pGlobalAllocHooks pAccessHooks pDynResolver
  let mem' : LmState := { mem := res.memory, ctx := res.hooks }
  match res.outcome with
  | .ok immVal => .ok ⟨immVal.value, op.layout⟩ { st with mem := mem' }
  | .error err =>
    match res.hooks.pending with
    | some f => pFail f { st with mem := mem' }
    | none =>
      let failure : LmFailure :=
        match err with
        | .pointerAccess (.access e) => .access e
        | .pointerAccess (.rawAccess (.globalAccess (.notFound id))) =>
          if st.mem.mem.dead.any (fun d => d.allocId == id) then
            .access (.allocationLookup (.deadAllocation id))
          else
            .step (MemoryErrors.operand err)
        | .allocation e => .allocation e
        | .invalidUninitBytes => .allocation (.invalidUninitBytes none)
        | other => .step (MemoryErrors.operand other)
      pFail failure { st with mem := mem' }

/-- `project_field` of a memory operand onto the tag of a multi-variant enum:
the vendored field offset, the tag scalar's own layout, the base place's
cached misalignment. -/
def pProjectTag (op : OpTy Provenance) (field : Nat) : Except StepError (OpTy Provenance) := do
  let .Multiple tag _ _ _ := op.layout.layout.variants
    | .error (.invalidProgram "proto: tag projection of a single-variant layout")
  let offset ← (op.layout.layout.fields.offset field).mapError
    fun _ => StepError.invalidProgram "proto: tag field out of range"
  let layout ← pTagLayout tag
  match op.op with
  | .indirect place =>
    match place.ptr.offset.add offset with
    | .ok total => .ok ⟨.indirect { place with ptr := { place.ptr with offset := total } }, layout⟩
    | .error _ => .error (.invalidProgram "proto: tag offset overflow")
  | .immediate _ => .error (.unsupported "proto: tag projection of an immediate")

/-- `scalar_may_be_null` on the machine: the address is zero. -/
def pScalarIsNull (scalar : Miri.Memory.Scalar Provenance) : Except StepError Bool :=
  match scalar.toBits scalar.size with
  | .ok bits => .ok (bits == 0)
  | .error e => .error (ScalarOps.scalarError e)

/-! ### Hooks -/

/-- Hooks of the vendored `Discriminant` pipelines for places of type `V`:
discriminant facts from the table, the tag read from vendored memory. -/
def pDiscrHooksOf (V : Type) (destLayout : V → LocalLayout) :
    DiscriminantHooks Provenance PState Unit V where
  runtimeTarget := pRuntime
  discriminantLayout := fun _ ty => pLift (pDiscrLayout ty)
  tagLayout := fun _ tag => pLift (pTagLayout tag)
  discriminantValue := fun _ ty variant => pLift (pDiscrValue ty variant)
  variantForDiscriminant := fun _ ty bits => pLift (pVariantForDiscr ty bits)
  adtVariantCount := fun _ ty => pLift (pVariantCount ty)
  projectRead := fun _ op field => pLift (pProjectTag op field)
  readImmediate := fun _ op => pReadImmediate op
  destLayout := destLayout
  projectWrite := fun _ _ _ => pUnused
  writeScalar := fun _ _ _ => pUnused
  toOp := fun _ _ => pUnused
  scalarMayBeNull := fun _ scalar => pLift (pScalarIsNull scalar)

def pDiscrHooks : DiscriminantHooks Provenance PState Unit PDest :=
  pDiscrHooksOf PDest PDest.layout

def pScalarClass (ty : PTyId) : Except StepError ScalarTypeClass :=
  match pFind ty with
  | some ⟨_, .int kind, _⟩ => .ok (.integer kind)
  | some ⟨_, .bool, _⟩ => .ok .boolean
  | some ⟨_, .char, _⟩ => .ok .character
  | some ⟨_, .rawPtr _, _⟩ => .ok .pointer
  | _ => .error (.unsupported "proto: non-scalar type")

def pScalarOps : ScalarOpsHooks Provenance PState Unit where
  classify := fun _ ty => pLift (pScalarClass ty)
  boolLayout := fun _ => pLift (pLayoutOf tBool)
  orderingLayout := fun _ => pLift (pLayoutOf tOrdering)
  overflowLayout := fun _ _ => pUnused
  metadataLayout := fun _ _ => pLift (pLayoutOf tUsize)
  unitLayout := fun _ => pLift (pLayoutOf tUnit)
  floatBinary := fun _ _ _ _ => pUnused
  pointerBinary := fun _ _ _ _ => pUnused
  floatUnary := fun _ _ _ => pUnused
  derefValidity := fun _ _ => pure ()

/-- Float type facts: the format of a float type, the kind of an integer type. -/
def pFloatOps : FloatOpsHooks Provenance PState Unit where
  integerKindOf := fun _ ty => pLift (pIntegerKind ty)
  formatOf := fun _ ty => pLift (pFloatFormat ty)
  boolLayout := fun _ => pLift (pLayoutOf tBool)
  floatNondeterministic := false
  chooseNaN := fun _ _ => pUnused

def pDynClassify (ty : PTyId) : Except StepError DynamicTypeKind :=
  match pFind ty with
  | some ⟨_, .slice _, _⟩ => .ok .slice
  | some ⟨_, .str, _⟩ => .ok .str
  | some ⟨_, .foreign, _⟩ => .ok .foreign
  | some ⟨_, .dyn, _⟩ => .ok (.dynamic 0)
  | _ => .error (.unsupported "proto: unsized type outside the fragment")

/-- Vendored `DynamicLayout` facts: slices and `str` have an element layout,
`extern type` has no dynamic layout, `dyn Trait` needs a vtable the fixtures
do not link. -/
def pDynHooks : DynamicLayoutHooks Provenance PState Unit where
  target := lmLayout
  maxSizeOfVal := Size.ofBytes 0x7FFF_FFFF_FFFF_FFFF
  classify := fun _ ty => pLift (pDynClassify ty)
  field := fun _ layout index => pLift (pFieldTy layout.ty 0 index >>= pLayoutOf)
  packedAlign := fun _ _ => pure none
  vtableSizeAndAlign := fun _ _ _ => throw (.unsupported "proto: dyn Trait vtable is not linked")

def pWriteRet (imm : Immediate Provenance) (dest : PDest) : RvalueM PState Unit :=
  match dest with
  | .ret _ => modify fun st => { st with out := some imm }
  | .mem .. => throw (.unsupported "proto: write to a memory place")

private def pCastStub : CastHooks Provenance PState Unit PDest where
  target := lmLayout
  typeInfo := fun _ _ => pUnused
  layoutOf := fun _ ty => pLift (pLayoutOf ty)
  destLayout := PDest.layout
  readImmediate := fun _ _ => pUnused
  writeImmediate := fun _ _ _ => pUnused
  writePointer := fun _ _ _ => pUnused
  enforceValidity := fun _ _ => pUnused
  enforceValidityRecursively := fun _ _ => pUnused
  validatePlace := fun _ _ _ _ => pUnused
  derefPointer := fun _ _ => pUnused
  checkFunctionPointer := fun _ _ => pUnused
  exposeProvenance := fun _ _ => pUnused
  pointerFromExposedAddress := fun _ _ => pUnused
  usizeLayout := fun _ => pLift (pLayoutOf tUsize)
  floatOps := pFloatOps
  ensureMonomorphic := fun _ _ => pUnused
  requireNoBoundVars := fun _ _ => pUnused
  resolveFunction := fun _ _ _ => pUnused
  resolveClosureFnOnce := fun _ _ _ => pUnused
  functionPointer := fun _ _ => pUnused
  builtinDeref := fun _ _ _ => pUnused
  boxLayout := fun _ _ => pUnused
  validateImmediateABI := fun _ _ => .error (.unsupported "proto: unused hook")
  copyAllowTransmute := fun _ _ _ => pUnused
  copyNoValidate := fun _ _ _ _ => pUnused
  projectRead := fun _ _ _ => pUnused
  projectWrite := fun _ _ _ => pUnused
  fieldLayout := fun _ _ _ => pUnused
  lockstepTails := fun _ _ _ => pUnused
  vtableType := fun _ _ _ => pUnused
  vtablePointer := fun _ _ _ => pUnused
  principal := fun _ _ => pUnused
  vtableEntries := fun _ _ _ => pUnused
  supertraitSlot := fun _ _ _ => pUnused
  eraseSelfTraitRef := fun _ _ => pUnused
  normalizePrincipal := fun _ _ => pUnused

private def pSimdStub : IntrinsicSimdHooks Provenance PState Unit PDest where
  target := lmLayout
  boolTy := tBool
  u8Ty := tU8
  isSimd := fun _ _ => pure false
  simdSizeAndType := fun _ _ => pUnused
  forceAllocation := fun _ _ => pUnused
  placeLayout := PDest.layout
  placePointer := fun _ => .error (.unsupported "proto: unused hook")
  fieldRead := fun _ _ _ => pUnused
  fieldWrite := fun _ _ _ => pUnused
  fieldLayout := fun _ _ _ => pUnused
  indexRead := fun _ _ _ => pUnused
  indexWrite := fun _ _ _ => pUnused
  readImmediate := fun _ _ => pUnused
  writeImmediate := fun _ _ _ => pUnused
  copyOp := fun _ _ _ => pUnused
  derefImmediate := fun _ _ => pUnused
  readPlaceImmediate := fun _ _ => pUnused
  unalignedPlace := fun _ _ _ => pUnused
  checkAlign := fun _ _ _ => pUnused
  readBytes := fun _ _ _ => pUnused
  writeBytes := fun _ _ _ => pUnused
  shuffleConst := fun _ _ => pUnused
  alignmentConst := fun _ _ => pUnused
  scalarOps := pScalarOps
  floatOps := pFloatOps
  castHooks := pCastStub
  chooseEqualFloatRight := fun _ _ _ => pUnused
  fuseMulAdd := fun _ => pUnused
  mathLane := fun _ _ _ _ => pUnused
  returnToBlock := fun _ _ => pure ()

private def pAtomicStub : IntrinsicAtomicHooks Provenance PState Unit PDest where
  target := lmLayout
  getGlobal := fun _ => none
  setGlobal := fun st _ => st
  threads := fun _ => Miri.Concurrency.ThreadManager.initial true
  getAtomic := fun _ _ => .error (.unsupported "proto: unused hook")
  setAtomic := fun _ _ => pUnused
  placeLayout := PDest.layout
  placePointer := fun _ => .error (.unsupported "proto: unused hook")
  physicalRead := fun _ _ => pUnused
  physicalWrite := fun _ _ _ => pUnused
  ghostRead := fun _ _ => pUnused
  checkPointerAlign := fun _ _ _ => pUnused
  resolveAllocation := fun _ _ => pUnused
  mutability := fun _ _ => pUnused
  scalarOps := pScalarOps
  loadChoiceRank := fun _ _ => pUnused
  weakPolicy := .neverFail
  weakSuccessChoice := fun _ => pUnused
  diagnostic := fun _ _ => pUnused
  classifyDispatchError := fun _ => .unsupported "proto: unused hook"
  classifyGlobalError := fun _ => .unsupported "proto: unused hook"
  orderingConst := fun _ _ => pUnused
  volatileConst := fun _ _ => pUnused
  derefPointer := fun _ _ => pUnused
  readImmediate := fun _ _ => pUnused
  writeImmediate := fun _ _ _ => pUnused
  returnToBlock := fun _ _ => pure ()

private def pTypeIdStub : IntrinsicTypeIdHooks Provenance PState Unit PDest where
  target := lmLayout
  hasErasableRegions := fun _ _ => pUnused
  typeHash := fun _ _ => pUnused
  u128Layout := fun _ => pUnused
  unitLayout := fun _ => pLift (pLayoutOf tUnit)
  reserveTypeId := fun _ _ => pUnused
  globalRootPointer := fun _ _ _ => pUnused
  resolvePointer := fun _ _ => pUnused
  globalTypeId := fun _ _ => pUnused
  placeLayout := PDest.layout
  copyAllowTransmute := fun _ _ _ => pUnused
  projectFieldRead := fun _ _ _ => pUnused
  projectFieldWrite := fun _ _ _ => pUnused
  elementLayout := fun _ _ => pUnused
  offsetRead := fun _ _ _ _ _ => pUnused
  offsetWrite := fun _ _ _ _ _ => pUnused
  readImmediate := fun _ _ => pUnused
  readPlaceScalar := fun _ _ => pUnused
  writeScalar := fun _ _ _ => pUnused

private def pVarArgsStub : IntrinsicVarArgsHooks Provenance PState Unit PDest where
  getLists := fun _ => #[]
  setLists := fun st _ => st
  markDead := fun st _ _ _ => st
  reserveAllocId := fun _ => pUnused
  globalRootPointer := fun _ _ => pUnused
  resolvePointer := fun _ _ => pUnused
  destLayout := PDest.layout
  layoutOf := fun _ _ => pUnused
  typeInfo := fun _ _ => pUnused
  identicalCTypes := fun _ _ _ => pUnused
  isCVoid := fun _ _ => pUnused
  vaListFields := fun _ _ => pUnused
  isRawPointer := fun _ _ => pUnused
  projectField := fun _ _ _ => pUnused
  derefPointer := fun _ _ => pUnused
  placePointer := fun _ => .error (.unsupported "proto: unused hook")
  readPointer := fun _ _ => pUnused
  readScalar := fun _ _ => pUnused
  writePointer := fun _ _ _ => pUnused
  forceAllocation := fun _ _ => pUnused
  writeBytesPointer := fun _ _ _ _ => pUnused
  copyAllowTransmute := fun _ _ _ => pUnused

/-- The vendored math-family hooks, consulted by the dispatcher only for names
it does not intercept itself; §8 also calls `Math.evalIntrinsic` on them
directly. Only the float type facts, the immediate read and the return-place
write are live. -/
def pMathHooks : Miri.Interpreter.Math.Hooks Provenance PState Unit PDest where
  floatOps := pFloatOps
  scalarOps := pScalarOps
  readImmediate := fun _ op => pReadImmediate op
  writeImmediate := fun _ imm dest => pWriteRet imm dest
  destLayout := PDest.layout
  genericFloat := fun _ _ => pUnused
  checkCSignature := fun _ _ _ => pUnused
  derefI32 := fun _ _ => pUnused
  writeI32 := fun _ _ _ => pUnused
  hostUnary := fun _ _ _ => pUnused
  hostBinary := fun _ _ _ _ => pUnused
  hostPowi := fun _ _ _ => pUnused
  hostLgamma := fun _ _ => pUnused
  errorMode := .none
  ulpError := fun _ _ => pUnused
  maxErrorPositive := fun _ => pUnused
  relativeMagnitude := fun _ _ => pUnused
  relativeNegative := fun _ => pUnused
  snanPowNaN := fun _ => pUnused
  returnToBlock := fun _ _ => pure ()

/-- `deref_pointer`: read the pointer operand, then `pDeref` at the pointee
layout of the operand's type. -/
def pDerefPointer (op : OpTy Provenance) : RvalueM PState PDest := do
  let value ← pReadImmediate op
  let scalar ← pLift (value.imm.toScalar.mapError ScalarOps.immediateError)
  let ptr ← pLift ((scalar.toPointer lmLayout).mapError ScalarOps.scalarError)
  let pointee ← pLift (pPointeeOf op.layout.ty >>= pLayoutOf)
  fun st =>
    match pDeref st.mem ptr pointee with
    | .ok place => .ok (.mem place pointee) st
    | .error f => pFail f st

/-- The hooks of the vendored intrinsic dispatcher. Compiler facts come from
the table; `readDiscriminant` and `discriminantForVariant` are the vendored
`Discriminant` pipelines over `pDiscrHooks`; `dynamicSizeAlign` is the vendored
`DynamicLayout.sizeAndAlignOfVal`. -/
def pHooks : IntrinsicHooks Provenance PState Unit PDest where
  simdHooks := pSimdStub
  atomicHooks := pAtomicStub
  typeIdHooks := pTypeIdStub
  varArgsHooks := pVarArgsStub
  varArgsFuel := 0
  target := lmLayout
  pointerOffset := Size.ofBytes 8
  maxSizeOfVal := Size.ofBytes 0x7FFF_FFFF_FFFF_FFFF
  destLayout := PDest.layout
  layoutOf := fun _ ty => pLift (pLayoutOf ty)
  pointeeType := fun _ ty => pLift (pPointeeOf ty)
  integerKind := fun _ ty => pLift (pIntegerKind ty)
  usizeLayout := fun _ => pLift (pLayoutOf tUsize)
  isizeLayout := fun _ => pLift (pLayoutOf tIsize)
  readImmediate := fun _ op => pReadImmediate op
  evalOperand := fun _ _ => pUnused
  writeImmediate := fun _ imm dest => pWriteRet imm dest
  writePointer := fun _ _ _ => pUnused
  copyOp := fun _ _ _ => pUnused
  placeToOp := fun _ dest =>
    match dest with
    | .mem place layout => pure ⟨.indirect place, layout⟩
    | .ret _ => throw (.unsupported "proto: the return place is write-only")
  placePointer := fun _ => .error (.unsupported "proto: unused hook")
  derefPointer := fun _ op => pDerefPointer op
  immPointerToPlace := fun _ ptrImm => do
    let pointee ← pLift (pPointeeOf ptrImm.layout.ty >>= pLayoutOf)
    let (scalar, metadata) ← pLift (ptrImm.imm.toScalarAndMeta.mapError ScalarOps.immediateError)
    let ptr ← pLift ((scalar.toPointer lmLayout).mapError ScalarOps.scalarError)
    pure ⟨.indirect ⟨ptr, metadata, none⟩, pointee⟩
  dynamicSizeAlign := fun _ place => DynamicLayout.sizeAndAlignOfVal pDynHooks () 4 place
  scalarOps := pScalarOps
  floatOps := pFloatOps
  applyFloatNondeterminism := fun _ _ => pUnused
  chooseEqualFloatRight := fun _ _ _ => pUnused
  fuseMulAdd := fun _ => pUnused
  floatFastError := fun _ _ _ => pUnused
  checkAlign := fun _ _ _ => pUnused
  memCopy := fun _ _ _ _ _ => pUnused
  writeBytes := fun _ _ _ _ => pUnused
  readBytesStripProvenance := fun _ _ _ => pUnused
  allocateStack := fun _ _ => pUnused
  deallocateStack := fun _ _ => pUnused
  enforceValidity := fun _ _ => pUnused
  enforceValidityRecursively := fun _ _ => pUnused
  validatePlace := fun _ _ _ _ => pUnused
  tryAllocId := fun _ _ => pUnused
  checkSignedAccess := fun _ _ _ => pUnused
  vtableSizeAlign := fun _ _ _ => pUnused
  readDiscriminant := fun _ op => Discriminant.readDiscriminant pDiscrHooks () op
  discriminantForVariant := fun _ ty variant =>
    Discriminant.discriminantForVariant pDiscrHooks () ty variant
  variantLayout := fun _ layout variant => pLift (pVariantLayout layout variant)
  ensureMonomorphic := fun _ ty => pLift (pEnsureMonomorphic ty)
  typeNameConstant := fun _ _ _ => pUnused
  needsDrop := fun _ ty =>
    match pNeedsDrop 8 ty with
    | some answer => pure answer
    | none => throw (.unsupported "needs_drop: drop glue of the type is unknown")
  variantCount := fun _ ty => pLift (pVariantCount ty)
  callerLocationConstant := fun _ _ => pUnused
  chooseStaticKnown := fun _ => pUnused
  catchUnwind := fun _ _ _ _ _ _ => pUnused
  returnToBlock := fun _ _ => modify fun st => { st with returned := true }
  mathHooks := some pMathHooks

/-! ### Running the dispatcher -/

/-- An immediate scalar operand of type `ty` with raw bits `bits`. -/
def pScalarOp (ty : PTyId) (bits : Nat) : Except StepError (OpTy Provenance) := do
  let layout ← pLayoutOf ty
  let scalar ← (Miri.Memory.Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 bits)
    layout.layout.size).mapError ScalarOps.scalarError
  pure ⟨.immediate (.scalar scalar), layout⟩

/-- An immediate pointer operand of type `ty`. -/
def pPtrOp (ty : PTyId) (ptr : Pointer (Option Provenance)) :
    Except StepError (OpTy Provenance) := do
  let layout ← pLayoutOf ty
  let scalar ← (Miri.Memory.Scalar.fromMaybePointer lmLayout ptr).mapError ScalarOps.scalarError
  pure ⟨.immediate (.scalar scalar), layout⟩

def pObsOfError (e : StepError) (st : PState) : PObs :=
  match e with
  | .undefinedBehavior msg =>
    match st.failure with
    | some f => .memUb f
    | none => .ub msg
  | .invalidProgram msg => .invalidProgram msg
  | .unsupported msg => .unsupported msg
  | .machineStop msg => .machineStop msg
  | _ => .other

def pObsOfResult (retLayout : LocalLayout) : EStateM.Result StepError PState Bool → PObs
  | .ok false _ => .unhandled
  | .ok true st =>
    if !st.returned then .other
    else
      match st.out with
      | none => .okUnit
      | some (.scalar scalar) =>
        match scalar.toBits retLayout.layout.size with
        | .ok bits => .ok bits.toNat
        | .error _ => .other
      | some _ => .other
  | .error e st => pObsOfError e st

/-- Run unmodified vendored `Intrinsics.eval` on `name` in memory `mem` with
the return place of type `retTy`. -/
def pEvalRaw (mem : LmState) (name : String) (tys : List PTyId)
    (args : List (Except StepError (OpTy Provenance))) (retTy : PTyId)
    (ret : Option Miri.MIR.BasicBlockId) :
    Option (LocalLayout × EStateM.Result StepError PState Bool) :=
  match args.mapM id, pLayoutOf retTy with
  | .ok args, .ok layout =>
    some (layout, Intrinsics.eval pHooks () name tys.toArray args.toArray (.ret layout) ret
      { mem := mem })
  | _, _ => none

def pEvalIn (mem : LmState) (name : String) (tys : List PTyId)
    (args : List (Except StepError (OpTy Provenance))) (retTy : PTyId)
    (ret : Option Miri.MIR.BasicBlockId := some 1) : PObs :=
  match pEvalRaw mem name tys args retTy ret with
  | some (layout, result) => pObsOfResult layout result
  | none => .other

/-- Run the dispatcher in an empty memory. -/
def pEval (name : String) (tys : List PTyId)
    (args : List (Except StepError (OpTy Provenance))) (retTy : PTyId)
    (ret : Option Miri.MIR.BasicBlockId := some 1) : PObs :=
  pEvalIn (lmInit false) name tys args retTy ret

/-- The machine state the dispatcher stopped in. -/
def pEvalState (name : String) (tys : List PTyId)
    (args : List (Except StepError (OpTy Provenance))) (retTy : PTyId)
    (ret : Option Miri.MIR.BasicBlockId := some 1) : Option PState :=
  match pEvalRaw (lmInit false) name tys args retTy ret with
  | some (_, .ok _ st) | some (_, .error _ st) => some st
  | none => none

/-- An uninitialized immediate operand. -/
def pUninitOp (ty : PTyId) : Except StepError (OpTy Provenance) := do
  let layout ← pLayoutOf ty
  pure ⟨.immediate .uninit, layout⟩

/-- An immediate wide pointer `(address, metadata)` without provenance. -/
def pWideOp (ty : PTyId) (addr metadata : Nat) : Except StepError (OpTy Provenance) := do
  let layout ← pLayoutOf ty
  let a ← (Miri.Memory.Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 addr)
    (Size.ofBytes 8)).mapError ScalarOps.scalarError
  let b ← (Miri.Memory.Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 metadata)
    (Size.ofBytes 8)).mapError ScalarOps.scalarError
  pure ⟨.immediate (.scalarPair a b), layout⟩

/-! ## §1. `size_of` and `align_of` -/

/-- `size_of::<T>()` of sized types, including the zero-sized `()` and `!`. -/
theorem size_of_sized :
    pEval "size_of" [tU8] [] tUsize = .ok 1 ∧
    pEval "size_of" [tU32] [] tUsize = .ok 4 ∧
    pEval "size_of" [tUnit] [] tUsize = .ok 0 ∧
    pEval "size_of" [tNever] [] tUsize = .ok 0 ∧
    pEval "size_of" [tPadded] [] tUsize = .ok 8 ∧
    pEval "size_of" [tArrU32x4] [] tUsize = .ok 16 ∧
    pEval "size_of" [tMutPtrU32] [] tUsize = .ok 8 ∧
    pEval "size_of" [tMuU32] [] tUsize = .ok 4 ∧
    pEval "size_of" [tAlign64] [] tUsize = .ok 64 ∧
    pEval "size_of" [tAllAbsent] [] tUsize = .ok 0 ∧
    pEval "size_of" [tNeverWithByte] [] tUsize = .ok 1 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- `size_of` of an unsized type (`[u32]`, `str`, `dyn Trait`, `extern type`)
or without a type argument is not a program the interpreter runs. -/
theorem size_of_rejected :
    pEval "size_of" [tSliceU32] [] tUsize
      = .invalidProgram "size_of/align_of requires sized type" ∧
    pEval "size_of" [tStr] [] tUsize = .invalidProgram "size_of/align_of requires sized type" ∧
    pEval "size_of" [tDyn] [] tUsize = .invalidProgram "size_of/align_of requires sized type" ∧
    pEval "size_of" [tForeign] [] tUsize
      = .invalidProgram "size_of/align_of requires sized type" ∧
    pEval "size_of" [] [] tUsize = .invalidProgram "intrinsic requires type argument" := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The dispatcher answers `size_of` with whatever size the layout query
reports: a layout of `isize::MAX + 1` bytes is returned as is. The size bound
is the layout query's obligation, not the dispatcher's. -/
theorem size_of_trusts_layout_beyond_isize_max :
    pEval "size_of" [tHuge] [] tUsize = .ok (lmIsizeMax + 1) := by
  decide +kernel

/-- `align_of::<T>()`: `()` and `!` have alignment `1`; `#[repr(align(64))]`
raises it to `64`. -/
theorem align_of_sized :
    pEval "align_of" [tU8] [] tUsize = .ok 1 ∧
    pEval "align_of" [tU32] [] tUsize = .ok 4 ∧
    pEval "align_of" [tUnit] [] tUsize = .ok 1 ∧
    pEval "align_of" [tNever] [] tUsize = .ok 1 ∧
    pEval "align_of" [tPadded] [] tUsize = .ok 4 ∧
    pEval "align_of" [tMutPtrU32] [] tUsize = .ok 8 ∧
    pEval "align_of" [tAlign64] [] tUsize = .ok 64 ∧
    pEval "align_of" [tHuge] [] tUsize = .ok 1 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- `align_of` rejects unsized types and a missing type argument like
`size_of`, and rejects an alignment whose exponent does not fit `u64` (the
vendored `Align` stores the exponent, so a non-power-of-two alignment cannot
even be written down). -/
theorem align_of_rejected :
    pEval "align_of" [tSliceU32] [] tUsize
      = .invalidProgram "size_of/align_of requires sized type" ∧
    pEval "align_of" [tStr] [] tUsize = .invalidProgram "size_of/align_of requires sized type" ∧
    pEval "align_of" [tDyn] [] tUsize = .invalidProgram "size_of/align_of requires sized type" ∧
    pEval "align_of" [tForeign] [] tUsize
      = .invalidProgram "size_of/align_of requires sized type" ∧
    pEval "align_of" [] [] tUsize = .invalidProgram "intrinsic requires type argument" ∧
    (pEval "align_of" [tBadAlign] [] tUsize).isInvalid = true ∧
    pEval "size_of" [tBadAlign] [] tUsize = .ok 1 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The unsized types `size_of` rejects are measured by `size_of_val` /
`align_of_val` through vendored `DynamicLayout.sizeAndAlignOfVal`: a slice of
three `u32`, a `str` of five bytes; `extern type` has no known layout and
`dyn Trait` needs its vtable. -/
theorem size_of_val_measures_unsized :
    pEval "size_of_val" [tSliceU32] [pWideOp (tRefOf tSliceU32) 4096 3] tUsize = .ok 12 ∧
    pEval "align_of_val" [tSliceU32] [pWideOp (tRefOf tSliceU32) 4096 3] tUsize = .ok 4 ∧
    pEval "size_of_val" [tStr] [pWideOp (tRefOf tStr) 4096 5] tUsize = .ok 5 ∧
    pEval "size_of_val" [tForeign] [pScalarOp (tRefOf tForeign) 4096] tUsize
      = .unsupported "extern type does not have known layout" ∧
    (pEval "size_of_val" [tDyn] [pWideOp (tRefOf tDyn) 4096 8192] tUsize).isUnsupported
      = true := by
  repeat' apply And.intro
  all_goals decide +kernel

/-! ## §2. `offset_of`

`core::intrinsics::offset_of::<T>(variant: u32, field: u32) -> usize` takes two
runtime `u32` operands and resolves one `(variant, field)` hop: the variant
layout, then `FieldsShape::offset`. (MIR `NullOp::OffsetOf` carried a whole
path of hops instead.) -/

def pOffsetOf (ty : PTyId) (variant field : Nat) : PObs :=
  pEval "offset_of" [ty] [pScalarOp tU32 variant, pScalarOp tU32 field] tUsize

/-- Field offsets: the padded `#[repr(C)] struct Padded(u8, u32)`, the
default-order `(u8, Guarded)` (`[0, 4]`), the genuinely reordered
`(u8, Guarded, u8)` (`[4, 0, 5]`), a zero-sized field, union fields (all at
offset `0`), array elements, the payload of variant `1` of `Option<u32>`,
`NeverWithByte::B` (`[0, 1]`), and pruned uninhabited variants
(`Option<!>::Some.0`, `AllAbsent::B.{0,1}`, `NeverWithByte::A.0`), for which
pinned rustc `ty_and_layout_for_variant` reconstitutes
`LayoutData::uninhabited_variant` with offset `0`. -/
theorem offset_of_fields :
    pOffsetOf tPadded 0 0 = .ok 0 ∧
    pOffsetOf tPadded 0 1 = .ok 4 ∧
    pOffsetOf tTupU8Guarded 0 0 = .ok 0 ∧
    pOffsetOf tTupU8Guarded 0 1 = .ok 4 ∧
    pOffsetOf tReorderedTup 0 0 = .ok 4 ∧
    pOffsetOf tReorderedTup 0 1 = .ok 0 ∧
    pOffsetOf tReorderedTup 0 2 = .ok 5 ∧
    pOffsetOf tTupUnitU8 0 0 = .ok 0 ∧
    pOffsetOf tTupUnitU8 0 1 = .ok 0 ∧
    pOffsetOf tMuU32 0 0 = .ok 0 ∧
    pOffsetOf tMuU32 0 1 = .ok 0 ∧
    pOffsetOf tArrU32x4 0 0 = .ok 0 ∧
    pOffsetOf tArrU32x4 0 2 = .ok 8 ∧
    pOffsetOf tOptU32 1 0 = .ok 4 ∧
    pOffsetOf tResNzNz 0 0 = .ok 1 ∧
    pOffsetOf tResNzNz 1 0 = .ok 1 ∧
    pOffsetOf tOptNever 1 0 = .ok 0 ∧
    pOffsetOf tAllAbsent 0 0 = .ok 0 ∧
    pOffsetOf tAllAbsent 1 0 = .ok 0 ∧
    pOffsetOf tAllAbsent 1 1 = .ok 0 ∧
    pOffsetOf tNeverWithByte 0 0 = .ok 0 ∧
    pOffsetOf tNeverWithByte 1 0 = .ok 0 ∧
    pOffsetOf tNeverWithByte 1 1 = .ok 1 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Out-of-range field or variant indices, a missing type argument, missing
operands and a non-`u32` operand are rejected as ill-formed programs; reading
an uninitialized operand is caught by vendored `MemoryOperand.readImmediate`
as `InvalidUninitBytes` undefined behavior. -/
theorem offset_of_rejected :
    (pOffsetOf tPadded 0 2).isInvalid = true ∧
    (pOffsetOf tPadded 1 0).isInvalid = true ∧
    (pOffsetOf tMuU32 0 2).isInvalid = true ∧
    (pOffsetOf tOptU32 0 0).isInvalid = true ∧
    (pOffsetOf tOptU32 2 0).isInvalid = true ∧
    (pOffsetOf tOptNever 1 1).isInvalid = true ∧
    (pOffsetOf tOptNever 2 0).isInvalid = true ∧
    (pOffsetOf tAllAbsent 1 2).isInvalid = true ∧
    (pOffsetOf tAllAbsent 2 0).isInvalid = true ∧
    (pOffsetOf tU32 0 0).isInvalid = true ∧
    (pOffsetOf tEmpty 0 0).isInvalid = true ∧
    pEval "offset_of" [] [pScalarOp tU32 0, pScalarOp tU32 0] tUsize
      = .invalidProgram "intrinsic requires type argument" ∧
    pEval "offset_of" [tPadded] [] tUsize
      = .invalidProgram "intrinsic argument count mismatch" ∧
    pEval "offset_of" [tPadded] [pScalarOp tU32 0] tUsize
      = .invalidProgram "intrinsic argument count mismatch" ∧
    pEval "offset_of" [tPadded] [pUninitOp tU32, pScalarOp tU32 0] tUsize
      = .memUb (.allocation (.invalidUninitBytes none)) ∧
    (pEval "offset_of" [tPadded] [pScalarOp tU64 0, pScalarOp tU32 0] tUsize).isInvalid
      = true := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The operands are read before the type argument: with neither present the
missing operand is reported. -/
theorem offset_of_reads_operands_first :
    pEval "offset_of" [] [] tUsize = .invalidProgram "intrinsic argument count mismatch" := by
  decide +kernel

/-! ## §3. `variant_count`

The library documents the result for a non-enum as unspecified; rustc returns
the number of variants of any ADT (one for a struct or union) and `0` for
every other type. Uninhabited variants are counted. -/

theorem variant_count_table :
    pEval "variant_count" [tEmpty] [] tUsize = .ok 0 ∧
    pEval "variant_count" [tOne] [] tUsize = .ok 1 ∧
    pEval "variant_count" [tOptU32] [] tUsize = .ok 2 ∧
    pEval "variant_count" [tOrdering] [] tUsize = .ok 3 ∧
    pEval "variant_count" [tPatOrdering] [] tUsize = .ok 3 ∧
    pEval "variant_count" [tOptNever] [] tUsize = .ok 2 ∧
    pEval "variant_count" [tAllAbsent] [] tUsize = .ok 2 ∧
    pEval "variant_count" [tPartialEmpty] [] tUsize = .ok 2 ∧
    pEval "variant_count" [tPresentNever] [] tUsize = .ok 2 ∧
    pEval "variant_count" [tBoxU32] [] tUsize = .ok 1 ∧
    pEval "variant_count" [tOptBoxU32] [] tUsize = .ok 2 ∧
    pEval "variant_count" [tPlain] [] tUsize = .ok 1 ∧
    pEval "variant_count" [tMuU32] [] tUsize = .ok 1 ∧
    pEval "variant_count" [tU32] [] tUsize = .ok 0 ∧
    pEval "variant_count" [tNzU8Inner] [] tUsize = .ok 0 ∧
    pEval "variant_count" [tUnit] [] tUsize = .ok 0 ∧
    pEval "variant_count" [tNever] [] tUsize = .ok 0 ∧
    pEval "variant_count" [tArrU32x4] [] tUsize = .ok 0 ∧
    pEval "variant_count" [tRefU32] [] tUsize = .ok 0 := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem variant_count_rejected :
    pEval "variant_count" [] [] tUsize = .invalidProgram "intrinsic requires type argument" ∧
    pEval "variant_count" [tParam] [] tUsize = .invalidProgram "TooGeneric" := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- The count is a fact about the declaration, not the layout: `Option<!>` has
two variants but a single-variant layout (its `Some` is uninhabited), exactly
like the one-variant `enum One { A }` and the struct `Plain`. A variant count
read off the layout would answer `1` for all three. -/
theorem variant_count_is_not_layout_derivable :
    [tOptNever, tOne, tPlain].all (fun ty =>
      match pFind ty with
      | some ⟨_, _, { variants := .Single _, .. }⟩ => true
      | _ => false) = true ∧
    pEval "variant_count" [tOptNever] [] tUsize = .ok 2 ∧
    pEval "variant_count" [tOne] [] tUsize = .ok 1 ∧
    pEval "variant_count" [tPlain] [] tUsize = .ok 1 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- For an enum with a multi-variant layout the two coincide: the dispatcher
result equals the number of per-variant layout records. -/
theorem variant_count_matches_layout :
    [tOptU32, tOrdering, tNeg16, tEnumGuarded, tOptNzU8, tOptBool, tOptRefU32, tNonZeroEnum,
      tResNzNz, tTag64].all (fun ty =>
        match pFind ty with
        | some ⟨_, _, { variants := .Multiple _ _ _ variants, .. }⟩ =>
          pEval "variant_count" [ty] [] tUsize == .ok variants.size
        | _ => false) = true := by
  decide +kernel

/-! ## §4. `needs_drop` -/

/-- Types without drop glue: scalars, `()`, `!`, references, function
pointers; raw pointers to a type that implements `Drop` or has unknown drop
glue; `MaybeUninit<Guarded>`, `MaybeUninit<OpaqueAdt>` and
`ManuallyDrop<Guarded>`; zero-length arrays `[Guarded; 0]` and `[OpaqueAdt; 0]`;
`PhantomData<Guarded>`; `str`, `extern type`, pattern types of non-drop bases,
and slices of scalars. -/
theorem needs_drop_false :
    [tU8, tU32, tBool, tChar, tF32, tUnit, tNever, tRefU32, tRefMutU32, tRefNever,
      tConstPtrNever, tFnPtr, tConstPtrGuarded, tMutPtrGuarded, tMutPtrOpaque, tRefGuarded,
      tRefMutGuarded, tMuGuarded, tMuOpaque, tManuallyDropGuarded, tArrGuardedx0, tArrOpaque0,
      tPhantomGuarded, tStr, tForeign, tSliceU32, tOptU32, tPlain, tPatOrdering].all
      (fun ty => pEval "needs_drop" [ty] [] tBool == .ok 0) = true := by
  decide +kernel

/-- Types with drop glue: `Guarded` itself, a tuple (even paired with an
opaque ADT, since drop glue is existential), non-empty array or enum containing
`Guarded`, `Box<T>` (unconditional `Drop`, even for `Box<u32>`, `Box<()>`, and
`Box<!>`), `Option<Box<u32>>`, and `dyn Trait`. -/
theorem needs_drop_true :
    [tGuarded, tTupU8Guarded, tReorderedTup, tTupGuardedOpaque, tArrGuardedx2, tEnumGuarded,
      tBoxU32, tBoxUnit, tBoxAlign64Zst, tBoxNever, tOptBoxU32, tDyn].all
      (fun ty => pEval "needs_drop" [ty] [] tBool == .ok 1) = true := by
  decide +kernel

/-- `needs_drop` requires a monomorphic type (checked before the drop-glue
query), and any ADT or non-empty aggregate whose drop-glue facts are missing
fails closed to `.unsupported` rather than defaulting to `false`. -/
theorem needs_drop_rejected :
    pEval "needs_drop" [] [] tBool = .invalidProgram "intrinsic requires type argument" ∧
    pEval "needs_drop" [tParam] [] tBool = .invalidProgram "TooGeneric" ∧
    pEval "needs_drop" [tOpaqueAdt] [] tBool
      = .unsupported "needs_drop: drop glue of the type is unknown" ∧
    pEval "needs_drop" [tTupU8Opaque] [] tBool
      = .unsupported "needs_drop: drop glue of the type is unknown" ∧
    pEval "needs_drop" [tArrOpaque2] [] tBool
      = .unsupported "needs_drop: drop glue of the type is unknown" ∧
    pEval "needs_drop" [tEnumOpaque] [] tBool
      = .unsupported "needs_drop: drop glue of the type is unknown" ∧
    pNeedsDrop 8 tOpaqueAdt = none ∧
    pNeedsDrop 8 tTupU8Opaque = none ∧
    pNeedsDrop 8 tArrOpaque2 = none ∧
    pNeedsDrop 8 tEnumOpaque = none ∧
    pNeedsDrop 8 tParam = none := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The structural rule on its own: a `Drop` impl forces `true` (and dominates
unknown siblings in an aggregate); a union, `ManuallyDrop`, raw pointer, or
zero-length array forces `false` even around an opaque ADT. -/
theorem needs_drop_rule :
    pNeedsDrop 8 tGuarded = some true ∧
    pNeedsDrop 8 tTupGuardedOpaque = some true ∧
    pNeedsDrop 8 tMuGuarded = some false ∧
    pNeedsDrop 8 tMuOpaque = some false ∧
    pNeedsDrop 8 tManuallyDropGuarded = some false ∧
    pNeedsDrop 8 tArrGuardedx0 = some false ∧
    pNeedsDrop 8 tArrOpaque0 = some false ∧
    pNeedsDrop 8 tArrGuardedx2 = some true ∧
    pNeedsDrop 8 tMutPtrGuarded = some false ∧
    pNeedsDrop 8 tMutPtrOpaque = some false ∧
    pNeedsDrop 8 tPhantomGuarded = some false := by
  repeat' apply And.intro
  all_goals decide +kernel

/-! ## §5. `discriminant_value`

The dispatcher dereferences the `&T` operand, reads the variant with vendored
`Discriminant.readDiscriminant` and converts it with vendored
`Discriminant.discriminantForVariant`. The tag is read from vendored memory;
every fixture runs both without a borrow tracker (`tb = false`) and with Tree
Borrows (`tb = true`). -/

/-- `ptr` advanced by `n` bytes. -/
def pOff (ptr : Pointer (Option Provenance)) (n : Nat) : Pointer (Option Provenance) :=
  { ptr with offset := Size.ofBytes (ptr.offset.bytes + UInt64.ofNat n) }

/-- Allocate `size` bytes aligned to `align` and initialize the listed
`(offset, size, bits)` ranges; all other bytes stay uninitialized. -/
def pAlloc (st : LmState) (size align : Nat) (stores : List (Nat × Nat × Nat)) :
    Except LmFailure (Pointer (Option Provenance) × LmState) := do
  let (ptr, st) ← lmAllocate st size align
  let st ← stores.foldlM
    (fun st (s : Nat × Nat × Nat) => lmStore st (pOff ptr s.1) (UInt64.ofNat s.2.1) s.2.2) st
  pure (ptr, st)

/-- `discriminant_value::<ty>(ptr)` in memory `st`. -/
def pDiscrIn (st : LmState) (ty : PTyId) (ptr : Pointer (Option Provenance)) : PObs :=
  match pDiscrLayout ty with
  | .ok discr => pEvalIn st "discriminant_value" [ty] [pPtrOp (tRefOf ty) ptr] discr.ty
  | .error _ => .other

inductive PDiscrCase where
  /-- A `ty` stored in a fresh allocation with the listed bytes initialized. -/
  | bytes (ty : PTyId) (size align : Nat) (stores : List (Nat × Nat × Nat))
  /-- A null `&ty`. -/
  | null (ty : PTyId)
  /-- `&Option<u32>` into a deallocated allocation. -/
  | useAfterFree
  /-- `&Option<u32>` at an address that is `1` modulo `4`. -/
  | misaligned
  /-- `&Option<u32>` one past the end of its allocation. -/
  | pastEnd
  /-- `Option<&u32>` holding `Some` of a live pointer with provenance. -/
  | ptrSome
  /-- `#[repr(u64)] enum Tag64` whose tag bytes hold a pointer with provenance. -/
  | ptrInIntTag
  /-- `&mut Ordering` whose referent the parent pointer wrote to afterwards. -/
  | tbMutThenParentWrite
  /-- `&Ordering` read while nothing else touched the referent. -/
  | tbShared
  /-- `&Ordering` whose referent the parent pointer wrote to afterwards. -/
  | tbSharedThenParentWrite

def pDiscrScenario (tb : Bool) : PDiscrCase → Except LmFailure PObs
  | .bytes ty size align stores => do
    let (ptr, st) ← pAlloc (lmInit tb) size align stores
    pure (pDiscrIn st ty ptr)
  | .null ty => pure (pDiscrIn (lmInit tb) ty ⟨Size.ZERO, none⟩)
  | .useAfterFree => do
    let (ptr, st) ← pAlloc (lmInit tb) 8 4 [(0, 4, 1), (4, 4, 9)]
    let st ← lmDeallocate st ptr 8 4
    pure (pDiscrIn st tOptU32 ptr)
  | .misaligned => do
    let (ptr, st) ← pAlloc (lmInit tb) 16 4 [(1, 1, 1), (2, 1, 0), (3, 1, 0), (4, 1, 0)]
    pure (pDiscrIn st tOptU32 (pOff ptr 1))
  | .pastEnd => do
    let (ptr, st) ← pAlloc (lmInit tb) 8 4 [(0, 4, 1), (4, 4, 9)]
    pure (pDiscrIn st tOptU32 (pOff ptr 8))
  | .ptrSome => do
    let (target, st) ← pAlloc (lmInit tb) 4 4 [(0, 4, 5)]
    let (slot, st) ← lmAllocate st 8 8
    let st ← LeanMiriSpec.Stage1ExtraIntrinsicsLM.lmS1StorePtr st slot target
    pure (pDiscrIn st tOptRefU32 slot)
  | .ptrInIntTag => do
    let (target, st) ← pAlloc (lmInit tb) 4 4 [(0, 4, 5)]
    let (slot, st) ← lmAllocate st 8 8
    let st ← LeanMiriSpec.Stage1ExtraIntrinsicsLM.lmS1StorePtr st slot target
    pure (pDiscrIn st tTag64 slot)
  | .tbMutThenParentWrite => do
    let (ptr, st) ← pAlloc (lmInit tb) 1 1 [(0, 1, 255)]
    let (child, st) ← lmRetag st ptr .reference lmFrozenFacts .Mutable .Default true
    let st ← lmStore st ptr 1 0
    pure (pDiscrIn st tOrdering child)
  | .tbShared => do
    let (ptr, st) ← pAlloc (lmInit tb) 1 1 [(0, 1, 255)]
    let (child, st) ← lmRetag st ptr .reference lmFrozenFacts .Shared .Default true
    pure (pDiscrIn st tOrdering child)
  | .tbSharedThenParentWrite => do
    let (ptr, st) ← pAlloc (lmInit tb) 1 1 [(0, 1, 255)]
    let (child, st) ← lmRetag st ptr .reference lmFrozenFacts .Shared .Default true
    let st ← lmStore st ptr 1 1
    pure (pDiscrIn st tOrdering child)

/-- The dispatcher's observation of a fixture; a fixture whose own setup fails
is `.other`. -/
def pDiscrObs (tb : Bool) (c : PDiscrCase) : PObs :=
  match pDiscrScenario tb c with
  | .ok obs => obs
  | .error _ => .other

/-! ### Kernel-evaluable twins

The vendored memory uses source `while` loops and a hash index, which the
kernel does not unfold. `unroll_loops` (from `LeanMiriSpec`) derives, for each
definition below, a twin in which those are unrolled, with a kernel-checked
proof `T.eq_src` that the twin equals the original. Statements are about the
originals; the twins only tell the kernel how to evaluate them. -/

unroll_loops getGlobalAllocU := Miri.Memory.MemoryLifecycle.getGlobalAlloc fuel 0 with findGlobalU
unroll_loops getAllocRawU := Miri.Memory.MemoryLifecycle.getAllocRaw fuel 0 with getGlobalAllocU
unroll_loops getPtrAllocationU := Miri.Memory.AllocationAccess.getPtrAllocation fuel 0
  with getAllocRawU
unroll_loops getPtrAllocU := Miri.Memory.AllocationAccess.getPtrAlloc fuel 0 with getPtrAllocationU
unroll_loops getPlaceAllocU := Miri.Interpreter.getPlaceAlloc fuel 0 with getPtrAllocU
unroll_loops readImmediateFromMplaceRawU := Miri.Interpreter.readImmediateFromMplaceRaw fuel 0
  with getPlaceAllocU
unroll_loops readImmediateRawU := Miri.Interpreter.readImmediateRaw fuel 0
  with readImmediateFromMplaceRawU
unroll_loops readImmediateU := Miri.Interpreter.readImmediate fuel 0 with readImmediateRawU
unroll_loops pAccessHooksU := pAccessHooks fuel 0 with performBorrowAccessRangeU
unroll_loops pReadImmediateU := pReadImmediate fuel 0 with readImmediateU, pAccessHooksU
unroll_loops pDerefU := pDeref fuel 0 with getAllocInfoU
unroll_loops pDerefPointerU := pDerefPointer fuel 0 with pReadImmediateU, pDerefU
unroll_loops pDiscrHooksOfU := pDiscrHooksOf fuel 0 with pReadImmediateU
unroll_loops pDiscrHooksU := pDiscrHooks fuel 0 with pDiscrHooksOfU
unroll_loops pHooksU := pHooks fuel 0 with pReadImmediateU, pDerefPointerU, pDiscrHooksU
unroll_loops pEvalRawU := pEvalRaw fuel 0 with pHooksU
unroll_loops pEvalInU := pEvalIn fuel 0 with pEvalRawU
unroll_loops pAllocU := pAlloc fuel 0 with lmAllocateU, lmStoreU
unroll_loops pDiscrInU := pDiscrIn fuel 0 with pEvalInU
unroll_loops pDiscrScenarioU := pDiscrScenario fuel 0
  with pAllocU, pDiscrInU, lmAllocateU, lmStoreU, lmRetagU, lmDeallocateU,
    LeanMiriSpec.Stage1ExtraIntrinsicsLM.lmS1StorePtrU
unroll_loops pDiscrObsU := pDiscrObs fuel 0 with pDiscrScenarioU

/-- Direct probe of vendored `Miri.Interpreter.readImmediate` on a `ScalarPair`
memory place (`Padded(u8, u32)` with fields at offsets `0` and `4` and
uninitialized padding at bytes `1..3`): returns both scalar components without
touching the uninitialized padding. -/
def pReadPaddedPair : Option (Nat × Nat) :=
  match pAlloc (lmInit false) 8 4 [(0, 1, 0x2A), (4, 4, 0x12345678)], pLayoutOf tPadded with
  | .ok (ptr, mem), .ok layout =>
    match pReadImmediate ⟨.indirect ⟨ptr, .none, none⟩, layout⟩ { mem := mem } with
    | .ok ⟨.scalarPair a b, _⟩ _ =>
      match a.toBits (pSz 1), b.toBits (pSz 4) with
      | .ok ba, .ok bb => some (ba.toNat, bb.toNat)
      | _, _ => none
    | _ => none
  | _, _ => none

unroll_loops pReadPaddedPairU := pReadPaddedPair fuel 0 with pAllocU, pReadImmediateU

theorem vendored_read_immediate_reads_scalar_pair_skipping_padding :
    pReadPaddedPair = some (0x2A, 0x12345678) := by
  rw [pReadPaddedPairU.eq_src]
  decide +kernel

/-- One byte read through a retagged child of a fresh allocation, two ways on
the same state: by `lmLoad` of `LeanMiriSpec.HeapAllocAndWidePtrLM` (vendored
`getPtrAccess`, the vendored machine hook `MachineMemoryHooks.beforeMemoryRead`,
`Allocation.readScalar`) and by `pReadImmediate` (vendored `readImmediate`
with `pAccessHooks`). The result is whether the two agree (the same value, or
the same typed failure) and whether the read succeeded. -/
def pReadTwoWays (tb mutable parentWrite : Bool) : Option (Bool × Bool) :=
  let setup : Except LmFailure (Pointer (Option Provenance) × LmState) := do
    let (ptr, st) ← pAlloc (lmInit tb) 1 1 [(0, 1, 255)]
    let (child, st) ← lmRetag st ptr .reference lmFrozenFacts
      (if mutable then .Mutable else .Shared) .Default true
    let st ← if parentWrite then lmStore st ptr 1 0 else pure st
    pure (child, st)
  match setup, pLayoutOf tU8 with
  | .ok (child, st), .ok layout =>
    match lmLoad st child 1,
      pReadImmediate ⟨.indirect ⟨child, .none, none⟩, layout⟩ { mem := st } with
    | .ok (bits, _), .ok ⟨.scalar scalar, _⟩ _ =>
      match scalar.toBits (pSz 1) with
      | .ok read => some (read.toNat == bits, true)
      | .error _ => none
    | .error f, .error _ after => some (after.failure == some f, false)
    | _, _ => some (false, false)
  | _, _ => none

unroll_loops pReadTwoWaysU := pReadTwoWays fuel 0
  with pAllocU, lmRetagU, lmStoreU, lmLoadU, pReadImmediateU

/-- The Tree Borrows read hook that `pAccessHooks` gives to vendored
`getPtrAlloc` behaves like the vendored machine hook
`MachineMemoryHooks.beforeMemoryRead` on every combination of borrow tracker,
child kind and intervening parent write: the same value is read, or the same
typed failure is recorded. The read fails exactly when Tree Borrows is on and
the parent wrote after the retag. -/
theorem read_hook_agrees_with_the_vendored_machine_hook :
    [false, true].all (fun tb => [false, true].all (fun mutable =>
      [false, true].all (fun parentWrite =>
        pReadTwoWays tb mutable parentWrite == some (true, !(tb && parentWrite))))) = true := by
  rw [pReadTwoWaysU.eq_src]
  decide +kernel

/-- Close a goal about `pDiscrObs` by kernel evaluation of its twin. -/
local macro "discr_decide" : tactic => `(tactic| (rw [pDiscrObsU.eq_src]; decide +kernel))

/-- A property of both borrow-tracker modes. -/
def pBothModes (p : Bool → Bool) : Bool := p false && p true

/-- C-like enums with signed, negative and non-contiguous discriminants. The
result is the declared discriminant at the discriminant type's width, not the
variant index: `Ordering::Less` is `-1i8` (`255`), `Neg16::A` is `-2i16`
(`65534`), `Neg16::B` is `300`. -/
theorem discriminant_c_like :
    pBothModes (fun tb =>
      pDiscrObs tb (.bytes tOrdering 1 1 [(0, 1, 255)]) == .ok 255 &&
      pDiscrObs tb (.bytes tOrdering 1 1 [(0, 1, 0)]) == .ok 0 &&
      pDiscrObs tb (.bytes tOrdering 1 1 [(0, 1, 1)]) == .ok 1 &&
      pDiscrObs tb (.bytes tNeg16 2 2 [(0, 2, 65534)]) == .ok 65534 &&
      pDiscrObs tb (.bytes tNeg16 2 2 [(0, 2, 300)]) == .ok 300 &&
      pDiscrObs tb (.bytes tNeg16 2 2 [(0, 2, 7)]) == .ok 7 &&
      pDiscrObs tb (.bytes tNonZeroEnum 1 1 [(0, 1, 1)]) == .ok 1 &&
      pDiscrObs tb (.bytes tNonZeroEnum 1 1 [(0, 1, 2)]) == .ok 2) = true := by
  discr_decide

/-- Niche-encoded enums: `Option<NonZero<u8>>` (niche `0`), `Option<bool>`
(niche `2`), and the pointer niche of `Option<&u32>` read on the machine, both
for a null (`None`) and for a live pointer with provenance or a bare non-zero
address (`Some`; the reference is not validated by the read). -/
theorem discriminant_niche :
    pBothModes (fun tb =>
      pDiscrObs tb (.bytes tOptNzU8 1 1 [(0, 1, 0)]) == .ok 0 &&
      pDiscrObs tb (.bytes tOptNzU8 1 1 [(0, 1, 7)]) == .ok 1 &&
      pDiscrObs tb (.bytes tOptBool 1 1 [(0, 1, 2)]) == .ok 0 &&
      pDiscrObs tb (.bytes tOptBool 1 1 [(0, 1, 0)]) == .ok 1 &&
      pDiscrObs tb (.bytes tOptBool 1 1 [(0, 1, 1)]) == .ok 1 &&
      pDiscrObs tb (.bytes tOptRefU32 8 8 [(0, 8, 0)]) == .ok 0 &&
      pDiscrObs tb (.bytes tOptRefU32 8 8 [(0, 8, 4096)]) == .ok 1 &&
      pDiscrObs tb .ptrSome == .ok 1) = true := by
  discr_decide

/-- Only the tag is read, wherever it is: at offset `0` (`Option<u32>`), in
the niche byte at offset `4` of `Option<(u32, NonZero<u8>)>`, and at offset `4`
of the synthetic `tTagAt4` layout. An uninitialized payload still yields the
discriminant, and an initialized payload does not rescue an uninitialized tag
(`AllocError.invalidUninitBytes`). -/
theorem discriminant_reads_only_the_tag :
    pBothModes (fun tb =>
      pDiscrObs tb (.bytes tOptU32 8 4 [(0, 4, 1)]) == .ok 1 &&
      pDiscrObs tb (.bytes tOptU32 8 4 [(0, 4, 0)]) == .ok 0 &&
      (match pDiscrObs tb (.bytes tOptU32 8 4 [(4, 4, 77)]) with
       | .memUb (.allocation (.invalidUninitBytes _)) => true
       | _ => false) &&
      pDiscrObs tb (.bytes tOptTupU32Nz 8 4 [(4, 1, 7)]) == .ok 1 &&
      pDiscrObs tb (.bytes tOptTupU32Nz 8 4 [(4, 1, 0)]) == .ok 0 &&
      pDiscrObs tb (.bytes tOptTupU32Nz 8 4 [(0, 4, 0xDEADBEEF), (4, 1, 0)]) == .ok 0 &&
      (match pDiscrObs tb (.bytes tOptTupU32Nz 8 4 [(0, 4, 1)]) with
       | .memUb (.allocation (.invalidUninitBytes _)) => true
       | _ => false) &&
      pDiscrObs tb (.bytes tTagAt4 8 4 [(4, 4, 1)]) == .ok 1 &&
      pDiscrObs tb (.bytes tTagAt4 8 4 [(0, 4, 0xDEADBEEF), (4, 4, 0)]) == .ok 0 &&
      (match pDiscrObs tb (.bytes tTagAt4 8 4 [(0, 4, 1)]) with
       | .memUb (.allocation (.invalidUninitBytes _)) => true
       | _ => false)) = true := by
  discr_decide

/-- A type without discriminants has discriminant `0` (of type `u8`), and
nothing is read through the reference: even a null `&u32` yields `0`. An enum
with a single-variant layout (`One`, `Option<!>`) is not read either. The
validity of the reference itself is not this intrinsic's business. -/
theorem discriminant_non_enum :
    pBothModes (fun tb =>
      pDiscrObs tb (.bytes tU32 4 4 [(0, 4, 77)]) == .ok 0 &&
      pDiscrObs tb (.bytes tPlain 4 4 []) == .ok 0 &&
      pDiscrObs tb (.bytes tUnit 1 1 []) == .ok 0 &&
      pDiscrObs tb (.bytes tOne 1 1 []) == .ok 0 &&
      pDiscrObs tb (.null tU32) == .ok 0 &&
      pDiscrObs tb (.null tPlain) == .ok 0 &&
      pDiscrObs tb (.null tOne) == .ok 0 &&
      pDiscrObs tb (.null tOptNever) == .ok 0) = true := by
  discr_decide

/-- Invalid pointers to a multi-variant enum, each with the typed failure of
the vendored memory primitive that rejected the tag read. -/
theorem discriminant_invalid_pointer :
    pBothModes (fun tb =>
      pDiscrObs tb (.null tOptU32)
        == .memUb (.access (.danglingIntegerPointer 0 4 .memoryAccess)) &&
      pDiscrObs tb .useAfterFree
        == .memUb (.access (.allocationLookup (.deadAllocation ⟨1, by decide⟩))) &&
      pDiscrObs tb .misaligned == .memUb (.access (.alignmentCheckFailed ⟨⟨0⟩, ⟨2⟩⟩)) &&
      (pDiscrObs tb .pastEnd).isUb &&
      (pDiscrObs tb (.bytes tOptU32 2 4 [(0, 2, 1)])).isUb) = true := by
  discr_decide

/-- The three uninhabited branches of `Discriminant.readDiscriminant`:
`Variants::Empty` (`Empty`, `!`) reports `UninhabitedEnumVariantRead(None)`; an
uninhabited `Variants::Single` (`ZstWrapper(!)`, `ZstUninhabited((), !)`)
reports `UninhabitedEnumVariantRead(0)`; and the uninhabited variant of a
multi-variant layout reports `UninhabitedEnumVariantRead(1)` while the
inhabited variant `0` is read normally. The last needs a tag that is in the
valid range and selects an uninhabited variant, which rustc lays out only
under `repr(C)` (`#[repr(C, u8)] PartialEmpty`); see `discriminant_invalid_tag`
for the default representation. -/
theorem discriminant_uninhabited :
    pBothModes (fun tb =>
      pDiscrObs tb (.bytes tEmpty 1 1 []) == .ub "UninhabitedEnumVariantRead(None)" &&
      pDiscrObs tb (.bytes tNever 1 1 []) == .ub "UninhabitedEnumVariantRead(None)" &&
      pDiscrObs tb (.null tEmpty) == .ub "UninhabitedEnumVariantRead(None)" &&
      pDiscrObs tb (.bytes tZstWrapper 1 1 []) == .ub "UninhabitedEnumVariantRead(0)" &&
      pDiscrObs tb (.bytes tZstUninhabited 1 1 []) == .ub "UninhabitedEnumVariantRead(0)" &&
      pDiscrObs tb (.bytes tAllAbsent 1 1 []) == .ub "UninhabitedEnumVariantRead(None)" &&
      pDiscrObs tb (.bytes tNeverWithByte 1 1 [(0, 1, 7)]) == .ub "UninhabitedEnumVariantRead(1)" &&
      pDiscrObs tb (.bytes tPartialEmpty 2 1 [(0, 1, 0)]) == .ok 0 &&
      pDiscrObs tb (.bytes tPartialEmpty 2 1 [(0, 1, 1)])
        == .ub "UninhabitedEnumVariantRead(1)") = true := by
  discr_decide

/-- Invalid tags: outside the tag's valid range, inside it but not a declared
discriminant, uninitialized (pinned to `AllocError.invalidUninitBytes`), and a
pointer stored in an integer tag (on the machine its address is read as the
integer). The tag of an uninhabited variant that a default-representation
enum keeps (`PresentNever::B`, tag `1`) is outside the valid range `0..=0`:
it is an invalid tag, not an uninhabited-variant read. -/
theorem discriminant_invalid_tag :
    pBothModes (fun tb =>
      pDiscrObs tb (.bytes tOrdering 1 1 [(0, 1, 2)]) == .ub "InvalidTag(outside valid range)" &&
      pDiscrObs tb (.bytes tNonZeroEnum 1 1 [(0, 1, 0)])
        == .ub "InvalidTag(outside valid range)" &&
      pDiscrObs tb (.bytes tNeg16 2 2 [(0, 2, 1000)]) == .ub "InvalidTag(outside valid range)" &&
      pDiscrObs tb (.bytes tNeg16 2 2 [(0, 2, 5)])
        == .ub "InvalidTag(no declared discriminant)" &&
      pDiscrObs tb (.bytes tOptBool 1 1 [(0, 1, 3)]) == .ub "InvalidTag(outside valid range)" &&
      pDiscrObs tb (.bytes tPresentNever 8 4 [(0, 1, 0), (1, 1, 9)]) == .ok 0 &&
      pDiscrObs tb (.bytes tPresentNever 8 4 [(0, 1, 1), (4, 4, 9)])
        == .ub "InvalidTag(outside valid range)" &&
      (match pDiscrObs tb (.bytes tOrdering 1 1 []) with
       | .memUb (.allocation (.invalidUninitBytes _)) => true
       | _ => false) &&
      pDiscrObs tb .ptrInIntTag == .ub "InvalidTag(outside valid range)") = true := by
  discr_decide

/-- Tree Borrows makes the read mode-sensitive. After the parent pointer
writes to the referent, a `&mut Ordering` or `&Ordering` derived earlier is
disabled: reading the discriminant through it is undefined behavior under Tree
Borrows and an ordinary read (of the value the parent wrote) without a borrow
tracker. An undisturbed `&Ordering` reads `Less` in both modes. -/
theorem discriminant_tree_borrows :
    pDiscrObs false .tbMutThenParentWrite = .ok 0 ∧
    (pDiscrObs true .tbMutThenParentWrite).isUb = true ∧
    pDiscrObs false .tbSharedThenParentWrite = .ok 1 ∧
    (pDiscrObs true .tbSharedThenParentWrite).isUb = true ∧
    pDiscrObs false .tbShared = .ok 255 ∧
    pDiscrObs true .tbShared = .ok 255 := by
  repeat' apply And.intro
  all_goals discr_decide

/-- The Tree Borrows failure is the read hook's: the recorded failure is a
rejected tree access, not a bounds, liveness or initialization error. -/
theorem discriminant_tree_borrows_failure_is_tree_access :
    (match pDiscrObs true .tbMutThenParentWrite with
     | .memUb (.treeAccess _) => true
     | _ => false) = true ∧
    (match pDiscrObs true .tbSharedThenParentWrite with
     | .memUb (.treeAccess _) => true
     | _ => false) = true := by
  constructor <;> discr_decide

/-! ## §6. `assert_inhabited`, `assert_zero_valid`, `assert_mem_uninitialized_valid`

### The vendored dispatcher does nothing

`Intrinsics.eval` answers all three names with `pure ()`: it does not look at
the type argument, performs no check and returns to the target block. The
abort that rustc performs when the requirement fails
(`check_validity_requirement`) is therefore not observable through the
vendored interpreter. -/

/-- All three assertions return normally for every type, including `!`, a
reference, and no type argument at all. -/
theorem assert_intrinsics_are_no_ops_in_the_dispatcher :
    ["assert_inhabited", "assert_zero_valid", "assert_mem_uninitialized_valid"].all (fun name =>
      [[tU8], [tNever], [tEmpty], [tRefU32], [tNzU8], [tTupUnitNever], [tParam], []].all
        (fun tys => pEval name tys [] tUnit == .okUnit && pEval name tys [] tUnit none == .okUnit))
      = true := by
  decide +kernel

/-- Nothing is written to the return place, and control does return. -/
theorem assert_intrinsics_write_nothing :
    ["assert_inhabited", "assert_zero_valid", "assert_mem_uninitialized_valid"].all (fun name =>
      match pEvalState name [tNever] [] tUnit with
      | some st => st.out.isNone && st.returned && st.failure.isNone
      | none => false) = true := by
  decide +kernel

/-! ### Strict byte validity (vendored `ValidityVisitor.visit`)

What the assertions guard is the validity of a value of type `T` made of
all-zero bytes (`mem::zeroed`), of uninitialized bytes, or of `0x01` bytes
(what `mem::uninitialized` fills in). The vendored validity visitor decides
exactly that when run over vendored memory holding those bytes. This is the
check rustc's `check_validity_requirement` performs under
`-Zstrict-init-checks`. -/

/-- The bytes a probe value is made of. -/
inductive PFill where
  /-- All bytes `0x00`. -/
  | zero
  /-- All bytes uninitialized. -/
  | uninit
  /-- All bytes `0x01`. -/
  | ones
  deriving DecidableEq

inductive PVerdict where
  | valid
  | invalid
  /-- The probe could not be run. -/
  | error
  deriving DecidableEq

/-- Whether a type has a value at all (rustc layout `is_uninhabited`, derived
structurally): `!` has none; a tuple or struct needs all fields; an array
needs its element unless it is empty; an enum needs one variant whose fields
are all inhabited; a union and every pointer always has one. -/
def pInhabited : Nat → PTyId → Option Bool
  | 0, _ => none
  | gas + 1, ty =>
    match pFind ty with
    | none => none
    | some t =>
      let allInhabited (fields : List PTyId) : Option Bool :=
        (pAnyOpt (fun f => (pInhabited gas f).map (!·)) fields).map (!·)
      match t.kind with
      | .never => some false
      | .param => none
      | .pattern base => pInhabited gas base
      | .tuple fields => allInhabited fields
      | .array elem len => if len == 0 then some true else pInhabited gas elem
      | .adt info =>
        match info.kind with
        | .union => some true
        | _ => pAnyOpt (fun (variant : Nat × List PTyId) => allInhabited variant.2) info.variants
      | _ => some true

/-- The `uninhabited` flag of every layout in the table is the structural
answer, so the flags below are not free choices of the fixtures. -/
theorem layout_uninhabited_flags_are_structural :
    pBaseTypes.all (fun t =>
      t.id == tParam || pInhabited 8 t.id == some (!t.layout.uninhabited)) = true := by
  decide +kernel

def pValClassify (ty : PTyId) : Except StepError ValidityVisitor.TypeKind :=
  match pFind ty with
  | none => .error (.unsupported "proto: unknown type")
  | some t =>
    match t.kind with
    | .bool => .ok .boolean
    | .char => .ok .character
    | .int _ => .ok .integer
    | .float _ => .ok .float
    | .fnPtr => .ok .functionPointer
    | .never => .ok .never
    | .foreign => .ok .foreign
    | .rawPtr pointee =>
      match pLayoutOf pointee with
      | .ok layout => .ok (.rawPointer pointee layout.layout.isSized)
      | .error e => .error e
    | .ref mutable _ => .ok (.reference mutable)
    | .box _ => .ok .box
    | .str => .ok .string
    | .array elem _ | .slice elem => .ok (.sequence elem)
    | .dyn => .ok (.dynamic 0)
    | .pattern base => .ok (.pattern base)
    | .tuple _ => .ok (.aggregate false false false)
    | .adt info => .ok (.aggregate false false (info.kind == .enum))
    | .param => .ok .invalid

/-- `TyAndLayout::field`: the tag of a multi-variant layout, otherwise the
declared field type of the (single or downcast) variant. -/
def pValField (parent : LocalLayout) (index : Nat) : Except StepError LocalLayout :=
  match parent.layout.variants with
  | .Multiple tag _ _ _ => pTagLayout tag
  | .Single variant => pFieldTy parent.ty variant index >>= pLayoutOf
  | .Empty => .error (.invalidProgram "proto: field of a zero-variant layout")

def pValToOp (place : RuntimePlace Provenance) : RvalueM PState (OpTy Provenance) :=
  match place.ref with
  | .memory mplace => pure ⟨.indirect mplace, place.layout⟩
  | .local .. => throw (.unsupported "proto: local validity place")

/-- `read_bytes_ptr_strip_provenance`: the bytes must be in bounds, readable
and initialized. -/
def pReadBytes (st : LmState) (place : MemPlace Provenance) (size : Size) :
    Except LmFailure LmState := do
  let (id, offset, provenance, allocation) ← lmAccessTarget st place.ptr size.bytes
  let range : AllocRange := ⟨offset, size⟩
  let st ← lmTreeAccess st false allocation place.ptr id provenance range
  match allocation.getBytesStripProvenance lmLayout range with
  | .error e => .error (.allocation e)
  | .ok _ => .ok st

/-- Hooks of the vendored validity visitor: type classification, field and
variant layouts and inhabitedness from the table; scalar, byte and tag reads
from vendored memory; pointer access and alignment checks by the vendored
`checkPtrAccess` / `isPtrMisaligned`. No retagging, no provenance reset and no
recursion into pointees, as in a non-recursive `validate_operand`. -/
def pValHooks : ValidityVisitor.Hooks Provenance PState Unit Unit Unit Unit Unit where
  target := pRuntime
  projection := {
    place := {
      getFrame := pUnused, setFrame := fun _ => pUnused, debugAssertions := false
      frameIndex := pUnused, resolveLayout := fun _ _ => pUnused
      localToOp := fun _ _ => pUnused, projection := fun _ => pUnused
      deref := fun _ _ _ => pUnused, checkPlaceType := fun _ _ _ => pUnused
      allocateStack := fun _ _ => pUnused, writeMemoryNoValidate := fun _ _ _ => pUnused
      afterLocalMovedToMemory := fun _ _ _ => pUnused
      memoryOffset := fun _ base offset _ metaValue =>
        match base.ptr.offset.add offset with
        | .ok total =>
          pure { base with ptr := { base.ptr with offset := total }, metadata := metaValue }
        | .error _ => throw (.invalidProgram "proto: place offset overflow")
      writeLocalImmediate := fun _ _ _ _ => pUnused
      enforceValidity := fun _ _ => pure true, validate := fun _ _ => pure ()
    }
    target := lmLayout
    maxSizeOfVal := Size.ofBytes 0x7FFF_FFFF_FFFF_FFFF
    dynamic := pDynHooks
    dynamicFuel := 4
    isSliceOrStr := fun _ ty =>
      pLift ((pDynClassify ty).map fun kind => kind == .slice || kind == .str)
    field := fun _ parent index => pLift (pValField parent index)
    variant := fun _ parent variant => pLift (pVariantLayout parent variant)
    packedAlign := fun _ _ => pure none
    subsliceLayout := fun _ _ _ => pUnused
    layoutOf := fun _ ty => pLift (pLayoutOf ty)
    localIndex := fun _ _ => pUnused
  }
  vtable := {
    target := lmLayout
    isDynamic := fun _ _ => pure false, memoryOffset := fun _ _ _ _ _ => pUnused
    resolvePointer := fun _ _ => pUnused, globalVTable := fun _ _ => pUnused
    globalFunction := fun _ _ => pUnused, predicates := fun _ _ => pUnused
    normalizePredicate := fun _ _ => pUnused, layoutOf := fun _ _ => pUnused
    eraseAndAnonymize := fun _ _ _ => pUnused, ensureMonomorphicType := fun _ _ => pure ()
    ensureMonomorphicDyn := fun _ _ => pure (), globalSalt := fun _ => pure 0
    reserveVTable := fun _ _ _ _ => pUnused, globalRootPointer := fun _ _ => pUnused
    entries := fun _ _ _ => pure #[], assertVirtualInstanceMatches := fun _ _ _ _ _ => pure ()
  }
  discriminant := pDiscrHooksOf (RuntimePlace Provenance) (fun place => place.layout)
  debugAssertions := false
  classify := fun _ ty => pLift (pValClassify ty)
  unitLayout := fun _ => pLift (pLayoutOf tUnit)
  typeName := fun _ _ => pure "T"
  opsemInhabited := fun _ ty =>
    match pInhabited 8 ty with
    | some answer => pure answer
    | none => throw (.unsupported "proto: inhabitedness of the type is unknown")
  isFreeze := fun _ _ => pure true
  fieldPath := fun _ _ index _ => pure (.tupleElem index)
  variantPath := fun _ _ _ => pure (.variant "variant")
  projectBox := fun _ place => do
    let unitLayout ← pLift (pLayoutOf tUnit)
    let allocPlace : RuntimePlace Provenance :=
      ⟨.memory ⟨⟨Size.ofBytes 1, none⟩, .none, none⟩, unitLayout⟩
    pure (place, allocPlace)
  toOp := fun _ place => pValToOp place
  readImmediate := fun _ place _ => do pReadImmediate (← pValToOp place)
  clearProvenance := fun _ _ => pUnused
  writeNoValidate := fun _ _ _ => pUnused
  sizeAndAlign := fun _ place =>
    pure (some (place.layout.layout.size, place.layout.layout.align.abi))
  ptrToPlace := fun _ pointer => do
    let pointee ← pLift (pPointeeOf pointer.layout.ty >>= pLayoutOf)
    let scalar ← pLift (pointer.imm.toScalar.mapError ScalarOps.immediateError)
    let ptr ← pLift ((scalar.toPointer lmLayout).mapError ScalarOps.scalarError)
    pure ⟨⟨ptr, .none, none⟩, pointee⟩
  metadataTail := fun _ _ => pUnused
  checkPointerAccess := fun _ ptr size => fun st =>
    .ok (checkPtrAccess lmPtrArith ptr size .memoryAccess lmResolvePure st.mem.mem.getAllocInfo) st
  checkPointerAlign := fun _ _ _ => pUnused
  checkPointerAlignResult := fun _ ptr align => fun st =>
    match isPtrMisaligned ptr align true lmResolvePure st.mem.mem.getAllocInfo
        (fun _ _ _ _ _ => none) with
    | .ok none => .ok (.ok ()) st
    | .ok (some bad) => .ok (.error bad) st
    | .error e => pFail (.access e) st
  scalarMayBeNull := fun _ scalar => pLift (pScalarIsNull scalar)
  retagPointer := fun _ _ _ => pure none
  ctfePointerLookup := fun _ _ _ => pUnused
  inMutableMemory := fun _ _ => pure true
  readBytes := fun _ place size _ => fun st =>
    match pReadBytes st.mem place.mplace size with
    | .ok mem => .ok () { st with mem := mem }
    | .error f => pFail f st
  clearBytesProvenance := fun _ _ _ => pUnused
  beginPadding := fun _ _ _ => pure none
  writePadding := fun _ _ _ => pUnused
  cachedUnionRanges := fun _ _ compute => compute
  withGhostValidation := fun compute => compute

def pFillStores (fill : PFill) (size : Nat) : List (Nat × Nat × Nat) :=
  match fill with
  | .zero => (List.range size).map fun i => (i, 1, 0)
  | .ones => (List.range size).map fun i => (i, 1, 1)
  | .uninit => []

def pLayoutBytes (layout : LayoutData) : Nat := layout.size.bytes.toNat

def pLayoutAlign (layout : LayoutData) : Nat := 2 ^ layout.align.abi.pow2

/-- Validate a value of type `ty` whose bytes are all `fill`: allocate it in
vendored memory (a zero-sized value needs no memory, only an aligned address),
fill it, and run the vendored visitor over the place, non-recursively and
without provenance reset. A validation failure is `invalid`. -/
def pStrictValid (fill : PFill) (ty : PTyId) : PVerdict :=
  match pLayoutOf ty with
  | .error _ => .error
  | .ok layout =>
    let size := pLayoutBytes layout.layout
    let run (ptr : Pointer (Option Provenance)) (mem : LmState) : PVerdict :=
      let session : ValidityVisitor.Session Provenance :=
        { path := ⟨"T", #[]⟩, flags := ⟨false, false⟩, ctfeMode := none, refTracking := none
          dataBytes := none }
      match ValidityVisitor.visit pValHooks () 16 session ⟨.memory ⟨ptr, .none, none⟩, layout⟩
          { mem := mem } with
      | .ok _ _ => .valid
      | .error (.undefinedBehavior _) _ => .invalid
      | .error _ _ => .error
    if size == 0 then
      run ⟨Size.ofBytes (UInt64.ofNat (pLayoutAlign layout.layout)), none⟩ (lmInit false)
    else
      match pAlloc (lmInit false) size (pLayoutAlign layout.layout) (pFillStores fill size) with
      | .ok (ptr, mem) => run ptr mem
      | .error _ => .error

/-- The same validity visitor with `debugAssertions := true`, enabling
vendored `abiRanges` on every visited aggregate, `Box`, enum, and downcast
variant to cross-check every `Scalar`/`ScalarPair` `backendRepr` in the table. -/
def pValHooksDbg : ValidityVisitor.Hooks Provenance PState Unit Unit Unit Unit Unit :=
  { pValHooks with debugAssertions := true }

def pStrictValidDbg (fill : PFill) (ty : PTyId) : PVerdict :=
  match pLayoutOf ty with
  | .error _ => .error
  | .ok layout =>
    let size := pLayoutBytes layout.layout
    let run (ptr : Pointer (Option Provenance)) (mem : LmState) : PVerdict :=
      let session : ValidityVisitor.Session Provenance :=
        { path := ⟨"T", #[]⟩, flags := ⟨false, false⟩, ctfeMode := none, refTracking := none
          dataBytes := none }
      match ValidityVisitor.visit pValHooksDbg () 16 session ⟨.memory ⟨ptr, .none, none⟩, layout⟩
          { mem := mem } with
      | .ok _ _ => .valid
      | .error (.undefinedBehavior _) _ => .invalid
      | .error _ _ => .error
    if size == 0 then
      run ⟨Size.ofBytes (UInt64.ofNat (pLayoutAlign layout.layout)), none⟩ (lmInit false)
    else
      match pAlloc (lmInit false) size (pLayoutAlign layout.layout) (pFillStores fill size) with
      | .ok (ptr, mem) => run ptr mem
      | .error _ => .error

unroll_loops pReadBytesU := pReadBytes fuel 0 with lmAccessTargetU, lmTreeAccessU
unroll_loops pValHooksU := pValHooks fuel 0
  with pReadImmediateU, pReadBytesU, pDiscrHooksOfU, getAllocInfoU
unroll_loops pValHooksDbgU := pValHooksDbg fuel 0 with pValHooksU
unroll_loops pStrictValidU := pStrictValid fuel 0 with pValHooksU, pAllocU
unroll_loops pStrictValidDbgU := pStrictValidDbg fuel 0 with pValHooksDbgU, pAllocU

local macro "strict_decide" : tactic => `(tactic| (rw [pStrictValidU.eq_src]; decide +kernel))

/-! ### The requirement rustc checks by default (layout model)

rustc decides the three assertions with `check_validity_requirement`
(`compiler/rustc_const_eval/src/util/check_validity_requirement.rs`):

* `assert_inhabited`: the layout is not uninhabited;
* `assert_zero_valid`, `assert_mem_uninitialized_valid`: by default a *lax*,
  layout-only check of whether a scalar ABI range admits the all-zero pattern,
  respectively the `0x01`-repeated pattern that `mem::uninitialized` writes.
  It looks at scalar and scalar-pair ABIs and at the fields of structs and
  tuples; it never looks inside arrays or enum variants, and it rejects a
  reference whose pointee has a size or an alignment above one;
* under `-Zstrict-init-checks` the strict check of the previous section is
  used instead, with truly uninitialized bytes for
  `assert_mem_uninitialized_valid`.

`pLaxValid` transcribes the lax check over the vendored `LayoutData`. It is a
model of rustc, not vendored code: nothing in the vendored interpreter
implements it. Upstream applies the reference rule to `Box<T>` as well
(`builtin_deref(false)`); both references and `Box<T>` fixtures follow it here. -/

inductive PReq where
  /-- `assert_inhabited` -/
  | inhabited
  /-- `assert_zero_valid` -/
  | zero
  /-- `assert_mem_uninitialized_valid` (`0x01` fill unless strict) -/
  | uninitMitigated
  deriving DecidableEq

/-- The integer whose `bytes` bytes are all `0x01`. -/
def pOnes : Nat → Nat
  | 0 => 0
  | n + 1 => pOnes n * 256 + 1

/-- rustc `scalar_allows_raw_init`: the scalar's valid range contains the
fill pattern. A union scalar admits everything. -/
def pScalarAllows (req : PReq) (scalar : Miri.ABI.Scalar) : Option Bool :=
  match scalar with
  | .Union .. => some true
  | .Initialized (value := prim) (validRange := range) =>
    match Primitive.size prim pRuntime, req with
    | .ok _, .zero => some (range.contains 0)
    | .ok size, .uninitMitigated =>
      some (range.contains (BitVec.ofNat 128 (pOnes size.bytes.toNat)))
    | _, _ => none

def pAllOpt {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | a :: rest =>
    match f a with
    | some true => pAllOpt f rest
    | other => other

/-- rustc `check_validity_requirement` without `-Zstrict-init-checks`. -/
def pLaxValid (req : PReq) : Nat → LocalLayout → Option Bool
  | 0, _ => none
  | gas + 1, layout =>
    if req == .inhabited then some (!layout.layout.isUninhabited)
    else if layout.layout.isUninhabited then some false
    else
      let abi : Option Bool :=
        match layout.layout.backendRepr with
        | .Scalar scalar => pScalarAllows req scalar
        | .ScalarPair (a := a) (b := b) .. =>
          match pScalarAllows req a, pScalarAllows req b with
          | some x, some y => some (x && y)
          | _, _ => none
        | .Memory .. => some true
        | _ => none
      let pointee : Option Bool :=
        match pFind layout.ty with
        | some ⟨_, .ref _ target, _⟩ | some ⟨_, .box target, _⟩ =>
          match pLayoutOf target with
          | .ok p => some (pLayoutAlign p.layout ≤ 1 && pLayoutBytes p.layout == 0)
          | .error _ => none
        | some _ => some true
        | none => none
      let fields : Option Bool :=
        match layout.layout.fields with
        | .Arbitrary offsets _ =>
          pAllOpt (fun index =>
            match pValField layout index with
            | .ok field => pLaxValid req gas field
            | .error _ => none) (List.range offsets.size)
        | _ => some true
      match abi, pointee, fields with
      | some true, some true, some true =>
        some (match layout.layout.variants with | .Empty => false | _ => true)
      | some false, _, _ => some false
      | some true, some false, _ => some false
      | some true, some true, some false => some false
      | _, _, _ => none

def pLax (req : PReq) (ty : PTyId) : Option Bool :=
  match pLayoutOf ty with
  | .ok layout => pLaxValid req 8 layout
  | .error _ => none

/-- The same requirement under `-Zstrict-init-checks`. -/
def pStrict (req : PReq) (ty : PTyId) : Option Bool :=
  match req with
  | .inhabited => (pLayoutOf ty).toOption.map fun layout => !layout.layout.isUninhabited
  | .zero =>
    match pStrictValid .zero ty with
    | .valid => some true | .invalid => some false | .error => none
  | .uninitMitigated =>
    match pStrictValid .uninit ty with
    | .valid => some true | .invalid => some false | .error => none

/-- What a call of the assertion does. -/
inductive PAssert where
  /-- Returns under every compiler configuration. -/
  | returns
  /-- Aborts (`panic_nounwind`) under every compiler configuration. -/
  | aborts
  /-- Returns by default and aborts under `-Zstrict-init-checks`: the lax
  check passes although the value the caller is about to produce is invalid. -/
  | configurationDependent
  deriving DecidableEq

def pAssert (req : PReq) (ty : PTyId) : Option PAssert :=
  match pLax req ty, pStrict req ty with
  | some true, some true => some .returns
  | some false, some false => some .aborts
  | some true, some false => some .configurationDependent
  | _, _ => none

unroll_loops pStrictU := pStrict fuel 0 with pStrictValidU
unroll_loops pAssertU := pAssert fuel 0 with pStrictU

/-! ### Cross-checks: `MiniRustSpec` and `Trusted` decoders

The same question (is the all-`fill` byte string a valid `T`?) asked of
MiniRust's `Type::decode` followed by `check_value` (what a typed load does)
and of `Trusted`'s `decodeValueFromBytes`. Both type encodings are derived
from the table by one translation each. -/

section MiniRust
open MiniRustSpec.Gen MiniRustSpec.LibSpecr

def mIntTy (bytes : Nat) (signed : Bool) : IntType :=
  ⟨if signed then .Signed else .Unsigned, ⟨bytes⟩⟩

/-- The value of `bits` read at `bytes` width with the given signedness. -/
def pSignedOf (bytes : Nat) (signed : Bool) (bits : Nat) : Int :=
  if signed && bits ≥ 2 ^ (8 * bytes - 1) then (bits : Int) - (2 ^ (8 * bytes) : Nat) else bits

def mTuple (fields : List (Nat × MiniRustSpec.Gen.Type)) (size align : Nat) :
    MiniRustSpec.Gen.Type :=
  .Tuple (fields.map fun f => (⟨f.1⟩, f.2)) ⟨⟨size⟩, ⟨align⟩, none⟩ none

def pOffsetsOf (fields : FieldsShape) : List Nat :=
  match fields with
  | .Arbitrary offsets _ => offsets.toList.map (·.bytes.toNat)
  | _ => []

/-- The MiniRust integer type a tag scalar is decoded at. -/
def mTagInt (tag : Miri.ABI.Scalar) : Option IntType :=
  match tag with
  | .Initialized (value := .Int .I8 signed) .. => some (mIntTy 1 signed)
  | .Initialized (value := .Int .I16 signed) .. => some (mIntTy 2 signed)
  | .Initialized (value := .Int .I32 signed) .. => some (mIntTy 4 signed)
  | .Initialized (value := .Int .I64 signed) .. => some (mIntTy 8 signed)
  | .Initialized (value := .Pointer _) .. => some (mIntTy 8 false)
  | _ => none

def mTagRange (tag : Miri.ABI.Scalar) : Option (Nat × Nat) :=
  match tag with
  | .Initialized (validRange := range) .. => some (range.start.toNat, range.end.toNat)
  | _ => none

def pIntBytes : Miri.MIR.IntegerKind → Nat
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 => 4
  | .i64 | .u64 | .isize | .usize => 8
  | .i128 | .u128 => 16

def pMapOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: rest =>
    match f a, pMapOpt f rest with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- The MiniRust type of a table type. `char` and the floats have none
(MiniRust has neither); unsized types and generic parameters have none.
A pattern type becomes a one-variant enum whose discriminator accepts exactly
the pattern's range; an enum's discriminator is built from its tag encoding
(one child per declared tag value for a direct tag, one child per niche value
with the untagged variant as fallback for a niche). -/
def pMrType : Nat → PTyId → Option MiniRustSpec.Gen.Type
  | 0, _ => none
  | gas + 1, ty =>
    match pFind ty with
    | none => none
    | some t =>
      let size := pLayoutBytes t.layout
      let align := pLayoutAlign t.layout
      let fieldsAt (offsets : List Nat) (tys : List PTyId) :
          Option (List (Nat × MiniRustSpec.Gen.Type)) :=
        (pMapOpt (pMrType gas) tys).map fun ms => offsets.zip ms
      match t.kind with
      | .int kind => some (.Int (mIntTy (pIntBytes kind) kind.signed))
      | .bool => some .Bool
      | .char | .float _ | .slice _ | .str | .dyn | .foreign | .param => none
      | .never => some (.Enum ⟨[]⟩ (mIntTy 8 true) .Invalid ⟨0⟩ ⟨1⟩)
      | .rawPtr _ => some (.Ptr (.Raw .None))
      | .fnPtr => some (.Ptr .FnPtr)
      | .ref mutable pointee =>
        match pFind pointee, pInhabited 8 pointee with
        | some p, some inhabited =>
          some (.Ptr (.Ref (if mutable then .Mutable else .Immutable)
            ⟨.Sized ⟨pLayoutBytes p.layout⟩ ⟨pLayoutAlign p.layout⟩, inhabited, .Sized [], true,
              true⟩))
        | _, _ => none
      | .box pointee =>
        match pFind pointee, pInhabited 8 pointee with
        | some p, some inhabited =>
          some (.Ptr (.Box
            ⟨.Sized ⟨pLayoutBytes p.layout⟩ ⟨pLayoutAlign p.layout⟩, inhabited, .Sized [], true,
              true⟩))
        | _, _ => none
      | .pattern base =>
        match pMrType gas base, t.layout.backendRepr with
        | some baseTy, .Scalar tag =>
          match mTagInt tag, mTagRange tag with
          | some intTy, some (lo, hi) =>
            some (.Enum ⟨[(0, ⟨mTuple [(0, baseTy)] size align, ⟨[]⟩⟩)]⟩ (mIntTy 8 true)
              (.Branch ⟨0⟩ intTy .Invalid ⟨[(((lo : Int), (hi : Int) + 1), .Known 0)]⟩)
              ⟨size⟩ ⟨align⟩)
          | _, _ => none
        | _, _ => none
      | .tuple fields =>
        (fieldsAt (pOffsetsOf t.layout.fields) fields).map fun fs => mTuple fs size align
      | .array elem len => (pMrType gas elem).map fun e => .Array e len
      | .adt info =>
        match info.kind with
        | .struct =>
          match info.variants with
          | [(_, fields)] =>
            (fieldsAt (pOffsetsOf t.layout.fields) fields).map fun fs => mTuple fs size align
          | _ => none
        | .union =>
          match info.variants with
          | [(_, fields)] =>
            (pMapOpt (pMrType gas) fields).map fun ms =>
              .Union (ms.map fun m => (⟨0⟩, m)) (if size == 0 then [] else [(⟨0⟩, ⟨size⟩)])
                ⟨size⟩ ⟨align⟩
          | _ => none
        | .enum =>
          match pFind info.discrTy with
          | some ⟨_, .int discrKind, _⟩ =>
            let discrInt := mIntTy (pIntBytes discrKind) discrKind.signed
            let discrOf (bits : Nat) : Int := pSignedOf (pIntBytes discrKind) discrKind.signed bits
            match t.layout.variants with
            | .Empty => some (.Enum ⟨[]⟩ discrInt .Invalid ⟨size⟩ ⟨align⟩)
            | .Single index =>
              match info.variants[index]? with
              | some (bits, fields) =>
                (fieldsAt (pOffsetsOf t.layout.fields) fields).map fun fs =>
                  .Enum ⟨[(discrOf bits, ⟨mTuple fs size align, ⟨[]⟩⟩)]⟩ discrInt
                    (.Known (discrOf bits)) ⟨size⟩ ⟨align⟩
              | none => none
            | .Multiple tag encoding tagField variantLayouts =>
              match mTagInt tag, (pOffsetsOf t.layout.fields)[tagField]? with
              | some tagInt, some tagOff =>
                let tagValue (bits : Nat) : Int :=
                  pSignedOf tagInt.size.bytes (tagInt.signed == .Signed) bits
                let tagRange : Option WrappingRange :=
                  match tag with
                  | .Initialized (validRange := r) .. => some r
                  | _ => none
                -- The tag a variant writes at `tagOff`: its discriminant for a direct tag,
                -- its niche value for a niche variant, nothing for the untagged variant.
                let taggerOf (index bits : Nat) : Map Offset (IntType × Int) :=
                  match encoding with
                  | .Direct =>
                    ⟨[(⟨tagOff⟩, (tagInt, tagValue (bits % 2 ^ (8 * tagInt.size.bytes))))]⟩
                  | .Niche untagged start last nicheStart =>
                    if index != untagged && start ≤ index && index ≤ last then
                      ⟨[(⟨tagOff⟩, (tagInt, ((nicheStart.toNat + (index - start) : Nat) : Int)))]⟩
                    else ⟨[]⟩
                let variantTys : Option (List (Int × Variant)) :=
                  pMapOpt (fun (v : Nat × (Nat × List PTyId) × VariantLayout) =>
                    (fieldsAt (v.2.2.fieldOffsets.toList.map (·.bytes.toNat)) v.2.1.2).map fun fs =>
                      (discrOf v.2.1.1,
                        (⟨mTuple fs size align, taggerOf v.1 v.2.1.1⟩ : Variant)))
                    ((List.range info.variants.length).zip
                      (info.variants.zip variantLayouts.toList))
                let discriminator : Option Discriminator :=
                  match encoding with
                  | .Direct =>
                    some (.Branch ⟨tagOff⟩ tagInt .Invalid
                      ⟨info.variants.filterMap fun v =>
                        let rawBits := v.1 % 2 ^ (8 * tagInt.size.bytes)
                        let inRange :=
                          match tagRange with
                          | some r => r.contains (BitVec.ofNat 128 rawBits)
                          | none => true
                        if inRange then
                          let value := tagValue rawBits
                          some ((value, value + 1), .Known (discrOf v.1))
                        else none⟩)
                  | .Niche untagged start last nicheStart =>
                    match info.variants[untagged]? with
                    | some (untaggedBits, _) =>
                      some (.Branch ⟨tagOff⟩ tagInt (.Known (discrOf untaggedBits))
                        ⟨(List.range (last - start + 1)).filterMap fun i =>
                          match info.variants[start + i]? with
                          | some (bits, _) =>
                            let value : Int := (nicheStart.toNat + i : Nat)
                            some ((value, value + 1), .Known (discrOf bits))
                          | none => none⟩)
                    | none => none
                match variantTys, discriminator with
                | some vs, some d => some (.Enum ⟨vs⟩ discrInt d ⟨size⟩ ⟨align⟩)
                | _, _ => none
              | _, _ => none
          | _ => none

def mBytes (fill : PFill) (size : Nat) : List MiniRustSpec.Interp.Byte :=
  List.replicate size
    (match fill with | .zero => .Init 0 none | .ones => .Init 1 none | .uninit => .Uninit)

/-- MiniRust typed-load validity of the all-`fill` bytes: `Type::decode`, then
`check_value`. `none` when the type has no MiniRust encoding. -/
def pMrValid (fill : PFill) (ty : PTyId) : Option PVerdict :=
  match pMrType 8 ty, pFind ty with
  | some mty, some t =>
    match MiniRustSpec.Interp.Type.decode mty (mBytes fill (pLayoutBytes t.layout)) with
    | .ok none => some .invalid
    | .ok (some value) =>
      match MiniRustSpec.Interp.checkValue value mty with
      | .ok () => some .valid
      | .error (.ub _) => some .invalid
      | .error _ => some .error
    | .error _ => some .error
  | _, _ => none

end MiniRust

section TrustedSide
open Trusted.Rustc.V2026_06_01

def tPrimKind : Primitive → Layout.PrimitiveKind
  | .Int .I8 signed => .int 8 signed
  | .Int .I16 signed => .int 16 signed
  | .Int .I32 signed => .int 32 signed
  | .Int .I64 signed => .int 64 signed
  | .Int .I128 signed => .int 128 signed
  | .Float .F16 => .float 16
  | .Float .F32 => .float 32
  | .Float .F64 => .float 64
  | .Float .F128 => .float 128
  | .Float _ => .float 0
  | .Pointer _ => .pointer 0

def tScalar : Miri.ABI.Scalar → Layout.ScalarLayout
  | .Initialized (value := prim) (validRange := range) =>
    .initialized (tPrimKind prim) ⟨range.start.toNat, range.end.toNat⟩
  | .Union (value := prim) => .union (tPrimKind prim)

def tFields : FieldsShape → Layout.FieldsShape
  | .Primitive => .primitive
  | .Union count => .union count
  | .Array stride count => .array ⟨stride.bytes.toNat⟩ count.toNat
  | .Arbitrary offsets order =>
    .arbitrary (offsets.toList.map fun offset => ⟨offset.bytes.toNat⟩) order.toList

/-- The index of a type's layout in the `Trusted` layout table. -/
def pIndexOf (ty : PTyId) : Option Nat := pBaseTypes.findIdx? (fun t => t.id == ty)

/-- The `Trusted` `TypeLayout` of a table type: the same size, alignment, ABI,
fields and variants; per-field layout indices for single-variant aggregates;
tag bit patterns for direct-tagged enums. `Trusted` layouts have no niche
encoding, so a niche-encoded enum keeps only its tag scalar and variant
shapes. -/
def tLayout (t : PTy) : Layout.TypeLayout :=
  { size := ⟨pLayoutBytes t.layout⟩
    align := ⟨pLayoutAlign t.layout⟩
    backendRepr :=
      match t.layout.backendRepr with
      | .Scalar scalar => .scalar (tScalar scalar)
      | .ScalarPair (a := a) (b := b) .. => .scalarPair (tScalar a) (tScalar b)
      | _ => .memory
    fields := tFields t.layout.fields
    variants :=
      match t.layout.variants with
      | .Empty => .empty
      | .Single index => .single index
      | .Multiple tag _ tagField variants =>
        .multiple (tScalar tag) tagField
          (variants.toList.map fun v =>
            .arbitrary (v.fieldOffsets.toList.map fun offset => ⟨offset.bytes.toNat⟩)
              v.fieldsInMemoryOrder.toList)
    isUninhabited := t.layout.uninhabited
    fieldLayouts :=
      match t.layout.variants, t.kind with
      | .Single _, .tuple fields => fields.filterMap pIndexOf
      | .Single index, .adt info =>
        match info.kind, info.variants[index]? with
        | .union, _ => []
        | _, some (_, fields) => fields.filterMap pIndexOf
        | _, none => []
      | _, _ => []
    variantDiscriminants :=
      match t.layout.variants, t.kind, mTagInt (match t.layout.variants with
        | .Multiple tag _ _ _ => tag
        | _ => pFull 1 false) with
      | .Multiple _ .Direct _ _, .adt info, some tagInt =>
        info.variants.map fun v => v.1 % 2 ^ (8 * tagInt.size.bytes)
      | _, _, _ => [] }

def tLayouts : Layout.LayoutTable :=
  { pointerBits := 64, isLittleEndian := true, entries := pBaseTypes.map tLayout }

def tKind : Nat → PTyId → Option MirAst.RigidTy
  | 0, _ => none
  | gas + 1, ty =>
    match pFind ty with
    | none => none
    | some t =>
      match t.kind with
      | .int .i8 => some (.int .i8)
      | .int .i16 => some (.int .i16)
      | .int .i32 => some (.int .i32)
      | .int .i64 => some (.int .i64)
      | .int .i128 => some (.int .i128)
      | .int .isize => some (.int .isize)
      | .int .u8 => some (.uint .u8)
      | .int .u16 => some (.uint .u16)
      | .int .u32 => some (.uint .u32)
      | .int .u64 => some (.uint .u64)
      | .int .u128 => some (.uint .u128)
      | .int .usize => some (.uint .usize)
      | .bool => some .bool
      | .char => some .char
      | .float .binary16 => some (.float .f16)
      | .float .binary32 => some (.float .f32)
      | .float .binary64 => some (.float .f64)
      | .float .binary128 => some (.float .f128)
      | .never => some .never
      | .rawPtr pointee => (tKind gas pointee).map fun kind => .rawPtr .not kind
      | .ref mutable pointee =>
        (tKind gas pointee).map fun kind => .ref (if mutable then .mut else .not) kind
      | .box pointee =>
        (tKind gas pointee).map fun kind => .adt "alloc::boxed::Box" [kind]
      | .fnPtr => some (.fnPtr [] (.tuple []) .safe .rust)
      | .pattern _ => some (.adt "pattern" [])
      | .tuple fields => (pMapOpt (tKind gas) fields).map fun kinds => .tuple kinds
      | .array elem len => (tKind gas elem).map fun kind => .array kind len
      | .slice elem => (tKind gas elem).map fun kind => .slice kind
      | .str => some .str
      | .dyn => some (.dynamic "Trait")
      | .foreign => some (.foreign "Opaque")
      | .param => some (.param 0 "T")
      | .adt _ => some (.adt (if ty == tOrdering then "core::cmp::Ordering" else "proto::Adt") [])

/-- The `Trusted` type of a table type: its structural kind and the index of
its layout. ADTs carry no generic arguments, so their fields are decoded from
the per-field layout indices. -/
def tTy (ty : PTyId) : Option MirAst.Ty :=
  match tKind 8 ty, pIndexOf ty with
  | some kind, some index => some { kind := kind, layoutIdx := index }
  | _, _ => none

def tBytes (fill : PFill) (size : Nat) : List MirSemantics.AbstractByte :=
  List.replicate size
    (match fill with | .zero => .init 0 none | .ones => .init 1 none | .uninit => .uninit)

/-- `Trusted` byte validity of the all-`fill` bytes: `decodeValueFromBytes`
under layout table `layouts`. -/
def pTrustedValidIn (layouts : Layout.LayoutTable) (fill : PFill) (ty : PTyId) :
    Option PVerdict :=
  match tTy ty, pFind ty with
  | some tty, some t =>
    match MirSemantics.decodeValueFromBytes 16 layouts tty (tBytes fill (pLayoutBytes t.layout))
    with
    | some _ => some .valid
    | none => some .invalid
  | _, _ => none

def pTrustedValid (fill : PFill) (ty : PTyId) : Option PVerdict :=
  pTrustedValidIn tLayouts fill ty

end TrustedSide

section TrustedBlocks
open Trusted.Rustc.V2026_06_01

/-- A scalar result with its byte width, undefined behavior, or unsupported. -/
inductive TObs where
  | scalar (bits sizeBytes : Nat)
  | ub
  | unsupported
  | other
  deriving DecidableEq

def tObs : MirSemantics.RvalueEvalResult → TObs
  | .ok (.scalar sc) _ _ => .scalar sc.bits sc.sizeBytes
  | .ok _ _ _ => .other
  | .ub => .ub
  | .unsupported => .unsupported

/-- A one-local body whose local `_0` has type `ty`; `Trusted` resolves the
layout of an ADT kind through the local declarations. -/
def tDecls (ty : PTyId) : List MirAst.LocalDecl :=
  match tTy ty with
  | some tty => [{ mutability := .not, ty := tty, debugName := none }]
  | none => []

/-- `Trusted.evalNullaryOp op ty` under `layouts`. -/
def tNullaryIn (layouts : Layout.LayoutTable) (op : MirAst.NullOp) (ty : PTyId) : TObs :=
  match tTy ty with
  | some tty =>
    tObs (MirSemantics.evalNullaryOp [] op tty MirSemantics.emptyMemory (tDecls ty) layouts)
  | none => .other

def tNullary (op : MirAst.NullOp) (ty : PTyId) : TObs := tNullaryIn tLayouts op ty

/-- `Trusted.evalPlaceDiscriminant` of an already loaded `value` of type `ty`. -/
def tDiscr (ty : PTyId) (value : MirSemantics.Value) : TObs :=
  tObs (MirSemantics.evalPlaceDiscriminant value [] MirSemantics.emptyMemory ⟨0, []⟩ (tDecls ty)
    tLayouts)

/-- `Trusted.evalFloatCast .floatToInt` (the saturating `as` cast). -/
def tFloatToInt (src dst : PTyId) (bits : Nat) : TObs :=
  match tTy src, tTy dst, pFind src with
  | some s, some d, some t =>
    match MirSemantics.evalFloatCast .floatToInt (some s) d tLayouts
        (.scalar ⟨bits, pLayoutBytes t.layout⟩) with
    | some (.scalar sc) => .scalar sc.bits sc.sizeBytes
    | some _ => .other
    | none => .unsupported
  | _, _, _ => .other

/-- `Trusted.validateLoadedValue` of a copy of local `_0 : ty` holding scalar
`bits`. -/
def tValidateLoaded (ty : PTyId) (bits : Nat) : Bool :=
  match pFind ty with
  | some t =>
    MirSemantics.validateLoadedValue tLayouts (tDecls ty) (.copy ⟨0, []⟩)
      (.scalar ⟨bits, pLayoutBytes t.layout⟩)
  | none => false

end TrustedBlocks

/-! ### Float helpers for §8 -/

/-- `float_to_int_unchecked::<src, dst>(bits)` through the dispatcher. -/
def pF2I (src dst : PTyId) (bits : Nat) : PObs :=
  pEval "float_to_int_unchecked" [src, dst] [pScalarOp src bits] dst

/-- The same call through vendored `Math.evalIntrinsic` (the math-family
dispatcher). It writes the result but leaves returning to its caller. -/
def pF2IMath (src dst : PTyId) (args : List (Except StepError (OpTy Provenance))) : PObs :=
  match args.mapM id, pLayoutOf dst with
  | .ok args, .ok layout =>
    match Miri.Interpreter.Math.evalIntrinsic pMathHooks () "float_to_int_unchecked"
        #[src, dst] args.toArray (.ret layout) { mem := lmInit false } with
    | .ok true st =>
      match st.out with
      | some (.scalar scalar) =>
        match scalar.toBits layout.layout.size with
        | .ok bits => .ok bits.toNat
        | .error _ => .other
      | _ => .other
    | .ok false _ => .unhandled
    | .error e st => pObsOfError e st
  | _, _ => .other

/-! ### CTFE pointer niche

On the machine (`Provenance`, where a pointer's offset is its address) a
pointer tag converts to an integer, so `readDiscriminant` never takes its
`erasedPointer` branch. That branch belongs to compile-time evaluation, where
provenance is an `AllocId` and the offset is relative. The fixture below runs
vendored `Discriminant.readDiscriminant` at `P := AllocId` with the tag as an
immediate. -/

/-- Hooks at `AllocId` provenance: the tag operand is the immediate itself;
whether the pointer may be null is the supplied answer. -/
def pCtfeDiscrHooks (mayBeNull : Bool) : DiscriminantHooks AllocId Unit Unit Unit where
  runtimeTarget := pRuntime
  discriminantLayout := fun _ ty =>
    match pDiscrLayout ty with | .ok l => pure l | .error e => throw e
  tagLayout := fun _ tag => match pTagLayout tag with | .ok l => pure l | .error e => throw e
  discriminantValue := fun _ ty variant =>
    match pDiscrValue ty variant with | .ok v => pure v | .error e => throw e
  variantForDiscriminant := fun _ ty bits =>
    match pVariantForDiscr ty bits with | .ok v => pure v | .error e => throw e
  adtVariantCount := fun _ ty => match pVariantCount ty with | .ok v => pure v | .error e => throw e
  projectRead := fun _ op _ =>
    match op.layout.layout.variants with
    | .Multiple tag _ _ _ =>
      match pTagLayout tag with
      | .ok layout => pure ⟨op.op, layout⟩
      | .error e => throw e
    | _ => throw (.invalidProgram "proto: tag projection of a single-variant layout")
  readImmediate := fun _ op =>
    match op.op with
    | .immediate imm => pure ⟨imm, op.layout⟩
    | .indirect _ => throw (.unsupported "proto: CTFE fixture has no memory")
  destLayout := fun _ => ⟨tUnit, pZstLay⟩
  projectWrite := fun _ _ _ => throw (.unsupported "proto: unused hook")
  writeScalar := fun _ _ _ => throw (.unsupported "proto: unused hook")
  toOp := fun _ _ => throw (.unsupported "proto: unused hook")
  scalarMayBeNull := fun _ _ => pure mayBeNull

/-- `readDiscriminant` then `discriminantForVariant` of an `Option<&u32>`
whose tag is `tag`, at `AllocId` provenance. -/
def pCtfeDiscr (mayBeNull : Bool) (ty : PTyId) (tag : Miri.Memory.Scalar AllocId) : PObs :=
  match pLayoutOf ty, pDiscrLayout ty with
  | .ok layout, .ok discr =>
    let hooks := pCtfeDiscrHooks mayBeNull
    match (do
        let variant ← Discriminant.readDiscriminant hooks () ⟨.immediate (.scalar tag), layout⟩
        Discriminant.discriminantForVariant hooks () ty variant) () with
    | .ok value _ =>
      match value.imm with
      | .scalar scalar =>
        match scalar.toBits discr.layout.size with
        | .ok bits => .ok bits.toNat
        | .error _ => .other
      | _ => .other
    | .error (.undefinedBehavior msg) _ => .ub msg
    | .error (.invalidProgram msg) _ => .invalidProgram msg
    | .error (.unsupported msg) _ => .unsupported msg
    | .error _ _ => .other
  | _, _ => .other

/-- A pointer into allocation `1` at relative offset `offset`. -/
def pCtfePtr (offset : Nat) : Miri.Memory.Scalar AllocId :=
  Miri.Memory.Scalar.fromPointer lmLayout ⟨Size.ofBytes (UInt64.ofNat offset), ⟨1, by decide⟩⟩

/-! ### §6 results: the strict matrix -/

/-- The fixtures the validity questions are asked of. -/
def pValidityTypes : List PTyId := [
  tU8, tU32, tI64, tF32, tF64, tBool, tChar, tConstPtrU32, tMutPtrU32, tConstPtrNever, tUnit,
  tOptNonNull, tOptBool, tMuNzU8, tMuRefU8, tMuNever, tMuGuarded, tArrNzx0, tArrNeverx0, tNzU8,
  tRefU32, tRefMutU32, tRefUnit, tRefNever, tAlign64Zst, tRefAlign64Zst, tFnPtr, tNever,
  tTupU32Nz, tTupUnitNever, tZstUninhabited, tArrNzx1, tNonZeroEnum, tResNzNz, tLargeZeroBad,
  tArrU8x0, tMuU8, tMuBool, tPhantomU32, tTupUnitMuU8, tArrMuU8x4, tTupUnitU8, tArrU8x1,
  tOptNever, tEmpty, tTupU8Never, tArrNeverx1, tZstWrapper, tOptNzU8, tOptRefU32, tOptU32,
  tOrdering, tNonNull, tPadded, tArrU32x4, tMuU32, tGuarded, tRefU8, tNeg16, tOne, tPlain,
  tTupU8Guarded, tReorderedTup, tTag64, tOptTupU32Nz, tPresentNever, tPartialEmpty, tTagAt4,
  tBoxU32, tBoxUnit, tBoxAlign64Zst, tBoxNever, tOptBoxU32, tAllAbsent, tNeverWithByte]

/-- All-zero bytes are a valid value of: the integers and floats; `bool`
(`false`) and `char` (`'\0'`); raw pointers (null); `()`; `Option` of a
non-null pointer, of `Box<u32>`, of `bool`, of `NonZero<u8>` and of
`(u32, NonZero<u8>)` (all `None` or `Some(false)`); `MaybeUninit` of anything
(including `MaybeUninit<Guarded>`); zero-length arrays; and enums whose variant
`0` is zero-valid (`PresentNever`, `PartialEmpty`, `TagAt4`). -/
theorem zero_valid :
    [tU8, tU32, tI64, tF32, tF64, tBool, tChar, tConstPtrU32, tMutPtrU32, tUnit, tAlign64Zst,
      tOptNonNull, tOptBool, tOptNzU8, tOptRefU32, tOptBoxU32, tOptU32, tOptTupU32Nz,
      tPresentNever, tPartialEmpty, tTagAt4, tMuNzU8, tMuRefU8, tMuNever, tMuGuarded,
      tArrNzx0, tArrNeverx0, tArrU8x0, tOrdering, tPadded, tOptNever, tTag64].all
      (fun ty => pStrictValid .zero ty == .valid) = true := by
  strict_decide

/-- All-zero bytes are not a valid value of: `NonZero<u8>` and `NonNull`;
references and `Box<T>` (including `&()`, `Box<()>`, `&Align64Zst`,
`Box<Align64Zst>`) and function pointers; `!` and `AllAbsent`; aggregates and
non-empty arrays containing one of those; an enum none of whose discriminants
is zero or whose variant `0` holds an invalid payload. -/
theorem zero_invalid :
    [tNzU8, tNonNull, tRefU32, tRefMutU32, tRefU8, tRefUnit, tRefAlign64Zst,
      tBoxU32, tBoxUnit, tBoxAlign64Zst, tFnPtr, tNever, tAllAbsent, tTupU32Nz, tTupUnitNever,
      tZstUninhabited, tArrNzx1, tNonZeroEnum, tResNzNz, tLargeZeroBad, tNeg16, tEmpty,
      tZstWrapper].all
      (fun ty => pStrictValid .zero ty == .invalid) = true := by
  strict_decide

/-- Uninitialized bytes are a valid value only of types without a byte that
must be initialized: zero-sized inhabited types, `MaybeUninit` of anything and
aggregates of those. -/
theorem uninit_valid :
    [tUnit, tAlign64Zst, tArrU8x0, tArrNeverx0, tArrNzx0, tMuU8, tMuBool, tMuNzU8, tMuNever,
      tMuU32, tMuRefU8, tMuGuarded, tPhantomU32, tTupUnitMuU8, tArrMuU8x4, tOptNever, tOne].all
      (fun ty => pStrictValid .uninit ty == .valid) = true := by
  strict_decide

/-- Uninitialized bytes are not a valid value of any type with a scalar:
integers, `bool`, `char`, floats, references, `Box<T>`, raw pointers and
function pointers, `NonZero<u8>`, and aggregates, arrays and enums built from
them; nor of an uninhabited type. -/
theorem uninit_invalid :
    [tU8, tU32, tBool, tChar, tF32, tRefU32, tRefUnit, tRefAlign64Zst,
      tBoxU32, tBoxUnit, tBoxAlign64Zst, tOptBoxU32, tNzU8, tNever, tAllAbsent, tTupUnitU8,
      tTupUnitNever, tZstUninhabited, tArrU8x1, tConstPtrU32, tMutPtrU32, tFnPtr, tOptU32,
      tOptNzU8, tOptBool, tOptRefU32, tOptTupU32Nz, tPresentNever, tPartialEmpty, tTagAt4,
      tOrdering, tPadded, tLargeZeroBad].all
      (fun ty => pStrictValid .uninit ty == .invalid) = true := by
  strict_decide

/-- Inhabited types (including the zero-sized `Option<!>`, `MaybeUninit<!>`
and `[!; 0]`) validate under every fill when zero-sized, and `u8` validates
when zeroed. -/
theorem inhabited_types_validate :
    [tUnit, tAlign64Zst, tOptNever, tMuNever, tArrNeverx0].all (fun ty =>
      pInhabited 8 ty == some true &&
      [PFill.zero, .uninit, .ones].all (fun fill => pStrictValid fill ty == .valid)) = true ∧
    pInhabited 8 tU8 = some true ∧ pStrictValid .zero tU8 = .valid := by
  refine ⟨?_, by decide +kernel, ?_⟩ <;> strict_decide

/-- Uninhabited types (`!`, `enum Empty {}`, `AllAbsent`, `(u8, !)`, `((), !)`,
`struct ZstUninhabited((), !)`, `[!; 1]`, `struct ZstWrapper(!)`) have no valid
value whatever the bytes are, and their layouts are flagged uninhabited. -/
theorem uninhabited_types_never_validate :
    [tNever, tEmpty, tAllAbsent, tTupU8Never, tTupUnitNever, tZstUninhabited, tArrNeverx1,
      tZstWrapper].all
      (fun ty =>
        pInhabited 8 ty == some false &&
        (match pLayoutOf ty with
         | .ok layout => layout.layout.isUninhabited
         | .error _ => false) &&
        [PFill.zero, .uninit, .ones].all (fun fill => pStrictValid fill ty == .invalid))
      = true := by
  strict_decide

/-- `0x01` bytes (what `mem::uninitialized` leaves behind outside Miri) are a
valid `u8`, `bool` (`true`), `NonZero<u8>`, function pointer, `&()`, `Box<()>`
(zero-sized pointee of align `1`: `0x0101…01` is non-null and aligned!), and
`Option<(u32, NonZero<u8>)>` (tag byte `1` at offset 4 selects `Some`), but not
a valid `char` (`0x01010101` exceeds `char::MAX`), `&u32`/`&u8`/`Box<u32>` (not
dereferenceable), `&Align64Zst`/`Box<Align64Zst>` (misaligned for align `64`),
`PartialEmpty` (tag `1` selects uninhabited `B(!)`), `PresentNever` (tag `1`
outside `0..=0`), `TagAt4` (`0x01010101` > 1), or `Option<u32>` /
`Option<&u32>` / `Option<Box<u32>>`. -/
theorem ones_validity :
    [tU8, tU32, tBool, tNzU8, tFnPtr, tConstPtrU32, tNonZeroEnum, tRefUnit, tBoxUnit,
      tOptTupU32Nz, tLargeZeroBad].all
      (fun ty => pStrictValid .ones ty == .valid) = true ∧
    [tChar, tRefU32, tRefU8, tRefAlign64Zst, tBoxU32, tBoxAlign64Zst, tOptU32, tOptRefU32,
      tOptBoxU32, tPresentNever, tPartialEmpty, tTagAt4, tNever, tAllAbsent, tTag64].all
      (fun ty => pStrictValid .ones ty == .invalid) = true := by
  constructor <;> strict_decide

/-! ### §6 results: scalar ranges (vendored `Validity.checkScalar`) -/

/-- `visit_scalar` of the integer `bits` at a `bytes`-wide scalar with valid
range `lo..=hi`: `some true` accepted, `some false` rejected as invalid bits. -/
def pCheckScalar (bytes lo hi bits : Nat) : Option Bool :=
  match Miri.Memory.Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 bits) (pSz bytes) with
  | .error _ => none
  | .ok scalar =>
    match Validity.checkScalar (MachineError := Unit) (HookState := Unit)
        ⟨pSz bytes, pRange lo hi⟩ scalar (fun _ st => .ok false st) () with
    | .ok () _ => some true
    | .error (.failure (.invalidScalarBits _ _)) _ => some false
    | .error _ _ => none

/-- The range check behind the matrix: `bool` admits `0` and `1` only;
`NonZero<u8>` everything but `0`; `char` nothing above `0x10FFFF`; the wrapping
range of `Ordering`'s tag admits `255`, `0`, `1` only. -/
theorem check_scalar_ranges :
    pCheckScalar 1 0 1 0 = some true ∧ pCheckScalar 1 0 1 1 = some true ∧
    pCheckScalar 1 0 1 2 = some false ∧
    pCheckScalar 1 1 255 0 = some false ∧ pCheckScalar 1 1 255 1 = some true ∧
    pCheckScalar 1 1 255 255 = some true ∧
    pCheckScalar 4 0 0x10FFFF 0 = some true ∧ pCheckScalar 4 0 0x10FFFF 0x110000 = some false ∧
    pCheckScalar 4 0 0x10FFFF (pOnes 4) = some false ∧
    pCheckScalar 1 255 1 255 = some true ∧ pCheckScalar 1 255 1 0 = some true ∧
    pCheckScalar 1 255 1 1 = some true ∧ pCheckScalar 1 255 1 2 = some false ∧
    pCheckScalar 8 1 (2 ^ 64 - 1) 0 = some false := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Validate a `char` with arbitrary 32-bit pattern `bits` via vendored
`ValidityVisitor.visit`. -/
def pStrictCharBits (bits : Nat) : PVerdict :=
  match pLayoutOf tChar, pAlloc (lmInit false) 4 4 [(0, 4, bits)] with
  | .ok layout, .ok (ptr, mem) =>
    let session : ValidityVisitor.Session Provenance :=
      { path := ⟨"char", #[]⟩, flags := ⟨false, false⟩, ctfeMode := none, refTracking := none
        dataBytes := none }
    match ValidityVisitor.visit pValHooks () 8 session ⟨.memory ⟨ptr, .none, none⟩, layout⟩
        { mem := mem } with
    | .ok _ _ => .valid
    | .error (.undefinedBehavior _) _ => .invalid
    | .error _ _ => .error
  | _, _ => .error

unroll_loops pStrictCharBitsU := pStrictCharBits fuel 0 with pValHooksU, pAllocU

/-- UTF-16 surrogates (`0xD800..=0xDFFF`) lie inside `char`'s scalar ABI range
`0..=0x10FFFF` (so `Validity.checkScalar` alone accepts them), while vendored
`ValidityVisitor.visit` rejects them via `Scalar.toChar`. -/
theorem char_surrogate_rejected_by_visitor_not_scalar_range :
    pCheckScalar 4 0 0x10FFFF 0xD800 = some true ∧
    pCheckScalar 4 0 0x10FFFF 0xDFFF = some true ∧
    pStrictCharBits 0xD7FF = .valid ∧
    pStrictCharBits 0xD800 = .invalid ∧
    pStrictCharBits 0xDFFF = .invalid ∧
    pStrictCharBits 0xE000 = .valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  all_goals (rw [pStrictCharBitsU.eq_src]; decide +kernel)

/-- An uninitialized read at raw-pointer type is classified by the vendored
validity code as a validity failure (`Uninit`), like at every other scalar
type: raw pointers are not exempt from initialization. -/
theorem uninit_raw_pointer_read_is_a_validity_failure :
    Validity.classifyReadError .rawPointer (.invalidUninitBytes none)
      = some (.uninitialized .rawPointer none) ∧
    Validity.classifyReadError .integer (.invalidUninitBytes none)
      = some (.uninitialized .integer none) := by
  exact ⟨rfl, rfl⟩

/-! ### §6 results: what the assertions do -/

local macro "assert_decide" : tactic => `(tactic| (rw [pAssertU.eq_src]; decide +kernel))

/-- `assert_inhabited` is exact and configuration-independent: it returns for
inhabited types and aborts for uninhabited ones. -/
theorem assert_inhabited_outcomes :
    [tU8, tUnit, tAlign64Zst, tOptNever, tMuNever, tArrNeverx0, tRefU32, tBoxU32, tNzU8].all
      (fun ty => pAssert .inhabited ty == some .returns) = true ∧
    [tNever, tEmpty, tAllAbsent, tTupU8Never, tTupUnitNever, tZstUninhabited, tArrNeverx1,
      tZstWrapper].all
      (fun ty => pAssert .inhabited ty == some .aborts) = true := by
  constructor <;> assert_decide

/-- `assert_zero_valid`: returns for the zero-valid types; aborts where a
scalar ABI range excludes zero or the type is uninhabited; and for
`[NonZero<u8>; 1]`, `Neg16`, `Result<NonZero<u8>, NonZero<u8>>` and
`LargeZeroBad` returns by default although zero is not a valid value, because
the default check does not look inside arrays, at which tag values are
declared, or at the payload of an enum. -/
theorem assert_zero_valid_outcomes :
    [tU8, tU32, tI64, tF32, tF64, tBool, tChar, tConstPtrU32, tMutPtrU32, tUnit, tOptNonNull,
      tOptBool, tOptBoxU32, tOptTupU32Nz, tPresentNever, tPartialEmpty, tTagAt4,
      tMuNzU8, tMuRefU8, tMuNever, tMuGuarded, tArrNzx0, tArrNeverx0].all
      (fun ty => pAssert .zero ty == some .returns) = true ∧
    [tNzU8, tRefU32, tRefMutU32, tRefUnit, tRefAlign64Zst, tBoxU32, tBoxUnit, tBoxAlign64Zst,
      tFnPtr, tNever, tAllAbsent, tTupU32Nz, tTupUnitNever, tZstUninhabited, tNonZeroEnum,
      tNonNull].all
      (fun ty => pAssert .zero ty == some .aborts) = true ∧
    [tArrNzx1, tNeg16, tResNzNz, tLargeZeroBad].all
      (fun ty => pAssert .zero ty == some .configurationDependent) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> assert_decide

/-- `assert_mem_uninitialized_valid`: returns for the uninit-valid types;
aborts for `char`, references and `Box<T>` whose pointee has `size > 0`
(`&u8`, `&u32`, `Box<u32>`) OR `align > 1` (`&Align64Zst`, `Box<Align64Zst>`),
`Option<u32>`, `PresentNever` (tag range `0..=0` excludes `0x01`), `TagAt4`,
and uninhabited types; and returns by default (`configurationDependent`) for
`&()` and `Box<()>` (`size == 0 && align == 1` — pass both lax check and
`0x01`-fill strict check, fail uninit!), `Option<&u32>` and `Option<Box<u32>>`
(pass lax because outer type is not `builtin_deref` and tag range contains
`0x0101…01`, fail BOTH `0x01`-fill and uninit!), `PartialEmpty` (`#[repr(C, u8)]`
tag range `0..=1` admits `0x01` even though variant `1` is uninhabited),
`Option<(u32, NonZero<u8>)>`, and scalar-range-compatible types (`u8`, `u32`,
`bool`, `f32`, raw pointers, `NonZero<u8>`, `fn()`, `((), u8)`, `[u8; 1]`). -/
theorem assert_mem_uninitialized_valid_outcomes :
    [tUnit, tAlign64Zst, tArrU8x0, tArrNeverx0, tMuU8, tMuBool, tMuNzU8, tMuNever, tMuGuarded,
      tPhantomU32, tTupUnitMuU8, tArrMuU8x4].all
      (fun ty => pAssert .uninitMitigated ty == some .returns) = true ∧
    [tChar, tRefU32, tRefMutU32, tRefU8, tRefAlign64Zst, tBoxU32, tBoxAlign64Zst, tNever,
      tAllAbsent, tTupUnitNever, tZstUninhabited, tEmpty, tOptU32, tPresentNever, tTagAt4,
      tTag64].all
      (fun ty => pAssert .uninitMitigated ty == some .aborts) = true ∧
    [tU8, tU32, tBool, tF32, tConstPtrU32, tMutPtrU32, tNzU8, tFnPtr, tRefUnit, tBoxUnit,
      tOptRefU32, tOptBoxU32, tOptTupU32Nz, tPartialEmpty, tTupUnitU8, tArrU8x1, tResNzNz,
      tLargeZeroBad].all
      (fun ty => pAssert .uninitMitigated ty == some .configurationDependent) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> assert_decide

/-- The default check never looks at the payload of an enum. The payload
scalar of a direct-tagged enum's `ScalarPair` ABI has the full range, so
`Result<NonZero<u8>, NonZero<u8>>` passes for zero and for the `0x01` fill
exactly like the `Memory`-ABI `LargeZeroBad`, although zero selects a variant
holding a `NonZero<u8>` in both. A struct keeps the ranges of its fields:
`(u32, NonZero<u8>)` fails for zero. -/
theorem lax_check_of_an_enum_sees_only_its_tag :
    pLax .zero tResNzNz = some true ∧
    pLax .uninitMitigated tResNzNz = some true ∧
    pLax .zero tLargeZeroBad = some true ∧
    pLax .zero tOptTupU32Nz = some true ∧
    pLax .zero tTupU32Nz = some false ∧
    pStrictValid .zero tResNzNz = .invalid ∧
    pStrictValid .zero tLargeZeroBad = .invalid := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_⟩ <;> strict_decide

/-- Running vendored `ValidityVisitor.visit` with `debugAssertions := true`
(`abiRanges` active on every visited aggregate, `Box`, enum, and downcast
variant) gives the exact same verdict as `debugAssertions := false` on all
75 validity fixtures across all three fills, with zero `.error` outcomes
(confirming that every `Scalar`/`ScalarPair` `backendRepr` and per-variant
by-value ABI in the table agrees with the field-level validity walk). -/
theorem strict_validity_agrees_with_debug_assertions_enabled :
    pValidityTypes.all (fun ty =>
      [PFill.zero, .uninit, .ones].all (fun fill =>
        let v := pStrictValid fill ty
        v != .error && pStrictValidDbg fill ty == v)) = true := by
  rw [pStrictValidU.eq_src, pStrictValidDbgU.eq_src]
  decide +kernel

/-- Soundness trap: `&!` and `Box<!>` have `layout.isUninhabited = false`
(matching pinned rustc `rustc_ty_utils/src/layout.rs:438-446`), so both
`assert_inhabited` (even under `-Zstrict-init-checks`) and lax
`assert_mem_uninitialized_valid` (`pointee.size == 0 && pointee.align == 1`)
return in rustc — yet NO valid value exists in Miri (`ValidityVisitor` rejects
every fill via `opsemInhabited` on `!`) or MiniRust (`PointeeInfo.inhabited =
false`). By contrast `*const !` is valid when zeroed or `0x01`-filled, and
`Trusted.decodeValueFromBytes` unsoundly accepts `0x01`-filled `&!` and
`Box<!>` because it ignores pointee inhabitedness. -/
theorem ref_and_box_to_never_split_layout_inhabited_from_validity :
    [tRefNever, tBoxNever].all (fun ty =>
      pAssert .inhabited ty == some .returns &&
      pAssert .zero ty == some .aborts &&
      pAssert .uninitMitigated ty == some .configurationDependent &&
      [PFill.zero, .uninit, .ones].all (fun fill =>
        pStrictValid fill ty == .invalid && pMrValid fill ty == some .invalid) &&
      pTrustedValid .ones ty == some .valid) = true ∧
    pStrictValid .zero tConstPtrNever = .valid ∧
    pStrictValid .ones tConstPtrNever = .valid ∧
    pStrictValid .uninit tConstPtrNever = .invalid ∧
    pMrValid .ones tConstPtrNever = some .valid ∧
    pTrustedValid .ones tConstPtrNever = some .valid := by
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · rw [pAssertU.eq_src, pStrictValidU.eq_src]; decide +kernel
  · strict_decide
  · strict_decide
  · strict_decide

/-- The lax check never rejects a value the strict check accepts: on every
fixture and for every requirement the outcome is one of the three classes, so
"aborts by default" always implies "the value would be invalid". -/
theorem lax_rejection_implies_strict_rejection :
    pValidityTypes.all (fun ty =>
      [PReq.inhabited, .zero, .uninitMitigated].all (fun req => (pAssert req ty).isSome))
      = true := by
  assert_decide

/-! ### §6 results: MiniRust and `Trusted` agree, and where they do not -/

/-- MiniRust (`decode` then `check_value`) gives the strict verdict on every
fixture it can express and for every fill, with one exception: a null function
pointer, which MiniRust's `check_value` accepts (it constrains only safe
pointers). `char` and the floats have no MiniRust type. -/
theorem minirust_validity_agreement :
    pValidityTypes.all (fun ty =>
      [PFill.zero, .uninit, .ones].all (fun fill =>
        match pMrValid fill ty with
        | none => ty == tF32 || ty == tF64 || ty == tChar
        | some verdict =>
          if ty == tFnPtr && fill == .zero then
            verdict == .valid && pStrictValid fill ty == .invalid
          else verdict == pStrictValid fill ty)) = true := by
  strict_decide

/-- Fixtures and fills on which `Trusted.decodeValueFromBytes` differs from
the strict verdict, with its answer. -/
def pTrustedDivergences : List (PTyId × PFill × PVerdict) := [
  -- No float case: every float byte string is rejected.
  (tF32, .zero, .invalid), (tF64, .zero, .invalid),
  -- No niche encoding: the null pointer niche does not decode as `None`.
  (tOptNonNull, .zero, .invalid), (tOptRefU32, .zero, .invalid),
  (tOptBoxU32, .zero, .invalid),
  -- Field and element types are decoded at layout index `0`: the `NonZero`
  -- range is lost and a zero `NonZero<u8>` is accepted.
  (tTupU32Nz, .zero, .valid), (tArrNzx1, .zero, .valid),
  -- Enum payloads are decoded as untyped byte spans.
  (tResNzNz, .zero, .valid), (tLargeZeroBad, .zero, .valid),
  -- A union nested in a tuple or array loses its layout and is decoded as a
  -- scalar, so its uninitialized bytes are rejected.
  (tTupUnitMuU8, .uninit, .invalid), (tArrMuU8x4, .uninit, .invalid)]

/-- `Trusted.decodeValueFromBytes` gives the strict verdict on zeroed and
uninitialized bytes for every fixture except the ten listed divergences,
four of which accept an invalid value. -/
theorem trusted_validity_agreement :
    pValidityTypes.all (fun ty =>
      [PFill.zero, .uninit].all (fun fill =>
        match pTrustedDivergences.find? (fun d => d.1 == ty && d.2.1 == fill) with
        | some (_, _, verdict) =>
          pTrustedValid fill ty == some verdict && pStrictValid fill ty != verdict
        | none => pTrustedValid fill ty == some (pStrictValid fill ty))) = true := by
  strict_decide

section TrustedTrap
open Trusted.Rustc.V2026_06_01

/-- The same table with `NonZero<u8>`'s layout in slot `0` instead of `u8`'s. -/
def tLayoutsNzFirst : Layout.LayoutTable :=
  { tLayouts with
    entries := (pFindBase tNzU8).toList.map tLayout ++ tLayouts.entries.drop 1 }

/-- Why `[NonZero<u8>; 1]` and `(u32, NonZero<u8>)` are accepted: the element
or field is decoded with layout index `0`, whatever layout sits there. With
`u8` in slot `0` zero is accepted; with `NonZero<u8>` in slot `0` it is
rejected. The verdict depends on an unrelated table entry. -/
theorem trusted_decode_uses_layout_slot_zero_for_elements :
    pTrustedValid .zero tArrNzx1 = some .valid ∧
    pTrustedValidIn tLayoutsNzFirst .zero tArrNzx1 = some .invalid ∧
    pTrustedValid .zero tTupU32Nz = some .valid ∧
    pTrustedValidIn tLayoutsNzFirst .zero tTupU32Nz = some .invalid ∧
    pTrustedValid .zero tNzU8 = some .invalid := by
  repeat' apply And.intro
  all_goals decide +kernel

end TrustedTrap

/-- The inhabitedness matrix under `Trusted` and MiniRust: the inhabited
fixtures (`u8`, `()`, `Option<!>`, `MaybeUninit<!>`, `[!; 0]`) decode from
zero bytes and are not flagged uninhabited; the uninhabited ones (`!`,
`enum Empty {}`, `(u8, !)`, `((), !)`, `[!; 1]`, `struct ZstWrapper(!)`) never
decode and are flagged. -/
theorem inhabitedness_matrix_trusted_and_minirust :
    [tU8, tUnit, tOptNever, tMuNever, tArrNeverx0].all (fun ty =>
      pTrustedValid .zero ty == some .valid && pMrValid .zero ty == some .valid &&
      (pFindBase ty).map (fun t => (tLayout t).isUninhabited) == some false) = true ∧
    [tNever, tEmpty, tAllAbsent, tTupU8Never, tTupUnitNever, tZstUninhabited, tArrNeverx1,
      tZstWrapper].all
      (fun ty =>
        [PFill.zero, .uninit, .ones].all (fun fill =>
          pTrustedValid fill ty == some .invalid && pMrValid fill ty == some .invalid) &&
        (pFindBase ty).map (fun t => (tLayout t).isUninhabited) == some true) = true := by
  constructor <;> decide +kernel

/-- Raw pointers under all three authorities: null is valid, uninitialized is
not. `Miri` rejects the uninitialized read at raw-pointer type, MiniRust's
pointer decode fails on an uninitialized byte, and `Trusted`'s scalar decode
rejects it. -/
theorem raw_pointer_validity_three_way :
    [tConstPtrU32, tMutPtrU32].all (fun ty =>
      pStrictValid .zero ty == .valid && pMrValid .zero ty == some .valid &&
      pTrustedValid .zero ty == some .valid &&
      pStrictValid .uninit ty == .invalid && pMrValid .uninit ty == some .invalid &&
      pTrustedValid .uninit ty == some .invalid) = true := by
  strict_decide

/-- `bool` and `char` are zero-valid under every authority that can express
them: the visitor, the scalar range, MiniRust (`bool`), `Trusted`, the lax
check, and so `assert_zero_valid::<bool>()` returns. -/
theorem bool_and_char_are_zero_valid :
    pStrictValid .zero tBool = .valid ∧ pStrictValid .zero tChar = .valid ∧
    pMrValid .zero tBool = some .valid ∧
    pTrustedValid .zero tBool = some .valid ∧ pTrustedValid .zero tChar = some .valid ∧
    pLax .zero tBool = some true ∧ pLax .zero tChar = some true ∧
    pCheckScalar 1 0 1 0 = some true := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩ <;> strict_decide

/-! ## §7. `abort_immediate` -/

/-- The dispatcher stops the machine with the abort message, with or without
a return block, and does not return to it or write anything. -/
theorem abort_immediate_stops_the_machine :
    pEval "abort_immediate" [] [] tNever none
      = .machineStop "the program aborted execution" ∧
    pEval "abort_immediate" [] [] tNever (some 1)
      = .machineStop "the program aborted execution" ∧
    (pEvalState "abort_immediate" [] [] tNever none).map (fun st => (st.returned, st.out.isSome))
      = some (false, false) ∧
    (pEvalState "abort_immediate" [] [] tNever (some 1)).map
      (fun st => (st.returned, st.out.isSome)) = some (false, false) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- `abort_immediate` does not check its argument count (it stops even when
handed an operand); the neighbouring `breakpoint` arm does, and a call with an
operand is undefined behavior there. -/
theorem abort_immediate_has_no_arity_check :
    pEval "abort_immediate" [] [pScalarOp tU32 0] tNever
      = .machineStop "the program aborted execution" ∧
    pEval "abort_immediate" [tU32] [pScalarOp tU32 0, pScalarOp tU32 1] tNever
      = .machineStop "the program aborted execution" ∧
    pEval "breakpoint" [] [] tUnit = .machineStop "trace/breakpoint trap" ∧
    pEval "breakpoint" [] [pScalarOp tU32 0] tUnit
      = .ub "intrinsic argument count mismatch" := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The pinned standard library names this intrinsic `core::intrinsics::abort`
(`core::process::abort_immediate` is a wrapper around it). The dispatcher does
not intercept `"abort"`: it reports the name as unhandled, leaving it to a MIR
fallback body that the intrinsic does not have. -/
theorem abort_is_not_intercepted_under_its_library_name :
    pEval "abort" [] [] tNever = .unhandled ∧
    pEval "abort" [] [] tNever none = .unhandled := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## §8. `float_to_int_unchecked`

Results are the raw bits of the target integer: a negative result of a signed
target is its two's complement (`-3i32` is `4294967293`). -/

/-- Finite values truncate toward zero, for signed and unsigned targets. -/
theorem float_to_int_truncates :
    pF2I tF32 tI32 0x4079999A = .ok 3 ∧
    pF2I tF32 tI32 0xC079999A = .ok 4294967293 ∧
    pF2I tF32 tI8 0x4079999A = .ok 3 ∧
    pF2I tF32 tI8 0xC079999A = .ok 253 ∧
    pF2I tF32 tI64 0xC079999A = .ok 18446744073709551613 ∧
    pF2I tF32 tIsize 0xC079999A = .ok 18446744073709551613 ∧
    pF2I tF32 tI128 0xC079999A = .ok (2 ^ 128 - 3) ∧
    pF2I tF32 tU8 0x4079999A = .ok 3 ∧
    pF2I tF32 tU32 0x4079999A = .ok 3 ∧
    pF2I tF32 tU64 0x4079999A = .ok 3 ∧
    pF2I tF32 tUsize 0x4079999A = .ok 3 ∧
    pF2I tF32 tU128 0x4079999A = .ok 3 ∧
    pF2I tF64 tI64 0x400F333333333333 = .ok 3 ∧
    pF2I tF64 tI64 0xC00F333333333333 = .ok 18446744073709551613 ∧
    pF2I tF64 tU64 0x400F333333333333 = .ok 3 ∧
    pF2I tF64 tI32 0xC00F333333333333 = .ok 4294967293 ∧
    pF2I tF64 tI8 0xC00F333333333333 = .ok 253 ∧
    pF2I tF64 tU8 0x400F333333333333 = .ok 3 ∧
    pF2I tF64 tU32 0x400F333333333333 = .ok 3 ∧
    pF2I tF64 tI128 0xC00F333333333333 = .ok (2 ^ 128 - 3) ∧
    pF2I tF64 tU128 0x46293E5939A08CEA = .ok 1000000000000000019884624838656 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Both zeros convert to `0` for signed and unsigned targets, and so does
every value of magnitude below one: `-0.9` into `u8` is `0`, not undefined
behavior. Subnormals convert to `0`. -/
theorem float_to_int_zero_and_small :
    pF2I tF32 tI8 0x00000000 = .ok 0 ∧ pF2I tF32 tI8 0x80000000 = .ok 0 ∧
    pF2I tF32 tI32 0x00000000 = .ok 0 ∧ pF2I tF32 tI32 0x80000000 = .ok 0 ∧
    pF2I tF32 tU8 0x00000000 = .ok 0 ∧ pF2I tF32 tU8 0x80000000 = .ok 0 ∧
    pF2I tF32 tU32 0x00000000 = .ok 0 ∧ pF2I tF32 tU32 0x80000000 = .ok 0 ∧
    pF2I tF64 tU64 0x8000000000000000 = .ok 0 ∧
    pF2I tF32 tU8 0xBF666666 = .ok 0 ∧
    pF2I tF32 tI8 0xBF666666 = .ok 0 ∧
    pF2I tF64 tU8 0xBFECCCCCCCCCCCCD = .ok 0 ∧
    pF2I tF32 tI32 0x00000001 = .ok 0 ∧ pF2I tF32 tU32 0x00000001 = .ok 0 ∧
    pF2I tF32 tI32 0x80000001 = .ok 0 ∧ pF2I tF32 tU32 0x80000001 = .ok 0 ∧
    pF2I tF32 tU8 0x007FFFFF = .ok 0 ∧ pF2I tF32 tU8 0x807FFFFF = .ok 0 ∧
    pF2I tF64 tI64 0x0000000000000001 = .ok 0 ∧ pF2I tF64 tU64 0x8000000000000001 = .ok 0 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Values whose truncation is the extreme of the target are in range:
`255.99f32` is `255u8`, `-128.99f32` is `-128i8`, `127.99f32` is `127i8`; and
the exact boundary floats `-2^31`, `2^31 - 128` (the largest `f32` below
`2^31`) and `2^32 - 256` (the largest `f32` below `2^32`). -/
theorem float_to_int_boundaries_in_range :
    pF2I tF32 tU8 0x437FFD71 = .ok 255 ∧
    pF2I tF32 tI8 0xC300FD71 = .ok 128 ∧
    pF2I tF32 tI8 0x42FFFAE1 = .ok 127 ∧
    pF2I tF32 tI32 0xCF000000 = .ok 2147483648 ∧
    pF2I tF32 tI32 0x4EFFFFFF = .ok 2147483520 ∧
    pF2I tF32 tU32 0x4F7FFFFF = .ok 4294967040 ∧
    pF2I tF64 tI64 0xC3E0000000000000 = .ok 9223372036854775808 ∧
    pF2I tF64 tI64 0x43DFFFFFFFFFFFFF = .ok 9223372036854774784 ∧
    pF2I tF64 tU64 0x43EFFFFFFFFFFFFF = .ok 18446744073709549568 ∧
    pF2I tF64 tU64 0x43E0000000000000 = .ok 9223372036854775808 ∧
    pF2I tF32 tU128 0x7F7FFFFF = .ok 340282346638528859811704183484516925440 ∧
    pF2I tF32 tU128 0x7F000000 = .ok (2 ^ 127) ∧
    pF2I tF32 tI128 0xFF000000 = .ok (2 ^ 127) ∧
    pF2I tF64 tU128 0x47E0000000000000 = .ok (2 ^ 127) ∧
    pF2I tF64 tI128 0xC7E0000000000000 = .ok (2 ^ 127) ∧
    pF2I tF64 tI128 0x46293E5939A08CEA = .ok 1000000000000000019884624838656 := by
  repeat' apply And.intro
  all_goals decide +kernel

def pF2IUb : PObs := .ub "float_to_int_unchecked value cannot be represented in target type"

/-- NaN of every kind (quiet, signaling, negative) and both infinities are
undefined behavior for every target. -/
theorem float_to_int_nan_and_infinity_are_ub :
    [0x7FC00000, 0x7FA00000, 0x7F800001, 0xFFC00000, 0x7F800000, 0xFF800000].all (fun bits =>
      [tI8, tI32, tI64, tI128, tU8, tU32, tU64, tU128].all
        (fun dst => pF2I tF32 dst bits == pF2IUb)) = true ∧
    [0x7FF8000000000000, 0x7FF0000000000001, 0xFFF8000000000000, 0x7FF0000000000000,
      0xFFF0000000000000].all (fun bits =>
      [tI8, tI32, tI64, tI128, tU8, tU32, tU64, tU128].all
        (fun dst => pF2I tF64 dst bits == pF2IUb)) = true := by
  constructor <;> decide +kernel

/-- Out-of-range values are undefined behavior: `-1.0` and `256.0` into `u8`,
`128.0` and `-129.0` into `i8`, `2^31` and the first `f32` below `-2^31` into
`i32`, `2^32` into `u32`, `2^63` and the first `f64` below `-2^63` into `i64`,
`2^64` into `u64`, `f32::MAX` and `2^127` into `i128`. -/
theorem float_to_int_out_of_range_is_ub :
    pF2I tF32 tU8 0xBF800000 = pF2IUb ∧
    pF2I tF32 tU8 0x43800000 = pF2IUb ∧
    pF2I tF32 tI8 0x43000000 = pF2IUb ∧
    pF2I tF32 tI8 0xC3010000 = pF2IUb ∧
    pF2I tF32 tI32 0x4F000000 = pF2IUb ∧
    pF2I tF32 tI32 0xCF000001 = pF2IUb ∧
    pF2I tF32 tU32 0x4F800000 = pF2IUb ∧
    pF2I tF32 tU32 0xC079999A = pF2IUb ∧
    pF2I tF64 tI64 0x43E0000000000000 = pF2IUb ∧
    pF2I tF64 tI64 0xC3E0000000000001 = pF2IUb ∧
    pF2I tF64 tU64 0x43F0000000000000 = pF2IUb ∧
    pF2I tF32 tI128 0x7F7FFFFF = pF2IUb ∧
    pF2I tF32 tI128 0x7F000000 = pF2IUb ∧
    pF2I tF64 tI128 0x47E0000000000000 = pF2IUb ∧
    pF2I tF64 tU128 0x47F0000000000000 = pF2IUb := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The decimal literal `-2147483776.0` is not an out-of-range `f32`: it lies
exactly between two `f32` values and rounds (ties to even) to `-2^31`, which
is `i32::MIN`. The first `f32` below `-2^31` is `-2147483904.0`. -/
theorem f32_literal_below_i32_min_rounds_into_range :
    (FloatBits.roundRatio .binary32 true 2147483776 1).toOption.map (·.bits.toNat)
      = some 0xCF000000 ∧
    (FloatBits.roundRatio .binary32 true 2147483904 1).toOption.map (·.bits.toNat)
      = some 0xCF000001 ∧
    pF2I tF32 tI32 0xCF000000 = .ok 2147483648 ∧
    pF2I tF32 tI32 0xCF000001 = pF2IUb := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- A wrong operand count or an uninitialized operand (caught by vendored
`MemoryOperand.readImmediate` as `InvalidUninitBytes`) is undefined behavior;
a non-float operand or a non-integer return type is an ill-formed program. -/
theorem float_to_int_rejected :
    pEval "float_to_int_unchecked" [tF32, tI32] [] tI32
      = .ub "intrinsic argument count mismatch" ∧
    pEval "float_to_int_unchecked" [tF32, tI32] [pScalarOp tF32 0, pScalarOp tF32 0] tI32
      = .ub "intrinsic argument count mismatch" ∧
    (pEval "float_to_int_unchecked" [tU32, tI32] [pScalarOp tU32 0] tI32).isInvalid = true ∧
    (pEval "float_to_int_unchecked" [tF32, tF32] [pScalarOp tF32 0] tF32).isInvalid = true ∧
    pEval "float_to_int_unchecked" [tF32, tI32] [pUninitOp tF32] tI32
      = .memUb (.allocation (.invalidUninitBytes none)) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Vendored `Intrinsics.eval "float_to_int_unchecked"` supports IEEE `f16`
(`binary16`) and `f128` (`binary128`), whereas `Trusted.evalFloatCast` fails
closed (`none` / `.unsupported`) on both formats in both dialects. -/
theorem float_to_int_f16_and_f128 :
    pF2I tF16 tI32 0x4300 = .ok 3 ∧
    pF2I tF16 tU8 0xB800 = .ok 0 ∧
    pF2I tF16 tU32 0x5C00 = .ok 256 ∧
    pF2I tF16 tU8 0x5C00 = pF2IUb ∧
    pF2I tF16 tU8 0x7E00 = pF2IUb ∧
    pF2I tF16 tU8 0x7C00 = pF2IUb ∧
    pF2I tF128 tI32 0x4000C000000000000000000000000000 = .ok 3 ∧
    pF2I tF128 tU8 0xBFFE0000000000000000000000000000 = .ok 0 ∧
    pF2I tF128 tU128 0x407F0000000000000000000000000000 = pF2IUb ∧
    pF2I tF128 tU8 0x7FFF8000000000000000000000000000 = pF2IUb ∧
    pF2I tF128 tU8 0x7FFF0000000000000000000000000000 = pF2IUb ∧
    tFloatToInt tF16 tI32 0x4300 = .unsupported ∧
    tFloatToInt tF128 tI32 0x4000C000000000000000000000000000 = .unsupported := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The vendored result is exactly `IntrinsicFloat.toIntegerChecked` on the
operand's bits at the target's width and signedness. -/
theorem float_to_int_is_to_integer_checked :
    IntrinsicFloat.toIntegerChecked ⟨.binary32, 0xC079999A⟩ 32 true = .ok (some (-3)) ∧
    IntrinsicFloat.toIntegerChecked ⟨.binary32, 0xC079999A⟩ 32 false = .ok none ∧
    IntrinsicFloat.toIntegerChecked ⟨.binary32, 0xBF666666⟩ 8 false = .ok (some 0) ∧
    IntrinsicFloat.toIntegerChecked ⟨.binary32, 0x437FFD71⟩ 8 false = .ok (some 255) ∧
    IntrinsicFloat.toIntegerChecked ⟨.binary32, 0x7FC00000⟩ 8 false = .ok none ∧
    IntrinsicFloat.toIntegerChecked ⟨.binary32, 0x7F800000⟩ 128 true = .ok none := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The inputs on which the two vendored implementations are compared. -/
def pF2IFixtures : List (PTyId × PTyId × Nat) := [
  (tF32, tI32, 0x4079999A), (tF32, tI32, 0xC079999A), (tF32, tU8, 0xBF666666),
  (tF32, tU8, 0x80000000), (tF32, tU8, 0x437FFD71), (tF32, tI8, 0xC300FD71),
  (tF32, tI32, 0xCF000000), (tF32, tI32, 0x4EFFFFFF), (tF32, tU32, 0x4F7FFFFF),
  (tF32, tU8, 0x7FC00000), (tF32, tU8, 0x7FA00000), (tF32, tI32, 0x7F800000),
  (tF32, tI32, 0xFF800000), (tF32, tU8, 0xBF800000), (tF32, tU8, 0x43800000),
  (tF32, tI8, 0x43000000), (tF32, tI32, 0x4F000000), (tF32, tU32, 0x4F800000),
  (tF64, tI64, 0xC00F333333333333), (tF64, tU64, 0x43F0000000000000),
  (tF32, tU128, 0x7F7FFFFF), (tF32, tI128, 0x7F7FFFFF)]

/-- The math-family dispatcher (`Math.evalIntrinsic`) has its own
`float_to_int_unchecked` arm. It computes the same value on every fixture and
is undefined behavior on the same inputs, with different messages. Through
`Intrinsics.eval` that arm is never reached: the name is matched first. -/
theorem float_to_int_math_dispatch_agrees :
    pF2IFixtures.all (fun (src, dst, bits) =>
      match pF2I src dst bits, pF2IMath src dst [pScalarOp src bits] with
      | .ok a, .ok b => a == b
      | .ub a, .ub b =>
        a == "float_to_int_unchecked value cannot be represented in target type" &&
        b == "float_to_int_unchecked cannot represent input in target type"
      | _, _ => false) = true ∧
    pF2IMath tF32 tI32 [] = .ub "incorrect number of arguments for intrinsic" ∧
    pEval "float_to_int_unchecked" [tF32, tI32] [] tI32
      = .ub "intrinsic argument count mismatch" := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## §9. `Trusted` building blocks and the dialect boundary -/

section TrustedBoundary

/-- The `core::intrinsics` paths of the 11 intrinsics, with both spellings of
the abort intrinsic. -/
def pTargetPaths : List String := [
  "core::intrinsics::size_of", "core::intrinsics::align_of", "core::intrinsics::offset_of",
  "core::intrinsics::variant_count", "core::intrinsics::needs_drop",
  "core::intrinsics::discriminant_value", "core::intrinsics::assert_inhabited",
  "core::intrinsics::assert_zero_valid", "core::intrinsics::assert_mem_uninitialized_valid",
  "core::intrinsics::abort_immediate", "core::intrinsics::abort",
  "core::intrinsics::float_to_int_unchecked"]

/-- Neither dialect classifies any of the target paths as a modeled
intrinsic; a call to one of them is not given intrinsic semantics. (Both do
classify `size_of_val`, so the check is not vacuous.) -/
theorem trusted_does_not_classify_target_intrinsics :
    pTargetPaths.all (fun path =>
      (Trusted.Rustc.V2026_06_01.MirSemantics.classifyRustIntrinsic? path).isNone &&
      (Trusted.Rustc.V2026_08_01.MirSemantics.classifyRustIntrinsic? path).isNone) = true ∧
    (Trusted.Rustc.V2026_06_01.MirSemantics.classifyRustIntrinsic?
      "core::intrinsics::size_of_val").isSome = true ∧
    (Trusted.Rustc.V2026_08_01.MirSemantics.classifyRustIntrinsic?
      "core::intrinsics::size_of_val").isSome = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Abort is already modeled, outside the intrinsic classifier:
`core::intrinsics::abort` is an aborting-panic path in both dialects. The
vendored spelling `abort_immediate` and the library wrapper
`core::process::abort_immediate` are not. -/
theorem trusted_abort_path_is_already_an_aborting_panic :
    Trusted.Rustc.V2026_06_01.MirSemantics.isAbortingPanicDefPath "core::intrinsics::abort"
      = true ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.isAbortingPanicDefPath "core::intrinsics::abort"
      = true ∧
    Trusted.Rustc.V2026_06_01.MirSemantics.isAbortingPanicDefPath
      "core::intrinsics::abort_immediate" = false ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.isAbortingPanicDefPath
      "core::intrinsics::abort_immediate" = false ∧
    Trusted.Rustc.V2026_06_01.MirSemantics.isAbortingPanicDefPath
      "core::process::abort_immediate" = false ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.isAbortingPanicDefPath
      "core::process::abort_immediate" = false := by
  repeat' apply And.intro
  all_goals decide +kernel

end TrustedBoundary

/-- The `usize` the dispatcher returns for a layout query. -/
def pUsize (obs : PObs) : TObs :=
  match obs with
  | .ok bits => .scalar bits 8
  | .ub _ | .memUb _ => .ub
  | .invalidProgram _ | .unsupported _ => .unsupported
  | _ => .other

/-- `Trusted.evalNullaryOp` and the dispatcher agree on `size_of` and
`align_of` of every sized fixture, and both refuse the unsized ones (the
dispatcher as an ill-formed program, `Trusted` as unsupported). -/
theorem trusted_nullary_size_align_agreement :
    [tU8, tU32, tUnit, tNever, tPadded, tArrU32x4, tMutPtrU32, tMuU32, tAlign64, tOptU32,
      tGuarded, tSliceU32, tStr, tDyn, tForeign].all (fun ty =>
      tNullary .sizeOf ty == pUsize (pEval "size_of" [ty] [] tUsize) &&
      tNullary .alignOf ty == pUsize (pEval "align_of" [ty] [] tUsize)) = true ∧
    tNullary .sizeOf tPadded = .scalar 8 8 ∧ tNullary .alignOf tAlign64 = .scalar 64 8 ∧
    tNullary .sizeOf tSliceU32 = .unsupported := by
  repeat' apply And.intro
  all_goals decide +kernel

section TrustedNullaryContrast
open Trusted.Rustc.V2026_06_01

/-- The same table except that `Plain`'s layout claims an alignment of `3`. -/
def tLayoutsBadAlign : Layout.LayoutTable :=
  { tLayouts with
    entries := (tLayouts.entries.zip (List.range tLayouts.entries.length)).map fun (layout, i) =>
      if some i == pIndexOf tPlain then { layout with align := ⟨3⟩ } else layout }

/-- Where they differ. A layout larger than `isize::MAX`: the dispatcher
returns its size, `Trusted` refuses both queries. A non-power-of-two
alignment can be written in a `Trusted` layout and is refused there; the
vendored `Align` cannot express it. -/
theorem trusted_nullary_rejects_oversized_and_malformed_layouts :
    pEval "size_of" [tHuge] [] tUsize = .ok (2 ^ 63) ∧
    tNullary .sizeOf tHuge = .unsupported ∧
    pEval "align_of" [tHuge] [] tUsize = .ok 1 ∧
    tNullary .alignOf tHuge = .unsupported ∧
    tNullaryIn tLayoutsBadAlign .alignOf tPlain = .unsupported ∧
    tNullaryIn tLayoutsBadAlign .sizeOf tPlain = .scalar 4 8 ∧
    tNullary .alignOf tPlain = .scalar 4 8 := by
  repeat' apply And.intro
  all_goals decide +kernel

end TrustedNullaryContrast

/-- `Trusted.evalNullaryOp (.offsetOf [(variant, field)])` and the two-operand
intrinsic agree on every in-range hop of inhabited variants (structs, tuples,
unions, multi-variant enums) and both refuse out-of-range ones. Two
differences: the dispatcher computes an offset for an array "field" (index
times stride), which `offset_of!` cannot name, and pinned rustc's
`ty_and_layout_for_variant` reconstitutes pruned uninhabited variants
(`Option<!>::Some.0`, `AllAbsent::B.1`) with offset `0`; `Trusted` refuses
both (`.unsupported`). -/
theorem trusted_offset_of_agreement :
    [(tPadded, 0, 0), (tPadded, 0, 1), (tTupU8Guarded, 0, 0), (tTupU8Guarded, 0, 1),
      (tReorderedTup, 0, 0), (tReorderedTup, 0, 1), (tReorderedTup, 0, 2),
      (tNeverWithByte, 1, 0), (tNeverWithByte, 1, 1),
      (tMuU32, 0, 0), (tMuU32, 0, 1), (tMuU32, 0, 2), (tOptU32, 1, 0), (tResNzNz, 1, 0),
      (tPadded, 0, 2), (tPadded, 1, 0), (tOptU32, 0, 0), (tOptU32, 2, 0)].all
      (fun (ty, variant, field) =>
        tNullary (.offsetOf [(variant, field)]) ty == pUsize (pOffsetOf ty variant field))
      = true ∧
    pOffsetOf tArrU32x4 0 2 = .ok 8 ∧
    tNullary (.offsetOf [(0, 2)]) tArrU32x4 = .unsupported ∧
    pOffsetOf tOptNever 1 0 = .ok 0 ∧
    tNullary (.offsetOf [(1, 0)]) tOptNever = .unsupported ∧
    pOffsetOf tAllAbsent 1 1 = .ok 0 ∧
    tNullary (.offsetOf [(1, 1)]) tAllAbsent = .unsupported ∧
    pOffsetOf tNeverWithByte 0 0 = .ok 0 ∧
    tNullary (.offsetOf [(0, 0)]) tNeverWithByte = .unsupported := by
  repeat' apply And.intro
  all_goals decide +kernel

section TrustedResolveOffsetOf
open Trusted.Rustc.V2026_06_01

/-- Direct cross-check against `Trusted.MirSemantics.resolveOffsetOfPath`:
single-hop paths match `core::intrinsics::offset_of`, while multi-hop paths
(`NestedPadded.1.1 = 4 + 4 = 8`) sum per-hop offsets across `fieldLayouts`
(legacy `NullOp.offsetOf` behavior that Track A must restrict to 1 hop for the
2-argument `offset_of` intrinsic). -/
theorem trusted_resolve_offset_of_path_multi_hop :
    (match pFindBase tNestedPadded, pFindBase tPadded with
     | some outer, some inner =>
       let resolve (path : List (Nat × Nat)) :=
         MirSemantics.resolveOffsetOfPath tLayouts
           (MirSemantics.intrinsicRigidTyByteSize [] tLayouts)
           (MirSemantics.intrinsicRigidTyAlign [] tLayouts)
           (fun _ => none) none (some (tLayout outer)) path
       let resolveInner (path : List (Nat × Nat)) :=
         MirSemantics.resolveOffsetOfPath tLayouts
           (MirSemantics.intrinsicRigidTyByteSize [] tLayouts)
           (MirSemantics.intrinsicRigidTyAlign [] tLayouts)
           (fun _ => none) none (some (tLayout inner)) path
       resolve [(0, 0)] == some 0 &&
       resolve [(0, 1)] == some 4 &&
       resolve [(0, 1), (0, 0)] == some 4 &&
       resolve [(0, 1), (0, 1)] == some 8 &&
       resolve [(0, 1), (0, 2)] == none &&
       resolveInner [(0, 1)] == some 4
     | _, _ => false) = true ∧
    pOffsetOf tNestedPadded 0 1 = .ok 4 ∧
    pOffsetOf tPadded 0 1 = .ok 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end TrustedResolveOffsetOf

section TrustedDiscriminant
open Trusted.Rustc.V2026_06_01.MirSemantics

/-- `Trusted.evalPlaceDiscriminant` on loaded values, against the dispatcher.

Agreement: `Ordering` (special-cased by its definition path) yields the
declared `i8` discriminant; `Option<u32>` yields the variant index, which is
its discriminant, at 8 bytes like `isize`; uninhabited aggregates, an
out-of-range `Ordering` scalar, an uninitialized value and an out-of-range
variant index are undefined behavior; a direct-tagged enum with an
uninitialized payload still has a discriminant and a niche-encoded one does
not.

Divergences (1, 2), and two values it answers for that a well-typed
execution should not hold (3, 4; whether either can be reached was not
established):
1. For every enum other than `Ordering`, `.aggregate` returns the variant index
   at 8 bytes, not the declared discriminant at `<T as DiscriminantKind>::Discriminant`
   width (`Neg16::A` is `0` at 8 bytes, not `65534` at 2 bytes; `NonZeroEnum::A`
   is `0` at 8 bytes, not `1` at 1 byte).
2. Non-enums return `0` at 8 bytes instead of `u8` (1 byte).
3. `.unit`: `| .unit => .ok (.scalar ⟨0, 8⟩)` ignores the place's type, so
   `tDiscr tNever .unit` is `.scalar 0 8`, not `.ub`.
4. `.scalar` at a C-like enum with discriminant gaps: only the wrapping
   `validRange` is checked, not `variantDiscriminants`, so the undeclared value
   `5` of `Neg16` (`-2, 300, 7`) is returned as `.scalar 5 2`, not `.ub`. -/
theorem trusted_discriminant_agreement_and_divergence :
    tDiscr tOrdering (.aggregate 0 []) = .scalar 255 1 ∧
    tDiscr tOrdering (.aggregate 1 []) = .scalar 0 1 ∧
    tDiscr tOrdering (.aggregate 2 []) = .scalar 1 1 ∧
    tDiscr tOptU32 (.aggregate 1 [.scalar ⟨5, 4⟩]) = .scalar 1 8 ∧
    tDiscr tOptU32 (.aggregate 1 [.uninit]) = .scalar 1 8 ∧
    tDiscr tOptNzU8 (.aggregate 1 [.uninit]) = .ub ∧
    tDiscr tEmpty (.aggregate 0 []) = .ub ∧
    tDiscr tOrdering (.scalar ⟨2, 1⟩) = .ub ∧
    tDiscr tOptU32 .uninit = .ub ∧
    tDiscr tOptU32 (.aggregate 5 []) = .ub ∧
    -- divergences and unguarded values
    tDiscr tNeg16 (.aggregate 0 []) = .scalar 0 8 ∧
    tDiscr tNeg16 (.aggregate 1 []) = .scalar 1 8 ∧
    tDiscr tNeg16 (.scalar ⟨5, 2⟩) = .scalar 5 2 ∧
    tDiscr tNonZeroEnum (.aggregate 0 []) = .scalar 0 8 ∧
    tDiscr tU32 (.scalar ⟨7, 4⟩) = .scalar 0 8 ∧
    tDiscr tPlain (.aggregate 0 [.scalar ⟨7, 4⟩]) = .scalar 0 8 ∧
    tDiscr tNever .unit = .scalar 0 8 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Layout table with `variantDiscriminants` cleared (what `rustc-capture`
currently emits: `lean_emit.rs` never populates `variantDiscriminants`). -/
def tLayoutsNoVariantDiscrs : Trusted.Rustc.V2026_06_01.Layout.LayoutTable :=
  { tLayouts with entries := tLayouts.entries.map fun l => { l with variantDiscriminants := [] } }

/-- Reachability of `evalPlaceDiscriminant`'s `.scalar` and `.unit` arms and
the effect of `rustc-capture` omitting `variantDiscriminants`:
1. `rustc-capture` lowers C-like enum constants (`ConstValue::Scalar`) as
   `ConstValue.scalar`, which `evalConstValue` turns into `Value.scalar`.
   For the exact same `Neg16::B`, `evalPlaceDiscriminant` therefore returns
   `.scalar 300 2` (2-byte declared discriminant) when loaded from a constant,
   contradicting `.scalar 1 8` (8-byte variant index) when constructed as
   `Value.aggregate 1 []`!
2. `evalByteCast` (`transmute::<i16, Neg16>(5)`) goes through
   `decodeTypedValueFromBytes` and returns `.ub` (it does not reach the gap
   `.scalar`), whereas an unvalidated `ConstValue.scalar (.int ⟨5, 2⟩)` or
   `ConstValue.zeroSized` directly reaches the `.scalar` gap and `.unit` arms.
3. Because `rustc-capture` currently omits `variantDiscriminants`, real
   captured `V2026_06_01` layouts fall back to `variantDiscriminants = []`,
   failing on `Ordering::Less` (`255`) and misdecoding `NonZeroEnum::A` (`1`)
   as variant `1` just like `V2026_08_01`. -/
theorem trusted_discriminant_const_value_reachability_and_missing_capture_metadata :
    (match evalConstValue (.scalar (.int ⟨300, 2⟩)) with
     | some v => tDiscr tNeg16 v == .scalar 300 2
     | none => false) = true ∧
    tDiscr tNeg16 (.aggregate 1 []) = .scalar 1 8 ∧
    (match evalConstValue (.scalar (.int ⟨5, 2⟩)) with
     | some v => tDiscr tNeg16 v == .scalar 5 2
     | none => false) = true ∧
    (match evalConstValue .zeroSized with
     | some v => tDiscr tNever v == .scalar 0 8
     | none => false) = true ∧
    (match tTy tI16, tTy tNeg16 with
     | some i16Ty, some neg16Ty =>
       let decls : List Trusted.Rustc.V2026_06_01.MirAst.LocalDecl :=
         [{ mutability := .not, ty := i16Ty, debugName := none }]
       let locals : List LocalSlot := [.init (.scalar ⟨5, 2⟩)]
       tObs (evalByteCast locals (.copy ⟨0, []⟩) neg16Ty emptyMemory decls tLayouts) == .ub
     | _, _ => false) = true ∧
    (match tTy tOrdering, tTy tNonZeroEnum with
     | some ordTy, some nzTy =>
       (decodeValueFromBytes 4 tLayoutsNoVariantDiscrs ordTy [.init 255 none]).isNone &&
       (match decodeValueFromBytes 4 tLayoutsNoVariantDiscrs nzTy [.init 1 none] with
        | some (.aggregate 1 []) => true
        | _ => false)
     | _, _ => false) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

end TrustedDiscriminant

/-- The dispatcher's answers for the same enums, for comparison: declared
discriminants at the discriminant type's width. -/
theorem dispatcher_discriminants_for_comparison :
    pDiscrObs false (.bytes tNeg16 2 2 [(0, 2, 65534)]) = .ok 65534 ∧
    pDiscrObs false (.bytes tNeg16 2 2 [(0, 2, 300)]) = .ok 300 ∧
    pDiscrObs false (.bytes tNonZeroEnum 1 1 [(0, 1, 1)]) = .ok 1 ∧
    (pDiscrLayout tNeg16).toOption.map (fun l => pLayoutBytes l.layout) = some 2 ∧
    (pDiscrLayout tNonZeroEnum).toOption.map (fun l => pLayoutBytes l.layout) = some 1 ∧
    (pDiscrLayout tU32).toOption.map (fun l => pLayoutBytes l.layout) = some 1 ∧
    (pDiscrLayout tOptU32).toOption.map (fun l => pLayoutBytes l.layout) = some 8 := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩ <;> discr_decide

/-- `Trusted.evalFloatCast .floatToInt` is the saturating `as` cast. It equals
`float_to_int_unchecked` wherever the intrinsic is defined, and returns a
saturated value (NaN gives `0`) exactly where the intrinsic is undefined
behavior. A model of the intrinsic must add the range check; reusing the cast
alone would turn undefined behavior into a value. -/
theorem trusted_float_cast_saturates_where_the_intrinsic_is_ub :
    pF2IFixtures.all (fun (src, dst, bits) =>
      match pF2I src dst bits, tFloatToInt src dst bits with
      | .ok a, .scalar b _ => a == b
      | .ub _, .scalar _ _ => true
      | _, _ => false) = true ∧
    tFloatToInt tF32 tU8 0x7FC00000 = .scalar 0 1 ∧
    tFloatToInt tF32 tU8 0x43800000 = .scalar 255 1 ∧
    tFloatToInt tF32 tU8 0xBF800000 = .scalar 0 1 ∧
    tFloatToInt tF32 tI8 0x43000000 = .scalar 127 1 ∧
    tFloatToInt tF32 tI32 0x7F800000 = .scalar 2147483647 4 ∧
    tFloatToInt tF32 tI32 0xFF800000 = .scalar 2147483648 4 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- `Trusted.validateLoadedValue` checks `bool` and `char` only: it rejects
`2` as a `bool` and a surrogate as a `char`, accepts `0` for both, and accepts
`0` for `NonZero<u8>`. It is not a zero-validity oracle. -/
theorem trusted_validate_loaded_value_checks_bool_and_char_only :
    tValidateLoaded tBool 0 = true ∧ tValidateLoaded tBool 1 = true ∧
    tValidateLoaded tBool 2 = false ∧
    tValidateLoaded tChar 0 = true ∧ tValidateLoaded tChar 0xD800 = false ∧
    tValidateLoaded tChar 0x110000 = false ∧
    tValidateLoaded tNzU8 0 = true := by
  repeat' apply And.intro
  all_goals decide +kernel

section TrustedRigidProtos
open Trusted.Rustc.V2026_06_01.MirAst

/-- Prototype `ensure_monomorphic_enough` check over `Trusted`'s `RigidTy`:
returns `false` on type parameters, associated aliases, and opaque `.other`
renderings so Track A fails closed before evaluating `needs_drop` or
`variant_count`. -/
def tIsMonomorphicProto : Nat → RigidTy → Bool
  | 0, _ => false
  | _, .param _ _ | _, .alias _ _ | _, .other _ => false
  | _, .bool | _, .char | _, .int _ | _, .uint _ | _, .float _ | _, .never | _, .str
  | _, .dynamic _ | _, .foreign _ => true
  | gas + 1, .tuple fields => fields.all (tIsMonomorphicProto gas)
  | gas + 1, .array elem _ | gas + 1, .slice elem | gas + 1, .ref _ elem
  | gas + 1, .rawPtr _ elem => tIsMonomorphicProto gas elem
  | gas + 1, .adt _ args | gas + 1, .fnDef _ args | gas + 1, .closure _ args =>
    args.all (tIsMonomorphicProto gas)
  | gas + 1, .fnPtr inputs output _ _ =>
    inputs.all (tIsMonomorphicProto gas) && tIsMonomorphicProto gas output

/-- Prototype `needs_drop` evaluator over `Trusted`'s `RigidTy` without ADT
drop-glue capture metadata: answers exact `false` for primitives, references,
raw pointers (even `*mut Adt`), `fn()`, `str`, `extern type`, and zero-length
arrays (even `[Adt; 0]`); answers exact `true` for `dyn Trait` (and tuples
containing `dyn Trait`); and fails closed (`none` → `.unsupported`) on any ADT,
generic parameter, alias, or `.other` type rather than unsoundly defaulting to
`false`. -/
def tNeedsDropProto : Nat → RigidTy → Option Bool
  | 0, _ => none
  | gas + 1, k =>
    if !tIsMonomorphicProto (gas + 1) k then none
    else
      match k with
      | .bool | .char | .int _ | .uint _ | .float _ | .never | .str | .foreign _
      | .fnDef _ _ | .fnPtr _ _ _ _ | .ref _ _ | .rawPtr _ _ => some false
      | .dynamic _ => some true
      | .array elem len => if len == 0 then some false else tNeedsDropProto gas elem
      | .slice elem => tNeedsDropProto gas elem
      | .tuple fields | .closure _ fields => pAnyOpt (tNeedsDropProto gas) fields
      | .adt _ _ | .param _ _ | .alias _ _ | .other _ => none

/-- Prototype `variant_count` evaluator over `Trusted`'s `RigidTy` without
declared-variant-count capture metadata: returns `some 0` for non-ADT
monomorphic types (matching pinned rustc `interpret/intrinsics.rs:273-295`),
and fails closed (`none` → `.unsupported`) for ADTs (where `TypeLayout`
cannot distinguish `Option<!>` from `enum One { A }` or `struct Plain`),
type parameters, aliases, and `.other` (which may wrap `ty::Pat`). -/
def tVariantCountProto : RigidTy → Option Nat
  | .bool | .char | .int _ | .uint _ | .float _ | .never | .str | .tuple _ | .array _ _
  | .slice _ | .ref _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ _ _ | .closure _ _
  | .dynamic _ | .foreign _ => some 0
  | .adt _ _ | .param _ _ | .alias _ _ | .other _ => none

/-- Track A blueprint verification directly on `Trusted.MirAst.RigidTy`: exact
answers where `RigidTy` suffices (`*mut Adt`, `[Adt; 0]`, primitives, `dyn`,
non-ADT `variant_count = 0`) and strict fail-closed `none` on ADTs lacking
capture metadata (`Guarded`, `Plain`, `Option<!>`, `Ordering`, `(u8, Adt)`,
`[Adt; 2]`) and generic parameters. -/
theorem trusted_rigid_ty_needs_drop_and_variant_count_proto :
    tNeedsDropProto 8 (.uint .u32) = some false ∧
    tNeedsDropProto 8 (.rawPtr .mut (.adt "proto::Guarded" [])) = some false ∧
    tNeedsDropProto 8 (.array (.adt "proto::Guarded" []) 0) = some false ∧
    tNeedsDropProto 8 (.foreign "Opaque") = some false ∧
    tNeedsDropProto 8 (.dynamic "Trait") = some true ∧
    tNeedsDropProto 8 (.tuple [.dynamic "Trait", .adt "proto::Opaque" []]) = some true ∧
    tNeedsDropProto 8 (.adt "proto::Guarded" []) = none ∧
    tNeedsDropProto 8 (.adt "proto::Plain" []) = none ∧
    tNeedsDropProto 8 (.tuple [.uint .u8, .adt "proto::Opaque" []]) = none ∧
    tNeedsDropProto 8 (.array (.adt "proto::Guarded" []) 2) = none ∧
    tNeedsDropProto 8 (.rawPtr .mut (.param 0 "T")) = none ∧
    tNeedsDropProto 8 (.array (.param 0 "T") 0) = none ∧
    tVariantCountProto (.uint .u32) = some 0 ∧
    tVariantCountProto (.tuple []) = some 0 ∧
    tVariantCountProto (.never) = some 0 ∧
    tVariantCountProto (.array (.uint .u32) 4) = some 0 ∧
    tVariantCountProto (.adt "core::option::Option" [.never]) = none ∧
    tVariantCountProto (.adt "core::cmp::Ordering" []) = none ∧
    tVariantCountProto (.param 0 "T") = none ∧
    tVariantCountProto (.other "pat") = none := by
  repeat' apply And.intro
  all_goals decide +kernel

end TrustedRigidProtos

section LaterDialect
open Trusted.Rustc.V2026_08_01

/-- Minimal `V2026_08_01` layouts pinning the two helpers whose definitions
diverge from `V2026_06_01`: `Option<NonZero<u8>>` (niche, tag at offset `0`
overlapping payload at offset `0`), `Ordering` (`255, 0, 1`), and
`NonZeroEnum` (`1, 2`). -/
def v08Layouts : Layout.LayoutTable :=
  { pointerBits := 64, isLittleEndian := true
    entries := [
      -- 0: Option<NonZero<u8>>
      { size := ⟨1⟩, align := ⟨1⟩
        backendRepr := .scalar (.initialized (.int 8 false) ⟨0, 255⟩)
        fields := .arbitrary [⟨0⟩] [0]
        variants := .multiple (.initialized (.int 8 false) ⟨0, 255⟩) 0
          [.arbitrary [] [], .arbitrary [⟨0⟩] [0]]
        isUninhabited := false },
      -- 1: Ordering (i8, Less=255, Equal=0, Greater=1)
      { size := ⟨1⟩, align := ⟨1⟩
        backendRepr := .scalar (.initialized (.int 8 true) ⟨255, 1⟩)
        fields := .arbitrary [⟨0⟩] [0]
        variants := .multiple (.initialized (.int 8 true) ⟨255, 1⟩) 0
          [.arbitrary [] [], .arbitrary [] [], .arbitrary [] []]
        isUninhabited := false },
      -- 2: NonZeroEnum (u8, A=1, B=2)
      { size := ⟨1⟩, align := ⟨1⟩
        backendRepr := .scalar (.initialized (.int 8 false) ⟨1, 2⟩)
        fields := .arbitrary [⟨0⟩] [0]
        variants := .multiple (.initialized (.int 8 false) ⟨1, 2⟩) 0
          [.arbitrary [] [], .arbitrary [] []]
        isUninhabited := false } ] }

/-- The later dialect's copies of the shared helpers behave the same on
primitives: the float cast saturates on `f32` and rejects `f16`/`f128`, `bool`
is zero-valid and not uninit-valid, and floats are not decodable at all. -/
theorem later_dialect_helpers_on_primitives :
    (MirSemantics.evalFloatCast .floatToInt (some { kind := .float .f32, layoutIdx := 0 })
        { kind := .int .i32, layoutIdx := 0 } MirSemantics.emptyLayoutTable
        (.scalar ⟨0x4F000000, 4⟩)).isSome = true ∧
    (MirSemantics.evalFloatCast .floatToInt (some { kind := .float .f16, layoutIdx := 0 })
        { kind := .int .i32, layoutIdx := 0 } MirSemantics.emptyLayoutTable
        (.scalar ⟨0x4300, 2⟩)).isNone = true ∧
    (MirSemantics.evalFloatCast .floatToInt (some { kind := .float .f128, layoutIdx := 0 })
        { kind := .int .i32, layoutIdx := 0 } MirSemantics.emptyLayoutTable
        (.scalar ⟨0x4000C000000000000000000000000000, 16⟩)).isNone = true ∧
    (MirSemantics.decodeValueFromBytes 4 MirSemantics.emptyLayoutTable
        { kind := .bool, layoutIdx := 0 } [.init 0 none]).isSome = true ∧
    (MirSemantics.decodeValueFromBytes 4 MirSemantics.emptyLayoutTable
        { kind := .bool, layoutIdx := 0 } [.uninit]).isSome = false ∧
    (MirSemantics.decodeValueFromBytes 4 MirSemantics.emptyLayoutTable
        { kind := .bool, layoutIdx := 0 } [.init 2 none]).isSome = false ∧
    (MirSemantics.decodeValueFromBytes 4 MirSemantics.emptyLayoutTable
        { kind := .float .f32, layoutIdx := 0 }
        [.init 0 none, .init 0 none, .init 0 none, .init 0 none]).isSome = false := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Concrete Lean proof of the behavioral divergences between `V2026_08_01`
and `V2026_06_01` flagged by the parity audit:
1. `V2026_08_01.decodeValueFromBytes` indexes `variantShapes` directly by
   `tagSc.bits` (no `variantDiscriminants`), so `Ordering::Less` (`255`) fails
   to decode, `NonZeroEnum::A` (`1`) misdecodes as variant `1` instead of `0`,
   and `NonZeroEnum::B` (`2`) fails to decode (whereas `V2026_06_01` decodes
   all three via `variantDiscriminants`).
2. `V2026_08_01.MirSemantics.Value` has no `.uninit` constructor (so
   `evalPlaceDiscriminant` cannot represent or guard an uninitialized payload
   behind a disjoint tag), and `V2026_08_01.evalPlaceDiscriminant` shares the
   same 8-byte variant-index divergence on `NonZeroEnum` and the same answer
   for `.unit` at type `!`. -/
theorem later_dialect_divergences_on_discriminant_and_decode :
    (MirSemantics.decodeValueFromBytes 4 v08Layouts
      { kind := .adt "core::cmp::Ordering" [], layoutIdx := 1 } [.init 255 none]).isNone = true ∧
    (match MirSemantics.decodeValueFromBytes 4 v08Layouts
        { kind := .adt "proto::NonZeroEnum" [], layoutIdx := 2 } [.init 1 none] with
     | some (.aggregate 1 []) => true
     | _ => false) = true ∧
    (MirSemantics.decodeValueFromBytes 4 v08Layouts
      { kind := .adt "proto::NonZeroEnum" [], layoutIdx := 2 } [.init 2 none]).isNone = true ∧
    (match MirSemantics.evalPlaceDiscriminant (.aggregate 0 []) [] MirSemantics.emptyMemory
        ⟨0, []⟩
        [{ mutability := .not, ty := { kind := .adt "proto::NonZeroEnum" [], layoutIdx := 2 }
           debugName := none }] v08Layouts with
     | .ok (.scalar ⟨0, 8⟩) _ _ => true
     | _ => false) = true ∧
    (match MirSemantics.evalPlaceDiscriminant .unit [] MirSemantics.emptyMemory
        ⟨0, []⟩ [{ mutability := .not, ty := { kind := .never, layoutIdx := 0 }
                   debugName := none }] v08Layouts with
     | .ok (.scalar ⟨0, 8⟩) _ _ => true
     | _ => false) = true ∧
    (match tTy tOrdering with
     | some tty =>
       match Trusted.Rustc.V2026_06_01.MirSemantics.decodeValueFromBytes 4 tLayouts tty
           [.init 255 none] with
       | some (.aggregate 0 []) => true
       | _ => false
     | none => false) = true ∧
    (match tTy tNonZeroEnum with
     | some tty =>
       match Trusted.Rustc.V2026_06_01.MirSemantics.decodeValueFromBytes 4 tLayouts tty
           [.init 1 none],
         Trusted.Rustc.V2026_06_01.MirSemantics.decodeValueFromBytes 4 tLayouts tty
           [.init 2 none] with
       | some (.aggregate 0 []), some (.aggregate 1 []) => true
       | _, _ => false
     | none => false) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

end LaterDialect

/-! ## §10. `MiniRustSpec` primitives -/

section MiniRustPrimitives
open MiniRustSpec.Gen MiniRustSpec.Interp

/-- MiniRust's `Abort` intrinsic is `throw_abort!` whatever the machine, the
arguments and the return type are: like the vendored arm, it checks nothing. -/
theorem minirust_abort_intrinsic_aborts (m : Mach) (arguments : List (Val × MiniRustSpec.Gen.Type))
    (retTy : MiniRustSpec.Gen.Type) :
    evalIntrinsic m .Abort arguments retTy = .error .abort := rfl

/-- An abort is its own stop reason: it is neither undefined behavior nor a
machine stop nor an unsupported construct. -/
theorem minirust_abort_is_a_distinct_stop :
    (MiniRustSpec.Interp.abort : Interp Unit) = .error .abort ∧
    Stop.abort ≠ .ub "the program aborted execution" ∧ Stop.abort ≠ .machineStop ∧
    Stop.abort ≠ .unsupported "abort" := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- MiniRust `decode_discriminant` on the tag bytes of a fixture enum: the
discriminant as a signed integer, or `none` for an invalid tag. -/
def pMrDiscr (ty : PTyId) (bytes : List Nat) : Option (Option Int) :=
  match pMrType 8 ty with
  | some (.Enum _ _ discriminator _ _) =>
    let data : List Byte := bytes.map fun b => .Init (UInt8.ofNat b) none
    match decodeDiscriminant
        (fun (_ : Unit) (offset : Offset) (size : MiniRustSpec.LibSpecr.Size) => do
          let slice ← subsliceWithLength data offset.bytes size.bytes
          pure (slice, ()))
        discriminator () with
    | .ok (result, _) => some result
    | .error _ => none
  | _ => none

/-- MiniRust's discriminant decoding gives the dispatcher's discriminants (as
signed integers: `Ordering::Less` is `-1`, `Neg16::A` is `-2`) and rejects the
tags the dispatcher rejects, on direct tags and niches alike. -/
theorem minirust_discriminant_agreement :
    pMrDiscr tOrdering [255] = some (some (-1)) ∧
    pMrDiscr tOrdering [0] = some (some 0) ∧
    pMrDiscr tOrdering [1] = some (some 1) ∧
    pMrDiscr tOrdering [2] = some none ∧
    pMrDiscr tNeg16 [0xFE, 0xFF] = some (some (-2)) ∧
    pMrDiscr tNeg16 [44, 1] = some (some 300) ∧
    pMrDiscr tNeg16 [5, 0] = some none ∧
    pMrDiscr tOptNzU8 [0] = some (some 0) ∧
    pMrDiscr tOptNzU8 [7] = some (some 1) ∧
    pMrDiscr tOptBool [2] = some (some 0) ∧
    pMrDiscr tOptBool [1] = some (some 1) ∧
    pMrDiscr tOptRefU32 [0, 0, 0, 0, 0, 0, 0, 0] = some (some 0) ∧
    pMrDiscr tOptRefU32 [0, 16, 0, 0, 0, 0, 0, 0] = some (some 1) ∧
    pMrDiscr tOptBoxU32 [0, 0, 0, 0, 0, 0, 0, 0] = some (some 0) ∧
    pMrDiscr tOptBoxU32 [0, 16, 0, 0, 0, 0, 0, 0] = some (some 1) ∧
    pMrDiscr tOptTupU32Nz [0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 0] = some (some 0) ∧
    pMrDiscr tOptTupU32Nz [0, 0, 0, 0, 7, 0, 0, 0] = some (some 1) ∧
    pMrDiscr tTagAt4 [0xFF, 0xFF, 0xFF, 0xFF, 1, 0, 0, 0] = some (some 1) ∧
    pMrDiscr tTagAt4 [1, 0, 0, 0, 2, 0, 0, 0] = some none ∧
    pMrDiscr tPresentNever [0, 9, 0, 0, 0, 0, 0, 0] = some (some 0) ∧
    pMrDiscr tPresentNever [1, 0, 0, 0, 9, 0, 0, 0] = some none ∧
    pMrDiscr tPartialEmpty [0, 9] = some (some 0) ∧
    pMrDiscr tOptU32 [1, 0, 0, 0] = some (some 1) ∧
    pMrDiscr tNonZeroEnum [0] = some none ∧
    pMrDiscr tNonZeroEnum [2] = some (some 2) ∧
    pMrDiscr tEmpty [] = some none ∧
    pMrDiscr tAllAbsent [] = some none := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Two divergences where MiniRust's discriminator defers rejection to payload
decoding: (1) a niche tag outside the tag's valid range (`Option<bool>` byte
`3`), and (2) an inhabited-range tag selecting an uninhabited `repr(C)`
variant (`PartialEmpty` byte `1`). In both cases Miri's `readDiscriminant`
rejects immediately (`InvalidTag` / `UninhabitedEnumVariantRead`), whereas
MiniRust's `decodeDiscriminant` returns variant `1` and `Type::decode` fails
when decoding the payload. -/
theorem minirust_discriminant_niche_out_of_range_divergence :
    pMrDiscr tOptBool [3] = some (some 1) ∧
    pDiscrObs false (.bytes tOptBool 1 1 [(0, 1, 3)]) = .ub "InvalidTag(outside valid range)" ∧
    (pMrType 8 tOptBool).map (fun ty =>
      match Type.decode ty [.Init 3 none] with
      | .ok none => true
      | _ => false) = some true ∧
    pMrDiscr tPartialEmpty [1, 0] = some (some 1) ∧
    pDiscrObs false (.bytes tPartialEmpty 2 1 [(0, 1, 1)]) = .ub "UninhabitedEnumVariantRead(1)" ∧
    (pMrType 8 tPartialEmpty).map (fun ty =>
      match Type.decode ty [.Init 1 none, .Init 0 none] with
      | .ok none => true
      | _ => false) = some true := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
    discr_decide

/-- `encode` then `decode` returns the value. -/
def pMrRoundTrip (ty : PTyId) (value : Val) : Bool :=
  match pMrType 8 ty with
  | some mty =>
    match Type.encode mty value with
    | .ok bytes =>
      match Type.decode mty bytes with
      | .ok (some _) => true
      | _ => false
    | .error _ => false
  | none => false

/-- The first byte `encode` produces. -/
def pMrFirstByte (ty : PTyId) (value : Val) : Option Nat :=
  match pMrType 8 ty with
  | some mty =>
    match Type.encode mty value with
    | .ok (.Init byte _ :: _) => some byte.toNat
    | _ => none
  | none => none

/-- `Type::encode` writes the tag the layout prescribes and `Type::decode`
reads the value back: `Ordering::Less` is the byte `255`, `Neg16::A` starts
with `0xFE`, `Option<NonZero<u8>>::None` is the niche byte `0`, `Some(7)` is
`7`, `Option<bool>::None` is the niche byte `2`. Encoding a zero
`NonZero<u8>` succeeds bytewise but the result does not decode. -/
theorem minirust_encode_decode :
    pMrRoundTrip tU32 (.Int 5) = true ∧
    pMrRoundTrip tBool (.Bool true) = true ∧
    pMrRoundTrip tOrdering (.Variant (-1) (.Tuple [])) = true ∧
    pMrFirstByte tOrdering (.Variant (-1) (.Tuple [])) = some 255 ∧
    pMrRoundTrip tNeg16 (.Variant (-2) (.Tuple [])) = true ∧
    pMrFirstByte tNeg16 (.Variant (-2) (.Tuple [])) = some 0xFE ∧
    pMrRoundTrip tOptU32 (.Variant 1 (.Tuple [.Int 7])) = true ∧
    pMrRoundTrip tOptNzU8 (.Variant 0 (.Tuple [])) = true ∧
    pMrFirstByte tOptNzU8 (.Variant 0 (.Tuple [])) = some 0 ∧
    pMrRoundTrip tOptNzU8 (.Variant 1 (.Tuple [.Tuple [.Variant 0 (.Tuple [.Int 7])]])) = true ∧
    pMrFirstByte tOptNzU8 (.Variant 1 (.Tuple [.Tuple [.Variant 0 (.Tuple [.Int 7])]]))
      = some 7 ∧
    pMrRoundTrip tOptBool (.Variant 0 (.Tuple [])) = true ∧
    pMrFirstByte tOptBool (.Variant 0 (.Tuple [])) = some 2 ∧
    pMrRoundTrip tOptTupU32Nz (.Variant 0 (.Tuple [])) = true ∧
    pMrRoundTrip tOptTupU32Nz
      (.Variant 1 (.Tuple [.Tuple [.Int 42, .Tuple [.Variant 0 (.Tuple [.Int 7])]]])) = true ∧
    pMrRoundTrip tTagAt4 (.Variant 1 (.Tuple [.Int 99])) = true ∧
    pMrRoundTrip tPresentNever (.Variant 0 (.Tuple [.Int 9])) = true ∧
    pMrRoundTrip tNzU8 (.Tuple [.Variant 0 (.Tuple [.Int 0])]) = false := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- MiniRust has no float type and no `char`: those fixtures have no MiniRust
encoding, so a float-to-int conversion has no MiniRust counterpart and
correspondence for it must fail closed. Every other scalar and `Box<T>` has one. -/
theorem minirust_has_no_float_or_char :
    (pMrType 8 tF32).isNone = true ∧ (pMrType 8 tF64).isNone = true ∧
    (pMrType 8 tChar).isNone = true ∧
    [tU8, tI32, tU128, tBool, tConstPtrU32, tRefU32, tBoxU32, tBoxUnit, tOptTupU32Nz,
      tFnPtr, tUnit, tNever].all
      (fun ty => (pMrType 8 ty).isSome) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

end MiniRustPrimitives

/-! ### CTFE pointer niche results -/

/-- At compile-time provenance a pointer tag takes the `erasedPointer` branch
of `readDiscriminant`: `Option<&u32>` holding a pointer is `Some` when the
pointer cannot be null and an invalid tag when it may be; an integer tag is
`None` for zero and `Some` otherwise. A pointer in a direct integer tag is an
invalid tag. On the machine neither pointer branch is reachable (§5). -/
theorem discriminant_ctfe_pointer_niche :
    pCtfeDiscr false tOptRefU32 (pCtfePtr 0) = .ok 1 ∧
    pCtfeDiscr false tOptRefU32 (pCtfePtr 4) = .ok 1 ∧
    pCtfeDiscr true tOptRefU32 (pCtfePtr 0) = .ub "InvalidTag(pointer niche)" ∧
    pCtfeDiscr false tTag64 (pCtfePtr 0) = .ub "InvalidTag(pointer)" ∧
    (match Miri.Memory.Scalar.fromUInt (Prov := AllocId) 0 (Size.ofBytes 8) with
     | .ok zero => pCtfeDiscr false tOptRefU32 zero == .ok 0
     | .error _ => false) = true ∧
    (match Miri.Memory.Scalar.fromUInt (Prov := AllocId) 4096 (Size.ofBytes 8) with
     | .ok address => pCtfeDiscr false tOptRefU32 address == .ok 1
     | .error _ => false) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

/-! ## §11. Coverage and axiom audit -/

open Lean in
/-- For each of the 11 intrinsics, theorems of this file that pin it. -/
def pCoverage : List (String × List Name) := [
  ("size_of", [``size_of_sized, ``size_of_rejected, ``size_of_trusts_layout_beyond_isize_max,
    ``trusted_nullary_size_align_agreement,
    ``trusted_nullary_rejects_oversized_and_malformed_layouts]),
  ("align_of", [``align_of_sized, ``align_of_rejected, ``trusted_nullary_size_align_agreement,
    ``trusted_nullary_rejects_oversized_and_malformed_layouts]),
  ("offset_of", [``offset_of_fields, ``offset_of_rejected, ``offset_of_reads_operands_first,
    ``trusted_offset_of_agreement, ``trusted_resolve_offset_of_path_multi_hop]),
  ("variant_count", [``variant_count_table, ``variant_count_rejected,
    ``variant_count_is_not_layout_derivable, ``variant_count_matches_layout,
    ``trusted_rigid_ty_needs_drop_and_variant_count_proto]),
  ("needs_drop", [``needs_drop_false, ``needs_drop_true, ``needs_drop_rejected,
    ``needs_drop_rule, ``trusted_rigid_ty_needs_drop_and_variant_count_proto]),
  ("discriminant_value", [``discriminant_c_like, ``discriminant_niche,
    ``discriminant_reads_only_the_tag, ``discriminant_non_enum, ``discriminant_invalid_pointer,
    ``discriminant_uninhabited, ``discriminant_invalid_tag, ``discriminant_tree_borrows,
    ``discriminant_tree_borrows_failure_is_tree_access, ``discriminant_ctfe_pointer_niche,
    ``vendored_read_immediate_reads_scalar_pair_skipping_padding,
    ``read_hook_agrees_with_the_vendored_machine_hook,
    ``trusted_discriminant_agreement_and_divergence,
    ``trusted_discriminant_const_value_reachability_and_missing_capture_metadata,
    ``later_dialect_divergences_on_discriminant_and_decode, ``minirust_discriminant_agreement,
    ``minirust_discriminant_niche_out_of_range_divergence]),
  ("assert_inhabited", [``assert_intrinsics_are_no_ops_in_the_dispatcher,
    ``assert_intrinsics_write_nothing, ``inhabited_types_validate,
    ``uninhabited_types_never_validate, ``layout_uninhabited_flags_are_structural,
    ``inhabitedness_matrix_trusted_and_minirust, ``assert_inhabited_outcomes,
    ``ref_and_box_to_never_split_layout_inhabited_from_validity]),
  ("assert_zero_valid", [``assert_intrinsics_are_no_ops_in_the_dispatcher, ``zero_valid,
    ``zero_invalid, ``assert_zero_valid_outcomes, ``lax_check_of_an_enum_sees_only_its_tag,
    ``bool_and_char_are_zero_valid,
    ``char_surrogate_rejected_by_visitor_not_scalar_range,
    ``minirust_validity_agreement, ``trusted_validity_agreement,
    ``trusted_decode_uses_layout_slot_zero_for_elements, ``check_scalar_ranges,
    ``strict_validity_agrees_with_debug_assertions_enabled]),
  ("assert_mem_uninitialized_valid", [``assert_intrinsics_are_no_ops_in_the_dispatcher,
    ``uninit_valid, ``uninit_invalid, ``ones_validity,
    ``assert_mem_uninitialized_valid_outcomes, ``raw_pointer_validity_three_way,
    ``uninit_raw_pointer_read_is_a_validity_failure,
    ``lax_rejection_implies_strict_rejection]),
  ("abort_immediate", [``abort_immediate_stops_the_machine,
    ``abort_immediate_has_no_arity_check, ``abort_is_not_intercepted_under_its_library_name,
    ``trusted_abort_path_is_already_an_aborting_panic, ``minirust_abort_intrinsic_aborts,
    ``minirust_abort_is_a_distinct_stop]),
  ("float_to_int_unchecked", [``float_to_int_truncates, ``float_to_int_zero_and_small,
    ``float_to_int_boundaries_in_range, ``float_to_int_nan_and_infinity_are_ub,
    ``float_to_int_out_of_range_is_ub, ``f32_literal_below_i32_min_rounds_into_range,
    ``float_to_int_rejected, ``float_to_int_f16_and_f128,
    ``float_to_int_is_to_integer_checked, ``float_to_int_math_dispatch_agrees,
    ``trusted_float_cast_saturates_where_the_intrinsic_is_ub,
    ``later_dialect_helpers_on_primitives, ``minirust_has_no_float_or_char])]

/-! The audit below fails the build unless: every constant of this file is a
safe declaration that depends on no axiom beyond `propext`, `Quot.sound` and
`Classical.choice` and refers to no compiler auxiliary for recursion; the
coverage table lists exactly the 11 intrinsics and only theorems of this file;
for each intrinsic, the statement of at least one listed theorem reaches the
vendored `Intrinsics.eval` through the definitions of this file and mentions
the intrinsic's name as a string (so the table cannot be satisfied by theorems
about something else); and the auditor itself rejects a constant that is a
forbidden axiom. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns := `Anneal.Mir.TypeAssertDiscriminantProtoTests
  let standard : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  -- The compiler's auxiliary for a recursive definition; it is not a kernel
  -- dependency of anything unless something refers to it.
  let isCompilerAux (name : Name) : Bool :=
    name.components.any (fun part => part.toString.endsWith "_unsafe_rec")
  -- `stated` counts the theorems written in this file (direct children of the
  -- namespace); `generated` counts the equation and unfolding lemmas Lean
  -- derives for its definitions. Both are audited.
  let mut stated : Nat := 0
  let mut generated : Nat := 0
  let mut axiomFree : Nat := 0
  let mut constants : Nat := 0
  let mut compilerAux : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    if isCompilerAux c then
      compilerAux := compilerAux + 1
      continue
    constants := constants + 1
    if info.isUnsafe then throwError "audit: {c} is not a safe declaration"
    for dep in info.getUsedConstantsAsSet.toList do
      if isCompilerAux dep then
        throwError "audit: {c} refers to the compiler auxiliary {dep}"
    let used ← liftCoreM <| Lean.collectAxioms c
    for a in used do
      unless standard.contains a do
        throwError "audit: {c} depends on the non-standard axiom {a}"
    if ns.isPrefixOf c then
      if let .thmInfo _ := info then
        if c.getPrefix == ns then
          stated := stated + 1
          if used.isEmpty then axiomFree := axiomFree + 1
        else
          generated := generated + 1
  let expected : List String := [
    "size_of", "align_of", "offset_of", "variant_count", "needs_drop", "discriminant_value",
    "assert_inhabited", "assert_zero_valid", "assert_mem_uninitialized_valid",
    "abort_immediate", "float_to_int_unchecked"]
  unless pCoverage.map (·.1) == expected do
    throwError "audit: the coverage table does not list exactly the 11 intrinsics"
  let mut covering : Nat := 0
  for (intrinsic, names) in pCoverage do
    if names.isEmpty then throwError "audit: no theorem covers {intrinsic}"
    for name in names do
      match env.constants.map₂.find? name with
      | some (.thmInfo _) => covering := covering + 1
      | _ => throwError "audit: {name} (covering {intrinsic}) is not a theorem of this file"
  -- Dispatcher reach. For each constant of this file: the constants and string
  -- literals that its statement (and, for a definition, its body) mentions.
  let mut uses : Std.HashMap Name (Array Name × Array String) := {}
  for (c, info) in env.constants.map₂.toList do
    let exprs : List Expr := match info with
      | .defnInfo d => [d.type, d.value]
      | other => [other.type]
    let mut consts : Array Name := #[]
    let mut lits : Array String := #[]
    for e in exprs do
      consts := consts ++ e.getUsedConstants
      let found ← liftCoreM do
        let acc ← IO.mkRef (#[] : Array String)
        e.forEach fun sub => do
          if let .lit (.strVal v) := sub then acc.modify (·.push v)
        acc.get
      lits := lits ++ found
    uses := uses.insert c (consts, lits)
  let dispatcher := ``Miri.Interpreter.Intrinsics.eval
  let mentions := uses
  -- Whether the statement of `start` reaches the dispatcher, and whether it
  -- mentions the string `needle`, through the definitions of this file.
  let walk (start : Name) (needle : String) : Option (Bool × Bool) := Id.run do
    let mut seen : NameSet := NameSet.empty.insert start
    let mut todo : List Name := [start]
    let mut runsDispatcher := false
    let mut namesIntrinsic := false
    for _ in [0:1000000] do
      match todo with
      | [] => break
      | c :: rest =>
        todo := rest
        if c == dispatcher then runsDispatcher := true
        if let some (consts, lits) := mentions[c]? then
          if lits.contains needle then namesIntrinsic := true
          for d in consts do
            unless seen.contains d do
              seen := seen.insert d
              todo := d :: todo
    if todo.isEmpty then some (runsDispatcher, namesIntrinsic) else none
  let mut reach : List String := []
  for (intrinsic, names) in pCoverage do
    let mut reaching : Nat := 0
    for name in names do
      match walk name intrinsic with
      | some (true, true) => reaching := reaching + 1
      | some _ => pure ()
      | none => throwError "audit: dependency walk of {name} did not finish"
    if reaching == 0 then
      throwError "audit: no theorem listed for {intrinsic} runs the vendored dispatcher on it"
    reach := reach ++ [s!"{intrinsic} {reaching}/{names.length}"]
  -- Also verify that every core vendored/MiniRust engine is genuinely reached
  -- by the relevant covering theorems through the definitions of this file.
  let reaches (start target : Name) : Option Bool := Id.run do
    let mut seen : NameSet := NameSet.empty.insert start
    let mut todo : List Name := [start]
    let mut hit := false
    for _ in [0:1000000] do
      match todo with
      | [] => break
      | c :: rest =>
        todo := rest
        if c == target then hit := true
        if let some (consts, _) := mentions[c]? then
          for d in consts do
            unless seen.contains d do
              seen := seen.insert d
              todo := d :: todo
    if todo.isEmpty then some hit else none
  let requiredEngines : List (String × Name) := [
    ("discriminant_value", ``Miri.Interpreter.readImmediate),
    ("discriminant_value", ``Miri.Interpreter.Discriminant.readDiscriminant),
    ("discriminant_value", ``MiniRustSpec.Interp.decodeDiscriminant),
    ("assert_inhabited", ``Miri.Interpreter.ValidityVisitor.visit),
    ("assert_zero_valid", ``Miri.Interpreter.ValidityVisitor.visit),
    ("assert_zero_valid", ``Miri.Memory.Validity.checkScalar),
    ("assert_mem_uninitialized_valid", ``Miri.Interpreter.ValidityVisitor.visit),
    ("abort_immediate", ``MiniRustSpec.Interp.evalIntrinsic),
    ("float_to_int_unchecked", ``Miri.Interpreter.IntrinsicFloat.toIntegerChecked),
    ("float_to_int_unchecked", ``Miri.Interpreter.Math.evalIntrinsic)]
  for (intrinsic, engine) in requiredEngines do
    let names := (pCoverage.find? (fun entry => entry.1 == intrinsic)).map (·.2) |>.getD []
    let mut hits : Nat := 0
    for name in names do
      match reaches name engine with
      | some true => hits := hits + 1
      | some false => pure ()
      | none => throwError "audit: engine-reach walk of {name} did not finish"
    if hits == 0 then
      throwError "audit: no theorem listed for {intrinsic} reaches {engine}"
  -- The walks must tell a dispatcher theorem from a table-only one, one
  -- intrinsic's name from another's, and a validity-visitor theorem from a
  -- size-query theorem.
  unless walk ``size_of_sized "size_of" == some (true, true)
      && walk ``size_of_sized "align_of" == some (true, false)
      && walk ``layout_uninhabited_flags_are_structural "size_of" == some (false, false)
      && reaches ``zero_valid ``Miri.Interpreter.ValidityVisitor.visit == some true
      && reaches ``size_of_sized ``Miri.Interpreter.ValidityVisitor.visit == some false
      && reaches ``discriminant_c_like ``Miri.Interpreter.readImmediate == some true do
    throwError "audit self-test: the dispatcher/engine reach walk is wrong"
  -- The auditor must notice a forbidden axiom and a compiler auxiliary when
  -- there is one.
  let forbidden : List Name := [
    Name.mkSimple "sorryAx",
    Name.mkStr (Name.mkSimple "Lean") "ofReduceBool",
    Name.mkStr (Name.mkSimple "Lean") "trustCompiler"]
  for name in forbidden do
    unless env.contains name do throwError "audit self-test: {name} is not a known constant"
    let used ← liftCoreM <| Lean.collectAxioms name
    if used.all standard.contains then
      throwError "audit self-test: {name} was not detected"
  unless isCompilerAux (Name.mkStr `Foo "_unsafe_rec") && !isCompilerAux `Foo.rec do
    throwError "audit self-test: the compiler-auxiliary detector is wrong"
  if stated < 60 then throwError "audit: only {stated} stated theorems seen"
  logInfo (m!"proto audit: {constants} safe constants; {stated} stated theorems " ++
    m!"({axiomFree} axiom-free) and {generated} generated lemmas; " ++
    m!"{covering} coverage entries over 11 intrinsics; " ++
    m!"{pBaseTypes.length} table types, {pValidityTypes.length} validity fixtures; " ++
    m!"{compilerAux} compiler auxiliaries referenced by none; " ++
    m!"axioms ⊆ [propext, Quot.sound, Classical.choice]\n" ++
    m!"dispatcher reach (listed theorems whose statement runs Intrinsics.eval on the name): " ++
    m!"{", ".intercalate reach}")

end Anneal.Mir.TypeAssertDiscriminantProtoTests
