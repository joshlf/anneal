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
import Anneal.DualCorrespondenceBundle

/-!
# Episode 1 interface freeze: type-query, validity-assertion, discriminant, abort, and float-to-int intrinsics (`Anneal.Mir.TypeAssertDiscriminantBundle`)

Frozen observation domain, case catalog, Trusted execution runner, and
parameterized dual-authority glue for the eleven compiler intrinsics whose
ground semantics live in `Trusted.Rustc.V2026_06_01.MirSemantics.Terminators`
and (in lockstep) `Trusted.Rustc.V2026_08_01.MirSemantics.Terminators`:
`size_of`, `align_of`, `offset_of`, `variant_count`, `needs_drop`,
`assert_inhabited`, `assert_zero_valid`, `assert_mem_uninitialized_valid`,
`discriminant_value`, `abort_immediate` (plus `core::intrinsics::abort`), and
`float_to_int_unchecked`.

* **§1 Observation domain**: `TadNormalObs` (normal returns: a scalar, `()`,
  or an abort), `TadObs` (verdicts), `TadObsRep`, and the constructive
  `tadCodec : CodecLaws TadNormalObs TadObsRep` with tight `ValidRep` and
  malformed-wire rejection.
* **§2–§3 Fixtures**: `116` shared `CapturedMir` fixtures, written once
  and instantiated verbatim in both dialects (`TadV06`, `TadV08`).
* **§4 Trusted runner**: `tadTrustedObserve` / `tadTrustedV08Observe` execute
  the *unmodified* `stepMirFn` of each dialect in `basic` mode (every `retag`
  erased) and `treeBorrows` mode. Kernel-checked tables pin every raw outcome
  (so fuel exhaustion and external calls are visibly absent), the out-of-range
  cells fail closed, V06/V08 lockstep parity holds on every case except the
  five documented `V2026_06_01`-only tag-table cases (`60, 61, 65, 68, 97`),
  the only mode-sensitive cell is the Tree Borrows `discriminant_value` flip
  (case `63`: `255` in `basic`, UB in `treeBorrows`), and universal
  constructive theorems prove `laxRejectsValidityFill = true →
  strictAcceptsValidityFill = false` across ALL types and layouts in both
  dialects.
* **§5 Classification** (`TadCaseClass`): full three-way agreement,
  Trusted + LeanMiri (MiniRust fails closed: floats, `char`, type queries,
  non-enum discriminants, F18 `&!`/`Box<!>` layout-inhabitedness), the
  intentional F2 split on failing `assert_*` (Trusted aborts like CTFE/codegen;
  LeanMiri's dispatcher is a no-op), Trusted-only cells (including wrong-arity
  `size_of`/`abort_immediate` and wrong-width `offset_of` where vendored
  reference interpreters do not raise UB), honest fail-closed `.unsupported`
  boundaries, and out-of-range.
* **§6 Authorities and bundles**: `TadMrAuthority` / `TadLmAuthority` with
  gated table certificates, the constructive corpus layer, `mkTadDualBundle`,
  per-domain bundles, and the witness projections Episode 2 instantiates.
* **§7 Audit**: every constant of this module has axioms within
  `[propext, Quot.sound]`, no `sorryAx`, no `Lean.ofReduceBool`, and no
  `._unsafe_rec` auxiliary; the bundle builders reach the real `stepMirFn` of
  both dialects; direct imports are exactly `Lean`, `Trusted`, and
  `Anneal.DualCorrespondenceBundle`.
-/

namespace Anneal.Mir.TypeAssertDiscriminantBundle

set_option Elab.async false

open Anneal.DualCorrespondenceBundle

/-! ## §1. Frozen observation domain and constructive `CodecLaws` -/

/-- Normal-return observations: a scalar result (`bits`, `width` in bytes), the
unit result of a passing `assert_*`, or a process abort (`abort_immediate`,
`core::intrinsics::abort`, or a failing `assert_*`). -/
inductive TadNormalObs : Type where
  | scalar (bits : Nat) (width : Nat)
  | unit
  | abort
  deriving DecidableEq, Repr

/-- Verdict of one complete execution. -/
inductive TadObs : Type where
  | returns (o : TadNormalObs)
  | undefinedBehavior
  | unsupported
  deriving DecidableEq, Repr

/-- Tagged wire representation `(tag, bits, width)`. -/
abbrev TadObsRep : Type := Nat × Nat × Nat

/-- Canonical encoding: unused slots are `0`. -/
def tadEncode : TadNormalObs → TadObsRep
  | .scalar b w => (0, b, w)
  | .unit => (1, 0, 0)
  | .abort => (2, 0, 0)

/-- Decoding rejects unknown tags and non-zero padding. -/
def tadDecode : TadObsRep → Option TadNormalObs
  | (0, b, w) => some (.scalar b w)
  | (1, 0, 0) => some .unit
  | (2, 0, 0) => some .abort
  | _ => none

/-- Structural validity of a wire triple (independent of `tadDecode`). -/
def tadValidRep : TadObsRep → Prop
  | (0, _, _) => True
  | (1, 0, 0) => True
  | (2, 0, 0) => True
  | _ => False

theorem tadEncode_decode_of_valid (b : TadObsRep) (a : TadNormalObs)
    (hv : tadValidRep b) (hd : tadDecode b = some a) : tadEncode a = b := by
  rcases b with ⟨t, x, y⟩
  match t, x, y with
  | 0, _, _ => cases hd; rfl
  | 1, 0, 0 => cases hd; rfl
  | 1, _ + 1, _ => exact False.elim hv
  | 1, 0, _ + 1 => exact False.elim hv
  | 2, 0, 0 => cases hd; rfl
  | 2, _ + 1, _ => exact False.elim hv
  | 2, 0, _ + 1 => exact False.elim hv
  | _ + 3, _, _ => exact False.elim hv

/-- Constructive `CodecLaws TadNormalObs TadObsRep` (`[propext, Quot.sound]`). -/
def tadCodec : CodecLaws TadNormalObs TadObsRep where
  encode := tadEncode
  decode := tadDecode
  ValidRep := tadValidRep
  decode_encode := fun a => by cases a <;> rfl
  encode_valid := fun a => by cases a <;> exact True.intro
  encode_decode_of_valid := tadEncode_decode_of_valid

/-- `ValidRep` is tight: every valid wire triple decodes. -/
theorem tadCodec_tight : tadCodec.TightValidRep := by
  intro b hv
  rcases b with ⟨t, x, y⟩
  match t, x, y with
  | 0, x, y => exact ⟨.scalar x y, rfl⟩
  | 1, 0, 0 => exact ⟨.unit, rfl⟩
  | 1, _ + 1, _ => exact False.elim hv
  | 1, 0, _ + 1 => exact False.elim hv
  | 2, 0, 0 => exact ⟨.abort, rfl⟩
  | 2, _ + 1, _ => exact False.elim hv
  | 2, 0, _ + 1 => exact False.elim hv
  | _ + 3, _, _ => exact False.elim hv

/-- Encoding is injective. -/
theorem tadCodec_encode_injective {a₁ a₂ : TadNormalObs}
    (h : tadEncode a₁ = tadEncode a₂) : a₁ = a₂ :=
  tadCodec.encode_injective h

/-- Malformed wire triples are rejected by both `tadDecode` and `tadValidRep`. -/
theorem tadCodec_rejects_malformed :
    tadDecode (1, 1, 0) = none ∧ tadDecode (1, 0, 1) = none ∧ tadDecode (2, 7, 0) = none ∧
    tadDecode (2, 0, 7) = none ∧ tadDecode (3, 0, 0) = none ∧ tadDecode (99, 1, 2) = none ∧
    ¬ tadValidRep (1, 1, 0) ∧ ¬ tadValidRep (1, 0, 1) ∧ ¬ tadValidRep (2, 7, 0) ∧
    ¬ tadValidRep (2, 0, 7) ∧ ¬ tadValidRep (3, 0, 0) ∧ ¬ tadValidRep (99, 1, 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, id, id, id⟩

/-! ## §2. Raw Trusted outcomes -/

/-- Raw terminal outcome of a bounded Trusted run (finer than `TadObs`, so that
fuel exhaustion, external calls, panics, and non-scalar returns stay visible). -/
inductive TadRaw : Type where
  | ret (o : TadNormalObs)
  | retOther
  | panic
  | ub
  | unsupported
  | extCall
  | outOfFuel
  | outOfRange
  deriving DecidableEq, Repr

/-- Verdict of a raw outcome: only genuine returns, UB, and fail-closed
`.unsupported` are verdicts; every other raw outcome (fuel exhaustion, external
calls, panics, unrecognized return values, out-of-range) is folded into
`.unsupported` (the kernel tables show none of them occurs in range). -/
def TadRaw.verdict : TadRaw → TadObs
  | .ret o => .returns o
  | .ub => .undefinedBehavior
  | _ => .unsupported

/-- Step budget of every Trusted execution. -/
def tadFuel : Nat := 24

/-- Number of canonical cases. -/
def tadCaseCount : Nat := 116

/-! ## §3. Shared fixtures -/

/-! ### `V2026_06_01` fixtures (shared text, instantiated for both dialects) -/

namespace TadV06

open Trusted.Rustc.V2026_06_01 Trusted.Rustc.V2026_06_01.MirAst Trusted.Rustc.V2026_06_01.Layout

@[reducible] def fSpan : String := "tad.rs:1:1"
@[reducible] def fSt (k : StatementKind) : Statement := { kind := k, span := fSpan }
@[reducible] def fBb (stmts : List StatementKind) (term : TerminatorKind) : BasicBlockData :=
  { statements := stmts.map fSt, terminator := { kind := term, span := fSpan }, isCleanup := false }
@[reducible] def fDecl (ty : Ty) : LocalDecl := { mutability := .mut, ty, debugName := none }
@[reducible] def fLoc (i : Nat) (proj : List ProjectionElem := []) : Place :=
  { local_ := i, projection := proj }

/-- Attach a declared tag table (`V2026_06_01` records `variantDiscriminants`). -/
def withTagTable (l : TypeLayout) (t : List Nat) : TypeLayout := { l with variantDiscriminants := t }

/-- Scalar layout helper. -/
def fScalarLayout (sz : Nat) (prim : PrimitiveKind) (lo hi : Nat) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨sz⟩,
    backendRepr := .scalar (.initialized prim { start := lo, end_ := hi }),
    fields := .primitive, variants := .single 0, isUninhabited := false }

def lU8 : TypeLayout := fScalarLayout 1 (.int 8 false) 0 255
def lU32 : TypeLayout := fScalarLayout 4 (.int 32 false) 0 4294967295
def lUnit : TypeLayout :=
  { size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
def lRawPtr : TypeLayout := fScalarLayout 8 (.pointer 0) 0 18446744073709551615
def lRef : TypeLayout := fScalarLayout 8 (.pointer 0) 1 18446744073709551615
def lU64 : TypeLayout := fScalarLayout 8 (.int 64 false) 0 18446744073709551615
def lBool : TypeLayout := fScalarLayout 1 (.int 8 false) 0 1
def lI8 : TypeLayout := fScalarLayout 1 (.int 8 true) 0 255
def lChar : TypeLayout := fScalarLayout 4 (.int 32 false) 0 1114111
def lGuarded : TypeLayout :=
  { size := ⟨4⟩, align := ⟨4⟩,
    backendRepr := .scalar (.initialized (.int 32 false) { start := 0, end_ := 4294967295 }),
    fields := .arbitrary [⟨0⟩] [0], variants := .single 0, isUninhabited := false,
    fieldLayouts := [1] }
/-- `(u8, u32)` (reordered by rustc: `u32` first). -/
def lPairU8U32 : TypeLayout :=
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .scalarPair
      (.initialized (.int 8 false) { start := 0, end_ := 255 })
      (.initialized (.int 32 false) { start := 0, end_ := 4294967295 }),
    fields := .arbitrary [⟨4⟩, ⟨0⟩] [1, 0], variants := .single 0, isUninhabited := false,
    fieldLayouts := [0, 1] }
/-- `#[repr(align(64))] struct Align64Zst;` -/
def lAlign64Zst : TypeLayout :=
  { size := ⟨0⟩, align := ⟨64⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
/-- `NonZero<u8>` (`u8 is 1..` pattern field). -/
def lNonZeroU8 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 1, end_ := 255 }),
    fields := .arbitrary [⟨0⟩] [0], variants := .single 0, isUninhabited := false,
    fieldLayouts := [15] }
/-- `(u32, NonZero<u8>)`. -/
def lPairU32NonZero : TypeLayout :=
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .scalarPair
      (.initialized (.int 32 false) { start := 0, end_ := 4294967295 })
      (.initialized (.int 8 false) { start := 1, end_ := 255 }),
    fields := .arbitrary [⟨0⟩, ⟨4⟩] [0, 1], variants := .single 0, isUninhabited := false,
    fieldLayouts := [1, 12] }
/-- `[NonZero<u8>; 1]`. -/
def lArrNonZero1 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .array ⟨1⟩ 1, variants := .single 0, isUninhabited := false,
    fieldLayouts := [12] }
/-- The `u8 is 1..` pattern type inside `NonZero<u8>`. -/
def lU8NonZeroPat : TypeLayout := fScalarLayout 1 (.int 8 false) 1 255
/-- `Result<NonZero<u8>, NonZero<u8>>` (direct tag; full-range payload scalar). -/
def lResultNz : TypeLayout :=
  { size := ⟨2⟩, align := ⟨1⟩, backendRepr := .scalarPair
      (.initialized (.int 8 false) { start := 0, end_ := 1 })
      (.initialized (.int 8 false) { start := 0, end_ := 255 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 0, end_ := 1 }) 0
      [.arbitrary [⟨1⟩] [0], .arbitrary [⟨1⟩] [0]],
    isUninhabited := false }
/-- `MaybeUninit<u32>`. -/
def lMaybeUninitU32 : TypeLayout :=
  { size := ⟨4⟩, align := ⟨4⟩, backendRepr := .scalar (.union (.int 32 false)),
    fields := .union 2, variants := .single 0, isUninhabited := false, fieldLayouts := [2, 1] }
/-- `MaybeUninit<u8>`. -/
def lMaybeUninitU8 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩, backendRepr := .scalar (.union (.int 8 false)),
    fields := .union 2, variants := .single 0, isUninhabited := false, fieldLayouts := [2, 0] }
/-- `((), MaybeUninit<u8>)`. -/
def lUnitMaybeUninitU8 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩, backendRepr := .scalar (.union (.int 8 false)),
    fields := .arbitrary [⟨0⟩, ⟨0⟩] [0, 1], variants := .single 0, isUninhabited := false,
    fieldLayouts := [2, 18] }
/-- `Option<u32>` (direct `u32` tag `0..=1`; declared tags `[0, 1]`). -/
def lOptionU32 : TypeLayout :=
  withTagTable
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .scalarPair
      (.initialized (.int 32 false) { start := 0, end_ := 1 })
      (.union (.int 32 false)),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 32 false) { start := 0, end_ := 1 }) 0
      [.arbitrary [] [], .arbitrary [⟨4⟩] [0]],
    isUninhabited := false } [0, 1]
/-- `[MaybeUninit<u8>; 4]`. -/
def lArrMaybeUninitU8x4 : TypeLayout :=
  { size := ⟨4⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .array ⟨1⟩ 4, variants := .single 0, isUninhabited := false, fieldLayouts := [18] }
/-- `core::cmp::Ordering` (`#[repr(i8)]`, `-1 / 0 / 1`). -/
def lOrdering : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 true) { start := 255, end_ := 1 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 true) { start := 255, end_ := 1 }) 0
      [.arbitrary [] [], .arbitrary [] [], .arbitrary [] []],
    isUninhabited := false }
/-- `#[repr(u8)] enum NonZeroEnum { A = 1, B = 2 }` (no captured tag table). -/
def lNonZeroEnum : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 1, end_ := 2 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 1, end_ := 2 }) 0
      [.arbitrary [] [], .arbitrary [] []],
    isUninhabited := false }
/-- `#[repr(i16)] enum Neg16 { A = -2, B = 300 }` (declared tags `[65534, 300]`). -/
def lNeg16 : TypeLayout :=
  withTagTable
  { size := ⟨2⟩, align := ⟨2⟩,
    backendRepr := .scalar (.initialized (.int 16 true) { start := 65534, end_ := 300 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 16 true) { start := 65534, end_ := 300 }) 0
      [.arbitrary [] [], .arbitrary [] []],
    isUninhabited := false } [65534, 300]
/-- `(u8, Guarded, u8)` (genuinely reordered: offsets `[4, 0, 5]`). -/
def lReorderedTup : TypeLayout :=
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .arbitrary [⟨4⟩, ⟨0⟩, ⟨5⟩] [1, 0, 2], variants := .single 0, isUninhabited := false,
    fieldLayouts := [0, 9, 0] }
/-- `Option<NonZero<u8>>` (niche-encoded: the tag lies in the `Some` field). -/
def lOptionNonZeroU8 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 0, end_ := 255 }) 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]],
    isUninhabited := false }
def lI16 : TypeLayout := fScalarLayout 2 (.int 16 true) 0 65535
def lI32 : TypeLayout := fScalarLayout 4 (.int 32 true) 0 4294967295
def lI128 : TypeLayout :=
  { size := ⟨16⟩, align := ⟨16⟩,
    backendRepr := .scalar (.initialized (.int 128 true)
      { start := 0, end_ := 340282366920938463463374607431768211455 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def lF32 : TypeLayout := fScalarLayout 4 (.float 32) 0 4294967295
def lF64 : TypeLayout := fScalarLayout 8 (.float 64) 0 18446744073709551615
/-- `PresentNever` (`enum { A(u8), B(u32, !) }`: tag range `0..=0`, declared tags `[0, 1]`). -/
def lPresentNever : TypeLayout :=
  withTagTable
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 0, end_ := 0 }) 0
      [.arbitrary [⟨1⟩] [0], .arbitrary [⟨4⟩, ⟨8⟩] [0, 1]],
    isUninhabited := false } [0, 1]
/-- `struct ZstUninhabited((), !)`. -/
def lZstUninhabited : TypeLayout :=
  { size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩, ⟨0⟩] [0, 1], variants := .single 0, isUninhabited := true,
    fieldLayouts := [2, 2] }
/-- `Box<T>` (non-null pointer layout, inhabited even for `Box<!>`, F18). -/
def lBox : TypeLayout :=
  { size := ⟨8⟩, align := ⟨8⟩,
    backendRepr := .scalar (.initialized (.pointer 0) { start := 1, end_ := 18446744073709551615 }),
    fields := .arbitrary [⟨0⟩] [0], variants := .single 0, isUninhabited := false,
    fieldLayouts := [4] }
/-- `Option<!>` (`Variants::Single { index: 0 }`, size `0`, align `1`). -/
def lOptionNever : TypeLayout :=
  { size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
/-- Synthetic `TagAt4`: direct `u32` tag `0..=1` at non-zero byte offset `4` (F7). -/
def lTagAt4 : TypeLayout :=
  withTagTable
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .arbitrary [⟨4⟩] [0],
    variants := .multiple (.initialized (.int 32 false) { start := 0, end_ := 1 }) 0
      [.arbitrary [] [], .arbitrary [] []],
    isUninhabited := false } [0, 1]
/-- `#[repr(C, u8)] enum PartialEmpty { A(u8), B(!) }` (tag range `0..=1`, variant 1 uninhabited). -/
def lPartialEmpty : TypeLayout :=
  withTagTable
  { size := ⟨2⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 0, end_ := 1 }) 0
      [.arbitrary [⟨1⟩] [0], .arbitrary [⟨1⟩] [0]],
    isUninhabited := false } [0, 1]

/-- Shared layout table (index = position). -/
def tadLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries := [lU8, lU32, lUnit, lRawPtr, lRef, lU64, lBool, lI8, lChar, lGuarded,
                lPairU8U32, lAlign64Zst, lNonZeroU8, lPairU32NonZero, lArrNonZero1,
                lU8NonZeroPat, lResultNz, lMaybeUninitU32, lMaybeUninitU8, lUnitMaybeUninitU8,
                lOptionU32, lArrMaybeUninitU8x4, lOrdering, lNonZeroEnum, lNeg16,
                lReorderedTup, lOptionNonZeroU8, lI16, lI32, lI128, lF32, lF64, lPresentNever,
                lZstUninhabited, lBox, lOptionNever, lTagAt4, lPartialEmpty] }

@[reducible] def rGuarded : RigidTy := .adt "tad::Guarded" []
@[reducible] def rAlign64Zst : RigidTy := .adt "tad::Align64Zst" []
@[reducible] def rNonZeroU8 : RigidTy := .adt "core::num::NonZero" [.uint .u8]
@[reducible] def rResultNz : RigidTy := .adt "core::result::Result" [rNonZeroU8, rNonZeroU8]
@[reducible] def rMaybeUninitU32 : RigidTy := .adt "core::mem::MaybeUninit" [.uint .u32]
@[reducible] def rMaybeUninitU8 : RigidTy := .adt "core::mem::MaybeUninit" [.uint .u8]
@[reducible] def rOptionU32 : RigidTy := .adt "core::option::Option" [.uint .u32]
@[reducible] def rOrdering : RigidTy := .adt "core::cmp::Ordering" []
@[reducible] def rNonZeroEnum : RigidTy := .adt "tad::NonZeroEnum" []
@[reducible] def rNeg16 : RigidTy := .adt "tad::Neg16" []
@[reducible] def rOptionNonZeroU8 : RigidTy := .adt "core::option::Option" [rNonZeroU8]
@[reducible] def rOpaque : RigidTy := .adt "tad::OpaqueAdt" []
@[reducible] def rPresentNever : RigidTy := .adt "tad::PresentNever" []
@[reducible] def rZstUninhabited : RigidTy := .adt "tad::ZstUninhabited" []
@[reducible] def rBoxU32 : RigidTy := .adt "alloc::boxed::Box" [.uint .u32]
@[reducible] def rBoxUnit : RigidTy := .adt "alloc::boxed::Box" [.tuple []]
@[reducible] def rBoxNever : RigidTy := .adt "alloc::boxed::Box" [.never]
@[reducible] def rOptionNever : RigidTy := .adt "core::option::Option" [.never]
@[reducible] def rTagAt4 : RigidTy := .adt "tad::TagAt4" []
@[reducible] def rPartialEmpty : RigidTy := .adt "tad::PartialEmpty" []
@[reducible] def rDyn : RigidTy := .dynamic "tad::OpaqueTrait"

@[reducible] def tyU8 : Ty := { kind := .uint .u8, layoutIdx := 0 }
@[reducible] def tyU32 : Ty := { kind := .uint .u32, layoutIdx := 1 }
@[reducible] def tyUnit : Ty := { kind := .tuple [], layoutIdx := 2 }
@[reducible] def tyUsize : Ty := { kind := .uint .usize, layoutIdx := 5 }
@[reducible] def tyIsize : Ty := { kind := .int .isize, layoutIdx := 5 }
@[reducible] def tyBool : Ty := { kind := .bool, layoutIdx := 6 }
@[reducible] def tyI8 : Ty := { kind := .int .i8, layoutIdx := 7 }
@[reducible] def tyI16 : Ty := { kind := .int .i16, layoutIdx := 27 }
@[reducible] def tyI32 : Ty := { kind := .int .i32, layoutIdx := 28 }
@[reducible] def tyI64 : Ty := { kind := .int .i64, layoutIdx := 5 }
@[reducible] def tyI128 : Ty := { kind := .int .i128, layoutIdx := 29 }
@[reducible] def tyU128 : Ty := { kind := .uint .u128, layoutIdx := 29 }
@[reducible] def tyF32 : Ty := { kind := .float .f32, layoutIdx := 30 }
@[reducible] def tyF64 : Ty := { kind := .float .f64, layoutIdx := 31 }
@[reducible] def tyNever : Ty := { kind := .never, layoutIdx := 2 }
@[reducible] def tyGuarded : Ty := { kind := rGuarded, layoutIdx := 9 }
@[reducible] def tyOrdering : Ty := { kind := rOrdering, layoutIdx := 22 }
@[reducible] def tyNonZeroEnum : Ty := { kind := rNonZeroEnum, layoutIdx := 23 }
@[reducible] def tyNeg16 : Ty := { kind := rNeg16, layoutIdx := 24 }
@[reducible] def tyOptionU32 : Ty := { kind := rOptionU32, layoutIdx := 20 }
@[reducible] def tyOptionNonZeroU8 : Ty := { kind := rOptionNonZeroU8, layoutIdx := 26 }
@[reducible] def tyPresentNever : Ty := { kind := rPresentNever, layoutIdx := 32 }
@[reducible] def tyBoxU32 : Ty := { kind := rBoxU32, layoutIdx := 34 }
@[reducible] def tyBoxUnit : Ty := { kind := rBoxUnit, layoutIdx := 34 }
@[reducible] def tyBoxNever : Ty := { kind := rBoxNever, layoutIdx := 34 }
@[reducible] def tyOptionNever : Ty := { kind := rOptionNever, layoutIdx := 35 }
@[reducible] def tyTagAt4 : Ty := { kind := rTagAt4, layoutIdx := 36 }
@[reducible] def tyPartialEmpty : Ty := { kind := rPartialEmpty, layoutIdx := 37 }
@[reducible] def tyRefOf (pointee : RigidTy) : Ty := { kind := .ref .not pointee, layoutIdx := 4 }
@[reducible] def tyMutRefOf (pointee : RigidTy) : Ty := { kind := .ref .mut pointee, layoutIdx := 4 }

/-- Layout witnesses: one never-initialized local of each compound type whose
compiler layout a fixture queries (`findDeclLayoutForRigidTy` scans the body's
local declarations). -/
def witnessDecls : List Ty :=
  [ { kind := .tuple [.uint .u8, .uint .u32], layoutIdx := 10 },
    { kind := rAlign64Zst, layoutIdx := 11 },
    { kind := rNonZeroU8, layoutIdx := 12 },
    { kind := .tuple [.uint .u32, rNonZeroU8], layoutIdx := 13 },
    { kind := .array rNonZeroU8 1, layoutIdx := 14 },
    { kind := rResultNz, layoutIdx := 16 },
    { kind := rMaybeUninitU32, layoutIdx := 17 },
    { kind := rMaybeUninitU8, layoutIdx := 18 },
    { kind := .tuple [.tuple [], rMaybeUninitU8], layoutIdx := 19 },
    tyOptionU32,
    { kind := .array rMaybeUninitU8 4, layoutIdx := 21 },
    tyOrdering, tyNonZeroEnum, tyNeg16,
    { kind := .tuple [.uint .u8, rGuarded, .uint .u8], layoutIdx := 25 },
    tyOptionNonZeroU8, tyGuarded, tyPresentNever,
    { kind := rZstUninhabited, layoutIdx := 33 },
    tyBoxU32, tyBoxUnit, tyBoxNever, tyOptionNever, tyTagAt4, tyPartialEmpty ]

/-- Number of witness locals (locals `1 .. witnessCount`). -/
def witnessCount : Nat := 25

/-- First local index after the return place and the witnesses. -/
@[reducible] def wl (k : Nat) : Nat := witnessCount + 1 + k

def fFnAbi : FnAbi :=
  { args := [], ret := { layout := lU32, mode := .direct }, conv := .rust, canUnwind := false }

/-- Body with return type `retTy`, the shared witnesses, `extra` locals, and
global allocations `allocs`. -/
def fBodyWithAllocs (name : String) (retTy : Ty) (extra : List Ty)
    (blocks : List BasicBlockData) (allocs : List CapturedAllocation) : CapturedMir :=
  { defPath := name, phase := .runtimePostCleanup, role := .subject, argCount := 0,
    localDecls := (retTy :: witnessDecls ++ extra).map fDecl, basicBlocks := blocks,
    fnAbi := fFnAbi, layouts := tadLayouts, allocations := allocs }

/-- Body with return type `retTy`, the shared witnesses, and `extra` locals. -/
def fBody (name : String) (retTy : Ty) (extra : List Ty) (blocks : List BasicBlockData) :
    CapturedMir :=
  fBodyWithAllocs name retTy extra blocks []

@[reducible] def fFnOp (path : String) (tys : List RigidTy := []) : Operand :=
  .constant { ty := { kind := .fnDef path tys, layoutIdx := 0 }, val := .zeroSized }
@[reducible] def fConst (ty : Ty) (bits width : Nat) : Operand :=
  .constant { ty, val := .scalar (.int ⟨bits, width⟩) }
@[reducible] def fPtrConst (pointee : RigidTy) (allocId offsetBytes : Nat) : Operand :=
  .constant { ty := tyRefOf pointee, val := .scalar (.ptr { allocId, offsetBytes } 8) }

/-- `_0 = path::<tys>(args)` then return. -/
def fCallRet (name : String) (retTy : Ty) (extra : List Ty) (pre : List StatementKind)
    (path : String) (tys : List RigidTy) (args : List Operand) : CapturedMir :=
  fBody name retTy extra
    [fBb pre (.call (fFnOp path tys) args (fLoc 0) (some 1) .continue_),
     fBb [] .return_]

/-- `_0 = path::<tys>(args)` with global allocations `allocs`, then return. -/
def fCallRetAllocs (name : String) (retTy : Ty) (allocs : List CapturedAllocation)
    (path : String) (tys : List RigidTy) (args : List Operand) : CapturedMir :=
  fBodyWithAllocs name retTy []
    [fBb [] (.call (fFnOp path tys) args (fLoc 0) (some 1) .continue_),
     fBb [] .return_]
    allocs

/-- Diverging call `path::<tys>(args)` (no return target). -/
def fCallDiv (name : String) (tys : List RigidTy) (path : String) (args : List Operand) :
    CapturedMir :=
  fBody name tyUnit []
    [fBb [] (.call (fFnOp path tys) args (fLoc 0) none .continue_)]

/-- `_0 = path::<tys>()` then return. -/
def fNullary (name : String) (retTy : Ty) (path : String) (tys : List RigidTy) : CapturedMir :=
  fCallRet name retTy [] [] path tys []

/-- `discriminant_value::<T>(&x)` with `x : xTy := init`. -/
def fDiscr (name : String) (retTy xTy : Ty) (init : Rvalue) (tArg : RigidTy) : CapturedMir :=
  fCallRet name retTy [xTy, tyRefOf xTy.kind]
    [.storageLive (wl 0), .storageLive (wl 1),
     .assign (fLoc (wl 0)) init,
     .assign (fLoc (wl 1)) (.ref .shared (fLoc (wl 0)))]
    "core::intrinsics::discriminant_value" [tArg] [.copy (fLoc (wl 1))]

@[reducible] def pSizeOf : String := "core::intrinsics::size_of"
@[reducible] def pAlignOf : String := "core::intrinsics::align_of"
@[reducible] def pOffsetOf : String := "core::intrinsics::offset_of"
@[reducible] def pVariantCount : String := "core::intrinsics::variant_count"
@[reducible] def pNeedsDrop : String := "core::intrinsics::needs_drop"
@[reducible] def pAssertInh : String := "core::intrinsics::assert_inhabited"
@[reducible] def pAssertZero : String := "core::intrinsics::assert_zero_valid"
@[reducible] def pAssertUninit : String := "core::intrinsics::assert_mem_uninitialized_valid"
@[reducible] def pFloatToInt : String := "core::intrinsics::float_to_int_unchecked"

/-- `float_to_int_unchecked::<F, I>(bits)` with a `fBytes`-byte float constant. -/
def fF2I (name : String) (fTy iTy : Ty) (fBytes bits : Nat) : CapturedMir :=
  fCallRet name iTy [] [] pFloatToInt [fTy.kind, iTy.kind] [fConst fTy bits fBytes]

/-- Every type queried by the validity fixtures (cases `25 .. 56` and
`90 .. 96`), checked under both fills by `tad_validity_lax_strict_exclusive`. -/
def validityTypes : List RigidTy :=
  [.uint .u32, .bool, .char, rNonZeroU8, .ref .not (.uint .u32), .fnPtr [] (.tuple []) .safe .rust,
   .tuple [.uint .u32, rNonZeroU8], .array rNonZeroU8 1, rResultNz, rMaybeUninitU32, rAlign64Zst,
   .rawPtr .not (.uint .u8), .float .f32, .uint .u8, .ref .not (.tuple []), .ref .not .never,
   rMaybeUninitU8, .tuple [.tuple [], rMaybeUninitU8], rOptionU32, .array rMaybeUninitU8 4,
   .ref .not rAlign64Zst, .never, .tuple [.uint .u8, .never], rZstUninhabited, .ref .not (.uint .u8),
   .array .never 0, .array .never 1, rOpaque, .rawPtr .not (.param 0 "T"), .rawPtr .not rDyn,
   rPresentNever, rTagAt4, rBoxU32, rBoxUnit, rBoxNever, rPartialEmpty]

/-- Local declarations shared by every fixture body (the layout witnesses). -/
def validityDecls : List LocalDecl := witnessDecls.map fDecl

/-- Case 0 (`sizeOf`): `size_of::<u32>() = 4`. -/
def case0 : CapturedMir :=
  fNullary "tad::c0" tyUsize pSizeOf [.uint .u32]

/-- Case 1 (`sizeOf`): `size_of::<(u8, u32)>() = 8` (compiler layout). -/
def case1 : CapturedMir :=
  fNullary "tad::c1" tyUsize pSizeOf [.tuple [.uint .u8, .uint .u32]]

/-- Case 2 (`sizeOf`): `size_of::<Align64Zst>() = 0` (zerocopy-shaped ZST). -/
def case2 : CapturedMir :=
  fNullary "tad::c2" tyUsize pSizeOf [rAlign64Zst]

/-- Case 3 (`sizeOf`): `size_of::<[u8]>()` fails closed (unsized). -/
def case3 : CapturedMir :=
  fNullary "tad::c3" tyUsize pSizeOf [.slice (.uint .u8)]

/-- Case 4 (`sizeOf`): `size_of::<u32>(1u8)` is UB (wrong arity). -/
def case4 : CapturedMir :=
  fCallRet "tad::c4" tyUsize [] [] pSizeOf [.uint .u32] [fConst tyU8 1 1]

/-- Case 5 (`alignOf`): `align_of::<u64>() = 8`. -/
def case5 : CapturedMir :=
  fNullary "tad::c5" tyUsize pAlignOf [.uint .u64]

/-- Case 6 (`alignOf`): `align_of::<Align64Zst>() = 64` (zerocopy-shaped). -/
def case6 : CapturedMir :=
  fNullary "tad::c6" tyUsize pAlignOf [rAlign64Zst]

/-- Case 7 (`alignOf`): `align_of::<(u8, u32)>() = 4`. -/
def case7 : CapturedMir :=
  fNullary "tad::c7" tyUsize pAlignOf [.tuple [.uint .u8, .uint .u32]]

/-- Case 8 (`alignOf`): `align_of::<str>()` fails closed (unsized). -/
def case8 : CapturedMir :=
  fNullary "tad::c8" tyUsize pAlignOf [.str]

/-- Case 9 (`offsetOf`): `offset_of::<(u8, Guarded, u8)>(0, 2) = 5` (reordered layout). -/
def case9 : CapturedMir :=
  fCallRet "tad::c9" tyUsize [] [] pOffsetOf [.tuple [.uint .u8, rGuarded, .uint .u8]] [fConst tyU32 0 4, fConst tyU32 2 4]

/-- Case 10 (`offsetOf`): `offset_of::<(u8, u32)>(0, 0) = 4`. -/
def case10 : CapturedMir :=
  fCallRet "tad::c10" tyUsize [] [] pOffsetOf [.tuple [.uint .u8, .uint .u32]] [fConst tyU32 0 4, fConst tyU32 0 4]

/-- Case 11 (`offsetOf`): `offset_of::<MaybeUninit<u32>>(0, 1) = 0` (union). -/
def case11 : CapturedMir :=
  fCallRet "tad::c11" tyUsize [] [] pOffsetOf [rMaybeUninitU32] [fConst tyU32 0 4, fConst tyU32 1 4]

/-- Case 12 (`offsetOf`): `offset_of::<(u8, u32)>(0, 5)` fails closed (no field 5). -/
def case12 : CapturedMir :=
  fCallRet "tad::c12" tyUsize [] [] pOffsetOf [.tuple [.uint .u8, .uint .u32]] [fConst tyU32 0 4, fConst tyU32 5 4]

/-- Case 13 (`offsetOf`): `offset_of` with a `u64` variant operand is UB. -/
def case13 : CapturedMir :=
  fCallRet "tad::c13" tyUsize [] [] pOffsetOf [.tuple [.uint .u8, .uint .u32]] [fConst tyUsize 0 8, fConst tyU32 1 4]

/-- Case 14 (`offsetOf`): `offset_of::<Option<u32>>(1, 0) = 4` (enum variant). -/
def case14 : CapturedMir :=
  fCallRet "tad::c14" tyUsize [] [] pOffsetOf [rOptionU32] [fConst tyU32 1 4, fConst tyU32 0 4]

/-- Case 15 (`variantCount`): `variant_count::<u32>() = 0`. -/
def case15 : CapturedMir :=
  fNullary "tad::c15" tyUsize pVariantCount [.uint .u32]

/-- Case 16 (`variantCount`): `variant_count::<Option<u32>>()` fails closed (ADT). -/
def case16 : CapturedMir :=
  fNullary "tad::c16" tyUsize pVariantCount [rOptionU32]

/-- Case 17 (`variantCount`): `variant_count::<T>()` fails closed (generic). -/
def case17 : CapturedMir :=
  fNullary "tad::c17" tyUsize pVariantCount [.param 0 "T"]

/-- Case 18 (`needsDrop`): `needs_drop::<u32>() = false`. -/
def case18 : CapturedMir :=
  fNullary "tad::c18" tyBool pNeedsDrop [.uint .u32]

/-- Case 19 (`needsDrop`): `needs_drop::<dyn Trait>() = true`. -/
def case19 : CapturedMir :=
  fNullary "tad::c19" tyBool pNeedsDrop [rDyn]

/-- Case 20 (`needsDrop`): `needs_drop::<(OpaqueAdt, dyn Trait)>() = true` (existential). -/
def case20 : CapturedMir :=
  fNullary "tad::c20" tyBool pNeedsDrop [.tuple [rOpaque, rDyn]]

/-- Case 21 (`needsDrop`): `needs_drop::<[OpaqueAdt; 0]>() = false`. -/
def case21 : CapturedMir :=
  fNullary "tad::c21" tyBool pNeedsDrop [.array rOpaque 0]

/-- Case 22 (`needsDrop`): `needs_drop::<OpaqueAdt>()` fails closed (no drop-glue facts). -/
def case22 : CapturedMir :=
  fNullary "tad::c22" tyBool pNeedsDrop [rOpaque]

/-- Case 23 (`needsDrop`): `needs_drop::<[T; 0]>()` fails closed (generic, checked first). -/
def case23 : CapturedMir :=
  fNullary "tad::c23" tyBool pNeedsDrop [.array (.param 0 "T") 0]

/-- Case 24 (`needsDrop`): `needs_drop::<*mut OpaqueAdt>() = false` (`verus#3633`). -/
def case24 : CapturedMir :=
  fNullary "tad::c24" tyBool pNeedsDrop [.rawPtr .mut rOpaque]

/-- Case 25 (`assertInhabited`): `assert_inhabited::<u8>()` returns. -/
def case25 : CapturedMir :=
  fNullary "tad::c25" tyUnit pAssertInh [.uint .u8]

/-- Case 26 (`assertInhabited`): `assert_inhabited::<!>()` aborts. -/
def case26 : CapturedMir :=
  fNullary "tad::c26" tyUnit pAssertInh [.never]

/-- Case 27 (`assertInhabited`): `assert_inhabited::<&!>()` returns (layout-inhabited, F18). -/
def case27 : CapturedMir :=
  fNullary "tad::c27" tyUnit pAssertInh [.ref .not .never]

/-- Case 28 (`assertInhabited`): diverging `assert_inhabited::<(u8, !)>()` aborts. -/
def case28 : CapturedMir :=
  fCallDiv "tad::c28" [.tuple [.uint .u8, .never]] pAssertInh []

/-- Case 29 (`assertInhabited`): diverging passing `assert_inhabited::<u8>()` is UB. -/
def case29 : CapturedMir :=
  fCallDiv "tad::c29" [.uint .u8] pAssertInh []

/-- Case 30 (`assertInhabited`): `assert_inhabited::<OpaqueAdt>()` fails closed (no layout). -/
def case30 : CapturedMir :=
  fNullary "tad::c30" tyUnit pAssertInh [rOpaque]

/-- Case 31 (`assertInhabited`): `assert_inhabited::<ZstUninhabited>()` aborts (layout). -/
def case31 : CapturedMir :=
  fNullary "tad::c31" tyUnit pAssertInh [rZstUninhabited]

/-- Case 32 (`assertZeroValid`): `assert_zero_valid::<u32>()` returns. -/
def case32 : CapturedMir :=
  fNullary "tad::c32" tyUnit pAssertZero [.uint .u32]

/-- Case 33 (`assertZeroValid`): `assert_zero_valid::<bool>()` returns (F4). -/
def case33 : CapturedMir :=
  fNullary "tad::c33" tyUnit pAssertZero [.bool]

/-- Case 34 (`assertZeroValid`): `assert_zero_valid::<char>()` returns (F4). -/
def case34 : CapturedMir :=
  fNullary "tad::c34" tyUnit pAssertZero [.char]

/-- Case 35 (`assertZeroValid`): `assert_zero_valid::<NonZero<u8>>()` aborts. -/
def case35 : CapturedMir :=
  fNullary "tad::c35" tyUnit pAssertZero [rNonZeroU8]

/-- Case 36 (`assertZeroValid`): `assert_zero_valid::<&u32>()` aborts. -/
def case36 : CapturedMir :=
  fNullary "tad::c36" tyUnit pAssertZero [.ref .not (.uint .u32)]

/-- Case 37 (`assertZeroValid`): `assert_zero_valid::<fn()>()` aborts. -/
def case37 : CapturedMir :=
  fNullary "tad::c37" tyUnit pAssertZero [.fnPtr [] (.tuple []) .safe .rust]

/-- Case 38 (`assertZeroValid`): `assert_zero_valid::<(u32, NonZero<u8>)>()` aborts (field). -/
def case38 : CapturedMir :=
  fNullary "tad::c38" tyUnit pAssertZero [.tuple [.uint .u32, rNonZeroU8]]

/-- Case 39 (`assertZeroValid`): `assert_zero_valid::<[NonZero<u8>; 1]>()` fails closed (Class 3). -/
def case39 : CapturedMir :=
  fNullary "tad::c39" tyUnit pAssertZero [.array rNonZeroU8 1]

/-- Case 40 (`assertZeroValid`): `assert_zero_valid::<Result<NonZero<u8>, NonZero<u8>>>()` fails closed (Class 3). -/
def case40 : CapturedMir :=
  fNullary "tad::c40" tyUnit pAssertZero [rResultNz]

/-- Case 41 (`assertZeroValid`): `assert_zero_valid::<MaybeUninit<u32>>()` returns. -/
def case41 : CapturedMir :=
  fNullary "tad::c41" tyUnit pAssertZero [rMaybeUninitU32]

/-- Case 42 (`assertZeroValid`): `assert_zero_valid::<Align64Zst>()` returns. -/
def case42 : CapturedMir :=
  fNullary "tad::c42" tyUnit pAssertZero [rAlign64Zst]

/-- Case 43 (`assertZeroValid`): diverging `assert_zero_valid::<&u32>()` aborts. -/
def case43 : CapturedMir :=
  fCallDiv "tad::c43" [.ref .not (.uint .u32)] pAssertZero []

/-- Case 44 (`assertZeroValid`): `assert_zero_valid::<*const u8>()` returns. -/
def case44 : CapturedMir :=
  fNullary "tad::c44" tyUnit pAssertZero [.rawPtr .not (.uint .u8)]

/-- Case 45 (`assertZeroValid`): `assert_zero_valid::<f32>()` returns. -/
def case45 : CapturedMir :=
  fNullary "tad::c45" tyUnit pAssertZero [.float .f32]

/-- Case 46 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<u8>()` fails closed (Class 3). -/
def case46 : CapturedMir :=
  fNullary "tad::c46" tyUnit pAssertUninit [.uint .u8]

/-- Case 47 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<char>()` aborts. -/
def case47 : CapturedMir :=
  fNullary "tad::c47" tyUnit pAssertUninit [.char]

/-- Case 48 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<&u32>()` aborts. -/
def case48 : CapturedMir :=
  fNullary "tad::c48" tyUnit pAssertUninit [.ref .not (.uint .u32)]

/-- Case 49 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<&()>()` fails closed (Class 3). -/
def case49 : CapturedMir :=
  fNullary "tad::c49" tyUnit pAssertUninit [.ref .not (.tuple [])]

/-- Case 50 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<&!>()` fails closed (Class 3). -/
def case50 : CapturedMir :=
  fNullary "tad::c50" tyUnit pAssertUninit [.ref .not .never]

/-- Case 51 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<MaybeUninit<u8>>()` returns. -/
def case51 : CapturedMir :=
  fNullary "tad::c51" tyUnit pAssertUninit [rMaybeUninitU8]

/-- Case 52 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<((), MaybeUninit<u8>)>()` returns. -/
def case52 : CapturedMir :=
  fNullary "tad::c52" tyUnit pAssertUninit [.tuple [.tuple [], rMaybeUninitU8]]

/-- Case 53 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<Option<u32>>()` aborts (tag range). -/
def case53 : CapturedMir :=
  fNullary "tad::c53" tyUnit pAssertUninit [rOptionU32]

/-- Case 54 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<[MaybeUninit<u8>; 4]>()` returns. -/
def case54 : CapturedMir :=
  fNullary "tad::c54" tyUnit pAssertUninit [.array rMaybeUninitU8 4]

/-- Case 55 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<bool>()` fails closed (Class 3). -/
def case55 : CapturedMir :=
  fNullary "tad::c55" tyUnit pAssertUninit [.bool]

/-- Case 56 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<&Align64Zst>()` aborts. -/
def case56 : CapturedMir :=
  fNullary "tad::c56" tyUnit pAssertUninit [.ref .not rAlign64Zst]

/-- Case 57 (`discriminantValue`): `discriminant_value(&Ordering::Less) = -1i8` (`255`). -/
def case57 : CapturedMir :=
  fDiscr "tad::c57" tyI8 tyOrdering (.use (fConst tyOrdering 255 1)) rOrdering

/-- Case 58 (`discriminantValue`): `discriminant_value(&9u32) = 0u8` (no discriminant). -/
def case58 : CapturedMir :=
  fDiscr "tad::c58" tyU8 tyU32 (.use (fConst tyU32 9 4)) (.uint .u32)

/-- Case 59 (`discriminantValue`): `discriminant_value(&NonZeroEnum::A) = 1u8`. -/
def case59 : CapturedMir :=
  fDiscr "tad::c59" tyU8 tyNonZeroEnum (.use (fConst tyNonZeroEnum 1 1)) rNonZeroEnum

/-- Case 60 (`discriminantValue`): `discriminant_value(&Neg16::B) = 300i16` (`V2026_06_01` tag table). -/
def case60 : CapturedMir :=
  fDiscr "tad::c60" tyI16 tyNeg16 (.use (fConst tyNeg16 300 2)) rNeg16

/-- Case 61 (`discriminantValue`): undeclared in-range `Neg16` tag `5` is UB (`V2026_06_01` tag table). -/
def case61 : CapturedMir :=
  fDiscr "tad::c61" tyI16 tyNeg16 (.use (fConst tyNeg16 5 2)) rNeg16

/-- Case 62 (`discriminantValue`): `Ordering` tag `2` (outside `255..=1`) is UB. -/
def case62 : CapturedMir :=
  fDiscr "tad::c62" tyI8 tyOrdering (.use (fConst tyOrdering 2 1)) rOrdering

/-- Case 63 (`discriminantValue`): Tree Borrows: `FnEntry`-protected active `&mut Ordering` vs foreign `discriminant_value(raw)` read. -/
def case63 : CapturedMir :=
  fBody "tad::c63" tyI8 [tyOrdering, { kind := .rawPtr .mut rOrdering, layoutIdx := 3 }, tyMutRefOf rOrdering]
    [fBb [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2),
          .assign (fLoc (wl 0)) (.use (fConst tyOrdering 255 1)),
          .assign (fLoc (wl 1)) (.rawPtr .mut (fLoc (wl 0))),
          .assign (fLoc (wl 2)) (.ref (.mut false) (fLoc (wl 1) [.deref])),
          .retag .default (fLoc (wl 2))]
       (.call (fFnOp "tad::c63_callee") [.move (fLoc (wl 2)), .copy (fLoc (wl 1))]
         (fLoc 0) (some 1) .continue_),
     fBb [] .return_]

/-- Case 64 (`discriminantValue`): `discriminant_value::<!>` on a live aligned `&!` is UB (uninhabited). -/
def case64 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1005, bytes := [some 0], relocations := [], align := ⟨1⟩, mutability := .not }
  fCallRetAllocs "tad::c64" tyU8 [alloc]
    "core::intrinsics::discriminant_value" [.never] [fPtrConst .never 1005 0]

/-- Case 65 (`discriminantValue`): `discriminant_value(&Some(7u32)) = 1isize` (`V2026_06_01` tag table). -/
def case65 : CapturedMir :=
  fDiscr "tad::c65" tyIsize tyOptionU32 (.aggregate (.adt "core::option::Option" 1 none) [fConst tyU32 7 4]) rOptionU32

/-- Case 66 (`discriminantValue`): `discriminant_value(&Guarded(5)) = 0u8` (struct). -/
def case66 : CapturedMir :=
  fDiscr "tad::c66" tyU8 tyGuarded (.aggregate (.adt "tad::Guarded" 0 none) [fConst tyU32 5 4]) rGuarded

/-- Case 67 (`discriminantValue`): niche-encoded `Option<NonZero<u8>>` fails closed. -/
def case67 : CapturedMir :=
  fDiscr "tad::c67" tyIsize tyOptionNonZeroU8 (.use (fConst tyOptionNonZeroU8 0 1)) rOptionNonZeroU8

/-- Case 68 (`discriminantValue`): `PresentNever::B` tag `1` outside `0..=0` is UB (`V2026_06_01` tag table). -/
def case68 : CapturedMir :=
  fDiscr "tad::c68" tyIsize tyPresentNever (.aggregate (.adt "tad::PresentNever" 1 none) [fConst tyU32 7 4]) rPresentNever

/-- Case 69 (`abortImmediate`): diverging `abort_immediate()` aborts. -/
def case69 : CapturedMir :=
  fCallDiv "tad::c69" [] "core::intrinsics::abort_immediate" []

/-- Case 70 (`abortImmediate`): `abort_immediate()` with a return target aborts. -/
def case70 : CapturedMir :=
  fCallRet "tad::c70" tyUnit [] [] "core::intrinsics::abort_immediate" [] []

/-- Case 71 (`abortImmediate`): `core::intrinsics::abort()` with a return target aborts. -/
def case71 : CapturedMir :=
  fCallRet "tad::c71" tyUnit [] [] "core::intrinsics::abort" [] []

/-- Case 72 (`abortImmediate`): diverging `core::intrinsics::abort()` aborts. -/
def case72 : CapturedMir :=
  fCallDiv "tad::c72" [] "core::intrinsics::abort" []

/-- Case 73 (`abortImmediate`): `abort_immediate(1u8)` is UB (wrong arity). -/
def case73 : CapturedMir :=
  fCallDiv "tad::c73" [] "core::intrinsics::abort_immediate" [fConst tyU8 1 1]

/-- Case 74 (`floatToIntUnchecked`): `-0.9f32 -> u8 = 0`. -/
def case74 : CapturedMir :=
  fF2I "tad::c74" tyF32 tyU8 4 0xBF666666

/-- Case 75 (`floatToIntUnchecked`): `255.99f32 -> u8 = 255`. -/
def case75 : CapturedMir :=
  fF2I "tad::c75" tyF32 tyU8 4 0x437FFD71

/-- Case 76 (`floatToIntUnchecked`): `-128.99f32 -> i8 = -128`. -/
def case76 : CapturedMir :=
  fF2I "tad::c76" tyF32 tyI8 4 0xC300FD71

/-- Case 77 (`floatToIntUnchecked`): `-2147483648.0f32 -> i32 = i32::MIN`. -/
def case77 : CapturedMir :=
  fF2I "tad::c77" tyF32 tyI32 4 0xCF000000

/-- Case 78 (`floatToIntUnchecked`): `-2147483904.0f32 -> i32` is UB. -/
def case78 : CapturedMir :=
  fF2I "tad::c78" tyF32 tyI32 4 0xCF000001

/-- Case 79 (`floatToIntUnchecked`): `256.0f32 -> u8` is UB. -/
def case79 : CapturedMir :=
  fF2I "tad::c79" tyF32 tyU8 4 0x43800000

/-- Case 80 (`floatToIntUnchecked`): `-1.0f32 -> u8` is UB. -/
def case80 : CapturedMir :=
  fF2I "tad::c80" tyF32 tyU8 4 0xBF800000

/-- Case 81 (`floatToIntUnchecked`): `NaN -> u8` is UB. -/
def case81 : CapturedMir :=
  fF2I "tad::c81" tyF32 tyU8 4 0x7FC00000

/-- Case 82 (`floatToIntUnchecked`): `+inf -> u8` is UB. -/
def case82 : CapturedMir :=
  fF2I "tad::c82" tyF32 tyU8 4 0x7F800000

/-- Case 83 (`floatToIntUnchecked`): `-2^127f64 -> i128 = i128::MIN`. -/
def case83 : CapturedMir :=
  fF2I "tad::c83" tyF64 tyI128 8 0xC7E0000000000000

/-- Case 84 (`floatToIntUnchecked`): `2^127f64 -> i128` is UB. -/
def case84 : CapturedMir :=
  fF2I "tad::c84" tyF64 tyI128 8 0x47E0000000000000

/-- Case 85 (`floatToIntUnchecked`): `2^127f64 -> u128 = 2^127`. -/
def case85 : CapturedMir :=
  fF2I "tad::c85" tyF64 tyU128 8 0x47E0000000000000

/-- Case 86 (`floatToIntUnchecked`): `f16 -> i16` fails closed. -/
def case86 : CapturedMir :=
  fF2I "tad::c86" { kind := .float .f16, layoutIdx := 27 } tyI16 2 0x3C00

/-- Case 87 (`floatToIntUnchecked`): `float_to_int_unchecked` with two operands is UB. -/
def case87 : CapturedMir :=
  fCallRet "tad::c87" tyU8 [] [] pFloatToInt [.float .f32, .uint .u8] [fConst tyF32 0x3F800000 4, fConst tyF32 0x3F800000 4]

/-- Case 88 (`floatToIntUnchecked`): `-0.0f64 -> i64 = 0`. -/
def case88 : CapturedMir :=
  fF2I "tad::c88" tyF64 tyI64 8 0x8000000000000000

/-- Case 89 (`offsetOf`): `offset_of` with an uninitialized `u32` variant operand is UB (F11). -/
def case89 : CapturedMir :=
  fCallRet "tad::c89" tyUsize [tyU32] [.storageLive (wl 0)]
    pOffsetOf [.tuple [.uint .u8, .uint .u32]] [.copy (fLoc (wl 0)), fConst tyU32 0 4]

/-- Case 90 (`assertZeroValid`): `assert_zero_valid::<*const T>()` fails closed (generic pointee may be `dyn Trait`). -/
def case90 : CapturedMir :=
  fNullary "tad::c90" tyUnit pAssertZero [.rawPtr .not (.param 0 "T")]

/-- Case 91 (`assertZeroValid`): `assert_zero_valid::<*const dyn Trait>()` aborts (non-null vtable). -/
def case91 : CapturedMir :=
  fNullary "tad::c91" tyUnit pAssertZero [.rawPtr .not rDyn]

/-- Case 92 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<PresentNever>()` aborts (memory-ABI tag `0..=0`). -/
def case92 : CapturedMir :=
  fNullary "tad::c92" tyUnit pAssertUninit [rPresentNever]

/-- Case 93 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<TagAt4>()` aborts (memory-ABI `u32` tag `0..=1`). -/
def case93 : CapturedMir :=
  fNullary "tad::c93" tyUnit pAssertUninit [rTagAt4]

/-- Case 94 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<Box<u32>>()` aborts (`builtin_deref`, F3). -/
def case94 : CapturedMir :=
  fNullary "tad::c94" tyUnit pAssertUninit [rBoxU32]

/-- Case 95 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<Box<()>>()` fails closed (Class 3, F3). -/
def case95 : CapturedMir :=
  fNullary "tad::c95" tyUnit pAssertUninit [rBoxUnit]

/-- Case 96 (`assertInhabited`): `assert_inhabited::<Box<!>>()` returns (layout-inhabited, F18). -/
def case96 : CapturedMir :=
  fNullary "tad::c96" tyUnit pAssertInh [rBoxNever]

/-- Case 97 (`discriminantValue`): global `Option<u32>::Some(<uninit>)` reads ONLY the tag (`1isize`, F7, V06 tag table). -/
def case97 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1001,
      bytes := [some 1, some 0, some 0, some 0, none, none, none, none],
      relocations := [], align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c97" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rOptionU32] [fPtrConst rOptionU32 1001 0]

/-- Case 98 (`discriminantValue`): global `Option<u32>` with uninit tag and init payload is UB (F7). -/
def case98 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1002,
      bytes := [none, none, none, none, some 7, some 0, some 0, some 0],
      relocations := [], align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c98" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rOptionU32] [fPtrConst rOptionU32 1002 0]

/-- Case 99 (`discriminantValue`): global `TagAt4` with uninit `[0..4)` and tag `1` at `[4..8)` returns `1isize` (F7, V06 tag table). -/
def case99 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1003,
      bytes := [none, none, none, none, some 1, some 0, some 0, some 0],
      relocations := [], align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c99" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rTagAt4] [fPtrConst rTagAt4 1003 0]

/-- Case 100 (`discriminantValue`): `discriminant_value::<u32>(null)` is UB (`deref_pointer` rejects null `&u32`). -/
def case100 : CapturedMir :=
  fCallRet "tad::c100" tyU8 [] []
    "core::intrinsics::discriminant_value" [.uint .u32] [fPtrConst (.uint .u32) 0 0]

/-- Case 101 (`discriminantValue`): `discriminant_value::<Option<!>>(null)` is UB (`deref_pointer` rejects null `&Option<!>`). -/
def case101 : CapturedMir :=
  fCallRet "tad::c101" tyIsize [] []
    "core::intrinsics::discriminant_value" [rOptionNever] [fPtrConst rOptionNever 0 0]

/-- Case 102 (`discriminantValue`): `PartialEmpty::B` (`aggregate 1 [.unit]`) fails closed (no per-variant inhabitedness facts). -/
def case102 : CapturedMir :=
  fDiscr "tad::c102" tyU8 tyPartialEmpty
    (.aggregate (.adt "tad::PartialEmpty" 1 none) [.constant { ty := tyUnit, val := .zeroSized }])
    rPartialEmpty

/-- Case 103 (`discriminantValue`): misaligned global pointer (`offset = 1`) to `Option<u32>` (`align = 4`) is UB. -/
def case103 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1004,
      bytes := [some 0, some 1, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0],
      relocations := [], align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c103" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rOptionU32] [fPtrConst rOptionU32 1004 1]

/-- Case 104 (`discriminantValue`): null pointer to multi-variant `Ordering` is UB. -/
def case104 : CapturedMir :=
  fCallRet "tad::c104" tyI8 [] []
    "core::intrinsics::discriminant_value" [rOrdering] [fPtrConst rOrdering 0 0]

/-- Case 105 (`discriminantValue`): a `*const Ordering` obtained by casting a pointer to a
`(u8, u8)` local fails closed (the borrowed place's type is not `Ordering`, so its
structural `Value.aggregate` must not be reinterpreted as an `Ordering` variant). -/
def case105 : CapturedMir :=
  fCallRet "tad::c105" tyI8
    [{ kind := .tuple [.uint .u8, .uint .u8], layoutIdx := 10 },
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 }]
    [.storageLive (wl 0), .storageLive (wl 1),
     .assign (fLoc (wl 0)) (.aggregate .tuple [fConst tyU8 0 1, fConst tyU8 0 1]),
     .assign (fLoc (wl 1)) (.rawPtr .not (fLoc (wl 0)))]
    "core::intrinsics::discriminant_value" [rOrdering] [.copy (fLoc (wl 1))]

/-- Case 106 (`discriminantValue`): `discriminant_value::<Option<!>>(NonNull::dangling())`
(`1usize` integer ZST reference, `align = 1`) returns `0isize` without reading memory. -/
def case106 : CapturedMir :=
  fCallRet "tad::c106" tyIsize [] []
    "core::intrinsics::discriminant_value" [rOptionNever]
    [.constant { ty := tyRefOf rOptionNever, val := .scalar (.int ⟨1, 8⟩) }]

/-- Case 107 (`discriminantValue`): `discriminant_value::<u32>` on a live aligned global
allocation of 4 uninitialized bytes returns `0u8` without reading the uninitialized bytes. -/
def case107 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1007, bytes := [none, none, none, none], relocations := [],
      align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c107" tyU8 [alloc]
    "core::intrinsics::discriminant_value" [.uint .u32] [fPtrConst (.uint .u32) 1007 0]

/-- Case 108 (`discriminantValue`): misaligned ZST integer reference (`1usize` as `&Align64Zst`,
`align = 64`) is UB. -/
def case108 : CapturedMir :=
  fCallRet "tad::c108" tyU8 [] []
    "core::intrinsics::discriminant_value" [rAlign64Zst]
    [.constant { ty := tyRefOf rAlign64Zst, val := .scalar (.int ⟨1, 8⟩) }]

/-- Case 109 (`discriminantValue`): non-zero stack offset pointer (`arith_offset::<u8>(ptr, 4)`
into a `(u32, (u8, u8))` local, cast to `*const Ordering`) fails closed rather than
reinterpreting the nested `(u8, u8)` aggregate as `Ordering::Less`. -/
def case109 : CapturedMir :=
  let innerTy : Ty := { kind := .tuple [.uint .u8, .uint .u8], layoutIdx := 10 }
  let outerTy : Ty := { kind := .tuple [.uint .u32, innerTy.kind], layoutIdx := 10 }
  fBody "tad::c109" tyI8
    [outerTy,
     { kind := .rawPtr .not (.uint .u8), layoutIdx := 3 },
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 },
     innerTy]
    [fBb
       [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2), .storageLive (wl 3),
        .assign (fLoc (wl 3)) (.aggregate .tuple [fConst tyU8 0 1, fConst tyU8 0 1]),
        .assign (fLoc (wl 0)) (.aggregate .tuple [fConst tyU32 0 4, .copy (fLoc (wl 3))]),
        .assign (fLoc (wl 1)) (.rawPtr .not (fLoc (wl 0)))]
       (.call (fFnOp "core::intrinsics::arith_offset" [.uint .u8])
         [.copy (fLoc (wl 1)), fConst tyIsize 4 8] (fLoc (wl 2)) (some 1) .continue_),
     fBb []
       (.call (fFnOp "core::intrinsics::discriminant_value" [rOrdering])
         [.copy (fLoc (wl 2))] (fLoc 0) (some 2) .continue_),
     fBb [] .return_]

/-- Case 110 (`floatToIntUnchecked`): `float_to_int_unchecked::<f32, u8>` with a mismatched
`u32` destination place is UB (ABI return-type mismatch). -/
def case110 : CapturedMir :=
  fCallRet "tad::c110" tyU32 [] [] pFloatToInt [.float .f32, .uint .u8]
    [fConst tyF32 0x3F800000 4]

/-- Case 111 (`discriminantValue`): `discriminant_value::<u32>` through a stack `&u32`
dangling after `StorageDead` is UB (`entry.allocDead` / disabled borrow). -/
def case111 : CapturedMir :=
  fCallRet "tad::c111" tyU8 [tyU32, tyRefOf (.uint .u32)]
    [.storageLive (wl 0), .storageLive (wl 1),
     .assign (fLoc (wl 0)) (.use (fConst tyU32 9 4)),
     .assign (fLoc (wl 1)) (.ref .shared (fLoc (wl 0))),
     .storageDead (wl 0)]
    "core::intrinsics::discriminant_value" [.uint .u32] [.copy (fLoc (wl 1))]

/-- Case 112 (`discriminantValue`): global `Option<u32>` whose tag bytes hold a pointer
relocation fails closed (the pointer's address is unmodeled), never an integer
read of the stored relocation bytes (which would give `None = 0`). -/
def case112 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1012,
      bytes := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0],
      relocations := [(0, { allocId := 1001, offsetBytes := 0 })], align := ⟨8⟩,
      mutability := .not }
  fCallRetAllocs "tad::c112" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rOptionU32] [fPtrConst rOptionU32 1012 0]

/-- Case 113 (`discriminantValue`): stack `[Ordering; 2]` indexed via `arith_offset::<Ordering>(arr_ptr, 1)`
returns element 1's discriminant (`Ordering::Greater = 1i8`) in both dialects. -/
def case113 : CapturedMir :=
  let arrTy : Ty := { kind := .array rOrdering 2, layoutIdx := 0 }
  fBody "tad::c113" tyI8
    [arrTy,
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 },
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 }]
    [fBb
       [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2),
        .assign (fLoc (wl 0)) (.aggregate (.array tyOrdering)
          [fConst tyOrdering 255 1, fConst tyOrdering 1 1]),
        .assign (fLoc (wl 1)) (.rawPtr .not (fLoc (wl 0)))]
       (.call (fFnOp "core::intrinsics::arith_offset" [rOrdering])
         [.copy (fLoc (wl 1)), fConst tyIsize 1 8] (fLoc (wl 2)) (some 1) .continue_),
     fBb []
       (.call (fFnOp "core::intrinsics::discriminant_value" [rOrdering])
         [.copy (fLoc (wl 2))] (fLoc 0) (some 2) .continue_),
     fBb [] .return_]

/-- Case 114 (`discriminantValue`): stack `[Ordering; 2]` one-past-the-end
`arith_offset::<Ordering>(arr_ptr, 2)` dereferenced by `discriminant_value` is UB. -/
def case114 : CapturedMir :=
  let arrTy : Ty := { kind := .array rOrdering 2, layoutIdx := 0 }
  fBody "tad::c114" tyI8
    [arrTy,
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 },
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 }]
    [fBb
       [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2),
        .assign (fLoc (wl 0)) (.aggregate (.array tyOrdering)
          [fConst tyOrdering 255 1, fConst tyOrdering 1 1]),
        .assign (fLoc (wl 1)) (.rawPtr .not (fLoc (wl 0)))]
       (.call (fFnOp "core::intrinsics::arith_offset" [rOrdering])
         [.copy (fLoc (wl 1)), fConst tyIsize 2 8] (fLoc (wl 2)) (some 1) .continue_),
     fBb []
       (.call (fFnOp "core::intrinsics::discriminant_value" [rOrdering])
         [.copy (fLoc (wl 2))] (fLoc 0) (some 2) .continue_),
     fBb [] .return_]

/-- Case 115 (`discriminantValue`): a stack `Ordering` slot holding a provenance pointer
fails closed (`.unsupported`, consistent with global relocations) rather than returning
false UB. -/
def case115 : CapturedMir :=
  fCallRet "tad::c115" tyI8
    [tyOrdering, tyU8, tyRefOf rOrdering]
    [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2),
     .assign (fLoc (wl 1)) (.use (fConst tyU8 0 1)),
     .assign (fLoc (wl 0)) (.rawPtr .not (fLoc (wl 1))),
     .assign (fLoc (wl 2)) (.ref .shared (fLoc (wl 0)))]
    "core::intrinsics::discriminant_value" [rOrdering] [.copy (fLoc (wl 2))]

/-- Canonical fixture of each case (`none` outside `0 .. tadCaseCount - 1`). -/
def fixture? : Nat → Option CapturedMir
  | 0 => some case0
  | 1 => some case1
  | 2 => some case2
  | 3 => some case3
  | 4 => some case4
  | 5 => some case5
  | 6 => some case6
  | 7 => some case7
  | 8 => some case8
  | 9 => some case9
  | 10 => some case10
  | 11 => some case11
  | 12 => some case12
  | 13 => some case13
  | 14 => some case14
  | 15 => some case15
  | 16 => some case16
  | 17 => some case17
  | 18 => some case18
  | 19 => some case19
  | 20 => some case20
  | 21 => some case21
  | 22 => some case22
  | 23 => some case23
  | 24 => some case24
  | 25 => some case25
  | 26 => some case26
  | 27 => some case27
  | 28 => some case28
  | 29 => some case29
  | 30 => some case30
  | 31 => some case31
  | 32 => some case32
  | 33 => some case33
  | 34 => some case34
  | 35 => some case35
  | 36 => some case36
  | 37 => some case37
  | 38 => some case38
  | 39 => some case39
  | 40 => some case40
  | 41 => some case41
  | 42 => some case42
  | 43 => some case43
  | 44 => some case44
  | 45 => some case45
  | 46 => some case46
  | 47 => some case47
  | 48 => some case48
  | 49 => some case49
  | 50 => some case50
  | 51 => some case51
  | 52 => some case52
  | 53 => some case53
  | 54 => some case54
  | 55 => some case55
  | 56 => some case56
  | 57 => some case57
  | 58 => some case58
  | 59 => some case59
  | 60 => some case60
  | 61 => some case61
  | 62 => some case62
  | 63 => some case63
  | 64 => some case64
  | 65 => some case65
  | 66 => some case66
  | 67 => some case67
  | 68 => some case68
  | 69 => some case69
  | 70 => some case70
  | 71 => some case71
  | 72 => some case72
  | 73 => some case73
  | 74 => some case74
  | 75 => some case75
  | 76 => some case76
  | 77 => some case77
  | 78 => some case78
  | 79 => some case79
  | 80 => some case80
  | 81 => some case81
  | 82 => some case82
  | 83 => some case83
  | 84 => some case84
  | 85 => some case85
  | 86 => some case86
  | 87 => some case87
  | 88 => some case88
  | 89 => some case89
  | 90 => some case90
  | 91 => some case91
  | 92 => some case92
  | 93 => some case93
  | 94 => some case94
  | 95 => some case95
  | 96 => some case96
  | 97 => some case97
  | 98 => some case98
  | 99 => some case99
  | 100 => some case100
  | 101 => some case101
  | 102 => some case102
  | 103 => some case103
  | 104 => some case104
  | 105 => some case105
  | 106 => some case106
  | 107 => some case107
  | 108 => some case108
  | 109 => some case109
  | 110 => some case110
  | 111 => some case111
  | 112 => some case112
  | 113 => some case113
  | 114 => some case114
  | 115 => some case115
  | _ => none

/-- Callee of the Tree Borrows case `63`: `fn(x: &mut Ordering, raw: *mut Ordering) -> i8` with
a `FnEntry` retag of `x`, a write through `x`, then `discriminant_value(raw)`. -/
def case63Callee : CapturedMir :=
  { defPath := "tad::c63_callee", phase := .runtimePostCleanup, role := .subject, argCount := 2,
    localDecls := ([tyI8, tyMutRefOf rOrdering, { kind := .rawPtr .mut rOrdering, layoutIdx := 3 }] ++ witnessDecls).map fDecl,
    basicBlocks :=
      [fBb [.retag .fnEntry (fLoc 1),
            .assign (fLoc 1 [.deref]) (.use (fConst tyOrdering 255 1))]
         (.call (fFnOp "core::intrinsics::discriminant_value" [rOrdering]) [.copy (fLoc 2)]
           (fLoc 0) (some 1) .continue_),
       fBb [] .return_],
    fnAbi := fFnAbi, layouts := tadLayouts, allocations := [] }

/-- Linked callees of each case. -/
def calleesOf : Nat → List CapturedMir
  | 63 => [case63Callee]
  | _ => []


end TadV06


/-! ### `V2026_08_01` fixtures (shared text, instantiated for both dialects) -/

namespace TadV08

open Trusted.Rustc.V2026_08_01 Trusted.Rustc.V2026_08_01.MirAst Trusted.Rustc.V2026_08_01.Layout

@[reducible] def fSpan : String := "tad.rs:1:1"
@[reducible] def fSt (k : StatementKind) : Statement := { kind := k, span := fSpan }
@[reducible] def fBb (stmts : List StatementKind) (term : TerminatorKind) : BasicBlockData :=
  { statements := stmts.map fSt, terminator := { kind := term, span := fSpan }, isCleanup := false }
@[reducible] def fDecl (ty : Ty) : LocalDecl := { mutability := .mut, ty, debugName := none }
@[reducible] def fLoc (i : Nat) (proj : List ProjectionElem := []) : Place :=
  { local_ := i, projection := proj }

/-- Attach a declared tag table (the `V2026_08_01` layout has no such field:
the layout is returned unchanged, so the V06-only tag-table cases fail closed). -/
def withTagTable (l : TypeLayout) (_t : List Nat) : TypeLayout := l

/-- Scalar layout helper. -/
def fScalarLayout (sz : Nat) (prim : PrimitiveKind) (lo hi : Nat) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨sz⟩,
    backendRepr := .scalar (.initialized prim { start := lo, end_ := hi }),
    fields := .primitive, variants := .single 0, isUninhabited := false }

def lU8 : TypeLayout := fScalarLayout 1 (.int 8 false) 0 255
def lU32 : TypeLayout := fScalarLayout 4 (.int 32 false) 0 4294967295
def lUnit : TypeLayout :=
  { size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
def lRawPtr : TypeLayout := fScalarLayout 8 (.pointer 0) 0 18446744073709551615
def lRef : TypeLayout := fScalarLayout 8 (.pointer 0) 1 18446744073709551615
def lU64 : TypeLayout := fScalarLayout 8 (.int 64 false) 0 18446744073709551615
def lBool : TypeLayout := fScalarLayout 1 (.int 8 false) 0 1
def lI8 : TypeLayout := fScalarLayout 1 (.int 8 true) 0 255
def lChar : TypeLayout := fScalarLayout 4 (.int 32 false) 0 1114111
def lGuarded : TypeLayout :=
  { size := ⟨4⟩, align := ⟨4⟩,
    backendRepr := .scalar (.initialized (.int 32 false) { start := 0, end_ := 4294967295 }),
    fields := .arbitrary [⟨0⟩] [0], variants := .single 0, isUninhabited := false,
    fieldLayouts := [1] }
/-- `(u8, u32)` (reordered by rustc: `u32` first). -/
def lPairU8U32 : TypeLayout :=
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .scalarPair
      (.initialized (.int 8 false) { start := 0, end_ := 255 })
      (.initialized (.int 32 false) { start := 0, end_ := 4294967295 }),
    fields := .arbitrary [⟨4⟩, ⟨0⟩] [1, 0], variants := .single 0, isUninhabited := false,
    fieldLayouts := [0, 1] }
/-- `#[repr(align(64))] struct Align64Zst;` -/
def lAlign64Zst : TypeLayout :=
  { size := ⟨0⟩, align := ⟨64⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
/-- `NonZero<u8>` (`u8 is 1..` pattern field). -/
def lNonZeroU8 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 1, end_ := 255 }),
    fields := .arbitrary [⟨0⟩] [0], variants := .single 0, isUninhabited := false,
    fieldLayouts := [15] }
/-- `(u32, NonZero<u8>)`. -/
def lPairU32NonZero : TypeLayout :=
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .scalarPair
      (.initialized (.int 32 false) { start := 0, end_ := 4294967295 })
      (.initialized (.int 8 false) { start := 1, end_ := 255 }),
    fields := .arbitrary [⟨0⟩, ⟨4⟩] [0, 1], variants := .single 0, isUninhabited := false,
    fieldLayouts := [1, 12] }
/-- `[NonZero<u8>; 1]`. -/
def lArrNonZero1 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .array ⟨1⟩ 1, variants := .single 0, isUninhabited := false,
    fieldLayouts := [12] }
/-- The `u8 is 1..` pattern type inside `NonZero<u8>`. -/
def lU8NonZeroPat : TypeLayout := fScalarLayout 1 (.int 8 false) 1 255
/-- `Result<NonZero<u8>, NonZero<u8>>` (direct tag; full-range payload scalar). -/
def lResultNz : TypeLayout :=
  { size := ⟨2⟩, align := ⟨1⟩, backendRepr := .scalarPair
      (.initialized (.int 8 false) { start := 0, end_ := 1 })
      (.initialized (.int 8 false) { start := 0, end_ := 255 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 0, end_ := 1 }) 0
      [.arbitrary [⟨1⟩] [0], .arbitrary [⟨1⟩] [0]],
    isUninhabited := false }
/-- `MaybeUninit<u32>`. -/
def lMaybeUninitU32 : TypeLayout :=
  { size := ⟨4⟩, align := ⟨4⟩, backendRepr := .scalar (.union (.int 32 false)),
    fields := .union 2, variants := .single 0, isUninhabited := false, fieldLayouts := [2, 1] }
/-- `MaybeUninit<u8>`. -/
def lMaybeUninitU8 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩, backendRepr := .scalar (.union (.int 8 false)),
    fields := .union 2, variants := .single 0, isUninhabited := false, fieldLayouts := [2, 0] }
/-- `((), MaybeUninit<u8>)`. -/
def lUnitMaybeUninitU8 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩, backendRepr := .scalar (.union (.int 8 false)),
    fields := .arbitrary [⟨0⟩, ⟨0⟩] [0, 1], variants := .single 0, isUninhabited := false,
    fieldLayouts := [2, 18] }
/-- `Option<u32>` (direct `u32` tag `0..=1`; declared tags `[0, 1]`). -/
def lOptionU32 : TypeLayout :=
  withTagTable
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .scalarPair
      (.initialized (.int 32 false) { start := 0, end_ := 1 })
      (.union (.int 32 false)),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 32 false) { start := 0, end_ := 1 }) 0
      [.arbitrary [] [], .arbitrary [⟨4⟩] [0]],
    isUninhabited := false } [0, 1]
/-- `[MaybeUninit<u8>; 4]`. -/
def lArrMaybeUninitU8x4 : TypeLayout :=
  { size := ⟨4⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .array ⟨1⟩ 4, variants := .single 0, isUninhabited := false, fieldLayouts := [18] }
/-- `core::cmp::Ordering` (`#[repr(i8)]`, `-1 / 0 / 1`). -/
def lOrdering : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 true) { start := 255, end_ := 1 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 true) { start := 255, end_ := 1 }) 0
      [.arbitrary [] [], .arbitrary [] [], .arbitrary [] []],
    isUninhabited := false }
/-- `#[repr(u8)] enum NonZeroEnum { A = 1, B = 2 }` (no captured tag table). -/
def lNonZeroEnum : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 1, end_ := 2 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 1, end_ := 2 }) 0
      [.arbitrary [] [], .arbitrary [] []],
    isUninhabited := false }
/-- `#[repr(i16)] enum Neg16 { A = -2, B = 300 }` (declared tags `[65534, 300]`). -/
def lNeg16 : TypeLayout :=
  withTagTable
  { size := ⟨2⟩, align := ⟨2⟩,
    backendRepr := .scalar (.initialized (.int 16 true) { start := 65534, end_ := 300 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 16 true) { start := 65534, end_ := 300 }) 0
      [.arbitrary [] [], .arbitrary [] []],
    isUninhabited := false } [65534, 300]
/-- `(u8, Guarded, u8)` (genuinely reordered: offsets `[4, 0, 5]`). -/
def lReorderedTup : TypeLayout :=
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .arbitrary [⟨4⟩, ⟨0⟩, ⟨5⟩] [1, 0, 2], variants := .single 0, isUninhabited := false,
    fieldLayouts := [0, 9, 0] }
/-- `Option<NonZero<u8>>` (niche-encoded: the tag lies in the `Some` field). -/
def lOptionNonZeroU8 : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 }),
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 0, end_ := 255 }) 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]],
    isUninhabited := false }
def lI16 : TypeLayout := fScalarLayout 2 (.int 16 true) 0 65535
def lI32 : TypeLayout := fScalarLayout 4 (.int 32 true) 0 4294967295
def lI128 : TypeLayout :=
  { size := ⟨16⟩, align := ⟨16⟩,
    backendRepr := .scalar (.initialized (.int 128 true)
      { start := 0, end_ := 340282366920938463463374607431768211455 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def lF32 : TypeLayout := fScalarLayout 4 (.float 32) 0 4294967295
def lF64 : TypeLayout := fScalarLayout 8 (.float 64) 0 18446744073709551615
/-- `PresentNever` (`enum { A(u8), B(u32, !) }`: tag range `0..=0`, declared tags `[0, 1]`). -/
def lPresentNever : TypeLayout :=
  withTagTable
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 0, end_ := 0 }) 0
      [.arbitrary [⟨1⟩] [0], .arbitrary [⟨4⟩, ⟨8⟩] [0, 1]],
    isUninhabited := false } [0, 1]
/-- `struct ZstUninhabited((), !)`. -/
def lZstUninhabited : TypeLayout :=
  { size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩, ⟨0⟩] [0, 1], variants := .single 0, isUninhabited := true,
    fieldLayouts := [2, 2] }
/-- `Box<T>` (non-null pointer layout, inhabited even for `Box<!>`, F18). -/
def lBox : TypeLayout :=
  { size := ⟨8⟩, align := ⟨8⟩,
    backendRepr := .scalar (.initialized (.pointer 0) { start := 1, end_ := 18446744073709551615 }),
    fields := .arbitrary [⟨0⟩] [0], variants := .single 0, isUninhabited := false,
    fieldLayouts := [4] }
/-- `Option<!>` (`Variants::Single { index: 0 }`, size `0`, align `1`). -/
def lOptionNever : TypeLayout :=
  { size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
/-- Synthetic `TagAt4`: direct `u32` tag `0..=1` at non-zero byte offset `4` (F7). -/
def lTagAt4 : TypeLayout :=
  withTagTable
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .arbitrary [⟨4⟩] [0],
    variants := .multiple (.initialized (.int 32 false) { start := 0, end_ := 1 }) 0
      [.arbitrary [] [], .arbitrary [] []],
    isUninhabited := false } [0, 1]
/-- `#[repr(C, u8)] enum PartialEmpty { A(u8), B(!) }` (tag range `0..=1`, variant 1 uninhabited). -/
def lPartialEmpty : TypeLayout :=
  withTagTable
  { size := ⟨2⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩] [0],
    variants := .multiple (.initialized (.int 8 false) { start := 0, end_ := 1 }) 0
      [.arbitrary [⟨1⟩] [0], .arbitrary [⟨1⟩] [0]],
    isUninhabited := false } [0, 1]

/-- Shared layout table (index = position). -/
def tadLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries := [lU8, lU32, lUnit, lRawPtr, lRef, lU64, lBool, lI8, lChar, lGuarded,
                lPairU8U32, lAlign64Zst, lNonZeroU8, lPairU32NonZero, lArrNonZero1,
                lU8NonZeroPat, lResultNz, lMaybeUninitU32, lMaybeUninitU8, lUnitMaybeUninitU8,
                lOptionU32, lArrMaybeUninitU8x4, lOrdering, lNonZeroEnum, lNeg16,
                lReorderedTup, lOptionNonZeroU8, lI16, lI32, lI128, lF32, lF64, lPresentNever,
                lZstUninhabited, lBox, lOptionNever, lTagAt4, lPartialEmpty] }

@[reducible] def rGuarded : RigidTy := .adt "tad::Guarded" []
@[reducible] def rAlign64Zst : RigidTy := .adt "tad::Align64Zst" []
@[reducible] def rNonZeroU8 : RigidTy := .adt "core::num::NonZero" [.uint .u8]
@[reducible] def rResultNz : RigidTy := .adt "core::result::Result" [rNonZeroU8, rNonZeroU8]
@[reducible] def rMaybeUninitU32 : RigidTy := .adt "core::mem::MaybeUninit" [.uint .u32]
@[reducible] def rMaybeUninitU8 : RigidTy := .adt "core::mem::MaybeUninit" [.uint .u8]
@[reducible] def rOptionU32 : RigidTy := .adt "core::option::Option" [.uint .u32]
@[reducible] def rOrdering : RigidTy := .adt "core::cmp::Ordering" []
@[reducible] def rNonZeroEnum : RigidTy := .adt "tad::NonZeroEnum" []
@[reducible] def rNeg16 : RigidTy := .adt "tad::Neg16" []
@[reducible] def rOptionNonZeroU8 : RigidTy := .adt "core::option::Option" [rNonZeroU8]
@[reducible] def rOpaque : RigidTy := .adt "tad::OpaqueAdt" []
@[reducible] def rPresentNever : RigidTy := .adt "tad::PresentNever" []
@[reducible] def rZstUninhabited : RigidTy := .adt "tad::ZstUninhabited" []
@[reducible] def rBoxU32 : RigidTy := .adt "alloc::boxed::Box" [.uint .u32]
@[reducible] def rBoxUnit : RigidTy := .adt "alloc::boxed::Box" [.tuple []]
@[reducible] def rBoxNever : RigidTy := .adt "alloc::boxed::Box" [.never]
@[reducible] def rOptionNever : RigidTy := .adt "core::option::Option" [.never]
@[reducible] def rTagAt4 : RigidTy := .adt "tad::TagAt4" []
@[reducible] def rPartialEmpty : RigidTy := .adt "tad::PartialEmpty" []
@[reducible] def rDyn : RigidTy := .dynamic "tad::OpaqueTrait"

@[reducible] def tyU8 : Ty := { kind := .uint .u8, layoutIdx := 0 }
@[reducible] def tyU32 : Ty := { kind := .uint .u32, layoutIdx := 1 }
@[reducible] def tyUnit : Ty := { kind := .tuple [], layoutIdx := 2 }
@[reducible] def tyUsize : Ty := { kind := .uint .usize, layoutIdx := 5 }
@[reducible] def tyIsize : Ty := { kind := .int .isize, layoutIdx := 5 }
@[reducible] def tyBool : Ty := { kind := .bool, layoutIdx := 6 }
@[reducible] def tyI8 : Ty := { kind := .int .i8, layoutIdx := 7 }
@[reducible] def tyI16 : Ty := { kind := .int .i16, layoutIdx := 27 }
@[reducible] def tyI32 : Ty := { kind := .int .i32, layoutIdx := 28 }
@[reducible] def tyI64 : Ty := { kind := .int .i64, layoutIdx := 5 }
@[reducible] def tyI128 : Ty := { kind := .int .i128, layoutIdx := 29 }
@[reducible] def tyU128 : Ty := { kind := .uint .u128, layoutIdx := 29 }
@[reducible] def tyF32 : Ty := { kind := .float .f32, layoutIdx := 30 }
@[reducible] def tyF64 : Ty := { kind := .float .f64, layoutIdx := 31 }
@[reducible] def tyNever : Ty := { kind := .never, layoutIdx := 2 }
@[reducible] def tyGuarded : Ty := { kind := rGuarded, layoutIdx := 9 }
@[reducible] def tyOrdering : Ty := { kind := rOrdering, layoutIdx := 22 }
@[reducible] def tyNonZeroEnum : Ty := { kind := rNonZeroEnum, layoutIdx := 23 }
@[reducible] def tyNeg16 : Ty := { kind := rNeg16, layoutIdx := 24 }
@[reducible] def tyOptionU32 : Ty := { kind := rOptionU32, layoutIdx := 20 }
@[reducible] def tyOptionNonZeroU8 : Ty := { kind := rOptionNonZeroU8, layoutIdx := 26 }
@[reducible] def tyPresentNever : Ty := { kind := rPresentNever, layoutIdx := 32 }
@[reducible] def tyBoxU32 : Ty := { kind := rBoxU32, layoutIdx := 34 }
@[reducible] def tyBoxUnit : Ty := { kind := rBoxUnit, layoutIdx := 34 }
@[reducible] def tyBoxNever : Ty := { kind := rBoxNever, layoutIdx := 34 }
@[reducible] def tyOptionNever : Ty := { kind := rOptionNever, layoutIdx := 35 }
@[reducible] def tyTagAt4 : Ty := { kind := rTagAt4, layoutIdx := 36 }
@[reducible] def tyPartialEmpty : Ty := { kind := rPartialEmpty, layoutIdx := 37 }
@[reducible] def tyRefOf (pointee : RigidTy) : Ty := { kind := .ref .not pointee, layoutIdx := 4 }
@[reducible] def tyMutRefOf (pointee : RigidTy) : Ty := { kind := .ref .mut pointee, layoutIdx := 4 }

/-- Layout witnesses: one never-initialized local of each compound type whose
compiler layout a fixture queries (`findDeclLayoutForRigidTy` scans the body's
local declarations). -/
def witnessDecls : List Ty :=
  [ { kind := .tuple [.uint .u8, .uint .u32], layoutIdx := 10 },
    { kind := rAlign64Zst, layoutIdx := 11 },
    { kind := rNonZeroU8, layoutIdx := 12 },
    { kind := .tuple [.uint .u32, rNonZeroU8], layoutIdx := 13 },
    { kind := .array rNonZeroU8 1, layoutIdx := 14 },
    { kind := rResultNz, layoutIdx := 16 },
    { kind := rMaybeUninitU32, layoutIdx := 17 },
    { kind := rMaybeUninitU8, layoutIdx := 18 },
    { kind := .tuple [.tuple [], rMaybeUninitU8], layoutIdx := 19 },
    tyOptionU32,
    { kind := .array rMaybeUninitU8 4, layoutIdx := 21 },
    tyOrdering, tyNonZeroEnum, tyNeg16,
    { kind := .tuple [.uint .u8, rGuarded, .uint .u8], layoutIdx := 25 },
    tyOptionNonZeroU8, tyGuarded, tyPresentNever,
    { kind := rZstUninhabited, layoutIdx := 33 },
    tyBoxU32, tyBoxUnit, tyBoxNever, tyOptionNever, tyTagAt4, tyPartialEmpty ]

/-- Number of witness locals (locals `1 .. witnessCount`). -/
def witnessCount : Nat := 25

/-- First local index after the return place and the witnesses. -/
@[reducible] def wl (k : Nat) : Nat := witnessCount + 1 + k

def fFnAbi : FnAbi :=
  { args := [], ret := { layout := lU32, mode := .direct }, conv := .rust, canUnwind := false }

/-- Body with return type `retTy`, the shared witnesses, `extra` locals, and
global allocations `allocs`. -/
def fBodyWithAllocs (name : String) (retTy : Ty) (extra : List Ty)
    (blocks : List BasicBlockData) (allocs : List CapturedAllocation) : CapturedMir :=
  { defPath := name, phase := .runtimePostCleanup, role := .subject, argCount := 0,
    localDecls := (retTy :: witnessDecls ++ extra).map fDecl, basicBlocks := blocks,
    fnAbi := fFnAbi, layouts := tadLayouts, allocations := allocs }

/-- Body with return type `retTy`, the shared witnesses, and `extra` locals. -/
def fBody (name : String) (retTy : Ty) (extra : List Ty) (blocks : List BasicBlockData) :
    CapturedMir :=
  fBodyWithAllocs name retTy extra blocks []

@[reducible] def fFnOp (path : String) (tys : List RigidTy := []) : Operand :=
  .constant { ty := { kind := .fnDef path tys, layoutIdx := 0 }, val := .zeroSized }
@[reducible] def fConst (ty : Ty) (bits width : Nat) : Operand :=
  .constant { ty, val := .scalar (.int ⟨bits, width⟩) }
@[reducible] def fPtrConst (pointee : RigidTy) (allocId offsetBytes : Nat) : Operand :=
  .constant { ty := tyRefOf pointee, val := .scalar (.ptr { allocId, offsetBytes } 8) }

/-- `_0 = path::<tys>(args)` then return. -/
def fCallRet (name : String) (retTy : Ty) (extra : List Ty) (pre : List StatementKind)
    (path : String) (tys : List RigidTy) (args : List Operand) : CapturedMir :=
  fBody name retTy extra
    [fBb pre (.call (fFnOp path tys) args (fLoc 0) (some 1) .continue_),
     fBb [] .return_]

/-- `_0 = path::<tys>(args)` with global allocations `allocs`, then return. -/
def fCallRetAllocs (name : String) (retTy : Ty) (allocs : List CapturedAllocation)
    (path : String) (tys : List RigidTy) (args : List Operand) : CapturedMir :=
  fBodyWithAllocs name retTy []
    [fBb [] (.call (fFnOp path tys) args (fLoc 0) (some 1) .continue_),
     fBb [] .return_]
    allocs

/-- Diverging call `path::<tys>(args)` (no return target). -/
def fCallDiv (name : String) (tys : List RigidTy) (path : String) (args : List Operand) :
    CapturedMir :=
  fBody name tyUnit []
    [fBb [] (.call (fFnOp path tys) args (fLoc 0) none .continue_)]

/-- `_0 = path::<tys>()` then return. -/
def fNullary (name : String) (retTy : Ty) (path : String) (tys : List RigidTy) : CapturedMir :=
  fCallRet name retTy [] [] path tys []

/-- `discriminant_value::<T>(&x)` with `x : xTy := init`. -/
def fDiscr (name : String) (retTy xTy : Ty) (init : Rvalue) (tArg : RigidTy) : CapturedMir :=
  fCallRet name retTy [xTy, tyRefOf xTy.kind]
    [.storageLive (wl 0), .storageLive (wl 1),
     .assign (fLoc (wl 0)) init,
     .assign (fLoc (wl 1)) (.ref .shared (fLoc (wl 0)))]
    "core::intrinsics::discriminant_value" [tArg] [.copy (fLoc (wl 1))]

@[reducible] def pSizeOf : String := "core::intrinsics::size_of"
@[reducible] def pAlignOf : String := "core::intrinsics::align_of"
@[reducible] def pOffsetOf : String := "core::intrinsics::offset_of"
@[reducible] def pVariantCount : String := "core::intrinsics::variant_count"
@[reducible] def pNeedsDrop : String := "core::intrinsics::needs_drop"
@[reducible] def pAssertInh : String := "core::intrinsics::assert_inhabited"
@[reducible] def pAssertZero : String := "core::intrinsics::assert_zero_valid"
@[reducible] def pAssertUninit : String := "core::intrinsics::assert_mem_uninitialized_valid"
@[reducible] def pFloatToInt : String := "core::intrinsics::float_to_int_unchecked"

/-- `float_to_int_unchecked::<F, I>(bits)` with a `fBytes`-byte float constant. -/
def fF2I (name : String) (fTy iTy : Ty) (fBytes bits : Nat) : CapturedMir :=
  fCallRet name iTy [] [] pFloatToInt [fTy.kind, iTy.kind] [fConst fTy bits fBytes]

/-- Every type queried by the validity fixtures (cases `25 .. 56` and
`90 .. 96`), checked under both fills by `tad_validity_lax_strict_exclusive`. -/
def validityTypes : List RigidTy :=
  [.uint .u32, .bool, .char, rNonZeroU8, .ref .not (.uint .u32), .fnPtr [] (.tuple []) .safe .rust,
   .tuple [.uint .u32, rNonZeroU8], .array rNonZeroU8 1, rResultNz, rMaybeUninitU32, rAlign64Zst,
   .rawPtr .not (.uint .u8), .float .f32, .uint .u8, .ref .not (.tuple []), .ref .not .never,
   rMaybeUninitU8, .tuple [.tuple [], rMaybeUninitU8], rOptionU32, .array rMaybeUninitU8 4,
   .ref .not rAlign64Zst, .never, .tuple [.uint .u8, .never], rZstUninhabited, .ref .not (.uint .u8),
   .array .never 0, .array .never 1, rOpaque, .rawPtr .not (.param 0 "T"), .rawPtr .not rDyn,
   rPresentNever, rTagAt4, rBoxU32, rBoxUnit, rBoxNever, rPartialEmpty]

/-- Local declarations shared by every fixture body (the layout witnesses). -/
def validityDecls : List LocalDecl := witnessDecls.map fDecl

/-- Case 0 (`sizeOf`): `size_of::<u32>() = 4`. -/
def case0 : CapturedMir :=
  fNullary "tad::c0" tyUsize pSizeOf [.uint .u32]

/-- Case 1 (`sizeOf`): `size_of::<(u8, u32)>() = 8` (compiler layout). -/
def case1 : CapturedMir :=
  fNullary "tad::c1" tyUsize pSizeOf [.tuple [.uint .u8, .uint .u32]]

/-- Case 2 (`sizeOf`): `size_of::<Align64Zst>() = 0` (zerocopy-shaped ZST). -/
def case2 : CapturedMir :=
  fNullary "tad::c2" tyUsize pSizeOf [rAlign64Zst]

/-- Case 3 (`sizeOf`): `size_of::<[u8]>()` fails closed (unsized). -/
def case3 : CapturedMir :=
  fNullary "tad::c3" tyUsize pSizeOf [.slice (.uint .u8)]

/-- Case 4 (`sizeOf`): `size_of::<u32>(1u8)` is UB (wrong arity). -/
def case4 : CapturedMir :=
  fCallRet "tad::c4" tyUsize [] [] pSizeOf [.uint .u32] [fConst tyU8 1 1]

/-- Case 5 (`alignOf`): `align_of::<u64>() = 8`. -/
def case5 : CapturedMir :=
  fNullary "tad::c5" tyUsize pAlignOf [.uint .u64]

/-- Case 6 (`alignOf`): `align_of::<Align64Zst>() = 64` (zerocopy-shaped). -/
def case6 : CapturedMir :=
  fNullary "tad::c6" tyUsize pAlignOf [rAlign64Zst]

/-- Case 7 (`alignOf`): `align_of::<(u8, u32)>() = 4`. -/
def case7 : CapturedMir :=
  fNullary "tad::c7" tyUsize pAlignOf [.tuple [.uint .u8, .uint .u32]]

/-- Case 8 (`alignOf`): `align_of::<str>()` fails closed (unsized). -/
def case8 : CapturedMir :=
  fNullary "tad::c8" tyUsize pAlignOf [.str]

/-- Case 9 (`offsetOf`): `offset_of::<(u8, Guarded, u8)>(0, 2) = 5` (reordered layout). -/
def case9 : CapturedMir :=
  fCallRet "tad::c9" tyUsize [] [] pOffsetOf [.tuple [.uint .u8, rGuarded, .uint .u8]] [fConst tyU32 0 4, fConst tyU32 2 4]

/-- Case 10 (`offsetOf`): `offset_of::<(u8, u32)>(0, 0) = 4`. -/
def case10 : CapturedMir :=
  fCallRet "tad::c10" tyUsize [] [] pOffsetOf [.tuple [.uint .u8, .uint .u32]] [fConst tyU32 0 4, fConst tyU32 0 4]

/-- Case 11 (`offsetOf`): `offset_of::<MaybeUninit<u32>>(0, 1) = 0` (union). -/
def case11 : CapturedMir :=
  fCallRet "tad::c11" tyUsize [] [] pOffsetOf [rMaybeUninitU32] [fConst tyU32 0 4, fConst tyU32 1 4]

/-- Case 12 (`offsetOf`): `offset_of::<(u8, u32)>(0, 5)` fails closed (no field 5). -/
def case12 : CapturedMir :=
  fCallRet "tad::c12" tyUsize [] [] pOffsetOf [.tuple [.uint .u8, .uint .u32]] [fConst tyU32 0 4, fConst tyU32 5 4]

/-- Case 13 (`offsetOf`): `offset_of` with a `u64` variant operand is UB. -/
def case13 : CapturedMir :=
  fCallRet "tad::c13" tyUsize [] [] pOffsetOf [.tuple [.uint .u8, .uint .u32]] [fConst tyUsize 0 8, fConst tyU32 1 4]

/-- Case 14 (`offsetOf`): `offset_of::<Option<u32>>(1, 0) = 4` (enum variant). -/
def case14 : CapturedMir :=
  fCallRet "tad::c14" tyUsize [] [] pOffsetOf [rOptionU32] [fConst tyU32 1 4, fConst tyU32 0 4]

/-- Case 15 (`variantCount`): `variant_count::<u32>() = 0`. -/
def case15 : CapturedMir :=
  fNullary "tad::c15" tyUsize pVariantCount [.uint .u32]

/-- Case 16 (`variantCount`): `variant_count::<Option<u32>>()` fails closed (ADT). -/
def case16 : CapturedMir :=
  fNullary "tad::c16" tyUsize pVariantCount [rOptionU32]

/-- Case 17 (`variantCount`): `variant_count::<T>()` fails closed (generic). -/
def case17 : CapturedMir :=
  fNullary "tad::c17" tyUsize pVariantCount [.param 0 "T"]

/-- Case 18 (`needsDrop`): `needs_drop::<u32>() = false`. -/
def case18 : CapturedMir :=
  fNullary "tad::c18" tyBool pNeedsDrop [.uint .u32]

/-- Case 19 (`needsDrop`): `needs_drop::<dyn Trait>() = true`. -/
def case19 : CapturedMir :=
  fNullary "tad::c19" tyBool pNeedsDrop [rDyn]

/-- Case 20 (`needsDrop`): `needs_drop::<(OpaqueAdt, dyn Trait)>() = true` (existential). -/
def case20 : CapturedMir :=
  fNullary "tad::c20" tyBool pNeedsDrop [.tuple [rOpaque, rDyn]]

/-- Case 21 (`needsDrop`): `needs_drop::<[OpaqueAdt; 0]>() = false`. -/
def case21 : CapturedMir :=
  fNullary "tad::c21" tyBool pNeedsDrop [.array rOpaque 0]

/-- Case 22 (`needsDrop`): `needs_drop::<OpaqueAdt>()` fails closed (no drop-glue facts). -/
def case22 : CapturedMir :=
  fNullary "tad::c22" tyBool pNeedsDrop [rOpaque]

/-- Case 23 (`needsDrop`): `needs_drop::<[T; 0]>()` fails closed (generic, checked first). -/
def case23 : CapturedMir :=
  fNullary "tad::c23" tyBool pNeedsDrop [.array (.param 0 "T") 0]

/-- Case 24 (`needsDrop`): `needs_drop::<*mut OpaqueAdt>() = false` (`verus#3633`). -/
def case24 : CapturedMir :=
  fNullary "tad::c24" tyBool pNeedsDrop [.rawPtr .mut rOpaque]

/-- Case 25 (`assertInhabited`): `assert_inhabited::<u8>()` returns. -/
def case25 : CapturedMir :=
  fNullary "tad::c25" tyUnit pAssertInh [.uint .u8]

/-- Case 26 (`assertInhabited`): `assert_inhabited::<!>()` aborts. -/
def case26 : CapturedMir :=
  fNullary "tad::c26" tyUnit pAssertInh [.never]

/-- Case 27 (`assertInhabited`): `assert_inhabited::<&!>()` returns (layout-inhabited, F18). -/
def case27 : CapturedMir :=
  fNullary "tad::c27" tyUnit pAssertInh [.ref .not .never]

/-- Case 28 (`assertInhabited`): diverging `assert_inhabited::<(u8, !)>()` aborts. -/
def case28 : CapturedMir :=
  fCallDiv "tad::c28" [.tuple [.uint .u8, .never]] pAssertInh []

/-- Case 29 (`assertInhabited`): diverging passing `assert_inhabited::<u8>()` is UB. -/
def case29 : CapturedMir :=
  fCallDiv "tad::c29" [.uint .u8] pAssertInh []

/-- Case 30 (`assertInhabited`): `assert_inhabited::<OpaqueAdt>()` fails closed (no layout). -/
def case30 : CapturedMir :=
  fNullary "tad::c30" tyUnit pAssertInh [rOpaque]

/-- Case 31 (`assertInhabited`): `assert_inhabited::<ZstUninhabited>()` aborts (layout). -/
def case31 : CapturedMir :=
  fNullary "tad::c31" tyUnit pAssertInh [rZstUninhabited]

/-- Case 32 (`assertZeroValid`): `assert_zero_valid::<u32>()` returns. -/
def case32 : CapturedMir :=
  fNullary "tad::c32" tyUnit pAssertZero [.uint .u32]

/-- Case 33 (`assertZeroValid`): `assert_zero_valid::<bool>()` returns (F4). -/
def case33 : CapturedMir :=
  fNullary "tad::c33" tyUnit pAssertZero [.bool]

/-- Case 34 (`assertZeroValid`): `assert_zero_valid::<char>()` returns (F4). -/
def case34 : CapturedMir :=
  fNullary "tad::c34" tyUnit pAssertZero [.char]

/-- Case 35 (`assertZeroValid`): `assert_zero_valid::<NonZero<u8>>()` aborts. -/
def case35 : CapturedMir :=
  fNullary "tad::c35" tyUnit pAssertZero [rNonZeroU8]

/-- Case 36 (`assertZeroValid`): `assert_zero_valid::<&u32>()` aborts. -/
def case36 : CapturedMir :=
  fNullary "tad::c36" tyUnit pAssertZero [.ref .not (.uint .u32)]

/-- Case 37 (`assertZeroValid`): `assert_zero_valid::<fn()>()` aborts. -/
def case37 : CapturedMir :=
  fNullary "tad::c37" tyUnit pAssertZero [.fnPtr [] (.tuple []) .safe .rust]

/-- Case 38 (`assertZeroValid`): `assert_zero_valid::<(u32, NonZero<u8>)>()` aborts (field). -/
def case38 : CapturedMir :=
  fNullary "tad::c38" tyUnit pAssertZero [.tuple [.uint .u32, rNonZeroU8]]

/-- Case 39 (`assertZeroValid`): `assert_zero_valid::<[NonZero<u8>; 1]>()` fails closed (Class 3). -/
def case39 : CapturedMir :=
  fNullary "tad::c39" tyUnit pAssertZero [.array rNonZeroU8 1]

/-- Case 40 (`assertZeroValid`): `assert_zero_valid::<Result<NonZero<u8>, NonZero<u8>>>()` fails closed (Class 3). -/
def case40 : CapturedMir :=
  fNullary "tad::c40" tyUnit pAssertZero [rResultNz]

/-- Case 41 (`assertZeroValid`): `assert_zero_valid::<MaybeUninit<u32>>()` returns. -/
def case41 : CapturedMir :=
  fNullary "tad::c41" tyUnit pAssertZero [rMaybeUninitU32]

/-- Case 42 (`assertZeroValid`): `assert_zero_valid::<Align64Zst>()` returns. -/
def case42 : CapturedMir :=
  fNullary "tad::c42" tyUnit pAssertZero [rAlign64Zst]

/-- Case 43 (`assertZeroValid`): diverging `assert_zero_valid::<&u32>()` aborts. -/
def case43 : CapturedMir :=
  fCallDiv "tad::c43" [.ref .not (.uint .u32)] pAssertZero []

/-- Case 44 (`assertZeroValid`): `assert_zero_valid::<*const u8>()` returns. -/
def case44 : CapturedMir :=
  fNullary "tad::c44" tyUnit pAssertZero [.rawPtr .not (.uint .u8)]

/-- Case 45 (`assertZeroValid`): `assert_zero_valid::<f32>()` returns. -/
def case45 : CapturedMir :=
  fNullary "tad::c45" tyUnit pAssertZero [.float .f32]

/-- Case 46 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<u8>()` fails closed (Class 3). -/
def case46 : CapturedMir :=
  fNullary "tad::c46" tyUnit pAssertUninit [.uint .u8]

/-- Case 47 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<char>()` aborts. -/
def case47 : CapturedMir :=
  fNullary "tad::c47" tyUnit pAssertUninit [.char]

/-- Case 48 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<&u32>()` aborts. -/
def case48 : CapturedMir :=
  fNullary "tad::c48" tyUnit pAssertUninit [.ref .not (.uint .u32)]

/-- Case 49 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<&()>()` fails closed (Class 3). -/
def case49 : CapturedMir :=
  fNullary "tad::c49" tyUnit pAssertUninit [.ref .not (.tuple [])]

/-- Case 50 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<&!>()` fails closed (Class 3). -/
def case50 : CapturedMir :=
  fNullary "tad::c50" tyUnit pAssertUninit [.ref .not .never]

/-- Case 51 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<MaybeUninit<u8>>()` returns. -/
def case51 : CapturedMir :=
  fNullary "tad::c51" tyUnit pAssertUninit [rMaybeUninitU8]

/-- Case 52 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<((), MaybeUninit<u8>)>()` returns. -/
def case52 : CapturedMir :=
  fNullary "tad::c52" tyUnit pAssertUninit [.tuple [.tuple [], rMaybeUninitU8]]

/-- Case 53 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<Option<u32>>()` aborts (tag range). -/
def case53 : CapturedMir :=
  fNullary "tad::c53" tyUnit pAssertUninit [rOptionU32]

/-- Case 54 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<[MaybeUninit<u8>; 4]>()` returns. -/
def case54 : CapturedMir :=
  fNullary "tad::c54" tyUnit pAssertUninit [.array rMaybeUninitU8 4]

/-- Case 55 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<bool>()` fails closed (Class 3). -/
def case55 : CapturedMir :=
  fNullary "tad::c55" tyUnit pAssertUninit [.bool]

/-- Case 56 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<&Align64Zst>()` aborts. -/
def case56 : CapturedMir :=
  fNullary "tad::c56" tyUnit pAssertUninit [.ref .not rAlign64Zst]

/-- Case 57 (`discriminantValue`): `discriminant_value(&Ordering::Less) = -1i8` (`255`). -/
def case57 : CapturedMir :=
  fDiscr "tad::c57" tyI8 tyOrdering (.use (fConst tyOrdering 255 1)) rOrdering

/-- Case 58 (`discriminantValue`): `discriminant_value(&9u32) = 0u8` (no discriminant). -/
def case58 : CapturedMir :=
  fDiscr "tad::c58" tyU8 tyU32 (.use (fConst tyU32 9 4)) (.uint .u32)

/-- Case 59 (`discriminantValue`): `discriminant_value(&NonZeroEnum::A) = 1u8`. -/
def case59 : CapturedMir :=
  fDiscr "tad::c59" tyU8 tyNonZeroEnum (.use (fConst tyNonZeroEnum 1 1)) rNonZeroEnum

/-- Case 60 (`discriminantValue`): `discriminant_value(&Neg16::B) = 300i16` (`V2026_06_01` tag table). -/
def case60 : CapturedMir :=
  fDiscr "tad::c60" tyI16 tyNeg16 (.use (fConst tyNeg16 300 2)) rNeg16

/-- Case 61 (`discriminantValue`): undeclared in-range `Neg16` tag `5` is UB (`V2026_06_01` tag table). -/
def case61 : CapturedMir :=
  fDiscr "tad::c61" tyI16 tyNeg16 (.use (fConst tyNeg16 5 2)) rNeg16

/-- Case 62 (`discriminantValue`): `Ordering` tag `2` (outside `255..=1`) is UB. -/
def case62 : CapturedMir :=
  fDiscr "tad::c62" tyI8 tyOrdering (.use (fConst tyOrdering 2 1)) rOrdering

/-- Case 63 (`discriminantValue`): Tree Borrows: `FnEntry`-protected active `&mut Ordering` vs foreign `discriminant_value(raw)` read. -/
def case63 : CapturedMir :=
  fBody "tad::c63" tyI8 [tyOrdering, { kind := .rawPtr .mut rOrdering, layoutIdx := 3 }, tyMutRefOf rOrdering]
    [fBb [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2),
          .assign (fLoc (wl 0)) (.use (fConst tyOrdering 255 1)),
          .assign (fLoc (wl 1)) (.rawPtr .mut (fLoc (wl 0))),
          .assign (fLoc (wl 2)) (.ref (.mut false) (fLoc (wl 1) [.deref])),
          .retag .default (fLoc (wl 2))]
       (.call (fFnOp "tad::c63_callee") [.move (fLoc (wl 2)), .copy (fLoc (wl 1))]
         (fLoc 0) (some 1) .continue_),
     fBb [] .return_]

/-- Case 64 (`discriminantValue`): `discriminant_value::<!>` on a live aligned `&!` is UB (uninhabited). -/
def case64 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1005, bytes := [some 0], relocations := [], align := ⟨1⟩, mutability := .not }
  fCallRetAllocs "tad::c64" tyU8 [alloc]
    "core::intrinsics::discriminant_value" [.never] [fPtrConst .never 1005 0]

/-- Case 65 (`discriminantValue`): `discriminant_value(&Some(7u32)) = 1isize` (`V2026_06_01` tag table). -/
def case65 : CapturedMir :=
  fDiscr "tad::c65" tyIsize tyOptionU32 (.aggregate (.adt "core::option::Option" 1 none) [fConst tyU32 7 4]) rOptionU32

/-- Case 66 (`discriminantValue`): `discriminant_value(&Guarded(5)) = 0u8` (struct). -/
def case66 : CapturedMir :=
  fDiscr "tad::c66" tyU8 tyGuarded (.aggregate (.adt "tad::Guarded" 0 none) [fConst tyU32 5 4]) rGuarded

/-- Case 67 (`discriminantValue`): niche-encoded `Option<NonZero<u8>>` fails closed. -/
def case67 : CapturedMir :=
  fDiscr "tad::c67" tyIsize tyOptionNonZeroU8 (.use (fConst tyOptionNonZeroU8 0 1)) rOptionNonZeroU8

/-- Case 68 (`discriminantValue`): `PresentNever::B` tag `1` outside `0..=0` is UB (`V2026_06_01` tag table). -/
def case68 : CapturedMir :=
  fDiscr "tad::c68" tyIsize tyPresentNever (.aggregate (.adt "tad::PresentNever" 1 none) [fConst tyU32 7 4]) rPresentNever

/-- Case 69 (`abortImmediate`): diverging `abort_immediate()` aborts. -/
def case69 : CapturedMir :=
  fCallDiv "tad::c69" [] "core::intrinsics::abort_immediate" []

/-- Case 70 (`abortImmediate`): `abort_immediate()` with a return target aborts. -/
def case70 : CapturedMir :=
  fCallRet "tad::c70" tyUnit [] [] "core::intrinsics::abort_immediate" [] []

/-- Case 71 (`abortImmediate`): `core::intrinsics::abort()` with a return target aborts. -/
def case71 : CapturedMir :=
  fCallRet "tad::c71" tyUnit [] [] "core::intrinsics::abort" [] []

/-- Case 72 (`abortImmediate`): diverging `core::intrinsics::abort()` aborts. -/
def case72 : CapturedMir :=
  fCallDiv "tad::c72" [] "core::intrinsics::abort" []

/-- Case 73 (`abortImmediate`): `abort_immediate(1u8)` is UB (wrong arity). -/
def case73 : CapturedMir :=
  fCallDiv "tad::c73" [] "core::intrinsics::abort_immediate" [fConst tyU8 1 1]

/-- Case 74 (`floatToIntUnchecked`): `-0.9f32 -> u8 = 0`. -/
def case74 : CapturedMir :=
  fF2I "tad::c74" tyF32 tyU8 4 0xBF666666

/-- Case 75 (`floatToIntUnchecked`): `255.99f32 -> u8 = 255`. -/
def case75 : CapturedMir :=
  fF2I "tad::c75" tyF32 tyU8 4 0x437FFD71

/-- Case 76 (`floatToIntUnchecked`): `-128.99f32 -> i8 = -128`. -/
def case76 : CapturedMir :=
  fF2I "tad::c76" tyF32 tyI8 4 0xC300FD71

/-- Case 77 (`floatToIntUnchecked`): `-2147483648.0f32 -> i32 = i32::MIN`. -/
def case77 : CapturedMir :=
  fF2I "tad::c77" tyF32 tyI32 4 0xCF000000

/-- Case 78 (`floatToIntUnchecked`): `-2147483904.0f32 -> i32` is UB. -/
def case78 : CapturedMir :=
  fF2I "tad::c78" tyF32 tyI32 4 0xCF000001

/-- Case 79 (`floatToIntUnchecked`): `256.0f32 -> u8` is UB. -/
def case79 : CapturedMir :=
  fF2I "tad::c79" tyF32 tyU8 4 0x43800000

/-- Case 80 (`floatToIntUnchecked`): `-1.0f32 -> u8` is UB. -/
def case80 : CapturedMir :=
  fF2I "tad::c80" tyF32 tyU8 4 0xBF800000

/-- Case 81 (`floatToIntUnchecked`): `NaN -> u8` is UB. -/
def case81 : CapturedMir :=
  fF2I "tad::c81" tyF32 tyU8 4 0x7FC00000

/-- Case 82 (`floatToIntUnchecked`): `+inf -> u8` is UB. -/
def case82 : CapturedMir :=
  fF2I "tad::c82" tyF32 tyU8 4 0x7F800000

/-- Case 83 (`floatToIntUnchecked`): `-2^127f64 -> i128 = i128::MIN`. -/
def case83 : CapturedMir :=
  fF2I "tad::c83" tyF64 tyI128 8 0xC7E0000000000000

/-- Case 84 (`floatToIntUnchecked`): `2^127f64 -> i128` is UB. -/
def case84 : CapturedMir :=
  fF2I "tad::c84" tyF64 tyI128 8 0x47E0000000000000

/-- Case 85 (`floatToIntUnchecked`): `2^127f64 -> u128 = 2^127`. -/
def case85 : CapturedMir :=
  fF2I "tad::c85" tyF64 tyU128 8 0x47E0000000000000

/-- Case 86 (`floatToIntUnchecked`): `f16 -> i16` fails closed. -/
def case86 : CapturedMir :=
  fF2I "tad::c86" { kind := .float .f16, layoutIdx := 27 } tyI16 2 0x3C00

/-- Case 87 (`floatToIntUnchecked`): `float_to_int_unchecked` with two operands is UB. -/
def case87 : CapturedMir :=
  fCallRet "tad::c87" tyU8 [] [] pFloatToInt [.float .f32, .uint .u8] [fConst tyF32 0x3F800000 4, fConst tyF32 0x3F800000 4]

/-- Case 88 (`floatToIntUnchecked`): `-0.0f64 -> i64 = 0`. -/
def case88 : CapturedMir :=
  fF2I "tad::c88" tyF64 tyI64 8 0x8000000000000000

/-- Case 89 (`offsetOf`): `offset_of` with an uninitialized `u32` variant operand is UB (F11). -/
def case89 : CapturedMir :=
  fCallRet "tad::c89" tyUsize [tyU32] [.storageLive (wl 0)]
    pOffsetOf [.tuple [.uint .u8, .uint .u32]] [.copy (fLoc (wl 0)), fConst tyU32 0 4]

/-- Case 90 (`assertZeroValid`): `assert_zero_valid::<*const T>()` fails closed (generic pointee may be `dyn Trait`). -/
def case90 : CapturedMir :=
  fNullary "tad::c90" tyUnit pAssertZero [.rawPtr .not (.param 0 "T")]

/-- Case 91 (`assertZeroValid`): `assert_zero_valid::<*const dyn Trait>()` aborts (non-null vtable). -/
def case91 : CapturedMir :=
  fNullary "tad::c91" tyUnit pAssertZero [.rawPtr .not rDyn]

/-- Case 92 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<PresentNever>()` aborts (memory-ABI tag `0..=0`). -/
def case92 : CapturedMir :=
  fNullary "tad::c92" tyUnit pAssertUninit [rPresentNever]

/-- Case 93 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<TagAt4>()` aborts (memory-ABI `u32` tag `0..=1`). -/
def case93 : CapturedMir :=
  fNullary "tad::c93" tyUnit pAssertUninit [rTagAt4]

/-- Case 94 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<Box<u32>>()` aborts (`builtin_deref`, F3). -/
def case94 : CapturedMir :=
  fNullary "tad::c94" tyUnit pAssertUninit [rBoxU32]

/-- Case 95 (`assertMemUninitializedValid`): `assert_mem_uninitialized_valid::<Box<()>>()` fails closed (Class 3, F3). -/
def case95 : CapturedMir :=
  fNullary "tad::c95" tyUnit pAssertUninit [rBoxUnit]

/-- Case 96 (`assertInhabited`): `assert_inhabited::<Box<!>>()` returns (layout-inhabited, F18). -/
def case96 : CapturedMir :=
  fNullary "tad::c96" tyUnit pAssertInh [rBoxNever]

/-- Case 97 (`discriminantValue`): global `Option<u32>::Some(<uninit>)` reads ONLY the tag (`1isize`, F7, V06 tag table). -/
def case97 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1001,
      bytes := [some 1, some 0, some 0, some 0, none, none, none, none],
      relocations := [], align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c97" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rOptionU32] [fPtrConst rOptionU32 1001 0]

/-- Case 98 (`discriminantValue`): global `Option<u32>` with uninit tag and init payload is UB (F7). -/
def case98 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1002,
      bytes := [none, none, none, none, some 7, some 0, some 0, some 0],
      relocations := [], align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c98" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rOptionU32] [fPtrConst rOptionU32 1002 0]

/-- Case 99 (`discriminantValue`): global `TagAt4` with uninit `[0..4)` and tag `1` at `[4..8)` returns `1isize` (F7, V06 tag table). -/
def case99 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1003,
      bytes := [none, none, none, none, some 1, some 0, some 0, some 0],
      relocations := [], align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c99" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rTagAt4] [fPtrConst rTagAt4 1003 0]

/-- Case 100 (`discriminantValue`): `discriminant_value::<u32>(null)` is UB (`deref_pointer` rejects null `&u32`). -/
def case100 : CapturedMir :=
  fCallRet "tad::c100" tyU8 [] []
    "core::intrinsics::discriminant_value" [.uint .u32] [fPtrConst (.uint .u32) 0 0]

/-- Case 101 (`discriminantValue`): `discriminant_value::<Option<!>>(null)` is UB (`deref_pointer` rejects null `&Option<!>`). -/
def case101 : CapturedMir :=
  fCallRet "tad::c101" tyIsize [] []
    "core::intrinsics::discriminant_value" [rOptionNever] [fPtrConst rOptionNever 0 0]

/-- Case 102 (`discriminantValue`): `PartialEmpty::B` (`aggregate 1 [.unit]`) fails closed (no per-variant inhabitedness facts). -/
def case102 : CapturedMir :=
  fDiscr "tad::c102" tyU8 tyPartialEmpty
    (.aggregate (.adt "tad::PartialEmpty" 1 none) [.constant { ty := tyUnit, val := .zeroSized }])
    rPartialEmpty

/-- Case 103 (`discriminantValue`): misaligned global pointer (`offset = 1`) to `Option<u32>` (`align = 4`) is UB. -/
def case103 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1004,
      bytes := [some 0, some 1, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0],
      relocations := [], align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c103" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rOptionU32] [fPtrConst rOptionU32 1004 1]

/-- Case 104 (`discriminantValue`): null pointer to multi-variant `Ordering` is UB. -/
def case104 : CapturedMir :=
  fCallRet "tad::c104" tyI8 [] []
    "core::intrinsics::discriminant_value" [rOrdering] [fPtrConst rOrdering 0 0]

/-- Case 105 (`discriminantValue`): a `*const Ordering` obtained by casting a pointer to a
`(u8, u8)` local fails closed (the borrowed place's type is not `Ordering`, so its
structural `Value.aggregate` must not be reinterpreted as an `Ordering` variant). -/
def case105 : CapturedMir :=
  fCallRet "tad::c105" tyI8
    [{ kind := .tuple [.uint .u8, .uint .u8], layoutIdx := 10 },
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 }]
    [.storageLive (wl 0), .storageLive (wl 1),
     .assign (fLoc (wl 0)) (.aggregate .tuple [fConst tyU8 0 1, fConst tyU8 0 1]),
     .assign (fLoc (wl 1)) (.rawPtr .not (fLoc (wl 0)))]
    "core::intrinsics::discriminant_value" [rOrdering] [.copy (fLoc (wl 1))]

/-- Case 106 (`discriminantValue`): `discriminant_value::<Option<!>>(NonNull::dangling())`
(`1usize` integer ZST reference, `align = 1`) returns `0isize` without reading memory. -/
def case106 : CapturedMir :=
  fCallRet "tad::c106" tyIsize [] []
    "core::intrinsics::discriminant_value" [rOptionNever]
    [.constant { ty := tyRefOf rOptionNever, val := .scalar (.int ⟨1, 8⟩) }]

/-- Case 107 (`discriminantValue`): `discriminant_value::<u32>` on a live aligned global
allocation of 4 uninitialized bytes returns `0u8` without reading the uninitialized bytes. -/
def case107 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1007, bytes := [none, none, none, none], relocations := [],
      align := ⟨4⟩, mutability := .not }
  fCallRetAllocs "tad::c107" tyU8 [alloc]
    "core::intrinsics::discriminant_value" [.uint .u32] [fPtrConst (.uint .u32) 1007 0]

/-- Case 108 (`discriminantValue`): misaligned ZST integer reference (`1usize` as `&Align64Zst`,
`align = 64`) is UB. -/
def case108 : CapturedMir :=
  fCallRet "tad::c108" tyU8 [] []
    "core::intrinsics::discriminant_value" [rAlign64Zst]
    [.constant { ty := tyRefOf rAlign64Zst, val := .scalar (.int ⟨1, 8⟩) }]

/-- Case 109 (`discriminantValue`): non-zero stack offset pointer (`arith_offset::<u8>(ptr, 4)`
into a `(u32, (u8, u8))` local, cast to `*const Ordering`) fails closed rather than
reinterpreting the nested `(u8, u8)` aggregate as `Ordering::Less`. -/
def case109 : CapturedMir :=
  let innerTy : Ty := { kind := .tuple [.uint .u8, .uint .u8], layoutIdx := 10 }
  let outerTy : Ty := { kind := .tuple [.uint .u32, innerTy.kind], layoutIdx := 10 }
  fBody "tad::c109" tyI8
    [outerTy,
     { kind := .rawPtr .not (.uint .u8), layoutIdx := 3 },
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 },
     innerTy]
    [fBb
       [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2), .storageLive (wl 3),
        .assign (fLoc (wl 3)) (.aggregate .tuple [fConst tyU8 0 1, fConst tyU8 0 1]),
        .assign (fLoc (wl 0)) (.aggregate .tuple [fConst tyU32 0 4, .copy (fLoc (wl 3))]),
        .assign (fLoc (wl 1)) (.rawPtr .not (fLoc (wl 0)))]
       (.call (fFnOp "core::intrinsics::arith_offset" [.uint .u8])
         [.copy (fLoc (wl 1)), fConst tyIsize 4 8] (fLoc (wl 2)) (some 1) .continue_),
     fBb []
       (.call (fFnOp "core::intrinsics::discriminant_value" [rOrdering])
         [.copy (fLoc (wl 2))] (fLoc 0) (some 2) .continue_),
     fBb [] .return_]

/-- Case 110 (`floatToIntUnchecked`): `float_to_int_unchecked::<f32, u8>` with a mismatched
`u32` destination place is UB (ABI return-type mismatch). -/
def case110 : CapturedMir :=
  fCallRet "tad::c110" tyU32 [] [] pFloatToInt [.float .f32, .uint .u8]
    [fConst tyF32 0x3F800000 4]

/-- Case 111 (`discriminantValue`): `discriminant_value::<u32>` through a stack `&u32`
dangling after `StorageDead` is UB (`entry.allocDead` / disabled borrow). -/
def case111 : CapturedMir :=
  fCallRet "tad::c111" tyU8 [tyU32, tyRefOf (.uint .u32)]
    [.storageLive (wl 0), .storageLive (wl 1),
     .assign (fLoc (wl 0)) (.use (fConst tyU32 9 4)),
     .assign (fLoc (wl 1)) (.ref .shared (fLoc (wl 0))),
     .storageDead (wl 0)]
    "core::intrinsics::discriminant_value" [.uint .u32] [.copy (fLoc (wl 1))]

/-- Case 112 (`discriminantValue`): global `Option<u32>` whose tag bytes hold a pointer
relocation fails closed (the pointer's address is unmodeled), never an integer
read of the stored relocation bytes (which would give `None = 0`). -/
def case112 : CapturedMir :=
  let alloc : CapturedAllocation :=
    { allocId := 1012,
      bytes := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0],
      relocations := [(0, { allocId := 1001, offsetBytes := 0 })], align := ⟨8⟩,
      mutability := .not }
  fCallRetAllocs "tad::c112" tyIsize [alloc]
    "core::intrinsics::discriminant_value" [rOptionU32] [fPtrConst rOptionU32 1012 0]

/-- Case 113 (`discriminantValue`): stack `[Ordering; 2]` indexed via `arith_offset::<Ordering>(arr_ptr, 1)`
returns element 1's discriminant (`Ordering::Greater = 1i8`) in both dialects. -/
def case113 : CapturedMir :=
  let arrTy : Ty := { kind := .array rOrdering 2, layoutIdx := 0 }
  fBody "tad::c113" tyI8
    [arrTy,
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 },
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 }]
    [fBb
       [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2),
        .assign (fLoc (wl 0)) (.aggregate (.array tyOrdering)
          [fConst tyOrdering 255 1, fConst tyOrdering 1 1]),
        .assign (fLoc (wl 1)) (.rawPtr .not (fLoc (wl 0)))]
       (.call (fFnOp "core::intrinsics::arith_offset" [rOrdering])
         [.copy (fLoc (wl 1)), fConst tyIsize 1 8] (fLoc (wl 2)) (some 1) .continue_),
     fBb []
       (.call (fFnOp "core::intrinsics::discriminant_value" [rOrdering])
         [.copy (fLoc (wl 2))] (fLoc 0) (some 2) .continue_),
     fBb [] .return_]

/-- Case 114 (`discriminantValue`): stack `[Ordering; 2]` one-past-the-end
`arith_offset::<Ordering>(arr_ptr, 2)` dereferenced by `discriminant_value` is UB. -/
def case114 : CapturedMir :=
  let arrTy : Ty := { kind := .array rOrdering 2, layoutIdx := 0 }
  fBody "tad::c114" tyI8
    [arrTy,
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 },
     { kind := .rawPtr .not rOrdering, layoutIdx := 3 }]
    [fBb
       [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2),
        .assign (fLoc (wl 0)) (.aggregate (.array tyOrdering)
          [fConst tyOrdering 255 1, fConst tyOrdering 1 1]),
        .assign (fLoc (wl 1)) (.rawPtr .not (fLoc (wl 0)))]
       (.call (fFnOp "core::intrinsics::arith_offset" [rOrdering])
         [.copy (fLoc (wl 1)), fConst tyIsize 2 8] (fLoc (wl 2)) (some 1) .continue_),
     fBb []
       (.call (fFnOp "core::intrinsics::discriminant_value" [rOrdering])
         [.copy (fLoc (wl 2))] (fLoc 0) (some 2) .continue_),
     fBb [] .return_]

/-- Case 115 (`discriminantValue`): a stack `Ordering` slot holding a provenance pointer
fails closed (`.unsupported`, consistent with global relocations) rather than returning
false UB. -/
def case115 : CapturedMir :=
  fCallRet "tad::c115" tyI8
    [tyOrdering, tyU8, tyRefOf rOrdering]
    [.storageLive (wl 0), .storageLive (wl 1), .storageLive (wl 2),
     .assign (fLoc (wl 1)) (.use (fConst tyU8 0 1)),
     .assign (fLoc (wl 0)) (.rawPtr .not (fLoc (wl 1))),
     .assign (fLoc (wl 2)) (.ref .shared (fLoc (wl 0)))]
    "core::intrinsics::discriminant_value" [rOrdering] [.copy (fLoc (wl 2))]

/-- Canonical fixture of each case (`none` outside `0 .. tadCaseCount - 1`). -/
def fixture? : Nat → Option CapturedMir
  | 0 => some case0
  | 1 => some case1
  | 2 => some case2
  | 3 => some case3
  | 4 => some case4
  | 5 => some case5
  | 6 => some case6
  | 7 => some case7
  | 8 => some case8
  | 9 => some case9
  | 10 => some case10
  | 11 => some case11
  | 12 => some case12
  | 13 => some case13
  | 14 => some case14
  | 15 => some case15
  | 16 => some case16
  | 17 => some case17
  | 18 => some case18
  | 19 => some case19
  | 20 => some case20
  | 21 => some case21
  | 22 => some case22
  | 23 => some case23
  | 24 => some case24
  | 25 => some case25
  | 26 => some case26
  | 27 => some case27
  | 28 => some case28
  | 29 => some case29
  | 30 => some case30
  | 31 => some case31
  | 32 => some case32
  | 33 => some case33
  | 34 => some case34
  | 35 => some case35
  | 36 => some case36
  | 37 => some case37
  | 38 => some case38
  | 39 => some case39
  | 40 => some case40
  | 41 => some case41
  | 42 => some case42
  | 43 => some case43
  | 44 => some case44
  | 45 => some case45
  | 46 => some case46
  | 47 => some case47
  | 48 => some case48
  | 49 => some case49
  | 50 => some case50
  | 51 => some case51
  | 52 => some case52
  | 53 => some case53
  | 54 => some case54
  | 55 => some case55
  | 56 => some case56
  | 57 => some case57
  | 58 => some case58
  | 59 => some case59
  | 60 => some case60
  | 61 => some case61
  | 62 => some case62
  | 63 => some case63
  | 64 => some case64
  | 65 => some case65
  | 66 => some case66
  | 67 => some case67
  | 68 => some case68
  | 69 => some case69
  | 70 => some case70
  | 71 => some case71
  | 72 => some case72
  | 73 => some case73
  | 74 => some case74
  | 75 => some case75
  | 76 => some case76
  | 77 => some case77
  | 78 => some case78
  | 79 => some case79
  | 80 => some case80
  | 81 => some case81
  | 82 => some case82
  | 83 => some case83
  | 84 => some case84
  | 85 => some case85
  | 86 => some case86
  | 87 => some case87
  | 88 => some case88
  | 89 => some case89
  | 90 => some case90
  | 91 => some case91
  | 92 => some case92
  | 93 => some case93
  | 94 => some case94
  | 95 => some case95
  | 96 => some case96
  | 97 => some case97
  | 98 => some case98
  | 99 => some case99
  | 100 => some case100
  | 101 => some case101
  | 102 => some case102
  | 103 => some case103
  | 104 => some case104
  | 105 => some case105
  | 106 => some case106
  | 107 => some case107
  | 108 => some case108
  | 109 => some case109
  | 110 => some case110
  | 111 => some case111
  | 112 => some case112
  | 113 => some case113
  | 114 => some case114
  | 115 => some case115
  | _ => none

/-- Callee of the Tree Borrows case `63`: `fn(x: &mut Ordering, raw: *mut Ordering) -> i8` with
a `FnEntry` retag of `x`, a write through `x`, then `discriminant_value(raw)`. -/
def case63Callee : CapturedMir :=
  { defPath := "tad::c63_callee", phase := .runtimePostCleanup, role := .subject, argCount := 2,
    localDecls := ([tyI8, tyMutRefOf rOrdering, { kind := .rawPtr .mut rOrdering, layoutIdx := 3 }] ++ witnessDecls).map fDecl,
    basicBlocks :=
      [fBb [.retag .fnEntry (fLoc 1),
            .assign (fLoc 1 [.deref]) (.use (fConst tyOrdering 255 1))]
         (.call (fFnOp "core::intrinsics::discriminant_value" [rOrdering]) [.copy (fLoc 2)]
           (fLoc 0) (some 1) .continue_),
       fBb [] .return_],
    fnAbi := fFnAbi, layouts := tadLayouts, allocations := [] }

/-- Linked callees of each case. -/
def calleesOf : Nat → List CapturedMir
  | 63 => [case63Callee]
  | _ => []


end TadV08


/-! ### `V2026_06_01` runner: unmodified `stepMirFn` -/

namespace TadV06

open Trusted.Rustc.V2026_06_01 Trusted.Rustc.V2026_06_01.MirAst Trusted.Rustc.V2026_06_01.MirSemantics

/-- `basic` mode image of a body: every `retag` statement becomes `nop` (no
borrow-tracker retags), exactly as in the earlier dual-authority bundles. -/
def eraseRetags (b : CapturedMir) : CapturedMir :=
  { b with basicBlocks := b.basicBlocks.map fun bb =>
      { bb with statements := bb.statements.map fun st =>
          match st.kind with
          | .retag _ _ => { st with kind := .nop }
          | _ => st } }

/-- Observation of a returned value. -/
def obsOfValue : Value → TadRaw
  | .scalar sc => .ret (.scalar sc.bits sc.sizeBytes)
  | .unit => .ret .unit
  | _ => .retOther

/-- State of a bounded run. -/
inductive RunState : Type where
  | running (s : MachineState)
  | done (o : TadRaw)

/-- One unmodified `stepMirFn` step, read off its `MirStepNode`. -/
def step (body : CapturedMir) : RunState → RunState
  | .done o => .done o
  | .running s =>
    match stepMirFn body s with
    | .tau (.running s') => .running s'
    | .tau (.halted (.normal r)) => .done (obsOfValue r.1)
    | .tau (.halted .abort) => .done (.ret .abort)
    | .tau (.halted .panic) => .done .panic
    | .tau (.faulted .ub) => .done .ub
    | .tau (.faulted .unsupported) => .done .unsupported
    | .tau (.faulted .outOfFuel) => .done .outOfFuel
    | .ret (.normal r) => .done (obsOfValue r.1)
    | .ret .abort => .done (.ret .abort)
    | .ret .panic => .done .panic
    | .vis (.inl (.fail .ub)) _ => .done .ub
    | .vis (.inl (.fail .unsupported)) _ => .done .unsupported
    | .vis (.inl (.fail .outOfFuel)) _ => .done .outOfFuel
    | .vis (.inr (.inl (.emit _))) cont =>
      match cont PUnit.unit with
      | .running s' => .running s'
      | _ => .done .extCall
    | .vis (.inr (.inr _)) _ => .done .extCall

/-- Run `body` from its entry state for `tadFuel` steps (`basic` mode erases
retags first). -/
def run (tb : Bool) (body : CapturedMir) (callees : List CapturedMir) : TadRaw :=
  let b := if tb then body else eraseRetags body
  let cs := if tb then callees else callees.map eraseRetags
  match Nat.repeat (step b) tadFuel (.running (initMachineStateWithCallees b [] cs)) with
  | .done o => o
  | .running _ => .outOfFuel

/-- Raw observation of canonical case `idx` in mode `tb` (`.outOfRange` outside
the catalog). -/
def observe (tb : Bool) (idx : Nat) : TadRaw :=
  match fixture? idx with
  | none => .outOfRange
  | some body => run tb body (calleesOf idx)

end TadV06


/-! ### `V2026_08_01` runner: unmodified `stepMirFn` -/

namespace TadV08

open Trusted.Rustc.V2026_08_01 Trusted.Rustc.V2026_08_01.MirAst Trusted.Rustc.V2026_08_01.MirSemantics

/-- `basic` mode image of a body: every `retag` statement becomes `nop` (no
borrow-tracker retags), exactly as in the earlier dual-authority bundles. -/
def eraseRetags (b : CapturedMir) : CapturedMir :=
  { b with basicBlocks := b.basicBlocks.map fun bb =>
      { bb with statements := bb.statements.map fun st =>
          match st.kind with
          | .retag _ _ => { st with kind := .nop }
          | _ => st } }

/-- Observation of a returned value. -/
def obsOfValue : Value → TadRaw
  | .scalar sc => .ret (.scalar sc.bits sc.sizeBytes)
  | .unit => .ret .unit
  | _ => .retOther

/-- State of a bounded run. -/
inductive RunState : Type where
  | running (s : MachineState)
  | done (o : TadRaw)

/-- One unmodified `stepMirFn` step, read off its `MirStepNode`. -/
def step (body : CapturedMir) : RunState → RunState
  | .done o => .done o
  | .running s =>
    match stepMirFn body s with
    | .tau (.running s') => .running s'
    | .tau (.halted (.normal r)) => .done (obsOfValue r.1)
    | .tau (.halted .abort) => .done (.ret .abort)
    | .tau (.halted .panic) => .done .panic
    | .tau (.faulted .ub) => .done .ub
    | .tau (.faulted .unsupported) => .done .unsupported
    | .tau (.faulted .outOfFuel) => .done .outOfFuel
    | .ret (.normal r) => .done (obsOfValue r.1)
    | .ret .abort => .done (.ret .abort)
    | .ret .panic => .done .panic
    | .vis (.inl (.fail .ub)) _ => .done .ub
    | .vis (.inl (.fail .unsupported)) _ => .done .unsupported
    | .vis (.inl (.fail .outOfFuel)) _ => .done .outOfFuel
    | .vis (.inr (.inl (.emit _))) cont =>
      match cont PUnit.unit with
      | .running s' => .running s'
      | _ => .done .extCall
    | .vis (.inr (.inr _)) _ => .done .extCall

/-- Run `body` from its entry state for `tadFuel` steps (`basic` mode erases
retags first). -/
def run (tb : Bool) (body : CapturedMir) (callees : List CapturedMir) : TadRaw :=
  let b := if tb then body else eraseRetags body
  let cs := if tb then callees else callees.map eraseRetags
  match Nat.repeat (step b) tadFuel (.running (initMachineStateWithCallees b [] cs)) with
  | .done o => o
  | .running _ => .outOfFuel

/-- Raw observation of canonical case `idx` in mode `tb` (`.outOfRange` outside
the catalog). -/
def observe (tb : Bool) (idx : Nat) : TadRaw :=
  match fixture? idx with
  | none => .outOfRange
  | some body => run tb body (calleesOf idx)

end TadV08


/-! ## §4. Trusted observers and kernel-checked tables -/

/-- **Trusted observer (`V2026_06_01`)**: executes unmodified
`Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn` on the frozen fixture of
case `idx` (`tb = false`: `basic`, retags erased; `tb = true`: `treeBorrows`). -/
def tadTrustedObserve (tb : Bool) (idx : Nat) : TadObs :=
  (TadV06.observe tb idx).verdict

/-- **Trusted observer (`V2026_08_01`)**: executes unmodified
`Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn` on the lockstep fixture. -/
def tadTrustedV08Observe (tb : Bool) (idx : Nat) : TadObs :=
  (TadV08.observe tb idx).verdict

/-- Frozen `V2026_06_01` raw table, `basic` mode. -/
def tadExpectedV06Basic : List TadRaw :=
  [ .ret (.scalar 4 8),
    .ret (.scalar 8 8),
    .ret (.scalar 0 8),
    .unsupported,
    .ub,
    .ret (.scalar 8 8),
    .ret (.scalar 64 8),
    .ret (.scalar 4 8),
    .unsupported,
    .ret (.scalar 5 8),
    .ret (.scalar 4 8),
    .ret (.scalar 0 8),
    .unsupported,
    .ub,
    .ret (.scalar 4 8),
    .ret (.scalar 0 8),
    .unsupported,
    .unsupported,
    .ret (.scalar 0 1),
    .ret (.scalar 1 1),
    .ret (.scalar 1 1),
    .ret (.scalar 0 1),
    .unsupported,
    .unsupported,
    .ret (.scalar 0 1),
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .ret .abort,
    .ub,
    .unsupported,
    .ret .abort,
    .ret .unit,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .unsupported,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .ret .unit,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .unsupported,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .unsupported,
    .ret .abort,
    .ret (.scalar 255 1),
    .ret (.scalar 0 1),
    .ret (.scalar 1 1),
    .ret (.scalar 300 2),
    .ub,
    .ub,
    .ret (.scalar 255 1),
    .ub,
    .ret (.scalar 1 8),
    .ret (.scalar 0 1),
    .unsupported,
    .ub,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ub,
    .ret (.scalar 0 1),
    .ret (.scalar 255 1),
    .ret (.scalar 128 1),
    .ret (.scalar 2147483648 4),
    .ub,
    .ub,
    .ub,
    .ub,
    .ub,
    .ret (.scalar 170141183460469231731687303715884105728 16),
    .ub,
    .ret (.scalar 170141183460469231731687303715884105728 16),
    .unsupported,
    .ub,
    .ret (.scalar 0 8),
    .ub,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .ret .unit,
    .ret (.scalar 1 8),
    .ub,
    .ret (.scalar 1 8),
    .ub,
    .ub,
    .unsupported,
    .ub,
    .ub,
    .unsupported,
    .ret (.scalar 0 8),
    .ret (.scalar 0 1),
    .ub,
    .unsupported,
    .ub,
    .ub,
    .unsupported,
    .ret (.scalar 1 1),
    .ub,
    .unsupported ]

/-- Frozen `V2026_06_01` raw table, `treeBorrows` mode (only case `63` differs). -/
def tadExpectedV06Tb : List TadRaw :=
  [ .ret (.scalar 4 8),
    .ret (.scalar 8 8),
    .ret (.scalar 0 8),
    .unsupported,
    .ub,
    .ret (.scalar 8 8),
    .ret (.scalar 64 8),
    .ret (.scalar 4 8),
    .unsupported,
    .ret (.scalar 5 8),
    .ret (.scalar 4 8),
    .ret (.scalar 0 8),
    .unsupported,
    .ub,
    .ret (.scalar 4 8),
    .ret (.scalar 0 8),
    .unsupported,
    .unsupported,
    .ret (.scalar 0 1),
    .ret (.scalar 1 1),
    .ret (.scalar 1 1),
    .ret (.scalar 0 1),
    .unsupported,
    .unsupported,
    .ret (.scalar 0 1),
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .ret .abort,
    .ub,
    .unsupported,
    .ret .abort,
    .ret .unit,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .unsupported,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .ret .unit,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .unsupported,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .unsupported,
    .ret .abort,
    .ret (.scalar 255 1),
    .ret (.scalar 0 1),
    .ret (.scalar 1 1),
    .ret (.scalar 300 2),
    .ub,
    .ub,
    .ub,
    .ub,
    .ret (.scalar 1 8),
    .ret (.scalar 0 1),
    .unsupported,
    .ub,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ub,
    .ret (.scalar 0 1),
    .ret (.scalar 255 1),
    .ret (.scalar 128 1),
    .ret (.scalar 2147483648 4),
    .ub,
    .ub,
    .ub,
    .ub,
    .ub,
    .ret (.scalar 170141183460469231731687303715884105728 16),
    .ub,
    .ret (.scalar 170141183460469231731687303715884105728 16),
    .unsupported,
    .ub,
    .ret (.scalar 0 8),
    .ub,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .ret .unit,
    .ret (.scalar 1 8),
    .ub,
    .ret (.scalar 1 8),
    .ub,
    .ub,
    .unsupported,
    .ub,
    .ub,
    .unsupported,
    .ret (.scalar 0 8),
    .ret (.scalar 0 1),
    .ub,
    .unsupported,
    .ub,
    .ub,
    .unsupported,
    .ret (.scalar 1 1),
    .ub,
    .unsupported ]

/-- Frozen `V2026_08_01` raw table, `basic` mode. -/
def tadExpectedV08Basic : List TadRaw :=
  [ .ret (.scalar 4 8),
    .ret (.scalar 8 8),
    .ret (.scalar 0 8),
    .unsupported,
    .ub,
    .ret (.scalar 8 8),
    .ret (.scalar 64 8),
    .ret (.scalar 4 8),
    .unsupported,
    .ret (.scalar 5 8),
    .ret (.scalar 4 8),
    .ret (.scalar 0 8),
    .unsupported,
    .ub,
    .ret (.scalar 4 8),
    .ret (.scalar 0 8),
    .unsupported,
    .unsupported,
    .ret (.scalar 0 1),
    .ret (.scalar 1 1),
    .ret (.scalar 1 1),
    .ret (.scalar 0 1),
    .unsupported,
    .unsupported,
    .ret (.scalar 0 1),
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .ret .abort,
    .ub,
    .unsupported,
    .ret .abort,
    .ret .unit,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .unsupported,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .ret .unit,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .unsupported,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .unsupported,
    .ret .abort,
    .ret (.scalar 255 1),
    .ret (.scalar 0 1),
    .ret (.scalar 1 1),
    .unsupported,
    .unsupported,
    .ub,
    .ret (.scalar 255 1),
    .ub,
    .unsupported,
    .ret (.scalar 0 1),
    .unsupported,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ub,
    .ret (.scalar 0 1),
    .ret (.scalar 255 1),
    .ret (.scalar 128 1),
    .ret (.scalar 2147483648 4),
    .ub,
    .ub,
    .ub,
    .ub,
    .ub,
    .ret (.scalar 170141183460469231731687303715884105728 16),
    .ub,
    .ret (.scalar 170141183460469231731687303715884105728 16),
    .unsupported,
    .ub,
    .ret (.scalar 0 8),
    .ub,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .ret .unit,
    .unsupported,
    .ub,
    .ret (.scalar 1 8),
    .ub,
    .ub,
    .unsupported,
    .ub,
    .ub,
    .unsupported,
    .ret (.scalar 0 8),
    .ret (.scalar 0 1),
    .ub,
    .unsupported,
    .ub,
    .ub,
    .unsupported,
    .ret (.scalar 1 1),
    .ub,
    .unsupported ]

/-- Frozen `V2026_08_01` raw table, `treeBorrows` mode. -/
def tadExpectedV08Tb : List TadRaw :=
  [ .ret (.scalar 4 8),
    .ret (.scalar 8 8),
    .ret (.scalar 0 8),
    .unsupported,
    .ub,
    .ret (.scalar 8 8),
    .ret (.scalar 64 8),
    .ret (.scalar 4 8),
    .unsupported,
    .ret (.scalar 5 8),
    .ret (.scalar 4 8),
    .ret (.scalar 0 8),
    .unsupported,
    .ub,
    .ret (.scalar 4 8),
    .ret (.scalar 0 8),
    .unsupported,
    .unsupported,
    .ret (.scalar 0 1),
    .ret (.scalar 1 1),
    .ret (.scalar 1 1),
    .ret (.scalar 0 1),
    .unsupported,
    .unsupported,
    .ret (.scalar 0 1),
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .ret .abort,
    .ub,
    .unsupported,
    .ret .abort,
    .ret .unit,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .unsupported,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .ret .unit,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .unsupported,
    .ret .unit,
    .ret .unit,
    .ret .abort,
    .ret .unit,
    .unsupported,
    .ret .abort,
    .ret (.scalar 255 1),
    .ret (.scalar 0 1),
    .ret (.scalar 1 1),
    .unsupported,
    .unsupported,
    .ub,
    .ub,
    .ub,
    .unsupported,
    .ret (.scalar 0 1),
    .unsupported,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ub,
    .ret (.scalar 0 1),
    .ret (.scalar 255 1),
    .ret (.scalar 128 1),
    .ret (.scalar 2147483648 4),
    .ub,
    .ub,
    .ub,
    .ub,
    .ub,
    .ret (.scalar 170141183460469231731687303715884105728 16),
    .ub,
    .ret (.scalar 170141183460469231731687303715884105728 16),
    .unsupported,
    .ub,
    .ret (.scalar 0 8),
    .ub,
    .unsupported,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .ret .abort,
    .unsupported,
    .ret .unit,
    .unsupported,
    .ub,
    .ret (.scalar 1 8),
    .ub,
    .ub,
    .unsupported,
    .ub,
    .ub,
    .unsupported,
    .ret (.scalar 0 8),
    .ret (.scalar 0 1),
    .ub,
    .unsupported,
    .ub,
    .ub,
    .unsupported,
    .ret (.scalar 1 1),
    .ub,
    .unsupported ]


/-- **Kernel-checked raw tables (`V2026_06_01`, both modes)**: every cell runs
unmodified `stepMirFn`. -/
theorem tadV06_raw_table :
    (List.range tadCaseCount).map (TadV06.observe false) = tadExpectedV06Basic ∧
    (List.range tadCaseCount).map (TadV06.observe true) = tadExpectedV06Tb := by
  constructor <;> decide +kernel

/-- **Kernel-checked raw tables (`V2026_08_01`, both modes)**. -/
theorem tadV08_raw_table :
    (List.range tadCaseCount).map (TadV08.observe false) = tadExpectedV08Basic ∧
    (List.range tadCaseCount).map (TadV08.observe true) = tadExpectedV08Tb := by
  constructor <;> decide +kernel

/-- Expected `V2026_06_01` raw table of mode `tb`. -/
def tadExpectedV06 (tb : Bool) : List TadRaw :=
  if tb then tadExpectedV06Tb else tadExpectedV06Basic

/-- Expected `V2026_08_01` raw table of mode `tb`. -/
def tadExpectedV08 (tb : Bool) : List TadRaw :=
  if tb then tadExpectedV08Tb else tadExpectedV08Basic

theorem tadV06_table_eq (tb : Bool) :
    (List.range tadCaseCount).map (TadV06.observe tb) = tadExpectedV06 tb := by
  cases tb
  · exact tadV06_raw_table.1
  · exact tadV06_raw_table.2

theorem tadV08_table_eq (tb : Bool) :
    (List.range tadCaseCount).map (TadV08.observe tb) = tadExpectedV08 tb := by
  cases tb
  · exact tadV08_raw_table.1
  · exact tadV08_raw_table.2

theorem range_map_getD {α : Type} {f : Nat → α} {n idx : Nat} (d : α) (hi : idx < n) :
    ((List.range n).map f).getD idx d = f idx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- Raw cell lookup into a frozen table. -/
def rawCell (l : List TadRaw) (idx : Nat) : TadRaw := l.getD idx .outOfRange

/-- Verdict cell lookup into a frozen table. -/
def cellOf (l : List TadRaw) (idx : Nat) : TadObs := (rawCell l idx).verdict

/-- **Exact expected observation on every in-range cell (`V2026_06_01`)**. -/
theorem tadTrustedObserve_cell (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount) :
    tadTrustedObserve tb idx = cellOf (tadExpectedV06 tb) idx := by
  unfold tadTrustedObserve cellOf rawCell
  rw [← tadV06_table_eq tb, range_map_getD TadRaw.outOfRange hi]

/-- **Exact expected observation on every in-range cell (`V2026_08_01`)**. -/
theorem tadTrustedV08Observe_cell (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount) :
    tadTrustedV08Observe tb idx = cellOf (tadExpectedV08 tb) idx := by
  unfold tadTrustedV08Observe cellOf rawCell
  rw [← tadV08_table_eq tb, range_map_getD TadRaw.outOfRange hi]

/-- No in-range cell of either dialect or mode exhausts fuel, emits an external
call, panics, or returns an unrecognized value: every raw outcome is a genuine
return, UB, or fail-closed `.unsupported`. -/
theorem tad_raw_tables_genuine :
    ([false, true].all fun tb =>
      (tadExpectedV06 tb).all (fun r => match r with
        | .ret _ | .ub | .unsupported => true
        | _ => false) &&
      (tadExpectedV08 tb).all (fun r => match r with
        | .ret _ | .ub | .unsupported => true
        | _ => false)) = true := by
  decide +kernel

theorem tadV06_fixture_none (idx : Nat) (h : tadCaseCount ≤ idx) : TadV06.fixture? idx = none := by
  unfold tadCaseCount at h
  unfold TadV06.fixture?
  split <;> first | rfl | omega

theorem tadV08_fixture_none (idx : Nat) (h : tadCaseCount ≤ idx) : TadV08.fixture? idx = none := by
  unfold tadCaseCount at h
  unfold TadV08.fixture?
  split <;> first | rfl | omega

/-- **Out-of-range fail-closed (both dialects, both modes)**. -/
theorem tad_out_of_range (tb : Bool) (idx : Nat) (h : tadCaseCount ≤ idx) :
    tadTrustedObserve tb idx = .unsupported ∧ tadTrustedV08Observe tb idx = .unsupported := by
  refine ⟨?_, ?_⟩
  · unfold tadTrustedObserve TadV06.observe
    rw [tadV06_fixture_none idx h]
    rfl
  · unfold tadTrustedV08Observe TadV08.observe
    rw [tadV08_fixture_none idx h]
    rfl

/-- Cases whose `V2026_06_01` answer needs `TypeLayout.variantDiscriminants`
(a declared tag table), which the `V2026_08_01` layout does not have: `60`
(`Neg16::B`), `61` (undeclared `Neg16` tag), `65` (`Some(7u32)`), `68`
(`PresentNever::B`), and `97` (global `Option<u32>::Some(<uninit>)`). -/
def tadV06OnlyCase (idx : Nat) : Bool :=
  idx == 60 || idx == 61 || idx == 65 || idx == 68 || idx == 97

/-- **Exact V06 ↔ V08 lockstep parity**: on every in-range case outside
`tadV06OnlyCase` both dialects give identical raw outcomes in both modes, and on
the four V06-only cases the later dialect fails closed (never a wrong value). -/
theorem tad_v06_v08_lockstep (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount) :
    (tadV06OnlyCase idx = false → TadV06.observe tb idx = TadV08.observe tb idx) ∧
    (tadV06OnlyCase idx = true → TadV08.observe tb idx = .unsupported ∧
      TadV06.observe tb idx ≠ .unsupported) := by
  have h6 : TadV06.observe tb idx = rawCell (tadExpectedV06 tb) idx := by
    unfold rawCell; rw [← tadV06_table_eq tb, range_map_getD TadRaw.outOfRange hi]
  have h8 : TadV08.observe tb idx = rawCell (tadExpectedV08 tb) idx := by
    unfold rawCell; rw [← tadV08_table_eq tb, range_map_getD TadRaw.outOfRange hi]
  rw [h6, h8]
  have hAll : ([false, true].all fun tb' => (List.range tadCaseCount).all fun i =>
      (!tadV06OnlyCase i || (decide (rawCell (tadExpectedV08 tb') i = .unsupported) &&
        decide (rawCell (tadExpectedV06 tb') i ≠ .unsupported))) &&
      (tadV06OnlyCase i || decide (rawCell (tadExpectedV06 tb') i =
        rawCell (tadExpectedV08 tb') i))) = true := by decide +kernel
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp hAll tb (by cases tb <;> simp)) idx (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · rcases hc.2 with h | h
    · rw [hv] at h; cases h
    · exact h
  · rcases hc.1 with h | h
    · rw [hv] at h; cases h
    · exact h

/-- The unique mode-sensitive case: `63` (Tree Borrows `discriminant_value`). -/
def tadCaseModeSensitive (idx : Nat) : Bool := idx == 63

/-- **Exact mode-sensitivity (both dialects)**: an in-range cell differs between
`basic` and `treeBorrows` iff it is case `63`. -/
theorem tad_mode_sensitivity (idx : Nat) (hi : idx < tadCaseCount) :
    (TadV06.observe false idx ≠ TadV06.observe true idx ↔ tadCaseModeSensitive idx = true) ∧
    (TadV08.observe false idx ≠ TadV08.observe true idx ↔ tadCaseModeSensitive idx = true) := by
  have e6 : ∀ tb, TadV06.observe tb idx = rawCell (tadExpectedV06 tb) idx := fun tb => by
    unfold rawCell; rw [← tadV06_table_eq tb, range_map_getD TadRaw.outOfRange hi]
  have e8 : ∀ tb, TadV08.observe tb idx = rawCell (tadExpectedV08 tb) idx := fun tb => by
    unfold rawCell; rw [← tadV08_table_eq tb, range_map_getD TadRaw.outOfRange hi]
  rw [e6, e6, e8, e8]
  have hAll : ((List.range tadCaseCount).all fun i =>
      decide ((rawCell (tadExpectedV06 false) i ≠ rawCell (tadExpectedV06 true) i) ↔
        tadCaseModeSensitive i = true) &&
      decide ((rawCell (tadExpectedV08 false) i ≠ rawCell (tadExpectedV08 true) i) ↔
        tadCaseModeSensitive i = true)) = true := by decide +kernel
  have hc := List.all_eq_true.mp hAll idx (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc

/-- **Non-vacuous Tree Borrows flip on `discriminant_value`** (case `63`): a
callee whose `&mut Ordering` parameter is `FnEntry`-protected and then written
(activated) reads the discriminant through the parent raw pointer. In `basic`
mode (no protector) the foreign read succeeds with `Ordering::Less = 255u8`; in
`treeBorrows` mode the foreign read of a protected active reference is
undefined behavior. Both dialects agree. -/
theorem tad_tree_borrows_discriminant_flip :
    TadV06.observe false 63 = .ret (.scalar 255 1) ∧ TadV06.observe true 63 = .ub ∧
    TadV08.observe false 63 = .ret (.scalar 255 1) ∧ TadV08.observe true 63 = .ub := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Validity-predicate exclusivity on every validity fixture -/

/-- **Disjointness of the three validity classes (both dialects)**: on every
validity fixture type and both fills, `laxRejectsValidityFill = true` implies
`strictAcceptsValidityFill = false`. -/
theorem tad_validity_lax_strict_exclusive :
    (TadV06.validityTypes.all fun ty =>
      ([Trusted.Rustc.V2026_06_01.MirSemantics.IntrinsicValidityFill.zero,
        Trusted.Rustc.V2026_06_01.MirSemantics.IntrinsicValidityFill.uninit].all fun fill =>
        !(Trusted.Rustc.V2026_06_01.MirSemantics.laxRejectsValidityFill fill
            TadV06.validityDecls TadV06.tadLayouts ty &&
          Trusted.Rustc.V2026_06_01.MirSemantics.strictAcceptsValidityFill fill
            TadV06.validityDecls TadV06.tadLayouts ty))) = true ∧
    (TadV08.validityTypes.all fun ty =>
      ([Trusted.Rustc.V2026_08_01.MirSemantics.IntrinsicValidityFill.zero,
        Trusted.Rustc.V2026_08_01.MirSemantics.IntrinsicValidityFill.uninit].all fun fill =>
        !(Trusted.Rustc.V2026_08_01.MirSemantics.laxRejectsValidityFill fill
            TadV08.validityDecls TadV08.tadLayouts ty &&
          Trusted.Rustc.V2026_08_01.MirSemantics.strictAcceptsValidityFill fill
            TadV08.validityDecls TadV08.tadLayouts ty))) = true := by
  constructor <;> decide +kernel

/-! ### Universal constructive disjointness (`laxRejects → ¬strictAccepts`, both dialects) -/

section UniversalDisjointV06
open Trusted.Rustc.V2026_06_01 Trusted.Rustc.V2026_06_01.MirAst
  Trusted.Rustc.V2026_06_01.Layout Trusted.Rustc.V2026_06_01.MirSemantics

private theorem v06_laxScalar_false_implies_strict_false
    (fill : IntrinsicValidityFill) (sl : ScalarLayout)
    (h : laxScalarAllowsFill fill sl = false) :
    strictScalarAcceptsFill fill sl = false := by
  cases sl with
  | union _ => cases h
  | initialized _ _ =>
    cases fill with
    | zero => exact h
    | uninit => rfl

private theorem v06_laxBackend_false_implies_strict_false
    (fill : IntrinsicValidityFill) (br : BackendRepr)
    (h : laxBackendAllowsFill fill br = false) :
    strictBackendAcceptsFill fill br = false := by
  cases br with
  | memory => cases h
  | scalar sl => exact v06_laxScalar_false_implies_strict_false fill sl h
  | scalarPair a b =>
    dsimp only [laxBackendAllowsFill, strictBackendAcceptsFill] at h ⊢
    cases ha : laxScalarAllowsFill fill a with
    | false =>
      rw [v06_laxScalar_false_implies_strict_false fill a ha]; rfl
    | true =>
      rw [ha] at h
      rw [v06_laxScalar_false_implies_strict_false fill b h]
      cases strictScalarAcceptsFill fill a <;> rfl

private theorem v06_layoutIdxList_any_not_all
    (layouts : LayoutTable) (p q : TypeLayout → Bool)
    (hDisj : ∀ l, p l = true → q l = false) :
    ∀ idxs, layoutIdxListAnyB layouts p idxs = true →
      layoutIdxListAllB layouts q idxs = false
  | .nil, h => by cases h
  | idx :: rest, h => by
    dsimp only [layoutIdxListAnyB, layoutIdxListAllB] at h ⊢
    cases hlu : LayoutTable.lookup layouts idx with
    | none => rfl
    | some fl =>
      rw [hlu] at h
      dsimp only at h ⊢
      cases hp : p fl with
      | true =>
        rw [hDisj fl hp]
      | false =>
        rw [hp] at h
        dsimp only at h ⊢
        cases hq : q fl with
        | false => rfl
        | true => exact v06_layoutIdxList_any_not_all layouts p q hDisj rest h

private theorem v06_laxLayout_implies_not_strictLayout :
    ∀ (fuel : Nat) (layouts : LayoutTable) (fill : IntrinsicValidityFill) (l : TypeLayout),
      laxRejectsValidityFillLayout fuel layouts fill l = true →
      strictAcceptsValidityFillLayout fuel layouts fill l = false
  | .zero, _, _, _, h => by cases h
  | .succ fuel', layouts, fill, l, h => by
    dsimp only [laxRejectsValidityFillLayout, strictAcceptsValidityFillLayout] at h ⊢
    cases hun : l.isUninhabited with
    | true => rfl
    | false =>
      rw [hun] at h
      cases hv : l.variants with
      | empty => rfl
      | multiple _ _ _ => rfl
      | single idx =>
        rw [hv] at h
        cases hbe : laxBackendAllowsFill fill l.backendRepr with
        | false =>
          rw [v06_laxBackend_false_implies_strict_false fill l.backendRepr hbe]
        | true =>
          rw [hbe] at h
          cases hsbe : strictBackendAcceptsFill fill l.backendRepr with
          | false => rfl
          | true =>
            cases hf : l.fields with
            | union _ => simp [hf] at h
            | primitive => simp [hf] at h
            | array _ _ => simp [hf] at h
            | arbitrary offsets _ =>
              simp [hf] at h
              cases hlen : Nat.beq (Trusted.Sequence.length l.fieldLayouts) (Trusted.Sequence.length offsets) with
              | false => rw [hlen] at h; cases h
              | true =>
                dsimp only at h ⊢
                rw [hlen] at h ⊢
                dsimp only at h ⊢
                exact v06_layoutIdxList_any_not_all layouts
                  (laxRejectsValidityFillLayout fuel' layouts fill)
                  (strictAcceptsValidityFillLayout fuel' layouts fill)
                  (v06_laxLayout_implies_not_strictLayout fuel' layouts fill)
                  l.fieldLayouts h

private theorem v06_tailIsDyn_implies_not_rawPtrZeroValid :
    ∀ (fuel : Nat) (ty : RigidTy),
      intrinsicTailIsDyn fuel ty = true →
      rawPtrPointeeZeroValidAux fuel ty = false
  | .zero, _, h => by cases h
  | .succ fuel', ty, h => by
    cases ty with
    | dynamic _ => rfl
    | tuple ks =>
      cases ks with
      | nil => cases h
      | cons k rest =>
        dsimp only [intrinsicTailIsDyn, rawPtrPointeeZeroValidAux] at h ⊢
        cases hlast : intrinsicLastRigidTy? (isUnsizedRigidTy fuel') (k :: rest) with
        | none => rfl
        | some lastTy =>
          rw [hlast] at h
          dsimp only at h ⊢
          exact v06_tailIsDyn_implies_not_rawPtrZeroValid fuel' lastTy h
    | _ => cases h

private theorem v06_inhabitedListFold_false_exists
    (f : RigidTy → Option Bool) :
    ∀ ks, inhabitedListFold f ks = .some false → ∃ k, k ∈ ks ∧ f k = .some false
  | .nil, h => by cases h
  | k :: rest, h => by
    dsimp only [inhabitedListFold] at h
    cases hk : f k with
    | some b =>
      cases b with
      | false => exact ⟨k, List.Mem.head _, hk⟩
      | true =>
        rw [hk] at h
        obtain ⟨k', hm, hfk'⟩ := v06_inhabitedListFold_false_exists f rest h
        exact ⟨k', List.Mem.tail _ hm, hfk'⟩
    | none =>
      rw [hk] at h
      cases hrest : inhabitedListFold f rest with
      | some b =>
        cases b with
        | false =>
          obtain ⟨k', hm, hfk'⟩ := v06_inhabitedListFold_false_exists f rest hrest
          exact ⟨k', List.Mem.tail _ hm, hfk'⟩
        | true => rw [hrest] at h; cases h
      | none => rw [hrest] at h; cases h

private theorem v06_rigidTyListAllB_false_of_mem
    (p : RigidTy → Bool) :
    ∀ {ks k}, k ∈ ks → p k = false → rigidTyListAllB p ks = false
  | _ :: _, _, .head _, hp => by dsimp only [rigidTyListAllB]; rw [hp]
  | a :: rest, k, .tail _ hm, hp => by
    dsimp only [rigidTyListAllB]
    cases pa : p a with
    | false => rfl
    | true => exact v06_rigidTyListAllB_false_of_mem p hm hp

private theorem v06_rigidTyListAnyB_not_all
    (p q : RigidTy → Bool) (hDisj : ∀ k, p k = true → q k = false) :
    ∀ ks, rigidTyListAnyB p ks = true → rigidTyListAllB q ks = false
  | .nil, h => by cases h
  | k :: rest, h => by
    dsimp only [rigidTyListAnyB, rigidTyListAllB] at h ⊢
    cases hp : p k with
    | true => rw [hDisj k hp]
    | false =>
      rw [hp] at h
      cases hq : q k with
      | false => rfl
      | true => exact v06_rigidTyListAnyB_not_all p q hDisj rest h

private theorem v06_uninhabited_implies_not_strict :
    ∀ (n : Nat) (localDecls : List LocalDecl) (layouts : LayoutTable)
      (fill : IntrinsicValidityFill) (ty : RigidTy),
      intrinsicLayoutInhabited? n localDecls layouts ty = .some false →
      ∀ m, strictAcceptsValidityFillAux m localDecls layouts fill ty = false
  | .zero, _, _, _, _, h, _ => by cases h
  | .succ n', localDecls, layouts, fill, ty, h, m => by
    cases m with
    | zero => rfl
    | succ m' =>
      cases ty with
      | never => rfl
      | tuple ks =>
        dsimp only [intrinsicLayoutInhabited?, strictAcceptsValidityFillAux] at h ⊢
        obtain ⟨k, hm, hk⟩ :=
          v06_inhabitedListFold_false_exists (intrinsicLayoutInhabited? n' localDecls layouts) ks h
        exact v06_rigidTyListAllB_false_of_mem
          (strictAcceptsValidityFillAux m' localDecls layouts fill) hm
          (v06_uninhabited_implies_not_strict n' localDecls layouts fill k hk m')
      | array elemTy count =>
        cases count with
        | zero => cases h
        | succ _ =>
          dsimp only [intrinsicLayoutInhabited?, strictAcceptsValidityFillAux] at h ⊢
          exact v06_uninhabited_implies_not_strict n' localDecls layouts fill elemTy h m'
      | adt defPath args =>
        dsimp only [intrinsicLayoutInhabited?, strictAcceptsValidityFillAux] at h ⊢
        cases hb : stringEq defPath "alloc::boxed::Box" with
        | true => rfl
        | false =>
          cases hlu : findDeclLayoutForRigidTy localDecls layouts (.adt defPath args) with
          | none => rfl
          | some l =>
            rw [hlu] at h
            dsimp only [strictAcceptsValidityFillLayout] at h ⊢
            cases hun : l.isUninhabited with
            | true => rfl
            | false =>
              rw [hun] at h
              cases hv : l.variants with
              | empty => rfl
              | multiple _ _ _ => rfl
              | single _ => rw [hv] at h; cases h
      | closure defPath upvars =>
        dsimp only [intrinsicLayoutInhabited?, strictAcceptsValidityFillAux] at h ⊢
        cases hlu : findDeclLayoutForRigidTy localDecls layouts (.closure defPath upvars) with
        | none => rfl
        | some l =>
          rw [hlu] at h
          dsimp only [strictAcceptsValidityFillLayout] at h ⊢
          cases hun : l.isUninhabited with
          | true => rfl
          | false =>
            rw [hun] at h
            cases hv : l.variants with
            | empty => rfl
            | multiple _ _ _ => rfl
            | single _ => rw [hv] at h; cases h
      | _ => cases h

private theorem v06_laxAux_implies_not_strictAux :
    ∀ (fuel : Nat) (localDecls : List LocalDecl) (layouts : LayoutTable)
      (fill : IntrinsicValidityFill) (ty : RigidTy),
      laxRejectsValidityFillAux fuel localDecls layouts fill ty = true →
      strictAcceptsValidityFillAux fuel localDecls layouts fill ty = false
  | .zero, _, _, _, _, h => by cases h
  | .succ fuel', localDecls, layouts, fill, ty, h => by
    cases ty with
    | never => rfl
    | char =>
      cases fill with
      | zero => cases h
      | uninit => rfl
    | fnPtr _ _ _ _ => rfl
    | rawPtr _ pointeeTy =>
      cases fill with
      | uninit => rfl
      | zero =>
        dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux, rawPtrPointeeZeroValid] at h ⊢
        exact v06_tailIsDyn_implies_not_rawPtrZeroValid 8 pointeeTy h
    | ref _ _ => rfl
    | tuple ks =>
      dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux] at h ⊢
      exact v06_rigidTyListAnyB_not_all
        (laxRejectsValidityFillAux fuel' localDecls layouts fill)
        (strictAcceptsValidityFillAux fuel' localDecls layouts fill)
        (v06_laxAux_implies_not_strictAux fuel' localDecls layouts fill) ks h
    | array elemTy count =>
      cases count with
      | zero => cases h
      | succ _ =>
        dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux] at h ⊢
        cases hinh : intrinsicLayoutInhabited? 16 localDecls layouts elemTy with
        | none => rw [hinh] at h; cases h
        | some b =>
          cases b with
          | true => rw [hinh] at h; cases h
          | false =>
            exact v06_uninhabited_implies_not_strict 16 localDecls layouts fill elemTy hinh fuel'
    | adt defPath args =>
      dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux] at h ⊢
      cases hb : stringEq defPath "alloc::boxed::Box" with
      | true => rfl
      | false =>
        simp [hb] at h
        cases hlu : findDeclLayoutForRigidTy localDecls layouts (.adt defPath args) with
        | none => rfl
        | some l =>
          rw [hlu] at h
          dsimp only at h ⊢
          exact v06_laxLayout_implies_not_strictLayout 16 layouts fill l h
    | closure defPath upvars =>
      dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux] at h ⊢
      cases hlu : findDeclLayoutForRigidTy localDecls layouts (.closure defPath upvars) with
      | none => rfl
      | some l =>
        rw [hlu] at h
        dsimp only at h ⊢
        exact v06_laxLayout_implies_not_strictLayout 16 layouts fill l h
    | _ => cases h

/-- **Universal constructive disjointness (`V2026_06_01`)**: for *every* fill,
declaration list, layout table, and `RigidTy`, `laxRejectsValidityFill = true`
implies `strictAcceptsValidityFill = false` (zero `Classical.choice`). -/
theorem tad_v06_validity_lax_strict_disjoint_universal
    (fill : IntrinsicValidityFill) (localDecls : List LocalDecl)
    (layouts : LayoutTable) (ty : RigidTy)
    (h : laxRejectsValidityFill fill localDecls layouts ty = true) :
    strictAcceptsValidityFill fill localDecls layouts ty = false :=
  v06_laxAux_implies_not_strictAux 16 localDecls layouts fill ty h

/-- **V06 stack aggregate with uninitialized payload (F7)**: reading
`discriminant_value` on a stack `Option<u32>::Some(.uninit)` succeeds with
`1isize` without rejecting the uninitialized payload field. -/
theorem tad_v06_stack_aggregate_uninit_payload_succeeds :
    let body := TadV06.case65
    let ptrVal : ProvenancePtr := { allocId := 1, offsetBytes := 0 }
    let borrowEntry : BorrowEntry :=
      { tag := 1, targetLocal := TadV06.wl 0, targetProjection := .nil,
        perm := .frozen, parentTag := .none, protector := .none,
        rangeOffset := 0, rangeLen := 0, targetFrameDepth := 0 }
    let initS := initMachineState body []
    let locals0 :=
      match Trusted.Sequence.set? initS.frame.locals (TadV06.wl 0) (.init (.aggregate 1 [.uninit])) with
      | .some ls =>
        match Trusted.Sequence.set? ls (TadV06.wl 1) (.init (.ptr ptrVal 8)) with
        | .some ls' => ls'
        | .none => ls
      | .none => initS.frame.locals
    let s : MachineState :=
      { frame := { initS.frame with locals := locals0 },
        memory := { initS.memory with borrows := [borrowEntry] } }
    let target : ResolvedCallTarget :=
      { defPath := "core::intrinsics::discriminant_value", typeArgs := [TadV06.rOptionU32],
        isIndirect := false }
    let node := evalDiscriminantValueCall s target body.localDecls body.layouts
      [.copy (TadV06.fLoc (TadV06.wl 1))] [.ptr ptrVal 8] locals0 (TadV06.fLoc 0) 1
    (match node with
     | .tau (.running s') =>
       match Trusted.Sequence.get? s'.frame.locals 0 with
       | .some (.init (.scalar ⟨1, 8⟩)) => true
       | _ => false
     | _ => false) = true := by
  decide +kernel

/-- **V06 disjoint array-element Tree Borrows (`offsetBytes > 0`)**: when `arr[0]`
carries an active `FnEntry`-protected `&mut Ordering`, reading `discriminant_value`
at `arr.as_ptr().add(1)` (`arr[1]`) checks Tree Borrows at `[constantIndex 1]`
(disjoint from `arr[0]`) and succeeds with `Ordering::Greater = 1i8`. -/
theorem tad_v06_disjoint_array_elem_tree_borrows_succeeds :
    let body := TadV06.case113
    let ptrVal : ProvenancePtr := { allocId := 2, offsetBytes := 1 }
    let entry0 : BorrowEntry :=
      { tag := 1, targetLocal := TadV06.wl 0,
        targetProjection := [.constantIndex 0 2 false],
        perm := .unique, parentTag := .none, protector := .some 1,
        rangeOffset := 0, rangeLen := 0, targetFrameDepth := 0 }
    let entry1 : BorrowEntry :=
      { tag := 2, targetLocal := TadV06.wl 0, targetProjection := .nil,
        perm := .frozen, parentTag := .none, protector := .none,
        rangeOffset := 0, rangeLen := 0, targetFrameDepth := 0 }
    let initS := initMachineState body []
    let locals0 :=
      match Trusted.Sequence.set? initS.frame.locals (TadV06.wl 0)
          (.init (.aggregate 0 [.scalar ⟨255, 1⟩, .scalar ⟨1, 1⟩])) with
      | .some ls =>
        match Trusted.Sequence.set? ls (TadV06.wl 2) (.init (.ptr ptrVal 8)) with
        | .some ls' => ls'
        | .none => ls
      | .none => initS.frame.locals
    let s : MachineState :=
      { frame := { initS.frame with locals := locals0 },
        memory := { initS.memory with borrows := [entry1, entry0], activeProtectors := [1] } }
    let target : ResolvedCallTarget :=
      { defPath := "core::intrinsics::discriminant_value", typeArgs := [TadV06.rOrdering],
        isIndirect := false }
    let node := evalDiscriminantValueCall s target body.localDecls body.layouts
      [.copy (TadV06.fLoc (TadV06.wl 2))] [.ptr ptrVal 8] locals0 (TadV06.fLoc 0) 2
    (match node with
     | .tau (.running s') =>
       match Trusted.Sequence.get? s'.frame.locals 0 with
       | .some (.init (.scalar ⟨1, 1⟩)) => true
       | _ => false
     | _ => false) = true := by
  decide +kernel

/-- **V06 sub-range borrow OOB (`checkDiscriminantRefPtr`)**: a 1-byte sub-range
borrow (`rangeLen = 1`) of a `u32` local is NOT dereferenceable for `u32` (`sz = 4`),
so `checkDiscriminantRefPtr` faults with `.ub`. -/
theorem tad_v06_subrange_borrow_oob_ub :
    let body := TadV06.case58
    let ptrVal : ProvenancePtr := { allocId := 1, offsetBytes := 0 }
    let entry : BorrowEntry :=
      { tag := 1, targetLocal := TadV06.wl 0, targetProjection := .nil,
        perm := .frozen, parentTag := .none, protector := .none,
        rangeOffset := 0, rangeLen := 1, targetFrameDepth := 0 }
    let initS := initMachineState body []
    let locals0 :=
      match Trusted.Sequence.set? initS.frame.locals (TadV06.wl 0) (.init (.scalar ⟨9, 4⟩)) with
      | .some ls => ls
      | .none => initS.frame.locals
    let s : MachineState :=
      { frame := { initS.frame with locals := locals0 },
        memory := { initS.memory with borrows := [entry] } }
    checkDiscriminantRefPtr s (.uint .u32) (.ptr ptrVal 8) body.localDecls body.layouts locals0 =
      .ub := rfl

/-- **V06 sub-range window is absolute (`checkDiscriminantRefPtr`)**: a borrow whose
sub-range is `[4, 8)` of an 8-byte `(u8, u32)` local does not cover a pointer at byte
offset `0` (`BorrowEntry.rangeOffset` and `ProvenancePtr.offsetBytes` are both byte
offsets within the borrowed place, as in `ptrAllocByteBound?`), so a `&u32` at offset
`0` is not dereferenceable through it (`.ub`). A window-relative reading
(`offset + 4 ≤ rangeLen`, `rangeOffset + 4 ≤ 8`) would wrongly accept it. -/
theorem tad_v06_subrange_window_absolute_ub :
    let body := TadV06.case58
    let ptrVal : ProvenancePtr := { allocId := 1, offsetBytes := 0 }
    let entry : BorrowEntry :=
      { tag := 1, targetLocal := 1, targetProjection := .nil,
        perm := .frozen, parentTag := .none, protector := .none,
        rangeOffset := 4, rangeLen := 4, targetFrameDepth := 0 }
    let initS := initMachineState body []
    let locals0 :=
      match Trusted.Sequence.set? initS.frame.locals 1
          (.init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨9, 4⟩])) with
      | .some ls => ls
      | .none => initS.frame.locals
    let s : MachineState :=
      { frame := { initS.frame with locals := locals0 },
        memory := { initS.memory with borrows := [entry] } }
    checkDiscriminantRefPtr s (.uint .u32) (.ptr ptrVal 8) body.localDecls body.layouts locals0 =
      .ub := rfl

/-- The same borrow and local with a window `[0, 8)` accepts the `&u32` at offset `0`
(non-vacuity of `tad_v06_subrange_window_absolute_ub`). -/
theorem tad_v06_subrange_window_absolute_valid :
    let body := TadV06.case58
    let ptrVal : ProvenancePtr := { allocId := 1, offsetBytes := 0 }
    let entry : BorrowEntry :=
      { tag := 1, targetLocal := 1, targetProjection := .nil,
        perm := .frozen, parentTag := .none, protector := .none,
        rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0 }
    let initS := initMachineState body []
    let locals0 :=
      match Trusted.Sequence.set? initS.frame.locals 1
          (.init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨9, 4⟩])) with
      | .some ls => ls
      | .none => initS.frame.locals
    let s : MachineState :=
      { frame := { initS.frame with locals := locals0 },
        memory := { initS.memory with borrows := [entry] } }
    checkDiscriminantRefPtr s (.uint .u32) (.ptr ptrVal 8) body.localDecls body.layouts locals0 =
      .valid := rfl

/-- **V06 wider scalar field-0 projection fails closed**: projecting `.field 0`
through a 4-byte scalar (e.g. a `union` holding `256u32`) fails closed with
`.unsupported` rather than triggering false UB on scalar width mismatch. -/
theorem tad_v06_scalar_field0_wider_fails_closed :
    readProjectedValueRaw [] (.scalar ⟨256, 4⟩)
      [.field 0 { kind := TadV06.rOrdering, layoutIdx := 0 }] = .unsupported := rfl

/-- **V06 high-alignment ZST borrow of foreign slot with missing decls fails closed**:
a `&Align64Zst` (`size = 0`, `align = 64`) pointing into `callerLocals` when
`callStack = []` (so the target local's declaration and base alignment are unknown)
must fail closed (`.unsupported`), never return `.valid`. -/
theorem tad_v06_foreign_missing_decls_zst_align_fails_closed :
    let body := TadV06.case58
    let ptrVal : ProvenancePtr := { allocId := 1, offsetBytes := 0 }
    let entry : BorrowEntry :=
      { tag := 1, targetLocal := 0, targetProjection := .nil,
        perm := .frozen, parentTag := .none, protector := .none,
        rangeOffset := 0, rangeLen := 0, targetFrameDepth := 0 }
    let initS := initMachineState body []
    let s : MachineState :=
      { frame := { initS.frame with locals := [] },
        memory :=
          { initS.memory with
            borrows := [entry],
            callerLocals := [.init (.scalar ⟨0, 1⟩)] } }
    checkDiscriminantRefPtr s TadV06.rAlign64Zst (.ptr ptrVal 8)
      body.localDecls body.layouts [] = .unsupported := rfl

/-- **V06 `Option<!>` discriminant rejects non-`isize` destination as ABI UB**:
`<Option<!> as DiscriminantKind>::Discriminant` is always `isize`, so a call with
a `u8` destination faults with `.ub` (whereas the same call with an `isize`
destination returns `0isize`). -/
theorem tad_v06_option_never_dest_ty_abi_check :
    let target : ResolvedCallTarget :=
      { defPath := "core::intrinsics::discriminant_value", typeArgs := [TadV06.rOptionNever],
        isIndirect := false }
    let bodyBad := TadV06.case58
    let initBad := initMachineState bodyBad []
    let nodeBad := evalDiscriminantValueCall initBad target bodyBad.localDecls bodyBad.layouts
      [] [.scalar ⟨1, 8⟩] initBad.frame.locals (TadV06.fLoc 0) 2
    let bodyOk := TadV06.case101
    let initOk := initMachineState bodyOk []
    let nodeOk := evalDiscriminantValueCall initOk target bodyOk.localDecls bodyOk.layouts
      [] [.scalar ⟨1, 8⟩] initOk.frame.locals (TadV06.fLoc 0) 2
    ((match nodeBad with | .vis (.inl (.fail .ub)) _ => true | _ => false) = true ∧
     (match nodeOk with
      | .tau (.running s') =>
        match Trusted.Sequence.get? s'.frame.locals 0 with
        | .some (.init (.scalar ⟨0, 8⟩)) => true
        | _ => false
      | _ => false) = true) := by
  decide +kernel

end UniversalDisjointV06

section UniversalDisjointV08
open Trusted.Rustc.V2026_08_01 Trusted.Rustc.V2026_08_01.MirAst
  Trusted.Rustc.V2026_08_01.Layout Trusted.Rustc.V2026_08_01.MirSemantics

private theorem v08_laxScalar_false_implies_strict_false
    (fill : IntrinsicValidityFill) (sl : ScalarLayout)
    (h : laxScalarAllowsFill fill sl = false) :
    strictScalarAcceptsFill fill sl = false := by
  cases sl with
  | union _ => cases h
  | initialized _ _ =>
    cases fill with
    | zero => exact h
    | uninit => rfl

private theorem v08_laxBackend_false_implies_strict_false
    (fill : IntrinsicValidityFill) (br : BackendRepr)
    (h : laxBackendAllowsFill fill br = false) :
    strictBackendAcceptsFill fill br = false := by
  cases br with
  | memory => cases h
  | scalar sl => exact v08_laxScalar_false_implies_strict_false fill sl h
  | scalarPair a b =>
    dsimp only [laxBackendAllowsFill, strictBackendAcceptsFill] at h ⊢
    cases ha : laxScalarAllowsFill fill a with
    | false =>
      rw [v08_laxScalar_false_implies_strict_false fill a ha]; rfl
    | true =>
      rw [ha] at h
      rw [v08_laxScalar_false_implies_strict_false fill b h]
      cases strictScalarAcceptsFill fill a <;> rfl

private theorem v08_layoutIdxList_any_not_all
    (layouts : LayoutTable) (p q : TypeLayout → Bool)
    (hDisj : ∀ l, p l = true → q l = false) :
    ∀ idxs, layoutIdxListAnyB layouts p idxs = true →
      layoutIdxListAllB layouts q idxs = false
  | .nil, h => by cases h
  | idx :: rest, h => by
    dsimp only [layoutIdxListAnyB, layoutIdxListAllB] at h ⊢
    cases hlu : LayoutTable.lookup layouts idx with
    | none => rfl
    | some fl =>
      rw [hlu] at h
      dsimp only at h ⊢
      cases hp : p fl with
      | true => rw [hDisj fl hp]
      | false =>
        rw [hp] at h
        dsimp only at h ⊢
        cases hq : q fl with
        | false => rfl
        | true => exact v08_layoutIdxList_any_not_all layouts p q hDisj rest h

private theorem v08_laxLayout_implies_not_strictLayout :
    ∀ (fuel : Nat) (layouts : LayoutTable) (fill : IntrinsicValidityFill) (l : TypeLayout),
      laxRejectsValidityFillLayout fuel layouts fill l = true →
      strictAcceptsValidityFillLayout fuel layouts fill l = false
  | .zero, _, _, _, h => by cases h
  | .succ fuel', layouts, fill, l, h => by
    dsimp only [laxRejectsValidityFillLayout, strictAcceptsValidityFillLayout] at h ⊢
    cases hun : l.isUninhabited with
    | true => rfl
    | false =>
      rw [hun] at h
      cases hv : l.variants with
      | empty => rfl
      | multiple _ _ _ => rfl
      | single idx =>
        rw [hv] at h
        cases hbe : laxBackendAllowsFill fill l.backendRepr with
        | false =>
          rw [v08_laxBackend_false_implies_strict_false fill l.backendRepr hbe]
        | true =>
          rw [hbe] at h
          cases hsbe : strictBackendAcceptsFill fill l.backendRepr with
          | false => rfl
          | true =>
            cases hf : l.fields with
            | union _ => simp [hf] at h
            | primitive => simp [hf] at h
            | array _ _ => simp [hf] at h
            | arbitrary offsets _ =>
              simp [hf] at h
              cases hlen : Nat.beq (Trusted.Sequence.length l.fieldLayouts) (Trusted.Sequence.length offsets) with
              | false => rw [hlen] at h; cases h
              | true =>
                dsimp only at h ⊢
                rw [hlen] at h ⊢
                dsimp only at h ⊢
                exact v08_layoutIdxList_any_not_all layouts
                  (laxRejectsValidityFillLayout fuel' layouts fill)
                  (strictAcceptsValidityFillLayout fuel' layouts fill)
                  (v08_laxLayout_implies_not_strictLayout fuel' layouts fill)
                  l.fieldLayouts h

private theorem v08_tailIsDyn_implies_not_rawPtrZeroValid :
    ∀ (fuel : Nat) (ty : RigidTy),
      intrinsicTailIsDyn fuel ty = true →
      rawPtrPointeeZeroValidAux fuel ty = false
  | .zero, _, h => by cases h
  | .succ fuel', ty, h => by
    cases ty with
    | dynamic _ => rfl
    | tuple ks =>
      cases ks with
      | nil => cases h
      | cons k rest =>
        dsimp only [intrinsicTailIsDyn, rawPtrPointeeZeroValidAux] at h ⊢
        cases hlast : intrinsicLastRigidTy? (isUnsizedRigidTy fuel') (k :: rest) with
        | none => rfl
        | some lastTy =>
          rw [hlast] at h
          dsimp only at h ⊢
          exact v08_tailIsDyn_implies_not_rawPtrZeroValid fuel' lastTy h
    | _ => cases h

private theorem v08_inhabitedListFold_false_exists
    (f : RigidTy → Option Bool) :
    ∀ ks, inhabitedListFold f ks = .some false → ∃ k, k ∈ ks ∧ f k = .some false
  | .nil, h => by cases h
  | k :: rest, h => by
    dsimp only [inhabitedListFold] at h
    cases hk : f k with
    | some b =>
      cases b with
      | false => exact ⟨k, List.Mem.head _, hk⟩
      | true =>
        rw [hk] at h
        obtain ⟨k', hm, hfk'⟩ := v08_inhabitedListFold_false_exists f rest h
        exact ⟨k', List.Mem.tail _ hm, hfk'⟩
    | none =>
      rw [hk] at h
      cases hrest : inhabitedListFold f rest with
      | some b =>
        cases b with
        | false =>
          obtain ⟨k', hm, hfk'⟩ := v08_inhabitedListFold_false_exists f rest hrest
          exact ⟨k', List.Mem.tail _ hm, hfk'⟩
        | true => rw [hrest] at h; cases h
      | none => rw [hrest] at h; cases h

private theorem v08_rigidTyListAllB_false_of_mem
    (p : RigidTy → Bool) :
    ∀ {ks k}, k ∈ ks → p k = false → rigidTyListAllB p ks = false
  | _ :: _, _, .head _, hp => by dsimp only [rigidTyListAllB]; rw [hp]
  | a :: rest, k, .tail _ hm, hp => by
    dsimp only [rigidTyListAllB]
    cases pa : p a with
    | false => rfl
    | true => exact v08_rigidTyListAllB_false_of_mem p hm hp

private theorem v08_rigidTyListAnyB_not_all
    (p q : RigidTy → Bool) (hDisj : ∀ k, p k = true → q k = false) :
    ∀ ks, rigidTyListAnyB p ks = true → rigidTyListAllB q ks = false
  | .nil, h => by cases h
  | k :: rest, h => by
    dsimp only [rigidTyListAnyB, rigidTyListAllB] at h ⊢
    cases hp : p k with
    | true => rw [hDisj k hp]
    | false =>
      rw [hp] at h
      cases hq : q k with
      | false => rfl
      | true => exact v08_rigidTyListAnyB_not_all p q hDisj rest h

private theorem v08_uninhabited_implies_not_strict :
    ∀ (n : Nat) (localDecls : List LocalDecl) (layouts : LayoutTable)
      (fill : IntrinsicValidityFill) (ty : RigidTy),
      intrinsicLayoutInhabited? n localDecls layouts ty = .some false →
      ∀ m, strictAcceptsValidityFillAux m localDecls layouts fill ty = false
  | .zero, _, _, _, _, h, _ => by cases h
  | .succ n', localDecls, layouts, fill, ty, h, m => by
    cases m with
    | zero => rfl
    | succ m' =>
      cases ty with
      | never => rfl
      | tuple ks =>
        dsimp only [intrinsicLayoutInhabited?, strictAcceptsValidityFillAux] at h ⊢
        obtain ⟨k, hm, hk⟩ :=
          v08_inhabitedListFold_false_exists (intrinsicLayoutInhabited? n' localDecls layouts) ks h
        exact v08_rigidTyListAllB_false_of_mem
          (strictAcceptsValidityFillAux m' localDecls layouts fill) hm
          (v08_uninhabited_implies_not_strict n' localDecls layouts fill k hk m')
      | array elemTy count =>
        cases count with
        | zero => cases h
        | succ _ =>
          dsimp only [intrinsicLayoutInhabited?, strictAcceptsValidityFillAux] at h ⊢
          exact v08_uninhabited_implies_not_strict n' localDecls layouts fill elemTy h m'
      | adt defPath args =>
        dsimp only [intrinsicLayoutInhabited?, strictAcceptsValidityFillAux] at h ⊢
        cases hb : stringEq defPath "alloc::boxed::Box" with
        | true => rfl
        | false =>
          cases hlu : findDeclLayoutForRigidTy localDecls layouts (.adt defPath args) with
          | none => rfl
          | some l =>
            rw [hlu] at h
            dsimp only [strictAcceptsValidityFillLayout] at h ⊢
            cases hun : l.isUninhabited with
            | true => rfl
            | false =>
              rw [hun] at h
              cases hv : l.variants with
              | empty => rfl
              | multiple _ _ _ => rfl
              | single _ => rw [hv] at h; cases h
      | closure defPath upvars =>
        dsimp only [intrinsicLayoutInhabited?, strictAcceptsValidityFillAux] at h ⊢
        cases hlu : findDeclLayoutForRigidTy localDecls layouts (.closure defPath upvars) with
        | none => rfl
        | some l =>
          rw [hlu] at h
          dsimp only [strictAcceptsValidityFillLayout] at h ⊢
          cases hun : l.isUninhabited with
          | true => rfl
          | false =>
            rw [hun] at h
            cases hv : l.variants with
            | empty => rfl
            | multiple _ _ _ => rfl
            | single _ => rw [hv] at h; cases h
      | _ => cases h

private theorem v08_laxAux_implies_not_strictAux :
    ∀ (fuel : Nat) (localDecls : List LocalDecl) (layouts : LayoutTable)
      (fill : IntrinsicValidityFill) (ty : RigidTy),
      laxRejectsValidityFillAux fuel localDecls layouts fill ty = true →
      strictAcceptsValidityFillAux fuel localDecls layouts fill ty = false
  | .zero, _, _, _, _, h => by cases h
  | .succ fuel', localDecls, layouts, fill, ty, h => by
    cases ty with
    | never => rfl
    | char =>
      cases fill with
      | zero => cases h
      | uninit => rfl
    | fnPtr _ _ _ _ => rfl
    | rawPtr _ pointeeTy =>
      cases fill with
      | uninit => rfl
      | zero =>
        dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux, rawPtrPointeeZeroValid] at h ⊢
        exact v08_tailIsDyn_implies_not_rawPtrZeroValid 8 pointeeTy h
    | ref _ _ => rfl
    | tuple ks =>
      dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux] at h ⊢
      exact v08_rigidTyListAnyB_not_all
        (laxRejectsValidityFillAux fuel' localDecls layouts fill)
        (strictAcceptsValidityFillAux fuel' localDecls layouts fill)
        (v08_laxAux_implies_not_strictAux fuel' localDecls layouts fill) ks h
    | array elemTy count =>
      cases count with
      | zero => cases h
      | succ _ =>
        dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux] at h ⊢
        cases hinh : intrinsicLayoutInhabited? 16 localDecls layouts elemTy with
        | none => rw [hinh] at h; cases h
        | some b =>
          cases b with
          | true => rw [hinh] at h; cases h
          | false =>
            exact v08_uninhabited_implies_not_strict 16 localDecls layouts fill elemTy hinh fuel'
    | adt defPath args =>
      dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux] at h ⊢
      cases hb : stringEq defPath "alloc::boxed::Box" with
      | true => rfl
      | false =>
        simp [hb] at h
        cases hlu : findDeclLayoutForRigidTy localDecls layouts (.adt defPath args) with
        | none => rfl
        | some l =>
          rw [hlu] at h
          dsimp only at h ⊢
          exact v08_laxLayout_implies_not_strictLayout 16 layouts fill l h
    | closure defPath upvars =>
      dsimp only [laxRejectsValidityFillAux, strictAcceptsValidityFillAux] at h ⊢
      cases hlu : findDeclLayoutForRigidTy localDecls layouts (.closure defPath upvars) with
      | none => rfl
      | some l =>
        rw [hlu] at h
        dsimp only at h ⊢
        exact v08_laxLayout_implies_not_strictLayout 16 layouts fill l h
    | _ => cases h

/-- **Universal constructive disjointness (`V2026_08_01`)**: for *every* fill,
declaration list, layout table, and `RigidTy`, `laxRejectsValidityFill = true`
implies `strictAcceptsValidityFill = false` (zero `Classical.choice`). -/
theorem tad_v08_validity_lax_strict_disjoint_universal
    (fill : IntrinsicValidityFill) (localDecls : List LocalDecl)
    (layouts : LayoutTable) (ty : RigidTy)
    (h : laxRejectsValidityFill fill localDecls layouts ty = true) :
    strictAcceptsValidityFill fill localDecls layouts ty = false :=
  v08_laxAux_implies_not_strictAux 16 localDecls layouts fill ty h

end UniversalDisjointV08

/-! ## §5. Case catalog and exact classification -/

/-- The eleven intrinsics. -/
inductive TadIntrinsic : Type where
  | sizeOf | alignOf | offsetOf | variantCount | needsDrop
  | assertInhabited | assertZeroValid | assertMemUninitializedValid
  | discriminantValue | abortImmediate | floatToIntUnchecked
  deriving DecidableEq, Repr

/-- All eleven intrinsics. -/
def allTadIntrinsics : List TadIntrinsic :=
  [.sizeOf, .alignOf, .offsetOf, .variantCount, .needsDrop, .assertInhabited, .assertZeroValid,
   .assertMemUninitializedValid, .discriminantValue, .abortImmediate, .floatToIntUnchecked]

theorem allTadIntrinsics_complete (i : TadIntrinsic) : i ∈ allTadIntrinsics := by
  cases i <;> simp [allTadIntrinsics]

/-- Intrinsic exercised by each case. -/
def tadIntrinsicTable : List TadIntrinsic :=
  [.sizeOf, .sizeOf, .sizeOf, .sizeOf, .sizeOf, .alignOf, .alignOf, .alignOf, .alignOf, .offsetOf, .offsetOf, .offsetOf, .offsetOf, .offsetOf, .offsetOf, .variantCount, .variantCount, .variantCount, .needsDrop, .needsDrop, .needsDrop, .needsDrop, .needsDrop, .needsDrop, .needsDrop, .assertInhabited, .assertInhabited, .assertInhabited, .assertInhabited, .assertInhabited, .assertInhabited, .assertInhabited, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertZeroValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .abortImmediate, .abortImmediate, .abortImmediate, .abortImmediate, .abortImmediate, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .floatToIntUnchecked, .offsetOf, .assertZeroValid, .assertZeroValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertMemUninitializedValid, .assertInhabited, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .floatToIntUnchecked, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue, .discriminantValue]

/-- Intrinsic exercised by case `idx`. -/
def tadIntrinsicOf (idx : Nat) : Option TadIntrinsic :=
  tadIntrinsicTable[idx]?

/-- Exact cross-authority classification. -/
inductive TadCaseClass : Type where
  /-- Trusted = MiniRust = LeanMiri. -/
  | threeWay
  /-- Trusted = LeanMiri; MiniRust honestly fails closed (floats, `char`,
  type-introspection queries, discriminants of non-enums, and F18
  `&!`/`Box<!>` layout-inhabitedness). -/
  | trustedLm
  /-- Intentional F2 split on a failing `assert_*`: Trusted aborts (CTFE and
  codegen call `panic_nounwind`) and MiniRust's validity check rejects, while
  LeanMiri's dispatcher treats the intrinsic as a no-op. -/
  | assertSplit
  /-- Trusted-only evidence: cells where neither reference authority matches on
  the same verdict (wrong-arity `size_of`/`abort_immediate`, wrong-width
  `offset_of`, `*const dyn Trait` zero-validity, `char` under uninit fill,
  and `fn()` under zero fill where MiniRust accepts a null fn pointer). -/
  | trustedOnly
  /-- Honest fail-closed `.unsupported` boundary of the Trusted model (Class 3
  `assert_*`, ADT `needs_drop` / `variant_count`, unsized `size_of` /
  `align_of`, out-of-range `offset_of`, niche / unknown-field discriminants,
  generic `*const T`, `f16`). -/
  | honestUnsupported
  /-- Outside the catalog. -/
  | outOfRange
  deriving DecidableEq, Repr

/-- Classification of each case. -/
def tadClassTable : List TadCaseClass :=
  [.trustedLm, .trustedLm, .trustedLm, .honestUnsupported, .trustedOnly,
   .trustedLm, .trustedLm, .trustedLm, .honestUnsupported,
   .trustedLm, .trustedLm, .trustedLm, .honestUnsupported, .trustedOnly, .trustedLm,
   .trustedLm, .honestUnsupported, .honestUnsupported,
   .trustedLm, .trustedLm, .trustedLm, .trustedLm, .honestUnsupported, .honestUnsupported, .trustedLm,
   .threeWay, .assertSplit, .trustedLm, .assertSplit, .threeWay, .honestUnsupported, .assertSplit,
   .threeWay, .threeWay, .trustedLm, .assertSplit, .assertSplit, .trustedOnly, .assertSplit,
   .honestUnsupported, .honestUnsupported, .threeWay, .threeWay, .assertSplit, .threeWay, .trustedLm,
   .honestUnsupported, .trustedOnly, .assertSplit, .honestUnsupported, .honestUnsupported,
   .threeWay, .threeWay, .assertSplit, .threeWay, .honestUnsupported, .assertSplit,
   .threeWay, .trustedLm, .threeWay, .threeWay, .threeWay, .threeWay, .threeWay,
   .trustedLm, .threeWay, .trustedLm, .honestUnsupported, .threeWay,
   .threeWay, .threeWay, .threeWay, .threeWay, .trustedOnly,
   .trustedLm, .trustedLm, .trustedLm, .trustedLm, .trustedLm, .trustedLm, .trustedLm,
   .trustedLm, .trustedLm, .trustedLm, .trustedLm, .trustedLm, .honestUnsupported, .trustedLm, .trustedLm,
   .trustedLm,
   .honestUnsupported, .trustedOnly, .assertSplit, .assertSplit, .assertSplit, .honestUnsupported, .trustedLm,
   .threeWay, .threeWay, .threeWay, .trustedLm, .trustedLm, .honestUnsupported, .threeWay, .threeWay, .honestUnsupported,
   .trustedLm, .trustedLm, .trustedLm, .honestUnsupported, .trustedOnly, .trustedLm, .honestUnsupported,
   .threeWay, .threeWay, .honestUnsupported]

/-- Classification of case `idx` (`.outOfRange` outside the catalog). -/
def tadClassOf (idx : Nat) : TadCaseClass :=
  tadClassTable.getD idx .outOfRange

/-- Honest fail-closed cells are exactly the Trusted `.unsupported` cells. -/
theorem tad_honestUnsupported_exact (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount) :
    tadClassOf idx = .honestUnsupported ↔ tadTrustedObserve tb idx = .unsupported := by
  rw [tadTrustedObserve_cell tb idx hi]
  have hAll : ([false, true].all fun tb' => (List.range tadCaseCount).all fun i =>
      decide (tadClassOf i = .honestUnsupported ↔ cellOf (tadExpectedV06 tb') i = .unsupported)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hAll tb (by cases tb <;> simp)) idx (List.mem_range.mpr hi))

/-- Coverage of all eleven intrinsics on the frozen `V2026_06_01` `basic`
table: every intrinsic has a case that returns normally (a scalar, `()`, or an
abort) and a case that does not return a scalar or `()` (an abort, UB, or a
fail-closed `.unsupported`). -/
theorem tad_all_11_intrinsics_covered_table :
    (allTadIntrinsics.all fun k =>
      (List.range tadCaseCount).any fun i =>
        decide (tadIntrinsicOf i = some k) &&
          match cellOf (tadExpectedV06 false) i with
          | .returns _ => true
          | _ => false) = true ∧
    (allTadIntrinsics.all fun k =>
      (List.range tadCaseCount).any fun i =>
        decide (tadIntrinsicOf i = some k) &&
          match cellOf (tadExpectedV06 false) i with
          | .returns (.scalar _ _) => false
          | .returns .unit => false
          | _ => true) = true := by
  constructor <;> decide +kernel

/-- **All eleven intrinsics are covered by real `stepMirFn` executions**: for
every intrinsic there is an in-range case whose Trusted observation is a normal
return, and one whose observation is an abort, UB, or `.unsupported`. -/
theorem tad_all_11_intrinsics_covered (k : TadIntrinsic) :
    (∃ i, i < tadCaseCount ∧ tadIntrinsicOf i = some k ∧
      ∃ o, tadTrustedObserve false i = .returns o) ∧
    (∃ i, i < tadCaseCount ∧ tadIntrinsicOf i = some k ∧
      (tadTrustedObserve false i = .returns .abort ∨
        tadTrustedObserve false i = .undefinedBehavior ∨
        tadTrustedObserve false i = .unsupported)) := by
  have hk := allTadIntrinsics_complete k
  constructor
  · obtain ⟨i, hi, hc⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp tad_all_11_intrinsics_covered_table.1 k hk)
    have hi' := List.mem_range.mp hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨i, hi', hc.1, ?_⟩
    rw [tadTrustedObserve_cell false i hi']
    revert hc
    cases cellOf (tadExpectedV06 false) i with
    | returns o => exact fun _ => ⟨o, rfl⟩
    | undefinedBehavior => exact fun h => Bool.noConfusion h.2
    | unsupported => exact fun h => Bool.noConfusion h.2
  · obtain ⟨i, hi, hc⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp tad_all_11_intrinsics_covered_table.2 k hk)
    have hi' := List.mem_range.mp hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨i, hi', hc.1, ?_⟩
    rw [tadTrustedObserve_cell false i hi']
    revert hc
    cases cellOf (tadExpectedV06 false) i with
    | returns o =>
      cases o with
      | scalar _ _ => exact fun h => Bool.noConfusion h.2
      | unit => exact fun h => Bool.noConfusion h.2
      | abort => exact fun _ => Or.inl rfl
    | undefinedBehavior => exact fun _ => Or.inr (Or.inl rfl)
    | unsupported => exact fun _ => Or.inr (Or.inr rfl)

/-! ### Constructive finite-corpus layer (authority-agnostic) -/

namespace Corpus

/-- Authority-independent description of one complete execution. -/
inductive Verdict (V : Type) : Type where
  | returns (v : V)
  | undefinedBehavior
  | unsupported
  deriving DecidableEq, Repr

/-- The four-way outcome denoted by a verdict. -/
def Verdict.toOutcome {V : Type} : Verdict V → ExecOutcome4 V Unit
  | .returns v => .normal v
  | .undefinedBehavior => .fault .undefined
  | .unsupported => .fault .unsupported

/-- Outcome of an optional verdict; `none` is a missing (stuck) run. -/
def outcome? {V : Type} (v : Option (Verdict V)) : Option (ExecOutcome4 V Unit) :=
  v.map Verdict.toOutcome

theorem Verdict.toOutcome_injective {V : Type} {a b : Verdict V}
    (h : a.toOutcome = b.toOutcome) : a = b := by
  cases a <;> cases b <;> first | rfl | (cases h; rfl) | cases h

theorem outcome?_injective {V : Type} {a b : Option (Verdict V)}
    (h : outcome? a = outcome? b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y =>
      have h' : x.toOutcome = y.toOutcome := Option.some.inj h
      rw [Verdict.toOutcome_injective h']

def isReturn {V : Type} : Option (Verdict V) → Bool
  | some (.returns _) => true
  | _ => false

def isFaultV {V : Type} : Option (Verdict V) → Bool
  | some .undefinedBehavior => true
  | some .unsupported => true
  | _ => false

def faultKindOf {V : Type} : Option (Verdict V) → CorrFaultKind
  | some .unsupported => .unsupported
  | _ => .undefined

/-- Reference authority presented strictly through its own authority-typed
observations (`Obs`) and decidable equality (`decEq`). -/
structure ObsAuthority (Key V : Type) : Type 1 where
  Obs : Type
  decEq : DecidableEq Obs
  observe : Key → Option Obs
  denote : List (Verdict V × Obs)

namespace ObsAuthority

variable {Key V : Type}

def decode (A : ObsAuthority Key V) (o : A.Obs) : Option (Verdict V) :=
  (A.denote.find? (fun d => @decide (d.2 = o) (A.decEq d.2 o))).map (fun d => d.1)

def verdict (A : ObsAuthority Key V) (k : Key) : Option (Verdict V) :=
  (A.observe k).bind A.decode

theorem verdict_eq_of_observe_eq (A : ObsAuthority Key V) {k k' : Key}
    (h : A.observe k = A.observe k') : A.verdict k = A.verdict k' := by
  unfold verdict; rw [h]

def matchesOn [DecidableEq V] (A : ObsAuthority Key V)
    (f : Key → Option (Verdict V)) (keys : List Key) : Bool :=
  keys.all (fun k => decide (A.verdict k = f k))

theorem matchesOn_sound [DecidableEq V] (A : ObsAuthority Key V)
    (f : Key → Option (Verdict V)) (keys : List Key)
    (h : A.matchesOn f keys = true) :
    ∀ k, k ∈ keys → A.verdict k = f k := by
  intro k hk
  exact of_decide_eq_true (List.all_eq_true.mp h k hk)

def denoteConsistent [DecidableEq V] (A : ObsAuthority Key V) : Bool :=
  A.denote.all fun d₁ =>
    A.denote.all fun d₂ =>
      !(@decide (d₁.2 = d₂.2) (A.decEq d₁.2 d₂.2)) || decide (d₁.1 = d₂.1)

private theorem find?_of_mem_pred {α : Type} (p : α → Bool) {xs : List α} {x : α}
    (h : x ∈ xs) (hp : p x = true) :
    ∃ y, xs.find? p = some y ∧ y ∈ xs ∧ p y = true := by
  induction xs with
  | nil => cases h
  | cons a tl ih =>
    unfold List.find?
    cases ha : p a with
    | true => exact ⟨a, rfl, List.mem_cons_self, ha⟩
    | false =>
      cases h with
      | head => rw [ha] at hp; cases hp
      | tail _ hmem =>
        obtain ⟨y, hy, hyl, hyp⟩ := ih hmem
        exact ⟨y, hy, List.mem_cons_of_mem _ hyl, hyp⟩

theorem denoteConsistent_sound [DecidableEq V] (A : ObsAuthority Key V)
    (h : A.denoteConsistent = true) {v : Verdict V} {o : A.Obs}
    (hm : (v, o) ∈ A.denote) : A.decode o = some v := by
  let p : Verdict V × A.Obs → Bool := fun d => @decide (d.2 = o) (A.decEq d.2 o)
  have hpo : p (v, o) = true := @decide_eq_true (o = o) (A.decEq o o) rfl
  obtain ⟨y, hy, hyl, hyp⟩ := find?_of_mem_pred p hm hpo
  have hyo : y.2 = o := @of_decide_eq_true (y.2 = o) (A.decEq y.2 o) hyp
  have hall₁ := List.all_eq_true.mp h y hyl
  have hall₂ := List.all_eq_true.mp hall₁ (v, o) hm
  have hdec : @decide (y.2 = o) (A.decEq y.2 o) = true :=
    @decide_eq_true (y.2 = o) (A.decEq y.2 o) hyo
  rw [hdec] at hall₂
  have hyv : y.1 = v := of_decide_eq_true hall₂
  unfold decode
  change (A.denote.find? p).map (fun d => d.1) = some v
  rw [hy]
  exact congrArg some hyv

end ObsAuthority

structure Model (ModeA Prog Query Choice VA Rep : Type) : Type where
  evalA : ModeA → Prog → Query → Choice → Option (Verdict VA)
  codec : CodecLaws VA Rep
  progs : List Prog
  queries : List Query
  choices : List Choice
  progs_complete : ∀ p, p ∈ progs
  queries_complete : ∀ q, q ∈ queries
  choices_complete : ∀ c, c ∈ choices

structure Side (ModeA Mode Prog Query Choice VR Rep : Type) : Type where
  toAnneal : Mode → ModeA
  gate : Mode → Prog → Query → Bool
  verdictR : Mode → Prog → Query → Choice → Option (Verdict VR)
  rep : VR → Rep
  modes : List Mode
  modes_complete : ∀ m, m ∈ modes
  wMode : Mode
  okProg : Prog
  okQuery : Query
  okChoice : Choice
  faultProg : Prog
  faultQuery : Query
  faultChoice : Choice
  flip : Option (Mode × Mode × Prog × Query × Choice)

def couplesB {VA VR Rep : Type} [DecidableEq Rep] (enc : VA → Rep) (rep : VR → Rep) :
    Option (Verdict VA) → Option (Verdict VR) → Bool
  | some (.returns a), some (.returns r) => decide (rep r = enc a)
  | some .undefinedBehavior, some .undefinedBehavior => true
  | some .unsupported, some .unsupported => true
  | _, _ => false

theorem couplesB_sound {VA VR Rep : Type} [DecidableEq Rep]
    {enc : VA → Rep} {rep : VR → Rep}
    {va : Option (Verdict VA)} {vr : Option (Verdict VR)}
    (h : couplesB enc rep va vr = true) :
    ∃ oa orr, outcome? va = some oa ∧ outcome? vr = some orr ∧
      ChoiceCoupledOutcomeRel (fun a r => rep r = enc a)
        (fun (_ : Unit) (_ : Unit) => True) oa orr := by
  cases va with
  | none => cases vr <;> cases h
  | some a =>
    cases vr with
    | none => cases a <;> cases h
    | some r =>
      cases a <;> cases r <;>
        first
        | exact ⟨_, _, rfl, rfl, ChoiceCoupledOutcomeRel.ofNormal (of_decide_eq_true h)⟩
        | exact ⟨_, _, rfl, rfl, ChoiceCoupledOutcomeRel.ofFault _⟩
        | cases h

theorem couplesB_returns {VA VR Rep : Type} [DecidableEq Rep]
    {enc : VA → Rep} {rep : VR → Rep} {a : VA} {vr : Option (Verdict VR)}
    (h : couplesB enc rep (some (.returns a)) vr = true) :
    ∃ r, vr = some (.returns r) ∧ rep r = enc a := by
  cases vr with
  | none => cases h
  | some r =>
    cases r with
    | returns r => exact ⟨r, rfl, of_decide_eq_true h⟩
    | undefinedBehavior => cases h
    | unsupported => cases h

theorem couplesB_fault {VA VR Rep : Type} [DecidableEq Rep]
    {enc : VA → Rep} {rep : VR → Rep}
    {va : Option (Verdict VA)} {vr : Option (Verdict VR)}
    (h : couplesB enc rep va vr = true) (hf : isFaultV va = true) :
    outcome? va = some (.fault (faultKindOf va)) ∧
      outcome? vr = some (.fault (faultKindOf va)) := by
  cases va with
  | none => cases hf
  | some a =>
    cases a with
    | returns _ => cases hf
    | undefinedBehavior =>
      cases vr with
      | none => cases h
      | some r => cases r <;> first | exact ⟨rfl, rfl⟩ | cases h
    | unsupported =>
      cases vr with
      | none => cases h
      | some r => cases r <;> first | exact ⟨rfl, rfl⟩ | cases h

namespace Side

variable {ModeA Mode Prog Query Choice VA VR Rep : Type}

def rel (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) :
    ModeParamStepRel Mode Prog Query Choice VA VR Unit Unit where
  SupportGate := fun m p q => S.gate m p q = true
  ExecA := fun m p q c out => outcome? (M.evalA (S.toAnneal m) p q c) = some out
  ExecR := fun m p q c out => outcome? (S.verdictR m p q c) = some out
  RetRel := fun a r => S.rep r = M.codec.encode a
  UnwRel := fun _ _ => True

def simCheck [DecidableEq Rep] (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) : Bool :=
  S.modes.all fun m => M.progs.all fun p => M.queries.all fun q =>
    M.choices.all fun c =>
      !S.gate m p q ||
        couplesB M.codec.encode S.rep (M.evalA (S.toAnneal m) p q c) (S.verdictR m p q c)

def witCheck [DecidableEq VA] [DecidableEq VR]
    (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) : Bool :=
  S.gate S.wMode S.okProg S.okQuery &&
  isReturn (M.evalA (S.toAnneal S.wMode) S.okProg S.okQuery S.okChoice) &&
  M.choices.all (fun c => !isFaultV (M.evalA (S.toAnneal S.wMode) S.okProg S.okQuery c)) &&
  S.gate S.wMode S.faultProg S.faultQuery &&
  isFaultV (M.evalA (S.toAnneal S.wMode) S.faultProg S.faultQuery S.faultChoice) &&
  (match S.flip with
   | none => true
   | some (m₁, m₂, p, q, c) =>
     S.gate m₁ p q && S.gate m₂ p q &&
     (M.evalA (S.toAnneal m₁) p q c).isSome &&
     M.choices.all (fun c' => decide
       (M.evalA (S.toAnneal m₂) p q c' ≠ M.evalA (S.toAnneal m₁) p q c)) &&
     M.choices.all (fun c' => decide
       (S.verdictR m₂ p q c' ≠ S.verdictR m₁ p q c)))

def check [DecidableEq Rep] [DecidableEq VA] [DecidableEq VR]
    (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) : Bool :=
  S.simCheck M && S.witCheck M

theorem simCheck_spec [DecidableEq Rep] (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (h : S.simCheck M = true)
    (m : Mode) (p : Prog) (q : Query) (c : Choice) (hg : S.gate m p q = true) :
    couplesB M.codec.encode S.rep (M.evalA (S.toAnneal m) p q c) (S.verdictR m p q c) = true := by
  have h₁ := List.all_eq_true.mp h m (S.modes_complete m)
  have h₂ := List.all_eq_true.mp h₁ p (M.progs_complete p)
  have h₃ := List.all_eq_true.mp h₂ q (M.queries_complete q)
  have h₄ := List.all_eq_true.mp h₃ c (M.choices_complete c)
  rw [hg] at h₄
  exact h₄

theorem forward [DecidableEq Rep] (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (h : S.simCheck M = true) :
    (S.rel M).ForwardTotal := by
  intro m p q c outR hg hR
  obtain ⟨oa, orr, ha, hr, hc⟩ := couplesB_sound (S.simCheck_spec M h m p q c hg)
  have hR' : outcome? (S.verdictR m p q c) = some outR := hR
  rw [hr] at hR'; cases hR'
  exact ⟨oa, ha, hc⟩

theorem reverseTotal [DecidableEq Rep] (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (h : S.simCheck M = true) :
    (S.rel M).ReverseTotal := by
  intro m p q c outA hg hA
  obtain ⟨oa, orr, ha, hr, hc⟩ := couplesB_sound (S.simCheck_spec M h m p q c hg)
  have hA' : outcome? (M.evalA (S.toAnneal m) p q c) = some outA := hA
  rw [ha] at hA'; cases hA'
  exact ⟨orr, hr, hc⟩

theorem reverseFault [DecidableEq Rep] (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (h : S.simCheck M = true) :
    (S.rel M).ReverseFaultTotal := by
  intro m p q c k hg hA
  obtain ⟨outR, hR, hc⟩ := S.reverseTotal M h m p q c (.fault k) hg hA
  have hk : outR = .fault k := (hc.fault_iff k).mp rfl
  rw [hk] at hR; exact hR

theorem witCheck_parts [DecidableEq VA] [DecidableEq VR]
    (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (h : S.witCheck M = true) :
    S.gate S.wMode S.okProg S.okQuery = true ∧
    isReturn (M.evalA (S.toAnneal S.wMode) S.okProg S.okQuery S.okChoice) = true ∧
    (M.choices.all (fun c => !isFaultV (M.evalA (S.toAnneal S.wMode) S.okProg S.okQuery c))) = true ∧
    S.gate S.wMode S.faultProg S.faultQuery = true ∧
    isFaultV (M.evalA (S.toAnneal S.wMode) S.faultProg S.faultQuery S.faultChoice) = true := by
  unfold witCheck at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

def positiveAt [DecidableEq Rep] (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (hs : S.simCheck M = true)
    (m : Mode) (p : Prog) (q : Query) (c : Choice) (hg : S.gate m p q = true)
    (hr : isReturn (M.evalA (S.toAnneal m) p q c) = true)
    (hwf : (M.choices.all (fun c' => !isFaultV (M.evalA (S.toAnneal m) p q c'))) = true) :
    PositiveWitness (S.rel M) where
  m := m; p := p; q := q; c := c; gate := hg
  wf := fun c' k hk => by
    have hc := List.all_eq_true.mp hwf c' (M.choices_complete c')
    have hk' : outcome? (M.evalA (S.toAnneal m) p q c') = some (.fault k) := hk
    cases hv : M.evalA (S.toAnneal m) p q c' with
    | none => rw [hv] at hk'; cases hk'
    | some v =>
      rw [hv] at hk' hc
      cases v with
      | returns _ => cases hk'
      | undefinedBehavior => cases hc
      | unsupported => cases hc
  agree := by
    have hc := S.simCheck_spec M hs m p q c hg
    cases hv : M.evalA (S.toAnneal m) p q c with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr hc
      cases v with
      | returns a =>
        obtain ⟨r, hvr, hrep⟩ := couplesB_returns hc
        refine ⟨a, r, ?_, ?_, hrep⟩
        · show outcome? (M.evalA (S.toAnneal m) p q c) = some (.normal a); rw [hv]; rfl
        · show outcome? (S.verdictR m p q c) = some (.normal r); rw [hvr]; rfl
      | undefinedBehavior => cases hr
      | unsupported => cases hr

def faultAt [DecidableEq Rep] (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (hs : S.simCheck M = true)
    (m : Mode) (p : Prog) (q : Query) (c : Choice) (hg : S.gate m p q = true)
    (hf : isFaultV (M.evalA (S.toAnneal m) p q c) = true) :
    FaultEquivWitness (S.rel M) where
  m := m; p := p; q := q; c := c
  kind := faultKindOf (M.evalA (S.toAnneal m) p q c)
  gate := hg
  execA := (couplesB_fault (S.simCheck_spec M hs m p q c hg) hf).1
  execR := (couplesB_fault (S.simCheck_spec M hs m p q c hg) hf).2

def positive [DecidableEq Rep] [DecidableEq VA] [DecidableEq VR]
    (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (h : S.check M = true) :
    PositiveWitness (S.rel M) :=
  have hs : S.simCheck M = true := (Bool.and_eq_true _ _ ▸ h).1
  have hw := S.witCheck_parts M (Bool.and_eq_true _ _ ▸ h).2
  S.positiveAt M hs S.wMode S.okProg S.okQuery S.okChoice hw.1 hw.2.1 hw.2.2.1

def faultW [DecidableEq Rep] [DecidableEq VA] [DecidableEq VR]
    (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (h : S.check M = true) :
    FaultEquivWitness (S.rel M) :=
  have hs : S.simCheck M = true := (Bool.and_eq_true _ _ ▸ h).1
  have hw := S.witCheck_parts M (Bool.and_eq_true _ _ ▸ h).2
  S.faultAt M hs S.wMode S.faultProg S.faultQuery S.faultChoice hw.2.2.2.1 hw.2.2.2.2

def flipW [DecidableEq Rep] [DecidableEq VA] [DecidableEq VR]
    (M : Model ModeA Prog Query Choice VA Rep)
    (S : Side ModeA Mode Prog Query Choice VR Rep) (h : S.check M = true) :
    Option (ModeSensitivityWitness (S.rel M)) :=
  have hs : S.simCheck M = true := (Bool.and_eq_true _ _ ▸ h).1
  have hw : S.witCheck M = true := (Bool.and_eq_true _ _ ▸ h).2
  match hfl : S.flip with
  | none => none
  | some (m₁, m₂, p, q, c) =>
    have hparts :
        S.gate m₁ p q = true ∧ S.gate m₂ p q = true ∧
        (M.evalA (S.toAnneal m₁) p q c).isSome = true ∧
        (M.choices.all (fun c' => decide
          (M.evalA (S.toAnneal m₂) p q c' ≠ M.evalA (S.toAnneal m₁) p q c))) = true ∧
        (M.choices.all (fun c' => decide
          (S.verdictR m₂ p q c' ≠ S.verdictR m₁ p q c))) = true := by
      unfold witCheck at hw; rw [hfl] at hw; simp only [Bool.and_eq_true] at hw
      exact ⟨hw.2.1.1.1.1, hw.2.1.1.1.2, hw.2.1.1.2, hw.2.1.2, hw.2.2⟩
    some
      { m₁ := m₁
        m₂ := m₂
        p := p
        q := q
        c := c
        gate₁ := hparts.1
        gate₂ := hparts.2.1
        flips := by
          obtain ⟨oa, orr, ha, hr, hc⟩ := couplesB_sound (S.simCheck_spec M hs m₁ p q c hparts.1)
          refine ⟨oa, orr, ha, hr, hc, ?_, ?_⟩
          · intro c' hA
            have hA' : outcome? (M.evalA (S.toAnneal m₂) p q c') = some oa := hA
            rw [← ha] at hA'
            exact of_decide_eq_true
              (List.all_eq_true.mp hparts.2.2.2.1 c' (M.choices_complete c'))
              (outcome?_injective hA')
          · intro c' hR
            have hR' : outcome? (S.verdictR m₂ p q c') = some orr := hR
            rw [← hr] at hR'
            exact of_decide_eq_true
              (List.all_eq_true.mp hparts.2.2.2.2 c' (M.choices_complete c'))
              (outcome?_injective hR') }

end Side

def bundle {ModeA Prog Query Choice VA Rep ModeMR VMR ModeLM VLM : Type}
    [DecidableEq Rep] [DecidableEq VA] [DecidableEq VMR] [DecidableEq VLM]
    (M : Model ModeA Prog Query Choice VA Rep)
    (SMR : Side ModeA ModeMR Prog Query Choice VMR Rep)
    (SLM : Side ModeA ModeLM Prog Query Choice VLM Rep)
    (hMR : SMR.check M = true) (hLM : SLM.check M = true) :
    DualCorrespondenceBundle ModeA Prog Query VA Unit Rep ModeMR Choice VMR
      Unit ModeLM Choice VLM Unit :=
  DualCorrespondenceBundle.fromRelEquiv M.codec SMR.rep SLM.rep
    (fun mA p q out => ∃ c, outcome? (M.evalA mA p q c) = some out)
    SMR.toAnneal SLM.toAnneal (SMR.rel M) (SLM.rel M)
    (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (SMR.forward M (Bool.and_eq_true _ _ ▸ hMR).1)
    (SMR.reverseFault M (Bool.and_eq_true _ _ ▸ hMR).1)
    (SLM.forward M (Bool.and_eq_true _ _ ▸ hLM).1)
    (SLM.reverseFault M (Bool.and_eq_true _ _ ▸ hLM).1)
    (SMR.positive M hMR) (SLM.positive M hLM)
    (SMR.faultW M hMR) (SLM.faultW M hLM) rfl rfl
    (SMR.flipW M hMR) (SLM.flipW M hLM)
    (some ⟨SMR.reverseTotal M (Bool.and_eq_true _ _ ▸ hMR).1⟩)
    (some ⟨SLM.reverseTotal M (Bool.and_eq_true _ _ ▸ hLM).1⟩)

end Corpus


/-! ## §6. Parameterized authorities and dual-authority bundles -/

/-- Anneal-side execution mode. -/
inductive TadMode : Type where
  | basic
  | treeBorrows
  deriving DecidableEq, Repr

def TadMode.toTb : TadMode → Bool
  | .basic => false
  | .treeBorrows => true

def TadMode.ofTb : Bool → TadMode
  | false => .basic
  | true => .treeBorrows

theorem TadMode.of_toTb (m : TadMode) : TadMode.ofTb m.toTb = m := by
  cases m <;> rfl

def allTbModes : List Bool := [false, true]

theorem allTbModes_complete (b : Bool) : b ∈ allTbModes := by
  cases b
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

/-- The canonical cases. -/
abbrev TadCase : Type := Fin 116

def allTadCases : List TadCase := List.finRange 116

theorem allTadCases_complete (i : TadCase) : i ∈ allTadCases :=
  List.mem_finRange i

theorem unit_mem_singleton (u : Unit) : u ∈ [()] := by
  cases u; exact List.Mem.head _

/-- Sub-domains of the catalog. -/
inductive TadDomain : Type where
  /-- `0 .. 24`, `89`: `size_of`, `align_of`, `offset_of`, `variant_count`, `needs_drop`. -/
  | typeQuery
  /-- `25 .. 56`, `90 .. 96`: `assert_inhabited`, `assert_zero_valid`, `assert_mem_uninitialized_valid`. -/
  | assertion
  /-- `57 .. 68`, `97 .. 109`, `111 .. 115`: `discriminant_value` (including the Tree Borrows flip `63`). -/
  | discriminant
  /-- `69 .. 88`, `110`: `abort_immediate`, `core::intrinsics::abort`, `float_to_int_unchecked`. -/
  | abortAndFloat
  deriving DecidableEq, Repr

def tadDomainOf (idx : Nat) : TadDomain :=
  if idx < 25 || idx == 89 then .typeQuery
  else if idx < 57 || (90 ≤ idx && idx ≤ 96) then .assertion
  else if idx == 110 then .abortAndFloat
  else if idx < 69 || 97 ≤ idx then .discriminant
  else .abortAndFloat

/-- Structural translation of a verdict into a `Corpus.Verdict`. -/
def tadVerdictOf : TadObs → Option (Corpus.Verdict TadNormalObs)
  | .returns o => some (.returns o)
  | .undefinedBehavior => some .undefinedBehavior
  | .unsupported => some .unsupported

/-- Cells on which MiniRust must agree with Trusted (`threeWay` and the
`assertSplit` abort cells). -/
def mrGateIdx (idx : Nat) : Bool :=
  match tadClassOf idx with
  | .threeWay => true
  | .assertSplit => true
  | _ => false

/-- Cells on which LeanMiri must agree with Trusted (`threeWay` and
`trustedLm`). -/
def lmGateIdx (idx : Nat) : Bool :=
  match tadClassOf idx with
  | .threeWay => true
  | .trustedLm => true
  | _ => false

/-- A MiniRust observation authority presented through its own observation type
(Episode 2 Shard A instantiates it with `MiniRustSpec.TypeAssertDiscriminantMR`). -/
structure TadMrAuthority : Type 1 where
  Obs : Type
  observe : Bool → Nat → Obs
  toVerdict : Obs → Option TadObs

/-- A LeanMiri observation authority presented through its own observation type
(Episode 2 Shard B instantiates it with `LeanMiriSpec.TypeAssertDiscriminantLM`). -/
structure TadLmAuthority : Type 1 where
  Obs : Type
  observe : Bool → Nat → Obs
  toVerdict : Obs → Option TadObs

def TadMrAuthority.verdict (A : TadMrAuthority) (tb : Bool) (idx : Nat) : Option TadObs :=
  A.toVerdict (A.observe tb idx)

def TadLmAuthority.verdict (A : TadLmAuthority) (tb : Bool) (idx : Nat) : Option TadObs :=
  A.toVerdict (A.observe tb idx)

/-- Gated MiniRust certificate: on every MiniRust-gated cell (both modes) the
authority's verdict is the frozen Trusted verdict. -/
def mrTableCheckOf (A : TadMrAuthority) : Bool :=
  allTbModes.all fun tb => (List.range tadCaseCount).all fun idx =>
    !mrGateIdx idx || decide (A.verdict tb idx = some (cellOf (tadExpectedV06 tb) idx))

/-- Gated LeanMiri certificate. -/
def lmTableCheckOf (A : TadLmAuthority) : Bool :=
  allTbModes.all fun tb => (List.range tadCaseCount).all fun idx =>
    !lmGateIdx idx || decide (A.verdict tb idx = some (cellOf (tadExpectedV06 tb) idx))

/-- Fail-closed obligation of a MiniRust authority outside the catalog. -/
def TadMrFailClosed (A : TadMrAuthority) : Prop :=
  ∀ tb idx, tadCaseCount ≤ idx → A.verdict tb idx = some .unsupported

/-- Fail-closed obligation of a LeanMiri authority outside the catalog. -/
def TadLmFailClosed (A : TadLmAuthority) : Prop :=
  ∀ tb idx, tadCaseCount ≤ idx → A.verdict tb idx = some .unsupported

theorem mrTableCheckOf_sound (A : TadMrAuthority) (hA : mrTableCheckOf A = true)
    (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount) (hg : mrGateIdx idx = true) :
    A.verdict tb idx = some (cellOf (tadExpectedV06 tb) idx) := by
  have h₁ := List.all_eq_true.mp hA tb (allTbModes_complete tb)
  have h₂ := List.all_eq_true.mp h₁ idx (List.mem_range.mpr hi)
  rw [hg] at h₂
  exact of_decide_eq_true h₂

theorem lmTableCheckOf_sound (A : TadLmAuthority) (hA : lmTableCheckOf A = true)
    (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount) (hg : lmGateIdx idx = true) :
    A.verdict tb idx = some (cellOf (tadExpectedV06 tb) idx) := by
  have h₁ := List.all_eq_true.mp hA tb (allTbModes_complete tb)
  have h₂ := List.all_eq_true.mp h₁ idx (List.mem_range.mpr hi)
  rw [hg] at h₂
  exact of_decide_eq_true h₂

/-- The reference MiniRust authority that reports the frozen Trusted verdict on
every cell (used only to show the certificate is satisfiable; Episode 2
supplies the real MiniRust authority). -/
def frozenMrAuthority : TadMrAuthority where
  Obs := TadObs
  observe := fun tb idx => cellOf (tadExpectedV06 tb) idx
  toVerdict := some

/-- The reference LeanMiri authority reporting the frozen Trusted verdict. -/
def frozenLmAuthority : TadLmAuthority where
  Obs := TadObs
  observe := fun tb idx => cellOf (tadExpectedV06 tb) idx
  toVerdict := some

theorem frozenMrAuthority_check : mrTableCheckOf frozenMrAuthority = true := by decide +kernel

theorem frozenLmAuthority_check : lmTableCheckOf frozenLmAuthority = true := by decide +kernel

/-! ### The Anneal corpus model (unmodified `stepMirFn`) and the two sides -/

def tadAnnealEval (m : TadMode) (i : TadCase) (_q : Unit) (_c : Unit) :
    Option (Corpus.Verdict TadNormalObs) :=
  tadVerdictOf (tadTrustedObserve m.toTb i.val)

def tadExpectedAnnealEval (m : TadMode) (i : TadCase) (_q : Unit) (_c : Unit) :
    Option (Corpus.Verdict TadNormalObs) :=
  tadVerdictOf (cellOf (tadExpectedV06 m.toTb) i.val)

theorem tadAnnealEval_funext : tadAnnealEval = tadExpectedAnnealEval :=
  funext fun m => funext fun i => funext fun _ => funext fun _ => by
    unfold tadAnnealEval tadExpectedAnnealEval
    rw [tadTrustedObserve_cell m.toTb i.val i.isLt]

def tadModelOf
    (evalA : TadMode → TadCase → Unit → Unit → Option (Corpus.Verdict TadNormalObs)) :
    Corpus.Model TadMode TadCase Unit Unit TadNormalObs TadObsRep where
  evalA := evalA
  codec := tadCodec
  progs := allTadCases
  queries := [()]
  choices := [()]
  progs_complete := allTadCases_complete
  queries_complete := unit_mem_singleton
  choices_complete := unit_mem_singleton

/-- The Anneal corpus model evaluated by real Trusted `stepMirFn`. -/
def tadModel : Corpus.Model TadMode TadCase Unit Unit TadNormalObs TadObsRep :=
  tadModelOf tadAnnealEval

def domainSel : Option TadDomain → TadCase → Bool
  | none, _ => true
  | some d, i => tadDomainOf i.val == d

def mrGate (sel : Option TadDomain) (i : TadCase) : Bool := mrGateIdx i.val && domainSel sel i

def lmGate (sel : Option TadDomain) (i : TadCase) : Bool := lmGateIdx i.val && domainSel sel i

/-- MiniRust positive witness of each selection. -/
def mrOkOf : Option TadDomain → TadCase
  | some .assertion => 25
  | some .abortAndFloat => 69
  | _ => 57

/-- MiniRust UB witness of each selection. -/
def mrFaultOf : Option TadDomain → TadCase
  | some .assertion => 29
  | _ => 62

/-- LeanMiri positive witness of each selection. -/
def lmOkOf : Option TadDomain → TadCase
  | some .assertion => 25
  | some .discriminant => 57
  | some .abortAndFloat => 74
  | _ => 0

/-- LeanMiri UB witness of each selection (every witness is a genuine
`.undefinedBehavior` in vendored `Miri.Interpreter`). -/
def lmFaultOf : Option TadDomain → TadCase
  | some .typeQuery => 89
  | some .assertion => 29
  | some .discriminant => 62
  | some .abortAndFloat => 81
  | none => 62

/-- Tree Borrows mode-sensitivity witness (case `63`), carried by the unified
and `discriminant` selections. -/
def flipOf : Option TadDomain → Option (Bool × Bool × TadCase × Unit × Unit)
  | none => some (false, true, 63, (), ())
  | some .discriminant => some (false, true, 63, (), ())
  | some _ => none

/-- Gated view of a reference verdict (`none` off the gate). -/
def gatedVerdict (gate : TadCase → Bool) (v : Bool → Nat → Option TadObs) (tb : Bool)
    (i : TadCase) : Option (Corpus.Verdict TadNormalObs) :=
  match gate i with
  | true => (v tb i.val).bind tadVerdictOf
  | false => none

def sideOf (gate : TadCase → Bool) (okP faultP : TadCase)
    (flip : Option (Bool × Bool × TadCase × Unit × Unit))
    (v : Bool → Nat → Option TadObs) :
    Corpus.Side TadMode Bool TadCase Unit Unit TadNormalObs TadObsRep where
  toAnneal := TadMode.ofTb
  gate := fun _ i _ => gate i
  verdictR := fun tb i _ _ => gatedVerdict gate v tb i
  rep := tadEncode
  modes := allTbModes
  modes_complete := allTbModes_complete
  wMode := false
  okProg := okP
  okQuery := ()
  okChoice := ()
  faultProg := faultP
  faultQuery := ()
  faultChoice := ()
  flip := flip

/-- The frozen expected verdict function. -/
def expectedVerdict (tb : Bool) (idx : Nat) : Option TadObs :=
  some (cellOf (tadExpectedV06 tb) idx)

def mrSideOf (sel : Option TadDomain) (A : TadMrAuthority) :
    Corpus.Side TadMode Bool TadCase Unit Unit TadNormalObs TadObsRep :=
  sideOf (mrGate sel) (mrOkOf sel) (mrFaultOf sel) (flipOf sel) A.verdict

def lmSideOf (sel : Option TadDomain) (A : TadLmAuthority) :
    Corpus.Side TadMode Bool TadCase Unit Unit TadNormalObs TadObsRep :=
  sideOf (lmGate sel) (lmOkOf sel) (lmFaultOf sel) (flipOf sel) A.verdict

theorem mrGate_sub (sel : Option TadDomain) (i : TadCase) (h : mrGate sel i = true) :
    mrGateIdx i.val = true := by
  unfold mrGate at h; exact (Bool.and_eq_true _ _ ▸ h).1

theorem lmGate_sub (sel : Option TadDomain) (i : TadCase) (h : lmGate sel i = true) :
    lmGateIdx i.val = true := by
  unfold lmGate at h; exact (Bool.and_eq_true _ _ ▸ h).1

theorem mrGated_funext (sel : Option TadDomain) (A : TadMrAuthority)
    (hA : mrTableCheckOf A = true) :
    gatedVerdict (mrGate sel) A.verdict = gatedVerdict (mrGate sel) expectedVerdict :=
  funext fun tb => funext fun i => by
    unfold gatedVerdict
    cases hg : mrGate sel i with
    | false => rfl
    | true =>
      show (A.verdict tb i.val).bind tadVerdictOf = (expectedVerdict tb i.val).bind tadVerdictOf
      rw [mrTableCheckOf_sound A hA tb i.val i.isLt (mrGate_sub sel i hg)]
      rfl

theorem lmGated_funext (sel : Option TadDomain) (A : TadLmAuthority)
    (hA : lmTableCheckOf A = true) :
    gatedVerdict (lmGate sel) A.verdict = gatedVerdict (lmGate sel) expectedVerdict :=
  funext fun tb => funext fun i => by
    unfold gatedVerdict
    cases hg : lmGate sel i with
    | false => rfl
    | true =>
      show (A.verdict tb i.val).bind tadVerdictOf = (expectedVerdict tb i.val).bind tadVerdictOf
      rw [lmTableCheckOf_sound A hA tb i.val i.isLt (lmGate_sub sel i hg)]
      rfl

/-- Dual-authority selections (domains with both MiniRust and LeanMiri positive
and UB fault coverage): the unified catalog and the `assertion` and
`discriminant` domains. The `typeQuery` and `abortAndFloat` domains (where
MiniRust has no type-query/float counterparts and `IntrinsicOp::Abort` has no
UB fault path; the four abort cells `69 .. 72` remain `.threeWay` in
`.unified`) have dedicated LeanMiri side checks `lmTypeQuerySide_check` and
`lmAbortAndFloatSide_check`, plus `mrAbort_threeWay`. -/
inductive TadDualSel : Type where
  | unified
  | assertion
  | discriminant
  deriving DecidableEq, Repr

def TadDualSel.toSel : TadDualSel → Option TadDomain
  | .unified => none
  | .assertion => some .assertion
  | .discriminant => some .discriminant

theorem mrSide_check (s : TadDualSel) (A : TadMrAuthority) (hA : mrTableCheckOf A = true) :
    (mrSideOf s.toSel A).check tadModel = true := by
  show (sideOf (mrGate s.toSel) (mrOkOf s.toSel) (mrFaultOf s.toSel) (flipOf s.toSel)
      A.verdict).check (tadModelOf tadAnnealEval) = true
  unfold sideOf
  rw [tadAnnealEval_funext, mrGated_funext s.toSel A hA]
  cases s <;> decide +kernel

theorem lmSide_check (s : TadDualSel) (A : TadLmAuthority) (hA : lmTableCheckOf A = true) :
    (lmSideOf s.toSel A).check tadModel = true := by
  show (sideOf (lmGate s.toSel) (lmOkOf s.toSel) (lmFaultOf s.toSel) (flipOf s.toSel)
      A.verdict).check (tadModelOf tadAnnealEval) = true
  unfold sideOf
  rw [tadAnnealEval_funext, lmGated_funext s.toSel A hA]
  cases s <;> decide +kernel

/-- LeanMiri-only correspondence on the `typeQuery` domain (`size_of`,
`align_of`, `offset_of`, `variant_count`, `needs_drop`, with UB witness `89`:
`offset_of` on an uninitialized `u32` operand). -/
theorem lmTypeQuerySide_check (A : TadLmAuthority) (hA : lmTableCheckOf A = true) :
    (lmSideOf (some .typeQuery) A).check tadModel = true := by
  show (sideOf (lmGate (some .typeQuery)) (lmOkOf (some .typeQuery))
      (lmFaultOf (some .typeQuery)) (flipOf (some .typeQuery))
      A.verdict).check (tadModelOf tadAnnealEval) = true
  unfold sideOf
  rw [tadAnnealEval_funext, lmGated_funext (some .typeQuery) A hA]
  decide +kernel

/-- LeanMiri-only correspondence on the `abortAndFloat` domain
(`abort_immediate`, `core::intrinsics::abort`, and `float_to_int_unchecked`,
with UB witness `81`: `NaN -> u8`). -/
theorem lmAbortAndFloatSide_check (A : TadLmAuthority) (hA : lmTableCheckOf A = true) :
    (lmSideOf (some .abortAndFloat) A).check tadModel = true := by
  show (sideOf (lmGate (some .abortAndFloat)) (lmOkOf (some .abortAndFloat))
      (lmFaultOf (some .abortAndFloat)) (flipOf (some .abortAndFloat))
      A.verdict).check (tadModelOf tadAnnealEval) = true
  unfold sideOf
  rw [tadAnnealEval_funext, lmGated_funext (some .abortAndFloat) A hA]
  decide +kernel

/-- MiniRust agrees with Trusted (`.returns .abort`) on all four well-formed
abort cells (`69 .. 72`, both diverging and non-diverging `abort_immediate` /
`core::intrinsics::abort`) in both modes. -/
theorem mrAbort_threeWay (A : TadMrAuthority) (hA : mrTableCheckOf A = true) (tb : Bool) :
    A.verdict tb 69 = some (.returns .abort) ∧
    A.verdict tb 70 = some (.returns .abort) ∧
    A.verdict tb 71 = some (.returns .abort) ∧
    A.verdict tb 72 = some (.returns .abort) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mrTableCheckOf_sound A hA tb 69 (by decide) (by decide)]; cases tb <;> rfl
  · rw [mrTableCheckOf_sound A hA tb 70 (by decide) (by decide)]; cases tb <;> rfl
  · rw [mrTableCheckOf_sound A hA tb 71 (by decide) (by decide)]; cases tb <;> rfl
  · rw [mrTableCheckOf_sound A hA tb 72 (by decide) (by decide)]; cases tb <;> rfl

abbrev TadBundle : Type :=
  DualCorrespondenceBundle TadMode TadCase Unit TadNormalObs Unit TadObsRep
    Bool Unit TadNormalObs Unit Bool Unit TadNormalObs Unit

/-- Dual-authority bundle of a selection. -/
def mkTadSelBundle (s : TadDualSel) (M : TadMrAuthority) (L : TadLmAuthority)
    (hM : mrTableCheckOf M = true) (hL : lmTableCheckOf L = true) : TadBundle :=
  Corpus.bundle tadModel (mrSideOf s.toSel M) (lmSideOf s.toSel L)
    (mrSide_check s M hM) (lmSide_check s L hL)

/-- **Unified dual-authority bundle** over unmodified Trusted `stepMirFn`,
carrying the Tree Borrows `ModeSensitivityWitness` on case `63`. -/
def mkTadDualBundle (M : TadMrAuthority) (L : TadLmAuthority)
    (hM : mrTableCheckOf M = true) (hL : lmTableCheckOf L = true) : TadBundle :=
  mkTadSelBundle .unified M L hM hL

/-- **Per-domain dual-authority bundle**. -/
def mkTadDomainBundle (s : TadDualSel) (M : TadMrAuthority) (L : TadLmAuthority)
    (hM : mrTableCheckOf M = true) (hL : lmTableCheckOf L = true) : TadBundle :=
  mkTadSelBundle s M L hM hL

/-- Positive, fault, flip-direction, and mode-sensitivity witnesses of the
unified bundle: genuine normal returns (MiniRust: `Ordering::Less`, case `57`;
LeanMiri: `size_of::<u32>()`, case `0`), genuine UB faults (case `62`: invalid
`Ordering` tag `2`), and the Tree Borrows flip on case `63` for BOTH authorities. -/
theorem tad_unified_bundle_witnesses (M : TadMrAuthority) (L : TadLmAuthority)
    (hM : mrTableCheckOf M = true) (hL : lmTableCheckOf L = true) :
    let B := mkTadDualBundle M L hM hL
    B.mrPositive.p = 57 ∧ B.lmPositive.p = 0 ∧
    B.mrFault.p = 62 ∧ B.lmFault.p = 62 ∧
    B.mrFault.kind = .undefined ∧ B.lmFault.kind = .undefined ∧
    (∃ w, B.mrFlip.modeSensitivity? = some w ∧ w.m₁ = false ∧ w.m₂ = true ∧ w.p = 63) ∧
    (∃ w, B.lmFlip.modeSensitivity? = some w ∧ w.m₁ = false ∧ w.m₂ = true ∧ w.p = 63) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩⟩

/-- Per-domain witnesses: every dual domain bundle carries genuine positive and
UB witnesses on both authorities; only the `discriminant` domain carries the
Tree Borrows mode-sensitivity witness. -/
theorem tad_domain_bundle_witnesses (M : TadMrAuthority) (L : TadLmAuthority)
    (hM : mrTableCheckOf M = true) (hL : lmTableCheckOf L = true) :
    (∀ s : TadDualSel, let B := mkTadDomainBundle s M L hM hL
      B.mrPositive.p = mrOkOf s.toSel ∧ B.lmPositive.p = lmOkOf s.toSel ∧
      B.mrFault.p = mrFaultOf s.toSel ∧ B.lmFault.p = lmFaultOf s.toSel ∧
      B.mrFault.kind = .undefined ∧ B.lmFault.kind = .undefined ∧
      CorrespondenceClaim B.mrRel ∧ FaultEquivClaim B.mrRel ∧
      CorrespondenceClaim B.lmRel ∧ FaultEquivClaim B.lmRel) ∧
    (∃ w, (mkTadDomainBundle .discriminant M L hM hL).mrFlip.modeSensitivity? = some w ∧
      w.p = 63) ∧
    (mkTadDomainBundle .assertion M L hM hL).mrFlip.modeSensitivity? = none := by
  refine ⟨fun s => ?_, ⟨_, rfl, rfl⟩, rfl⟩
  cases s <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      (mkTadDomainBundle _ M L hM hL).correspondenceClaims.1,
      (mkTadDomainBundle _ M L hM hL).faultEquivClaims.1,
      (mkTadDomainBundle _ M L hM hL).correspondenceClaims.2,
      (mkTadDomainBundle _ M L hM hL).faultEquivClaims.2⟩

/-- On every gated cell both authorities have exact behavioral equivalence with
the Trusted model (reverse totality from the side checks). -/
theorem tad_exactBehaviorEq (M : TadMrAuthority) (L : TadLmAuthority)
    (hM : mrTableCheckOf M = true) (hL : lmTableCheckOf L = true) (i : TadCase) (tb : Bool) :
    (mrGateIdx i.val = true → ExactBehaviorEq (mkTadDualBundle M L hM hL).mrRel tb i ()) ∧
    (lmGateIdx i.val = true → ExactBehaviorEq (mkTadDualBundle M L hM hL).lmRel tb i ()) := by
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · exact (mkTadDualBundle M L hM hL).mrSim.exactBehaviorEq_of_reverseTotal
      ((mrSideOf none M).reverseTotal tadModel
        (Bool.and_eq_true _ _ ▸ mrSide_check .unified M hM).1)
      (show mrGateIdx i.val && true = true by rw [hg]; rfl)
  · exact (mkTadDualBundle M L hM hL).lmSim.exactBehaviorEq_of_reverseTotal
      ((lmSideOf none L).reverseTotal tadModel
        (Bool.and_eq_true _ _ ▸ lmSide_check .unified L hL).1)
      (show lmGateIdx i.val && true = true by rw [hg]; rfl)

/-- The bundle builders are non-vacuous: the frozen reference authorities
satisfy both certificates, so `mkTadDualBundle` is inhabited. -/
def tadFrozenBundle : TadBundle :=
  mkTadDualBundle frozenMrAuthority frozenLmAuthority frozenMrAuthority_check
    frozenLmAuthority_check

/-- Capstone: the frozen interface is internally consistent and non-vacuous. -/
theorem tad_episode1_interface_capstone :
    tadCaseCount = 116 ∧
    (∀ tb idx, tadCaseCount ≤ idx →
      tadTrustedObserve tb idx = .unsupported ∧ tadTrustedV08Observe tb idx = .unsupported) ∧
    tadCodec.TightValidRep ∧
    (TadV06.observe false 63 = .ret (.scalar 255 1) ∧ TadV06.observe true 63 = .ub) ∧
    tadFrozenBundle.mrPositive.p = 57 ∧ tadFrozenBundle.lmFault.kind = .undefined :=
  ⟨rfl, tad_out_of_range, tadCodec_tight,
   ⟨tad_tree_borrows_discriminant_flip.1, tad_tree_borrows_discriminant_flip.2.1⟩, rfl, rfl⟩


/-! ## §7. Constructive axiom, `._unsafe_rec`, import-isolation, and shadow-evaluator audit -/

section AxiomAudit
open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- 1. Strict direct-import boundary.
  for imp in env.header.imports do
    unless imp.module == `Init || imp.module == `Lean || imp.module == `Trusted ||
        imp.module == `Anneal.DualCorrespondenceBundle do
      throwError "import-isolation violation: unexpected direct import {imp.module}"
  -- 2. Zero MiniRust / Miri / LeanMiri / `AdtAndControl` modules, even transitively.
  for modName in env.header.moduleNames do
    if (`MiniRustSpec).isPrefixOf modName || (`Miri).isPrefixOf modName ||
        (`LeanMiriSpec).isPrefixOf modName || modName == `Anneal.Mir.AdtAndControl then
      throwError "import-isolation violation: {modName} must not be imported"
  -- 3. Constructive purity and zero `._unsafe_rec` across EVERY constant of this module.
  let ns := `Anneal.Mir.TypeAssertDiscriminantBundle
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut bad : Array Lean.Name := #[]
  for (c, info) in env.constants.map₂.toList do
    if ns.isPrefixOf c then
      if c.toString.endsWith "_unsafe_rec" then
        throwError "{c} is an `_unsafe_rec` auxiliary (non-structural recursion)"
      for a in ← liftCoreM <| Lean.collectAxioms c do
        if a == ``sorryAx then throwError "{c} depends on sorryAx"
        if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
          throwError "{c} depends on forbidden axiom {a}"
        unless a == ``propext || a == ``Quot.sound do
          bad := bad.push c
      checked := checked + 1
      if !c.isInternal then
        if let .thmInfo _ := info then
          theorems := theorems + 1
  if !bad.isEmpty then
    throwError "constructive audit failure (axioms beyond [propext, Quot.sound]): {bad}"
  if checked < 300 then
    throwError "constructive audit vacuous: only {checked} constants checked"
  if theorems < 30 then
    throwError "axiom audit vacuous: only {theorems} theorems seen"
  -- Auditor self-tests: `Classical.em`, `sorryAx`, and `Lean.ofReduceBool` are caught.
  if (← liftCoreM <| Lean.collectAxioms ``Classical.em).all
      (fun a => a == ``propext || a == ``Quot.sound) then
    throwError "constructive audit self-test failed: Classical.em not caught"
  if (← liftCoreM <| Lean.collectAxioms ``sorryAx).all
      (fun a => a == ``propext || a == ``Quot.sound) then
    throwError "axiom audit self-test failed: sorryAx not caught"
  if (← liftCoreM <| Lean.collectAxioms ``Lean.ofReduceBool).all
      (fun a => a == ``propext || a == ``Quot.sound) then
    throwError "axiom audit self-test failed: Lean.ofReduceBool not caught"
  -- 4. The new trusted evaluators are structurally recursive (never compiled through
  --    `WellFounded.fix`) and constructive.
  for c in [``Trusted.Rustc.V2026_06_01.MirSemantics.laxRejectsValidityFillLayout,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.strictAcceptsValidityFillLayout,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.laxRejectsValidityFillAux,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.strictAcceptsValidityFillAux,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.rawPtrPointeeZeroValidAux,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.intrinsicTailIsDyn,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.intrinsicLayoutInhabited?,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyNeedsDrop?,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsMonomorphic,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.discriminantVariantInhabited?,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.readProjectedValueRaw,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.finishDirectDiscriminantTag,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.globalRelocationsOverlap,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.evalMultiVariantDiscriminantValue,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.checkDiscriminantRefPtr,
      ``Trusted.Rustc.V2026_06_01.MirSemantics.evalDiscriminantValueCall,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.laxRejectsValidityFillLayout,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.strictAcceptsValidityFillLayout,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.laxRejectsValidityFillAux,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.strictAcceptsValidityFillAux,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.rawPtrPointeeZeroValidAux,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.intrinsicTailIsDyn,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.intrinsicLayoutInhabited?,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyNeedsDrop?,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsMonomorphic,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.discriminantVariantInhabited?,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.readProjectedValueRaw,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.finishDirectDiscriminantTag,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.globalRelocationsOverlap,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.evalMultiVariantDiscriminantValue,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.checkDiscriminantRefPtr,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.evalDiscriminantValueCall,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.evalNullaryOp,
      ``Trusted.Rustc.V2026_08_01.MirSemantics.resolveOffsetOfPath] do
    let some ci := env.find? c | throwError "missing trusted evaluator {c}"
    let some v := ci.value? | throwError "trusted evaluator {c} has no definitional value"
    if v.getUsedConstants.contains ``WellFounded.fix then
      throwError "trusted evaluator {c} is defined by well-founded recursion"
    for a in ← liftCoreM <| Lean.collectAxioms c do
      unless a == ``propext || a == ``Quot.sound do
        throwError "trusted evaluator {c} depends on {a}"
  -- 5. Zero shadow evaluators: the observers and bundle builders reach the REAL interpreters.
  let reachFrom (root : Lean.Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo : Array Lean.Name := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for d in ci.getUsedConstantsAsSet do
          if !seen.contains d then todo := todo.push d
    return seen
  let reqs : List (Lean.Name × List Lean.Name) :=
    [ (ns ++ `tadTrustedObserve,
        [ `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
          `Trusted.Rustc.V2026_06_01.MirSemantics.evalDiscriminantValueCall,
          `Trusted.Rustc.V2026_06_01.MirSemantics.evalTypeAssertDiscriminantIntrinsic?,
          `Trusted.Rustc.V2026_06_01.MirSemantics.evalStatefulOrAbortingIntrinsic?,
          `Trusted.Rustc.V2026_06_01.MirSemantics.evalDivergingRustIntrinsic? ]),
      (ns ++ `tadTrustedV08Observe,
        [ `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn,
          `Trusted.Rustc.V2026_08_01.MirSemantics.evalDiscriminantValueCall,
          `Trusted.Rustc.V2026_08_01.MirSemantics.evalTypeAssertDiscriminantIntrinsic?,
          `Trusted.Rustc.V2026_08_01.MirSemantics.evalStatefulOrAbortingIntrinsic?,
          `Trusted.Rustc.V2026_08_01.MirSemantics.evalDivergingRustIntrinsic? ]),
      (ns ++ `mkTadDualBundle,
        [ `Anneal.DualCorrespondenceBundle.DualCorrespondenceBundle,
          `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn ]),
      (ns ++ `mkTadDomainBundle,
        [ `Anneal.DualCorrespondenceBundle.DualCorrespondenceBundle,
          `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn ]),
      (ns ++ `tad_v06_v08_lockstep,
        [ `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
          `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn ]),
      (ns ++ `tad_tree_borrows_discriminant_flip,
        [ `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
          `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn ]),
      (ns ++ `tad_validity_lax_strict_exclusive,
        [ `Trusted.Rustc.V2026_06_01.MirSemantics.laxRejectsValidityFill,
          `Trusted.Rustc.V2026_06_01.MirSemantics.strictAcceptsValidityFill,
          `Trusted.Rustc.V2026_08_01.MirSemantics.laxRejectsValidityFill,
          `Trusted.Rustc.V2026_08_01.MirSemantics.strictAcceptsValidityFill ]) ]
  for (root, rs) in reqs do
    let seen := reachFrom root
    for r in rs do
      unless seen.contains r do
        throwError "shadow-evaluator audit: {root} does not reach real {r}"
  -- Self-test: the codec does not reach any interpreter.
  if (reachFrom (ns ++ `tadCodec)).contains `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn then
    throwError "shadow-evaluator self-test failed: tadCodec reaches stepMirFn"

end AxiomAudit


end Anneal.Mir.TypeAssertDiscriminantBundle
