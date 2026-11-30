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
import MiniRustSpec.Interp
import MiniRustSpec.CrossFrameRefAndPanicMR
import MiniRustSpec.WideDstAndMaybeUninitMR
import Anneal.Mir.TypeAssertDiscriminantBundle

/-!
# Episode 2 Shard A — MiniRust Authority for Type-Query, Validity-Assertion, Discriminant,
# Abort, and Float-to-Int Intrinsics (`MiniRustSpec.TypeAssertDiscriminantMR`)

Genuine MiniRust correspondence against unmodified `MiniRustSpec.Interp` (d821c6e3) over BOTH
`BasicMemory<x86_64>` (`Mach`, `tb = false`) and `TreeBorrowsMemory<x86_64>` (`MachTB`, `tb = true`)
across the frozen 116-case (`0..115`) × 2-mode catalog in
`Anneal.Mir.TypeAssertDiscriminantBundle`:

* **Discriminant (`discriminant_value`, 15 MR-gated cells)**: every cell executes a genuine
  MiniRust `Program` through `bootProgramM` / `runToStopM` (`stepM`) evaluating
  `ValueExpr.GetDiscriminant` (`decodeDiscriminantM` + `ConcurrentMemory.load`), covering:
  - `Ordering::Less` (`57` → `255`, 1B), `NonZeroEnum::A` (`59` → `1`, 1B), `Neg16::B` (`60` →
    `300`, 2B), `Option<u32>::Some(7)` (`65` → `1`, 8B),
  - undeclared / out-of-range tags (`61` `Neg16(5)`, `62` `Ordering(2)`, `68` `PresentNever(1)`),
  - tag-only reads with uninitialized payload bytes (`97` `Option<u32>` via `SetDiscriminant`,
    `99` `TagAt4` with non-zero tag offset `4`) vs uninitialized tag with initialized payload (`98`),
  - misaligned (`103`), null (`104`), and stack `[Ordering; 2]` `PtrOffset` in-bounds (`113` → `1`)
    vs one-past-the-end OOB (`114` → UB),
  - the unique **Tree Borrows mode-sensitivity flip on case `63`**: `FnEntry`-protected active
    `&mut Ordering` vs foreign `GetDiscriminant(raw)` returns `255` (`Ordering::Less`) on `Mach`
    and faults with genuine `TreeBorrowsMemory` UB on `MachTB`! Causality is pinned by
    `mrTad_case63_tree_borrows_causality`: exact reason `"Tree Borrows: foreign read of protected
    Unique reference"`, while the one-bit controls (child read; unprotected foreign read) return
    `255` on BOTH `Mach` and `MachTB`.
* **Abort (`abort_immediate` & `core::intrinsics::abort`, 4 MR-gated cells `69..72`)**: genuine
  MiniRust `Terminator.Intrinsic .Abort` (`evalIntrinsicM ... .Abort` → `Stop.abort`) across both
  diverging (`nextBlock = none`) and non-diverging (`nextBlock = some`) call sites.
* **Validity Assertions (`assert_inhabited`, `assert_zero_valid`, `assert_mem_uninitialized_valid`,
  23 MR-gated cells)**: genuine unmodified `Type.decodeM` + `checkValueM` against a booted
  `Machine M` (`Mach` / `MachTB`) over `0x01` (`assert_inhabited`, so uninhabitedness is never
  conflated with zero-invalidity) / `0x00` / uninit fills and uninhabited `Type.Enum`s; accepted
  non-diverging cells complete cleanly via `IntrinsicOp.Exit`, accepted diverging case `29` faults
  via `Terminator.Intrinsic .Assume [true] ... none` (`"return from an intrinsic where caller did
  not specify next block"`), and rejected `assertSplit` cells execute `Terminator.Intrinsic .Abort`.
* **Honest fail-closed boundaries & F16/F18 companions**: honest `.unsupported` on floats, `char`,
  type-introspection queries (`size_of`, `align_of`, `offset_of`, `variant_count`, `needs_drop`),
  non-enum discriminants, `honestUnsupported` cells (`mrTad_ungated_failClosed`, every ungated cell
  in both modes), and all `idx ≥ 116` (`mrTadAuthority_failClosed`); scalar widths are derived from
  the MiniRust result type (`mrTad_scalar_width_from_minirust_type`); dedicated companion
  theorems pin F16's null `fn()` pointer acceptance in `checkValueM`, F16's
  `decodeDiscriminantM`-vs-`Type.decodeM` deferral on `PartialEmpty::B` and niche-out-of-range
  `Option<bool>` byte `3`, F18's `&!`/`Box<!>` safe-pointer-to-uninhabited UB vs `*const !`, and
  exact anti-masking UB reason locks across both `Mach` and `MachTB`.

Strict root isolation: imports ONLY `Lean`, `Trusted`, `MiniRustSpec.*`, and
`Anneal.Mir.TypeAssertDiscriminantBundle` — ZERO `Miri.*` and ZERO `LeanMiriSpec.*` (enforced by
the trailing `run_cmd` audit).
-/

namespace MiniRustSpec.TypeAssertDiscriminantMR

set_option Elab.async false

open MiniRustSpec MiniRustSpec.Gen MiniRustSpec.LibSpecr MiniRustSpec.Interp
open MiniRustSpec.CrossFrameRefAndPanicMR
open MiniRustSpec.WideDstAndMaybeUninitMR
open Anneal.Mir.TypeAssertDiscriminantBundle

/-! ## §0. Observation Domain & Kernel Helper -/

/-- MiniRust-native observation domain for the 116-case TAD catalog. -/
inductive MrTadObs : Type where
  | okScalar (bits : Nat) (width : Nat)
  | okUnit
  | okAbort
  | ub
  | unsupported
  | specPanic
  deriving DecidableEq, Repr

/-- Translate a MiniRust observation into the shared bundle verdict domain. -/
def mrTadToVerdict : MrTadObs → Option TadObs
  | .okScalar b w => some (.returns (.scalar b w))
  | .okUnit => some (.returns .unit)
  | .okAbort => some (.returns .abort)
  | .ub => some .undefinedBehavior
  | .unsupported => some .unsupported
  | .specPanic => none

/-- Close an equality goal via kernel definitional reduction (`Eq.refl`, zero `Lean.ofReduceBool`). -/
local elab "kernel_rfl" : tactic => do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt ← Lean.MVarId.getType' mvarId
  let some (ty, lhs, _) := tgt.eq?
    | Lean.Meta.throwTacticEx `kernel_rfl mvarId "expected equality goal"
  let u ← Lean.Meta.getLevel ty
  mvarId.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) ty lhs)
  Lean.Elab.Tactic.replaceMainGoal []

/-! ## §1. MiniRust Types for TAD Fixtures -/

@[reducible] def tadU8IntTy : IntType := ⟨.Unsigned, ⟨1⟩⟩
@[reducible] def tadI8IntTy : IntType := ⟨.Signed, ⟨1⟩⟩
@[reducible] def tadI16IntTy : IntType := ⟨.Signed, ⟨2⟩⟩
@[reducible] def tadU32IntTy : IntType := ⟨.Unsigned, ⟨4⟩⟩
@[reducible] def tadU64IntTy : IntType := ⟨.Unsigned, ⟨8⟩⟩
@[reducible] def tadIsizeIntTy : IntType := ⟨.Signed, ⟨8⟩⟩

@[reducible] def tadU8Ty : «Type» := .Int tadU8IntTy
@[reducible] def tadI8Ty : «Type» := .Int tadI8IntTy
@[reducible] def tadI16Ty : «Type» := .Int tadI16IntTy
@[reducible] def tadU32Ty : «Type» := .Int tadU32IntTy
@[reducible] def tadU64Ty : «Type» := .Int tadU64IntTy
@[reducible] def tadIsizeTy : «Type» := .Int tadIsizeIntTy

/-- Uninhabited `!`: empty enum with `Discriminator.Invalid`, size `0`, align `1`. -/
def mrNeverTy : «Type» :=
  .Enum ⟨[]⟩ tadU8IntTy .Invalid ⟨0⟩ ⟨1⟩

/-- `(u8, !)`: size `1`, align `1`, field `0 : u8` at offset `0`, field `1 : !` at offset `1`. -/
def mrPairU8NeverTy : «Type» :=
  .Tuple [(⟨0⟩, tadU8Ty), (⟨1⟩, mrNeverTy)] ⟨⟨1⟩, ⟨1⟩, none⟩ none

/-- `struct ZstUninhabited((), !)`: size `0`, align `1`. -/
def mrZstUninhabitedTy : «Type» :=
  .Tuple [(⟨0⟩, unitType), (⟨0⟩, mrNeverTy)] ⟨⟨0⟩, ⟨1⟩, none⟩ none

/-- `#[repr(align(64))] struct Align64Zst;` (size `0`, align `64`). -/
def mrAlign64ZstTy : «Type» :=
  .Tuple [] ⟨⟨0⟩, ⟨64⟩, none⟩ none

/-- `NonZero<u8>`: 1-byte enum whose discriminator accepts `1..=255` and rejects `0`. -/
def mrNonZeroU8Ty : «Type» :=
  let vTy : «Type» := .Tuple [(⟨0⟩, tadU8Ty)] ⟨⟨1⟩, ⟨1⟩, none⟩ none
  .Enum ⟨[(1, ⟨vTy, ⟨[]⟩⟩)]⟩ tadU8IntTy
    (.Branch ⟨0⟩ tadU8IntTy .Invalid ⟨[((1, 256), .Known 1)]⟩)
    ⟨1⟩ ⟨1⟩

/-- `(u32, NonZero<u8>)`: size `8`, align `4`, fields at offsets `0` and `4`. -/
def mrPairU32NonZeroTy : «Type» :=
  .Tuple [(⟨0⟩, tadU32Ty), (⟨4⟩, mrNonZeroU8Ty)] ⟨⟨8⟩, ⟨4⟩, none⟩ none

/-- `MaybeUninit<u32>`: 4-byte union preserving arbitrary/uninit bytes. -/
def mrMaybeUninitU32Ty : «Type» :=
  .Union [(⟨0⟩, unitType), (⟨0⟩, tadU32Ty)] [(⟨0⟩, ⟨4⟩)] ⟨4⟩ ⟨4⟩

/-- `MaybeUninit<u8>`: 1-byte union preserving arbitrary/uninit bytes. -/
def mrMaybeUninitU8Ty : «Type» :=
  .Union [(⟨0⟩, unitType), (⟨0⟩, tadU8Ty)] [(⟨0⟩, ⟨1⟩)] ⟨1⟩ ⟨1⟩

/-- `((), MaybeUninit<u8>)`: size `1`, align `1`. -/
def mrUnitMaybeUninitU8Ty : «Type» :=
  .Tuple [(⟨0⟩, unitType), (⟨0⟩, mrMaybeUninitU8Ty)] ⟨⟨1⟩, ⟨1⟩, none⟩ none

/-- `[MaybeUninit<u8>; 4]`: size `4`, align `1`. -/
def mrArrMaybeUninitU8x4Ty : «Type» :=
  .Array mrMaybeUninitU8Ty 4

@[reducible] def mrAlign64ZstPointee : PointeeInfo :=
  { layout := .Sized ⟨0⟩ ⟨64⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }

@[reducible] def mrNeverPointee : PointeeInfo :=
  { layout := .Sized ⟨0⟩ ⟨1⟩, inhabited := false, unsafe_cells := .Sized [],
    freeze := true, unpin := true }

/-- `&Align64Zst`. -/
def mrRefAlign64ZstTy : «Type» := .Ptr (.Ref .Immutable mrAlign64ZstPointee)

/-- `Box<u32>`. -/
def mrBoxU32Ty : «Type» := .Ptr (.Box u32Pointee)

/-- `&!` (F18 safe pointer to uninhabited pointee). -/
def mrRefNeverTy : «Type» := .Ptr (.Ref .Immutable mrNeverPointee)

/-- `Box<!>` (F18 safe pointer to uninhabited pointee). -/
def mrBoxNeverTy : «Type» := .Ptr (.Box mrNeverPointee)

/-- `core::cmp::Ordering` (`#[repr(i8)]`, `-1 / 0 / 1`). -/
def mrOrderingTy : «Type» :=
  let empty1 : «Type» := .Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none
  .Enum
    ⟨[(-1, ⟨empty1, ⟨[(⟨0⟩, (tadI8IntTy, -1))]⟩⟩),
      (0,  ⟨empty1, ⟨[(⟨0⟩, (tadI8IntTy, 0))]⟩⟩),
      (1,  ⟨empty1, ⟨[(⟨0⟩, (tadI8IntTy, 1))]⟩⟩)]⟩
    tadI8IntTy
    (.Branch ⟨0⟩ tadI8IntTy .Invalid ⟨[((-1, 0), .Known (-1)), ((0, 1), .Known 0), ((1, 2), .Known 1)]⟩)
    ⟨1⟩ ⟨1⟩

@[reducible] def mrOrderingPointee : PointeeInfo :=
  { layout := .Sized ⟨1⟩ ⟨1⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }

@[reducible] def mrMutRefOrderingPtrTy : PtrType := .Ref .Mutable mrOrderingPointee
@[reducible] def mrMutRefOrderingTy : «Type» := .Ptr mrMutRefOrderingPtrTy

/-- `[Ordering; 2]` for cases `113` and `114`. -/
def mrArr2OrderingTy : «Type» := .Array mrOrderingTy 2

/-- `#[repr(u8)] enum NonZeroEnum { A = 1, B = 2 }`. -/
def mrNonZeroEnumTy : «Type» :=
  let empty1 : «Type» := .Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none
  .Enum
    ⟨[(1, ⟨empty1, ⟨[(⟨0⟩, (tadU8IntTy, 1))]⟩⟩),
      (2, ⟨empty1, ⟨[(⟨0⟩, (tadU8IntTy, 2))]⟩⟩)]⟩
    tadU8IntTy
    (.Branch ⟨0⟩ tadU8IntTy .Invalid ⟨[((1, 2), .Known 1), ((2, 3), .Known 2)]⟩)
    ⟨1⟩ ⟨1⟩

/-- `#[repr(i16)] enum Neg16 { A = -2, B = 300 }`. -/
def mrNeg16Ty : «Type» :=
  let empty2 : «Type» := .Tuple [] ⟨⟨2⟩, ⟨2⟩, none⟩ none
  .Enum
    ⟨[(-2,  ⟨empty2, ⟨[(⟨0⟩, (tadI16IntTy, -2))]⟩⟩),
      (300, ⟨empty2, ⟨[(⟨0⟩, (tadI16IntTy, 300))]⟩⟩)]⟩
    tadI16IntTy
    (.Branch ⟨0⟩ tadI16IntTy .Invalid ⟨[((-2, -1), .Known (-2)), ((300, 301), .Known 300)]⟩)
    ⟨2⟩ ⟨2⟩

/-- `Option<u32>` (size `8`, align `4`, direct `u32` tag `0..=1` at offset `0`, payload `u32` at
offset `4`, discriminant type `isize`). -/
def mrOptionU32Ty : «Type» :=
  let noneTy : «Type» := .Tuple [] ⟨⟨8⟩, ⟨4⟩, none⟩ none
  let someTy : «Type» := .Tuple [(⟨4⟩, tadU32Ty)] ⟨⟨8⟩, ⟨4⟩, none⟩ none
  .Enum
    ⟨[(0, ⟨noneTy, ⟨[(⟨0⟩, (tadU32IntTy, 0))]⟩⟩),
      (1, ⟨someTy, ⟨[(⟨0⟩, (tadU32IntTy, 1))]⟩⟩)]⟩
    tadIsizeIntTy
    (.Branch ⟨0⟩ tadU32IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩)
    ⟨8⟩ ⟨4⟩

/-- `enum PresentNever { A(u8), B(u32, !) }` (size `8`, align `4`, tag range `0..=0`). -/
def mrPresentNeverTy : «Type» :=
  let aTy : «Type» := .Tuple [(⟨1⟩, tadU8Ty)] ⟨⟨8⟩, ⟨4⟩, none⟩ none
  .Enum
    ⟨[(0, ⟨aTy, ⟨[(⟨0⟩, (tadU8IntTy, 0))]⟩⟩)]⟩
    tadIsizeIntTy
    (.Branch ⟨0⟩ tadU8IntTy .Invalid ⟨[((0, 1), .Known 0)]⟩)
    ⟨8⟩ ⟨4⟩

/-- Synthetic `TagAt4`: size `8`, align `4`, direct `u32` tag `0..=1` at non-zero byte offset `4`. -/
def mrTagAt4Ty : «Type» :=
  let empty8 : «Type» := .Tuple [] ⟨⟨8⟩, ⟨4⟩, none⟩ none
  .Enum
    ⟨[(0, ⟨empty8, ⟨[(⟨4⟩, (tadU32IntTy, 0))]⟩⟩),
      (1, ⟨empty8, ⟨[(⟨4⟩, (tadU32IntTy, 1))]⟩⟩)]⟩
    tadIsizeIntTy
    (.Branch ⟨4⟩ tadU32IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩)
    ⟨8⟩ ⟨4⟩

/-- `#[repr(C, u8)] enum PartialEmpty { A(u8), B(!) }` (F16 companion): discriminator admits
tag `0` and tag `1`, while variant `1` holds `!` (deferred to `Type.decodeM`). -/
def mrPartialEmptyTy : «Type» :=
  let aTy : «Type» := .Tuple [(⟨1⟩, tadU8Ty)] ⟨⟨2⟩, ⟨1⟩, none⟩ none
  let bTy : «Type» := .Tuple [(⟨1⟩, mrNeverTy)] ⟨⟨2⟩, ⟨1⟩, none⟩ none
  .Enum
    ⟨[(0, ⟨aTy, ⟨[(⟨0⟩, (tadU8IntTy, 0))]⟩⟩),
      (1, ⟨bTy, ⟨[(⟨0⟩, (tadU8IntTy, 1))]⟩⟩)]⟩
    tadU8IntTy
    (.Branch ⟨0⟩ tadU8IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩)
    ⟨2⟩ ⟨1⟩

/-- Niche-encoded `Option<bool>` (F16 companion): tag `2` is `None`; all other byte values fall
back in the discriminator to `Some(bool)` where `Type.decodeM .Bool` rejects bytes `≥ 3`. -/
def mrOptionBoolNicheTy : «Type» :=
  let noneTy : «Type» := .Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none
  let someTy : «Type» := .Tuple [(⟨0⟩, .Bool)] ⟨⟨1⟩, ⟨1⟩, none⟩ none
  .Enum
    ⟨[(0, ⟨noneTy, ⟨[(⟨0⟩, (tadU8IntTy, 2))]⟩⟩),
      (1, ⟨someTy, ⟨[]⟩⟩)]⟩
    tadIsizeIntTy
    (.Branch ⟨0⟩ tadU8IntTy (.Known 1) ⟨[((2, 3), .Known 0)]⟩)
    ⟨1⟩ ⟨1⟩

/-! ## §2. MiniRust Execution Harness (`Mach` & `MachTB`) -/

@[reducible] def tadLoc (n : Nat) : PlaceExpr := .Local (locId n)
@[reducible] def tadLd (n : Nat) : ValueExpr := .Load (tadLoc n)
@[reducible] def tadCU8 (n : Int) : ValueExpr := .Constant (.Int n) tadU8Ty
@[reducible] def tadCI8 (n : Int) : ValueExpr := .Constant (.Int n) tadI8Ty
@[reducible] def tadCI16 (n : Int) : ValueExpr := .Constant (.Int n) tadI16Ty
@[reducible] def tadCU32 (n : Int) : ValueExpr := .Constant (.Int n) tadU32Ty
@[reducible] def tadCU64 (n : Int) : ValueExpr := .Constant (.Int n) tadU64Ty
@[reducible] def tadCIsize (n : Int) : ValueExpr := .Constant (.Int n) tadIsizeTy

/-- Normalize a MiniRust signed/unsigned integer result of width `w` bytes into canonical unsigned
`w`-byte bit pattern (`bits < 2 ^ (8 * w)`). -/
def tadNormalizeBits (i : Int) (w : Nat) : Nat :=
  (i % ((2 : Int) ^ (8 * w))).toNat

/-- MiniRust program scaffold storing outcome tag in local `1` (`0 = unit`, `1 = scalar`),
value in local `2`, width in local `3`, unit dummy in local `4`, with `ret = locId 0 : u32Ty`
(matching `bootProgramM`'s root `u32Ty` return ABI), terminating cleanly via `IntrinsicOp.Exit`. -/
def tadMain (valTy : «Type») (extraLocals : List «Type») (stmts : List Statement) : Function :=
  let baseLocs : List (LocalName × «Type») :=
    [(locId 0, u32Ty), (locId 1, tadU64Ty), (locId 2, valTy), (locId 3, tadU64Ty), (locId 4, unitType)]
  let extras : List (LocalName × «Type») :=
    (List.range extraLocals.length).zipWith (fun i ty => (locId (5 + i), ty)) extraLocals
  let liveStmts : List Statement :=
    [1, 2, 3, 4].map (fun i => .StorageLive (locId i)) ++
    (List.range extraLocals.length).map (fun i => .StorageLive (locId (5 + i)))
  mkFn (baseLocs ++ extras) [] (locId 0)
    [(bbId 0, ⟨liveStmts ++ stmts,
      .Intrinsic .Exit [] (tadLoc 4) none, .Regular⟩)]

def tadProg (valTy : «Type») (extraLocals : List «Type») (stmts : List Statement) : Program :=
  mkProg [(fnId 0, tadMain valTy extraLocals stmts)]

/-- Finish a MiniRust program with a scalar result `(valExpr, widthBytes)`. -/
def tadFinishScalar (valExpr : ValueExpr) (widthBytes : Nat) : List Statement :=
  [.Assign (tadLoc 1) (tadCU64 1),
   .Assign (tadLoc 2) valExpr,
   .Assign (tadLoc 3) (tadCU64 widthBytes)]

/-- Minimal program returning `()` cleanly via `IntrinsicOp.Exit`. -/
def mrUnitReturnProg : Program :=
  tadProg tadU64Ty []
    [.Assign (tadLoc 1) (tadCU64 0),
     .Assign (tadLoc 2) (tadCU64 0),
     .Assign (tadLoc 3) (tadCU64 0)]

/-- Diverging abort program (`Terminator.Intrinsic .Abort [] _ none`). -/
def mrAbortDivProg : Program :=
  let main := mkFn [(locId 0, u32Ty), (locId 1, unitType)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 1)], .Intrinsic .Abort [] (tadLoc 1) none, .Regular⟩)]
  mkProg [(fnId 0, main)]

/-- Non-diverging abort program (`Terminator.Intrinsic .Abort [] _ (some bb1)`). -/
def mrAbortRetProg : Program :=
  let main := mkFn [(locId 0, u32Ty), (locId 1, unitType)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 1)], .Intrinsic .Abort [] (tadLoc 1) (some (bbId 1)), .Regular⟩),
     (bbId 1, ⟨[], .Intrinsic .Exit [] (tadLoc 1) none, .Regular⟩)]
  mkProg [(fnId 0, main)]

/-- Diverging passing intrinsic program (Case `29`): `Assume(true)` succeeds and attempts to return
with `nextBlock = none`, triggering unmodified MiniRust UB
`"return from an intrinsic where caller did not specify next block"`. -/
def mrDivergingPassProg : Program :=
  let main := mkFn [(locId 0, u32Ty), (locId 1, unitType)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 1)],
      .Intrinsic .Assume [.Constant (.Bool true) .Bool] (tadLoc 1) none, .Regular⟩)]
  mkProg [(fnId 0, main)]

/-! ### Discriminant MiniRust Programs (`57, 59..63, 65, 68, 97..99, 103, 104, 113, 114`) -/

/-- Case `57`: `discriminant_value(&Ordering::Less) = -1i8 (255, 1B)`. -/
def mrProg57 : Program :=
  tadProg tadI8Ty [mrOrderingTy, rawThinTy]
    ([.Assign (tadLoc 5) (.Variant (-1) (.Tuple [] (.Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none)) mrOrderingTy),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrOrderingTy)) 1)

/-- Case `59`: `discriminant_value(&NonZeroEnum::A) = 1u8 (1, 1B)`. -/
def mrProg59 : Program :=
  tadProg tadU8Ty [mrNonZeroEnumTy, rawThinTy]
    ([.Assign (tadLoc 5) (.Variant 1 (.Tuple [] (.Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none)) mrNonZeroEnumTy),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrNonZeroEnumTy)) 1)

/-- Case `60`: `discriminant_value(&Neg16::B) = 300i16 (300, 2B)`. -/
def mrProg60 : Program :=
  tadProg tadI16Ty [mrNeg16Ty, rawThinTy]
    ([.Assign (tadLoc 5) (.Variant 300 (.Tuple [] (.Tuple [] ⟨⟨2⟩, ⟨2⟩, none⟩ none)) mrNeg16Ty),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrNeg16Ty)) 2)

/-- Case `61`: undeclared in-range `Neg16` tag `5` is UB (`GetDiscriminant` → `Invalid`). -/
def mrProg61 : Program :=
  tadProg tadI16Ty [tadI16Ty, rawThinTy]
    ([.Assign (tadLoc 5) (tadCI16 5),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrNeg16Ty)) 2)

/-- Case `62`: `Ordering` tag `2` (outside `255..=1`) is UB (`GetDiscriminant` → `Invalid`). -/
def mrProg62 : Program :=
  tadProg tadI8Ty [tadU8Ty, rawThinTy]
    ([.Assign (tadLoc 5) (tadCU8 2),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrOrderingTy)) 1)

/-- Case `63` (Tree Borrows mode-sensitivity flip):
`callee(r: &mut Ordering, raw: *mut Ordering) -> i8` executes `.Validate r true` (`FnEntry`
protector), writes `*r = Ordering::Less (-1)` (activating `r`), then evaluates
`GetDiscriminant (*raw)` (foreign read through parent raw pointer).
- On `Mach` (`BasicMemory`): returns `-1i8` (`255`, 1B).
- On `MachTB` (`TreeBorrowsMemory`): faults with real Tree Borrows protector-violation UB! -/
def mrProg63 : Program :=
  let empty1 : «Type» := .Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none
  let lessVal : ValueExpr := .Variant (-1) (.Tuple [] empty1) mrOrderingTy
  let callee := mkFn
    [(locId 0, tadI8Ty), (locId 1, mrMutRefOrderingTy), (locId 2, rawThinTy)]
    [locId 1, locId 2] (locId 0)
    [(bbId 0, ⟨[.Validate (tadLoc 1) true,
        .Assign (.Deref (tadLd 1) mrOrderingTy) lessVal,
        .Assign (tadLoc 0) (.GetDiscriminant (.Deref (tadLd 2) mrOrderingTy))],
      .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, tadU64Ty), (locId 2, tadI8Ty), (locId 3, tadU64Ty), (locId 4, unitType),
     (locId 5, mrOrderingTy), (locId 6, rawThinTy), (locId 7, mrMutRefOrderingTy), (locId 8, tadI8Ty)]
    [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 1), .StorageLive (locId 2), .StorageLive (locId 3),
        .StorageLive (locId 4), .StorageLive (locId 5), .StorageLive (locId 6),
        .StorageLive (locId 7), .StorageLive (locId 8),
        .Assign (tadLoc 5) lessVal,
        .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None)),
        .Assign (tadLoc 7) (.AddrOf (.Deref (tadLd 6) mrOrderingTy) mrMutRefOrderingPtrTy)],
      .Call (cFn 1) .Rust [.ByValue (tadLd 7), .ByValue (tadLd 6)] (tadLoc 8) (some (bbId 1)) none,
      .Regular⟩),
     (bbId 1, ⟨tadFinishScalar (tadLd 8) 1, .Intrinsic .Exit [] (tadLoc 4) none, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, callee)]

/-- Case `65`: `discriminant_value(&Option<u32>::Some(7)) = 1isize (1, 8B)`. -/
def mrProg65 : Program :=
  let someTy : «Type» := .Tuple [(⟨4⟩, tadU32Ty)] ⟨⟨8⟩, ⟨4⟩, none⟩ none
  tadProg tadIsizeTy [mrOptionU32Ty, rawThinTy]
    ([.Assign (tadLoc 5) (.Variant 1 (.Tuple [tadCU32 7] someTy) mrOptionU32Ty),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrOptionU32Ty)) 8)

/-- Case `68`: `PresentNever::B` tag `1` outside `0..=0` is UB. -/
def mrProg68 : Program :=
  let raw8Ty : «Type» := .Tuple [(⟨0⟩, tadU8Ty), (⟨4⟩, tadU32Ty)] ⟨⟨8⟩, ⟨4⟩, none⟩ none
  tadProg tadIsizeTy [raw8Ty, rawThinTy]
    ([.Assign (tadLoc 5) (.Tuple [tadCU8 1, tadCU32 7] raw8Ty),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrPresentNeverTy)) 8)

/-- Case `97`: `Option<u32>::Some(<uninit>)` writes ONLY the tag via `SetDiscriminant`, leaving
payload bytes `[4..8)` completely uninitialized; `GetDiscriminant` reads ONLY `[0..4)` → `1` (8B). -/
def mrProg97 : Program :=
  tadProg tadIsizeTy [mrOptionU32Ty, rawThinTy]
    ([.SetDiscriminant (tadLoc 5) 1,
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrOptionU32Ty)) 8)

/-- Case `98`: `Option<u32>` with uninitialized tag `[0..4)` and initialized payload `7u32` at
`[4..8)` is UB (`decodeDiscriminantM` reads `.Uninit` tag bytes). -/
def mrProg98 : Program :=
  tadProg tadIsizeTy [mrOptionU32Ty, rawThinTy]
    ([.Assign (.Field (.Downcast (tadLoc 5) 1) 0) (tadCU32 7),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrOptionU32Ty)) 8)

/-- Case `99`: `TagAt4` with uninitialized `[0..4)` and tag `1` at non-zero byte offset `[4..8)`
(written via `SetDiscriminant`) returns `1` (8B). -/
def mrProg99 : Program :=
  tadProg tadIsizeTy [mrTagAt4Ty, rawThinTy]
    ([.SetDiscriminant (tadLoc 5) 1,
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrTagAt4Ty)) 8)

/-- Case `103`: misaligned pointer (`offset = 1`) to `Option<u32>` (`align = 4`) is UB. -/
def mrProg103 : Program :=
  let buf12Ty : «Type» := .Array tadU32Ty 3
  tadProg tadIsizeTy [buf12Ty, rawThinTy, rawThinTy]
    ([.Assign (tadLoc 5) (.Tuple [tadCU32 0, tadCU32 0, tadCU32 0] buf12Ty),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None)),
      .Assign (tadLoc 7) (.BinOp (.PtrOffset false) (tadLd 6) (tadCIsize 1))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 7) mrOptionU32Ty)) 8)

/-- Case `104`: null pointer to multi-variant `Ordering` is UB. -/
def mrProg104 : Program :=
  tadProg tadI8Ty [rawThinTy]
    ([.Assign (tadLoc 5) (.Constant (.PointerWithoutProvenance 0) rawThinTy)] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 5) mrOrderingTy)) 1)

/-- Case `113`: stack `[Ordering; 2]` (`[Less (-1), Greater (1)]`) indexed via `PtrOffset(_, 1)`
returns element `1`'s discriminant (`Ordering::Greater = 1`, 1B). -/
def mrProg113 : Program :=
  let empty1 : «Type» := .Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none
  let vLess : ValueExpr := .Variant (-1) (.Tuple [] empty1) mrOrderingTy
  let vGreater : ValueExpr := .Variant 1 (.Tuple [] empty1) mrOrderingTy
  tadProg tadI8Ty [mrArr2OrderingTy, rawThinTy, rawThinTy]
    ([.Assign (tadLoc 5) (.Tuple [vLess, vGreater] mrArr2OrderingTy),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None)),
      .Assign (tadLoc 7) (.BinOp (.PtrOffset false) (tadLd 6) (tadCIsize 1))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 7) mrOrderingTy)) 1)

/-- Case `114`: stack `[Ordering; 2]` one-past-the-end `PtrOffset(_, 2)` dereferenced by
`GetDiscriminant` is OOB UB. -/
def mrProg114 : Program :=
  let empty1 : «Type» := .Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none
  let vLess : ValueExpr := .Variant (-1) (.Tuple [] empty1) mrOrderingTy
  let vGreater : ValueExpr := .Variant 1 (.Tuple [] empty1) mrOrderingTy
  tadProg tadI8Ty [mrArr2OrderingTy, rawThinTy, rawThinTy]
    ([.Assign (tadLoc 5) (.Tuple [vLess, vGreater] mrArr2OrderingTy),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None)),
      .Assign (tadLoc 7) (.BinOp (.PtrOffset false) (tadLd 6) (tadCIsize 2))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 7) mrOrderingTy)) 1)

/-! ### Generic MiniRust Runner (`Mach` & `MachTB`) and Validity Evaluator -/

def mrObsOfStop : Stop → MrTadObs
  | .abort => .okAbort
  | .ub _ => .ub
  | .specPanic _ => .specPanic
  | _ => .unsupported

def mrReadLocalM {M : Type} [Memory M] [MemoryOps M] (m : Machine M) (loc : Nat) :
    Option (Value M) :=
  match evalPlaceM m (.Local (locId loc)) with
  | .ok ((place, ty), m1) =>
    match placeLoadM m1 place ty with
    | .ok (v, _) => some v
    | .error _ => none
  | .error _ => none

def mrReadIntM {M : Type} [Memory M] [MemoryOps M] (m : Machine M) (loc : Nat) : Option Int :=
  match mrReadLocalM m loc with
  | some (.Int i) => some i
  | _ => none

/-- Byte size of the DECLARED MiniRust type of local `loc`, computed by unmodified
`Type.layout` / `LayoutStrategy.expect_size` (never a harness literal). -/
def mrLocalTySizeM {M : Type} [Memory M] [MemoryOps M] (m : Machine M) (loc : Nat) : Option Nat :=
  match evalPlaceM m (.Local (locId loc)) with
  | .ok ((_, ty), _) =>
    match Type.layout ty >>= fun l => LayoutStrategy.expect_size l "result local sized" with
    | .ok sz => some sz.bytes
    | .error _ => none
  | .error _ => none

/-- Decode the outcome locals. For a unit result (`tag = 0`), locals `2` and `3` must remain `0`.
For a scalar result (`tag = 1`), the reported width is cross-checked against the MiniRust-computed
size of the declared type of the result local `2` (the `discriminant_value` destination type): any
width disagreement or malformed tag returns `.specPanic` (`mrTadToVerdict = none`, NEVER
`.unsupported`), so a broken fixture or fuel exhaustion can never masquerade as an honest
fail-closed `.unsupported` boundary. -/
def mrDecodeObsM {M : Type} [Memory M] [MemoryOps M] (m : Machine M) : MrTadObs :=
  match mrReadIntM m 1 with
  | some 0 =>
    if mrReadIntM m 2 == some 0 && mrReadIntM m 3 == some 0 then .okUnit else .specPanic
  | some 1 =>
    match mrReadIntM m 2, mrReadIntM m 3, mrLocalTySizeM m 2 with
    | some v, some w, some n =>
      if 0 ≤ w ∧ w.toNat = n then .okScalar (tadNormalizeBits v n) n else .specPanic
    | _, _, _ => .specPanic
  | _ => .specPanic

/-- Exact stage recorded by `mrCheckValidityRawM` when evaluating a validity-assertion cell,
pinning whether MiniRust rejected bytes during `Type.decodeM` (`none`), rejected a decoded value
in `checkValueM` with a specific UB string, accepted the value, or hit an unexpected stop. -/
inductive MrValidityStage : Type where
  | decodeRejected
  | checkValueUb (msg : String)
  | accepted
  | otherStop (s : Stop)
  deriving DecidableEq

/-- Unified MiniRust execution result carrying BOTH the observation `obs` and the raw `Stop` /
validity-check stage from the exact same `MiniRustSpec.Interp` execution (preventing fixture drift
between `mrTadObserve` and reason-lock audits by construction). -/
structure MrTadExecResult where
  obs : MrTadObs
  stop? : Option Stop := none
  validityStage? : Option MrValidityStage := none
  deriving DecidableEq

def mrRunRawM {M : Type} [Memory M] [MemoryOps M] (params : Memory.Params M)
    (prog : Program) (fuel : Nat := 120) : MrTadExecResult :=
  match bootProgramM (M := M) params prog with
  | .error s => { obs := mrObsOfStop s, stop? := some s }
  | .ok m0 =>
    match runToStopM fuel m0 with
    | .error (.machineStop, mF) => { obs := mrDecodeObsM mF, stop? := some .machineStop }
    | .error (s, _) => { obs := mrObsOfStop s, stop? := some s }
    | .ok _ => { obs := .specPanic, stop? := none }

def mrRunM {M : Type} [Memory M] [MemoryOps M] (params : Memory.Params M)
    (prog : Program) (fuel : Nat := 120) : MrTadObs :=
  (mrRunRawM (M := M) params prog fuel).obs

def mrRun (tb : Bool) (prog : Program) : MrTadObs :=
  if tb then mrRunM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) prog
  else mrRunM (M := BM) () prog

def mrRawStopM {M : Type} [Memory M] [MemoryOps M] (params : Memory.Params M)
    (prog : Program) (fuel : Nat := 120) : Option Stop :=
  (mrRunRawM (M := M) params prog fuel).stop?

def mrRawStop (tb : Bool) (prog : Program) : Option Stop :=
  if tb then mrRawStopM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) prog
  else mrRawStopM (M := BM) () prog

/-- Byte-fill kind for MiniRust validity-assertion evaluation:
- `.one` (`0x01` non-zero bytes) for `assert_inhabited` (so uninhabitedness is never conflated with
  zero-invalidity);
- `.zero` (`0x00` bytes) for `assert_zero_valid`;
- `.uninit` (`.Uninit` bytes) for `assert_mem_uninitialized_valid`. -/
inductive MrFillKind : Type where
  | one
  | zero
  | uninit
  deriving DecidableEq, Repr

/-- Genuine MiniRust byte-validity check returning the full `MrTadExecResult`: boots `Machine M`
(`Mach` or `MachTB`), fills a byte buffer of `Type.layout ty` size with `0x01`, `0x00`, or
`.Uninit`, runs unmodified `Type.decodeM` and `checkValueM`, records the exact `MrValidityStage`,
and executes the corresponding MiniRust outcome program (`mrUnitReturnProg`, `mrDivergingPassProg`,
`mrAbortRetProg`, or `mrAbortDivProg`). -/
def mrCheckValidityRawM {M : Type} [Memory M] [MemoryOps M] (params : Memory.Params M)
    (ty : «Type») (fill : MrFillKind) (diverging : Bool) : MrTadExecResult :=
  match bootProgramM (M := M) params mrUnitReturnProg with
  | .error s => { obs := mrObsOfStop s, stop? := some s, validityStage? := some (.otherStop s) }
  | .ok m0 =>
    match Type.layout ty >>= fun l => LayoutStrategy.expect_size l "validity type sized" with
    | .error s => { obs := mrObsOfStop s, stop? := some s, validityStage? := some (.otherStop s) }
    | .ok sz =>
      let bytes : List (AbstractByte (Memory.Provenance M)) :=
        match fill with
        | .one => List.replicate sz.bytes (.Init 1 none)
        | .zero => List.replicate sz.bytes (.Init 0 none)
        | .uninit => List.replicate sz.bytes .Uninit
      match Type.decodeM (M := M) ty bytes with
      | .error s => { obs := mrObsOfStop s, stop? := some s, validityStage? := some (.otherStop s) }
      | .ok none =>
        let r := mrRunRawM (M := M) params (if diverging then mrAbortDivProg else mrAbortRetProg)
        { r with validityStage? := some .decodeRejected }
      | .ok (some v) =>
        match checkValueM v ty (some m0) with
        | .ok () =>
          let r :=
            if diverging then mrRunRawM (M := M) params mrDivergingPassProg
            else mrRunRawM (M := M) params mrUnitReturnProg
          { r with validityStage? := some .accepted }
        | .error (.ub msg) =>
          let r := mrRunRawM (M := M) params (if diverging then mrAbortDivProg else mrAbortRetProg)
          { r with validityStage? := some (.checkValueUb msg) }
        | .error s => { obs := mrObsOfStop s, stop? := some s, validityStage? := some (.otherStop s) }

def mrCheckValidityRaw (tb : Bool) (ty : «Type») (fill : MrFillKind) (diverging : Bool) :
    MrTadExecResult :=
  if tb then mrCheckValidityRawM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) ty fill diverging
  else mrCheckValidityRawM (M := BM) () ty fill diverging

def mrCheckValidityM {M : Type} [Memory M] [MemoryOps M] (params : Memory.Params M)
    (ty : «Type») (fill : MrFillKind) (diverging : Bool) : MrTadObs :=
  (mrCheckValidityRawM (M := M) params ty fill diverging).obs

def mrCheckValidity (tb : Bool) (ty : «Type») (fill : MrFillKind) (diverging : Bool) : MrTadObs :=
  (mrCheckValidityRaw tb ty fill diverging).obs

/-- MiniRust validity-query specification for each MR-gated assertion cell (`none` outside). -/
def mrValidityQuery? : Nat → Option («Type» × MrFillKind × Bool)
  | 25 => some (tadU8Ty, .one, false)
  | 26 => some (mrNeverTy, .one, false)
  | 28 => some (mrPairU8NeverTy, .one, true)
  | 29 => some (tadU8Ty, .one, true)
  | 31 => some (mrZstUninhabitedTy, .one, false)
  | 32 => some (tadU32Ty, .zero, false)
  | 33 => some (.Bool, .zero, false)
  | 35 => some (mrNonZeroU8Ty, .zero, false)
  | 36 => some (shrRefU32Ty, .zero, false)
  | 38 => some (mrPairU32NonZeroTy, .zero, false)
  | 41 => some (mrMaybeUninitU32Ty, .zero, false)
  | 42 => some (mrAlign64ZstTy, .zero, false)
  | 43 => some (shrRefU32Ty, .zero, true)
  | 44 => some (rawThinTy, .zero, false)
  | 48 => some (shrRefU32Ty, .uninit, false)
  | 51 => some (mrMaybeUninitU8Ty, .uninit, false)
  | 52 => some (mrUnitMaybeUninitU8Ty, .uninit, false)
  | 53 => some (mrOptionU32Ty, .uninit, false)
  | 54 => some (mrArrMaybeUninitU8x4Ty, .uninit, false)
  | 56 => some (mrRefAlign64ZstTy, .uninit, false)
  | 92 => some (mrPresentNeverTy, .uninit, false)
  | 93 => some (mrTagAt4Ty, .uninit, false)
  | 94 => some (mrBoxU32Ty, .uninit, false)
  | _ => none

/-- MiniRust program for each MR-gated discriminant or abort cell (`none` outside). -/
def mrTadProg? : Nat → Option Program
  | 57 => some mrProg57
  | 59 => some mrProg59
  | 60 => some mrProg60
  | 61 => some mrProg61
  | 62 => some mrProg62
  | 63 => some mrProg63
  | 65 => some mrProg65
  | 68 => some mrProg68
  | 69 => some mrAbortDivProg
  | 70 => some mrAbortRetProg
  | 71 => some mrAbortRetProg
  | 72 => some mrAbortDivProg
  | 97 => some mrProg97
  | 98 => some mrProg98
  | 99 => some mrProg99
  | 103 => some mrProg103
  | 104 => some mrProg104
  | 113 => some mrProg113
  | 114 => some mrProg114
  | _ => none

/-- Unified single-source-of-truth MiniRust execution over unmodified `MiniRustSpec.Interp`
(`Mach` when `tb = false`, `MachTB` when `tb = true`). Both `mrTadObserve` and the reason-lock
audits (`mrUbCellOk`, `mrAssertSplitReasonOk`) project from this exact same execution result,
making fixture drift impossible by construction. -/
def mrTadExec (tb : Bool) (idx : Nat) : MrTadExecResult :=
  match mrValidityQuery? idx with
  | some (ty, fill, diverging) => mrCheckValidityRaw tb ty fill diverging
  | none =>
    match mrTadProg? idx with
    | some p =>
      if tb then mrRunRawM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) p
      else mrRunRawM (M := BM) () p
    | none => { obs := .unsupported, stop? := none, validityStage? := none }

/-- **Real MiniRust observer** over unmodified `MiniRustSpec.Interp` (`Mach` when `tb = false`,
`MachTB` when `tb = true`). Honestly returns `.unsupported` on floats, `char`, type-introspection
queries (`size_of`/`align_of`/`offset_of`/`variant_count`/`needs_drop`), non-enum discriminants,
F16 null `fn()`, F18 `&!`/`Box<!>` layout-inhabitedness, `honestUnsupported` boundaries, and all
out-of-range indices `idx ≥ 116`. -/
def mrTadObserve (tb : Bool) (idx : Nat) : MrTadObs :=
  (mrTadExec tb idx).obs

/-- Real MiniRust authority plugged into `Anneal.Mir.TypeAssertDiscriminantBundle`. -/
def mrTadAuthority : TadMrAuthority where
  Obs := MrTadObs
  observe := mrTadObserve
  toVerdict := mrTadToVerdict

/-! ## §3. Kernel-Checked Correspondence, Mode-Sensitivity, Abort, Fail-Closed, & F16/F18 Theorems -/

private theorem mrTad_chunk0 :
    (allTbModes.all fun tb => (List.range 30).all fun i =>
      !mrGateIdx i || decide (mrTadAuthority.verdict tb i = some (cellOf (tadExpectedV06 tb) i))) = true := by
  kernel_rfl

private theorem mrTad_chunk1 :
    (allTbModes.all fun tb => (List.range 30).all fun k =>
      let i := 30 + k
      !mrGateIdx i || decide (mrTadAuthority.verdict tb i = some (cellOf (tadExpectedV06 tb) i))) = true := by
  kernel_rfl

private theorem mrTad_chunk2 :
    (allTbModes.all fun tb => (List.range 30).all fun k =>
      let i := 60 + k
      !mrGateIdx i || decide (mrTadAuthority.verdict tb i = some (cellOf (tadExpectedV06 tb) i))) = true := by
  kernel_rfl

private theorem mrTad_chunk3 :
    (allTbModes.all fun tb => (List.range 26).all fun k =>
      let i := 90 + k
      !mrGateIdx i || decide (mrTadAuthority.verdict tb i = some (cellOf (tadExpectedV06 tb) i))) = true := by
  kernel_rfl

private theorem list_range_all_split (p : Nat → Bool) (a b : Nat)
    (ha : (List.range a).all p = true)
    (hb : (List.range b).all (fun k => p (a + k)) = true) :
    (List.range (a + b)).all p = true := by
  rw [List.range_add, List.all_append, List.all_map]
  rw [ha]
  simpa [Function.comp] using hb

/-- **Kernel-checked MiniRust gated correspondence table (`mrTableCheckOf`)**: on EVERY MR-gated
cell (`42` cells × `2` modes = `84` cells), genuine `MiniRustSpec.Interp` execution (`Mach` and
`MachTB`) matches the frozen Trusted verdict. -/
theorem mrTadAuthority_tableCheck : mrTableCheckOf mrTadAuthority = true := by
  unfold mrTableCheckOf tadCaseCount allTbModes
  have h0 := List.all_eq_true.mp mrTad_chunk0
  have h1 := List.all_eq_true.mp mrTad_chunk1
  have h2 := List.all_eq_true.mp mrTad_chunk2
  have h3 := List.all_eq_true.mp mrTad_chunk3
  have combine : ∀ tb : Bool,
      ((List.range 116).all fun idx =>
        !mrGateIdx idx || decide (mrTadAuthority.verdict tb idx = some (cellOf (tadExpectedV06 tb) idx))) = true := by
    intro tb
    have hmem : tb ∈ allTbModes := allTbModes_complete tb
    have c0 := h0 tb hmem
    have c1 := h1 tb hmem
    have c2 := h2 tb hmem
    have c3 := h3 tb hmem
    have c01 := list_range_all_split _ 30 30 c0 c1
    have c012 := list_range_all_split _ 60 30 c01 c2
    exact list_range_all_split _ 90 26 c012 c3
  simp [combine false, combine true]

/-- **Fail-closed out-of-range obligation**: `mrTadAuthority` returns `some .unsupported` for
every `idx ≥ tadCaseCount` in both modes. -/
theorem mrTadAuthority_failClosed : TadMrFailClosed mrTadAuthority := by
  intro tb idx hge
  have h1 : mrValidityQuery? idx = none := by
    unfold tadCaseCount at hge; unfold mrValidityQuery?; split <;> first | rfl | omega
  have h2 : mrTadProg? idx = none := by
    unfold tadCaseCount at hge; unfold mrTadProg?; split <;> first | rfl | omega
  change mrTadToVerdict (mrTadObserve tb idx) = some .unsupported
  unfold mrTadObserve mrTadExec
  rw [h1, h2]; rfl

/-- **Honest fail-closed boundary INSIDE the catalog (§3.1)**: on EVERY cell that is not MR-gated
— floats, `char`, all type-introspection queries (`size_of`/`align_of`/`offset_of`/
`variant_count`/`needs_drop`), non-enum discriminants, F16 null `fn()`, F18 `&!`/`Box<!>`,
`trustedOnly` and `honestUnsupported` cells — and in BOTH `Mach` and `MachTB`, the real observer
reports `.unsupported`; MiniRust never asserts an uncertified verdict. -/
theorem mrTad_ungated_failClosed :
    ∀ tb idx, idx < tadCaseCount → mrGateIdx idx = false → mrTadObserve tb idx = .unsupported := by
  have hT : (allTbModes.all fun tb => (List.range tadCaseCount).all fun idx =>
      mrGateIdx idx || decide (mrTadObserve tb idx = .unsupported)) = true := by kernel_rfl
  intro tb idx hi hg
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hT tb (allTbModes_complete tb)) idx
    (List.mem_range.mpr hi)
  rw [hg, Bool.false_or] at h2
  exact of_decide_eq_true h2

/-- **Tree Borrows mode-sensitivity witness on case `63`**:
- `basic` (`Mach`, `tb = false`) returns `Ordering::Less` (`255`, 1B);
- `treeBorrows` (`MachTB`, `tb = true`) faults with genuine `TreeBorrowsMemory` UB! -/
theorem mrTad_mode_sensitivity_case63 :
    mrTadObserve false 63 = .okScalar 255 1 ∧
    mrTadObserve true 63 = .ub ∧
    mrTadAuthority.verdict false 63 = some (.returns (.scalar 255 1)) ∧
    mrTadAuthority.verdict true 63 = some .undefinedBehavior ∧
    mrTadObserve false 63 ≠ mrTadObserve true 63 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | kernel_rfl | decide +kernel

/-- **Exact MiniRust mode-sensitivity `↔`**: across ALL `116` cases, `mrTadObserve false idx ≠
mrTadObserve true idx` holds if and only if `idx = 63`. -/
theorem mrTad_mode_sensitivity_exact :
    ∀ idx, idx < tadCaseCount →
      (mrTadObserve false idx ≠ mrTadObserve true idx ↔ tadCaseModeSensitive idx = true) := by
  have hAll :
      ((List.range 30).all fun i => decide ((mrTadObserve false i ≠ mrTadObserve true i) ↔ tadCaseModeSensitive i = true)) = true ∧
      ((List.range 30).all fun k => let i := 30 + k; decide ((mrTadObserve false i ≠ mrTadObserve true i) ↔ tadCaseModeSensitive i = true)) = true ∧
      ((List.range 30).all fun k => let i := 60 + k; decide ((mrTadObserve false i ≠ mrTadObserve true i) ↔ tadCaseModeSensitive i = true)) = true ∧
      ((List.range 26).all fun k => let i := 90 + k; decide ((mrTadObserve false i ≠ mrTadObserve true i) ↔ tadCaseModeSensitive i = true)) = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl
  have hFull := list_range_all_split _ 90 26
    (list_range_all_split _ 60 30 (list_range_all_split _ 30 30 hAll.1 hAll.2.1) hAll.2.2.1) hAll.2.2.2
  intro idx hi
  exact of_decide_eq_true (List.all_eq_true.mp hFull idx (List.mem_range.mpr hi))

/-- **Three-way abort correspondence** (`69..72`, diverging & non-diverging `abort_immediate` /
`core::intrinsics::abort`) via `mrAbort_threeWay`. -/
theorem mrTad_abort_threeWay (tb : Bool) :
    mrTadAuthority.verdict tb 69 = some (.returns .abort) ∧
    mrTadAuthority.verdict tb 70 = some (.returns .abort) ∧
    mrTadAuthority.verdict tb 71 = some (.returns .abort) ∧
    mrTadAuthority.verdict tb 72 = some (.returns .abort) :=
  mrAbort_threeWay mrTadAuthority mrTadAuthority_tableCheck tb

/-- **Anti-masking MiniRust UB and abort reason locks** on BOTH `Mach` (`tb = false`) and `MachTB`
(`tb = true`): every UB cell faults for the exact expected upstream MiniRust reason, never a
masked/unrelated error or fuel exhaustion! -/
theorem mrTad_ub_and_abort_reason_locks :
    mrRawStop false mrDivergingPassProg = some (.ub "return from an intrinsic where caller did not specify next block") ∧
    mrRawStop true mrDivergingPassProg = some (.ub "return from an intrinsic where caller did not specify next block") ∧
    mrRawStop false mrAbortDivProg = some .abort ∧
    mrRawStop true mrAbortDivProg = some .abort ∧
    mrRawStop false mrAbortRetProg = some .abort ∧
    mrRawStop true mrAbortRetProg = some .abort ∧
    mrRawStop false mrProg61 = some (.ub "ValueExpr::GetDiscriminant encountered invalid discriminant.") ∧
    mrRawStop true mrProg61 = some (.ub "ValueExpr::GetDiscriminant encountered invalid discriminant.") ∧
    mrRawStop false mrProg62 = some (.ub "ValueExpr::GetDiscriminant encountered invalid discriminant.") ∧
    mrRawStop true mrProg62 = some (.ub "ValueExpr::GetDiscriminant encountered invalid discriminant.") ∧
    mrRawStop false mrProg63 = some .machineStop ∧
    mrRawStop true mrProg63 = some (.ub "Tree Borrows: foreign read of protected Unique reference") ∧
    mrRawStop false mrProg68 = some (.ub "ValueExpr::GetDiscriminant encountered invalid discriminant.") ∧
    mrRawStop true mrProg68 = some (.ub "ValueExpr::GetDiscriminant encountered invalid discriminant.") ∧
    mrRawStop false mrProg98 = some (.ub "ValueExpr::GetDiscriminant encountered invalid discriminant.") ∧
    mrRawStop true mrProg98 = some (.ub "ValueExpr::GetDiscriminant encountered invalid discriminant.") ∧
    mrRawStop false mrProg103 = some (.ub "Getting the discriminant of a place based on a misaligned pointer.") ∧
    mrRawStop true mrProg103 = some (.ub "Getting the discriminant of a place based on a misaligned pointer.") ∧
    mrRawStop false mrProg104 = some (.ub "dereferencing pointer without provenance") ∧
    mrRawStop true mrProg104 = some (.ub "dereferencing pointer without provenance") ∧
    mrRawStop false mrProg114 = some (.ub "dereferencing pointer outside the bounds of its allocation") ∧
    mrRawStop true mrProg114 = some (.ub "dereferencing pointer outside the bounds of its allocation") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    kernel_rfl

/-- Case `63` program family: `mrProg63With readThroughChild protect` is `mrProg63` with the final
`GetDiscriminant` reading through the child `r : &mut Ordering` (local `1`) instead of the parent
`raw` (local `2`) when `readThroughChild = true`, and with a plain (non-`FnEntry`) `.Validate`
retag when `protect = false`. Used ONLY as causal controls for the Tree Borrows flip (never by
`mrTadObserve`). -/
def mrProg63With (readThroughChild : Bool) (protect : Bool) : Program :=
  let empty1 : «Type» := .Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none
  let lessVal : ValueExpr := .Variant (-1) (.Tuple [] empty1) mrOrderingTy
  let callee := mkFn
    [(locId 0, tadI8Ty), (locId 1, mrMutRefOrderingTy), (locId 2, rawThinTy)]
    [locId 1, locId 2] (locId 0)
    [(bbId 0, ⟨[.Validate (tadLoc 1) protect,
        .Assign (.Deref (tadLd 1) mrOrderingTy) lessVal,
        .Assign (tadLoc 0)
          (.GetDiscriminant (.Deref (tadLd (if readThroughChild then 1 else 2)) mrOrderingTy))],
      .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, tadU64Ty), (locId 2, tadI8Ty), (locId 3, tadU64Ty), (locId 4, unitType),
     (locId 5, mrOrderingTy), (locId 6, rawThinTy), (locId 7, mrMutRefOrderingTy), (locId 8, tadI8Ty)]
    [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 1), .StorageLive (locId 2), .StorageLive (locId 3),
        .StorageLive (locId 4), .StorageLive (locId 5), .StorageLive (locId 6),
        .StorageLive (locId 7), .StorageLive (locId 8),
        .Assign (tadLoc 5) lessVal,
        .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None)),
        .Assign (tadLoc 7) (.AddrOf (.Deref (tadLd 6) mrOrderingTy) mrMutRefOrderingPtrTy)],
      .Call (cFn 1) .Rust [.ByValue (tadLd 7), .ByValue (tadLd 6)] (tadLoc 8) (some (bbId 1)) none,
      .Regular⟩),
     (bbId 1, ⟨tadFinishScalar (tadLd 8) 1, .Intrinsic .Exit [] (tadLoc 4) none, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, callee)]

/-- The control family is anchored on the real case-`63` program: `mrProg63` IS
`mrProg63With false true` (definitionally), so each control differs from it in exactly one bit. -/
theorem mrProg63With_canonical : mrProg63With false true = mrProg63 := rfl

/-- **Case `63` Tree Borrows causality (anti-fake-out)**: the `MachTB` UB on case `63` is caused
SPECIFICALLY by the foreign read of the `FnEntry`-protected `Unique` (active) child:
1. exact `TreeBorrowsMemory` reason `"Tree Borrows: foreign read of protected Unique reference"`;
2. reading through the child `r` instead (a local access) returns `255` on BOTH `Mach` and `MachTB`;
3. the same foreign read WITHOUT the `FnEntry` protector returns `255` on BOTH `Mach` and `MachTB`.
No `if tb then .ub` shortcut can satisfy (2)/(3) while producing the case-`63` flip. Also pins the
exact MiniRust reasons for the null (`104`) and one-past-the-end (`114`) pointer UB cells. -/
theorem mrTad_case63_tree_borrows_causality :
    mrRawStop true mrProg63 = some (.ub "Tree Borrows: foreign read of protected Unique reference") ∧
    mrRun false (mrProg63With true true) = .okScalar 255 1 ∧
    mrRun true (mrProg63With true true) = .okScalar 255 1 ∧
    mrRun false (mrProg63With false false) = .okScalar 255 1 ∧
    mrRun true (mrProg63With false false) = .okScalar 255 1 ∧
    mrRawStop false mrProg104 = some (.ub "dereferencing pointer without provenance") ∧
    mrRawStop true mrProg104 = some (.ub "dereferencing pointer without provenance") ∧
    mrRawStop false mrProg114 = some (.ub "dereferencing pointer outside the bounds of its allocation") ∧
    mrRawStop true mrProg114 = some (.ub "dereferencing pointer outside the bounds of its allocation") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- Case-`57` width-literal control family (evidence only): `mrProg57WidthControl w` is `mrProg57`
with the width literal stored in local `3` replaced by `w` (`mrProg57WidthControl 1 = mrProg57`). -/
def mrProg57WidthControl (w : Nat) : Program :=
  tadProg tadI8Ty [mrOrderingTy, rawThinTy]
    ([.Assign (tadLoc 5) (.Variant (-1) (.Tuple [] (.Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none)) mrOrderingTy),
      .Assign (tadLoc 6) (.AddrOf (tadLoc 5) (.Raw .None))] ++
     tadFinishScalar (.GetDiscriminant (.Deref (tadLd 6) mrOrderingTy)) w)

theorem mrProg57WidthControl_canonical : mrProg57WidthControl 1 = mrProg57 := rfl

/-- **Scalar widths come from MiniRust types, not harness literals**: the reported width of a
scalar observation is the MiniRust-computed size of the declared result type (`i8` → `1` on case
`57`, `isize` → `8` on case `65`, `i16` → `2` on case `60`), and a fixture whose width literal
disagrees (`2` or `8` instead of `1` on case `57`) fails closed with `.specPanic`
(`mrTadToVerdict = none`, never spoofing `.unsupported`) in BOTH modes. Also pins that fuel
exhaustion (`fuel = 0`) returns `.specPanic` (`none`), never `.unsupported`. -/
theorem mrTad_scalar_width_from_minirust_type :
    mrRun false (mrProg57WidthControl 1) = .okScalar 255 1 ∧
    mrRun true (mrProg57WidthControl 1) = .okScalar 255 1 ∧
    mrRun false (mrProg57WidthControl 2) = .specPanic ∧
    mrRun true (mrProg57WidthControl 2) = .specPanic ∧
    mrRun false (mrProg57WidthControl 8) = .specPanic ∧
    mrRun true (mrProg57WidthControl 8) = .specPanic ∧
    mrTadToVerdict (mrRun true (mrProg57WidthControl 2)) = none ∧
    mrRunM (M := BM) () mrUnitReturnProg 0 = .specPanic ∧
    mrRun false mrProg65 = .okScalar 1 8 ∧
    mrRun false mrProg60 = .okScalar 300 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- Every MR-gated cell whose frozen verdict is UB in some mode (computed, not assumed: see
`mrTad_ub_reason_locks_complete`). -/
def mrUbCells : List Nat := [29, 61, 62, 63, 68, 98, 103, 104, 114]

/-- Exact expected MiniRust UB reason per MR UB cell and mode (`63` basic is NOT UB). -/
def mrUbReasonOk (tb : Bool) (idx : Nat) (s : Option Stop) : Bool :=
  let exact (msg : String) : Bool := match s with | some (.ub m) => m == msg | _ => false
  match idx with
  | 29 => exact "return from an intrinsic where caller did not specify next block"
  | 61 | 62 | 68 | 98 => exact "ValueExpr::GetDiscriminant encountered invalid discriminant."
  | 63 =>
    if tb then exact "Tree Borrows: foreign read of protected Unique reference"
    else match s with | some .machineStop => true | _ => false
  | 103 => exact "Getting the discriminant of a place based on a misaligned pointer."
  | 104 => exact "dereferencing pointer without provenance"
  | 114 => exact "dereferencing pointer outside the bounds of its allocation"
  | _ => false

/-- Per-cell check directly on the SINGLE unified execution `mrTadExec tb idx` (zero bypass on
case `29` — case `29` runs the actual `mrCheckValidityRaw` path and confirms BOTH
`validityStage? = some .accepted` AND the diverging-return UB stop; `mrTadObserve tb idx` is
definitionally `r.obs`). -/
def mrUbCellOk (tb : Bool) (idx : Nat) : Bool :=
  let r := mrTadExec tb idx
  let stageOk := if idx == 29 then r.validityStage? == some .accepted else true
  mrUbReasonOk tb idx r.stop? && stageOk &&
  (match r.stop? with
   | some (.ub _) => r.obs == .ub
   | _ => r.obs != .ub)

/-- **Complete MiniRust UB reason locks (both modes)**: (1) every MR-gated cell whose frozen
verdict is UB in either mode is in `mrUbCells` (no UB cell escapes a reason lock); (2) on every such
cell, in BOTH `Mach` and `MachTB`, the exact same `mrTadExec` run that feeds `mrTadObserve` stops
with the EXACT expected MiniRust reason (including `validityStage? = some .accepted` on case `29`). -/
theorem mrTad_ub_reason_locks_complete :
    (∀ tb idx, idx < tadCaseCount → mrGateIdx idx = true →
      cellOf (tadExpectedV06 tb) idx = .undefinedBehavior → idx ∈ mrUbCells) ∧
    (∀ tb idx, idx ∈ mrUbCells → mrUbCellOk tb idx = true) := by
  have hC : (allTbModes.all fun tb => (List.range tadCaseCount).all fun idx =>
      !(mrGateIdx idx && decide (cellOf (tadExpectedV06 tb) idx = .undefinedBehavior)) ||
        decide (idx ∈ mrUbCells)) = true := by decide +kernel
  have hR : (allTbModes.all fun tb => mrUbCells.all fun idx => mrUbCellOk tb idx) = true := by
    kernel_rfl
  refine ⟨fun tb idx hi hg hu => ?_, fun tb idx hm => ?_⟩
  · have h1 := List.all_eq_true.mp hC tb (allTbModes_complete tb)
    have h2 := List.all_eq_true.mp h1 idx (List.mem_range.mpr hi)
    simp only [hg, hu, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h2
    exact of_decide_eq_true h2
  · exact List.all_eq_true.mp (List.all_eq_true.mp hR tb (allTbModes_complete tb)) idx hm

/-- Per-cell exact MiniRust rejection-stage lock for EVERY `assertSplit` cell (`26, 28, 31, 35, 36,
38, 43, 48, 53, 56, 92, 93, 94`):
- `26, 28, 31, 35, 38, 48, 53, 56, 92, 93, 94`: unmodified `Type.decodeM` returns `.ok none`
  (`validityStage? = some .decodeRejected`);
- `36, 43` (`&u32` zero fill): `Type.decodeM` decodes the 8 zero bytes and unmodified `checkValueM`
  rejects with the EXACT UB `"Value::Ptr: null safe pointer"` (zero wildcard `.ub _` masking!),
AND in every case MiniRust executes `Terminator.Intrinsic .Abort` (`stop? = some .abort`,
`obs = .okAbort`). -/
def mrAssertSplitReasonOk (tb : Bool) (idx : Nat) : Bool :=
  let r := mrTadExec tb idx
  let expectedStage : Option MrValidityStage :=
    match idx with
    | 26 | 28 | 31 | 35 | 38 | 48 | 53 | 56 | 92 | 93 | 94 => some .decodeRejected
    | 36 | 43 => some (.checkValueUb "Value::Ptr: null safe pointer")
    | _ => none
  r.obs == .okAbort && r.stop? == some .abort &&
  expectedStage.isSome && r.validityStage? == expectedStage

/-- **Complete MiniRust `assertSplit` exact rejection-stage locks (ALL 13 cells × BOTH modes)**:
every MR-aborting validity assertion aborts for the exact expected `Type.decodeM` or `checkValueM`
reason on the exact same `mrTadExec` path that feeds `mrTadObserve`. -/
theorem mrTad_assertSplit_reason_locks :
    ∀ tb idx, idx < tadCaseCount → tadClassOf idx = .assertSplit →
      mrAssertSplitReasonOk tb idx = true := by
  have hTable :
      (allTbModes.all fun tb => (List.range tadCaseCount).all fun idx =>
        !(tadClassOf idx == .assertSplit) || mrAssertSplitReasonOk tb idx) = true := by
    kernel_rfl
  intro tb idx hi hc
  have h1 := List.all_eq_true.mp hTable tb (allTbModes_complete tb)
  have h2 := List.all_eq_true.mp h1 idx (List.mem_range.mpr hi)
  rw [hc] at h2
  exact h2

/-- **F16 Companion 1 — Null `fn()` pointer difference (`case 37`)**:
In pinned MiniRust `d821c6e3`, `Type.decodeM (.Ptr .FnPtr)` decodes 8 zero bytes to a null function
pointer AND `checkValueM` accepts it (`checkPtrM` constrains only safe pointers `Ref`/`Box`),
whereas `&u32` (`shrRefU32Ty`) and `Box<u32>` (`mrBoxU32Ty`) are rejected with
`"Value::Ptr: null safe pointer"`. Also pins non-vacuity of `mrNonZeroU8Ty` (accepts `1`, rejects `0`). -/
theorem mrTad_f16_null_fnPtr_and_nonZero_companion :
    let zero8 : List (AbstractByte (Memory.Provenance BM)) := List.replicate 8 (.Init 0 none)
    let okBoot := bootProgramM (M := BM) () mrUnitReturnProg
    (match okBoot with
     | .ok m0 =>
       (match Type.decodeM (M := BM) fnPtrTy zero8 with
        | .ok (some v) => checkValueM v fnPtrTy (some m0) = .ok ()
        | _ => False) ∧
       (match Type.decodeM (M := BM) shrRefU32Ty zero8 with
        | .ok (some v) => checkValueM v shrRefU32Ty (some m0) = .error (.ub "Value::Ptr: null safe pointer")
        | _ => False) ∧
       (match Type.decodeM (M := BM) mrBoxU32Ty zero8 with
        | .ok (some v) => checkValueM v mrBoxU32Ty (some m0) = .error (.ub "Value::Ptr: null safe pointer")
        | _ => False)
     | .error _ => False) ∧
    (Type.decodeM (M := BM) mrNonZeroU8Ty [.Init 0 none] = .ok none) ∧
    (match Type.decodeM (M := BM) mrNonZeroU8Ty [.Init 1 none] with
     | .ok (some v) => checkValueM v mrNonZeroU8Ty none = .ok ()
     | _ => False) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> kernel_rfl

/-- **F16 Companion 2 — `decodeDiscriminantM` vs `Type.decodeM` deferral**:
1. On `#[repr(C, u8)] PartialEmpty { A(u8), B(!) }` with bytes `[1, 0]` (tag `1` selecting
   uninhabited variant `B(!)`): `decodeDiscriminantM` returns `some 1`, while `Type.decodeM`
   returns `none` (rejecting the `!` payload);
2. On niche-encoded `Option<bool>` with byte `[3]` (out-of-range niche tag): `decodeDiscriminantM`
   falls back to `some 1` (`Some`), while `Type.decodeM` returns `none` (rejecting byte `3` as
   `bool`);
3. Non-vacuity: valid `PartialEmpty::A(7)` (`[0, 7]`) and `Option<bool>::Some(true)` (`[1]`) /
   `None` (`[2]`) decode cleanly in `Type.decodeM`. -/
theorem mrTad_f16_decodeDiscriminant_vs_typeDecode_companion :
    let accOf := fun (bs : List (AbstractByte (Memory.Provenance BM))) =>
      fun (_ : Unit) (off : Offset) (sz : Size) => do
        let sub ← subsliceWithLength bs off.bytes sz.bytes
        pure (sub, ())
    let peDiscr : Discriminator :=
      .Branch ⟨0⟩ tadU8IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩
    let optBoolDiscr : Discriminator :=
      .Branch ⟨0⟩ tadU8IntTy (.Known 1) ⟨[((2, 3), .Known 0)]⟩
    let peBad : List (AbstractByte (Memory.Provenance BM)) := [.Init 1 none, .Init 0 none]
    let peGood : List (AbstractByte (Memory.Provenance BM)) := [.Init 0 none, .Init 7 none]
    let obBad : List (AbstractByte (Memory.Provenance BM)) := [.Init 3 none]
    let obNone : List (AbstractByte (Memory.Provenance BM)) := [.Init 2 none]
    let obTrue : List (AbstractByte (Memory.Provenance BM)) := [.Init 1 none]
    decodeDiscriminantM (M := BM) (accOf peBad) peDiscr () = .ok (some 1, ()) ∧
    Type.decodeM (M := BM) mrPartialEmptyTy peBad = .ok none ∧
    (match Type.decodeM (M := BM) mrPartialEmptyTy peGood with | .ok (some _) => true | _ => false) = true ∧
    decodeDiscriminantM (M := BM) (accOf obBad) optBoolDiscr () = .ok (some 1, ()) ∧
    Type.decodeM (M := BM) mrOptionBoolNicheTy obBad = .ok none ∧
    (match Type.decodeM (M := BM) mrOptionBoolNicheTy obNone with | .ok (some _) => true | _ => false) = true ∧
    (match Type.decodeM (M := BM) mrOptionBoolNicheTy obTrue with | .ok (some _) => true | _ => false) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **F18 Companion — `&!` and `Box<!>` safe-pointer-to-uninhabited UB vs `*const !`** (BOTH
`BasicMemory` `BM` and `TreeBorrowsMemory` `TBM`): even at non-null aligned address `1`, MiniRust
`checkValueM` rejects `&!` and `Box<!>` with `"Value::Ptr: safe pointer to uninhabited type"`,
while `*const !` (`rawThinTy`) is accepted. -/
theorem mrTad_f18_ref_and_box_never_companion :
    let nonNullBM : Value BM := .Ptr (ThinPointer.widen { addr := 1, provenance := none } none)
    let nonNullTBM : Value TBM := .Ptr (ThinPointer.widen { addr := 1, provenance := none } none)
    checkValueM nonNullBM mrRefNeverTy none = .error (.ub "Value::Ptr: safe pointer to uninhabited type") ∧
    checkValueM nonNullBM mrBoxNeverTy none = .error (.ub "Value::Ptr: safe pointer to uninhabited type") ∧
    checkValueM nonNullBM rawThinTy none = .ok () ∧
    checkValueM nonNullTBM mrRefNeverTy none = .error (.ub "Value::Ptr: safe pointer to uninhabited type") ∧
    checkValueM nonNullTBM mrBoxNeverTy none = .error (.ub "Value::Ptr: safe pointer to uninhabited type") ∧
    checkValueM nonNullTBM rawThinTy none = .ok () := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **Universal MiniRust uninhabitedness for `mrNeverTy` (`!`, case `26`)**: for EVERY byte
sequence `bs` (not merely `[0x00]` or `[0x01]`), unmodified `Type.decodeM mrNeverTy bs` NEVER
produces `.ok (some v)` in any memory model `M` (`BM` or `TBM`). -/
theorem mrNeverTy_decode_universal {M : Type} [Memory M] [MemoryOps M]
    (bs : List (AbstractByte (Memory.Provenance M))) (v : Value M) :
    Type.decodeM (M := M) mrNeverTy bs ≠ .ok (some v) := by
  intro h
  cases bs with
  | nil => cases h
  | cons b rest =>
    simp [Type.decodeM, mrNeverTy, specPanic] at h

/-- **Universal MiniRust uninhabitedness for `mrPairU8NeverTy` (`(u8, !)`, case `28`)**: for EVERY
byte sequence `bs`, unmodified `Type.decodeM mrPairU8NeverTy bs` NEVER produces `.ok (some v)`. -/
theorem mrPairU8NeverTy_decode_universal {M : Type} [Memory M] [MemoryOps M]
    (bs : List (AbstractByte (Memory.Provenance M))) (v : Value M) :
    Type.decodeM (M := M) mrPairU8NeverTy bs ≠ .ok (some v) := by
  have hSz : (Size.align_to { bytes := 1 } { bytes := 1 }).bytes = 1 := rfl
  have hAl : IntType.align { signed := .Unsigned, size := { bytes := 1 } } = .ok { bytes := 1 } := rfl
  intro h
  cases bs with
  | nil =>
    simp [Type.decodeM, mrPairU8NeverTy, TupleHeadLayout.head_size_and_align, hSz, specPanic] at h
  | cons b rest =>
    cases rest with
    | cons b2 rest2 =>
      simp [Type.decodeM, mrPairU8NeverTy, TupleHeadLayout.head_size_and_align, hSz, specPanic] at h
    | nil =>
      cases b with
      | Uninit => cases h
      | Init byte prov =>
        simp [Type.decodeM, mrPairU8NeverTy, TupleHeadLayout.head_size_and_align, hSz,
          Type.decodeFieldsM, mrNeverTy, Type.decodeIntM, tadU8Ty, tadU8IntTy,
          subsliceWithLength, Type.layout, hAl, LayoutStrategy.expect_size,
          AbstractByte.dataM, bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure,
          MiniRustSpec.Interp.decodeDiscriminantM] at h

/-- **Universal MiniRust uninhabitedness for `mrZstUninhabitedTy` (`ZstUninhabited`, case `31`)**:
for EVERY byte sequence `bs`, unmodified `Type.decodeM mrZstUninhabitedTy bs` NEVER produces
`.ok (some v)`. -/
theorem mrZstUninhabitedTy_decode_universal {M : Type} [Memory M] [MemoryOps M]
    (bs : List (AbstractByte (Memory.Provenance M))) (v : Value M) :
    Type.decodeM (M := M) mrZstUninhabitedTy bs ≠ .ok (some v) := by
  have hSz : (Size.align_to { bytes := 0 } { bytes := 1 }).bytes = 0 := rfl
  intro h
  cases bs with
  | nil => cases h
  | cons b rest =>
    simp [Type.decodeM, mrZstUninhabitedTy, TupleHeadLayout.head_size_and_align, hSz, specPanic] at h

/-- **MiniRust validity non-vacuity across ALL 10 inhabited `assertSplit` layouts** (`35, 36, 38,
43, 48, 53, 56, 92, 93, 94`) in BOTH `Mach` (`tb = false`) and `MachTB` (`tb = true`), plus
universal uninhabitedness across ALL byte sequences for ALL 3 uninhabited types (`26`, `28`, `31`):
1. Every inhabited `assertSplit` layout (`NonZero<u8>`, `(u32, NonZero<u8>)`, `Option<u32>`,
   `PresentNever`, `TagAt4`, `&u32`, `&Align64Zst`, `Box<u32>`) IS accepted by unmodified
   `Type.decodeM` + `checkValueM` under a valid representation in BOTH `Mach` and `MachTB`
   (including a real live stack allocation in `m0` for `&u32` and `Box<u32>`, and aligned `64` for
   `&Align64Zst`);
2. Every uninhabited type (`!`, `(u8, !)`, `ZstUninhabited`) is universally uninhabited across ALL
   byte sequences `bs` in BOTH `BM` and `TBM`. -/
theorem mrTad_validity_uninhabited_and_nonvacuity :
    (∀ (bs : List (AbstractByte (Memory.Provenance BM))) (v : Value BM),
      Type.decodeM (M := BM) mrNeverTy bs ≠ .ok (some v)) ∧
    (∀ (bs : List (AbstractByte (Memory.Provenance BM))) (v : Value BM),
      Type.decodeM (M := BM) mrPairU8NeverTy bs ≠ .ok (some v)) ∧
    (∀ (bs : List (AbstractByte (Memory.Provenance BM))) (v : Value BM),
      Type.decodeM (M := BM) mrZstUninhabitedTy bs ≠ .ok (some v)) ∧
    -- Valid-fill acceptance on EVERY inhabited `assertSplit` byte layout in BOTH modes:
    (∀ tb : Bool,
      mrCheckValidity tb mrNonZeroU8Ty .one false = .okUnit ∧
      mrCheckValidity tb mrPairU32NonZeroTy .one false = .okUnit ∧
      mrCheckValidity tb mrOptionU32Ty .zero false = .okUnit ∧
      mrCheckValidity tb mrPresentNeverTy .zero false = .okUnit ∧
      mrCheckValidity tb mrTagAt4Ty .zero false = .okUnit) ∧
    -- Valid safe pointer acceptance in BOTH `BM` (`Mach`) and `TBM` (`MachTB`):
    checkValueM (M := BM) (.Ptr (ThinPointer.widen { addr := 64, provenance := none } none))
      mrRefAlign64ZstTy none = .ok () ∧
    checkValueM (M := TBM) (.Ptr (ThinPointer.widen { addr := 64, provenance := none } none))
      mrRefAlign64ZstTy none = .ok () ∧
    (match bootProgramM (M := BM) () mrUnitReturnProg with
     | .ok m0 =>
       match evalPlaceM m0 (.Local (locId 0)) with
       | .ok ((place, _), m1) =>
         let livePtr : Value BM := .Ptr place.ptr
         checkValueM livePtr shrRefU32Ty (some m1) = .ok () ∧
         checkValueM livePtr mrBoxU32Ty (some m1) = .ok ()
       | .error _ => False
     | .error _ => False) ∧
    (match bootProgramM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) mrUnitReturnProg with
     | .ok m0 =>
       match evalPlaceM m0 (.Local (locId 0)) with
       | .ok ((place, _), m1) =>
         let livePtr : Value TBM := .Ptr place.ptr
         checkValueM livePtr shrRefU32Ty (some m1) = .ok () ∧
         checkValueM livePtr mrBoxU32Ty (some m1) = .ok ()
       | .error _ => False
     | .error _ => False) := by
  refine ⟨mrNeverTy_decode_universal, mrPairU8NeverTy_decode_universal,
    mrZstUninhabitedTy_decode_universal, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro tb; cases tb <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl
  all_goals kernel_rfl

/-! ## §4. Strict Import-Isolation, Execution-Path Reachability, Anti-Contamination, & Axiom Audit -/

section Audit
open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- 1. Strict import isolation: ZERO `Miri.*` and ZERO `LeanMiriSpec.*`, even transitively.
  for modName in env.header.moduleNames do
    if (`Miri).isPrefixOf modName || (`LeanMiriSpec).isPrefixOf modName then
      throwError "import-isolation violation: {modName} must not be imported by MiniRustSpec.TypeAssertDiscriminantMR"
  -- Direct imports must be strictly within `Init`, `Lean`, `Trusted`, `MiniRustSpec.*`,
  -- and `Anneal.Mir.TypeAssertDiscriminantBundle`.
  for imp in env.header.imports do
    let m := imp.module
    unless m == `Init || m == `Lean || m == `Trusted ||
        (`MiniRustSpec).isPrefixOf m || m == `Anneal.Mir.TypeAssertDiscriminantBundle do
      throwError "import-isolation violation: unexpected direct import {m}"
  let ns := `MiniRustSpec.TypeAssertDiscriminantMR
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
  let mrReach := defReachFrom (ns ++ `mrTadObserve)
  -- Required real MiniRustSpec.Interp engines reached from `mrTadObserve` via definitions only:
  for req in [
      `MiniRustSpec.Interp.stepM,
      `MiniRustSpec.Interp.evalValueM,
      `MiniRustSpec.Interp.evalTerminatorM,
      `MiniRustSpec.Interp.evalIntrinsicM,
      `MiniRustSpec.Interp.decodeDiscriminantM,
      `MiniRustSpec.Interp.Type.layout,
      `MiniRustSpec.Interp.Type.decodeM,
      `MiniRustSpec.Interp.checkValueM,
      `MiniRustSpec.Interp.checkPtrM,
      `MiniRustSpec.Interp.TBM,
      `MiniRustSpec.Interp.BM,
      `MiniRustSpec.CrossFrameRefAndPanicMR.bootProgramM,
      `MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM] do
    unless mrReach.contains req do
      throwError "execution-path reachability failure: mrTadObserve does not reach {req}"
  -- 3. Anti-contamination: `mrTadObserve` MUST NOT reference `tadExpectedV06*`,
  --    `tadTrustedObserve`, `tadClassOf`, `Trusted.Rustc.*`, `Miri.*`, or `LeanMiriSpec.*`!
  for forbidden in [
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadExpectedV06,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadExpectedV06Basic,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadExpectedV06Tb,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadTrustedObserve,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadTrustedV08Observe,
      `Anneal.Mir.TypeAssertDiscriminantBundle.tadClassOf,
      `Anneal.Mir.TypeAssertDiscriminantBundle.mrGateIdx,
      `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
      `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn,
      -- Causal controls and reason-lock predicates are evidence only and must never feed the observer.
      ns ++ `mrProg63With, ns ++ `mrProg57WidthControl, ns ++ `mrUbReasonOk, ns ++ `mrUbCellOk,
      ns ++ `mrUbCells, ns ++ `mrAssertSplitReasonOk] do
    if mrReach.contains forbidden then
      throwError "anti-contamination violation: mrTadObserve references forbidden {forbidden}"
  -- Every TAD fixture program and unified execution core on the observation path must be reached (all 19, no silent bypass).
  for req in [ns ++ `mrProg57, ns ++ `mrProg59, ns ++ `mrProg60, ns ++ `mrProg61,
      ns ++ `mrProg62, ns ++ `mrProg63, ns ++ `mrProg65, ns ++ `mrProg68,
      ns ++ `mrProg97, ns ++ `mrProg98, ns ++ `mrProg99, ns ++ `mrProg103,
      ns ++ `mrProg104, ns ++ `mrProg113, ns ++ `mrProg114,
      ns ++ `mrAbortDivProg, ns ++ `mrAbortRetProg, ns ++ `mrDivergingPassProg,
      ns ++ `mrUnitReturnProg, ns ++ `mrLocalTySizeM, ns ++ `mrTadExec,
      ns ++ `mrCheckValidityRawM, ns ++ `mrRunRawM] do
    unless mrReach.contains req do
      throwError "execution-path reachability failure: mrTadObserve does not reach {req}"
  -- Walker self-test: `mrTadToVerdict` does NOT reach `stepM`.
  if (defReachFrom (ns ++ `mrTadToVerdict)).contains `MiniRustSpec.Interp.stepM then
    throwError "reachability self-test failed: mrTadToVerdict reaches stepM"
  -- 4. Standard-3-axiom purity & zero `_unsafe_rec` across EVERY constant in this module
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
  if checked < 45 || theorems < 10 then
    throwError "axiom audit vacuous: checked={checked}, theorems={theorems}"

end Audit

end MiniRustSpec.TypeAssertDiscriminantMR
