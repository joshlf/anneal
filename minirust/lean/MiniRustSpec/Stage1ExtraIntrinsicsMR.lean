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
import MiniRustSpec.Correspondence.Translate
import MiniRustSpec.Correspondence.Arith
import MiniRustSpec.Correspondence.AnnealEval
import MiniRustSpec.CrossFrameRefAndPanicMR
import MiniRustSpec.WideDstAndMaybeUninitMR

/-!
# Episode 1 MiniRust Authority: All 15 `Stage1ExtraIntrinsic` Ops, `rust#164472`
# `three_way_compare` Repeatability / Total-Order, `verus#3633` Raw-Pointer Copy
# Drop-Inertia, and `slice::from_raw_parts(_mut)` Wide-Pointer Closure
# (`MiniRustSpec.Stage1ExtraIntrinsicsMR`)

Operational and symbolic correspondence between unmodified MiniRust `d821c6e3`
(`MiniRustSpec.Interp` over both `BasicMemory<x86_64>` `Mach` and `TreeBorrowsMemory<x86_64>`
`MachTB`, plus `evalIntBinOp`, `evalIntBinOpWithOverflow`, `evalRelOp`,
`LayoutStrategy.compute_size_and_align`, `Type.layout`, and `checkPtrM`) and unmodified
`Trusted.Rustc.V2026_06_01.MirSemantics` (`stepMirFn`, `classifyRustIntrinsic?`,
`evalNonSelectIntrinsicCall`, `evalDirectRustIntrinsic?`, `evalWrapping*`, `evalUnchecked*`,
`evalThreeWayCompare`, `evalSliceSizeOfVal`) on the frozen 60-case (`0..59`) × 2-mode (`120`-cell)
matrix shared verbatim with `LeanMiriSpec.Stage1ExtraIntrinsicsLM`:

* `D1` (`0..23`): all 10 modular & UB-checked arithmetic/shift intrinsics (`wrapping_add`,
  `wrapping_sub`, `wrapping_mul`, `unchecked_add`, `unchecked_sub`, `unchecked_mul`,
  `unchecked_div`, `unchecked_rem`, `unchecked_shl`, `unchecked_shr`), covering unsigned/signed
  wrap, in-range operations, overflow/underflow UB, division/remainder by zero and `i8::MIN / -1`
  UB, mixed-signedness shifts (`u32 << i8`), shift-count `== width` UB, negative signed shift-count
  UB, and logical vs. arithmetic sign-extending right shifts, backed by universal symbolic
  value-and-UB parity theorems across arbitrary `Gen.IntType` widths.
* `D2` (`24..30` + companion): `three_way_compare` across unsigned `u32`, signed `i8` (`-1 < 1`),
  and `char` (`'A'` vs `'λ'`), universal total-order laws (reflexivity, antisymmetry, transitivity,
  trichotomy) and pure repeatability (`rust#164472`), contrasted against a stateful non-repeatable
  `Ord`-like callee mutating `&mut u32` (`okPair 255 255` vs. `okPair 255 1`), plus malformed-arity
  UB (`30`) and invalid-`char` surrogate `0xD800` UB companion.
* `D3` (`31..48` + companion): `ub_checks` (positive `true` + malformed-arity UB),
  `const_eval_select` (runtime callee selection with unpacked tuple args, runtime direct intrinsic
  `wrapping_add`, malformed non-tuple UB, nested `const_eval_select` UB companion, and honest
  fail-closed `.unsupported` boundary on an opaque/missing runtime callee emitting `extCall`),
  `size_of_val` and `align_of_val` across thin sized pointers (`*const u32`, `*const ()`,
  `*const (u32, u32)`, `*const u64`), wide slices `*const [u32]` (`len = 3`, `len = 0`) and
  `*const str` (`len = 5`), `isize::MAX` overflow UB (`len = 2^61`), and honest fail-closed
  `.unsupported` boundaries on `extern type` (`RigidTy.foreign`) and `dyn Trait` (`RigidTy.dynamic`).
* `D4` (`49..59` + companion): `verus#3633` raw-pointer copy drop-inertia over a non-`Copy` ADT
  `struct Guarded(u32)` with a real non-vacuous `Drop` callee (`s1GuardedDrop` in `callees`),
  Tree Borrows inertia when copying `*mut Guarded` under a live `FnEntry`-protected `&Guarded`,
  the unique Tree Borrows mode-sensitive contrast (`51`: writing through the copied `*mut Guarded`
  under the protected `&Guarded` returns `88` in `basic` and faults with UB in `treeBorrows`),
  dropping the `*mut Guarded` local itself (`TerminatorKind.drop`), and complete
  `slice::from_raw_parts` / `slice::from_raw_parts_mut` positive (`len = 3` immutable, `len = 3`
  mutable write+readback, `len = 0` empty) and negative UB controls (null even at `len = 0`,
  misaligned `base + 2`, OOB `slice[3]`, and `isize::MAX`-overflowing `len = 2^61`).

Root isolation: imports strictly `Lean`, `Trusted`, and `MiniRustSpec.*` (zero `Anneal.*`,
`Miri.*`, or `LeanMiriSpec.*`; verified by the trailing `run_cmd` audit).
Axiom purity: standard axioms only (`[propext, Quot.sound, Classical.choice]` max; zero `sorryAx`,
zero `Lean.ofReduceBool`); every matrix table, companion, `D2`/`D3`/`D4` universal theorem,
15-intrinsic theorem, and `ep1_minirust_stage1_extra_intrinsics_constructive_universal_capstone`
depends strictly on `[propext, Quot.sound]` (only the 10 `D1` symbolic arithmetic theorems and
`ep1_minirust_stage1_extra_intrinsics_universal_capstone` inherit `Classical.choice` from
`MiniRustSpec.Correspondence.{Arith,AnnealEval}`).
-/

namespace MiniRustSpec.Stage1ExtraIntrinsicsMR

set_option Elab.async false

/-! ## §0. Frozen Observation Interface, Kernel Helpers, and Shared `CapturedMir` Fixtures -/

/-- Frozen cross-authority observation domain (constructor order & arity shared identically with
`LeanMiriSpec.Stage1ExtraIntrinsicsLM.LmS1Obs`). -/
inductive MrS1Obs : Type where
  /-- Normal termination with a scalar result. -/
  | okScalar (val : Nat)
  /-- Normal termination with an ordered pair of scalar results. -/
  | okPair (first : Nat) (second : Nat)
  /-- Normal termination of a `slice::from_raw_parts(_mut)` scenario:
  `(len, size_of_val, align_of_val, elemVal)`. -/
  | okSlice (len : Nat) (sizeBytes : Nat) (alignBytes : Nat) (elemVal : Nat)
  /-- Undefined behavior. -/
  | ub
  /-- Fail-closed unsupported construct or out-of-range case. -/
  | unsupported
  /-- MiniRust well-formedness specification panic. -/
  | specPanic
  deriving DecidableEq, Repr

/-- Number of canonical cases (`0..59`, 120 mode cells). -/
def mrS1CaseCount : Nat := 60

/-- Close an equality goal via kernel definitional reduction (`Eq.refl`, zero `Lean.ofReduceBool`). -/
local elab "kernel_rfl" : tactic => do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt ← Lean.MVarId.getType' mvarId
  let some (ty, lhs, _) := tgt.eq?
    | Lean.Meta.throwTacticEx `kernel_rfl mvarId "expected equality goal"
  let u ← Lean.Meta.getLevel ty
  mvarId.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) ty lhs)
  Lean.Elab.Tactic.replaceMainGoal []

/-- Combine two sub-observations when agreement is required; fail closed on mismatch. -/
def s1Combine (a b : MrS1Obs) : MrS1Obs := if a = b then a else .unsupported

/-! ### Shared `CapturedMir` fixtures

Every definition in this section is shared verbatim (identical text, names, types, and opened
namespaces) with `LeanMiriSpec.Stage1ExtraIntrinsicsLM`, so Episode 2's cross-root bridge can lock
every shared fixture by `Eq.refl` and lock the Trusted runner universally. -/

section Fixtures

open Trusted.Rustc.V2026_06_01 Trusted.Rustc.V2026_06_01.MirAst Trusted.Rustc.V2026_06_01.Layout

/-- Number of canonical cases (`0..59`): `D1` `0..23`, `D2` `24..30`, `D3` `31..48`, `D4` `49..59`. -/
def s1FixtureCaseCount : Nat := 60

@[reducible] def s1Span : String := "s1.rs:1:1"
@[reducible] def s1St (k : StatementKind) : Statement := { kind := k, span := s1Span }
@[reducible] def s1Bb (stmts : List StatementKind) (term : TerminatorKind) : BasicBlockData :=
  { statements := stmts.map s1St, terminator := { kind := term, span := s1Span }, isCleanup := false }
@[reducible] def s1Decl (ty : Ty) : LocalDecl := { mutability := .mut, ty, debugName := none }
@[reducible] def s1Loc (i : Nat) (proj : List ProjectionElem := []) : Place :=
  { local_ := i, projection := proj }

/-- Shared layout table:
`0 = u8`, `1 = u32`, `2 = ()`, `3 = thin ptr/ref`, `4 = (u32, u32)`, `5 = u64/usize/isize`,
`6 = bool`, `7 = i8`, `8 = char`, `9 = Guarded(u32)`, `10 = (u8, u8)`, `11 = (usize, usize)`,
`12 = (usize, usize, usize, u32)`, `13 = [u32; 4]`, `14 = [u8; 5]`, `15 = wide ptr`,
`16 = (u8, u32)`. -/
def s1U8Layout : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def s1U32Layout : TypeLayout :=
  { size := ⟨4⟩, align := ⟨4⟩,
    backendRepr := .scalar (.initialized (.int 32 false) { start := 0, end_ := 4294967295 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def s1UnitLayout : TypeLayout :=
  { size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
def s1PtrLayout : TypeLayout :=
  { size := ⟨8⟩, align := ⟨8⟩,
    backendRepr := .scalar (.initialized (.pointer 0) { start := 0, end_ := 18446744073709551615 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def s1PairU32Layout : TypeLayout :=
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩, ⟨4⟩] [0, 1], variants := .single 0, isUninhabited := false,
    fieldLayouts := [1, 1] }
def s1U64Layout : TypeLayout :=
  { size := ⟨8⟩, align := ⟨8⟩,
    backendRepr := .scalar (.initialized (.int 64 false) { start := 0, end_ := 18446744073709551615 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def s1BoolLayout : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 1 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def s1I8Layout : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 true) { start := 0, end_ := 255 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def s1CharLayout : TypeLayout :=
  { size := ⟨4⟩, align := ⟨4⟩,
    backendRepr := .scalar (.initialized (.int 32 false) { start := 0, end_ := 1114111 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def s1GuardedLayout : TypeLayout :=
  { size := ⟨4⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩] [0], variants := .single 0, isUninhabited := false,
    fieldLayouts := [1] }
def s1PairU8Layout : TypeLayout :=
  { size := ⟨2⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩, ⟨1⟩] [0, 1], variants := .single 0, isUninhabited := false,
    fieldLayouts := [0, 0] }
def s1PairUsizeLayout : TypeLayout :=
  { size := ⟨16⟩, align := ⟨8⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩, ⟨8⟩] [0, 1], variants := .single 0, isUninhabited := false,
    fieldLayouts := [5, 5] }
def s1SliceObsLayout : TypeLayout :=
  { size := ⟨32⟩, align := ⟨8⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩, ⟨8⟩, ⟨16⟩, ⟨24⟩] [0, 1, 2, 3],
    variants := .single 0, isUninhabited := false,
    fieldLayouts := [5, 5, 5, 1] }
def s1Arr4U32Layout : TypeLayout :=
  { size := ⟨16⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .array ⟨4⟩ 4, variants := .single 0, isUninhabited := false,
    fieldLayouts := [1] }
def s1Arr5U8Layout : TypeLayout :=
  { size := ⟨5⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .array ⟨1⟩ 5, variants := .single 0, isUninhabited := false,
    fieldLayouts := [0] }
def s1WidePtrLayout : TypeLayout :=
  { size := ⟨16⟩, align := ⟨8⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩, ⟨8⟩] [0, 1], variants := .single 0, isUninhabited := false,
    fieldLayouts := [3, 5] }
def s1PairU8U32Layout : TypeLayout :=
  { size := ⟨8⟩, align := ⟨4⟩, backendRepr := .memory,
    fields := .arbitrary [⟨0⟩, ⟨4⟩] [0, 1], variants := .single 0, isUninhabited := false,
    fieldLayouts := [0, 1] }

def s1Layouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries := [s1U8Layout, s1U32Layout, s1UnitLayout, s1PtrLayout, s1PairU32Layout,
                s1U64Layout, s1BoolLayout, s1I8Layout, s1CharLayout, s1GuardedLayout,
                s1PairU8Layout, s1PairUsizeLayout, s1SliceObsLayout, s1Arr4U32Layout,
                s1Arr5U8Layout, s1WidePtrLayout, s1PairU8U32Layout] }

@[reducible] def s1U8Ty : Ty := { kind := .uint .u8, layoutIdx := 0 }
@[reducible] def s1I8Ty : Ty := { kind := .int .i8, layoutIdx := 7 }
@[reducible] def s1U32Ty : Ty := { kind := .uint .u32, layoutIdx := 1 }
@[reducible] def s1U64Ty : Ty := { kind := .uint .u64, layoutIdx := 5 }
@[reducible] def s1UsizeTy : Ty := { kind := .uint .usize, layoutIdx := 5 }
@[reducible] def s1IsizeTy : Ty := { kind := .int .isize, layoutIdx := 5 }
@[reducible] def s1BoolTy : Ty := { kind := .bool, layoutIdx := 6 }
@[reducible] def s1CharTy : Ty := { kind := .char, layoutIdx := 8 }
@[reducible] def s1UnitTy : Ty := { kind := .tuple [], layoutIdx := 2 }
@[reducible] def s1PairU8Ty : Ty := { kind := .tuple [.uint .u8, .uint .u8], layoutIdx := 10 }
@[reducible] def s1PairI8Ty : Ty := { kind := .tuple [.int .i8, .int .i8], layoutIdx := 10 }
@[reducible] def s1PairU8I8Ty : Ty := { kind := .tuple [.uint .u8, .int .i8], layoutIdx := 10 }
@[reducible] def s1PairI8U8Ty : Ty := { kind := .tuple [.int .i8, .uint .u8], layoutIdx := 10 }
@[reducible] def s1PairU8U32Ty : Ty := { kind := .tuple [.uint .u8, .uint .u32], layoutIdx := 16 }
@[reducible] def s1PairU32Ty : Ty := { kind := .tuple [.uint .u32, .uint .u32], layoutIdx := 4 }
@[reducible] def s1PairUsizeTy : Ty := { kind := .tuple [.uint .usize, .uint .usize], layoutIdx := 11 }
@[reducible] def s1SliceObsTy : Ty :=
  { kind := .tuple [.uint .usize, .uint .usize, .uint .usize, .uint .u32], layoutIdx := 12 }
@[reducible] def s1Arr4U32Ty : Ty := { kind := .array (.uint .u32) 4, layoutIdx := 13 }
@[reducible] def s1Arr5U8Ty : Ty := { kind := .array (.uint .u8) 5, layoutIdx := 14 }
@[reducible] def s1GuardedTy : Ty := { kind := .adt "s1::Guarded" [], layoutIdx := 9 }

@[reducible] def s1RawConstU8Ty : Ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 3 }
@[reducible] def s1RawConstU32Ty : Ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 3 }
@[reducible] def s1RawMutU32Ty : Ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 3 }
@[reducible] def s1RawConstU64Ty : Ty := { kind := .rawPtr .not (.uint .u64), layoutIdx := 3 }
@[reducible] def s1RawConstUnitTy : Ty := { kind := .rawPtr .not (.tuple []), layoutIdx := 3 }
@[reducible] def s1RawConstPairU32Ty : Ty :=
  { kind := .rawPtr .not (.tuple [.uint .u32, .uint .u32]), layoutIdx := 3 }
@[reducible] def s1MutRefU32Ty : Ty := { kind := .ref .mut (.uint .u32), layoutIdx := 3 }
@[reducible] def s1RawMutGuardedTy : Ty :=
  { kind := .rawPtr .mut (.adt "s1::Guarded" []), layoutIdx := 3 }
@[reducible] def s1RawConstGuardedTy : Ty :=
  { kind := .rawPtr .not (.adt "s1::Guarded" []), layoutIdx := 3 }
@[reducible] def s1ShrRefGuardedTy : Ty :=
  { kind := .ref .not (.adt "s1::Guarded" []), layoutIdx := 3 }
@[reducible] def s1MutRefGuardedTy : Ty :=
  { kind := .ref .mut (.adt "s1::Guarded" []), layoutIdx := 3 }
@[reducible] def s1SliceU32Rigid : RigidTy := .slice (.uint .u32)
@[reducible] def s1ExternRigid : RigidTy := .foreign "s1::OpaqueExtern"
@[reducible] def s1DynTraitRigid : RigidTy := .dynamic "s1::OpaqueTrait"
@[reducible] def s1RawConstSliceU32Ty : Ty := { kind := .rawPtr .not s1SliceU32Rigid, layoutIdx := 15 }
@[reducible] def s1RawMutSliceU32Ty : Ty := { kind := .rawPtr .mut s1SliceU32Rigid, layoutIdx := 15 }
@[reducible] def s1ShrRefSliceU32Ty : Ty := { kind := .ref .not s1SliceU32Rigid, layoutIdx := 15 }
@[reducible] def s1MutRefSliceU32Ty : Ty := { kind := .ref .mut s1SliceU32Rigid, layoutIdx := 15 }
@[reducible] def s1RawConstStrTy : Ty := { kind := .rawPtr .not .str, layoutIdx := 15 }
@[reducible] def s1RawConstExternTy : Ty := { kind := .rawPtr .not s1ExternRigid, layoutIdx := 3 }
@[reducible] def s1RawConstDynTy : Ty := { kind := .rawPtr .not s1DynTraitRigid, layoutIdx := 15 }

@[reducible] def s1ConstU8 (n : Nat) : Operand :=
  .constant { ty := s1U8Ty, val := .scalar (.int ⟨n, 1⟩) }
@[reducible] def s1ConstI8 (bits : Nat) : Operand :=
  .constant { ty := s1I8Ty, val := .scalar (.int ⟨bits, 1⟩) }
@[reducible] def s1ConstU32 (n : Nat) : Operand :=
  .constant { ty := s1U32Ty, val := .scalar (.int ⟨n, 4⟩) }
@[reducible] def s1ConstChar (code : Nat) : Operand :=
  .constant { ty := s1CharTy, val := .scalar (.int ⟨code, 4⟩) }
@[reducible] def s1ConstU64 (n : Nat) : Operand :=
  .constant { ty := s1U64Ty, val := .scalar (.int ⟨n, 8⟩) }
@[reducible] def s1ConstUsize (n : Nat) : Operand :=
  .constant { ty := s1UsizeTy, val := .scalar (.int ⟨n, 8⟩) }
@[reducible] def s1ConstIsize (bits : Nat) : Operand :=
  .constant { ty := s1IsizeTy, val := .scalar (.int ⟨bits, 8⟩) }
@[reducible] def s1FnOp (path : String) (tys : List RigidTy := []) : Operand :=
  .constant { ty := { kind := .fnDef path tys, layoutIdx := 0 }, val := .zeroSized }

def s1FnAbi : FnAbi :=
  { args := [], ret := { layout := s1U32Layout, mode := .direct }, conv := .rust, canUnwind := false }

def s1Body (name : String) (argCount : Nat) (decls : List Ty) (blocks : List BasicBlockData) :
    CapturedMir :=
  { defPath := name, phase := .runtimePostCleanup, role := .subject, argCount,
    localDecls := decls.map s1Decl, basicBlocks := blocks, fnAbi := s1FnAbi,
    layouts := s1Layouts, allocations := [] }

/-- Helper: pair of two intrinsic calls returning `(res1, res2)`. -/
def s1PairIntrinsicMir (name : String) (retTy t1 t2 : Ty)
    (path1 : String) (tys1 : List RigidTy) (args1 : List Operand)
    (path2 : String) (tys2 : List RigidTy) (args2 : List Operand) : CapturedMir :=
  s1Body name 0 [retTy, t1, t2]
    [s1Bb [.storageLive 1, .storageLive 2]
       (.call (s1FnOp path1 tys1) args1 (s1Loc 1) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp path2 tys2) args2 (s1Loc 2) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 1), .copy (s1Loc 2)])] .return_]

/-- Helper: single intrinsic call returning `res`. -/
def s1SingleIntrinsicMir (name : String) (retTy : Ty)
    (path : String) (tys : List RigidTy) (args : List Operand) : CapturedMir :=
  s1Body name 0 [retTy]
    [s1Bb [] (.call (s1FnOp path tys) args (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-! #### `D1`: Modular & UB-checked arithmetic & shifts (`0..23`) -/

/-- Case 0: `wrapping_add` (`250u8 + 10u8 = 4u8`, `127i8 + 1i8 = -128i8 (128)`). -/
def s1Case0Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case0_wrapping_add" s1PairU8I8Ty s1U8Ty s1I8Ty
    "core::intrinsics::wrapping_add" [.uint .u8] [s1ConstU8 250, s1ConstU8 10]
    "core::intrinsics::wrapping_add" [.int .i8] [s1ConstI8 127, s1ConstI8 1]

/-- Case 1: `wrapping_sub` (`3u8 - 5u8 = 254u8`, `-128i8 - 1i8 = 127i8`). -/
def s1Case1Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case1_wrapping_sub" s1PairU8I8Ty s1U8Ty s1I8Ty
    "core::intrinsics::wrapping_sub" [.uint .u8] [s1ConstU8 3, s1ConstU8 5]
    "core::intrinsics::wrapping_sub" [.int .i8] [s1ConstI8 128, s1ConstI8 1]

/-- Case 2: `wrapping_mul` (`20u8 * 20u8 = 144u8`, `-128i8 * -1i8 = -128i8 (128)`). -/
def s1Case2Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case2_wrapping_mul" s1PairU8I8Ty s1U8Ty s1I8Ty
    "core::intrinsics::wrapping_mul" [.uint .u8] [s1ConstU8 20, s1ConstU8 20]
    "core::intrinsics::wrapping_mul" [.int .i8] [s1ConstI8 128, s1ConstI8 255]

/-- Case 3: `unchecked_add` in-range (`100u8 + 27u8 = 127u8`, `-50i8 + 20i8 = -30i8 (226)`). -/
def s1Case3Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case3_unchecked_add_ok" s1PairU8I8Ty s1U8Ty s1I8Ty
    "core::intrinsics::unchecked_add" [.uint .u8] [s1ConstU8 100, s1ConstU8 27]
    "core::intrinsics::unchecked_add" [.int .i8] [s1ConstI8 206, s1ConstI8 20]

/-- Case 4 (UB): `unchecked_add::<u8>(250, 10)` unsigned overflow. -/
def s1Case4Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case4_unchecked_add_u8_ub" s1U8Ty
    "core::intrinsics::unchecked_add" [.uint .u8] [s1ConstU8 250, s1ConstU8 10]

/-- Case 5 (UB): `unchecked_add::<i8>(127, 1)` signed overflow. -/
def s1Case5Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case5_unchecked_add_i8_ub" s1I8Ty
    "core::intrinsics::unchecked_add" [.int .i8] [s1ConstI8 127, s1ConstI8 1]

/-- Case 6: `unchecked_sub` in-range (`50u8 - 20u8 = 30u8`, `-10i8 - 20i8 = -30i8 (226)`). -/
def s1Case6Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case6_unchecked_sub_ok" s1PairU8I8Ty s1U8Ty s1I8Ty
    "core::intrinsics::unchecked_sub" [.uint .u8] [s1ConstU8 50, s1ConstU8 20]
    "core::intrinsics::unchecked_sub" [.int .i8] [s1ConstI8 246, s1ConstI8 20]

/-- Case 7 (UB): `unchecked_sub::<u8>(3, 5)` unsigned underflow. -/
def s1Case7Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case7_unchecked_sub_u8_ub" s1U8Ty
    "core::intrinsics::unchecked_sub" [.uint .u8] [s1ConstU8 3, s1ConstU8 5]

/-- Case 8 (UB): `unchecked_sub::<i8>(-128, 1)` signed overflow. -/
def s1Case8Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case8_unchecked_sub_i8_ub" s1I8Ty
    "core::intrinsics::unchecked_sub" [.int .i8] [s1ConstI8 128, s1ConstI8 1]

/-- Case 9: `unchecked_mul` in-range (`12u8 * 10u8 = 120u8`, `-6i8 * 7i8 = -42i8 (214)`). -/
def s1Case9Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case9_unchecked_mul_ok" s1PairU8I8Ty s1U8Ty s1I8Ty
    "core::intrinsics::unchecked_mul" [.uint .u8] [s1ConstU8 12, s1ConstU8 10]
    "core::intrinsics::unchecked_mul" [.int .i8] [s1ConstI8 250, s1ConstI8 7]

/-- Case 10 (UB): `unchecked_mul::<u8>(20, 20)` unsigned overflow. -/
def s1Case10Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case10_unchecked_mul_u8_ub" s1U8Ty
    "core::intrinsics::unchecked_mul" [.uint .u8] [s1ConstU8 20, s1ConstU8 20]

/-- Case 11 (UB): `unchecked_mul::<i8>(-128, -1)` signed overflow. -/
def s1Case11Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case11_unchecked_mul_i8_ub" s1I8Ty
    "core::intrinsics::unchecked_mul" [.int .i8] [s1ConstI8 128, s1ConstI8 255]

/-- Case 12: `unchecked_div` (`-7i8 / 2i8 = -3i8 (253)`, `250u8 / 10u8 = 25u8`). -/
def s1Case12Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case12_unchecked_div_ok" s1PairI8U8Ty s1I8Ty s1U8Ty
    "core::intrinsics::unchecked_div" [.int .i8] [s1ConstI8 249, s1ConstI8 2]
    "core::intrinsics::unchecked_div" [.uint .u8] [s1ConstU8 250, s1ConstU8 10]

/-- Case 13 (UB): `unchecked_div::<i8>(-7, 0)` division by zero. -/
def s1Case13Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case13_unchecked_div_zero_ub" s1I8Ty
    "core::intrinsics::unchecked_div" [.int .i8] [s1ConstI8 249, s1ConstI8 0]

/-- Case 14 (UB): `unchecked_div::<i8>(-128, -1)` `MIN / -1` overflow. -/
def s1Case14Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case14_unchecked_div_min_ub" s1I8Ty
    "core::intrinsics::unchecked_div" [.int .i8] [s1ConstI8 128, s1ConstI8 255]

/-- Case 15: `unchecked_rem` (`-7i8 % 2i8 = -1i8 (255)`, `253u8 % 10u8 = 3u8`). -/
def s1Case15Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case15_unchecked_rem_ok" s1PairI8U8Ty s1I8Ty s1U8Ty
    "core::intrinsics::unchecked_rem" [.int .i8] [s1ConstI8 249, s1ConstI8 2]
    "core::intrinsics::unchecked_rem" [.uint .u8] [s1ConstU8 253, s1ConstU8 10]

/-- Case 16 (UB): `unchecked_rem::<i8>(-7, 0)` remainder by zero. -/
def s1Case16Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case16_unchecked_rem_zero_ub" s1I8Ty
    "core::intrinsics::unchecked_rem" [.int .i8] [s1ConstI8 249, s1ConstI8 0]

/-- Case 17 (UB): `unchecked_rem::<i8>(-128, -1)` `MIN % -1` overflow. -/
def s1Case17Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case17_unchecked_rem_min_ub" s1I8Ty
    "core::intrinsics::unchecked_rem" [.int .i8] [s1ConstI8 128, s1ConstI8 255]

/-- Case 18: `unchecked_shl` valid (`3u8 << 4u32 = 48u8`, mixed-signedness `1u32 << 5i8 = 32u32`). -/
def s1Case18Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case18_unchecked_shl_ok" s1PairU8U32Ty s1U8Ty s1U32Ty
    "core::intrinsics::unchecked_shl" [.uint .u8, .uint .u32] [s1ConstU8 3, s1ConstU32 4]
    "core::intrinsics::unchecked_shl" [.uint .u32, .int .i8] [s1ConstU32 1, s1ConstI8 5]

/-- Case 19 (UB): `unchecked_shl::<u8, u32>(1, 8)` shift count `== width`. -/
def s1Case19Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case19_unchecked_shl_width_ub" s1U8Ty
    "core::intrinsics::unchecked_shl" [.uint .u8, .uint .u32] [s1ConstU8 1, s1ConstU32 8]

/-- Case 20 (UB): `unchecked_shl::<u32, i8>(1, -1)` negative signed shift count. -/
def s1Case20Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case20_unchecked_shl_neg_ub" s1U32Ty
    "core::intrinsics::unchecked_shl" [.uint .u32, .int .i8] [s1ConstU32 1, s1ConstI8 255]

/-- Case 21: `unchecked_shr` logical `128u8 >> 1u32 = 64u8` & arithmetic `-128i8 >> 1u32 = -64i8 (192)`. -/
def s1Case21Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case21_unchecked_shr_ok" s1PairU8I8Ty s1U8Ty s1I8Ty
    "core::intrinsics::unchecked_shr" [.uint .u8, .uint .u32] [s1ConstU8 128, s1ConstU32 1]
    "core::intrinsics::unchecked_shr" [.int .i8, .uint .u32] [s1ConstI8 128, s1ConstU32 1]

/-- Case 22 (UB): `unchecked_shr::<u8, u32>(128, 8)` shift count `>= width`. -/
def s1Case22Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case22_unchecked_shr_width_ub" s1U8Ty
    "core::intrinsics::unchecked_shr" [.uint .u8, .uint .u32] [s1ConstU8 128, s1ConstU32 8]

/-- Case 23 (UB): `unchecked_shr::<i8, i8>(-128, -1)` negative signed shift count. -/
def s1Case23Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case23_unchecked_shr_neg_ub" s1I8Ty
    "core::intrinsics::unchecked_shr" [.int .i8, .int .i8] [s1ConstI8 128, s1ConstI8 255]

/-! #### `D2`: `three_way_compare` & `rust#164472` repeatability / stateful-`Ord` contrast (`24..30`) -/

/-- Case 24: `three_way_compare::<u32>`: `3 < 10 -> 255` (`Less`) & `7 == 7 -> 0` (`Equal`). -/
def s1Case24Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case24_cmp_u32_lt_eq" s1PairI8Ty s1I8Ty s1I8Ty
    "core::intrinsics::three_way_compare" [.uint .u32] [s1ConstU32 3, s1ConstU32 10]
    "core::intrinsics::three_way_compare" [.uint .u32] [s1ConstU32 7, s1ConstU32 7]

/-- Case 25: `three_way_compare`: `10u32 > 3u32 -> 1` & `-1i8 < 1i8 -> 255` (signedness check). -/
def s1Case25Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case25_cmp_u32_gt_i8_lt" s1PairI8Ty s1I8Ty s1I8Ty
    "core::intrinsics::three_way_compare" [.uint .u32] [s1ConstU32 10, s1ConstU32 3]
    "core::intrinsics::three_way_compare" [.int .i8] [s1ConstI8 255, s1ConstI8 1]

/-- Case 26: `three_way_compare::<char>`: `'A' (0x41) < 'λ' (0x03BB) -> 255` & reversed `-> 1`. -/
def s1Case26Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case26_cmp_char_lt_gt" s1PairI8Ty s1I8Ty s1I8Ty
    "core::intrinsics::three_way_compare" [.char] [s1ConstChar 0x41, s1ConstChar 0x03BB]
    "core::intrinsics::three_way_compare" [.char] [s1ConstChar 0x03BB, s1ConstChar 0x41]

/-- Case 27: `three_way_compare`: `char` `'A' == 'A' -> 0` & `1i8 > -1i8 -> 1`. -/
def s1Case27Mir : CapturedMir :=
  s1PairIntrinsicMir "s1::case27_cmp_char_eq_i8_gt" s1PairI8Ty s1I8Ty s1I8Ty
    "core::intrinsics::three_way_compare" [.char] [s1ConstChar 0x41, s1ConstChar 0x41]
    "core::intrinsics::three_way_compare" [.int .i8] [s1ConstI8 1, s1ConstI8 255]

/-- Case 28 (`rust#164472` pure repeatability): invoking `three_way_compare::<i8>(-1, 1)` twice on
identical inputs returns `(255, 255)`. -/
def s1Case28Mir : CapturedMir :=
  s1Body "s1::case28_cmp_repeatable" 0 [s1PairI8Ty, s1I8Ty, s1I8Ty, s1I8Ty, s1I8Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .assign (s1Loc 1) (.use (s1ConstI8 255)),
           .assign (s1Loc 2) (.use (s1ConstI8 1))]
       (.call (s1FnOp "core::intrinsics::three_way_compare" [.int .i8])
         [.copy (s1Loc 1), .copy (s1Loc 2)] (s1Loc 3) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::three_way_compare" [.int .i8])
         [.copy (s1Loc 1), .copy (s1Loc 2)] (s1Loc 4) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 3), .copy (s1Loc 4)])] .return_]

/-- Stateful non-repeatable `Ord`-like helper callee for `rust#164472` contrast:
`fn stateful_ord(state: &mut u32, _a: u32, _b: u32) -> i8` increments `*state` and returns
`Less (255)` on call 0 and `Greater (1)` otherwise. -/
def s1StatefulOrdCallee : CapturedMir :=
  s1Body "s1::stateful_ord" 3 [s1I8Ty, s1MutRefU32Ty, s1U32Ty, s1U32Ty, s1U32Ty, s1U32Ty]
    [s1Bb [.storageLive 4, .storageLive 5,
           .assign (s1Loc 4) (.use (.copy (s1Loc 1 [.deref]))),
           .assign (s1Loc 5) (.binaryOp .add (.copy (s1Loc 4)) (s1ConstU32 1)),
           .assign (s1Loc 1 [.deref]) (.use (.copy (s1Loc 5)))]
       (.switchInt (.copy (s1Loc 4)) { branches := [(0, 1)], otherwise := 2 }),
     s1Bb [.assign (s1Loc 0) (.use (s1ConstI8 255))] .return_,
     s1Bb [.assign (s1Loc 0) (.use (s1ConstI8 1))] .return_]

/-- Case 29 (`rust#164472` stateful-`Ord` contrast): calling `s1::stateful_ord(&mut counter, 1, 2)`
twice with identical comparison arguments returns `(255, 1)` (`Less`, then `Greater`). -/
def s1Case29Mir : CapturedMir :=
  s1Body "s1::case29_stateful_ord_contrast" 0
    [s1PairI8Ty, s1U32Ty, s1MutRefU32Ty, s1I8Ty, s1MutRefU32Ty, s1I8Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
           .assign (s1Loc 1) (.use (s1ConstU32 0)),
           .assign (s1Loc 2) (.ref (.mut false) (s1Loc 1))]
       (.call (s1FnOp "s1::stateful_ord") [.copy (s1Loc 2), s1ConstU32 1, s1ConstU32 2]
         (s1Loc 3) (some 1) .continue_),
     s1Bb [.assign (s1Loc 4) (.ref (.mut false) (s1Loc 1))]
       (.call (s1FnOp "s1::stateful_ord") [.copy (s1Loc 4), s1ConstU32 1, s1ConstU32 2]
         (s1Loc 5) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 3), .copy (s1Loc 5)])] .return_]

/-- Case 30 (UB): `three_way_compare::<u32>` invoked with malformed arity (1 arg instead of 2). -/
def s1Case30Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case30_cmp_arity_ub" s1I8Ty
    "core::intrinsics::three_way_compare" [.uint .u32] [s1ConstU32 1]

/-- Case 30 companion (UB): invalid surrogate `char` (`0xD800`) passed into `three_way_compare`. -/
def s1Case30InvalidCharMir : CapturedMir :=
  s1Body "s1::case30_cmp_invalid_char_ub" 0 [s1I8Ty, s1U32Ty, s1CharTy]
    [s1Bb [.storageLive 1, .storageLive 2,
           .assign (s1Loc 1) (.use (s1ConstU32 0xD800)),
           .assign (s1Loc 2) (.cast .transmute (.copy (s1Loc 1)) s1CharTy)]
       (.call (s1FnOp "core::intrinsics::three_way_compare" [.char])
         [.copy (s1Loc 2), s1ConstChar 0x41] (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-! #### `D3`: Runtime mode & dynamic layout queries (`31..48`) -/

/-- Case 31: `core::intrinsics::ub_checks()` returns `true` (`1`). -/
def s1Case31Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case31_ub_checks_ok" s1BoolTy "core::intrinsics::ub_checks" [] []

/-- Case 32 (UB): `core::intrinsics::ub_checks(0u8)` malformed arity. -/
def s1Case32Mir : CapturedMir :=
  s1SingleIntrinsicMir "s1::case32_ub_checks_arity_ub" s1BoolTy
    "core::intrinsics::ub_checks" [] [s1ConstU8 0]

/-- Const-branch callee (returns `999u32` — must NOT be selected at runtime). -/
def s1ConstFn999 : CapturedMir :=
  s1Body "s1::const_fn_999" 2 [s1U32Ty, s1U32Ty, s1U32Ty]
    [s1Bb [.assign (s1Loc 0) (.use (s1ConstU32 999))] .return_]

/-- Runtime-branch callee (`fn(a: u32, b: u32) -> u32 { a + b }`). -/
def s1RtFnAdd : CapturedMir :=
  s1Body "s1::rt_fn_add" 2 [s1U32Ty, s1U32Ty, s1U32Ty]
    [s1Bb [.assign (s1Loc 0) (.binaryOp .add (.copy (s1Loc 1)) (.copy (s1Loc 2)))] .return_]

/-- Const-branch `u8` callee (returns `99u8` — must NOT be selected at runtime). -/
def s1ConstFnU8 : CapturedMir :=
  s1Body "s1::const_fn_u8" 2 [s1U8Ty, s1U8Ty, s1U8Ty]
    [s1Bb [.assign (s1Loc 0) (.use (s1ConstU8 99))] .return_]

/-- Case 33: `const_eval_select((10u32, 32u32), const_fn_999, rt_fn_add) = 42u32`. -/
def s1Case33Mir : CapturedMir :=
  s1Body "s1::case33_const_eval_select_rt" 0 [s1U32Ty, s1PairU32Ty]
    [s1Bb [.storageLive 1,
           .assign (s1Loc 1) (.aggregate .tuple [s1ConstU32 10, s1ConstU32 32])]
       (.call (s1FnOp "core::intrinsics::const_eval_select" [.tuple [.uint .u32, .uint .u32]])
         [.copy (s1Loc 1), s1FnOp "s1::const_fn_999", s1FnOp "s1::rt_fn_add"]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 34: `const_eval_select((250u8, 10u8), const_fn_u8, core::intrinsics::wrapping_add) = 4u8`. -/
def s1Case34Mir : CapturedMir :=
  s1Body "s1::case34_const_eval_select_intrinsic" 0 [s1U8Ty, s1PairU8Ty]
    [s1Bb [.storageLive 1,
           .assign (s1Loc 1) (.aggregate .tuple [s1ConstU8 250, s1ConstU8 10])]
       (.call (s1FnOp "core::intrinsics::const_eval_select" [.tuple [.uint .u8, .uint .u8]])
         [.copy (s1Loc 1), s1FnOp "s1::const_fn_u8",
          s1FnOp "core::intrinsics::wrapping_add" [.uint .u8]]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 35 (UB): `const_eval_select` with malformed non-tuple argument `7u32`. -/
def s1Case35Mir : CapturedMir :=
  s1Body "s1::case35_const_eval_select_nontuple_ub" 0 [s1U32Ty]
    [s1Bb []
       (.call (s1FnOp "core::intrinsics::const_eval_select" [.tuple [.uint .u32, .uint .u32]])
         [s1ConstU32 7, s1FnOp "s1::const_fn_999", s1FnOp "s1::rt_fn_add"]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 35 companion (UB): nested `const_eval_select` as runtime callee. -/
def s1Case35NestedSelectMir : CapturedMir :=
  s1Body "s1::case35_const_eval_select_nested_ub" 0 [s1U32Ty, s1PairU32Ty]
    [s1Bb [.storageLive 1,
           .assign (s1Loc 1) (.aggregate .tuple [s1ConstU32 10, s1ConstU32 32])]
       (.call (s1FnOp "core::intrinsics::const_eval_select" [.tuple [.uint .u32, .uint .u32]])
         [.copy (s1Loc 1), s1FnOp "s1::const_fn_999",
          s1FnOp "core::intrinsics::const_eval_select" []]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 36 (honest fail-closed `.unsupported` boundary): `const_eval_select` targeting an
opaque/missing runtime callee `s1::opaque_rt_fn` emits `MirStepNode.extCall` in Trusted. -/
def s1Case36Mir : CapturedMir :=
  s1Body "s1::case36_const_eval_select_opaque_rt" 0 [s1U32Ty, s1PairU32Ty]
    [s1Bb [.storageLive 1,
           .assign (s1Loc 1) (.aggregate .tuple [s1ConstU32 10, s1ConstU32 32])]
       (.call (s1FnOp "core::intrinsics::const_eval_select" [.tuple [.uint .u32, .uint .u32]])
         [.copy (s1Loc 1), s1FnOp "s1::const_fn_999", s1FnOp "s1::opaque_rt_fn"]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 37: `size_of_val` on thin `*const u32` (`4`) and `*const ()` (`0`). -/
def s1Case37Mir : CapturedMir :=
  s1Body "s1::case37_size_of_val_u32_unit" 0
    [s1PairUsizeTy, s1U32Ty, s1UnitTy, s1RawConstU32Ty, s1RawConstUnitTy, s1UsizeTy, s1UsizeTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .storageLive 5, .storageLive 6,
           .assign (s1Loc 1) (.use (s1ConstU32 7)),
           .assign (s1Loc 2) (.aggregate .tuple []),
           .assign (s1Loc 3) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 4) (.rawPtr .not (s1Loc 2))]
       (.call (s1FnOp "core::intrinsics::size_of_val" [.uint .u32]) [.copy (s1Loc 3)]
         (s1Loc 5) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::size_of_val" [.tuple []]) [.copy (s1Loc 4)]
         (s1Loc 6) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 5), .copy (s1Loc 6)])] .return_]

/-- Case 38: `size_of_val` on thin `*const (u32, u32)` (`8`) and wide `*const str` (`len = 5` -> `5`). -/
def s1Case38Mir : CapturedMir :=
  s1Body "s1::case38_size_of_val_pair_str" 0
    [s1PairUsizeTy, s1PairU32Ty, s1RawConstPairU32Ty, s1Arr5U8Ty, s1RawConstU8Ty,
     s1RawConstStrTy, s1UsizeTy, s1UsizeTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .storageLive 5, .storageLive 6, .storageLive 7,
           .assign (s1Loc 1) (.aggregate .tuple [s1ConstU32 1, s1ConstU32 2]),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 3) (.aggregate (.array s1U8Ty)
             [s1ConstU8 97, s1ConstU8 98, s1ConstU8 99, s1ConstU8 100, s1ConstU8 101]),
           .assign (s1Loc 4) (.rawPtr .not (s1Loc 3 [.constantIndex 0 5 false])),
           .assign (s1Loc 5) (.aggregate (.rawPtr { kind := .str, layoutIdx := 0 } .not)
             [.copy (s1Loc 4), s1ConstUsize 5])]
       (.call (s1FnOp "core::intrinsics::size_of_val" [.tuple [.uint .u32, .uint .u32]])
         [.copy (s1Loc 2)] (s1Loc 6) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::size_of_val" [.str]) [.copy (s1Loc 5)]
         (s1Loc 7) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 6), .copy (s1Loc 7)])] .return_]

/-- Case 39: `size_of_val` on wide `*const [u32]` (`len = 3` -> `12`, `len = 0` -> `0`). -/
def s1Case39Mir : CapturedMir :=
  s1Body "s1::case39_size_of_val_slice_u32" 0
    [s1PairUsizeTy, s1Arr4U32Ty, s1RawConstU32Ty, s1RawConstSliceU32Ty, s1RawConstSliceU32Ty,
     s1UsizeTy, s1UsizeTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .storageLive 5, .storageLive 6,
           .assign (s1Loc 1) (.aggregate (.array s1U32Ty)
             [s1ConstU32 10, s1ConstU32 20, s1ConstU32 30, s1ConstU32 40]),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1 [.constantIndex 0 4 false])),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 3]),
           .assign (s1Loc 4) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 0])]
       (.call (s1FnOp "core::intrinsics::size_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 3)]
         (s1Loc 5) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::size_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 4)]
         (s1Loc 6) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 5), .copy (s1Loc 6)])] .return_]

/-- Case 40 (UB): `size_of_val` on `*const [u32]` with `len = 2^61` (`4 * 2^61 = 2^63 > isize::MAX`). -/
def s1Case40Mir : CapturedMir :=
  s1Body "s1::case40_size_of_val_slice_overflow_ub" 0
    [s1UsizeTy, s1Arr4U32Ty, s1RawConstU32Ty, s1RawConstSliceU32Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.aggregate (.array s1U32Ty)
             [s1ConstU32 10, s1ConstU32 20, s1ConstU32 30, s1ConstU32 40]),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1 [.constantIndex 0 4 false])),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 2305843009213693952])]
       (.call (s1FnOp "core::intrinsics::size_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 3)]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 41 (honest `.unsupported` boundary): `size_of_val` on `extern type` (`RigidTy.foreign`). -/
def s1Case41Mir : CapturedMir :=
  s1Body "s1::case41_size_of_val_extern_unsupported" 0
    [s1UsizeTy, s1U32Ty, s1RawConstU32Ty, s1RawConstExternTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.use (s1ConstU32 7)),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 3) (.cast .ptrToPtr (.copy (s1Loc 2)) s1RawConstExternTy)]
       (.call (s1FnOp "core::intrinsics::size_of_val" [s1ExternRigid]) [.copy (s1Loc 3)]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 42 (honest `.unsupported` boundary): `size_of_val` on `dyn Trait` (`RigidTy.dynamic`). -/
def s1Case42Mir : CapturedMir :=
  s1Body "s1::case42_size_of_val_dyn_unsupported" 0
    [s1UsizeTy, s1U32Ty, s1RawConstU32Ty, s1RawConstDynTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.use (s1ConstU32 7)),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1DynTraitRigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), .copy (s1Loc 2)])]
       (.call (s1FnOp "core::intrinsics::size_of_val" [s1DynTraitRigid]) [.copy (s1Loc 3)]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 43: `align_of_val` on thin `*const u32` (`4`) and `*const (u32, u32)` (`4`). -/
def s1Case43Mir : CapturedMir :=
  s1Body "s1::case43_align_of_val_u32_pair" 0
    [s1PairUsizeTy, s1U32Ty, s1PairU32Ty, s1RawConstU32Ty, s1RawConstPairU32Ty,
     s1UsizeTy, s1UsizeTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .storageLive 5, .storageLive 6,
           .assign (s1Loc 1) (.use (s1ConstU32 7)),
           .assign (s1Loc 2) (.aggregate .tuple [s1ConstU32 1, s1ConstU32 2]),
           .assign (s1Loc 3) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 4) (.rawPtr .not (s1Loc 2))]
       (.call (s1FnOp "core::intrinsics::align_of_val" [.uint .u32]) [.copy (s1Loc 3)]
         (s1Loc 5) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::align_of_val" [.tuple [.uint .u32, .uint .u32]])
         [.copy (s1Loc 4)] (s1Loc 6) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 5), .copy (s1Loc 6)])] .return_]

/-- Case 44: `align_of_val` on thin `*const u64` (`8`) and wide `*const str` (`len = 5` -> `1`). -/
def s1Case44Mir : CapturedMir :=
  s1Body "s1::case44_align_of_val_u64_str" 0
    [s1PairUsizeTy, s1U64Ty, s1RawConstU64Ty, s1Arr5U8Ty, s1RawConstU8Ty,
     s1RawConstStrTy, s1UsizeTy, s1UsizeTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .storageLive 5, .storageLive 6, .storageLive 7,
           .assign (s1Loc 1) (.use (s1ConstU64 7)),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 3) (.aggregate (.array s1U8Ty)
             [s1ConstU8 97, s1ConstU8 98, s1ConstU8 99, s1ConstU8 100, s1ConstU8 101]),
           .assign (s1Loc 4) (.rawPtr .not (s1Loc 3 [.constantIndex 0 5 false])),
           .assign (s1Loc 5) (.aggregate (.rawPtr { kind := .str, layoutIdx := 0 } .not)
             [.copy (s1Loc 4), s1ConstUsize 5])]
       (.call (s1FnOp "core::intrinsics::align_of_val" [.uint .u64]) [.copy (s1Loc 2)]
         (s1Loc 6) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::align_of_val" [.str]) [.copy (s1Loc 5)]
         (s1Loc 7) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 6), .copy (s1Loc 7)])] .return_]

/-- Case 45: `align_of_val` on wide `*const [u32]` (`len = 3` -> `4`, `len = 0` -> `4`). -/
def s1Case45Mir : CapturedMir :=
  s1Body "s1::case45_align_of_val_slice_u32" 0
    [s1PairUsizeTy, s1Arr4U32Ty, s1RawConstU32Ty, s1RawConstSliceU32Ty, s1RawConstSliceU32Ty,
     s1UsizeTy, s1UsizeTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .storageLive 5, .storageLive 6,
           .assign (s1Loc 1) (.aggregate (.array s1U32Ty)
             [s1ConstU32 10, s1ConstU32 20, s1ConstU32 30, s1ConstU32 40]),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1 [.constantIndex 0 4 false])),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 3]),
           .assign (s1Loc 4) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 0])]
       (.call (s1FnOp "core::intrinsics::align_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 3)]
         (s1Loc 5) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::align_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 4)]
         (s1Loc 6) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 5), .copy (s1Loc 6)])] .return_]

/-- Case 46 (UB): `align_of_val` on `*const [u32]` with `len = 2^61` (overflows `isize::MAX`). -/
def s1Case46Mir : CapturedMir :=
  s1Body "s1::case46_align_of_val_slice_overflow_ub" 0
    [s1UsizeTy, s1Arr4U32Ty, s1RawConstU32Ty, s1RawConstSliceU32Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.aggregate (.array s1U32Ty)
             [s1ConstU32 10, s1ConstU32 20, s1ConstU32 30, s1ConstU32 40]),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1 [.constantIndex 0 4 false])),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 2305843009213693952])]
       (.call (s1FnOp "core::intrinsics::align_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 3)]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 47 (honest `.unsupported` boundary): `align_of_val` on `extern type` (`RigidTy.foreign`). -/
def s1Case47Mir : CapturedMir :=
  s1Body "s1::case47_align_of_val_extern_unsupported" 0
    [s1UsizeTy, s1U32Ty, s1RawConstU32Ty, s1RawConstExternTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.use (s1ConstU32 7)),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 3) (.cast .ptrToPtr (.copy (s1Loc 2)) s1RawConstExternTy)]
       (.call (s1FnOp "core::intrinsics::align_of_val" [s1ExternRigid]) [.copy (s1Loc 3)]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 48 (honest `.unsupported` boundary): `align_of_val` on `dyn Trait` (`RigidTy.dynamic`). -/
def s1Case48Mir : CapturedMir :=
  s1Body "s1::case48_align_of_val_dyn_unsupported" 0
    [s1UsizeTy, s1U32Ty, s1RawConstU32Ty, s1RawConstDynTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.use (s1ConstU32 7)),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1DynTraitRigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), .copy (s1Loc 2)])]
       (.call (s1FnOp "core::intrinsics::align_of_val" [s1DynTraitRigid]) [.copy (s1Loc 3)]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-! #### `D4`: `verus#3633` raw-pointer copy drop-inertia & `slice::from_raw_parts(_mut)` (`49..59`) -/

/-- Non-vacuous custom `Drop` body for `struct Guarded(u32)`: writes sentinel `999` into
`(*_1).0`. Linked in `callees` of all `verus#3633` fixtures so any spurious invocation immediately
corrupts `77` to `999`. -/
def s1GuardedDrop : CapturedMir :=
  s1Body "s1::Guarded::drop" 1 [s1UnitTy, s1MutRefGuardedTy]
    [s1Bb [.assign (s1Loc 1 [.deref, .field 0 s1U32Ty]) (.use (s1ConstU32 999)),
           .assign (s1Loc 0) (.aggregate .tuple [])] .return_]

/-- Non-vacuity companion: explicitly invoking `s1::Guarded::drop(&mut g)` mutates `g.0` from
`77` to `999`. -/
def s1GuardedDropDirectMir : CapturedMir :=
  s1Body "s1::guarded_drop_direct" 0 [s1U32Ty, s1GuardedTy, s1MutRefGuardedTy, s1UnitTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.aggregate (.adt "s1::Guarded" 0 none) [s1ConstU32 77]),
           .assign (s1Loc 2) (.ref (.mut false) (s1Loc 1))]
       (.call (s1FnOp "s1::Guarded::drop") [.copy (s1Loc 2)] (s1Loc 3) (some 1) .continue_),
     s1Bb [.assign (s1Loc 0) (.use (.copy (s1Loc 1 [.field 0 s1U32Ty])))] .return_]

/-- Case 49 (`verus#3633` positive copy inertia): copy `*mut Guarded` (`_2`) and `*const Guarded`
(`_3`) multiple times (`_4 = copy _2; _5 = copy _2; _6 = copy _3; _7 = copy _3; _8 = copy _2`);
`s1GuardedDrop` is never invoked, `_2`/`_3` remain live/copyable, and `(*_5).0`, `(*_7).0` both
read `77`. -/
def s1Case49Mir : CapturedMir :=
  s1Body "s1::case49_raw_ptr_copy_drop_inertia" 0
    [s1PairU32Ty, s1GuardedTy, s1RawMutGuardedTy, s1RawConstGuardedTy,
     s1RawMutGuardedTy, s1RawMutGuardedTy, s1RawConstGuardedTy, s1RawConstGuardedTy,
     s1RawMutGuardedTy, s1U32Ty, s1U32Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
           .storageLive 6, .storageLive 7, .storageLive 8, .storageLive 9, .storageLive 10,
           .assign (s1Loc 1) (.aggregate (.adt "s1::Guarded" 0 none) [s1ConstU32 77]),
           .assign (s1Loc 2) (.rawPtr .mut (s1Loc 1)),
           .assign (s1Loc 3) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 4) (.use (.copy (s1Loc 2))),
           .assign (s1Loc 5) (.use (.copy (s1Loc 2))),
           .assign (s1Loc 6) (.use (.copy (s1Loc 3))),
           .assign (s1Loc 7) (.use (.copy (s1Loc 3))),
           .assign (s1Loc 8) (.use (.copy (s1Loc 2))),
           .assign (s1Loc 9) (.use (.copy (s1Loc 5 [.deref, .field 0 s1U32Ty]))),
           .assign (s1Loc 10) (.use (.copy (s1Loc 7 [.deref, .field 0 s1U32Ty]))),
           .assign (s1Loc 0) (.aggregate .tuple [.copy (s1Loc 9), .copy (s1Loc 10)])] .return_]

/-- Case 50 callee (`verus#3633` Tree Borrows inertia): under a live `FnEntry`-protected
`&Guarded` (`Frozen`), copying the sibling `*mut Guarded` twice without dereferencing/writing
succeeds in BOTH `basic` and `treeBorrows` modes. -/
def s1Case50Callee : CapturedMir :=
  s1Body "s1::case50_callee" 2
    [s1U32Ty, s1ShrRefGuardedTy, s1RawMutGuardedTy, s1RawMutGuardedTy, s1RawMutGuardedTy]
    [s1Bb [.storageLive 3, .storageLive 4,
           .retag .fnEntry (s1Loc 1),
           .assign (s1Loc 3) (.use (.copy (s1Loc 2))),
           .assign (s1Loc 4) (.use (.copy (s1Loc 2))),
           .assign (s1Loc 0) (.use (.copy (s1Loc 1 [.deref, .field 0 s1U32Ty])))] .return_]

/-- Case 50 caller: `g = Guarded(77)`, `p = &raw mut g`, `r = &(*p)`, calls `case50_callee(r, p)`. -/
def s1Case50Mir : CapturedMir :=
  s1Body "s1::case50_raw_ptr_copy_under_protected_ref" 0
    [s1U32Ty, s1GuardedTy, s1RawMutGuardedTy, s1ShrRefGuardedTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.aggregate (.adt "s1::Guarded" 0 none) [s1ConstU32 77]),
           .assign (s1Loc 2) (.rawPtr .mut (s1Loc 1)),
           .assign (s1Loc 3) (.ref .shared (s1Loc 2 [.deref]))]
       (.call (s1FnOp "s1::case50_callee") [.copy (s1Loc 3), .copy (s1Loc 2)]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 51 callee (mode-sensitive `verus#3633` Tree Borrows contrast): under the SAME live
`FnEntry`-protected `&Guarded` (`Frozen`), copies `*mut Guarded` and writes `(*_3).0 = 88`:
returns `88` in `basic` (`tb = false`) and faults with UB in `treeBorrows` (`tb = true`). -/
def s1Case51Callee : CapturedMir :=
  s1Body "s1::case51_callee" 2
    [s1U32Ty, s1ShrRefGuardedTy, s1RawMutGuardedTy, s1RawMutGuardedTy]
    [s1Bb [.storageLive 3,
           .retag .fnEntry (s1Loc 1),
           .assign (s1Loc 3) (.use (.copy (s1Loc 2))),
           .assign (s1Loc 3 [.deref, .field 0 s1U32Ty]) (.use (s1ConstU32 88)),
           .assign (s1Loc 0) (.use (.copy (s1Loc 3 [.deref, .field 0 s1U32Ty])))] .return_]

/-- Case 51 caller: `g = Guarded(77)`, `p = &raw mut g`, `r = &(*p)`, calls `case51_callee(r, p)`. -/
def s1Case51Mir : CapturedMir :=
  s1Body "s1::case51_raw_ptr_write_under_protected_ref" 0
    [s1U32Ty, s1GuardedTy, s1RawMutGuardedTy, s1ShrRefGuardedTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.aggregate (.adt "s1::Guarded" 0 none) [s1ConstU32 77]),
           .assign (s1Loc 2) (.rawPtr .mut (s1Loc 1)),
           .assign (s1Loc 3) (.ref .shared (s1Loc 2 [.deref]))]
       (.call (s1FnOp "s1::case51_callee") [.copy (s1Loc 3), .copy (s1Loc 2)]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Case 52 (`verus#3633` dropping the raw-pointer local itself): `TerminatorKind.drop` on
`_2 : *mut Guarded` never triggers `s1GuardedDrop` and leaves `Guarded(77)` live and readable via
an earlier `*const Guarded` copy `_3`. -/
def s1Case52Mir : CapturedMir :=
  s1Body "s1::case52_drop_raw_ptr_local" 0
    [s1U32Ty, s1GuardedTy, s1RawMutGuardedTy, s1RawConstGuardedTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3,
           .assign (s1Loc 1) (.aggregate (.adt "s1::Guarded" 0 none) [s1ConstU32 77]),
           .assign (s1Loc 2) (.rawPtr .mut (s1Loc 1)),
           .assign (s1Loc 3) (.rawPtr .not (s1Loc 1))]
       (.drop (s1Loc 2) 1 .continue_),
     s1Bb [.assign (s1Loc 0) (.use (.copy (s1Loc 3 [.deref, .field 0 s1U32Ty])))] .return_]

/-- Case 53 (`slice::from_raw_parts` positive immutable): assemble `*const [u32]` (`len = 3`) over
`[10, 20, 30, 40]`, form `&[u32]`, observe `(len = 3, size_of_val = 12, align_of_val = 4,
slice[2] = 30)`. -/
def s1Case53Mir : CapturedMir :=
  s1Body "s1::case53_slice_from_raw_parts_imm" 0
    [s1SliceObsTy, s1Arr4U32Ty, s1RawConstU32Ty, s1RawConstSliceU32Ty, s1ShrRefSliceU32Ty,
     s1UsizeTy, s1UsizeTy, s1UsizeTy, s1UsizeTy, s1U32Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
           .storageLive 6, .storageLive 7, .storageLive 8, .storageLive 9,
           .assign (s1Loc 1) (.aggregate (.array s1U32Ty)
             [s1ConstU32 10, s1ConstU32 20, s1ConstU32 30, s1ConstU32 40]),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1 [.constantIndex 0 4 false])),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 3]),
           .assign (s1Loc 4) (.ref .shared (s1Loc 3 [.deref])),
           .assign (s1Loc 5) (.len (s1Loc 4 [.deref])),
           .assign (s1Loc 8) (.use (s1ConstUsize 2)),
           .assign (s1Loc 9) (.use (.copy (s1Loc 4 [.deref, .index 8])))]
       (.call (s1FnOp "core::intrinsics::size_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 4)]
         (s1Loc 6) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::align_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 4)]
         (s1Loc 7) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple
             [.copy (s1Loc 5), .copy (s1Loc 6), .copy (s1Loc 7), .copy (s1Loc 9)])] .return_]

/-- Case 54 (`slice::from_raw_parts_mut` positive mutable): assemble `*mut [u32]` (`len = 3`) over
`[10, 20, 30, 40]`, form `&mut [u32]`, write `slice[1] = 99`, observe `(len = 3, size_of_val = 12,
align_of_val = 4, slice[1] = 99)`. -/
def s1Case54Mir : CapturedMir :=
  s1Body "s1::case54_slice_from_raw_parts_mut" 0
    [s1SliceObsTy, s1Arr4U32Ty, s1RawMutU32Ty, s1RawMutSliceU32Ty, s1MutRefSliceU32Ty,
     s1UsizeTy, s1UsizeTy, s1UsizeTy, s1UsizeTy, s1U32Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
           .storageLive 6, .storageLive 7, .storageLive 8, .storageLive 9,
           .assign (s1Loc 1) (.aggregate (.array s1U32Ty)
             [s1ConstU32 10, s1ConstU32 20, s1ConstU32 30, s1ConstU32 40]),
           .assign (s1Loc 2) (.rawPtr .mut (s1Loc 1 [.constantIndex 0 4 false])),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .mut)
             [.copy (s1Loc 2), s1ConstUsize 3]),
           .assign (s1Loc 4) (.ref (.mut false) (s1Loc 3 [.deref])),
           .assign (s1Loc 8) (.use (s1ConstUsize 1)),
           .assign (s1Loc 4 [.deref, .index 8]) (.use (s1ConstU32 99)),
           .assign (s1Loc 5) (.len (s1Loc 4 [.deref])),
           .assign (s1Loc 9) (.use (.copy (s1Loc 4 [.deref, .index 8])))]
       (.call (s1FnOp "core::intrinsics::size_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 4)]
         (s1Loc 6) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::align_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 4)]
         (s1Loc 7) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple
             [.copy (s1Loc 5), .copy (s1Loc 6), .copy (s1Loc 7), .copy (s1Loc 9)])] .return_]

/-- Case 55 (`slice::from_raw_parts` positive empty slice `len = 0` over live aligned pointer):
observe `(len = 0, size_of_val = 0, align_of_val = 4, elem = 0)`. -/
def s1Case55Mir : CapturedMir :=
  s1Body "s1::case55_slice_from_raw_parts_empty" 0
    [s1SliceObsTy, s1Arr4U32Ty, s1RawConstU32Ty, s1RawConstSliceU32Ty, s1ShrRefSliceU32Ty,
     s1UsizeTy, s1UsizeTy, s1UsizeTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
           .storageLive 6, .storageLive 7,
           .assign (s1Loc 1) (.aggregate (.array s1U32Ty)
             [s1ConstU32 10, s1ConstU32 20, s1ConstU32 30, s1ConstU32 40]),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1 [.constantIndex 0 4 false])),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 0]),
           .assign (s1Loc 4) (.ref .shared (s1Loc 3 [.deref])),
           .assign (s1Loc 5) (.len (s1Loc 4 [.deref]))]
       (.call (s1FnOp "core::intrinsics::size_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 4)]
         (s1Loc 6) (some 1) .continue_),
     s1Bb []
       (.call (s1FnOp "core::intrinsics::align_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 4)]
         (s1Loc 7) (some 2) .continue_),
     s1Bb [.assign (s1Loc 0) (.aggregate .tuple
             [.copy (s1Loc 5), .copy (s1Loc 6), .copy (s1Loc 7), s1ConstU32 0])] .return_]

/-- Case 56 (UB): `slice::from_raw_parts` with null data pointer even at `len = 0`. -/
def s1Case56Mir : CapturedMir :=
  s1Body "s1::case56_slice_from_raw_parts_null_ub" 0
    [s1UsizeTy, s1UsizeTy, s1RawConstU32Ty, s1RawConstSliceU32Ty, s1ShrRefSliceU32Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .assign (s1Loc 1) (.use (s1ConstUsize 0)),
           .assign (s1Loc 2) (.cast .transmute (.copy (s1Loc 1)) s1RawConstU32Ty),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 0]),
           .assign (s1Loc 4) (.ref .shared (s1Loc 3 [.deref])),
           .assign (s1Loc 0) (.len (s1Loc 4 [.deref]))] .return_]

/-- Case 57 (UB): `slice::from_raw_parts` with misaligned data pointer (`base + 2` for `&[u32]`). -/
def s1Case57Mir : CapturedMir :=
  s1Body "s1::case57_slice_from_raw_parts_unaligned_ub" 0
    [s1UsizeTy, s1U64Ty, s1RawConstU8Ty, s1RawConstU8Ty, s1RawConstU32Ty,
     s1RawConstSliceU32Ty, s1ShrRefSliceU32Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .storageLive 5, .storageLive 6,
           .assign (s1Loc 1) (.use (s1ConstU64 0)),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1)),
           .assign (s1Loc 3) (.binaryOp .offset (.copy (s1Loc 2)) (s1ConstIsize 2)),
           .assign (s1Loc 4) (.cast .ptrToPtr (.copy (s1Loc 3)) s1RawConstU32Ty),
           .assign (s1Loc 5) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 4), s1ConstUsize 1]),
           .assign (s1Loc 6) (.ref .shared (s1Loc 5 [.deref])),
           .assign (s1Loc 0) (.len (s1Loc 6 [.deref]))] .return_]

/-- Case 58 (UB): `slice::from_raw_parts` OOB element access `slice[3]` when `len = 3`. -/
def s1Case58Mir : CapturedMir :=
  s1Body "s1::case58_slice_from_raw_parts_oob_ub" 0
    [s1U32Ty, s1Arr4U32Ty, s1RawConstU32Ty, s1RawConstSliceU32Ty, s1ShrRefSliceU32Ty, s1UsizeTy]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
           .assign (s1Loc 1) (.aggregate (.array s1U32Ty)
             [s1ConstU32 10, s1ConstU32 20, s1ConstU32 30, s1ConstU32 40]),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1 [.constantIndex 0 4 false])),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 3]),
           .assign (s1Loc 4) (.ref .shared (s1Loc 3 [.deref])),
           .assign (s1Loc 5) (.use (s1ConstUsize 3)),
           .assign (s1Loc 0) (.use (.copy (s1Loc 4 [.deref, .index 5])))] .return_]

/-- Case 59 (UB): `slice::from_raw_parts` with overflowing length `len = 2^61` for `[u32]`. -/
def s1Case59Mir : CapturedMir :=
  s1Body "s1::case59_slice_from_raw_parts_overflow_ub" 0
    [s1UsizeTy, s1Arr4U32Ty, s1RawConstU32Ty, s1RawConstSliceU32Ty, s1ShrRefSliceU32Ty]
    [s1Bb [.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
           .assign (s1Loc 1) (.aggregate (.array s1U32Ty)
             [s1ConstU32 10, s1ConstU32 20, s1ConstU32 30, s1ConstU32 40]),
           .assign (s1Loc 2) (.rawPtr .not (s1Loc 1 [.constantIndex 0 4 false])),
           .assign (s1Loc 3) (.aggregate (.rawPtr { kind := s1SliceU32Rigid, layoutIdx := 0 } .not)
             [.copy (s1Loc 2), s1ConstUsize 2305843009213693952]),
           .assign (s1Loc 4) (.ref .shared (s1Loc 3 [.deref]))]
       (.call (s1FnOp "core::intrinsics::size_of_val" [s1SliceU32Rigid]) [.copy (s1Loc 4)]
         (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- The no-borrow-tracker image of a body: every `Retag` statement becomes `Nop`. -/
def s1EraseRetags (b : CapturedMir) : CapturedMir :=
  { b with basicBlocks := b.basicBlocks.map fun bb =>
      { bb with statements := bb.statements.map fun s =>
          match s.kind with
          | .retag _ _ => { s with kind := .nop }
          | _ => s } }

/-- Canonical fixture `(root body, callees)` of each case (`none` for `idx ≥ 60`). -/
def s1CaseFixture? : Nat → Option (CapturedMir × List CapturedMir)
  | 0 => some (s1Case0Mir, [])
  | 1 => some (s1Case1Mir, [])
  | 2 => some (s1Case2Mir, [])
  | 3 => some (s1Case3Mir, [])
  | 4 => some (s1Case4Mir, [])
  | 5 => some (s1Case5Mir, [])
  | 6 => some (s1Case6Mir, [])
  | 7 => some (s1Case7Mir, [])
  | 8 => some (s1Case8Mir, [])
  | 9 => some (s1Case9Mir, [])
  | 10 => some (s1Case10Mir, [])
  | 11 => some (s1Case11Mir, [])
  | 12 => some (s1Case12Mir, [])
  | 13 => some (s1Case13Mir, [])
  | 14 => some (s1Case14Mir, [])
  | 15 => some (s1Case15Mir, [])
  | 16 => some (s1Case16Mir, [])
  | 17 => some (s1Case17Mir, [])
  | 18 => some (s1Case18Mir, [])
  | 19 => some (s1Case19Mir, [])
  | 20 => some (s1Case20Mir, [])
  | 21 => some (s1Case21Mir, [])
  | 22 => some (s1Case22Mir, [])
  | 23 => some (s1Case23Mir, [])
  | 24 => some (s1Case24Mir, [])
  | 25 => some (s1Case25Mir, [])
  | 26 => some (s1Case26Mir, [])
  | 27 => some (s1Case27Mir, [])
  | 28 => some (s1Case28Mir, [])
  | 29 => some (s1Case29Mir, [s1StatefulOrdCallee])
  | 30 => some (s1Case30Mir, [])
  | 31 => some (s1Case31Mir, [])
  | 32 => some (s1Case32Mir, [])
  | 33 => some (s1Case33Mir, [s1ConstFn999, s1RtFnAdd])
  | 34 => some (s1Case34Mir, [s1ConstFnU8])
  | 35 => some (s1Case35Mir, [s1ConstFn999, s1RtFnAdd])
  | 36 => some (s1Case36Mir, [s1ConstFn999])
  | 37 => some (s1Case37Mir, [])
  | 38 => some (s1Case38Mir, [])
  | 39 => some (s1Case39Mir, [])
  | 40 => some (s1Case40Mir, [])
  | 41 => some (s1Case41Mir, [])
  | 42 => some (s1Case42Mir, [])
  | 43 => some (s1Case43Mir, [])
  | 44 => some (s1Case44Mir, [])
  | 45 => some (s1Case45Mir, [])
  | 46 => some (s1Case46Mir, [])
  | 47 => some (s1Case47Mir, [])
  | 48 => some (s1Case48Mir, [])
  | 49 => some (s1Case49Mir, [s1GuardedDrop])
  | 50 => some (s1Case50Mir, [s1GuardedDrop, s1Case50Callee])
  | 51 => some (s1Case51Mir, [s1GuardedDrop, s1Case51Callee])
  | 52 => some (s1Case52Mir, [s1GuardedDrop])
  | 53 => some (s1Case53Mir, [])
  | 54 => some (s1Case54Mir, [])
  | 55 => some (s1Case55Mir, [])
  | 56 => some (s1Case56Mir, [])
  | 57 => some (s1Case57Mir, [])
  | 58 => some (s1Case58Mir, [])
  | 59 => some (s1Case59Mir, [])
  | _ => none

/-! #### Shared bounded `stepMirFn` driver (no shadow evaluation: every transition is read off
`Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn`'s own `MirStepNode`) -/

/-- Terminal outcome of a bounded Trusted run. -/
inductive S1TrustedOutcome : Type where
  /-- Normal return with the returned value. -/
  | ret (v : MirSemantics.Value)
  /-- Undefined behavior. -/
  | ub
  /-- Fail-closed unsupported construct or unlinked external call. -/
  | unsupported
  /-- Fuel exhausted. -/
  | outOfFuel

/-- State of a bounded Trusted run. -/
inductive S1TrustedRun : Type where
  | running (s : MirSemantics.MachineState)
  | done (o : S1TrustedOutcome)

/-- One `stepMirFn` step. -/
def s1TrustedStep (body : CapturedMir) : S1TrustedRun → S1TrustedRun
  | .done o => .done o
  | .running s =>
    match MirSemantics.stepMirFn body s with
    | .tau (.running s') => .running s'
    | .tau (.halted (.normal r)) => .done (.ret r.1)
    | .tau (.faulted .ub) => .done .ub
    | .vis (.inr (.inl (.emit _))) cont =>
      match cont PUnit.unit with
      | .running s' => .running s'
      | _ => .done .unsupported
    | .ret (.normal r) => .done (.ret r.1)
    | .vis (.inl (.fail .ub)) _ => .done .ub
    | _ => .done .unsupported

/-- Step budget of every Trusted execution. -/
def s1TrustedFuel : Nat := 80

/-- Run `body` (with linked `callees`) from its entry state for `s1TrustedFuel` steps. -/
def s1RunTrustedRaw (body : CapturedMir) (callees : List CapturedMir) : S1TrustedOutcome :=
  match Nat.repeat (s1TrustedStep body) s1TrustedFuel
      (.running (MirSemantics.initMachineStateWithCallees body [] callees)) with
  | .done o => o
  | .running _ => .outOfFuel

end Fixtures

/-! ## §1. Direct Trusted `stepMirFn` Execution (`mrS1TrustedObserve`) -/

section TrustedRunner

open Trusted.Rustc.V2026_06_01 Trusted.Rustc.V2026_06_01.MirAst Trusted.Rustc.V2026_06_01.MirSemantics

/-- How the return value of a fixture is observed. -/
inductive S1RetKind : Type where
  | scalar
  | pair
  | slice

/-- Return shape of each canonical case. -/
def s1RetKindOf : Nat → S1RetKind
  | 0 | 1 | 2 | 3 | 6 | 9 | 12 | 15 | 18 | 21 => .pair
  | 24 | 25 | 26 | 27 | 28 | 29 => .pair
  | 37 | 38 | 39 | 43 | 44 | 45 => .pair
  | 49 => .pair
  | 53 | 54 | 55 => .slice
  | _ => .scalar

/-- Observe a terminal Trusted outcome. -/
def mrS1TrustedObsOf : S1RetKind → S1TrustedOutcome → MrS1Obs
  | .scalar, .ret (.scalar ⟨b, _⟩) => .okScalar b
  | .pair, .ret (.aggregate 0 [.scalar ⟨a, _⟩, .scalar ⟨b, _⟩]) => .okPair a b
  | .slice, .ret (.aggregate 0 [.scalar ⟨l, _⟩, .scalar ⟨sz, _⟩, .scalar ⟨al, _⟩, .scalar ⟨el, _⟩]) =>
    .okSlice l sz al el
  | _, .ub => .ub
  | _, _ => .unsupported

/-- **Real Trusted observer**: executes unmodified `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn`
on the frozen `CapturedMir` fixture of each case. In `tb = false` the callees run their
no-borrow-tracker image `s1EraseRetags`. Fail-closed `.unsupported` for `idx ≥ 60`. -/
def mrS1TrustedObserve (tb : Bool) (idx : Nat) : MrS1Obs :=
  match s1CaseFixture? idx with
  | none => .unsupported
  | some (body, callees) =>
    mrS1TrustedObsOf (s1RetKindOf idx)
      (s1RunTrustedRaw body (if tb then callees else callees.map s1EraseRetags))

end TrustedRunner

/-- Frozen expected Trusted table for `tb = false`. -/
def mrS1TrustedExpectedBasic : List MrS1Obs :=
  [ -- D1 (0..23)
    .okPair 4 128, .okPair 254 127, .okPair 144 128,
    .okPair 127 226, .ub, .ub,
    .okPair 30 226, .ub, .ub,
    .okPair 120 214, .ub, .ub,
    .okPair 253 25, .ub, .ub,
    .okPair 255 3, .ub, .ub,
    .okPair 48 32, .ub, .ub,
    .okPair 64 192, .ub, .ub,
    -- D2 (24..30)
    .okPair 255 0, .okPair 1 255, .okPair 255 1, .okPair 0 1,
    .okPair 255 255, .okPair 255 1, .ub,
    -- D3 (31..48)
    .okScalar 1, .ub,
    .okScalar 42, .okScalar 4, .ub, .unsupported,
    .okPair 4 0, .okPair 8 5, .okPair 12 0, .ub, .unsupported, .unsupported,
    .okPair 4 4, .okPair 8 1, .okPair 4 4, .ub, .unsupported, .unsupported,
    -- D4 (49..59)
    .okPair 77 77, .okScalar 77, .okScalar 88, .okScalar 77,
    .okSlice 3 12 4 30, .okSlice 3 12 4 99, .okSlice 0 0 4 0,
    .ub, .ub, .ub, .ub ]

/-- Frozen expected Trusted table for `tb = true` (only case `51` flips to `.ub`). -/
def mrS1TrustedExpectedTb : List MrS1Obs :=
  [ -- D1 (0..23)
    .okPair 4 128, .okPair 254 127, .okPair 144 128,
    .okPair 127 226, .ub, .ub,
    .okPair 30 226, .ub, .ub,
    .okPair 120 214, .ub, .ub,
    .okPair 253 25, .ub, .ub,
    .okPair 255 3, .ub, .ub,
    .okPair 48 32, .ub, .ub,
    .okPair 64 192, .ub, .ub,
    -- D2 (24..30)
    .okPair 255 0, .okPair 1 255, .okPair 255 1, .okPair 0 1,
    .okPair 255 255, .okPair 255 1, .ub,
    -- D3 (31..48)
    .okScalar 1, .ub,
    .okScalar 42, .okScalar 4, .ub, .unsupported,
    .okPair 4 0, .okPair 8 5, .okPair 12 0, .ub, .unsupported, .unsupported,
    .okPair 4 4, .okPair 8 1, .okPair 4 4, .ub, .unsupported, .unsupported,
    -- D4 (49..59)
    .okPair 77 77, .okScalar 77, .ub, .okScalar 77,
    .okSlice 3 12 4 30, .okSlice 3 12 4 99, .okSlice 0 0 4 0,
    .ub, .ub, .ub, .ub ]

/-- **Kernel-checked 120-cell Trusted table**: every cell executes unmodified `stepMirFn`. -/
theorem mrS1TrustedObserve_table :
    (List.range mrS1CaseCount).map (mrS1TrustedObserve false) = mrS1TrustedExpectedBasic ∧
    (List.range mrS1CaseCount).map (mrS1TrustedObserve true) = mrS1TrustedExpectedTb := by
  constructor <;> kernel_rfl

/-- Out-of-range Trusted cases are fail-closed `.unsupported`. -/
theorem mrS1TrustedObserve_out_of_range (tb : Bool) (idx : Nat) (h : mrS1CaseCount ≤ idx) :
    mrS1TrustedObserve tb idx = .unsupported := by
  unfold mrS1CaseCount at h
  have hNone : s1CaseFixture? idx = none := by
    unfold s1CaseFixture?
    split <;> first | rfl | omega
  unfold mrS1TrustedObserve
  rw [hNone]

/-- Exact mode-sensitivity predicate: only case `51` (`verus#3633` write through copied
`*mut Guarded` under live `FnEntry`-protected `&Guarded`) flips between `basic` and `treeBorrows`. -/
def s1CaseModeSensitive : Nat → Bool
  | 51 => true
  | _ => false

/-- **Exact Trusted mode-sensitivity `↔`**. -/
theorem mrS1TrustedObserve_mode_sensitivity :
    ∀ idx, idx < mrS1CaseCount →
      (mrS1TrustedObserve false idx ≠ mrS1TrustedObserve true idx ↔
        s1CaseModeSensitive idx = true) := by
  have hB := mrS1TrustedObserve_table.1
  have hT := mrS1TrustedObserve_table.2
  have hAll : ((List.range mrS1CaseCount).all fun idx =>
      decide ((mrS1TrustedExpectedBasic[idx]? ≠ mrS1TrustedExpectedTb[idx]?) ↔
        s1CaseModeSensitive idx = true)) = true := by decide
  intro idx hi
  have cellB : some (mrS1TrustedObserve false idx) = mrS1TrustedExpectedBasic[idx]? := by
    have h' := congrArg (fun l => l[idx]?) hB
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have cellT : some (mrS1TrustedObserve true idx) = mrS1TrustedExpectedTb[idx]? := by
    have h' := congrArg (fun l => l[idx]?) hT
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have hIff := of_decide_eq_true (List.all_eq_true.mp hAll idx (List.mem_range.mpr hi))
  rw [← cellB, ← cellT] at hIff
  simpa [Option.some.injEq] using hIff

/-- Trusted companion checks:
1. invalid surrogate `char` `0xD800` faults with `.ub` (`s1Case30InvalidCharMir`);
2. nested `const_eval_select` as runtime callee faults with `.ub` (`s1Case35NestedSelectMir`);
3. explicitly calling `s1GuardedDrop(&mut g)` mutates `g.0` from `77` to `999` (non-vacuous drop
   sentinel);
4. case `36` (`const_eval_select` with opaque runtime callee `s1::opaque_rt_fn`) literally emits a
   `MirStepNode.extCall` carrying `defPath = "s1::opaque_rt_fn"` (never fuel exhaustion). -/
theorem mrS1Trusted_companions :
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw s1Case30InvalidCharMir []) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw s1Case35NestedSelectMir [s1ConstFn999]) = .ub ∧
    mrS1TrustedObsOf .scalar (s1RunTrustedRaw s1GuardedDropDirectMir [s1GuardedDrop]) = .okScalar 999 ∧
    (∃ req k,
      let s0 := Trusted.Rustc.V2026_06_01.MirSemantics.initMachineStateWithCallees
        s1Case36Mir [] [s1ConstFn999]
      match Nat.repeat (s1TrustedStep s1Case36Mir) 2 (.running s0) with
      | .running s2 =>
        Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn s1Case36Mir s2 = .vis (.inr (.inr (.call req))) k ∧
        req.defPath = "s1::opaque_rt_fn"
      | .done _ => False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · refine ⟨_, _, rfl, rfl⟩

/-- Fault site `(frame depth, blockIdx, stmtIdx)` of the `stepMirFn` step that faults with `.ub`
in a bounded Trusted run (`none` if the run does not fault with UB within `fuel`). Read straight off
the `MachineState` that unmodified `stepMirFn` is about to step (no shadow evaluation). -/
def s1TrustedFaultSiteAux (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Nat → Trusted.Rustc.V2026_06_01.MirSemantics.MachineState → Option (Nat × Nat × Nat)
  | 0, _ => none
  | n + 1, s =>
    match s1TrustedStep body (.running s) with
    | .running s' => s1TrustedFaultSiteAux body n s'
    | .done .ub => some (Trusted.Sequence.length s.memory.callStack, s.frame.blockIdx, s.frame.stmtIdx)
    | .done _ => none

/-- Trusted UB fault site of canonical case `idx` in mode `tb` (same callee image as
`mrS1TrustedObserve`). -/
def s1TrustedFaultSite (tb : Bool) (idx : Nat) : Option (Nat × Nat × Nat) :=
  match s1CaseFixture? idx with
  | none => none
  | some (body, callees) =>
    s1TrustedFaultSiteAux body s1TrustedFuel
      (Trusted.Rustc.V2026_06_01.MirSemantics.initMachineStateWithCallees body []
        (if tb then callees else callees.map s1EraseRetags))

/-- **Anti-masking Trusted UB fault-site locks (BOTH `basic` and `treeBorrows`)**: Trusted UB
carries no message, so a `.ub` cell could fault at an unintended program point and still match
the table. This theorem pins, for ALL 24/24 UB cells (in BOTH `tb = false` and `tb = true`) and
both UB companions, the EXACT `(frame depth, block, statement)` at which unmodified `stepMirFn`
faults:
* `D1` / arity cells (`4..23`, `30`, `32`, `35`) fault at the intrinsic call terminator
  (`bb0`, statement `0` of a statement-free block);
* `40` / `46` fault at the `size_of_val` / `align_of_val` call terminator (`bb0` stmt `6`), not
  while building the raw slice pointer;
* `56` (null), `57` (misaligned), and `59` (`isize::MAX` overflow) fault exactly when the
  `&[u32]` reference is created (`bb0` stmts `7`, `11`, `7`) — NOT at the earlier `offset` (`57`);
* `58` faults at the out-of-bounds read `(*_4)[_5]` (`bb0` stmt `10`);
* `51` faults ONLY in `treeBorrows`, inside the callee frame (depth `1`) at the write
  `(*_3).0 = 88` (stmt `3`), and never in `basic`;
* companions: invalid surrogate `char` `0xD800` faults at the `.cast .transmute` statement
  (`bb0` stmt `3`, before the `three_way_compare` call terminator at stmt `4`, matching MiniRust's
  `s1MrProg30InvalidChar` transmute UB), and nested `const_eval_select` faults at its call
  terminator (`bb0` stmt `2`) under both raw and erased callee lists. -/
theorem mrS1Trusted_ub_fault_site_locks :
    let expected :=
      [(4, some (0, 0, 0)), (5, some (0, 0, 0)), (7, some (0, 0, 0)), (8, some (0, 0, 0)),
       (10, some (0, 0, 0)), (11, some (0, 0, 0)), (13, some (0, 0, 0)), (14, some (0, 0, 0)),
       (16, some (0, 0, 0)), (17, some (0, 0, 0)), (19, some (0, 0, 0)), (20, some (0, 0, 0)),
       (22, some (0, 0, 0)), (23, some (0, 0, 0)), (30, some (0, 0, 0)), (32, some (0, 0, 0)),
       (35, some (0, 0, 0)), (40, some (0, 0, 6)), (46, some (0, 0, 6)), (56, some (0, 0, 7)),
       (57, some (0, 0, 11)), (58, some (0, 0, 10)), (59, some (0, 0, 7))]
    let ubIdxs := [4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 30, 32, 35, 40, 46, 56, 57, 58, 59]
    ubIdxs.map (fun i => (i, s1TrustedFaultSite false i)) = expected ∧
    ubIdxs.map (fun i => (i, s1TrustedFaultSite true i)) = expected ∧
    s1TrustedFaultSite true 51 = some (1, 0, 3) ∧
    s1TrustedFaultSite false 51 = none ∧
    s1TrustedFaultSiteAux s1Case30InvalidCharMir s1TrustedFuel
        (Trusted.Rustc.V2026_06_01.MirSemantics.initMachineStateWithCallees
          s1Case30InvalidCharMir [] []) = some (0, 0, 3) ∧
    s1TrustedFaultSiteAux s1Case35NestedSelectMir s1TrustedFuel
        (Trusted.Rustc.V2026_06_01.MirSemantics.initMachineStateWithCallees
          s1Case35NestedSelectMir [] [s1ConstFn999]) = some (0, 0, 2) ∧
    s1TrustedFaultSiteAux s1Case35NestedSelectMir s1TrustedFuel
        (Trusted.Rustc.V2026_06_01.MirSemantics.initMachineStateWithCallees
          s1Case35NestedSelectMir [] [s1EraseRetags s1ConstFn999]) = some (0, 0, 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## §2. Canonical 60-Case MiniRust Program Suite on `Mach` and `MachTB` (`mrS1Observe`)

Every runnable case executes a real MiniRust `Program` through unmodified `bootProgramM` /
`runToStopM` (`stepM`) over BOTH `BM` (`Mach`) and `TBM` (`MachTB`).
Observation epilogue locals:
- `locId 0` = observation kind (`0 => okScalar a`, `1 => okPair a b`, `2 => okSlice a b c d`)
- `locId 1..4` = payload `u64` values (`a, b, c, d`). -/

section MiniRustPrograms

open MiniRustSpec MiniRustSpec.Gen MiniRustSpec.LibSpecr MiniRustSpec.Interp
open MiniRustSpec.CrossFrameRefAndPanicMR
open MiniRustSpec.WideDstAndMaybeUninitMR

@[reducible] def s1MrI8IntTy : IntType := ⟨.Signed, ⟨1⟩⟩
@[reducible] def s1MrI8Ty : «Type» := .Int s1MrI8IntTy
@[reducible] def s1MrU32IntTy : IntType := ⟨.Unsigned, ⟨4⟩⟩
/-- Genuine MiniRust `char` validity type (`0..0xD800 ∪ 0xE000..0x110000`) via `Type.Enum` +
`Discriminator.Branch` with `.Invalid` fallback: transmuting any surrogate `0xD800..=0xDFFF` or
codepoint `≥ 0x110000` faults with real MiniRust `Type.decodeM` UB, while valid Unicode scalar
values (including `0xE000..=0x10FFFF`) decode cleanly. -/
@[reducible] def s1MrCharTy : «Type» :=
  .Enum
    ⟨[(0, { ty := u32Ty, tagger := ⟨[]⟩ })]⟩
    s1MrU32IntTy
    (.Branch ⟨0⟩ s1MrU32IntTy .Invalid
      ⟨[((0, 0xD800), .Known 0), ((0xE000, 0x110000), .Known 0)]⟩)
    ⟨4⟩ ⟨4⟩
@[reducible] def s1MrPairU32Ty : «Type» :=
  .Tuple [(⟨0⟩, u32Ty), (⟨4⟩, u32Ty)] ⟨⟨8⟩, ⟨4⟩, none⟩ none
@[reducible] def s1MrGuardedTy : «Type» :=
  .Tuple [(⟨0⟩, u32Ty)] ⟨⟨4⟩, ⟨4⟩, none⟩ none
@[reducible] def s1MrGuardedPointee : PointeeInfo :=
  { layout := .Sized ⟨4⟩ ⟨4⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }
@[reducible] def s1MrShrRefGuardedTy : «Type» := .Ptr (.Ref .Immutable s1MrGuardedPointee)
@[reducible] def s1MrMutRefGuardedTy : «Type» := .Ptr (.Ref .Mutable s1MrGuardedPointee)
@[reducible] def s1MrArr4Ty : «Type» := .Array u32Ty 4
@[reducible] def s1MrArr5U8Ty : «Type» := .Array mrU8Ty 5
@[reducible] def s1MrSliceU32MutRefTy : «Type» := .Ptr (.Ref .Mutable mrSliceU32Pointee)
@[reducible] def s1MrOpaqueTraitName : TraitName := ⟨⟨0⟩⟩
@[reducible] def s1MrDynTraitTy : «Type» := .TraitObject s1MrOpaqueTraitName
@[reducible] def s1MrVTablePtrTy : «Type» := .Ptr (.VTablePtr s1MrOpaqueTraitName)

@[reducible] def s1CI8 (n : Int) : ValueExpr := .Constant (.Int n) s1MrI8Ty
@[reducible] def s1CU8 (n : Int) : ValueExpr := .Constant (.Int n) mrU8Ty
@[reducible] def s1I8ToU64 (e : ValueExpr) : ValueExpr :=
  wdToU64 (.UnOp (.Cast (.IntToInt mrU8IntTy)) e)
@[reducible] def s1BoolToU64 (e : ValueExpr) : ValueExpr :=
  .UnOp (.Cast (.Transmute mrU8Ty)) e |> wdToU64

/-- Observation epilogue writing `(kind, a, b, c, d)` into locals `0..4`. -/
def s1Finish (kind : Int) (a b c d : ValueExpr) : List Statement :=
  [.StorageLive (locId 1), .StorageLive (locId 2), .StorageLive (locId 3), .StorageLive (locId 4),
   .Assign (wdLc 0) (cU32 kind),
   .Assign (wdLc 1) a, .Assign (wdLc 2) b, .Assign (wdLc 3) c, .Assign (wdLc 4) d]

def s1FinishScalar (a : ValueExpr) : List Statement :=
  s1Finish 0 a (wdCU64 0) (wdCU64 0) (wdCU64 0)
def s1FinishPair (a b : ValueExpr) : List Statement :=
  s1Finish 1 a b (wdCU64 0) (wdCU64 0)
def s1FinishSlice (l sz al el : ValueExpr) : List Statement :=
  s1Finish 2 l sz al el

/-- Single-block MiniRust program with extra locals starting at `locId 5`. -/
def s1Live (n : Nat) : List Statement := (List.range n).map fun i => .StorageLive (locId (i + 5))

def s1Main (extra : List «Type») (body : List Statement) : Function :=
  mkFn ([(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty),
         (locId 3, mrU64Ty), (locId 4, mrU64Ty)] ++
      (extra.zipIdx.map fun (t, i) => (locId (i + 5), t))) [] (locId 0)
    [(bbId 0, ⟨s1Live extra.length ++ body, exitTerm, .Regular⟩)]

def s1Prog (extra : List «Type») (body : List Statement) : Program :=
  mkProg [(fnId 0, s1Main extra body)]

/-! ### `D1` MiniRust programs (`0..23`) -/

def s1MrProg0 : Program :=
  s1Prog [] (s1FinishPair
    (wdToU64 (.BinOp (.Int .Add) (s1CU8 250) (s1CU8 10)))
    (s1I8ToU64 (.BinOp (.Int .Add) (s1CI8 127) (s1CI8 1))))
def s1MrProg1 : Program :=
  s1Prog [] (s1FinishPair
    (wdToU64 (.BinOp (.Int .Sub) (s1CU8 3) (s1CU8 5)))
    (s1I8ToU64 (.BinOp (.Int .Sub) (s1CI8 (-128)) (s1CI8 1))))
def s1MrProg2 : Program :=
  s1Prog [] (s1FinishPair
    (wdToU64 (.BinOp (.Int .Mul) (s1CU8 20) (s1CU8 20)))
    (s1I8ToU64 (.BinOp (.Int .Mul) (s1CI8 (-128)) (s1CI8 (-1)))))
def s1MrProg3 : Program :=
  s1Prog [] (s1FinishPair
    (wdToU64 (.BinOp (.Int .AddUnchecked) (s1CU8 100) (s1CU8 27)))
    (s1I8ToU64 (.BinOp (.Int .AddUnchecked) (s1CI8 (-50)) (s1CI8 20))))
def s1MrProg4 : Program :=
  s1Prog [] (s1FinishScalar (wdToU64 (.BinOp (.Int .AddUnchecked) (s1CU8 250) (s1CU8 10))))
def s1MrProg5 : Program :=
  s1Prog [] (s1FinishScalar (s1I8ToU64 (.BinOp (.Int .AddUnchecked) (s1CI8 127) (s1CI8 1))))
def s1MrProg6 : Program :=
  s1Prog [] (s1FinishPair
    (wdToU64 (.BinOp (.Int .SubUnchecked) (s1CU8 50) (s1CU8 20)))
    (s1I8ToU64 (.BinOp (.Int .SubUnchecked) (s1CI8 (-10)) (s1CI8 20))))
def s1MrProg7 : Program :=
  s1Prog [] (s1FinishScalar (wdToU64 (.BinOp (.Int .SubUnchecked) (s1CU8 3) (s1CU8 5))))
def s1MrProg8 : Program :=
  s1Prog [] (s1FinishScalar (s1I8ToU64 (.BinOp (.Int .SubUnchecked) (s1CI8 (-128)) (s1CI8 1))))
def s1MrProg9 : Program :=
  s1Prog [] (s1FinishPair
    (wdToU64 (.BinOp (.Int .MulUnchecked) (s1CU8 12) (s1CU8 10)))
    (s1I8ToU64 (.BinOp (.Int .MulUnchecked) (s1CI8 (-6)) (s1CI8 7))))
def s1MrProg10 : Program :=
  s1Prog [] (s1FinishScalar (wdToU64 (.BinOp (.Int .MulUnchecked) (s1CU8 20) (s1CU8 20))))
def s1MrProg11 : Program :=
  s1Prog [] (s1FinishScalar (s1I8ToU64 (.BinOp (.Int .MulUnchecked) (s1CI8 (-128)) (s1CI8 (-1)))))
def s1MrProg12 : Program :=
  s1Prog [] (s1FinishPair
    (s1I8ToU64 (.BinOp (.Int .Div) (s1CI8 (-7)) (s1CI8 2)))
    (wdToU64 (.BinOp (.Int .Div) (s1CU8 250) (s1CU8 10))))
def s1MrProg13 : Program :=
  s1Prog [] (s1FinishScalar (s1I8ToU64 (.BinOp (.Int .Div) (s1CI8 (-7)) (s1CI8 0))))
def s1MrProg14 : Program :=
  s1Prog [] (s1FinishScalar (s1I8ToU64 (.BinOp (.Int .Div) (s1CI8 (-128)) (s1CI8 (-1)))))
def s1MrProg15 : Program :=
  s1Prog [] (s1FinishPair
    (s1I8ToU64 (.BinOp (.Int .Rem) (s1CI8 (-7)) (s1CI8 2)))
    (wdToU64 (.BinOp (.Int .Rem) (s1CU8 253) (s1CU8 10))))
def s1MrProg16 : Program :=
  s1Prog [] (s1FinishScalar (s1I8ToU64 (.BinOp (.Int .Rem) (s1CI8 (-7)) (s1CI8 0))))
def s1MrProg17 : Program :=
  s1Prog [] (s1FinishScalar (s1I8ToU64 (.BinOp (.Int .Rem) (s1CI8 (-128)) (s1CI8 (-1)))))
def s1MrProg18 : Program :=
  s1Prog [] (s1FinishPair
    (wdToU64 (.BinOp (.Int .ShlUnchecked) (s1CU8 3) (cU32 4)))
    (wdToU64 (.BinOp (.Int .ShlUnchecked) (cU32 1) (s1CI8 5))))
def s1MrProg19 : Program :=
  s1Prog [] (s1FinishScalar (wdToU64 (.BinOp (.Int .ShlUnchecked) (s1CU8 1) (cU32 8))))
def s1MrProg20 : Program :=
  s1Prog [] (s1FinishScalar (wdToU64 (.BinOp (.Int .ShlUnchecked) (cU32 1) (s1CI8 (-1)))))
def s1MrProg21 : Program :=
  s1Prog [] (s1FinishPair
    (wdToU64 (.BinOp (.Int .ShrUnchecked) (s1CU8 128) (cU32 1)))
    (s1I8ToU64 (.BinOp (.Int .ShrUnchecked) (s1CI8 (-128)) (cU32 1))))
def s1MrProg22 : Program :=
  s1Prog [] (s1FinishScalar (wdToU64 (.BinOp (.Int .ShrUnchecked) (s1CU8 128) (cU32 8))))
def s1MrProg23 : Program :=
  s1Prog [] (s1FinishScalar (s1I8ToU64 (.BinOp (.Int .ShrUnchecked) (s1CI8 (-128)) (s1CI8 (-1)))))

/-! ### `D2` MiniRust programs (`24..30`) -/

def s1MrProg24 : Program :=
  s1Prog [] (s1FinishPair
    (s1I8ToU64 (.BinOp (.Rel .Cmp) (cU32 3) (cU32 10)))
    (s1I8ToU64 (.BinOp (.Rel .Cmp) (cU32 7) (cU32 7))))
def s1MrProg25 : Program :=
  s1Prog [] (s1FinishPair
    (s1I8ToU64 (.BinOp (.Rel .Cmp) (cU32 10) (cU32 3)))
    (s1I8ToU64 (.BinOp (.Rel .Cmp) (s1CI8 (-1)) (s1CI8 1))))
/-- A `char` operand: the code point is transmuted INTO the genuine MiniRust `char` validity type
`s1MrCharTy` (real `Type.decodeM` validity check — surrogates / `≥ 0x110000` fault) and back to its
`u32` scalar value, which `three_way_compare::<char>` then compares unsigned. -/
@[reducible] def s1MrChar (code : Int) : ValueExpr :=
  .UnOp (.Cast (.Transmute u32Ty)) (.UnOp (.Cast (.Transmute s1MrCharTy)) (cU32 code))

def s1MrProg26 : Program :=
  s1Prog [] (s1FinishPair
    (s1I8ToU64 (.BinOp (.Rel .Cmp) (s1MrChar 0x41) (s1MrChar 0x03BB)))
    (s1I8ToU64 (.BinOp (.Rel .Cmp) (s1MrChar 0x03BB) (s1MrChar 0x41))))
def s1MrProg27 : Program :=
  s1Prog [] (s1FinishPair
    (s1I8ToU64 (.BinOp (.Rel .Cmp) (s1MrChar 0x41) (s1MrChar 0x41)))
    (s1I8ToU64 (.BinOp (.Rel .Cmp) (s1CI8 1) (s1CI8 (-1)))))
def s1MrProg28 : Program :=
  s1Prog [s1MrI8Ty, s1MrI8Ty, s1MrI8Ty, s1MrI8Ty]
    ([.Assign (wdLc 5) (s1CI8 (-1)),
      .Assign (wdLc 6) (s1CI8 1),
      .Assign (wdLc 7) (.BinOp (.Rel .Cmp) (wdLd 5) (wdLd 6)),
      .Assign (wdLc 8) (.BinOp (.Rel .Cmp) (wdLd 5) (wdLd 6))] ++
     s1FinishPair (s1I8ToU64 (wdLd 7)) (s1I8ToU64 (wdLd 8)))

/-- Case 29: stateful non-repeatable `Ord`-like callee mutating `&mut u32`. -/
def s1MrProg29 : Program :=
  let callee := mkFn
    [(locId 0, s1MrI8Ty), (locId 1, mutRefU32Ty), (locId 2, u32Ty), (locId 3, u32Ty), (locId 4, u32Ty)]
    [locId 1, locId 2, locId 3] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 4),
        .Assign (wdLc 4) (.Load (.Deref (wdLd 1) u32Ty)),
        .Assign (.Deref (wdLd 1) u32Ty) (.BinOp (.Int .Add) (wdLd 4) (cU32 1))],
       .Switch (wdLd 4) ⟨[(0, bbId 1)]⟩ (bbId 2), .Regular⟩),
     (bbId 1, ⟨[.Assign (wdLc 0) (s1CI8 (-1))], .Return, .Regular⟩),
     (bbId 2, ⟨[.Assign (wdLc 0) (s1CI8 1)], .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty), (locId 3, mrU64Ty), (locId 4, mrU64Ty),
     (locId 5, u32Ty), (locId 6, s1MrI8Ty), (locId 7, s1MrI8Ty)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 5), .StorageLive (locId 6), .StorageLive (locId 7),
        .Assign (wdLc 5) (cU32 0)],
       .Call (cFn 1) .Rust
         [.ByValue (.AddrOf (wdLc 5) (.Ref .Mutable u32Pointee)), .ByValue (cU32 1), .ByValue (cU32 2)]
         (wdLc 6) (some (bbId 1)) none, .Regular⟩),
     (bbId 1, ⟨[],
       .Call (cFn 1) .Rust
         [.ByValue (.AddrOf (wdLc 5) (.Ref .Mutable u32Pointee)), .ByValue (cU32 1), .ByValue (cU32 2)]
         (wdLc 7) (some (bbId 2)) none, .Regular⟩),
     (bbId 2, ⟨s1FinishPair (s1I8ToU64 (wdLd 6)) (s1I8ToU64 (wdLd 7)), exitTerm, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, callee)]

/-- Case 30 (UB): calling 2-arg `cmp_u32` helper with 1 argument triggers `createFrameM` ABI UB. -/
def s1MrProg30 : Program :=
  let cmpFn := mkFn [(locId 0, s1MrI8Ty), (locId 1, u32Ty), (locId 2, u32Ty)]
    [locId 1, locId 2] (locId 0)
    [(bbId 0, ⟨[.Assign (wdLc 0) (.BinOp (.Rel .Cmp) (wdLd 1) (wdLd 2))], .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty), (locId 3, mrU64Ty), (locId 4, mrU64Ty),
     (locId 5, s1MrI8Ty)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 5)],
       .Call (cFn 1) .Rust [.ByValue (cU32 1)] (wdLc 5) (some (bbId 1)) none, .Regular⟩),
     (bbId 1, ⟨s1FinishScalar (s1I8ToU64 (wdLd 5)), exitTerm, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, cmpFn)]

/-- Transmute `code : u32` into genuine MiniRust `s1MrCharTy` (`0..0xD800 ∪ 0xE000..0x110000`)
and back to `u32`, exercising unmodified MiniRust `Type.decodeM` / `decodeDiscriminantM`. -/
def s1MrProgTransmuteChar (code : Int) : Program :=
  s1Prog [u32Ty, s1MrCharTy]
    ([.Assign (wdLc 5) (cU32 code),
      .Assign (wdLc 6) (.UnOp (.Cast (.Transmute s1MrCharTy)) (wdLd 5))] ++
     s1FinishScalar (wdToU64 (.UnOp (.Cast (.Transmute u32Ty)) (wdLd 6))))

/-- Case 30 companion (UB): invalid surrogate `char` `0xD800` fails real MiniRust `s1MrCharTy`
`Transmute` validity decoding (mirroring `s1Case30InvalidCharMir`'s `.cast .transmute`). -/
def s1MrProg30InvalidChar : Program :=
  s1MrProgTransmuteChar 0xD800

/-! ### `D3` MiniRust programs (`31..48`) -/

/-- Case 31: `ub_checks()` lowered to `Constant (.Bool true) .Bool` (`minimize` session flag). -/
def s1MrProg31 : Program :=
  s1Prog [] (s1FinishScalar (s1BoolToU64 (.Constant (.Bool true) .Bool)))

/-- Case 32 (UB): 0-arg `ub_checks` helper called with 1 spurious arg (`createFrameM` ABI UB). -/
def s1MrProg32 : Program :=
  let ubFn := mkFn [(locId 0, .Bool)] [] (locId 0)
    [(bbId 0, ⟨[.Assign (wdLc 0) (.Constant (.Bool true) .Bool)], .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty), (locId 3, mrU64Ty), (locId 4, mrU64Ty),
     (locId 5, .Bool)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 5)],
       .Call (cFn 1) .Rust [.ByValue (s1CU8 0)] (wdLc 5) (some (bbId 1)) none, .Regular⟩),
     (bbId 1, ⟨s1FinishScalar (s1BoolToU64 (wdLd 5)), exitTerm, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, ubFn)]

/-- Case 33: `const_eval_select` lowered at runtime (`remap_mir_for_const_eval_select`) to a call
to `rt_fn_add(10, 32) = 42` (const branch `999` is fnId 2, uncalled). -/
def s1MrProg33 : Program :=
  let rtFn := mkFn [(locId 0, u32Ty), (locId 1, u32Ty), (locId 2, u32Ty)]
    [locId 1, locId 2] (locId 0)
    [(bbId 0, ⟨[.Assign (wdLc 0) (.BinOp (.Int .Add) (wdLd 1) (wdLd 2))], .Return, .Regular⟩)]
  let constFn := mkFn [(locId 0, u32Ty), (locId 1, u32Ty), (locId 2, u32Ty)]
    [locId 1, locId 2] (locId 0)
    [(bbId 0, ⟨[.Assign (wdLc 0) (cU32 999)], .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty), (locId 3, mrU64Ty), (locId 4, mrU64Ty),
     (locId 5, u32Ty)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 5)],
       .Call (cFn 1) .Rust [.ByValue (cU32 10), .ByValue (cU32 32)] (wdLc 5) (some (bbId 1)) none,
       .Regular⟩),
     (bbId 1, ⟨s1FinishScalar (wdToU64 (wdLd 5)), exitTerm, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, rtFn), (fnId 2, constFn)]

/-- Case 34: `const_eval_select` with runtime intrinsic `wrapping_add::<u8>(250, 10) = 4`. -/
def s1MrProg34 : Program :=
  s1Prog [] (s1FinishScalar (wdToU64 (.BinOp (.Int .Add) (s1CU8 250) (s1CU8 10))))

/-- Case 35 (UB): malformed non-tuple single arg `7u32` passed to 2-arg `rt_fn_add` (`createFrameM` UB). -/
def s1MrProg35 : Program :=
  let rtFn := mkFn [(locId 0, u32Ty), (locId 1, u32Ty), (locId 2, u32Ty)]
    [locId 1, locId 2] (locId 0)
    [(bbId 0, ⟨[.Assign (wdLc 0) (.BinOp (.Int .Add) (wdLd 1) (wdLd 2))], .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty), (locId 3, mrU64Ty), (locId 4, mrU64Ty),
     (locId 5, u32Ty)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 5)],
       .Call (cFn 1) .Rust [.ByValue (cU32 7)] (wdLc 5) (some (bbId 1)) none, .Regular⟩),
     (bbId 1, ⟨s1FinishScalar (wdToU64 (wdLd 5)), exitTerm, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, rtFn)]

/-- Case 35 companion (UB): nested `const_eval_select` (expecting `(argsTuple, constFn, rtFn)`)
called with the unpacked 2-arg `(10u32, 32u32)` tuple from `s1Case35NestedSelectMir` triggers
`createFrameM` ABI arity UB on BOTH `Mach` and `MachTB`. -/
def s1MrProg35NestedSelect : Program :=
  let nestedSelectFn := mkFn
    [(locId 0, u32Ty), (locId 1, s1MrPairU32Ty), (locId 2, unitType), (locId 3, unitType)]
    [locId 1, locId 2, locId 3] (locId 0)
    [(bbId 0, ⟨[.Assign (wdLc 0) (cU32 0)], .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty), (locId 3, mrU64Ty), (locId 4, mrU64Ty),
     (locId 5, u32Ty)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 5)],
       .Call (cFn 1) .Rust [.ByValue (cU32 10), .ByValue (cU32 32)] (wdLc 5) (some (bbId 1)) none,
       .Regular⟩),
     (bbId 1, ⟨s1FinishScalar (wdToU64 (wdLd 5)), exitTerm, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, nestedSelectFn)]

/-- Helper: assemble wide raw pointer over `[10, 20, 30, 40]` at locals `5` (arr), `6` (thin), `7` (wide). -/
def s1MrWideArr (len : Int) : List Statement :=
  [.Assign (wdLc 5) (.Tuple [cU32 10, cU32 20, cU32 30, cU32 40] s1MrArr4Ty),
   .Assign (wdLc 6) (.AddrOf (wdLc 5) (.Raw .None)),
   .Assign (wdLc 7) (.UnOp (.Cast (.Transmute mrWideRawTy)) (.Tuple [wdLd 6, wdCUsize len] mrPairTy))]

def s1MrProg37 : Program :=
  s1Prog [u32Ty, unitType]
    ([.Assign (wdLc 5) (cU32 7), .Assign (wdLc 6) (.Tuple [] unitType)] ++
     s1FinishPair
       (wdToU64 (.UnOp (.ComputeSize u32Ty) (.Tuple [] unitType)))
       (wdToU64 (.UnOp (.ComputeSize unitType) (.Tuple [] unitType))))

def s1MrProg38 : Program :=
  s1Prog [s1MrArr5U8Ty, rawThinTy, mrWideRawTy, mrUsizeTy]
    ([.Assign (wdLc 5) (.Tuple [s1CU8 97, s1CU8 98, s1CU8 99, s1CU8 100, s1CU8 101] s1MrArr5U8Ty),
      .Assign (wdLc 6) (.AddrOf (wdLc 5) (.Raw .None)),
      .Assign (wdLc 7) (.UnOp (.Cast (.Transmute mrWideRawTy)) (.Tuple [wdLd 6, wdCUsize 5] mrPairTy)),
      .Assign (wdLc 8) (.UnOp .GetMetadata (wdLd 7))] ++
     s1FinishPair
       (wdToU64 (.UnOp (.ComputeSize s1MrPairU32Ty) (.Tuple [] unitType)))
       (wdToU64 (.UnOp (.ComputeSize mrStrTy) (wdLd 8))))

def s1MrProg39 : Program :=
  s1Prog [s1MrArr4Ty, rawThinTy, mrWideRawTy, mrWideRawTy]
    (s1MrWideArr 3 ++
     [.Assign (wdLc 8) (.UnOp (.Cast (.Transmute mrWideRawTy)) (.Tuple [wdLd 6, wdCUsize 0] mrPairTy))] ++
     s1FinishPair
       (wdToU64 (.UnOp (.ComputeSize mrSliceU32Ty) (.UnOp .GetMetadata (wdLd 7))))
       (wdToU64 (.UnOp (.ComputeSize mrSliceU32Ty) (.UnOp .GetMetadata (wdLd 8)))))

/-- Case 40 (UB): `size_of_val` on `[u32]` with `len = 2^61` — validated as `&[u32]` (`checkPtrM`
enforces `size ≤ isize::MAX`). -/
def s1MrProg40 : Program :=
  s1Prog [s1MrArr4Ty, rawThinTy, mrWideRawTy, mrSliceU32RefTy]
    (s1MrWideArr 2305843009213693952 ++
     [.Assign (wdLc 8) (.UnOp (.Cast (.Transmute mrSliceU32RefTy)) (wdLd 7))] ++
     s1FinishScalar (wdToU64 (.UnOp (.ComputeSize mrSliceU32Ty) (.UnOp .GetMetadata (wdLd 8)))))

-- Case 42 (`size_of_val` on `dyn Trait`) is evaluated via `s1EvalDynUnOp tb true`.

def s1MrProg43 : Program :=
  s1Prog [] (s1FinishPair
    (wdToU64 (.UnOp (.ComputeAlign u32Ty) (.Tuple [] unitType)))
    (wdToU64 (.UnOp (.ComputeAlign s1MrPairU32Ty) (.Tuple [] unitType))))

def s1MrProg44 : Program :=
  s1Prog [s1MrArr5U8Ty, rawThinTy, mrWideRawTy, mrUsizeTy]
    ([.Assign (wdLc 5) (.Tuple [s1CU8 97, s1CU8 98, s1CU8 99, s1CU8 100, s1CU8 101] s1MrArr5U8Ty),
      .Assign (wdLc 6) (.AddrOf (wdLc 5) (.Raw .None)),
      .Assign (wdLc 7) (.UnOp (.Cast (.Transmute mrWideRawTy)) (.Tuple [wdLd 6, wdCUsize 5] mrPairTy)),
      .Assign (wdLc 8) (.UnOp .GetMetadata (wdLd 7))] ++
     s1FinishPair
       (wdToU64 (.UnOp (.ComputeAlign mrU64Ty) (.Tuple [] unitType)))
       (wdToU64 (.UnOp (.ComputeAlign mrStrTy) (wdLd 8))))

def s1MrProg45 : Program :=
  s1Prog [s1MrArr4Ty, rawThinTy, mrWideRawTy, mrWideRawTy]
    (s1MrWideArr 3 ++
     [.Assign (wdLc 8) (.UnOp (.Cast (.Transmute mrWideRawTy)) (.Tuple [wdLd 6, wdCUsize 0] mrPairTy))] ++
     s1FinishPair
       (wdToU64 (.UnOp (.ComputeAlign mrSliceU32Ty) (.UnOp .GetMetadata (wdLd 7))))
       (wdToU64 (.UnOp (.ComputeAlign mrSliceU32Ty) (.UnOp .GetMetadata (wdLd 8)))))

/-- Case 46 (UB): `align_of_val` on `[u32]` with `len = 2^61` — same `isize::MAX` safety check. -/
def s1MrProg46 : Program :=
  s1Prog [s1MrArr4Ty, rawThinTy, mrWideRawTy, mrSliceU32RefTy]
    (s1MrWideArr 2305843009213693952 ++
     [.Assign (wdLc 8) (.UnOp (.Cast (.Transmute mrSliceU32RefTy)) (wdLd 7))] ++
     s1FinishScalar (wdToU64 (.UnOp (.ComputeAlign mrSliceU32Ty) (.UnOp .GetMetadata (wdLd 8)))))

-- Case 48 (`align_of_val` on `dyn Trait`) is evaluated via `s1EvalDynUnOp tb false`.

/-! ### `D4` MiniRust programs (`49..59`) -/

/-- Non-vacuous MiniRust `Guarded::drop` function (`fnId 2`): writes `999` into `(*_1).0`. -/
def s1MrGuardedDropFn : Function :=
  mkFn [(locId 0, unitType), (locId 1, s1MrMutRefGuardedTy)] [locId 1] (locId 0)
    [(bbId 0, ⟨[.Assign (.Field (.Deref (wdLd 1) s1MrGuardedTy) 0) (cU32 999),
        .Assign (wdLc 0) (.Tuple [] unitType)], .Return, .Regular⟩)]

/-- Non-vacuity companion: explicitly calling `s1MrGuardedDropFn(&mut g)` changes `g.0` to `999`. -/
def s1MrProgGuardedDropDirect : Program :=
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty), (locId 3, mrU64Ty), (locId 4, mrU64Ty),
     (locId 5, s1MrGuardedTy), (locId 6, unitType)] [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 5), .StorageLive (locId 6),
        .Assign (wdLc 5) (.Tuple [cU32 77] s1MrGuardedTy)],
       .Call (cFn 2) .Rust [.ByValue (.AddrOf (wdLc 5) (.Ref .Mutable s1MrGuardedPointee))]
         (wdLc 6) (some (bbId 1)) none, .Regular⟩),
     (bbId 1, ⟨s1FinishScalar (wdToU64 (.Load (.Field (wdLc 5) 0))), exitTerm, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 2, s1MrGuardedDropFn)]

/-- Case 49: copy `*mut Guarded` & `*const Guarded` repeatedly; `s1MrGuardedDropFn` never invoked. -/
def s1MrProg49 : Program :=
  let main := s1Main
    [s1MrGuardedTy, rawThinTy, rawThinTy, rawThinTy, rawThinTy, rawThinTy, rawThinTy, rawThinTy]
    ([.Assign (wdLc 5) (.Tuple [cU32 77] s1MrGuardedTy),
      .Assign (wdLc 6) (.AddrOf (wdLc 5) (.Raw .None)),
      .Assign (wdLc 7) (.AddrOf (wdLc 5) (.Raw .None)),
      .Assign (wdLc 8) (wdLd 6),
      .Assign (wdLc 9) (wdLd 6),
      .Assign (wdLc 10) (wdLd 7),
      .Assign (wdLc 11) (wdLd 7),
      .Assign (wdLc 12) (wdLd 6)] ++
     s1FinishPair
       (wdToU64 (.Load (.Field (.Deref (wdLd 9) s1MrGuardedTy) 0)))
       (wdToU64 (.Load (.Field (.Deref (wdLd 11) s1MrGuardedTy) 0))))
  mkProg [(fnId 0, main), (fnId 2, s1MrGuardedDropFn)]

/-- Case 50: under live `FnEntry`-protected `&Guarded`, copying sibling `*mut Guarded` succeeds in
both `Mach` and `MachTB`. -/
def s1MrProg50 : Program :=
  let callee := mkFn
    [(locId 0, u32Ty), (locId 1, s1MrShrRefGuardedTy), (locId 2, rawThinTy),
     (locId 3, rawThinTy), (locId 4, rawThinTy)] [locId 1, locId 2] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 3), .StorageLive (locId 4),
        .Validate (wdLc 1) true,
        .Assign (wdLc 3) (wdLd 2),
        .Assign (wdLc 4) (wdLd 2),
        .Assign (wdLc 0) (.Load (.Field (.Deref (wdLd 1) s1MrGuardedTy) 0))],
       .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty), (locId 3, mrU64Ty), (locId 4, mrU64Ty),
     (locId 5, s1MrGuardedTy), (locId 6, rawThinTy), (locId 7, s1MrShrRefGuardedTy), (locId 8, u32Ty)]
    [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 5), .StorageLive (locId 6), .StorageLive (locId 7),
        .StorageLive (locId 8),
        .Assign (wdLc 5) (.Tuple [cU32 77] s1MrGuardedTy),
        .Assign (wdLc 6) (.AddrOf (wdLc 5) (.Raw .None)),
        .Assign (wdLc 7) (.AddrOf (.Deref (wdLd 6) s1MrGuardedTy) (.Ref .Immutable s1MrGuardedPointee))],
       .Call (cFn 1) .Rust [.ByValue (wdLd 7), .ByValue (wdLd 6)] (wdLc 8) (some (bbId 1)) none,
       .Regular⟩),
     (bbId 1, ⟨s1FinishScalar (wdToU64 (wdLd 8)), exitTerm, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, callee), (fnId 2, s1MrGuardedDropFn)]

/-- Case 51 (mode-sensitive): under live `FnEntry`-protected `&Guarded`, copying sibling
`*mut Guarded` and writing `(*_3).0 = 88` returns `88` on `Mach` and faults with UB on `MachTB`. -/
def s1MrProg51 : Program :=
  let callee := mkFn
    [(locId 0, u32Ty), (locId 1, s1MrShrRefGuardedTy), (locId 2, rawThinTy), (locId 3, rawThinTy)]
    [locId 1, locId 2] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 3),
        .Validate (wdLc 1) true,
        .Assign (wdLc 3) (wdLd 2),
        .Assign (.Field (.Deref (wdLd 3) s1MrGuardedTy) 0) (cU32 88),
        .Assign (wdLc 0) (.Load (.Field (.Deref (wdLd 3) s1MrGuardedTy) 0))],
       .Return, .Regular⟩)]
  let main := mkFn
    [(locId 0, u32Ty), (locId 1, mrU64Ty), (locId 2, mrU64Ty), (locId 3, mrU64Ty), (locId 4, mrU64Ty),
     (locId 5, s1MrGuardedTy), (locId 6, rawThinTy), (locId 7, s1MrShrRefGuardedTy), (locId 8, u32Ty)]
    [] (locId 0)
    [(bbId 0, ⟨[.StorageLive (locId 5), .StorageLive (locId 6), .StorageLive (locId 7),
        .StorageLive (locId 8),
        .Assign (wdLc 5) (.Tuple [cU32 77] s1MrGuardedTy),
        .Assign (wdLc 6) (.AddrOf (wdLc 5) (.Raw .None)),
        .Assign (wdLc 7) (.AddrOf (.Deref (wdLd 6) s1MrGuardedTy) (.Ref .Immutable s1MrGuardedPointee))],
       .Call (cFn 1) .Rust [.ByValue (wdLd 7), .ByValue (wdLd 6)] (wdLc 8) (some (bbId 1)) none,
       .Regular⟩),
     (bbId 1, ⟨s1FinishScalar (wdToU64 (wdLd 8)), exitTerm, .Regular⟩)]
  mkProg [(fnId 0, main), (fnId 1, callee), (fnId 2, s1MrGuardedDropFn)]

/-- Case 52: dropping `*mut Guarded` local (`Deinit`) leaves `Guarded(77)` untouched and readable. -/
def s1MrProg52 : Program :=
  let main := s1Main [s1MrGuardedTy, rawThinTy, rawThinTy]
    ([.Assign (wdLc 5) (.Tuple [cU32 77] s1MrGuardedTy),
      .Assign (wdLc 6) (.AddrOf (wdLc 5) (.Raw .None)),
      .Assign (wdLc 7) (.AddrOf (wdLc 5) (.Raw .None)),
      .Deinit (wdLc 6)] ++
     s1FinishScalar (wdToU64 (.Load (.Field (.Deref (wdLd 7) s1MrGuardedTy) 0))))
  mkProg [(fnId 0, main), (fnId 2, s1MrGuardedDropFn)]

/-- Case 52 non-vacuity companion (UB): identical `.Deinit (wdLc 6)` on `*mut Guarded` local as
`s1MrProg52`, followed by loading the de-initialized local `wdLd 6` -> faults with real MiniRust
`typedLoadM` UB on BOTH `Mach` and `MachTB` (proving `s1MrProg52`'s `.Deinit` genuinely
uninitializes the raw-pointer local without dropping `Guarded`). -/
def s1MrProg52ReadDroppedUb : Program :=
  let main := s1Main [s1MrGuardedTy, rawThinTy, rawThinTy]
    ([.Assign (wdLc 5) (.Tuple [cU32 77] s1MrGuardedTy),
      .Assign (wdLc 6) (.AddrOf (wdLc 5) (.Raw .None)),
      .Assign (wdLc 7) (.AddrOf (wdLc 5) (.Raw .None)),
      .Deinit (wdLc 6)] ++
     s1FinishScalar (wdToU64 (.Load (.Field (.Deref (wdLd 6) s1MrGuardedTy) 0))))
  mkProg [(fnId 0, main), (fnId 2, s1MrGuardedDropFn)]

/-- Case 53 (`slice::from_raw_parts` positive immutable). -/
def s1MrProg53 : Program :=
  s1Prog [s1MrArr4Ty, rawThinTy, mrWideRawTy, mrSliceU32RefTy, mrUsizeTy]
    (s1MrWideArr 3 ++
     [.Assign (wdLc 8) (.UnOp (.Cast (.Transmute mrSliceU32RefTy)) (wdLd 7)),
      .Assign (wdLc 9) (.UnOp .GetMetadata (wdLd 8))] ++
     s1FinishSlice
       (wdToU64 (wdLd 9))
       (wdToU64 (.UnOp (.ComputeSize mrSliceU32Ty) (wdLd 9)))
       (wdToU64 (.UnOp (.ComputeAlign mrSliceU32Ty) (wdLd 9)))
       (wdToU64 (.Load (.Index (.Deref (wdLd 8) mrSliceU32Ty) (wdCUsize 2)))))

/-- Case 54 (`slice::from_raw_parts_mut` positive mutable). -/
def s1MrProg54 : Program :=
  s1Prog [s1MrArr4Ty, rawThinTy, mrWideRawTy, s1MrSliceU32MutRefTy, mrUsizeTy]
    (s1MrWideArr 3 ++
     [.Assign (wdLc 8) (.UnOp (.Cast (.Transmute s1MrSliceU32MutRefTy)) (wdLd 7)),
      .Assign (.Index (.Deref (wdLd 8) mrSliceU32Ty) (wdCUsize 1)) (cU32 99),
      .Assign (wdLc 9) (.UnOp .GetMetadata (wdLd 8))] ++
     s1FinishSlice
       (wdToU64 (wdLd 9))
       (wdToU64 (.UnOp (.ComputeSize mrSliceU32Ty) (wdLd 9)))
       (wdToU64 (.UnOp (.ComputeAlign mrSliceU32Ty) (wdLd 9)))
       (wdToU64 (.Load (.Index (.Deref (wdLd 8) mrSliceU32Ty) (wdCUsize 1)))))

/-- Case 55 (`slice::from_raw_parts` positive empty `len = 0`). -/
def s1MrProg55 : Program :=
  s1Prog [s1MrArr4Ty, rawThinTy, mrWideRawTy, mrSliceU32RefTy, mrUsizeTy]
    (s1MrWideArr 0 ++
     [.Assign (wdLc 8) (.UnOp (.Cast (.Transmute mrSliceU32RefTy)) (wdLd 7)),
      .Assign (wdLc 9) (.UnOp .GetMetadata (wdLd 8))] ++
     s1FinishSlice
       (wdToU64 (wdLd 9))
       (wdToU64 (.UnOp (.ComputeSize mrSliceU32Ty) (wdLd 9)))
       (wdToU64 (.UnOp (.ComputeAlign mrSliceU32Ty) (wdLd 9)))
       (wdCU64 0))

/-- Case 56 (UB): null data pointer to `&[u32]` even with `len = 0`. -/
def s1MrProg56 : Program :=
  s1Prog [rawThinTy, mrWideRawTy, mrSliceU32RefTy]
    ([.Assign (wdLc 5) (.Constant (.PointerWithoutProvenance 0) rawThinTy),
      .Assign (wdLc 6) (.UnOp (.Cast (.Transmute mrWideRawTy)) (.Tuple [wdLd 5, wdCUsize 0] mrPairTy)),
      .Assign (wdLc 7) (.UnOp (.Cast (.Transmute mrSliceU32RefTy)) (wdLd 6))] ++
     s1FinishScalar (wdToU64 (.UnOp .GetMetadata (wdLd 7))))

/-- Case 57 (UB): misaligned data pointer (`base + 2` for `&[u32]`). -/
def s1MrProg57 : Program :=
  s1Prog [mrU64Ty, rawThinTy, mrWideRawTy, mrSliceU32RefTy]
    ([.Assign (wdLc 5) (wdCU64 0),
      .Assign (wdLc 6) (ptrOff false (.AddrOf (wdLc 5) (.Raw .None)) 2),
      .Assign (wdLc 7) (.UnOp (.Cast (.Transmute mrWideRawTy)) (.Tuple [wdLd 6, wdCUsize 1] mrPairTy)),
      .Assign (wdLc 8) (.UnOp (.Cast (.Transmute mrSliceU32RefTy)) (wdLd 7))] ++
     s1FinishScalar (wdToU64 (.UnOp .GetMetadata (wdLd 8))))

/-- Case 58 (UB): OOB element access `slice[3]` when `len = 3`. -/
def s1MrProg58 : Program :=
  s1Prog [s1MrArr4Ty, rawThinTy, mrWideRawTy, mrSliceU32RefTy]
    (s1MrWideArr 3 ++
     [.Assign (wdLc 8) (.UnOp (.Cast (.Transmute mrSliceU32RefTy)) (wdLd 7))] ++
     s1FinishScalar (wdToU64 (.Load (.Index (.Deref (wdLd 8) mrSliceU32Ty) (wdCUsize 3)))))

/-- Case 59 (UB): overflowing length `len = 2^61` for `&[u32]`. -/
def s1MrProg59 : Program :=
  s1Prog [s1MrArr4Ty, rawThinTy, mrWideRawTy, mrSliceU32RefTy]
    (s1MrWideArr 2305843009213693952 ++
     [.Assign (wdLc 8) (.UnOp (.Cast (.Transmute mrSliceU32RefTy)) (wdLd 7))] ++
     s1FinishScalar (wdToU64 (.UnOp (.ComputeSize mrSliceU32Ty) (.UnOp .GetMetadata (wdLd 8)))))

/-! ### MiniRust Observer (`mrS1Observe`) -/

def s1ReadLocalM {M : Type} [Memory M] [MemoryOps M] (m : Machine M) (loc : Nat) :
    Option (Value M) :=
  match evalPlaceM m (.Local (locId loc)) with
  | .ok ((place, ty), m1) =>
    match placeLoadM m1 place ty with
    | .ok (v, _) => some v
    | .error _ => none
  | .error _ => none

def s1ReadNatM {M : Type} [Memory M] [MemoryOps M] (m : Machine M) (loc : Nat) : Option Nat :=
  match s1ReadLocalM m loc with
  | some (.Int i) => if 0 ≤ i then some i.toNat else none
  | _ => none

def s1ObsOfStop : Stop → MrS1Obs
  | .ub _ => .ub
  | .specPanic _ => .specPanic
  | _ => .unsupported

/-- Cases 42 / 48 (honest `.unsupported` boundary): real unmodified `evalUnOpM` on
`ComputeSize (.TraitObject _)` / `ComputeAlign (.TraitObject _)` with no machine vtable table
(`m = none`) hits `Interp`'s own
`unsupported "eval_un_op UnOp::ComputeSize/ComputeAlign for vtable pointer metadata"`. -/
def s1EvalDynUnOp (tb : Bool) (isSize : Bool) : MrS1Obs :=
  let op : UnOp := if isSize then .ComputeSize s1MrDynTraitTy else .ComputeAlign s1MrDynTraitTy
  if tb then
    match evalUnOpM (M := TBM) op
      (.Ptr { thin_pointer := { addr := 0, provenance := none }, metadata := none },
        s1MrVTablePtrTy) none with
    | .error s => s1ObsOfStop s
    | .ok _ => .specPanic
  else
    match evalUnOpM (M := BM) op
      (.Ptr { thin_pointer := { addr := 0, provenance := none }, metadata := none },
        s1MrVTablePtrTy) none with
    | .error s => s1ObsOfStop s
    | .ok _ => .specPanic

def s1DecodeObsM {M : Type} [Memory M] [MemoryOps M] (m : Machine M) : MrS1Obs :=
  match s1ReadNatM m 0 with
  | some 0 => match s1ReadNatM m 1 with | some a => .okScalar a | none => .unsupported
  | some 1 => match s1ReadNatM m 1, s1ReadNatM m 2 with
    | some a, some b => .okPair a b
    | _, _ => .unsupported
  | some 2 => match s1ReadNatM m 1, s1ReadNatM m 2, s1ReadNatM m 3, s1ReadNatM m 4 with
    | some l, some sz, some al, some el => .okSlice l sz al el
    | _, _, _, _ => .unsupported
  | _ => .unsupported

def s1RunM {M : Type} [Memory M] [MemoryOps M] (params : Memory.Params M)
    (prog : Program) (fuel : Nat := 140) : MrS1Obs :=
  match bootProgramM (M := M) params prog with
  | .error s => s1ObsOfStop s
  | .ok m0 =>
    match runToStopM fuel m0 with
    | .error (.machineStop, mF) => s1DecodeObsM mF
    | .error (s, _) => s1ObsOfStop s
    | .ok _ => .unsupported

def s1Run (tb : Bool) (prog : Program) : MrS1Obs :=
  if tb then s1RunM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) prog
  else s1RunM (M := BM) () prog

/-- Raw MiniRust `Stop` returned by booting and stepping `prog` on `Mach` (`tb = false`) or
`MachTB` (`tb = true`), or `none` if fuel is exhausted without stopping (used for anti-masking
UB and boundary reason locks). -/
def s1RawStopM {M : Type} [Memory M] [MemoryOps M] (params : Memory.Params M)
    (prog : Program) (fuel : Nat := 140) : Option Stop :=
  match bootProgramM (M := M) params prog with
  | .error s => some s
  | .ok m0 =>
    match runToStopM fuel m0 with
    | .error (s, _) => some s
    | .ok _ => none

def s1RawStop (tb : Bool) (prog : Program) : Option Stop :=
  if tb then s1RawStopM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) prog
  else s1RawStopM (M := BM) () prog

/-- Raw `Stop` of `evalUnOpM` on `dyn Trait` (`ComputeSize` / `ComputeAlign`) with `m = none`. -/
def s1RawDynUnOpStop (tb : Bool) (isSize : Bool) : Option Stop :=
  let op : UnOp := if isSize then .ComputeSize s1MrDynTraitTy else .ComputeAlign s1MrDynTraitTy
  if tb then
    match evalUnOpM (M := TBM) op
      (.Ptr { thin_pointer := { addr := 0, provenance := none }, metadata := none },
        s1MrVTablePtrTy) none with
    | .error s => some s
    | .ok _ => none
  else
    match evalUnOpM (M := BM) op
      (.Ptr { thin_pointer := { addr := 0, provenance := none }, metadata := none },
        s1MrVTablePtrTy) none with
    | .error s => some s
    | .ok _ => none

/-- MiniRust program of each runnable canonical case (`none` ONLY for the 5 honest
`.unsupported` boundaries: case `36` opaque unlinked callee, cases `41`/`47` `extern type` which
has no `Gen.«Type»` constructor, cases `42`/`48` `dyn Trait` evaluated via `s1EvalDynUnOp` ->
`evalUnOpM ... none`, and out-of-range `idx ≥ 60`). -/
def mrS1Prog? : Nat → Option Program
  | 0 => some s1MrProg0   | 1 => some s1MrProg1   | 2 => some s1MrProg2
  | 3 => some s1MrProg3   | 4 => some s1MrProg4   | 5 => some s1MrProg5
  | 6 => some s1MrProg6   | 7 => some s1MrProg7   | 8 => some s1MrProg8
  | 9 => some s1MrProg9   | 10 => some s1MrProg10 | 11 => some s1MrProg11
  | 12 => some s1MrProg12 | 13 => some s1MrProg13 | 14 => some s1MrProg14
  | 15 => some s1MrProg15 | 16 => some s1MrProg16 | 17 => some s1MrProg17
  | 18 => some s1MrProg18 | 19 => some s1MrProg19 | 20 => some s1MrProg20
  | 21 => some s1MrProg21 | 22 => some s1MrProg22 | 23 => some s1MrProg23
  | 24 => some s1MrProg24 | 25 => some s1MrProg25 | 26 => some s1MrProg26
  | 27 => some s1MrProg27 | 28 => some s1MrProg28 | 29 => some s1MrProg29
  | 30 => some s1MrProg30 | 31 => some s1MrProg31 | 32 => some s1MrProg32
  | 33 => some s1MrProg33 | 34 => some s1MrProg34 | 35 => some s1MrProg35
  | 36 => none
  | 37 => some s1MrProg37 | 38 => some s1MrProg38 | 39 => some s1MrProg39
  | 40 => some s1MrProg40 | 41 => none            | 42 => none
  | 43 => some s1MrProg43 | 44 => some s1MrProg44 | 45 => some s1MrProg45
  | 46 => some s1MrProg46 | 47 => none            | 48 => none
  | 49 => some s1MrProg49 | 50 => some s1MrProg50 | 51 => some s1MrProg51
  | 52 => some s1MrProg52 | 53 => some s1MrProg53 | 54 => some s1MrProg54
  | 55 => some s1MrProg55 | 56 => some s1MrProg56 | 57 => some s1MrProg57
  | 58 => some s1MrProg58 | 59 => some s1MrProg59
  | _ => none

/-- **Real MiniRust observer**: `tb = false` runs on `Mach` (`BasicMemory<x86_64>`), `tb = true`
on `MachTB` (`TreeBorrowsMemory<x86_64>`, `implicit_writes = true`); cases `42`/`48` execute real
`evalUnOpM (.ComputeSize/.ComputeAlign (.TraitObject _)) ... none`; fail-closed `.unsupported` for
unrepresentable boundaries (`36`, `41`, `47`) and `idx ≥ 60`. -/
def mrS1Observe (tb : Bool) (idx : Nat) : MrS1Obs :=
  match idx with
  | 42 => s1EvalDynUnOp tb true
  | 48 => s1EvalDynUnOp tb false
  | _ =>
    match mrS1Prog? idx with
    | none => .unsupported
    | some p => s1Run tb p

end MiniRustPrograms

/-- Frozen expected MiniRust table for `tb = false` (`Mach`). -/
def mrS1ExpectedBasic : List MrS1Obs := mrS1TrustedExpectedBasic

/-- Frozen expected MiniRust table for `tb = true` (`MachTB`). -/
def mrS1ExpectedTb : List MrS1Obs := mrS1TrustedExpectedTb

private theorem list_map_range_add {α : Type} (f : Nat → α) (a b : Nat) :
    (List.range (a + b)).map f =
      (List.range a).map f ++ (List.range b).map (fun i => f (a + i)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

private theorem mrS1Observe_table_chunk0_b :
    (List.range 12).map (fun i => mrS1Observe false i) = mrS1ExpectedBasic.take 12 := by kernel_rfl
private theorem mrS1Observe_table_chunk1_b :
    (List.range 12).map (fun i => mrS1Observe false (12 + i)) = (mrS1ExpectedBasic.drop 12).take 12 := by kernel_rfl
private theorem mrS1Observe_table_chunk2_b :
    (List.range 12).map (fun i => mrS1Observe false (24 + i)) = (mrS1ExpectedBasic.drop 24).take 12 := by kernel_rfl
private theorem mrS1Observe_table_chunk3_b :
    (List.range 12).map (fun i => mrS1Observe false (36 + i)) = (mrS1ExpectedBasic.drop 36).take 12 := by kernel_rfl
private theorem mrS1Observe_table_chunk4_b :
    (List.range 12).map (fun i => mrS1Observe false (48 + i)) = mrS1ExpectedBasic.drop 48 := by kernel_rfl

private theorem mrS1Observe_table_chunk0_t :
    (List.range 12).map (fun i => mrS1Observe true i) = mrS1ExpectedTb.take 12 := by kernel_rfl
private theorem mrS1Observe_table_chunk1_t :
    (List.range 12).map (fun i => mrS1Observe true (12 + i)) = (mrS1ExpectedTb.drop 12).take 12 := by kernel_rfl
private theorem mrS1Observe_table_chunk2_t :
    (List.range 12).map (fun i => mrS1Observe true (24 + i)) = (mrS1ExpectedTb.drop 24).take 12 := by kernel_rfl
private theorem mrS1Observe_table_chunk3_t :
    (List.range 12).map (fun i => mrS1Observe true (36 + i)) = (mrS1ExpectedTb.drop 36).take 12 := by kernel_rfl
private theorem mrS1Observe_table_chunk4_t :
    (List.range 12).map (fun i => mrS1Observe true (48 + i)) = mrS1ExpectedTb.drop 48 := by kernel_rfl

/-- **Kernel-checked 120-cell MiniRust table** (`60` cases × `Mach` / `MachTB`). -/
theorem mrS1Observe_table :
    (List.range mrS1CaseCount).map (mrS1Observe false) = mrS1ExpectedBasic ∧
    (List.range mrS1CaseCount).map (mrS1Observe true) = mrS1ExpectedTb := by
  have hCombine : ∀ (f : Nat → MrS1Obs) (exp : List MrS1Obs),
      (List.range 12).map (fun i => f i) = exp.take 12 →
      (List.range 12).map (fun i => f (12 + i)) = (exp.drop 12).take 12 →
      (List.range 12).map (fun i => f (24 + i)) = (exp.drop 24).take 12 →
      (List.range 12).map (fun i => f (36 + i)) = (exp.drop 36).take 12 →
      (List.range 12).map (fun i => f (48 + i)) = exp.drop 48 →
      (List.range 60).map f = exp := by
    intro f exp h0 h1 h2 h3 h4
    have h60 : (60 : Nat) = (((12 + 12) + 12) + 12) + 12 := rfl
    rw [h60, list_map_range_add, list_map_range_add, list_map_range_add, list_map_range_add]
    rw [h0, h1, h2, h3, h4]
    have hJoin : ∀ (l : List MrS1Obs),
        l.take 12 ++ (l.drop 12).take 12 ++ (l.drop 24).take 12 ++
          (l.drop 36).take 12 ++ l.drop 48 = l := by
      intro l
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      have s4 : (l.drop 36).take 12 ++ l.drop 48 = l.drop 36 := by
        rw [show l.drop 48 = (l.drop 36).drop 12 by rw [List.drop_drop], List.take_append_drop]
      have s3 : (l.drop 24).take 12 ++ l.drop 36 = l.drop 24 := by
        rw [show l.drop 36 = (l.drop 24).drop 12 by rw [List.drop_drop], List.take_append_drop]
      have s2 : (l.drop 12).take 12 ++ l.drop 24 = l.drop 12 := by
        rw [show l.drop 24 = (l.drop 12).drop 12 by rw [List.drop_drop], List.take_append_drop]
      rw [s4, s3, s2, List.take_append_drop]
    exact hJoin exp
  exact ⟨hCombine _ _ mrS1Observe_table_chunk0_b mrS1Observe_table_chunk1_b
      mrS1Observe_table_chunk2_b mrS1Observe_table_chunk3_b mrS1Observe_table_chunk4_b,
    hCombine _ _ mrS1Observe_table_chunk0_t mrS1Observe_table_chunk1_t
      mrS1Observe_table_chunk2_t mrS1Observe_table_chunk3_t mrS1Observe_table_chunk4_t⟩

/-- Out-of-range MiniRust cases are fail-closed `.unsupported`. -/
theorem mrS1Observe_out_of_range (tb : Bool) (idx : Nat) (h : mrS1CaseCount ≤ idx) :
    mrS1Observe tb idx = .unsupported := by
  unfold mrS1CaseCount at h
  have hNone : mrS1Prog? idx = none := by
    unfold mrS1Prog?
    split <;> first | rfl | omega
  unfold mrS1Observe
  split
  · omega
  · omega
  · rw [hNone]

/-- Lookup helper: every in-range Trusted cell equals its frozen expected table entry. -/
theorem mrS1TrustedObserve_eq_expected (tb : Bool) (idx : Nat) (hi : idx < mrS1CaseCount) :
    mrS1TrustedObserve tb idx =
      (if tb then mrS1TrustedExpectedTb else mrS1TrustedExpectedBasic).getD idx .unsupported := by
  cases tb
  · have hT := congrArg (fun l => l[idx]?) mrS1TrustedObserve_table.1
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at hT
    simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, ← hT]; rfl
  · have hT := congrArg (fun l => l[idx]?) mrS1TrustedObserve_table.2
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at hT
    simp only [↓reduceIte, List.getD_eq_getElem?_getD, ← hT]; rfl

/-- **Exact MiniRust mode-sensitivity `↔`**: only case `51` flips between `Mach` and `MachTB`. -/
theorem mrS1Observe_mode_sensitivity :
    ∀ idx, idx < mrS1CaseCount →
      (mrS1Observe false idx ≠ mrS1Observe true idx ↔ s1CaseModeSensitive idx = true) := by
  have hB := mrS1Observe_table.1
  have hT := mrS1Observe_table.2
  have hAll : ((List.range mrS1CaseCount).all fun idx =>
      decide ((mrS1ExpectedBasic[idx]? ≠ mrS1ExpectedTb[idx]?) ↔
        s1CaseModeSensitive idx = true)) = true := by decide
  intro idx hi
  have cellB : some (mrS1Observe false idx) = mrS1ExpectedBasic[idx]? := by
    have h' := congrArg (fun l => l[idx]?) hB
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have cellT : some (mrS1Observe true idx) = mrS1ExpectedTb[idx]? := by
    have h' := congrArg (fun l => l[idx]?) hT
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have hIff := of_decide_eq_true (List.all_eq_true.mp hAll idx (List.mem_range.mpr hi))
  rw [← cellB, ← cellT] at hIff
  simpa [Option.some.injEq] using hIff

/-- **Universal MiniRust ↔ Trusted agreement** across ALL `tb : Bool` and ALL `idx : Nat`. -/
theorem mrS1_trusted_agreement (tb : Bool) (idx : Nat) :
    mrS1Observe tb idx = mrS1TrustedObserve tb idx := by
  by_cases hi : idx < mrS1CaseCount
  · cases tb
    · have hM := congrArg (fun l => l[idx]?) mrS1Observe_table.1
      have hT := congrArg (fun l => l[idx]?) mrS1TrustedObserve_table.1
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at hM hT
      exact Option.some.inj (hM.trans hT.symm)
    · have hM := congrArg (fun l => l[idx]?) mrS1Observe_table.2
      have hT := congrArg (fun l => l[idx]?) mrS1TrustedObserve_table.2
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at hM hT
      exact Option.some.inj (hM.trans hT.symm)
  · have hGe : mrS1CaseCount ≤ idx := Nat.le_of_not_lt hi
    rw [mrS1Observe_out_of_range tb idx hGe, mrS1TrustedObserve_out_of_range tb idx hGe]

/-- MiniRust companion checks (matching all 3 Trusted companions + `s1MrCharTy` boundary
non-vacuity + Case 52 `.Deinit` read-dropped non-vacuity on BOTH `Mach` and `MachTB`):
1. Invalid surrogate `char` `0xD800` (and `0xDFFF`, `0x110000`) faults with real `Type.decodeM` UB,
   while valid upper-plane `char`s (`0xE000`, `0x10FFFF`) decode cleanly;
2. Nested `const_eval_select` companion (`s1MrProg35NestedSelect`) faults with `createFrameM` UB;
3. Non-vacuous `Guarded::drop` sentinel (`s1MrProgGuardedDropDirect`) returns `okScalar 999`;
4. Non-vacuous Case 52 `.Deinit` companion (`s1MrProg52ReadDroppedUb`) faults with UB on BOTH modes. -/
theorem mrS1_companions :
    s1Run false s1MrProg30InvalidChar = .ub ∧ s1Run true s1MrProg30InvalidChar = .ub ∧
    s1Run false (s1MrProgTransmuteChar 0xE000) = .okScalar 0xE000 ∧
    s1Run false (s1MrProgTransmuteChar 0x10FFFF) = .okScalar 0x10FFFF ∧
    s1Run false (s1MrProgTransmuteChar 0xDFFF) = .ub ∧
    s1Run false (s1MrProgTransmuteChar 0x110000) = .ub ∧
    s1Run false s1MrProg35NestedSelect = .ub ∧ s1Run true s1MrProg35NestedSelect = .ub ∧
    s1Run false s1MrProgGuardedDropDirect = .okScalar 999 ∧
    s1Run true s1MrProgGuardedDropDirect = .okScalar 999 ∧
    s1Run false s1MrProg52ReadDroppedUb = .ub ∧ s1Run true s1MrProg52ReadDroppedUb = .ub := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **Anti-masking MiniRust UB and `.unsupported` reason locks (100% constructive)**:
locks the EXACT upstream MiniRust `Stop` constructor and error message for EVERY SINGLE UB cell in
the 60-case matrix (`4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 30, 32, 35, 40, 46,
51 [MachTB], 56, 57, 58, 59` — all 24/24 UB cells!), all 3 UB companions (`s1MrProg30InvalidChar`,
`s1MrProg35NestedSelect`, `s1MrProg52ReadDroppedUb`), AND both `evalUnOpM` honest `.unsupported`
boundaries (`42`, `48`) on BOTH `BM` and `TBM`. Prevents any wrong-reason UB or boundary masking! -/
theorem mr_ub_and_boundary_reason_locks :
    s1RawStop false s1MrProg4 = some (.ub "overflow in unchecked add") ∧
    s1RawStop false s1MrProg5 = some (.ub "overflow in unchecked add") ∧
    s1RawStop false s1MrProg7 = some (.ub "overflow in unchecked sub") ∧
    s1RawStop false s1MrProg8 = some (.ub "overflow in unchecked sub") ∧
    s1RawStop false s1MrProg10 = some (.ub "overflow in unchecked mul") ∧
    s1RawStop false s1MrProg11 = some (.ub "overflow in unchecked mul") ∧
    s1RawStop false s1MrProg13 = some (.ub "division by zero") ∧
    s1RawStop false s1MrProg14 = some (.ub "overflow in division") ∧
    s1RawStop false s1MrProg16 = some (.ub "modulus of remainder is zero") ∧
    s1RawStop false s1MrProg17 = some (.ub "overflow in remainder") ∧
    s1RawStop false s1MrProg19 = some (.ub "overflow in unchecked shift") ∧
    s1RawStop false s1MrProg20 = some (.ub "overflow in unchecked shift") ∧
    s1RawStop false s1MrProg22 = some (.ub "overflow in unchecked shift") ∧
    s1RawStop false s1MrProg23 = some (.ub "overflow in unchecked shift") ∧
    s1RawStop false s1MrProg30 = some (.ub "call ABI violation: number of arguments does not agree") ∧
    s1RawStop false s1MrProg30InvalidChar = some (.ub "transmuted value is not valid at new type") ∧
    s1RawStop false s1MrProg32 = some (.ub "call ABI violation: number of arguments does not agree") ∧
    s1RawStop false s1MrProg35 = some (.ub "call ABI violation: number of arguments does not agree") ∧
    s1RawStop false s1MrProg35NestedSelect = some (.ub "call ABI violation: number of arguments does not agree") ∧
    s1RawStop false s1MrProg40 = some (.ub "Value::Ptr: total size exeeds isize::MAX") ∧
    s1RawStop false s1MrProg46 = some (.ub "Value::Ptr: total size exeeds isize::MAX") ∧
    s1RawStop true s1MrProg51 = some (.ub "Tree Borrows: foreign write of protected Frozen reference which had a local read") ∧
    s1RawStop false s1MrProg52ReadDroppedUb = some (.ub "load at type but the data in memory violates the language invariant") ∧
    s1RawStop true s1MrProg52ReadDroppedUb = some (.ub "load at type but the data in memory violates the language invariant") ∧
    s1RawStop false s1MrProg56 = some (.ub "Value::Ptr: null safe pointer") ∧
    s1RawStop false s1MrProg57 = some (.ub "Value::Ptr: unaligned safe pointer") ∧
    s1RawStop false s1MrProg58 = some (.ub "access to out-of-bounds index") ∧
    s1RawStop false s1MrProg59 = some (.ub "Value::Ptr: total size exeeds isize::MAX") ∧
    s1RawDynUnOpStop false true = some (.unsupported "eval_un_op UnOp::ComputeSize for vtable pointer metadata") ∧
    s1RawDynUnOpStop true true = some (.unsupported "eval_un_op UnOp::ComputeSize for vtable pointer metadata") ∧
    s1RawDynUnOpStop false false = some (.unsupported "eval_un_op UnOp::ComputeAlign for vtable pointer metadata") ∧
    s1RawDynUnOpStop true false = some (.unsupported "eval_un_op UnOp::ComputeAlign for vtable pointer metadata") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **MiniRust UB-reason mode invariance (`MachTB`)**: for EVERY one of the 23 mode-insensitive UB
cells AND all UB companions (`s1MrProg30InvalidChar`, `s1MrProg35NestedSelect`, and invalid `char`
boundary transmuting `0xDFFF`, `0x110000`), the `MachTB` (`TreeBorrowsMemory`) run faults with the
IDENTICAL MiniRust UB message as the `Mach` (`BasicMemory`) run locked in
`mr_ub_and_boundary_reason_locks` — so no `treeBorrows` UB cell or companion can be masked by an
unrelated Tree Borrows access fault. (Case `51` is the unique mode-sensitive cell and is locked
separately.) -/
theorem mr_ub_reason_mode_invariance :
    s1RawStop true s1MrProg4 = some (.ub "overflow in unchecked add") ∧
    s1RawStop true s1MrProg5 = some (.ub "overflow in unchecked add") ∧
    s1RawStop true s1MrProg7 = some (.ub "overflow in unchecked sub") ∧
    s1RawStop true s1MrProg8 = some (.ub "overflow in unchecked sub") ∧
    s1RawStop true s1MrProg10 = some (.ub "overflow in unchecked mul") ∧
    s1RawStop true s1MrProg11 = some (.ub "overflow in unchecked mul") ∧
    s1RawStop true s1MrProg13 = some (.ub "division by zero") ∧
    s1RawStop true s1MrProg14 = some (.ub "overflow in division") ∧
    s1RawStop true s1MrProg16 = some (.ub "modulus of remainder is zero") ∧
    s1RawStop true s1MrProg17 = some (.ub "overflow in remainder") ∧
    s1RawStop true s1MrProg19 = some (.ub "overflow in unchecked shift") ∧
    s1RawStop true s1MrProg20 = some (.ub "overflow in unchecked shift") ∧
    s1RawStop true s1MrProg22 = some (.ub "overflow in unchecked shift") ∧
    s1RawStop true s1MrProg23 = some (.ub "overflow in unchecked shift") ∧
    s1RawStop true s1MrProg30 = some (.ub "call ABI violation: number of arguments does not agree") ∧
    s1RawStop true s1MrProg30InvalidChar = some (.ub "transmuted value is not valid at new type") ∧
    s1RawStop false (s1MrProgTransmuteChar 0xDFFF) = some (.ub "transmuted value is not valid at new type") ∧
    s1RawStop true (s1MrProgTransmuteChar 0xDFFF) = some (.ub "transmuted value is not valid at new type") ∧
    s1RawStop false (s1MrProgTransmuteChar 0x110000) = some (.ub "transmuted value is not valid at new type") ∧
    s1RawStop true (s1MrProgTransmuteChar 0x110000) = some (.ub "transmuted value is not valid at new type") ∧
    s1RawStop true s1MrProg32 = some (.ub "call ABI violation: number of arguments does not agree") ∧
    s1RawStop true s1MrProg35 = some (.ub "call ABI violation: number of arguments does not agree") ∧
    s1RawStop true s1MrProg35NestedSelect = some (.ub "call ABI violation: number of arguments does not agree") ∧
    s1RawStop true s1MrProg40 = some (.ub "Value::Ptr: total size exeeds isize::MAX") ∧
    s1RawStop true s1MrProg46 = some (.ub "Value::Ptr: total size exeeds isize::MAX") ∧
    s1RawStop true s1MrProg56 = some (.ub "Value::Ptr: null safe pointer") ∧
    s1RawStop true s1MrProg57 = some (.ub "Value::Ptr: unaligned safe pointer") ∧
    s1RawStop true s1MrProg58 = some (.ub "access to out-of-bounds index") ∧
    s1RawStop true s1MrProg59 = some (.ub "Value::Ptr: total size exeeds isize::MAX") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-! ## §3. Universal Symbolic Correspondence Theorems

`D2`, `D3`, `D4`, and the exhaustive 15-intrinsic theorem are 100% constructive
(`[propext, Quot.sound]` only); the 10 `D1` symbolic arithmetic/shift theorems inherit
`Classical.choice` solely from upstream `MiniRustSpec.Correspondence.{Arith,AnnealEval}`. -/

section SymbolicCorrespondence

open Trusted.Rustc.V2026_06_01 Trusted.Rustc.V2026_06_01.MirAst Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirSemantics
open MiniRustSpec MiniRustSpec.Gen MiniRustSpec.LibSpecr MiniRustSpec.Interp
open MiniRustSpec.Correspondence
open MiniRustSpec.CrossFrameRefAndPanicMR MiniRustSpec.WideDstAndMaybeUninitMR

private def signednessBool : Signedness → Bool
  | .Unsigned => false
  | .Signed => true

private theorem evalIntBinOp_eq_intBinEval_ok {iop : IntBinOp} {l r : Int} {it : IntType} {z : Int}
    (h : intBinEval iop l r it = some z) :
    evalIntBinOp iop l r it = .ok z := by
  cases iop with
  | Add => simp [intBinEval, evalIntBinOp, pure, Except.pure] at h ⊢; exact h
  | Sub => simp [intBinEval, evalIntBinOp, pure, Except.pure] at h ⊢; exact h
  | Mul => simp [intBinEval, evalIntBinOp, pure, Except.pure] at h ⊢; exact h
  | AddUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h <;> simp_all [pure, Except.pure]
  | SubUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h <;> simp_all [pure, Except.pure]
  | MulUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h <;> simp_all [pure, Except.pure]
  | Div =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    by_cases hr : r = 0
    · simp [hr] at h
    · simp only [hr, ↓reduceIte] at h ⊢
      by_cases hc : IntType.can_represent it (Int.tdiv l r) = true
      · simp_all [pure, Except.pure]
      · simp_all
  | Rem =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    by_cases hr : r = 0
    · simp [hr] at h
    · simp only [hr, ↓reduceIte] at h ⊢
      by_cases hc : IntType.can_represent it (Int.tdiv l r) = true
      · simp_all [pure, Except.pure]
      · simp_all
  | ShlUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h
    · cases h
    · next hnot =>
      have h' : ¬(r < 0 ∨ r ≥ Size.bits it.size) := by omega
      simp [h', pure, Except.pure] at h ⊢; exact h
  | ShrUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h
    · cases h
    · next hnot =>
      have h' : ¬(r < 0 ∨ r ≥ Size.bits it.size) := by omega
      simp [h', pure, Except.pure] at h ⊢; exact h
  | DivExact => simp [intBinEval] at h
  | Shl | Shr | BitAnd | BitOr | BitXor =>
    simp [intBinEval, evalIntBinOp, pure, Except.pure] at h ⊢; exact h

private theorem evalIntBinOp_eq_intBinEval_none {iop : IntBinOp} {l r : Int} {it : IntType}
    (hne : iop ≠ .DivExact) (h : intBinEval iop l r it = none) :
    ∃ msg, evalIntBinOp iop l r it = .error (.ub msg) := by
  cases iop with
  | Add | Sub | Mul | Shl | Shr | BitAnd | BitOr | BitXor => simp [intBinEval] at h
  | DivExact => exact absurd rfl hne
  | AddUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h
    · cases h
    · next hnot => simp [hnot, ub]
  | SubUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h
    · cases h
    · next hnot => simp [hnot, ub]
  | MulUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h
    · cases h
    · next hnot => simp [hnot, ub]
  | Div =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    by_cases hr : r = 0
    · simp [hr, ub]
    · simp only [hr, ↓reduceIte] at h ⊢
      by_cases hc : IntType.can_represent it (Int.tdiv l r) = true
      · simp [hc] at h
      · simp [hc, ub]
  | Rem =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    by_cases hr : r = 0
    · simp [hr, ub]
    · simp only [hr, ↓reduceIte] at h ⊢
      by_cases hc : IntType.can_represent it (Int.tdiv l r) = true
      · simp [hc] at h
      · simp [hc, ub]
  | ShlUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h
    · next hbad =>
      have h' : r < 0 ∨ r ≥ Size.bits it.size := by omega
      simp [h', ub]
    · cases h
  | ShrUnchecked =>
    simp only [intBinEval, evalIntBinOp] at h ⊢
    split at h
    · next hbad =>
      have h' : r < 0 ∨ r ≥ Size.bits it.size := by omega
      simp [h', ub]
    · cases h

/-- Helper linking `evalScalarBinOp` result back to `Option ScalarInt` via `evalIntBinOp`. -/
private theorem evalIntBinOp_bringInBounds_bits (it : IntType) (hgood : GoodSize it.size.bytes)
    (z : Int) :
    IntType.bring_in_bounds it z =
      intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it := by
  unfold IntType.bring_in_bounds
  have hn : 0 < 8 * it.size.bytes := by have := hgood.pos; omega
  have hw := bringInBounds_window z it.signed it.size (by simpa [Interp.Size.bits, Nat.mul_comm] using hn)
  have hMod : bringInBounds z it.signed it.size % (2 : Int) ^ (8 * it.size.bytes) =
      z % (2 : Int) ^ (8 * it.size.bytes) := by
    simpa [Interp.Size.bits, Nat.mul_comm] using bringInBounds_emod z it.signed it.size
  have heq := eq_intFromBits (bringInBounds z it.signed it.size) it hn hw.1 hw.2
  rw [hMod] at heq
  exact heq

/-! ### `D1` Universal Symbolic Correspondence (All 10 Arithmetic & Shift Intrinsics) -/

/-- **Universal `wrapping_add` correspondence**: for every `Gen.IntType` (`GoodSize`) and valid
bit patterns `x, y < 2^(8*n)`, Trusted `evalWrappingAdd` agrees with MiniRust `evalIntBinOp .Add`
AND `evalIntBinOpWithOverflow .Add` (after `IntType.bring_in_bounds`). -/
theorem mr_evalWrappingAdd_correspondence
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes)) :
    let n := it.size.bytes
    let z := evalIntBinOpWithOverflow .Add (intFromBits x it) (intFromBits y it)
    let r := (z % (2 : Int) ^ (8 * n)).toNat
    evalWrappingAdd ⟨x, n⟩ ⟨y, n⟩ = some ⟨r, n⟩ ∧
    evalIntBinOp .Add (intFromBits x it) (intFromBits y it) it = .ok z ∧
    IntType.bring_in_bounds it z = intFromBits r it := by
  have hsz : it.size.bytes ≠ 0 := Nat.ne_of_gt hgood.pos
  have hbeq : Nat.beq it.size.bytes 0 = false := by rw [nat_beq_eq_decide, decide_eq_false hsz]
  dsimp only [evalIntBinOpWithOverflow]
  refine ⟨?_, rfl, evalIntBinOp_bringInBounds_bits it hgood _⟩
  simp only [evalWrappingAdd, hbeq, Nat.beq_refl, Bool.not_true, Bool.or_self,
    scalarModulus_eq, wrapScalarBits_eq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.add_eq]
  have hw := wrap_add_intFromBits it x y hx hy
  simp only [scalarModulus_eq, wrapScalarBits_eq] at hw
  rw [hw]

/-- **Universal `wrapping_sub` correspondence**: Trusted `evalWrappingSub` ↔ MiniRust
`evalIntBinOp .Sub` & `evalIntBinOpWithOverflow .Sub`. -/
theorem mr_evalWrappingSub_correspondence
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes)) :
    let n := it.size.bytes
    let z := evalIntBinOpWithOverflow .Sub (intFromBits x it) (intFromBits y it)
    let r := (z % (2 : Int) ^ (8 * n)).toNat
    evalWrappingSub ⟨x, n⟩ ⟨y, n⟩ = some ⟨r, n⟩ ∧
    evalIntBinOp .Sub (intFromBits x it) (intFromBits y it) it = .ok z ∧
    IntType.bring_in_bounds it z = intFromBits r it := by
  have hsz : it.size.bytes ≠ 0 := Nat.ne_of_gt hgood.pos
  have hbeq : Nat.beq it.size.bytes 0 = false := by rw [nat_beq_eq_decide, decide_eq_false hsz]
  dsimp only [evalIntBinOpWithOverflow]
  refine ⟨?_, rfl, evalIntBinOp_bringInBounds_bits it hgood _⟩
  simp only [evalWrappingSub, hbeq, Nat.beq_refl, Bool.not_true, Bool.or_self,
    scalarModulus_eq, wrapScalarBits_eq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.add_eq, Nat.sub_eq]
  have hw := wrap_sub_intFromBits it x y hx hy
  simp only [scalarModulus_eq, wrapScalarBits_eq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hw
  cases hble : Nat.ble y x <;> simp only [hble] at hw ⊢ <;> rw [hw]

/-- **Universal `wrapping_mul` correspondence**: Trusted `evalWrappingMul` ↔ MiniRust
`evalIntBinOp .Mul` & `evalIntBinOpWithOverflow .Mul`. -/
theorem mr_evalWrappingMul_correspondence
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes)) :
    let n := it.size.bytes
    let z := evalIntBinOpWithOverflow .Mul (intFromBits x it) (intFromBits y it)
    let r := (z % (2 : Int) ^ (8 * n)).toNat
    evalWrappingMul ⟨x, n⟩ ⟨y, n⟩ = some ⟨r, n⟩ ∧
    evalIntBinOp .Mul (intFromBits x it) (intFromBits y it) it = .ok z ∧
    IntType.bring_in_bounds it z = intFromBits r it := by
  have hsz : it.size.bytes ≠ 0 := Nat.ne_of_gt hgood.pos
  have hbeq : Nat.beq it.size.bytes 0 = false := by rw [nat_beq_eq_decide, decide_eq_false hsz]
  dsimp only [evalIntBinOpWithOverflow]
  refine ⟨?_, rfl, evalIntBinOp_bringInBounds_bits it hgood _⟩
  simp only [evalWrappingMul, hbeq, Nat.beq_refl, Bool.not_true, Bool.or_self,
    scalarModulus_eq, wrapScalarBits_eq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mul_eq]
  have hw := wrap_mul_intFromBits it x y hx hy
  simp only [scalarModulus_eq, wrapScalarBits_eq] at hw
  rw [hw]

/-- Link each homogeneous unchecked Trusted evaluator to `evalScalarBinOp` on canonical inputs. -/
private theorem evalUnchecked_eq_evalScalarBinOp_hom
    (x y sz : Nat) (hsz : sz ≠ 0) (hx : x < 2 ^ (8 * sz)) (hy : y < 2 ^ (8 * sz))
    (isSigned : Bool) :
    (match evalUncheckedAdd ⟨x, sz⟩ ⟨y, sz⟩ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .addUnchecked ⟨x, sz⟩ ⟨y, sz⟩ [] {} isSigned ∧
    (match evalUncheckedSub ⟨x, sz⟩ ⟨y, sz⟩ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .subUnchecked ⟨x, sz⟩ ⟨y, sz⟩ [] {} isSigned ∧
    (match evalUncheckedMul ⟨x, sz⟩ ⟨y, sz⟩ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .mulUnchecked ⟨x, sz⟩ ⟨y, sz⟩ [] {} isSigned ∧
    (match evalUncheckedDiv ⟨x, sz⟩ ⟨y, sz⟩ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .div ⟨x, sz⟩ ⟨y, sz⟩ [] {} isSigned ∧
    (match evalUncheckedRem ⟨x, sz⟩ ⟨y, sz⟩ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .rem ⟨x, sz⟩ ⟨y, sz⟩ [] {} isSigned := by
  have hbeq : Nat.beq sz 0 = false := by rw [nat_beq_eq_decide, decide_eq_false hsz]
  have hwx : wrapScalarBits x (scalarModulus sz) = x := by
    rw [wrapScalarBits_eq, scalarModulus_eq, Nat.mod_eq_of_lt hx]
  have hwy : wrapScalarBits y (scalarModulus sz) = y := by
    rw [wrapScalarBits_eq, scalarModulus_eq, Nat.mod_eq_of_lt hy]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [evalUncheckedAdd, evalScalarBinOp, hbeq, Nat.beq_refl, Bool.not_true, Bool.or_self,
      hwx, hwy]
    cases isSigned <;> dsimp only
    · cases Nat.ble (scalarModulus sz) (Nat.add x y) <;> rfl
    · cases signedOverflowAdd x y sz <;> rfl
  · simp only [evalUncheckedSub, evalScalarBinOp, hbeq, Nat.beq_refl, Bool.not_true, Bool.or_self,
      hwx, hwy]
    cases isSigned with
    | false =>
      dsimp only
      cases Nat.ble y x with
      | false => rfl
      | true => dsimp only; cases Nat.ble (scalarModulus sz) (x.sub y) <;> rfl
    | true =>
      dsimp only
      cases signedOverflowSub x y sz <;> rfl
  · simp only [evalUncheckedMul, evalScalarBinOp, hbeq, Nat.beq_refl, Bool.not_true, Bool.or_self,
      hwx, hwy]
    cases isSigned with
    | false => dsimp only; cases Nat.ble (scalarModulus sz) (Nat.mul x y) <;> rfl
    | true => dsimp only; cases signedOverflowMul x y sz <;> rfl
  · simp only [evalUncheckedDiv, evalScalarBinOp, evalSignedDiv, hbeq, Nat.beq_refl,
      Bool.not_true, Bool.or_self, hwx, hwy]
    cases Nat.beq y 0 with
    | true => rfl
    | false =>
      dsimp only
      cases isSigned with
      | false => rfl
      | true =>
        dsimp only
        cases (x.beq (scalarPow2 ((sz.mul 8).sub 1)) && y.beq ((scalarModulus sz).sub 1)) <;> rfl
  · simp only [evalUncheckedRem, evalScalarBinOp, evalSignedRem, hbeq, Nat.beq_refl,
      Bool.not_true, Bool.or_self, hwx, hwy]
    cases Nat.beq y 0 with
    | true => rfl
    | false =>
      dsimp only
      cases isSigned with
      | false => rfl
      | true =>
        dsimp only
        cases (x.beq (scalarPow2 ((sz.mul 8).sub 1)) && y.beq ((scalarModulus sz).sub 1)) <;> rfl

private theorem hom_unchecked_correspondence
    (fn : ScalarInt → ScalarInt → Bool → Option ScalarInt)
    (op : MirAst.BinOp) (iop : IntBinOp)
    (hop : translateBinOp op = some iop)
    (hneDivExact : iop ≠ .DivExact)
    (_hnotShift : isShiftIntBinOp iop = false)
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes))
    (hlink : (match fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp op ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ [] {} (signednessBool it.signed)) :
    (∀ z, evalIntBinOp iop (intFromBits x it) (intFromBits y it) it = .ok z →
      fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) =
        some ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ ∧
      IntType.bring_in_bounds it z =
        intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it) ∧
    ((∃ msg, evalIntBinOp iop (intFromBits x it) (intFromBits y it) it = .error (.ub msg)) →
      fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) = none) := by
  have hfrag := evalScalarBinOp_frag op iop hop it it hgood hgood (fun _ => rfl) x y hx hy [] {}
  have hMain : ∀ (b : Bool),
      ((match fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ b with
        | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
        evalScalarBinOp op ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ [] {} b) →
      ((∀ z, intBinEval iop (intFromBits x it) (intFromBits y it) it = some z →
          evalScalarBinOp op ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ [] {} b =
            .ok (.scalar ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩) [] {}) ∧
       (intBinEval iop (intFromBits x it) (intFromBits y it) it = none →
          evalScalarBinOp op ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ [] {} b = .ub)) →
      (∀ z, evalIntBinOp iop (intFromBits x it) (intFromBits y it) it = .ok z →
        fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ b =
          some ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ ∧
        IntType.bring_in_bounds it z =
          intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it) ∧
      ((∃ msg, evalIntBinOp iop (intFromBits x it) (intFromBits y it) it = .error (.ub msg)) →
        fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ b = none) := by
    intro b hL hF
    cases hev : intBinEval iop (intFromBits x it) (intFromBits y it) it with
    | some z0 =>
      have hok := evalIntBinOp_eq_intBinEval_ok hev
      have hsc := hF.1 z0 hev
      rw [← hL] at hsc
      have hfn : fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ b =
          some ⟨(z0 % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ := by
        cases hval : fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ b with
        | none => rw [hval] at hsc; cases hsc
        | some s =>
          rw [hval] at hsc
          injection hsc with h1
          injection h1 with h2
          exact congrArg some h2
      refine ⟨fun z hz => ?_, fun ⟨msg, hmsg⟩ => by rw [hok] at hmsg; cases hmsg⟩
      rw [hok] at hz; injection hz with hzz; subst hzz
      exact ⟨hfn, evalIntBinOp_bringInBounds_bits it hgood z0⟩
    | none =>
      obtain ⟨msg0, hub0⟩ := evalIntBinOp_eq_intBinEval_none hneDivExact hev
      have hsc := hF.2 hev
      rw [← hL] at hsc
      have hfn : fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ b = none := by
        cases hval : fn ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ b with
        | none => rfl
        | some s => rw [hval] at hsc; cases hsc
      refine ⟨fun z hz => (by rw [hub0] at hz; cases hz), fun _ => hfn⟩
  cases hs : it.signed with
  | Unsigned =>
    simp only [hs, signednessBool] at hlink hfrag ⊢
    exact hMain false hlink hfrag
  | Signed =>
    simp only [hs, signednessBool] at hlink hfrag ⊢
    exact hMain true hlink hfrag

/-- **Universal `unchecked_add` correspondence**: value AND UB parity across all widths. -/
theorem mr_evalUncheckedAdd_correspondence
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes)) :
    (∀ z, evalIntBinOp .AddUnchecked (intFromBits x it) (intFromBits y it) it = .ok z →
      evalUncheckedAdd ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) =
        some ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ ∧
      IntType.bring_in_bounds it z =
        intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it) ∧
    ((∃ msg, evalIntBinOp .AddUnchecked (intFromBits x it) (intFromBits y it) it = .error (.ub msg)) →
      evalUncheckedAdd ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) = none) :=
  hom_unchecked_correspondence (fun a b s => evalUncheckedAdd a b s) .addUnchecked .AddUnchecked rfl (by decide) rfl it hgood x y hx hy
    (evalUnchecked_eq_evalScalarBinOp_hom x y it.size.bytes (Nat.ne_of_gt hgood.pos) hx hy _).1

/-- **Universal `unchecked_sub` correspondence**: value AND UB parity across all widths. -/
theorem mr_evalUncheckedSub_correspondence
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes)) :
    (∀ z, evalIntBinOp .SubUnchecked (intFromBits x it) (intFromBits y it) it = .ok z →
      evalUncheckedSub ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) =
        some ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ ∧
      IntType.bring_in_bounds it z =
        intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it) ∧
    ((∃ msg, evalIntBinOp .SubUnchecked (intFromBits x it) (intFromBits y it) it = .error (.ub msg)) →
      evalUncheckedSub ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) = none) :=
  hom_unchecked_correspondence (fun a b s => evalUncheckedSub a b s) .subUnchecked .SubUnchecked rfl (by decide) rfl it hgood x y hx hy
    (evalUnchecked_eq_evalScalarBinOp_hom x y it.size.bytes (Nat.ne_of_gt hgood.pos) hx hy _).2.1

/-- **Universal `unchecked_mul` correspondence**: value AND UB parity across all widths. -/
theorem mr_evalUncheckedMul_correspondence
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes)) :
    (∀ z, evalIntBinOp .MulUnchecked (intFromBits x it) (intFromBits y it) it = .ok z →
      evalUncheckedMul ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) =
        some ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ ∧
      IntType.bring_in_bounds it z =
        intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it) ∧
    ((∃ msg, evalIntBinOp .MulUnchecked (intFromBits x it) (intFromBits y it) it = .error (.ub msg)) →
      evalUncheckedMul ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) = none) :=
  hom_unchecked_correspondence (fun a b s => evalUncheckedMul a b s) .mulUnchecked .MulUnchecked rfl (by decide) rfl it hgood x y hx hy
    (evalUnchecked_eq_evalScalarBinOp_hom x y it.size.bytes (Nat.ne_of_gt hgood.pos) hx hy _).2.2.1

/-- **Universal `unchecked_div` correspondence**: value AND UB parity across all widths. -/
theorem mr_evalUncheckedDiv_correspondence
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes)) :
    (∀ z, evalIntBinOp .Div (intFromBits x it) (intFromBits y it) it = .ok z →
      evalUncheckedDiv ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) =
        some ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ ∧
      IntType.bring_in_bounds it z =
        intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it) ∧
    ((∃ msg, evalIntBinOp .Div (intFromBits x it) (intFromBits y it) it = .error (.ub msg)) →
      evalUncheckedDiv ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) = none) :=
  hom_unchecked_correspondence (fun a b s => evalUncheckedDiv a b s) .div .Div rfl (by decide) rfl it hgood x y hx hy
    (evalUnchecked_eq_evalScalarBinOp_hom x y it.size.bytes (Nat.ne_of_gt hgood.pos) hx hy _).2.2.2.1

/-- **Universal `unchecked_rem` correspondence**: value AND UB parity across all widths. -/
theorem mr_evalUncheckedRem_correspondence
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes)) :
    (∀ z, evalIntBinOp .Rem (intFromBits x it) (intFromBits y it) it = .ok z →
      evalUncheckedRem ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) =
        some ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ ∧
      IntType.bring_in_bounds it z =
        intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it) ∧
    ((∃ msg, evalIntBinOp .Rem (intFromBits x it) (intFromBits y it) it = .error (.ub msg)) →
      evalUncheckedRem ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) = none) :=
  hom_unchecked_correspondence (fun a b s => evalUncheckedRem a b s) .rem .Rem rfl (by decide) rfl it hgood x y hx hy
    (evalUnchecked_eq_evalScalarBinOp_hom x y it.size.bytes (Nat.ne_of_gt hgood.pos) hx hy _).2.2.2.2

/-- Shift-count UB predicate agreement between Trusted (`negShift || numBits <= y`) and MiniRust
(`intFromBits y rhsIt < 0 ∨ intFromBits y rhsIt ≥ 8 * lhsSz`) across arbitrary heterogeneous
`(lhsIt, rhsIt)` integer widths and signedness! -/
private theorem shift_ub_iff
    (lhsSz : Nat) (rhsIt : IntType) (hrhsGood : GoodSize rhsIt.size.bytes)
    (y : Nat) (hy : y < 2 ^ (8 * rhsIt.size.bytes)) :
    (signednessBool rhsIt.signed && isSignedNegative y rhsIt.size.bytes ||
      Nat.ble (Nat.mul lhsSz 8) y) = true ↔
    (intFromBits y rhsIt < 0 ∨ intFromBits y rhsIt ≥ (8 * lhsSz : Int)) := by
  rcases rhsIt with ⟨rs, ⟨rsz⟩⟩
  dsimp only at hy hrhsGood
  have hrhsSz : rsz ≠ 0 := Nat.ne_of_gt hrhsGood.pos
  have hp : ((2 : Int) ^ (8 * rsz)) = ((2 ^ (8 * rsz) : Nat) : Int) := by
    push_cast; rfl
  cases rs with
  | Unsigned =>
    simp only [signednessBool, Bool.false_and, Bool.false_or, nat_ble_eq_decide, decide_eq_true_eq,
      Nat.mul_eq, intFromBits]
    omega
  | Signed =>
    simp only [signednessBool, Bool.true_and, isSignedNegative_eq y rsz hrhsSz hy,
      nat_ble_eq_decide, Bool.or_eq_true, decide_eq_true_eq, Nat.mul_eq, intFromBits]
    rw [hp]
    by_cases hneg : 2 ^ (8 * rsz - 1) ≤ y
    · have hnotlt : ¬(y < 2 ^ (8 * rsz - 1)) := by omega
      simp [hneg, hnotlt]
      omega
    · have hlt : y < 2 ^ (8 * rsz - 1) := by omega
      simp [hneg, hlt]
      omega

/-- **Universal `unchecked_shl` correspondence** across heterogeneous `(it, rhsIt)` widths and
signedness (including negative signed shift counts and `rhs >= width`). -/
theorem mr_evalUncheckedShl_correspondence
    (it rhsIt : IntType) (hgood : GoodSize it.size.bytes) (hrhsGood : GoodSize rhsIt.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * rhsIt.size.bytes)) :
    (∀ z, evalIntBinOp .ShlUnchecked (intFromBits x it) (intFromBits y rhsIt) it = .ok z →
      evalUncheckedShl ⟨x, it.size.bytes⟩ ⟨y, rhsIt.size.bytes⟩ (signednessBool rhsIt.signed) =
        some ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ ∧
      IntType.bring_in_bounds it z =
        intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it) ∧
    ((∃ msg, evalIntBinOp .ShlUnchecked (intFromBits x it) (intFromBits y rhsIt) it = .error (.ub msg)) →
      evalUncheckedShl ⟨x, it.size.bytes⟩ ⟨y, rhsIt.size.bytes⟩ (signednessBool rhsIt.signed) = none) := by
  have hsz : it.size.bytes ≠ 0 := Nat.ne_of_gt hgood.pos
  have hrhsSz : rhsIt.size.bytes ≠ 0 := Nat.ne_of_gt hrhsGood.pos
  have hbeq : Nat.beq it.size.bytes 0 = false := by rw [nat_beq_eq_decide, decide_eq_false hsz]
  have hrhsBeq : Nat.beq rhsIt.size.bytes 0 = false := by rw [nat_beq_eq_decide, decide_eq_false hrhsSz]
  have hwx : wrapScalarBits x (scalarModulus it.size.bytes) = x := by
    rw [wrapScalarBits_eq, scalarModulus_eq, Nat.mod_eq_of_lt hx]
  have hwy : wrapScalarBits y (scalarModulus rhsIt.size.bytes) = y := by
    rw [wrapScalarBits_eq, scalarModulus_eq, Nat.mod_eq_of_lt hy]
  have hBits : (Size.bits it.size : Int) = (8 * it.size.bytes : Int) := by
    simp [Interp.Size.bits]
  have hUbIff := shift_ub_iff it.size.bytes rhsIt hrhsGood y hy
  by_cases hbad : intFromBits y rhsIt < 0 ∨ intFromBits y rhsIt ≥ (8 * it.size.bytes : Int)
  · have htr : (signednessBool rhsIt.signed && isSignedNegative y rhsIt.size.bytes ||
        Nat.ble (Nat.mul it.size.bytes 8) y) = true := hUbIff.mpr hbad
    have hbad' : intFromBits y rhsIt < 0 ∨ intFromBits y rhsIt ≥ Size.bits it.size := by
      rw [hBits]; exact hbad
    refine ⟨fun z hz => by simp [evalIntBinOp, hbad', ub] at hz, fun _ => ?_⟩
    simp only [evalUncheckedShl, hbeq, hrhsBeq, Bool.or_self, hwy, htr]
  · have hfl : (signednessBool rhsIt.signed && isSignedNegative y rhsIt.size.bytes ||
        Nat.ble (Nat.mul it.size.bytes 8) y) = false := by
      cases h : (signednessBool rhsIt.signed && isSignedNegative y rhsIt.size.bytes ||
          Nat.ble (Nat.mul it.size.bytes 8) y) with
      | false => rfl
      | true => exact absurd (hUbIff.mp h) hbad
    have hgood' : ¬(intFromBits y rhsIt < 0 ∨ intFromBits y rhsIt ≥ Size.bits it.size) := by
      rw [hBits]; exact hbad
    have hyNat : (intFromBits y rhsIt).toNat = y := by
      rcases rhsIt with ⟨rs, ⟨rsz⟩⟩
      dsimp only at hy hbad
      cases rs with
      | Unsigned => simp [intFromBits]
      | Signed =>
        by_cases hlt : y < 2 ^ (8 * rsz - 1)
        · simp [intFromBits, hlt]
        · exfalso
          have hneg : intFromBits y ⟨.Signed, ⟨rsz⟩⟩ < 0 := by
            simp only [intFromBits, hlt, ↓reduceIte]
            have : ((2 : Int) ^ (8 * rsz)) = ((2 ^ (8 * rsz) : Nat) : Int) := by push_cast; rfl
            rw [this]; omega
          exact hbad (.inl hneg)
    refine ⟨fun z hz => ?_, fun ⟨msg, hmsg⟩ => by simp [evalIntBinOp, hgood', pure, Except.pure] at hmsg⟩
    simp only [evalIntBinOp, hgood', ↓reduceIte, pure, Except.pure] at hz
    injection hz with hz; subst hz
    rw [hyNat]
    refine ⟨?_, evalIntBinOp_bringInBounds_bits it hgood _⟩
    simp only [evalUncheckedShl, hbeq, hrhsBeq, Bool.or_self, hwx, hwy, hfl]
    rw [shiftLeftBits_intFromBits it x y hx]

/-- **Universal `unchecked_shr` correspondence** across heterogeneous `(it, rhsIt)` widths and
signedness (logical unsigned shift and arithmetic sign-extending signed shift). -/
theorem mr_evalUncheckedShr_correspondence
    (it rhsIt : IntType) (hgood : GoodSize it.size.bytes) (hrhsGood : GoodSize rhsIt.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * rhsIt.size.bytes)) :
    (∀ z, evalIntBinOp .ShrUnchecked (intFromBits x it) (intFromBits y rhsIt) it = .ok z →
      evalUncheckedShr ⟨x, it.size.bytes⟩ ⟨y, rhsIt.size.bytes⟩
          (signednessBool it.signed) (signednessBool rhsIt.signed) =
        some ⟨(z % (2 : Int) ^ (8 * it.size.bytes)).toNat, it.size.bytes⟩ ∧
      IntType.bring_in_bounds it z =
        intFromBits ((z % (2 : Int) ^ (8 * it.size.bytes)).toNat) it) ∧
    ((∃ msg, evalIntBinOp .ShrUnchecked (intFromBits x it) (intFromBits y rhsIt) it = .error (.ub msg)) →
      evalUncheckedShr ⟨x, it.size.bytes⟩ ⟨y, rhsIt.size.bytes⟩
        (signednessBool it.signed) (signednessBool rhsIt.signed) = none) := by
  have hsz : it.size.bytes ≠ 0 := Nat.ne_of_gt hgood.pos
  have hrhsSz : rhsIt.size.bytes ≠ 0 := Nat.ne_of_gt hrhsGood.pos
  have hbeq : Nat.beq it.size.bytes 0 = false := by rw [nat_beq_eq_decide, decide_eq_false hsz]
  have hrhsBeq : Nat.beq rhsIt.size.bytes 0 = false := by rw [nat_beq_eq_decide, decide_eq_false hrhsSz]
  have hwx : wrapScalarBits x (scalarModulus it.size.bytes) = x := by
    rw [wrapScalarBits_eq, scalarModulus_eq, Nat.mod_eq_of_lt hx]
  have hwy : wrapScalarBits y (scalarModulus rhsIt.size.bytes) = y := by
    rw [wrapScalarBits_eq, scalarModulus_eq, Nat.mod_eq_of_lt hy]
  have hBits : (Size.bits it.size : Int) = (8 * it.size.bytes : Int) := by
    simp [Interp.Size.bits]
  have hUbIff := shift_ub_iff it.size.bytes rhsIt hrhsGood y hy
  by_cases hbad : intFromBits y rhsIt < 0 ∨ intFromBits y rhsIt ≥ (8 * it.size.bytes : Int)
  · have htr : (signednessBool rhsIt.signed && isSignedNegative y rhsIt.size.bytes ||
        Nat.ble (Nat.mul it.size.bytes 8) y) = true := hUbIff.mpr hbad
    have hbad' : intFromBits y rhsIt < 0 ∨ intFromBits y rhsIt ≥ Size.bits it.size := by
      rw [hBits]; exact hbad
    refine ⟨fun z hz => by simp [evalIntBinOp, hbad', ub] at hz, fun _ => ?_⟩
    simp only [evalUncheckedShr, hbeq, hrhsBeq, Bool.or_self, hwy, htr]
  · have hfl : (signednessBool rhsIt.signed && isSignedNegative y rhsIt.size.bytes ||
        Nat.ble (Nat.mul it.size.bytes 8) y) = false := by
      cases h : (signednessBool rhsIt.signed && isSignedNegative y rhsIt.size.bytes ||
          Nat.ble (Nat.mul it.size.bytes 8) y) with
      | false => rfl
      | true => exact absurd (hUbIff.mp h) hbad
    have hgood' : ¬(intFromBits y rhsIt < 0 ∨ intFromBits y rhsIt ≥ Size.bits it.size) := by
      rw [hBits]; exact hbad
    have hyNat : (intFromBits y rhsIt).toNat = y := by
      rcases rhsIt with ⟨rs, ⟨rsz⟩⟩
      dsimp only at hy hbad
      cases rs with
      | Unsigned => simp [intFromBits]
      | Signed =>
        by_cases hlt : y < 2 ^ (8 * rsz - 1)
        · simp [intFromBits, hlt]
        · exfalso
          have hneg : intFromBits y ⟨.Signed, ⟨rsz⟩⟩ < 0 := by
            simp only [intFromBits, hlt, ↓reduceIte]
            have : ((2 : Int) ^ (8 * rsz)) = ((2 ^ (8 * rsz) : Nat) : Int) := by push_cast; rfl
            rw [this]; omega
          exact hbad (.inl hneg)
    have hylt : y < 8 * it.size.bytes := by
      have hge : ¬(intFromBits y rhsIt ≥ (8 * it.size.bytes : Int)) := fun h => hbad (.inr h)
      have hnn : 0 ≤ intFromBits y rhsIt := by
        have : ¬(intFromBits y rhsIt < 0) := fun h => hbad (.inl h)
        omega
      have hto : ((y : Nat) : Int) = intFromBits y rhsIt := by
        calc ((y : Nat) : Int) = ((intFromBits y rhsIt).toNat : Int) := by rw [hyNat]
          _ = intFromBits y rhsIt := Int.toNat_of_nonneg hnn
      omega
    refine ⟨fun z hz => ?_, fun ⟨msg, hmsg⟩ => by simp [evalIntBinOp, hgood', pure, Except.pure] at hmsg⟩
    simp only [evalIntBinOp, hgood', ↓reduceIte, pure, Except.pure] at hz
    injection hz with hz; subst hz
    rw [hyNat]
    refine ⟨?_, evalIntBinOp_bringInBounds_bits it hgood _⟩
    simp only [evalUncheckedShr, hbeq, hrhsBeq, Bool.or_self, hwx, hwy, hfl]
    rcases it with ⟨ls, ⟨lsz⟩⟩
    cases ls with
    | Unsigned =>
      dsimp only [signednessBool]
      rw [shiftRightUnsigned_intFromBits lsz x y hx]
    | Signed =>
      dsimp only [signednessBool]
      rw [arithmeticShrBits_intFromBits lsz x y hsz hx hylt]

/-! ### `D2` Universal `three_way_compare` Correspondence, Total-Order & Repeatability (`rust#164472`) -/

/-- Canonical 1-byte `Ordering` encoding shared by Trusted and MiniRust (`Less = 255`, `Equal = 0`,
`Greater = 1`). -/
def s1OrdBits : Ordering → Nat
  | .lt => 255
  | .eq => 0
  | .gt => 1

/-- Decode MiniRust `evalRelOp .Cmp ord` to its canonical `u8` bit pattern. -/
theorem mr_evalRelOp_cmp_bits (o : Ordering) :
    evalRelOp .Cmp o = (.Int (intFromBits (s1OrdBits o) IntType.I8), .Int IntType.I8) := by
  cases o <;> rfl

/-- Helper: `signedLt` agrees with `<` on `intFromBits` at signed width `sz`. -/
private theorem signedLt_iff_intFromBits (sz x y : Nat) (hsz : sz ≠ 0)
    (hx : x < 2 ^ (8 * sz)) (hy : y < 2 ^ (8 * sz)) :
    signedLt x y sz = decide (intFromBits x ⟨.Signed, ⟨sz⟩⟩ < intFromBits y ⟨.Signed, ⟨sz⟩⟩) := by
  have hp : ((2 : Int) ^ (8 * sz)) = ((2 ^ (8 * sz) : Nat) : Int) := (Int.natCast_pow 2 (8 * sz)).symm
  simp only [signedLt, scalarModulus_eq, wrapScalarBits_eq, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, isSignedNegative_eq x sz hsz hx, isSignedNegative_eq y sz hsz hy,
    nat_ble_eq_decide, intFromBits]
  rw [hp]
  rcases Decidable.em (2 ^ (8 * sz - 1) ≤ x) with hxn | hxn <;>
    rcases Decidable.em (2 ^ (8 * sz - 1) ≤ y) with hyn | hyn
  · have hnx : ¬(x < 2 ^ (8 * sz - 1)) := by omega
    have hny : ¬(y < 2 ^ (8 * sz - 1)) := by omega
    simp only [hxn, hyn, hnx, hny, ↓reduceIte, decide_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · have hnx : ¬(x < 2 ^ (8 * sz - 1)) := by omega
    have hly : y < 2 ^ (8 * sz - 1) := by omega
    simp only [hxn, hyn, hnx, hly, ↓reduceIte, decide_true, decide_false]
    symm; rw [decide_eq_true_iff]; omega
  · have hlx : x < 2 ^ (8 * sz - 1) := by omega
    have hny : ¬(y < 2 ^ (8 * sz - 1)) := by omega
    simp only [hxn, hyn, hlx, hny, ↓reduceIte, decide_true, decide_false]
    symm; rw [decide_eq_false_iff_not]; omega
  · have hlx : x < 2 ^ (8 * sz - 1) := by omega
    have hly : y < 2 ^ (8 * sz - 1) := by omega
    simp only [hxn, hyn, hlx, hly, ↓reduceIte, decide_false]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨fun h => by omega, fun h => by omega⟩

/-- **Universal `three_way_compare` integer correspondence**: for ALL `Gen.IntType` (`GoodSize`)
and valid bit patterns `x, y < 2^(8*n)`, Trusted `evalThreeWayCompare` produces the exact 1-byte
`Ordering` scalar corresponding to MiniRust `evalRelOp .Cmp (compare (intFromBits x it) (intFromBits y it))`. -/
theorem mr_evalThreeWayCompare_int_correspondence
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y : Nat) (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes)) :
    let ord := compare (intFromBits x it) (intFromBits y it)
    evalThreeWayCompare ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) =
      some ⟨s1OrdBits ord, 1⟩ ∧
    evalRelOp .Cmp ord = (.Int (intFromBits (s1OrdBits ord) IntType.I8), .Int IntType.I8) := by
  have hsz : it.size.bytes ≠ 0 := Nat.ne_of_gt hgood.pos
  have hbeq : Nat.beq it.size.bytes 0 = false := by rw [nat_beq_eq_decide, decide_eq_false hsz]
  have hwx : wrapScalarBits x (scalarModulus it.size.bytes) = x := by
    rw [wrapScalarBits_eq, scalarModulus_eq, Nat.mod_eq_of_lt hx]
  have hwy : wrapScalarBits y (scalarModulus it.size.bytes) = y := by
    rw [wrapScalarBits_eq, scalarModulus_eq, Nat.mod_eq_of_lt hy]
  refine ⟨?_, mr_evalRelOp_cmp_bits _⟩
  simp only [evalThreeWayCompare, hbeq, Nat.beq_refl, Bool.not_true, Bool.or_self, hwx, hwy,
    nat_beq_eq_decide]
  rcases it with ⟨s, ⟨sz⟩⟩
  cases s with
  | Unsigned =>
    simp only [signednessBool, intFromBits, nat_ble_eq_decide, compare, compareOfLessAndEq]
    rcases Decidable.em (x = y) with hEq | hEq
    · subst hEq; simp [s1OrdBits]
    · rcases Decidable.em (x < y) with hLt | hLt
      · have hle : x ≤ y := Nat.le_of_lt hLt
        have hLt' : (x : Int) < (y : Int) := by omega
        simp [hEq, hle, hLt', s1OrdBits]
      · have hnotle : ¬(x ≤ y) := by omega
        have hnotLt' : ¬((x : Int) < (y : Int)) := by omega
        have hEq' : ¬((x : Int) = (y : Int)) := by omega
        simp [hEq, hnotle, hnotLt', hEq', s1OrdBits]
  | Signed =>
    simp only [signednessBool, signedLt_iff_intFromBits sz x y hsz hx hy, compare, compareOfLessAndEq]
    have hinj := intFromBits_inj ⟨.Signed, ⟨sz⟩⟩ x y hx hy
    rcases Decidable.em (x = y) with hEq | hEq
    · subst hEq; simp [s1OrdBits]
    · have hNeI : intFromBits x ⟨.Signed, ⟨sz⟩⟩ ≠ intFromBits y ⟨.Signed, ⟨sz⟩⟩ :=
        fun h => hEq (hinj.mp h)
      rcases Decidable.em (intFromBits x ⟨.Signed, ⟨sz⟩⟩ < intFromBits y ⟨.Signed, ⟨sz⟩⟩) with hLt | hLt
      · simp [hEq, hLt, s1OrdBits]
      · simp [hEq, hLt, hNeI, s1OrdBits]

/-- **Universal `three_way_compare::<char>` correspondence**: for ALL `c₁ c₂ : Char`, Trusted
`evalThreeWayCompare` agrees with `evalRelOp .Cmp (compare c₁ c₂)`. -/
theorem mr_evalThreeWayCompare_char_correspondence (c₁ c₂ : Char) :
    let ord := compare c₁ c₂
    evalThreeWayCompare ⟨c₁.val.toNat, 4⟩ ⟨c₂.val.toNat, 4⟩ false = some ⟨s1OrdBits ord, 1⟩ ∧
    evalRelOp .Cmp ord = (.Int (intFromBits (s1OrdBits ord) IntType.I8), .Int IntType.I8) := by
  have hc₁ : c₁.val.toNat < 2 ^ (8 * 4) := c₁.val.toBitVec.isLt
  have hc₂ : c₂.val.toNat < 2 ^ (8 * 4) := c₂.val.toBitVec.isLt
  have hGood4 : GoodSize ({ signed := .Unsigned, size := ⟨4⟩ } : IntType).size.bytes :=
    Or.inr (Or.inr (Or.inl rfl))
  have h := mr_evalThreeWayCompare_int_correspondence ⟨.Unsigned, ⟨4⟩⟩ hGood4
    c₁.val.toNat c₂.val.toNat hc₁ hc₂
  have hEqIff : c₁ = c₂ ↔ c₁.val.toNat = c₂.val.toNat :=
    ⟨fun heq => by subst heq; rfl,
     fun heq => Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))⟩
  have hOrd : compare (intFromBits c₁.val.toNat ⟨.Unsigned, ⟨4⟩⟩)
      (intFromBits c₂.val.toNat ⟨.Unsigned, ⟨4⟩⟩) = compare c₁ c₂ := by
    simp only [intFromBits, compare, compareOfLessAndEq, Char.lt_def, UInt32.lt_iff_toNat_lt,
      Int.ofNat_lt, Int.ofNat_inj, hEqIff]
  rw [hOrd] at h
  exact h

/-- **Universal MiniRust `char` validity decoding law (100% constructive)**:
for EVERY `[Memory M] [MemoryOps M]` (`BM`, `TBM`, etc.) and EVERY 4-byte sequence `bytes` whose
`u32` decoding is `n`, genuine MiniRust `Type.decodeM s1MrCharTy bytes`:
1. returns `.ok (some (.Variant 0 (.Int n)))` iff `n` is a valid Unicode scalar value
   (`(0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000)`);
2. returns `.ok none` (which `evalCastM .Transmute` turns into UB) iff `n` is a surrogate or
   out-of-range;
3. for any `c : Nat` with `n = (c : Int)`, agrees identically with Lean/Rust `Nat.isValidChar c`! -/
theorem mr_charTy_decode_iff {M : Type} [Memory M] [MemoryOps M]
    (bytes : List (AbstractByte (Memory.Provenance M))) (n : Int)
    (hlen : bytes.length = 4)
    (hdec : Type.decodeIntM (M := M) s1MrU32IntTy bytes = .ok (some (.Int n))) :
    (Type.decodeM (M := M) s1MrCharTy bytes = .ok (some (.Variant 0 (.Int n))) ↔
      ((0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000))) ∧
    (Type.decodeM (M := M) s1MrCharTy bytes = .ok none ↔
      ¬((0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000))) ∧
    (∀ c : Nat, n = (c : Int) →
      (Type.decodeM (M := M) s1MrCharTy bytes = .ok (some (.Variant 0 (.Int (c : Int)))) ↔
        Nat.isValidChar c)) := by
  have hSub : subsliceWithLength bytes ((0 : Nat) : Int) ((4 : Nat) : Int) = .ok bytes := by
    unfold subsliceWithLength
    have hcond : (0 : Int) ≤ ((0 : Nat) : Int) ∧ (0 : Int) ≤ ((4 : Nat) : Int) ∧
        ((0 : Nat) : Int) + ((4 : Nat) : Int) ≤ (bytes.length : Int) := by
      rw [hlen]; exact ⟨by decide, by decide, by decide⟩
    rw [ite_eq_left hcond]
    change Except.ok ((bytes.drop 0).take 4) = Except.ok bytes
    rw [List.drop_zero, ← hlen, List.take_length]
  have hEval : Type.decodeM (M := M) s1MrCharTy bytes =
      if (0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000) then
        .ok (some (.Variant 0 (.Int n)))
      else .ok none := by
    unfold s1MrCharTy Type.decodeM
    have hNe : ¬(bytes.length ≠ 4) := fun h => h hlen
    simp only [hNe, ↓reduceIte]
    change (do
      let d ← decodeDiscriminantM (M := M)
        (fun (_ : Unit) (offset : Offset) (size : LibSpecr.Size) => do
          let bs ← subsliceWithLength bytes offset.bytes size.bytes
          pure (bs, ()))
        (.Branch ⟨0⟩ s1MrU32IntTy .Invalid
          ⟨[((0, 0xD800), .Known 0), ((0xE000, 0x110000), .Known 0)]⟩) ()
      match d.1 with
      | none => pure none
      | some discriminant =>
        match ← Type.decodeVariantM [(0, { ty := u32Ty, tagger := ⟨[]⟩ })] discriminant bytes with
        | some value => pure (some (Gen.Value.Variant discriminant value))
        | none => pure none) = _
    simp only [decodeDiscriminantM, decodeDiscriminantChildrenM, bind, Except.bind, pure,
      Except.pure, hSub, hdec]
    rcases Decidable.em (0 ≤ n ∧ n < 0xD800) with h1 | h1
    · have hOr : (0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000) := Or.inl h1
      rw [ite_eq_left h1, ite_eq_left hOr]
      simp only [Type.decodeVariantM, Type.decodeM, hdec, ↓reduceIte]
    · rcases Decidable.em (0xE000 ≤ n ∧ n < 0x110000) with h2 | h2
      · have hOr : (0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000) := Or.inr h2
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hOr]
        simp only [Type.decodeVariantM, Type.decodeM, hdec, ↓reduceIte]
      · have hNot : ¬((0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000)) :=
          fun h => h.elim h1 h2
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hNot]
  have h1 : Type.decodeM (M := M) s1MrCharTy bytes = .ok (some (.Variant 0 (.Int n))) ↔
      ((0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000)) := by
    rw [hEval]
    rcases Decidable.em ((0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000)) with h | h
    · rw [ite_eq_left h]; exact Iff.intro (fun _ => h) (fun _ => rfl)
    · rw [ite_eq_right h]; exact Iff.intro (fun heq => nomatch heq) (fun hp => False.elim (h hp))
  have h2 : Type.decodeM (M := M) s1MrCharTy bytes = .ok none ↔
      ¬((0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000)) := by
    rw [hEval]
    rcases Decidable.em ((0 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000)) with h | h
    · rw [ite_eq_left h]; exact Iff.intro (fun heq => nomatch heq) (fun hn => False.elim (hn h))
    · rw [ite_eq_right h]; exact Iff.intro (fun _ => h) (fun _ => rfl)
  refine ⟨h1, h2, fun c hc => ?_⟩
  subst hc
  refine h1.trans ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨_, hlt⟩ | ⟨hge, hlt⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  · rcases h with hlt | ⟨hgt, hlt⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- **Universal total-order laws for `evalThreeWayCompare`** (reflexivity, antisymmetry,
transitivity, and trichotomy) across EVERY integer width (`GoodSize`) and signedness, plus `char`! -/
theorem mr_threeWayCompare_total_order_laws
    (it : IntType) (hgood : GoodSize it.size.bytes)
    (x y z : Nat)
    (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes))
    (hz : z < 2 ^ (8 * it.size.bytes)) :
    let n := it.size.bytes
    let s := signednessBool it.signed
    -- 1. Reflexivity
    evalThreeWayCompare ⟨x, n⟩ ⟨x, n⟩ s = some ⟨0, 1⟩ ∧
    -- 2. Trichotomy
    (evalThreeWayCompare ⟨x, n⟩ ⟨y, n⟩ s = some ⟨255, 1⟩ ∨
     evalThreeWayCompare ⟨x, n⟩ ⟨y, n⟩ s = some ⟨0, 1⟩ ∨
     evalThreeWayCompare ⟨x, n⟩ ⟨y, n⟩ s = some ⟨1, 1⟩) ∧
    -- 3. Antisymmetry (`Less ↔ Greater`, `Equal ↔ Equal`)
    (evalThreeWayCompare ⟨x, n⟩ ⟨y, n⟩ s = some ⟨255, 1⟩ ↔
      evalThreeWayCompare ⟨y, n⟩ ⟨x, n⟩ s = some ⟨1, 1⟩) ∧
    (evalThreeWayCompare ⟨x, n⟩ ⟨y, n⟩ s = some ⟨0, 1⟩ ↔
      evalThreeWayCompare ⟨y, n⟩ ⟨x, n⟩ s = some ⟨0, 1⟩) ∧
    -- 4. Transitivity (`Less` and `Less` -> `Less`; `Equal` and `Equal` -> `Equal`)
    (evalThreeWayCompare ⟨x, n⟩ ⟨y, n⟩ s = some ⟨255, 1⟩ →
      evalThreeWayCompare ⟨y, n⟩ ⟨z, n⟩ s = some ⟨255, 1⟩ →
      evalThreeWayCompare ⟨x, n⟩ ⟨z, n⟩ s = some ⟨255, 1⟩) ∧
    (evalThreeWayCompare ⟨x, n⟩ ⟨y, n⟩ s = some ⟨0, 1⟩ →
      evalThreeWayCompare ⟨y, n⟩ ⟨z, n⟩ s = some ⟨0, 1⟩ →
      evalThreeWayCompare ⟨x, n⟩ ⟨z, n⟩ s = some ⟨0, 1⟩) := by
  have hxy := (mr_evalThreeWayCompare_int_correspondence it hgood x y hx hy).1
  have hyx := (mr_evalThreeWayCompare_int_correspondence it hgood y x hy hx).1
  have hxx := (mr_evalThreeWayCompare_int_correspondence it hgood x x hx hx).1
  have hyz := (mr_evalThreeWayCompare_int_correspondence it hgood y z hy hz).1
  have hxz := (mr_evalThreeWayCompare_int_correspondence it hgood x z hx hz).1
  dsimp only at hxy hyx hxx hyz hxz ⊢
  rw [hxx, hxy, hyx, hyz, hxz]
  generalize intFromBits x it = ix
  generalize intFromBits y it = iy
  generalize intFromBits z it = iz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [compare, compareOfLessAndEq, s1OrdBits]
  · cases compare ix iy <;> simp [s1OrdBits]
  · simp only [compare, compareOfLessAndEq]
    have hgt : iy < ix ↔ ¬(ix < iy) ∧ ¬(ix = iy) := ⟨fun h => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => by omega⟩
    have heq : iy = ix ↔ ix = iy := ⟨fun h => h.symm, fun h => h.symm⟩
    rcases Decidable.em (ix < iy) with h1 | h1 <;> rcases Decidable.em (ix = iy) with h2 | h2 <;>
      simp [h1, h2, s1OrdBits, hgt, heq]
  · simp only [compare, compareOfLessAndEq]
    have hgt : iy < ix ↔ ¬(ix < iy) ∧ ¬(ix = iy) := ⟨fun h => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => by omega⟩
    have heq : iy = ix ↔ ix = iy := ⟨fun h => h.symm, fun h => h.symm⟩
    rcases Decidable.em (ix < iy) with h1 | h1 <;> rcases Decidable.em (ix = iy) with h2 | h2 <;>
      simp [h1, h2, s1OrdBits, hgt, heq]
  · simp only [compare, compareOfLessAndEq]
    intro h1 h2
    split at h1
    · next hlt1 =>
      split at h2
      · next hlt2 =>
        have hlt3 : ix < iz := Int.lt_trans hlt1 hlt2
        simp [hlt3, s1OrdBits]
      · split at h2 <;> cases h2
    · split at h1 <;> cases h1
  · simp only [compare, compareOfLessAndEq]
    intro h1 h2
    split at h1
    · cases h1
    · split at h1
      · next _ heq1 =>
        split at h2
        · cases h2
        · split at h2
          · next _ heq2 =>
            subst heq1; subst heq2; simp [s1OrdBits]
          · cases h2
      · cases h1

/-- **`Greater` transitivity** for `evalThreeWayCompare` across EVERY integer width (`GoodSize`)
and signedness, completing the transitivity triple (`Less`, `Equal`, `Greater`) of
`mr_threeWayCompare_total_order_laws`. -/
theorem mr_threeWayCompare_gt_transitive
    (it : IntType) (hgood : GoodSize it.size.bytes) (x y z : Nat)
    (hx : x < 2 ^ (8 * it.size.bytes)) (hy : y < 2 ^ (8 * it.size.bytes))
    (hz : z < 2 ^ (8 * it.size.bytes)) :
    evalThreeWayCompare ⟨x, it.size.bytes⟩ ⟨y, it.size.bytes⟩ (signednessBool it.signed) =
        some ⟨1, 1⟩ →
      evalThreeWayCompare ⟨y, it.size.bytes⟩ ⟨z, it.size.bytes⟩ (signednessBool it.signed) =
        some ⟨1, 1⟩ →
      evalThreeWayCompare ⟨x, it.size.bytes⟩ ⟨z, it.size.bytes⟩ (signednessBool it.signed) =
        some ⟨1, 1⟩ := by
  intro h1 h2
  obtain ⟨_, _, hAyx, _, _, _⟩ := mr_threeWayCompare_total_order_laws it hgood y x z hy hx hz
  obtain ⟨_, _, hAzy, _, hTzyx, _⟩ := mr_threeWayCompare_total_order_laws it hgood z y x hz hy hx
  obtain ⟨_, _, hAzx, _, _, _⟩ := mr_threeWayCompare_total_order_laws it hgood z x y hz hx hy
  exact hAzx.mp (hTzyx (hAzy.mpr h2) (hAyx.mpr h1))

/-- **Universal total-order laws for `three_way_compare::<char>`** over ALL `c₁ c₂ c₃ : Char`
(Trusted encodes `char` as its `u32` scalar value, compared unsigned): reflexivity, trichotomy,
antisymmetry, and full transitivity (`Less`, `Equal`, `Greater`). -/
theorem mr_threeWayCompare_char_total_order_laws (c₁ c₂ c₃ : Char) :
    let e := fun (a b : Char) =>
      evalThreeWayCompare ⟨a.val.toNat, 4⟩ ⟨b.val.toNat, 4⟩ false
    e c₁ c₁ = some ⟨0, 1⟩ ∧
    (e c₁ c₂ = some ⟨255, 1⟩ ∨ e c₁ c₂ = some ⟨0, 1⟩ ∨ e c₁ c₂ = some ⟨1, 1⟩) ∧
    (e c₁ c₂ = some ⟨255, 1⟩ ↔ e c₂ c₁ = some ⟨1, 1⟩) ∧
    (e c₁ c₂ = some ⟨0, 1⟩ ↔ e c₂ c₁ = some ⟨0, 1⟩) ∧
    (e c₁ c₂ = some ⟨255, 1⟩ → e c₂ c₃ = some ⟨255, 1⟩ → e c₁ c₃ = some ⟨255, 1⟩) ∧
    (e c₁ c₂ = some ⟨0, 1⟩ → e c₂ c₃ = some ⟨0, 1⟩ → e c₁ c₃ = some ⟨0, 1⟩) ∧
    (e c₁ c₂ = some ⟨1, 1⟩ → e c₂ c₃ = some ⟨1, 1⟩ → e c₁ c₃ = some ⟨1, 1⟩) := by
  have hGood4 : GoodSize ({ signed := .Unsigned, size := ⟨4⟩ } : IntType).size.bytes :=
    Or.inr (Or.inr (Or.inl rfl))
  have h₁ : c₁.val.toNat < 2 ^ (8 * 4) := c₁.val.toBitVec.isLt
  have h₂ : c₂.val.toNat < 2 ^ (8 * 4) := c₂.val.toBitVec.isLt
  have h₃ : c₃.val.toNat < 2 ^ (8 * 4) := c₃.val.toBitVec.isLt
  obtain ⟨hR, hTri, hAL, hAE, hTL, hTE⟩ :=
    mr_threeWayCompare_total_order_laws ⟨.Unsigned, ⟨4⟩⟩ hGood4 _ _ _ h₁ h₂ h₃
  exact ⟨hR, hTri, hAL, hAE, hTL, hTE,
    mr_threeWayCompare_gt_transitive ⟨.Unsigned, ⟨4⟩⟩ hGood4 _ _ _ h₁ h₂ h₃⟩

/-- **`rust#164472` pure repeatability theorem**: `evalThreeWayCompare` is a pure mathematical
function of its scalar operands and signedness (memory-free, deterministic, identical across
repeated calls), `evalNonSelectIntrinsicCall .threeWayCompare` into a direct local destination
preserves `s.memory` completely when `s.memory.borrows = []` (leaving globals/callees untouched),
and in BOTH `basic` and `treeBorrows` modes Case `28` (`okPair 255 255`) contrasts with stateful
Case `29` (`okPair 255 1`) on Trusted and MiniRust. -/
theorem mr_threeWayCompare_pure_repeatability
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl)
    (layouts : LayoutTable) (argOps : List Operand) (lhs rhs : ScalarInt)
    (locals' : List LocalSlot) (dst : Nat) (targetBb : BasicBlockIdx)
    (isSigned : Bool) (outSc : ScalarInt)
    (hSign : resolveIntrinsicIsSigned target decls layouts argOps (allowChar := true) = some isSigned)
    (hEval : evalThreeWayCompare lhs rhs isSigned = some outSc) :
    evalNonSelectIntrinsicCall .threeWayCompare s target decls layouts argOps
        [.scalar lhs, .scalar rhs] locals' { local_ := dst, projection := [] } targetBb =
      writeIntrinsicReturn s locals' { local_ := dst, projection := [] } targetBb (.scalar outSc) ∧
    (∀ updatedLocals,
      s.memory.borrows = [] →
      writePlaceValue locals' [] { local_ := dst, projection := [] } (.scalar outSc)
          (callStack := s.memory.callStack) = .ok updatedLocals →
      writeIntrinsicReturn s locals' { local_ := dst, projection := [] } targetBb (.scalar outSc) =
        MirStepNode.step {
          frame := { s.frame with blockIdx := targetBb, stmtIdx := 0, locals := updatedLocals }
          memory := s.memory
        }) ∧
    (∀ tb : Bool,
      mrS1TrustedObserve tb 28 = .okPair 255 255 ∧
      mrS1TrustedObserve tb 29 = .okPair 255 1 ∧
      mrS1Observe tb 28 = .okPair 255 255 ∧
      mrS1Observe tb 29 = .okPair 255 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [evalNonSelectIntrinsicCall, hSign, writeIntrinsicScalarResult, hEval]
  · intro updatedLocals hB hW
    simp only [writeIntrinsicReturn, hB, hW, invalidateDirectDestWriteBorrows]
  · intro tb
    cases tb with
    | false =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mrS1TrustedObserve_eq_expected false 28 (by decide)]; rfl
      · rw [mrS1TrustedObserve_eq_expected false 29 (by decide)]; rfl
      · rw [mrS1_trusted_agreement false 28, mrS1TrustedObserve_eq_expected false 28 (by decide)]; rfl
      · rw [mrS1_trusted_agreement false 29, mrS1TrustedObserve_eq_expected false 29 (by decide)]; rfl
    | true =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mrS1TrustedObserve_eq_expected true 28 (by decide)]; rfl
      · rw [mrS1TrustedObserve_eq_expected true 29 (by decide)]; rfl
      · rw [mrS1_trusted_agreement true 28, mrS1TrustedObserve_eq_expected true 28 (by decide)]; rfl
      · rw [mrS1_trusted_agreement true 29, mrS1TrustedObserve_eq_expected true 29 (by decide)]; rfl

/-! ### `D3` Universal Laws (`ub_checks`, `const_eval_select`, `size_of_val`, `align_of_val`) -/

/-- **Universal `ub_checks` law**: 0 args returns `true` (`⟨1, 1⟩`), any non-empty arg list faults
with `.ub`. -/
theorem mr_ubChecks_universal
    (s : MachineState) (target : ResolvedCallTarget) (decls : List LocalDecl)
    (layouts : LayoutTable) (argOps : List Operand) (locals' : List LocalSlot)
    (dst : Place) (targetBb : BasicBlockIdx) (v : MirSemantics.Value) (rest : List MirSemantics.Value) :
    evalNonSelectIntrinsicCall .ubChecks s target decls layouts argOps [] locals' dst targetBb =
      writeIntrinsicReturn s locals' dst targetBb (.scalar ⟨1, 1⟩) ∧
    evalNonSelectIntrinsicCall .ubChecks s target decls layouts argOps (v :: rest) locals' dst targetBb =
      MirStepNode.fail .ub :=
  ⟨rfl, rfl⟩

/-- **Universal `const_eval_select` laws**:
1. Non-tuple scalar argument faults with `.ub`;
2. Nested `const_eval_select` as direct runtime callee faults with `.ub`;
3. Direct runtime intrinsic `wrapping_add` executes `evalWrappingAdd` inline. -/
theorem mr_constEvalSelect_universal
    (s : MachineState) (decls : List LocalDecl) (layouts : LayoutTable)
    (locals' : List LocalSlot) (dst : Place) (targetBb : BasicBlockIdx) (unwind : UnwindAction)
    (sc : ScalarInt) (cVal rtVal : MirSemantics.Value) (a b : ScalarInt) :
    let t : ResolvedCallTarget :=
      { defPath := "core::intrinsics::const_eval_select",
        typeArgs := [.tuple [.uint .u8, .uint .u8]], fnSig := none, isIndirect := false }
    evalDirectRustIntrinsic? s none t decls layouts [] [.scalar sc, cVal, rtVal] locals' dst targetBb unwind =
      some (MirStepNode.fail .ub) ∧
    (s.memory.callees = [] →
      evalDirectRustIntrinsic? s none t decls layouts
          [s1ConstU8 0, s1FnOp "s1::const_fn_u8", s1FnOp "core::intrinsics::const_eval_select"]
          [.aggregate 0 [.scalar a, .scalar b], .unit, .unit] locals' dst targetBb unwind =
        some (MirStepNode.fail .ub)) ∧
    (s.memory.callees = [] →
      evalDirectRustIntrinsic? s none t decls layouts
          [s1ConstU8 0, s1FnOp "s1::const_fn_u8", s1FnOp "core::intrinsics::wrapping_add" [.uint .u8]]
          [.aggregate 0 [.scalar a, .scalar b], .unit, .unit] locals' dst targetBb unwind =
        some (writeIntrinsicScalarResult s locals' dst targetBb (evalWrappingAdd a b))) := by
  refine ⟨rfl, fun hC => ?_, fun hC => ?_⟩
  · unfold evalDirectRustIntrinsic?
    dsimp only [classifyRustIntrinsic?, unpackConstEvalSelectArgs?,
      resolveConstEvalSelectTarget?, extractCalleeDefPath?, extractCalleeTypeArgs,
      Trusted.Sequence.length]
    rw [show lookupCallee s.memory.callees layouts "core::intrinsics::const_eval_select" [] s.memory.traitImpls = none by
      simp [lookupCallee, resolveCalleeBodyAndArgs?, findCallee?, hC]]
    rfl
  · unfold evalDirectRustIntrinsic?
    dsimp only [classifyRustIntrinsic?, unpackConstEvalSelectArgs?,
      resolveConstEvalSelectTarget?, extractCalleeDefPath?, extractCalleeTypeArgs,
      Trusted.Sequence.length, isDirectExactDivTarget, withConstEvalSelectIntrinsicTypeArgs,
      evalNonSelectIntrinsicCall]
    have hRes : resolveCalleeBodyAndArgs? [] "core::intrinsics::wrapping_add" [.uint .u8] s.memory.traitImpls = none := by
      unfold resolveCalleeBodyAndArgs?
      dsimp only
      cases collectMatchingTraitImpls [] (s.memory.traitImpls ++ flatMapTraitImpls [])
          "core::intrinsics::wrapping_add" [.uint .u8] with
      | nil => rfl
      | cons hd tl =>
        dsimp only
        cases filterMostSpecificTraitImpls (hd :: tl) (hd :: tl) with
        | nil => rfl
        | cons w rest =>
          rcases w with ⟨w1, w2⟩
          cases rest with
          | cons _ _ => cases w2 <;> rfl
          | nil => cases w2 <;> rfl
    rw [show lookupCallee s.memory.callees layouts "core::intrinsics::wrapping_add" [.uint .u8] s.memory.traitImpls = none by
      simp [lookupCallee, hC, hRes]]
    rfl

/-- **Universal slice dynamic layout correspondence**: connects Trusted `evalSliceSizeOfVal`
directly to MiniRust `LayoutStrategy.compute_size_and_align` (`.Slice ⟨elemSz⟩ align`) AND
MiniRust's `inBounds _ .Signed x86_64.PTR_SIZE` (`isize::MAX`) guard! -/
theorem mr_evalSliceSizeOfVal_correspondence
    {P : Type} (vtables : ThinPointer P → Interp VTable)
    (elemSz : Nat) (align : LibSpecr.Align) (len : Nat) (hlen : len < 2 ^ 64) :
    LayoutStrategy.compute_size_and_align vtables (.Slice ⟨elemSz⟩ align)
        (some (.ElementCount (len : Int))) = .ok (⟨len * elemSz⟩, align) ∧
    (evalSliceSizeOfVal elemSz ⟨len, 8⟩ = some ⟨elemSz * len, 8⟩ ↔
      inBounds (elemSz * len : Int) .Signed x86_64.PTR_SIZE = true) ∧
    (evalSliceSizeOfVal elemSz ⟨len, 8⟩ = none ↔
      inBounds (elemSz * len : Int) .Signed x86_64.PTR_SIZE = false) := by
  have hMod : wrapScalarBits len (scalarModulus 8) = len := by
    rw [wrapScalarBits_eq, scalarModulus_eq]; exact Nat.mod_eq_of_lt hlen
  have hHalf : signedHalfModulus 8 = 2 ^ 63 := by decide
  have hNonneg : (0 : Int) ≤ (len : Int) * (elemSz : Int) := Int.mul_nonneg (by omega) (by omega)
  have hToNat : ((len : Int) * (elemSz : Int)).toNat = len * elemSz := by
    rw [← Int.natCast_mul]; rfl
  have hIb : inBounds ((elemSz * len : Nat) : Int) .Signed x86_64.PTR_SIZE =
      decide (elemSz * len < 2 ^ 63) := by
    unfold inBounds
    have hBits : Size.bits x86_64.PTR_SIZE - 1 = 63 := by decide
    rw [hBits]
    have hGe : -((2 : Int) ^ 63) ≤ ((elemSz * len : Nat) : Int) := by omega
    simp only [hGe, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hPow : ((2 ^ 63 : Nat) : Int) = (2 : Int) ^ 63 := by decide
    exact ⟨fun h => by omega, fun h => by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold LayoutStrategy.compute_size_and_align
    dsimp only
    simp only [hNonneg, ↓reduceIte, hToNat]
    rfl
  · simp only [evalSliceSizeOfVal, hMod, hHalf, nat_ble_eq_decide, Nat.mul_eq]
    rw [← Int.natCast_mul, hIb]
    rcases Decidable.em (elemSz * len < 2 ^ 63) with hlt | hlt
    · have hnot : ¬(2 ^ 63 ≤ elemSz * len) := by omega
      simp only [hlt, hnot, decide_true, decide_false]
    · have hge : 2 ^ 63 ≤ elemSz * len := by omega
      simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, reduceCtorEq]
  · simp only [evalSliceSizeOfVal, hMod, hHalf, nat_ble_eq_decide, Nat.mul_eq]
    rw [← Int.natCast_mul, hIb]
    rcases Decidable.em (elemSz * len < 2 ^ 63) with hlt | hlt
    · have hnot : ¬(2 ^ 63 ≤ elemSz * len) := by omega
      simp only [hlt, hnot, decide_true, decide_false, reduceCtorEq]
    · have hge : 2 ^ 63 ≤ elemSz * len := by omega
      simp only [hlt, hge, decide_true, decide_false]

/-- **Universal `Type.layout` parity** on thin sized types (`u32`, `()`, `(u32, u32)`, `u64`) and
slices (`[u32]`, `str`). -/
theorem mr_typeLayout_thin_and_slice :
    Type.layout u32Ty = .ok (.Sized ⟨4⟩ ⟨4⟩) ∧
    Type.layout unitType = .ok (.Sized ⟨0⟩ ⟨1⟩) ∧
    Type.layout s1MrPairU32Ty = .ok (.Sized ⟨8⟩ ⟨4⟩) ∧
    Type.layout mrU64Ty = .ok (.Sized ⟨8⟩ ⟨8⟩) ∧
    Type.layout mrSliceU32Ty = .ok (.Slice ⟨4⟩ ⟨4⟩) ∧
    Type.layout mrStrTy = .ok (.Slice ⟨1⟩ ⟨1⟩) ∧
    intrinsicTailIsExtern 8 s1ExternRigid = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> rfl

/-! ### `D4` Universal `verus#3633` & `slice::from_raw_parts` Laws -/

/-- **`verus#3633` universal raw-pointer copy drop-inertia law**:
1. In Trusted `evalOperand`, copying a live initialized raw-pointer local `l` holding `.ptr p 8`
   returns `.ok (.ptr p 8) locals` — leaving `locals` completely unchanged (source stays live &
   copyable) and never invoking drop glue or altering borrows/pointee state.
2. In MiniRust, `TreeBorrowsMemory.retag_ptr` on `.Raw _` is universally a no-op (zero TB access).
3. In Trusted `evalTerminator`, `.drop { local_ := l, projection := [] } target unwind` on a live
   local (with no active protectors) transitions directly to `target`, de-initializing ONLY slot `l`
   without consulting `s.memory.callees` (even when `s1GuardedDrop ∈ s.memory.callees`) and leaving
   `s.memory.globals` and `s.memory.callees` completely untouched! -/
theorem mr_rawPtr_copy_drop_inertia_universal
    (locals : List LocalSlot) (l : Nat) (p : ProvenancePtr)
    (borrows : List BorrowEntry) (globals : List CapturedAllocation)
    (layouts : LayoutTable) (callerLocals : List LocalSlot) (decls : List LocalDecl)
    (callStack : List SavedCallerFrame)
    (hSlot : Trusted.Sequence.get? locals l = .some (.init (.ptr p 8)))
    (tbm : TreeBorrowsMemory x86_64) (frameExtra : TreeBorrowsFrameExtra)
    (ptr : Pointer TreeBorrowsProvenance) (metaKind : PointerMetaKind)
    (fnEntry fnImplicitWrites : Bool)
    (vtableLookup : ThinPointer TreeBorrowsProvenance → Interp VTable)
    (s : MachineState) (currentBody : Option CapturedMir) (target : BasicBlockIdx)
    (unwind : UnwindAction) (span : String) (dropLocals : List LocalSlot)
    (hDropSlot : Trusted.Sequence.get? s.frame.locals l = .some (.init (.ptr p 8)))
    (hDropSet : Trusted.Sequence.set? s.frame.locals l .uninit = .some dropLocals)
    (hNoProt : s.memory.activeProtectors = []) :
    evalOperand locals (.copy { local_ := l, projection := [] })
        borrows globals layouts callerLocals decls callStack =
      .ok (.ptr p 8) locals ∧
    TreeBorrowsMemory.retag_ptr tbm frameExtra ptr (.Raw metaKind) fnEntry fnImplicitWrites vtableLookup =
      .ok (ptr, tbm, frameExtra) ∧
    MirSemantics.evalTerminator s
        { kind := .drop { local_ := l, projection := [] } target unwind, span := span }
        currentBody =
      MirStepNode.step {
        s with
        frame := { blockIdx := target, stmtIdx := 0, locals := dropLocals }
        memory := {
          s.memory with
          borrows := invalidateConflictingBorrows s.memory.borrows l .none
            (Trusted.Sequence.length s.memory.callStack)
        }
      } := by
  refine ⟨?_, rfl, ?_⟩
  · simp [evalOperand, readProjectedValue, hSlot]
  · simp only [MirSemantics.evalTerminator, hDropSlot, hDropSet, hNoProt]

/-- **Universal `slice::from_raw_parts` `checkPtrM` UB laws** on `Mach` & `MachTB`:
for `&[u32]` (`mrSliceU32Pointee`), `checkPtrM` universally faults with UB on:
1. Null address (even when `len = 0`!);
2. Misaligned address (`addr % 4 ≠ 0`) with in-range `len`;
3. `isize::MAX`-overflowing length (`len ≥ 2^61` with `len < 2^64`). -/
theorem mr_slice_checkPtrM_ub_laws {M : Type} [Memory M] [MemoryOps M]
    (m : Option (Machine M)) (prov : Option (Memory.Provenance M))
    (addr len : Int) (hAddrB : inBounds addr .Unsigned x86_64.PTR_SIZE = true)
    (hLenB : IntType.can_represent IntType.usize_ty len = true) :
    -- 1. Null data pointer (even with `len = 0`) -> UB
    (checkPtrM { thin_pointer := { addr := 0, provenance := prov },
                 metadata := some (.ElementCount 0) }
        (.Ref .Immutable mrSliceU32Pointee) m =
      .error (.ub "Value::Ptr: null safe pointer")) ∧
    -- 2. Misaligned address (`addr ≠ 0`, `¬(addr % 4 = 0)`, `len = 1`) -> UB
    (addr ≠ 0 → addr % 4 ≠ 0 →
      checkPtrM { thin_pointer := { addr := addr, provenance := prov },
                  metadata := some (.ElementCount 1) }
          (.Ref .Immutable mrSliceU32Pointee) m =
        .error (.ub "Value::Ptr: unaligned safe pointer")) ∧
    -- 3. Overflowing length (`4 * len ≥ 2^63`) -> UB
    (0 ≤ len → (2 ^ 63 : Int) ≤ 4 * len →
      checkPtrM { thin_pointer := { addr := addr, provenance := prov },
                  metadata := some (.ElementCount len) }
          (.Ref .Immutable mrSliceU32Pointee) m =
        .error (.ub "Value::Ptr: total size exeeds isize::MAX")) := by
  have hE : ∀ msg, ensureElseUb true msg = pure () := fun _ => rfl
  have hEF : ∀ msg, ensureElseUb false msg = .error (.ub msg) := fun _ => rfl
  have hErrBind : ∀ {α β : Type} (e : Stop) (f : α → Interp β),
      (Except.error e >>= f) = .error e := fun _ _ => rfl
  have hAddr0 : inBounds (0 : Int) .Unsigned x86_64.PTR_SIZE = true := by decide
  have hLen0 : IntType.can_represent IntType.usize_ty 0 = true := by decide
  have hLen1 : IntType.can_represent IntType.usize_ty 1 = true := by decide
  have hSz0 : inBounds ((0 : Nat) : Int) .Signed x86_64.PTR_SIZE = true := by decide
  have hSz4 : inBounds ((4 : Nat) : Int) .Signed x86_64.PTR_SIZE = true := by decide
  have hMetaOk : ∀ (k : Int), IntType.can_represent IntType.usize_ty k = true →
      checkPtrMetadataM (Provenance := Memory.Provenance M) (some (.ElementCount k))
        (PtrType.meta_kind (.Ref .Immutable mrSliceU32Pointee))
        (m.map (vtableFromPtrM ·)) = pure () := by
    intro k hk
    unfold checkPtrMetadataM
    change ensureElseUb (IntType.can_represent IntType.usize_ty k) "Value::Int: invalid integer value" = pure ()
    rw [hk]; rfl
  have hCsOk : ∀ (vt : ThinPointer (Memory.Provenance M) → Interp VTable) (k : Int) (hk : 0 ≤ k * 4),
      LayoutStrategy.compute_size_and_align vt mrSliceU32Pointee.layout (some (.ElementCount k)) =
        pure (⟨(k * 4).toNat⟩, ⟨4⟩) := by
    intro vt k hk
    unfold LayoutStrategy.compute_size_and_align
    dsimp only
    change (if 0 ≤ k * 4 then (pure (LibSpecr.Size.mk (k * 4).toNat, LibSpecr.Align.mk 4) : Interp (LibSpecr.Size × LibSpecr.Align)) else _) = _
    simp only [hk, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · unfold checkPtrM
    rw [hAddr0, hE, pure_bind, hMetaOk 0 hLen0, pure_bind]
    dsimp only [PtrType.safe_pointee]
    rw [hCsOk _ 0 (by decide), pure_bind]
    dsimp only
    rw [show ((0 : Int) * 4).toNat = 0 from rfl, hSz0, hE, pure_bind]
    rfl
  · intro hne hmis
    have hneB : (addr != 0) = true := bne_iff_ne.mpr hne
    have hAlignF : Align.is_aligned ⟨4⟩ addr = false := by
      simp only [Align.is_aligned, beq_eq_false_iff_ne]
      exact hmis
    unfold checkPtrM
    rw [hAddrB, hE, pure_bind, hMetaOk 1 hLen1, pure_bind]
    dsimp only [PtrType.safe_pointee]
    rw [hCsOk _ 1 (by decide), pure_bind]
    dsimp only
    rw [show ((1 : Int) * 4).toNat = 4 from rfl, hSz4, hE, pure_bind, hneB, hE, pure_bind,
      hAlignF, hEF, hErrBind]
  · intro hnn hbig
    have hmulnn : (0 : Int) ≤ len * 4 := by omega
    have hIbF : inBounds (((len * 4).toNat : Nat) : Int) .Signed x86_64.PTR_SIZE = false := by
      have hto : (((len * 4).toNat : Nat) : Int) = len * 4 := Int.toNat_of_nonneg hmulnn
      rw [hto]
      unfold inBounds
      have hBits : Size.bits x86_64.PTR_SIZE - 1 = 63 := by decide
      rw [hBits]
      have hNotLt : ¬(len * 4 < (2 : Int) ^ 63) := by omega
      simp only [hNotLt, decide_false, Bool.and_false]
    unfold checkPtrM
    rw [hAddrB, hE, pure_bind, hMetaOk len hLenB, pure_bind]
    dsimp only [PtrType.safe_pointee]
    rw [hCsOk _ len hmulnn, pure_bind]
    dsimp only
    rw [hIbF, hEF, hErrBind]

/-! ### Exhaustive 15/15 `Stage1ExtraIntrinsic` Partition Theorem (MiniRust Side) -/

/-- Exact 15-constructor enumeration mirroring `LeanMiriSpec.Correspondence.Stage1ExtraIntrinsic`
(`CallLM4_2.lean:2494-2554`) without importing `LeanMiriSpec.*`. -/
inductive S1ExtraIntrinsic : Type where
  | ubChecks
  | constEvalSelect
  | wrappingAdd
  | wrappingSub
  | wrappingMul
  | uncheckedShl
  | uncheckedShr
  | uncheckedAdd
  | uncheckedSub
  | uncheckedMul
  | uncheckedDiv
  | uncheckedRem
  | threeWayCompare
  | sizeOfVal
  | alignOfVal
  deriving DecidableEq, Repr

/-- Canonical `DefPath` of each of the 15 `Stage1ExtraIntrinsic` ops. -/
def S1ExtraIntrinsic.defPath : S1ExtraIntrinsic → DefPath
  | .ubChecks => "core::intrinsics::ub_checks"
  | .constEvalSelect => "core::intrinsics::const_eval_select"
  | .wrappingAdd => "core::intrinsics::wrapping_add"
  | .wrappingSub => "core::intrinsics::wrapping_sub"
  | .wrappingMul => "core::intrinsics::wrapping_mul"
  | .uncheckedShl => "core::intrinsics::unchecked_shl"
  | .uncheckedShr => "core::intrinsics::unchecked_shr"
  | .uncheckedAdd => "core::intrinsics::unchecked_add"
  | .uncheckedSub => "core::intrinsics::unchecked_sub"
  | .uncheckedMul => "core::intrinsics::unchecked_mul"
  | .uncheckedDiv => "core::intrinsics::unchecked_div"
  | .uncheckedRem => "core::intrinsics::unchecked_rem"
  | .threeWayCompare => "core::intrinsics::three_way_compare"
  | .sizeOfVal => "core::intrinsics::size_of_val"
  | .alignOfVal => "core::intrinsics::align_of_val"

/-- Matching Stage-1 `RustIntrinsicKind` constructor of each `S1ExtraIntrinsic`. -/
def S1ExtraIntrinsic.toRustIntrinsicKind : S1ExtraIntrinsic → RustIntrinsicKind
  | .ubChecks => .ubChecks
  | .constEvalSelect => .constEvalSelect
  | .wrappingAdd => .wrappingAdd
  | .wrappingSub => .wrappingSub
  | .wrappingMul => .wrappingMul
  | .uncheckedShl => .uncheckedShl
  | .uncheckedShr => .uncheckedShr
  | .uncheckedAdd => .uncheckedAdd
  | .uncheckedSub => .uncheckedSub
  | .uncheckedMul => .uncheckedMul
  | .uncheckedDiv => .uncheckedDiv
  | .uncheckedRem => .uncheckedRem
  | .threeWayCompare => .threeWayCompare
  | .sizeOfVal => .sizeOfVal
  | .alignOfVal => .alignOfVal

/-- Non-empty list of canonical matrix case indices exercising each of the 15 intrinsics. -/
def S1ExtraIntrinsic.matrixCases : S1ExtraIntrinsic → List Nat
  | .ubChecks => [31, 32]
  | .constEvalSelect => [33, 34, 35, 36]
  | .wrappingAdd => [0, 34]
  | .wrappingSub => [1]
  | .wrappingMul => [2]
  | .uncheckedShl => [18, 19, 20]
  | .uncheckedShr => [21, 22, 23]
  | .uncheckedAdd => [3, 4, 5]
  | .uncheckedSub => [6, 7, 8]
  | .uncheckedMul => [9, 10, 11]
  | .uncheckedDiv => [12, 13, 14]
  | .uncheckedRem => [15, 16, 17]
  | .threeWayCompare => [24, 25, 26, 27, 28, 30]
  | .sizeOfVal => [37, 38, 39, 40, 41, 42]
  | .alignOfVal => [43, 44, 45, 46, 47, 48]

/-- All 15 `Stage1ExtraIntrinsic` variants in canonical order. -/
def allS1ExtraIntrinsics : List S1ExtraIntrinsic :=
  [.ubChecks, .constEvalSelect, .wrappingAdd, .wrappingSub, .wrappingMul,
   .uncheckedShl, .uncheckedShr, .uncheckedAdd, .uncheckedSub, .uncheckedMul,
   .uncheckedDiv, .uncheckedRem, .threeWayCompare, .sizeOfVal, .alignOfVal]

theorem allS1ExtraIntrinsics_complete (k : S1ExtraIntrinsic) : k ∈ allS1ExtraIntrinsics := by
  cases k <;> simp [allS1ExtraIntrinsics]

/-- **Exhaustive 15/15 `Stage1ExtraIntrinsic` MiniRust coverage theorem**:
for EVERY `k : S1ExtraIntrinsic`,
1. Trusted `classifyRustIntrinsic? k.defPath = some k.toRustIntrinsicKind`;
2. `k.matrixCases` is non-empty and every index lies strictly below `mrS1CaseCount`;
3. Trusted `stepMirFn` agrees with MiniRust `stepM` on EVERY index in `k.matrixCases` across BOTH
   `basic` (`tb = false`) and `treeBorrows` (`tb = true`) modes, AND the primary positive case
   `k.matrixCases[0]` is a non-`.ub`, non-`.unsupported` normal return! -/
theorem mr_all_15_stage1_extra_intrinsics_covered (k : S1ExtraIntrinsic) :
    classifyRustIntrinsic? k.defPath = some k.toRustIntrinsicKind ∧
    k.matrixCases ≠ [] ∧
    (∀ idx ∈ k.matrixCases, idx < mrS1CaseCount ∧
      (∀ tb : Bool, mrS1Observe tb idx = mrS1TrustedObserve tb idx)) ∧
    (∃ idx ∈ k.matrixCases,
      mrS1TrustedObserve false idx ≠ .ub ∧ mrS1TrustedObserve false idx ≠ .unsupported ∧
      mrS1Observe false idx = mrS1TrustedObserve false idx) := by
  refine ⟨by cases k <;> rfl, by cases k <;> simp [S1ExtraIntrinsic.matrixCases], ?_, ?_⟩
  · intro idx hmem
    refine ⟨?_, fun tb => mrS1_trusted_agreement tb idx⟩
    cases k <;> simp [S1ExtraIntrinsic.matrixCases, mrS1CaseCount] at hmem ⊢ <;> omega
  · have hOk : ∀ idx, idx < mrS1CaseCount →
        mrS1TrustedExpectedBasic.getD idx .unsupported ≠ .ub →
        mrS1TrustedExpectedBasic.getD idx .unsupported ≠ .unsupported →
        mrS1TrustedObserve false idx ≠ .ub ∧ mrS1TrustedObserve false idx ≠ .unsupported ∧
        mrS1Observe false idx = mrS1TrustedObserve false idx := by
      intro idx hi h1 h2
      have hEq := mrS1TrustedObserve_eq_expected false idx hi
      exact ⟨by rw [hEq]; exact h1, by rw [hEq]; exact h2, mrS1_trusted_agreement false idx⟩
    cases k with
    | ubChecks => exact ⟨31, by simp [S1ExtraIntrinsic.matrixCases], hOk 31 (by decide) (by decide) (by decide)⟩
    | constEvalSelect => exact ⟨33, by simp [S1ExtraIntrinsic.matrixCases], hOk 33 (by decide) (by decide) (by decide)⟩
    | wrappingAdd => exact ⟨0, by simp [S1ExtraIntrinsic.matrixCases], hOk 0 (by decide) (by decide) (by decide)⟩
    | wrappingSub => exact ⟨1, by simp [S1ExtraIntrinsic.matrixCases], hOk 1 (by decide) (by decide) (by decide)⟩
    | wrappingMul => exact ⟨2, by simp [S1ExtraIntrinsic.matrixCases], hOk 2 (by decide) (by decide) (by decide)⟩
    | uncheckedShl => exact ⟨18, by simp [S1ExtraIntrinsic.matrixCases], hOk 18 (by decide) (by decide) (by decide)⟩
    | uncheckedShr => exact ⟨21, by simp [S1ExtraIntrinsic.matrixCases], hOk 21 (by decide) (by decide) (by decide)⟩
    | uncheckedAdd => exact ⟨3, by simp [S1ExtraIntrinsic.matrixCases], hOk 3 (by decide) (by decide) (by decide)⟩
    | uncheckedSub => exact ⟨6, by simp [S1ExtraIntrinsic.matrixCases], hOk 6 (by decide) (by decide) (by decide)⟩
    | uncheckedMul => exact ⟨9, by simp [S1ExtraIntrinsic.matrixCases], hOk 9 (by decide) (by decide) (by decide)⟩
    | uncheckedDiv => exact ⟨12, by simp [S1ExtraIntrinsic.matrixCases], hOk 12 (by decide) (by decide) (by decide)⟩
    | uncheckedRem => exact ⟨15, by simp [S1ExtraIntrinsic.matrixCases], hOk 15 (by decide) (by decide) (by decide)⟩
    | threeWayCompare => exact ⟨24, by simp [S1ExtraIntrinsic.matrixCases], hOk 24 (by decide) (by decide) (by decide)⟩
    | sizeOfVal => exact ⟨37, by simp [S1ExtraIntrinsic.matrixCases], hOk 37 (by decide) (by decide) (by decide)⟩
    | alignOfVal => exact ⟨43, by simp [S1ExtraIntrinsic.matrixCases], hOk 43 (by decide) (by decide) (by decide)⟩

end SymbolicCorrespondence

/-! ## §4. Episode 1 MiniRust Capstones & Trailing `run_cmd` Audit -/

/-- **Episode 1 MiniRust matrix & agreement capstone**. -/
theorem ep1_minirust_stage1_extra_intrinsics_capstone :
    type_of% mrS1Observe_table ∧
    type_of% @mrS1Observe_out_of_range ∧
    type_of% mrS1Observe_mode_sensitivity ∧
    type_of% mrS1TrustedObserve_table ∧
    type_of% @mrS1TrustedObserve_out_of_range ∧
    type_of% mrS1TrustedObserve_mode_sensitivity ∧
    type_of% @mrS1_trusted_agreement ∧
    type_of% mrS1Trusted_companions ∧
    type_of% mrS1_companions ∧
    type_of% mr_ub_and_boundary_reason_locks ∧
    type_of% mrS1Trusted_ub_fault_site_locks ∧
    type_of% mr_ub_reason_mode_invariance ∧
    mrS1CaseCount = s1FixtureCaseCount :=
  ⟨mrS1Observe_table, @mrS1Observe_out_of_range, mrS1Observe_mode_sensitivity,
   mrS1TrustedObserve_table, @mrS1TrustedObserve_out_of_range, mrS1TrustedObserve_mode_sensitivity,
   @mrS1_trusted_agreement, mrS1Trusted_companions, mrS1_companions,
   mr_ub_and_boundary_reason_locks, mrS1Trusted_ub_fault_site_locks,
   mr_ub_reason_mode_invariance, rfl⟩

/-- **Episode 1 MiniRust 100%-constructive universal laws capstone** (`[propext, Quot.sound]` only,
ready for direct 100%-constructive lifting in `Stage1ExtraIntrinsicsDualSpec`). -/
theorem ep1_minirust_stage1_extra_intrinsics_constructive_universal_capstone :
    type_of% @mr_evalThreeWayCompare_int_correspondence ∧
    type_of% @mr_evalThreeWayCompare_char_correspondence ∧
    type_of% @mr_charTy_decode_iff ∧
    type_of% @mr_threeWayCompare_total_order_laws ∧
    type_of% @mr_threeWayCompare_gt_transitive ∧
    type_of% @mr_threeWayCompare_char_total_order_laws ∧
    type_of% @mr_threeWayCompare_pure_repeatability ∧
    type_of% @mr_ubChecks_universal ∧
    type_of% @mr_constEvalSelect_universal ∧
    type_of% @mr_evalSliceSizeOfVal_correspondence ∧
    type_of% mr_typeLayout_thin_and_slice ∧
    type_of% @mr_rawPtr_copy_drop_inertia_universal ∧
    type_of% @mr_slice_checkPtrM_ub_laws ∧
    type_of% @mr_all_15_stage1_extra_intrinsics_covered :=
  ⟨@mr_evalThreeWayCompare_int_correspondence, @mr_evalThreeWayCompare_char_correspondence,
   @mr_charTy_decode_iff,
   @mr_threeWayCompare_total_order_laws, @mr_threeWayCompare_gt_transitive,
   @mr_threeWayCompare_char_total_order_laws, @mr_threeWayCompare_pure_repeatability,
   @mr_ubChecks_universal, @mr_constEvalSelect_universal,
   @mr_evalSliceSizeOfVal_correspondence, mr_typeLayout_thin_and_slice,
   @mr_rawPtr_copy_drop_inertia_universal, @mr_slice_checkPtrM_ub_laws,
   @mr_all_15_stage1_extra_intrinsics_covered⟩

/-- **Episode 1 MiniRust full universal symbolic laws capstone** (including the 10 `D1`
symbolic arithmetic/shift theorems backed by `MiniRustSpec.Correspondence.{Arith,AnnealEval}`). -/
theorem ep1_minirust_stage1_extra_intrinsics_universal_capstone :
    type_of% @mr_evalWrappingAdd_correspondence ∧
    type_of% @mr_evalWrappingSub_correspondence ∧
    type_of% @mr_evalWrappingMul_correspondence ∧
    type_of% @mr_evalUncheckedAdd_correspondence ∧
    type_of% @mr_evalUncheckedSub_correspondence ∧
    type_of% @mr_evalUncheckedMul_correspondence ∧
    type_of% @mr_evalUncheckedDiv_correspondence ∧
    type_of% @mr_evalUncheckedRem_correspondence ∧
    type_of% @mr_evalUncheckedShl_correspondence ∧
    type_of% @mr_evalUncheckedShr_correspondence ∧
    type_of% @mr_evalThreeWayCompare_int_correspondence ∧
    type_of% @mr_evalThreeWayCompare_char_correspondence ∧
    type_of% @mr_charTy_decode_iff ∧
    type_of% @mr_threeWayCompare_total_order_laws ∧
    type_of% @mr_threeWayCompare_gt_transitive ∧
    type_of% @mr_threeWayCompare_char_total_order_laws ∧
    type_of% @mr_threeWayCompare_pure_repeatability ∧
    type_of% @mr_ubChecks_universal ∧
    type_of% @mr_constEvalSelect_universal ∧
    type_of% @mr_evalSliceSizeOfVal_correspondence ∧
    type_of% mr_typeLayout_thin_and_slice ∧
    type_of% @mr_rawPtr_copy_drop_inertia_universal ∧
    type_of% @mr_slice_checkPtrM_ub_laws ∧
    type_of% @mr_all_15_stage1_extra_intrinsics_covered :=
  ⟨@mr_evalWrappingAdd_correspondence, @mr_evalWrappingSub_correspondence,
   @mr_evalWrappingMul_correspondence, @mr_evalUncheckedAdd_correspondence,
   @mr_evalUncheckedSub_correspondence, @mr_evalUncheckedMul_correspondence,
   @mr_evalUncheckedDiv_correspondence, @mr_evalUncheckedRem_correspondence,
   @mr_evalUncheckedShl_correspondence, @mr_evalUncheckedShr_correspondence,
   @mr_evalThreeWayCompare_int_correspondence, @mr_evalThreeWayCompare_char_correspondence,
   @mr_charTy_decode_iff,
   @mr_threeWayCompare_total_order_laws, @mr_threeWayCompare_gt_transitive,
   @mr_threeWayCompare_char_total_order_laws, @mr_threeWayCompare_pure_repeatability,
   @mr_ubChecks_universal, @mr_constEvalSelect_universal,
   @mr_evalSliceSizeOfVal_correspondence, mr_typeLayout_thin_and_slice,
   @mr_rawPtr_copy_drop_inertia_universal, @mr_slice_checkPtrM_ub_laws,
   @mr_all_15_stage1_extra_intrinsics_covered⟩

section AxiomAudit
open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- 1. Strict root isolation: ZERO `Miri.*`, `LeanMiriSpec.*`, or `Anneal.*` imports!
  for modName in env.header.moduleNames do
    if (`Miri).isPrefixOf modName || (`LeanMiriSpec).isPrefixOf modName ||
        (`Anneal).isPrefixOf modName then
      throwError "import-isolation violation: {modName} must not be imported by MiniRustSpec.Stage1ExtraIntrinsicsMR"
  let ns := `MiniRustSpec.Stage1ExtraIntrinsicsMR
  -- 2. Bridge-reality audit: theorems transitively reach real Trusted and MiniRust evaluators.
  let bridgeReq : List (Lean.Name × Lean.Name) :=
    [ (ns ++ `mrS1Observe_table, `MiniRustSpec.Interp.stepM),
      (ns ++ `mrS1Observe_table, `MiniRustSpec.CrossFrameRefAndPanicMR.bootProgramM),
      (ns ++ `mrS1Observe_table, `MiniRustSpec.Interp.placeLoadM),
      (ns ++ `mrS1TrustedObserve_table, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn),
      (ns ++ `mrS1TrustedObserve_table, `Trusted.Rustc.V2026_06_01.MirSemantics.initMachineStateWithCallees),
      (ns ++ `mr_evalWrappingAdd_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalWrappingAdd),
      (ns ++ `mr_evalWrappingAdd_correspondence, `MiniRustSpec.Interp.evalIntBinOp),
      (ns ++ `mr_evalWrappingAdd_correspondence, `MiniRustSpec.Interp.evalIntBinOpWithOverflow),
      (ns ++ `mr_evalWrappingSub_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalWrappingSub),
      (ns ++ `mr_evalWrappingMul_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalWrappingMul),
      (ns ++ `mr_evalUncheckedAdd_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalUncheckedAdd),
      (ns ++ `mr_evalUncheckedSub_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalUncheckedSub),
      (ns ++ `mr_evalUncheckedMul_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalUncheckedMul),
      (ns ++ `mr_evalUncheckedDiv_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalUncheckedDiv),
      (ns ++ `mr_evalUncheckedRem_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalUncheckedRem),
      (ns ++ `mr_evalUncheckedShl_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalUncheckedShl),
      (ns ++ `mr_evalUncheckedShr_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalUncheckedShr),
      (ns ++ `mr_evalThreeWayCompare_int_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalThreeWayCompare),
      (ns ++ `mr_evalThreeWayCompare_int_correspondence, `MiniRustSpec.Interp.evalRelOp),
      (ns ++ `mr_evalSliceSizeOfVal_correspondence, `Trusted.Rustc.V2026_06_01.MirSemantics.evalSliceSizeOfVal),
      (ns ++ `mr_evalSliceSizeOfVal_correspondence, `MiniRustSpec.Interp.LayoutStrategy.compute_size_and_align),
      (ns ++ `mr_typeLayout_thin_and_slice, `MiniRustSpec.Interp.Type.layout),
      (ns ++ `mr_rawPtr_copy_drop_inertia_universal, `Trusted.Rustc.V2026_06_01.MirSemantics.evalOperand),
      (ns ++ `mr_rawPtr_copy_drop_inertia_universal, `Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator),
      (ns ++ `mr_rawPtr_copy_drop_inertia_universal, `MiniRustSpec.Interp.TreeBorrowsMemory.retag_ptr),
      (ns ++ `mrS1_companions, `MiniRustSpec.Interp.stepM),
      (ns ++ `mrS1Trusted_ub_fault_site_locks, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn),
      (ns ++ `mr_ub_and_boundary_reason_locks, `MiniRustSpec.Interp.evalUnOpM),
      (ns ++ `mr_charTy_decode_iff, `MiniRustSpec.Interp.Type.decodeM),
      (ns ++ `mr_slice_checkPtrM_ub_laws, `MiniRustSpec.Interp.checkPtrM),
      (ns ++ `mr_all_15_stage1_extra_intrinsics_covered, `Trusted.Rustc.V2026_06_01.MirSemantics.classifyRustIntrinsic?) ]
  for (thm, req) in bridgeReq do
    let some ci := env.find? thm | throwError "bridge audit: {thm} missing"
    let mut seen : NameSet := {}
    let mut todo : Array Lean.Name := ci.type.getUsedConstants
    if let .defnInfo v := ci then
      todo := todo ++ v.value.getUsedConstants
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if n == req then break
      if ns.isPrefixOf n || (`MiniRustSpec.CrossFrameRefAndPanicMR).isPrefixOf n ||
          (`MiniRustSpec.WideDstAndMaybeUninitMR).isPrefixOf n then
        if let some (.defnInfo v) := env.find? n then
          todo := todo ++ v.value.getUsedConstants
    unless seen.contains req do
      throwError "shadow-evaluator audit: {thm} does not reach real {req}"
  -- 3. Standard-3-axiom purity across the environment, plus 100% constructive `[propext, Quot.sound]`
  -- purity across ALL matrix, Trusted, MiniRust, companion, layout, checkPtrM, total-order,
  -- repeatability, raw-ptr drop-inertia, and 15-intrinsic theorems (with `choiceAllowed` strictly
  -- bounded to the `D1` symbolic arithmetic theorems inheriting `Classical.choice` from upstream
  -- `MiniRustSpec.Correspondence.{Arith,AnnealEval}`).
  let choiceAllowed : List Lean.Name :=
    [ ns ++ `mr_evalWrappingAdd_correspondence,
      ns ++ `mr_evalWrappingSub_correspondence,
      ns ++ `mr_evalWrappingMul_correspondence,
      ns ++ `mr_evalUncheckedAdd_correspondence,
      ns ++ `mr_evalUncheckedSub_correspondence,
      ns ++ `mr_evalUncheckedMul_correspondence,
      ns ++ `mr_evalUncheckedDiv_correspondence,
      ns ++ `mr_evalUncheckedRem_correspondence,
      ns ++ `mr_evalUncheckedShl_correspondence,
      ns ++ `mr_evalUncheckedShr_correspondence,
      ns ++ `ep1_minirust_stage1_extra_intrinsics_universal_capstone ]
  let mut theorems : Nat := 0
  let mut unexpectedChoice : Array Lean.Name := #[]
  for (c, info) in env.constants.map₂.toList do
    let mut hasChoice := false
    for a in ← liftCoreM <| Lean.collectAxioms c do
      if a == ``sorryAx then throwError "{c} depends on sorryAx"
      if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
        throwError "{c} depends on forbidden axiom {a}"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "{c} depends on non-standard axiom {a}"
      if a == ``Classical.choice then hasChoice := true
    if ns.isPrefixOf c && !c.isInternal then
      if let .thmInfo _ := info then
        theorems := theorems + 1
        if hasChoice && !choiceAllowed.contains c then
          unexpectedChoice := unexpectedChoice.push c
  if !unexpectedChoice.isEmpty then
    throwError "theorems unexpectedly depend on Classical.choice (outside choiceAllowed): {unexpectedChoice}"
  if theorems < 30 then
    throwError "axiom audit vacuous: only {theorems} theorems seen"

end AxiomAudit

end MiniRustSpec.Stage1ExtraIntrinsicsMR
