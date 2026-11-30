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
import Miri.Interpreter.ScalarOps
import Miri.Interpreter.IntegerOps
import Miri.Interpreter.DynamicLayout
import Miri.Interpreter.LocalAccess
import Miri.Interpreter.Call
import Miri.Interpreter.Projection
import Miri.Interpreter.ValidityMachine
import Miri.Memory.Validity
import Miri.Memory.Access
import Miri.TreeBorrows.RetagPolicy
import LeanMiriSpec.HeapAllocAndWidePtrLM
import LeanMiriSpec.WideDstAndMaybeUninitLM
import LeanMiriSpec.OpaqueCastAndFnEntryProtectorLM
import LeanMiriSpec.Correspondence.CallLM4_2

/-!
# Episode 1 LeanMiri Authority: All 15 `Stage1ExtraIntrinsic` Ops, `rust#164472`
# `three_way_compare` Repeatability / Total-Order, `verus#3633` Raw-Pointer Copy
# Drop-Inertia, and `slice::from_raw_parts(_mut)` Wide-Pointer Closure
# (`LeanMiriSpec.Stage1ExtraIntrinsicsLM`)

The vendored LeanMiri (`lean-miri/vendor/`, unmodified) side of the frozen 60-case (`0..59`) ×
2-mode (`120`-cell) matrix shared verbatim with `MiniRustSpec.Stage1ExtraIntrinsicsMR`:

* `D1` (`0..23`): all 10 modular & UB-checked arithmetic/shift intrinsics (`wrapping_add`,
  `wrapping_sub`, `wrapping_mul`, `unchecked_add`, `unchecked_sub`, `unchecked_mul`,
  `unchecked_div`, `unchecked_rem`, `unchecked_shl`, `unchecked_shr`), executed directly through
  unmodified vendored `Miri.Interpreter.Intrinsics.arithmetic` → `ScalarOps.binary` →
  `IntegerOps.binary`, backed by universal symbolic value-and-UB correspondence theorems over
  arbitrary integer widths (`evalBinOp_arithmetic_simulation` / `evalBinOp_shift_simulation`).
* `D2` (`24..30` + invalid-`char` `0xD800` companion): `three_way_compare` across `u32`, `i8`,
  and `char` via unmodified vendored `Intrinsics.arithmetic .Cmp` → `ScalarOps.binary .Cmp` →
  `IntegerOps.{binary, binaryChar}` & `Scalar.toChar`; universal total-order laws & `rust#164472`
  pure repeatability contrasted against a stateful `Ord`-like callee mutating `&mut u32` via the
  vendored memory & Tree Borrows harness (`29`); malformed-arity UB (`30`) via unmodified vendored
  `Miri.Interpreter.Call.initStackFrame`.
* `D3` (`31..48` + nested `const_eval_select` companion): `ub_checks` via unmodified vendored
  `Miri.Interpreter.evalOperand` on `.RuntimeChecks .UbChecks` (`31`) and `Call.initStackFrame`
  excess-arg UB (`32`); `const_eval_select` via unmodified vendored `Miri.Interpreter.Step.step`
  on the runtime-selected body (`33`), `Intrinsics.arithmetic .Add` for runtime `wrapping_add`
  (`34`), `Call.initStackFrame` ABI mismatch UB (`35` + nested companion), and real fail-closed
  `Step.step` `.unsupported` (`CallLM4_2`) on an opaque unlinked runtime callee (`36`);
  `size_of_val` (`37..42`) and `align_of_val` (`43..48`) directly through unmodified vendored
  `Miri.Interpreter.Intrinsics.eval` backed by `Miri.Interpreter.DynamicLayout.sizeAndAlignFromMeta`
  (including `InvalidMeta(SliceTooBig)` UB on `len = 2^61` and honest fail-closed `.unsupported`
  on `RigidTy.foreign` extern types and `RigidTy.dynamic` trait objects).
* `D4` (`49..59` + `Guarded::drop` companion): `verus#3633` raw-pointer copy drop-inertia via
  vendored `Intrinsics.eval "needs_drop"` (`false` for `*mut Guarded`, `true` for `Guarded`),
  vendored memory/Tree Borrows (`lmAllocate`, `lmStore`, `lmLoad`, `lmRetag` `.FnEntry .Shared`,
  `MachineMemoryHooks.beforeMemoryWrite` yielding the unique Tree Borrows mode-sensitive UB flip
  on case `51`, and `Allocation.writeUninit` on the raw-ptr stack slot for `52`); and complete
  `slice::from_raw_parts(_mut)` positive (`53..55`) and negative UB controls (`56..59`) through
  vendored `Validity.checkScalar`, `ValidityMachine.{checkPointerAccess, checkPointerAlign}`,
  `Intrinsics.eval "size_of_val"/"align_of_val"`, `OpTy.len`, and `Projection.projectIndex`.
* **Exhaustive 15/15 `Stage1ExtraIntrinsic` pin**: composes directly with
  `LeanMiriSpec.Correspondence.Stage1ExtraIntrinsic` (`CallLM4_2.lean:2494-2554`),
  `Stage1ExtraIntrinsic.classify_eq`, `translateTerminator_nonAnnealIntrinsic_call`, and
  `step_call_nonAnnealIntrinsic_miri_unsupported`!

Root isolation: imports strictly `Lean`, `Trusted`, `Miri.*`, and `LeanMiriSpec.*` — ZERO
`Anneal.*` and ZERO `MiniRustSpec.*` imports (verified by the trailing `run_cmd` audit).
-/

namespace LeanMiriSpec.Stage1ExtraIntrinsicsLM

set_option Elab.async false

/-! ## §0. Frozen Observation Interface, Kernel Helpers, and Shared `CapturedMir` Fixtures -/

/-- Frozen cross-authority observation domain (constructor order & arity shared identically with
`MiniRustSpec.Stage1ExtraIntrinsicsMR.MrS1Obs`). -/
inductive LmS1Obs : Type where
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
  /-- Specification panic (unused on the LeanMiri side; kept for interface parity). -/
  | specPanic
  deriving DecidableEq, Repr

/-- Number of canonical cases (`0..59`, 120 mode cells). -/
def lmS1CaseCount : Nat := 60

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
def s1Combine (a b : LmS1Obs) : LmS1Obs := if a = b then a else .unsupported

/-! ### Shared `CapturedMir` fixtures

Every definition in this section is shared verbatim (identical text, names, types, and opened
namespaces) with `MiniRustSpec.Stage1ExtraIntrinsicsMR`, so Episode 2's cross-root bridge can lock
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


/-! ## §1. Direct Trusted `stepMirFn` Execution (`lmS1TrustedObserve`) -/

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
def lmS1TrustedObsOf : S1RetKind → S1TrustedOutcome → LmS1Obs
  | .scalar, .ret (.scalar ⟨b, _⟩) => .okScalar b
  | .pair, .ret (.aggregate 0 [.scalar ⟨a, _⟩, .scalar ⟨b, _⟩]) => .okPair a b
  | .slice, .ret (.aggregate 0 [.scalar ⟨l, _⟩, .scalar ⟨sz, _⟩, .scalar ⟨al, _⟩, .scalar ⟨el, _⟩]) =>
    .okSlice l sz al el
  | _, .ub => .ub
  | _, _ => .unsupported

/-- **Real Trusted observer**: executes unmodified `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn`
on the frozen `CapturedMir` fixture of each case. In `tb = false` callees run `s1EraseRetags`.
Fail-closed `.unsupported` for `idx ≥ 60`. -/
def lmS1TrustedObserve (tb : Bool) (idx : Nat) : LmS1Obs :=
  match s1CaseFixture? idx with
  | none => .unsupported
  | some (body, callees) =>
    lmS1TrustedObsOf (s1RetKindOf idx)
      (s1RunTrustedRaw body (if tb then callees else callees.map s1EraseRetags))

end TrustedRunner

/-- Frozen expected Trusted table for `tb = false`. -/
def lmS1TrustedExpectedBasic : List LmS1Obs :=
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
def lmS1TrustedExpectedTb : List LmS1Obs :=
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
theorem lmS1TrustedObserve_table :
    (List.range lmS1CaseCount).map (lmS1TrustedObserve false) = lmS1TrustedExpectedBasic ∧
    (List.range lmS1CaseCount).map (lmS1TrustedObserve true) = lmS1TrustedExpectedTb := by
  constructor <;> kernel_rfl

/-- Out-of-range Trusted cases are fail-closed `.unsupported`. -/
theorem lmS1TrustedObserve_out_of_range (tb : Bool) (idx : Nat) (h : lmS1CaseCount ≤ idx) :
    lmS1TrustedObserve tb idx = .unsupported := by
  unfold lmS1CaseCount at h
  have hNone : s1CaseFixture? idx = none := by
    unfold s1CaseFixture?
    split <;> first | rfl | omega
  unfold lmS1TrustedObserve
  rw [hNone]

/-- Exact mode-sensitivity predicate: only case `51` (`verus#3633` write through copied
`*mut Guarded` under live `FnEntry`-protected `&Guarded`). -/
def lmS1CaseModeSensitive : Nat → Bool
  | 51 => true
  | _ => false

/-- Exact Trusted Tree Borrows mode-sensitivity `↔`. -/
theorem lmS1TrustedObserve_mode_sensitivity :
    ∀ idx, idx < lmS1CaseCount →
      (lmS1TrustedObserve false idx ≠ lmS1TrustedObserve true idx ↔ lmS1CaseModeSensitive idx = true) := by
  have hB := lmS1TrustedObserve_table.1
  have hT := lmS1TrustedObserve_table.2
  have hAll : ((List.range lmS1CaseCount).all fun idx =>
      decide ((lmS1TrustedExpectedBasic[idx]? ≠ lmS1TrustedExpectedTb[idx]?) ↔
        lmS1CaseModeSensitive idx = true)) = true := by decide
  intro idx hi
  have cellB : some (lmS1TrustedObserve false idx) = lmS1TrustedExpectedBasic[idx]? := by
    have h' := congrArg (fun l => l[idx]?) hB
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have cellT : some (lmS1TrustedObserve true idx) = lmS1TrustedExpectedTb[idx]? := by
    have h' := congrArg (fun l => l[idx]?) hT
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have hIff := of_decide_eq_true (List.all_eq_true.mp hAll idx (List.mem_range.mpr hi))
  rw [← cellB, ← cellT] at hIff
  simpa using hIff

/-- Trusted companion checks:
1. invalid surrogate `char` `0xD800` faults with `.ub` (`s1Case30InvalidCharMir`);
2. nested `const_eval_select` as runtime callee faults with `.ub` (`s1Case35NestedSelectMir`);
3. explicitly calling `s1GuardedDrop(&mut g)` mutates `g.0` from `77` to `999` (non-vacuous drop
   sentinel);
4. case `36` (`const_eval_select` with opaque runtime callee `s1::opaque_rt_fn`) literally emits a
   `MirStepNode.extCall` carrying `defPath = "s1::opaque_rt_fn"` (never fuel exhaustion). -/
theorem lmS1Trusted_companions :
    lmS1TrustedObsOf .scalar (s1RunTrustedRaw s1Case30InvalidCharMir []) = .ub ∧
    lmS1TrustedObsOf .scalar (s1RunTrustedRaw s1Case35NestedSelectMir [s1ConstFn999]) = .ub ∧
    lmS1TrustedObsOf .scalar (s1RunTrustedRaw s1GuardedDropDirectMir [s1GuardedDrop]) = .okScalar 999 ∧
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

/-! ## §2. Real Vendored LeanMiri Observer (`lmS1Observe`) -/

section Harness

open Miri.ABI Miri.Memory Miri.TreeBorrows Miri.Interpreter
open LeanMiriSpec.HeapAllocAndWidePtrLM LeanMiriSpec.Correspondence
open LeanMiriSpec.WideDstAndMaybeUninitLM
open LeanMiriSpec.OpaqueCastAndFnEntryProtectorLM

/-! ### Canonical Miri type IDs & layouts for the 60-case matrix -/

def s1LmTyU8 : Miri.MIR.TyId := 200
def s1LmTyI8 : Miri.MIR.TyId := 201
def s1LmTyU32 : Miri.MIR.TyId := 202
def s1LmTyI32 : Miri.MIR.TyId := 203
def s1LmTyChar : Miri.MIR.TyId := 204
def s1LmTyBool : Miri.MIR.TyId := 205
def s1LmTyUsize : Miri.MIR.TyId := 206
def s1LmTyIsize : Miri.MIR.TyId := 207
def s1LmTyU64 : Miri.MIR.TyId := 208
def s1LmTyUnit : Miri.MIR.TyId := 209
def s1LmTyPairU32 : Miri.MIR.TyId := 210
def s1LmTySliceU32 : Miri.MIR.TyId := 211
def s1LmTyStr : Miri.MIR.TyId := 212
def s1LmTyExtern : Miri.MIR.TyId := 213
def s1LmTyDyn : Miri.MIR.TyId := 214
def s1LmTyOrdering : Miri.MIR.TyId := 215
def s1LmTyGuarded : Miri.MIR.TyId := 216
def s1LmTyRawMutGuarded : Miri.MIR.TyId := 217
def s1LmTyPtrU32 : Miri.MIR.TyId := 218
def s1LmTyPtrUnit : Miri.MIR.TyId := 219
def s1LmTyPtrPairU32 : Miri.MIR.TyId := 220
def s1LmTyPtrU64 : Miri.MIR.TyId := 221
def s1LmTyPtrSliceU32 : Miri.MIR.TyId := 222
def s1LmTyPtrStr : Miri.MIR.TyId := 223
def s1LmTyPtrExtern : Miri.MIR.TyId := 224
def s1LmTyPtrDyn : Miri.MIR.TyId := 225
def s1LmTyRawConstGuarded : Miri.MIR.TyId := 226

def s1LmLayU8 : LocalLayout := ⟨s1LmTyU8, scalarLayoutData 1 false⟩
def s1LmLayI8 : LocalLayout := ⟨s1LmTyI8, scalarLayoutData 1 true⟩
def s1LmLayU32 : LocalLayout := ⟨s1LmTyU32, scalarLayoutData 4 false⟩
def s1LmLayI32 : LocalLayout := ⟨s1LmTyI32, scalarLayoutData 4 true⟩
def s1LmLayChar : LocalLayout := ⟨s1LmTyChar, scalarLayoutData 4 false 0 0x10ffff⟩
def s1LmLayBool : LocalLayout := ⟨s1LmTyBool, scalarLayoutData 1 false 0 1⟩
def s1LmLayUsize : LocalLayout := ⟨s1LmTyUsize, scalarLayoutData 8 false⟩
def s1LmLayIsize : LocalLayout := ⟨s1LmTyIsize, scalarLayoutData 8 true⟩
def s1LmLayU64 : LocalLayout := ⟨s1LmTyU64, scalarLayoutData 8 false⟩
def s1LmLayUnit : LocalLayout := ⟨s1LmTyUnit, zstLayoutData⟩
def s1LmLayOrdering : LocalLayout := ⟨s1LmTyOrdering, scalarLayoutData 1 true⟩
def s1LmLayGuarded : LocalLayout :=
  ⟨s1LmTyGuarded, { scalarLayoutData 4 false with fields := .Arbitrary #[Size.ZERO] #[0] }⟩
def s1LmLayRawMutGuarded : LocalLayout := ⟨s1LmTyRawMutGuarded, pointerLayoutData false⟩

def s1LmLayPairU32 : LocalLayout :=
  ⟨s1LmTyPairU32,
   { fields := .Arbitrary #[Size.ZERO, Size.ofBytes 4] #[0, 1]
     variants := .Single 0
     backendRepr := .Memory (sized := true)
     largestNiche := none
     uninhabited := false
     align := ⟨translateAlignBytes 4⟩
     size := Size.ofBytes 8
     maxReprAlign := none
     unadjustedAbiAlign := translateAlignBytes 4
     reprC := false
     randomizationSeed := 0 }⟩

def s1LmLaySliceU32 : LocalLayout := ⟨s1LmTySliceU32, lmWdSliceU32Lay⟩
def s1LmLayStr : LocalLayout := ⟨s1LmTyStr, lmWdStrLay⟩

def s1LmUnsizedOpaqueLay : LayoutData :=
  { fields := .Primitive
    variants := .Single 0
    backendRepr := .Memory (sized := false)
    largestNiche := none
    uninhabited := false
    align := ⟨Align.ONE⟩
    size := Size.ZERO
    maxReprAlign := none
    unadjustedAbiAlign := Align.ONE
    reprC := false
    randomizationSeed := 0 }

def s1LmLayExtern : LocalLayout := ⟨s1LmTyExtern, s1LmUnsizedOpaqueLay⟩
def s1LmLayDyn : LocalLayout := ⟨s1LmTyDyn, s1LmUnsizedOpaqueLay⟩

def s1LmThinPtrLay (ty : Miri.MIR.TyId) : LocalLayout := ⟨ty, pointerLayoutData false⟩

def s1LmWidePtrLay (ty : Miri.MIR.TyId) : LocalLayout :=
  ⟨ty,
   { fields := .Arbitrary #[Size.ZERO, Size.ofBytes 8] #[0, 1]
     variants := .Single 0
     backendRepr := .ScalarPair
       (a := .Initialized (value := .Pointer ⟨0⟩)
         (validRange := ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 (2 ^ 64 - 1)⟩))
       (b := .Initialized (value := .Int .I64 false)
         (validRange := ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 (2 ^ 64 - 1)⟩))
       (bOffset := Size.ofBytes 8)
     largestNiche := none
     uninhabited := false
     align := ⟨Align.EIGHT⟩
     size := Size.ofBytes 16
     maxReprAlign := none
     unadjustedAbiAlign := Align.EIGHT
     reprC := false
     randomizationSeed := 0 }⟩

def s1LmLayoutOf (ty : Miri.MIR.TyId) : Except StepError LocalLayout :=
  if ty == s1LmTyU8 then .ok s1LmLayU8
  else if ty == s1LmTyI8 then .ok s1LmLayI8
  else if ty == s1LmTyU32 then .ok s1LmLayU32
  else if ty == s1LmTyI32 then .ok s1LmLayI32
  else if ty == s1LmTyChar then .ok s1LmLayChar
  else if ty == s1LmTyBool then .ok s1LmLayBool
  else if ty == s1LmTyUsize then .ok s1LmLayUsize
  else if ty == s1LmTyIsize then .ok s1LmLayIsize
  else if ty == s1LmTyU64 then .ok s1LmLayU64
  else if ty == s1LmTyUnit then .ok s1LmLayUnit
  else if ty == s1LmTyPairU32 then .ok s1LmLayPairU32
  else if ty == s1LmTySliceU32 then .ok s1LmLaySliceU32
  else if ty == s1LmTyStr then .ok s1LmLayStr
  else if ty == s1LmTyExtern then .ok s1LmLayExtern
  else if ty == s1LmTyDyn then .ok s1LmLayDyn
  else if ty == s1LmTyOrdering then .ok s1LmLayOrdering
  else if ty == s1LmTyGuarded then .ok s1LmLayGuarded
  else if ty == s1LmTyRawMutGuarded then .ok s1LmLayRawMutGuarded
  else if ty == s1LmTyPtrU32 then .ok (s1LmThinPtrLay s1LmTyPtrU32)
  else if ty == s1LmTyPtrUnit then .ok (s1LmThinPtrLay s1LmTyPtrUnit)
  else if ty == s1LmTyPtrPairU32 then .ok (s1LmThinPtrLay s1LmTyPtrPairU32)
  else if ty == s1LmTyPtrU64 then .ok (s1LmThinPtrLay s1LmTyPtrU64)
  else if ty == s1LmTyPtrSliceU32 then .ok (s1LmWidePtrLay s1LmTyPtrSliceU32)
  else if ty == s1LmTyPtrStr then .ok (s1LmWidePtrLay s1LmTyPtrStr)
  else if ty == s1LmTyPtrExtern then .ok (s1LmThinPtrLay s1LmTyPtrExtern)
  else if ty == s1LmTyPtrDyn then .ok (s1LmWidePtrLay s1LmTyPtrDyn)
  else if ty == s1LmTyRawConstGuarded then .ok (s1LmThinPtrLay s1LmTyRawConstGuarded)
  else .error (.unsupported "unknown Stage1ExtraIntrinsics TyId")

def s1LmPointeeOf (ty : Miri.MIR.TyId) : Except StepError LocalLayout :=
  if ty == s1LmTyPtrU32 then .ok s1LmLayU32
  else if ty == s1LmTyPtrUnit then .ok s1LmLayUnit
  else if ty == s1LmTyPtrPairU32 then .ok s1LmLayPairU32
  else if ty == s1LmTyPtrU64 then .ok s1LmLayU64
  else if ty == s1LmTyPtrSliceU32 then .ok s1LmLaySliceU32
  else if ty == s1LmTyPtrStr then .ok s1LmLayStr
  else if ty == s1LmTyPtrExtern then .ok s1LmLayExtern
  else if ty == s1LmTyPtrDyn then .ok s1LmLayDyn
  else if ty == s1LmTyRawMutGuarded then .ok s1LmLayGuarded
  else if ty == s1LmTyRawConstGuarded then .ok s1LmLayGuarded
  else .error (.unsupported "not a pointer TyId")

/-! ### Vendored `ScalarOpsHooks`, `DynamicLayoutHooks`, and `IntrinsicHooks` -/

abbrev S1ImmState := Option (Immediate Provenance)

private def s1Lift {A : Type} (r : Except StepError A) : RvalueM S1ImmState A :=
  match r with
  | .ok a => pure a
  | .error e => throw e

private def s1Unused {A : Type} : RvalueM S1ImmState A :=
  throw (.unsupported "unused hook")

def s1LmScalarClass (ty : Miri.MIR.TyId) : Except StepError ScalarTypeClass :=
  if ty == s1LmTyU8 then .ok (.integer .u8)
  else if ty == s1LmTyI8 then .ok (.integer .i8)
  else if ty == s1LmTyU32 then .ok (.integer .u32)
  else if ty == s1LmTyI32 then .ok (.integer .i32)
  else if ty == s1LmTyChar then .ok .character
  else if ty == s1LmTyBool then .ok .boolean
  else if ty == s1LmTyUsize then .ok (.integer .usize)
  else if ty == s1LmTyU64 then .ok (.integer .u64)
  else if ty == s1LmTyIsize then .ok (.integer .isize)
  else if ty == s1LmTyOrdering then .ok (.integer .i8)
  else .error (.unsupported "non-scalar TyId")

def s1ScalarOpsHooks : ScalarOpsHooks Provenance S1ImmState Unit where
  classify := fun _ ty => s1Lift (s1LmScalarClass ty)
  boolLayout := fun _ => pure s1LmLayBool
  orderingLayout := fun _ => pure s1LmLayOrdering
  overflowLayout := fun _ _ => s1Unused
  metadataLayout := fun _ _ => pure s1LmLayUsize
  unitLayout := fun _ => pure s1LmLayUnit
  floatBinary := fun _ _ _ _ => s1Unused
  pointerBinary := fun _ _ _ _ => s1Unused
  floatUnary := fun _ _ _ => s1Unused
  derefValidity := fun _ _ => pure ()

def s1DynClassify (ty : Miri.MIR.TyId) : Except StepError DynamicTypeKind :=
  if ty == s1LmTySliceU32 then .ok .slice
  else if ty == s1LmTyStr then .ok .str
  else if ty == s1LmTyExtern then .ok .foreign
  else if ty == s1LmTyDyn then .ok (.dynamic 0)
  else .error (.unsupported "unsized type outside fragment")

def s1DynField (l : TyAndLayout Miri.MIR.TyId) (i : Nat) :
    Except StepError (TyAndLayout Miri.MIR.TyId) :=
  if l.ty == s1LmTySliceU32 && i == 0 then .ok s1LmLayU32
  else if l.ty == s1LmTyStr && i == 0 then .ok s1LmLayU8
  else .error (.invalidProgram "field query outside fragment")

/-- Real vendored `DynamicLayoutHooks` covering thin sized types, `[u32]`, `str`, `extern type`
(`.foreign => none`), and `dyn Trait` (`.dynamic => vtableSizeAndAlign` fail-closed `.unsupported`). -/
def s1DynHooks : DynamicLayoutHooks Provenance S1ImmState Unit where
  target := lmLayout
  maxSizeOfVal := lmWdMaxSize
  classify := fun _ ty => s1Lift (s1DynClassify ty)
  field := fun _ l i => s1Lift (s1DynField l i)
  packedAlign := fun _ _ => pure none
  vtableSizeAndAlign := fun _ _ _ => throw (.unsupported "dyn Trait vtable unlinked")

private def s1FloatOpsStub : FloatOpsHooks Provenance S1ImmState Unit where
  integerKindOf := fun _ _ => s1Unused
  formatOf := fun _ _ => s1Unused
  boolLayout := fun _ => pure s1LmLayBool
  floatNondeterministic := false
  chooseNaN := fun _ _ => s1Unused

private def s1CastHooksStub : CastHooks Provenance S1ImmState Unit LocalLayout where
  target := lmLayout
  typeInfo := fun _ _ => s1Unused
  layoutOf := fun _ ty => s1Lift (s1LmLayoutOf ty)
  destLayout := fun l => l
  readImmediate := fun _ _ => s1Unused
  writeImmediate := fun _ _ _ => s1Unused
  writePointer := fun _ _ _ => s1Unused
  enforceValidity := fun _ _ => s1Unused
  enforceValidityRecursively := fun _ _ => s1Unused
  validatePlace := fun _ _ _ _ => s1Unused
  derefPointer := fun _ _ => s1Unused
  checkFunctionPointer := fun _ _ => s1Unused
  exposeProvenance := fun _ _ => s1Unused
  pointerFromExposedAddress := fun _ _ => s1Unused
  usizeLayout := fun _ => pure s1LmLayUsize
  floatOps := s1FloatOpsStub
  ensureMonomorphic := fun _ _ => s1Unused
  requireNoBoundVars := fun _ _ => s1Unused
  resolveFunction := fun _ _ _ => s1Unused
  resolveClosureFnOnce := fun _ _ _ => s1Unused
  functionPointer := fun _ _ => s1Unused
  builtinDeref := fun _ _ _ => s1Unused
  boxLayout := fun _ _ => s1Unused
  validateImmediateABI := fun _ _ => .error (.unsupported "unused")
  copyAllowTransmute := fun _ _ _ => s1Unused
  copyNoValidate := fun _ _ _ _ => s1Unused
  projectRead := fun _ _ _ => s1Unused
  projectWrite := fun _ _ _ => s1Unused
  fieldLayout := fun _ _ _ => s1Unused
  lockstepTails := fun _ _ _ => s1Unused
  vtableType := fun _ _ _ => s1Unused
  vtablePointer := fun _ _ _ => s1Unused
  principal := fun _ _ => s1Unused
  vtableEntries := fun _ _ _ => s1Unused
  supertraitSlot := fun _ _ _ => s1Unused
  eraseSelfTraitRef := fun _ _ => s1Unused
  normalizePrincipal := fun _ _ => s1Unused

private def s1SimdHooksStub : IntrinsicSimdHooks Provenance S1ImmState Unit LocalLayout where
  target := lmLayout
  boolTy := s1LmTyBool
  u8Ty := s1LmTyU8
  isSimd := fun _ _ => pure false
  simdSizeAndType := fun _ _ => s1Unused
  forceAllocation := fun _ _ => s1Unused
  placeLayout := fun l => l
  placePointer := fun _ => .error (.unsupported "unused")
  fieldRead := fun _ _ _ => s1Unused
  fieldWrite := fun _ _ _ => s1Unused
  fieldLayout := fun _ _ _ => s1Unused
  indexRead := fun _ _ _ => s1Unused
  indexWrite := fun _ _ _ => s1Unused
  readImmediate := fun _ _ => s1Unused
  writeImmediate := fun _ _ _ => s1Unused
  copyOp := fun _ _ _ => s1Unused
  derefImmediate := fun _ _ => s1Unused
  readPlaceImmediate := fun _ _ => s1Unused
  unalignedPlace := fun _ _ _ => s1Unused
  checkAlign := fun _ _ _ => s1Unused
  readBytes := fun _ _ _ => s1Unused
  writeBytes := fun _ _ _ => s1Unused
  shuffleConst := fun _ _ => s1Unused
  alignmentConst := fun _ _ => s1Unused
  scalarOps := s1ScalarOpsHooks
  floatOps := s1FloatOpsStub
  castHooks := s1CastHooksStub
  chooseEqualFloatRight := fun _ _ _ => s1Unused
  fuseMulAdd := fun _ => s1Unused
  mathLane := fun _ _ _ _ => s1Unused
  returnToBlock := fun _ _ => pure ()

private def s1AtomicHooksStub : IntrinsicAtomicHooks Provenance S1ImmState Unit LocalLayout where
  target := lmLayout
  getGlobal := fun _ => none
  setGlobal := fun st _ => st
  threads := fun _ => Miri.Concurrency.ThreadManager.initial true
  getAtomic := fun _ _ => .error (.unsupported "unused")
  setAtomic := fun _ _ => s1Unused
  placeLayout := fun l => l
  placePointer := fun _ => .error (.unsupported "unused")
  physicalRead := fun _ _ => s1Unused
  physicalWrite := fun _ _ _ => s1Unused
  ghostRead := fun _ _ => s1Unused
  checkPointerAlign := fun _ _ _ => s1Unused
  resolveAllocation := fun _ _ => s1Unused
  mutability := fun _ _ => s1Unused
  scalarOps := s1ScalarOpsHooks
  loadChoiceRank := fun _ _ => s1Unused
  weakPolicy := .neverFail
  weakSuccessChoice := fun _ => s1Unused
  diagnostic := fun _ _ => s1Unused
  classifyDispatchError := fun _ => .unsupported "unused"
  classifyGlobalError := fun _ => .unsupported "unused"
  orderingConst := fun _ _ => s1Unused
  volatileConst := fun _ _ => s1Unused
  derefPointer := fun _ _ => s1Unused
  readImmediate := fun _ _ => s1Unused
  writeImmediate := fun _ _ _ => s1Unused
  returnToBlock := fun _ _ => pure ()

private def s1TypeIdHooksStub : IntrinsicTypeIdHooks Provenance S1ImmState Unit LocalLayout where
  target := lmLayout
  hasErasableRegions := fun _ _ => s1Unused
  typeHash := fun _ _ => s1Unused
  u128Layout := fun _ => s1Unused
  unitLayout := fun _ => pure s1LmLayUnit
  reserveTypeId := fun _ _ => s1Unused
  globalRootPointer := fun _ _ _ => s1Unused
  resolvePointer := fun _ _ => s1Unused
  globalTypeId := fun _ _ => s1Unused
  placeLayout := fun l => l
  copyAllowTransmute := fun _ _ _ => s1Unused
  projectFieldRead := fun _ _ _ => s1Unused
  projectFieldWrite := fun _ _ _ => s1Unused
  elementLayout := fun _ _ => s1Unused
  offsetRead := fun _ _ _ _ _ => s1Unused
  offsetWrite := fun _ _ _ _ _ => s1Unused
  readImmediate := fun _ _ => s1Unused
  readPlaceScalar := fun _ _ => s1Unused
  writeScalar := fun _ _ _ => s1Unused

private def s1VarArgsHooksStub : IntrinsicVarArgsHooks Provenance S1ImmState Unit LocalLayout where
  getLists := fun _ => #[]
  setLists := fun st _ => st
  markDead := fun st _ _ _ => st
  reserveAllocId := fun _ => s1Unused
  globalRootPointer := fun _ _ => s1Unused
  resolvePointer := fun _ _ => s1Unused
  destLayout := fun l => l
  layoutOf := fun _ _ => s1Unused
  typeInfo := fun _ _ => s1Unused
  identicalCTypes := fun _ _ _ => s1Unused
  isCVoid := fun _ _ => s1Unused
  vaListFields := fun _ _ => s1Unused
  isRawPointer := fun _ _ => s1Unused
  projectField := fun _ _ _ => s1Unused
  derefPointer := fun _ _ => s1Unused
  placePointer := fun _ => .error (.unsupported "unused")
  readPointer := fun _ _ => s1Unused
  readScalar := fun _ _ => s1Unused
  writePointer := fun _ _ _ => s1Unused
  forceAllocation := fun _ _ => s1Unused
  writeBytesPointer := fun _ _ _ _ => s1Unused
  copyAllowTransmute := fun _ _ _ => s1Unused

/-- Real vendored `IntrinsicHooks` powering:
1. `Intrinsics.arithmetic` (`D1` all 10 arithmetic/shift ops, `D2` `three_way_compare`, `D3` `34`);
2. `Intrinsics.eval "size_of_val"` and `"align_of_val"` backed by `DynamicLayout.sizeAndAlignOfVal`
   (`D3` `37..48`, `D4` `53..59`);
3. `Intrinsics.eval "needs_drop"` (`D4` `49..52` + `Guarded::drop` companion). -/
def s1IntrinsicHooks : IntrinsicHooks Provenance S1ImmState Unit LocalLayout where
  simdHooks := s1SimdHooksStub
  atomicHooks := s1AtomicHooksStub
  typeIdHooks := s1TypeIdHooksStub
  varArgsHooks := s1VarArgsHooksStub
  varArgsFuel := 0
  target := lmLayout
  pointerOffset := Size.ofBytes 8
  maxSizeOfVal := lmWdMaxSize
  destLayout := fun l => l
  layoutOf := fun _ ty => s1Lift (s1LmLayoutOf ty)
  pointeeType := fun _ ty => do
    let p ← s1Lift (s1LmPointeeOf ty)
    pure p.ty
  integerKind := fun _ ty => do
    match ← s1Lift (s1LmScalarClass ty) with
    | .integer k => pure k
    | _ => throw (.invalidProgram "non-integer TyId")
  usizeLayout := fun _ => pure s1LmLayUsize
  isizeLayout := fun _ => pure s1LmLayIsize
  readImmediate := fun _ op =>
    match op.op with
    | .immediate imm => pure ⟨imm, op.layout⟩
    | .indirect _ => throw (.unsupported "indirect immediate")
  evalOperand := fun _ _ => s1Unused
  writeImmediate := fun _ imm _ => set (some imm)
  writePointer := fun _ _ _ => s1Unused
  copyOp := fun _ _ _ => s1Unused
  placeToOp := fun _ _ => s1Unused
  placePointer := fun _ => .error (.unsupported "unused")
  derefPointer := fun _ _ => s1Unused
  immPointerToPlace := fun _ ptrImm => do
    let pointee ← s1Lift (s1LmPointeeOf ptrImm.layout.ty)
    let (sc, metaVal) ← s1Lift (ptrImm.imm.toScalarAndMeta.mapError ScalarOps.immediateError)
    let ptr ← s1Lift (sc.toPointer lmLayout |>.mapError ScalarOps.scalarError)
    pure ⟨.indirect ⟨ptr, metaVal, none⟩, pointee⟩
  dynamicSizeAlign := fun _ place => DynamicLayout.sizeAndAlignOfVal s1DynHooks () 4 place
  scalarOps := s1ScalarOpsHooks
  floatOps := s1FloatOpsStub
  applyFloatNondeterminism := fun _ _ => s1Unused
  chooseEqualFloatRight := fun _ _ _ => s1Unused
  fuseMulAdd := fun _ => s1Unused
  floatFastError := fun _ _ _ => s1Unused
  checkAlign := fun _ _ _ => pure ()
  memCopy := fun _ _ _ _ _ => s1Unused
  writeBytes := fun _ _ _ _ => s1Unused
  readBytesStripProvenance := fun _ _ _ => s1Unused
  allocateStack := fun _ _ => s1Unused
  deallocateStack := fun _ _ => s1Unused
  enforceValidity := fun _ _ => pure true
  enforceValidityRecursively := fun _ _ => pure true
  validatePlace := fun _ _ _ _ => s1Unused
  tryAllocId := fun _ _ => s1Unused
  checkSignedAccess := fun _ _ _ => s1Unused
  vtableSizeAlign := fun _ _ _ => throw (.unsupported "dyn Trait vtable unlinked")
  readDiscriminant := fun _ _ => s1Unused
  discriminantForVariant := fun _ _ _ => s1Unused
  variantLayout := fun _ _ _ => s1Unused
  ensureMonomorphic := fun _ _ => pure ()
  typeNameConstant := fun _ _ _ => s1Unused
  needsDrop := fun _ ty => pure (ty == s1LmTyGuarded)
  variantCount := fun _ _ => s1Unused
  callerLocationConstant := fun _ _ => s1Unused
  chooseStaticKnown := fun _ => s1Unused
  catchUnwind := fun _ _ _ _ _ _ => s1Unused
  returnToBlock := fun _ _ => pure ()
  mathHooks := none

/-! ### `D1` & `D2` (`0..28`) and `D3` (`34`, `37..48`) via vendored `Intrinsics.{arithmetic, eval}` -/

/-- Build an immediate scalar `OpTy` of layout `lay` carrying raw bit pattern `bits`. -/
def s1MkScalarOp (lay : LocalLayout) (bits : Nat) : Except StepError (OpTy Provenance) := do
  let sc ← (Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 bits) lay.layout.size).mapError
    ScalarOps.scalarError
  pure ⟨.immediate (.scalar sc), lay⟩

/-- Run unmodified vendored `Miri.Interpreter.Intrinsics.arithmetic` and extract the written
scalar bits of width `retBytes`. -/
def s1RunArith (op : Miri.MIR.BinOp) (lLay rLay dstLay : LocalLayout) (lBits rBits : Nat) :
    Except StepError Nat := do
  let lOp ← s1MkScalarOp lLay lBits
  let rOp ← s1MkScalarOp rLay rBits
  match Intrinsics.arithmetic s1IntrinsicHooks () op lOp rOp dstLay none with
  | .error e _ => .error e
  | .ok () (some (.scalar sc)) =>
    let b ← (sc.toBits dstLay.layout.size).mapError ScalarOps.scalarError
    pure b.toNat
  | .ok () _ => .error (.unsupported "missing scalar result")

/-- Classify a `StepError`-bearing scalar result into `LmS1Obs`. -/
def s1ObsOfStepNat : Except StepError Nat → LmS1Obs
  | .ok v => .okScalar v
  | .error (.undefinedBehavior _) => .ub
  | .error _ => .unsupported

/-- Run two `Intrinsics.arithmetic` queries and pack into `.okPair` (or `.ub` / `.unsupported`). -/
def s1RunArithPair (r₁ r₂ : Except StepError Nat) : LmS1Obs :=
  match r₁, r₂ with
  | .ok v₁, .ok v₂ => .okPair v₁ v₂
  | .error (.undefinedBehavior _), _ => .ub
  | _, .error (.undefinedBehavior _) => .ub
  | _, _ => .unsupported

/-! #### Fixture-driven `D1`/`D2` cells (zero MR/LM/Trusted input divergence by construction)

Every binary `D1`/`D2` LeanMiri cell reads its intrinsic path, generic type arguments, and constant
operand bits directly off the SHARED `section Fixtures` `CapturedMir` call terminator that Trusted
`stepMirFn` executes, then lowers the call exactly as rustc's `LowerIntrinsics` MIR pass does
(`wrapping_*` → `BinOp::{Add,Sub,Mul}`, `unchecked_*` → `BinOp::{Add,Sub,Mul}Unchecked` /
`Div` / `Rem` / `{Shl,Shr}Unchecked`, `three_way_compare` → `BinOp::Cmp`) before running unmodified
vendored `Intrinsics.arithmetic`. No LeanMiri cell can silently evaluate a different input than
the Trusted / MiniRust cells. -/

/-- Constant scalar bits of a shared-fixture operand (`none` for non-constant operands). -/
def s1FixConstBits : Trusted.Rustc.V2026_06_01.MirAst.Operand → Option Nat
  | .constant c =>
    match c.val with
    | .scalar (.int si) => some si.bits
    | _ => none
  | _ => none

/-- Resolve constant scalar bits assigned directly to local `loc` in block `0` of `body`
(including 1-hop `.cast .transmute (.copy src) _`, used by `s1Case28Mir` and
`s1Case30InvalidCharMir`). -/
def s1FixLocalConstBits (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) (loc : Nat) :
    Option Nat :=
  match body.basicBlocks with
  | b :: _ =>
    let direct (k : Nat) : Option Nat :=
      b.statements.foldl (fun acc s =>
        match s.kind with
        | .assign p (.use op) =>
          if p.local_ == k && p.projection.isEmpty then s1FixConstBits op else acc
        | _ => acc) none
    match direct loc with
    | some v => some v
    | none =>
      b.statements.foldl (fun acc s =>
        match s.kind with
        | .assign p (.cast .transmute (.copy src) _) =>
          if p.local_ == loc && p.projection.isEmpty && src.projection.isEmpty then
            direct src.local_
          else acc
        | _ => acc) none
  | [] => none

/-- Constant scalar bits of a shared-fixture operand, resolving both direct constants and copies
of block-0 constant locals (`s1Case28Mir`, `s1Case30InvalidCharMir`). -/
def s1FixOperandBits (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Trusted.Rustc.V2026_06_01.MirAst.Operand → Option Nat
  | .constant c =>
    match c.val with
    | .scalar (.int si) => some si.bits
    | _ => none
  | .copy p => if p.projection.isEmpty then s1FixLocalConstBits body p.local_ else none
  | .move p => if p.projection.isEmpty then s1FixLocalConstBits body p.local_ else none

/-- rustc `LowerIntrinsics` image of each binary `Stage1ExtraIntrinsic` path (`none` otherwise). -/
def s1LowerBinIntrinsic (path : String) : Option Miri.MIR.BinOp :=
  if path = "core::intrinsics::wrapping_add" then some .Add
  else if path = "core::intrinsics::wrapping_sub" then some .Sub
  else if path = "core::intrinsics::wrapping_mul" then some .Mul
  else if path = "core::intrinsics::unchecked_add" then some .AddUnchecked
  else if path = "core::intrinsics::unchecked_sub" then some .SubUnchecked
  else if path = "core::intrinsics::unchecked_mul" then some .MulUnchecked
  else if path = "core::intrinsics::unchecked_div" then some .Div
  else if path = "core::intrinsics::unchecked_rem" then some .Rem
  else if path = "core::intrinsics::unchecked_shl" then some .ShlUnchecked
  else if path = "core::intrinsics::unchecked_shr" then some .ShrUnchecked
  else if path = "core::intrinsics::three_way_compare" then some .Cmp
  else none

/-- LeanMiri layout of a primitive generic argument of a shared fixture (`none` otherwise). -/
def s1LmLayOfRigid : Trusted.Rustc.V2026_06_01.MirAst.RigidTy → Option LocalLayout
  | .uint .u8 => some s1LmLayU8
  | .int .i8 => some s1LmLayI8
  | .uint .u32 => some s1LmLayU32
  | .uint .u64 => some s1LmLayU64
  | .uint .usize => some s1LmLayUsize
  | .int .isize => some s1LmLayIsize
  | .bool => some s1LmLayBool
  | .char => some s1LmLayChar
  | .tuple [] => some s1LmLayUnit
  | .tuple [.uint .u32, .uint .u32] => some s1LmLayPairU32
  | _ => none

/-- Destination layout of a lowered binary intrinsic (`Ordering` for `Cmp`, else the LHS type). -/
def s1LmDstLay (op : Miri.MIR.BinOp) (lhs : LocalLayout) : LocalLayout :=
  match op with
  | .Cmp => s1LmLayOrdering
  | _ => lhs

/-- Lowered `(op, lhsLay, rhsLay, dstLay, lhsBits, rhsBits)` of the binary intrinsic call
terminating block `bb` of a shared fixture `body`. -/
def s1FixBinCall (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) (bb : Nat) :
    Option (Miri.MIR.BinOp × LocalLayout × LocalLayout × LocalLayout × Nat × Nat) :=
  match body.basicBlocks[bb]? with
  | none => none
  | some b =>
    match b.terminator.kind with
    | .call (.constant c) [a, d] _ _ _ =>
      match c.ty.kind with
      | .fnDef path tys =>
        match s1LowerBinIntrinsic path, tys, s1FixOperandBits body a, s1FixOperandBits body d with
        | some op, [t], some x, some y =>
          match s1LmLayOfRigid t with
          | some l => some (op, l, l, s1LmDstLay op l, x, y)
          | none => none
        | some op, [t, u], some x, some y =>
          match s1LmLayOfRigid t, s1LmLayOfRigid u with
          | some l, some r => some (op, l, r, s1LmDstLay op l, x, y)
          | _, _ => none
        | _, _, _, _ => none
      | _ => none
    | _ => none

/-- Run unmodified vendored `Intrinsics.arithmetic` on the lowered binary intrinsic call of block
`bb` of the SHARED fixture `body`. -/
def s1RunFixArith (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) (bb : Nat) :
    Except StepError Nat :=
  match s1FixBinCall body bb with
  | some (op, l, r, d, x, y) => s1RunArith op l r d x y
  | none => .error (.unsupported "shared fixture call outside the binary Stage1ExtraIntrinsic fragment")

/-- LeanMiri `LocalLayout` of a shared-fixture operand (`none` if outside the supported fragment). -/
def s1FixOperandLay (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Trusted.Rustc.V2026_06_01.MirAst.Operand → Option LocalLayout
  | .constant c => s1LmLayOfRigid c.ty.kind
  | .copy p =>
    if p.projection.isEmpty then
      (body.localDecls[p.local_]?).bind fun d => s1LmLayOfRigid d.ty.kind
    else none
  | .move p =>
    if p.projection.isEmpty then
      (body.localDecls[p.local_]?).bind fun d => s1LmLayOfRigid d.ty.kind
    else none

/-- Map a shared-fixture pointee `RigidTy` to `(ptrTy, isWide)` for `size_of_val` / `align_of_val`. -/
def s1FixPtrTyOfPointee : Trusted.Rustc.V2026_06_01.MirAst.RigidTy → Option (Miri.MIR.TyId × Bool)
  | .uint .u32 => some (s1LmTyPtrU32, false)
  | .tuple [] => some (s1LmTyPtrUnit, false)
  | .tuple [.uint .u32, .uint .u32] => some (s1LmTyPtrPairU32, false)
  | .uint .u64 => some (s1LmTyPtrU64, false)
  | .slice (.uint .u32) => some (s1LmTyPtrSliceU32, true)
  | .str => some (s1LmTyPtrStr, true)
  | .foreign _ => some (s1LmTyPtrExtern, false)
  | .dynamic _ => some (s1LmTyPtrDyn, true)
  | _ => none

/-- Extract the wide-pointer metadata scalar bits assigned to local `loc` in block `0` of `body`
(from `.aggregate (.rawPtr _ _) [_, metaOp]`). Returns `some none` when the metadata operand is not a
resolvable integer constant (e.g. a vtable pointer), so callers must decide explicitly — never a
silent `0` default for slice / `str` lengths. -/
def s1FixWideMetaBits (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) (loc : Nat) :
    Option (Option Nat) :=
  match body.basicBlocks with
  | b :: _ =>
    b.statements.foldl (fun acc s =>
      match s.kind with
      | .assign p (.aggregate (.rawPtr _ _) [_, metaOp]) =>
        if p.local_ == loc && p.projection.isEmpty then some (s1FixOperandBits body metaOp)
        else acc
      | _ => acc) none
  | [] => none

/-- Run unmodified vendored `Miri.Interpreter.Intrinsics.eval` for `"size_of_val"` or
`"align_of_val"` on a thin pointer of type `ptrTy`. -/
def s1RunThinSizeAlign (name : String) (ptrTy : Miri.MIR.TyId) : Except StepError Nat := do
  let lay ← s1LmLayoutOf ptrTy
  let ptr : Pointer (Option Provenance) := ⟨Size.ofBytes 16, none⟩
  let sc ← (Scalar.fromMaybePointer lmLayout ptr).mapError ScalarOps.scalarError
  let argOp : OpTy Provenance := ⟨.immediate (.scalar sc), lay⟩
  match Intrinsics.eval s1IntrinsicHooks () name #[] #[argOp] s1LmLayUsize none none with
  | .error e _ => .error e
  | .ok true (some (.scalar resSc)) =>
    let b ← (resSc.toBits (Size.ofBytes 8)).mapError ScalarOps.scalarError
    pure b.toNat
  | .ok _ _ => .error (.unsupported "unhandled layout intrinsic")

/-- Run unmodified vendored `Miri.Interpreter.Intrinsics.eval` for `"size_of_val"` or
`"align_of_val"` on a wide pointer of type `ptrTy` with metadata `metaBits`. -/
def s1RunWideSizeAlign (name : String) (ptrTy : Miri.MIR.TyId) (metaBits : Nat) :
    Except StepError Nat := do
  let lay ← s1LmLayoutOf ptrTy
  let ptr : Pointer (Option Provenance) := ⟨Size.ofBytes 16, none⟩
  let ptrSc ← (Scalar.fromMaybePointer lmLayout ptr).mapError ScalarOps.scalarError
  let metaSc ← (Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 metaBits)
    (Size.ofBytes 8)).mapError ScalarOps.scalarError
  let argOp : OpTy Provenance := ⟨.immediate (.scalarPair ptrSc metaSc), lay⟩
  match Intrinsics.eval s1IntrinsicHooks () name #[] #[argOp] s1LmLayUsize none none with
  | .error e _ => .error e
  | .ok true (some (.scalar resSc)) =>
    let b ← (resSc.toBits (Size.ofBytes 8)).mapError ScalarOps.scalarError
    pure b.toNat
  | .ok _ _ => .error (.unsupported "unhandled wide layout intrinsic")

/-- Run unmodified vendored `Miri.Interpreter.Intrinsics.eval` (`"size_of_val"` / `"align_of_val"`)
reading the intrinsic name, generic pointee type, and (for wide pointers) metadata length directly
off block `bb` of the SHARED fixture `body`. -/
def s1RunFixSizeAlign (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) (bb : Nat) :
    Except StepError Nat :=
  match body.basicBlocks[bb]? with
  | none => .error (.unsupported "missing block in size/align fixture")
  | some b =>
    match b.terminator.kind with
    | .call (.constant c) [arg] _ _ _ =>
      match c.ty.kind with
      | .fnDef path [pointee] =>
        let name? : Option String :=
          if path = "core::intrinsics::size_of_val" then some "size_of_val"
          else if path = "core::intrinsics::align_of_val" then some "align_of_val"
          else none
        match name?, s1FixPtrTyOfPointee pointee with
        | some name, some (ptrTy, false) => s1RunThinSizeAlign name ptrTy
        | some name, some (ptrTy, true) =>
          match arg with
          | .copy p =>
            if p.projection.isEmpty then
              match s1FixWideMetaBits body p.local_, pointee with
              | some (some metaBits), _ => s1RunWideSizeAlign name ptrTy metaBits
              -- `dyn Trait`: the metadata is a vtable pointer (no integer length); the vendored
              -- `DynamicLayout` `.dynamic` path never inspects it before failing closed.
              | some none, .dynamic _ => s1RunWideSizeAlign name ptrTy 0
              | _, _ => .error (.unsupported "unresolved wide-pointer metadata in shared fixture")
            else .error (.unsupported "projected arg in wide size/align fixture")
          | _ => .error (.unsupported "non-copy arg in wide size/align fixture")
        | _, _ => .error (.unsupported "unsupported size/align intrinsic or pointee")
      | _ => .error (.unsupported "non-size/align call terminator")
    | _ => .error (.unsupported "non-unary size/align call terminator")

/-- Run unmodified vendored `Miri.Interpreter.Intrinsics.eval` for `"needs_drop"` on `ty`. -/
def s1RunNeedsDrop (ty : Miri.MIR.TyId) : Except StepError Bool := do
  match Intrinsics.eval s1IntrinsicHooks () "needs_drop" #[ty] #[] s1LmLayBool none none with
  | .error e _ => .error e
  | .ok true (some (.scalar sc)) =>
    (sc.toBool).mapError ScalarOps.scalarError
  | .ok _ _ => .error (.unsupported "unhandled needs_drop")

/-! ### `D3` `ub_checks` via vendored `Miri.Interpreter.evalOperand` (`31`) -/

def s1LocalAccessHooks : LocalAccessHooks Provenance Unit Unit where
  layout := fun f s _ _ => ⟨f, s, .error (.resolver "unused")⟩
  validationInProgress := fun _ => false
  afterLocalRead := fun f s _ => ⟨f, s, .ok ()⟩
  project := fun f s _ _ => ⟨f, s, .error (.resolver "unused")⟩
  checkPlaceType := fun f s _ _ => ⟨f, s, .ok ()⟩
  runtimeChecks := fun f s check =>
    match check with
    | .UbChecks => ⟨f, s, .ok ⟨.immediate (.scalar (.fromBool true)), s1LmLayBool⟩⟩
    | _ => ⟨f, s, .error (.resolver "unsupported runtime check")⟩
  constant := fun f s _ _ => ⟨f, s, .error (.resolver "unused")⟩

def s1DummyFrame : Frame Provenance LocalLayout Unit :=
  { body := {
      phase := .Runtime .PostCleanup
      argumentCount := 0
      spreadArgument := none
      locals := #[s1LmTyBool]
      basicBlocks := #[]
    }
    bodyIdentity := .ofCanonicalIndex 0
    functionInstance := { kind := .Item 0, args := #[] }
    extra := ()
    returnContinuation := .stop false
    returnPlace := .frameLocal 0 0 none s1LmLayBool (.ofAllocationToken 0)
    localsIdentity := .ofAllocationToken 0
    locals := #[]
    vaList := #[]
    trackCallerArg := none
    location := .unwinding ⟨0⟩ }

/-- Case `31`: execute unmodified vendored `Miri.Interpreter.evalOperand` on
`MIR.Operand.RuntimeChecks .UbChecks`. -/
def s1EvalUbChecks : LmS1Obs :=
  match evalOperand s1LocalAccessHooks s1DummyFrame () (.RuntimeChecks .UbChecks) none with
  | ⟨_, _, .ok ⟨.immediate (.scalar sc), _⟩⟩ =>
    match sc.toBits (Size.ofBytes 1) with
    | .ok b => .okScalar b.toNat
    | .error _ => .unsupported
  | _ => .unsupported

/-- Fixture-driven `ub_checks` check (Case `31`): verifies block `0` of `body` calls
`"core::intrinsics::ub_checks"` with `[]` type args and `[]` value args before executing
unmodified vendored `Miri.Interpreter.evalOperand` on `.RuntimeChecks .UbChecks`. -/
def s1RunFixUbChecks (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) : LmS1Obs :=
  match body.basicBlocks[0]? with
  | some b =>
    match b.terminator.kind with
    | .call (.constant c) [] _ _ _ =>
      match c.ty.kind with
      | .fnDef path [] =>
        if path = "core::intrinsics::ub_checks" then s1EvalUbChecks else .unsupported
      | _ => .unsupported
    | _ => .unsupported
  | none => .unsupported

/-! ### `D2`/`D3` arity & ABI mismatch UB via vendored `Miri.Interpreter.Call.initStackFrame` (`30`, `32`, `35`, nested) -/

/-- Minimal `CallHooks` checking argument arity and ABI type compatibility inside unmodified
vendored `Miri.Interpreter.Call.initStackFrame` (raising `.undefinedBehavior` on fewer/more
arguments or mismatched ABI types). -/
def s1CallArityHooks (calleeArgLays : Array LocalLayout) (retLay : LocalLayout) :
    CallHooks Unit Unit Unit Unit Unit Unit (Array LocalLayout) LocalLayout where
  debugAssertions := false
  getFrame := pure {
    body := {
      phase := .Runtime .PostCleanup
      argumentCount := calleeArgLays.size
      spreadArgument := none
      locals := #[retLay.ty] ++ calleeArgLays.map (·.ty)
      basicBlocks := #[]
    }
    bodyIdentity := .ofCanonicalIndex 0
    functionInstance := { kind := .Item 0, args := #[] }
    extra := ()
    returnContinuation := .stop false
    returnPlace := .frameLocal 0 0 none retLay (.ofAllocationToken 0)
    localsIdentity := .ofAllocationToken 0
    locals := #[]
    vaList := #[]
    trackCallerArg := none
    location := .unwinding ⟨0⟩
  }
  setFrame := fun _ => pure ()
  frameIndex := pure 0
  evalOperand := fun _ _ => throw (.unsupported "unused")
  evalPlace := fun _ p _ => pure (.frameLocal 0 p.localId none retLay (.ofAllocationToken 0))
  placeToOp := fun _ p => pure ⟨.immediate .uninit, p.toRuntimePlace.layout⟩
  forceAllocation := fun _ _ => throw (.unsupported "unused")
  functionSignature := fun _ _ => pure (calleeArgLays.size, ())
  functionKind := fun _ => pure .FnPtr
  readPointer := fun _ _ => throw (.unsupported "unused")
  getPtrFn := fun _ _ => throw (.unsupported "unused")
  resolve := fun _ _ _ => pure { kind := .Item 0, args := #[] }
  fnAbiOfFnPtr := fun _ _ _ => pure calleeArgLays
  fnAbiOfInstance := fun _ _ _ => pure calleeArgLays
  requiresCallerLocation := fun _ => pure false
  callerLocation := pure ⟨0⟩
  abiCanUnwind := fun _ => false
  abiVariadic := fun _ => false
  abiFixedCount := fun a => a.size
  abiArgs := fun a => a
  abiReturn := fun _ => retLay
  sameConvention := fun _ _ => true
  isRustCall := fun _ => false
  rustAbi := ()
  argLayout := fun a => a
  argIsIgnore := fun _ => false
  isOneZst := fun _ => false
  checkArgumentCompat := fun _ caller callee => pure (caller.ty == callee.ty)
  checkTargetFeatures := fun _ _ => pure ()
  tupleFields := fun _ => pure #[]
  projectFnArg := fun _ a _ => pure a
  localLayout := fun _ localId =>
    pure (calleeArgLays.getD (localId - 1) retLay)
  localSpan := fun _ _ => pure ⟨0⟩
  storageLiveDyn := fun _ _ _ => pure ()
  copyAllowTransmute := fun _ _ _ => pure ()
  protectArgument := fun _ _ => pure ()
  withRetagMode := fun _ _ act => act
  nonCapturingClosure := fun _ _ _ => pure false
  allocateStack := fun _ _ => throw (.unsupported "unused")
  copyToMemory := fun _ _ _ => pure ()
  vaListPtr := fun _ _ => throw (.unsupported "unused")
  writeZeroBytes := fun _ _ _ => pure ()
  vaListKeyField := fun _ p => pure p
  writePointerToMemory := fun _ _ _ => pure ()
  pushRaw := fun _ _ _ _ _ => pure ()
  pushDone := fun _ => pure ()
  popRaw := fun _ => throw (.unsupported "unused")
  cleanup := fun _ _ _ => throw (.unsupported "unused")
  afterFrameInit := fun _ => pure ()
  callExtra := fun _ _ _ _ _ _ _ => pure ()
  callIntrinsic := fun _ _ _ _ _ _ => pure none
  callLlvmIntrinsic := fun _ _ _ _ _ => pure ()
  findMirOrEvalFn := fun _ _ _ _ _ _ _ => pure none
  resolveVirtual := fun _ _ _ _ _ _ => throw (.unsupported "unused")
  isDynamic := fun _ => pure false
  unpackDynForDrop := fun _ p => pure p
  resolveDropGlue := fun _ _ => throw (.unsupported "unused")
  mplaceToMutRef := fun _ _ => throw (.unsupported "unused")
  fakeUnitReturn := fun _ => throw (.unsupported "unused")

/-- Raw result of executing unmodified vendored `Miri.Interpreter.Call.initStackFrame` with
`callerArgLays` against a callee expecting `calleeArgLays` (exposes exact `StepError` for
anti-masking UB reason locks). -/
def s1RunCallArityRaw (callerArgLays calleeArgLays : Array LocalLayout)
    (retLay : LocalLayout) : Except StepError Unit :=
  let loadedBody : LoadedBody :=
    { identity := .ofCanonicalIndex 0
      body := {
        phase := .Runtime .PostCleanup
        argumentCount := calleeArgLays.size
        spreadArgument := none
        locals := #[retLay.ty] ++ calleeArgLays.map (·.ty)
        basicBlocks := #[]
      } }
  let args : Array (FnArg Unit) := callerArgLays.map fun l => .Copy ⟨.immediate .uninit, l⟩
  let retDest : RuntimeStackPlace Unit := .frameLocal 0 0 none retLay (.ofAllocationToken 0)
  match Call.initStackFrame (s1CallArityHooks calleeArgLays retLay) ()
      { kind := .Item 0, args := #[] } loadedBody callerArgLays args false retDest
      (.stop false) () with
  | .ok () () => .ok ()
  | .error e () => .error e

/-- Execute unmodified vendored `Miri.Interpreter.Call.initStackFrame` with `callerArgLays`
against a callee expecting `calleeArgLays`, observing `.ub` when Miri throws `.undefinedBehavior`. -/
def s1RunCallArityCheck (callerArgLays calleeArgLays : Array LocalLayout)
    (retLay : LocalLayout) : LmS1Obs :=
  match s1RunCallArityRaw callerArgLays calleeArgLays retLay with
  | .ok () => .okScalar 0
  | .error (.undefinedBehavior _) => .ub
  | .error _ => .unsupported

/-- Fixture-driven raw arity / ABI check returning exact `Except StepError Unit`. -/
def s1RunFixArityRaw (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir)
    (calleeArgLays : Array LocalLayout) (retLay : LocalLayout)
    (firstArgOnly : Bool := false) : Except StepError Unit :=
  match body.basicBlocks[0]? with
  | none => .error (.unsupported "missing block 0 in arity fixture")
  | some b =>
    match b.terminator.kind with
    | .call _ args _ _ _ =>
      let selected := if firstArgOnly then args.take 1 else args
      match selected.mapM (s1FixOperandLay body) with
      | some lays => s1RunCallArityRaw lays.toArray calleeArgLays retLay
      | none => .error (.unsupported "unresolvable operand layout in arity fixture")
    | _ => .error (.unsupported "missing call terminator in arity fixture")

/-- Fixture-driven arity / ABI mismatch check through unmodified vendored
`Miri.Interpreter.Call.initStackFrame`: reads caller argument layouts directly off block `0`'s
call terminator in `body` (or, when `firstArgOnly := true`, the first argument of
`const_eval_select`) and checks them against `calleeArgLays`. -/
def s1RunFixArityCheck (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir)
    (calleeArgLays : Array LocalLayout) (retLay : LocalLayout)
    (firstArgOnly : Bool := false) : LmS1Obs :=
  match s1RunFixArityRaw body calleeArgLays retLay firstArgOnly with
  | .ok () => .okScalar 0
  | .error (.undefinedBehavior _) => .ub
  | .error _ => .unsupported

/-- Extract the parameter `LocalLayout`s of a shared callee fixture (`localDecls[1..argCount]`). -/
def s1FixCalleeArgLays (callee : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Option (Array LocalLayout) :=
  ((callee.localDecls.drop 1).take callee.argCount).mapM (fun d => s1LmLayOfRigid d.ty.kind)
    |>.map List.toArray

/-! ### `D3` `const_eval_select` (`33`, `34`, `36`, nested companion) via vendored `Step.step` & `Intrinsics.arithmetic` -/

/-- Operands of the first `tuple` aggregate assigned in block `0` of a shared fixture (the packed
`const_eval_select` argument tuple). -/
def s1FixTupleOperands (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    List Trusted.Rustc.V2026_06_01.MirAst.Operand :=
  match body.basicBlocks with
  | b :: _ =>
    b.statements.foldr (fun s acc =>
      match s.kind with
      | .assign _ (.aggregate .tuple ops) => ops
      | _ => acc) []
  | [] => []

/-- Runtime-branch callee operand (3rd argument of `const_eval_select`) in block `0` of `body`. -/
def s1FixSelectRtCallee (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Option Trusted.Rustc.V2026_06_01.MirAst.Operand :=
  match body.basicBlocks with
  | b :: _ =>
    match b.terminator.kind with
    | .call _ [_, _, rtOp] _ _ _ => some rtOp
    | _ => none
  | [] => none

/-- Fixture-driven `const_eval_select` runtime intrinsic dispatch (Case `34`): reads the 3rd
argument (`called_at_rt` intrinsic `fnDef path tys`) and unpacked tuple operands directly off
`body`, lowers via `s1LowerBinIntrinsic`, and runs unmodified vendored `Intrinsics.arithmetic`. -/
def s1RunFixSelectIntrinsic (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Except StepError Nat :=
  match s1FixSelectRtCallee body, s1FixTupleOperands body with
  | some (.constant c), [a, d] =>
    match c.ty.kind with
    | .fnDef path [t] =>
      match s1LowerBinIntrinsic path, s1LmLayOfRigid t,
            s1FixOperandBits body a, s1FixOperandBits body d with
      | some op, some l, some x, some y => s1RunArith op l l (s1LmDstLay op l) x y
      | _, _, _, _ => .error (.unsupported "unsupported select runtime intrinsic")
    | _ => .error (.unsupported "non-fnDef select runtime intrinsic")
  | _, _ => .error (.unsupported "malformed const_eval_select runtime intrinsic fixture")

/-- Raw result of fixture-driven nested `const_eval_select` companion check
(`s1Case35NestedSelectMir`), exposing exact `StepError` for anti-masking UB reason locks. -/
def s1RunFixNestedSelectArityRaw (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Except StepError Unit :=
  match (s1FixTupleOperands body).mapM (s1FixOperandLay body) with
  | some lays =>
    s1RunCallArityRaw lays.toArray #[s1LmLayPairU32, s1LmLayUnit, s1LmLayUnit] s1LmLayU32
  | none => .error (.unsupported "unresolvable tuple operand layouts in nested select fixture")

/-- Fixture-driven nested `const_eval_select` companion check (`s1Case35NestedSelectMir`): reads
the unpacked tuple operands (`(10u32, 32u32)`) off `s1Case35NestedSelectMir` and checks them
against `const_eval_select`'s 3-argument signature via vendored `Call.initStackFrame`. -/
def s1RunFixNestedSelectArity (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) : LmS1Obs :=
  match s1RunFixNestedSelectArityRaw body with
  | .ok () => .okScalar 0
  | .error (.undefinedBehavior _) => .ub
  | .error _ => .unsupported

/-- The SHARED runtime-branch callee body of a `const_eval_select` fixture `body`, resolved by
`defPath` among the case's SHARED linked `callees` (`none` if unlinked / malformed). -/
def s1FixSelectRtCalleeBody (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir)
    (callees : List Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Option Trusted.Rustc.V2026_06_01.MirAst.CapturedMir :=
  match s1FixSelectRtCallee body with
  | some (.constant c) =>
    match c.ty.kind with
    | .fnDef path _ => callees.find? (fun k => k.defPath == path)
    | _ => none
  | _ => none

/-- Raw Case `35` result returning exact `StepError` (fixture-driven from `s1CaseFixture? 35`). -/
def s1RunCase35Raw : Except StepError Unit :=
  match s1CaseFixture? 35 with
  | some (body, callees) =>
    match (s1FixSelectRtCalleeBody body callees).bind s1FixCalleeArgLays with
    | some lays => s1RunFixArityRaw body lays s1LmLayU32 (firstArgOnly := true)
    | none => .error (.unsupported "unresolved Case 35 runtime callee")
  | none => .error (.unsupported "missing Case 35 fixture")

/-- Case `35`: fixture-driven malformed non-tuple `const_eval_select` argument check — the runtime
callee and its parameter layouts are resolved from the SHARED `s1CaseFixture? 35` (root + linked
callees); fail closed `.unsupported` if resolution fails (never a silent empty signature). -/
def s1RunCase35 : LmS1Obs :=
  match s1RunCase35Raw with
  | .ok () => .okScalar 0
  | .error (.undefinedBehavior _) => .ub
  | .error _ => .unsupported

/-- Runtime-selected body of Case `33`: resolves the SHARED runtime callee (`s1::rt_fn_add`)
dynamically by `defPath` from `s1CaseFixture? 33` `(body, callees)` via `s1FixSelectRtCalleeBody`,
and initializes its unpacked parameter locals `_1.._k` directly from `body`'s argument tuple
(`none` if resolution fails — zero hardcoded callee!). -/
def s1Case33RtStepMir? : Option Trusted.Rustc.V2026_06_01.MirAst.CapturedMir :=
  match s1CaseFixture? 33 with
  | none => none
  | some (body, callees) =>
    match s1FixSelectRtCalleeBody body callees with
    | none => none
    | some callee =>
      let ops := s1FixTupleOperands body
      let init : List Trusted.Rustc.V2026_06_01.MirAst.StatementKind :=
        ops.zipIdx.map (fun (_, i) => .storageLive (i + 1)) ++
        ops.zipIdx.map (fun (op, i) => .assign (s1Loc (i + 1)) (.use op))
      match callee.basicBlocks with
      | b :: rest =>
        some { callee with
          defPath := "s1::case33_rt_selected"
          argCount := 0
          basicBlocks := { b with statements := init.map s1St ++ b.statements } :: rest }
      | [] => none

/-- Runtime-selected body of `s1Case36Mir` (Case `36`): lowers `const_eval_select` directly to a
call to its runtime callee operand (`s1::opaque_rt_fn`, read off `s1Case36Mir`) with the unpacked
argument tuple (`[10u32, 32u32]`), so vendored `Step.step` genuinely hits `.unsupported` on the
unlinked opaque external callee `s1::opaque_rt_fn` (not on unlowered `const_eval_select`). -/
def s1Case36RtStepMir : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir :=
  let ops := s1FixTupleOperands s1Case36Mir
  let rtOp := (s1FixSelectRtCallee s1Case36Mir).getD (s1FnOp "s1::missing_rt_callee")
  s1Body "s1::case36_rt_selected" 0 [s1U32Ty]
    [s1Bb [] (.call rtOp ops (s1Loc 0) (some 1) .continue_),
     s1Bb [] .return_]

/-- Observe a `Step.step` (`ocRunStep`) result into `LmS1Obs`. -/
def s1StepObs (size : UInt64) :
    Except StepError (Option (Miri.Interpreter.LocalValue AnnealProv)) → LmS1Obs
  | .ok (some (.live (.immediate (.scalar s)))) =>
    match s.toBits (Size.ofBytes size) with
    | .ok b => .okScalar b.toNat
    | .error _ => .unsupported
  | .error (.undefinedBehavior _) => .ub
  | _ => .unsupported

/-- Case `33`: execute the dynamically resolved `s1Case33RtStepMir?` body through unmodified
vendored `Miri.Interpreter.Step.step` (`ocRunStep`). -/
def s1RunCase33 : LmS1Obs :=
  match s1Case33RtStepMir? with
  | some body => s1StepObs 4 (ocRunStep body s1U32Ty)
  | none => .unsupported

/-! ### Memory, Tree Borrows, Real `Step.step` Stateful-`Ord`, and Slice Harness (`29`, `49..59`, companion) -/

/-- Typed failure of the `Stage1ExtraIntrinsics` vendored memory / projection / validity harness. -/
inductive LmS1Fail where
  | mem (f : LmFailure)
  | validity (e : ValidityError Unit)
  | proj (e : ProjectionError)
  | step (e : StepError)
  | pointer (e : PointerError)
  | harness (msg : String)

abbrev LmS1M := Except LmS1Fail

def lmS1Mem {A : Type} (r : Except LmFailure A) : LmS1M A := r.mapError .mem

def lmS1ObsOfFail : LmS1Fail → LmS1Obs
  | .mem f => match lmObsOfFailure f with
    | .ub => .ub
    | _ => .unsupported
  | .validity (.failure _) => .ub
  | .validity (.pathFailure _ _) => .ub
  | .validity _ => .unsupported
  | .proj (.bounds _ _) => .ub
  | .proj .pointerArithOverflow => .ub
  | .proj (.offset _) => .ub
  | .proj _ => .unsupported
  | .step (.undefinedBehavior _) => .ub
  | .step _ => .unsupported
  | .pointer _ => .ub
  | .harness _ => .unsupported

def lmS1Run (r : LmS1M LmS1Obs) : LmS1Obs :=
  match r with
  | .ok o => o
  | .error f => lmS1ObsOfFail f

def lmS1Off (p : Pointer (Option Provenance)) (k : Nat) : LmS1M (Pointer (Option Provenance)) :=
  (p.wrappingOffset (Size.ofBytes (UInt64.ofNat k)) lmPtrArith).mapError .pointer

/-- Store an 8-byte pointer scalar WITH full `Provenance` into a live stack local slot through
unmodified vendored `Scalar.fromMaybePointer`, `lmAccessTarget`, `lmTreeAccess`, and
`Allocation.writeScalar` (used to execute real raw-pointer local copies in Cases `49`–`52`). -/
def lmS1StorePtr (st : LmState) (slot : Pointer (Option Provenance))
    (val : Pointer (Option Provenance)) : Except LmFailure LmState := do
  let (id, offset, provenance, allocation) ← lmAccessTarget st slot 8
  let range : AllocRange := ⟨offset, Size.ofBytes 8⟩
  let st ← lmTreeAccess st true allocation slot id provenance range
  match st.mem.live.find? (fun entry => entry.1 == id) with
  | none => .error (.access (.allocationLookup (.unavailable id)))
  | some (_, entry) =>
    match Scalar.fromMaybePointer lmLayout val with
    | .error e => .error (.scalar e)
    | .ok sc =>
      match Allocation.writeScalar lmLayout range sc entry.allocation with
      | .error e _ => .error (.allocation e)
      | .ok () written =>
        match st.mem.setLiveAllocation id written with
        | .error e => .error (.access (.allocationLookup e))
        | .ok mem => .ok { st with mem := mem }

/-- Load an 8-byte pointer scalar WITH full `Provenance` from a live stack local slot through
unmodified vendored `lmAccessTarget`, `lmTreeAccess`, `Allocation.readScalar ... true`, and
`Scalar.toPointer` (used to execute real raw-pointer local copies in Cases `49`–`52`). -/
def lmS1LoadPtr (st : LmState) (slot : Pointer (Option Provenance)) :
    Except LmFailure (Pointer (Option Provenance) × LmState) := do
  let (id, offset, provenance, allocation) ← lmAccessTarget st slot 8
  let range : AllocRange := ⟨offset, Size.ofBytes 8⟩
  let st ← lmTreeAccess st false allocation slot id provenance range
  match allocation.readScalar lmLayout range true with
  | .error e => .error (.allocation e)
  | .ok sc =>
    match sc.toPointer lmLayout with
    | .error e => .error (.scalar e)
    | .ok ptr => .ok (ptr, st)

/-- Multi-step execution of unmodified vendored `Miri.Interpreter.Step.step`, returning both local
`_0` and the resulting `AnnealMachine` memory state when the frame returns. -/
def s1RunMiriStepsWithMach
    (hooks : Miri.Interpreter.StepHooks AnnealProv Miri.Interpreter.LocalLayout Unit AnnealMachine
      Unit (Miri.Interpreter.RuntimePlace AnnealProv))
    (steps : Nat) (st : AnnealStepState) :
    Except StepError (Option (Miri.Interpreter.LocalValue AnnealProv) × AnnealMachine) :=
  match steps with
  | 0 => .error (.unsupported "out of fuel")
  | n + 1 =>
    let lastRet := st.stack.frames[0]?.bind (fun f => f.locals[0]?.map (·.value))
    let (st', res) := Miri.Interpreter.Step.step hooks () st
    match res with
    | .error e => .error e
    | .ok true =>
      if st'.stack.frames.isEmpty then .ok (lastRet, st'.machine)
      else s1RunMiriStepsWithMach hooks n st'
    | .ok false => .ok (st'.stack.frames[0]?.bind (fun f => f.locals[0]?.map (·.value)), st'.machine)

private def s1StepCtrAid : AllocId := ⟨1, by decide⟩
private def s1StepCtrBase : UInt64 := 4294967296

private def s1StepU32Scalar (n : Nat) : Scalar AnnealProv :=
  match Scalar.fromUInt (BitVec.ofNat 128 n) (Size.ofBytes 4) with
  | .ok s => s
  | .error _ => Scalar.fromPointer annealTargetDataLayout ⟨.ZERO, .wildcard⟩

private def s1StepCtrPtr : Scalar AnnealProv :=
  Scalar.fromPointer annealTargetDataLayout
    ⟨Size.ofBytes s1StepCtrBase, .concrete s1StepCtrAid .one⟩

/-- Extract `(calleeDefPath, arg1Bits, arg2Bits)` from a 3-arg stateful-`Ord` call terminator
in block `bb` of `body` (`_ = callee(&mut ctr, arg1, arg2)`). -/
def s1FixStatefulCall (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) (bb : Nat) :
    Option (String × Nat × Nat) :=
  match body.basicBlocks[bb]? with
  | some b =>
    match b.terminator.kind with
    | .call (.constant c) [_, op1, op2] _ _ _ =>
      match c.ty.kind, s1FixOperandBits body op1, s1FixOperandBits body op2 with
      | .fnDef path _, some a1, some a2 => some (path, a1, a2)
      | _, _, _ => none
    | _ => none
  | none => none

/-- Extract the initial `u32` field value of `Guarded(...)` from block `0` of `body`. -/
def s1FixGuardedInitVal (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) : Option Nat :=
  match body.basicBlocks with
  | b :: _ =>
    b.statements.foldl (fun acc s =>
      match s.kind with
      | .assign _ (.aggregate (.adt "s1::Guarded" 0 none) [op]) => s1FixConstBits op
      | _ => acc) none
  | [] => none

/-- Extract the constant `u32` value written through `(*loc).0` in block `0` of `body`
(reads `88` off `s1Case51Callee` and `999` off `s1GuardedDrop`). -/
def s1FixDerefField0Write (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) : Option Nat :=
  match body.basicBlocks with
  | b :: _ =>
    b.statements.foldl (fun acc s =>
      match s.kind with
      | .assign p (.use op) =>
        match p.projection with
        | [.deref, .field 0 _] => s1FixConstBits op
        | _ => acc
      | _ => acc) none
  | [] => none

/-- Resolve the first call terminator's callee body by `defPath` from `callees`. -/
def s1FixFirstCalleeBody (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir)
    (callees : List Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Option Trusted.Rustc.V2026_06_01.MirAst.CapturedMir :=
  match body.basicBlocks with
  | b :: _ =>
    match b.terminator.kind with
    | .call (.constant c) _ _ _ _ =>
      match c.ty.kind with
      | .fnDef path _ => callees.find? (fun k => k.defPath == path)
      | _ => none
    | _ => none
  | [] => none

/-- Extract the 4-element `u32` array constant bits from block `0` of a slice fixture. -/
def s1FixArray4Elems (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) :
    Option (Nat × Nat × Nat × Nat) :=
  match body.basicBlocks with
  | b :: _ =>
    b.statements.foldl (fun acc s =>
      match s.kind with
      | .assign _ (.aggregate (.array _) [o0, o1, o2, o3]) =>
        match s1FixConstBits o0, s1FixConstBits o1, s1FixConstBits o2, s1FixConstBits o3 with
        | some v0, some v1, some v2, some v3 => some (v0, v1, v2, v3)
        | _, _, _, _ => acc
      | _ => acc) none
  | [] => none

/-- Extract the wide-slice `len` constant bits from the `.aggregate (.rawPtr _ _)` statement in
block `0` of a slice fixture. -/
def s1FixSliceLen (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) : Option Nat :=
  match body.basicBlocks with
  | b :: _ =>
    b.statements.foldl (fun acc s =>
      match s.kind with
      | .assign _ (.aggregate (.rawPtr _ _) [_, lenOp]) => s1FixOperandBits body lenOp
      | _ => acc) none
  | [] => none

/-- Extract the constant slice index used in a `[.deref, .index idxLoc]` read or write in block `0`. -/
def s1FixSliceIndex (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) : Option Nat :=
  match body.basicBlocks with
  | b :: _ =>
    b.statements.foldl (fun acc s =>
      match s.kind with
      | .assign _ (.use (.copy p)) =>
        match p.projection with
        | [.deref, .index idxLoc] => s1FixLocalConstBits body idxLoc
        | _ => acc
      | .assign p _ =>
        match p.projection with
        | [.deref, .index idxLoc] => s1FixLocalConstBits body idxLoc
        | _ => acc
      | _ => acc) none
  | [] => none

/-- Extract the constant value written to `(*slice)[idx]` in block `0` (Case `54`: `99`). -/
def s1FixSliceWriteVal (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) : Option Nat :=
  match body.basicBlocks with
  | b :: _ =>
    b.statements.foldl (fun acc s =>
      match s.kind with
      | .assign p (.use op) =>
        match p.projection with
        | [.deref, .index _] => s1FixConstBits op
        | _ => acc
      | _ => acc) none
  | [] => none

/-- Extract the pointer offset constant in block `0` (Case `57`: `2`). -/
def s1FixPtrOffsetVal (body : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir) : Option Nat :=
  match body.basicBlocks with
  | b :: _ =>
    b.statements.foldl (fun acc s =>
      match s.kind with
      | .assign _ (.binaryOp .offset _ offOp) => s1FixOperandBits body offOp
      | _ => acc) none
  | [] => none

/-- Execute a dynamically resolved SHARED stateful-`Ord` callee (`s1StatefulOrdCallee` from
`s1CaseFixture? 29`) through unmodified vendored `Miri.Interpreter.Step.step` (`ocStepHooks callee`
— deref load `*_1`, `BinaryOp.Add`, deref store `*_1 = _5`, vendored `ControlFlow.evalTerminator`
`.SwitchInt`, and `Return`), returning `(returned i8 bits, updated u32 counter)` with ZERO Lean
control-flow simulation! -/
def s1RunStatefulOrdStep (callee : Trusted.Rustc.V2026_06_01.MirAst.CapturedMir)
    (ctrVal arg1 arg2 : Nat) : Except StepError (Nat × Nat) := do
  let bytes : Array UInt8 :=
    #[UInt8.ofNat (ctrVal % 256), UInt8.ofNat ((ctrVal / 256) % 256),
      UInt8.ofNat ((ctrVal / 65536) % 256), UInt8.ofNat ((ctrVal / 16777216) % 256)]
  let alloc ← match Allocation.fromBytes (Prov := AnnealProv) bytes ⟨2⟩ .Mut with
    | .ok a => pure a
    | .error e => throw (MemoryErrors.allocation e)
  let mach : AnnealMachine :=
    { AnnealMachine.empty with
      memory := { (MemoryState.empty : AnnealMemory) with
        live := #[(s1StepCtrAid, ⟨.stack, alloc.withExtra none⟩)] },
      addresses := { AnnealMachine.empty.addresses with
        baseAddr := #[⟨s1StepCtrAid, s1StepCtrBase⟩] } }
  let locs : Array (Miri.Interpreter.LocalState AnnealProv Miri.Interpreter.LocalLayout) :=
    (callee.localDecls.zipIdx.map fun (d, idx) =>
      let l := some (translateTy d.ty callee.layouts)
      if idx == 0 then ⟨.live (.immediate .uninit), l⟩
      else if idx == 1 then ⟨.live (.immediate (.scalar s1StepCtrPtr)), l⟩
      else if idx == 2 then ⟨.live (.immediate (.scalar (s1StepU32Scalar arg1))), l⟩
      else if idx == 3 then ⟨.live (.immediate (.scalar (s1StepU32Scalar arg2))), l⟩
      else ⟨.dead, l⟩).toArray
  let (retOpt, mach') ← s1RunMiriStepsWithMach (ocStepHooks callee) 24
    (wdMkStepState callee s1I8Ty locs mach)
  let retBits ← match retOpt with
    | some (.live (.immediate (.scalar sc))) =>
      (sc.toBits (Size.ofBytes 1)).mapError ScalarOps.scalarError |>.map BitVec.toNat
    | _ => throw (.unsupported "stateful_ord missing i8 return")
  let newCtr ← match mach'.memory.live.find? (fun e => e.1 == s1StepCtrAid) with
    | none => throw (.unsupported "stateful_ord missing counter allocation")
    | some (_, entry) =>
      match entry.allocation.readScalar annealTargetDataLayout ⟨Size.ZERO, Size.ofBytes 4⟩ false with
      | .error e => throw (MemoryErrors.allocation e)
      | .ok sc => (sc.toBits (Size.ofBytes 4)).mapError ScalarOps.scalarError |>.map BitVec.toNat
  pure (retBits, newCtr)

/-- Case `29` (`rust#164472` stateful `Ord` contrast, 100% fixture-driven): reads initial counter
(`0`), both call targets (`s1::stateful_ord`), and both argument pairs `(1, 2)` off `s1CaseFixture? 29`,
allocates the counter in `LmState`, executes BOTH calls through unmodified vendored `Step.step` on
the resolved callee body synchronized with `.FnEntry .Mutable` retags, and asserts the counter
genuinely advanced `initCtr → initCtr + 1 → initCtr + 2`! -/
def lmS1Case29StatefulOrd (tb : Bool) : LmS1M LmS1Obs := do
  let (body, callees) ← match s1CaseFixture? 29 with
    | some p => pure p
    | none => .error (.harness "missing Case 29 fixture")
  let initCtr ← match s1FixLocalConstBits body 1 with
    | some v => pure v
    | none => .error (.harness "missing Case 29 init counter")
  let (p1, a1, b1) ← match s1FixStatefulCall body 0 with
    | some t => pure t
    | none => .error (.harness "missing Case 29 call 1")
  let (p2, a2, b2) ← match s1FixStatefulCall body 1 with
    | some t => pure t
    | none => .error (.harness "missing Case 29 call 2")
  let callee1 ← match callees.find? (fun k => k.defPath == p1) with
    | some c => pure c
    | none => .error (.harness "unresolved Case 29 callee 1")
  let callee2 ← match callees.find? (fun k => k.defPath == p2) with
    | some c => pure c
    | none => .error (.harness "unresolved Case 29 callee 2")
  let (ctr, st) ← lmS1Mem (lmAllocate (lmInit tb) 4 4)
  let st ← lmS1Mem (lmStore st ctr 4 initCtr)
  -- Call 1: retag `&mut u32` at FnEntry, run vendored `Step.step` on resolved callee, store & endCall
  let (c1, st) ← lmS1Mem (lmRetag st ctr .reference lmFrozenFacts .Mutable .FnEntry true)
  let (v1, st) ← lmS1Mem (lmLoad st c1 4)
  let (r1, nextV1) ← (s1RunStatefulOrdStep callee1 v1 a1 b1).mapError .step
  let st ← lmS1Mem (lmStore st c1 4 nextV1)
  let st ← lmS1Mem (lmEndCall st)
  -- Call 2: retag `&mut u32` at FnEntry, run vendored `Step.step` on resolved callee, store & endCall
  let (c2, st) ← lmS1Mem (lmRetag st ctr .reference lmFrozenFacts .Mutable .FnEntry true)
  let (v2, st) ← lmS1Mem (lmLoad st c2 4)
  let (r2, nextV2) ← (s1RunStatefulOrdStep callee2 v2 a2 b2).mapError .step
  let st ← lmS1Mem (lmStore st c2 4 nextV2)
  let st ← lmS1Mem (lmEndCall st)
  let (finalCtr, _) ← lmS1Mem (lmLoad st ctr 4)
  if nextV1 != initCtr + 1 || finalCtr != initCtr + 2 then
    .error (.harness "stateful_ord counter did not advance 0 -> 1 -> 2")
  pure (.okPair r1 r2)

/-- Case `49` (`verus#3633` raw-ptr copy drop-inertia, 100% fixture-driven): verifies
`needs_drop::<*mut Guarded>() = false` and `needs_drop::<*const Guarded>() = false` via vendored
`Intrinsics.eval`, reads `Guarded`'s initial value (`77`) off `s1Case49Mir`, executes EVERY
raw-pointer copy through vendored `Allocation.readScalar ... true` (`Scalar.toPointer`) and
`Allocation.writeScalar` (`Scalar.fromMaybePointer`) preserving full `Provenance`, and dereferences
the loaded copies from `_5` and `_7` to read `okPair 77 77`. -/
def lmS1Case49RawPtrCopy (tb : Bool) : LmS1M LmS1Obs := do
  let initVal ← match s1FixGuardedInitVal s1Case49Mir with
    | some v => pure v
    | none => .error (.harness "missing Case 49 Guarded init value")
  let ndMut ← (s1RunNeedsDrop s1LmTyRawMutGuarded).mapError .step
  let ndConst ← (s1RunNeedsDrop s1LmTyRawConstGuarded).mapError .step
  if ndMut || ndConst then .error (.harness "raw ptr unexpectedly needs_drop")
  let (gPtr, st) ← lmS1Mem (lmAllocate (lmInit tb) 4 4)
  let st ← lmS1Mem (lmStore st gPtr 4 initVal)
  -- Real stack slots for locals `_2` (`*mut Guarded`), `_3` (`*const Guarded`), and copies `_4.._8`:
  let (slot2, st) ← lmS1Mem (lmAllocate st 8 8)
  let (slot3, st) ← lmS1Mem (lmAllocate st 8 8)
  let (slot4, st) ← lmS1Mem (lmAllocate st 8 8)
  let (slot5, st) ← lmS1Mem (lmAllocate st 8 8)
  let (slot6, st) ← lmS1Mem (lmAllocate st 8 8)
  let (slot7, st) ← lmS1Mem (lmAllocate st 8 8)
  let (slot8, st) ← lmS1Mem (lmAllocate st 8 8)
  let st ← lmS1Mem (lmS1StorePtr st slot2 gPtr)
  let st ← lmS1Mem (lmS1StorePtr st slot3 gPtr)
  -- `_4 = copy _2; _5 = copy _2; _6 = copy _3; _7 = copy _3; _8 = copy _2`:
  let (p4, st) ← lmS1Mem (lmS1LoadPtr st slot2)
  let st ← lmS1Mem (lmS1StorePtr st slot4 p4)
  let (p5, st) ← lmS1Mem (lmS1LoadPtr st slot2)
  let st ← lmS1Mem (lmS1StorePtr st slot5 p5)
  let (p6, st) ← lmS1Mem (lmS1LoadPtr st slot3)
  let st ← lmS1Mem (lmS1StorePtr st slot6 p6)
  let (p7, st) ← lmS1Mem (lmS1LoadPtr st slot3)
  let st ← lmS1Mem (lmS1StorePtr st slot7 p7)
  let (p8, st) ← lmS1Mem (lmS1LoadPtr st slot2)
  let st ← lmS1Mem (lmS1StorePtr st slot8 p8)
  -- Dereference loaded copies from `_5` and `_7`:
  let (loaded5, st) ← lmS1Mem (lmS1LoadPtr st slot5)
  let (loaded7, st) ← lmS1Mem (lmS1LoadPtr st slot7)
  let (v1, st) ← lmS1Mem (lmLoad st loaded5 4)
  let (v2, _) ← lmS1Mem (lmLoad st loaded7 4)
  pure (.okPair v1 v2)

/-- Case `50` (`verus#3633` TB inertia under live `FnEntry`-protected `&Guarded`, fixture-driven):
reads `Guarded`'s initial value (`77`) and resolves `s1Case50Callee` from `s1CaseFixture? 50`,
enters the callee protecting `&Guarded` via `.FnEntry .Shared`, executes BOTH sibling raw-pointer
copies through vendored `lmS1LoadPtr` / `lmS1StorePtr`, reads via the protected reference (`77`),
and ends call. -/
def lmS1Case50ProtectedCopy (tb : Bool) : LmS1M LmS1Obs := do
  let (body, callees) ← match s1CaseFixture? 50 with
    | some p => pure p
    | none => .error (.harness "missing Case 50 fixture")
  let initVal ← match s1FixGuardedInitVal body with
    | some v => pure v
    | none => .error (.harness "missing Case 50 Guarded init value")
  let _ ← match s1FixFirstCalleeBody body callees with
    | some c => pure c
    | none => .error (.harness "unresolved Case 50 callee")
  let nd ← (s1RunNeedsDrop s1LmTyRawMutGuarded).mapError .step
  if nd then .error (.harness "raw ptr unexpectedly needs_drop")
  let (gPtr, st) ← lmS1Mem (lmAllocate (lmInit tb) 4 4)
  let st ← lmS1Mem (lmStore st gPtr 4 initVal)
  let (pSlot, st) ← lmS1Mem (lmAllocate st 8 8)
  let (copy1Slot, st) ← lmS1Mem (lmAllocate st 8 8)
  let (copy2Slot, st) ← lmS1Mem (lmAllocate st 8 8)
  let st ← lmS1Mem (lmS1StorePtr st pSlot gPtr)
  let (r, st) ← lmS1Mem (lmRetag st gPtr .reference lmFrozenFacts .Shared .FnEntry true)
  -- Copy sibling `*mut Guarded` twice through real vendored Miri pointer memory reads/writes:
  let (c1, st) ← lmS1Mem (lmS1LoadPtr st pSlot)
  let st ← lmS1Mem (lmS1StorePtr st copy1Slot c1)
  let (c2, st) ← lmS1Mem (lmS1LoadPtr st pSlot)
  let st ← lmS1Mem (lmS1StorePtr st copy2Slot c2)
  let (v, st) ← lmS1Mem (lmLoad st r 4)
  let _ ← lmS1Mem (lmEndCall st)
  pure (.okScalar v)

/-- Case `51` (**UNIQUE TREE BORROWS MODE-SENSITIVE CONTRAST**, 100% fixture-driven): reads
`Guarded`'s initial value (`77`) off `s1Case51Mir` and the write payload (`88`) off the resolved
`s1Case51Callee` from `s1CaseFixture? 51`, copies the sibling `*mut Guarded` through real
`lmS1LoadPtr`/`lmS1StorePtr`, and writes `writeVal` through it (`lmStore` → vendored
`MachineMemoryHooks.beforeMemoryWrite`). Succeeds (`88`) in `tb = false` (`basic`) and faults
with Tree Borrows UB (`ProtectedDisabled .Frozen`) in `tb = true` (`treeBorrows`)! -/
def lmS1Case51ProtectedWrite (tb : Bool) : LmS1M LmS1Obs := do
  let (body, callees) ← match s1CaseFixture? 51 with
    | some p => pure p
    | none => .error (.harness "missing Case 51 fixture")
  let initVal ← match s1FixGuardedInitVal body with
    | some v => pure v
    | none => .error (.harness "missing Case 51 Guarded init value")
  let callee ← match s1FixFirstCalleeBody body callees with
    | some c => pure c
    | none => .error (.harness "unresolved Case 51 callee")
  let writeVal ← match s1FixDerefField0Write callee with
    | some v => pure v
    | none => .error (.harness "missing Case 51 write payload")
  let (gPtr, st) ← lmS1Mem (lmAllocate (lmInit tb) 4 4)
  let st ← lmS1Mem (lmStore st gPtr 4 initVal)
  let (pSlot, st) ← lmS1Mem (lmAllocate st 8 8)
  let (copySlot, st) ← lmS1Mem (lmAllocate st 8 8)
  let st ← lmS1Mem (lmS1StorePtr st pSlot gPtr)
  let (_, st) ← lmS1Mem (lmRetag st gPtr .reference lmFrozenFacts .Shared .FnEntry true)
  let (pCopied, st) ← lmS1Mem (lmS1LoadPtr st pSlot)
  let st ← lmS1Mem (lmS1StorePtr st copySlot pCopied)
  let (pWrite, st) ← lmS1Mem (lmS1LoadPtr st copySlot)
  let st ← lmS1Mem (lmStore st pWrite 4 writeVal)
  let (v, st) ← lmS1Mem (lmLoad st pWrite 4)
  let _ ← lmS1Mem (lmEndCall st)
  pure (.okScalar v)

/-- Case `52` (`TerminatorKind.drop` on `*mut Guarded` local, 100% fixture-driven): reads `Guarded`'s
initial value (`77`) off `s1Case52Mir`, verifies block `0` terminates with `.drop`, checks
`needs_drop::<*mut Guarded>() = false`, de-initializes ONLY `slot2` via vendored
`Allocation.writeUninit`, verifies reading `slot2` now fails as uninit (non-vacuous drop!), and
verifies loading `slot3` (with provenance) and dereferencing it still observes `Guarded(77)`. -/
def lmS1Case52DropRawPtrLocal (tb : Bool) : LmS1M LmS1Obs := do
  let initVal ← match s1FixGuardedInitVal s1Case52Mir with
    | some v => pure v
    | none => .error (.harness "missing Case 52 Guarded init value")
  match s1Case52Mir.basicBlocks with
  | b :: _ =>
    match b.terminator.kind with
    | .drop _ _ _ => pure ()
    | _ => .error (.harness "Case 52 missing drop terminator")
  | [] => .error (.harness "Case 52 empty blocks")
  let nd ← (s1RunNeedsDrop s1LmTyRawMutGuarded).mapError .step
  if nd then .error (.harness "raw ptr unexpectedly needs_drop")
  let (gPtr, st) ← lmS1Mem (lmAllocate (lmInit tb) 4 4)
  let st ← lmS1Mem (lmStore st gPtr 4 initVal)
  -- Local slots holding `_2 : *mut Guarded` and `_3 : *const Guarded` with full provenance:
  let (slot2, st) ← lmS1Mem (lmAllocate st 8 8)
  let (slot3, st) ← lmS1Mem (lmAllocate st 8 8)
  let st ← lmS1Mem (lmS1StorePtr st slot2 gPtr)
  let st ← lmS1Mem (lmS1StorePtr st slot3 gPtr)
  -- Drop `_2` (`slot2`) via vendored `Allocation.writeUninit`:
  let (id, off, prov, alloc) ← lmS1Mem (lmAccessTarget st slot2 8)
  let range : AllocRange := ⟨off, Size.ofBytes 8⟩
  let st ← lmS1Mem (lmTreeAccess st true alloc slot2 id prov range)
  let st ← match st.mem.live.find? (fun e => e.1 == id) with
    | none => .error (.harness "dead raw-ptr slot")
    | some (_, entry) =>
      match Allocation.writeUninit range (Size.ofBytes 8) entry.allocation with
      | .error e _ => .error (.mem (.allocation e))
      | .ok () cleared =>
        match st.mem.setLiveAllocation id cleared with
        | .error e => .error (.mem (.access (.allocationLookup e)))
        | .ok mem => pure { st with mem := mem }
  -- Non-vacuity check (anti-masking): reading dropped `slot2` MUST fail specifically with
  -- vendored Miri's `AllocError.invalidUninitBytes` at range `{ start := 0, size := 8 }`!
  match lmS1LoadPtr st slot2 with
  | .error (.allocation (.invalidUninitBytes (some ⟨⟨⟨0⟩, ⟨8⟩⟩, _⟩))) => pure ()
  | _ => .error (.harness "dropped raw-ptr slot did not fail with invalidUninitBytes")
  -- Earlier `*const Guarded` copy in `slot3` still loads with provenance and reads `Guarded(77)`:
  let (savedPtr, st) ← lmS1Mem (lmS1LoadPtr st slot3)
  let (v, _) ← lmS1Mem (lmLoad st savedPtr 4)
  pure (.okScalar v)

/-- Non-vacuity companion (100% fixture-driven): verifies `needs_drop::<Guarded>() = true` via
vendored `Intrinsics.eval`, reads `Guarded`'s initial value (`77`) off `s1GuardedDropDirectMir`,
resolves `s1GuardedDrop`, reads its drop sentinel (`999`), and executes the mutation `77 → 999`. -/
def lmS1GuardedDropCompanion (tb : Bool) : LmS1M LmS1Obs := do
  let initVal ← match s1FixGuardedInitVal s1GuardedDropDirectMir with
    | some v => pure v
    | none => .error (.harness "missing GuardedDropDirect init value")
  let dropCallee ← match s1FixFirstCalleeBody s1GuardedDropDirectMir [s1GuardedDrop] with
    | some c => pure c
    | none => .error (.harness "unresolved Guarded::drop callee")
  let dropVal ← match s1FixDerefField0Write dropCallee with
    | some v => pure v
    | none => .error (.harness "missing Guarded::drop sentinel")
  let nd ← (s1RunNeedsDrop s1LmTyGuarded).mapError .step
  if !nd then .error (.harness "Guarded unexpectedly !needs_drop")
  let (gPtr, st) ← lmS1Mem (lmAllocate (lmInit tb) 4 4)
  let st ← lmS1Mem (lmStore st gPtr 4 initVal)
  let (r, st) ← lmS1Mem (lmRetag st gPtr .reference lmFrozenFacts .Mutable .FnEntry true)
  let st ← lmS1Mem (lmStore st r 4 dropVal)
  let st ← lmS1Mem (lmEndCall st)
  let (v, _) ← lmS1Mem (lmLoad st gPtr 4)
  pure (.okScalar v)

/-- Live `[u32; 4]` allocation populated directly from the shared fixture's array elements. -/
def lmS1Array4 (tb : Bool) (v0 v1 v2 v3 : Nat) : LmS1M (Pointer (Option Provenance) × LmState) := do
  let (p, st) ← lmS1Mem (lmAllocate (lmInit tb) 16 4)
  let st ← lmS1Mem (lmStore st p 4 v0)
  let q1 ← lmS1Off p 4
  let st ← lmS1Mem (lmStore st q1 4 v1)
  let q2 ← lmS1Off p 8
  let st ← lmS1Mem (lmStore st q2 4 v2)
  let q3 ← lmS1Off p 12
  let st ← lmS1Mem (lmStore st q3 4 v3)
  pure (p, st)

/-- Validate a safe slice data pointer through vendored `Validity.checkScalar` (`pointerLayoutData true`),
`ValidityMachine.checkPointerAccess`, and `ValidityMachine.checkPointerAlign`. -/
def lmS1CheckSafeSlicePtr (st : LmState) (p : Pointer (Option Provenance)) (totalBytes : Nat) :
    LmS1M Unit := do
  let s ← (Scalar.fromMaybePointer lmLayout p).mapError (fun e => .mem (.scalar e))
  let lay ← match (pointerLayoutData true).backendRepr with
    | .Scalar (.Initialized (validRange := vr) ..) => pure ⟨Size.ofBytes 8, vr⟩
    | _ => .error (.harness "pointer layout")
  match Validity.checkScalar (MachineError := Unit) (HookState := Unit) lay s
      (fun _ st => .error () st) () with
  | .error e _ => .error (.validity e)
  | .ok () _ =>
    (lmOcValChecks st p totalBytes ⟨2⟩).mapError .step

/-- Projection context for `[u32]` slice indexing (`OpTy.len` and `Projection.projectIndex`). -/
def lmS1SliceProjCx (st : LmState) : ProjectionCx Provenance where
  target := lmLayout
  maxSizeOfVal := lmWdMaxSize
  isSliceOrStr := fun ty => .ok (ty == s1LmTySliceU32 || ty == s1LmTyStr)
  field := fun l i => (s1DynField l i).mapError .machineError
  variant := fun _ _ => .error (.invariant "unused")
  dynamicAlign := fun _ _ => .error (.invariant "unused")
  packedAlign := fun _ => .ok none
  immediateOffset := projectionImmediateOffset (fun _ _ => .ok ())
  memoryOffset := projectionMemoryOffset lmPtrArith lmResolvePure st.mem.getAllocInfo
  subsliceLayout := fun _ _ => .error (.invariant "unused")
  layoutOf := fun _ => .error (.invariant "unused")
  deref := fun _ => .error (.invariant "unused")
  localIndex := fun _ => .error (.invariant "unused")

/-- Cases `53..59` (100% fixture-driven): reads array elements, slice length, index, write
payload, null address, and misalignment byte offset directly off `s1CaseFixture? k`, then runs
vendored `Intrinsics.eval "size_of_val"/"align_of_val"`, `Validity.checkScalar`,
`ValidityMachine.{checkPointerAccess, checkPointerAlign}`, `OpTy.len`, and `projectIndex`. -/
def lmS1SliceCase (tb : Bool) (k : Nat) : LmS1M LmS1Obs := do
  let (body, _) ← match s1CaseFixture? k with
    | some p => pure p
    | none => .error (.harness "missing slice fixture")
  let lenVal ← match s1FixSliceLen body with
    | some v => pure v
    | none => .error (.harness "missing slice len in fixture")
  match k with
  | 53 =>
    let (v0, v1, v2, v3) ← match s1FixArray4Elems body with
      | some t => pure t
      | none => .error (.harness "missing Case 53 array")
    let idxVal ← match s1FixSliceIndex body with
      | some v => pure v
      | none => .error (.harness "missing Case 53 index")
    let (p, st) ← lmS1Array4 tb v0 v1 v2 v3
    let sz ← (s1RunWideSizeAlign "size_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    let al ← (s1RunWideSizeAlign "align_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    lmS1CheckSafeSlicePtr st p sz
    let m ← (Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 lenVal) (Size.ofBytes 8)).mapError
      (fun e => .mem (.scalar e))
    let base : OpTy Provenance := ⟨.indirect ⟨p, .metadata m, none⟩, s1LmLaySliceU32⟩
    let l ← (base.len (lmS1SliceProjCx st)).mapError .proj
    let elem ← (projectIndex (lmS1SliceProjCx st) base (UInt64.ofNat idxVal)).mapError .proj
    match elem.op with
    | .indirect pl =>
      let (v, _) ← lmS1Mem (lmLoad st pl.ptr 4)
      pure (.okSlice l.toNat sz al v)
    | .immediate _ => .error (.harness "immediate element")
  | 54 =>
    let (v0, v1, v2, v3) ← match s1FixArray4Elems body with
      | some t => pure t
      | none => .error (.harness "missing Case 54 array")
    let idxVal ← match s1FixSliceIndex body with
      | some v => pure v
      | none => .error (.harness "missing Case 54 index")
    let writeVal ← match s1FixSliceWriteVal body with
      | some v => pure v
      | none => .error (.harness "missing Case 54 write val")
    let (p, st) ← lmS1Array4 tb v0 v1 v2 v3
    let sz ← (s1RunWideSizeAlign "size_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    let al ← (s1RunWideSizeAlign "align_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    lmS1CheckSafeSlicePtr st p sz
    let (mp, st) ← lmS1Mem (lmRetag st p .reference lmFrozenFacts .Mutable .Default true)
    let m ← (Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 lenVal) (Size.ofBytes 8)).mapError
      (fun e => .mem (.scalar e))
    let base : OpTy Provenance := ⟨.indirect ⟨mp, .metadata m, none⟩, s1LmLaySliceU32⟩
    let l ← (base.len (lmS1SliceProjCx st)).mapError .proj
    let elem ← (projectIndex (lmS1SliceProjCx st) base (UInt64.ofNat idxVal)).mapError .proj
    match elem.op with
    | .indirect pl =>
      let st ← lmS1Mem (lmStore st pl.ptr 4 writeVal)
      let (v, _) ← lmS1Mem (lmLoad st pl.ptr 4)
      pure (.okSlice l.toNat sz al v)
    | .immediate _ => .error (.harness "immediate element")
  | 55 =>
    let (v0, v1, v2, v3) ← match s1FixArray4Elems body with
      | some t => pure t
      | none => .error (.harness "missing Case 55 array")
    let (p, st) ← lmS1Array4 tb v0 v1 v2 v3
    let sz ← (s1RunWideSizeAlign "size_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    let al ← (s1RunWideSizeAlign "align_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    lmS1CheckSafeSlicePtr st p sz
    let m ← (Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 lenVal) (Size.ofBytes 8)).mapError
      (fun e => .mem (.scalar e))
    let base : OpTy Provenance := ⟨.indirect ⟨p, .metadata m, none⟩, s1LmLaySliceU32⟩
    let l ← (base.len (lmS1SliceProjCx st)).mapError .proj
    pure (.okSlice l.toNat sz al 0)
  | 56 =>
    -- Null data pointer (`addr = 0` from `s1Case56Mir`) even with `len = 0` -> UB via `Validity.checkScalar`
    let nullAddr ← match s1FixLocalConstBits body 1 with
      | some v => pure v
      | none => .error (.harness "missing Case 56 null addr")
    let sz ← (s1RunWideSizeAlign "size_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    lmS1CheckSafeSlicePtr (lmInit tb) ⟨Size.ofBytes (UInt64.ofNat nullAddr), none⟩ sz
    pure (.okScalar 0)
  | 57 =>
    -- Misaligned `base + off` (`off = 2` from `s1Case57Mir`, `len = 1`) -> UB via `checkPointerAlign`
    let initU64 ← match s1FixLocalConstBits body 1 with
      | some v => pure v
      | none => .error (.harness "missing Case 57 u64 init")
    let offBytes ← match s1FixPtrOffsetVal body with
      | some v => pure v
      | none => .error (.harness "missing Case 57 offset")
    let (p, st) ← lmS1Mem (lmAllocate (lmInit tb) 8 8)
    let st ← lmS1Mem (lmStore st p 8 initU64)
    let sz ← (s1RunWideSizeAlign "size_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    let q := lmOcAddr p offBytes
    lmS1CheckSafeSlicePtr st q sz
    pure (.okScalar 0)
  | 58 =>
    -- OOB index `slice[idx]` (`idx = 3`, `len = 3` from `s1Case58Mir`) -> UB via `projectIndex`
    let (v0, v1, v2, v3) ← match s1FixArray4Elems body with
      | some t => pure t
      | none => .error (.harness "missing Case 58 array")
    let idxVal ← match s1FixSliceIndex body with
      | some v => pure v
      | none => .error (.harness "missing Case 58 index")
    let (p, st) ← lmS1Array4 tb v0 v1 v2 v3
    let sz ← (s1RunWideSizeAlign "size_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    lmS1CheckSafeSlicePtr st p sz
    let m ← (Scalar.fromUInt (Prov := Provenance) (BitVec.ofNat 128 lenVal) (Size.ofBytes 8)).mapError
      (fun e => .mem (.scalar e))
    let base : OpTy Provenance := ⟨.indirect ⟨p, .metadata m, none⟩, s1LmLaySliceU32⟩
    let elem ← (projectIndex (lmS1SliceProjCx st) base (UInt64.ofNat idxVal)).mapError .proj
    match elem.op with
    | .indirect pl =>
      let (v, _) ← lmS1Mem (lmLoad st pl.ptr 4)
      pure (.okScalar v)
    | .immediate _ => .error (.harness "immediate element")
  | 59 =>
    -- Overflowing `len = 2^61` (read off `s1Case59Mir`) -> UB via `Intrinsics.eval "size_of_val"`
    let sz ← (s1RunWideSizeAlign "size_of_val" s1LmTyPtrSliceU32 lenVal).mapError .step
    pure (.okScalar sz)
  | _ => .error (.harness "non-slice case index")

/-! ### The 60-case Real LeanMiri Observer (`lmS1Observe`) -/

/-- The LeanMiri run of case `idx` (`none` for `idx ≥ 60`). Every case executes unmodified
vendored `Miri.*` definitions directly. -/
def lmS1Case (tb : Bool) : Nat → Option LmS1Obs
  -- D1 (0..23): all 10 modular & UB-checked arithmetic/shift ops via `Intrinsics.arithmetic`,
  -- reading path, generic args, and operand bits off the SHARED fixtures (`s1RunFixArith`)
  | 0 => some (s1RunArithPair (s1RunFixArith s1Case0Mir 0) (s1RunFixArith s1Case0Mir 1))
  | 1 => some (s1RunArithPair (s1RunFixArith s1Case1Mir 0) (s1RunFixArith s1Case1Mir 1))
  | 2 => some (s1RunArithPair (s1RunFixArith s1Case2Mir 0) (s1RunFixArith s1Case2Mir 1))
  | 3 => some (s1RunArithPair (s1RunFixArith s1Case3Mir 0) (s1RunFixArith s1Case3Mir 1))
  | 4 => some (s1ObsOfStepNat (s1RunFixArith s1Case4Mir 0))
  | 5 => some (s1ObsOfStepNat (s1RunFixArith s1Case5Mir 0))
  | 6 => some (s1RunArithPair (s1RunFixArith s1Case6Mir 0) (s1RunFixArith s1Case6Mir 1))
  | 7 => some (s1ObsOfStepNat (s1RunFixArith s1Case7Mir 0))
  | 8 => some (s1ObsOfStepNat (s1RunFixArith s1Case8Mir 0))
  | 9 => some (s1RunArithPair (s1RunFixArith s1Case9Mir 0) (s1RunFixArith s1Case9Mir 1))
  | 10 => some (s1ObsOfStepNat (s1RunFixArith s1Case10Mir 0))
  | 11 => some (s1ObsOfStepNat (s1RunFixArith s1Case11Mir 0))
  | 12 => some (s1RunArithPair (s1RunFixArith s1Case12Mir 0) (s1RunFixArith s1Case12Mir 1))
  | 13 => some (s1ObsOfStepNat (s1RunFixArith s1Case13Mir 0))
  | 14 => some (s1ObsOfStepNat (s1RunFixArith s1Case14Mir 0))
  | 15 => some (s1RunArithPair (s1RunFixArith s1Case15Mir 0) (s1RunFixArith s1Case15Mir 1))
  | 16 => some (s1ObsOfStepNat (s1RunFixArith s1Case16Mir 0))
  | 17 => some (s1ObsOfStepNat (s1RunFixArith s1Case17Mir 0))
  | 18 => some (s1RunArithPair (s1RunFixArith s1Case18Mir 0) (s1RunFixArith s1Case18Mir 1))
  | 19 => some (s1ObsOfStepNat (s1RunFixArith s1Case19Mir 0))
  | 20 => some (s1ObsOfStepNat (s1RunFixArith s1Case20Mir 0))
  | 21 => some (s1RunArithPair (s1RunFixArith s1Case21Mir 0) (s1RunFixArith s1Case21Mir 1))
  | 22 => some (s1ObsOfStepNat (s1RunFixArith s1Case22Mir 0))
  | 23 => some (s1ObsOfStepNat (s1RunFixArith s1Case23Mir 0))
  -- D2 (24..30): `three_way_compare` & `rust#164472`
  | 24 => some (s1RunArithPair (s1RunFixArith s1Case24Mir 0) (s1RunFixArith s1Case24Mir 1))
  | 25 => some (s1RunArithPair (s1RunFixArith s1Case25Mir 0) (s1RunFixArith s1Case25Mir 1))
  | 26 => some (s1RunArithPair (s1RunFixArith s1Case26Mir 0) (s1RunFixArith s1Case26Mir 1))
  | 27 => some (s1RunArithPair (s1RunFixArith s1Case27Mir 0) (s1RunFixArith s1Case27Mir 1))
  | 28 => some (s1RunArithPair (s1RunFixArith s1Case28Mir 0) (s1RunFixArith s1Case28Mir 1))
  | 29 => some (lmS1Run (lmS1Case29StatefulOrd tb))
  | 30 => some (s1RunFixArityCheck s1Case30Mir #[s1LmLayU32, s1LmLayU32] s1LmLayOrdering)
  -- D3 (31..48): `ub_checks`, `const_eval_select`, `size_of_val`, `align_of_val` (all fixture-driven)
  | 31 => some (s1RunFixUbChecks s1Case31Mir)
  | 32 => some (s1RunFixArityCheck s1Case32Mir #[] s1LmLayBool)
  | 33 => some s1RunCase33
  | 34 => some (s1ObsOfStepNat (s1RunFixSelectIntrinsic s1Case34Mir))
  | 35 => some s1RunCase35
  | 36 => some (s1StepObs 4 (ocRunStep s1Case36RtStepMir s1U32Ty))
  | 37 => some (s1RunArithPair (s1RunFixSizeAlign s1Case37Mir 0) (s1RunFixSizeAlign s1Case37Mir 1))
  | 38 => some (s1RunArithPair (s1RunFixSizeAlign s1Case38Mir 0) (s1RunFixSizeAlign s1Case38Mir 1))
  | 39 => some (s1RunArithPair (s1RunFixSizeAlign s1Case39Mir 0) (s1RunFixSizeAlign s1Case39Mir 1))
  | 40 => some (s1ObsOfStepNat (s1RunFixSizeAlign s1Case40Mir 0))
  | 41 => some (s1ObsOfStepNat (s1RunFixSizeAlign s1Case41Mir 0))
  | 42 => some (s1ObsOfStepNat (s1RunFixSizeAlign s1Case42Mir 0))
  | 43 => some (s1RunArithPair (s1RunFixSizeAlign s1Case43Mir 0) (s1RunFixSizeAlign s1Case43Mir 1))
  | 44 => some (s1RunArithPair (s1RunFixSizeAlign s1Case44Mir 0) (s1RunFixSizeAlign s1Case44Mir 1))
  | 45 => some (s1RunArithPair (s1RunFixSizeAlign s1Case45Mir 0) (s1RunFixSizeAlign s1Case45Mir 1))
  | 46 => some (s1ObsOfStepNat (s1RunFixSizeAlign s1Case46Mir 0))
  | 47 => some (s1ObsOfStepNat (s1RunFixSizeAlign s1Case47Mir 0))
  | 48 => some (s1ObsOfStepNat (s1RunFixSizeAlign s1Case48Mir 0))
  -- D4 (49..59): `verus#3633` & `slice::from_raw_parts(_mut)`
  | 49 => some (lmS1Run (lmS1Case49RawPtrCopy tb))
  | 50 => some (lmS1Run (lmS1Case50ProtectedCopy tb))
  | 51 => some (lmS1Run (lmS1Case51ProtectedWrite tb))
  | 52 => some (lmS1Run (lmS1Case52DropRawPtrLocal tb))
  | 53 => some (lmS1Run (lmS1SliceCase tb 53))
  | 54 => some (lmS1Run (lmS1SliceCase tb 54))
  | 55 => some (lmS1Run (lmS1SliceCase tb 55))
  | 56 => some (lmS1Run (lmS1SliceCase tb 56))
  | 57 => some (lmS1Run (lmS1SliceCase tb 57))
  | 58 => some (lmS1Run (lmS1SliceCase tb 58))
  | 59 => some (lmS1Run (lmS1SliceCase tb 59))
  | _ => none

/-- **Real LeanMiri observer** (fail-closed `.unsupported` for `idx ≥ 60`). -/
def lmS1Observe (tb : Bool) (idx : Nat) : LmS1Obs :=
  match lmS1Case tb idx with
  | some o => o
  | none => .unsupported

end Harness

/-! ### Evaluable twins (while-loop and `KeyedArray` unrolling of vendored memory, TB & `Step.step`) -/

section Twins
open Miri.ABI Miri.Memory
open LeanMiriSpec.HeapAllocAndWidePtrLM LeanMiriSpec.Correspondence
open LeanMiriSpec.WideDstAndMaybeUninitLM
open LeanMiriSpec.OpaqueCastAndFnEntryProtectorLM

/-- Construct a singleton `ProvenanceMap` (`#[(offset, prov)], none`) directly via `constructor`,
avoiding `Array.qsort` and well-founded `sortedKeys` during kernel reduction while remaining
definitionally equal to the RHS of vendored `ProvenanceMap.insertPtr_new`. -/
private def s1MkSingletonProv {Prov : Type} (offset : Size) (prov : Prov) :
    ProvenanceMap Prov := by
  constructor
  · exact #[(offset, prov)]
  · exact none

/-- Kernel-reducible twin of vendored `Miri.Memory.ProvenanceMap.insertPtr`: on an empty
`ProvenanceMap` (every fresh raw-pointer stack slot in Cases `49`–`52`), avoids `Array.qsort`'s
well-founded recursion while matching `ProvenanceMap.insertPtr` identically on ALL maps
(`s1InsertPtrU.eq_src` via vendored `ProvenanceMap.insertPtr_new`). -/
def s1InsertPtrU {Prov : Type} (offset : Size) (prov : Prov) (pointerSize : Size)
    (m : ProvenanceMap Prov) : EStateM.Result ProvenanceMapError (ProvenanceMap Prov) Unit :=
  if m.ptrs.isEmpty && m.byteFragments.isNone && pointerSize.bytes != 0 then
    match (allocRange offset pointerSize).endExclusive with
    | .ok _ => .ok () (s1MkSingletonProv offset prov)
    | .error _ => ProvenanceMap.insertPtr offset prov pointerSize m
  else
    ProvenanceMap.insertPtr offset prov pointerSize m

theorem s1InsertPtrU.eq_src :
    @Miri.Memory.ProvenanceMap.insertPtr = @s1InsertPtrU := by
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
        unfold s1InsertPtrU
        simp [hP]
      | true =>
        have hNe : pointerSize.bytes ≠ 0 := bne_iff_ne.mp hP
        cases hEnd : (allocRange offset pointerSize).endExclusive with
        | error _ =>
          unfold s1InsertPtrU
          simp [hP, hEnd]
        | ok finish =>
          change ProvenanceMap.insertPtr offset prov pointerSize ProvenanceMap.new = _
          have hNew := ProvenanceMap.insertPtr_new (P := Prov) offset pointerSize finish prov hNe hEnd
          unfold s1InsertPtrU
          simp only [Array.isEmpty, Array.size, List.length_nil, decide_true,
            Option.isNone_none, hP, Bool.true_and, ↓reduceIte, hEnd]
          exact hNew

unroll_loops s1WriteScalarU := Miri.Memory.Allocation.writeScalar fuel 0 with s1InsertPtrU
unroll_loops lmS1StorePtrU := lmS1StorePtr fuel 0 with lmAccessTargetU, lmTreeAccessU, s1WriteScalarU
unroll_loops lmS1LoadPtrU := lmS1LoadPtr fuel 0 with lmAccessTargetU, lmTreeAccessU
unroll_loops s1RunStatefulOrdStepU := s1RunStatefulOrdStep fuel 0 with ocStepHooksU
unroll_loops lmS1Case29StatefulOrdU := lmS1Case29StatefulOrd fuel 0
  with lmAllocateU, lmStoreU, lmLoadU, lmRetagU, lmEndCallU, s1RunStatefulOrdStepU
unroll_loops lmS1Case49RawPtrCopyU := lmS1Case49RawPtrCopy fuel 0
  with lmAllocateU, lmStoreU, lmLoadU, lmS1StorePtrU, lmS1LoadPtrU
unroll_loops lmS1Case50ProtectedCopyU := lmS1Case50ProtectedCopy fuel 0
  with lmAllocateU, lmStoreU, lmRetagU, lmLoadU, lmEndCallU, lmS1StorePtrU, lmS1LoadPtrU
unroll_loops lmS1Case51ProtectedWriteU := lmS1Case51ProtectedWrite fuel 0
  with lmAllocateU, lmStoreU, lmRetagU, lmLoadU, lmEndCallU, lmS1StorePtrU, lmS1LoadPtrU
unroll_loops lmS1Case52DropRawPtrLocalU := lmS1Case52DropRawPtrLocal fuel 0
  with lmAllocateU, lmStoreU, lmAccessTargetU, lmTreeAccessU, lmLoadU, lmS1StorePtrU, lmS1LoadPtrU
unroll_loops lmS1GuardedDropCompanionU := lmS1GuardedDropCompanion fuel 0
  with lmAllocateU, lmStoreU, lmRetagU, lmEndCallU, lmLoadU
unroll_loops lmS1Array4U := lmS1Array4 fuel 0 with lmAllocateU, lmStoreU
unroll_loops lmS1CheckSafeSlicePtrU := lmS1CheckSafeSlicePtr fuel 0 with lmOcValChecksU
unroll_loops lmS1SliceProjCxU := lmS1SliceProjCx fuel 0 with getAllocInfoU
unroll_loops lmS1SliceCaseU := lmS1SliceCase fuel 0
  with lmS1Array4U, lmAllocateU, lmS1CheckSafeSlicePtrU, lmS1SliceProjCxU, lmRetagU, lmStoreU, lmLoadU
unroll_loops s1RunCase33U := s1RunCase33 fuel 0 with ocRunStepU
unroll_loops lmS1CaseU := lmS1Case fuel 0
  with lmS1Case29StatefulOrdU, s1RunCase33U, ocRunStepU,
       lmS1Case49RawPtrCopyU, lmS1Case50ProtectedCopyU, lmS1Case51ProtectedWriteU,
       lmS1Case52DropRawPtrLocalU, lmS1SliceCaseU
unroll_loops lmS1ObserveU := lmS1Observe fuel 0 with lmS1CaseU

end Twins

/-- Frozen expected LeanMiri table for `tb = false` (identical to Trusted on all 60 cases). -/
def lmS1ExpectedBasic : List LmS1Obs := lmS1TrustedExpectedBasic

/-- Frozen expected LeanMiri table for `tb = true` (identical to Trusted on all 60 cases;
only case `51` flips to `.ub`). -/
def lmS1ExpectedTb : List LmS1Obs := lmS1TrustedExpectedTb

private theorem list_map_range_add_lm {α : Type} (f : Nat → α) (m n : Nat) :
    (List.range (m + n)).map f =
      (List.range m).map f ++ (List.range n).map (fun k => f (m + k)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, ih, List.range_succ,
        List.map_append, List.append_assoc]
    rfl

private theorem lmS1Observe_chunk0_b :
    (List.range 20).map (lmS1Observe false) = lmS1ExpectedBasic.take 20 := by
  rw [lmS1ObserveU.eq_src]; decide +kernel

private theorem lmS1Observe_chunk1_b :
    (List.range 20).map (fun k => lmS1Observe false (20 + k)) = (lmS1ExpectedBasic.drop 20).take 20 := by
  rw [lmS1ObserveU.eq_src]; decide +kernel

private theorem lmS1Observe_chunk2_b :
    (List.range 20).map (fun k => lmS1Observe false (40 + k)) = lmS1ExpectedBasic.drop 40 := by
  rw [lmS1ObserveU.eq_src]; decide +kernel

private theorem lmS1Observe_chunk0_t :
    (List.range 20).map (lmS1Observe true) = lmS1ExpectedTb.take 20 := by
  rw [lmS1ObserveU.eq_src]; decide +kernel

private theorem lmS1Observe_chunk1_t :
    (List.range 20).map (fun k => lmS1Observe true (20 + k)) = (lmS1ExpectedTb.drop 20).take 20 := by
  rw [lmS1ObserveU.eq_src]; decide +kernel

private theorem lmS1Observe_chunk2_t :
    (List.range 20).map (fun k => lmS1Observe true (40 + k)) = lmS1ExpectedTb.drop 40 := by
  rw [lmS1ObserveU.eq_src]; decide +kernel

/-- **Kernel-checked 120-cell LeanMiri table** (`60` cases × `basic` / `treeBorrows`), every cell
executed by unmodified vendored `Miri.*` definitions and verified via `lmS1ObserveU.eq_src`. -/
theorem lmS1Observe_table :
    (List.range lmS1CaseCount).map (lmS1Observe false) = lmS1ExpectedBasic ∧
    (List.range lmS1CaseCount).map (lmS1Observe true) = lmS1ExpectedTb := by
  constructor
  · have h : (List.range 60).map (lmS1Observe false) =
        (List.range 20).map (lmS1Observe false) ++
        (List.range 20).map (fun k => lmS1Observe false (20 + k)) ++
        (List.range 20).map (fun k => lmS1Observe false (40 + k)) := by
      rw [show (60 : Nat) = 40 + 20 from rfl, list_map_range_add_lm,
          show (40 : Nat) = 20 + 20 from rfl, list_map_range_add_lm]
    unfold lmS1CaseCount
    rw [h, lmS1Observe_chunk0_b, lmS1Observe_chunk1_b, lmS1Observe_chunk2_b]
    rfl
  · have h : (List.range 60).map (lmS1Observe true) =
        (List.range 20).map (lmS1Observe true) ++
        (List.range 20).map (fun k => lmS1Observe true (20 + k)) ++
        (List.range 20).map (fun k => lmS1Observe true (40 + k)) := by
      rw [show (60 : Nat) = 40 + 20 from rfl, list_map_range_add_lm,
          show (40 : Nat) = 20 + 20 from rfl, list_map_range_add_lm]
    unfold lmS1CaseCount
    rw [h, lmS1Observe_chunk0_t, lmS1Observe_chunk1_t, lmS1Observe_chunk2_t]
    rfl

/-- Out-of-range cases are fail-closed `.unsupported` in both modes. -/
theorem lmS1Observe_out_of_range (tb : Bool) (idx : Nat) (h : lmS1CaseCount ≤ idx) :
    lmS1Observe tb idx = .unsupported := by
  unfold lmS1CaseCount at h
  have hNone : lmS1Case tb idx = none := by
    unfold lmS1Case
    split <;> first | rfl | omega
  unfold lmS1Observe
  rw [hNone]

/-- **Exact LeanMiri Tree Borrows mode-sensitivity `↔`** (ONLY case `51` flips). -/
theorem lmS1Observe_mode_sensitivity :
    ∀ idx, idx < lmS1CaseCount →
      (lmS1Observe false idx ≠ lmS1Observe true idx ↔ lmS1CaseModeSensitive idx = true) := by
  have hB := lmS1Observe_table.1
  have hT := lmS1Observe_table.2
  have hAll : ((List.range lmS1CaseCount).all fun idx =>
      decide ((lmS1ExpectedBasic[idx]? ≠ lmS1ExpectedTb[idx]?) ↔
        lmS1CaseModeSensitive idx = true)) = true := by decide
  intro idx hi
  have cellB : some (lmS1Observe false idx) = lmS1ExpectedBasic[idx]? := by
    have h' := congrArg (fun l => l[idx]?) hB
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have cellT : some (lmS1Observe true idx) = lmS1ExpectedTb[idx]? := by
    have h' := congrArg (fun l => l[idx]?) hT
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have hIff := of_decide_eq_true (List.all_eq_true.mp hAll idx (List.mem_range.mpr hi))
  rw [← cellB, ← cellT] at hIff
  simpa using hIff

/-- **Exact 120-cell + out-of-range LeanMiri ↔ Trusted agreement** (`∀ tb idx`). -/
theorem lmS1_trusted_agreement :
    ∀ (tb : Bool) (idx : Nat), lmS1Observe tb idx = lmS1TrustedObserve tb idx := by
  intro tb idx
  rcases Nat.lt_or_ge idx lmS1CaseCount with hi | hge
  · cases tb with
    | false =>
      have cM : some (lmS1Observe false idx) = lmS1ExpectedBasic[idx]? := by
        have h' := congrArg (fun l => l[idx]?) lmS1Observe_table.1
        simpa [List.getElem?_map, List.getElem?_range hi] using h'
      have cT : some (lmS1TrustedObserve false idx) = lmS1TrustedExpectedBasic[idx]? := by
        have h' := congrArg (fun l => l[idx]?) lmS1TrustedObserve_table.1
        simpa [List.getElem?_map, List.getElem?_range hi] using h'
      exact Option.some.inj (cM.trans cT.symm)
    | true =>
      have cM : some (lmS1Observe true idx) = lmS1ExpectedTb[idx]? := by
        have h' := congrArg (fun l => l[idx]?) lmS1Observe_table.2
        simpa [List.getElem?_map, List.getElem?_range hi] using h'
      have cT : some (lmS1TrustedObserve true idx) = lmS1TrustedExpectedTb[idx]? := by
        have h' := congrArg (fun l => l[idx]?) lmS1TrustedObserve_table.2
        simpa [List.getElem?_map, List.getElem?_range hi] using h'
      exact Option.some.inj (cM.trans cT.symm)
  · rw [lmS1Observe_out_of_range tb idx hge, lmS1TrustedObserve_out_of_range tb idx hge]

/-- **LeanMiri companion checks** (100% fixture-driven + `char` boundary parity with `mrS1_companions`):
1. Invalid `char` surrogate `0xD800` read off `s1Case30InvalidCharMir` (plus boundary codepoints
   `0xDFFF`, `0x110000`) rejected by vendored `Scalar.toChar` inside `Intrinsics.arithmetic .Cmp`,
   while valid upper-plane `char`s (`0xE000`, `0x10FFFF`) compare cleanly;
2. Nested `const_eval_select` ABI mismatch read off `s1Case35NestedSelectMir` (`u32` return) and
   rejected by vendored `Call.initStackFrame`;
3. `needs_drop::<*mut Guarded>() = false`, `needs_drop::<*const Guarded>() = false`,
   `needs_drop::<Guarded>() = true`, and `Guarded::drop` mutates `Guarded(77)` → `999` in both
   `basic` and `treeBorrows` modes. -/
theorem lmS1_companions :
    s1ObsOfStepNat (s1RunFixArith s1Case30InvalidCharMir 0) = .ub ∧
    s1RunArith .Cmp s1LmLayChar s1LmLayChar s1LmLayOrdering 0xE000 0x10FFFF = .ok 255 ∧
    s1RunArith .Cmp s1LmLayChar s1LmLayChar s1LmLayOrdering 0x10FFFF 0xE000 = .ok 1 ∧
    s1RunArith .Cmp s1LmLayChar s1LmLayChar s1LmLayOrdering 0xDFFF 0x41 =
      .error (.undefinedBehavior "57343 is not a Unicode scalar value") ∧
    s1RunArith .Cmp s1LmLayChar s1LmLayChar s1LmLayOrdering 0x110000 0x41 =
      .error (.undefinedBehavior "1114112 is not a Unicode scalar value") ∧
    s1RunFixNestedSelectArity s1Case35NestedSelectMir = .ub ∧
    s1RunNeedsDrop s1LmTyRawMutGuarded = .ok false ∧
    s1RunNeedsDrop s1LmTyRawConstGuarded = .ok false ∧
    s1RunNeedsDrop s1LmTyGuarded = .ok true ∧
    lmS1Run (lmS1GuardedDropCompanion false) = .okScalar 999 ∧
    lmS1Run (lmS1GuardedDropCompanion true) = .okScalar 999 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · rw [lmS1GuardedDropCompanionU.eq_src]; decide +kernel
  · rw [lmS1GuardedDropCompanionU.eq_src]; decide +kernel

/-- The `.unsupported` reason carried by a vendored Miri `StepError` result (`none` otherwise). -/
def s1UnsupportedReason? {α : Type} : Except Miri.Interpreter.StepError α → Option String
  | .error (Miri.Interpreter.StepError.unsupported m) => some m
  | _ => none

/-- **Honest-boundary reason locks** (anti-masking): the 5 `.unsupported` cells (`36`, `41`, `42`,
`47`, `48`) agree with Trusted only as `.unsupported`, so a harness/extraction failure would be
silently indistinguishable from a genuine boundary. This theorem pins the EXACT vendored failure:
1. case `36` really lowers `const_eval_select` to a direct call of the fixture's opaque runtime
   callee `s1::opaque_rt_fn(10u32, 32u32)`, and vendored `Step.step` fails closed with
   `CallLM4_2`'s non-`AnnealIntrinsic` call message (not a harness error);
2. cases `41`/`47` (`extern type`) reach vendored `Intrinsics.eval` → `DynamicLayout`'s
   `"extern type does not have known layout"`;
3. cases `42`/`48` (`dyn Trait`) reach vendored `DynamicLayout`'s `.dynamic` vtable query
   (`"dyn Trait vtable unlinked"`). -/
theorem lm_honest_unsupported_boundary_reasons :
    (s1Case33RtStepMir?.map (·.defPath)) = some "s1::case33_rt_selected" ∧
    s1Case36RtStepMir =
      s1Body "s1::case36_rt_selected" 0 [s1U32Ty]
        [s1Bb [] (.call (s1FnOp "s1::opaque_rt_fn") [s1ConstU32 10, s1ConstU32 32] (s1Loc 0)
            (some 1) .continue_),
         s1Bb [] .return_] ∧
    s1UnsupportedReason? (LeanMiriSpec.OpaqueCastAndFnEntryProtectorLM.ocRunStep
        s1Case36RtStepMir s1U32Ty) =
      some "call of a function other than an AnnealIntrinsic is outside Anneal's intrinsic fragment" ∧
    s1UnsupportedReason? (s1RunFixSizeAlign s1Case41Mir 0) =
      some "extern type does not have known layout" ∧
    s1UnsupportedReason? (s1RunFixSizeAlign s1Case47Mir 0) =
      some "extern type does not have known layout" ∧
    s1UnsupportedReason? (s1RunFixSizeAlign s1Case42Mir 0) = some "dyn Trait vtable unlinked" ∧
    s1UnsupportedReason? (s1RunFixSizeAlign s1Case48Mir 0) = some "dyn Trait vtable unlinked" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · kernel_rfl
  · kernel_rfl
  · rw [LeanMiriSpec.OpaqueCastAndFnEntryProtectorLM.ocRunStepU.eq_src]; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **Anti-masking LeanMiri UB reason locks**: locks the EXACT typed vendored Miri error value for
EVERY SINGLE UB cell in the 60-case matrix (`4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23,
30, 32, 35, 40, 46, 51 [treeBorrows], 56, 57, 58, 59` — all 24/24 UB cells!) plus BOTH UB
companions (`s1Case30InvalidCharMir`, `s1Case35NestedSelectMir`), proving no UB verdict can be
silently masked by an unrelated error! -/
theorem lm_ub_failure_reason_locks :
    s1RunFixArith s1Case4Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.arithmeticOverflow .AddUnchecked))) ∧
    s1RunFixArith s1Case5Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.arithmeticOverflow .AddUnchecked))) ∧
    s1RunFixArith s1Case7Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.arithmeticOverflow .SubUnchecked))) ∧
    s1RunFixArith s1Case8Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.arithmeticOverflow .SubUnchecked))) ∧
    s1RunFixArith s1Case10Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.arithmeticOverflow .MulUnchecked))) ∧
    s1RunFixArith s1Case11Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.arithmeticOverflow .MulUnchecked))) ∧
    s1RunFixArith s1Case13Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior .divisionByZero)) ∧
    s1RunFixArith s1Case14Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior .divisionOverflow)) ∧
    s1RunFixArith s1Case16Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior .remainderByZero)) ∧
    s1RunFixArith s1Case17Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior .remainderOverflow)) ∧
    s1RunFixArith s1Case19Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.shiftOverflow .ShlUnchecked 8 false))) ∧
    s1RunFixArith s1Case20Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.shiftOverflow .ShlUnchecked (-1) true))) ∧
    s1RunFixArith s1Case22Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.shiftOverflow .ShrUnchecked 8 false))) ∧
    s1RunFixArith s1Case23Mir 0 =
      .error (Miri.Interpreter.ScalarOps.integerError (.undefinedBehavior (.shiftOverflow .ShrUnchecked (-1) true))) ∧
    s1RunFixArityRaw s1Case30Mir #[s1LmLayU32, s1LmLayU32] s1LmLayOrdering =
      .error (.undefinedBehavior "calling a function with fewer arguments than it requires") ∧
    s1RunFixArith s1Case30InvalidCharMir 0 =
      .error (.undefinedBehavior "55296 is not a Unicode scalar value") ∧
    s1RunFixArityRaw s1Case32Mir #[] s1LmLayBool =
      .error (.undefinedBehavior "calling a function with more arguments than it expected") ∧
    s1RunCase35Raw =
      .error (.undefinedBehavior "calling a function with fewer arguments than it requires") ∧
    s1RunFixNestedSelectArityRaw s1Case35NestedSelectMir =
      .error (.undefinedBehavior "AbiMismatchArgument 0") ∧
    s1RunFixSizeAlign s1Case40Mir 0 =
      .error (.undefinedBehavior "InvalidMeta(SliceTooBig)") ∧
    s1RunFixSizeAlign s1Case46Mir 0 =
      .error (.undefinedBehavior "InvalidMeta(SliceTooBig)") ∧
    lmS1Case51ProtectedWrite true =
      .error (.mem (.treeAccess (.AccessFailure { start := 0, stop := 4 }
        (.TransitionError 1 (.ProtectedDisabled .Frozen))))) ∧
    lmS1SliceCase false 56 =
      .error (.validity (.failure (.invalidScalarBits 0#128
        { size := Miri.ABI.Size.ofBytes 8,
          validRange := ⟨1#128, 0xffffffffffffffff#128⟩ }))) ∧
    lmS1SliceCase false 57 =
      .error (.step (.undefinedBehavior
        s!"validity pointer access: {repr (Miri.Memory.AccessError.alignmentCheckFailed ⟨⟨1⟩, ⟨2⟩⟩)}")) ∧
    lmS1SliceCase false 58 =
      .error (.proj (.bounds 3 3)) ∧
    lmS1SliceCase false 59 =
      .error (.step (.undefinedBehavior "InvalidMeta(SliceTooBig)")) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [lmS1Case51ProtectedWriteU.eq_src]; kernel_rfl
  · rw [lmS1SliceCaseU.eq_src]; kernel_rfl
  · rw [lmS1SliceCaseU.eq_src]; kernel_rfl
  · rw [lmS1SliceCaseU.eq_src]; kernel_rfl
  · rw [lmS1SliceCaseU.eq_src]; kernel_rfl

/-- **LeanMiri slice UB-reason mode invariance**: the `treeBorrows` runs of the 4 slice UB cells
(`56` null, `57` misaligned, `58` OOB, `59` `isize::MAX` overflow) fail with the IDENTICAL typed
vendored error value as the `basic` runs locked in `lm_ub_failure_reason_locks` (no Tree Borrows access
fault can mask them). The arithmetic / arity / layout UB cells are mode-independent by construction
(their harness takes no `tb` argument). -/
theorem lm_slice_ub_reason_mode_invariance :
    lmS1SliceCase true 56 =
      .error (.validity (.failure (.invalidScalarBits 0#128
        { size := Miri.ABI.Size.ofBytes 8,
          validRange := ⟨1#128, 0xffffffffffffffff#128⟩ }))) ∧
    lmS1SliceCase true 57 =
      .error (.step (.undefinedBehavior
        s!"validity pointer access: {repr (Miri.Memory.AccessError.alignmentCheckFailed ⟨⟨1⟩, ⟨2⟩⟩)}")) ∧
    lmS1SliceCase true 58 =
      .error (.proj (.bounds 3 3)) ∧
    lmS1SliceCase true 59 =
      .error (.step (.undefinedBehavior "InvalidMeta(SliceTooBig)")) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [lmS1SliceCaseU.eq_src]; kernel_rfl)

/-! ## §3. Universal Symbolic Correspondence Theorems & Exhaustive 15/15 `Stage1ExtraIntrinsic` Pin -/

section UniversalLaws

open Trusted.Rustc.V2026_06_01 Trusted.Rustc.V2026_06_01.MirAst Trusted.Rustc.V2026_06_01.MirSemantics
open Miri.ABI Miri.Memory Miri.Interpreter Miri.TreeBorrows
open LeanMiriSpec.HeapAllocAndWidePtrLM LeanMiriSpec.WideDstAndMaybeUninitLM
open LeanMiriSpec.Correspondence

/-! ### `D1`: Universal Arithmetic & Shift Correspondence (All 10 Ops Across Arbitrary Widths) -/

private theorem trusted_wrapping_eq_evalScalarBinOp
    (sc₁ sc₂ : MirAst.ScalarInt) (hsz : sc₁.sizeBytes = sc₂.sizeBytes)
    (h1 : sc₁.sizeBytes ≠ 0) (h1c : sc₁.bits < scalarModulus sc₁.sizeBytes)
    (h2c : sc₂.bits < scalarModulus sc₂.sizeBytes) (isSigned : Bool) :
    (match evalWrappingAdd sc₁ sc₂ with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .add sc₁ sc₂ [] {} isSigned ∧
    (match evalWrappingSub sc₁ sc₂ with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .sub sc₁ sc₂ [] {} isSigned ∧
    (match evalWrappingMul sc₁ sc₂ with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .mul sc₁ sc₂ [] {} isSigned := by
  rcases sc₁ with ⟨x, sz⟩; rcases sc₂ with ⟨y, sz'⟩
  dsimp only at hsz h1 h1c h2c; subst hsz
  have hbeq0 : Nat.beq sz 0 = false := by rw [nat_beq_eq_decide, decide_eq_false h1]
  have hwx : wrapScalarBits x (scalarModulus sz) = x := by
    rw [wrapScalarBits_eq_mod]; exact Nat.mod_eq_of_lt h1c
  have hwy : wrapScalarBits y (scalarModulus sz) = y := by
    rw [wrapScalarBits_eq_mod]; exact Nat.mod_eq_of_lt h2c
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalWrappingAdd, evalScalarBinOp, hbeq0, Nat.beq_refl, Bool.not_true, Bool.or_self, hwx, hwy]
  · simp only [evalWrappingSub, evalScalarBinOp, hbeq0, Nat.beq_refl, Bool.not_true, Bool.or_self, hwx, hwy]
    cases Nat.ble y x <;> rfl
  · simp only [evalWrappingMul, evalScalarBinOp, hbeq0, Nat.beq_refl, Bool.not_true, Bool.or_self, hwx, hwy]

private theorem trusted_unchecked_hom_eq_evalScalarBinOp
    (sc₁ sc₂ : MirAst.ScalarInt) (hsz : sc₁.sizeBytes = sc₂.sizeBytes)
    (h1 : sc₁.sizeBytes ≠ 0) (h1c : sc₁.bits < scalarModulus sc₁.sizeBytes)
    (h2c : sc₂.bits < scalarModulus sc₂.sizeBytes) (isSigned : Bool) :
    (match evalUncheckedAdd sc₁ sc₂ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .addUnchecked sc₁ sc₂ [] {} isSigned ∧
    (match evalUncheckedSub sc₁ sc₂ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .subUnchecked sc₁ sc₂ [] {} isSigned ∧
    (match evalUncheckedMul sc₁ sc₂ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .mulUnchecked sc₁ sc₂ [] {} isSigned ∧
    (match evalUncheckedDiv sc₁ sc₂ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .div sc₁ sc₂ [] {} isSigned ∧
    (match evalUncheckedRem sc₁ sc₂ isSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .rem sc₁ sc₂ [] {} isSigned := by
  rcases sc₁ with ⟨x, sz⟩; rcases sc₂ with ⟨y, sz'⟩
  dsimp only at hsz h1 h1c h2c; subst hsz
  have hbeq0 : Nat.beq sz 0 = false := by rw [nat_beq_eq_decide, decide_eq_false h1]
  have hwx : wrapScalarBits x (scalarModulus sz) = x := by
    rw [wrapScalarBits_eq_mod]; exact Nat.mod_eq_of_lt h1c
  have hwy : wrapScalarBits y (scalarModulus sz) = y := by
    rw [wrapScalarBits_eq_mod]; exact Nat.mod_eq_of_lt h2c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [evalUncheckedAdd, evalScalarBinOp, hbeq0, Nat.beq_refl, Bool.not_true,
      Bool.or_self, hwx, hwy]
    cases isSigned with
    | false => dsimp only; cases Nat.ble (scalarModulus sz) (x.add y) <;> rfl
    | true => dsimp only; cases signedOverflowAdd x y sz <;> rfl
  · simp only [evalUncheckedSub, evalScalarBinOp, hbeq0, Nat.beq_refl, Bool.not_true,
      Bool.or_self, hwx, hwy]
    cases isSigned with
    | false =>
      dsimp only
      cases Nat.ble y x with
      | false => rfl
      | true => dsimp only; cases Nat.ble (scalarModulus sz) (x.sub y) <;> rfl
    | true => dsimp only; cases signedOverflowSub x y sz <;> rfl
  · simp only [evalUncheckedMul, evalScalarBinOp, hbeq0, Nat.beq_refl, Bool.not_true,
      Bool.or_self, hwx, hwy]
    cases isSigned with
    | false => dsimp only; cases Nat.ble (scalarModulus sz) (x.mul y) <;> rfl
    | true => dsimp only; cases signedOverflowMul x y sz <;> rfl
  · simp only [evalUncheckedDiv, evalScalarBinOp, evalSignedDiv, hbeq0, Nat.beq_refl,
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
  · simp only [evalUncheckedRem, evalScalarBinOp, evalSignedRem, hbeq0, Nat.beq_refl,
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

private theorem trusted_unchecked_shift_eq_evalScalarBinOp
    {sc₁ sc₂ : MirAst.ScalarInt}
    (hv₁ : ValidScalarBytes sc₁.sizeBytes) (hv₂ : ValidScalarBytes sc₂.sizeBytes)
    (h1c : sc₁.bits < scalarModulus sc₁.sizeBytes)
    (h2c : sc₂.bits < scalarModulus sc₂.sizeBytes)
    (lhsSigned rhsSigned : Bool) :
    (match evalUncheckedShl sc₁ sc₂ rhsSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .shlUnchecked sc₁ sc₂ [] {} lhsSigned ∧
    (match evalUncheckedShr sc₁ sc₂ lhsSigned rhsSigned with
      | some s => RvalueEvalResult.ok (.scalar s) [] {} | none => .ub) =
      evalScalarBinOp .shrUnchecked sc₁ sc₂ [] {} lhsSigned := by
  rcases sc₁ with ⟨x, sz₁⟩; rcases sc₂ with ⟨y, sz₂⟩
  dsimp only at hv₁ hv₂ h1c h2c
  have h1ne : sz₁ ≠ 0 := by rcases hv₁ with rfl | rfl | rfl | rfl | rfl <;> decide
  have h2ne : sz₂ ≠ 0 := by rcases hv₂ with rfl | rfl | rfl | rfl | rfl <;> decide
  have hbeq₁ : Nat.beq sz₁ 0 = false := by rw [nat_beq_eq_decide, decide_eq_false h1ne]
  have hbeq₂ : Nat.beq sz₂ 0 = false := by rw [nat_beq_eq_decide, decide_eq_false h2ne]
  have hwx : wrapScalarBits x (scalarModulus sz₁) = x := by
    rw [wrapScalarBits_eq_mod]; exact Nat.mod_eq_of_lt h1c
  have hwy : wrapScalarBits y (scalarModulus sz₂) = y := by
    rw [wrapScalarBits_eq_mod]; exact Nat.mod_eq_of_lt h2c
  have hNegImp : (rhsSigned && isSignedNegative y sz₂) = true → Nat.ble (sz₁ * 8) y = true := by
    intro h
    have hneg : isSignedNegative y sz₂ = true := (Bool.and_eq_true _ _ |>.mp h).2
    have hlt2 : y < 2 ^ (8 * sz₂) := by rw [← scalarModulus_eq_two_pow]; exact h2c
    have hsz1le : sz₁ * 8 ≤ 128 := by rcases hv₁ with rfl | rfl | rfl | rfl | rfl <;> decide
    have hge128 : 128 ≤ 2 ^ (8 * sz₂ - 1) := by rcases hv₂ with rfl | rfl | rfl | rfl | rfl <;> decide
    have hys : 2 ^ (8 * sz₂ - 1) ≤ y := by
      have h' : isSignedNegative y sz₂ = decide (2 ^ (8 * sz₂ - 1) ≤ y) := by
        simp only [isSignedNegative, hbeq₂, scalarModulus_eq_two_pow, wrapScalarBits_eq_mod,
          Nat.mod_eq_of_lt hlt2, nat_ble_eq_decide]
        have hdiv : (2 ^ (8 * sz₂)).div 2 = 2 ^ (8 * sz₂ - 1) := by
          rcases hv₂ with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hdiv]
      rw [h', decide_eq_true_eq] at hneg
      exact hneg
    rw [nat_ble_eq_decide, decide_eq_true_eq]; omega
  have hOr : ((rhsSigned && isSignedNegative y sz₂) || Nat.ble (sz₁ * 8) y) = Nat.ble (sz₁ * 8) y := by
    cases hb : rhsSigned && isSignedNegative y sz₂ with
    | false => simp
    | true => rw [hNegImp hb]; rfl
  refine ⟨?_, ?_⟩
  · simp only [evalUncheckedShl, evalScalarBinOp, hbeq₁, hbeq₂, Bool.or_self, hwx, hwy,
      Nat.mul_eq, hOr]
    cases Nat.ble (sz₁ * 8) y <;> rfl
  · simp only [evalUncheckedShr, evalScalarBinOp, hbeq₁, hbeq₂, Bool.or_self, hwx, hwy,
      Nat.mul_eq, hOr]
    cases Nat.ble (sz₁ * 8) y <;> rfl

/-- **Universal `D1` 10-op symbolic correspondence (Trusted ↔ vendored Miri `IntegerOps.binary`)**:
for ALL valid integer widths (`u8`..`u128`, `usize`, `i8`..`i128`, `isize`, including arbitrary
mixed-signedness shifts), ALL 10 modular & UB-checked arithmetic/shift intrinsics in Trusted
(`evalWrapping{Add,Sub,Mul}`, `evalUnchecked{Add,Sub,Mul,Div,Rem,Shl,Shr}`) agree in BOTH value
and UB with unmodified vendored `Miri.Interpreter.IntegerOps.binary`! -/
theorem lm_d1_all_10_ops_universal_correspondence
    {sc₁ sc₂ : MirAst.ScalarInt} {msc₁ msc₂ : Miri.Memory.ScalarInt}
    (hrel₁ : ScalarRel sc₁ msc₁) (hrel₂ : ScalarRel sc₂ msc₂)
    (kind₁ kind₂ : Miri.MIR.IntegerKind) :
    -- Homogeneous ops (1–8): `wrapping_{add,sub,mul}`, `unchecked_{add,sub,mul,div,rem}`
    (sc₁.sizeBytes = sc₂.sizeBytes →
      IntegerBinOpResultRel [] {}
        (match evalWrappingAdd sc₁ sc₂ with | some s => .ok (.scalar s) [] {} | none => .ub)
        (IntegerOps.binary .Add
          ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
          ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₁⟩⟩) ∧
      IntegerBinOpResultRel [] {}
        (match evalWrappingSub sc₁ sc₂ with | some s => .ok (.scalar s) [] {} | none => .ub)
        (IntegerOps.binary .Sub
          ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
          ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₁⟩⟩) ∧
      IntegerBinOpResultRel [] {}
        (match evalWrappingMul sc₁ sc₂ with | some s => .ok (.scalar s) [] {} | none => .ub)
        (IntegerOps.binary .Mul
          ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
          ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₁⟩⟩) ∧
      IntegerBinOpResultRel [] {}
        (match evalUncheckedAdd sc₁ sc₂ kind₁.signed with | some s => .ok (.scalar s) [] {} | none => .ub)
        (IntegerOps.binary .AddUnchecked
          ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
          ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₁⟩⟩) ∧
      IntegerBinOpResultRel [] {}
        (match evalUncheckedSub sc₁ sc₂ kind₁.signed with | some s => .ok (.scalar s) [] {} | none => .ub)
        (IntegerOps.binary .SubUnchecked
          ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
          ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₁⟩⟩) ∧
      IntegerBinOpResultRel [] {}
        (match evalUncheckedMul sc₁ sc₂ kind₁.signed with | some s => .ok (.scalar s) [] {} | none => .ub)
        (IntegerOps.binary .MulUnchecked
          ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
          ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₁⟩⟩) ∧
      IntegerBinOpResultRel [] {}
        (match evalUncheckedDiv sc₁ sc₂ kind₁.signed with | some s => .ok (.scalar s) [] {} | none => .ub)
        (IntegerOps.binary .Div
          ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
          ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₁⟩⟩) ∧
      IntegerBinOpResultRel [] {}
        (match evalUncheckedRem sc₁ sc₂ kind₁.signed with | some s => .ok (.scalar s) [] {} | none => .ub)
        (IntegerOps.binary .Rem
          ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
          ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₁⟩⟩)) ∧
    -- Mixed-signedness shift ops (9–10): `unchecked_shl`, `unchecked_shr`
    IntegerBinOpResultRel [] {}
      (match evalUncheckedShl sc₁ sc₂ kind₂.signed with | some s => .ok (.scalar s) [] {} | none => .ub)
      (IntegerOps.binary .ShlUnchecked
        ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
        ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₂⟩⟩) ∧
    IntegerBinOpResultRel [] {}
      (match evalUncheckedShr sc₁ sc₂ kind₁.signed kind₂.signed with | some s => .ok (.scalar s) [] {} | none => .ub)
      (IntegerOps.binary .ShrUnchecked
        ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind₁⟩⟩
        ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind₂⟩⟩) := by
  have h1ne : sc₁.sizeBytes ≠ 0 := by
    have := hrel₁.validBytes
    rcases this with h | h | h | h | h <;> rw [h] <;> decide
  have hSh := trusted_unchecked_shift_eq_evalScalarBinOp hrel₁.validBytes hrel₂.validBytes
    hrel₁.canonical hrel₂.canonical kind₁.signed kind₂.signed
  refine ⟨fun hsz => ?_, ?_, ?_⟩
  · have hW := trusted_wrapping_eq_evalScalarBinOp sc₁ sc₂ hsz h1ne hrel₁.canonical hrel₂.canonical kind₁.signed
    have hU := trusted_unchecked_hom_eq_evalScalarBinOp sc₁ sc₂ hsz h1ne hrel₁.canonical hrel₂.canonical kind₁.signed
    rw [hW.1, hW.2.1, hW.2.2, hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact evalBinOp_arithmetic_simulation (Or.inl rfl) rfl hrel₁ hrel₂ hsz kind₁ [] {}
    · exact evalBinOp_arithmetic_simulation (Or.inr (Or.inl rfl)) rfl hrel₁ hrel₂ hsz kind₁ [] {}
    · exact evalBinOp_arithmetic_simulation (Or.inr (Or.inr (Or.inl rfl))) rfl hrel₁ hrel₂ hsz kind₁ [] {}
    · exact evalBinOp_arithmetic_simulation (by simp [IsArithmeticOrCmpBinOp]) rfl hrel₁ hrel₂ hsz kind₁ [] {}
    · exact evalBinOp_arithmetic_simulation (by simp [IsArithmeticOrCmpBinOp]) rfl hrel₁ hrel₂ hsz kind₁ [] {}
    · exact evalBinOp_arithmetic_simulation (by simp [IsArithmeticOrCmpBinOp]) rfl hrel₁ hrel₂ hsz kind₁ [] {}
    · exact evalBinOp_arithmetic_simulation (by simp [IsArithmeticOrCmpBinOp]) rfl hrel₁ hrel₂ hsz kind₁ [] {}
    · exact evalBinOp_arithmetic_simulation (by simp [IsArithmeticOrCmpBinOp]) rfl hrel₁ hrel₂ hsz kind₁ [] {}
  · rw [hSh.1]
    exact evalBinOp_shift_simulation (Or.inr (Or.inr (Or.inl rfl))) rfl hrel₁ hrel₂ kind₁ kind₂ [] {}
  · rw [hSh.2]
    exact evalBinOp_shift_simulation (Or.inr (Or.inr (Or.inr rfl))) rfl hrel₁ hrel₂ kind₁ kind₂ [] {}

/-! ### `D2`: Universal `three_way_compare` Correspondence, Total-Order & Repeatability (`rust#164472`) -/

def lmOrdBits : Ordering → Nat
  | .lt => 255
  | .eq => 0
  | .gt => 1

/-- **Universal `three_way_compare` integer correspondence (Trusted ↔ vendored Miri `IntegerOps.binary .Cmp`)**:
for ALL valid widths and signednesses, Trusted `evalThreeWayCompare` and vendored Miri
`IntegerOps.binary .Cmp` produce the exact same `Ordering`! -/
theorem lm_threeWayCompare_int_correspondence
    {sc₁ sc₂ : MirAst.ScalarInt} {msc₁ msc₂ : Miri.Memory.ScalarInt}
    (hrel₁ : ScalarRel sc₁ msc₁) (hrel₂ : ScalarRel sc₂ msc₂)
    (hsz : sc₁.sizeBytes = sc₂.sizeBytes) (kind : Miri.MIR.IntegerKind) :
    let ord := compare (decodeBitsInt kind.signed sc₁.sizeBytes sc₁.bits)
      (decodeBitsInt kind.signed sc₁.sizeBytes sc₂.bits)
    evalThreeWayCompare sc₁ sc₂ kind.signed = some ⟨lmOrdBits ord, 1⟩ ∧
    IntegerOps.binary .Cmp
      ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind⟩⟩
      ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind⟩⟩ = .ok (.ordering ord) := by
  have hMiri : IntegerOps.binary .Cmp
      ⟨msc₁, ⟨translateSizeBytes sc₁.sizeBytes, kind⟩⟩
      ⟨msc₂, ⟨translateSizeBytes sc₂.sizeBytes, kind⟩⟩ =
      .ok (.ordering (compare (decodeBitsInt kind.signed sc₁.sizeBytes sc₁.bits)
        (decodeBitsInt kind.signed sc₁.sizeBytes sc₂.bits))) := by
    rw [integerOps_binary_sameType_eq hrel₁ hrel₂ hsz kind .Cmp rfl]
  refine ⟨?_, hMiri⟩
  have hbeq0 := hrel₁.beq_sizeBytes_zero
  have hbeqEq : Nat.beq sc₁.sizeBytes sc₂.sizeBytes = true := by rw [hsz, Nat.beq_refl]
  have hwx := hrel₁.wrapScalarBits_self
  have hwy : wrapScalarBits sc₂.bits (scalarModulus sc₁.sizeBytes) = sc₂.bits := by
    rw [hsz]; exact hrel₂.wrapScalarBits_self
  have hx : sc₁.bits < 2 ^ (8 * sc₁.sizeBytes) := by
    rw [← scalarModulus_eq_two_pow]; exact hrel₁.canonical
  have hy : sc₂.bits < 2 ^ (8 * sc₁.sizeBytes) := by
    rw [hsz, ← scalarModulus_eq_two_pow]; exact hrel₂.canonical
  have hv₁ := hrel₁.validBytes
  rcases sc₁ with ⟨x, sz₁⟩; rcases sc₂ with ⟨y, sz₂⟩
  dsimp only at hsz hbeq0 hbeqEq hwx hwy hx hy hv₁ ⊢
  subst hsz
  simp only [evalThreeWayCompare, hbeq0, hbeqEq, Bool.not_true, Bool.or_self, hwx, hwy,
    nat_beq_eq_decide]
  cases hs : kind.signed with
  | false =>
    simp only [decodeBitsInt, nat_ble_eq_decide, compare, compareOfLessAndEq]
    rcases Decidable.em (x = y) with hEq | hEq
    · subst hEq; simp [lmOrdBits]
    · rcases Decidable.em (x < y) with hLt | hLt
      · have hle : x ≤ y := Nat.le_of_lt hLt
        have hLt' : (x : Int) < (y : Int) := by omega
        simp [hEq, hle, hLt', lmOrdBits]
      · have hnotle : ¬(x ≤ y) := by omega
        have hnotLt' : ¬((x : Int) < (y : Int)) := by omega
        have hEq' : ¬((x : Int) = (y : Int)) := by omega
        simp [hEq, hnotle, hnotLt', hEq', lmOrdBits]
  | true =>
    have hSignedLt : signedLt x y sz₁ =
        decide (decodeBitsInt true sz₁ x < decodeBitsInt true sz₁ y) := by
      have hdiv : (2 ^ (8 * sz₁)).div 2 = 2 ^ (8 * sz₁ - 1) := by
        rcases hv₁ with rfl | rfl | rfl | rfl | rfl <;> decide
      have hp : (2 : Int) ^ (8 * sz₁) = ((2 ^ (8 * sz₁) : Nat) : Int) :=
        (Int.natCast_pow 2 (8 * sz₁)).symm
      have hge1 : 2 ^ (8 * sz₁ - 1) < 2 ^ (8 * sz₁) := by
        rcases hv₁ with rfl | rfl | rfl | rfl | rfl <;> decide
      simp only [signedLt, isSignedNegative, hbeq0, scalarModulus_eq_two_pow, wrapScalarBits_eq_mod,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, hdiv, nat_ble_eq_decide, decodeBitsInt]
      rcases Decidable.em (2 ^ (8 * sz₁ - 1) ≤ x) with h1 | h1 <;>
        rcases Decidable.em (2 ^ (8 * sz₁ - 1) ≤ y) with h2 | h2
      · have h1' : ¬(x < 2 ^ (8 * sz₁ - 1)) := by omega
        have h2' : ¬(y < 2 ^ (8 * sz₁ - 1)) := by omega
        simp only [h1, h2, h1', h2', decide_true, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        exact ⟨fun h => by omega, fun h => by omega⟩
      · have h1' : ¬(x < 2 ^ (8 * sz₁ - 1)) := by omega
        have h2' : y < 2 ^ (8 * sz₁ - 1) := by omega
        simp only [h1, h2, h1', h2', decide_true, decide_false, ↓reduceIte]
        symm; rw [decide_eq_true_iff]; omega
      · have h1' : x < 2 ^ (8 * sz₁ - 1) := by omega
        have h2' : ¬(y < 2 ^ (8 * sz₁ - 1)) := by omega
        simp only [h1, h2, h1', h2', decide_true, decide_false, ↓reduceIte]
        symm; rw [decide_eq_false_iff_not]; omega
      · have h1' : x < 2 ^ (8 * sz₁ - 1) := by omega
        have h2' : y < 2 ^ (8 * sz₁ - 1) := by omega
        simp only [h1, h2, h1', h2', decide_false, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        exact ⟨fun h => by omega, fun h => by omega⟩
    have hInj : decodeBitsInt true sz₁ x = decodeBitsInt true sz₁ y → x = y := by
      intro h
      simp only [decodeBitsInt] at h
      rcases Decidable.em (x < 2 ^ (8 * sz₁ - 1)) with h1 | h1 <;>
        rcases Decidable.em (y < 2 ^ (8 * sz₁ - 1)) with h2 | h2 <;>
        simp only [h1, h2, ↓reduceIte] at h <;> omega
    rw [hSignedLt]
    simp only [compare, compareOfLessAndEq]
    rcases Decidable.em (x = y) with hEq | hEq
    · subst hEq; simp [lmOrdBits]
    · have hNeI : decodeBitsInt true sz₁ x ≠ decodeBitsInt true sz₁ y := fun h => hEq (hInj h)
      rcases Decidable.em (decodeBitsInt true sz₁ x < decodeBitsInt true sz₁ y) with hLt | hLt
      · simp [hEq, hLt, lmOrdBits]
      · simp [hEq, hLt, hNeI, lmOrdBits]

/-- **Universal `three_way_compare::<char>` correspondence (Trusted ↔ vendored Miri `IntegerOps.binaryChar .Cmp`)**:
for ALL `c₁ c₂ : Char`, Trusted `evalThreeWayCompare` and vendored Miri `IntegerOps.binaryChar .Cmp`
return the exact same `Ordering`! -/
theorem lm_threeWayCompare_char_correspondence (c₁ c₂ : Char) :
    evalThreeWayCompare ⟨c₁.val.toNat, 4⟩ ⟨c₂.val.toNat, 4⟩ false = some ⟨lmOrdBits (compare c₁ c₂), 1⟩ ∧
    IntegerOps.binaryChar .Cmp c₁ c₂ = .ok (.ordering (compare c₁ c₂)) := by
  refine ⟨?_, rfl⟩
  have h1 : c₁.val.toNat < scalarModulus 4 := by
    have : c₁.val.toNat < 2 ^ 32 := c₁.val.toBitVec.isLt
    have hM : scalarModulus 4 = 2 ^ 32 := by decide
    omega
  have h2 : c₂.val.toNat < scalarModulus 4 := by
    have : c₂.val.toNat < 2 ^ 32 := c₂.val.toBitVec.isLt
    have hM : scalarModulus 4 = 2 ^ 32 := by decide
    omega
  have hwx : wrapScalarBits c₁.val.toNat (scalarModulus 4) = c₁.val.toNat := by
    rw [wrapScalarBits_eq_mod]; exact Nat.mod_eq_of_lt h1
  have hwy : wrapScalarBits c₂.val.toNat (scalarModulus 4) = c₂.val.toNat := by
    rw [wrapScalarBits_eq_mod]; exact Nat.mod_eq_of_lt h2
  have hEqDec : (c₁ = c₂) = (c₁.val.toNat = c₂.val.toNat) :=
    propext ⟨fun h => by subst h; rfl,
      fun h => Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))⟩
  have hLtDec : (c₁ < c₂) = (c₁.val.toNat < c₂.val.toNat) :=
    propext (Char.lt_def.trans UInt32.lt_iff_toNat_lt)
  simp only [evalThreeWayCompare, hwx, hwy, nat_beq_eq_decide, nat_ble_eq_decide,
    compare, compareOfLessAndEq, hLtDec, hEqDec]
  rcases Decidable.em (c₁.val.toNat = c₂.val.toNat) with hEq | hEq
  · have hnl : ¬(c₂.val.toNat < c₂.val.toNat) := Nat.lt_irrefl _
    simp only [hEq, hnl, decide_true, ↓reduceIte, lmOrdBits]; rfl
  · rcases Decidable.em (c₁.val.toNat < c₂.val.toNat) with hLt | hLt
    · have hle : c₁.val.toNat ≤ c₂.val.toNat := Nat.le_of_lt hLt
      simp only [hEq, hLt, hle, decide_true, decide_false, ↓reduceIte, lmOrdBits]; rfl
    · have hnotle : ¬(c₁.val.toNat ≤ c₂.val.toNat) := by omega
      simp only [hEq, hLt, hnotle, decide_false, ↓reduceIte, lmOrdBits]; rfl

/-- **Universal vendored Miri `char` validity decoding law** (paralleling MiniRust's
`mr_charTy_decode_iff`): for EVERY 32-bit pattern `u : UInt32`, vendored Miri `Scalar.toChar`
succeeds with `.ok (Char.ofNat u.toNat)` iff `Nat.isValidChar u.toNat` and fails with
`.error (.scalarInt (.invalidChar u))` (turned into UB by `ScalarOps.binary`) iff
`¬ Nat.isValidChar u.toNat`! -/
theorem lm_scalar_toChar_iff (u : UInt32) :
    let sc : Scalar Provenance := .fromScalarInt (.ofUInt32 u)
    (sc.toChar = .ok (Char.ofNat u.toNat) ↔ Nat.isValidChar u.toNat) ∧
    (sc.toChar = .error (.scalarInt (.invalidChar u)) ↔ ¬ Nat.isValidChar u.toNat) := by
  have hToU32 : (Miri.Memory.ScalarInt.ofUInt32 u).toUInt32 = .ok u := by
    unfold Miri.Memory.ScalarInt.toUInt32 Miri.Memory.ScalarInt.toUInt
      Miri.Memory.ScalarInt.toBits Miri.Memory.ScalarInt.ofUInt32
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      pure, Except.pure]
    have hLt : u.toNat < 2 ^ 32 := u.toBitVec.isLt
    have hB : (BitVec.ofNat 128 u.toNat).toNat = u.toNat := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hB, UInt32.ofNat_toNat]
  have hChar : (Scalar.fromScalarInt (Prov := Provenance) (.ofUInt32 u)).toChar =
      if !(u.toNat ≤ 0x10ffff && !(0xd800 ≤ u.toNat && u.toNat ≤ 0xdfff)) then
        .error (.scalarInt (.invalidChar u))
      else .ok (Char.ofNat u.toNat) := by
    unfold Scalar.toChar Scalar.toScalarInt Scalar.tryToScalarInt Scalar.fromScalarInt
      Miri.Memory.ScalarInt.toChar
    simp only [bind, Except.bind, pure, Except.pure, hToU32]
    change Except.mapError _
      (if !(u.toNat ≤ 0x10ffff && !(0xd800 ≤ u.toNat && u.toNat ≤ 0xdfff)) then
        Except.error (ScalarIntError.invalidChar u)
      else Except.ok (Char.ofNat u.toNat)) = _
    cases (u.toNat ≤ 0x10ffff && !(0xd800 ≤ u.toNat && u.toNat ≤ 0xdfff)) <;> rfl
  have hBoolIff : (u.toNat ≤ 0x10ffff && !(0xd800 ≤ u.toNat && u.toNat ≤ 0xdfff)) = true ↔
      Nat.isValidChar u.toNat := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.isValidChar]
    constructor
    · rintro ⟨hle, hnot | hnot⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro (hlt | ⟨hgt, hlt⟩)
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
  dsimp only
  rw [hChar]
  rcases Decidable.em (Nat.isValidChar u.toNat) with hv | hv
  · have hb : (u.toNat ≤ 0x10ffff && !(0xd800 ≤ u.toNat && u.toNat ≤ 0xdfff)) = true :=
      hBoolIff.mpr hv
    rw [hb]
    exact ⟨Iff.intro (fun _ => hv) (fun _ => rfl),
      Iff.intro (fun heq => nomatch heq) (fun hn => False.elim (hn hv))⟩
  · have hb : (u.toNat ≤ 0x10ffff && !(0xd800 ≤ u.toNat && u.toNat ≤ 0xdfff)) = false := by
      cases h : (u.toNat ≤ 0x10ffff && !(0xd800 ≤ u.toNat && u.toNat ≤ 0xdfff)) with
      | false => rfl
      | true => exact False.elim (hv (hBoolIff.mp h))
    rw [hb]
    exact ⟨Iff.intro (fun heq => nomatch heq) (fun h => False.elim (hv h)),
      Iff.intro (fun _ => hv) (fun _ => rfl)⟩

/-- **Universal total-order laws & `rust#164472` repeatability on vendored `IntegerOps.binaryChar .Cmp`
and `IntegerOps.binary .Cmp`**: reflexivity, antisymmetry, transitivity, pure determinism, plus
contrast between Case `28` (`okPair 255 255`) and stateful Case `29` (`okPair 255 1`) across BOTH
`basic` and `treeBorrows` modes! -/
theorem lm_threeWayCompare_total_order_and_repeatability (c₁ c₂ c₃ : Char) :
    IntegerOps.binaryChar .Cmp c₁ c₁ = .ok (.ordering .eq) ∧
    (IntegerOps.binaryChar .Cmp c₁ c₂ = .ok (.ordering .lt) ↔
      IntegerOps.binaryChar .Cmp c₂ c₁ = .ok (.ordering .gt)) ∧
    (IntegerOps.binaryChar .Cmp c₁ c₂ = .ok (.ordering .lt) →
      IntegerOps.binaryChar .Cmp c₂ c₃ = .ok (.ordering .lt) →
      IntegerOps.binaryChar .Cmp c₁ c₃ = .ok (.ordering .lt)) ∧
    (∀ tb : Bool,
      lmS1Observe tb 28 = .okPair 255 255 ∧
      lmS1Observe tb 29 = .okPair 255 1 ∧
      lmS1TrustedObserve tb 28 = .okPair 255 255 ∧
      lmS1TrustedObserve tb 29 = .okPair 255 1) := by
  have h28 : ∀ tb : Bool, lmS1Observe tb 28 = .okPair 255 255 := fun tb => by
    cases tb with
    | false =>
      have h := congrArg (fun l => l[28]?) lmS1Observe_table.1
      rw [List.getElem?_map, List.getElem?_range (show 28 < lmS1CaseCount by decide)] at h
      exact Option.some.inj h
    | true =>
      have h := congrArg (fun l => l[28]?) lmS1Observe_table.2
      rw [List.getElem?_map, List.getElem?_range (show 28 < lmS1CaseCount by decide)] at h
      exact Option.some.inj h
  have h29 : ∀ tb : Bool, lmS1Observe tb 29 = .okPair 255 1 := fun tb => by
    cases tb with
    | false =>
      have h := congrArg (fun l => l[29]?) lmS1Observe_table.1
      rw [List.getElem?_map, List.getElem?_range (show 29 < lmS1CaseCount by decide)] at h
      exact Option.some.inj h
    | true =>
      have h := congrArg (fun l => l[29]?) lmS1Observe_table.2
      rw [List.getElem?_map, List.getElem?_range (show 29 < lmS1CaseCount by decide)] at h
      exact Option.some.inj h
  have hCmp : ∀ a b : Char, IntegerOps.binaryChar .Cmp a b = .ok (.ordering (compare a b)) :=
    fun _ _ => rfl
  have hEqIff : ∀ a b : Char, (a = b) = (a.val.toNat = b.val.toNat) := fun a b =>
    propext ⟨fun h => by subst h; rfl,
      fun h => Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))⟩
  have hLtIff : ∀ a b : Char, (a < b) = (a.val.toNat < b.val.toNat) := fun a b =>
    propext (Char.lt_def.trans UInt32.lt_iff_toNat_lt)
  refine ⟨?_, ?_, ?_, fun tb => ⟨h28 tb, h29 tb,
    by rw [← lmS1_trusted_agreement]; exact h28 tb,
    by rw [← lmS1_trusted_agreement]; exact h29 tb⟩⟩
  · rw [hCmp]; simp [compare, compareOfLessAndEq]
  · rw [hCmp, hCmp]
    simp only [Except.ok.injEq, IntegerResult.ordering.injEq, compare, compareOfLessAndEq,
      hLtIff, hEqIff]
    rcases Decidable.em (c₁.val.toNat < c₂.val.toNat) with h1 | h1 <;>
      rcases Decidable.em (c₁.val.toNat = c₂.val.toNat) with h2 | h2
    · omega
    · have hgt : ¬(c₂.val.toNat < c₁.val.toNat) := by omega
      have heq : ¬(c₂.val.toNat = c₁.val.toNat) := by omega
      simp only [h1, hgt, heq, ↓reduceIte]
    · have hgt : ¬(c₂.val.toNat < c₁.val.toNat) := by omega
      have h2' : c₂.val.toNat = c₁.val.toNat := h2.symm
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hgt, ite_eq_left h2']
      exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
    · have hgt : c₂.val.toNat < c₁.val.toNat := by omega
      simp only [h1, h2, hgt, ↓reduceIte]
      exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  · rw [hCmp, hCmp, hCmp]
    simp only [Except.ok.injEq, IntegerResult.ordering.injEq, compare, compareOfLessAndEq,
      hLtIff]
    intro h1 h2
    split at h1
    · next hlt1 =>
      split at h2
      · next hlt2 =>
        have hlt3 : c₁.val.toNat < c₃.val.toNat := Nat.lt_trans hlt1 hlt2
        simp only [hlt3, ↓reduceIte]
      · split at h2 <;> cases h2
    · split at h1 <;> cases h1

/-- Total-order laws of `compareOfLessAndEq` on `Int` (reflexivity, trichotomy, antisymmetry,
and `Less` / `Equal` / `Greater` transitivity). -/
private theorem lm_int_compare_total_order (i₁ i₂ i₃ : Int) :
    compare i₁ i₁ = .eq ∧
    (compare i₁ i₂ = .lt ∨ compare i₁ i₂ = .eq ∨ compare i₁ i₂ = .gt) ∧
    (compare i₁ i₂ = .lt ↔ compare i₂ i₁ = .gt) ∧
    (compare i₁ i₂ = .eq ↔ compare i₂ i₁ = .eq) ∧
    (compare i₁ i₂ = .lt → compare i₂ i₃ = .lt → compare i₁ i₃ = .lt) ∧
    (compare i₁ i₂ = .eq → compare i₂ i₃ = .eq → compare i₁ i₃ = .eq) ∧
    (compare i₁ i₂ = .gt → compare i₂ i₃ = .gt → compare i₁ i₃ = .gt) := by
  simp only [compare, compareOfLessAndEq]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases Decidable.em (i₁ < i₂) with h1 | h1 <;> rcases Decidable.em (i₁ = i₂) with h2 | h2 <;>
      simp [h1, h2]
  · rcases Decidable.em (i₁ < i₂) with h1 | h1 <;> rcases Decidable.em (i₁ = i₂) with h2 | h2
    · omega
    · have h3 : ¬(i₂ < i₁) := by omega
      have h4 : ¬(i₂ = i₁) := by omega
      simp [h1, h3, h4]
    · simp [h2]
    · have h3 : i₂ < i₁ := by omega
      simp [h1, h2, h3]
  · rcases Decidable.em (i₁ < i₂) with h1 | h1 <;> rcases Decidable.em (i₁ = i₂) with h2 | h2
    · omega
    · have h3 : ¬(i₂ < i₁) := by omega
      have h4 : ¬(i₂ = i₁) := by omega
      simp [h1, h3, h4]
    · simp [h2]
    · have h3 : i₂ < i₁ := by omega
      simp [h1, h2, h3]
  · intro h1 h2
    split at h1
    · next hlt1 =>
      split at h2
      · next hlt2 => simp [Int.lt_trans hlt1 hlt2]
      · split at h2 <;> cases h2
    · split at h1 <;> cases h1
  · intro h1 h2
    split at h1
    · cases h1
    · split at h1
      · next _ heq1 =>
        split at h2
        · cases h2
        · split at h2
          · next _ heq2 => subst heq1; subst heq2; simp
          · cases h2
      · cases h1
  · intro h1 h2
    split at h1
    · cases h1
    · split at h1
      · cases h1
      · next hn1 hne1 =>
        split at h2
        · cases h2
        · split at h2
          · cases h2
          · next hn2 hne2 =>
            have h3 : ¬(i₁ < i₃) := by omega
            have h4 : ¬(i₁ = i₃) := by omega
            simp [h3, h4]

/-- **Universal total-order laws on vendored Miri `IntegerOps.binary .Cmp`** across EVERY valid
integer width and signedness (`ScalarRel`-related scalars of a common width): reflexivity,
trichotomy, antisymmetry, and `Less` / `Equal` / `Greater` transitivity. -/
theorem lm_threeWayCompare_int_total_order_laws
    {sc₁ sc₂ sc₃ : MirAst.ScalarInt} {msc₁ msc₂ msc₃ : Miri.Memory.ScalarInt}
    (hrel₁ : ScalarRel sc₁ msc₁) (hrel₂ : ScalarRel sc₂ msc₂) (hrel₃ : ScalarRel sc₃ msc₃)
    (h₁₂ : sc₁.sizeBytes = sc₂.sizeBytes) (h₁₃ : sc₁.sizeBytes = sc₃.sizeBytes)
    (kind : Miri.MIR.IntegerKind) :
    let e := fun (a b : Miri.Memory.ScalarInt) =>
      IntegerOps.binary .Cmp ⟨a, ⟨translateSizeBytes sc₁.sizeBytes, kind⟩⟩
        ⟨b, ⟨translateSizeBytes sc₁.sizeBytes, kind⟩⟩
    e msc₁ msc₁ = .ok (.ordering .eq) ∧
    (e msc₁ msc₂ = .ok (.ordering .lt) ∨ e msc₁ msc₂ = .ok (.ordering .eq) ∨
      e msc₁ msc₂ = .ok (.ordering .gt)) ∧
    (e msc₁ msc₂ = .ok (.ordering .lt) ↔ e msc₂ msc₁ = .ok (.ordering .gt)) ∧
    (e msc₁ msc₂ = .ok (.ordering .eq) ↔ e msc₂ msc₁ = .ok (.ordering .eq)) ∧
    (e msc₁ msc₂ = .ok (.ordering .lt) → e msc₂ msc₃ = .ok (.ordering .lt) →
      e msc₁ msc₃ = .ok (.ordering .lt)) ∧
    (e msc₁ msc₂ = .ok (.ordering .eq) → e msc₂ msc₃ = .ok (.ordering .eq) →
      e msc₁ msc₃ = .ok (.ordering .eq)) ∧
    (e msc₁ msc₂ = .ok (.ordering .gt) → e msc₂ msc₃ = .ok (.ordering .gt) →
      e msc₁ msc₃ = .ok (.ordering .gt)) := by
  intro e
  have C : ∀ {a b : MirAst.ScalarInt} {ma mb : Miri.Memory.ScalarInt},
      ScalarRel a ma → ScalarRel b mb → a.sizeBytes = sc₁.sizeBytes → b.sizeBytes = sc₁.sizeBytes →
      e ma mb = .ok (.ordering (compare (decodeBitsInt kind.signed sc₁.sizeBytes a.bits)
        (decodeBitsInt kind.signed sc₁.sizeBytes b.bits))) := by
    intro a b ma mb ha hb hsa hsb
    obtain ⟨_, h⟩ := lm_threeWayCompare_int_correspondence ha hb (hsa.trans hsb.symm) kind
    simp only [hsa, hsb] at h
    exact h
  have C11 := C hrel₁ hrel₁ rfl rfl
  have C12 := C hrel₁ hrel₂ rfl h₁₂.symm
  have C21 := C hrel₂ hrel₁ h₁₂.symm rfl
  have C23 := C hrel₂ hrel₃ h₁₂.symm h₁₃.symm
  have C13 := C hrel₁ hrel₃ rfl h₁₃.symm
  rw [C11, C12, C21, C23, C13]
  simp only [Except.ok.injEq, IntegerResult.ordering.injEq]
  exact lm_int_compare_total_order _ _ _

/-- **Complete `char` total-order laws on vendored Miri `IntegerOps.binaryChar .Cmp`** (trichotomy,
`Equal` antisymmetry, and `Equal` / `Greater` transitivity, completing
`lm_threeWayCompare_total_order_and_repeatability`). -/
theorem lm_threeWayCompare_char_total_order_laws (c₁ c₂ c₃ : Char) :
    let e := fun (a b : Char) => IntegerOps.binaryChar .Cmp a b
    (e c₁ c₂ = .ok (.ordering .lt) ∨ e c₁ c₂ = .ok (.ordering .eq) ∨
      e c₁ c₂ = .ok (.ordering .gt)) ∧
    (e c₁ c₂ = .ok (.ordering .eq) ↔ e c₂ c₁ = .ok (.ordering .eq)) ∧
    (e c₁ c₂ = .ok (.ordering .eq) → e c₂ c₃ = .ok (.ordering .eq) →
      e c₁ c₃ = .ok (.ordering .eq)) ∧
    (e c₁ c₂ = .ok (.ordering .gt) → e c₂ c₃ = .ok (.ordering .gt) →
      e c₁ c₃ = .ok (.ordering .gt)) := by
  intro e
  have hNat : ∀ a b : Char, compare a b = compare (a.val.toNat : Int) (b.val.toNat : Int) := by
    intro a b
    have hEqIff : (a = b) = ((a.val.toNat : Int) = (b.val.toNat : Int)) :=
      propext ⟨fun h => by subst h; rfl,
        fun h => Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp h)))⟩
    have hLtIff : (a < b) = ((a.val.toNat : Int) < (b.val.toNat : Int)) :=
      propext ((Char.lt_def.trans UInt32.lt_iff_toNat_lt).trans Int.ofNat_lt.symm)
    simp only [compare, compareOfLessAndEq, hLtIff, hEqIff]
  have hE : ∀ a b : Char,
      e a b = .ok (.ordering (compare (a.val.toNat : Int) (b.val.toNat : Int))) := by
    intro a b
    show IntegerOps.binaryChar .Cmp a b = _
    rw [← hNat]
    rfl
  rw [hE, hE, hE, hE]
  simp only [Except.ok.injEq, IntegerResult.ordering.injEq]
  obtain ⟨_, hTri, _, hAE, _, hTE, hTG⟩ := lm_int_compare_total_order
    (c₁.val.toNat : Int) (c₂.val.toNat : Int) (c₃.val.toNat : Int)
  exact ⟨hTri, hAE, hTE, hTG⟩

/-! ### `D3`: Universal `DynamicLayout` & `Intrinsics.eval` Correspondence -/

/-- **Universal slice dynamic layout correspondence (Trusted ↔ vendored Miri `DynamicLayout.sizeAndAlignFromMeta`)**:
1. On `[u32]` (`elemSz = 4`, `align = 4`) for ANY `len < 2^64`:
   - If `4 * len < 2^63`, Trusted `evalSliceSizeOfVal 4 ⟨len, 8⟩ = some ⟨4 * len, 8⟩` AND
     vendored `DynamicLayout.sizeAndAlignFromMeta` returns `.ok (some (Size.ofBytes (4 * len), Align.FOUR))`;
   - If `4 * len ≥ 2^63`, Trusted returns `none` (UB) AND vendored `DynamicLayout.sizeAndAlignFromMeta`
     throws `.undefinedBehavior "InvalidMeta(SliceTooBig)"`!
2. On `.foreign` (extern type), `DynamicLayout.sizeAndAlignFromMeta` returns `.ok none`, which
   `Intrinsics.eval "size_of_val"` / `"align_of_val"` turns into `.unsupported "extern type does not have known layout"`. -/
theorem lm_dynamicLayout_slice_and_foreign_correspondence
    (len : Nat) (hlen : len < 2 ^ 64) (st : S1ImmState) :
    let m : Scalar Provenance := .fromScalarInt (.ofUInt64 (UInt64.ofNat len))
    (4 * len < 2 ^ 63 →
      evalSliceSizeOfVal 4 ⟨len, 8⟩ = some ⟨4 * len, 8⟩ ∧
      DynamicLayout.sizeAndAlignFromMeta s1DynHooks () 4 (.metadata m) s1LmLaySliceU32 st =
        .ok (some (Size.ofBytes (UInt64.ofNat (4 * len)), translateAlignBytes 4)) st) ∧
    (2 ^ 63 ≤ 4 * len →
      evalSliceSizeOfVal 4 ⟨len, 8⟩ = none ∧
      DynamicLayout.sizeAndAlignFromMeta s1DynHooks () 4 (.metadata m) s1LmLaySliceU32 st =
        .error (.undefinedBehavior "InvalidMeta(SliceTooBig)") st) ∧
    DynamicLayout.sizeAndAlignFromMeta s1DynHooks () 4 .none s1LmLayExtern st = .ok none st := by
  have hMod : wrapScalarBits len (scalarModulus 8) = len := by
    rw [wrapScalarBits_eq_mod, scalarModulus_eq_two_pow]; exact Nat.mod_eq_of_lt hlen
  have hHalf : signedHalfModulus 8 = 2 ^ 63 := by decide
  have hU64Sz : UInt64.size = 2 ^ 64 := by decide
  have hU64 : (UInt64.ofNat len).toNat = len := UInt64.toNat_ofNat_of_lt (by omega)
  have hToUsize : (Scalar.fromScalarInt (Prov := Provenance)
      (Miri.Memory.ScalarInt.ofUInt64 (UInt64.ofNat len))).toTargetUsize
      (Size.fromBits lmLayout.pointerWidth.bits) = .ok (UInt64.ofNat len) := by
    unfold Scalar.toTargetUsize Scalar.toUInt Scalar.toBits Scalar.toScalarInt
      Scalar.tryToScalarInt Scalar.fromScalarInt Miri.Memory.ScalarInt.toBits
      Miri.Memory.ScalarInt.ofUInt64
    have hSz : Size.fromBits lmLayout.pointerWidth.bits = Size.ofBytes 8 := by decide
    rw [hSz]
    have hZ : ((Size.ofBytes 8).bytes == 0) = false := by decide
    simp only [bne_self_eq_false, hZ, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      Except.mapError, pure, Except.pure]
    have hB : (BitVec.ofNat 128 len).toNat = len := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hU64, hB]
    have hNotGt : ¬(len > 18446744073709551615) := by omega
    simp only [hNotGt, ↓reduceIte]
  have hStep :
      DynamicLayout.sizeAndAlignFromMeta s1DynHooks () 4
          (.metadata (.fromScalarInt (.ofUInt64 (UInt64.ofNat len)))) s1LmLaySliceU32 st =
        (if lmWdMaxSize.bytes < (Size.ofBytes (UInt64.ofNat (min (4 * len) (2 ^ 64 - 1)))).bytes then
          .error (.undefinedBehavior "InvalidMeta(SliceTooBig)") st
        else
          .ok (some (Size.ofBytes (UInt64.ofNat (min (4 * len) (2 ^ 64 - 1))), translateAlignBytes 4)) st) := by
    unfold DynamicLayout.sizeAndAlignFromMeta
    have hUns : lmWdSliceU32Lay.isSized = false := by decide
    simp only [s1LmLaySliceU32, hUns, Bool.false_eq_true, ↓reduceIte, s1DynHooks, s1Lift,
      s1DynClassify, s1DynField, s1LmTySliceU32, beq_self_eq_true, Bool.and_self, bind, EStateM.bind,
      pure, EStateM.pure, Except.mapError]
    split
    · next a s hm =>
      cases hm
      rw [hToUsize]
      split
      · next b s2 hl =>
        cases hl
        have h4 : s1LmLayU32.layout.size.bytes.toNat = 4 := rfl
        have hAl : s1LmLayU32.layout.align.abi = translateAlignBytes 4 := rfl
        have hSzEq : (Size.ofBytes (UInt64.ofNat
            (min (s1LmLayU32.layout.size.bytes.toNat * (UInt64.ofNat len).toNat) (2 ^ 64 - 1)))) =
            Size.ofBytes (UInt64.ofNat (min (4 * len) (2 ^ 64 - 1))) := by
          rw [h4, hU64]
        have iteAppT : ∀ {p : Prop} (d : Decidable p) (a b : S1ImmState → EStateM.Result StepError S1ImmState (Option (Size × Align))),
            p → (@ite _ p d a b) st = a st := fun d _ _ hp => by cases d with | isTrue _ => rfl | isFalse h => exact absurd hp h
        have iteAppF : ∀ {p : Prop} (d : Decidable p) (a b : S1ImmState → EStateM.Result StepError S1ImmState (Option (Size × Align))),
            ¬p → (@ite _ p d a b) st = b st := fun d _ _ hp => by cases d with | isTrue h => exact absurd h hp | isFalse _ => rfl
        rcases Decidable.em (lmWdMaxSize.bytes < (Size.ofBytes (UInt64.ofNat (min (4 * len) (2 ^ 64 - 1)))).bytes) with hc | hc
        · have hc' : (Size.ofBytes (UInt64.ofNat
              (min (s1LmLayU32.layout.size.bytes.toNat * (UInt64.ofNat len).toNat) (2 ^ 64 - 1)))).bytes >
              lmWdMaxSize.bytes := by
            change lmWdMaxSize.bytes < _; rw [hSzEq]; exact hc
          rw [ite_eq_left hc]
          exact iteAppT _ _ _ hc'
        · have hc' : ¬((Size.ofBytes (UInt64.ofNat
              (min (s1LmLayU32.layout.size.bytes.toNat * (UInt64.ofNat len).toNat) (2 ^ 64 - 1)))).bytes >
              lmWdMaxSize.bytes) := by
            change ¬(lmWdMaxSize.bytes < _); rw [hSzEq]; exact hc
          rw [ite_eq_right hc]
          refine (iteAppF _ _ _ hc').trans ?_
          change EStateM.Result.ok (some (_, s1LmLayU32.layout.align.abi)) st = _
          rw [hSzEq, hAl]
      · next e s2 hl => cases hl
    · next e s hm => cases hm
  refine ⟨fun hlt => ?_, fun hge => ?_, rfl⟩
  · have hnot : ¬(2 ^ 63 ≤ 4 * len) := by omega
    refine ⟨?_, ?_⟩
    · simp [evalSliceSizeOfVal, hMod, hHalf, nat_ble_eq_decide, hnot]
    · rw [hStep]
      have hmin : min (4 * len) (2 ^ 64 - 1) = 4 * len := Nat.min_eq_left (by omega)
      have h1 : (UInt64.ofNat (4 * len)).toNat = 4 * len := UInt64.toNat_ofNat_of_lt (by omega)
      have h2 : lmWdMaxSize.bytes.toNat = 2 ^ 63 - 1 := by decide
      have hgtF : ¬(lmWdMaxSize.bytes < (Size.ofBytes (UInt64.ofNat (4 * len))).bytes) := by
        rw [Size.ofBytes, UInt64.lt_iff_toNat_lt, h1, h2]; omega
      rw [hmin]
      simp only [hgtF, ↓reduceIte]
  · refine ⟨?_, ?_⟩
    · simp [evalSliceSizeOfVal, hMod, hHalf, nat_ble_eq_decide, hge]
    · rw [hStep]
      have hmlt : min (4 * len) (2 ^ 64 - 1) < UInt64.size := by omega
      have h1 : (UInt64.ofNat (min (4 * len) (2 ^ 64 - 1))).toNat = min (4 * len) (2 ^ 64 - 1) :=
        UInt64.toNat_ofNat_of_lt hmlt
      have h2 : lmWdMaxSize.bytes.toNat = 2 ^ 63 - 1 := by decide
      have hgtT : lmWdMaxSize.bytes < (Size.ofBytes (UInt64.ofNat (min (4 * len) (2 ^ 64 - 1)))).bytes := by
        rw [Size.ofBytes, UInt64.lt_iff_toNat_lt, h1, h2]; omega
      simp only [hgtT, ↓reduceIte]

/-- **Universal `str` and `dyn Trait` dynamic layout correspondence** (completing ALL 4 unsized
`DynamicTypeKind`s `.slice`, `.str`, `.foreign`, `.dynamic` on vendored `DynamicLayout`):
1. On `str` (`elemSz = 1`, `align = 1`) for ANY `len < 2^64`: agrees in BOTH value (`< 2^63`) and
   UB (`≥ 2^63`: `"InvalidMeta(SliceTooBig)"`) with Trusted `evalSliceSizeOfVal 1 ⟨len, 8⟩`;
2. On `dyn Trait` (`s1LmLayDyn`) for ANY vtable pointer `vp : Pointer Provenance`: fails closed with
   `.unsupported "dyn Trait vtable unlinked"`. -/
theorem lm_dynamicLayout_str_and_dyn_correspondence
    (len : Nat) (hlen : len < 2 ^ 64) (vp : Pointer Provenance) (st : S1ImmState) :
    let m : Scalar Provenance := .fromScalarInt (.ofUInt64 (UInt64.ofNat len))
    let vSc : Scalar Provenance := .fromPointer lmLayout vp
    (len < 2 ^ 63 →
      evalSliceSizeOfVal 1 ⟨len, 8⟩ = some ⟨len, 8⟩ ∧
      DynamicLayout.sizeAndAlignFromMeta s1DynHooks () 4 (.metadata m) s1LmLayStr st =
        .ok (some (Size.ofBytes (UInt64.ofNat len), Align.ONE)) st) ∧
    (2 ^ 63 ≤ len →
      evalSliceSizeOfVal 1 ⟨len, 8⟩ = none ∧
      DynamicLayout.sizeAndAlignFromMeta s1DynHooks () 4 (.metadata m) s1LmLayStr st =
        .error (.undefinedBehavior "InvalidMeta(SliceTooBig)") st) ∧
    DynamicLayout.sizeAndAlignFromMeta s1DynHooks () 4 (.metadata vSc) s1LmLayDyn st =
      .error (.unsupported "dyn Trait vtable unlinked") st := by
  have hMod : wrapScalarBits len (scalarModulus 8) = len := by
    rw [wrapScalarBits_eq_mod, scalarModulus_eq_two_pow]; exact Nat.mod_eq_of_lt hlen
  have hHalf : signedHalfModulus 8 = 2 ^ 63 := by decide
  have hU64Sz : UInt64.size = 2 ^ 64 := by decide
  have hU64 : (UInt64.ofNat len).toNat = len := UInt64.toNat_ofNat_of_lt (by omega)
  have hToUsize : (Scalar.fromScalarInt (Prov := Provenance)
      (Miri.Memory.ScalarInt.ofUInt64 (UInt64.ofNat len))).toTargetUsize
      (Size.fromBits lmLayout.pointerWidth.bits) = .ok (UInt64.ofNat len) := by
    unfold Scalar.toTargetUsize Scalar.toUInt Scalar.toBits Scalar.toScalarInt
      Scalar.tryToScalarInt Scalar.fromScalarInt Miri.Memory.ScalarInt.toBits
      Miri.Memory.ScalarInt.ofUInt64
    have hSz : Size.fromBits lmLayout.pointerWidth.bits = Size.ofBytes 8 := by decide
    rw [hSz]
    have hZ : ((Size.ofBytes 8).bytes == 0) = false := by decide
    simp only [bne_self_eq_false, hZ, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      Except.mapError, pure, Except.pure]
    have hB : (BitVec.ofNat 128 len).toNat = len := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hU64, hB]
    have hNotGt : ¬(len > 18446744073709551615) := by omega
    simp only [hNotGt, ↓reduceIte]
  have hStep :
      DynamicLayout.sizeAndAlignFromMeta s1DynHooks () 4
          (.metadata (.fromScalarInt (.ofUInt64 (UInt64.ofNat len)))) s1LmLayStr st =
        (if lmWdMaxSize.bytes < (Size.ofBytes (UInt64.ofNat len)).bytes then
          .error (.undefinedBehavior "InvalidMeta(SliceTooBig)") st
        else
          .ok (some (Size.ofBytes (UInt64.ofNat len), Align.ONE)) st) := by
    have hClsStr : s1DynClassify s1LmTyStr = .ok .str := rfl
    have hFldStr : s1DynField ⟨s1LmTyStr, lmWdStrLay⟩ 0 = .ok s1LmLayU8 := rfl
    unfold DynamicLayout.sizeAndAlignFromMeta
    have hUns : lmWdStrLay.isSized = false := by decide
    simp only [s1LmLayStr, hUns, Bool.false_eq_true, ↓reduceIte, s1DynHooks, s1Lift,
      hClsStr, hFldStr, bind, EStateM.bind, pure, EStateM.pure, Except.mapError]
    split
    · next a s hm =>
      cases hm
      rw [hToUsize]
      split
      · next b s2 hl =>
        cases hl
        have h1 : s1LmLayU8.layout.size.bytes.toNat = 1 := rfl
        have hAl : s1LmLayU8.layout.align.abi = Align.ONE := rfl
        have hSzEq : (Size.ofBytes (UInt64.ofNat
            (min (s1LmLayU8.layout.size.bytes.toNat * (UInt64.ofNat len).toNat) (2 ^ 64 - 1)))) =
            Size.ofBytes (UInt64.ofNat len) := by
          rw [h1, hU64, Nat.one_mul, Nat.min_eq_left (by omega)]
        have iteAppT : ∀ {p : Prop} (d : Decidable p)
            (a b : S1ImmState → EStateM.Result StepError S1ImmState (Option (Size × Align))),
            p → (@ite _ p d a b) st = a st := fun d _ _ hp => by
              cases d with | isTrue _ => rfl | isFalse h => exact absurd hp h
        have iteAppF : ∀ {p : Prop} (d : Decidable p)
            (a b : S1ImmState → EStateM.Result StepError S1ImmState (Option (Size × Align))),
            ¬p → (@ite _ p d a b) st = b st := fun d _ _ hp => by
              cases d with | isTrue h => exact absurd h hp | isFalse _ => rfl
        rcases Decidable.em (lmWdMaxSize.bytes < (Size.ofBytes (UInt64.ofNat len)).bytes) with hc | hc
        · have hc' : (Size.ofBytes (UInt64.ofNat
              (min (s1LmLayU8.layout.size.bytes.toNat * (UInt64.ofNat len).toNat) (2 ^ 64 - 1)))).bytes >
              lmWdMaxSize.bytes := by
            change lmWdMaxSize.bytes < _; rw [hSzEq]; exact hc
          rw [ite_eq_left hc]
          exact iteAppT _ _ _ hc'
        · have hc' : ¬((Size.ofBytes (UInt64.ofNat
              (min (s1LmLayU8.layout.size.bytes.toNat * (UInt64.ofNat len).toNat) (2 ^ 64 - 1)))).bytes >
              lmWdMaxSize.bytes) := by
            change ¬(lmWdMaxSize.bytes < _); rw [hSzEq]; exact hc
          rw [ite_eq_right hc]
          refine (iteAppF _ _ _ hc').trans ?_
          change EStateM.Result.ok (some (_, s1LmLayU8.layout.align.abi)) st = _
          rw [hSzEq, hAl]
      · next e s2 hl => cases hl
    · next e s hm => cases hm
  have hDyn : DynamicLayout.sizeAndAlignFromMeta s1DynHooks () 4
      (.metadata (.fromPointer lmLayout vp)) s1LmLayDyn st =
      .error (.unsupported "dyn Trait vtable unlinked") st := by
    have hClsDyn : s1DynClassify s1LmTyDyn = .ok (.dynamic 0) := rfl
    have hPtr : (Scalar.fromPointer lmLayout vp).toPointer lmLayout = .ok vp.withOptionalProvenance := by
      unfold Scalar.toPointer Scalar.fromPointer Scalar.toBitsOrPtrInternal
      simp [bind, Except.bind, pure, Except.pure]
    unfold DynamicLayout.sizeAndAlignFromMeta
    have hUns : s1LmUnsizedOpaqueLay.isSized = false := by decide
    simp only [s1LmLayDyn, hUns, Bool.false_eq_true, ↓reduceIte, s1DynHooks, s1Lift,
      hClsDyn, bind, EStateM.bind, pure, Except.mapError]
    change (match ((Scalar.fromPointer lmLayout vp).toPointer lmLayout).mapError ScalarOps.scalarError with
      | .ok _ => EStateM.Result.error (StepError.unsupported "dyn Trait vtable unlinked") st
      | .error e => EStateM.Result.error e st) = _
    rw [hPtr]
    rfl
  refine ⟨fun hlt => ?_, fun hge => ?_, hDyn⟩
  · have hnot : ¬(9223372036854775808 ≤ len) := by omega
    refine ⟨?_, ?_⟩
    · simp [evalSliceSizeOfVal, hMod, hHalf, nat_ble_eq_decide, Nat.mul_eq, hnot]
    · rw [hStep]
      have h2 : lmWdMaxSize.bytes.toNat = 2 ^ 63 - 1 := by decide
      have hgtF : ¬(lmWdMaxSize.bytes < (Size.ofBytes (UInt64.ofNat len)).bytes) := by
        rw [Size.ofBytes, UInt64.lt_iff_toNat_lt, hU64, h2]; omega
      simp only [hgtF, ↓reduceIte]
  · have hge1 : 9223372036854775808 ≤ len := by omega
    refine ⟨?_, ?_⟩
    · simp [evalSliceSizeOfVal, hMod, hHalf, nat_ble_eq_decide, Nat.mul_eq, hge1]
    · rw [hStep]
      have h2 : lmWdMaxSize.bytes.toNat = 2 ^ 63 - 1 := by decide
      have hgtT : lmWdMaxSize.bytes < (Size.ofBytes (UInt64.ofNat len)).bytes := by
        rw [Size.ofBytes, UInt64.lt_iff_toNat_lt, hU64, h2]; omega
      simp only [hgtT, ↓reduceIte]

/-! ### `D4`: Universal `verus#3633` & `slice::from_raw_parts` Laws -/

/-- **Universal `D4` laws on vendored Miri**:
1. `RetagPolicy.create ... .None ... = none` (zero protector, zero TB transition for
   raw-pointer copies, matching `verus#3633`);
2. `OpTy.len` on a `[u32]` slice returns the exact `usize` metadata length `len`;
3. `Projection.projectIndex` with `index ≥ len` universally throws `ProjectionError.bounds len index`! -/
theorem lm_d4_rawPtr_and_slice_universal
    (st : LmState) (p : Pointer (Option Provenance)) (len idx : UInt64)
    (facts : Miri.TreeBorrows.RetagPolicy.TypeFacts)
    (kind : Miri.TreeBorrows.RetagPolicy.ReferenceKind)
    (config : Miri.TreeBorrows.RetagPolicy.PolicyConfig) :
    let m : Scalar Provenance := .fromScalarInt (.ofUInt64 len)
    let base : OpTy Provenance := ⟨.indirect ⟨p, .metadata m, none⟩, s1LmLaySliceU32⟩
    Miri.TreeBorrows.RetagPolicy.create facts kind .None config = none ∧
    base.len (lmS1SliceProjCx st) = .ok len ∧
    (idx ≥ len → projectIndex (lmS1SliceProjCx st) base idx = .error (.bounds len idx)) := by
  have hToUsize : (Scalar.fromScalarInt (Prov := Provenance)
      (Miri.Memory.ScalarInt.ofUInt64 len)).toTargetUsize
      (Size.fromBits lmLayout.pointerWidth.bits) = .ok len := by
    unfold Scalar.toTargetUsize Scalar.toUInt Scalar.toBits Scalar.toScalarInt
      Scalar.tryToScalarInt Scalar.fromScalarInt Miri.Memory.ScalarInt.toBits
      Miri.Memory.ScalarInt.ofUInt64
    have hSz : Size.fromBits lmLayout.pointerWidth.bits = Size.ofBytes 8 := by decide
    rw [hSz]
    have hZ : ((Size.ofBytes 8).bytes == 0) = false := by decide
    simp only [bne_self_eq_false, hZ, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      Except.mapError, pure, Except.pure]
    have hLt : len.toNat < 2 ^ 64 := len.toBitVec.isLt
    have hB : (BitVec.ofNat 128 len.toNat).toNat = len.toNat := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hB]
    have hNotGt : ¬(len.toNat > 18446744073709551615) := by omega
    simp only [hNotGt, ↓reduceIte, UInt64.ofNat_toNat]
  have hLen : (⟨.indirect ⟨p, .metadata (.fromScalarInt (.ofUInt64 len)), none⟩, s1LmLaySliceU32⟩ :
      OpTy Provenance).len (lmS1SliceProjCx st) = .ok len := by
    unfold OpTy.len
    have hUns : lmWdSliceU32Lay.isSized = false := by decide
    simp only [s1LmLaySliceU32, hUns, Bool.not_false, ↓reduceIte, lmS1SliceProjCx,
      s1LmTySliceU32, beq_self_eq_true, Bool.true_or, OpTy.metadata, MemPlaceMeta.unwrapMeta,
      hToUsize, bind, Except.bind, Except.mapError]
    rfl
  refine ⟨Miri.TreeBorrows.RetagPolicy.none_mode_never_creates_permission facts kind config, hLen,
    fun hge => ?_⟩
  have hFields : s1LmLaySliceU32.layout.fields = .Array lmWdU32Lay.size 0 := rfl
  unfold projectIndex
  rw [hFields]
  dsimp only [bind, Except.bind]
  rw [hLen]
  simp only [hge, ↓reduceIte]
  rfl

/-- **Universal `D4` null safe-slice-pointer rejection & `needs_drop` / `ub_checks` pin**:
1. Vendored `Validity.checkScalar` under `pointerLayoutData true` (`validRange = [1, 2^64-1]`)
   universally rejects the null scalar `0#128` (for ANY `MachineError`, `HookState`, and
   relocation callback `onReloc`) with `.failure (.invalidScalarBits 0#128 ...)` — even at
   `len = 0`;
2. `Intrinsics.eval "needs_drop"` distinguishes raw pointers (`false`) from `Guarded` (`true`),
   and `evalOperand (.RuntimeChecks .UbChecks)` returns `1` (`true`). -/
theorem lm_d4_null_slice_ptr_and_runtime_checks
    {MachineError HookState : Type}
    (onReloc : Scalar Provenance → HookState → EStateM.Result MachineError HookState Bool)
    (hs : HookState) :
    let nullSc : Scalar Provenance := .fromScalarInt (.ofUInt64 0)
    let nonNullLay : ScalarValidityLayout := ⟨Size.ofBytes 8, ⟨1#128, 0xffffffffffffffff#128⟩⟩
    Scalar.fromMaybePointer lmLayout ⟨Size.ZERO, none⟩ = .ok nullSc ∧
    Validity.checkScalar nonNullLay nullSc onReloc hs =
      .error (.failure (.invalidScalarBits 0#128 nonNullLay)) hs ∧
    s1RunNeedsDrop s1LmTyRawMutGuarded = .ok false ∧
    s1RunNeedsDrop s1LmTyRawConstGuarded = .ok false ∧
    s1RunNeedsDrop s1LmTyGuarded = .ok true ∧
    s1RunFixUbChecks s1Case31Mir = .okScalar 1 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · decide +kernel

/-! ### Exhaustive 15/15 `Stage1ExtraIntrinsic` Partition Theorem (Pinning `CallLM4_2`) -/

/-- Canonical non-empty matrix case indices exercising each of the 15
`LeanMiriSpec.Correspondence.Stage1ExtraIntrinsic` (`CallLM4_2.lean:2494-2554`) variants
(aligned with `MiniRustSpec.Stage1ExtraIntrinsicsMR.S1ExtraIntrinsic.matrixCases`). -/
def lmS1IntrinsicCases : Stage1ExtraIntrinsic → List Nat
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

/-- **Exhaustive 15/15 `Stage1ExtraIntrinsic` closure theorem (LeanMiri side)**:
for EVERY constructor `k : LeanMiriSpec.Correspondence.Stage1ExtraIntrinsic` (`CallLM4_2.lean:2494-2554`):
1. `classifyRustIntrinsic? k.defPath = some k.toRustIntrinsicKind` AND
   `AnnealIntrinsic.ofDefPath? k.defPath = none` (`Stage1ExtraIntrinsic.classify_eq`);
2. On the raw unlowered call form, `translateTerminator` lowers to `nonAnnealFnItemConst`
   (`TyId = 51`, where `annealDecodeFnItemTyId 51 = none`, and `step_call_nonAnnealIntrinsic_miri_unsupported`
   fails closed in `Step.step` under `annealStepHooks`);
3. `lmS1IntrinsicCases k` is non-empty, every index is in-range (`< 60`), on EVERY such case in
   BOTH `basic` and `treeBorrows` modes Trusted `stepMirFn` (`lmS1TrustedObserve`) and vendored
   Miri (`lmS1Observe`) agree, AND `k` has a non-vacuous positive normal-return witness! -/
theorem lm_all_15_stage1_extra_intrinsics_covered (k : Stage1ExtraIntrinsic) :
    classifyRustIntrinsic? k.defPath = some k.toRustIntrinsicKind ∧
    AnnealIntrinsic.ofDefPath? k.defPath = none ∧
    annealDecodeFnItemTyId 51 = none ∧
    (∀ {term : Terminator} {c : ConstOperand} {args : List MirAst.Operand} {dstIdx : Local}
       {targetBb : BasicBlockIdx} {unwind : UnwindAction} {argKind : RigidTy},
       term.kind = .call (.constant c) args ⟨dstIdx, []⟩ (some targetBb) unwind →
       c.ty.kind = .fnDef k.defPath [argKind] →
       c.val = .zeroSized →
       translateTerminator term =
         { sourceInfo := defaultSourceInfo
           kind := .Call (.Constant nonAnnealFnItemConst)
             (args.map fun a => ({ span := defaultSpanRef, operand := translateOperand a } :
               Miri.MIR.SpannedOperand)).toArray
             ⟨dstIdx, #[]⟩ (some targetBb) (translateUnwindAction unwind) .Normal defaultSpanRef }) ∧
    (lmS1IntrinsicCases k ≠ [] ∧
     (∀ idx ∈ lmS1IntrinsicCases k,
       idx < lmS1CaseCount ∧
       lmS1Observe false idx = lmS1TrustedObserve false idx ∧
       lmS1Observe true idx = lmS1TrustedObserve true idx) ∧
     (∃ idx ∈ lmS1IntrinsicCases k,
       lmS1TrustedObserve false idx ≠ .ub ∧ lmS1TrustedObserve false idx ≠ .unsupported ∧
       lmS1Observe false idx = lmS1TrustedObserve false idx)) := by
  have hCls := Stage1ExtraIntrinsic.classify_eq k
  have hOk : ∀ idx, idx < lmS1CaseCount →
      lmS1TrustedExpectedBasic[idx]? ≠ some .ub →
      lmS1TrustedExpectedBasic[idx]? ≠ some .unsupported →
      lmS1TrustedObserve false idx ≠ .ub ∧ lmS1TrustedObserve false idx ≠ .unsupported ∧
      lmS1Observe false idx = lmS1TrustedObserve false idx := by
    intro idx hi h1 h2
    have cT : some (lmS1TrustedObserve false idx) = lmS1TrustedExpectedBasic[idx]? := by
      have h' := congrArg (fun l => l[idx]?) lmS1TrustedObserve_table.1
      simpa [List.getElem?_map, List.getElem?_range hi] using h'
    exact ⟨fun he => h1 (cT.symm.trans (congrArg some he)),
      fun he => h2 (cT.symm.trans (congrArg some he)),
      lmS1_trusted_agreement false idx⟩
  refine ⟨hCls.1, hCls.2.2, rfl,
    fun hterm hc hval => translateTerminator_nonAnnealIntrinsic_call hterm hc hval hCls.2.2,
    ?_, fun idx hmem => ⟨?_, lmS1_trusted_agreement false idx, lmS1_trusted_agreement true idx⟩, ?_⟩
  · cases k <;> decide
  · cases k <;> simp only [lmS1IntrinsicCases, List.mem_cons, List.not_mem_nil, or_false] at hmem <;>
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · cases k with
    | ubChecks => exact ⟨31, by decide, hOk 31 (by decide) (by decide) (by decide)⟩
    | constEvalSelect => exact ⟨33, by decide, hOk 33 (by decide) (by decide) (by decide)⟩
    | wrappingAdd => exact ⟨0, by decide, hOk 0 (by decide) (by decide) (by decide)⟩
    | wrappingSub => exact ⟨1, by decide, hOk 1 (by decide) (by decide) (by decide)⟩
    | wrappingMul => exact ⟨2, by decide, hOk 2 (by decide) (by decide) (by decide)⟩
    | uncheckedShl => exact ⟨18, by decide, hOk 18 (by decide) (by decide) (by decide)⟩
    | uncheckedShr => exact ⟨21, by decide, hOk 21 (by decide) (by decide) (by decide)⟩
    | uncheckedAdd => exact ⟨3, by decide, hOk 3 (by decide) (by decide) (by decide)⟩
    | uncheckedSub => exact ⟨6, by decide, hOk 6 (by decide) (by decide) (by decide)⟩
    | uncheckedMul => exact ⟨9, by decide, hOk 9 (by decide) (by decide) (by decide)⟩
    | uncheckedDiv => exact ⟨12, by decide, hOk 12 (by decide) (by decide) (by decide)⟩
    | uncheckedRem => exact ⟨15, by decide, hOk 15 (by decide) (by decide) (by decide)⟩
    | threeWayCompare => exact ⟨24, by decide, hOk 24 (by decide) (by decide) (by decide)⟩
    | sizeOfVal => exact ⟨37, by decide, hOk 37 (by decide) (by decide) (by decide)⟩
    | alignOfVal => exact ⟨43, by decide, hOk 43 (by decide) (by decide) (by decide)⟩

/-- Explicit pin tying `step_call_nonAnnealIntrinsic_miri_unsupported` directly to any
`Stage1ExtraIntrinsic` binary call in `Step.step`. -/
theorem lm_stage1_extra_intrinsic_unlowered_step_fails_closed
    (k : Stage1ExtraIntrinsic)
    {body : CapturedMir} {s : MachineState} {m : AnnealStepState} {allocMap : List AllocMapEntry}
    (hstate : StateRelLM3_1 body s m allocMap)
    {bb : BasicBlockData}
    (hbb : Trusted.Sequence.get? body.basicBlocks s.frame.blockIdx = some bb)
    (hstmt_none : Trusted.Sequence.get? bb.statements s.frame.stmtIdx = none)
    {argKind : RigidTy} {c : ConstOperand} {op₁ op₂ : MirAst.Operand} {dstIdx : Local}
    {targetBb : BasicBlockIdx} {unwind : UnwindAction}
    (hterm : bb.terminator.kind = .call (.constant c) [op₁, op₂] ⟨dstIdx, []⟩ (some targetBb) unwind)
    (hc : c.ty.kind = .fnDef k.defPath [argKind])
    (hval : c.val = .zeroSized)
    {ty₁ ty₂ : Ty}
    (hop₁ : ∀ tf, m.stack.frames = #[tf] → WellTypedScalarOperand body tf op₁ ty₁)
    (hop₂ : ∀ tf, m.stack.frames = #[tf] → WellTypedScalarOperand body tf op₂ ty₂)
    (hprim₁ : IsPrimScalarTy ty₁) (hprim₂ : IsPrimScalarTy ty₂)
    {vs : List Value} {locals' : List LocalSlot}
    (hops_ok : evalOperands s.frame.locals [op₁, op₂] s.memory.borrows s.memory.globals
      body.layouts s.memory.callerLocals = .ok vs locals')
    {dstDecl : LocalDecl} (hdst : Trusted.Sequence.get? body.localDecls dstIdx = some dstDecl) :
    ∃ m',
      Miri.Interpreter.Step.step (annealStepHooks body.localDecls body.layouts) () m =
        (m', .error (.unsupported "call of a function other than an AnnealIntrinsic is outside Anneal's intrinsic fragment")) :=
  step_call_nonAnnealIntrinsic_miri_unsupported hstate hbb hstmt_none hterm hc hval
    (Stage1ExtraIntrinsic.classify_eq k).2.2 hop₁ hop₂ hprim₁ hprim₂ hops_ok hdst

end UniversalLaws

/-! ## §4. Capstone -/

/-- **Episode 1 LeanMiri capstone**: packages the 120-cell vendored Miri table, fail-closed range,
exact mode-sensitivity (only Case `51`), 120-cell Trusted table, full cross-authority agreement,
all 3 companions, universal `D1`/`D2`/`D3`/`D4` symbolic theorems, and the exhaustive 15/15
`Stage1ExtraIntrinsic` closure pinning `CallLM4_2`. -/
theorem ep1_lean_miri_stage1_extra_intrinsics_capstone :
    type_of% lmS1Observe_table ∧
    type_of% lmS1Observe_out_of_range ∧
    type_of% lmS1Observe_mode_sensitivity ∧
    type_of% lmS1TrustedObserve_table ∧
    type_of% lmS1TrustedObserve_out_of_range ∧
    type_of% lmS1TrustedObserve_mode_sensitivity ∧
    type_of% lmS1_trusted_agreement ∧
    type_of% lmS1Trusted_companions ∧
    type_of% lmS1_companions ∧
    type_of% lm_honest_unsupported_boundary_reasons ∧
    type_of% lm_ub_failure_reason_locks ∧
    type_of% lm_slice_ub_reason_mode_invariance ∧
    type_of% @lm_d1_all_10_ops_universal_correspondence ∧
    type_of% @lm_threeWayCompare_int_correspondence ∧
    type_of% lm_threeWayCompare_char_correspondence ∧
    type_of% lm_scalar_toChar_iff ∧
    type_of% lm_threeWayCompare_total_order_and_repeatability ∧
    type_of% @lm_threeWayCompare_int_total_order_laws ∧
    type_of% lm_threeWayCompare_char_total_order_laws ∧
    type_of% lm_dynamicLayout_slice_and_foreign_correspondence ∧
    type_of% lm_dynamicLayout_str_and_dyn_correspondence ∧
    type_of% lm_d4_rawPtr_and_slice_universal ∧
    type_of% @lm_d4_null_slice_ptr_and_runtime_checks ∧
    type_of% lm_all_15_stage1_extra_intrinsics_covered ∧
    type_of% @lm_stage1_extra_intrinsic_unlowered_step_fails_closed ∧
    lmS1CaseCount = s1FixtureCaseCount :=
  ⟨lmS1Observe_table, lmS1Observe_out_of_range, lmS1Observe_mode_sensitivity,
   lmS1TrustedObserve_table, lmS1TrustedObserve_out_of_range, lmS1TrustedObserve_mode_sensitivity,
   lmS1_trusted_agreement, lmS1Trusted_companions, lmS1_companions,
   lm_honest_unsupported_boundary_reasons, lm_ub_failure_reason_locks,
   lm_slice_ub_reason_mode_invariance,
   @lm_d1_all_10_ops_universal_correspondence, @lm_threeWayCompare_int_correspondence,
   lm_threeWayCompare_char_correspondence, lm_scalar_toChar_iff,
   lm_threeWayCompare_total_order_and_repeatability,
   @lm_threeWayCompare_int_total_order_laws, lm_threeWayCompare_char_total_order_laws,
   lm_dynamicLayout_slice_and_foreign_correspondence, lm_dynamicLayout_str_and_dyn_correspondence,
   lm_d4_rawPtr_and_slice_universal, @lm_d4_null_slice_ptr_and_runtime_checks,
   lm_all_15_stage1_extra_intrinsics_covered, @lm_stage1_extra_intrinsic_unlowered_step_fails_closed,
   rfl⟩

/-! ## §5. Root-Isolation, Bridge-Reality, Independence, and Axiom Audit -/

section AxiomAudit
open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- 1. Strict root isolation: ZERO `MiniRustSpec.*` and ZERO `Anneal.*` imports, even transitively!
  for modName in env.header.moduleNames do
    if (`MiniRustSpec).isPrefixOf modName || (`Anneal).isPrefixOf modName then
      throwError "import-isolation violation: {modName} must not be imported by LeanMiriSpec.Stage1ExtraIntrinsicsLM"
  let ns := `LeanMiriSpec.Stage1ExtraIntrinsicsLM
  -- 2. Bridge-reality audit: our theorems transitively reach REAL vendored `Miri.*` constants.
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
  let bridgeReq : List (Lean.Name × Lean.Name) :=
    [ (ns ++ `lmS1Observe, `Miri.Interpreter.Intrinsics.arithmetic),
      (ns ++ `lmS1Observe, `Miri.Interpreter.Intrinsics.eval),
      (ns ++ `lmS1Observe, `Miri.Interpreter.ScalarOps.binary),
      (ns ++ `lmS1Observe, `Miri.Interpreter.IntegerOps.binary),
      (ns ++ `lmS1Observe, `Miri.Interpreter.IntegerOps.binaryChar),
      (ns ++ `lmS1Observe, `Miri.Interpreter.DynamicLayout.sizeAndAlignFromMeta),
      (ns ++ `lmS1Observe, `Miri.Interpreter.evalOperand),
      (ns ++ `lmS1Observe, `Miri.Interpreter.Call.initStackFrame),
      (ns ++ `lmS1Observe, `Miri.Interpreter.Step.step),
      (ns ++ `lmS1Observe, `Miri.Interpreter.ControlFlow.evalTerminator),
      (ns ++ `lmS1Observe, `Miri.Interpreter.OpTy.len),
      (ns ++ `lmS1Observe, `Miri.Interpreter.projectIndex),
      (ns ++ `lmS1Observe, `Miri.Interpreter.ValidityMachine.checkPointerAccess),
      (ns ++ `lmS1Observe, `Miri.Interpreter.ValidityMachine.checkPointerAlign),
      (ns ++ `lmS1Observe, `Miri.Memory.Validity.checkScalar),
      (ns ++ `lmS1Observe, `Miri.Memory.Allocation.writeScalar),
      (ns ++ `lmS1Observe, `Miri.Memory.Allocation.readScalar),
      (ns ++ `lmS1Observe, `Miri.Memory.Scalar.fromMaybePointer),
      (ns ++ `lmS1Observe, `Miri.Memory.Scalar.toPointer),
      (ns ++ `lmS1Observe, `Miri.Memory.Allocation.writeUninit),
      (ns ++ `lmS1Observe, `Miri.TreeBorrows.RetagPipeline.retagPointerValue),
      (ns ++ `lmS1Observe, `Miri.TreeBorrows.MachineMemoryHooks.beforeMemoryWrite),
      (ns ++ `lmS1Observe, `Miri.TreeBorrows.GlobalState.endCall),
      (ns ++ `lmS1TrustedObserve, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn),
      (ns ++ `lm_scalar_toChar_iff, `Miri.Memory.Scalar.toChar),
      (ns ++ `lm_all_15_stage1_extra_intrinsics_covered, `LeanMiriSpec.Correspondence.Stage1ExtraIntrinsic.classify_eq),
      (ns ++ `lm_stage1_extra_intrinsic_unlowered_step_fails_closed, `LeanMiriSpec.Correspondence.step_call_nonAnnealIntrinsic_miri_unsupported) ]
  for (root, req) in bridgeReq do
    unless (reachFrom root).contains req do
      throwError "shadow-evaluator audit: {root} does not reach real {req}"
  -- 3. Authority independence: `lmS1Observe` MUST NOT invoke Trusted `stepMirFn`!
  if (reachFrom (ns ++ `lmS1Observe)).contains `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn then
    throwError "authority-independence violation: lmS1Observe reaches Trusted stepMirFn"
  if (reachFrom (ns ++ `lmS1TrustedObserve)).contains `Miri.Interpreter.Step.step then
    throwError "authority-independence violation: lmS1TrustedObserve reaches Miri Step.step"
  -- 4. Standard-3-axiom purity across every declaration in the module, zero sorryAx/ofReduceBool.
  let mut theorems : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    for a in ← liftCoreM <| Lean.collectAxioms c do
      if a == ``sorryAx then throwError "{c} depends on sorryAx"
      if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
        throwError "{c} depends on forbidden axiom {a}"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "{c} depends on non-standard axiom {a}"
    if ns.isPrefixOf c && !c.isInternal then
      if let .thmInfo _ := info then
        theorems := theorems + 1
  if theorems < 18 then
    throwError "axiom audit vacuous: only {theorems} theorems seen"

end AxiomAudit

end LeanMiriSpec.Stage1ExtraIntrinsicsLM
