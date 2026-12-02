/-
Copyright 2026 The Fuchsia Authors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Lean
import Trusted
import Trusted.Rustc.V2026_06_01.MirSemantics.Machine
import Trusted.Rustc.V2026_08_01.MirSemantics.Machine
import MiniRustSpec.AtomicIntrinsicsMR
import Anneal.Mir.AtomicIntrinsicsDualSpec

/-!
# Episode 2 Trusted 3-Way Triangle Closure Bundle (`Anneal.Mir.AtomicTrustedTriangleBundle`)

Closes the full 3-way verification triangle (`Trusted V2026_06_01` ×
`Trusted V2026_08_01` × `MiniRust d821c6e3` × `LeanMiri`) across:

1. **§1 Canonical 28-Case Execution (`0..27`)**: `trustedV06AtomicObserve` and
   `trustedV08AtomicObserve` build real `CapturedMir` bodies with real
   `TerminatorKind.call` terminators targeting `core::intrinsics::atomic_*`
   (carrying evaluated `ConstOperand.constArgs` atomic orderings), directly step
   `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn` and
   `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn`, and project the resulting
   return value and post-state memory into `AtomicAccessOutcome` (zero mocks
   and zero shadow evaluators). Because `Trusted.MirSemantics` has no
   Tree-Borrows-off toggle (`atomicWriteBorrows?` always checks `BorrowEntry.perm`),
   Cases `23..27` encode `.basic` with writable `.unique` borrow permission
   (matching MiniRust's untagged `BasicMemory` pointer) and `.treeBorrows` with
   `.frozen` borrow permission (matching MiniRust's `Frozen` shared retag).
2. **§2 3-Way Triangle Closure (Kernel-Checked via `decide +kernel` / Algebra)**:
   - `Trusted V06 == Trusted V08 == LeanMiri` across all `56` cells
     (`2 modes × 28 cases`);
   - exact 3-way agreement (`Trusted == MiniRust == LeanMiri`) across all `24`
     agreement cases (`0..14`, `17..20`, `23..27`, including the 5-case Tree
     Borrows `Frozen` mode-sensitivity block) and all `49/56` non-diverging cells;
   - exact pinning of all `7/56` divergence cells (`Trusted == LeanMiri ≠ MiniRust`
     on wrapping-overflow `15..16` in both modes, read-only store `21` in `.basic`,
     and read-only failing compare-exchange `22` in both modes), lifted through the
     choice-free `atomicOutcomeCodec`.
3. **§3 Extended Ground-Semantics Witnesses (`V06` + `V08` Lockstep)**:
   - all `9` additional `core::intrinsics::atomic_*` intrinsics (`atomic_xchg`,
     `atomic_nand`, signed `atomic_min`/`atomic_max`, unsigned `atomic_umin`/`atomic_umax`,
     `atomic_cxchgweak` mismatch / `.frozen` match UB / writable match unsupported,
     `atomic_fence`, `atomic_singlethreadfence`), invalid orderings
     (`atomic_load::<Release>`, `atomic_store::<Acquire>`), and in-bounds
     16-aligned mutable `u128` `atomic_load`;
   - real `zerocopy/src/impls.rs` atomic shapes & `!Freeze` interior-mutability
     retagging (`Atomic<u32>`, `AtomicBool`, `AtomicPtr<u8>` via
     `rigidTyIsFreeze = false` -> `TreeBorrowPerm.cell`);
   - `.rodata` zero-sized `&mut` `14`-case (`0..13`) `V06`+`V08` lockstep bundle,
     including `zerocopy/src/lib.rs:7442` `<[()]>::mut_from_bytes_with_elems(&mut [][..], 3)`
     promoted `&mut []` -> `&mut [()]` (`len = 3`), `*r = ()` zero-byte stores,
     non-zero `.rodata` write UB, misaligned `Align8Zst` UB, null slice/thin UB,
     and uninhabited `&mut [!]` (`len = 1`) UB.
4. **§4 Capstone & Audit**: `ep2_atomic_trusted_triangle_capstone` plus trailing
   `run_cmd` enforcing strict root import isolation (zero `Miri.*` /
   `LeanMiriSpec.*` imports), per-observer bridge-reality reachability to real
   `Trusted.Rustc.V2026_{06,08}_01.MirSemantics.stepMirFn`, clean Lean kernel
   axioms (`propext`, `Classical.choice`, `Quot.sound` only across every
   declaration in `env.constants.map₂`), and non-vacuous theorem-count coverage.
-/

namespace Anneal.Mir.AtomicTrustedTriangleBundle

set_option Elab.async false

open Anneal.Mir.AtomicIntrinsicsDualSpec

/-! ## §0. Shared Declarative Case Specifications & Auxiliary Outcome Domains -/

/-- Declarative MIR stimulus specification shared identically by `V2026_06_01` and
`V2026_08_01` lowering runners (`§1` and `§3A`). -/
private structure AtomicCaseSpec : Type where
  defPath : String
  opKind : AtomicOpKind
  elemWidth : AtomicScalarWidth
  localWidth : AtomicScalarWidth
  signed : Bool := false
  isGlobal : Bool := false
  frozen : Bool := false
  isFence : Bool := false
  initBits : Nat := 0
  offsetBytes : Nat := 0
  constArgs : List (Option Nat)
  arg1Bits : Option Nat := .none
  arg2Bits : Option Nat := .none

private def atomicOpDefPath : AtomicOpKind → String
  | .load => "core::intrinsics::atomic_load"
  | .store => "core::intrinsics::atomic_store"
  | .cxchg => "core::intrinsics::atomic_cxchg"
  | .cxchgWeak => "core::intrinsics::atomic_cxchgweak"
  | .xadd => "core::intrinsics::atomic_xadd"
  | .xsub => "core::intrinsics::atomic_xsub"
  | .bitAnd => "core::intrinsics::atomic_and"
  | .bitOr => "core::intrinsics::atomic_or"
  | .bitXor => "core::intrinsics::atomic_xor"
  | .nand => "core::intrinsics::atomic_nand"
  | .min => "core::intrinsics::atomic_min"
  | .umin => "core::intrinsics::atomic_umin"
  | .max => "core::intrinsics::atomic_max"
  | .umax => "core::intrinsics::atomic_umax"
  | .xchg => "core::intrinsics::atomic_xchg"
  | .fence => "core::intrinsics::atomic_fence"
  | .singleThreadFence => "core::intrinsics::atomic_singlethreadfence"

private def mkCanonicalSpec
    (kind : AtomicOpKind)
    (elemW : AtomicScalarWidth)
    (initBits : Nat)
    (ord : List (Option Nat))
    (arg1 : Option Nat := .none)
    (arg2 : Option Nat := .none)
    (localW : AtomicScalarWidth := elemW)
    (off : Nat := 0)
    (isGlobal : Bool := false)
    (frozen : Bool := false) :
    AtomicCaseSpec where
  defPath := atomicOpDefPath kind
  opKind := kind
  elemWidth := elemW
  localWidth := localW
  isGlobal := isGlobal
  frozen := frozen
  initBits := initBits
  offsetBytes := off
  constArgs := ord
  arg1Bits := arg1
  arg2Bits := arg2

private def canonicalAtomicCaseSpec (m : AtomicMemoryMode) (idx : Nat) : Option AtomicCaseSpec :=
  let tbFrozen := match m with | .basic => false | .treeBorrows => true
  match idx with
  | 0 => .some (mkCanonicalSpec .load .w8 200 [.some 0])
  | 1 => .some (mkCanonicalSpec .store .w8 0 [.some 4] (.some 200))
  | 2 => .some (mkCanonicalSpec .load .w16 48879 [.some 0])
  | 3 => .some (mkCanonicalSpec .store .w16 0 [.some 4] (.some 48879))
  | 4 => .some (mkCanonicalSpec .load .w32 3735928559 [.some 0])
  | 5 => .some (mkCanonicalSpec .store .w32 0 [.some 4] (.some 3735928559))
  | 6 => .some (mkCanonicalSpec .load .w64 81985529216486895 [.some 0])
  | 7 => .some (mkCanonicalSpec .store .w64 0 [.some 4] (.some 81985529216486895))
  | 8 => .some (mkCanonicalSpec .cxchg .w32 5 [.some 4, .some 4] (.some 5) (.some 9))
  | 9 => .some (mkCanonicalSpec .cxchg .w32 5 [.some 4, .some 4] (.some 6) (.some 9))
  | 10 => .some (mkCanonicalSpec .xadd .w32 5 [.some 4] (.some 3))
  | 11 => .some (mkCanonicalSpec .xsub .w32 5 [.some 4] (.some 2))
  | 12 => .some (mkCanonicalSpec .bitAnd .w32 5 [.some 4] (.some 4))
  | 13 => .some (mkCanonicalSpec .bitOr .w32 5 [.some 4] (.some 2))
  | 14 => .some (mkCanonicalSpec .bitXor .w32 5 [.some 4] (.some 1))
  | 15 => .some (mkCanonicalSpec .xadd .w32 4294967295 [.some 4] (.some 1))
  | 16 => .some (mkCanonicalSpec .xsub .w32 0 [.some 4] (.some 1))
  | 17 => .some (mkCanonicalSpec .load .w32 5 [.some 0] .none .none .w32 1)
  | 18 => .some (mkCanonicalSpec .load .w128 5 [.some 0] .none .none .w32 0)
  | 19 => .some (mkCanonicalSpec .load .w32 5 [.some 0] .none .none .w32 8)
  | 20 => .some (mkCanonicalSpec .load .w32 5 [.some 0] .none .none .w32 0 true false)
  | 21 => .some (mkCanonicalSpec .store .w32 5 [.some 4] (.some 9) .none .w32 0 true false)
  | 22 => .some (mkCanonicalSpec .cxchg .w32 5 [.some 4, .some 4] (.some 6) (.some 9) .w32 0 true false)
  | 23 => .some (mkCanonicalSpec .load .w32 5 [.some 0] .none .none .w32 0 false tbFrozen)
  | 24 => .some (mkCanonicalSpec .cxchg .w32 5 [.some 4, .some 4] (.some 6) (.some 9) .w32 0 false tbFrozen)
  | 25 => .some (mkCanonicalSpec .store .w32 5 [.some 4] (.some 9) .none .w32 0 false tbFrozen)
  | 26 => .some (mkCanonicalSpec .xadd .w32 5 [.some 4] (.some 1) .none .w32 0 false tbFrozen)
  | 27 => .some (mkCanonicalSpec .cxchg .w32 5 [.some 4, .some 4] (.some 5) (.some 9) .w32 0 false tbFrozen)
  | _ => .none

/-- Observable outcome domain for extended §3 atomic intrinsic witnesses (`0..15`). -/
inductive ExtraAtomicOutcome : Type where
  | okUnit : ExtraAtomicOutcome
  | okScalar (retBits postBits : Nat) : ExtraAtomicOutcome
  | okCas (retBits : Nat) (succeeded : Bool) (postBits : Nat) : ExtraAtomicOutcome
  | ub : ExtraAtomicOutcome
  | unsupported : ExtraAtomicOutcome
  | stuck : ExtraAtomicOutcome
  deriving DecidableEq, Repr

/-- Number of extended atomic ground-semantics witnesses (`0..15`). -/
def extraAtomicCaseCount : Nat := 16

private def extraAtomicCaseSpec (idx : Nat) : Option AtomicCaseSpec :=
  match idx with
  | 0 => .some (mkCanonicalSpec .xchg .w32 5 [.some 4] (.some 9))
  | 1 => .some (mkCanonicalSpec .nand .w32 19 [.some 4] (.some 49))
  | 2 => .some { mkCanonicalSpec .min .w32 3 [.some 4] (.some 4294967291) with signed := true }
  | 3 => .some { mkCanonicalSpec .max .w32 4294967291 [.some 4] (.some 3) with signed := true }
  | 4 => .some (mkCanonicalSpec .umin .w32 3 [.some 4] (.some 4294967291))
  | 5 => .some (mkCanonicalSpec .umax .w32 3 [.some 4] (.some 4294967291))
  | 6 => .some (mkCanonicalSpec .cxchgWeak .w32 5 [.some 4, .some 4] (.some 6) (.some 9))
  | 7 => .some (mkCanonicalSpec .cxchgWeak .w32 5 [.some 4, .some 4] (.some 5) (.some 9) .w32 0 false true)
  | 8 => .some (mkCanonicalSpec .cxchgWeak .w32 5 [.some 4, .some 4] (.some 5) (.some 9))
  | 9 => .some { defPath := atomicOpDefPath .fence, opKind := .fence, elemWidth := .w32, localWidth := .w32, isFence := true, constArgs := [.some 4] }
  | 10 => .some { defPath := atomicOpDefPath .fence, opKind := .fence, elemWidth := .w32, localWidth := .w32, isFence := true, constArgs := [.some 0] }
  | 11 => .some { defPath := atomicOpDefPath .singleThreadFence, opKind := .singleThreadFence, elemWidth := .w32, localWidth := .w32, isFence := true, constArgs := [.some 2] }
  | 12 => .some { defPath := atomicOpDefPath .singleThreadFence, opKind := .singleThreadFence, elemWidth := .w32, localWidth := .w32, isFence := true, constArgs := [.some 0] }
  | 13 => .some (mkCanonicalSpec .load .w32 5 [.some 1])
  | 14 => .some (mkCanonicalSpec .store .w32 5 [.some 2] (.some 9))
  | 15 => .some (mkCanonicalSpec .load .w128 5 [.some 0])
  | _ => .none

/-- Expected table for all `16` extended ground-semantics atomic witnesses (`0..15`). -/
def extraAtomicExpected : Nat → ExtraAtomicOutcome
  | 0 => .okScalar 5 9
  | 1 => .okScalar 19 4294967278
  | 2 => .okScalar 3 4294967291
  | 3 => .okScalar 4294967291 3
  | 4 => .okScalar 3 3
  | 5 => .okScalar 3 4294967291
  | 6 => .okCas 5 false 5
  | 7 => .ub
  | 8 => .unsupported
  | 9 => .okUnit
  | 10 => .unsupported
  | 11 => .okUnit
  | 12 => .unsupported
  | 13 => .unsupported
  | 14 => .unsupported
  | 15 => .unsupported
  | _ => .unsupported

/-- Real `zerocopy/src/impls.rs` interior-mutable atomic wrapper shapes tested in `§3B`. -/
inductive ZerocopyCellKind : Type where
  | atomicU32
  | atomicBool
  | atomicPtrU8
  deriving DecidableEq, Repr

/-- Exhaustive list of `ZerocopyCellKind` witnesses. -/
def allZerocopyCellKinds : List ZerocopyCellKind :=
  [.atomicU32, .atomicBool, .atomicPtrU8]

theorem allZerocopyCellKinds_complete (k : ZerocopyCellKind) : k ∈ allZerocopyCellKinds := by
  cases k <;> simp [allZerocopyCellKinds]

/-- Outcome of retagging a shared reference `&Atomic*` (verifying `TreeBorrowPerm.cell`)
followed by atomic store and load back through that shared borrow. -/
inductive ZerocopyAtomicCellOutcome : Type where
  | okCellScalar (retBits postBits : Nat) : ZerocopyAtomicCellOutcome
  | okCellPtr (allocId offBytes : Nat) : ZerocopyAtomicCellOutcome
  | ub : ZerocopyAtomicCellOutcome
  | unsupported : ZerocopyAtomicCellOutcome
  | stuck : ZerocopyAtomicCellOutcome
  deriving DecidableEq, Repr

/-- Expected outcome for every `ZerocopyCellKind` witness. -/
def zerocopyCellExpected : ZerocopyCellKind → ZerocopyAtomicCellOutcome
  | .atomicU32 => .okCellScalar 9 9
  | .atomicBool => .okCellScalar 1 1
  | .atomicPtrU8 => .okCellPtr 50 4

/-- Observable outcome domain for `.rodata` zero-sized `&mut` execution (`§3C`, `0..13`). -/
inductive RodataZstOutcome : Type where
  | okZst : RodataZstOutcome
  | okSlice (len : Nat) : RodataZstOutcome
  | okScalar (bits : Nat) : RodataZstOutcome
  | ub : RodataZstOutcome
  | unsupported : RodataZstOutcome
  | stuck : RodataZstOutcome
  deriving DecidableEq, Repr

/-- Canonical `.rodata` ZST `&mut` case count (`0..13`). -/
def rodataCaseCount : Nat := 14

/-- Expected outcome table across all `14` `.rodata` zero-sized `&mut` cases (`0..13`):
- `0`: promoted `.rodata` `&mut [u8; 0]` -> unsize `&mut [u8]` (`len = 0`) + retag -> `.okSlice 0`
- `1`: `zerocopy/src/lib.rs:7442` `<[()]>::mut_from_bytes_with_elems(&mut [][..], 3)` -> `.okSlice 3`
- `2`: `.rodata` `&mut ()` retag + zero-byte store `*r = ()` -> `.okZst`
- `3`: `.rodata` `&mut [(); 3]` -> unsize `&mut [()]` (`len = 3`) + retag -> `.okSlice 3`
- `4`: `.rodata` `&mut [()]` (`len = 3`) element reborrow `&mut (*s)[1]` + `*e = ()` -> `.okZst`
- `5`: `.rodata` `&mut Align8Zst` on 8-aligned `.rodata` + retag + zero-byte store -> `.okZst`
- `6`: dangling non-null aligned `&mut ()` + retag + `*r = ()` -> `.okZst`
- `7`: `.rodata` `&mut [u8; 1]` -> unsize `&mut [u8]` (`len = 1`) -> `.ub`
- `8`: `.rodata` non-zero byte store `*r = 1u8` -> `.ub`
- `9`: `.rodata` `&mut u32` retag -> `.ub`
- `10`: misaligned `.rodata` `&mut Align8Zst` (offset `1`) retag -> `.ub`
- `11`: null `&mut [u8]` (`len = 0`) retag -> `.ub`
- `12`: null `&mut ()` store `*r = ()` -> `.ub`
- `13`: `.rodata` uninhabited `&mut [!]` (`len = 1`) retag -> `.ub` -/
def rodataExpectedOutcome : Nat → RodataZstOutcome
  | 0 => .okSlice 0
  | 1 => .okSlice 3
  | 2 => .okZst
  | 3 => .okSlice 3
  | 4 => .okZst
  | 5 => .okZst
  | 6 => .okZst
  | 7 => .ub
  | 8 => .ub
  | 9 => .ub
  | 10 => .ub
  | 11 => .ub
  | 12 => .ub
  | 13 => .ub
  | _ => .unsupported

/-! ## §1. Real `Trusted` V06 & V08 Runners Over `CapturedMir` + `stepMirFn` -/

namespace V06Runner

open Trusted.Rustc.V2026_06_01
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics

private def widthToRigidTy : AtomicScalarWidth → RigidTy
  | .w8 => .uint .u8
  | .w16 => .uint .u16
  | .w32 => .uint .u32
  | .w64 => .uint .u64
  | .w128 => .uint .u128

private def mkTy (kind : RigidTy) (layoutIdx : Nat := 0) : Ty :=
  { kind := kind, layoutIdx := layoutIdx }

private def unitTy : Ty := mkTy (.tuple .nil)
private def usizeTy : Ty := mkTy (.uint .usize)
private def boolTy : Ty := mkTy .bool
private def u8Ty : Ty := mkTy (.uint .u8)
private def u32Ty : Ty := mkTy (.uint .u32)

private def locPlace (l : Nat) (proj : List ProjectionElem := .nil) : Place :=
  { local_ := l, projection := proj }

private def mkDecl (ty : Ty) (m : Mutability := .mut) : LocalDecl :=
  { mutability := m, ty := ty, debugName := .none }

private def mkSt (kind : StatementKind) : Statement :=
  { kind := kind, span := "s" }

private def mkBb (stmts : List Statement) (term : TerminatorKind) : BasicBlockData :=
  { statements := stmts, terminator := { kind := term, span := "t" }, isCleanup := false }

private def defaultFnAbi : FnAbi :=
  { args := .nil
    ret := {
      layout := {
        size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
        fields := .arbitrary .nil .nil, variants := .single 0, isUninhabited := false
      }
      mode := .ignore
    }
    conv := .rust
    canUnwind := false }

private def mkMirBody
    (defPath : String)
    (decls : List LocalDecl)
    (argCount : Nat)
    (bbs : List BasicBlockData)
    (layouts : LayoutTable := emptyLayoutTable)
    (allocs : List CapturedAllocation := .nil) :
    CapturedMir :=
  { defPath := defPath
    phase := .runtimePostCleanup
    role := .subject
    argCount := argCount
    localDecls := decls
    basicBlocks := bbs
    fnAbi := defaultFnAbi
    layouts := layouts
    allocations := allocs }

private def constScalar (ty : Ty) (bits bytes : Nat) : Operand :=
  .constant { ty := ty, val := .scalar (.int ⟨bits, bytes⟩), constArgs := .nil }

private def constPtr (ty : Ty) (allocId off : Nat) : Operand :=
  .constant { ty := ty, val := .scalar (.ptr { allocId := allocId, offsetBytes := off } 8), constArgs := .nil }

private def constUnit (ty : Ty := unitTy) : Operand :=
  .constant { ty := ty, val := .zeroSized, constArgs := .nil }

private def intrinsicFnOperand
    (defPath : String)
    (typeArgs : List RigidTy)
    (constArgs : List (Option Nat)) :
    Operand :=
  .constant { ty := mkTy (.fnDef defPath typeArgs), val := .zeroSized, constArgs := constArgs }

private def roU32Alloc10 : CapturedAllocation :=
  { allocId := 10
    bytes := [.some 5, .some 0, .some 0, .some 0]
    relocations := .nil
    align := ⟨4⟩
    mutability := .not }

private def roEmptyAlloc10 : CapturedAllocation :=
  { allocId := 10, bytes := .nil, relocations := .nil, align := ⟨1⟩, mutability := .not }

private def roBytesAlloc11 : CapturedAllocation :=
  { allocId := 11
    bytes := [.some 42, .some 0, .some 0, .some 0]
    relocations := .nil
    align := ⟨4⟩
    mutability := .not }

private def roEmptyAlign8Alloc12 : CapturedAllocation :=
  { allocId := 12, bytes := .nil, relocations := .nil, align := ⟨8⟩, mutability := .not }

private def ro8Align8Alloc13 : CapturedAllocation :=
  { allocId := 13
    bytes := [.some 0, .some 0, .some 0, .some 0, .some 0, .some 0, .some 0, .some 0]
    relocations := .nil
    align := ⟨8⟩
    mutability := .not }

private inductive ExecResult : Type where
  | returned (preRetState : MachineState) (retVal : Value) (retMem : Memory)
  | ub
  | unsupported
  | outOfFuel

private def execMirToReturn (body : CapturedMir) : Nat → MachineState → ExecResult
  | 0, _ => .outOfFuel
  | fuel + 1, s =>
    match stepMirFn body s with
    | .tau (.running s') => execMirToReturn body fuel s'
    | .vis (.inr (.inl (.emit _))) k =>
      match k PUnit.unit with
      | .running s' => execMirToReturn body fuel s'
      | _ => .unsupported
    | .ret (.normal (retVal, retMem)) => .returned s retVal retMem
    | .vis (.inl (.fail .ub)) _ => .ub
    | .vis (.inl (.fail .unsupported)) _ => .unsupported
    | _ => .unsupported

private def buildAndRunAtomicSpec (spec : AtomicCaseSpec) : ExecResult :=
  let elemRigid : RigidTy := if spec.signed then .int .i32 else widthToRigidTy spec.elemWidth
  let localRigid : RigidTy := if spec.signed then .int .i32 else widthToRigidTy spec.localWidth
  let elemBytes := spec.elemWidth.bytes
  let localBytes := spec.localWidth.bytes
  let elemTy := mkTy elemRigid
  let localTy := mkTy localRigid
  let ptrMut : Mutability := match spec.opKind with | .load => .not | _ => .mut
  let ptrTy := mkTy (.rawPtr ptrMut elemRigid)
  let typeArgs : List RigidTy :=
    match spec.opKind with
    | .fence | .singleThreadFence => .nil
    | .xadd | .xsub | .bitAnd | .nand | .bitOr | .bitXor => [elemRigid, elemRigid]
    | _ => [elemRigid]
  let retTy : Ty :=
    match spec.opKind with
    | .store | .fence | .singleThreadFence => unitTy
    | .cxchg | .cxchgWeak => mkTy (.tuple [elemRigid, .bool])
    | _ => elemTy
  let argOps : List Operand :=
    if spec.isFence then
      .nil
    else
      let dstOp := .copy (locPlace 2)
      match spec.opKind with
      | .load => [dstOp]
      | .cxchg | .cxchgWeak =>
        let expOp := constScalar elemTy (spec.arg1Bits.getD 0) elemBytes
        let newOp := constScalar elemTy (spec.arg2Bits.getD 0) elemBytes
        [dstOp, expOp, newOp]
      | _ =>
        let rhsOp := constScalar elemTy (spec.arg1Bits.getD 0) elemBytes
        [dstOp, rhsOp]
  let fnOp := intrinsicFnOperand spec.defPath typeArgs spec.constArgs
  let decls : List LocalDecl :=
    if spec.isFence then [mkDecl unitTy]
    else [mkDecl retTy, mkDecl localTy, mkDecl ptrTy]
  let argCount : Nat := if spec.isFence then 0 else 2
  let allocs : List CapturedAllocation := if spec.isGlobal then [roU32Alloc10] else .nil
  let body :=
    mkMirBody "ep2::atomic_case" decls argCount
      [ mkBb .nil (.call fnOp argOps (locPlace 0) (.some 1) .terminate)
      , mkBb .nil .return_ ]
      emptyLayoutTable allocs
  let initArgs : List Value :=
    if spec.isFence then .nil
    else
      let allocId := if spec.isGlobal then 10 else 1
      [ .scalar ⟨spec.initBits, localBytes⟩
      , .ptr { allocId := allocId, offsetBytes := spec.offsetBytes } 8 ]
  let borrows : List BorrowEntry :=
    if spec.isGlobal || spec.isFence then .nil
    else
      [{ tag := 1
         targetLocal := 1
         targetProjection := .nil
         perm := if spec.frozen then .frozen else .unique
         rangeOffset := 0
         rangeLen := localBytes }]
  let baseS := initMachineState body initArgs
  let s0 : MachineState :=
    { baseS with
      memory := { baseS.memory with borrows := borrows, nextTag := if borrows.isEmpty then 1 else 2 } }
  execMirToReturn body 8 s0

private def extractPostBits
    (isGlobal : Bool)
    (elemBytes : Nat)
    (preRetState : MachineState)
    (retMem : Memory) :
    Option Nat :=
  if isGlobal then
    match lookupGlobalAlloc retMem.globals 10 with
    | .some alloc =>
      match readGlobalScalar alloc 0 elemBytes with
      | .some sc => .some sc.bits
      | .none => .none
    | .none => .none
  else
    match Trusted.Sequence.get? preRetState.frame.locals 1 with
    | .some (.init (.scalar sc)) => .some sc.bits
    | _ => .none

def observeCanonical (m : AtomicMemoryMode) (idx : Nat) : AtomicAccessOutcome :=
  match canonicalAtomicCaseSpec m idx with
  | .none => .invalidOrUnsupported
  | .some spec =>
    match buildAndRunAtomicSpec spec with
    | .ub => .ub
    | .unsupported => .invalidOrUnsupported
    | .outOfFuel => .specPanic
    | .returned preRetState retVal retMem =>
      match extractPostBits spec.isGlobal spec.elemWidth.bytes preRetState retMem with
      | .none => .specPanic
      | .some postBits =>
        match spec.opKind with
        | .store => .okStore postBits
        | .cxchg | .cxchgWeak =>
          match retVal with
          | .aggregate 0 [.scalar oldSc, .scalar succSc] =>
            .okCas oldSc.bits (!(Nat.beq succSc.bits 0)) postBits
          | _ => .specPanic
        | _ =>
          match retVal with
          | .scalar oldSc => .okScalar oldSc.bits postBits
          | _ => .specPanic

def observeExtraAtomic (idx : Nat) : ExtraAtomicOutcome :=
  match extraAtomicCaseSpec idx with
  | .none => .unsupported
  | .some spec =>
    match buildAndRunAtomicSpec spec with
    | .ub => .ub
    | .unsupported => .unsupported
    | .outOfFuel => .stuck
    | .returned preRetState retVal retMem =>
      if spec.isFence then
        match retVal with
        | .unit => .okUnit
        | _ => .stuck
      else
        match extractPostBits spec.isGlobal spec.elemWidth.bytes preRetState retMem with
        | .none => .stuck
        | .some postBits =>
          match spec.opKind with
          | .cxchg | .cxchgWeak =>
            match retVal with
            | .aggregate 0 [.scalar oldSc, .scalar succSc] =>
              .okCas oldSc.bits (!(Nat.beq succSc.bits 0)) postBits
            | _ => .stuck
          | _ =>
            match retVal with
            | .scalar oldSc => .okScalar oldSc.bits postBits
            | _ => .stuck

private def checkRetaggedCellPerm (preRetState : MachineState) : Bool :=
  match Trusted.Sequence.get? preRetState.frame.locals 2 with
  | .some (.init (.ptr p _)) =>
    match lookupBorrow preRetState.memory.borrows p.tag with
    | .some entry => match entry.perm with | .cell => true | _ => false
    | .none => false
  | _ => false

def observeZerocopyCell (k : ZerocopyCellKind) : ZerocopyAtomicCellOutcome :=
  let ptrMutU8 := mkTy (.rawPtr .mut (.uint .u8))
  let (cellKind, innerKind, initVal, newArgOp) :
      RigidTy × RigidTy × Value × Operand :=
    match k with
    | .atomicU32 =>
      ( .adt "core::sync::atomic::Atomic" [.uint .u32]
      , .uint .u32
      , .aggregate 0 [.aggregate 0 [.scalar ⟨5, 4⟩]]
      , constScalar u32Ty 9 4 )
    | .atomicBool =>
      ( .adt "core::sync::atomic::AtomicBool" .nil
      , .bool
      , .aggregate 0 [.aggregate 0 [.scalar ⟨0, 1⟩]]
      , constScalar boolTy 1 1 )
    | .atomicPtrU8 =>
      ( .adt "core::sync::atomic::AtomicPtr" [.uint .u8]
      , ptrMutU8.kind
      , .aggregate 0 [.aggregate 0 [.ptr { allocId := 40, offsetBytes := 0 } 8]]
      , constPtr ptrMutU8 50 4 )
  let cellTy := mkTy cellKind
  let refCellTy := mkTy (.ref .not cellKind)
  let rawMutInnerTy := mkTy (.rawPtr .mut innerKind)
  let retTy := mkTy innerKind
  let storeFn := intrinsicFnOperand "core::intrinsics::atomic_store" [innerKind] [.some 4]
  let loadFn := intrinsicFnOperand "core::intrinsics::atomic_load" [innerKind] [.some 0]
  let body :=
    mkMirBody "ep2::zerocopy_atomic_cell"
      [mkDecl retTy, mkDecl cellTy, mkDecl refCellTy, mkDecl rawMutInnerTy, mkDecl unitTy] 1
      [ mkBb
          [ mkSt (.storageLive 2)
          , mkSt (.assign (locPlace 2) (.ref .shared (locPlace 1)))
          , mkSt (.retag .default (locPlace 2))
          , mkSt (.storageLive 3)
          , mkSt (.assign (locPlace 3) (.cast .ptrToPtr (.copy (locPlace 2)) rawMutInnerTy))
          , mkSt (.storageLive 4) ]
          (.call storeFn [.copy (locPlace 3), newArgOp] (locPlace 4) (.some 1) .terminate)
      , mkBb .nil (.call loadFn [.copy (locPlace 3)] (locPlace 0) (.some 2) .terminate)
      , mkBb .nil .return_ ]
  match execMirToReturn body 16 (initMachineState body [initVal]) with
  | .ub => .ub
  | .unsupported => .unsupported
  | .outOfFuel => .stuck
  | .returned preRetState retVal _ =>
    if !(checkRetaggedCellPerm preRetState) then .stuck
    else
      match k, retVal, Trusted.Sequence.get? preRetState.frame.locals 1 with
      | .atomicPtrU8, .ptr retP _, .some (.init (.aggregate 0 [.aggregate 0 [.ptr postP _]])) =>
        if Nat.beq retP.allocId postP.allocId && Nat.beq retP.offsetBytes postP.offsetBytes then
          .okCellPtr postP.allocId postP.offsetBytes
        else .stuck
      | _, .scalar retSc, .some (.init (.aggregate 0 [.aggregate 0 [.scalar postSc]])) =>
        .okCellScalar retSc.bits postSc.bits
      | _, _, _ => .stuck

private def align8ZstLayouts : LayoutTable :=
  let u8Layout : TypeLayout :=
    { size := ⟨1⟩, align := ⟨1⟩
      backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 })
      fields := .primitive, variants := .single 0, isUninhabited := false }
  let refAlign8Layout : TypeLayout :=
    { size := ⟨8⟩, align := ⟨8⟩
      backendRepr := .scalar (.initialized (.pointer 0) { start := 0, end_ := 18446744073709551615 })
      fields := .primitive, variants := .single 0, isUninhabited := false
      fieldLayouts := [2] }
  let align8Layout : TypeLayout :=
    { size := ⟨0⟩, align := ⟨8⟩
      backendRepr := .memory, fields := .arbitrary .nil .nil
      variants := .single 0, isUninhabited := false }
  { pointerBits := 64, isLittleEndian := true, entries := [u8Layout, refAlign8Layout, align8Layout] }

private def evalRodataBody (body : CapturedMir) (args : List Value) : RodataZstOutcome :=
  match execMirToReturn body 16 (initMachineState body args) with
  | .ub => .ub
  | .unsupported => .unsupported
  | .outOfFuel => .stuck
  | .returned _ retVal _ =>
    match retVal with
    | .unit => .okZst
    | .scalar sc => .okScalar sc.bits
    | .aggregate 0 [.ptr _ _, .scalar lenSc] => .okSlice lenSc.bits
    | _ => .stuck

def observeRodataZst (idx : Nat) : RodataZstOutcome :=
  let arr0U8Ty := mkTy (.ref .mut (.array (.uint .u8) 0))
  let sliceU8Ty := mkTy (.ref .mut (.slice (.uint .u8)))
  let rawMutUnitTy := mkTy (.rawPtr .mut (.tuple .nil))
  let sliceUnitKind : RigidTy := .slice (.tuple .nil)
  let rawMutSliceUnitTy := mkTy (.rawPtr .mut sliceUnitKind)
  let refMutSliceUnitTy := mkTy (.ref .mut sliceUnitKind)
  let refMutUnitTy := mkTy (.ref .mut (.tuple .nil))
  let align8Kind : RigidTy := .adt "Align8Zst" .nil
  let refMutAlign8Ty := mkTy (.ref .mut align8Kind) 1
  let align8Ty := mkTy align8Kind 2
  match idx with
  | 0 =>
    let body :=
      mkMirBody "ep2::rodata_0" [mkDecl sliceU8Ty, mkDecl arr0U8Ty] 1
        [ mkBb
            [ mkSt (.assign (locPlace 0) (.cast (.pointerCoercion "Unsize") (.move (locPlace 1)) sliceU8Ty))
            , mkSt (.retag .default (locPlace 0)) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.ptr { allocId := 10, offsetBytes := 0 } 8]
  | 1 =>
    -- `zerocopy/src/lib.rs:7442`: `<[()]>::mut_from_bytes_with_elems(&mut [][..], 3)`
    let body :=
      mkMirBody "ep2::rodata_1_mut_from_bytes"
        [mkDecl refMutSliceUnitTy, mkDecl arr0U8Ty, mkDecl sliceU8Ty, mkDecl rawMutUnitTy, mkDecl rawMutSliceUnitTy] 1
        [ mkBb
            [ mkSt (.storageLive 2)
            , mkSt (.assign (locPlace 2) (.cast (.pointerCoercion "Unsize") (.move (locPlace 1)) sliceU8Ty))
            , mkSt (.storageLive 3)
            , mkSt (.assign (locPlace 3) (.cast .ptrToPtr (.move (locPlace 2)) rawMutUnitTy))
            , mkSt (.storageLive 4)
            , mkSt (.assign (locPlace 4) (.aggregate (.rawPtr (mkTy sliceUnitKind) .mut) [.move (locPlace 3), constScalar usizeTy 3 8]))
            , mkSt (.assign (locPlace 0) (.ref (.mut false) (locPlace 4 [.deref])))
            , mkSt (.retag .default (locPlace 0)) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.ptr { allocId := 10, offsetBytes := 0 } 8]
  | 2 =>
    let body :=
      mkMirBody "ep2::rodata_2" [mkDecl unitTy, mkDecl refMutUnitTy] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 1 [.deref]) (.use (constUnit unitTy)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.ptr { allocId := 10, offsetBytes := 0 } 8]
  | 3 =>
    let arr3UnitTy := mkTy (.ref .mut (.array (.tuple .nil) 3))
    let body :=
      mkMirBody "ep2::rodata_3" [mkDecl refMutSliceUnitTy, mkDecl arr3UnitTy] 1
        [ mkBb
            [ mkSt (.assign (locPlace 0) (.cast (.pointerCoercion "Unsize") (.move (locPlace 1)) refMutSliceUnitTy))
            , mkSt (.retag .default (locPlace 0)) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.ptr { allocId := 10, offsetBytes := 0 } 8]
  | 4 =>
    let body :=
      mkMirBody "ep2::rodata_4" [mkDecl unitTy, mkDecl refMutSliceUnitTy, mkDecl refMutUnitTy] 1
        [ mkBb
            [ mkSt (.storageLive 2)
            , mkSt (.assign (locPlace 2) (.ref (.mut false) (locPlace 1 [.deref, .constantIndex 1 3 false])))
            , mkSt (.retag .default (locPlace 2))
            , mkSt (.assign (locPlace 2 [.deref]) (.use (constUnit unitTy)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.aggregate 0 [.ptr { allocId := 10, offsetBytes := 0 } 8, .scalar ⟨3, 8⟩]]
  | 5 =>
    let body :=
      mkMirBody "ep2::rodata_5" [mkDecl unitTy, mkDecl refMutAlign8Ty] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 1 [.deref]) (.use (constUnit align8Ty)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        align8ZstLayouts [roEmptyAlign8Alloc12]
    evalRodataBody body [.ptr { allocId := 12, offsetBytes := 0 } 8]
  | 6 =>
    let body :=
      mkMirBody "ep2::rodata_6" [mkDecl unitTy, mkDecl refMutUnitTy] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 1 [.deref]) (.use (constUnit unitTy)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
    evalRodataBody body [.ptr { allocId := 99, offsetBytes := 8 } 8]
  | 7 =>
    let arr1U8Ty := mkTy (.ref .mut (.array (.uint .u8) 1))
    let body :=
      mkMirBody "ep2::rodata_7" [mkDecl sliceU8Ty, mkDecl arr1U8Ty] 1
        [ mkBb
            [ mkSt (.assign (locPlace 0) (.cast (.pointerCoercion "Unsize") (.move (locPlace 1)) sliceU8Ty)) ]
            .return_ ]
        emptyLayoutTable [roBytesAlloc11]
    evalRodataBody body [.ptr { allocId := 11, offsetBytes := 0 } 8]
  | 8 =>
    let refMutU8Ty := mkTy (.ref .mut (.uint .u8))
    let body :=
      mkMirBody "ep2::rodata_8" [mkDecl unitTy, mkDecl refMutU8Ty] 1
        [ mkBb
            [ mkSt (.assign (locPlace 1 [.deref]) (.use (constScalar u8Ty 1 1)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roBytesAlloc11]
    evalRodataBody body [.ptr { allocId := 11, offsetBytes := 0 } 8]
  | 9 =>
    let refMutU32Ty := mkTy (.ref .mut (.uint .u32))
    let body :=
      mkMirBody "ep2::rodata_9" [mkDecl unitTy, mkDecl refMutU32Ty] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roBytesAlloc11]
    evalRodataBody body [.ptr { allocId := 11, offsetBytes := 0 } 8]
  | 10 =>
    let body :=
      mkMirBody "ep2::rodata_10" [mkDecl unitTy, mkDecl refMutAlign8Ty] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        align8ZstLayouts [ro8Align8Alloc13]
    evalRodataBody body [.ptr { allocId := 13, offsetBytes := 1 } 8]
  | 11 =>
    let body :=
      mkMirBody "ep2::rodata_11" [mkDecl unitTy, mkDecl sliceU8Ty] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
    evalRodataBody body [.aggregate 0 [.ptr { allocId := 0, offsetBytes := 0 } 8, .scalar ⟨0, 8⟩]]
  | 12 =>
    let body :=
      mkMirBody "ep2::rodata_12" [mkDecl unitTy, mkDecl refMutUnitTy] 1
        [ mkBb
            [ mkSt (.assign (locPlace 1 [.deref]) (.use (constUnit unitTy)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
    evalRodataBody body [.ptr { allocId := 0, offsetBytes := 0 } 8]
  | 13 =>
    let refMutNeverSliceTy := mkTy (.ref .mut (.slice .never))
    let body :=
      mkMirBody "ep2::rodata_13" [mkDecl unitTy, mkDecl refMutNeverSliceTy] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.aggregate 0 [.ptr { allocId := 10, offsetBytes := 0 } 8, .scalar ⟨1, 8⟩]]
  | _ => .unsupported

def observeUninhabitedSlice (len : Nat) : RodataZstOutcome :=
  let refMutNeverSliceTy := mkTy (.ref .mut (.slice .never))
  let body :=
    mkMirBody "ep2::rodata_never_slice" [mkDecl refMutNeverSliceTy, mkDecl refMutNeverSliceTy] 1
      [ mkBb
          [ mkSt (.retag .default (locPlace 1))
          , mkSt (.assign (locPlace 0) (.use (.move (locPlace 1)))) ]
          .return_ ]
      emptyLayoutTable [roEmptyAlloc10]
  evalRodataBody body [.aggregate 0 [.ptr { allocId := 10, offsetBytes := 0 } 8, .scalar ⟨len, 8⟩]]

end V06Runner

namespace V08Runner

open Trusted.Rustc.V2026_08_01
open Trusted.Rustc.V2026_08_01.Layout
open Trusted.Rustc.V2026_08_01.MirAst
open Trusted.Rustc.V2026_08_01.MirSemantics

private def widthToRigidTy : AtomicScalarWidth → RigidTy
  | .w8 => .uint .u8
  | .w16 => .uint .u16
  | .w32 => .uint .u32
  | .w64 => .uint .u64
  | .w128 => .uint .u128

private def mkTy (kind : RigidTy) (layoutIdx : Nat := 0) : Ty :=
  { kind := kind, layoutIdx := layoutIdx }

private def unitTy : Ty := mkTy (.tuple .nil)
private def usizeTy : Ty := mkTy (.uint .usize)
private def boolTy : Ty := mkTy .bool
private def u8Ty : Ty := mkTy (.uint .u8)
private def u32Ty : Ty := mkTy (.uint .u32)

private def locPlace (l : Nat) (proj : List ProjectionElem := .nil) : Place :=
  { local_ := l, projection := proj }

private def mkDecl (ty : Ty) (m : Mutability := .mut) : LocalDecl :=
  { mutability := m, ty := ty, debugName := .none }

private def mkSt (kind : StatementKind) : Statement :=
  { kind := kind, span := "s" }

private def mkBb (stmts : List Statement) (term : TerminatorKind) : BasicBlockData :=
  { statements := stmts, terminator := { kind := term, span := "t" }, isCleanup := false }

private def defaultFnAbi : FnAbi :=
  { args := .nil
    ret := {
      layout := {
        size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
        fields := .arbitrary .nil .nil, variants := .single 0, isUninhabited := false
      }
      mode := .ignore
    }
    conv := .rust
    canUnwind := false }

private def mkMirBody
    (defPath : String)
    (decls : List LocalDecl)
    (argCount : Nat)
    (bbs : List BasicBlockData)
    (layouts : LayoutTable := emptyLayoutTable)
    (allocs : List CapturedAllocation := .nil) :
    CapturedMir :=
  { defPath := defPath
    phase := .runtimePostCleanup
    role := .subject
    argCount := argCount
    localDecls := decls
    basicBlocks := bbs
    fnAbi := defaultFnAbi
    layouts := layouts
    allocations := allocs }

private def constScalar (ty : Ty) (bits bytes : Nat) : Operand :=
  .constant { ty := ty, val := .scalar (.int ⟨bits, bytes⟩), constArgs := .nil }

private def constPtr (ty : Ty) (allocId off : Nat) : Operand :=
  .constant { ty := ty, val := .scalar (.ptr { allocId := allocId, offsetBytes := off } 8), constArgs := .nil }

private def constUnit (ty : Ty := unitTy) : Operand :=
  .constant { ty := ty, val := .zeroSized, constArgs := .nil }

private def intrinsicFnOperand
    (defPath : String)
    (typeArgs : List RigidTy)
    (constArgs : List (Option Nat)) :
    Operand :=
  .constant { ty := mkTy (.fnDef defPath typeArgs), val := .zeroSized, constArgs := constArgs }

private def roU32Alloc10 : CapturedAllocation :=
  { allocId := 10
    bytes := [.some 5, .some 0, .some 0, .some 0]
    relocations := .nil
    align := ⟨4⟩
    mutability := .not }

private def roEmptyAlloc10 : CapturedAllocation :=
  { allocId := 10, bytes := .nil, relocations := .nil, align := ⟨1⟩, mutability := .not }

private def roBytesAlloc11 : CapturedAllocation :=
  { allocId := 11
    bytes := [.some 42, .some 0, .some 0, .some 0]
    relocations := .nil
    align := ⟨4⟩
    mutability := .not }

private def roEmptyAlign8Alloc12 : CapturedAllocation :=
  { allocId := 12, bytes := .nil, relocations := .nil, align := ⟨8⟩, mutability := .not }

private def ro8Align8Alloc13 : CapturedAllocation :=
  { allocId := 13
    bytes := [.some 0, .some 0, .some 0, .some 0, .some 0, .some 0, .some 0, .some 0]
    relocations := .nil
    align := ⟨8⟩
    mutability := .not }

private inductive ExecResult : Type where
  | returned (preRetState : MachineState) (retVal : Value) (retMem : Memory)
  | ub
  | unsupported
  | outOfFuel

private def execMirToReturn (body : CapturedMir) : Nat → MachineState → ExecResult
  | 0, _ => .outOfFuel
  | fuel + 1, s =>
    match stepMirFn body s with
    | .tau (.running s') => execMirToReturn body fuel s'
    | .vis (.inr (.inl (.emit _))) k =>
      match k PUnit.unit with
      | .running s' => execMirToReturn body fuel s'
      | _ => .unsupported
    | .ret (.normal (retVal, retMem)) => .returned s retVal retMem
    | .vis (.inl (.fail .ub)) _ => .ub
    | .vis (.inl (.fail .unsupported)) _ => .unsupported
    | _ => .unsupported

private def buildAndRunAtomicSpec (spec : AtomicCaseSpec) : ExecResult :=
  let elemRigid : RigidTy := if spec.signed then .int .i32 else widthToRigidTy spec.elemWidth
  let localRigid : RigidTy := if spec.signed then .int .i32 else widthToRigidTy spec.localWidth
  let elemBytes := spec.elemWidth.bytes
  let localBytes := spec.localWidth.bytes
  let elemTy := mkTy elemRigid
  let localTy := mkTy localRigid
  let ptrMut : Mutability := match spec.opKind with | .load => .not | _ => .mut
  let ptrTy := mkTy (.rawPtr ptrMut elemRigid)
  let typeArgs : List RigidTy :=
    match spec.opKind with
    | .fence | .singleThreadFence => .nil
    | .xadd | .xsub | .bitAnd | .nand | .bitOr | .bitXor => [elemRigid, elemRigid]
    | _ => [elemRigid]
  let retTy : Ty :=
    match spec.opKind with
    | .store | .fence | .singleThreadFence => unitTy
    | .cxchg | .cxchgWeak => mkTy (.tuple [elemRigid, .bool])
    | _ => elemTy
  let argOps : List Operand :=
    if spec.isFence then
      .nil
    else
      let dstOp := .copy (locPlace 2)
      match spec.opKind with
      | .load => [dstOp]
      | .cxchg | .cxchgWeak =>
        let expOp := constScalar elemTy (spec.arg1Bits.getD 0) elemBytes
        let newOp := constScalar elemTy (spec.arg2Bits.getD 0) elemBytes
        [dstOp, expOp, newOp]
      | _ =>
        let rhsOp := constScalar elemTy (spec.arg1Bits.getD 0) elemBytes
        [dstOp, rhsOp]
  let fnOp := intrinsicFnOperand spec.defPath typeArgs spec.constArgs
  let decls : List LocalDecl :=
    if spec.isFence then [mkDecl unitTy]
    else [mkDecl retTy, mkDecl localTy, mkDecl ptrTy]
  let argCount : Nat := if spec.isFence then 0 else 2
  let allocs : List CapturedAllocation := if spec.isGlobal then [roU32Alloc10] else .nil
  let body :=
    mkMirBody "ep2::atomic_case" decls argCount
      [ mkBb .nil (.call fnOp argOps (locPlace 0) (.some 1) .terminate)
      , mkBb .nil .return_ ]
      emptyLayoutTable allocs
  let initArgs : List Value :=
    if spec.isFence then .nil
    else
      let allocId := if spec.isGlobal then 10 else 1
      [ .scalar ⟨spec.initBits, localBytes⟩
      , .ptr { allocId := allocId, offsetBytes := spec.offsetBytes } 8 ]
  let borrows : List BorrowEntry :=
    if spec.isGlobal || spec.isFence then .nil
    else
      [{ tag := 1
         targetLocal := 1
         targetProjection := .nil
         perm := if spec.frozen then .frozen else .unique
         rangeOffset := 0
         rangeLen := localBytes }]
  let baseS := initMachineState body initArgs
  let s0 : MachineState :=
    { baseS with
      memory := { baseS.memory with borrows := borrows, nextTag := if borrows.isEmpty then 1 else 2 } }
  execMirToReturn body 8 s0

private def extractPostBits
    (isGlobal : Bool)
    (elemBytes : Nat)
    (preRetState : MachineState)
    (retMem : Memory) :
    Option Nat :=
  if isGlobal then
    match lookupGlobalAlloc retMem.globals 10 with
    | .some alloc =>
      match readGlobalScalar alloc 0 elemBytes with
      | .some sc => .some sc.bits
      | .none => .none
    | .none => .none
  else
    match Trusted.Sequence.get? preRetState.frame.locals 1 with
    | .some (.init (.scalar sc)) => .some sc.bits
    | _ => .none

def observeCanonical (m : AtomicMemoryMode) (idx : Nat) : AtomicAccessOutcome :=
  match canonicalAtomicCaseSpec m idx with
  | .none => .invalidOrUnsupported
  | .some spec =>
    match buildAndRunAtomicSpec spec with
    | .ub => .ub
    | .unsupported => .invalidOrUnsupported
    | .outOfFuel => .specPanic
    | .returned preRetState retVal retMem =>
      match extractPostBits spec.isGlobal spec.elemWidth.bytes preRetState retMem with
      | .none => .specPanic
      | .some postBits =>
        match spec.opKind with
        | .store => .okStore postBits
        | .cxchg | .cxchgWeak =>
          match retVal with
          | .aggregate 0 [.scalar oldSc, .scalar succSc] =>
            .okCas oldSc.bits (!(Nat.beq succSc.bits 0)) postBits
          | _ => .specPanic
        | _ =>
          match retVal with
          | .scalar oldSc => .okScalar oldSc.bits postBits
          | _ => .specPanic

def observeExtraAtomic (idx : Nat) : ExtraAtomicOutcome :=
  match extraAtomicCaseSpec idx with
  | .none => .unsupported
  | .some spec =>
    match buildAndRunAtomicSpec spec with
    | .ub => .ub
    | .unsupported => .unsupported
    | .outOfFuel => .stuck
    | .returned preRetState retVal retMem =>
      if spec.isFence then
        match retVal with
        | .unit => .okUnit
        | _ => .stuck
      else
        match extractPostBits spec.isGlobal spec.elemWidth.bytes preRetState retMem with
        | .none => .stuck
        | .some postBits =>
          match spec.opKind with
          | .cxchg | .cxchgWeak =>
            match retVal with
            | .aggregate 0 [.scalar oldSc, .scalar succSc] =>
              .okCas oldSc.bits (!(Nat.beq succSc.bits 0)) postBits
            | _ => .stuck
          | _ =>
            match retVal with
            | .scalar oldSc => .okScalar oldSc.bits postBits
            | _ => .stuck

private def checkRetaggedCellPerm (preRetState : MachineState) : Bool :=
  match Trusted.Sequence.get? preRetState.frame.locals 2 with
  | .some (.init (.ptr p _)) =>
    match lookupBorrow preRetState.memory.borrows p.tag with
    | .some entry => match entry.perm with | .cell => true | _ => false
    | .none => false
  | _ => false

def observeZerocopyCell (k : ZerocopyCellKind) : ZerocopyAtomicCellOutcome :=
  let ptrMutU8 := mkTy (.rawPtr .mut (.uint .u8))
  let (cellKind, innerKind, initVal, newArgOp) :
      RigidTy × RigidTy × Value × Operand :=
    match k with
    | .atomicU32 =>
      ( .adt "core::sync::atomic::Atomic" [.uint .u32]
      , .uint .u32
      , .aggregate 0 [.aggregate 0 [.scalar ⟨5, 4⟩]]
      , constScalar u32Ty 9 4 )
    | .atomicBool =>
      ( .adt "core::sync::atomic::AtomicBool" .nil
      , .bool
      , .aggregate 0 [.aggregate 0 [.scalar ⟨0, 1⟩]]
      , constScalar boolTy 1 1 )
    | .atomicPtrU8 =>
      ( .adt "core::sync::atomic::AtomicPtr" [.uint .u8]
      , ptrMutU8.kind
      , .aggregate 0 [.aggregate 0 [.ptr { allocId := 40, offsetBytes := 0 } 8]]
      , constPtr ptrMutU8 50 4 )
  let cellTy := mkTy cellKind
  let refCellTy := mkTy (.ref .not cellKind)
  let rawMutInnerTy := mkTy (.rawPtr .mut innerKind)
  let retTy := mkTy innerKind
  let storeFn := intrinsicFnOperand "core::intrinsics::atomic_store" [innerKind] [.some 4]
  let loadFn := intrinsicFnOperand "core::intrinsics::atomic_load" [innerKind] [.some 0]
  let body :=
    mkMirBody "ep2::zerocopy_atomic_cell"
      [mkDecl retTy, mkDecl cellTy, mkDecl refCellTy, mkDecl rawMutInnerTy, mkDecl unitTy] 1
      [ mkBb
          [ mkSt (.storageLive 2)
          , mkSt (.assign (locPlace 2) (.ref .shared (locPlace 1)))
          , mkSt (.retag .default (locPlace 2))
          , mkSt (.storageLive 3)
          , mkSt (.assign (locPlace 3) (.cast .ptrToPtr (.copy (locPlace 2)) rawMutInnerTy))
          , mkSt (.storageLive 4) ]
          (.call storeFn [.copy (locPlace 3), newArgOp] (locPlace 4) (.some 1) .terminate)
      , mkBb .nil (.call loadFn [.copy (locPlace 3)] (locPlace 0) (.some 2) .terminate)
      , mkBb .nil .return_ ]
  match execMirToReturn body 16 (initMachineState body [initVal]) with
  | .ub => .ub
  | .unsupported => .unsupported
  | .outOfFuel => .stuck
  | .returned preRetState retVal _ =>
    if !(checkRetaggedCellPerm preRetState) then .stuck
    else
      match k, retVal, Trusted.Sequence.get? preRetState.frame.locals 1 with
      | .atomicPtrU8, .ptr retP _, .some (.init (.aggregate 0 [.aggregate 0 [.ptr postP _]])) =>
        if Nat.beq retP.allocId postP.allocId && Nat.beq retP.offsetBytes postP.offsetBytes then
          .okCellPtr postP.allocId postP.offsetBytes
        else .stuck
      | _, .scalar retSc, .some (.init (.aggregate 0 [.aggregate 0 [.scalar postSc]])) =>
        .okCellScalar retSc.bits postSc.bits
      | _, _, _ => .stuck

private def align8ZstLayouts : LayoutTable :=
  let u8Layout : TypeLayout :=
    { size := ⟨1⟩, align := ⟨1⟩
      backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 })
      fields := .primitive, variants := .single 0, isUninhabited := false }
  let refAlign8Layout : TypeLayout :=
    { size := ⟨8⟩, align := ⟨8⟩
      backendRepr := .scalar (.initialized (.pointer 0) { start := 0, end_ := 18446744073709551615 })
      fields := .primitive, variants := .single 0, isUninhabited := false
      fieldLayouts := [2] }
  let align8Layout : TypeLayout :=
    { size := ⟨0⟩, align := ⟨8⟩
      backendRepr := .memory, fields := .arbitrary .nil .nil
      variants := .single 0, isUninhabited := false }
  { pointerBits := 64, isLittleEndian := true, entries := [u8Layout, refAlign8Layout, align8Layout] }

private def evalRodataBody (body : CapturedMir) (args : List Value) : RodataZstOutcome :=
  match execMirToReturn body 16 (initMachineState body args) with
  | .ub => .ub
  | .unsupported => .unsupported
  | .outOfFuel => .stuck
  | .returned _ retVal _ =>
    match retVal with
    | .unit => .okZst
    | .scalar sc => .okScalar sc.bits
    | .aggregate 0 [.ptr _ _, .scalar lenSc] => .okSlice lenSc.bits
    | _ => .stuck

def observeRodataZst (idx : Nat) : RodataZstOutcome :=
  let arr0U8Ty := mkTy (.ref .mut (.array (.uint .u8) 0))
  let sliceU8Ty := mkTy (.ref .mut (.slice (.uint .u8)))
  let rawMutUnitTy := mkTy (.rawPtr .mut (.tuple .nil))
  let sliceUnitKind : RigidTy := .slice (.tuple .nil)
  let rawMutSliceUnitTy := mkTy (.rawPtr .mut sliceUnitKind)
  let refMutSliceUnitTy := mkTy (.ref .mut sliceUnitKind)
  let refMutUnitTy := mkTy (.ref .mut (.tuple .nil))
  let align8Kind : RigidTy := .adt "Align8Zst" .nil
  let refMutAlign8Ty := mkTy (.ref .mut align8Kind) 1
  let align8Ty := mkTy align8Kind 2
  match idx with
  | 0 =>
    let body :=
      mkMirBody "ep2::rodata_0" [mkDecl sliceU8Ty, mkDecl arr0U8Ty] 1
        [ mkBb
            [ mkSt (.assign (locPlace 0) (.cast (.pointerCoercion "Unsize") (.move (locPlace 1)) sliceU8Ty))
            , mkSt (.retag .default (locPlace 0)) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.ptr { allocId := 10, offsetBytes := 0 } 8]
  | 1 =>
    -- `zerocopy/src/lib.rs:7442`: `<[()]>::mut_from_bytes_with_elems(&mut [][..], 3)`
    let body :=
      mkMirBody "ep2::rodata_1_mut_from_bytes"
        [mkDecl refMutSliceUnitTy, mkDecl arr0U8Ty, mkDecl sliceU8Ty, mkDecl rawMutUnitTy, mkDecl rawMutSliceUnitTy] 1
        [ mkBb
            [ mkSt (.storageLive 2)
            , mkSt (.assign (locPlace 2) (.cast (.pointerCoercion "Unsize") (.move (locPlace 1)) sliceU8Ty))
            , mkSt (.storageLive 3)
            , mkSt (.assign (locPlace 3) (.cast .ptrToPtr (.move (locPlace 2)) rawMutUnitTy))
            , mkSt (.storageLive 4)
            , mkSt (.assign (locPlace 4) (.aggregate (.rawPtr (mkTy sliceUnitKind) .mut) [.move (locPlace 3), constScalar usizeTy 3 8]))
            , mkSt (.assign (locPlace 0) (.ref (.mut false) (locPlace 4 [.deref])))
            , mkSt (.retag .default (locPlace 0)) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.ptr { allocId := 10, offsetBytes := 0 } 8]
  | 2 =>
    let body :=
      mkMirBody "ep2::rodata_2" [mkDecl unitTy, mkDecl refMutUnitTy] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 1 [.deref]) (.use (constUnit unitTy)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.ptr { allocId := 10, offsetBytes := 0 } 8]
  | 3 =>
    let arr3UnitTy := mkTy (.ref .mut (.array (.tuple .nil) 3))
    let body :=
      mkMirBody "ep2::rodata_3" [mkDecl refMutSliceUnitTy, mkDecl arr3UnitTy] 1
        [ mkBb
            [ mkSt (.assign (locPlace 0) (.cast (.pointerCoercion "Unsize") (.move (locPlace 1)) refMutSliceUnitTy))
            , mkSt (.retag .default (locPlace 0)) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.ptr { allocId := 10, offsetBytes := 0 } 8]
  | 4 =>
    let body :=
      mkMirBody "ep2::rodata_4" [mkDecl unitTy, mkDecl refMutSliceUnitTy, mkDecl refMutUnitTy] 1
        [ mkBb
            [ mkSt (.storageLive 2)
            , mkSt (.assign (locPlace 2) (.ref (.mut false) (locPlace 1 [.deref, .constantIndex 1 3 false])))
            , mkSt (.retag .default (locPlace 2))
            , mkSt (.assign (locPlace 2 [.deref]) (.use (constUnit unitTy)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.aggregate 0 [.ptr { allocId := 10, offsetBytes := 0 } 8, .scalar ⟨3, 8⟩]]
  | 5 =>
    let body :=
      mkMirBody "ep2::rodata_5" [mkDecl unitTy, mkDecl refMutAlign8Ty] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 1 [.deref]) (.use (constUnit align8Ty)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        align8ZstLayouts [roEmptyAlign8Alloc12]
    evalRodataBody body [.ptr { allocId := 12, offsetBytes := 0 } 8]
  | 6 =>
    let body :=
      mkMirBody "ep2::rodata_6" [mkDecl unitTy, mkDecl refMutUnitTy] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 1 [.deref]) (.use (constUnit unitTy)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
    evalRodataBody body [.ptr { allocId := 99, offsetBytes := 8 } 8]
  | 7 =>
    let arr1U8Ty := mkTy (.ref .mut (.array (.uint .u8) 1))
    let body :=
      mkMirBody "ep2::rodata_7" [mkDecl sliceU8Ty, mkDecl arr1U8Ty] 1
        [ mkBb
            [ mkSt (.assign (locPlace 0) (.cast (.pointerCoercion "Unsize") (.move (locPlace 1)) sliceU8Ty)) ]
            .return_ ]
        emptyLayoutTable [roBytesAlloc11]
    evalRodataBody body [.ptr { allocId := 11, offsetBytes := 0 } 8]
  | 8 =>
    let refMutU8Ty := mkTy (.ref .mut (.uint .u8))
    let body :=
      mkMirBody "ep2::rodata_8" [mkDecl unitTy, mkDecl refMutU8Ty] 1
        [ mkBb
            [ mkSt (.assign (locPlace 1 [.deref]) (.use (constScalar u8Ty 1 1)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roBytesAlloc11]
    evalRodataBody body [.ptr { allocId := 11, offsetBytes := 0 } 8]
  | 9 =>
    let refMutU32Ty := mkTy (.ref .mut (.uint .u32))
    let body :=
      mkMirBody "ep2::rodata_9" [mkDecl unitTy, mkDecl refMutU32Ty] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roBytesAlloc11]
    evalRodataBody body [.ptr { allocId := 11, offsetBytes := 0 } 8]
  | 10 =>
    let body :=
      mkMirBody "ep2::rodata_10" [mkDecl unitTy, mkDecl refMutAlign8Ty] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        align8ZstLayouts [ro8Align8Alloc13]
    evalRodataBody body [.ptr { allocId := 13, offsetBytes := 1 } 8]
  | 11 =>
    let body :=
      mkMirBody "ep2::rodata_11" [mkDecl unitTy, mkDecl sliceU8Ty] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
    evalRodataBody body [.aggregate 0 [.ptr { allocId := 0, offsetBytes := 0 } 8, .scalar ⟨0, 8⟩]]
  | 12 =>
    let body :=
      mkMirBody "ep2::rodata_12" [mkDecl unitTy, mkDecl refMutUnitTy] 1
        [ mkBb
            [ mkSt (.assign (locPlace 1 [.deref]) (.use (constUnit unitTy)))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
    evalRodataBody body [.ptr { allocId := 0, offsetBytes := 0 } 8]
  | 13 =>
    let refMutNeverSliceTy := mkTy (.ref .mut (.slice .never))
    let body :=
      mkMirBody "ep2::rodata_13" [mkDecl unitTy, mkDecl refMutNeverSliceTy] 1
        [ mkBb
            [ mkSt (.retag .default (locPlace 1))
            , mkSt (.assign (locPlace 0) (.use (constUnit unitTy))) ]
            .return_ ]
        emptyLayoutTable [roEmptyAlloc10]
    evalRodataBody body [.aggregate 0 [.ptr { allocId := 10, offsetBytes := 0 } 8, .scalar ⟨1, 8⟩]]
  | _ => .unsupported

def observeUninhabitedSlice (len : Nat) : RodataZstOutcome :=
  let refMutNeverSliceTy := mkTy (.ref .mut (.slice .never))
  let body :=
    mkMirBody "ep2::rodata_never_slice" [mkDecl refMutNeverSliceTy, mkDecl refMutNeverSliceTy] 1
      [ mkBb
          [ mkSt (.retag .default (locPlace 1))
          , mkSt (.assign (locPlace 0) (.use (.move (locPlace 1)))) ]
          .return_ ]
      emptyLayoutTable [roEmptyAlloc10]
  evalRodataBody body [.aggregate 0 [.ptr { allocId := 10, offsetBytes := 0 } 8, .scalar ⟨len, 8⟩]]

end V08Runner

/-- Direct `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn` execution across all `28`
canonical atomic intrinsic cases (`0..27`) in both `.basic` and `.treeBorrows`
(on Cases `23..27`, `.basic` sets `.unique` borrow permission and `.treeBorrows`
sets `.frozen`, since `Trusted.MirSemantics` always checks `BorrowEntry.perm`). -/
def trustedV06AtomicObserve (m : AtomicMemoryMode) (idx : Nat) : AtomicAccessOutcome :=
  V06Runner.observeCanonical m idx

/-- Direct `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn` execution across all `28`
canonical atomic intrinsic cases (`0..27`) in both `.basic` and `.treeBorrows`
(on Cases `23..27`, `.basic` sets `.unique` borrow permission and `.treeBorrows`
sets `.frozen`, since `Trusted.MirSemantics` always checks `BorrowEntry.perm`). -/
def trustedV08AtomicObserve (m : AtomicMemoryMode) (idx : Nat) : AtomicAccessOutcome :=
  V08Runner.observeCanonical m idx

/-! ## §2. Kernel-Checked 3-Way Triangle Closure Theorems (`V06` × `V08` × `MiniRust` × `LeanMiri`) -/

private theorem trusted_v06_atomic_matches_lmExpected_aux :
    (allAtomicMemoryModes.all fun m =>
      (List.range canonicalCaseCount).all fun idx =>
        decide (trustedV06AtomicObserve m idx = lmExpectedOutcome m idx)) = true := by
  decide +kernel

/-- **Trusted `V2026_06_01` matches `lmExpectedOutcome` on all `56` cells** (`2 modes × 28 cases`,
kernel-checked via `decide +kernel`). -/
theorem trusted_v06_atomic_matches_lmExpected (m : AtomicMemoryMode) (idx : Nat)
    (hIdx : idx < canonicalCaseCount) :
    trustedV06AtomicObserve m idx = lmExpectedOutcome m idx := by
  have h1 := List.all_eq_true.mp trusted_v06_atomic_matches_lmExpected_aux m (allAtomicMemoryModes_complete m)
  have h2 := List.all_eq_true.mp h1 idx (List.mem_range.mpr hIdx)
  exact of_decide_eq_true h2

private theorem trusted_v08_atomic_matches_lmExpected_aux :
    (allAtomicMemoryModes.all fun m =>
      (List.range canonicalCaseCount).all fun idx =>
        decide (trustedV08AtomicObserve m idx = lmExpectedOutcome m idx)) = true := by
  decide +kernel

/-- **Trusted `V2026_08_01` matches `lmExpectedOutcome` on all `56` cells** (`2 modes × 28 cases`,
kernel-checked via `decide +kernel`). -/
theorem trusted_v08_atomic_matches_lmExpected (m : AtomicMemoryMode) (idx : Nat)
    (hIdx : idx < canonicalCaseCount) :
    trustedV08AtomicObserve m idx = lmExpectedOutcome m idx := by
  have h1 := List.all_eq_true.mp trusted_v08_atomic_matches_lmExpected_aux m (allAtomicMemoryModes_complete m)
  have h2 := List.all_eq_true.mp h1 idx (List.mem_range.mpr hIdx)
  exact of_decide_eq_true h2

/-- **Trusted `V2026_06_01` ↔ `V2026_08_01` exact lockstep across all `56` cells**. -/
theorem trusted_v06_v08_atomic_lockstep (m : AtomicMemoryMode) (idx : Nat)
    (hIdx : idx < canonicalCaseCount) :
    trustedV06AtomicObserve m idx = trustedV08AtomicObserve m idx :=
  (trusted_v06_atomic_matches_lmExpected m idx hIdx).trans
    (trusted_v08_atomic_matches_lmExpected m idx hIdx).symm

/-- **Full `Trusted == LeanMiri` agreement across all `56` cells (`2 modes × 28 cases`)**:
every real `stepMirFn` execution in both `V2026_06_01` and `V2026_08_01` equals
`c.lm.observe m.toLmTreeBorrows idx`. -/
theorem triangle_trusted_eq_leanmiri_all_56 (c : AtomicDualContract) :
    ∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      trustedV06AtomicObserve m idx = c.lm.observe m.toLmTreeBorrows idx ∧
      trustedV08AtomicObserve m idx = c.lm.observe m.toLmTreeBorrows idx := by
  intro m idx hIdx
  have hlm := c.lm.matchesExpected m.toLmTreeBorrows idx hIdx
  rw [AtomicMemoryMode.of_toLmTreeBorrows] at hlm
  exact
    ⟨ (trusted_v06_atomic_matches_lmExpected m idx hIdx).trans hlm.symm
    , (trusted_v08_atomic_matches_lmExpected m idx hIdx).trans hlm.symm ⟩

/-- **Exact 3-way agreement across all `49/56` non-diverging cells** (`Trusted V06 == Trusted V08 == MiniRust == LeanMiri`),
including all `24` agreement cases (`0..14`, `17..20`, `23..27`) plus cell `(.treeBorrows, 21)`. -/
theorem triangle_3way_agreement_exact (c : AtomicDualContract) :
    ∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      divergesAt m idx = false →
      trustedV06AtomicObserve m idx = trustedV08AtomicObserve m idx ∧
      trustedV06AtomicObserve m idx = mrAtomicObserve m idx ∧
      trustedV06AtomicObserve m idx = c.lm.observe m.toLmTreeBorrows idx := by
  intro m idx hIdx hNoDiv
  have hEq := triangle_trusted_eq_leanmiri_all_56 c m idx hIdx
  have hDual := (contract_divergence_set_exact c m idx hIdx).1 hNoDiv
  exact ⟨hEq.1.trans hEq.2.symm, hEq.1.trans hDual.symm, hEq.1⟩

private theorem exactAgreement_implies_noDiv (m : AtomicMemoryMode) (idx : Nat)
    (hIdx : idx < canonicalCaseCount)
    (hAgree : (canonicalCaseMeta idx).comparisonClass = .exactAgreement) :
    divergesAt m idx = false := by
  have hAux :
      (allAtomicMemoryModes.all fun md =>
        (List.range canonicalCaseCount).all fun i =>
          !(decide ((canonicalCaseMeta i).comparisonClass = .exactAgreement)) ||
            decide (divergesAt md i = false)) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hAux m (allAtomicMemoryModes_complete m)
  have h2 := List.all_eq_true.mp h1 idx (List.mem_range.mpr hIdx)
  simp only [decide_eq_true hAgree, Bool.not_true, Bool.false_or] at h2
  exact of_decide_eq_true h2

/-- **Exact 3-way agreement over all `24` `.exactAgreement` cases (`0..14`, `17..20`, `23..27`)**
across both `.basic` and `.treeBorrows`, including joint Tree Borrows `Frozen` mode sensitivity (`23..27`). -/
theorem triangle_agreement_24_cases (c : AtomicDualContract) :
    (∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      (canonicalCaseMeta idx).comparisonClass = .exactAgreement →
      trustedV06AtomicObserve m idx = trustedV08AtomicObserve m idx ∧
      trustedV06AtomicObserve m idx = mrAtomicObserve m idx ∧
      trustedV06AtomicObserve m idx = c.lm.observe m.toLmTreeBorrows idx) ∧
    (trustedV06AtomicObserve .basic 23 = .okScalar 5 5 ∧
     trustedV06AtomicObserve .treeBorrows 23 = .okScalar 5 5 ∧
     trustedV06AtomicObserve .basic 24 = .okCas 5 false 5 ∧
     trustedV06AtomicObserve .treeBorrows 24 = .okCas 5 false 5 ∧
     trustedV06AtomicObserve .basic 25 = .okStore 9 ∧
     trustedV06AtomicObserve .treeBorrows 25 = .ub ∧
     trustedV06AtomicObserve .basic 26 = .okScalar 5 6 ∧
     trustedV06AtomicObserve .treeBorrows 26 = .ub ∧
     trustedV06AtomicObserve .basic 27 = .okCas 5 true 9 ∧
     trustedV06AtomicObserve .treeBorrows 27 = .ub) := by
  refine ⟨fun m idx hIdx hAgree => triangle_3way_agreement_exact c m idx hIdx (exactAgreement_implies_noDiv m idx hIdx hAgree), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (trusted_v06_atomic_matches_lmExpected .basic 23 (by decide)).trans (by decide)
  · exact (trusted_v06_atomic_matches_lmExpected .treeBorrows 23 (by decide)).trans (by decide)
  · exact (trusted_v06_atomic_matches_lmExpected .basic 24 (by decide)).trans (by decide)
  · exact (trusted_v06_atomic_matches_lmExpected .treeBorrows 24 (by decide)).trans (by decide)
  · exact (trusted_v06_atomic_matches_lmExpected .basic 25 (by decide)).trans (by decide)
  · exact (trusted_v06_atomic_matches_lmExpected .treeBorrows 25 (by decide)).trans (by decide)
  · exact (trusted_v06_atomic_matches_lmExpected .basic 26 (by decide)).trans (by decide)
  · exact (trusted_v06_atomic_matches_lmExpected .treeBorrows 26 (by decide)).trans (by decide)
  · exact (trusted_v06_atomic_matches_lmExpected .basic 27 (by decide)).trans (by decide)
  · exact (trusted_v06_atomic_matches_lmExpected .treeBorrows 27 (by decide)).trans (by decide)

/-- **Exact 3-way divergence pinning (`Trusted V06 == Trusted V08 == LeanMiri ≠ MiniRust`)**:
pins all `7/56` diverging cells universally via `divergesAt m idx = true` alongside explicit
named assertions for wrapping overflow (`15, 16`) and read-only allocation (`21, 22`). -/
theorem triangle_3way_divergences_pinned (c : AtomicDualContract) :
    (∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      divergesAt m idx = true →
      trustedV06AtomicObserve m idx = trustedV08AtomicObserve m idx ∧
      trustedV06AtomicObserve m idx = c.lm.observe m.toLmTreeBorrows idx ∧
      trustedV06AtomicObserve m idx ≠ mrAtomicObserve m idx) ∧
    (∀ (m : AtomicMemoryMode),
      trustedV06AtomicObserve m 15 = .okScalar 4294967295 0 ∧
      trustedV08AtomicObserve m 15 = .okScalar 4294967295 0 ∧
      c.lm.observe m.toLmTreeBorrows 15 = .okScalar 4294967295 0 ∧
      mrAtomicObserve m 15 = .specPanic ∧
      trustedV06AtomicObserve m 16 = .okScalar 0 4294967295 ∧
      trustedV08AtomicObserve m 16 = .okScalar 0 4294967295 ∧
      c.lm.observe m.toLmTreeBorrows 16 = .okScalar 0 4294967295 ∧
      mrAtomicObserve m 16 = .specPanic) ∧
    (trustedV06AtomicObserve .basic 21 = .ub ∧
     trustedV08AtomicObserve .basic 21 = .ub ∧
     c.lm.observe false 21 = .ub ∧
     mrAtomicObserve .basic 21 = .okStore 9 ∧
     trustedV06AtomicObserve .treeBorrows 21 = .ub ∧
     trustedV08AtomicObserve .treeBorrows 21 = .ub ∧
     c.lm.observe true 21 = .ub ∧
     mrAtomicObserve .treeBorrows 21 = .ub) ∧
    (∀ (m : AtomicMemoryMode),
     trustedV06AtomicObserve m 22 = .ub ∧
     trustedV08AtomicObserve m 22 = .ub ∧
     c.lm.observe m.toLmTreeBorrows 22 = .ub ∧
     mrAtomicObserve m 22 = .okCas 5 false 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m idx hIdx hDiv
    have hEq := triangle_trusted_eq_leanmiri_all_56 c m idx hIdx
    have hNe := (contract_divergence_set_exact c m idx hIdx).2 hDiv
    refine ⟨hEq.1.trans hEq.2.symm, hEq.1, fun hMr => hNe (hMr.symm.trans hEq.1)⟩
  · intro m
    have hov := c.overflow_divergence_explicit m
    have hv06_15 := trusted_v06_atomic_matches_lmExpected m 15 (by decide)
    have hv08_15 := trusted_v08_atomic_matches_lmExpected m 15 (by decide)
    have hv06_16 := trusted_v06_atomic_matches_lmExpected m 16 (by decide)
    have hv08_16 := trusted_v08_atomic_matches_lmExpected m 16 (by decide)
    exact
      ⟨ hv06_15.trans rfl
      , hv08_15.trans rfl
      , hov.2.1
      , hov.1
      , hv06_16.trans rfl
      , hv08_16.trans rfl
      , hov.2.2.2
      , hov.2.2.1 ⟩
  · have hro := c.readonly_alloc_divergence_explicit
    exact
      ⟨ (trusted_v06_atomic_matches_lmExpected .basic 21 (by decide)).trans rfl
      , (trusted_v08_atomic_matches_lmExpected .basic 21 (by decide)).trans rfl
      , hro.1
      , hro.2.2.2.2.1
      , (trusted_v06_atomic_matches_lmExpected .treeBorrows 21 (by decide)).trans rfl
      , (trusted_v08_atomic_matches_lmExpected .treeBorrows 21 (by decide)).trans rfl
      , hro.2.1
      , hro.2.2.2.2.2.1 ⟩
  · intro m
    have hro := c.readonly_alloc_divergence_explicit
    have hv06 : trustedV06AtomicObserve m 22 = .ub :=
      (trusted_v06_atomic_matches_lmExpected m 22 (by decide)).trans rfl
    have hv08 : trustedV08AtomicObserve m 22 = .ub :=
      (trusted_v08_atomic_matches_lmExpected m 22 (by decide)).trans rfl
    cases m
    · exact ⟨hv06, hv08, hro.2.2.1, hro.2.2.2.2.2.2.1⟩
    · exact ⟨hv06, hv08, hro.2.2.2.1, hro.2.2.2.2.2.2.2⟩

/-- **Codec-level 3-way TCB bridge**: connects `trustedV06AtomicObserve` and
`trustedV08AtomicObserve` through `atomicOutcomeCodec` to both `mrAtomicObserve` and
`c.lm.observe` (wire equality on `Trusted ↔ LeanMiri` across all `56` cells, and
wire equality `Trusted ↔ MiniRust` iff `divergesAt m idx = false`). -/
theorem triangle_tcb_codec_3way (c : AtomicDualContract) :
    ∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      atomicOutcomeCodec.encode (trustedV06AtomicObserve m idx) =
        atomicOutcomeCodec.encode (trustedV08AtomicObserve m idx) ∧
      atomicOutcomeCodec.encode (trustedV06AtomicObserve m idx) =
        atomicOutcomeCodec.encode (c.lm.observe m.toLmTreeBorrows idx) ∧
      atomicOutcomeCodec.ValidRep
        (atomicOutcomeCodec.encode (trustedV06AtomicObserve m idx)) ∧
      atomicOutcomeCodec.decode
        (atomicOutcomeCodec.encode (trustedV06AtomicObserve m idx)) =
        some (c.lm.observe m.toLmTreeBorrows idx) ∧
      (atomicOutcomeCodec.encode (trustedV06AtomicObserve m idx) =
        atomicOutcomeCodec.encode (mrAtomicObserve m idx) ↔ divergesAt m idx = false) ∧
      (atomicOutcomeCodec.encode (trustedV08AtomicObserve m idx) =
        atomicOutcomeCodec.encode (mrAtomicObserve m idx) ↔ divergesAt m idx = false) := by
  intro m idx hIdx
  have hEq := triangle_trusted_eq_leanmiri_all_56 c m idx hIdx
  have hDiv := contract_tcb_codec_divergence_exact c m idx hIdx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq.1, hEq.2]
  · rw [hEq.1]
  · rw [hEq.1]; exact atomicOutcomeCodec.encode_valid _
  · rw [hEq.1]; exact atomicOutcomeCodec.decode_encode _
  · rw [hEq.1, eq_comm]; exact hDiv
  · rw [hEq.2, eq_comm]; exact hDiv

/-! ## §3. Extended Ground-Semantics Witnesses (`V06` + `V08` Lockstep) -/

/-! ### §3A. All `9` Additional Atomic Intrinsics + Invalid Orderings + In-Bounds `u128` (`0..15`) -/

/-- Extended ground-semantics runner in `Trusted.Rustc.V2026_06_01` over all `16` additional
atomic witnesses (`atomic_xchg`, `atomic_nand`, signed `min`/`max`, unsigned `umin`/`umax`,
all `3` `atomic_cxchgweak` branches, `atomic_fence`, `atomic_singlethreadfence`,
invalid orderings, and in-bounds 16B `u128` load). -/
def trustedV06ExtraAtomicObserve (idx : Nat) : ExtraAtomicOutcome :=
  V06Runner.observeExtraAtomic idx

/-- Extended ground-semantics runner in `Trusted.Rustc.V2026_08_01` over all `16` additional
atomic witnesses (`0..15`). -/
def trustedV08ExtraAtomicObserve (idx : Nat) : ExtraAtomicOutcome :=
  V08Runner.observeExtraAtomic idx

private theorem trusted_v06_extra_atomic_matches_expected_aux :
    ((List.range extraAtomicCaseCount).all fun idx =>
      decide (trustedV06ExtraAtomicObserve idx = extraAtomicExpected idx)) = true := by
  decide +kernel

theorem trusted_v06_extra_atomic_matches_expected (idx : Nat)
    (hIdx : idx < extraAtomicCaseCount) :
    trustedV06ExtraAtomicObserve idx = extraAtomicExpected idx :=
  of_decide_eq_true
    (List.all_eq_true.mp trusted_v06_extra_atomic_matches_expected_aux idx (List.mem_range.mpr hIdx))

private theorem trusted_v08_extra_atomic_matches_expected_aux :
    ((List.range extraAtomicCaseCount).all fun idx =>
      decide (trustedV08ExtraAtomicObserve idx = extraAtomicExpected idx)) = true := by
  decide +kernel

theorem trusted_v08_extra_atomic_matches_expected (idx : Nat)
    (hIdx : idx < extraAtomicCaseCount) :
    trustedV08ExtraAtomicObserve idx = extraAtomicExpected idx :=
  of_decide_eq_true
    (List.all_eq_true.mp trusted_v08_extra_atomic_matches_expected_aux idx (List.mem_range.mpr hIdx))

theorem trusted_v06_v08_extra_atomic_lockstep (idx : Nat)
    (hIdx : idx < extraAtomicCaseCount) :
    trustedV06ExtraAtomicObserve idx = trustedV08ExtraAtomicObserve idx :=
  (trusted_v06_extra_atomic_matches_expected idx hIdx).trans
    (trusted_v08_extra_atomic_matches_expected idx hIdx).symm

/-! ### §3B. Real `zerocopy/src/impls.rs` Atomic Shapes & `!Freeze` `.cell` Retags -/

/-- Both `V2026_06_01` and `V2026_08_01` classify all standard atomic wrapper shapes
(`Atomic<T>`, `AtomicU32`, `AtomicBool`, `AtomicPtr<T>`) as `!Freeze` (`rigidTyIsFreeze = false`),
while plain `u32` and `bool` remain `Freeze` (`true`). -/
theorem zerocopy_atomic_not_freeze_v06_v08 :
    (Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::Atomic" [.uint .u32]) = false ∧
     Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::Atomic" [.bool]) = false ∧
     Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::Atomic" [.rawPtr .mut (.uint .u8)]) = false ∧
     Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::AtomicU32" .nil) = false ∧
     Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::AtomicBool" .nil) = false ∧
     Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::AtomicPtr" [.uint .u8]) = false ∧
     Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16 (.uint .u32) = true ∧
     Trusted.Rustc.V2026_06_01.MirSemantics.rigidTyIsFreeze 16 .bool = true) ∧
    (Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::Atomic" [.uint .u32]) = false ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::Atomic" [.bool]) = false ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::Atomic" [.rawPtr .mut (.uint .u8)]) = false ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::AtomicU32" .nil) = false ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::AtomicBool" .nil) = false ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16
      (.adt "core::sync::atomic::AtomicPtr" [.uint .u8]) = false ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16 (.uint .u32) = true ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.rigidTyIsFreeze 16 .bool = true) := by
  decide +kernel

/-- Real multi-statement + call execution in `V2026_06_01`: `&Atomic*` shared borrow +
`.retag .default` -> `TreeBorrowPerm.cell` -> `atomic_store` -> `atomic_load`. -/
def trustedV06ZerocopyCellObserve (k : ZerocopyCellKind) : ZerocopyAtomicCellOutcome :=
  V06Runner.observeZerocopyCell k

/-- Real multi-statement + call execution in `V2026_08_01`: `&Atomic*` shared borrow +
`.retag .default` -> `TreeBorrowPerm.cell` -> `atomic_store` -> `atomic_load`. -/
def trustedV08ZerocopyCellObserve (k : ZerocopyCellKind) : ZerocopyAtomicCellOutcome :=
  V08Runner.observeZerocopyCell k

private theorem trusted_v06_zerocopy_cell_matches_aux :
    (allZerocopyCellKinds.all fun k =>
      decide (trustedV06ZerocopyCellObserve k = zerocopyCellExpected k)) = true := by
  decide +kernel

theorem trusted_v06_zerocopy_cell_matches_expected (k : ZerocopyCellKind) :
    trustedV06ZerocopyCellObserve k = zerocopyCellExpected k :=
  of_decide_eq_true
    (List.all_eq_true.mp trusted_v06_zerocopy_cell_matches_aux k (allZerocopyCellKinds_complete k))

private theorem trusted_v08_zerocopy_cell_matches_aux :
    (allZerocopyCellKinds.all fun k =>
      decide (trustedV08ZerocopyCellObserve k = zerocopyCellExpected k)) = true := by
  decide +kernel

theorem trusted_v08_zerocopy_cell_matches_expected (k : ZerocopyCellKind) :
    trustedV08ZerocopyCellObserve k = zerocopyCellExpected k :=
  of_decide_eq_true
    (List.all_eq_true.mp trusted_v08_zerocopy_cell_matches_aux k (allZerocopyCellKinds_complete k))

theorem zerocopy_atomic_cell_v06_v08_lockstep (k : ZerocopyCellKind) :
    trustedV06ZerocopyCellObserve k = trustedV08ZerocopyCellObserve k :=
  (trusted_v06_zerocopy_cell_matches_expected k).trans
    (trusted_v08_zerocopy_cell_matches_expected k).symm

/-! ### §3C. Real `.rodata` ZST `&mut` `14`-Case (`0..13`) `V06` + `V08` Lockstep Bundle -/

/-- Direct `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn` execution across all `14`
`.rodata` zero-sized `&mut` cases (`0..13`). -/
def trustedV06RodataObserve (idx : Nat) : RodataZstOutcome :=
  V06Runner.observeRodataZst idx

/-- Direct `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn` execution across all `14`
`.rodata` zero-sized `&mut` cases (`0..13`). -/
def trustedV08RodataObserve (idx : Nat) : RodataZstOutcome :=
  V08Runner.observeRodataZst idx

private theorem trusted_v06_rodata_matches_expected_aux :
    ((List.range rodataCaseCount).all fun idx =>
      decide (trustedV06RodataObserve idx = rodataExpectedOutcome idx)) = true := by
  decide +kernel

theorem trusted_v06_rodata_matches_expected (idx : Nat) (hIdx : idx < rodataCaseCount) :
    trustedV06RodataObserve idx = rodataExpectedOutcome idx :=
  of_decide_eq_true
    (List.all_eq_true.mp trusted_v06_rodata_matches_expected_aux idx (List.mem_range.mpr hIdx))

private theorem trusted_v08_rodata_matches_expected_aux :
    ((List.range rodataCaseCount).all fun idx =>
      decide (trustedV08RodataObserve idx = rodataExpectedOutcome idx)) = true := by
  decide +kernel

theorem trusted_v08_rodata_matches_expected (idx : Nat) (hIdx : idx < rodataCaseCount) :
    trustedV08RodataObserve idx = rodataExpectedOutcome idx :=
  of_decide_eq_true
    (List.all_eq_true.mp trusted_v08_rodata_matches_expected_aux idx (List.mem_range.mpr hIdx))

theorem trusted_v06_v08_rodata_lockstep (idx : Nat) (hIdx : idx < rodataCaseCount) :
    trustedV06RodataObserve idx = trustedV08RodataObserve idx :=
  (trusted_v06_rodata_matches_expected idx hIdx).trans
    (trusted_v08_rodata_matches_expected idx hIdx).symm

/-- Explicit named `.rodata` zero-sized `&mut` witnesses in both `V2026_06_01` and
`V2026_08_01`: `zerocopy/src/lib.rs:7442` `<[()]>::mut_from_bytes_with_elems(&mut [][..], 3)`,
zero-byte `*r = ()` store, non-zero `.rodata` write UB, misaligned `Align8Zst` UB, null
`&mut [u8]`/`&mut ()` UB, and inhabited `len = 0` vs. uninhabited `len = 1` `&mut [!]`. -/
theorem rodata_zerocopy_mut_from_bytes_witness :
    (trustedV06RodataObserve 1 = .okSlice 3 ∧ trustedV08RodataObserve 1 = .okSlice 3) ∧
    (trustedV06RodataObserve 2 = .okZst ∧ trustedV08RodataObserve 2 = .okZst) ∧
    (trustedV06RodataObserve 8 = .ub ∧ trustedV08RodataObserve 8 = .ub) ∧
    (trustedV06RodataObserve 10 = .ub ∧ trustedV08RodataObserve 10 = .ub) ∧
    (trustedV06RodataObserve 11 = .ub ∧ trustedV08RodataObserve 11 = .ub) ∧
    (trustedV06RodataObserve 13 = .ub ∧ trustedV08RodataObserve 13 = .ub) ∧
    (V06Runner.observeUninhabitedSlice 0 = .okSlice 0 ∧ V08Runner.observeUninhabitedSlice 0 = .okSlice 0) ∧
    (V06Runner.observeUninhabitedSlice 1 = .ub ∧ V08Runner.observeUninhabitedSlice 1 = .ub) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(trusted_v06_rodata_matches_expected 1 (by decide)).trans rfl,
      (trusted_v08_rodata_matches_expected 1 (by decide)).trans rfl⟩
  · exact ⟨(trusted_v06_rodata_matches_expected 2 (by decide)).trans rfl,
      (trusted_v08_rodata_matches_expected 2 (by decide)).trans rfl⟩
  · exact ⟨(trusted_v06_rodata_matches_expected 8 (by decide)).trans rfl,
      (trusted_v08_rodata_matches_expected 8 (by decide)).trans rfl⟩
  · exact ⟨(trusted_v06_rodata_matches_expected 10 (by decide)).trans rfl,
      (trusted_v08_rodata_matches_expected 10 (by decide)).trans rfl⟩
  · exact ⟨(trusted_v06_rodata_matches_expected 11 (by decide)).trans rfl,
      (trusted_v08_rodata_matches_expected 11 (by decide)).trans rfl⟩
  · exact ⟨(trusted_v06_rodata_matches_expected 13 (by decide)).trans rfl,
      (trusted_v08_rodata_matches_expected 13 (by decide)).trans rfl⟩
  · decide +kernel
  · decide +kernel

/-! ## §4. Capstone & Exhaustive Import-Isolation / Axiom Audit -/

/-- **Episode 2 Atomic Intrinsics & `.rodata` ZST `&mut` Trusted Triangle Capstone**:
unites `ep2_atomic_intrinsics_dual_authority_capstone c`, full `56`-cell
`Trusted V06 == Trusted V08 == LeanMiri` agreement, exact `49/56`-cell 3-way
agreement (`24` `.exactAgreement` cases incl. Tree Borrows `Frozen` `23..27`),
exact `7/56`-cell divergence pinning (`15..16` wrapping overflow, `21..22`
read-only `.not` alloc), codec-level 3-way TCB bridge, all `16` extended
atomic ground-semantics lockstep witnesses (`0..15`), `zerocopy/src/impls.rs`
`!Freeze` `.cell` retag execution, and all `14` `.rodata` ZST `&mut` lockstep
witnesses (`0..13`). -/
theorem ep2_atomic_trusted_triangle_capstone (c : AtomicDualContract) :
    type_of% (ep2_atomic_intrinsics_dual_authority_capstone c) ∧
    (∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      trustedV06AtomicObserve m idx = trustedV08AtomicObserve m idx ∧
      trustedV06AtomicObserve m idx = c.lm.observe m.toLmTreeBorrows idx ∧
      trustedV08AtomicObserve m idx = c.lm.observe m.toLmTreeBorrows idx) ∧
    (∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      divergesAt m idx = false →
      trustedV06AtomicObserve m idx = mrAtomicObserve m idx ∧
      trustedV06AtomicObserve m idx = c.lm.observe m.toLmTreeBorrows idx) ∧
    (∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      divergesAt m idx = true →
      trustedV06AtomicObserve m idx = c.lm.observe m.toLmTreeBorrows idx ∧
      trustedV06AtomicObserve m idx ≠ mrAtomicObserve m idx) ∧
    (∀ (m : AtomicMemoryMode) (idx : Nat), idx < canonicalCaseCount →
      (atomicOutcomeCodec.encode (trustedV06AtomicObserve m idx) =
        atomicOutcomeCodec.encode (mrAtomicObserve m idx) ↔ divergesAt m idx = false) ∧
      atomicOutcomeCodec.decode
        (atomicOutcomeCodec.encode (trustedV06AtomicObserve m idx)) =
        some (c.lm.observe m.toLmTreeBorrows idx)) ∧
    (∀ (idx : Nat), idx < extraAtomicCaseCount →
      trustedV06ExtraAtomicObserve idx = extraAtomicExpected idx ∧
      trustedV08ExtraAtomicObserve idx = extraAtomicExpected idx) ∧
    (∀ (k : ZerocopyCellKind),
      trustedV06ZerocopyCellObserve k = zerocopyCellExpected k ∧
      trustedV08ZerocopyCellObserve k = zerocopyCellExpected k) ∧
    (∀ (idx : Nat), idx < rodataCaseCount →
      trustedV06RodataObserve idx = rodataExpectedOutcome idx ∧
      trustedV08RodataObserve idx = rodataExpectedOutcome idx) := by
  refine ⟨ep2_atomic_intrinsics_dual_authority_capstone c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m idx hIdx
    have hEq := triangle_trusted_eq_leanmiri_all_56 c m idx hIdx
    exact ⟨trusted_v06_v08_atomic_lockstep m idx hIdx, hEq.1, hEq.2⟩
  · intro m idx hIdx hNoDiv
    have hAgr := triangle_3way_agreement_exact c m idx hIdx hNoDiv
    exact ⟨hAgr.2.1, hAgr.2.2⟩
  · intro m idx hIdx hDiv
    have hPin := (triangle_3way_divergences_pinned c).1 m idx hIdx hDiv
    exact ⟨hPin.2.1, hPin.2.2⟩
  · intro m idx hIdx
    have hCod := triangle_tcb_codec_3way c m idx hIdx
    exact ⟨hCod.2.2.2.2.1, hCod.2.2.2.1⟩
  · intro idx hIdx
    exact
      ⟨ trusted_v06_extra_atomic_matches_expected idx hIdx
      , trusted_v08_extra_atomic_matches_expected idx hIdx ⟩
  · intro k
    exact
      ⟨ trusted_v06_zerocopy_cell_matches_expected k
      , trusted_v08_zerocopy_cell_matches_expected k ⟩
  · intro idx hIdx
    exact
      ⟨ trusted_v06_rodata_matches_expected idx hIdx
      , trusted_v08_rodata_matches_expected idx hIdx ⟩

section AxiomAudit
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for modName in env.header.moduleNames do
    if (`Miri).isPrefixOf modName || (`LeanMiriSpec).isPrefixOf modName then
      throwError "import-isolation violation: {modName} must not be imported in Anneal.Mir.AtomicTrustedTriangleBundle"
  let ns := `Anneal.Mir.AtomicTrustedTriangleBundle
  let mut localNames : NameSet := {}
  for (c, _) in env.constants.map₂.toList do
    localNames := localNames.insert c
  let bridgeReq : List (Lean.Name × Lean.Name) :=
    [ (ns ++ `trustedV06AtomicObserve, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn),
      (ns ++ `trustedV08AtomicObserve, `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn),
      (ns ++ `trustedV06ExtraAtomicObserve, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn),
      (ns ++ `trustedV08ExtraAtomicObserve, `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn),
      (ns ++ `trustedV06ZerocopyCellObserve, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn),
      (ns ++ `trustedV08ZerocopyCellObserve, `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn),
      (ns ++ `trustedV06RodataObserve, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn),
      (ns ++ `trustedV08RodataObserve, `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn),
      (ns ++ `V06Runner.observeUninhabitedSlice, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn),
      (ns ++ `V08Runner.observeUninhabitedSlice, `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn) ]
  for (obs, req) in bridgeReq do
    unless env.contains obs do throwError "bridge audit: {obs} missing"
    let mut seen : NameSet := {}
    let mut todo : Array Lean.Name := #[obs]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if n == req then break
      if localNames.contains n then
        if let some nci := env.find? n then
          for d in nci.getUsedConstantsAsSet do
            if !seen.contains d then todo := todo.push d
    unless seen.contains req do
      throwError "shadow-evaluator audit: {obs} does not reach real {req}"
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    let axs ← liftCoreM <| Lean.collectAxioms c
    for a in axs do
      if a == ``sorryAx then throwError "{c} depends on sorryAx"
      if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
        throwError "{c} depends on {a} (compiler-trusting evaluation)"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "{c} depends on non-standard assumption {a}"
    checked := checked + 1
    if ns.isPrefixOf c then
      if let .thmInfo _ := info then theorems := theorems + 1
  if theorems < 12 then
    throwError "theorem-count audit is vacuous: only {theorems} theorems seen"
  logInfo m!"Anneal.Mir.AtomicTrustedTriangleBundle: verified {checked} declarations ({theorems} theorems), bridge_observers={bridgeReq.length}, import_isolated=true, sorryAx_free=true, ofReduceBool_free=true"

end AxiomAudit

end Anneal.Mir.AtomicTrustedTriangleBundle
