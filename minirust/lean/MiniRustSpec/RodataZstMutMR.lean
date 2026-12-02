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

/-!
# Episode 2 MiniRust Authority: `.rodata` ZST `&mut` Correspondence Across MiniRust and
# Trusted MIR (`MiniRustSpec.RodataZstMutMR`)

Operational correspondence between unmodified MiniRust `d821c6e3` (`MiniRustSpec.Interp` over
both `BasicMemory<x86_64>` `Mach` and `TreeBorrowsMemory<x86_64>` `MachTB`) and unmodified
`Trusted.Rustc.V2026_06_01.MirSemantics` + `Trusted.Rustc.V2026_08_01.MirSemantics`
(`stepMirFn` across `#4816` Sites 1–6 and zero-sized `*r = ()` stores) on the canonical 14-case
(`0..13`) × 2-mode matrix shared with `LeanMiriSpec.RodataZstMutLM`:

* Positive `.rodata` ZST `&mut` cases (`0..7`): promoted `&mut []`, `&mut [()]` (`len = 3`,
  matching `zerocopy/src/lib.rs:7442` `<[()]>::mut_from_bytes_with_elems(&mut [][..], 3)`),
  thin `&mut ()` at offsets `0` and `2` + `*r = ()`, `Unsize` `&mut [u8; 0] -> &mut [u8]`
  (Site 1), end-of-static `Unsize` fallback at `offset = 4, remBytes = 0` (Site 2),
  `RetagKind.fnEntry` retags (Site 6), and aligned non-null dangling `NonNull::dangling()`
  ZST slices (Sites 4 & 6 `.none`). Every authority returns `.ok`.
* Negative null / misaligned cases (`8, 12`): null `&mut []` and offset-`1` misaligned
  `#[repr(align(8))] struct Align8Zst`. Every authority returns `.ub`.
* Non-zero `.rodata` write cases (`9, 10, 13`): `4`-byte `&mut [u8]` write, `1`-byte `&mut u8`
  store, and `[0..1]` subslice write gated on `[2..2]` zero-byte subslice creation. MiniRust
  `MachTB` (`TreeBorrowsMemory` with `Frozen` `.rodata`) and Trusted V06/V08 agree on `.ub`,
  whereas MiniRust `Mach` (`BasicMemory`, which omits allocation-level mutability) returns `.ok`.
* Create-only / default retag of non-zero `&mut u32` in `.rodata` (`11`): MiniRust `Mach` and
  `MachTB` return `.ok` because unprotected/default `Reserved` issues lazy read-only initial
  accesses (whereas `Validate(_, true)` `FnEntry` with `implicit_writes = true` issues an
  initial `.Write` and faults `.ub` in `MachTB`, pinned by companion theorem
  `mr_case11_fnentry_vs_default_retag_tb`). Trusted V06/V08 enforce Stacked Borrows / LLVM
  `writable` eagerly at retag and return `.ub`.

Root isolation: imports strictly `Lean`, `Trusted`, `MiniRustSpec.Interp`, and
`MiniRustSpec.CrossFrameRefAndPanicMR` (zero `Miri.*`, `LeanMiriSpec.*`, or `Anneal.*`; verified by
the trailing `run_cmd` audit).
-/

namespace MiniRustSpec.RodataZstMutMR

set_option Elab.async false

/-! ## §0. Frozen Cross-Root Observation Interface & Kernel Helpers -/

/-- Frozen cross-authority observation domain for the 14-case `.rodata` ZST `&mut`
correspondence matrix (constructor order shared identically with
`LeanMiriSpec.RodataZstMutLM.LmRodataObs`). -/
inductive MrRodataObs : Type where
  /-- Access/retag/write succeeds without UB. -/
  | ok
  /-- Undefined behavior. -/
  | ub
  /-- Fail-closed unsupported construct or out-of-range case. -/
  | unsupported
  /-- MiniRust specification panic. -/
  | specPanic
  deriving DecidableEq, Repr

/-- Number of canonical `.rodata` ZST `&mut` correspondence cases (`0..13`). -/
def mrRodataCaseCount : Nat := 14

/-- Close an equality goal via kernel definitional reduction (`Eq.refl`, zero compiler-trusting
axioms). -/
local elab "kernel_rfl" : tactic => do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt ← Lean.MVarId.getType' mvarId
  let some (ty, lhs, _) := tgt.eq?
    | Lean.Meta.throwTacticEx `kernel_rfl mvarId "expected equality goal"
  let u ← Lean.Meta.getLevel ty
  mvarId.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) ty lhs)
  Lean.Elab.Tactic.replaceMainGoal []

/-- Require exact agreement across two observations (`unsupported` on disagreement). -/
def rzCombine (a b : MrRodataObs) : MrRodataObs :=
  if a = b then a else .unsupported

/-- Require exact agreement across three observations (`unsupported` on disagreement). -/
def rzCombine3 (a b c : MrRodataObs) : MrRodataObs :=
  rzCombine (rzCombine a b) c

/-- Case `13` combinator: verify `[2..2]` zero-byte subslice succeeds (`zeroObs = .ok`) and
expose the `[0..1]` 1-byte subslice write observation (`writeObs`). -/
def rzSubsliceGate (zeroObs writeObs : MrRodataObs) : MrRodataObs :=
  if zeroObs = .ok then writeObs else .unsupported

/-! ## §1. Real MiniRust `.rodata` Global Boot, 14-Case Program Suite, & Mode Matrix -/

section MiniRustPrograms

open MiniRustSpec MiniRustSpec.Gen MiniRustSpec.LibSpecr MiniRustSpec.Interp
open MiniRustSpec.Correspondence MiniRustSpec.CrossFrameRefAndPanicMR

/-- Global symbol identifier. -/
@[reducible] def globalId (n : Nat) : GlobalName := ⟨⟨n⟩⟩

/-! ### MiniRust types and `PointeeInfo` descriptors -/

@[reducible] def mrU8IntTy : IntType := ⟨.Unsigned, ⟨1⟩⟩
@[reducible] def mrU8Ty : «Type» := .Int mrU8IntTy
@[reducible] def mrUsizeTy : «Type» := .Int IntType.usize_ty
@[reducible] def mrArr0U8Ty : «Type» := .Array mrU8Ty 0
@[reducible] def mrArr4U8Ty : «Type» := .Array mrU8Ty 4
@[reducible] def mrArr3UnitTy : «Type» := .Array unitType 3
@[reducible] def mrSliceU8Ty : «Type» := .Slice mrU8Ty
@[reducible] def mrSliceUnitTy : «Type» := .Slice unitType
@[reducible] def mrAlign8ZstTy : «Type» := .Tuple [] ⟨⟨0⟩, ⟨8⟩, none⟩ none
@[reducible] def mrPairTy : «Type» :=
  .Tuple [(⟨0⟩, rawThinTy), (⟨8⟩, mrUsizeTy)] ⟨⟨16⟩, ⟨8⟩, none⟩ none

@[reducible] def mrArr4U8Pointee : PointeeInfo :=
  { layout := .Sized ⟨4⟩ ⟨1⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }
@[reducible] def mrArr0U8Pointee : PointeeInfo :=
  { layout := .Sized ⟨0⟩ ⟨1⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }
@[reducible] def mrArr3UnitPointee : PointeeInfo :=
  { layout := .Sized ⟨0⟩ ⟨1⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }
@[reducible] def mrUnitPointee : PointeeInfo :=
  { layout := .Sized ⟨0⟩ ⟨1⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }
@[reducible] def mrU8Pointee : PointeeInfo :=
  { layout := .Sized ⟨1⟩ ⟨1⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }
@[reducible] def mrU32Pointee : PointeeInfo :=
  { layout := .Sized ⟨4⟩ ⟨4⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }
@[reducible] def mrAlign8ZstPointee : PointeeInfo :=
  { layout := .Sized ⟨0⟩ ⟨8⟩, inhabited := true, unsafe_cells := .Sized [],
    freeze := true, unpin := true }
@[reducible] def mrSliceU8Pointee : PointeeInfo :=
  { layout := .Slice ⟨1⟩ ⟨1⟩, inhabited := true, unsafe_cells := .Slice [],
    freeze := true, unpin := true }
@[reducible] def mrSliceUnitPointee : PointeeInfo :=
  { layout := .Slice ⟨0⟩ ⟨1⟩, inhabited := true, unsafe_cells := .Slice [],
    freeze := true, unpin := true }

@[reducible] def mrShrArr4U8Ty : «Type» := .Ptr (.Ref .Immutable mrArr4U8Pointee)
@[reducible] def mrMutArr0U8Ty : «Type» := .Ptr (.Ref .Mutable mrArr0U8Pointee)
@[reducible] def mrMutArr3UnitTy : «Type» := .Ptr (.Ref .Mutable mrArr3UnitPointee)
@[reducible] def mrMutUnitTy : «Type» := .Ptr (.Ref .Mutable mrUnitPointee)
@[reducible] def mrMutU8Ty : «Type» := .Ptr (.Ref .Mutable mrU8Pointee)
@[reducible] def mrMutU32RefTy : «Type» := .Ptr (.Ref .Mutable mrU32Pointee)
@[reducible] def mrMutAlign8ZstTy : «Type» := .Ptr (.Ref .Mutable mrAlign8ZstPointee)
@[reducible] def mrMutSliceU8Ty : «Type» := .Ptr (.Ref .Mutable mrSliceU8Pointee)
@[reducible] def mrMutSliceUnitTy : «Type» := .Ptr (.Ref .Mutable mrSliceUnitPointee)
@[reducible] def mrWideRawTy : «Type» := .Ptr (.Raw .ElementCount)

/-! ### Global `.rodata` boot harness (`allocGlobalsM`, `initGlobalsM`, `bootRodataProgramM`) -/

/-- Convert a global byte initializer option to an `AbstractByte`. -/
def globalInitByte {P : Type} : Option UInt8 → AbstractByte P
  | some b => .Init b none
  | none => .Uninit

/-- Allocate a `.Global` allocation for each entry in `prog.globals`. -/
def allocGlobalsM {M : Type} [Memory M] [MemoryOps M] (cm : ConcurrentMemory M) :
    List (GlobalName × Global) →
    Interp (List (GlobalName × ThinPointer (Memory.Provenance M)) × ConcurrentMemory M)
  | [] => pure ([], cm)
  | (name, g) :: rest => do
    let size : Size := ⟨g.bytes.length⟩
    let (ptr, cm1) ← ConcurrentMemory.allocate cm .Global size g.align
    let (ptrs, cm2) ← allocGlobalsM cm1 rest
    pure ((name, ptr) :: ptrs, cm2)

/-- Encode and patch `Global.relocations` into a global's initial byte buffer. -/
def writeGlobalRelocationsM {M : Type} [Memory M] [MemoryOps M]
    (globalPtrs : LibSpecr.Map GlobalName (ThinPointer (Memory.Provenance M))) :
    List (Offset × Relocation) → List (AbstractByte (Memory.Provenance M)) →
    Interp (List (AbstractByte (Memory.Provenance M)))
  | [], bytes => pure bytes
  | (off, rel) :: rest, bytes => do
    let base ← mapIndex globalPtrs rel.name "self.global_ptrs[relocation.name]"
    let ptr := ThinPointer.wrapping_offsetM base (rel.offset.bytes : Int)
    let enc ← Type.encodeM (M := M) (.Ptr (.Raw .None)) (.Ptr (ThinPointer.widen ptr none))
    let bytes' ← writeSubsliceAtIndex bytes (off.bytes : Int) enc
    writeGlobalRelocationsM globalPtrs rest bytes'

/-- Store each global's initial bytes (with relocations) into `cm`. -/
def initGlobalsM {M : Type} [Memory M] [MemoryOps M]
    (globalPtrs : LibSpecr.Map GlobalName (ThinPointer (Memory.Provenance M))) :
    List (GlobalName × Global) → ConcurrentMemory M → Interp (ConcurrentMemory M)
  | [], cm => pure cm
  | (name, g) :: rest, cm => do
    let gPtr ← mapIndex globalPtrs name "self.global_ptrs[global_name]"
    let bytes0 := g.bytes.map (globalInitByte (P := Memory.Provenance M))
    let bytes ← writeGlobalRelocationsM globalPtrs g.relocations bytes0
    let cm1 ← ConcurrentMemory.store cm gPtr bytes g.align .None
    initGlobalsM globalPtrs rest cm1

/-- Boot a single-thread polymorphic `Machine M` (`Mach` or `MachTB`), allocating and
initializing `prog.globals`, populating `global_ptrs` and `fn_ptrs`, and entering `prog.start`. -/
def bootRodataProgramM {M : Type} [Memory M] [MemoryOps M]
    (params : Memory.Params M) (prog : Program) : Interp (Machine M) := do
  let cm0 := ConcurrentMemory.new (M := M) params
  let (globalPtrsList, cm1) ← allocGlobalsM cm0 prog.globals.entries
  let globalPtrs : LibSpecr.Map GlobalName (ThinPointer (Memory.Provenance M)) := ⟨globalPtrsList⟩
  let cm2 ← initGlobalsM globalPtrs prog.globals.entries cm1
  let (fnPtrs, cm3) ← allocFnPtrsM cm2 prog.functions.entries
  let startFn ← mapIndex prog.functions prog.start "prog.functions[prog.start]"
  let m0 : Machine M := {
    prog := prog
    mem := cm3
    intptrcast := ⟨⟨[]⟩⟩
    threads := [{ stack := [], state := .Enabled, unwind_payloads := [] }]
    active_thread := 0
    synchronized_threads := ⟨[]⟩
    locks := []
    global_ptrs := globalPtrs
    fn_ptrs := ⟨fnPtrs⟩
    vtable_ptrs := ⟨[]⟩
    stdout := ⟨[]⟩
    stderr := ⟨[]⟩
  }
  let (startFrame, m1) ← createFrameM m0 startFn .BottomOfStack .Rust u32Ty []
  let (_, m2) ← mutateCurStackM m1 (fun _ => pure ((), [startFrame]))
  pure m2

/-- `allocGlobalsM` on `TBM` preserves `TreeBorrowsMemory.wfLive`. -/
theorem allocGlobalsM_tb_wfLive :
    ∀ (gs : List (GlobalName × Global)) {cm cm' : ConcurrentMemory TBM}
      {ptrs : List (GlobalName × ThinPointer TreeBorrowsProvenance)},
      TreeBorrowsMemory.wfLive cm.memory →
      allocGlobalsM cm gs = .ok (ptrs, cm') →
      TreeBorrowsMemory.wfLive cm'.memory := by
  intro gs
  induction gs with
  | nil =>
    intro cm cm' ptrs hwf h
    simp only [allocGlobalsM] at h
    obtain ⟨_, hcm⟩ := Prod.mk.inj (interp_pure_ok h)
    rw [← hcm]
    exact hwf
  | cons hd rest ih =>
    rcases hd with ⟨name, g⟩
    intro cm cm' ptrs hwf h
    unfold allocGlobalsM at h
    obtain ⟨⟨_, cm1⟩, hal, h⟩ := interp_bind_ok h
    obtain ⟨⟨_, cm2⟩, hrec, h⟩ := interp_bind_ok h
    obtain ⟨_, hcm2⟩ := Prod.mk.inj (interp_pure_ok h)
    have hwf1 : TreeBorrowsMemory.wfLive cm1.memory := by
      unfold ConcurrentMemory.allocate MemoryOps.allocate instMemoryOpsTBM at hal
      obtain ⟨⟨_, tbm1⟩, hta, h1⟩ := interp_bind_ok hal
      obtain ⟨_, hcm1⟩ := Prod.mk.inj (interp_pure_ok h1)
      rw [← hcm1]
      exact TreeBorrowsMemory.allocate_wfLive hwf hta
    rw [← hcm2]
    exact ih hwf1 hrec

/-- `initGlobalsM` on `TBM` preserves `TreeBorrowsMemory.wfLive`. -/
theorem initGlobalsM_tb_wfLive (globalPtrs : LibSpecr.Map GlobalName (ThinPointer TreeBorrowsProvenance)) :
    ∀ (gs : List (GlobalName × Global)) {cm cm' : ConcurrentMemory TBM},
      TreeBorrowsMemory.wfLive cm.memory →
      initGlobalsM globalPtrs gs cm = .ok cm' →
      TreeBorrowsMemory.wfLive cm'.memory
  | [], _, _, hwf, h => by
    obtain rfl := interp_pure_ok h
    exact hwf
  | (_, _) :: rest, cm, cm', hwf, h => by
    unfold initGlobalsM at h
    obtain ⟨_, _, h⟩ := interp_bind_ok h
    obtain ⟨_, _, h⟩ := interp_bind_ok h
    obtain ⟨cm1, hst, h⟩ := interp_bind_ok h
    have hwf1 : TreeBorrowsMemory.wfLive cm1.memory := by
      unfold ConcurrentMemory.store MemoryOps.store instMemoryOpsTBM at hst
      obtain ⟨tbm1, hts, h1⟩ := interp_bind_ok hst
      obtain rfl := interp_pure_ok h1
      exact TreeBorrowsMemory.store_wfLive hwf hts
    exact initGlobalsM_tb_wfLive globalPtrs rest hwf1 h

/-- Booting any MiniRust `Program` with globals into `MachTB` via `bootRodataProgramM`
satisfies `MachTB.wfLive`. -/
theorem bootRodataProgramM_tb_wfLive (params : TreeBorrowsParams) (prog : Program) (m : MachTB)
    (h : bootRodataProgramM (M := TBM) params prog = .ok m) : MachTB.wfLive m := by
  unfold bootRodataProgramM at h
  obtain ⟨⟨globalPtrsList, cm1⟩, hga, h⟩ := interp_bind_ok h
  obtain ⟨cm2, hgi, h⟩ := interp_bind_ok h
  obtain ⟨⟨_, cm3⟩, hfn, h⟩ := interp_bind_ok h
  obtain ⟨startFn, _, h⟩ := interp_bind_ok h
  obtain ⟨⟨startFr, m1⟩, hcr, h⟩ := interp_bind_ok h
  obtain ⟨⟨_, m2⟩, hmut, h⟩ := interp_bind_ok h
  obtain rfl := interp_pure_ok h
  have hwf0 : TreeBorrowsMemory.wfLive (ConcurrentMemory.new (M := TBM) params).memory :=
    TreeBorrowsMemory.new_wfLive params
  have hwf1 : TreeBorrowsMemory.wfLive cm1.memory := allocGlobalsM_tb_wfLive _ hwf0 hga
  have hwf2 : TreeBorrowsMemory.wfLive cm2.memory := initGlobalsM_tb_wfLive _ _ hwf1 hgi
  have hwf3 : TreeBorrowsMemory.wfLive cm3.memory := allocFnPtrsM_tb_wfLive _ hwf2 hfn
  have hwfM1 : MachTB.wfLive m1 := by
    unfold createFrameM at hcr
    obtain ⟨⟨fr1, cm4⟩, hsl, hcr⟩ := interp_bind_ok hcr
    obtain ⟨⟨fr2, cm5⟩, hal, hcr⟩ := interp_bind_ok hcr
    have hwf4 : TreeBorrowsMemory.wfLive cm4.memory := storageLiveM_tb_wfLive hwf3 hsl
    have hAllocArgs : ∀ (args : List LocalName) (fr0 fr' : StackFrame TBM)
        (cm0 cm' : ConcurrentMemory TBM),
        TreeBorrowsMemory.wfLive cm0.memory →
        allocFrameArgsM fr0 cm0 args = .ok (fr', cm') →
        TreeBorrowsMemory.wfLive cm'.memory := by
      intro args
      induction args with
      | nil =>
        intro fr0 fr' cm0 cm' hwf ha
        obtain ⟨_, rfl⟩ := Prod.mk.inj (interp_pure_ok ha)
        exact hwf
      | cons l rest ih =>
        intro fr0 fr' cm0 cm' hwf ha
        unfold allocFrameArgsM at ha
        obtain ⟨⟨frA, cmA⟩, hslA, ha⟩ := interp_bind_ok ha
        exact ih frA fr' cmA cm' (storageLiveM_tb_wfLive hwf hslA) ha
    have hwf5 : TreeBorrowsMemory.wfLive cm5.memory := hAllocArgs _ _ _ _ _ hwf4 hal
    dsimp only at hcr
    split at hcr
    · cases hcr
    · obtain ⟨_, _, hcr⟩ := interp_bind_ok hcr
      obtain ⟨_, _, hcr⟩ := interp_bind_ok hcr
      split at hcr
      · cases hcr
      · split at hcr
        · cases hcr
        · rename_i hLenEq
          have hNil : startFn.args = [] := by
            cases hA : startFn.args with
            | nil => rfl
            | cons _ _ => simp [hA] at hLenEq
          obtain ⟨m3, hinit, hcr⟩ := interp_bind_ok hcr
          obtain ⟨_, rfl⟩ := Prod.mk.inj (interp_pure_ok hcr)
          rw [hNil] at hinit
          obtain rfl := interp_pure_ok hinit
          exact hwf5
  unfold mutateCurStackM at hmut
  obtain ⟨_, _, hmut⟩ := interp_bind_ok hmut
  obtain ⟨_, _, hmut⟩ := interp_bind_ok hmut
  obtain ⟨_, _, hmut⟩ := interp_bind_ok hmut
  obtain ⟨_, rfl⟩ := Prod.mk.inj (interp_pure_ok hmut)
  exact hwfM1

/-- Run `prog` with `bootRodataProgramM` and `runToStopM` on `Machine M` (`BM` or `TBM`),
requiring clean exit with `local_0 = 1`. -/
def rzRunM {M : Type} [Memory M] [MemoryOps M] (params : Memory.Params M) (prog : Program)
    (fuel : Nat := 120) : MrRodataObs :=
  match bootRodataProgramM (M := M) params prog with
  | .error (.ub _) => .ub
  | .error (.specPanic _) => .specPanic
  | .error _ => .unsupported
  | .ok m0 =>
    match runToStopM fuel m0 with
    | .error (.machineStop, mFinal) =>
      match readLocalU32M mFinal (locId 0) with
      | some 1 => .ok
      | _ => .unsupported
    | .error (.ub _, _) => .ub
    | .error (.specPanic _, _) => .specPanic
    | .error (_, _) => .unsupported
    | .ok _ => .unsupported

/-- Dispatch MiniRust execution across `BasicMemory<x86_64>` (`tb = false`) and
`TreeBorrowsMemory<x86_64>` (`tb = true`, `implicit_writes = true`). -/
def rzRun (tb : Bool) (prog : Program) : MrRodataObs :=
  if tb then rzRunM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) prog
  else rzRunM (M := BM) () prog

/-- Extract the exact stopping UB / panic message (or `none` on normal exit). -/
def rzRunStopMsgM {M : Type} [Memory M] [MemoryOps M] (params : Memory.Params M)
    (prog : Program) (fuel : Nat := 120) : Option String :=
  match bootRodataProgramM (M := M) params prog with
  | .error (.ub msg) => some msg
  | .error (.specPanic msg) => some msg
  | .error _ => none
  | .ok m0 =>
    match runToStopM fuel m0 with
    | .error (.ub msg, _) => some msg
    | .error (.specPanic msg, _) => some msg
    | .error (.machineStop, _) => none
    | .error (_, _) => none
    | .ok _ => none

def rzRunStopMsgBasic (prog : Program) : Option String :=
  rzRunStopMsgM (M := BM) () prog

def rzRunStopMsgTB (prog : Program) : Option String :=
  rzRunStopMsgM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) prog

/-! ### 4-byte 8-aligned `.rodata` global & 14-case MiniRust program suite -/

@[reducible] def rodataGlobal : Global :=
  { bytes := [some 1, some 2, some 3, some 4], relocations := [], align := ⟨8⟩ }

@[reducible] def rzLd (i : Nat) : ValueExpr := .Load (.Local (locId i))
@[reducible] def rzLc (i : Nat) : PlaceExpr := .Local (locId i)

@[reducible] def rzWide (thinExpr : ValueExpr) (lenVal : Int) : ValueExpr :=
  .UnOp (.Cast (.Transmute mrWideRawTy))
    (.Tuple [thinExpr, .Constant (.Int lenVal) mrUsizeTy] mrPairTy)

@[reducible] def rzOffset (thinExpr : ValueExpr) (delta : Int) : ValueExpr :=
  .BinOp (.PtrOffset true) thinExpr (cIsize delta)

@[reducible] def rzNullThin : ValueExpr := .Constant (.PointerWithoutProvenance 0) rawThinTy
@[reducible] def rzDanglingThin : ValueExpr := .Constant (.PointerWithoutProvenance 8) rawThinTy

/-- Prologue establishing `_1 : &'static [u8; 4]` (creating a `Frozen` Tree Borrows node `[0]`
on `MachTB`) and `_2 : *const ()` preserving that `Frozen` `.rodata` provenance. -/
@[reducible] def rodataSetup : List Statement :=
  [.StorageLive (locId 1),
   .StorageLive (locId 2),
   .Assign (rzLc 1)
     (.AddrOf (.Deref (.Constant (.GlobalPointer ⟨globalId 0, ⟨0⟩⟩) rawThinTy) mrArr4U8Ty)
       (.Ref .Immutable mrArr4U8Pointee)),
   .Assign (rzLc 2) (.UnOp (.Cast (.Transmute rawThinTy)) (rzLd 1))]

def mkExtraLocals (idx : Nat) : List «Type» → List (LocalName × «Type»)
  | [] => []
  | ty :: rest => (locId idx, ty) :: mkExtraLocals (idx + 1) rest

def mkLiveExtraStmts (idx : Nat) : List «Type» → List Statement
  | [] => []
  | _ :: rest => .StorageLive (locId idx) :: mkLiveExtraStmts (idx + 1) rest

/-- Build a single-block `.rodata` MiniRust program starting at `global 0` (`rodataGlobal`),
entering with `rodataSetup` + live `extraLocals`, running `stmts`, and setting `ret := 1`. -/
def mkRzProg (extraLocals : List «Type») (stmts : List Statement) : Program :=
  let locals := (locId 0, u32Ty) :: (locId 1, mrShrArr4U8Ty) :: (locId 2, rawThinTy) ::
    mkExtraLocals 3 extraLocals
  let bodyStmts :=
    rodataSetup ++ mkLiveExtraStmts 3 extraLocals ++ stmts ++ [.Assign (rzLc 0) (cU32 1)]
  { functions := ⟨[(fnId 0, mkFn locals [] (locId 0) [(bbId 0, ⟨bodyStmts, exitTerm, .Regular⟩)])]⟩
    start := fnId 0
    globals := ⟨[(globalId 0, rodataGlobal)]⟩
    traits := ⟨[]⟩
    vtables := ⟨[]⟩ }

/-- Case `0`: promoted `.rodata` `&mut [] : &mut [u8]` (`len = 0, elemSz = 1`, `Unsize` +
reborrow + `FnEntry` retag). -/
def mrRzProg0 : Program :=
  mkRzProg [mrMutArr0U8Ty, rawThinTy, mrWideRawTy, mrMutSliceU8Ty]
    [.Assign (rzLc 3) (.AddrOf (.Deref (rzLd 2) mrArr0U8Ty) (.Ref .Mutable mrArr0U8Pointee)),
     .Assign (rzLc 4) (.UnOp .GetThinPointer (rzLd 3)),
     .Assign (rzLc 5) (rzWide (rzLd 4) 0),
     .Assign (rzLc 6) (.AddrOf (.Deref (rzLd 5) mrSliceU8Ty) (.Ref .Mutable mrSliceU8Pointee)),
     .Validate (rzLc 6) true]

/-- Case `1`: promoted `.rodata` `&mut [()]` (`len = 3, elemSz = 0`, matching
`zerocopy/src/lib.rs:7442`) + `FnEntry` retag + ZST element store. -/
def mrRzProg1 : Program :=
  mkRzProg [mrMutArr3UnitTy, rawThinTy, mrWideRawTy, mrMutSliceUnitTy]
    [.Assign (rzLc 3) (.AddrOf (.Deref (rzLd 2) mrArr3UnitTy) (.Ref .Mutable mrArr3UnitPointee)),
     .Assign (rzLc 4) (.UnOp .GetThinPointer (rzLd 3)),
     .Assign (rzLc 5) (rzWide (rzLd 4) 3),
     .Assign (rzLc 6)
       (.AddrOf (.Deref (rzLd 5) mrSliceUnitTy) (.Ref .Mutable mrSliceUnitPointee)),
     .Validate (rzLc 6) true,
     .Assign (.Index (.Deref (rzLd 6) mrSliceUnitTy) (.Constant (.Int 2) mrUsizeTy))
       (.Tuple [] unitType)]

/-- Case `2`: `.rodata` thin `&mut ()` at offset `0` + default retag + 0-byte store `*r = ()`. -/
def mrRzProg2 : Program :=
  mkRzProg [mrMutUnitTy]
    [.Assign (rzLc 3) (.AddrOf (.Deref (rzLd 2) unitType) (.Ref .Mutable mrUnitPointee)),
     .Validate (rzLc 3) false,
     .Assign (.Deref (rzLd 3) unitType) (.Tuple [] unitType)]

/-- Case `3`: `.rodata` thin `&mut ()` at non-zero offset `2` + `FnEntry` retag + `*r = ()`. -/
def mrRzProg3 : Program :=
  mkRzProg [rawThinTy, mrMutUnitTy]
    [.Assign (rzLc 3) (rzOffset (rzLd 2) 2),
     .Assign (rzLc 4) (.AddrOf (.Deref (rzLd 3) unitType) (.Ref .Mutable mrUnitPointee)),
     .Validate (rzLc 4) true,
     .Assign (.Deref (rzLd 4) unitType) (.Tuple [] unitType)]

/-- Case `4`: `.rodata` `&mut [u8; 0] -> &mut [u8]` coercion + default retag. -/
def mrRzProg4 : Program :=
  mkRzProg [mrMutArr0U8Ty, rawThinTy, mrWideRawTy, mrMutSliceU8Ty]
    [.Assign (rzLc 3) (.AddrOf (.Deref (rzLd 2) mrArr0U8Ty) (.Ref .Mutable mrArr0U8Pointee)),
     .Assign (rzLc 4) (.UnOp .GetThinPointer (rzLd 3)),
     .Assign (rzLc 5) (rzWide (rzLd 4) 0),
     .Assign (rzLc 6) (.AddrOf (.Deref (rzLd 5) mrSliceU8Ty) (.Ref .Mutable mrSliceU8Pointee)),
     .Validate (rzLc 6) false]

/-- Case `5`: `.rodata` end-of-static slice fallback (`offset = 4`, `remBytes = 0`, `len = 0`). -/
def mrRzProg5 : Program :=
  mkRzProg [rawThinTy, mrWideRawTy, mrMutSliceU8Ty]
    [.Assign (rzLc 3) (rzOffset (rzLd 2) 4),
     .Assign (rzLc 4) (rzWide (rzLd 3) 0),
     .Assign (rzLc 5) (.AddrOf (.Deref (rzLd 4) mrSliceU8Ty) (.Ref .Mutable mrSliceU8Pointee)),
     .Validate (rzLc 5) true]

/-- Case `6a`: `Validate(_, true)` (`FnEntry`) on `.rodata` `&mut [] : &mut [u8]`. -/
def mrRzProg6a : Program :=
  mkRzProg [mrWideRawTy, mrMutSliceU8Ty]
    [.Assign (rzLc 3) (rzWide (rzLd 2) 0),
     .Assign (rzLc 4) (.AddrOf (.Deref (rzLd 3) mrSliceU8Ty) (.Ref .Mutable mrSliceU8Pointee)),
     .Validate (rzLc 4) true]

/-- Case `6b`: `Validate(_, true)` (`FnEntry`) on `.rodata` `&mut [(); 3] : &mut [()]`. -/
def mrRzProg6b : Program :=
  mkRzProg [mrWideRawTy, mrMutSliceUnitTy]
    [.Assign (rzLc 3) (rzWide (rzLd 2) 3),
     .Assign (rzLc 4)
       (.AddrOf (.Deref (rzLd 3) mrSliceUnitTy) (.Ref .Mutable mrSliceUnitPointee)),
     .Validate (rzLc 4) true]

/-- Case `6c`: `Validate(_, true)` (`FnEntry`) on `.rodata` thin `&mut ()`. -/
def mrRzProg6c : Program :=
  mkRzProg [mrMutUnitTy]
    [.Assign (rzLc 3) (.AddrOf (.Deref (rzLd 2) unitType) (.Ref .Mutable mrUnitPointee)),
     .Validate (rzLc 3) true]

/-- Case `7a`: dangling non-null aligned `&mut [] : &mut [u8]` (`NonNull::dangling()`) +
`FnEntry` retag. -/
def mrRzProg7a : Program :=
  mkRzProg [mrWideRawTy, mrMutSliceU8Ty]
    [.Assign (rzLc 3) (rzWide rzDanglingThin 0),
     .Assign (rzLc 4) (.AddrOf (.Deref (rzLd 3) mrSliceU8Ty) (.Ref .Mutable mrSliceU8Pointee)),
     .Validate (rzLc 4) true]

/-- Case `7b`: dangling non-null aligned `&mut [(); 3] : &mut [()]` (`NonNull::dangling()`) +
`FnEntry` retag. -/
def mrRzProg7b : Program :=
  mkRzProg [mrWideRawTy, mrMutSliceUnitTy]
    [.Assign (rzLc 3) (rzWide rzDanglingThin 3),
     .Assign (rzLc 4)
       (.AddrOf (.Deref (rzLd 3) mrSliceUnitTy) (.Ref .Mutable mrSliceUnitPointee)),
     .Validate (rzLc 4) true]

/-- Case `8`: dangling **NULL** `&mut [] : &mut [u8]` (`addr = 0, len = 0`). -/
def mrRzProg8 : Program :=
  mkRzProg [mrWideRawTy, mrMutSliceU8Ty]
    [.Assign (rzLc 3) (rzWide rzNullThin 0),
     .Assign (rzLc 4) (.AddrOf (.Deref (rzLd 3) mrSliceU8Ty) (.Ref .Mutable mrSliceU8Pointee)),
     .Validate (rzLc 4) true]

/-- Case `9`: non-zero `&mut [u8]` (`len = 4`) store of 4 bytes into `.rodata` (TB `Frozen` UB,
`BasicMemory` ok). -/
def mrRzProg9 : Program :=
  mkRzProg [mrWideRawTy, mrMutSliceU8Ty]
    [.Assign (rzLc 3) (rzWide (rzLd 2) 4),
     .Assign (rzLc 4) (.AddrOf (.Deref (rzLd 3) mrSliceU8Ty) (.Ref .Mutable mrSliceU8Pointee)),
     .Assign (.Index (.Deref (rzLd 4) mrSliceU8Ty) (.Constant (.Int 0) mrUsizeTy))
       (.Constant (.Int 10) mrU8Ty),
     .Assign (.Index (.Deref (rzLd 4) mrSliceU8Ty) (.Constant (.Int 1) mrUsizeTy))
       (.Constant (.Int 20) mrU8Ty),
     .Assign (.Index (.Deref (rzLd 4) mrSliceU8Ty) (.Constant (.Int 2) mrUsizeTy))
       (.Constant (.Int 30) mrU8Ty),
     .Assign (.Index (.Deref (rzLd 4) mrSliceU8Ty) (.Constant (.Int 3) mrUsizeTy))
       (.Constant (.Int 40) mrU8Ty)]

/-- Case `10`: 1-byte `&mut u8` store into `.rodata` (TB `Frozen` UB, `BasicMemory` ok). -/
def mrRzProg10 : Program :=
  mkRzProg [mrMutU8Ty]
    [.Assign (rzLc 3) (.AddrOf (.Deref (rzLd 2) mrU8Ty) (.Ref .Mutable mrU8Pointee)),
     .Assign (.Deref (rzLd 3) mrU8Ty) (.Constant (.Int 99) mrU8Ty)]

/-- Case `11`: default retag (`Validate(_, false)`) of non-zero `&mut u32` in `.rodata`
(create-only succeeds under TB lazy `Reserved` write protection and under `BasicMemory`). -/
def mrRzProg11 : Program :=
  mkRzProg [mrMutU32RefTy]
    [.Assign (rzLc 3) (.AddrOf (.Deref (rzLd 2) u32Ty) (.Ref .Mutable mrU32Pointee)),
     .Validate (rzLc 3) false]

/-- Case `11` companion: `Validate(_, true)` (`FnEntry` with `implicit_writes = true`) on the
same non-zero `&mut u32` in `.rodata` DOES fault `.ub` under `MachTB` (while still `.ok` under
`BasicMemory`). -/
def mrRzProg11FnEntry : Program :=
  mkRzProg [mrMutU32RefTy]
    [.Assign (rzLc 3) (.AddrOf (.Deref (rzLd 2) u32Ty) (.Ref .Mutable mrU32Pointee)),
     .Validate (rzLc 3) true]

/-- Case `12`: misaligned `#[repr(align(8))] struct Align8Zst` at offset `1` of 8-aligned
`.rodata`. -/
def mrRzProg12 : Program :=
  mkRzProg [rawThinTy, mrMutAlign8ZstTy]
    [.Assign (rzLc 3) (rzOffset (rzLd 2) 1),
     .Assign (rzLc 4)
       (.AddrOf (.Deref (rzLd 3) mrAlign8ZstTy) (.Ref .Mutable mrAlign8ZstPointee)),
     .Validate (rzLc 4) false]

/-- Case `13` Half B (`zeroObs`): 0-byte subslice `[2..2]` at offset `2` of `.rodata` `[u8; 4]`
(`FnEntry` retag). -/
def mrRzProg13Zero : Program :=
  mkRzProg [rawThinTy, mrWideRawTy, mrMutSliceU8Ty]
    [.Assign (rzLc 3) (rzOffset (rzLd 2) 2),
     .Assign (rzLc 4) (rzWide (rzLd 3) 0),
     .Assign (rzLc 5) (.AddrOf (.Deref (rzLd 4) mrSliceU8Ty) (.Ref .Mutable mrSliceU8Pointee)),
     .Validate (rzLc 5) true]

/-- Case `13` Half A (`writeObs`): 1-byte subslice `[0..1]` store into `.rodata` `[u8; 4]`. -/
def mrRzProg13Write : Program :=
  mkRzProg [mrWideRawTy, mrMutSliceU8Ty]
    [.Assign (rzLc 3) (rzWide (rzLd 2) 1),
     .Assign (rzLc 4) (.AddrOf (.Deref (rzLd 3) mrSliceU8Ty) (.Ref .Mutable mrSliceU8Pointee)),
     .Assign (.Index (.Deref (rzLd 4) mrSliceU8Ty) (.Constant (.Int 0) mrUsizeTy))
       (.Constant (.Int 170) mrU8Ty)]

/-- Every MiniRust program evaluated by the 14-case observer. -/
def mrRodataAllProgs : List Program :=
  [mrRzProg0, mrRzProg1, mrRzProg2, mrRzProg3, mrRzProg4, mrRzProg5,
   mrRzProg6a, mrRzProg6b, mrRzProg6c, mrRzProg7a, mrRzProg7b,
   mrRzProg8, mrRzProg9, mrRzProg10, mrRzProg11, mrRzProg11FnEntry,
   mrRzProg12, mrRzProg13Zero, mrRzProg13Write]

/-- **Real MiniRust observer**: `treeBorrows = false` runs unmodified `MiniRustSpec.Interp` on
`Mach` (`BasicMemory<x86_64>`), `treeBorrows = true` on `MachTB` (`TreeBorrowsMemory<x86_64>`,
`implicit_writes = true`); fail-closed `.unsupported` for `caseIdx ≥ 14`. -/
def mrRodataObserve (treeBorrows : Bool) (caseIdx : Nat) : MrRodataObs :=
  match caseIdx with
  | 0 => rzRun treeBorrows mrRzProg0
  | 1 => rzRun treeBorrows mrRzProg1
  | 2 => rzRun treeBorrows mrRzProg2
  | 3 => rzRun treeBorrows mrRzProg3
  | 4 => rzRun treeBorrows mrRzProg4
  | 5 => rzRun treeBorrows mrRzProg5
  | 6 => rzCombine3 (rzRun treeBorrows mrRzProg6a) (rzRun treeBorrows mrRzProg6b)
      (rzRun treeBorrows mrRzProg6c)
  | 7 => rzCombine (rzRun treeBorrows mrRzProg7a) (rzRun treeBorrows mrRzProg7b)
  | 8 => rzRun treeBorrows mrRzProg8
  | 9 => rzRun treeBorrows mrRzProg9
  | 10 => rzRun treeBorrows mrRzProg10
  | 11 => rzRun treeBorrows mrRzProg11
  | 12 => rzRun treeBorrows mrRzProg12
  | 13 => rzSubsliceGate (rzRun treeBorrows mrRzProg13Zero) (rzRun treeBorrows mrRzProg13Write)
  | _ => .unsupported

/-- Expected 14-case MiniRust table for `treeBorrows = false` (`Mach` / `BasicMemory`). -/
def mrRodataExpectedBasic : List MrRodataObs :=
  [.ok, .ok, .ok, .ok, .ok, .ok, .ok, .ok, .ub, .ok, .ok, .ok, .ub, .ok]

/-- Expected 14-case MiniRust table for `treeBorrows = true` (`MachTB` / `TreeBorrowsMemory`). -/
def mrRodataExpectedTb : List MrRodataObs :=
  [.ok, .ok, .ok, .ok, .ok, .ok, .ok, .ok, .ub, .ub, .ub, .ok, .ub, .ub]

/-- **Kernel-checked 28-cell MiniRust table** (`14` cases × `Mach` / `MachTB`), every cell
executed through `bootRodataProgramM` / `runToStopM` (`stepM`) and closed purely by kernel
reduction. -/
theorem mrRodataObserve_table :
    (List.range mrRodataCaseCount).map (mrRodataObserve false) = mrRodataExpectedBasic ∧
    (List.range mrRodataCaseCount).map (mrRodataObserve true) = mrRodataExpectedTb := by
  constructor <;> kernel_rfl

/-- Out-of-range cases are fail-closed `.unsupported` in both modes. -/
theorem mrRodataObserve_out_of_range (tb : Bool) (idx : Nat) (h : mrRodataCaseCount ≤ idx) :
    mrRodataObserve tb idx = .unsupported := by
  unfold mrRodataCaseCount at h
  unfold mrRodataObserve
  split <;> first | rfl | omega

/-- Exact Tree Borrows mode-sensitivity predicate across `0..13`: only non-zero `.rodata`
write cases `{9, 10, 13}` flip from `.ok` (`BasicMemory`) to `.ub` (`TreeBorrowsMemory`). -/
def mrRodataCaseModeSensitive : Nat → Bool
  | 9 => true
  | 10 => true
  | 13 => true
  | _ => false

/-- **Exact MiniRust Tree Borrows mode-sensitivity `↔`**: `Mach` and `MachTB` disagree on
`idx < 14` if and only if `idx ∈ {9, 10, 13}`. -/
theorem mrRodataObserve_mode_sensitivity :
    (∀ idx, idx < mrRodataCaseCount →
      (mrRodataObserve false idx ≠ mrRodataObserve true idx ↔
        mrRodataCaseModeSensitive idx = true)) := by
  have hB := mrRodataObserve_table.1
  have hT := mrRodataObserve_table.2
  have hAll : ((List.range mrRodataCaseCount).all fun idx =>
      decide ((mrRodataExpectedBasic[idx]? ≠ mrRodataExpectedTb[idx]?) ↔
        mrRodataCaseModeSensitive idx = true)) = true := by decide
  have cellB : ∀ idx, idx < mrRodataCaseCount →
      some (mrRodataObserve false idx) = mrRodataExpectedBasic[idx]? := by
    intro idx hi
    have h' := congrArg (fun l => l[idx]?) hB
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have cellT : ∀ idx, idx < mrRodataCaseCount →
      some (mrRodataObserve true idx) = mrRodataExpectedTb[idx]? := by
    intro idx hi
    have h' := congrArg (fun l => l[idx]?) hT
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  intro idx hi
  have hIff := of_decide_eq_true (List.all_eq_true.mp hAll idx (List.mem_range.mpr hi))
  rw [← cellB idx hi, ← cellT idx hi] at hIff
  simpa [Option.some.injEq] using hIff

/-- **`MachTB.wfLive` preservation across all canonical `.rodata` programs**: every booted and
executed `MachTB` run preserves the live-allocation Tree Borrows invariant. -/
theorem mrRodataProg_tb_wfLive (prog : Program) (m0 : MachTB)
    (_hMem : prog ∈ mrRodataAllProgs)
    (hBoot : bootRodataProgramM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) prog = .ok m0)
    (fuel : Nat) :
    match runToStopM fuel m0 with
    | .ok mEnd => MiniRustSpec.Correspondence.MachTB.wfLive mEnd
    | .error (_, mStop) => MiniRustSpec.Correspondence.MachTB.wfLive mStop :=
  runToStopM_tb_wfLive fuel
    (bootRodataProgramM_tb_wfLive ({ implicit_writes := true } : TreeBorrowsParams) prog m0 hBoot)

/-- Non-vacuity witness for `mrRodataProg_tb_wfLive`: `mrRzProg9` boots cleanly on `MachTB`. -/
theorem mr_rzProg9_boot_tb_ok :
    ∃ m0 : MachTB,
      bootRodataProgramM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) mrRzProg9 = .ok m0 := by
  have hne : (bootRodataProgramM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) mrRzProg9).toBool = true := by
    kernel_rfl
  cases h : bootRodataProgramM (M := TBM) ({ implicit_writes := true } : TreeBorrowsParams) mrRzProg9 with
  | ok m0 => exact ⟨m0, rfl⟩
  | error e => rw [h] at hne; cases hne

/-- **Exact UB diagnostics on `Mach` and `MachTB`**: null safe slice, unaligned ZST `&mut`, and
Tree Borrows `Frozen` local writes fault for their exact semantic root causes. -/
theorem mr_rodata_exact_ub_diagnostics :
    rzRunStopMsgBasic mrRzProg8 = some "Value::Ptr: null safe pointer" ∧
    rzRunStopMsgTB mrRzProg8 = some "Value::Ptr: null safe pointer" ∧
    rzRunStopMsgBasic mrRzProg9 = none ∧
    rzRunStopMsgTB mrRzProg9 = some "Tree Borrows: local write of Frozen reference" ∧
    rzRunStopMsgBasic mrRzProg10 = none ∧
    rzRunStopMsgTB mrRzProg10 = some "Tree Borrows: local write of Frozen reference" ∧
    rzRunStopMsgBasic mrRzProg12 = some "Value::Ptr: unaligned safe pointer" ∧
    rzRunStopMsgTB mrRzProg12 = some "Value::Ptr: unaligned safe pointer" ∧
    rzRunStopMsgBasic mrRzProg13Zero = none ∧
    rzRunStopMsgTB mrRzProg13Zero = none ∧
    rzRunStopMsgBasic mrRzProg13Write = none ∧
    rzRunStopMsgTB mrRzProg13Write = some "Tree Borrows: local write of Frozen reference" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **Case `11` companion (`FnEntry` `implicit_writes` vs default `Reserved`)**: default retag
(`Validate(_, false)`) on non-zero `&mut u32` in `.rodata` uses unprotected `Reserved`
(`init_access = Read`), returning `.ok` under `MachTB`, whereas `FnEntry` retag
(`Validate(_, true)` with `implicit_writes = true`) initializes `.Prot .Unique` (`init_access = Write`)
and faults with `"Tree Borrows: local write of Frozen reference"` on `MachTB` (staying `.ok` on
`Mach`). -/
theorem mr_case11_fnentry_vs_default_retag_tb :
    rzRun false mrRzProg11 = .ok ∧
    rzRun true mrRzProg11 = .ok ∧
    rzRun false mrRzProg11FnEntry = .ok ∧
    rzRun true mrRzProg11FnEntry = .ub ∧
    rzRunStopMsgTB mrRzProg11FnEntry = some "Tree Borrows: local write of Frozen reference" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **Case `13` subslice split**: `[2..2]` zero-byte `.rodata` subslice succeeds in both modes
while `[0..1]` 1-byte write succeeds in `Mach` and faults in `MachTB`. -/
theorem mr_case13_subslice_split :
    rzRun false mrRzProg13Zero = .ok ∧
    rzRun true mrRzProg13Zero = .ok ∧
    rzRun false mrRzProg13Write = .ok ∧
    rzRun true mrRzProg13Write = .ub ∧
    mrRodataObserve false 13 = .ok ∧
    mrRodataObserve true 13 = .ub := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- Individual `Case 6` (`a, b, c`) and `Case 7` (`a, b`) subcase verification. -/
theorem mr_rodata_case6_case7_subcases :
    rzRun false mrRzProg6a = .ok ∧ rzRun true mrRzProg6a = .ok ∧
    rzRun false mrRzProg6b = .ok ∧ rzRun true mrRzProg6b = .ok ∧
    rzRun false mrRzProg6c = .ok ∧ rzRun true mrRzProg6c = .ok ∧
    rzRun false mrRzProg7a = .ok ∧ rzRun true mrRzProg7a = .ok ∧
    rzRun false mrRzProg7b = .ok ∧ rzRun true mrRzProg7b = .ok := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

end MiniRustPrograms

/-! ## §2. Universal Structural MiniRust Laws (`BasicMemory`, `TreeBorrowsMemory`, `checkPtrM`) -/

section UniversalLaws

open MiniRustSpec MiniRustSpec.Gen MiniRustSpec.LibSpecr MiniRustSpec.Interp

private theorem mr_pure_bind {α β : Type} (a : α) (f : α → Interp β) :
    (pure a >>= f) = f a := rfl

private theorem interp_bind_err_local {α β : Type} (e : Stop) (f : α → Interp β) :
    ((Except.error e : Interp α) >>= f) = Except.error e := rfl

private theorem ensureElseUb_true_local (msg : String) : ensureElseUb true msg = pure () := rfl
private theorem ensureElseUb_false_local (msg : String) : ensureElseUb false msg = ub msg := rfl

/-- Universal `BasicMemory::check_ptr` zero-size law: checking `len = 0` skips allocation lookup
and provenance checks, returning `pure none`. -/
theorem mr_basic_check_ptr_zero {ProvExtra AllocExtra : Type}
    (mem : BasicMemory x86_64 ProvExtra AllocExtra)
    (ptr : ThinPointer (Provenance ProvExtra)) :
    BasicMemory.check_ptr mem ptr ⟨0⟩ = pure none := by
  unfold BasicMemory.check_ptr
  exact ite_eq_left rfl

/-- Universal `BM.check_ptr` zero-size law. -/
theorem mr_bm_check_ptr_zero (mem : BM) (ptr : Ptr) :
    BM.check_ptr mem ptr ⟨0⟩ = pure none := by
  unfold BM.check_ptr
  exact ite_eq_left rfl

/-- Universal zero-byte `BasicMemory::store` law: at any aligned pointer (including provenance-free,
dangling, or read-only pointers), storing `[]` returns `pure mem` without invoking `handleExtra`. -/
theorem mr_basic_store_zero_noop {ProvExtra AllocExtra : Type}
    (mem : BasicMemory x86_64 ProvExtra AllocExtra)
    (ptr : ThinPointer (Provenance ProvExtra)) (align : Align)
    (handleExtra : AllocExtra → ProvExtra → Offset → Interp AllocExtra)
    (hAlign : Align.is_aligned align ptr.addr = true) :
    BasicMemory.store mem ptr [] align handleExtra = pure mem := by
  unfold BasicMemory.store
  rw [hAlign, Bool.not_true, ite_eq_right Bool.false_ne_true]
  dsimp only [List.length]
  rw [mr_basic_check_ptr_zero]
  rfl

/-- Universal zero-byte `BM.store` law (`BasicMemory<x86_64>`). -/
theorem mr_bm_store_zero_noop (mem : BM) (ptr : Ptr) (align : Align)
    (hAlign : Align.is_aligned align ptr.addr = true) :
    BM.store mem ptr [] align = pure mem := by
  unfold BM.store
  rw [hAlign, Bool.not_true, ite_eq_right Bool.false_ne_true]
  dsimp only [List.length]
  rw [mr_bm_check_ptr_zero]
  rfl

/-- Universal zero-byte `TreeBorrowsMemory::store` law: at any aligned pointer (even into a
`Frozen` subtree or provenance-free address), storing `0` bytes performs zero `Node.access` calls
and leaves memory unchanged. -/
theorem mr_tb_store_zero_noop (tbm : TBM) (ptr : ThinPointer TreeBorrowsProvenance)
    (align : Align) (hAlign : Align.is_aligned align ptr.addr = true) :
    TreeBorrowsMemory.store tbm ptr [] align = pure tbm := by
  cases tbm
  unfold TreeBorrowsMemory.store
  dsimp only [List.length]
  rw [mr_basic_store_zero_noop _ ptr align _ hAlign]
  rfl

/-- Universal zero-byte `BasicMemory::load` law: at any aligned pointer, loading `0` bytes
returns `pure ([], mem)` without invoking `handleExtra`. -/
theorem mr_basic_load_zero_noop {ProvExtra AllocExtra : Type}
    (mem : BasicMemory x86_64 ProvExtra AllocExtra)
    (ptr : ThinPointer (Provenance ProvExtra)) (align : Align)
    (handleExtra : AllocExtra → ProvExtra → Offset → Interp AllocExtra)
    (hAlign : Align.is_aligned align ptr.addr = true) :
    BasicMemory.load mem ptr ⟨0⟩ align handleExtra = pure ([], mem) := by
  unfold BasicMemory.load
  rw [hAlign, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [mr_basic_check_ptr_zero]
  rfl

/-- Universal zero-byte `BM.load` law (`BasicMemory<x86_64>`). -/
theorem mr_bm_load_zero_noop (mem : BM) (ptr : Ptr) (align : Align)
    (hAlign : Align.is_aligned align ptr.addr = true) :
    BM.load mem ptr ⟨0⟩ align = pure ([], mem) := by
  unfold BM.load
  rw [hAlign, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [mr_bm_check_ptr_zero]
  rfl

/-- Universal zero-byte `TreeBorrowsMemory::load` law: loading `0` bytes at any aligned pointer
performs zero `Node.access` calls and returns `([], tbm)`. -/
theorem mr_tb_load_zero_noop (tbm : TBM) (ptr : ThinPointer TreeBorrowsProvenance)
    (align : Align) (hAlign : Align.is_aligned align ptr.addr = true) :
    TreeBorrowsMemory.load tbm ptr ⟨0⟩ align = pure ([], tbm) := by
  cases tbm
  unfold TreeBorrowsMemory.load
  rw [mr_basic_load_zero_noop _ ptr align _ hAlign]
  rfl

/-- Universal `BasicMemory` no-op retag law: `MemoryOps.retag_ptr` and `ConcurrentMemory.retag_ptr`
on `BasicMemory<x86_64>` are unconditionally the identity (`Cases 9, 10, 11, 13` never reject in
`BasicMemory`). -/
theorem mr_basic_retag_ptr_noop (mem : BM) (fe : Memory.FrameExtra BM)
    (ptr : Pointer (Memory.Provenance BM)) (ptrTy : PtrType)
    (fnEntry fnImplicitWrites : Bool)
    (vtableLookup : ThinPointer (Memory.Provenance BM) → Interp VTable) :
    MemoryOps.retag_ptr mem fe ptr ptrTy fnEntry fnImplicitWrites vtableLookup =
      .ok (ptr, mem, fe) := rfl

theorem mr_concurrent_basic_retag_ptr_noop (cm : ConcurrentMemory BM) (fe : Memory.FrameExtra BM)
    (ptr : Pointer (Memory.Provenance BM)) (ptrTy : PtrType)
    (fnEntry fnImplicitWrites : Bool)
    (vtableLookup : ThinPointer (Memory.Provenance BM) → Interp VTable) :
    ConcurrentMemory.retag_ptr cm fe ptr ptrTy fnEntry fnImplicitWrites vtableLookup =
      .ok (ptr, cm, fe) := rfl

/-- Universal `TreeBorrowsMemory::reborrowInitAccess` law for `inside = []`: a zero-sized pointee
triggers zero initial read/write tree accesses (even on `FnEntry` with `implicit_writes = true`). -/
theorem mr_tb_reborrowInitAccess_nil (childPath : Path) (offset : Offset) (idx : Nat)
    (root : Node) :
    TreeBorrowsMemory.reborrowInitAccess childPath offset idx [] root = pure root := rfl

/-- Universal `TreeBorrowsMemory::reborrow` law on provenance-free ZSTs (`inside = []`,
`provenance = none`): succeeds unchanged without dereferencing memory or creating a tree node. -/
theorem mr_tb_reborrow_zero_noprov_ok (tbm : TBM) (addr : Address)
    (outside : Permission) (prot : Protected) (fe : TreeBorrowsFrameExtra) :
    TreeBorrowsMemory.reborrow tbm ⟨addr, none⟩
        { inside := [], outside := outside, «protected» := prot } fe =
      pure (⟨addr, none⟩, tbm, fe) := by
  unfold TreeBorrowsMemory.reborrow
  dsimp only [List.length]
  rw [mr_basic_check_ptr_zero, mr_pure_bind]
  rw [ite_eq_right (by decide)]

/-- `cellsToFreezeMask` on zero size (`⟨0⟩`) is `pure []`. -/
theorem mr_cellsToFreezeMask_zero : cellsToFreezeMask [] ⟨0⟩ = pure [] := by rfl

theorem mr_list_flatten_replicate_nil :
    ∀ k : Nat, (List.replicate k ([] : List Bool)).flatten = []
  | 0 => rfl
  | k + 1 => mr_list_flatten_replicate_nil k

/-- `UnsafeCellStrategy::freeze_mask` on every sized ZST returns `pure []`. -/
theorem mr_freeze_mask_zst_sized {Provenance : Type}
    (vt : ThinPointer Provenance → Interp VTable) (a : Align)
    (meta_ : Option (PointerMeta Provenance)) :
    UnsafeCellStrategy.freeze_mask vt (.Sized []) (.Sized ⟨0⟩ a) meta_ = pure [] := rfl

/-- `UnsafeCellStrategy::freeze_mask` on every slice of ZSTs `[(); n]` (`n : Int`) returns `pure []`. -/
theorem mr_freeze_mask_zst_slice {Provenance : Type}
    (vt : ThinPointer Provenance → Interp VTable) (a : Align) (n : Int) :
    UnsafeCellStrategy.freeze_mask vt (.Slice []) (.Slice ⟨0⟩ a) (some (.ElementCount n)) =
      pure [] := by
  unfold UnsafeCellStrategy.freeze_mask
  rw [mr_cellsToFreezeMask_zero, mr_pure_bind]
  rw [mr_list_flatten_replicate_nil n.toNat]

/-- `UnsafeCellStrategy::freeze_mask` on every 0-length slice (`ElementCount 0`) of sized
elements returns `pure []`. -/
theorem mr_freeze_mask_empty_slice {Provenance : Type}
    (vt : ThinPointer Provenance → Interp VTable) (cells : List (Offset × Size))
    (s : Size) (a : Align) (mask : List Bool) (hMask : cellsToFreezeMask cells s = pure mask) :
    UnsafeCellStrategy.freeze_mask vt (.Slice cells) (.Slice s a) (some (.ElementCount 0)) =
      pure [] := by
  unfold UnsafeCellStrategy.freeze_mask
  rw [hMask]
  rfl

/-- Exact Tree Borrows permission law: local write through `.Unprot .Frozen` always faults. -/
theorem mr_perm_frozen_local_write :
    Permission.transition (.Unprot .Frozen) .Write .Local =
      ub "Tree Borrows: local write of Frozen reference" := rfl

/-- Universal `Node::transitionRange` UB law: any non-empty local write (`k + 1` bytes) starting
at an offset with permission `.Unprot .Frozen` faults with
`"Tree Borrows: local write of Frozen reference"`. -/
theorem mr_node_transitionRange_frozen_ub (offset k : Nat) (perms : List Permission)
    (hPerm : perms[offset]? = some (.Unprot .Frozen)) :
    Node.transitionRange .Local .Write offset (k + 1) perms =
      ub "Tree Borrows: local write of Frozen reference" := by
  have hIdx : listIndex perms (Int.ofNat offset) "Node::transition" = pure (.Unprot .Frozen) := by
    unfold listIndex
    have hNonneg : (0 : Int) ≤ Int.ofNat offset := Int.natCast_nonneg offset
    rw [ite_eq_left hNonneg]
    have hGet : perms[(Int.ofNat offset).toNat]? = some (.Unprot .Frozen) := hPerm
    rw [hGet]
  unfold Node.transitionRange listMutateAt
  rw [hIdx, mr_pure_bind]
  dsimp only
  rw [mr_perm_frozen_local_write]
  rfl

/-- Universal `Node::access` UB law: any non-empty local write (`k + 1` bytes) on a node whose
permission at `offset` is `.Unprot .Frozen` faults immediately. -/
theorem mr_node_access_local_frozen_ub (node : Node) (p : Path) (offset k : Nat)
    (hPerm : node.permissions[offset]? = some (.Unprot .Frozen)) :
    Node.access node (some p) .Write ⟨offset⟩ ⟨k + 1⟩ =
      ub "Tree Borrows: local write of Frozen reference" := by
  cases node with
  | mk children perms prot =>
    dsimp only at hPerm
    unfold Node.access Node.transition
    dsimp only
    simp only [Option.isSome, ↓reduceIte]
    rw [mr_node_transitionRange_frozen_ub offset k perms hPerm]
    rfl

/-- Universal `TreeBorrowsMemory::store` UB law over a `Frozen` `.rodata` subtree child `[0]`
(`provenance = some (id, 0 :: tail)`): for EVERY non-empty byte list `b :: bs`, aligned live
in-bounds address, when allocation `id` exists, its root transitions cleanly to `rootPerms'`, and
child `0` has `.Unprot .Frozen` at `offset`, `TreeBorrowsMemory.store` faults with
`"Tree Borrows: local write of Frozen reference"`. -/
theorem mr_tb_store_local_frozen_child0_ub (tbm : TBM) (addr : Address)
    (id : AllocId) (tail : Path) (b : AbstractByte TreeBorrowsProvenance)
    (bs : List (AbstractByte TreeBorrowsProvenance)) (align : Align)
    (alloc : Allocation Path TreeBorrowsAllocationExtra)
    (child0 : Node) (restChildren : List Node) (rootPerms rootPerms' : List Permission)
    (rootProt : Protected) (offsetNat : Nat)
    (hAlign : Align.is_aligned align addr = true)
    (hAlloc : tbm.mem.allocations[id._0.toNat]? = some alloc)
    (hIdNonneg : 0 ≤ id._0)
    (hLive : alloc.live = true)
    (hOffNat : (offsetNat : Int) = addr - alloc.addr)
    (hInBounds : addr - alloc.addr + ((b :: bs).length : Int) ≤ ((Allocation.size alloc).bytes : Int))
    (hRootShape : alloc.extra.root = ⟨child0 :: restChildren, rootPerms, rootProt⟩)
    (hRootTrans : Node.transitionRange .Local .Write offsetNat (b :: bs).length rootPerms =
      pure rootPerms')
    (hChild0Frozen : child0.permissions[offsetNat]? = some (.Unprot .Frozen)) :
    TreeBorrowsMemory.store tbm ⟨addr, some (id, 0 :: tail)⟩ (b :: bs) align =
      ub "Tree Borrows: local write of Frozen reference" := by
  have hListIdx :
      listIndex tbm.mem.allocations id._0 "self.allocations[id.0]" = pure alloc := by
    unfold listIndex
    rw [ite_eq_left hIdNonneg, hAlloc]
  have hCheck :
      BasicMemory.check_ptr tbm.mem ⟨addr, some (id, 0 :: tail)⟩ ⟨(b :: bs).length⟩ =
        pure (some (id, 0 :: tail, ⟨offsetNat⟩)) := by
    unfold BasicMemory.check_ptr
    rw [ite_eq_right (by simp)]
    dsimp only
    rw [hListIdx, mr_pure_bind]
    rw [hLive, Bool.not_true, ite_eq_right Bool.false_ne_true]
    have hOutFalse : ¬ (addr - alloc.addr < 0 ∨
        addr - alloc.addr + ((b :: bs).length : Int) > ((Allocation.size alloc).bytes : Int)) := by
      intro h
      rcases h with h1 | h2
      · rw [← hOffNat] at h1
        exact Int.not_lt.mpr (Int.natCast_nonneg offsetNat) h1
      · exact Int.not_lt.mpr hInBounds h2
    rw [ite_eq_right hOutFalse]
    have hToNat : (addr - alloc.addr).toNat = offsetNat := by omega
    rw [hToNat]
  have hNodeAcc :
      Node.access alloc.extra.root (some (0 :: tail)) .Write ⟨offsetNat⟩ ⟨bs.length + 1⟩ =
        ub "Tree Borrows: local write of Frozen reference" := by
    rw [hRootShape]
    unfold Node.access Node.transition
    dsimp only [List.length_cons] at hRootTrans
    dsimp only
    simp only [Option.isSome, ↓reduceIte]
    rw [hRootTrans, mr_pure_bind, mr_pure_bind]
    dsimp only
    unfold Node.accessChildren
    dsimp only
    rw [ite_eq_left (by decide)]
    rw [mr_node_access_local_frozen_ub child0 tail offsetNat bs.length hChild0Frozen]
    rfl
  unfold TreeBorrowsMemory.store BasicMemory.store
  dsimp only
  rw [hAlign, Bool.not_true, ite_eq_right Bool.false_ne_true]
  dsimp only [List.length_cons] at hCheck ⊢
  rw [hCheck, mr_pure_bind]
  dsimp only
  rw [hListIdx, mr_pure_bind]
  rw [hNodeAcc]
  rfl

private theorem mr_compute_size_and_align_sized {Provenance : Type}
    (vtables : ThinPointer Provenance → Interp VTable) (s : Size) (a : Align) :
    LayoutStrategy.compute_size_and_align vtables (.Sized s a) none = pure (s, a) := rfl

/-- Universal `checkPtrM` null-pointer rejection for safe pointers (`&T`, `&mut T`, `Box<T>`). -/
theorem mr_checkPtrM_zero_null_ub {M : Type} [Memory M] [MemoryOps M]
    (prov : Option (Memory.Provenance M)) (meta_ : Option (PointerMeta (Memory.Provenance M)))
    (ptrTy : PtrType) (pointee : PointeeInfo) (a : Align) (m : Option (Machine M))
    (hMetaKind : PtrType.meta_kind ptrTy = .None) (hMetaNone : meta_ = none)
    (hSafe : PtrType.safe_pointee ptrTy = some pointee)
    (hLay : pointee.layout = .Sized ⟨0⟩ a) :
    checkPtrM ⟨⟨0, prov⟩, meta_⟩ ptrTy m = ub "Value::Ptr: null safe pointer" := by
  subst hMetaNone
  have hAddr : inBounds (0 : Int) .Unsigned x86_64.PTR_SIZE = true := by decide
  have hSize : inBounds ((0 : Nat) : Int) .Signed x86_64.PTR_SIZE = true := by decide
  have hMetaOk : checkPtrMetadataM (Provenance := Memory.Provenance M) none .None
      (m.map (vtableFromPtrM ·)) = pure () := by rfl
  rw [checkPtrM.eq_def]
  dsimp only
  rw [hAddr, ensureElseUb_true_local, mr_pure_bind,
      hMetaKind, hMetaOk, mr_pure_bind, hSafe]
  dsimp only
  rw [hLay, mr_compute_size_and_align_sized, mr_pure_bind]
  dsimp only
  rw [hSize, ensureElseUb_true_local, mr_pure_bind]
  have hNe : ((0 : Int) != 0) = false := by decide
  rw [hNe, ensureElseUb_false_local]
  exact interp_bind_err_local _ _

/-- Universal `checkPtrM` misaligned-pointer rejection for aligned ZSTs (for any unaligned
address, e.g., `align = 8`, offset `1`). -/
theorem mr_checkPtrM_zero_misaligned_ub {M : Type} [Memory M] [MemoryOps M]
    (tp : ThinPointer (Memory.Provenance M)) (ptrTy : PtrType) (pointee : PointeeInfo)
    (a : Align) (m : Option (Machine M))
    (hAddr : inBounds tp.addr .Unsigned x86_64.PTR_SIZE = true)
    (hNonNull : (tp.addr != 0) = true)
    (hMetaKind : PtrType.meta_kind ptrTy = .None)
    (hSafe : PtrType.safe_pointee ptrTy = some pointee)
    (hLay : pointee.layout = .Sized ⟨0⟩ a)
    (hUnaligned : Align.is_aligned a tp.addr = false) :
    checkPtrM ⟨tp, none⟩ ptrTy m = ub "Value::Ptr: unaligned safe pointer" := by
  have hSize : inBounds ((0 : Nat) : Int) .Signed x86_64.PTR_SIZE = true := by decide
  have hMetaOk : checkPtrMetadataM (Provenance := Memory.Provenance M) none .None
      (m.map (vtableFromPtrM ·)) = pure () := by rfl
  rw [checkPtrM.eq_def]
  dsimp only
  rw [hAddr, ensureElseUb_true_local, mr_pure_bind,
      hMetaKind, hMetaOk, mr_pure_bind, hSafe]
  dsimp only
  rw [hLay, mr_compute_size_and_align_sized, mr_pure_bind]
  dsimp only
  rw [hSize, ensureElseUb_true_local, mr_pure_bind,
      hNonNull, ensureElseUb_true_local, mr_pure_bind,
      hUnaligned, ensureElseUb_false_local]
  exact interp_bind_err_local _ _

/-- Universal `ConcurrentMemory::dereferenceable` zero-size law on both `BM` and `TBM`. -/
theorem mr_concurrent_bm_dereferenceable_zero (cm : ConcurrentMemory BM) (tp : Ptr) :
    ConcurrentMemory.dereferenceable cm tp ⟨0⟩ = pure () := by
  unfold ConcurrentMemory.dereferenceable MemoryOps.dereferenceable instMemoryOpsBM
  dsimp only
  unfold BM.dereferenceable
  rw [mr_bm_check_ptr_zero]
  rfl

theorem mr_concurrent_tb_dereferenceable_zero (cm : ConcurrentMemory TBM)
    (tp : ThinPointer TreeBorrowsProvenance) :
    ConcurrentMemory.dereferenceable cm tp ⟨0⟩ = pure () := by
  unfold ConcurrentMemory.dereferenceable MemoryOps.dereferenceable instMemoryOpsTBM
  dsimp only
  unfold TreeBorrowsMemory.dereferenceable
  rw [mr_basic_check_ptr_zero]
  rfl

/-- Universal `checkPtrM` validity law for non-null aligned dangling ZST pointers (`size = 0`)
on any memory model where zero-size `dereferenceable` holds (`BM` and `TBM`). -/
theorem mr_checkPtrM_zero_dangling_aligned_ok {M : Type} [Memory M] [MemoryOps M]
    (tp : ThinPointer (Memory.Provenance M)) (meta_ : Option (PointerMeta (Memory.Provenance M)))
    (ptrTy : PtrType) (pointee : PointeeInfo) (a : Align) (mach : Machine M)
    (hAddr : inBounds tp.addr .Unsigned x86_64.PTR_SIZE = true)
    (hNonNull : (tp.addr != 0) = true)
    (hMetaOk : checkPtrMetadataM meta_ (PtrType.meta_kind ptrTy)
      (some (vtableFromPtrM mach)) = pure ())
    (hSafe : PtrType.safe_pointee ptrTy = some pointee)
    (hInh : pointee.inhabited = true)
    (hComp : LayoutStrategy.compute_size_and_align (vtableLookupM mach) pointee.layout meta_ =
      pure (⟨0⟩, a))
    (hAligned : Align.is_aligned a tp.addr = true)
    (hDeref0 : ConcurrentMemory.dereferenceable mach.mem tp ⟨0⟩ = pure ()) :
    checkPtrM ⟨tp, meta_⟩ ptrTy (some mach) = pure () := by
  have hSize : inBounds ((0 : Nat) : Int) .Signed x86_64.PTR_SIZE = true := by decide
  rw [checkPtrM.eq_def]
  dsimp only [Option.map]
  rw [hAddr, ensureElseUb_true_local, mr_pure_bind,
      hMetaOk, mr_pure_bind, hSafe]
  dsimp only
  rw [hComp, mr_pure_bind]
  dsimp only
  rw [hSize, ensureElseUb_true_local, mr_pure_bind,
      hNonNull, ensureElseUb_true_local, mr_pure_bind,
      hAligned, ensureElseUb_true_local, mr_pure_bind,
      hInh, ensureElseUb_true_local, mr_pure_bind]
  rw [hDeref0]
  rfl

end UniversalLaws

/-! ## §3. Real `Trusted` V06 (`2026_06_01`) & V08 (`2026_08_01`) `.rodata` ZST `&mut` Execution -/

/-! ### §3.1 `Trusted.Rustc.V2026_06_01` Fixtures & Runner -/

namespace V06

open Trusted.Effect Trusted.ITree Trusted.Sequence
open Trusted.Rustc.V2026_06_01 Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics Trusted.Rustc.V2026_06_01.Layout

@[reducible] def rzSpan : String := "rodata.rs:1:1"
@[reducible] def rzSt (k : StatementKind) : Statement := { kind := k, span := rzSpan }
@[reducible] def rzBb (stmts : List StatementKind) (term : TerminatorKind) : BasicBlockData :=
  { statements := stmts.map rzSt, terminator := { kind := term, span := rzSpan }, isCleanup := false }
@[reducible] def rzDecl (ty : Ty) : LocalDecl := { mutability := .mut, ty, debugName := none }
@[reducible] def rzLoc (i : Nat) (proj : List ProjectionElem := []) : Place :=
  { local_ := i, projection := proj }

/-- Shared 4-byte 8-aligned immutable `.rodata` allocation (`allocId = 1, mutability = .not`). -/
def rzRodataAlloc : CapturedAllocation :=
  { allocId := 1
    bytes := [some 1, some 2, some 3, some 4]
    relocations := []
    align := ⟨8⟩
    mutability := .not }

/-- `LayoutTable` with exact `fieldLayouts` links for slice fat pointers, thin pointers,
arrays, `()` (`align = 1`), and `Align8Zst` (`align = 8`). -/
def rzU8Layout : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def rzU32Layout : TypeLayout :=
  { size := ⟨4⟩, align := ⟨4⟩,
    backendRepr := .scalar (.initialized (.int 32 false) { start := 0, end_ := 4294967295 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def rzUnitLayout : TypeLayout :=
  { size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
def rzAlign8ZstLayout : TypeLayout :=
  { size := ⟨0⟩, align := ⟨8⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
def rzThinPtrLayout (fl : Nat) : TypeLayout :=
  { size := ⟨8⟩, align := ⟨8⟩,
    backendRepr := .scalar (.initialized (.pointer 0) { start := 0, end_ := 18446744073709551615 }),
    fields := .primitive, variants := .single 0, isUninhabited := false, fieldLayouts := [fl] }
def rzWideSliceLayout (elemFl : Nat) : TypeLayout :=
  { size := ⟨16⟩, align := ⟨8⟩,
    backendRepr := .scalarPair
      (.initialized (.pointer 0) { start := 0, end_ := 18446744073709551615 })
      (.initialized (.int 64 false) { start := 0, end_ := 18446744073709551615 }),
    fields := .arbitrary [⟨0⟩, ⟨8⟩] [0, 1], variants := .single 0,
    isUninhabited := false, fieldLayouts := [elemFl] }
def rzArrLayout (stride count elemFl : Nat) : TypeLayout :=
  { size := ⟨stride * count⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .array ⟨stride⟩ count, variants := .single 0,
    isUninhabited := false, fieldLayouts := [elemFl] }

def rzLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries :=
      [ rzU8Layout,           -- 0: sentinel (`isUnresolvedLayoutIdx` treats 0 as unresolved)
        rzU8Layout,           -- 1: u8
        rzU32Layout,          -- 2: u32
        rzUnitLayout,         -- 3: ()
        rzAlign8ZstLayout,    -- 4: Align8Zst
        rzThinPtrLayout 1,    -- 5: &mut/*mut u8
        rzThinPtrLayout 2,    -- 6: &mut u32
        rzThinPtrLayout 3,    -- 7: &mut/*mut ()
        rzThinPtrLayout 4,    -- 8: &mut/*mut Align8Zst
        rzWideSliceLayout 1,  -- 9: &mut/*const [u8]
        rzWideSliceLayout 3,  -- 10: &mut/*const [()]
        rzArrLayout 1 0 1,    -- 11: [u8; 0]
        rzArrLayout 0 3 3,    -- 12: [(); 3]
        rzArrLayout 1 4 1,    -- 13: [u8; 4]
        rzThinPtrLayout 11,   -- 14: &mut [u8; 0]
        rzThinPtrLayout 12,   -- 15: &mut [(); 3]
        rzThinPtrLayout 13,   -- 16: &mut [u8; 4]
        rzUnitLayout,         -- 17: rodata::UnsizeSrc (ADT for Site 2 fallback)
        rzThinPtrLayout 17 ] }-- 18: &mut UnsizeSrc

@[reducible] def rzU8Ty : Ty := { kind := .uint .u8, layoutIdx := 1 }
@[reducible] def rzU32Ty : Ty := { kind := .uint .u32, layoutIdx := 2 }
@[reducible] def rzUnitTy : Ty := { kind := .tuple [], layoutIdx := 3 }
@[reducible] def rzMutRefU8Ty : Ty := { kind := .ref .mut (.uint .u8), layoutIdx := 5 }
@[reducible] def rzMutRefU32Ty : Ty := { kind := .ref .mut (.uint .u32), layoutIdx := 6 }
@[reducible] def rzMutRefUnitTy : Ty := { kind := .ref .mut (.tuple []), layoutIdx := 7 }
@[reducible] def rzRawMutUnitTy : Ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 7 }
@[reducible] def rzMutRefAlign8Ty : Ty := { kind := .ref .mut (.adt "rodata::Align8Zst" []), layoutIdx := 8 }
@[reducible] def rzRawMutAlign8Ty : Ty := { kind := .rawPtr .mut (.adt "rodata::Align8Zst" []), layoutIdx := 8 }
@[reducible] def rzMutSliceU8Ty : Ty := { kind := .ref .mut (.slice (.uint .u8)), layoutIdx := 9 }
@[reducible] def rzRawSliceU8Ty : Ty := { kind := .rawPtr .not (.slice (.uint .u8)), layoutIdx := 9 }
@[reducible] def rzMutSliceUnitTy : Ty := { kind := .ref .mut (.slice (.tuple [])), layoutIdx := 10 }
@[reducible] def rzRawSliceUnitTy : Ty := { kind := .rawPtr .not (.slice (.tuple [])), layoutIdx := 10 }
@[reducible] def rzMutArr0U8Ty : Ty := { kind := .ref .mut (.array (.uint .u8) 0), layoutIdx := 14 }
@[reducible] def rzMutArr3UnitTy : Ty := { kind := .ref .mut (.array (.tuple []) 3), layoutIdx := 15 }
@[reducible] def rzMutArr4U8Ty : Ty := { kind := .ref .mut (.array (.uint .u8) 4), layoutIdx := 16 }
@[reducible] def rzMutRefUnsizeSrcTy : Ty := { kind := .ref .mut (.adt "rodata::UnsizeSrc" []), layoutIdx := 18 }

@[reducible] def rzConstU8 (n : Nat) : Operand :=
  .constant { ty := rzU8Ty, val := .scalar (.int ⟨n, 1⟩) }
@[reducible] def rzConstU32 (n : Nat) : Operand :=
  .constant { ty := rzU32Ty, val := .scalar (.int ⟨n, 4⟩) }
@[reducible] def rzConstUnit : Operand :=
  .constant { ty := rzUnitTy, val := .zeroSized }
@[reducible] def rzConstPtr (allocId off : Nat) (ty : Ty) : Operand :=
  .constant { ty := ty, val := .scalar (.ptr { allocId := allocId, offsetBytes := off } 8) }
@[reducible] def rzConstSlice (allocId off len : Nat) (ty : Ty) : Operand :=
  .constant { ty := ty, val := .slice (.ptr { allocId := allocId, offsetBytes := off } 8) len }

def rzFnAbi : FnAbi :=
  { args := [], ret := { layout := rzU32Layout, mode := .direct }, conv := .rust, canUnwind := false }

def rzBody (name : String) (decls : List Ty) (stmts : List StatementKind) : CapturedMir :=
  { defPath := name, phase := .runtimePostCleanup, role := .subject, argCount := 0,
    localDecls := decls.map rzDecl,
    basicBlocks := [rzBb (stmts ++ [.assign (rzLoc 0) (.use (rzConstU32 1))]) .return_],
    fnAbi := rzFnAbi, layouts := rzLayouts, allocations := [rzRodataAlloc] }

def rzCase0Mir : CapturedMir :=
  rzBody "rz::case0" [rzU32Ty, rzMutArr0U8Ty, rzMutSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutArr0U8Ty)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceU8Ty),
     .assign (rzLoc 3) (.ref (.mut false) (rzLoc 2 [.deref])),
     .retag .fnEntry (rzLoc 3)]

def rzCase1Mir : CapturedMir :=
  rzBody "rz::case1" [rzU32Ty, rzMutArr3UnitTy, rzMutSliceUnitTy, rzMutSliceUnitTy]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutArr3UnitTy)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceUnitTy),
     .assign (rzLoc 3) (.ref (.mut false) (rzLoc 2 [.deref])),
     .retag .fnEntry (rzLoc 3)]

def rzCase2Mir : CapturedMir :=
  rzBody "rz::case2" [rzU32Ty, rzRawMutUnitTy, rzMutRefUnitTy]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzRawMutUnitTy)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .default (rzLoc 2),
     .assign (rzLoc 2 [.deref]) (.use rzConstUnit)]

def rzCase3Mir : CapturedMir :=
  rzBody "rz::case3" [rzU32Ty, rzRawMutUnitTy, rzMutRefUnitTy]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 2 rzRawMutUnitTy)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .fnEntry (rzLoc 2),
     .assign (rzLoc 2 [.deref]) (.use rzConstUnit)]

def rzCase4Mir : CapturedMir :=
  rzBody "rz::case4" [rzU32Ty, rzMutArr0U8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutArr0U8Ty)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceU8Ty),
     .retag .default (rzLoc 2)]

def rzCase5Mir : CapturedMir :=
  rzBody "rz::case5" []
    [.assign (rzLoc 1) (.use (rzConstPtr 1 4 rzMutRefUnsizeSrcTy)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceU8Ty),
     .retag .fnEntry (rzLoc 2)]

def rzCase6aMir : CapturedMir :=
  rzBody "rz::case6a" [rzU32Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 1 0 0 rzMutSliceU8Ty)),
     .retag .fnEntry (rzLoc 1)]

def rzCase6bMir : CapturedMir :=
  rzBody "rz::case6b" [rzU32Ty, rzMutSliceUnitTy]
    [.assign (rzLoc 1) (.use (rzConstSlice 1 0 3 rzMutSliceUnitTy)),
     .retag .fnEntry (rzLoc 1)]

def rzCase6cMir : CapturedMir :=
  rzBody "rz::case6c" [rzU32Ty, rzMutRefUnitTy]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutRefUnitTy)),
     .retag .fnEntry (rzLoc 1)]

def rzCase7aMir : CapturedMir :=
  rzBody "rz::case7a" [rzU32Ty, rzRawSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 0 8 0 rzRawSliceU8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .fnEntry (rzLoc 2)]

def rzCase7bMir : CapturedMir :=
  rzBody "rz::case7b" [rzU32Ty, rzRawSliceUnitTy, rzMutSliceUnitTy]
    [.assign (rzLoc 1) (.use (rzConstSlice 0 8 3 rzRawSliceUnitTy)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .fnEntry (rzLoc 2)]

def rzCase8Mir : CapturedMir :=
  rzBody "rz::case8" [rzU32Ty, rzRawSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 0 0 0 rzRawSliceU8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .fnEntry (rzLoc 2)]

def rzCase9Mir : CapturedMir :=
  rzBody "rz::case9" [rzU32Ty, rzMutArr4U8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutArr4U8Ty)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceU8Ty),
     .retag .fnEntry (rzLoc 2),
     .assign (rzLoc 2 [.deref, .constantIndex 0 4 false]) (.use (rzConstU8 10)),
     .assign (rzLoc 2 [.deref, .constantIndex 1 4 false]) (.use (rzConstU8 20)),
     .assign (rzLoc 2 [.deref, .constantIndex 2 4 false]) (.use (rzConstU8 30)),
     .assign (rzLoc 2 [.deref, .constantIndex 3 4 false]) (.use (rzConstU8 40))]

def rzCase10Mir : CapturedMir :=
  rzBody "rz::case10" [rzU32Ty, rzMutRefU8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutRefU8Ty)),
     .assign (rzLoc 1 [.deref]) (.use (rzConstU8 99))]

def rzCase11Mir : CapturedMir :=
  rzBody "rz::case11" [rzU32Ty, rzMutRefU32Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutRefU32Ty)),
     .retag .default (rzLoc 1)]

def rzCase12Mir : CapturedMir :=
  rzBody "rz::case12" [rzU32Ty, rzRawMutAlign8Ty, rzMutRefAlign8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 1 rzRawMutAlign8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .default (rzLoc 2),
     .assign (rzLoc 2 [.deref]) (.use rzConstUnit)]

def rzCase13ZeroMir : CapturedMir :=
  rzBody "rz::case13_zero" [rzU32Ty, rzRawSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 1 0 4 rzRawSliceU8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref, .subslice 2 2 false])),
     .retag .fnEntry (rzLoc 2)]

def rzCase13WriteMir : CapturedMir :=
  rzBody "rz::case13_write" [rzU32Ty, rzRawSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 1 0 4 rzRawSliceU8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref, .subslice 0 1 false])),
     .assign (rzLoc 2 [.deref, .constantIndex 0 1 false]) (.use (rzConstU8 170))]

inductive RzRun : Type where
  | running (s : MachineState)
  | done (o : MrRodataObs)

def rzStep (body : CapturedMir) : RzRun → RzRun
  | .done o => .done o
  | .running s =>
    match stepMirFn body s with
    | .tau (.running s') => .running s'
    | .vis (.inr (.inl (.emit _))) cont =>
      match cont PUnit.unit with
      | .running s' => .running s'
      | _ => .done .unsupported
    | .ret (.normal r) =>
      match r.1 with
      | .scalar ⟨1, 4⟩ => .done .ok
      | _ => .done .unsupported
    | .vis (.inl (.fail .ub)) _ => .done .ub
    | .vis (.inl (.fail .unsupported)) _ => .done .unsupported
    | _ => .done .unsupported

def rzLiveState (body : CapturedMir) : MachineState :=
  let base := initMachineState body []
  let liveLocals :=
    if base.frame.locals.isEmpty then [.uninit, .uninit, .uninit]
    else base.frame.locals.map fun
      | .dead => .uninit
      | slot => slot
  { base with frame := { base.frame with locals := liveLocals } }

def rzRunTrusted (body : CapturedMir) (fuel : Nat := 40) : MrRodataObs :=
  match Nat.repeat (rzStep body) fuel (.running (rzLiveState body)) with
  | .done o => o
  | .running _ => .unsupported

end V06

/-- **Real `Trusted` V06 observer**: executes `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn`
directly across all 14 cases (`0..13`), exercising Sites 1–6 and `*r = ()`. -/
def trustedV06RodataObserve : Nat → MrRodataObs
  | 0 => V06.rzRunTrusted V06.rzCase0Mir
  | 1 => V06.rzRunTrusted V06.rzCase1Mir
  | 2 => V06.rzRunTrusted V06.rzCase2Mir
  | 3 => V06.rzRunTrusted V06.rzCase3Mir
  | 4 => V06.rzRunTrusted V06.rzCase4Mir
  | 5 => V06.rzRunTrusted V06.rzCase5Mir
  | 6 => rzCombine3 (V06.rzRunTrusted V06.rzCase6aMir) (V06.rzRunTrusted V06.rzCase6bMir)
      (V06.rzRunTrusted V06.rzCase6cMir)
  | 7 => rzCombine (V06.rzRunTrusted V06.rzCase7aMir) (V06.rzRunTrusted V06.rzCase7bMir)
  | 8 => V06.rzRunTrusted V06.rzCase8Mir
  | 9 => V06.rzRunTrusted V06.rzCase9Mir
  | 10 => V06.rzRunTrusted V06.rzCase10Mir
  | 11 => V06.rzRunTrusted V06.rzCase11Mir
  | 12 => V06.rzRunTrusted V06.rzCase12Mir
  | 13 => rzSubsliceGate (V06.rzRunTrusted V06.rzCase13ZeroMir)
      (V06.rzRunTrusted V06.rzCase13WriteMir)
  | _ => .unsupported

/-! ### §3.2 `Trusted.Rustc.V2026_08_01` Fixtures & Runner -/

namespace V08

open Trusted.Effect Trusted.ITree Trusted.Sequence
open Trusted.Rustc.V2026_08_01 Trusted.Rustc.V2026_08_01.MirAst
open Trusted.Rustc.V2026_08_01.MirSemantics Trusted.Rustc.V2026_08_01.Layout

@[reducible] def rzSpan : String := "rodata.rs:1:1"
@[reducible] def rzSt (k : StatementKind) : Statement := { kind := k, span := rzSpan }
@[reducible] def rzBb (stmts : List StatementKind) (term : TerminatorKind) : BasicBlockData :=
  { statements := stmts.map rzSt, terminator := { kind := term, span := rzSpan }, isCleanup := false }
@[reducible] def rzDecl (ty : Ty) : LocalDecl := { mutability := .mut, ty, debugName := none }
@[reducible] def rzLoc (i : Nat) (proj : List ProjectionElem := []) : Place :=
  { local_ := i, projection := proj }

def rzRodataAlloc : CapturedAllocation :=
  { allocId := 1
    bytes := [some 1, some 2, some 3, some 4]
    relocations := []
    align := ⟨8⟩
    mutability := .not }

def rzU8Layout : TypeLayout :=
  { size := ⟨1⟩, align := ⟨1⟩,
    backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def rzU32Layout : TypeLayout :=
  { size := ⟨4⟩, align := ⟨4⟩,
    backendRepr := .scalar (.initialized (.int 32 false) { start := 0, end_ := 4294967295 }),
    fields := .primitive, variants := .single 0, isUninhabited := false }
def rzUnitLayout : TypeLayout :=
  { size := ⟨0⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
def rzAlign8ZstLayout : TypeLayout :=
  { size := ⟨0⟩, align := ⟨8⟩, backendRepr := .memory,
    fields := .arbitrary [] [], variants := .single 0, isUninhabited := false }
def rzThinPtrLayout (fl : Nat) : TypeLayout :=
  { size := ⟨8⟩, align := ⟨8⟩,
    backendRepr := .scalar (.initialized (.pointer 0) { start := 0, end_ := 18446744073709551615 }),
    fields := .primitive, variants := .single 0, isUninhabited := false, fieldLayouts := [fl] }
def rzWideSliceLayout (elemFl : Nat) : TypeLayout :=
  { size := ⟨16⟩, align := ⟨8⟩,
    backendRepr := .scalarPair
      (.initialized (.pointer 0) { start := 0, end_ := 18446744073709551615 })
      (.initialized (.int 64 false) { start := 0, end_ := 18446744073709551615 }),
    fields := .arbitrary [⟨0⟩, ⟨8⟩] [0, 1], variants := .single 0,
    isUninhabited := false, fieldLayouts := [elemFl] }
def rzArrLayout (stride count elemFl : Nat) : TypeLayout :=
  { size := ⟨stride * count⟩, align := ⟨1⟩, backendRepr := .memory,
    fields := .array ⟨stride⟩ count, variants := .single 0,
    isUninhabited := false, fieldLayouts := [elemFl] }

def rzLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries :=
      [ rzU8Layout, rzU8Layout, rzU32Layout, rzUnitLayout, rzAlign8ZstLayout,
        rzThinPtrLayout 1, rzThinPtrLayout 2, rzThinPtrLayout 3, rzThinPtrLayout 4,
        rzWideSliceLayout 1, rzWideSliceLayout 3,
        rzArrLayout 1 0 1, rzArrLayout 0 3 3, rzArrLayout 1 4 1,
        rzThinPtrLayout 11, rzThinPtrLayout 12, rzThinPtrLayout 13,
        rzUnitLayout, rzThinPtrLayout 17 ] }

@[reducible] def rzU8Ty : Ty := { kind := .uint .u8, layoutIdx := 1 }
@[reducible] def rzU32Ty : Ty := { kind := .uint .u32, layoutIdx := 2 }
@[reducible] def rzUnitTy : Ty := { kind := .tuple [], layoutIdx := 3 }
@[reducible] def rzMutRefU8Ty : Ty := { kind := .ref .mut (.uint .u8), layoutIdx := 5 }
@[reducible] def rzMutRefU32Ty : Ty := { kind := .ref .mut (.uint .u32), layoutIdx := 6 }
@[reducible] def rzMutRefUnitTy : Ty := { kind := .ref .mut (.tuple []), layoutIdx := 7 }
@[reducible] def rzRawMutUnitTy : Ty := { kind := .rawPtr .mut (.tuple []), layoutIdx := 7 }
@[reducible] def rzMutRefAlign8Ty : Ty := { kind := .ref .mut (.adt "rodata::Align8Zst" []), layoutIdx := 8 }
@[reducible] def rzRawMutAlign8Ty : Ty := { kind := .rawPtr .mut (.adt "rodata::Align8Zst" []), layoutIdx := 8 }
@[reducible] def rzMutSliceU8Ty : Ty := { kind := .ref .mut (.slice (.uint .u8)), layoutIdx := 9 }
@[reducible] def rzRawSliceU8Ty : Ty := { kind := .rawPtr .not (.slice (.uint .u8)), layoutIdx := 9 }
@[reducible] def rzMutSliceUnitTy : Ty := { kind := .ref .mut (.slice (.tuple [])), layoutIdx := 10 }
@[reducible] def rzRawSliceUnitTy : Ty := { kind := .rawPtr .not (.slice (.tuple [])), layoutIdx := 10 }
@[reducible] def rzMutArr0U8Ty : Ty := { kind := .ref .mut (.array (.uint .u8) 0), layoutIdx := 14 }
@[reducible] def rzMutArr3UnitTy : Ty := { kind := .ref .mut (.array (.tuple []) 3), layoutIdx := 15 }
@[reducible] def rzMutArr4U8Ty : Ty := { kind := .ref .mut (.array (.uint .u8) 4), layoutIdx := 16 }
@[reducible] def rzMutRefUnsizeSrcTy : Ty := { kind := .ref .mut (.adt "rodata::UnsizeSrc" []), layoutIdx := 18 }

@[reducible] def rzConstU8 (n : Nat) : Operand :=
  .constant { ty := rzU8Ty, val := .scalar (.int ⟨n, 1⟩) }
@[reducible] def rzConstU32 (n : Nat) : Operand :=
  .constant { ty := rzU32Ty, val := .scalar (.int ⟨n, 4⟩) }
@[reducible] def rzConstUnit : Operand :=
  .constant { ty := rzUnitTy, val := .zeroSized }
@[reducible] def rzConstPtr (allocId off : Nat) (ty : Ty) : Operand :=
  .constant { ty := ty, val := .scalar (.ptr { allocId := allocId, offsetBytes := off } 8) }
@[reducible] def rzConstSlice (allocId off len : Nat) (ty : Ty) : Operand :=
  .constant { ty := ty, val := .slice (.ptr { allocId := allocId, offsetBytes := off } 8) len }

def rzFnAbi : FnAbi :=
  { args := [], ret := { layout := rzU32Layout, mode := .direct }, conv := .rust, canUnwind := false }

def rzBody (name : String) (decls : List Ty) (stmts : List StatementKind) : CapturedMir :=
  { defPath := name, phase := .runtimePostCleanup, role := .subject, argCount := 0,
    localDecls := decls.map rzDecl,
    basicBlocks := [rzBb (stmts ++ [.assign (rzLoc 0) (.use (rzConstU32 1))]) .return_],
    fnAbi := rzFnAbi, layouts := rzLayouts, allocations := [rzRodataAlloc] }

def rzCase0Mir : CapturedMir :=
  rzBody "rz::case0" [rzU32Ty, rzMutArr0U8Ty, rzMutSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutArr0U8Ty)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceU8Ty),
     .assign (rzLoc 3) (.ref (.mut false) (rzLoc 2 [.deref])),
     .retag .fnEntry (rzLoc 3)]

def rzCase1Mir : CapturedMir :=
  rzBody "rz::case1" [rzU32Ty, rzMutArr3UnitTy, rzMutSliceUnitTy, rzMutSliceUnitTy]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutArr3UnitTy)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceUnitTy),
     .assign (rzLoc 3) (.ref (.mut false) (rzLoc 2 [.deref])),
     .retag .fnEntry (rzLoc 3)]

def rzCase2Mir : CapturedMir :=
  rzBody "rz::case2" [rzU32Ty, rzRawMutUnitTy, rzMutRefUnitTy]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzRawMutUnitTy)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .default (rzLoc 2),
     .assign (rzLoc 2 [.deref]) (.use rzConstUnit)]

def rzCase3Mir : CapturedMir :=
  rzBody "rz::case3" [rzU32Ty, rzRawMutUnitTy, rzMutRefUnitTy]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 2 rzRawMutUnitTy)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .fnEntry (rzLoc 2),
     .assign (rzLoc 2 [.deref]) (.use rzConstUnit)]

def rzCase4Mir : CapturedMir :=
  rzBody "rz::case4" [rzU32Ty, rzMutArr0U8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutArr0U8Ty)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceU8Ty),
     .retag .default (rzLoc 2)]

def rzCase5Mir : CapturedMir :=
  rzBody "rz::case5" []
    [.assign (rzLoc 1) (.use (rzConstPtr 1 4 rzMutRefUnsizeSrcTy)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceU8Ty),
     .retag .fnEntry (rzLoc 2)]

def rzCase6aMir : CapturedMir :=
  rzBody "rz::case6a" [rzU32Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 1 0 0 rzMutSliceU8Ty)),
     .retag .fnEntry (rzLoc 1)]

def rzCase6bMir : CapturedMir :=
  rzBody "rz::case6b" [rzU32Ty, rzMutSliceUnitTy]
    [.assign (rzLoc 1) (.use (rzConstSlice 1 0 3 rzMutSliceUnitTy)),
     .retag .fnEntry (rzLoc 1)]

def rzCase6cMir : CapturedMir :=
  rzBody "rz::case6c" [rzU32Ty, rzMutRefUnitTy]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutRefUnitTy)),
     .retag .fnEntry (rzLoc 1)]

def rzCase7aMir : CapturedMir :=
  rzBody "rz::case7a" [rzU32Ty, rzRawSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 0 8 0 rzRawSliceU8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .fnEntry (rzLoc 2)]

def rzCase7bMir : CapturedMir :=
  rzBody "rz::case7b" [rzU32Ty, rzRawSliceUnitTy, rzMutSliceUnitTy]
    [.assign (rzLoc 1) (.use (rzConstSlice 0 8 3 rzRawSliceUnitTy)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .fnEntry (rzLoc 2)]

def rzCase8Mir : CapturedMir :=
  rzBody "rz::case8" [rzU32Ty, rzRawSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 0 0 0 rzRawSliceU8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .fnEntry (rzLoc 2)]

def rzCase9Mir : CapturedMir :=
  rzBody "rz::case9" [rzU32Ty, rzMutArr4U8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutArr4U8Ty)),
     .assign (rzLoc 2) (.cast (.pointerCoercion "Unsize") (.copy (rzLoc 1)) rzMutSliceU8Ty),
     .retag .fnEntry (rzLoc 2),
     .assign (rzLoc 2 [.deref, .constantIndex 0 4 false]) (.use (rzConstU8 10)),
     .assign (rzLoc 2 [.deref, .constantIndex 1 4 false]) (.use (rzConstU8 20)),
     .assign (rzLoc 2 [.deref, .constantIndex 2 4 false]) (.use (rzConstU8 30)),
     .assign (rzLoc 2 [.deref, .constantIndex 3 4 false]) (.use (rzConstU8 40))]

def rzCase10Mir : CapturedMir :=
  rzBody "rz::case10" [rzU32Ty, rzMutRefU8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutRefU8Ty)),
     .assign (rzLoc 1 [.deref]) (.use (rzConstU8 99))]

def rzCase11Mir : CapturedMir :=
  rzBody "rz::case11" [rzU32Ty, rzMutRefU32Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 0 rzMutRefU32Ty)),
     .retag .default (rzLoc 1)]

def rzCase12Mir : CapturedMir :=
  rzBody "rz::case12" [rzU32Ty, rzRawMutAlign8Ty, rzMutRefAlign8Ty]
    [.assign (rzLoc 1) (.use (rzConstPtr 1 1 rzRawMutAlign8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref])),
     .retag .default (rzLoc 2),
     .assign (rzLoc 2 [.deref]) (.use rzConstUnit)]

def rzCase13ZeroMir : CapturedMir :=
  rzBody "rz::case13_zero" [rzU32Ty, rzRawSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 1 0 4 rzRawSliceU8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref, .subslice 2 2 false])),
     .retag .fnEntry (rzLoc 2)]

def rzCase13WriteMir : CapturedMir :=
  rzBody "rz::case13_write" [rzU32Ty, rzRawSliceU8Ty, rzMutSliceU8Ty]
    [.assign (rzLoc 1) (.use (rzConstSlice 1 0 4 rzRawSliceU8Ty)),
     .assign (rzLoc 2) (.ref (.mut false) (rzLoc 1 [.deref, .subslice 0 1 false])),
     .assign (rzLoc 2 [.deref, .constantIndex 0 1 false]) (.use (rzConstU8 170))]

inductive RzRun : Type where
  | running (s : MachineState)
  | done (o : MrRodataObs)

def rzStep (body : CapturedMir) : RzRun → RzRun
  | .done o => .done o
  | .running s =>
    match stepMirFn body s with
    | .tau (.running s') => .running s'
    | .vis (.inr (.inl (.emit _))) cont =>
      match cont PUnit.unit with
      | .running s' => .running s'
      | _ => .done .unsupported
    | .ret (.normal r) =>
      match r.1 with
      | .scalar ⟨1, 4⟩ => .done .ok
      | _ => .done .unsupported
    | .vis (.inl (.fail .ub)) _ => .done .ub
    | .vis (.inl (.fail .unsupported)) _ => .done .unsupported
    | _ => .done .unsupported

def rzLiveState (body : CapturedMir) : MachineState :=
  let base := initMachineState body []
  let liveLocals :=
    if base.frame.locals.isEmpty then [.uninit, .uninit, .uninit]
    else base.frame.locals.map fun
      | .dead => .uninit
      | slot => slot
  { base with frame := { base.frame with locals := liveLocals } }

def rzRunTrusted (body : CapturedMir) (fuel : Nat := 40) : MrRodataObs :=
  match Nat.repeat (rzStep body) fuel (.running (rzLiveState body)) with
  | .done o => o
  | .running _ => .unsupported

end V08

/-- **Real `Trusted` V08 observer**: executes `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn`
directly across all 14 cases (`0..13`), exercising Sites 1–6 and `*r = ()`. -/
def trustedV08RodataObserve : Nat → MrRodataObs
  | 0 => V08.rzRunTrusted V08.rzCase0Mir
  | 1 => V08.rzRunTrusted V08.rzCase1Mir
  | 2 => V08.rzRunTrusted V08.rzCase2Mir
  | 3 => V08.rzRunTrusted V08.rzCase3Mir
  | 4 => V08.rzRunTrusted V08.rzCase4Mir
  | 5 => V08.rzRunTrusted V08.rzCase5Mir
  | 6 => rzCombine3 (V08.rzRunTrusted V08.rzCase6aMir) (V08.rzRunTrusted V08.rzCase6bMir)
      (V08.rzRunTrusted V08.rzCase6cMir)
  | 7 => rzCombine (V08.rzRunTrusted V08.rzCase7aMir) (V08.rzRunTrusted V08.rzCase7bMir)
  | 8 => V08.rzRunTrusted V08.rzCase8Mir
  | 9 => V08.rzRunTrusted V08.rzCase9Mir
  | 10 => V08.rzRunTrusted V08.rzCase10Mir
  | 11 => V08.rzRunTrusted V08.rzCase11Mir
  | 12 => V08.rzRunTrusted V08.rzCase12Mir
  | 13 => rzSubsliceGate (V08.rzRunTrusted V08.rzCase13ZeroMir)
      (V08.rzRunTrusted V08.rzCase13WriteMir)
  | _ => .unsupported

/-! ### §3.3 V06 + V08 Lockstep Tables & MiniRust ↔ Trusted Correspondence -/

/-- Expected 14-case Trusted outcome vector (identical for V06 and V08). -/
def trustedRodataExpected : List MrRodataObs :=
  [.ok, .ok, .ok, .ok, .ok, .ok, .ok, .ok, .ub, .ub, .ub, .ub, .ub, .ub]

/-- **Kernel-checked 14-case `Trusted.Rustc.V2026_06_01` table**. -/
theorem trustedV06RodataObserve_table :
    (List.range mrRodataCaseCount).map trustedV06RodataObserve = trustedRodataExpected := by
  kernel_rfl

/-- **Kernel-checked 14-case `Trusted.Rustc.V2026_08_01` table**. -/
theorem trustedV08RodataObserve_table :
    (List.range mrRodataCaseCount).map trustedV08RodataObserve = trustedRodataExpected := by
  kernel_rfl

theorem trustedV06RodataObserve_out_of_range (idx : Nat) (h : mrRodataCaseCount ≤ idx) :
    trustedV06RodataObserve idx = .unsupported := by
  unfold mrRodataCaseCount at h
  unfold trustedV06RodataObserve
  split <;> first | rfl | omega

theorem trustedV08RodataObserve_out_of_range (idx : Nat) (h : mrRodataCaseCount ≤ idx) :
    trustedV08RodataObserve idx = .unsupported := by
  unfold mrRodataCaseCount at h
  unfold trustedV08RodataObserve
  split <;> first | rfl | omega

/-- Exact `Trusted` V06 & V08 subcase splits for Case `6`, Case `7`, and Case `13`. -/
theorem trusted_v06_v08_case13_subslice_split :
    V06.rzRunTrusted V06.rzCase13ZeroMir = .ok ∧
    V06.rzRunTrusted V06.rzCase13WriteMir = .ub ∧
    V08.rzRunTrusted V08.rzCase13ZeroMir = .ok ∧
    V08.rzRunTrusted V08.rzCase13WriteMir = .ub ∧
    V06.rzRunTrusted V06.rzCase6aMir = .ok ∧ V06.rzRunTrusted V06.rzCase6bMir = .ok ∧
    V06.rzRunTrusted V06.rzCase6cMir = .ok ∧ V06.rzRunTrusted V06.rzCase7aMir = .ok ∧
    V06.rzRunTrusted V06.rzCase7bMir = .ok ∧
    V08.rzRunTrusted V08.rzCase6aMir = .ok ∧ V08.rzRunTrusted V08.rzCase6bMir = .ok ∧
    V08.rzRunTrusted V08.rzCase6cMir = .ok ∧ V08.rzRunTrusted V08.rzCase7aMir = .ok ∧
    V08.rzRunTrusted V08.rzCase7bMir = .ok := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- **Exact `Trusted` V06 & V08 Lockstep Theorem**: `Trusted.Rustc.V2026_06_01` and
`Trusted.Rustc.V2026_08_01` produce identical observations on every canonical case `idx < 14`. -/
theorem trusted_v06_v08_rodata_lockstep :
    ∀ idx, idx < mrRodataCaseCount →
      trustedV06RodataObserve idx = trustedV08RodataObserve idx := by
  have h6 := trustedV06RodataObserve_table
  have h8 := trustedV08RodataObserve_table
  intro idx hi
  have hL := congrArg (fun l => l[idx]?) h6
  have hR := congrArg (fun l => l[idx]?) h8
  have hEq : some (trustedV06RodataObserve idx) = some (trustedV08RodataObserve idx) := by
    simpa [List.getElem?_map, List.getElem?_range hi] using hL.trans hR.symm
  exact Option.some.inj hEq

private def trustedRodataV06Expected : List MrRodataObs := trustedRodataExpected
private def trustedRodataV08Expected : List MrRodataObs := trustedRodataExpected

/-- **MiniRust ↔ Trusted V06/V08 Correspondence & Exact Divergence Partition**:
* All positive ZST cases `0..7`: MR Basic, MR TB, Trusted V06, Trusted V08 agree on `.ok`.
* Negative null/misaligned cases `8, 12`: MR Basic, MR TB, Trusted V06, Trusted V08 agree on `.ub`.
* Non-zero `.rodata` write cases `9, 10, 13`: MR TB, Trusted V06, Trusted V08 agree on `.ub`,
  whereas MR Basic returns `.ok` (MiniRust `BasicMemory` `Allocation` has no `Mutability` field).
* Create-only / default retag of non-zero `&mut u32` in `.rodata` (`11`): MR Basic and MR TB
  return `.ok` (TB `Reserved` delays write conflict checking until write or protected `FnEntry`
  implicit writes), whereas Trusted V06/V08 enforce Stacked Borrows / LLVM `writable` eagerly at
  retag and return `.ub`. -/
theorem rodata_mr_trusted_correspondence_summary :
    ∀ idx, idx < mrRodataCaseCount →
      (idx < 8 ∧ mrRodataObserve false idx = .ok ∧ mrRodataObserve true idx = .ok ∧
        trustedV06RodataObserve idx = .ok ∧ trustedV08RodataObserve idx = .ok) ∨
      ((idx = 8 ∨ idx = 12) ∧ mrRodataObserve false idx = .ub ∧
        mrRodataObserve true idx = .ub ∧ trustedV06RodataObserve idx = .ub ∧
        trustedV08RodataObserve idx = .ub) ∨
      ((idx = 9 ∨ idx = 10 ∨ idx = 13) ∧ mrRodataObserve false idx = .ok ∧
        mrRodataObserve true idx = .ub ∧ trustedV06RodataObserve idx = .ub ∧
        trustedV08RodataObserve idx = .ub) ∨
      (idx = 11 ∧ mrRodataObserve false idx = .ok ∧ mrRodataObserve true idx = .ok ∧
        trustedV06RodataObserve idx = .ub ∧ trustedV08RodataObserve idx = .ub) := by
  have cellB : ∀ idx, idx < mrRodataCaseCount →
      some (mrRodataObserve false idx) = mrRodataExpectedBasic[idx]? := by
    intro idx hi
    have h' := congrArg (fun l => l[idx]?) mrRodataObserve_table.1
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have cellT : ∀ idx, idx < mrRodataCaseCount →
      some (mrRodataObserve true idx) = mrRodataExpectedTb[idx]? := by
    intro idx hi
    have h' := congrArg (fun l => l[idx]?) mrRodataObserve_table.2
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have cell6 : ∀ idx, idx < mrRodataCaseCount →
      some (trustedV06RodataObserve idx) = trustedRodataV06Expected[idx]? := by
    intro idx hi
    have h6 : (List.range mrRodataCaseCount).map trustedV06RodataObserve =
        trustedRodataV06Expected := trustedV06RodataObserve_table
    have h' := congrArg (fun l => l[idx]?) h6
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have cell8 : ∀ idx, idx < mrRodataCaseCount →
      some (trustedV08RodataObserve idx) = trustedRodataV08Expected[idx]? := by
    intro idx hi
    have h8 : (List.range mrRodataCaseCount).map trustedV08RodataObserve =
        trustedRodataV08Expected := trustedV08RodataObserve_table
    have h' := congrArg (fun l => l[idx]?) h8
    simpa [List.getElem?_map, List.getElem?_range hi] using h'
  have hAll : ((List.range mrRodataCaseCount).all fun idx =>
      decide ((idx < 8 ∧ mrRodataExpectedBasic[idx]? = some .ok ∧
          mrRodataExpectedTb[idx]? = some .ok ∧ trustedRodataV06Expected[idx]? = some .ok ∧
          trustedRodataV08Expected[idx]? = some .ok) ∨
        ((idx = 8 ∨ idx = 12) ∧ mrRodataExpectedBasic[idx]? = some .ub ∧
          mrRodataExpectedTb[idx]? = some .ub ∧ trustedRodataV06Expected[idx]? = some .ub ∧
          trustedRodataV08Expected[idx]? = some .ub) ∨
        ((idx = 9 ∨ idx = 10 ∨ idx = 13) ∧ mrRodataExpectedBasic[idx]? = some .ok ∧
          mrRodataExpectedTb[idx]? = some .ub ∧ trustedRodataV06Expected[idx]? = some .ub ∧
          trustedRodataV08Expected[idx]? = some .ub) ∨
        (idx = 11 ∧ mrRodataExpectedBasic[idx]? = some .ok ∧
          mrRodataExpectedTb[idx]? = some .ok ∧ trustedRodataV06Expected[idx]? = some .ub ∧
          trustedRodataV08Expected[idx]? = some .ub))) = true := by decide
  intro idx hi
  have hP := of_decide_eq_true (List.all_eq_true.mp hAll idx (List.mem_range.mpr hi))
  rw [← cellB idx hi, ← cellT idx hi, ← cell6 idx hi, ← cell8 idx hi] at hP
  simpa [Option.some.injEq] using hP

/-! ## §4. Capstone & Strict Import-Isolation / Axiom Audit -/

/-- **Episode 2 MiniRust `.rodata` ZST `&mut` capstone**: bundles the 28-cell MiniRust table
(`BasicMemory` and `TreeBorrowsMemory`), fail-closed bounds, exact mode-sensitivity partition,
`V06`/`V08` Trusted lockstep parity, exact cross-authority agreement/divergence partition, Case `11`
and Case `13` subcase splits, and the universal MiniRust structural laws (`BasicMemory` &
`TreeBorrowsMemory` zero-byte stores/loads, zero-size `reborrow` / `freeze_mask`, `Frozen`
local-write UB, and `checkPtrM` ZST validity boundaries). -/
theorem ep2_minirust_rodata_zst_mut_capstone :
    type_of% mrRodataObserve_table ∧
    type_of% mrRodataObserve_out_of_range ∧
    type_of% mrRodataObserve_mode_sensitivity ∧
    type_of% mr_rodata_exact_ub_diagnostics ∧
    type_of% mr_case11_fnentry_vs_default_retag_tb ∧
    type_of% mr_case13_subslice_split ∧
    type_of% mr_rodata_case6_case7_subcases ∧
    type_of% trustedV06RodataObserve_table ∧
    type_of% trustedV08RodataObserve_table ∧
    type_of% trusted_v06_v08_rodata_lockstep ∧
    type_of% rodata_mr_trusted_correspondence_summary ∧
    type_of% @mr_basic_store_zero_noop ∧
    type_of% mr_tb_store_zero_noop ∧
    type_of% @mr_basic_load_zero_noop ∧
    type_of% mr_tb_load_zero_noop ∧
    type_of% mr_tb_reborrow_zero_noprov_ok ∧
    type_of% mr_tb_reborrowInitAccess_nil ∧
    type_of% @mr_freeze_mask_zst_sized ∧
    type_of% @mr_freeze_mask_zst_slice ∧
    type_of% @mr_freeze_mask_empty_slice ∧
    type_of% mr_tb_store_local_frozen_child0_ub ∧
    type_of% @mr_checkPtrM_zero_null_ub ∧
    type_of% @mr_checkPtrM_zero_misaligned_ub ∧
    type_of% @mr_checkPtrM_zero_dangling_aligned_ok :=
  ⟨mrRodataObserve_table, mrRodataObserve_out_of_range, mrRodataObserve_mode_sensitivity,
   mr_rodata_exact_ub_diagnostics, mr_case11_fnentry_vs_default_retag_tb,
   mr_case13_subslice_split, mr_rodata_case6_case7_subcases,
   trustedV06RodataObserve_table, trustedV08RodataObserve_table,
   trusted_v06_v08_rodata_lockstep, rodata_mr_trusted_correspondence_summary,
   @mr_basic_store_zero_noop, mr_tb_store_zero_noop,
   @mr_basic_load_zero_noop, mr_tb_load_zero_noop,
   mr_tb_reborrow_zero_noprov_ok, mr_tb_reborrowInitAccess_nil,
   @mr_freeze_mask_zst_sized, @mr_freeze_mask_zst_slice, @mr_freeze_mask_empty_slice,
   mr_tb_store_local_frozen_child0_ub,
   @mr_checkPtrM_zero_null_ub, @mr_checkPtrM_zero_misaligned_ub,
   @mr_checkPtrM_zero_dangling_aligned_ok⟩

section AxiomAudit
open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- 1. Strict root isolation: ZERO `Miri.*`, `LeanMiriSpec.*`, or `Anneal.*` imports!
  for modName in env.header.moduleNames do
    if (`Miri).isPrefixOf modName || (`LeanMiriSpec).isPrefixOf modName ||
        (`Anneal).isPrefixOf modName then
      throwError "import-isolation violation: {modName} must not be imported by MiniRustSpec.RodataZstMutMR"
  let ns := `MiniRustSpec.RodataZstMutMR
  -- 2. Bridge-reality audit: theorems transitively reach real MiniRust & Trusted evaluators.
  let bridgeReq : List (Lean.Name × Lean.Name) :=
    [ (ns ++ `mrRodataObserve_table, ns ++ `bootRodataProgramM),
      (ns ++ `mrRodataObserve_table, `MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM),
      (ns ++ `mrRodataObserve_table, `MiniRustSpec.CrossFrameRefAndPanicMR.readLocalU32M),
      (ns ++ `trustedV06RodataObserve_table, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn),
      (ns ++ `trustedV08RodataObserve_table, `Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn),
      (ns ++ `mr_basic_store_zero_noop, `MiniRustSpec.Interp.BasicMemory.store),
      (ns ++ `mr_tb_store_zero_noop, `MiniRustSpec.Interp.TreeBorrowsMemory.store),
      (ns ++ `mr_basic_load_zero_noop, `MiniRustSpec.Interp.BasicMemory.load),
      (ns ++ `mr_tb_load_zero_noop, `MiniRustSpec.Interp.TreeBorrowsMemory.load),
      (ns ++ `mr_tb_reborrow_zero_noprov_ok, `MiniRustSpec.Interp.TreeBorrowsMemory.reborrow),
      (ns ++ `mr_tb_reborrowInitAccess_nil, `MiniRustSpec.Interp.TreeBorrowsMemory.reborrowInitAccess),
      (ns ++ `mr_freeze_mask_zst_sized, `MiniRustSpec.Interp.UnsafeCellStrategy.freeze_mask),
      (ns ++ `mr_freeze_mask_zst_slice, `MiniRustSpec.Interp.UnsafeCellStrategy.freeze_mask),
      (ns ++ `mr_freeze_mask_empty_slice, `MiniRustSpec.Interp.UnsafeCellStrategy.freeze_mask),
      (ns ++ `mr_node_access_local_frozen_ub, `MiniRustSpec.Interp.Node.access),
      (ns ++ `mr_tb_store_local_frozen_child0_ub, `MiniRustSpec.Interp.TreeBorrowsMemory.store),
      (ns ++ `mr_checkPtrM_zero_null_ub, `MiniRustSpec.Interp.checkPtrM),
      (ns ++ `mr_concurrent_basic_retag_ptr_noop, `MiniRustSpec.Interp.ConcurrentMemory.retag_ptr) ]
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
      if ns.isPrefixOf n then
        if let some (.defnInfo v) := env.find? n then
          todo := todo ++ v.value.getUsedConstants
    unless seen.contains req do
      throwError "shadow-evaluator audit: {thm} does not reach real {req}"
  -- 3. Standard-3-trust purity & non-vacuous theorem count floor.
  let mut theorems : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    for a in ← liftCoreM <| Lean.collectAxioms c do
      if a == ``sorryAx then throwError "{c} depends on sorryAx"
      if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
        throwError "{c} depends on forbidden kernel dependency {a}"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "{c} depends on non-standard trust dependency {a}"
    if ns.isPrefixOf c && !c.isInternal then
      if let .thmInfo _ := info then theorems := theorems + 1
  if theorems < 8 then
    throwError "trust audit vacuous: only {theorems} theorems seen"

end AxiomAudit

end MiniRustSpec.RodataZstMutMR
