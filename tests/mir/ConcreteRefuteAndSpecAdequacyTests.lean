-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Anneal.Diag.ConcreteRefuteV2026

/-!
# Concrete Refutation, Dual-Polar Witnesses, and Spec Adequacy Test Suite

Exercises `Anneal.Diag.ConcreteRefuteV2026` over genuine `V2026_06_01`
`CapturedMir` bodies executed through `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn`:

1. **Branching & Checked Arithmetic Fixture Family (`clampAddGood` vs mutants)**:
   - Positive `Coins`-style `ConcreteAdmitWitness` on both normal and overflow-clamped
     `SwitchInt` paths (emitting real `MirObsE` branch observations).
   - Negative `BMC-Agent`-style `ConcreteRefuteWitness` across wrong return,
     unchecked-overflow UB fault, unwinding panic (`-C panic=unwind`), immediate
     abort (`-C panic=abort`), external call boundary (`.externalCall`),
     insufficient-fuel boundary (`.outOfFuel`), fuel monotonicity,
     `ModularClaim` silent-return refutation, and multi-item `CrateClaim` rollup.
   - Vacuous spec negative controls (`False` precondition, `True` postcondition,
     `False` postcondition) mapped to `Anneal.SpecRealizability.VacuityClass`.
2. **`kani#5238` Dropped Loop-Invariant Regression Suite**:
   - Real multi-block looping `V2026_06_01` accumulator (`loopAccumGood`) vs
     buggy mutant (`loopAccumMutDroppedInv`) whose exit counter matches `n`
     while its accumulated sum violates the dropped loop-invariant clause.
   - Proves the weakened lowered obligation admits the broken mutant
     (`ConcreteAdmitWitness`), while the full declared specification kills it
     (`ConcreteRefuteWitness`, `MutantKilledBySpec`, `PostconditionDichotomy`,
     strict non-entailment, `¬ StatefulClaim.holds`, `¬ BodySatisfiesEntry`,
     and `¬ EnvelopeTheorem`).
3. **`veil#226` Ambient-State-Ignoring WP Regression Suite**:
   - Real stateful `&mut u32` Tree Borrows fixture (`readRefClean`) vs
     ambient-corrupting mutant (`readRefCorruptAmbientMut`) that returns the
     exact same `Value.scalar ⟨42, 4⟩` while overwriting caller ambient memory
     (`callerLocals[4]`) from `99` to `0`.
   - Proves an ambient-blind postcondition admits both clean and corrupting
     bodies (`AmbientMemoryInsensitive` -> `¬ DichotomyModuloObservation` on
     return value), whereas an ambient-frame-aware postcondition admits
     `readRefClean`, refutes `readRefCorruptAmbientMut`, and establishes
     `ambient_frame_non_vacuity_of_mutant`.
4. **`AssuranceConservation` Live Bridge Suite (`v2026ConcreteExecModel`)**:
   - Proves positive `NonVacuousEntry`, positive `BodySatisfiesEntry` +
     `EnvelopeTheorem` (honest `.unbridged` disclosure + `noPinnedBoundaryRef`),
     positive `BodyRefutesUB`, and refutations of `BodySatisfiesEntry` /
     `EnvelopeTheorem` on all mutant families.
5. **Self-Tested Trailing `run_cmd` Axiom, Hygiene & Transitive-Source Gate**:
   - Self-tests 11 independent detectors with exact diagnostic fragments.
   - Audits every constant of `Anneal.Diag.ConcreteRefuteV2026` and this test
     module for counts, axioms, pinned `Trusted.*`-inheritance allowlists,
     zero `._unsafe_rec`, zero `_sparseCasesOn`, zero `Lean`-module constants
     in `ConcreteRefuteV2026`'s transitive closure, transitive axiom-source
     isolation (`allowOpaque := true`), and exact theorem coverage bijections.
-/

namespace Anneal.Mir.ConcreteRefuteAndSpecAdequacyTests

open Trusted.Refinement
open Trusted.CoInd
open Trusted.Effect
open Trusted.ITree
open Trusted.Sequence
open Trusted.Layout
open Trusted.MirAst
open Trusted.MirSemantics
open Trusted.VerificationResult
open Anneal.SpecRealizability
open Anneal.Hybrid
open Anneal.Framework.AssuranceConservation
open Anneal.Diag.ConcreteRefuteV2026

/-! ## 0. Shared `V2026_06_01` `CapturedMir` Builder Helpers -/

private def u32MaxBits : Nat := 4294967295

private def mkPrimLayout (bytes : Nat) (isSigned : Bool := false) : TypeLayout :=
  { size := { bytes := bytes }
    align := { bytes := bytes }
    backendRepr :=
      .scalar (.initialized (.int (bytes * 8) isSigned) ⟨0, 2 ^ (bytes * 8) - 1⟩)
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def u32Layout : TypeLayout := mkPrimLayout 4 false
private def boolLayout : TypeLayout :=
  { size := { bytes := 1 }
    align := { bytes := 1 }
    backendRepr := .scalar (.initialized (.int 8 false) ⟨0, 1⟩)
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def ptrLayout : TypeLayout :=
  { size := { bytes := 8 }
    align := { bytes := 8 }
    backendRepr := .scalar (.initialized (.pointer 0) ⟨1, 2 ^ 64 - 1⟩)
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def tupleU32BoolLayout : TypeLayout :=
  { size := { bytes := 8 }
    align := { bytes := 4 }
    backendRepr := .memory
    fields := .arbitrary [⟨0⟩, ⟨4⟩] []
    variants := .single 0
    isUninhabited := false
    fieldLayouts := [0, 1] }

private def tupleU32U32Layout : TypeLayout :=
  { size := { bytes := 8 }
    align := { bytes := 4 }
    backendRepr := .memory
    fields := .arbitrary [⟨0⟩, ⟨4⟩] []
    variants := .single 0
    isUninhabited := false
    fieldLayouts := [0, 0] }

private def stdLayouts : LayoutTable :=
  { pointerBits := 64
    isLittleEndian := true
    entries := [u32Layout, boolLayout, ptrLayout, tupleU32BoolLayout, tupleU32U32Layout] }

private def tyU32 : Ty := { kind := .uint .u32, layoutIdx := 0 }
private def tyBool : Ty := { kind := .bool, layoutIdx := 1 }
private def tyMutRefU32 : Ty := { kind := .ref .mut (.uint .u32), layoutIdx := 2 }
private def tyTupleU32Bool : Ty := { kind := .tuple [.uint .u32, .bool], layoutIdx := 3 }
private def tyTupleU32U32 : Ty := { kind := .tuple [.uint .u32, .uint .u32], layoutIdx := 4 }

private def mkDecl (ty : Ty) (name : Option String := none) : LocalDecl :=
  { mutability := .mut, ty := ty, debugName := name }

private def loc (n : Local) : Place := { local_ := n, projection := [] }
private def derefLoc (n : Local) : Place := { local_ := n, projection := [.deref] }
private def fieldLoc (n : Local) (f : FieldIdx) (ty : Ty) : Place :=
  { local_ := n, projection := [.field f ty] }

private def u32Val (n : Nat) : Value := .scalar { bits := n, sizeBytes := 4 }

private def u32ConstOp (n : Nat) : Operand :=
  .constant { ty := tyU32, val := .scalar (.int { bits := n, sizeBytes := 4 }) }

private def mkStmt (k : StatementKind) : Statement :=
  { kind := k, span := "test:1:1" }

private def mkTerm (k : TerminatorKind) : Terminator :=
  { kind := k, span := "test:1:1" }

private def mkBb (stmts : List Statement) (term : TerminatorKind) : BasicBlockData :=
  { statements := stmts, terminator := mkTerm term, isCleanup := false }

private def mkBody (defPath : DefPath) (argCount : Nat)
    (decls : List LocalDecl) (blocks : List BasicBlockData)
    (retLayout : TypeLayout := u32Layout) : CapturedMir :=
  { defPath := defPath
    phase := .runtimePostCleanup
    role := .subject
    argCount := argCount
    localDecls := decls
    basicBlocks := blocks
    fnAbi := {
      args := []
      ret := { layout := retLayout, mode := .direct }
      conv := .rust
      canUnwind := true
    }
    layouts := stdLayouts
    allocations := [] }

private theorem u32Val_ne_of_beq_false {a b : Nat}
    (h : Nat.beq a b = false) : u32Val a ≠ u32Val b := by
  intro hEq
  injection hEq with hSc
  injection hSc with hBits _
  subst hBits
  have hRefl : Nat.beq a a = true := Nat.beq_refl a
  rw [h] at hRefl
  cases hRefl

private theorem u32Val_valid {n : Nat}
    (h : Nat.ble (n + 1) (scalarModulus 4) = true) :
    valueValidForTy stdLayouts tyU32 (u32Val n) :=
  ⟨n, Nat.le_of_ble_eq_true h, rfl⟩

private theorem mutRefU32_valid (p : ProvenancePtr) :
    valueValidForTy stdLayouts tyMutRefU32 (.ptr p 8) :=
  Or.inl ⟨p, 8, rfl⟩

private theorem str_nonEmpty_of_beq_false {s : String}
    (h : (s == "") = false) : s ≠ "" := by
  intro hEq
  rw [hEq] at h
  cases h

/-! ## 1. Branching & Checked Arithmetic Fixture Family (`clampAddGood` vs Mutants) -/

/-- Real branching `V2026_06_01` MIR body computing saturating/clamped `u32`
addition: computes `_3 = AddWithOverflow(_1, _2)`, branches via `SwitchInt` on
`_3.1` (emitting a real `MirObsE` branch observation), returning `_3.0` on
non-overflow (`bb1`) and `u32::MAX` on overflow (`bb2`). -/
def clampAddGood : CapturedMir :=
  mkBody "crate::arith::clamp_add" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "x"),
      mkDecl tyU32 (some "y"),
      mkDecl tyTupleU32Bool (some "checked"),
      mkDecl tyBool (some "ovf") ]
    [ mkBb
        [ mkStmt (.storageLive 3),
          mkStmt (.assign (loc 3) (.binaryOp .addWithOverflow (.copy (loc 1)) (.copy (loc 2)))),
          mkStmt (.storageLive 4),
          mkStmt (.assign (loc 4) (.use (.copy (fieldLoc 3 1 tyBool)))) ]
        (.switchInt (.copy (loc 4)) { branches := [(0, 1)], otherwise := 2 }),
      mkBb
        [ mkStmt (.assign (loc 0) (.use (.copy (fieldLoc 3 0 tyU32)))),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3) ]
        .return_,
      mkBb
        [ mkStmt (.assign (loc 0) (.use (u32ConstOp u32MaxBits))),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3) ]
        .return_ ]

/-- Wrong-return mutant: returns `x + y + 1` instead of `x + y` on the normal path. -/
def clampAddMutWrongRet : CapturedMir :=
  mkBody "crate::arith::clamp_add" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "x"),
      mkDecl tyU32 (some "y"),
      mkDecl tyTupleU32Bool (some "checked"),
      mkDecl tyBool (some "ovf") ]
    [ mkBb
        [ mkStmt (.storageLive 3),
          mkStmt (.assign (loc 3) (.binaryOp .addWithOverflow (.copy (loc 1)) (.copy (loc 2)))),
          mkStmt (.storageLive 4),
          mkStmt (.assign (loc 4) (.use (.copy (fieldLoc 3 1 tyBool)))) ]
        (.switchInt (.copy (loc 4)) { branches := [(0, 1)], otherwise := 2 }),
      mkBb
        [ mkStmt (.assign (loc 0) (.binaryOp .add (.copy (fieldLoc 3 0 tyU32)) (u32ConstOp 1))),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3) ]
        .return_,
      mkBb
        [ mkStmt (.assign (loc 0) (.use (u32ConstOp u32MaxBits))),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3) ]
        .return_ ]

/-- UB mutant: uses `BinOp.addUnchecked`, triggering `FailureKind.ub` on `(u32Max, 1)`. -/
def clampAddMutUb : CapturedMir :=
  mkBody "crate::arith::clamp_add" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "x"),
      mkDecl tyU32 (some "y") ]
    [ mkBb
        [ mkStmt (.assign (loc 0) (.binaryOp .addUnchecked (.copy (loc 1)) (.copy (loc 2)))) ]
        .return_ ]

/-- Panicking mutant (`-C panic=unwind`): asserts no overflow with `UnwindAction.continue_`. -/
def clampAddMutPanic : CapturedMir :=
  mkBody "crate::arith::clamp_add" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "x"),
      mkDecl tyU32 (some "y"),
      mkDecl tyTupleU32Bool (some "checked"),
      mkDecl tyBool (some "ovf") ]
    [ mkBb
        [ mkStmt (.storageLive 3),
          mkStmt (.assign (loc 3) (.binaryOp .addWithOverflow (.copy (loc 1)) (.copy (loc 2)))),
          mkStmt (.storageLive 4),
          mkStmt (.assign (loc 4) (.use (.copy (fieldLoc 3 1 tyBool)))) ]
        (.assert (.copy (loc 4)) false 1 .continue_),
      mkBb
        [ mkStmt (.assign (loc 0) (.use (.copy (fieldLoc 3 0 tyU32)))),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3) ]
        .return_ ]

/-- Aborting mutant (`-C panic=abort`): asserts no overflow with `UnwindAction.terminate`. -/
def clampAddMutAbort : CapturedMir :=
  mkBody "crate::arith::clamp_add" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "x"),
      mkDecl tyU32 (some "y"),
      mkDecl tyTupleU32Bool (some "checked"),
      mkDecl tyBool (some "ovf") ]
    [ mkBb
        [ mkStmt (.storageLive 3),
          mkStmt (.assign (loc 3) (.binaryOp .addWithOverflow (.copy (loc 1)) (.copy (loc 2)))),
          mkStmt (.storageLive 4),
          mkStmt (.assign (loc 4) (.use (.copy (fieldLoc 3 1 tyBool)))) ]
        (.assert (.copy (loc 4)) false 1 .terminate),
      mkBb
        [ mkStmt (.assign (loc 0) (.use (.copy (fieldLoc 3 0 tyU32)))),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3) ]
        .return_ ]

/-- Unresolved external-call body exercising `.externalCall` non-determinism stop. -/
def clampAddExtCall : CapturedMir :=
  let extFnTy : Ty := { kind := .fnDef "ext::oracle" [], layoutIdx := 0 }
  let extFnOp : Operand := .constant { ty := extFnTy, val := .zeroSized }
  mkBody "crate::arith::clamp_add_ext" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "x"),
      mkDecl tyU32 (some "y") ]
    [ mkBb [] (.call extFnOp [.copy (loc 1), .copy (loc 2)] (loc 0) (some 1) .continue_),
      mkBb [] .return_ ]

/-- Straight-line silent body (`add_one`, no `SwitchInt`) for `ModularClaim`
and full positive `EnvelopeTheorem` tests. -/
def addOneGoodSilent : CapturedMir :=
  mkBody "crate::arith::add_one" 1
    [ mkDecl tyU32 (some "ret"), mkDecl tyU32 (some "x") ]
    [ mkBb
        [ mkStmt (.assign (loc 0) (.binaryOp .add (.copy (loc 1)) (u32ConstOp 1))) ]
        .return_ ]

/-- Straight-line silent wrong-return mutant (`x + 2` instead of `x + 1`). -/
def addOneMutSilent : CapturedMir :=
  mkBody "crate::arith::add_one" 1
    [ mkDecl tyU32 (some "ret"), mkDecl tyU32 (some "x") ]
    [ mkBb
        [ mkStmt (.assign (loc 0) (.binaryOp .add (.copy (loc 1)) (u32ConstOp 2))) ]
        .return_ ]

/-- Contract precondition for `clampAdd`: two `u32` scalar arguments. -/
def clampAddPre (args : List Value) (_mem : Memory) : Prop :=
  ∃ x y : Nat,
    x ≤ u32MaxBits ∧ y ≤ u32MaxBits ∧ args = [u32Val x, u32Val y]

/-- Contract postcondition for `clampAdd`: saturating sum and unchanged caller locals. -/
def clampAddPost (args : List Value) (mem₀ : Memory) (retVal : Value) (mem₁ : Memory) : Prop :=
  mem₁.callerLocals = mem₀.callerLocals ∧
  ∀ x y : Nat, args = [u32Val x, u32Val y] →
    retVal = u32Val (if Nat.ble (x + y) u32MaxBits then x + y else u32MaxBits)

/-- Positive `Coins` witness for `clampAddGood` on normal path `(10, 32) -> 42`
(with a real `MirObsE` branch event `[⟨.inr (.inl (.emit (.event 0))), ()⟩]`). -/
def clampAddAdmitNormal :
    ConcreteAdmitWitness clampAddGood [] clampAddPre clampAddPost where
  fuel := 16
  args := [u32Val 10, u32Val 32]
  mem₀ := initMemoryOfBody clampAddGood
  retVal := u32Val 42
  mem₁ := initMemoryOfBody clampAddGood
  trace := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩]
  h_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
  h_root := ⟨rfl, rfl, rfl⟩
  h_pre := ⟨10, 32, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
  h_exec := rfl
  h_post := ⟨rfl, fun x y hArgs => by
    injection hArgs with hX hTl
    injection hTl with hY _
    injection hX with hScX
    injection hY with hScY
    injection hScX with hBX _
    injection hScY with hBY _
    subst hBX
    subst hBY
    rfl⟩

/-- Positive `Coins` witness for `clampAddGood` on overflow-clamped path
`(u32Max, 5) -> u32Max` (branch event `1`). -/
def clampAddAdmitOverflow :
    ConcreteAdmitWitness clampAddGood [] clampAddPre clampAddPost where
  fuel := 16
  args := [u32Val u32MaxBits, u32Val 5]
  mem₀ := initMemoryOfBody clampAddGood
  retVal := u32Val u32MaxBits
  mem₁ := initMemoryOfBody clampAddGood
  trace := [⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩]
  h_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
  h_root := ⟨rfl, rfl, rfl⟩
  h_pre := ⟨u32MaxBits, 5, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
  h_exec := rfl
  h_post := ⟨rfl, fun x y hArgs => by
    injection hArgs with hX hTl
    injection hTl with hY _
    injection hX with hScX
    injection hY with hScY
    injection hScX with hBX _
    injection hScY with hBY _
    subst hBX
    subst hBY
    rfl⟩

/-- Dual-polar witness pairing `clampAddGood` (positive) with `clampAddMutWrongRet`
(negative `.execReturn`) on the locked `(clampAddPre, clampAddPost)` contract. -/
def clampAddDualPolarWrongRet :
    DualPolarWitness clampAddGood clampAddMutWrongRet [] clampAddPre clampAddPost where
  admitWitness := clampAddAdmitNormal
  refuteWitness :=
    ConcreteRefuteWitness.execReturn 16 [u32Val 10, u32Val 32]
      (initMemoryOfBody clampAddGood) (u32Val 43) (initMemoryOfBody clampAddGood)
      [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩]
      rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      ⟨rfl, rfl, rfl⟩ clampAddAdmitNormal.h_pre rfl
      (fun hPost => u32Val_ne_of_beq_false (a := 43) (b := 42) rfl
        (hPost.2 10 32 rfl))

/-- Test 1: Pure `[propext]` positive witnesses, `no_vacuous_precondition`,
`spec_distinguishes_mutant`, `StatefulClaimReturnDichotomy`, `outOfFuel`
boundary, and fuel monotonicity on `clampAddGood` / `clampAddMutWrongRet`. -/
theorem test_clampAdd_dualPolar_pure :
    PreconditionSatisfiable (fun p : List Value × Memory => clampAddPre p.1 p.2) ∧
    NonVacuousStatefulPre clampAddPre ∧
    ContractRealizable
      (fun p : List Value × Memory => clampAddPre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        clampAddPost p.1 p.2 q.1 q.2) ∧
    StatefulClaimPreSatisfiable
      { body := clampAddGood, pre := clampAddPre, post := clampAddPost } ∧
    StatefulClaimRealizable
      { body := clampAddGood, pre := clampAddPre, post := clampAddPost } ∧
    TotalClaimPreSatisfiable
      { body := clampAddGood, pre := clampAddPre, post := clampAddPost } ∧
    TotalClaimRealizable
      { body := clampAddGood, pre := clampAddPre, post := clampAddPost } ∧
    MutantKilledBySpec
      (fun p : List Value × Memory => clampAddPre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        clampAddPost p.1 p.2 q.1 q.2)
      ([u32Val 10, u32Val 32], initMemoryOfBody clampAddGood)
      (u32Val 42, initMemoryOfBody clampAddGood)
      (u32Val 43, initMemoryOfBody clampAddGood) ∧
    Anneal.SpecRealizability.PostconditionDichotomy
      (fun p : List Value × Memory => clampAddPre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        clampAddPost p.1 p.2 q.1 q.2) ∧
    StatefulClaimReturnDichotomy
      { body := clampAddGood, pre := clampAddPre, post := clampAddPost } ∧
    execMirConcreteWithCallees 1 clampAddGood [] [u32Val 10, u32Val 32]
      (initMemoryOfBody clampAddGood) = .outOfFuel ∧
    execMirConcreteWithCallees 26 clampAddGood [] [u32Val 10, u32Val 32]
      (initMemoryOfBody clampAddGood) =
      .returned (u32Val 42) (initMemoryOfBody clampAddGood)
        [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩] ∧
    execMirConcreteWithCallees 16 clampAddGood [] [u32Val u32MaxBits, u32Val 5]
      (initMemoryOfBody clampAddGood) =
      .returned (u32Val u32MaxBits) (initMemoryOfBody clampAddGood)
        [⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩] := by
  have hNv := no_vacuous_precondition clampAddAdmitNormal
  have hSc := no_vacuous_precondition_statefulClaim
    (c := { body := clampAddGood, pre := clampAddPre, post := clampAddPost })
    clampAddAdmitNormal
  have hTc := no_vacuous_precondition_totalClaim
    (c := { body := clampAddGood, pre := clampAddPre, post := clampAddPost })
    clampAddAdmitNormal
  have hBad : ¬ clampAddPost [u32Val 10, u32Val 32] (initMemoryOfBody clampAddGood)
      (u32Val 43) (initMemoryOfBody clampAddGood) :=
    fun hP => u32Val_ne_of_beq_false (a := 43) (b := 42) rfl (hP.2 10 32 rfl)
  have hDist := spec_distinguishes_mutant clampAddAdmitNormal
    (bodyMut := clampAddMutWrongRet) (fuelMut := 16)
    (retVal' := u32Val 43) (mem₁' := initMemoryOfBody clampAddGood)
    (trMut := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
    rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩ rfl hBad
  have hRetDich := spec_distinguishes_mutant_returnDichotomy clampAddAdmitNormal
    (bodyMut := clampAddMutWrongRet) (fuelMut := 16)
    (retVal' := u32Val 43) (trMut := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
    rfl hBad
  have hMono := execMirConcreteFromState_fuel_mono 16 10 clampAddGood
    (.running (initMachineStateWithMemoryAndCallees clampAddGood
      [u32Val 10, u32Val 32] (initMemoryOfBody clampAddGood) []))
    (.returned (u32Val 42) (initMemoryOfBody clampAddGood)
      [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
    (fun h => ConcreteOutcome.noConfusion h)
    clampAddAdmitNormal.h_exec
  exact ⟨hNv.1, hNv.2.1, hNv.2.2, hSc.1, hSc.2.1, hTc.1, hTc.2.1,
    hDist.1, hDist.2.1, hRetDich.2, rfl, hMono, clampAddAdmitOverflow.h_exec⟩

/-- Test 2: Thin `mirTree` / `Claim` / `StatefulClaim` / `ModularClaim`
refutation, determinism, and external-call boundary tests (`testQuotAllowed`). -/
theorem test_clampAdd_claims_and_extCall_bridges :
    let claimWrong : Claim :=
      { body := clampAddMutWrongRet
        pre := fun a => clampAddPre a (initMemoryOfBody clampAddMutWrongRet)
        post := fun a r => clampAddPost a (initMemoryOfBody clampAddMutWrongRet)
          r (initMemoryOfBody clampAddMutWrongRet) }
    let claimUb : Claim :=
      { body := clampAddMutUb
        pre := fun a => clampAddPre a (initMemoryOfBody clampAddMutUb)
        post := fun _ _ => True }
    let scWrong : StatefulClaim :=
      { body := clampAddMutWrongRet, pre := clampAddPre, post := clampAddPost }
    let scUb : StatefulClaim :=
      { body := clampAddMutUb, pre := clampAddPre, post := clampAddPost }
    let modWrong : ModularClaim :=
      { body := addOneMutSilent
        envAssumed := fun _ => True
        pre := fun a _ => a = [u32Val 41]
        post := fun _ _ r _ => r = u32Val 42 }
    (∀ tr' out',
      ReachesRet (mirCallTree clampAddGood [u32Val 10, u32Val 32]) tr' out' →
        tr' = [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩] ∧
        out' = .normal (u32Val 42, initMemoryOfBody clampAddGood)) ∧
    TreeSafe (mirCallTree clampAddGood [u32Val 10, u32Val 32]) ∧
    Productive (mirCallTree clampAddGood [u32Val 10, u32Val 32]) ∧
    ¬ claimWrong.holds ∧
    ¬ VerificationResult claimWrong ∧
    ¬ claimUb.holds ∧
    ¬ scWrong.holds ∧
    ¬ StatefulVerificationResult scWrong ∧
    ¬ scUb.holds ∧
    ¬ modWrong.holds ∧
    ¬ ModularVerificationResult modWrong ∧
    (∃ u k,
      Reaches (mirCallTree clampAddExtCall [u32Val 10, u32Val 32]) [] u ∧
      u.observe = .vis (.inr (.inr (.call
        { defPath := "ext::oracle"
          typeArgs := []
          args := [u32Val 10, u32Val 32]
          memory := initMemoryOfBody clampAddExtCall }))) k) := by
  intro claimWrong claimUb scWrong scUb modWrong
  have hPre10 : clampAddPre [u32Val 10, u32Val 32] (initMemoryOfBody clampAddMutWrongRet) :=
    ⟨10, 32, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
  have hPreOvf : clampAddPre [u32Val u32MaxBits, u32Val 1] (initMemoryOfBody clampAddMutUb) :=
    ⟨u32MaxBits, 1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
  have hBad43 : ¬ clampAddPost [u32Val 10, u32Val 32] (initMemoryOfBody clampAddMutWrongRet)
      (u32Val 43) (initMemoryOfBody clampAddMutWrongRet) :=
    fun hP => u32Val_ne_of_beq_false (a := 43) (b := 42) rfl (hP.2 10 32 rfl)
  have hNotClaimWrong : ¬ claimWrong.holds :=
    refute_claim_of_execReturn (c := claimWrong) (fuel := 16)
      (args := [u32Val 10, u32Val 32]) (retVal := u32Val 43)
      (mem' := initMemoryOfBody clampAddMutWrongRet)
      (tr := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      hPre10 rfl hBad43
  have hNotClaimUb : ¬ claimUb.holds :=
    refute_claim_of_execFault (c := claimUb) (fuel := 8)
      (args := [u32Val u32MaxBits, u32Val 1]) (fk := .ub) (tr := [])
      hPreOvf rfl
  have hNotScWrong : ¬ scWrong.holds :=
    spec_distinguishes_mutant_refutes_statefulClaim clampAddAdmitNormal
      (bodyMut := clampAddMutWrongRet) (fuelMut := 16)
      (retVal' := u32Val 43) (mem₁' := initMemoryOfBody clampAddGood)
      (trMut := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      rfl hBad43
  have hNotScUb : ¬ scUb.holds :=
    refute_statefulClaim_of_execFault (c := scUb) (fuel := 8)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutUb)
      (fk := .ub) (tr := []) hPreOvf rfl
  have hEnvMod : ModularClaimEnvSatisfiable modWrong :=
    ⟨fun _ => ITree.spin, True.intro⟩
  have hNotMod : ¬ modWrong.holds :=
    refute_modularClaim_of_silentExecReturn (c := modWrong) (fuel := 8)
      (args := [u32Val 41]) (mem₀ := initMemoryOfBody addOneMutSilent)
      (retVal := u32Val 43) (mem' := initMemoryOfBody addOneMutSilent)
      hEnvMod rfl rfl (u32Val_ne_of_beq_false (a := 43) (b := 42) rfl)
  have hExt :
      ∃ u k, Reaches (mirCallTree clampAddExtCall [u32Val 10, u32Val 32]) [] u ∧
        u.observe = .vis (.inr (.inr (.call
          { defPath := "ext::oracle"
            typeArgs := []
            args := [u32Val 10, u32Val 32]
            memory := initMemoryOfBody clampAddExtCall }))) k :=
    execMirConcrete_reachesExternalCall (fuel := 8) (body := clampAddExtCall)
      (s₀ := initMachineState clampAddExtCall [u32Val 10, u32Val 32]) rfl
  exact ⟨fun tr' out' hRet' =>
      reachesRet_unique_of_execMirConcrete (fuel := 16) (body := clampAddGood)
        (s₀ := initMachineState clampAddGood [u32Val 10, u32Val 32]) rfl hRet',
    execMirConcrete_treeSafe_of_returned (fuel := 16) (body := clampAddGood)
      (s₀ := initMachineState clampAddGood [u32Val 10, u32Val 32]) rfl,
    execMirConcrete_productive_of_returned (fuel := 16) (body := clampAddGood)
      (s₀ := initMachineState clampAddGood [u32Val 10, u32Val 32]) rfl,
    hNotClaimWrong,
    refute_verificationResult_of_not_holds hNotClaimWrong,
    hNotClaimUb,
    hNotScWrong,
    refute_statefulVerificationResult_of_not_holds hNotScWrong,
    hNotScUb,
    hNotMod,
    refute_modularVerificationResult_of_not_holds hNotMod,
    hExt⟩

/-- Test 3: Thin `TotalClaim` refutations across all four failure modes
(wrong return, UB fault, unwinding panic, and immediate abort) plus
`CrateClaim` rollup refutation (`testClassicalAllowed`). -/
theorem test_clampAdd_totalClaim_and_crateClaim_refutations :
    let tcWrong : TotalClaim :=
      { body := clampAddMutWrongRet, pre := clampAddPre, post := clampAddPost }
    let tcUb : TotalClaim :=
      { body := clampAddMutUb, pre := clampAddPre, post := clampAddPost }
    let tcPanic : TotalClaim :=
      { body := clampAddMutPanic, pre := clampAddPre, post := clampAddPost }
    let tcAbort : TotalClaim :=
      { body := clampAddMutAbort, pre := clampAddPre, post := clampAddPost }
    let idOk : ArtifactIdentity :=
      { defPath := "crate::arith::add_one"
        mirDialect := "V2026_06_01"
        mirModuleSha256 := "sha256:ok" }
    let idMut : ArtifactIdentity :=
      { defPath := "crate::arith::clamp_add"
        mirDialect := "V2026_06_01"
        mirModuleSha256 := "sha256:mut" }
    let crateWithMut : CrateClaim :=
      { crateName := "arith_crate"
        mirDialect := "V2026_06_01"
        items := [
          { identity := idOk, certificate := True },
          { identity := idMut, certificate := TotalVerificationResult tcAbort } ] }
    ¬ tcWrong.holds ∧
    ¬ TotalVerificationResult tcWrong ∧
    ¬ tcUb.holds ∧
    ¬ tcPanic.holds ∧
    ¬ tcAbort.holds ∧
    ¬ crateWithMut.holds ∧
    ¬ CrateVerificationResult crateWithMut := by
  intro tcWrong tcUb tcPanic tcAbort idOk idMut crateWithMut
  have hPreOvf : clampAddPre [u32Val u32MaxBits, u32Val 1]
      (initMemoryOfBody clampAddMutPanic) :=
    ⟨u32MaxBits, 1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
  have hBad43 : ¬ clampAddPost [u32Val 10, u32Val 32] (initMemoryOfBody clampAddGood)
      (u32Val 43) (initMemoryOfBody clampAddGood) :=
    fun hP => u32Val_ne_of_beq_false (a := 43) (b := 42) rfl (hP.2 10 32 rfl)
  have hNotWrong : ¬ tcWrong.holds :=
    spec_distinguishes_mutant_refutes_totalClaim clampAddAdmitNormal
      (bodyMut := clampAddMutWrongRet) (fuelMut := 16)
      (retVal' := u32Val 43) (mem₁' := initMemoryOfBody clampAddGood)
      (trMut := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      rfl hBad43
  have hNotUb : ¬ tcUb.holds :=
    refute_totalClaim_of_execFault (c := tcUb) (fuel := 8)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutUb)
      (fk := .ub) (tr := []) hPreOvf rfl
  have hNotPanic : ¬ tcPanic.holds :=
    refute_totalClaim_of_execPanic (c := tcPanic) (fuel := 16)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutPanic)
      (tr := []) hPreOvf rfl
  have hNotAbort : ¬ tcAbort.holds :=
    refute_totalClaim_of_execAbort (c := tcAbort) (fuel := 16)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutAbort)
      (tr := []) hPreOvf rfl
  have hNotVerAbort : ¬ TotalVerificationResult tcAbort :=
    refute_totalVerificationResult_of_not_holds hNotAbort
  have hNotCrate : ¬ crateWithMut.holds :=
    refute_crateClaim_of_not_item (c := crateWithMut) (idx := 1) rfl hNotVerAbort
  exact ⟨hNotWrong, refute_totalVerificationResult_of_not_holds hNotWrong,
    hNotUb, hNotPanic, hNotAbort, hNotCrate,
    refute_crateVerificationResult_of_not_holds hNotCrate⟩

/-- Test 4: Pure `CrateClaim` rollup combinators (`CratePreInhabited`,
`AllItemsAt`, `refute_allCrateItemsHold_head`/`tail`, `refute_crateClaim_of_empty`,
`refute_crateVerificationResult_of_not_holds`) and vacuous spec negative controls
(`deadPrecondition`, `trivialPostcondition`, `specViolation`). -/
theorem test_crateClaim_pure_and_vacuous_negative_controls :
    let id1 : ArtifactIdentity :=
      { defPath := "crate::a", mirDialect := "V2026_06_01", mirModuleSha256 := "h1" }
    let id2 : ArtifactIdentity :=
      { defPath := "crate::b", mirDialect := "V2026_06_01", mirModuleSha256 := "h2" }
    let cEmpty : CrateClaim :=
      { crateName := "empty", mirDialect := "V2026_06_01", items := [] }
    let cHeadBad : CrateClaim :=
      { crateName := "head_bad", mirDialect := "V2026_06_01",
        items := [{ identity := id1, certificate := False },
                  { identity := id2, certificate := True }] }
    let cTailBad : CrateClaim :=
      { crateName := "tail_bad", mirDialect := "V2026_06_01",
        items := [{ identity := id1, certificate := True },
                  { identity := id2, certificate := False }] }
    CratePreInhabited (fun _ => StatefulPreInhabited clampAddPre) cTailBad ∧
    ¬ cEmpty.holds ∧
    ¬ CrateVerificationResult cEmpty ∧
    ¬ AllCrateItemsHold cHeadBad.items ∧
    ¬ AllCrateItemsHold cTailBad.items ∧
    ¬ cTailBad.holds ∧
    (¬ PreconditionSatisfiable (fun (_ : List Value × Memory) => False)) ∧
    (∀ _ : ConcreteAdmitWitness clampAddGood [] (fun _ _ => False) clampAddPost, False) ∧
    (vacuityClassTag_deadPrecondition = .deadPrecondition ∧
      ¬ ContractRealizable (fun (_ : List Value × Memory) => False)
          (fun (_ : List Value × Memory) (_ : Value × Memory) => True) ∧
      ¬ Anneal.SpecRealizability.PostconditionDichotomy
          (fun (_ : List Value × Memory) => False)
          (fun (_ : List Value × Memory) (_ : Value × Memory) => True)) ∧
    (∀ _ : ConcreteAdmitWitness clampAddGood [] clampAddPre (fun _ _ _ _ => False), False) ∧
    (vacuityClassTag_trivialPostcondition = .trivialPostcondition ∧
      ForwardOutputInsensitive
        (fun p : List Value × Memory => clampAddPre p.1 p.2)
        (fun (_ : List Value × Memory) (_ : Value × Memory) => True) ∧
      AmbientMemoryInsensitive clampAddPre (fun _ _ _ _ => True) ∧
      ¬ Anneal.SpecRealizability.PostconditionDichotomy
          (fun p : List Value × Memory => clampAddPre p.1 p.2)
          (fun (_ : List Value × Memory) (_ : Value × Memory) => True)) ∧
    (∀ (fuel : Nat) (args : List Value) (mem₀ : Memory) (retVal' : Value)
       (mem₁' : Memory) (tr : List (Event MirEffect)),
      clampAddPre args mem₀ →
      execMirConcreteWithCallees fuel clampAddMutWrongRet [] args mem₀ =
        .returned retVal' mem₁' tr →
      ¬ True → False) := by
  intro id1 id2 cEmpty cHeadBad cTailBad
  have hPreInh : StatefulPreInhabited clampAddPre :=
    statefulPreInhabited_of_witness [u32Val 10, u32Val 32]
      (initMemoryOfBody clampAddGood) clampAddAdmitNormal.h_pre
  have hUnsat : ¬ PreconditionSatisfiable (fun (_ : List Value × Memory) => False) :=
    fun ⟨_, hF⟩ => hF
  exact ⟨⟨(fun h => by cases h), ⟨hPreInh, hPreInh, True.intro⟩⟩,
    refute_crateClaim_of_empty rfl,
    refute_crateVerificationResult_of_not_holds (refute_crateClaim_of_empty rfl),
    refute_allCrateItemsHold_head (fun h => h),
    refute_allCrateItemsHold_tail (refute_allCrateItemsHold_head (fun h => h)),
    refute_crateClaim_of_not_item (c := cTailBad) (idx := 1) rfl (fun h => h),
    hUnsat,
    fun w => not_concreteAdmitWitness_of_unsat_pre hUnsat w,
    vacuity_deadPrecondition_sound (pre := fun _ _ => False) (post := fun _ _ _ _ => True) hUnsat,
    fun w => not_concreteAdmitWitness_of_unsat_post (fun _ _ _ _ _ hF => hF) w,
    vacuity_trivialPostcondition_sound (pre := clampAddPre) (post := fun _ _ _ _ => True)
      (fun _ _ _ _ _ => True.intro),
    fun fuel args mem₀ retVal' mem₁' tr hPre hExec hBad =>
      not_execReturn_refute_of_trivial_post (fun _ _ _ _ _ => True.intro)
        hPre hExec hBad⟩

/-! ## 2. `kani#5238` Dropped Loop-Invariant Regression Suite -/

/-- Real multi-block looping `V2026_06_01` `CapturedMir` body computing
`(sum_{k=1}^{n} k, n)`:
- `bb0`: `acc = 0`, `i = 0`, `goto bb1`
- `bb1`: `cond = (i < n)`, `switchInt cond [0 -> bb3, otherwise -> bb2]`
- `bb2`: `i = i + 1`, `acc = acc + i`, `goto bb1` (real loop back-edge!)
- `bb3`: `_0 = (acc, i)`, `return`. -/
def loopAccumGood : CapturedMir :=
  mkBody "crate::loops::sum_to_n" 1
    [ mkDecl tyTupleU32U32 (some "ret"),
      mkDecl tyU32 (some "n"),
      mkDecl tyU32 (some "acc"),
      mkDecl tyU32 (some "i"),
      mkDecl tyBool (some "cond") ]
    [ mkBb
        [ mkStmt (.storageLive 2),
          mkStmt (.assign (loc 2) (.use (u32ConstOp 0))),
          mkStmt (.storageLive 3),
          mkStmt (.assign (loc 3) (.use (u32ConstOp 0))),
          mkStmt (.storageLive 4) ]
        (.goto 1),
      mkBb
        [ mkStmt (.assign (loc 4) (.binaryOp .lt (.copy (loc 3)) (.copy (loc 1)))) ]
        (.switchInt (.copy (loc 4)) { branches := [(0, 3)], otherwise := 2 }),
      mkBb
        [ mkStmt (.assign (loc 3) (.binaryOp .add (.copy (loc 3)) (u32ConstOp 1))),
          mkStmt (.assign (loc 2) (.binaryOp .add (.copy (loc 2)) (.copy (loc 3)))) ]
        (.goto 1),
      mkBb
        [ mkStmt (.assign (loc 0) (.aggregate .tuple [.copy (loc 2), .copy (loc 3)])),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3),
          mkStmt (.storageDead 2) ]
        .return_ ]
    tupleU32U32Layout

/-- Buggy looping mutant (`kani#5238`): loop counter `i` still reaches `n`, but
the loop body adds `1` instead of `i` into `acc`, producing `(n, n)` instead of
`(n*(n+1)/2, n)` — e.g. `(3, 3)` instead of `(6, 3)` at `n = 3`. -/
def loopAccumMutDroppedInv : CapturedMir :=
  mkBody "crate::loops::sum_to_n" 1
    [ mkDecl tyTupleU32U32 (some "ret"),
      mkDecl tyU32 (some "n"),
      mkDecl tyU32 (some "acc"),
      mkDecl tyU32 (some "i"),
      mkDecl tyBool (some "cond") ]
    [ mkBb
        [ mkStmt (.storageLive 2),
          mkStmt (.assign (loc 2) (.use (u32ConstOp 0))),
          mkStmt (.storageLive 3),
          mkStmt (.assign (loc 3) (.use (u32ConstOp 0))),
          mkStmt (.storageLive 4) ]
        (.goto 1),
      mkBb
        [ mkStmt (.assign (loc 4) (.binaryOp .lt (.copy (loc 3)) (.copy (loc 1)))) ]
        (.switchInt (.copy (loc 4)) { branches := [(0, 3)], otherwise := 2 }),
      mkBb
        [ mkStmt (.assign (loc 3) (.binaryOp .add (.copy (loc 3)) (u32ConstOp 1))),
          mkStmt (.assign (loc 2) (.binaryOp .add (.copy (loc 2)) (u32ConstOp 1))) ]
        (.goto 1),
      mkBb
        [ mkStmt (.assign (loc 0) (.aggregate .tuple [.copy (loc 2), .copy (loc 3)])),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3),
          mkStmt (.storageDead 2) ]
        .return_ ]
    tupleU32U32Layout

def loopAccumPre (args : List Value) (_mem : Memory) : Prop :=
  args = [u32Val 3]

/-- Clause 1 (preserved in lowered obligation): loop terminates with counter `i = 3`. -/
def clLoopExitCounter : SpecClause where
  name := "loop_exit_counter_eq_n"
  holds := fun _ _ retVal _ =>
    ∃ acc : Value, retVal = .aggregate 0 [acc, u32Val 3]

/-- Clause 2 (silently dropped in `kani#5238`): accumulated sum satisfies
triangular-number loop invariant `acc = 3 * 4 / 2 = 6`. -/
def clLoopInvTriangularSum : SpecClause where
  name := "loop_invariant_triangular_sum"
  holds := fun _ _ retVal _ =>
    ∃ cnt : Value, retVal = .aggregate 0 [u32Val 6, cnt]

def loopDeclaredClauses : List SpecClause :=
  [clLoopExitCounter, clLoopInvTriangularSum]

def loopLoweredClauses : List SpecClause :=
  [clLoopExitCounter]

private def loopTrace3 : List (Event MirEffect) :=
  [ ⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩,
    ⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩,
    ⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩,
    ⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩ ]

private def loopSt (acc i : Nat) (condSlot : LocalSlot) (bb stmt : Nat) : MirExecState :=
  .running
    { frame :=
        { locals := [.uninit, .init (u32Val 3), .init (u32Val acc), .init (u32Val i), condSlot]
          blockIdx := bb
          stmtIdx := stmt }
      memory := initMemoryOfBody loopAccumGood }

private theorem loopAccumGood_exec :
    execMirConcreteWithCallees 40 loopAccumGood [] [u32Val 3]
      (initMemoryOfBody loopAccumGood) =
      .returned (.aggregate 0 [u32Val 6, u32Val 3])
        (initMemoryOfBody loopAccumGood) loopTrace3 := by
  have h0 : execMirConcreteTauSteps 6 loopAccumGood
      (.running (initMachineStateWithMemoryAndCallees loopAccumGood [u32Val 3]
        (initMemoryOfBody loopAccumGood) [])) =
      some (loopSt 0 0 .uninit 1 0) := rfl
  have h1a : execMirConcreteTauSteps 1 loopAccumGood (loopSt 0 0 .uninit 1 0) =
      some (loopSt 0 0 (.init (.scalar ⟨1, 1⟩)) 1 1) := rfl
  have h1b : stepMirState loopAccumGood (loopSt 0 0 (.init (.scalar ⟨1, 1⟩)) 1 1) =
      .vis (.inr (.inl (.emit (.event 1))))
        (fun _ => loopSt 0 0 (.init (.scalar ⟨1, 1⟩)) 2 0) := rfl
  have h1c : execMirConcreteTauSteps 3 loopAccumGood
      (loopSt 0 0 (.init (.scalar ⟨1, 1⟩)) 2 0) =
      some (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0) := rfl
  have h2a : execMirConcreteTauSteps 1 loopAccumGood
      (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 1) := rfl
  have h2b : stepMirState loopAccumGood (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 1) =
      .vis (.inr (.inl (.emit (.event 1))))
        (fun _ => loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 2 0) := rfl
  have h2c : execMirConcreteTauSteps 3 loopAccumGood
      (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 2 0) =
      some (loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 0) := rfl
  have h3a : execMirConcreteTauSteps 1 loopAccumGood
      (loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 1) := rfl
  have h3b : stepMirState loopAccumGood (loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 1) =
      .vis (.inr (.inl (.emit (.event 1))))
        (fun _ => loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 2 0) := rfl
  have h3c : execMirConcreteTauSteps 3 loopAccumGood
      (loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 2 0) =
      some (loopSt 6 3 (.init (.scalar ⟨1, 1⟩)) 1 0) := rfl
  have h4a : execMirConcreteTauSteps 1 loopAccumGood
      (loopSt 6 3 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 6 3 (.init (.scalar ⟨0, 1⟩)) 1 1) := rfl
  have h4b : stepMirState loopAccumGood (loopSt 6 3 (.init (.scalar ⟨0, 1⟩)) 1 1) =
      .vis (.inr (.inl (.emit (.event 0))))
        (fun _ => loopSt 6 3 (.init (.scalar ⟨0, 1⟩)) 3 0) := rfl
  have h5 : execMirConcreteFromState 17 loopAccumGood
      (loopSt 6 3 (.init (.scalar ⟨0, 1⟩)) 3 0) =
      .returned (.aggregate 0 [u32Val 6, u32Val 3])
        (initMemoryOfBody loopAccumGood) [] := rfl
  dsimp only [execMirConcreteWithCallees, execMirConcreteFromMachine]
  rw [show (40 : Nat) = 6 + 34 from rfl, execMirConcreteFromState_of_tauSteps h0]
  rw [show (34 : Nat) = 1 + 33 from rfl, execMirConcreteFromState_of_tauSteps h1a]
  rw [execMirConcreteFromState_step_obs h1b]
  rw [show (32 : Nat) = 3 + 29 from rfl, execMirConcreteFromState_of_tauSteps h1c]
  rw [show (29 : Nat) = 1 + 28 from rfl, execMirConcreteFromState_of_tauSteps h2a]
  rw [execMirConcreteFromState_step_obs h2b]
  rw [show (27 : Nat) = 3 + 24 from rfl, execMirConcreteFromState_of_tauSteps h2c]
  rw [show (24 : Nat) = 1 + 23 from rfl, execMirConcreteFromState_of_tauSteps h3a]
  rw [execMirConcreteFromState_step_obs h3b]
  rw [show (22 : Nat) = 3 + 19 from rfl, execMirConcreteFromState_of_tauSteps h3c]
  rw [show (19 : Nat) = 1 + 18 from rfl, execMirConcreteFromState_of_tauSteps h4a]
  rw [execMirConcreteFromState_step_obs h4b]
  rw [h5]
  rfl

private theorem loopAccumMutDroppedInv_exec :
    execMirConcreteWithCallees 40 loopAccumMutDroppedInv [] [u32Val 3]
      (initMemoryOfBody loopAccumGood) =
      .returned (.aggregate 0 [u32Val 3, u32Val 3])
        (initMemoryOfBody loopAccumGood) loopTrace3 := by
  have h0 : execMirConcreteTauSteps 6 loopAccumMutDroppedInv
      (.running (initMachineStateWithMemoryAndCallees loopAccumMutDroppedInv [u32Val 3]
        (initMemoryOfBody loopAccumGood) [])) =
      some (loopSt 0 0 .uninit 1 0) := rfl
  have h1a : execMirConcreteTauSteps 1 loopAccumMutDroppedInv (loopSt 0 0 .uninit 1 0) =
      some (loopSt 0 0 (.init (.scalar ⟨1, 1⟩)) 1 1) := rfl
  have h1b : stepMirState loopAccumMutDroppedInv (loopSt 0 0 (.init (.scalar ⟨1, 1⟩)) 1 1) =
      .vis (.inr (.inl (.emit (.event 1))))
        (fun _ => loopSt 0 0 (.init (.scalar ⟨1, 1⟩)) 2 0) := rfl
  have h1c : execMirConcreteTauSteps 3 loopAccumMutDroppedInv
      (loopSt 0 0 (.init (.scalar ⟨1, 1⟩)) 2 0) =
      some (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0) := rfl
  have h2a : execMirConcreteTauSteps 1 loopAccumMutDroppedInv
      (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 1) := rfl
  have h2b : stepMirState loopAccumMutDroppedInv (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 1) =
      .vis (.inr (.inl (.emit (.event 1))))
        (fun _ => loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 2 0) := rfl
  have h2c : execMirConcreteTauSteps 3 loopAccumMutDroppedInv
      (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 2 0) =
      some (loopSt 2 2 (.init (.scalar ⟨1, 1⟩)) 1 0) := rfl
  have h3a : execMirConcreteTauSteps 1 loopAccumMutDroppedInv
      (loopSt 2 2 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 2 2 (.init (.scalar ⟨1, 1⟩)) 1 1) := rfl
  have h3b : stepMirState loopAccumMutDroppedInv (loopSt 2 2 (.init (.scalar ⟨1, 1⟩)) 1 1) =
      .vis (.inr (.inl (.emit (.event 1))))
        (fun _ => loopSt 2 2 (.init (.scalar ⟨1, 1⟩)) 2 0) := rfl
  have h3c : execMirConcreteTauSteps 3 loopAccumMutDroppedInv
      (loopSt 2 2 (.init (.scalar ⟨1, 1⟩)) 2 0) =
      some (loopSt 3 3 (.init (.scalar ⟨1, 1⟩)) 1 0) := rfl
  have h4a : execMirConcreteTauSteps 1 loopAccumMutDroppedInv
      (loopSt 3 3 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 3 3 (.init (.scalar ⟨0, 1⟩)) 1 1) := rfl
  have h4b : stepMirState loopAccumMutDroppedInv (loopSt 3 3 (.init (.scalar ⟨0, 1⟩)) 1 1) =
      .vis (.inr (.inl (.emit (.event 0))))
        (fun _ => loopSt 3 3 (.init (.scalar ⟨0, 1⟩)) 3 0) := rfl
  have h5 : execMirConcreteFromState 17 loopAccumMutDroppedInv
      (loopSt 3 3 (.init (.scalar ⟨0, 1⟩)) 3 0) =
      .returned (.aggregate 0 [u32Val 3, u32Val 3])
        (initMemoryOfBody loopAccumGood) [] := rfl
  dsimp only [execMirConcreteWithCallees, execMirConcreteFromMachine]
  rw [show (40 : Nat) = 6 + 34 from rfl, execMirConcreteFromState_of_tauSteps h0]
  rw [show (34 : Nat) = 1 + 33 from rfl, execMirConcreteFromState_of_tauSteps h1a]
  rw [execMirConcreteFromState_step_obs h1b]
  rw [show (32 : Nat) = 3 + 29 from rfl, execMirConcreteFromState_of_tauSteps h1c]
  rw [show (29 : Nat) = 1 + 28 from rfl, execMirConcreteFromState_of_tauSteps h2a]
  rw [execMirConcreteFromState_step_obs h2b]
  rw [show (27 : Nat) = 3 + 24 from rfl, execMirConcreteFromState_of_tauSteps h2c]
  rw [show (24 : Nat) = 1 + 23 from rfl, execMirConcreteFromState_of_tauSteps h3a]
  rw [execMirConcreteFromState_step_obs h3b]
  rw [show (22 : Nat) = 3 + 19 from rfl, execMirConcreteFromState_of_tauSteps h3c]
  rw [show (19 : Nat) = 1 + 18 from rfl, execMirConcreteFromState_of_tauSteps h4a]
  rw [execMirConcreteFromState_step_obs h4b]
  rw [h5]
  rfl

/-- Positive `Coins` witness for `loopAccumGood` executing 3 loop iterations
through real `stepMirFn` and satisfying ALL declared clauses. -/
def loopAccumAdmitDeclared :
    ConcreteAdmitWitness loopAccumGood [] loopAccumPre
      (ConjoinClauses loopDeclaredClauses) where
  fuel := 40
  args := [u32Val 3]
  mem₀ := initMemoryOfBody loopAccumGood
  retVal := .aggregate 0 [u32Val 6, u32Val 3]
  mem₁ := initMemoryOfBody loopAccumGood
  trace := loopTrace3
  h_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
  h_root := ⟨rfl, rfl, rfl⟩
  h_pre := rfl
  h_exec := loopAccumGood_exec
  h_post := ⟨⟨u32Val 6, rfl⟩, ⟨u32Val 3, rfl⟩, True.intro⟩

/-- Test 5: `kani#5238` dropped loop-invariant regression (pure `[propext]`):
- `loopAccumGood` executes 3 real loop iterations to `(6, 3)` and satisfies
  `ConjoinClauses loopDeclaredClauses`.
- `loopAccumMutDroppedInv` executes 3 real loop iterations to `(3, 3)`:
  - **ADMITTED** by weakened `ConjoinClauses loopLoweredClauses` (`ConcreteAdmitWitness`),
  - **REFUTED** by full `ConjoinClauses loopDeclaredClauses` (`ConcreteRefuteWitness`),
  - Proves `MutantKilledBySpec`, `PostconditionDichotomy`, strict non-entailment
    between `loopLoweredClauses` and `loopDeclaredClauses`, and refutes
    `BodySatisfiesEntry` + `EnvelopeTheorem` on `v2026ConcreteExecModel`. -/
theorem test_kani5238_dropped_loop_invariant_pure :
    execMirConcreteWithCallees 40 loopAccumGood [] [u32Val 3]
      (initMemoryOfBody loopAccumGood) =
      .returned (.aggregate 0 [u32Val 6, u32Val 3])
        (initMemoryOfBody loopAccumGood) loopTrace3 ∧
    execMirConcreteWithCallees 40 loopAccumMutDroppedInv [] [u32Val 3]
      (initMemoryOfBody loopAccumGood) =
      .returned (.aggregate 0 [u32Val 3, u32Val 3])
        (initMemoryOfBody loopAccumGood) loopTrace3 ∧
    Nonempty (ConcreteAdmitWitness loopAccumMutDroppedInv [] loopAccumPre
      (ConjoinClauses loopLoweredClauses)) ∧
    Nonempty (ConcreteRefuteWitness loopAccumMutDroppedInv [] loopAccumPre
      (ConjoinClauses loopDeclaredClauses)) ∧
    MutantKilledBySpec
      (fun p : List Value × Memory => loopAccumPre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        ConjoinClauses loopDeclaredClauses p.1 p.2 q.1 q.2)
      ([u32Val 3], initMemoryOfBody loopAccumGood)
      (.aggregate 0 [u32Val 6, u32Val 3], initMemoryOfBody loopAccumGood)
      (.aggregate 0 [u32Val 3, u32Val 3], initMemoryOfBody loopAccumGood) ∧
    Anneal.SpecRealizability.PostconditionDichotomy
      (fun p : List Value × Memory => loopAccumPre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        ConjoinClauses loopDeclaredClauses p.1 p.2 q.1 q.2) ∧
    ¬ (∀ a m r m', loopAccumPre a m →
        ConjoinClauses loopLoweredClauses a m r m' →
        ConjoinClauses loopDeclaredClauses a m r m') ∧
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [loopAccumMutDroppedInv], callees := [] }
          [{ identity := "crate::loops::sum_to_n"
             sig := 1
             contract :=
               { behaviorPre := fun q => loopAccumPre q.1 q.2
                 postReturn := fun q r m =>
                   ConjoinClauses loopDeclaredClauses q.1 q.2 r m
                 effects :=
                   { terminates := true, noUnwind := true, noAbort := true } } }]
          [] [] [.forallSafety, .termination]
          [.unbridgedSemantics "v2026_06_01_concrete_mir"]) := by
  have hDroppedMem : clLoopInvTriangularSum ∈ loopDeclaredClauses :=
    List.Mem.tail _ (List.Mem.head _)
  have hLoweredOk :
      ConjoinClauses loopLoweredClauses [u32Val 3] (initMemoryOfBody loopAccumGood)
        (.aggregate 0 [u32Val 3, u32Val 3]) (initMemoryOfBody loopAccumGood) :=
    ⟨⟨u32Val 3, rfl⟩, True.intro⟩
  have hDroppedBad :
      ¬ clLoopInvTriangularSum.holds [u32Val 3] (initMemoryOfBody loopAccumGood)
          (.aggregate 0 [u32Val 3, u32Val 3]) (initMemoryOfBody loopAccumGood) := by
    rintro ⟨cnt, hEq⟩
    injection hEq with _ hFields
    injection hFields with hHead _
    exact u32Val_ne_of_beq_false (a := 3) (b := 6) rfl hHead
  let pair := kani5238_dropped_clause_admit_and_refute
    loopAccumAdmitDeclared hDroppedMem
    (bodyMut := loopAccumMutDroppedInv) (fuelMut := 40)
    (retVal' := .aggregate 0 [u32Val 3, u32Val 3])
    (mem₁' := initMemoryOfBody loopAccumGood) (trMut := loopTrace3)
    rfl rfl ⟨u32Val_valid rfl, True.intro⟩ loopAccumMutDroppedInv_exec
    hLoweredOk hDroppedBad
  have hGap := kani5238_dropped_clause_adequacy_gap
    loopAccumAdmitDeclared hDroppedMem
    (bodyMut := loopAccumMutDroppedInv) (fuelMut := 40)
    (retVal' := .aggregate 0 [u32Val 3, u32Val 3])
    (mem₁' := initMemoryOfBody loopAccumGood) (trMut := loopTrace3)
    rfl rfl ⟨u32Val_valid rfl, True.intro⟩ loopAccumMutDroppedInv_exec
    hLoweredOk hDroppedBad
  have hNotEnv :
      ¬ EnvelopeTheorem
          (mkEnvelope v2026ConcreteExecModel
            { bodies := [loopAccumMutDroppedInv], callees := [] }
            [{ identity := "crate::loops::sum_to_n"
               sig := 1
               contract :=
                 { behaviorPre := fun q => loopAccumPre q.1 q.2
                   postReturn := fun q r m =>
                     ConjoinClauses loopDeclaredClauses q.1 q.2 r m
                   effects :=
                     { terminates := true, noUnwind := true, noAbort := true } } }]
            [] [] [.forallSafety, .termination]
            [.unbridgedSemantics "v2026_06_01_concrete_mir"]) :=
    refute_singleBody_envelopeTheorem (List.Mem.head _)
      (hGap.2.2.2 { bodies := [loopAccumMutDroppedInv], callees := [] } 0
        [.unbridgedSemantics "v2026_06_01_concrete_mir"] _ rfl rfl
        (fun _ h => h) (fun _ _ _ h => h))
  exact ⟨loopAccumGood_exec, loopAccumMutDroppedInv_exec, ⟨pair.1⟩, ⟨pair.2⟩,
    hGap.1, hGap.2.1, hGap.2.2.1, hNotEnv⟩

/-- Test 6: `kani#5238` thin `StatefulClaim` refutation of the buggy looping
mutant under the full declared spec (`testQuotAllowed`). -/
theorem test_kani5238_statefulClaim_refutes_mutant :
    ¬ ({ body := loopAccumMutDroppedInv
         pre := loopAccumPre
         post := ConjoinClauses loopDeclaredClauses } : StatefulClaim).holds := by
  have hDeclBad :
      ¬ ConjoinClauses loopDeclaredClauses [u32Val 3] (initMemoryOfBody loopAccumGood)
          (.aggregate 0 [u32Val 3, u32Val 3]) (initMemoryOfBody loopAccumGood) := by
    intro hDecl
    rcases conjoinClauses_mem (List.Mem.tail _ (List.Mem.head _)) hDecl with ⟨_, hEq⟩
    injection hEq with _ hFields
    injection hFields with hHead _
    exact u32Val_ne_of_beq_false (a := 3) (b := 6) rfl hHead
  exact spec_distinguishes_mutant_refutes_statefulClaim loopAccumAdmitDeclared
    (bodyMut := loopAccumMutDroppedInv) (fuelMut := 40)
    (retVal' := .aggregate 0 [u32Val 3, u32Val 3])
    (mem₁' := initMemoryOfBody loopAccumGood) (trMut := loopTrace3)
    loopAccumMutDroppedInv_exec hDeclBad

/-! ## 3. `veil#226` Ambient-State-Ignoring WP Regression Suite -/

/-- Real stateful `V2026_06_01` `CapturedMir` body taking two `&mut u32`
references `(p, ambient)` and returning `*p` without touching `*ambient`. -/
def readRefClean : CapturedMir :=
  mkBody "crate::state::read_target" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyMutRefU32 (some "p"),
      mkDecl tyMutRefU32 (some "ambient") ]
    [ mkBb
        [ mkStmt (.assign (loc 0) (.use (.copy (derefLoc 1)))) ]
        .return_ ]

/-- Ambient-corrupting mutant (`veil#226`): overwrites `*ambient = 0` through
Tree Borrows deref write, then returns the EXACT SAME `*p = 42`. -/
def readRefCorruptAmbientMut : CapturedMir :=
  mkBody "crate::state::read_target" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyMutRefU32 (some "p"),
      mkDecl tyMutRefU32 (some "ambient") ]
    [ mkBb
        [ mkStmt (.assign (derefLoc 2) (.use (u32ConstOp 0))),
          mkStmt (.assign (loc 0) (.use (.copy (derefLoc 1)))) ]
        .return_ ]

/-- Initial caller memory with two live unique Tree Borrows tags:
- tag `1` -> `callerLocals[3]` holding `42` (`*p`),
- tag `2` -> `callerLocals[4]` holding `99` (`*ambient`, disjoint ambient state). -/
def ambientInitMem : Memory :=
  { emptyMemory with
    borrows := [
      { tag := 1, targetLocal := 3, targetProjection := [], perm := .unique,
        targetFrameDepth := 0, allocDead := false },
      { tag := 2, targetLocal := 4, targetProjection := [], perm := .unique,
        targetFrameDepth := 0, allocDead := false } ]
    nextTag := 3
    callerLocals := [
      .dead, .dead, .dead,
      .init (u32Val 42),
      .init (u32Val 99) ] }

def ambientCorruptedMem : Memory :=
  { ambientInitMem with
    callerLocals := [
      .dead, .dead, .dead,
      .init (u32Val 42),
      .init (u32Val 0) ] }

def ambientArgs : List Value :=
  [.ptr { allocId := 1, offsetBytes := 0 } 8,
   .ptr { allocId := 2, offsetBytes := 0 } 8]

def ambientPre (args : List Value) (mem : Memory) : Prop :=
  args = ambientArgs ∧ mem = ambientInitMem

/-- Weak ambient-ignoring postcondition (`veil#226` bug): checks only `retVal = 42`. -/
def ambientWeakPost (_args : List Value) (_mem₀ : Memory) (retVal : Value) (_mem₁ : Memory) : Prop :=
  retVal = u32Val 42

/-- Strong ambient-frame-aware postcondition: checks BOTH `retVal = 42` AND
that caller ambient slot `4` is preserved. -/
def ambientFramePost (_args : List Value) (mem₀ : Memory) (retVal : Value) (mem₁ : Memory) : Prop :=
  retVal = u32Val 42 ∧
  Trusted.Sequence.get? mem₁.callerLocals 4 =
    Trusted.Sequence.get? mem₀.callerLocals 4

/-- Positive `Coins` witness for `readRefClean` under the frame-aware postcondition. -/
def readRefCleanAdmitFrame :
    ConcreteAdmitWitness readRefClean [] ambientPre ambientFramePost where
  fuel := 8
  args := ambientArgs
  mem₀ := ambientInitMem
  retVal := u32Val 42
  mem₁ := ambientInitMem
  trace := []
  h_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
  h_root := ⟨rfl, rfl, rfl⟩
  h_pre := ⟨rfl, rfl⟩
  h_exec := rfl
  h_post := ⟨rfl, rfl⟩

/-- Weak spec vacuously admits BOTH `readRefClean` and `readRefCorruptAmbientMut`. -/
def readRefMutAdmitWeak :
    ConcreteAdmitWitness readRefCorruptAmbientMut [] ambientPre ambientWeakPost where
  fuel := 8
  args := ambientArgs
  mem₀ := ambientInitMem
  retVal := u32Val 42
  mem₁ := ambientCorruptedMem
  trace := []
  h_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
  h_root := ⟨rfl, rfl, rfl⟩
  h_pre := ⟨rfl, rfl⟩
  h_exec := rfl
  h_post := rfl

/-- Test 7: `veil#226` ambient-state-ignoring WP vs ambient-frame-aware spec
(pure `[propext]`):
- Both `readRefClean` and `readRefCorruptAmbientMut` return `u32Val 42` through
  real `V2026_06_01` Tree Borrows derefs (`ambientInitMem` vs `ambientCorruptedMem`).
- `ambientWeakPost` is `AmbientMemoryInsensitive`, fails return-value-fixed
  `DichotomyModuloObservation`, forbids any `AmbientFrameRefuteWitness`, and
  admits BOTH `readRefClean` and `readRefCorruptAmbientMut`.
- `ambientFramePost` admits `readRefClean`, refutes `readRefCorruptAmbientMut`,
  and establishes `ambient_frame_non_vacuity_of_mutant` (`mem₁' ≠ mem₁`,
  return-value-fixed `DichotomyModuloObservation`, `¬ AmbientMemoryInsensitive`,
  `¬ BodySatisfiesEntry`, `¬ EnvelopeTheorem`). -/
theorem test_veil226_ambient_frame_non_vacuity_pure :
    execMirConcreteWithCallees 8 readRefClean [] ambientArgs ambientInitMem =
      .returned (u32Val 42) ambientInitMem [] ∧
    execMirConcreteWithCallees 8 readRefCorruptAmbientMut [] ambientArgs ambientInitMem =
      .returned (u32Val 42) ambientCorruptedMem [] ∧
    AmbientMemoryInsensitive ambientPre ambientWeakPost ∧
    ¬ Anneal.SpecRealizability.DichotomyModuloObservation
        (fun (_ : List Value × Memory) (q : Value × Memory) => q.1)
        (fun p : List Value × Memory => ambientPre p.1 p.2)
        (fun (p : List Value × Memory) (q : Value × Memory) =>
          ambientWeakPost p.1 p.2 q.1 q.2) ∧
    (∀ _ : AmbientFrameRefuteWitness ambientPre ambientWeakPost, False) ∧
    Nonempty (ConcreteAdmitWitness readRefClean [] ambientPre ambientWeakPost) ∧
    Nonempty (ConcreteAdmitWitness readRefCorruptAmbientMut [] ambientPre ambientWeakPost) ∧
    ambientCorruptedMem ≠ ambientInitMem ∧
    Anneal.SpecRealizability.DichotomyModuloObservation
      (fun (_ : List Value × Memory) (q : Value × Memory) => q.1)
      (fun p : List Value × Memory => ambientPre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        ambientFramePost p.1 p.2 q.1 q.2) ∧
    ¬ AmbientMemoryInsensitive ambientPre ambientFramePost ∧
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [readRefCorruptAmbientMut], callees := [] }
          [{ identity := "crate::state::read_target"
             sig := 2
             contract :=
               { behaviorPre := fun q => ambientPre q.1 q.2
                 postReturn := fun q r m => ambientFramePost q.1 q.2 r m
                 effects :=
                   { terminates := true, noUnwind := true, noAbort := true } } }]
          [] [] [.forallSafety, .termination]
          [.unbridgedSemantics "v2026_06_01_concrete_mir"]) := by
  have hWeakInsens : AmbientMemoryInsensitive ambientPre ambientWeakPost :=
    fun _ _ _ _ _ _ hOk => hOk
  have hCleanWeak : ConcreteAdmitWitness readRefClean [] ambientPre ambientWeakPost :=
    readRefCleanAdmitFrame.weakenPost (fun _ _ _ _ _ h => h.1)
  have hFrameBad : ¬ ambientFramePost ambientArgs ambientInitMem (u32Val 42) ambientCorruptedMem := by
    rintro ⟨_, hSlotEq⟩
    change (some (.init (u32Val 0)) : Option LocalSlot) = some (.init (u32Val 99)) at hSlotEq
    injection hSlotEq with hSlot
    injection hSlot with hVal
    exact u32Val_ne_of_beq_false (a := 0) (b := 99) rfl hVal
  have hAmb := ambient_frame_non_vacuity_of_mutant readRefCleanAdmitFrame
    (bodyMut := readRefCorruptAmbientMut) (fuelMut := 8)
    (mem₁' := ambientCorruptedMem) (trMut := [])
    rfl rfl ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩ rfl hFrameBad
  have hNotEnv :
      ¬ EnvelopeTheorem
          (mkEnvelope v2026ConcreteExecModel
            { bodies := [readRefCorruptAmbientMut], callees := [] }
            [{ identity := "crate::state::read_target"
               sig := 2
               contract :=
                 { behaviorPre := fun q => ambientPre q.1 q.2
                   postReturn := fun q r m => ambientFramePost q.1 q.2 r m
                   effects :=
                     { terminates := true, noUnwind := true, noAbort := true } } }]
            [] [] [.forallSafety, .termination]
            [.unbridgedSemantics "v2026_06_01_concrete_mir"]) :=
    refute_singleBody_envelopeTheorem (List.Mem.head _)
      (hAmb.2.2.2 { bodies := [readRefCorruptAmbientMut], callees := [] } 0
        [.unbridgedSemantics "v2026_06_01_concrete_mir"] _ rfl rfl
        (fun _ h => h) (fun _ _ _ h => h))
  exact ⟨rfl, rfl, hWeakInsens,
    not_returnFixed_dichotomy_of_ambientMemoryInsensitive hWeakInsens,
    fun w => not_ambientFrameRefute_of_ambientInsensitive hWeakInsens w,
    ⟨hCleanWeak⟩, ⟨readRefMutAdmitWeak⟩,
    hAmb.1, hAmb.2.1, hAmb.2.2.1, hNotEnv⟩

/-- Test 8: `veil#226` thin `StatefulClaim` refutation of the ambient-corrupting
mutant (`testQuotAllowed`). -/
theorem test_veil226_statefulClaim_refutes_ambient_mutant :
    ¬ ({ body := readRefCorruptAmbientMut
         pre := ambientPre
         post := ambientFramePost } : StatefulClaim).holds := by
  have hFrameBad : ¬ ambientFramePost ambientArgs ambientInitMem (u32Val 42) ambientCorruptedMem := by
    rintro ⟨_, hSlotEq⟩
    change (some (.init (u32Val 0)) : Option LocalSlot) = some (.init (u32Val 99)) at hSlotEq
    injection hSlotEq with hSlot
    injection hSlot with hVal
    exact u32Val_ne_of_beq_false (a := 0) (b := 99) rfl hVal
  exact spec_distinguishes_mutant_refutes_statefulClaim readRefCleanAdmitFrame
    (bodyMut := readRefCorruptAmbientMut) (fuelMut := 8)
    (retVal' := u32Val 42) (mem₁' := ambientCorruptedMem) (trMut := [])
    rfl hFrameBad

/-! ## 4. `AssuranceConservation` Live Bridge Suite on `v2026ConcreteExecModel` -/

/-- Positive `Coins` witness for `addOneGoodSilent` at `x = 41 -> 42`. -/
def addOneAdmitWitness :
    ConcreteAdmitWitness addOneGoodSilent []
      (fun a m => a = [u32Val 41] ∧ m = initMemoryOfBody addOneGoodSilent)
      (fun _ m₀ r m₁ => r = u32Val 42 ∧ m₁ = m₀) where
  fuel := 8
  args := [u32Val 41]
  mem₀ := initMemoryOfBody addOneGoodSilent
  retVal := u32Val 42
  mem₁ := initMemoryOfBody addOneGoodSilent
  trace := []
  h_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
  h_root := ⟨rfl, rfl, rfl⟩
  h_pre := ⟨rfl, rfl⟩
  h_exec := rfl
  h_post := ⟨rfl, rfl⟩

/-- Stateless `ConcreteAdmitWitness.ofStateless` witness on `addOneGoodSilent`. -/
def addOneStatelessAdmitWitness :
    ConcreteAdmitWitness addOneGoodSilent []
      (fun a _ => a = [u32Val 41])
      (fun _ _ r _ => r = u32Val 42) :=
  ConcreteAdmitWitness.ofStateless 8 [u32Val 41] (u32Val 42)
    (initMemoryOfBody addOneGoodSilent) []
    rfl rfl ⟨u32Val_valid rfl, True.intro⟩ rfl rfl rfl

private def addOnePostBorrows (bs : List BorrowEntry) : List BorrowEntry :=
  disableFrameBorrows (invalidateConflictingBorrows bs 0 .none 0) 0 2

/-- Symbolic concrete execution of `addOneGoodSilent` over ALL `u32` inputs
`bits` and ALL root-entry memories `mem` (`RootEntryMemory mem`). -/
private theorem addOneGoodSilent_exec_all (bits : Nat) (mem : Memory)
    (hRoot : RootEntryMemory mem) :
    execMirConcreteWithCallees 4 addOneGoodSilent [] [u32Val bits] mem =
      .returned (u32Val (wrapScalarBits (Nat.add bits 1) (scalarModulus 4)))
        { mem with borrows := addOnePostBorrows mem.borrows } [] := by
  cases mem with
  | mk nextAllocId globals borrows nextTag callees traitImpls callStack
       activeCallee activeProtectors nextProtector callerLocals fnPtrs
       exposedAllocIds rootUnwindCeiling =>
    rcases hRoot with ⟨hAc, hCs, hAp⟩
    dsimp only at hAc hCs hAp
    subst hAc
    subst hCs
    subst hAp
    let retVal := u32Val (wrapScalarBits (Nat.add bits 1) (scalarModulus 4))
    let invBor := invalidateConflictingBorrows borrows 0 .none 0
    let midMem : Memory :=
      { nextAllocId := nextAllocId, globals := globals, borrows := invBor,
        nextTag := nextTag, callees := callees, traitImpls := traitImpls,
        callStack := [], activeCallee := none, activeProtectors := [],
        nextProtector := nextProtector, callerLocals := callerLocals,
        fnPtrs := fnPtrs, exposedAllocIds := exposedAllocIds,
        rootUnwindCeiling := rootUnwindCeiling }
    let midSt : MirExecState :=
      .running { frame := { blockIdx := 0, stmtIdx := 1,
                            locals := [.init retVal, .init (u32Val bits)] },
                 memory := midMem }
    dsimp only [execMirConcreteWithCallees, execMirConcreteFromMachine,
      addOnePostBorrows]
    rw [execMirConcreteFromState_step_tau (s₂ := midSt) rfl]
    dsimp only [midSt, midMem]
    change execMirConcreteFromState 3 addOneGoodSilent _ =
      .returned retVal
        { nextAllocId := nextAllocId, globals := globals,
          borrows := disableFrameBorrows invBor 0 2,
          nextTag := nextTag, callees := callees, traitImpls := traitImpls,
          callStack := [], activeCallee := none, activeProtectors := [],
          nextProtector := nextProtector, callerLocals := callerLocals,
          fnPtrs := fnPtrs, exposedAllocIds := exposedAllocIds,
          rootUnwindCeiling := rootUnwindCeiling } []
    generalize invBor = bs'
    cases bs' with
    | nil => rfl
    | cons _ _ => rfl

/-- Test 9: Live `AssuranceConservation` bridge on `v2026ConcreteExecModel`
over real `V2026_06_01` `CapturedMir` bodies (pure `[propext]`):
- Positive `NonVacuousEntry` on `clampAddGood`, `loopAccumGood`, `readRefClean`,
  and `addOneGoodSilent`;
- Positive `ClaimPreSatisfiable` / `ClaimRealizable` (`ofStateless`),
  `ModularClaimPreSatisfiable` / `ModularClaimRealizable`, and
  `DualPolarWitness` (`clampAddDualPolarWrongRet`);
- Positive `BodySatisfiesEntry` AND positive `EnvelopeTheorem` on
  `addOneGoodSilent` across ALL `u32` inputs with honest `.unbridged`
  disclosure and `noPinnedBoundaryRef`;
- Positive `BodyRefutesUB` on `clampAddMutUb`;
- Negative `¬ BodySatisfiesEntry` and `¬ EnvelopeTheorem` on `clampAddMutWrongRet`,
  `clampAddMutUb`, `clampAddMutPanic`, and `clampAddMutAbort`. -/
theorem test_assuranceConservation_v2026_live_bridges :
    let addOneEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::arith::add_one"
        sig := 1
        contract :=
          { behaviorPre := fun q =>
              ∃ x : Nat, x < scalarModulus 4 ∧ q.1 = [u32Val x] ∧ q.2.borrows = []
            postReturn := fun q r m =>
              (∀ x : Nat, q.1 = [u32Val x] →
                r = u32Val (wrapScalarBits (Nat.add x 1) (scalarModulus 4))) ∧
              m = q.2
            effects := { terminates := true, noUnwind := true, noAbort := true } } }
    let clampEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::arith::clamp_add"
        sig := 2
        contract :=
          { behaviorPre := fun q => clampAddPre q.1 q.2
            postReturn := fun q r m => clampAddPost q.1 q.2 r m
            effects := { terminates := true, noUnwind := true, noAbort := true } } }
    let ubRefEntry : RefutationEntry Nat (List Value × Memory) :=
      { identity := "crate::arith::clamp_add"
        sig := 2
        safetyPre := fun _ => True
        witnessPre := fun q => clampAddPre q.1 q.2 }
    let gaps : List DisclosedGap := [.unbridgedSemantics "v2026_06_01_concrete_mir"]
    NonVacuousEntry v2026ConcreteExecModel clampAddGood
      (fun q => clampAddPre q.1 q.2) ∧
    NonVacuousEntry v2026ConcreteExecModel loopAccumGood
      (fun q => loopAccumPre q.1 q.2) ∧
    NonVacuousEntry v2026ConcreteExecModel readRefClean
      (fun q => ambientPre q.1 q.2) ∧
    ClaimRealizable
      { body := addOneGoodSilent, pre := fun a => a = [u32Val 41],
        post := fun _ r => r = u32Val 42 } ∧
    Nonempty (DualPolarWitness clampAddGood clampAddMutWrongRet [] clampAddPre clampAddPost) ∧
    BodySatisfiesEntry v2026ConcreteExecModel
      { bodies := [addOneGoodSilent], callees := [] } 0 gaps
      addOneGoodSilent addOneEntry ∧
    EnvelopeTheorem
      (mkEnvelope v2026ConcreteExecModel
        { bodies := [addOneGoodSilent], callees := [] }
        [addOneEntry] [] [] [.forallSafety, .termination] gaps) ∧
    (∀ (trAny : BoundaryTransform Value Value)
       (kind : BoundaryBridgeKind ConcreteMirProgram (List Value × Memory) Value Memory)
       (_hValid : BoundaryBridgeValid noPinnedBoundaryRef v2026ConcreteExecModel trAny kind),
      kind = .unbridged) ∧
    BodyRefutesUB v2026ConcreteExecModel
      { bodies := [clampAddMutUb], callees := [] } 0 gaps
      clampAddMutUb ubRefEntry ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel
        { bodies := [clampAddMutWrongRet], callees := [] } 0 gaps
        clampAddMutWrongRet clampEntry ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel
        { bodies := [clampAddMutUb], callees := [] } 0 gaps
        clampAddMutUb clampEntry ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel
        { bodies := [clampAddMutPanic], callees := [] } 0 gaps
        clampAddMutPanic clampEntry ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel
        { bodies := [clampAddMutAbort], callees := [] } 0 gaps
        clampAddMutAbort clampEntry ∧
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [clampAddMutWrongRet], callees := [] }
          [clampEntry] [] [] [.forallSafety, .termination] gaps) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [clampAddMutUb], callees := [] }
          [clampEntry] [] [] [.forallSafety, .termination] gaps) := by
  intro addOneEntry clampEntry ubRefEntry gaps
  have hAddOneSat :
      BodySatisfiesEntry v2026ConcreteExecModel
        { bodies := [addOneGoodSilent], callees := [] } 0 gaps
        addOneGoodSilent addOneEntry := by
    refine ⟨rfl, rfl, rfl, (fun _ hg => by cases hg), ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · intro ⟨args, mem⟩ ⟨_, hLen, hArgsTy, hRoot⟩ _
      match args with
      | [] => cases hLen
      | _ :: _ :: _ => cases hLen
      | [v] =>
        rcases hArgsTy with ⟨⟨bits, _, rfl⟩, _⟩
        have hExec4 := addOneGoodSilent_exec_all bits mem hRoot
        intro ⟨fuel, fk, tr, hFault⟩
        have hEq := execMirConcreteFromState_det_across_fuel
          (body := addOneGoodSilent)
          (st := .running (initMachineStateWithMemoryAndCallees addOneGoodSilent
            [u32Val bits] mem []))
          (fuel₁ := 4) (fuel₂ := fuel)
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hExec4 hFault
        cases hEq
    · intro ⟨args, mem⟩ ⟨_, hLen, hArgsTy, hRoot⟩ ⟨_, ⟨x, _, hArgsEq, hBorNil⟩⟩
      subst hArgsEq
      have hExec4 := addOneGoodSilent_exec_all x mem hRoot
      have hMemEq :
          { mem with borrows := addOnePostBorrows mem.borrows } = mem := by
        cases mem
        dsimp only at hBorNil
        subst hBorNil
        rfl
      rw [hMemEq] at hExec4
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _ hDiv
        have hOut := hDiv 4
        dsimp only [v2026ConcreteExecModel] at hOut
        rw [hExec4] at hOut
        cases hOut
      · intro r m ⟨fuel, tr, hRet⟩
        have hEq := execMirConcreteFromState_det_across_fuel
          (body := addOneGoodSilent)
          (st := .running (initMachineStateWithMemoryAndCallees addOneGoodSilent
            [u32Val x] mem []))
          (fuel₁ := fuel) (fuel₂ := 4)
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hRet hExec4
        injection hEq with hR hM _
        subst hR
        subst hM
        refine ⟨rfl, fun x' hX => ?_, rfl⟩
        injection hX with hV _
        injection hV with hSc
        injection hSc with hBits _
        subst hBits
        rfl
      · intro m ⟨_, fuel, tr, hPan⟩
        have hEq := execMirConcreteFromState_det_across_fuel
          (body := addOneGoodSilent)
          (st := .running (initMachineStateWithMemoryAndCallees addOneGoodSilent
            [u32Val x] mem []))
          (fuel₁ := fuel) (fuel₂ := 4)
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hPan hExec4
        cases hEq
      · intro m ⟨_, fuel, tr, hAb⟩
        have hEq := execMirConcreteFromState_det_across_fuel
          (body := addOneGoodSilent)
          (st := .running (initMachineStateWithMemoryAndCallees addOneGoodSilent
            [u32Val x] mem []))
          (fuel₁ := fuel) (fuel₂ := 4)
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hAb hExec4
        cases hEq
    · exact Or.inl ⟨([u32Val 41], initMemoryOfBody addOneGoodSilent),
        ⟨rfl, rfl, ⟨u32Val_valid rfl, True.intro⟩, ⟨rfl, rfl, rfl⟩⟩,
        ⟨fun h => Bool.noConfusion h,
          ⟨41, Nat.le_of_ble_eq_true rfl, rfl, rfl⟩⟩⟩
  have hAddOneEnv :
      EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [addOneGoodSilent], callees := [] }
          [addOneEntry] [] [] [.forallSafety, .termination] gaps) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, ?_, rfl,
        (fun h => Bool.noConfusion h), ⟨rfl, List.Mem.head _⟩, ?_, ?_⟩
      · intro defId body hAt
        cases defId with
        | zero =>
          injection hAt with hEq
          subst hEq
          rfl
        | succ _ => cases hAt
      · intro cs hCs
        cases hCs with
        | head _ => exact ⟨rfl, fun _ hG => by cases hG⟩
        | tail _ hTl =>
          cases hTl with
          | head _ => exact ⟨rfl, fun _ hG => by cases hG⟩
          | tail _ hTl2 => cases hTl2
      · intro g hG
        cases hG with
        | head _ => exact List.Mem.head _
        | tail _ hTl => cases hTl
    · intro e hE
      cases hE with
      | head _ => exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hTl => cases hTl
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ hM => by cases hM), True.intro⟩
    · intro e hE
      cases hE with
      | head _ => exact ⟨0, addOneGoodSilent, rfl, hAddOneSat⟩
      | tail _ hTl => cases hTl
    · intro _ hS; cases hS
    · intro _ hR; cases hR
    · intro defId body hAt
      cases defId with
      | zero =>
        injection hAt with hEq
        subst hEq
        exact List.Mem.head _
      | succ _ => cases hAt
  have hPreOvf : clampAddPre [u32Val u32MaxBits, u32Val 1]
      (initMemoryOfBody clampAddMutUb) :=
    ⟨u32MaxBits, 1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
  have hArgsOvfTy : argsMatchCalleeParamTys clampAddMutUb [u32Val u32MaxBits, u32Val 1] :=
    ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
  have hArgsOvfTyPanic : argsMatchCalleeParamTys clampAddMutPanic [u32Val u32MaxBits, u32Val 1] :=
    ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
  have hArgsOvfTyAbort : argsMatchCalleeParamTys clampAddMutAbort [u32Val u32MaxBits, u32Val 1] :=
    ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
  have hBad43 : ¬ clampAddPost [u32Val 10, u32Val 32] (initMemoryOfBody clampAddGood)
      (u32Val 43) (initMemoryOfBody clampAddGood) :=
    fun hP => u32Val_ne_of_beq_false (a := 43) (b := 42) rfl (hP.2 10 32 rfl)
  have hUbRef :
      BodyRefutesUB v2026ConcreteExecModel
        { bodies := [clampAddMutUb], callees := [] } 0 gaps
        clampAddMutUb ubRefEntry :=
    bodyRefutesUB_of_execFault (fuel := 8) (args := [u32Val u32MaxBits, u32Val 1])
      (mem₀ := initMemoryOfBody clampAddMutUb) (fk := .ub) (tr := [])
      rfl rfl rfl rfl rfl hArgsOvfTy ⟨rfl, rfl, rfl⟩ hPreOvf rfl
  have hNotSatWrong :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel
          { bodies := [clampAddMutWrongRet], callees := [] } 0 gaps
          clampAddMutWrongRet clampEntry :=
    refute_bodySatisfiesEntry_of_execReturn (fuel := 16)
      (args := [u32Val 10, u32Val 32]) (mem₀ := initMemoryOfBody clampAddGood)
      (retVal' := u32Val 43) (mem₁' := initMemoryOfBody clampAddGood)
      (tr := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      ⟨rfl, rfl, rfl⟩ clampAddAdmitNormal.h_pre rfl hBad43
  have hNotSatUb :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel
          { bodies := [clampAddMutUb], callees := [] } 0 gaps
          clampAddMutUb clampEntry :=
    refute_bodySatisfiesEntry_of_execFault (fuel := 8)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutUb)
      (fk := .ub) (tr := [])
      rfl rfl rfl hArgsOvfTy ⟨rfl, rfl, rfl⟩ rfl
  have hNotSatPanic :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel
          { bodies := [clampAddMutPanic], callees := [] } 0 gaps
          clampAddMutPanic clampEntry :=
    refute_bodySatisfiesEntry_of_execPanic (fuel := 16)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutPanic)
      (tr := [])
      rfl rfl rfl hArgsOvfTyPanic ⟨rfl, rfl, rfl⟩ hPreOvf rfl rfl
  have hNotSatAbort :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel
          { bodies := [clampAddMutAbort], callees := [] } 0 gaps
          clampAddMutAbort clampEntry :=
    refute_bodySatisfiesEntry_of_execAbort (fuel := 16)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutAbort)
      (tr := [])
      rfl rfl rfl hArgsOvfTyAbort ⟨rfl, rfl, rfl⟩ hPreOvf rfl rfl
  have hNotEnvWrong :
      ¬ EnvelopeTheorem
          (mkEnvelope v2026ConcreteExecModel
            { bodies := [clampAddMutWrongRet], callees := [] }
            [clampEntry] [] [] [.forallSafety, .termination] gaps) :=
    spec_distinguishes_mutant_not_envelope clampAddAdmitNormal
      (bodyMut := clampAddMutWrongRet) (fuelMut := 16)
      (retVal' := u32Val 43) (mem₁' := initMemoryOfBody clampAddGood)
      (trMut := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩ rfl hBad43
      (List.Mem.head _) (fun _ h => h) (fun _ _ _ h => h)
  have hNotEnvUb :
      ¬ EnvelopeTheorem
          (mkEnvelope v2026ConcreteExecModel
            { bodies := [clampAddMutUb], callees := [] }
            [clampEntry] [] [] [.forallSafety, .termination] gaps) :=
    refute_singleBody_envelopeTheorem (List.Mem.head _) hNotSatUb
  exact ⟨no_vacuous_precondition_v2026 clampAddAdmitNormal,
    no_vacuous_precondition_v2026 loopAccumAdmitDeclared,
    no_vacuous_precondition_v2026 readRefCleanAdmitFrame,
    (no_vacuous_precondition_claim
      (c := { body := addOneGoodSilent, pre := fun a => a = [u32Val 41],
              post := fun _ r => r = u32Val 42 })
      addOneStatelessAdmitWitness).2.1,
    ⟨clampAddDualPolarWrongRet⟩,
    hAddOneSat, hAddOneEnv,
    (fun _ kind hValid => by
      cases kind with
      | unbridged => rfl
      | forwardSim _ => exact False.elim hValid.1
      | biFaultEquiv _ => exact False.elim hValid.1),
    hUbRef, hNotSatWrong, hNotSatUb, hNotSatPanic, hNotSatAbort,
    hNotEnvWrong, hNotEnvUb⟩

/-! ## 5. Self-Tested Trailing `run_cmd` Axiom, Hygiene & Transitive-Source Gate

Self-tests 11 independent detectors with exact diagnostic fragments (`Classical.choice`,
`sorryAx`, unsafe-rec companion name, sparse-cases body reference, `Quot.sound` under
`propextOnly`, `unsafe`, `opaque`/`partial`, `axiom`, unauthorized `Quot.sound`
transitive source, unauthorized `Classical.choice` transitive source, and
`Lean`-module transitive leak), then audits EVERY declaration of
`Anneal.Diag.ConcreteRefuteV2026` AND this test module, including O(V+E)
`allowOpaque := true` transitive-source isolation and exact user-theorem coverage
bijections. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let unsafeRecSuffix : String := "_" ++ "unsafe_rec"
  let sparseTag : String := "_" ++ "sparseCasesOn"
  let hasUnsafeRec (n : Name) : Bool :=
    (n.toString.splitOn unsafeRecSuffix).length > 1
  let isSparse (n : Name) : Bool :=
    (n.toString.splitOn sparseTag).length > 1
  let hasTag (n : Name) : Bool := hasUnsafeRec n || isSparse n
  let sameSet (xs ys : List Name) : Bool :=
    xs.all ys.contains && ys.all xs.contains
  let checkNoDup (label : String) (xs : List Name) : CommandElabM Unit := do
    let mut seen : List Name := []
    for x in xs do
      if seen.contains x then
        throwError "audit: duplicate {label} entry {x}"
      seen := x :: seen
  let propextOnly : List Name := [``propext]
  let constructive : List Name := [``propext, ``Quot.sound]
  let totalAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let hardForbidden : List Name :=
    [``sorryAx, ``Lean.ofReduceBool, ``Lean.trustCompiler]
  let checkAxiomList (loc : String) (allowed : List Name) (c : Name)
      (axs : List Name) : CommandElabM Unit := do
    for a in axs do
      if hardForbidden.contains a || hasTag a then
        throwError "audit: {c} in {loc} depends on forbidden axiom {a}"
      if a == ``Classical.choice && !allowed.contains ``Classical.choice then
        throwError "audit: {c} in {loc} depends on forbidden axiom Classical.choice"
      unless allowed.contains a do
        throwError "audit: {c} in {loc} uses disallowed axiom {a} (all={axs})"
  let auditConst (loc : String) (allowed : List Name) (c : Name)
      (ci : ConstantInfo) : CommandElabM (Nat × List Name) := do
    if hasTag c then
      throwError "audit: forbidden companion name {c} in {loc}"
    for u in ci.type.getUsedConstants do
      if hasTag u then throwError "audit: type of {c} in {loc} uses {u}"
    if let some v := ci.value? (allowOpaque := true) then
      for u in v.getUsedConstants do
        if hasTag u then throwError "audit: body of {c} in {loc} uses {u}"
    if ci.isUnsafe || ci.isPartial then
      throwError "audit: unsafe or partial constant {c} in {loc}"
    let kind : Nat ← match ci with
      | .axiomInfo _ => throwError "audit: forbidden axiom {c} in {loc}"
      | .opaqueInfo _ => throwError "audit: forbidden opaque {c} in {loc}"
      | .quotInfo _ => throwError "audit: forbidden quot {c} in {loc}"
      | .thmInfo _ => pure 1
      | .defnInfo _ => pure 2
      | _ => pure 0
    let axs := (← liftCoreM <| Lean.collectAxioms c).toList
    checkAxiomList loc allowed c axs
    return (kind, axs)
  -- Transitive-source BFS (`allowOpaque := true`) verifying that `target` is
  -- unreachable from `roots` once every constant in `stops` is pruned.
  let findSourceLeak (roots : Array Name) (stops : NameSet) (target : Name) :
      Option Name := Id.run do
    let mut vis : NameSet := {}
    let mut q : Array Name := roots
    let mut i : Nat := 0
    while i < q.size do
      let cur := q[i]!
      i := i + 1
      if vis.contains cur || stops.contains cur then continue
      if cur == target then return some cur
      vis := vis.insert cur
      if let some ci := env.find? cur then
        let deps := ci.type.getUsedConstants ++
          match ci.value? (allowOpaque := true) with
          | some v => v.getUsedConstants
          | none => #[]
        for d in deps do
          if !vis.contains d && !stops.contains d then q := q.push d
    return none
  let checkTransitiveSource (loc label : String) (roots : Array Name)
      (stops : NameSet) (target : Name) : CommandElabM Unit := do
    if let some _ := findSourceLeak roots stops target then
      throwError "audit: unauthorized {label} source in {loc}"
  let checkNoLeanModule (loc : String) (roots : Array Name) :
      CommandElabM (Nat × List Name) := do
    let mut vis : NameSet := {}
    let mut q : Array Name := roots
    let mut i : Nat := 0
    let mut transUnsafe : List Name := []
    while i < q.size do
      let cur := q[i]!
      i := i + 1
      if vis.contains cur then continue
      vis := vis.insert cur
      if hasUnsafeRec cur then transUnsafe := cur :: transUnsafe
      if let some midx := env.getModuleIdxFor? cur then
        let mname := env.header.moduleNames[midx.toNat]!
        if mname.getRoot == `Lean then
          throwError "audit: Lean-module dependency {cur} (from {mname}) in {loc}"
        if cur.getRoot == `Lean &&
            mname != `Init.Core && mname != `Init.Internal.Order.Basic then
          throwError "audit: non-Init Lean-prefixed dependency {cur} (from {mname}) in {loc}"
      if let some ci := env.find? cur then
        let deps := ci.type.getUsedConstants ++
          match ci.value? (allowOpaque := true) with
          | some v => v.getUsedConstants
          | none => #[]
        for d in deps do
          if !vis.contains d then q := q.push d
    return (vis.size, transUnsafe)
  -- Pinned `Trusted.*` transitive stops:
  -- - `Quot.sound` only from `CoInd.cofix` (+ `CoInd.fold` strictly for
  --   `ModularClaim`'s `handleMirExternalCalls`) and `ITree.Diverges`.
  -- - `Classical.choice` strictly from `ITree.Diverges`.
  let qStopsAll : NameSet := NameSet.empty
    |>.insert ``Trusted.CoInd.CoInd.cofix
    |>.insert ``Trusted.CoInd.CoInd.fold
    |>.insert ``Trusted.ITree.Diverges
  let qStopsNoFold : NameSet := NameSet.empty
    |>.insert ``Trusted.CoInd.CoInd.cofix
    |>.insert ``Trusted.ITree.Diverges
  let cStopsAll : NameSet := NameSet.empty
    |>.insert ``Trusted.ITree.Diverges
  -- Self-test harness: every detector must throw the EXACT diagnostic fragment.
  let expectThrow (label expectedFrag : String) (act : CommandElabM Unit) :
      CommandElabM Unit := do
    let matched ← try
        act
        pure (some "did not throw")
      catch e =>
        let msg ← e.toMessageData.toString
        if (msg.splitOn expectedFrag).length > 1 then
          pure none
        else
          pure (some s!"wrong error: {msg}")
    if let some err := matched then
      throwError "audit self-test: {label} detector failed ({err})"
  let selfTestConst (label expectedFrag : String) (allowed : List Name)
      (c : Name) : CommandElabM Unit := do
    let some ci := env.find? c
      | throwError "audit self-test: sample {c} ({label}) is missing"
    expectThrow label expectedFrag do
      let _ ← auditConst "self-test" allowed c ci
      pure ()
  -- 11 detector self-tests:
  selfTestConst "Classical.choice" "depends on forbidden axiom Classical.choice"
    constructive ``Classical.em
  expectThrow "sorryAx" "depends on forbidden axiom sorryAx"
    (checkAxiomList "self-test" totalAllowed `syntheticSorry [``sorryAx])
  selfTestConst "unsafe_rec companion" "forbidden companion name" constructive
    (Name.str ``Trusted.Rustc.V2026_06_01.MirSemantics.findExactFieldLayoutUnionInList
      unsafeRecSuffix)
  selfTestConst "sparse-cases reference" sparseTag constructive
    ``Anneal.Hybrid.OracleGrade.licenses.match_1
  selfTestConst "Quot.sound under propextOnly" "uses disallowed axiom Quot.sound"
    propextOnly ``Anneal.Diag.ConcreteRefuteV2026.approxCoalgebra_cofix
  selfTestConst "unsafe declaration" "unsafe or partial constant" constructive
    ``unsafeCast
  selfTestConst "opaque/partial declaration" "forbidden opaque" constructive
    ``Lean.Elab.Command.elabCommand
  selfTestConst "axiom declaration" "forbidden axiom" constructive ``propext
  expectThrow "unauthorized Quot.sound source" "unauthorized Quot.sound source"
    (checkTransitiveSource "self-test" "Quot.sound"
      #[``Trusted.CoInd.CoInd.unfold_cofix] qStopsAll ``Quot.sound)
  expectThrow "unauthorized Classical.choice source" "unauthorized Classical.choice source"
    (checkTransitiveSource "self-test" "Classical.choice"
      #[``Classical.em] cStopsAll ``Classical.choice)
  expectThrow "Lean-module dependency" "Lean-module dependency" do
    let _ ← checkNoLeanModule "self-test" #[``Lean.Elab.Command.elabCommand]
    pure ()
  -- Exact allowlists for `Anneal.Diag.ConcreteRefuteV2026`:
  let mirTreeQuotAllowed : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.elim_cofix_unfold,
      ``Anneal.Diag.ConcreteRefuteV2026.approxCoalgebra_cofix,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_reachesRet,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_reachesPanic,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_reachesAbort,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_reachesFault,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_not_treeSafe,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_reachesExternalCall,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_treeSafe_of_returned,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_productive_of_returned,
      ``Anneal.Diag.ConcreteRefuteV2026.reachesRet_unique_of_execMirConcrete,
      ``Anneal.Diag.ConcreteRefuteV2026.reachesRet_unique_of_execMirConcrete_panic,
      ``Anneal.Diag.ConcreteRefuteV2026.reachesRet_unique_of_execMirConcrete_abort,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_mirCallTree_reachesRet,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_mirStatefulTreeWithCallees_reachesRet,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_claim_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_claim_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_statefulClaim_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_statefulClaim_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_verificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_statefulVerificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularVerificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.interp_reachesRet_of_tauStar_ret,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularClaim_of_silentExecReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant_refutes_statefulClaim ]
  let totalClaimClassicalAllowed : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.refute_totalClaim_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_totalClaim_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_totalClaim_of_execPanic,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_totalClaim_of_execAbort,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_totalVerificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant_refutes_totalClaim ]
  let modularFoldOnly : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.refute_modularClaim_of_silentExecReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularVerificationResult_of_not_holds ]
  checkNoDup "mirTreeQuotAllowed" mirTreeQuotAllowed
  checkNoDup "totalClaimClassicalAllowed" totalClaimClassicalAllowed
  -- Exact user-theorem coverage pins for `Anneal.Diag.ConcreteRefuteV2026`:
  let theoryZeroPublicPins : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.initMachineStateWithCallees_eq_withMemory,
      ``Anneal.Diag.ConcreteRefuteV2026.ApproxEq.refl,
      ``Anneal.Diag.ConcreteRefuteV2026.ApproxEq.symm,
      ``Anneal.Diag.ConcreteRefuteV2026.ApproxEq.trans,
      ``Anneal.Diag.ConcreteRefuteV2026.observe_ret_of_approxEq,
      ``Anneal.Diag.ConcreteRefuteV2026.observe_tau_of_approxEq,
      ``Anneal.Diag.ConcreteRefuteV2026.observe_vis_of_approxEq,
      ``Anneal.Diag.ConcreteRefuteV2026.tauStar_of_approxEq,
      ``Anneal.Diag.ConcreteRefuteV2026.reaches_of_approxEq,
      ``Anneal.Diag.ConcreteRefuteV2026.reachesRet_of_approxEq,
      ``Anneal.Diag.ConcreteRefuteV2026.faultNow_of_approxEq,
      ``Anneal.Diag.ConcreteRefuteV2026.treeSafe_of_approxEq,
      ``Anneal.Diag.ConcreteRefuteV2026.preInhabited_of_witness,
      ``Anneal.Diag.ConcreteRefuteV2026.preInhabited_iff_nonVacuousPre,
      ``Anneal.Diag.ConcreteRefuteV2026.statefulPreInhabited_of_witness,
      ``Anneal.Diag.ConcreteRefuteV2026.statefulPreInhabited_iff_nonVacuousStatefulPre,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_allCrateItemsHold_head,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_allCrateItemsHold_tail,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_crateClaim_of_empty,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_crateVerificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.not_returnFixed_dichotomy_of_ambientMemoryInsensitive,
      ``Anneal.Diag.ConcreteRefuteV2026.ambient_frame_non_vacuity,
      ``Anneal.Diag.ConcreteRefuteV2026.conjoinClauses_mem,
      ``Anneal.Diag.ConcreteRefuteV2026.conjoinClauses_subset,
      ``Anneal.Diag.ConcreteRefuteV2026.not_ambientFrameRefute_of_ambientInsensitive,
      ``Anneal.Diag.ConcreteRefuteV2026.vacuity_deadPrecondition_sound,
      ``Anneal.Diag.ConcreteRefuteV2026.vacuity_trivialPostcondition_sound ]
  let theoryPropextPublicPins : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteStatelessWithCallees_eq_withCallees,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_zero,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_step_tau,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_step_obs,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_of_tauSteps,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_fuel_mono,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_det_across_fuel,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_sound,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesRet,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesPanic,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesAbort,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesFault,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesExternalCall,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesRet_unique,
      ``Anneal.Diag.ConcreteRefuteV2026.forall_get?_of_allItemsAt,
      ``Anneal.Diag.ConcreteRefuteV2026.forall_get?_of_allBodiesAt,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_allCrateItemsHold_of_get?,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_crateClaim_of_not_item,
      ``Anneal.Diag.ConcreteRefuteV2026.bodyRefutesUB_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execPanic,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execAbort,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_envelopeTheorem_of_no_bodySatisfiesEntry,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_singleBody_envelopeTheorem,
      ``Anneal.Diag.ConcreteRefuteV2026.no_vacuous_precondition,
      ``Anneal.Diag.ConcreteRefuteV2026.no_vacuous_precondition_statefulClaim,
      ``Anneal.Diag.ConcreteRefuteV2026.no_vacuous_precondition_totalClaim,
      ``Anneal.Diag.ConcreteRefuteV2026.no_vacuous_precondition_modularClaim,
      ``Anneal.Diag.ConcreteRefuteV2026.no_vacuous_precondition_claim,
      ``Anneal.Diag.ConcreteRefuteV2026.no_vacuous_precondition_entry,
      ``Anneal.Diag.ConcreteRefuteV2026.no_vacuous_precondition_v2026,
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant,
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant_returnDichotomy,
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant_not_envelope,
      ``Anneal.Diag.ConcreteRefuteV2026.ambient_frame_non_vacuity_of_mutant,
      ``Anneal.Diag.ConcreteRefuteV2026.kani5238_dropped_clause_adequacy_gap,
      ``Anneal.Diag.ConcreteRefuteV2026.not_concreteAdmitWitness_of_unsat_pre,
      ``Anneal.Diag.ConcreteRefuteV2026.not_concreteAdmitWitness_of_unsat_post,
      ``Anneal.Diag.ConcreteRefuteV2026.not_execReturn_refute_of_trivial_post ]
  let theoryAllPublicPins :=
    theoryZeroPublicPins ++ theoryPropextPublicPins ++
    mirTreeQuotAllowed ++ totalClaimClassicalAllowed
  checkNoDup "theoryAllPublicPins" theoryAllPublicPins
  -- Audit EVERY constant of `Anneal.Diag.ConcreteRefuteV2026`:
  let some modIdx := env.getModuleIdx? `Anneal.Diag.ConcreteRefuteV2026
    | throwError "audit: Anneal.Diag.ConcreteRefuteV2026 is not imported"
  let theoryConsts := env.header.moduleData[modIdx.toNat]!.constNames
  let mut tThm : Nat := 0
  let mut tDef : Nat := 0
  let mut tAux : Nat := 0
  let mut tQuotActual : List Name := []
  let mut tClassActual : List Name := []
  let mut tPubUserPinned : Nat := 0
  let mut tPrivZero : Nat := 0
  let mut theoryNoFoldRoots : Array Name := #[]
  for c in theoryConsts do
    if env.contains (Name.str c unsafeRecSuffix) then
      throwError "audit: ConcreteRefuteV2026 constant {c} has unsafe_rec companion"
    let some ci := env.find? c
      | throwError "audit: {c} not found in environment"
    let allowed :=
      if totalClaimClassicalAllowed.contains c then totalAllowed
      else if mirTreeQuotAllowed.contains c then constructive
      else propextOnly
    let (kind, axs) ← auditConst "Anneal.Diag.ConcreteRefuteV2026" allowed c ci
    unless modularFoldOnly.contains c do
      theoryNoFoldRoots := theoryNoFoldRoots.push c
    if axs.contains ``Classical.choice then
      tClassActual := c :: tClassActual
    else if axs.contains ``Quot.sound then
      tQuotActual := c :: tQuotActual
    if kind == 1 then
      tThm := tThm + 1
      let userName : Name := (Lean.privateToUserName? c).getD c
      let isUserThm : Bool :=
        match userName with
        | .str p s =>
          let parentIsConst : Bool := env.contains p || env.contains (Lean.mkPrivateName env p)
          let isGenSuffix : Bool :=
            s == "eq_def" || s.startsWith "eq_" || s == "inj" || s == "injEq" ||
            s == "sizeOf_spec" || s.startsWith "_"
          !(parentIsConst && isGenSuffix) && !s.startsWith "_" && !env.isProjectionFn c
        | _ => false
      if isUserThm then
        if isPrivateName c then
          unless axs.isEmpty do
            throwError "audit: private ConcreteRefuteV2026 theorem {c} uses axioms {axs} (expected [])"
          tPrivZero := tPrivZero + 1
        else
          unless theoryAllPublicPins.contains c do
            throwError "audit: public ConcreteRefuteV2026 theorem {c} missing from pin table"
          if theoryZeroPublicPins.contains c then
            unless axs.isEmpty do
              throwError "audit: {c} expected [] axioms, got {axs}"
          else if theoryPropextPublicPins.contains c then
            unless sameSet axs propextOnly do
              throwError "audit: {c} expected [propext], got {axs}"
          tPubUserPinned := tPubUserPinned + 1
    else if kind == 2 then tDef := tDef + 1
    else tAux := tAux + 1
  for q in mirTreeQuotAllowed do
    unless tQuotActual.contains q do
      throwError "audit: stale mirTreeQuotAllowed entry {q}"
  for cl in totalClaimClassicalAllowed do
    unless tClassActual.contains cl do
      throwError "audit: stale totalClaimClassicalAllowed entry {cl}"
  if tPubUserPinned != theoryAllPublicPins.length then
    throwError "audit: ConcreteRefuteV2026 public theorem pin drift: {tPubUserPinned} != {theoryAllPublicPins.length}"
  if tThm != 182 || tDef != 176 || tAux != 30 || tPrivZero != 20 then
    throwError "audit: ConcreteRefuteV2026 count drift: thms={tThm}, defs={tDef}, aux={tAux}, privZero={tPrivZero}"
  -- Transitive audits over `Anneal.Diag.ConcreteRefuteV2026`:
  let (theoryVisited, transUnsafe) ← checkNoLeanModule "Anneal.Diag.ConcreteRefuteV2026" theoryConsts
  unless transUnsafe.isEmpty do
    throwError "audit: ConcreteRefuteV2026 transitive unsafe_rec leak: {transUnsafe}"
  checkTransitiveSource "Anneal.Diag.ConcreteRefuteV2026" "Quot.sound"
    theoryConsts qStopsAll ``Quot.sound
  checkTransitiveSource "Anneal.Diag.ConcreteRefuteV2026 (non-ModularClaim)" "Quot.sound"
    theoryNoFoldRoots qStopsNoFold ``Quot.sound
  checkTransitiveSource "Anneal.Diag.ConcreteRefuteV2026" "Classical.choice"
    theoryConsts cStopsAll ``Classical.choice
  -- Audit EVERY constant of this test module (`env.constants.map₂`):
  let testQuotAllowed : List Name :=
    [ ``test_clampAdd_claims_and_extCall_bridges,
      ``test_kani5238_statefulClaim_refutes_mutant,
      ``test_veil226_statefulClaim_refutes_ambient_mutant ]
  let testClassicalAllowed : List Name :=
    [ ``test_clampAdd_totalClaim_and_crateClaim_refutations ]
  let testZeroPins : List Name :=
    [ ``str_nonEmpty_of_beq_false ]
  let testPropextPins : List Name :=
    [ ``u32Val_ne_of_beq_false,
      ``u32Val_valid,
      ``mutRefU32_valid,
      ``test_clampAdd_dualPolar_pure,
      ``test_crateClaim_pure_and_vacuous_negative_controls,
      ``loopAccumGood_exec,
      ``loopAccumMutDroppedInv_exec,
      ``test_kani5238_dropped_loop_invariant_pure,
      ``test_veil226_ambient_frame_non_vacuity_pure,
      ``addOneGoodSilent_exec_all,
      ``test_assuranceConservation_v2026_live_bridges ]
  let testAllPins :=
    testZeroPins ++ testPropextPins ++ testQuotAllowed ++ testClassicalAllowed
  checkNoDup "testAllPins" testAllPins
  let mut testThms : Nat := 0
  let mut testDefs : Nat := 0
  let mut testAux : Nat := 0
  let mut testQuotActual : List Name := []
  let mut testClassActual : List Name := []
  let mut testUserPinned : Nat := 0
  let mut testRoots : Array Name := #[]
  let mut testNoFoldRoots : Array Name := #[]
  for (c, ci) in env.constants.map₂.toList do
    testRoots := testRoots.push c
    unless c == ``test_clampAdd_claims_and_extCall_bridges do
      testNoFoldRoots := testNoFoldRoots.push c
    if env.contains (Name.str c unsafeRecSuffix) then
      throwError "audit: test constant {c} has unsafe_rec companion"
    let allowed :=
      if testClassicalAllowed.contains c then totalAllowed
      else if testQuotAllowed.contains c then constructive
      else propextOnly
    let (kind, axs) ← auditConst "ConcreteRefuteAndSpecAdequacyTests" allowed c ci
    if axs.contains ``Classical.choice then
      testClassActual := c :: testClassActual
    else if axs.contains ``Quot.sound then
      testQuotActual := c :: testQuotActual
    if kind == 1 then
      testThms := testThms + 1
      let userName : Name := (Lean.privateToUserName? c).getD c
      let isUserThm : Bool :=
        match userName with
        | .str p s =>
          let parentIsConst : Bool := env.contains p || env.contains (Lean.mkPrivateName env p)
          let isGenSuffix : Bool :=
            s == "eq_def" || s.startsWith "eq_" || s == "inj" || s == "injEq" ||
            s == "sizeOf_spec" || s.startsWith "_"
          !(parentIsConst && isGenSuffix) && !s.startsWith "_" && !env.isProjectionFn c
        | _ => false
      if isUserThm then
        unless testAllPins.contains c do
          throwError "audit: test user theorem {c} missing from pin table (axs={axs})"
        if testZeroPins.contains c then
          unless axs.isEmpty do
            throwError "audit: test {c} expected [] axioms, got {axs}"
        else if testPropextPins.contains c then
          unless sameSet axs propextOnly do
            throwError "audit: test {c} expected [propext], got {axs}"
        else if testQuotAllowed.contains c then
          unless sameSet axs constructive do
            throwError "audit: test {c} expected [propext, Quot.sound], got {axs}"
        else if testClassicalAllowed.contains c then
          unless sameSet axs totalAllowed do
            throwError "audit: test {c} expected [propext, Classical.choice, Quot.sound], got {axs}"
        testUserPinned := testUserPinned + 1
    else if kind == 2 then testDefs := testDefs + 1
    else testAux := testAux + 1
  for q in testQuotAllowed do
    unless testQuotActual.contains q do
      throwError "audit: stale testQuotAllowed entry {q}"
  for cl in testClassicalAllowed do
    unless testClassActual.contains cl do
      throwError "audit: stale testClassicalAllowed entry {cl}"
  if testUserPinned != testAllPins.length then
    throwError "audit: test user theorem pin drift: {testUserPinned} != {testAllPins.length}"
  if testThms != 59 || testDefs != 68 || testAux != 0 then
    throwError "audit: test count drift: thms={testThms}, defs={testDefs}, aux={testAux}"
  checkTransitiveSource "ConcreteRefuteAndSpecAdequacyTests" "Quot.sound"
    testRoots qStopsAll ``Quot.sound
  checkTransitiveSource "ConcreteRefuteAndSpecAdequacyTests (non-ModularClaim)" "Quot.sound"
    testNoFoldRoots qStopsNoFold ``Quot.sound
  checkTransitiveSource "ConcreteRefuteAndSpecAdequacyTests" "Classical.choice"
    testRoots cStopsAll ``Classical.choice
  logInfo m!"CONCRETE REFUTE V2026 AXIOM & HYGIENE GATE PASSED: selfTests=11, ConcreteRefuteV2026(thms={tThm}, defs={tDef}, aux={tAux}, pubPinned={tPubUserPinned}, privZero={tPrivZero}, mirTreeQuot={mirTreeQuotAllowed.length}, totalClass={totalClaimClassicalAllowed.length}, transitiveVisited={theoryVisited}, transUnsafeRec=0, leanModLeaks=0, qSourceLeaks=0, cSourceLeaks=0), Tests(thms={testThms}, defs={testDefs}, aux={testAux}, userPinned={testUserPinned}, testQuot={testQuotAllowed.length}, testClass={testClassicalAllowed.length}, qSourceLeaks=0, cSourceLeaks=0)"

end Anneal.Mir.ConcreteRefuteAndSpecAdequacyTests
