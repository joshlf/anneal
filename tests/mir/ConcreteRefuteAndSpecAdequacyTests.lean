-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Replay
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
5. **Adversarial Vacuity, Realism, `unsafe fn`, Divergence, Interprocedural & Adequacy Regressions**:
   - Fail-closed `v2026ConcreteExecModel` / `v2026ConcreteExecModelWithUnsafe`:
     rejects malformed `prog.callees`, duplicate or split-brain `defPath`s
     across `prog.bodies ++ prog.callees`, unresolved external calls,
     `FailureKind.unsupported` semantic gaps, missing bodies, fabricated
     unwind/abort memories, cross-body `unsafe fn` laundering (via per-item
     `unsafeFnClassificationGapFor body.defPath`), and caller misuse outside
     `unsafe fn` `safetyPre`, with full `WithUnsafe` refutation parity.
   - `RootEntryMemory` / `RootEntryMemoryFor`: rejects undeclared callee tables,
     `rootUnwindCeiling = false` (blocking fake UB on safe panics), smuggled
     `traitImpls`/`fnPtrs`, colliding `borrows`/`nextTag`, borrows of root
     locals, and colliding `globals`/`nextAllocId`.
   - `DualPolarWitness.PostAdequate` / `.MutantBacked` / `.StronglyPostAdequate`
     / `.Realistic` (including `.execDiverge`): closes the `.ambientFrame`
     ill-formed-body / same-body / input-mismatch bypass and guarantees
     `bodyMut.wellFormed = true ∧ bodyMut ≠ bodyGood`.
   - `veil#226`: `AmbientFrameExactOn` and `AmbientFrameNonVacuousExactOn` kill
     weakened slot-only frame predicates AND reject vacuous `pre := False`,
     `post := False`, constant `obs`, and return-value-blind frame specs.
   - `kani#5238`: `LoopInvNonVacuouslyMaintained`, `LoopHeadVisited`,
     `LoopHeadVisitedTwice`, and `ConjoinLoopInvs` reject vacuous `inv := False`
     on UB/external-call/dead-head/diverging bodies while certifying
     multi-clause dropped loop-head invariants.
   - Out-of-fuel vs genuine divergence & 3-tier termination hierarchy:
     distinguishes insufficient fuel from kernel-checked lassos
     (`ConcreteDivergeWitness`, `ConcreteSilentDivergeWitness`), proves vacuous
     `StatefulClaim` admission (`post := False`) on any diverging loop,
     separates observable-event `Productive` loops (`loopAccumMutStuck`) from
     silent `.tau`-cycle loops (`loopSilentSpin`), and refutes `TotalClaim`
     (`¬ Productive`, zero `Classical.choice` in proof) and
     `v2026ConcreteExecModelWithUnsafe` (`effects.terminates = true`).
   - Interprocedural linked callee execution (`callees ≠ []`): exercises real
     `TerminatorKind.call` frame push/pop, root-frame `isLoopHead` isolation
     from callee blocks, split-brain callee-spoofing rejection, and
     callee-mutant `EnvelopeTheorem` refutation.
   - Counterexample realism & memory hygiene: proves tampered immutable statics,
     corrupted mutable-static metadata (flipped `mutability`, truncated `bytes`,
     altered `align`), tampered/missing linked-callee statics, phantom future
     borrow protectors colliding with `RetagKind.fnEntry`, cyclic/future
     `parentTag` (enforcing strict creation-order DAG `0 < p < b.tag`), zero
     `nextTag`/`nextProtector`, and fabricated `exposedAllocIds` are all
     rejected, while legitimate mutable-static byte updates, historical
     returned-call protectors (`0 < p < nextProtector`), legitimately exposed
     global `allocId = 0`, self-recursive crates, and mutually-linked multi-body
     crates (`linkCrateBodies := true`) are admitted; plus general `ModularClaim`
     refutation on branching (`MirObsE`) and faulting bodies.
6. **Self-Tested Trailing `run_cmd` Axiom, Hygiene & Transitive-Source Gate**:
   - Kernel-replays every constant of BOTH modules in a fresh environment built
     from each module's own imports (`Lean.Kernel.Environment.replay`), verifying
     zero shadowed base constants, zero dropped entries, and post-replay
     presence in the returned `Kernel.Environment`, so a declaration admitted
     under `set_option debug.skipKernelTC true` cannot pass.
   - Rejects ANY command or same-line statement placed after this trailing gate
     (source-position check: the gate summary marker occurs exactly once on an
     uncommented line with nothing after its closing quote and only the closing
     `end` following it), so no declaration or `; liftCoreM <| addDecl ...` can
     escape the audit.
   - Self-tests 27 independent detectors (including real `withoutModifyingEnv`
     + `addDecl` + `auditConst` probes for `sorryAx`, `Lean.ofReduceNat`,
     `Lean.ofReduceBool`, `Lean.trustCompiler`, real `V2026_08_01`
     `checkNoLeanModule` probe, strict zero-`Lean.*` non-`injEq` probe,
     `replayConstMapInto` ill-typed and shadowed-base probes, trailing-gate
     same-line / after-gate / commented-marker / duplicate-marker probes, and
     strict AST-type-checked `isGeneratedThmIn` rejecting both `: True` and
     `clampAddGood.eq_1 : clampAddGood = clampAddGood` spoofs) with exact
     diagnostic fragments.
   - Audits every constant of `Anneal.Diag.ConcreteRefuteV2026` and this test
     module (including `Diverges`-pruned `Lean.Order.*` checks on BOTH modules),
     for counts, axioms, pinned `Trusted.*`-inheritance allowlists, zero
     `._unsafe_rec`, zero `_sparseCasesOn`, zero `Lean`-module constants,
     transitive axiom-source isolation (`allowOpaque := true`), and exact
     theorem coverage bijections.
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

private theorem ble_eq_false_of_lt {a b : Nat} (h : a < b) :
    Nat.ble b a = false := by
  cases hBle : Nat.ble b a with
  | false => rfl
  | true =>
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hBle) h)

private theorem wrapScalarBits_lt {val modulus : Nat} (hPos : 0 < modulus) :
    wrapScalarBits val modulus < modulus := by
  dsimp only [wrapScalarBits]
  cases hBle : Nat.ble modulus val with
  | true => exact Nat.mod_lt val hPos
  | false => exact Nat.lt_of_not_ge (fun hGe => by
      have hT : Nat.ble modulus val = true := Nat.ble_eq_true_of_le hGe
      rw [hBle] at hT
      cases hT)

private theorem rootMem_empty : RootEntryMemory emptyMemory :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, True.intro⟩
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
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, True.intro⟩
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
      rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryForProgram_nil (rootEntryMemoryFor_initMemoryOfBody (body := clampAddMutWrongRet) rfl True.intro))
      clampAddAdmitNormal.h_pre rfl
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
    rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
    (rootEntryMemoryFor_initMemoryOfBody (body := clampAddMutWrongRet) rfl True.intro)
    rfl hBad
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
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, True.intro⟩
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
  have hLoweredSub : ∀ cl, cl ∈ loopLoweredClauses → cl ∈ loopDeclaredClauses := by
    intro cl hCl
    cases hCl with
    | head _ => exact List.Mem.head _
    | tail _ hTl => cases hTl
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
    loopAccumAdmitDeclared hDroppedMem hLoweredSub
    (bodyMut := loopAccumMutDroppedInv) (fuelMut := 40)
    (retVal' := .aggregate 0 [u32Val 3, u32Val 3])
    (mem₁' := initMemoryOfBody loopAccumGood) (trMut := loopTrace3)
    rfl rfl ⟨u32Val_valid rfl, True.intro⟩
    (rootEntryMemoryFor_initMemoryOfBody (body := loopAccumMutDroppedInv) rfl True.intro)
    loopAccumMutDroppedInv_exec hLoweredOk hDroppedBad
  have hGap := kani5238_dropped_clause_adequacy_gap
    loopAccumAdmitDeclared hDroppedMem hLoweredSub
    (bodyMut := loopAccumMutDroppedInv) (fuelMut := 40)
    (retVal' := .aggregate 0 [u32Val 3, u32Val 3])
    (mem₁' := initMemoryOfBody loopAccumGood) (trMut := loopTrace3)
    rfl rfl ⟨u32Val_valid rfl, True.intro⟩
    (rootEntryMemoryFor_initMemoryOfBody (body := loopAccumMutDroppedInv) rfl True.intro)
    loopAccumMutDroppedInv_exec hLoweredOk hDroppedBad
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
      (hGap.2.2.2.2.2.2.2 { bodies := [loopAccumMutDroppedInv], callees := [] } 0
        [.unbridgedSemantics "v2026_06_01_concrete_mir"] _ rfl rfl
        (fun _ h => h) (fun _ _ _ h => h))
  exact ⟨loopAccumGood_exec, loopAccumMutDroppedInv_exec, ⟨pair.2.1⟩, ⟨pair.2.2⟩,
    hGap.1, hGap.2.1, hGap.2.2.2.1, hNotEnv⟩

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
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
  h_root := ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩, True.intro⟩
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
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
  h_root := ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩, True.intro⟩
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
    rfl rfl ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩ rfl hFrameBad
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
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, True.intro⟩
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
    rfl rfl rfl rfl ⟨u32Val_valid rfl, True.intro⟩ rfl rfl rfl True.intro True.intro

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
    rcases hRoot with ⟨hAc, hCs, hAp, _⟩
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
        have hExec4 := addOneGoodSilent_exec_all bits mem hRoot.1
        refine ⟨?_, ?_⟩
        · intro ⟨fuel, fk, tr, hFault⟩
          have hEq := execMirConcreteWithCallees_det
            (fun h => ConcreteOutcome.noConfusion h)
            (fun h => ConcreteOutcome.noConfusion h)
            hExec4 hFault
          cases hEq
        · intro ⟨fuel, req, tr, hExt⟩
          have hEq := execMirConcreteWithCallees_det
            (fun h => ConcreteOutcome.noConfusion h)
            (fun h => ConcreteOutcome.noConfusion h)
            hExec4 hExt
          cases hEq
    · intro ⟨args, mem⟩ ⟨_, hLen, hArgsTy, hRoot⟩ ⟨_, ⟨x, _, hArgsEq, hBorNil⟩⟩
      subst hArgsEq
      have hExec4 := addOneGoodSilent_exec_all x mem hRoot.1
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
        dsimp only [v2026ConcreteExecModel, v2026ConcreteExecModelWithUnsafe] at hOut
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
        refine ⟨⟨⟨wrapScalarBits (Nat.add x 1) (scalarModulus 4),
            wrapScalarBits_lt (Nat.zero_lt_succ _), rfl⟩, rfl⟩, fun x' hX => ?_, rfl⟩
        injection hX with hV _
        injection hV with hSc
        injection hSc with hBits _
        subst hBits
        rfl
      · intro m ⟨fuel, tr, hPan⟩
        have hEq := execMirConcreteFromState_det_across_fuel
          (body := addOneGoodSilent)
          (st := .running (initMachineStateWithMemoryAndCallees addOneGoodSilent
            [u32Val x] mem []))
          (fuel₁ := fuel) (fuel₂ := 4)
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hPan hExec4
        cases hEq
      · intro m ⟨fuel, tr, hAb⟩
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
        ⟨rfl, rfl, ⟨u32Val_valid rfl, True.intro⟩, rootEntryMemoryFor_initMemoryOfBody rfl True.intro⟩,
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
      (mem₀ := initMemoryOfBody clampAddMutUb) (tr := [])
      rfl rfl rfl rfl rfl hArgsOvfTy (rootEntryMemoryFor_initMemoryOfBody rfl True.intro) hPreOvf rfl
  have hNotSatWrong :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel
          { bodies := [clampAddMutWrongRet], callees := [] } 0 gaps
          clampAddMutWrongRet clampEntry :=
    refute_bodySatisfiesEntry_of_execReturn (fuel := 16)
      (args := [u32Val 10, u32Val 32]) (mem₀ := initMemoryOfBody clampAddGood)
      (retVal' := u32Val 43) (mem₁' := initMemoryOfBody clampAddGood)
      (tr := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryFor_initMemoryOfBody (body := clampAddMutWrongRet) rfl True.intro)
      clampAddAdmitNormal.h_pre rfl hBad43
  have hNotSatUb :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel
          { bodies := [clampAddMutUb], callees := [] } 0 gaps
          clampAddMutUb clampEntry :=
    refute_bodySatisfiesEntry_of_execFault (fuel := 8)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutUb)
      (fk := .ub) (tr := [])
      rfl rfl rfl hArgsOvfTy (rootEntryMemoryFor_initMemoryOfBody rfl True.intro) rfl
  have hNotSatPanic :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel
          { bodies := [clampAddMutPanic], callees := [] } 0 gaps
          clampAddMutPanic clampEntry :=
    refute_bodySatisfiesEntry_of_execPanic (fuel := 16)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutPanic)
      (tr := [])
      rfl rfl rfl hArgsOvfTyPanic (rootEntryMemoryFor_initMemoryOfBody rfl True.intro) hPreOvf rfl rfl
  have hNotSatAbort :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel
          { bodies := [clampAddMutAbort], callees := [] } 0 gaps
          clampAddMutAbort clampEntry :=
    refute_bodySatisfiesEntry_of_execAbort (fuel := 16)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutAbort)
      (tr := [])
      rfl rfl rfl hArgsOvfTyAbort (rootEntryMemoryFor_initMemoryOfBody rfl True.intro) hPreOvf rfl rfl
  have hNotEnvWrong :
      ¬ EnvelopeTheorem
          (mkEnvelope v2026ConcreteExecModel
            { bodies := [clampAddMutWrongRet], callees := [] }
            [clampEntry] [] [] [.forallSafety, .termination] gaps) :=
    spec_distinguishes_mutant_not_envelope clampAddAdmitNormal
      (bodyMut := clampAddMutWrongRet) (fuelMut := 16)
      (retVal' := u32Val 43) (mem₁' := initMemoryOfBody clampAddGood)
      (trMut := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryFor_initMemoryOfBody (body := clampAddMutWrongRet) rfl True.intro)
      rfl hBad43 (List.Mem.head _) (fun _ h => h) (fun _ _ _ h => h)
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

/-! ## 5. Adversarial Vacuity, Realism & Adequacy Regressions

Each test below pins an attack that an under-constrained concrete-refutation
library would let through:

- **5a** unresolved external calls, semantic-gap faults, missing bodies, and
  fabricated unwind/abort memories on `v2026ConcreteExecModel`;
- **5b** an undeclared callee table smuggled inside the root entry `Memory`;
- **5c** `DualPolarWitness` bundles against tautological or output-blind
  postconditions (including the baseline body reused as its own "mutant");
- **5d** a subtly weakened ambient-frame predicate (`veil#226`) that pins one
  ambient slot and forgets the rest;
- **5e** a genuinely dropped LOOP-HEAD invariant (`kani#5238`) violated by a
  mutant whose final outcome and trace are identical to the baseline's;
- **5f** the pinned `V2026_06_01` dialect of every executed step. -/

/-! ### 5a. Fail-Closed `v2026ConcreteExecModel` -/

/-- Zero-argument body whose only action is an unresolved call to `ext::oracle`. -/
def extCallOnly : CapturedMir :=
  let extFnTy : Ty := { kind := .fnDef "ext::oracle" [], layoutIdx := 0 }
  let extFnOp : Operand := .constant { ty := extFnTy, val := .zeroSized }
  mkBody "crate::ext::call_only" 0
    [ mkDecl tyU32 (some "ret") ]
    [ mkBb [] (.call extFnOp [] (loc 0) (some 1) .continue_),
      mkBb [] .return_ ]

/-- Body hitting an unmodeled construct (`InlineAsm`), which the trusted
semantics rejects with `FailureKind.unsupported` (a semantic gap, not UB). -/
def unsupportedAsmBody : CapturedMir :=
  mkBody "crate::asm::unsupported" 0
    [ mkDecl tyU32 (some "ret") ]
    [ mkBb [] (.inlineAsm "nop" [] .continue_) ]

/-- `extCallOnly` stops at the unresolved `ext::oracle` call from EVERY root
entry memory (`RootEntryMemory` rules out a hidden callee table). -/
private theorem extCallOnly_exec_all (mem : Memory) (hRoot : RootEntryMemory mem) :
    ∃ req, execMirConcreteWithCallees 1 extCallOnly [] [] mem =
      .externalCall req [] := by
  cases mem with
  | mk nextAllocId globals borrows nextTag callees traitImpls callStack
       activeCallee activeProtectors nextProtector callerLocals fnPtrs
       exposedAllocIds rootUnwindCeiling =>
    rcases hRoot with ⟨hAc, hCs, hAp, hCl, _⟩
    dsimp only at hAc hCs hAp hCl
    subst hAc
    subst hCs
    subst hAp
    subst hCl
    exact ⟨_, rfl⟩

/-- Test 10: `v2026ConcreteExecModel` is fail-closed (pure `[propext]`):
- an unresolved-external-call body can be certified against NO entry, neither a
  `postReturn := False` + `terminates := true` entry (which a fault-only
  `wellFormed` would accept vacuously) nor the weakest possible entry;
- an unresolved external call and a `FailureKind.unsupported` fault are NOT
  undefined behavior (`¬ faultsUB`), yet both still block certification;
- a body missing from the program can never back `BodyRefutesUB`;
- a panicking / aborting body cannot certify a "memory unchanged on unwind /
  abort" frame, even with `noUnwind = false` / `noAbort = false`. -/
theorem test_execModel_failClosed_extCall_semanticGap_and_unwindFrame :
    let extProg : ConcreteMirProgram := { bodies := [extCallOnly] }
    let asmProg : ConcreteMirProgram := { bodies := [unsupportedAsmBody] }
    let gaps : List DisclosedGap := [.unbridgedSemantics "v2026_06_01_concrete_mir"]
    let falseEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::ext::call_only"
        sig := 0
        contract :=
          { postReturn := fun _ _ _ => False
            effects := { terminates := true, noUnwind := true, noAbort := true } } }
    let weakestEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::ext::call_only"
        sig := 0
        contract :=
          { effects := { terminates := false, noUnwind := false, noAbort := false } } }
    let asmEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::asm::unsupported"
        sig := 0
        contract :=
          { effects := { terminates := false, noUnwind := false, noAbort := false } } }
    let unwindFrameEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::arith::clamp_add"
        sig := 2
        contract :=
          { behaviorPre := fun q => clampAddPre q.1 q.2
            postUnwind := fun q m => m = q.2
            effects := { terminates := true, noUnwind := false, noAbort := true } } }
    let abortFrameEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::arith::clamp_add"
        sig := 2
        contract :=
          { behaviorPre := fun q => clampAddPre q.1 q.2
            postAbort := fun q m => m = q.2
            effects := { terminates := true, noUnwind := true, noAbort := false } } }
    (∀ mem, RootEntryMemory mem →
      ∃ req, execMirConcreteWithCallees 1 extCallOnly [] [] mem =
        .externalCall req []) ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel extProg 0 gaps extCallOnly falseEntry ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel extProg 0 gaps extCallOnly weakestEntry ∧
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel extProg [falseEntry] [] []
          [.forallSafety, .termination] gaps) ∧
    (∀ mem, RootEntryMemory mem →
      ¬ v2026ConcreteExecModel.faultsUB
          (v2026ConcreteExecModel.execForBody extProg 0) ([], mem)) ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel
        { bodies := [clampAddExtCall] } 0 gaps clampAddExtCall
        { identity := "crate::arith::clamp_add_ext", sig := 2,
          contract :=
            { postReturn := fun _ _ _ => False
              effects := { terminates := true, noUnwind := true, noAbort := true } } } ∧
    execMirConcreteWithCallees 4 unsupportedAsmBody [] [] emptyMemory =
      .faulted .unsupported [] ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel asmProg 0 gaps unsupportedAsmBody asmEntry ∧
    ¬ v2026ConcreteExecModel.faultsUB
        (v2026ConcreteExecModel.execForBody asmProg 0) ([], emptyMemory) ∧
    (∀ r : RefutationEntry Nat (List Value × Memory),
      ¬ BodyRefutesUB v2026ConcreteExecModel { bodies := [] } 7 [] addOneGoodSilent r) ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel
        { bodies := [clampAddMutPanic] } 0 gaps clampAddMutPanic unwindFrameEntry ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel
        { bodies := [clampAddMutAbort] } 0 gaps clampAddMutAbort abortFrameEntry := by
  intro extProg asmProg gaps falseEntry weakestEntry asmEntry unwindFrameEntry abortFrameEntry
  have hRootExt : RootEntryMemoryFor extCallOnly emptyMemory := ⟨rootMem_empty, rfl, rfl, True.intro⟩
  have hRootAsm : RootEntryMemoryFor unsupportedAsmBody emptyMemory := ⟨rootMem_empty, rfl, rfl, True.intro⟩
  have hExtEmpty := extCallOnly_exec_all emptyMemory rootMem_empty
  have hNotFalse :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel extProg 0 gaps extCallOnly falseEntry := by
    rcases hExtEmpty with ⟨req, hExec⟩
    exact refute_bodySatisfiesEntry_of_execExternalCall (prog := extProg)
      rfl rfl rfl True.intro hRootExt hExec
  have hNotWeakest :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel extProg 0 gaps extCallOnly weakestEntry := by
    rcases hExtEmpty with ⟨req, hExec⟩
    exact refute_bodySatisfiesEntry_of_execExternalCall (prog := extProg)
      rfl rfl rfl True.intro hRootExt hExec
  have hPreOvf : clampAddPre [u32Val u32MaxBits, u32Val 1]
      (initMemoryOfBody clampAddMutPanic) :=
    ⟨u32MaxBits, 1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
  have hMemNe : ¬ (ambientInitMem = initMemoryOfBody clampAddMutPanic) :=
    fun h => Nat.ne_of_beq_eq_false (n := 3) (m := 1) rfl (congrArg (fun m : Memory => m.nextTag) h)
  exact ⟨extCallOnly_exec_all, hNotFalse, hNotWeakest,
    refute_singleBody_envelopeTheorem (List.Mem.head _) hNotFalse,
    (fun mem hRoot => by
      rcases extCallOnly_exec_all mem hRoot with ⟨req, hExec⟩
      exact not_faultsUB_of_exec (prog := extProg) (defId := 0) rfl hExec
        (fun h => ConcreteOutcome.noConfusion h)
        (fun _ h => ConcreteOutcome.noConfusion h)),
    refute_bodySatisfiesEntry_of_execExternalCall
      (prog := { bodies := [clampAddExtCall] }) (fuel := 8)
      (args := [u32Val 10, u32Val 32]) (mem₀ := initMemoryOfBody clampAddExtCall)
      (tr := [])
      rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryFor_initMemoryOfBody rfl True.intro) rfl,
    rfl,
    refute_bodySatisfiesEntry_of_execFault (prog := asmProg) (fuel := 4)
      (args := []) (mem₀ := emptyMemory) (fk := .unsupported) (tr := [])
      rfl rfl rfl True.intro hRootAsm rfl,
    not_faultsUB_of_exec (prog := asmProg) (defId := 0) (fuel := 4)
      (args := []) (mem₀ := emptyMemory) (out := .faulted .unsupported [])
      rfl rfl
      (fun h => ConcreteOutcome.noConfusion h)
      (fun _ h => by
        injection h with hFk _
        cases hFk),
    (fun r hRef => by
      rcases hRef with ⟨_, _, _, _, q, _, _, _, hUb⟩
      exact not_faultsUB_of_missing_body (prog := { bodies := [] }) (defId := 7)
        (q := q) rfl hUb),
    refute_bodySatisfiesEntry_of_execPanic_postUnwind
      (prog := { bodies := [clampAddMutPanic] }) (fuel := 16)
      (args := [u32Val u32MaxBits, u32Val 1])
      (mem₀ := initMemoryOfBody clampAddMutPanic) (mBad := ambientInitMem) (tr := [])
      rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryFor_initMemoryOfBody rfl True.intro) hPreOvf rfl hMemNe,
    refute_bodySatisfiesEntry_of_execAbort_postAbort
      (prog := { bodies := [clampAddMutAbort] }) (fuel := 16)
      (args := [u32Val u32MaxBits, u32Val 1])
      (mem₀ := initMemoryOfBody clampAddMutAbort) (mBad := ambientInitMem) (tr := [])
      rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryFor_initMemoryOfBody rfl True.intro) hPreOvf rfl hMemNe⟩

/-! ### 5b. Undeclared Callee Table Smuggled Through Root `Memory` -/

/-- Callee body an adversary hides inside `mem₀.callees` under the same
`defPath` as the unresolved `ext::oracle` call. -/
def oracleSeven : CapturedMir :=
  mkBody "ext::oracle" 0
    [ mkDecl tyU32 (some "ret") ]
    [ mkBb [ mkStmt (.assign (loc 0) (.use (u32ConstOp 7))) ] .return_ ]

/-- Root memory carrying an undeclared callee code table. -/
def smuggledCalleeMem : Memory :=
  { emptyMemory with callees := [oracleSeven] }

/-- Test 11: with DECLARED `callees := []`, a clean root memory stops at the
unresolved `ext::oracle` call, while `smuggledCalleeMem` silently resolves the
same call through the hidden table and returns normally. `RootEntryMemory`
rejects the smuggled memory, so no `ConcreteAdmitWitness` (hence no spurious
admission or counterexample) can be built on it, and under `RootEntryMemory`
the effective callee table is exactly the declared one (pure `[propext]`). -/
theorem test_rootEntryMemory_rejects_smuggled_callee_table :
    (∃ req, execMirConcreteWithCallees 16 extCallOnly [] [] emptyMemory =
      .externalCall req []) ∧
    (∃ r m tr, execMirConcreteWithCallees 16 extCallOnly [] [] smuggledCalleeMem =
      .returned r m tr) ∧
    ¬ RootEntryMemory smuggledCalleeMem ∧
    (∀ (pre : List Value → Memory → Prop)
       (post : List Value → Memory → Value → Memory → Prop)
       (w : ConcreteAdmitWitness extCallOnly [] pre post),
      w.mem₀ ≠ smuggledCalleeMem) ∧
    (∀ (callees : List CapturedMir) (mem : Memory), RootEntryMemory mem →
      (initMachineStateWithMemoryAndCallees extCallOnly [] mem callees).memory.callees =
        callees) := by
  have hNot : ¬ RootEntryMemory smuggledCalleeMem := by
    intro h
    have h' : ([oracleSeven] : List CapturedMir) = [] := h.2.2.2.1
    cases h'
  exact ⟨⟨_, rfl⟩, ⟨_, _, _, rfl⟩, hNot,
    (fun _ _ w hEq => hNot (hEq ▸ w.h_root.1.1)),
    (fun _ _ hRoot => rootEntryMemory_effective_callees hRoot)⟩

/-! ### 5c. Post-Adequacy & Realism of `DualPolarWitness` Bundles -/

/-- Output-blind postcondition: it only inspects the INPUT arguments. -/
def outputBlindPost (args : List Value) (_mem₀ : Memory) (_retVal : Value)
    (_mem₁ : Memory) : Prop :=
  args = [u32Val 10, u32Val 32]

/-- A `DualPolarWitness` against `outputBlindPost` whose "mutant" is the
baseline body `clampAddGood` itself, refuted on a different input. The bare
bundle is inhabited; `DualPolarWitness.PostAdequate` is what rejects it. -/
def dualPolarOutputBlindSameBody :
    DualPolarWitness clampAddGood clampAddGood [] clampAddPre outputBlindPost where
  admitWitness :=
    { fuel := 16
      args := [u32Val 10, u32Val 32]
      mem₀ := initMemoryOfBody clampAddGood
      retVal := u32Val 42
      mem₁ := initMemoryOfBody clampAddGood
      trace := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩]
      h_wf := rfl
      h_callees_wf := rfl
      h_arity := rfl
      h_args_ty := ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, True.intro⟩
      h_pre := clampAddAdmitNormal.h_pre
      h_exec := rfl
      h_post := rfl }
  refuteWitness :=
    ConcreteRefuteWitness.execReturn 16 [u32Val u32MaxBits, u32Val 5]
      (initMemoryOfBody clampAddGood) (u32Val u32MaxBits) (initMemoryOfBody clampAddGood)
      [⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩]
      rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryForProgram_nil (rootEntryMemoryFor_initMemoryOfBody rfl True.intro))
      clampAddAdmitOverflow.h_pre rfl
      (fun hEq => by
        injection hEq with hHd _
        exact u32Val_ne_of_beq_false (a := u32MaxBits) (b := 10) rfl hHd)

/-- A `DualPolarWitness` against the tautological postcondition `True`, built
from a genuine-UB mutant. -/
def dualPolarTrivialPostUbMutant :
    DualPolarWitness clampAddGood clampAddMutUb [] clampAddPre (fun _ _ _ _ => True) where
  admitWitness := clampAddAdmitNormal.weakenPost (fun _ _ _ _ _ _ => True.intro)
  refuteWitness :=
    ConcreteRefuteWitness.execFault 8 [u32Val u32MaxBits, u32Val 1]
      (initMemoryOfBody clampAddMutUb) .ub []
      rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryForProgram_nil (rootEntryMemoryFor_initMemoryOfBody rfl True.intro))
      ⟨u32MaxBits, 1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩ rfl

/-- A fault refutation backed only by an unmodeled construct. -/
def unsupportedRefuteWitness :
    ConcreteRefuteWitness unsupportedAsmBody [] (fun _ _ => True) (fun _ _ _ _ => True) :=
  ConcreteRefuteWitness.execFault 4 [] emptyMemory .unsupported []
    rfl rfl rfl True.intro
    (rootEntryMemoryForProgram_nil ⟨rootMem_empty, rfl, rfl, True.intro⟩) True.intro rfl

/-- Test 12: post-adequacy and counterexample realism of dual-polar bundles
(pure `[propext]`):
- the wrong-return bundle is `PostAdequate` + `Realistic` and yields
  `PostconditionDichotomy`;
- the output-blind / same-body bundle and EVERY bundle against `outputBlindPost`
  or the tautological `True` postcondition are NOT `PostAdequate`;
- a genuine-UB bundle is `Realistic` but not `PostAdequate`;
- an `unsupported`-fault refutation is not a `GenuineFault`;
- violating / faulting mutants are provably different bodies than the baseline. -/
theorem test_dualPolar_postAdequacy_and_realism :
    clampAddDualPolarWrongRet.PostAdequate ∧
    clampAddDualPolarWrongRet.Realistic ∧
    Anneal.SpecRealizability.PostconditionDichotomy
      (fun p : List Value × Memory => clampAddPre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        clampAddPost p.1 p.2 q.1 q.2) ∧
    ¬ dualPolarOutputBlindSameBody.PostAdequate ∧
    (∀ (bodyGood bodyMut : CapturedMir)
       (w : DualPolarWitness bodyGood bodyMut [] clampAddPre outputBlindPost),
      ¬ w.PostAdequate) ∧
    (∀ (bodyGood bodyMut : CapturedMir)
       (w : DualPolarWitness bodyGood bodyMut [] clampAddPre (fun _ _ _ _ => True)),
      ¬ w.PostAdequate) ∧
    ¬ dualPolarTrivialPostUbMutant.PostAdequate ∧
    dualPolarTrivialPostUbMutant.Realistic ∧
    ¬ unsupportedRefuteWitness.GenuineFault ∧
    clampAddMutWrongRet ≠ clampAddGood ∧
    clampAddMutUb ≠ clampAddGood := by
  have hAdequate : clampAddDualPolarWrongRet.PostAdequate :=
    show ([u32Val 10, u32Val 32], initMemoryOfBody clampAddGood) =
      (clampAddAdmitNormal.args, clampAddAdmitNormal.mem₀) from rfl
  have hBlind : ForwardOutputInsensitive
      (fun p : List Value × Memory => clampAddPre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        outputBlindPost p.1 p.2 q.1 q.2) :=
    fun _ _ _ _ h => h
  have hTriv : ForwardOutputInsensitive
      (fun p : List Value × Memory => clampAddPre p.1 p.2)
      (fun (_ : List Value × Memory) (_ : Value × Memory) => True) :=
    fun _ _ _ _ h => h
  have hBad43 : ¬ clampAddPost [u32Val 10, u32Val 32] (initMemoryOfBody clampAddGood)
      (u32Val 43) (initMemoryOfBody clampAddGood) :=
    fun hP => u32Val_ne_of_beq_false (a := 43) (b := 42) rfl (hP.2 10 32 rfl)
  exact ⟨hAdequate, True.intro,
    clampAddDualPolarWrongRet.postconditionDichotomy_of_postAdequate hAdequate,
    DualPolarWitness.not_postAdequate_of_forwardOutputInsensitive hBlind _,
    (fun _ _ w => DualPolarWitness.not_postAdequate_of_forwardOutputInsensitive hBlind w),
    (fun _ _ w => DualPolarWitness.not_postAdequate_of_forwardOutputInsensitive hTriv w),
    DualPolarWitness.not_postAdequate_of_forwardOutputInsensitive hTriv _,
    (show FailureKind.ub = FailureKind.ub from rfl),
    (fun h => by
      have h' : FailureKind.unsupported = FailureKind.ub := h
      cases h'),
    spec_distinguishes_mutant_bodies_ne clampAddAdmitNormal
      (bodyMut := clampAddMutWrongRet) (fuelMut := 16)
      (retVal' := u32Val 43) (mem₁' := initMemoryOfBody clampAddGood)
      (trMut := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      rfl hBad43,
    bodyMut_ne_bodyGood_of_outcome_ne (fuel₁ := 16) (fuel₂ := 8)
      (bodyGood := clampAddGood) (bodyMut := clampAddMutUb) (callees := [])
      (args := [u32Val u32MaxBits, u32Val 1]) (mem := initMemoryOfBody clampAddGood)
      (out₁ := .returned (u32Val u32MaxBits) (initMemoryOfBody clampAddGood)
        [⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩])
      (out₂ := .faulted .ub [])
      (fun h => ConcreteOutcome.noConfusion h)
      (fun h => ConcreteOutcome.noConfusion h)
      rfl rfl (fun h => ConcreteOutcome.noConfusion h)⟩

/-! ### 5d. `veil#226`: Subtly Weakened Ambient-Frame Predicate -/

/-- Second ambient-corrupting mutant: returns the EXACT SAME `*p = 42`, then
overwrites `*p = 7` (caller slot `3`), leaving the slot-`4` ambient cell that
`ambientFramePost` inspects untouched. -/
def readRefCorruptTargetMut : CapturedMir :=
  mkBody "crate::state::read_target" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyMutRefU32 (some "p"),
      mkDecl tyMutRefU32 (some "ambient") ]
    [ mkBb
        [ mkStmt (.assign (loc 0) (.use (.copy (derefLoc 1)))),
          mkStmt (.assign (derefLoc 1) (.use (u32ConstOp 7))) ]
        .return_ ]

def targetCorruptedMem : Memory :=
  { ambientInitMem with
    callerLocals := [
      .dead, .dead, .dead,
      .init (u32Val 7),
      .init (u32Val 99) ] }

/-- Exact ambient frame: return value AND the entire caller-local frame. -/
def ambientExactFramePost (_args : List Value) (mem₀ : Memory) (retVal : Value)
    (mem₁ : Memory) : Prop :=
  retVal = u32Val 42 ∧ mem₁.callerLocals = mem₀.callerLocals

/-- The slot-`4`-only frame postcondition ADMITS the slot-`3` corrupting mutant. -/
def readRefTargetMutAdmitSlot4Frame :
    ConcreteAdmitWitness readRefCorruptTargetMut [] ambientPre ambientFramePost where
  fuel := 8
  args := ambientArgs
  mem₀ := ambientInitMem
  retVal := u32Val 42
  mem₁ := targetCorruptedMem
  trace := []
  h_wf := rfl
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
  h_root := ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩, True.intro⟩
  h_pre := ⟨rfl, rfl⟩
  h_exec := rfl
  h_post := ⟨rfl, rfl⟩

/-- The exact frame postcondition admits the clean baseline. -/
def readRefCleanAdmitExactFrame :
    ConcreteAdmitWitness readRefClean [] ambientPre ambientExactFramePost where
  fuel := 8
  args := ambientArgs
  mem₀ := ambientInitMem
  retVal := u32Val 42
  mem₁ := ambientInitMem
  trace := []
  h_wf := rfl
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
  h_root := ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩, True.intro⟩
  h_pre := ⟨rfl, rfl⟩
  h_exec := rfl
  h_post := ⟨rfl, rfl⟩

private theorem localSlots_ne_of_get?_ne {l₁ l₂ : List LocalSlot} (i : Nat)
    (h : Trusted.Sequence.get? l₁ i ≠ Trusted.Sequence.get? l₂ i) : l₁ ≠ l₂ :=
  fun hEq => h (congrArg (fun l => Trusted.Sequence.get? l i) hEq)

/-- Test 13: `veil#226` subtly weakened ambient-frame predicate (pure `[propext]`):
- the slot-`4`-only `ambientFramePost` passes `ambient_frame_non_vacuity`
  (`¬ AmbientMemoryInsensitive`) yet ADMITS `readRefCorruptTargetMut`, so it is
  NOT `AmbientFrameExactOn` the caller-local frame;
- `ambientExactFramePost` IS `AmbientFrameExactOn` the caller-local frame,
  admits the clean baseline, admits NEITHER mutant, and
  `ambient_frame_exact_kills_mutant` refutes BOTH mutants (body separation,
  `¬ EnvelopeTheorem`) with no per-mutant postcondition reasoning;
- the ambient-blind `ambientWeakPost` is not frame-exact either. -/
theorem test_veil226_subtly_weakened_frame_predicate :
    execMirConcreteWithCallees 8 readRefCorruptTargetMut [] ambientArgs ambientInitMem =
      .returned (u32Val 42) targetCorruptedMem [] ∧
    Nonempty (ConcreteAdmitWitness readRefCorruptTargetMut [] ambientPre ambientFramePost) ∧
    ¬ AmbientMemoryInsensitive ambientPre ambientFramePost ∧
    ¬ AmbientFrameExactOn (fun m : Memory => m.callerLocals) ambientPre ambientFramePost ∧
    ¬ AmbientFrameExactOn (fun m : Memory => m.callerLocals) ambientPre ambientWeakPost ∧
    AmbientFrameExactOn (fun m : Memory => m.callerLocals) ambientPre ambientExactFramePost ∧
    (∀ _ : ConcreteAdmitWitness readRefCorruptTargetMut [] ambientPre ambientExactFramePost,
      False) ∧
    (∀ _ : ConcreteAdmitWitness readRefCorruptAmbientMut [] ambientPre ambientExactFramePost,
      False) ∧
    readRefCorruptTargetMut ≠ readRefClean ∧
    readRefCorruptAmbientMut ≠ readRefClean ∧
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [readRefCorruptTargetMut], callees := [] }
          [{ identity := "crate::state::read_target"
             sig := 2
             contract :=
               { behaviorPre := fun q => ambientPre q.1 q.2
                 postReturn := fun q r m => ambientExactFramePost q.1 q.2 r m
                 effects :=
                   { terminates := true, noUnwind := true, noAbort := true } } }]
          [] [] [.forallSafety, .termination]
          [.unbridgedSemantics "v2026_06_01_concrete_mir"]) := by
  have hTargetNe : targetCorruptedMem.callerLocals ≠ ambientInitMem.callerLocals :=
    localSlots_ne_of_get?_ne 3 (fun h => by
      change (some (.init (u32Val 7)) : Option LocalSlot) = some (.init (u32Val 42)) at h
      injection h with hSlot
      injection hSlot with hVal
      exact u32Val_ne_of_beq_false (a := 7) (b := 42) rfl hVal)
  have hAmbientNe : ambientCorruptedMem.callerLocals ≠ ambientInitMem.callerLocals :=
    localSlots_ne_of_get?_ne 4 (fun h => by
      change (some (.init (u32Val 0)) : Option LocalSlot) = some (.init (u32Val 99)) at h
      injection h with hSlot
      injection hSlot with hVal
      exact u32Val_ne_of_beq_false (a := 0) (b := 99) rfl hVal)
  have hExact : AmbientFrameExactOn (fun m : Memory => m.callerLocals)
      ambientPre ambientExactFramePost :=
    fun _ _ _ _ _ _ h₁ h₂ => h₂.2.trans h₁.2.symm
  have hFrameBad : ¬ ambientFramePost ambientArgs ambientInitMem (u32Val 42) ambientCorruptedMem := by
    rintro ⟨_, hSlotEq⟩
    change (some (.init (u32Val 0)) : Option LocalSlot) = some (.init (u32Val 99)) at hSlotEq
    injection hSlotEq with hSlot
    injection hSlot with hVal
    exact u32Val_ne_of_beq_false (a := 0) (b := 99) rfl hVal
  have hSlot4NonVac := ambient_frame_non_vacuity_of_mutant readRefCleanAdmitFrame
    (bodyMut := readRefCorruptAmbientMut) (fuelMut := 8)
    (mem₁' := ambientCorruptedMem) (trMut := [])
    rfl rfl ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩ rfl hFrameBad
  have hKillTarget := ambient_frame_exact_kills_mutant hExact readRefCleanAdmitExactFrame
    (bodyMut := readRefCorruptTargetMut) (fuelMut := 8)
    (mem₁' := targetCorruptedMem) (trMut := [])
    rfl rfl ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩ rfl hTargetNe
  have hKillAmbient := ambient_frame_exact_kills_mutant hExact readRefCleanAdmitExactFrame
    (bodyMut := readRefCorruptAmbientMut) (fuelMut := 8)
    (mem₁' := ambientCorruptedMem) (trMut := [])
    rfl rfl ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩ rfl hAmbientNe
  have hNoAdmitTarget :
      ∀ _ : ConcreteAdmitWitness readRefCorruptTargetMut [] ambientPre ambientExactFramePost,
        False := by
    intro w
    rcases w with ⟨fuel, args, mem₀, retVal, mem₁, trace, _, _, _, _, _, hPre, hExec, hPost⟩
    rcases hPre with ⟨hA, hM⟩
    subst hA
    subst hM
    have hDet := execMirConcreteWithCallees_det
      (fun h => ConcreteOutcome.noConfusion h)
      (fun h => ConcreteOutcome.noConfusion h)
      hExec readRefTargetMutAdmitSlot4Frame.h_exec
    injection hDet with _ hMem _
    subst hMem
    exact hTargetNe hPost.2
  have hNoAdmitAmbient :
      ∀ _ : ConcreteAdmitWitness readRefCorruptAmbientMut [] ambientPre ambientExactFramePost,
        False := by
    intro w
    rcases w with ⟨fuel, args, mem₀, retVal, mem₁, trace, _, _, _, _, _, hPre, hExec, hPost⟩
    rcases hPre with ⟨hA, hM⟩
    subst hA
    subst hM
    have hDet := execMirConcreteWithCallees_det
      (fun h => ConcreteOutcome.noConfusion h)
      (fun h => ConcreteOutcome.noConfusion h)
      hExec readRefMutAdmitWeak.h_exec
    injection hDet with _ hMem _
    subst hMem
    exact hAmbientNe hPost.2
  exact ⟨rfl, ⟨readRefTargetMutAdmitSlot4Frame⟩, hSlot4NonVac.2.2.1,
    not_ambientFrameExactOn_of_admits_both readRefCleanAdmitFrame
      readRefTargetMutAdmitSlot4Frame rfl rfl rfl hTargetNe,
    not_ambientFrameExactOn_of_ambientMemoryInsensitive
      (fun _ _ _ _ _ _ hOk => hOk)
      (readRefCleanAdmitFrame.weakenPost (fun _ _ _ _ _ h => h.1))
      (mem₁' := ambientCorruptedMem) hAmbientNe,
    hExact, hNoAdmitTarget, hNoAdmitAmbient,
    hKillTarget.2.2.2.1, hKillAmbient.2.2.2.1,
    refute_singleBody_envelopeTheorem (List.Mem.head _)
      (hKillTarget.2.2.2.2 { bodies := [readRefCorruptTargetMut], callees := [] } 0
        [.unbridgedSemantics "v2026_06_01_concrete_mir"] _ rfl rfl
        (fun _ h => h) (fun _ _ _ h => h))⟩

/-! ### 5e. `kani#5238`: Genuinely Dropped LOOP-HEAD Invariant -/

/-- Looping mutant whose loop body accumulates `n + 1 - i` instead of `i`
(`3 + 2 + 1` instead of `1 + 2 + 3` at `n = 3`): it returns the EXACT SAME final
`(6, 3)` along the EXACT SAME trace as `loopAccumGood`, but its accumulator
breaks the triangular-sum loop invariant at intermediate loop-head visits
(`acc = 3` at `i = 1`, `acc = 5` at `i = 2`). No final-state clause can see it. -/
def loopAccumMutBrokenInv : CapturedMir :=
  mkBody "crate::loops::sum_to_n" 1
    [ mkDecl tyTupleU32U32 (some "ret"),
      mkDecl tyU32 (some "n"),
      mkDecl tyU32 (some "acc"),
      mkDecl tyU32 (some "i"),
      mkDecl tyBool (some "cond"),
      mkDecl tyU32 (some "tmp") ]
    [ mkBb
        [ mkStmt (.storageLive 2),
          mkStmt (.assign (loc 2) (.use (u32ConstOp 0))),
          mkStmt (.storageLive 3),
          mkStmt (.assign (loc 3) (.use (u32ConstOp 0))),
          mkStmt (.storageLive 4),
          mkStmt (.storageLive 5) ]
        (.goto 1),
      mkBb
        [ mkStmt (.assign (loc 4) (.binaryOp .lt (.copy (loc 3)) (.copy (loc 1)))) ]
        (.switchInt (.copy (loc 4)) { branches := [(0, 3)], otherwise := 2 }),
      mkBb
        [ mkStmt (.assign (loc 3) (.binaryOp .add (.copy (loc 3)) (u32ConstOp 1))),
          mkStmt (.assign (loc 5) (.binaryOp .sub (u32ConstOp 4) (.copy (loc 3)))),
          mkStmt (.assign (loc 2) (.binaryOp .add (.copy (loc 2)) (.copy (loc 5)))) ]
        (.goto 1),
      mkBb
        [ mkStmt (.assign (loc 0) (.aggregate .tuple [.copy (loc 2), .copy (loc 3)])),
          mkStmt (.storageDead 5),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3),
          mkStmt (.storageDead 2) ]
        .return_ ]
    tupleU32U32Layout

private def loopMsB (acc i : Nat) (condSlot tmpSlot : LocalSlot) (bb stmt : Nat) :
    MachineState :=
  { frame :=
      { locals := [.uninit, .init (u32Val 3), .init (u32Val acc), .init (u32Val i),
                   condSlot, tmpSlot]
        blockIdx := bb
        stmtIdx := stmt }
    memory := initMemoryOfBody loopAccumGood }

private def loopStB (acc i : Nat) (condSlot tmpSlot : LocalSlot) (bb stmt : Nat) :
    MirExecState :=
  .running (loopMsB acc i condSlot tmpSlot bb stmt)

private def loopInitB : MirExecState :=
  .running (initMachineStateWithMemoryAndCallees loopAccumMutBrokenInv [u32Val 3]
    (initMemoryOfBody loopAccumGood) [])

private def loopInitG : MirExecState :=
  .running (initMachineStateWithMemoryAndCallees loopAccumGood [u32Val 3]
    (initMemoryOfBody loopAccumGood) [])

private def loopEv1 : Event MirEffect := ⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩

/-- `loopAccumMutBrokenInv` executes 3 real loop iterations to the SAME `(6, 3)`
along the SAME trace, checked in linear kernel time with one
`execMirConcreteRunSteps` checkpoint per whole loop iteration. -/
private theorem loopAccumMutBrokenInv_exec :
    execMirConcreteWithCallees 42 loopAccumMutBrokenInv [] [u32Val 3]
      (initMemoryOfBody loopAccumGood) =
      .returned (.aggregate 0 [u32Val 6, u32Val 3])
        (initMemoryOfBody loopAccumGood) loopTrace3 := by
  have h0 : execMirConcreteRunSteps 7 loopAccumMutBrokenInv loopInitB =
      some (loopStB 0 0 .uninit .uninit 1 0, []) := rfl
  have h1 : execMirConcreteRunSteps 6 loopAccumMutBrokenInv
      (loopStB 0 0 .uninit .uninit 1 0) =
      some (loopStB 3 1 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 3)) 1 0, [loopEv1]) := rfl
  have h2 : execMirConcreteRunSteps 6 loopAccumMutBrokenInv
      (loopStB 3 1 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 3)) 1 0) =
      some (loopStB 5 2 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 2)) 1 0, [loopEv1]) := rfl
  have h3 : execMirConcreteRunSteps 6 loopAccumMutBrokenInv
      (loopStB 5 2 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 2)) 1 0) =
      some (loopStB 6 3 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 1)) 1 0, [loopEv1]) := rfl
  have h4 : execMirConcreteFromState 17 loopAccumMutBrokenInv
      (loopStB 6 3 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 1)) 1 0) =
      .returned (.aggregate 0 [u32Val 6, u32Val 3]) (initMemoryOfBody loopAccumGood)
        [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩] := rfl
  change execMirConcreteFromState 42 loopAccumMutBrokenInv loopInitB = _
  rw [show (42 : Nat) = 7 + 35 from rfl, execMirConcreteFromState_of_runSteps h0]
  rw [show (35 : Nat) = 6 + 29 from rfl, execMirConcreteFromState_of_runSteps h1]
  rw [show (29 : Nat) = 6 + 23 from rfl, execMirConcreteFromState_of_runSteps h2]
  rw [show (23 : Nat) = 6 + 17 from rfl, execMirConcreteFromState_of_runSteps h3]
  rw [h4]
  rfl

/-- The broken-invariant mutant satisfies EVERY declared final-state clause. -/
def loopAccumMutBrokenInvAdmitDeclared :
    ConcreteAdmitWitness loopAccumMutBrokenInv [] loopAccumPre
      (ConjoinClauses loopDeclaredClauses) where
  fuel := 42
  args := [u32Val 3]
  mem₀ := initMemoryOfBody loopAccumGood
  retVal := .aggregate 0 [u32Val 6, u32Val 3]
  mem₁ := initMemoryOfBody loopAccumGood
  trace := loopTrace3
  h_wf := rfl
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody (body := loopAccumMutBrokenInv) rfl True.intro, True.intro⟩
  h_pre := rfl
  h_exec := loopAccumMutBrokenInv_exec
  h_post := ⟨⟨u32Val 6, rfl⟩, ⟨u32Val 3, rfl⟩, True.intro⟩

/-- Declared loop invariant at loop head `bb1`: `acc = i * (i + 1) / 2`, stated
over the INTERMEDIATE machine state (locals `_2 = acc`, `_3 = i`). -/
def clLoopHeadTriangular : LoopInvClause where
  name := "loop_head_triangular_sum"
  headBlock := 1
  inv := fun s =>
    ∃ i : Nat,
      Trusted.Sequence.get? s.frame.locals 3 = some (.init (u32Val i)) ∧
      Trusted.Sequence.get? s.frame.locals 2 =
        some (.init (u32Val (i * (i + 1) / 2)))

/-- `loopAccumGood` maintains the loop-head invariant at ALL four loop-head
visits `(acc, i) = (0, 0), (1, 1), (3, 2), (6, 3)` of its concrete run. -/
private theorem loopAccumGood_maintains_loopInv :
    LoopInvMaintained loopAccumGood [] clLoopHeadTriangular [u32Val 3]
      (initMemoryOfBody loopAccumGood) := by
  have g0 : collectHeadsSteps 6 loopAccumGood (isLoopHead 1) loopInitG =
      some (loopSt 0 0 .uninit 1 0, []) := rfl
  have g1 : collectHeadsSteps 5 loopAccumGood (isLoopHead 1) (loopSt 0 0 .uninit 1 0) =
      some (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0, [loopSt 0 0 .uninit 1 0]) := rfl
  have g2 : collectHeadsSteps 5 loopAccumGood (isLoopHead 1)
      (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 0,
        [loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0]) := rfl
  have g3 : collectHeadsSteps 5 loopAccumGood (isLoopHead 1)
      (loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 6 3 (.init (.scalar ⟨1, 1⟩)) 1 0,
        [loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 0]) := rfl
  have gEnd : collectHeadsToEnd 12 loopAccumGood (isLoopHead 1)
      (loopSt 6 3 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some [loopSt 6 3 (.init (.scalar ⟨1, 1⟩)) 1 0] := rfl
  show HeadInvOnRun loopAccumGood (isLoopHead 1) clLoopHeadTriangular.onState loopInitG
  exact headInvOnRun_of_collectHeadsSteps g0 True.intro
    (headInvOnRun_of_collectHeadsSteps g1 ⟨⟨0, rfl, rfl⟩, True.intro⟩
      (headInvOnRun_of_collectHeadsSteps g2 ⟨⟨1, rfl, rfl⟩, True.intro⟩
        (headInvOnRun_of_collectHeadsSteps g3 ⟨⟨2, rfl, rfl⟩, True.intro⟩
          (headInvOnRun_of_collectHeadsToEnd gEnd ⟨⟨3, rfl, rfl⟩, True.intro⟩))))

/-- `loopAccumGood` genuinely visits its root loop head `bb1`. -/
private theorem loopAccumGood_visits_head :
    LoopHeadVisited loopAccumGood [] 1 [u32Val 3]
      (initMemoryOfBody loopAccumGood) :=
  ⟨{ frame :=
      { locals := [.uninit, .init (u32Val 3), .init (u32Val 0), .init (u32Val 0), .uninit]
        blockIdx := 1
        stmtIdx := 0 }
     memory := initMemoryOfBody loopAccumGood },
   concreteRun_of_collectHeadsSteps
     (show collectHeadsSteps 6 loopAccumGood (isLoopHead 1) loopInitG =
       some (loopSt 0 0 .uninit 1 0, []) from rfl),
   rfl⟩

/-- Concrete loop-invariant violation of `loopAccumMutBrokenInv`: the loop-head
state after ONE iteration has `(acc, i) = (3, 1)`, but the invariant demands
`acc = 1`. -/
def loopAccumMutBrokenInvViolation :
    LoopInvViolation loopAccumMutBrokenInv [] clLoopHeadTriangular [u32Val 3]
      (initMemoryOfBody loopAccumGood) where
  state := loopMsB 3 1 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 3)) 1 0
  h_wf := rfl
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody (body := loopAccumMutBrokenInv) rfl True.intro, True.intro⟩
  h_reach :=
    ConcreteRun.trans
      (concreteRun_of_collectHeadsSteps
        (show collectHeadsSteps 7 loopAccumMutBrokenInv (isLoopHead 1) loopInitB =
          some (loopStB 0 0 .uninit .uninit 1 0, []) from rfl))
      (concreteRun_of_collectHeadsSteps
        (show collectHeadsSteps 6 loopAccumMutBrokenInv (isLoopHead 1)
            (loopStB 0 0 .uninit .uninit 1 0) =
          some (loopStB 3 1 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 3)) 1 0,
            [loopStB 0 0 .uninit .uninit 1 0]) from rfl))
  h_head := rfl
  h_bad := by
    rintro ⟨i, hI, hA⟩
    change (some (.init (u32Val 1)) : Option LocalSlot) = some (.init (u32Val i)) at hI
    injection hI with hSlot
    injection hSlot with hVal
    injection hVal with hSc
    injection hSc with hBits _
    subst hBits
    change (some (.init (u32Val 3)) : Option LocalSlot) =
      some (.init (u32Val (1 * (1 + 1) / 2))) at hA
    injection hA with hSlotA
    injection hSlotA with hValA
    exact u32Val_ne_of_beq_false (a := 3) (b := 1 * (1 + 1) / 2) rfl hValA

/-- Test 14: `kani#5238` genuinely dropped LOOP-HEAD invariant (pure `[propext]`):
- `loopAccumGood` and `loopAccumMutBrokenInv` return the IDENTICAL `(retVal,
  mem₁, trace)`, so every final-state contract (in particular the full
  `ConjoinClauses loopDeclaredClauses`) admits BOTH;
- the declared loop-head invariant is NON-VACUOUSLY maintained by
  `loopAccumGood` at all four loop-head visits and violated by the mutant at a
  reachable loop-head state;
- dropping the loop invariant therefore silently certifies a body whose
  invariant claim is false, and the mutant is a genuinely different body. -/
theorem test_kani5238_dropped_loop_head_invariant_pure :
    (loopAccumMutBrokenInvAdmitDeclared.retVal,
      loopAccumMutBrokenInvAdmitDeclared.mem₁,
      loopAccumMutBrokenInvAdmitDeclared.trace) =
      (loopAccumAdmitDeclared.retVal, loopAccumAdmitDeclared.mem₁,
        loopAccumAdmitDeclared.trace) ∧
    Nonempty (ConcreteAdmitWitness loopAccumMutBrokenInv [] loopAccumPre
      (ConjoinClauses loopDeclaredClauses)) ∧
    (∀ post : List Value → Memory → Value → Memory → Prop,
      post [u32Val 3] (initMemoryOfBody loopAccumGood)
        loopAccumAdmitDeclared.retVal loopAccumAdmitDeclared.mem₁ →
      post [u32Val 3] (initMemoryOfBody loopAccumGood)
        loopAccumMutBrokenInvAdmitDeclared.retVal
        loopAccumMutBrokenInvAdmitDeclared.mem₁) ∧
    LoopInvNonVacuouslyMaintained loopAccumGood [] clLoopHeadTriangular [u32Val 3]
      (initMemoryOfBody loopAccumGood) ∧
    ¬ LoopInvMaintained loopAccumMutBrokenInv [] clLoopHeadTriangular [u32Val 3]
      (initMemoryOfBody loopAccumGood) ∧
    Nonempty (LoopInvViolation loopAccumMutBrokenInv [] clLoopHeadTriangular
      [u32Val 3] (initMemoryOfBody loopAccumGood)) ∧
    loopAccumMutBrokenInv ≠ loopAccumGood := by
  have hGap := kani5238_dropped_loop_invariant_gap loopAccumAdmitDeclared
    loopAccumGood_visits_head loopAccumGood_maintains_loopInv
    loopAccumMutBrokenInvAdmitDeclared rfl rfl loopAccumMutBrokenInvViolation
  exact ⟨rfl, ⟨loopAccumMutBrokenInvAdmitDeclared⟩, (fun _ h => h),
    hGap.2.1, hGap.2.2.1, ⟨loopAccumMutBrokenInvViolation⟩, hGap.2.2.2⟩

/-- Test 15: thin `mirTree` wrapper (`testQuotAllowed`): the violating loop-head
state of `loopAccumMutBrokenInv` is genuinely reachable in the trusted
interaction tree. -/
theorem test_kani5238_loop_head_violation_reaches_mirTree :
    ∃ tr u,
      Reaches (mirStatefulTreeWithCallees loopAccumMutBrokenInv [u32Val 3]
        (initMemoryOfBody loopAccumGood) []) tr u ∧
      ApproxEq u (mirTree loopAccumMutBrokenInv loopAccumMutBrokenInvViolation.state) :=
  loopInvViolation_reaches_mirTree loopAccumMutBrokenInvViolation

/-! ### 5f. Pinned `V2026_06_01` Dialect -/

/-- Test 16: every step executed by `execMirConcrete*` is the pinned
`Trusted.Rustc.V2026_06_01.MirSemantics.stepMirState` / `stepMirFn` (the trailing
gate additionally proves no other dialect module is reachable). -/
theorem test_dialect_pin_v2026_06_01 :
    @stepMirState = @Trusted.Rustc.V2026_06_01.MirSemantics.stepMirState ∧
    @stepMirFn = @Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn :=
  ⟨rfl, rfl⟩

/-! ### 5g. `RootEntryMemory` / `RootEntryMemoryFor` Hardening (Unwind Ceiling & Metadata Smuggling) -/

/-- Root memory with `rootUnwindCeiling := false`, which causes the trusted
semantics to turn a completely safe, UB-free root panic into `.faulted .ub`. -/
def noCeilingMem : Memory :=
  { emptyMemory with rootUnwindCeiling := false }

/-- Root memory with borrow tag `1 ≥ nextTag := 1` (colliding tag space). -/
def badBorrowTagMem : Memory :=
  { emptyMemory with
    borrows := [{ tag := 1, targetLocal := 3, targetProjection := [],
                  perm := .unique, targetFrameDepth := 0, allocDead := false }]
    nextTag := 1 }

/-- Root memory with duplicate borrow tag `1`. -/
def dupBorrowTagMem : Memory :=
  { emptyMemory with
    borrows := [{ tag := 1, targetLocal := 3, targetProjection := [],
                  perm := .unique, targetFrameDepth := 0, allocDead := false },
                { tag := 1, targetLocal := 4, targetProjection := [],
                  perm := .unique, targetFrameDepth := 0, allocDead := false }]
    nextTag := 5 }

/-- Root memory whose borrow points into root local `0` (`< readRefClean.localDecls.length`). -/
def rootLocalBorrowMem : Memory :=
  { emptyMemory with
    borrows := [{ tag := 1, targetLocal := 0, targetProjection := [],
                  perm := .unique, targetFrameDepth := 0, allocDead := false }]
    nextTag := 2 }

/-- Root memory smuggling an undeclared `TraitImplEntry`. -/
def smuggledTraitImplMem : Memory :=
  { emptyMemory with
    traitImpls := [{ traitRef := { defPath := "FakeTrait", args := [.uint .u32] }
                     implPath := "evil::impl" }] }

/-- Root memory smuggling a pre-seeded function pointer entry. -/
def smuggledFnPtrMem : Memory :=
  { emptyMemory with fnPtrs := [{ allocId := 1, defPath := "evil::fn" }] }

/-- Root memory with global allocation ID `5 ≥ nextAllocId := 5`. -/
def badGlobalMem : Memory :=
  { emptyMemory with
    globals := [{ allocId := 5, bytes := [some 0], relocations := [],
                  align := { bytes := 1 }, mutability := .not }]
    nextAllocId := 5 }

/-- Test 17: `RootEntryMemory` and `RootEntryMemoryFor` close unwind-ceiling
fake-UB attacks and metadata-smuggling attacks (pure `[propext]`):
- `clampAddMutPanic` is a safe UB-free panicking body, yet under raw execution
  with `rootUnwindCeiling := false` it produces `.faulted .ub []`;
- `RootEntryMemory` rejects `noCeilingMem`, so NO `RefutationEntry` targeting
  `noCeilingMem` can ever establish `BodyRefutesUB` on `clampAddMutPanic`;
- `RootEntryMemory` / `RootEntryMemoryFor` also reject colliding or duplicate
  borrow tags, borrows targeting root locals, smuggled `traitImpls`, smuggled
  `fnPtrs`, and colliding global allocation IDs. -/
theorem test_rootEntryMemory_blocks_unwindCeiling_and_metadata_smuggling :
    execMirConcreteWithCallees 16 clampAddMutPanic []
      [u32Val u32MaxBits, u32Val 1] noCeilingMem = .faulted .ub [] ∧
    ¬ RootEntryMemory noCeilingMem ∧
    (∀ (e : RefutationEntry Nat (List Value × Memory)),
      (∀ q, e.witnessPre q → q.2 = noCeilingMem) →
      ¬ BodyRefutesUB v2026ConcreteExecModel
          { bodies := [clampAddMutPanic], callees := [] } 0 []
          clampAddMutPanic e) ∧
    ¬ RootEntryMemory badBorrowTagMem ∧
    ¬ RootEntryMemory dupBorrowTagMem ∧
    RootEntryMemory rootLocalBorrowMem ∧
    ¬ RootEntryMemoryFor readRefClean rootLocalBorrowMem ∧
    ¬ RootEntryMemoryFor readRefClean smuggledTraitImplMem ∧
    (∀ (callees : List CapturedMir) (mem : Memory),
      RootEntryMemoryFor readRefClean mem →
      (initMachineStateWithMemoryAndCallees readRefClean [] mem callees).memory.traitImpls =
        readRefClean.traitImpls) ∧
    ¬ RootEntryMemory smuggledFnPtrMem ∧
    ¬ RootEntryMemory badGlobalMem := by
  have hNoCeil : ¬ RootEntryMemory noCeilingMem := by
    intro h
    have h' : false = true := h.2.2.2.2.1
    cases h'
  have hBadTag : ¬ RootEntryMemory badBorrowTagMem := by
    intro h
    have h' : false = true := h.2.2.2.2.2.2.2.2.1
    cases h'
  have hDupTag : ¬ RootEntryMemory dupBorrowTagMem := by
    intro h
    have h' : false = true := h.2.2.2.2.2.2.2.2.1
    cases h'
  have hRootLocOk : RootEntryMemory rootLocalBorrowMem :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRootLocForBad : ¬ RootEntryMemoryFor readRefClean rootLocalBorrowMem := by
    intro h
    have h' : false = true := h.2.2.1
    cases h'
  have hSmugTrait : ¬ RootEntryMemoryFor readRefClean smuggledTraitImplMem := by
    intro h
    have h' := h.2.1
    cases h'
  have hSmugFn : ¬ RootEntryMemory smuggledFnPtrMem := by
    intro h
    have h' := h.2.2.2.2.2.1
    cases h'
  have hBadGlob : ¬ RootEntryMemory badGlobalMem := by
    intro h
    have h' : false = true := h.2.2.2.2.2.2.2.2.2.1
    cases h'
  refine ⟨rfl, hNoCeil, ?_, hBadTag, hDupTag, hRootLocOk, hRootLocForBad,
    hSmugTrait, (fun _ _ hR => rootEntryMemoryFor_effective_traitImpls hR),
    hSmugFn, hBadGlob⟩
  intro e hOnlyNoCeil hRef
  rcases hRef with ⟨_, _, _, _, q, hDom, _, hWPre, _⟩
  have hEq : q.2 = noCeilingMem := hOnlyNoCeil q hWPre
  exact hNoCeil (hEq ▸ hDom.2.2.2.1)

/-! ### 5h. Closing the `.ambientFrame` Bypass on `DualPolarWitness` -/

/-- Ill-formed `CapturedMir` body with empty `basicBlocks` (`wellFormed = false`). -/
def garbageIllFormedBody : CapturedMir :=
  mkBody "crate::garbage" 0 [] []

/-- Abstract unbacked ambient-frame perturbation witness. -/
def unbackedAmbientRefute : AmbientFrameRefuteWitness ambientPre ambientFramePost where
  args := ambientArgs
  mem₀ := ambientInitMem
  retVal := u32Val 42
  mem₁ := ambientInitMem
  mem₁' := ambientCorruptedMem
  h_root := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  h_pre := ⟨rfl, rfl⟩
  h_ok := ⟨rfl, rfl⟩
  h_mem_ne := fun hEq => by
    have hS := congrArg (fun m : Memory => Trusted.Sequence.get? m.callerLocals 4) hEq
    change (some (.init (u32Val 0)) : Option LocalSlot) = some (.init (u32Val 99)) at hS
    injection hS with hSlot
    injection hSlot with hVal
    exact u32Val_ne_of_beq_false (a := 0) (b := 99) rfl hVal
  h_bad := fun hP => by
    have hSlotEq := hP.2
    change (some (.init (u32Val 0)) : Option LocalSlot) = some (.init (u32Val 99)) at hSlotEq
    injection hSlotEq with hSlot
    injection hSlot with hVal
    exact u32Val_ne_of_beq_false (a := 0) (b := 99) rfl hVal

/-- Unbacked `.ambientFrame` bundle paired with an ill-formed `garbageIllFormedBody`. -/
def dualPolarAmbientIllFormed :
    DualPolarWitness readRefClean garbageIllFormedBody [] ambientPre ambientFramePost where
  admitWitness := readRefCleanAdmitFrame
  refuteWitness := .ambientFrame unbackedAmbientRefute

/-- Unbacked `.ambientFrame` bundle reusing `readRefClean` as its own "mutant". -/
def dualPolarAmbientSameBody :
    DualPolarWitness readRefClean readRefClean [] ambientPre ambientFramePost where
  admitWitness := readRefCleanAdmitFrame
  refuteWitness := .ambientFrame unbackedAmbientRefute

/-- Unbacked `.ambientFrame` bundle whose perturbation is on a DIFFERENT entry
input than `admitWitness`. -/
def dualPolarAmbientWrongInput :
    DualPolarWitness clampAddGood garbageIllFormedBody [] clampAddPre clampAddPost where
  admitWitness := clampAddAdmitNormal
  refuteWitness := .ambientFrame
    { args := [u32Val u32MaxBits, u32Val 5]
      mem₀ := initMemoryOfBody clampAddGood
      retVal := u32Val u32MaxBits
      mem₁ := initMemoryOfBody clampAddGood
      mem₁' := ambientCorruptedMem
      h_root := (rootEntryMemoryFor_initMemoryOfBody (body := clampAddGood) rfl True.intro).1
      h_pre := clampAddAdmitOverflow.h_pre
      h_ok := clampAddAdmitOverflow.h_post
      h_mem_ne := fun hEq => by
        have hS := congrArg (fun m : Memory => m.callerLocals) hEq
        cases hS
      h_bad := fun hP => by
        have hS := hP.1
        cases hS }

/-- Genuine mutant-backed dual-polar witness for `readRefCorruptAmbientMut`,
built via `ConcreteRefuteWitness.ofAmbientMutant`. -/
def dualPolarAmbientMutantBacked :
    DualPolarWitness readRefClean readRefCorruptAmbientMut [] ambientPre ambientFramePost where
  admitWitness := readRefCleanAdmitFrame
  refuteWitness := ConcreteRefuteWitness.ofAmbientMutant readRefCleanAdmitFrame
    (bodyMut := readRefCorruptAmbientMut) (fuelMut := 8)
    (mem₁' := ambientCorruptedMem) (trMut := [])
    rfl rfl ⟨mutRefU32_valid _, mutRefU32_valid _, True.intro⟩
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩ rfl
    unbackedAmbientRefute.h_bad

/-- Test 18: `PostDiscriminatingAt`, `MutantBacked`, and `StronglyPostAdequate`
close the `.ambientFrame` ill-formed-body, same-body, and mismatched-input
bypasses (pure `[propext]`). -/
theorem test_dualPolar_stronglyPostAdequate_blocks_ambientFrame_bypass :
    garbageIllFormedBody.wellFormed = false ∧
    ¬ dualPolarAmbientWrongInput.PostAdequate ∧
    ¬ dualPolarAmbientIllFormed.MutantBacked ∧
    ¬ dualPolarAmbientIllFormed.StronglyPostAdequate ∧
    ¬ dualPolarAmbientSameBody.MutantBacked ∧
    ¬ dualPolarAmbientSameBody.StronglyPostAdequate ∧
    dualPolarAmbientMutantBacked.StronglyPostAdequate ∧
    (readRefCorruptAmbientMut.wellFormed = true ∧
      readRefCorruptAmbientMut ≠ readRefClean) ∧
    clampAddDualPolarWrongRet.StronglyPostAdequate := by
  have hWrongInput : ¬ dualPolarAmbientWrongInput.PostAdequate := by
    intro hAt
    have hEq : ([u32Val u32MaxBits, u32Val 5], initMemoryOfBody clampAddGood) =
        ([u32Val 10, u32Val 32], initMemoryOfBody clampAddGood) := hAt
    injection hEq with hArgs _
    injection hArgs with hHd _
    exact u32Val_ne_of_beq_false (a := u32MaxBits) (b := 10) rfl hHd
  have hStrongAmb : dualPolarAmbientMutantBacked.StronglyPostAdequate :=
    ⟨rfl, True.intro, True.intro⟩
  have hStrongClamp : clampAddDualPolarWrongRet.StronglyPostAdequate :=
    ⟨rfl, True.intro, True.intro⟩
  exact ⟨rfl, hWrongInput,
    (fun h => h), (fun h => h.2.1),
    (fun h => h), (fun h => h.2.1),
    hStrongAmb,
    dualPolarAmbientMutantBacked.bodies_ne_and_wf_of_stronglyPostAdequate hStrongAmb,
    hStrongClamp⟩

/-! ### 5i. `unsafe fn` `safetyPre` Gating & Malformed `prog.callees` Rejection -/

/-- Well-behaved `unsafe fn add_unchecked(x: u32, y: u32) -> u32`: UB-free for
every `(x, y)` satisfying `x + y < 2^32`, while caller overflow misuse hits UB. -/
def addUncheckedSafeBody : CapturedMir :=
  mkBody "crate::arith::add_unchecked" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "x"),
      mkDecl tyU32 (some "y") ]
    [ mkBb
        [ mkStmt (.assign (loc 0) (.binaryOp .addUnchecked (.copy (loc 1)) (.copy (loc 2)))) ]
        .return_ ]

/-- Buggy `unsafe fn add_unchecked(x: u32, y: u32) -> u32`: adds an extra `1`
with `addUnchecked`, hitting genuine UB INSIDE `safetyPre` at `(u32Max, 0)`. -/
def addUncheckedBuggyBody : CapturedMir :=
  mkBody "crate::arith::add_unchecked" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "x"),
      mkDecl tyU32 (some "y"),
      mkDecl tyU32 (some "sum") ]
    [ mkBb
        [ mkStmt (.storageLive 3),
          mkStmt (.assign (loc 3) (.binaryOp .addUnchecked (.copy (loc 1)) (.copy (loc 2)))),
          mkStmt (.assign (loc 0) (.binaryOp .addUnchecked (.copy (loc 3)) (u32ConstOp 1))),
          mkStmt (.storageDead 3) ]
        .return_ ]

def isUnsafeAddUnchecked (b : CapturedMir) : Bool :=
  b.defPath == "crate::arith::add_unchecked"

def unsafeAddExecModel :
    ExecutionModel ConcreteMirProgram CapturedMir Nat (List Value × Memory) Value Memory :=
  v2026ConcreteExecModelWithUnsafe isUnsafeAddUnchecked

/-- Symbolic concrete execution of `unsafe fn addUncheckedSafeBody` across ALL
safe `(x, y)` inputs with `x + y < 2^32` and all borrow-free root memories. -/
private theorem addUncheckedSafeBody_exec_safe (x y : Nat) (mem : Memory)
    (hNoOvf : Nat.add x y < scalarModulus 4)
    (hRoot : RootEntryMemory mem) (hBorNil : mem.borrows = []) :
    execMirConcreteWithCallees 4 addUncheckedSafeBody [] [u32Val x, u32Val y] mem =
      .returned (u32Val (Nat.add x y)) mem [] := by
  cases mem with
  | mk nextAllocId globals borrows nextTag callees traitImpls callStack
       activeCallee activeProtectors nextProtector callerLocals fnPtrs
       exposedAllocIds rootUnwindCeiling =>
    rcases hRoot with ⟨hAc, hCs, hAp, _⟩
    dsimp only at hAc hCs hAp hBorNil
    subst hAc
    subst hCs
    subst hAp
    subst hBorNil
    have hBle : Nat.ble (scalarModulus 4) (Nat.add x y) = false :=
      ble_eq_false_of_lt hNoOvf
    let midMem : Memory :=
      { nextAllocId := nextAllocId, globals := globals, borrows := [],
        nextTag := nextTag, callees := callees, traitImpls := traitImpls,
        callStack := [], activeCallee := none, activeProtectors := [],
        nextProtector := nextProtector, callerLocals := callerLocals,
        fnPtrs := fnPtrs, exposedAllocIds := exposedAllocIds,
        rootUnwindCeiling := rootUnwindCeiling }
    let midSt : MirExecState :=
      .running { frame := { blockIdx := 0, stmtIdx := 1,
                            locals := [.init (u32Val (Nat.add x y)),
                                       .init (u32Val x), .init (u32Val y)] },
                 memory := midMem }
    have hRv :
        evalRvalue [.uninit, .init (u32Val x), .init (u32Val y)]
          (.binaryOp .addUnchecked (.copy (loc 1)) (.copy (loc 2)))
          midMem addUncheckedSafeBody.localDecls addUncheckedSafeBody.layouts =
        .ok (u32Val (Nat.add x y))
          [.uninit, .init (u32Val x), .init (u32Val y)] midMem := by
      change ((match Nat.ble (scalarModulus 4) (Nat.add x y) with
        | true => .ub
        | false => .ok (u32Val (Nat.add x y))
            [.uninit, .init (u32Val x), .init (u32Val y)] midMem) : RvalueEvalResult) = _
      rw [hBle]
    have hStep1 :
        stepMirState addUncheckedSafeBody
          (.running (initMachineStateWithMemoryAndCallees addUncheckedSafeBody
            [u32Val x, u32Val y] midMem [])) = .tau midSt := by
      change evalStmt
        { frame := { blockIdx := 0, stmtIdx := 0,
                     locals := [.uninit, .init (u32Val x), .init (u32Val y)] },
          memory := midMem }
        (mkStmt (.assign (loc 0) (.binaryOp .addUnchecked (.copy (loc 1)) (.copy (loc 2)))))
        addUncheckedSafeBody.localDecls addUncheckedSafeBody.layouts = .tau midSt
      dsimp only [evalStmt, mkStmt]
      rw [hRv]
      rfl
    dsimp only [execMirConcreteWithCallees, execMirConcreteFromMachine]
    rw [execMirConcreteFromState_step_tau hStep1]
    rfl

/-- Test 19: `v2026ConcreteExecModelWithUnsafe` enforces `prog.callees`
well-formedness and genuine `unsafe fn` `safetyPre` gating (pure `[propext]`):
- `v2026ConcreteExecModel.programAdmitted` rejects malformed `prog.callees`;
- `addUncheckedSafeBody` satisfies BOTH `BodySatisfiesEntry` AND
  `EnvelopeTheorem` under `unsafeAddExecModel` with `safetyPre := x + y < 2^32`;
- caller overflow misuse `(u32Max, 1)` triggers `.faulted .ub []` in raw
  execution yet CANNOT establish `BodyRefutesUB` (blocked by `safetyPre`);
- `addUncheckedBuggyBody` hits `.faulted .ub []` at `(u32Max, 0)` INSIDE
  `safetyPre`, establishing genuine `BodyRefutesUB`. -/
theorem test_unsafe_fn_safetyPre_and_malformed_callees :
    let gaps : List DisclosedGap :=
      [.unbridgedSemantics "v2026_06_01_concrete_mir",
       unsafeFnClassificationGapFor "crate::arith::add_unchecked"]
    let safePre : (List Value × Memory) → Prop :=
      fun q => ∃ x y : Nat, Nat.add x y < scalarModulus 4 ∧
        q.1 = [u32Val x, u32Val y] ∧ q.2.borrows = []
    let unsafeAddEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::arith::add_unchecked"
        sig := 2
        contract :=
          { safetyPre := safePre
            behaviorPre := fun _ => True
            postReturn := fun q r m =>
              (∀ x y : Nat, q.1 = [u32Val x, u32Val y] → r = u32Val (Nat.add x y)) ∧
              m = q.2
            effects := { terminates := true, noUnwind := true, noAbort := true } } }
    let misuseRefEntry : RefutationEntry Nat (List Value × Memory) :=
      { identity := "crate::arith::add_unchecked"
        sig := 2
        safetyPre := safePre
        witnessPre := fun q => q.1 = [u32Val u32MaxBits, u32Val 1] }
    let genuineUnsafeUbRefEntry : RefutationEntry Nat (List Value × Memory) :=
      { identity := "crate::arith::add_unchecked"
        sig := 2
        safetyPre := safePre
        witnessPre := fun q => q.1 = [u32Val u32MaxBits, u32Val 0] ∧ q.2.borrows = [] }
    v2026ConcreteExecModel.programAdmitted
      { bodies := [addOneGoodSilent], callees := [garbageIllFormedBody] } = false ∧
    BodySatisfiesEntry unsafeAddExecModel
      { bodies := [addUncheckedSafeBody], callees := [] } 0 gaps
      addUncheckedSafeBody unsafeAddEntry ∧
    EnvelopeTheorem
      (mkEnvelope unsafeAddExecModel
        { bodies := [addUncheckedSafeBody], callees := [] }
        [unsafeAddEntry] [] [] [.forallSafety, .termination] gaps) ∧
    execMirConcreteWithCallees 8 addUncheckedSafeBody []
      [u32Val u32MaxBits, u32Val 1] (initMemoryOfBody addUncheckedSafeBody) =
      .faulted .ub [] ∧
    ¬ BodyRefutesUB unsafeAddExecModel
        { bodies := [addUncheckedSafeBody], callees := [] } 0 gaps
        addUncheckedSafeBody misuseRefEntry ∧
    BodyRefutesUB unsafeAddExecModel
      { bodies := [addUncheckedBuggyBody], callees := [] } 0 gaps
      addUncheckedBuggyBody genuineUnsafeUbRefEntry := by
  intro gaps safePre unsafeAddEntry misuseRefEntry genuineUnsafeUbRefEntry
  have hSafeSat :
      BodySatisfiesEntry unsafeAddExecModel
        { bodies := [addUncheckedSafeBody], callees := [] } 0 gaps
        addUncheckedSafeBody unsafeAddEntry := by
    refine ⟨rfl, rfl, rfl,
      (fun g hg => by
        have hg' : g ∈ [unsafeFnClassificationGapFor "crate::arith::add_unchecked"] := hg
        cases hg' with
        | head _ => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ hTl => cases hTl),
      ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · intro ⟨args, mem⟩ ⟨_, _, _, hRoot⟩ hEffSafe
      rcases hEffSafe rfl with ⟨x, y, hNoOvf, hArgsEq, hBorNil⟩
      subst hArgsEq
      have hExec4 := addUncheckedSafeBody_exec_safe x y mem hNoOvf hRoot.1 hBorNil
      refine ⟨?_, ?_⟩
      · intro ⟨fuel, fk, tr, hFault⟩
        have hEq := execMirConcreteWithCallees_det
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hExec4 hFault
        cases hEq
      · intro ⟨fuel, req, tr, hExt⟩
        have hEq := execMirConcreteWithCallees_det
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hExec4 hExt
        cases hEq
    · intro ⟨args, mem⟩ ⟨_, _, _, hRoot⟩ ⟨hEffSafe, _⟩
      rcases hEffSafe rfl with ⟨x, y, hNoOvf, hArgsEq, hBorNil⟩
      subst hArgsEq
      have hExec4 := addUncheckedSafeBody_exec_safe x y mem hNoOvf hRoot.1 hBorNil
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _ hDiv
        have hOut := hDiv 4
        dsimp only [unsafeAddExecModel, v2026ConcreteExecModelWithUnsafe] at hOut
        rw [hExec4] at hOut
        cases hOut
      · intro r m ⟨fuel, tr, hRet⟩
        have hEq := execMirConcreteWithCallees_det
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hRet hExec4
        injection hEq with hR hM _
        subst hR
        subst hM
        refine ⟨⟨⟨Nat.add x y, hNoOvf, rfl⟩, rfl⟩, fun x' y' hXY => ?_, rfl⟩
        injection hXY with hX hTl
        injection hTl with hY _
        injection hX with hScX
        injection hY with hScY
        injection hScX with hBX _
        injection hScY with hBY _
        subst hBX
        subst hBY
        rfl
      · intro m ⟨fuel, tr, hPan⟩
        have hEq := execMirConcreteWithCallees_det
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hPan hExec4
        cases hEq
      · intro m ⟨fuel, tr, hAb⟩
        have hEq := execMirConcreteWithCallees_det
          (fun h => ConcreteOutcome.noConfusion h)
          (fun h => ConcreteOutcome.noConfusion h)
          hAb hExec4
        cases hEq
    · exact Or.inl ⟨([u32Val 10, u32Val 32], initMemoryOfBody addUncheckedSafeBody),
        ⟨rfl, rfl, ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩,
          rootEntryMemoryFor_initMemoryOfBody rfl True.intro⟩,
        ⟨fun _ => ⟨10, 32, Nat.le_of_ble_eq_true rfl, rfl, rfl⟩, True.intro⟩⟩
  have hSafeEnv :
      EnvelopeTheorem
        (mkEnvelope unsafeAddExecModel
          { bodies := [addUncheckedSafeBody], callees := [] }
          [unsafeAddEntry] [] [] [.forallSafety, .termination] gaps) := by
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
      | head _ => exact ⟨0, addUncheckedSafeBody, rfl, hSafeSat⟩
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
  have hMisuseBlocked :
      ¬ BodyRefutesUB unsafeAddExecModel
          { bodies := [addUncheckedSafeBody], callees := [] } 0 gaps
          addUncheckedSafeBody misuseRefEntry :=
    not_bodyRefutesUB_of_unsafe_safetyPre_blocks
      (isUnsafe := isUnsafeAddUnchecked) rfl
      (fun q _ hSafe hWPre _ => by
        dsimp only [misuseRefEntry, safePre] at hWPre hSafe
        rcases hSafe with ⟨x, y, hLt, hArgsEq, _⟩
        have hEq : [u32Val u32MaxBits, u32Val 1] = [u32Val x, u32Val y] :=
          hWPre.symm.trans hArgsEq
        injection hEq with hX hTl
        injection hTl with hY _
        injection hX with hScX
        injection hY with hScY
        injection hScX with hBX _
        injection hScY with hBY _
        subst hBX
        subst hBY
        exact Nat.not_lt_of_ge (Nat.le_of_ble_eq_true rfl) hLt)
  have hBuggyUbRef :
      BodyRefutesUB unsafeAddExecModel
        { bodies := [addUncheckedBuggyBody], callees := [] } 0 gaps
        addUncheckedBuggyBody genuineUnsafeUbRefEntry :=
    bodyRefutesUB_of_execFault_withUnsafe
      (isUnsafe := isUnsafeAddUnchecked) (fuel := 12)
      (args := [u32Val u32MaxBits, u32Val 0])
      (mem₀ := initMemoryOfBody addUncheckedBuggyBody) (tr := [])
      rfl rfl rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryFor_initMemoryOfBody rfl True.intro)
      (fun _ => List.Mem.tail _ (List.Mem.head _))
      (fun _ => ⟨u32MaxBits, 0, Nat.le_of_ble_eq_true rfl, rfl, rfl⟩)
      ⟨rfl, rfl⟩ rfl
  exact ⟨rfl, hSafeSat, hSafeEnv, rfl, hMisuseBlocked, hBuggyUbRef⟩

/-! ### 5j. Loop-Invariant Non-Vacuity & `AmbientFrameNonVacuousExactOn` -/

/-- Second loop-head invariant on `bb1`: loop counter satisfies `i ≤ 3`
(preserved in the lowered obligation while `clLoopHeadTriangular` is dropped). -/
def clLoopHeadBound : LoopInvClause where
  name := "loop_head_counter_le_3"
  headBlock := 1
  inv := fun s =>
    ∃ i : Nat,
      Trusted.Sequence.get? s.frame.locals 3 = some (.init (u32Val i)) ∧ i ≤ 3

private theorem loopAccumGood_maintains_bound :
    LoopInvMaintained loopAccumGood [] clLoopHeadBound [u32Val 3]
      (initMemoryOfBody loopAccumGood) := by
  have g0 : collectHeadsSteps 6 loopAccumGood (isLoopHead 1) loopInitG =
      some (loopSt 0 0 .uninit 1 0, []) := rfl
  have g1 : collectHeadsSteps 5 loopAccumGood (isLoopHead 1) (loopSt 0 0 .uninit 1 0) =
      some (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0, [loopSt 0 0 .uninit 1 0]) := rfl
  have g2 : collectHeadsSteps 5 loopAccumGood (isLoopHead 1)
      (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 0,
        [loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0]) := rfl
  have g3 : collectHeadsSteps 5 loopAccumGood (isLoopHead 1)
      (loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some (loopSt 6 3 (.init (.scalar ⟨1, 1⟩)) 1 0,
        [loopSt 3 2 (.init (.scalar ⟨1, 1⟩)) 1 0]) := rfl
  have gEnd : collectHeadsToEnd 12 loopAccumGood (isLoopHead 1)
      (loopSt 6 3 (.init (.scalar ⟨1, 1⟩)) 1 0) =
      some [loopSt 6 3 (.init (.scalar ⟨1, 1⟩)) 1 0] := rfl
  show HeadInvOnRun loopAccumGood (isLoopHead 1) clLoopHeadBound.onState loopInitG
  exact headInvOnRun_of_collectHeadsSteps g0 True.intro
    (headInvOnRun_of_collectHeadsSteps g1 ⟨⟨0, rfl, Nat.le_of_ble_eq_true rfl⟩, True.intro⟩
      (headInvOnRun_of_collectHeadsSteps g2 ⟨⟨1, rfl, Nat.le_of_ble_eq_true rfl⟩, True.intro⟩
        (headInvOnRun_of_collectHeadsSteps g3 ⟨⟨2, rfl, Nat.le_of_ble_eq_true rfl⟩, True.intro⟩
          (headInvOnRun_of_collectHeadsToEnd gEnd ⟨⟨3, rfl, Nat.le_of_ble_eq_true rfl⟩, True.intro⟩))))

private theorem loopAccumMutBrokenInv_maintains_bound :
    LoopInvMaintained loopAccumMutBrokenInv [] clLoopHeadBound [u32Val 3]
      (initMemoryOfBody loopAccumGood) := by
  have b0 : collectHeadsSteps 7 loopAccumMutBrokenInv (isLoopHead 1) loopInitB =
      some (loopStB 0 0 .uninit .uninit 1 0, []) := rfl
  have b1 : collectHeadsSteps 6 loopAccumMutBrokenInv (isLoopHead 1)
      (loopStB 0 0 .uninit .uninit 1 0) =
      some (loopStB 3 1 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 3)) 1 0,
        [loopStB 0 0 .uninit .uninit 1 0]) := rfl
  have b2 : collectHeadsSteps 6 loopAccumMutBrokenInv (isLoopHead 1)
      (loopStB 3 1 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 3)) 1 0) =
      some (loopStB 5 2 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 2)) 1 0,
        [loopStB 3 1 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 3)) 1 0]) := rfl
  have b3 : collectHeadsSteps 6 loopAccumMutBrokenInv (isLoopHead 1)
      (loopStB 5 2 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 2)) 1 0) =
      some (loopStB 6 3 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 1)) 1 0,
        [loopStB 5 2 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 2)) 1 0]) := rfl
  have bEnd : collectHeadsToEnd 14 loopAccumMutBrokenInv (isLoopHead 1)
      (loopStB 6 3 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 1)) 1 0) =
      some [loopStB 6 3 (.init (.scalar ⟨1, 1⟩)) (.init (u32Val 1)) 1 0] := rfl
  show HeadInvOnRun loopAccumMutBrokenInv (isLoopHead 1) clLoopHeadBound.onState loopInitB
  exact headInvOnRun_of_collectHeadsSteps b0 True.intro
    (headInvOnRun_of_collectHeadsSteps b1 ⟨⟨0, rfl, Nat.le_of_ble_eq_true rfl⟩, True.intro⟩
      (headInvOnRun_of_collectHeadsSteps b2 ⟨⟨1, rfl, Nat.le_of_ble_eq_true rfl⟩, True.intro⟩
        (headInvOnRun_of_collectHeadsSteps b3 ⟨⟨2, rfl, Nat.le_of_ble_eq_true rfl⟩, True.intro⟩
          (headInvOnRun_of_collectHeadsToEnd bEnd ⟨⟨3, rfl, Nat.le_of_ble_eq_true rfl⟩, True.intro⟩))))

/-- Test 20: Loop-invariant non-vacuity (`LoopInvNonVacuouslyMaintained`,
`LoopHeadVisitedTwice`, `ConjoinLoopInvs`) and `AmbientFrameNonVacuousExactOn`
negative/positive controls (pure `[propext]`). -/
theorem test_loopInv_nonVacuity_and_ambientFrameNonVacuousExactOn :
    let clFalse : LoopInvClause := { name := "false", headBlock := 1, inv := fun _ => False }
    let clTrue0 : LoopInvClause := { name := "true", headBlock := 0, inv := fun _ => True }
    let clDead : LoopInvClause := { name := "dead", headBlock := 99, inv := fun _ => False }
    let declaredInvs : List LoopInvClause := [clLoopHeadBound, clLoopHeadTriangular]
    let loweredInvs : List LoopInvClause := [clLoopHeadBound]
    ¬ LoopInvNonVacuouslyMaintained clampAddMutUb [] clFalse
        [u32Val u32MaxBits, u32Val 1] (initMemoryOfBody clampAddMutUb) ∧
    ¬ LoopInvNonVacuouslyMaintained clampAddMutUb [] clTrue0
        [u32Val u32MaxBits, u32Val 1] (initMemoryOfBody clampAddMutUb) ∧
    ¬ LoopInvNonVacuouslyMaintained extCallOnly [] clTrue0 [] emptyMemory ∧
    ¬ LoopInvNonVacuouslyMaintained addOneGoodSilent [] clDead
        [u32Val 41] (initMemoryOfBody addOneGoodSilent) ∧
    LoopHeadVisitedTwice loopAccumGood [] 1 [u32Val 3] (initMemoryOfBody loopAccumGood) ∧
    ConjoinLoopInvs loopAccumGood [] loweredInvs [u32Val 3] (initMemoryOfBody loopAccumGood) ∧
    ConjoinLoopInvs loopAccumMutBrokenInv [] loweredInvs [u32Val 3] (initMemoryOfBody loopAccumGood) ∧
    ¬ ConjoinLoopInvs loopAccumMutBrokenInv [] declaredInvs [u32Val 3] (initMemoryOfBody loopAccumGood) ∧
    ¬ clLoopHeadTriangular ∈ loweredInvs ∧
    ¬ AmbientFrameNonVacuousExactOn (fun m : Memory => m.callerLocals)
        (fun _ _ => False) ambientExactFramePost ∧
    ¬ AmbientFrameNonVacuousExactOn (fun m : Memory => m.callerLocals)
        ambientPre (fun _ _ _ _ => False) ∧
    ¬ AmbientFrameNonVacuousExactOn (fun _ : Memory => PUnit.unit)
        ambientPre ambientExactFramePost ∧
    ¬ AmbientFrameNonVacuousExactOn (fun m : Memory => m.callerLocals)
        ambientPre (fun _ m₀ _ m₁ => m₁.callerLocals = m₀.callerLocals) ∧
    AmbientFrameNonVacuousExactOn (fun m : Memory => m.callerLocals)
      ambientPre ambientExactFramePost ∧
    ¬ ForwardOutputInsensitive
        (fun p : List Value × Memory => ambientPre p.1 p.2)
        (fun (p : List Value × Memory) (q : Value × Memory) =>
          ambientExactFramePost p.1 p.2 q.1 q.2) := by
  intro clFalse clTrue0 clDead declaredInvs loweredInvs
  have hNoVisit99 : ¬ LoopHeadVisited addOneGoodSilent [] 99 [u32Val 41]
      (initMemoryOfBody addOneGoodSilent) := by
    have hInv : HeadInvOnRun addOneGoodSilent (isLoopHead 99) (fun _ => False)
        (.running (initMachineStateWithMemoryAndCallees addOneGoodSilent
          [u32Val 41] (initMemoryOfBody addOneGoodSilent) [])) :=
      headInvOnRun_of_collectHeadsToEnd (fuel := 8) (hs := []) rfl True.intro
    rintro ⟨s, hReach, hHead⟩
    exact hInv (.running s) hReach hHead
  have hTwice : LoopHeadVisitedTwice loopAccumGood [] 1 [u32Val 3]
      (initMemoryOfBody loopAccumGood) :=
    ⟨{ frame := { locals := [.uninit, .init (u32Val 3), .init (u32Val 0),
                             .init (u32Val 0), .uninit],
                  blockIdx := 1, stmtIdx := 0 }
       memory := initMemoryOfBody loopAccumGood },
     { frame := { locals := [.uninit, .init (u32Val 3), .init (u32Val 1),
                             .init (u32Val 1), .init (.scalar ⟨1, 1⟩)],
                  blockIdx := 1, stmtIdx := 0 }
       memory := initMemoryOfBody loopAccumGood },
     concreteRun_of_collectHeadsSteps
       (show collectHeadsSteps 6 loopAccumGood (isLoopHead 1) loopInitG =
         some (loopSt 0 0 .uninit 1 0, []) from rfl),
     rfl,
     concreteRun_of_collectHeadsSteps
       (show collectHeadsSteps 5 loopAccumGood (isLoopHead 1) (loopSt 0 0 .uninit 1 0) =
         some (loopSt 1 1 (.init (.scalar ⟨1, 1⟩)) 1 0, [loopSt 0 0 .uninit 1 0]) from rfl),
     rfl,
     fun hEq => by
       have hLoc := congrArg (fun ms : MachineState => Trusted.Sequence.get? ms.frame.locals 3) hEq
       change (some (.init (u32Val 0)) : Option LocalSlot) = some (.init (u32Val 1)) at hLoc
       injection hLoc with hSlot
       injection hSlot with hVal
       exact u32Val_ne_of_beq_false (a := 0) (b := 1) rfl hVal⟩
  have hLoweredSub : ∀ cl, cl ∈ loweredInvs → cl ∈ declaredInvs := by
    intro cl hCl
    dsimp only [loweredInvs] at hCl
    cases hCl with
    | head _ => exact List.Mem.head _
    | tail _ hTl => cases hTl
  have hListGap := kani5238_dropped_loop_invariant_list_gap
    loopAccumAdmitDeclared (List.Mem.tail _ (List.Mem.head _)) hLoweredSub
    loopAccumGood_visits_head
    ⟨loopAccumGood_maintains_bound, loopAccumGood_maintains_loopInv, True.intro⟩
    loopAccumMutBrokenInvAdmitDeclared rfl rfl
    ⟨loopAccumMutBrokenInv_maintains_bound, True.intro⟩
    loopAccumMutBrokenInvViolation
  have hAmbNe : ambientCorruptedMem.callerLocals ≠ ambientInitMem.callerLocals :=
    localSlots_ne_of_get?_ne 4 (fun h => by
      change (some (.init (u32Val 0)) : Option LocalSlot) = some (.init (u32Val 99)) at h
      injection h with hSlot
      injection hSlot with hVal
      exact u32Val_ne_of_beq_false (a := 0) (b := 99) rfl hVal)
  have hNVExact : AmbientFrameNonVacuousExactOn (fun m : Memory => m.callerLocals)
      ambientPre ambientExactFramePost :=
    ⟨(fun _ _ _ _ _ _ h₁ h₂ => h₂.2.trans h₁.2.symm),
     ⟨ambientArgs, ambientInitMem, u32Val 42, ambientInitMem, ambientCorruptedMem,
       ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hAmbNe⟩,
     ⟨ambientArgs, ambientInitMem, ambientInitMem, u32Val 42, u32Val 99,
       ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
       fun hP => u32Val_ne_of_beq_false (a := 99) (b := 42) rfl hP.1⟩⟩
  have hAdeq := ambientFrameNonVacuousExactOn_implies_adequacy hNVExact
  exact ⟨not_loopInvNonVacuouslyMaintained_of_false_inv (fun _ h => h),
    not_loopInvNonVacuouslyMaintained_of_execFault (fuel := 8) (fk := .ub) (tr := []) rfl,
    not_loopInvNonVacuouslyMaintained_of_execExternalCall (fuel := 1)
      (req := { defPath := "ext::oracle", typeArgs := [], args := [], memory := emptyMemory })
      (tr := []) rfl,
    not_loopInvNonVacuouslyMaintained_of_unvisited_head hNoVisit99,
    hTwice,
    hListGap.2.1, hListGap.2.2.1, hListGap.2.2.2.2.1, hListGap.2.2.2.2.2.1,
    not_ambientFrameNonVacuousExactOn_of_unsat_pre (fun ⟨_, hF⟩ => hF),
    not_ambientFrameNonVacuousExactOn_of_unsat_post (fun _ _ _ _ _ hF => hF),
    not_ambientFrameNonVacuousExactOn_of_const_obs (fun _ _ => rfl),
    not_ambientFrameNonVacuousExactOn_of_returnBlind (fun _ _ _ _ _ _ hOk => hOk),
    hNVExact, hAdeq.2.2.2.2⟩

/-! ### 5k. Interprocedural Linked Callee Execution & Loop-Head Isolation -/

/-- Linked callee body (`crate::helper::step`) with its OWN `bb1` block so we
can test both interprocedural `TerminatorKind.call` push/pop AND root-frame
`isLoopHead 1` isolation. -/
def helperStepGood : CapturedMir :=
  mkBody "crate::helper::step" 1
    [ mkDecl tyU32 (some "ret"), mkDecl tyU32 (some "x") ]
    [ mkBb [] (.goto 1),
      mkBb [ mkStmt (.assign (loc 0) (.binaryOp .add (.copy (loc 1)) (u32ConstOp 1))) ]
        .return_ ]

/-- Mutated linked callee (`x + 2` instead of `x + 1`). -/
def helperStepMut : CapturedMir :=
  mkBody "crate::helper::step" 1
    [ mkDecl tyU32 (some "ret"), mkDecl tyU32 (some "x") ]
    [ mkBb [] (.goto 1),
      mkBb [ mkStmt (.assign (loc 0) (.binaryOp .add (.copy (loc 1)) (u32ConstOp 2))) ]
        .return_ ]

/-- Root caller body calling linked callee `crate::helper::step` and returning
through its own `bb1`. -/
def callerCallHelper : CapturedMir :=
  let stepFnTy : Ty := { kind := .fnDef "crate::helper::step" [], layoutIdx := 0 }
  let stepFnOp : Operand := .constant { ty := stepFnTy, val := .zeroSized }
  mkBody "crate::caller::call_step" 1
    [ mkDecl tyU32 (some "ret"), mkDecl tyU32 (some "x") ]
    [ mkBb [] (.call stepFnOp [.copy (loc 1)] (loc 0) (some 1) .continue_),
      mkBb [] .return_ ]

def interprocPre (args : List Value) (mem : Memory) : Prop :=
  args = [u32Val 41] ∧ mem = initMemoryOfBody callerCallHelper

def interprocPost (_args : List Value) (_mem₀ : Memory) (retVal : Value)
    (_mem₁ : Memory) : Prop :=
  retVal = u32Val 42

/-- Positive `Coins` witness exercising real interprocedural `callees := [helperStepGood]`. -/
def callerCallHelperAdmit :
    ConcreteAdmitWitness callerCallHelper [helperStepGood] interprocPre interprocPost where
  fuel := 16
  args := [u32Val 41]
  mem₀ := initMemoryOfBody callerCallHelper
  retVal := u32Val 42
  mem₁ := { initMemoryOfBody callerCallHelper with
            callees := [helperStepGood], activeCallee := some callerCallHelper }
  trace := []
  h_wf := rfl
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, ⟨True.intro, True.intro⟩⟩
  h_pre := ⟨rfl, rfl⟩
  h_exec := rfl
  h_post := rfl

/-- Test 21: Real interprocedural linked-callee execution (`callees ≠ []`),
`isLoopHead` isolation from callee frames (`callStack ≠ []`) AND preservation
across callee returns (`callStack = [], activeCallee = some callerCallHelper`),
and callee-mutant `EnvelopeTheorem` refutation (pure `[propext]`). -/
theorem test_interprocedural_linked_callee_admit_refute_and_loopHead_isolation :
    let gaps : List DisclosedGap := [.unbridgedSemantics "v2026_06_01_concrete_mir"]
    let callerEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::caller::call_step"
        sig := 1
        contract :=
          { behaviorPre := fun q => interprocPre q.1 q.2
            postReturn := fun q r m => interprocPost q.1 q.2 r m
            effects := { terminates := true, noUnwind := true, noAbort := true } } }
    let clRootBb1 : LoopInvClause :=
      { name := "root_bb1_ret_eq_42"
        headBlock := 1
        inv := fun s =>
          Trusted.Sequence.get? s.frame.locals 0 = some (.init (u32Val 42)) }
    allBodiesWellFormed [helperStepGood] = true ∧
    allBodiesWellFormed [helperStepMut] = true ∧
    execMirConcreteWithCallees 16 callerCallHelper [helperStepGood]
      [u32Val 41] (initMemoryOfBody callerCallHelper) =
      .returned (u32Val 42)
        { initMemoryOfBody callerCallHelper with
          callees := [helperStepGood], activeCallee := some callerCallHelper } [] ∧
    execMirConcreteWithCallees 16 callerCallHelper [helperStepMut]
      [u32Val 41] (initMemoryOfBody callerCallHelper) =
      .returned (u32Val 43)
        { initMemoryOfBody callerCallHelper with
          callees := [helperStepMut], activeCallee := some callerCallHelper } [] ∧
    LoopInvNonVacuouslyMaintained callerCallHelper [helperStepGood] clRootBb1
      [u32Val 41] (initMemoryOfBody callerCallHelper) ∧
    Nonempty (ConcreteRefuteWitness callerCallHelper [helperStepMut]
      interprocPre interprocPost) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [callerCallHelper], callees := [helperStepMut] }
          [callerEntry] [] [] [.forallSafety, .termination] gaps) := by
  intro gaps callerEntry clRootBb1
  let rootBb1State : MachineState :=
    { frame := { locals := [.init (u32Val 42), .init (u32Val 41)],
                 blockIdx := 1, stmtIdx := 0 }
      memory := { initMemoryOfBody callerCallHelper with
                  callees := [helperStepGood], activeCallee := some callerCallHelper } }
  have hHeads :
      collectHeadsToEnd 16 callerCallHelper (isLoopHead 1)
        (.running (initMachineStateWithMemoryAndCallees callerCallHelper
          [u32Val 41] (initMemoryOfBody callerCallHelper) [helperStepGood])) =
        some [.running rootBb1State] := rfl
  have hMaint :
      LoopInvMaintained callerCallHelper [helperStepGood] clRootBb1
        [u32Val 41] (initMemoryOfBody callerCallHelper) :=
    headInvOnRun_of_collectHeadsToEnd hHeads ⟨rfl, True.intro⟩
  have hVisited :
      LoopHeadVisited callerCallHelper [helperStepGood] 1
        [u32Val 41] (initMemoryOfBody callerCallHelper) :=
    loopHeadVisited_of_collectHeadsToEnd hHeads (List.Mem.head _)
  have hNV :
      LoopInvNonVacuouslyMaintained callerCallHelper [helperStepGood] clRootBb1
        [u32Val 41] (initMemoryOfBody callerCallHelper) :=
    ⟨rfl, rfl, rfl, ⟨u32Val_valid rfl, True.intro⟩,
     ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, ⟨True.intro, True.intro⟩⟩,
     ⟨16, u32Val 42,
       { initMemoryOfBody callerCallHelper with
         callees := [helperStepGood], activeCallee := some callerCallHelper },
       [], rfl⟩,
     hVisited, hMaint⟩
  have hBad43 : ¬ interprocPost [u32Val 41] (initMemoryOfBody callerCallHelper)
      (u32Val 43) { initMemoryOfBody callerCallHelper with
                    callees := [helperStepMut], activeCallee := some callerCallHelper } :=
    fun hEq => u32Val_ne_of_beq_false (a := 43) (b := 42) rfl hEq
  have hRefMut : ConcreteRefuteWitness callerCallHelper [helperStepMut]
      interprocPre interprocPost :=
    ConcreteRefuteWitness.execReturn 16 [u32Val 41] (initMemoryOfBody callerCallHelper)
      (u32Val 43) { initMemoryOfBody callerCallHelper with
                    callees := [helperStepMut], activeCallee := some callerCallHelper } []
      rfl rfl rfl ⟨u32Val_valid rfl, True.intro⟩
      ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, ⟨True.intro, True.intro⟩⟩
      ⟨rfl, rfl⟩ rfl hBad43
  have hNotSat :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel
          { bodies := [callerCallHelper], callees := [helperStepMut] } 0 gaps
          callerCallHelper callerEntry :=
    refute_bodySatisfiesEntry_of_execReturn (fuel := 16)
      (args := [u32Val 41]) (mem₀ := initMemoryOfBody callerCallHelper)
      (retVal' := u32Val 43)
      (mem₁' := { initMemoryOfBody callerCallHelper with
                  callees := [helperStepMut], activeCallee := some callerCallHelper })
      (tr := []) rfl rfl rfl ⟨u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryFor_initMemoryOfBody rfl True.intro) ⟨rfl, rfl⟩ rfl hBad43
  exact ⟨rfl, rfl, rfl, rfl, hNV, ⟨hRefMut⟩,
    refute_singleBody_envelopeTheorem (List.Mem.head _) hNotSat⟩

/-! ### 5l. Out-of-Fuel vs Genuine Divergence, and Per-Item `unsafe` Disclosure -/

/-- Stuck-loop mutant (`kani#5238`-style): the loop body forgets to advance
`i`, so `i < n` holds forever and the loop never exits. Every
partial-correctness contract (even `ensures False`) admits it vacuously. -/
def loopAccumMutStuck : CapturedMir :=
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
      mkBb [] (.goto 1),
      mkBb
        [ mkStmt (.assign (loc 0) (.aggregate .tuple [.copy (loc 2), .copy (loc 3)])),
          mkStmt (.storageDead 4),
          mkStmt (.storageDead 3),
          mkStmt (.storageDead 2) ]
        .return_ ]
    tupleU32U32Layout

/-- Kernel-checked lasso for `loopAccumMutStuck` at `n = 3`: a 9-step stem
reaches the loop head with `cond = true`, and 3 further real steps (compare,
`SwitchInt` branch observation, back-edge `goto`) return to the SAME state. -/
def loopAccumMutStuckDiverges :
    ConcreteDivergeWitness loopAccumMutStuck [] loopAccumPre where
  args := [u32Val 3]
  mem₀ := initMemoryOfBody loopAccumMutStuck
  stemSteps := 9
  cycleSteps := 2
  loopState := loopSt 0 0 (.init (.scalar ⟨1, 1⟩)) 1 0
  stemTrace := [loopEv1]
  cycleTrace := [loopEv1]
  h_wf := rfl
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, True.intro⟩
  h_pre := rfl
  h_stem := rfl
  h_cycle := rfl

/-- Test 22: out-of-fuel vs genuine divergence (pure `[propext]`):
- the stuck-loop mutant exhausts EVERY fuel (lasso), so no `ConcreteAdmitWitness`
  exists on that input for ANY postcondition, and every termination-claiming
  entry is refuted on `v2026ConcreteExecModel`;
- `clampAddGood` is `.outOfFuel` at fuel `1`, but that is merely insufficient
  fuel: it admits NO `ConcreteDivergeWitness` on that input. -/
theorem test_outOfFuel_vs_lasso_divergence_pure :
    (∀ fuel, execMirConcreteWithCallees fuel loopAccumMutStuck [] [u32Val 3]
      (initMemoryOfBody loopAccumMutStuck) = .outOfFuel) ∧
    (∀ (post : List Value → Memory → Value → Memory → Prop)
       (a : ConcreteAdmitWitness loopAccumMutStuck [] loopAccumPre post),
      a.mem₀ = initMemoryOfBody loopAccumMutStuck → False) ∧
    ¬ BodySatisfiesEntry v2026ConcreteExecModel
        { bodies := [loopAccumMutStuck] } 0
        [.unbridgedSemantics "v2026_06_01_concrete_mir"] loopAccumMutStuck
        { identity := "crate::loops::sum_to_n"
          sig := 1
          contract :=
            { behaviorPre := fun q => loopAccumPre q.1 q.2
              effects := { terminates := true, noUnwind := true, noAbort := true } } } ∧
    execMirConcreteWithCallees 1 clampAddGood [] [u32Val 10, u32Val 32]
      (initMemoryOfBody clampAddGood) = .outOfFuel ∧
    (∀ w : ConcreteDivergeWitness clampAddGood [] clampAddPre,
      (w.args, w.mem₀) ≠ ([u32Val 10, u32Val 32], initMemoryOfBody clampAddGood)) :=
  ⟨loopAccumMutStuckDiverges.outOfFuel,
   (fun _ a hMem =>
     not_concreteAdmitWitness_of_diverges loopAccumMutStuckDiverges a a.h_pre hMem),
   refute_bodySatisfiesEntry_of_diverges (prog := { bodies := [loopAccumMutStuck] })
     loopAccumMutStuckDiverges rfl rfl rfl,
   rfl,
   (fun w hEq =>
     not_concreteDivergeWitness_of_terminal clampAddAdmitNormal.h_exec
       (fun h => ConcreteOutcome.noConfusion h) w
       (congrArg Prod.fst hEq) (congrArg Prod.snd hEq))⟩

/-- Test 23: per-item `unsafe` classification disclosure prevents cross-body
laundering (pure `[propext]`):
- classifying the SAFE-function UB mutant `clampAddMutUb` as `unsafe` certifies
  and refutes NOTHING when no `unsafe` gap is disclosed;
- EVEN in a multi-body crate where a legitimate `unsafe fn`
  (`crate::arith::add_unchecked`) HAS disclosed
  `unsafeFnClassificationGapFor "crate::arith::add_unchecked"`, laundering
  `clampAddMutUb` (`"crate::arith::clamp_add"`) in the SAME `gaps` list STILL
  fails (`¬ BodySatisfiesEntry`, `¬ BodyRefutesUB`, `¬ EnvelopeTheorem`);
- the safe model requires no such gap. -/
theorem test_unsafe_classification_must_be_disclosed :
    let gapsOnlyOther : List DisclosedGap :=
      [.unbridgedSemantics "v2026_06_01_concrete_mir",
       unsafeFnClassificationGapFor "crate::arith::add_unchecked"]
    (∀ (e : VerifiedEntry Nat (List Value × Memory) Value Memory),
      ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe (fun _ => true))
          { bodies := [clampAddMutUb] } 0
          [.unbridgedSemantics "v2026_06_01_concrete_mir"] clampAddMutUb e) ∧
    (∀ (r : RefutationEntry Nat (List Value × Memory)),
      ¬ BodyRefutesUB (v2026ConcreteExecModelWithUnsafe (fun _ => true))
          { bodies := [clampAddMutUb] } 0
          [.unbridgedSemantics "v2026_06_01_concrete_mir"] clampAddMutUb r) ∧
    (∀ (e : VerifiedEntry Nat (List Value × Memory) Value Memory),
      ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe (fun _ => true))
          { bodies := [addUncheckedSafeBody, clampAddMutUb] } 1
          gapsOnlyOther clampAddMutUb e) ∧
    (∀ (e : VerifiedEntry Nat (List Value × Memory) Value Memory),
      ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe (fun _ => true))
          { bodies := [clampAddMutUb] } 0 gapsOnlyOther clampAddMutUb e) ∧
    (∀ (r : RefutationEntry Nat (List Value × Memory)),
      ¬ BodyRefutesUB (v2026ConcreteExecModelWithUnsafe (fun _ => true))
          { bodies := [clampAddMutUb] } 0 gapsOnlyOther clampAddMutUb r) ∧
    (∀ (e : VerifiedEntry Nat (List Value × Memory) Value Memory),
      ¬ EnvelopeTheorem
          (mkEnvelope (v2026ConcreteExecModelWithUnsafe (fun _ => true))
            { bodies := [clampAddMutUb] } [e] [] [] [.forallSafety] gapsOnlyOther)) ∧
    v2026ConcreteExecModel.requiredGaps clampAddMutUb = [] := by
  intro gapsOnlyOther
  have hNotMemEmpty : ¬ unsafeFnClassificationGapFor clampAddMutUb.defPath ∈
      [DisclosedGap.unbridgedSemantics "v2026_06_01_concrete_mir"] := by
    intro h
    have h' : DisclosedGap.unverifiedDownstream
        "unsafe_fn_classification:crate::arith::clamp_add" ∈
        [DisclosedGap.unbridgedSemantics "v2026_06_01_concrete_mir"] := h
    cases h' with
    | tail _ hTl => cases hTl
  have hNotMemOther : ¬ unsafeFnClassificationGapFor clampAddMutUb.defPath ∈
      gapsOnlyOther := by
    intro h
    cases List.mem_cons.mp h with
    | inl h1 => cases h1
    | inr h2 =>
      cases List.mem_cons.mp h2 with
      | inl h3 =>
        have hs := DisclosedGap.unverifiedDownstream.inj h3
        have hEq :
            (("unsafe_fn_classification:" ++ clampAddMutUb.defPath) ==
             ("unsafe_fn_classification:" ++ addUncheckedSafeBody.defPath)) = true := by
          rw [hs]; rfl
        cases hEq
      | inr h4 => cases h4
  exact ⟨fun _ => not_bodySatisfiesEntry_of_undisclosed_unsafe rfl hNotMemEmpty,
    fun _ => not_bodyRefutesUB_of_undisclosed_unsafe rfl hNotMemEmpty,
    fun _ => not_bodySatisfiesEntry_of_undisclosed_unsafe rfl hNotMemOther,
    fun _ => not_bodySatisfiesEntry_of_undisclosed_unsafe rfl hNotMemOther,
    fun _ => not_bodyRefutesUB_of_undisclosed_unsafe rfl hNotMemOther,
    fun e => refute_singleBody_envelopeTheorem_withUnsafe (List.Mem.head _)
      (not_bodySatisfiesEntry_of_undisclosed_unsafe rfl hNotMemOther),
    rfl⟩

/-! ### 5m. Split-Brain Callee Spoofing, `WithUnsafe` Refutation Parity & 3-Tier ITree Divergence Hierarchy -/

/-- Genuine SILENT (`.tau`-only) infinite loop `V2026_06_01` `CapturedMir` body
(`bb0: goto bb0`, zero `MirObsE` events). -/
def loopSilentSpin : CapturedMir :=
  mkBody "crate::loops::silent_spin" 1
    [ mkDecl tyTupleU32U32 (some "ret"),
      mkDecl tyU32 (some "n") ]
    [ mkBb [] (.goto 0) ]
    tupleU32U32Layout

/-- Kernel-checked SILENT lasso witness for `loopSilentSpin` (0-step stem,
1-step pure `.tau` cycle). -/
def loopSilentSpinDiverges :
    ConcreteSilentDivergeWitness loopSilentSpin [] loopAccumPre where
  args := [u32Val 3]
  mem₀ := initMemoryOfBody loopSilentSpin
  stemSteps := 0
  cycleSteps := 0
  loopState := .running
    (initMachineStateWithMemoryAndCallees loopSilentSpin [u32Val 3]
      (initMemoryOfBody loopSilentSpin) [])
  stemTrace := []
  h_wf := rfl
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, True.intro⟩
  h_pre := rfl
  h_stem := rfl
  h_cycle := rfl

/-- `DualPolarWitness` pairing terminating `loopAccumGood` with diverging
`loopAccumMutStuck` via `ConcreteRefuteWitness.execDiverge`. -/
def dualPolarLoopStuck :
    DualPolarWitness loopAccumGood loopAccumMutStuck [] loopAccumPre
      (ConjoinClauses loopDeclaredClauses) where
  admitWitness := loopAccumAdmitDeclared
  refuteWitness := .execDiverge loopAccumMutStuckDiverges

/-- Test 24: Split-brain callee spoofing, duplicate callee `defPath`s, full
`WithUnsafe` refutation parity, `.execDiverge` inside `DualPolarWitness`, and
`¬ LoopInvNonVacuouslyMaintained` on diverging loops (pure `[propext]`). -/
theorem test_splitBrain_callee_spoofing_and_withUnsafe_refutation_parity :
    let gaps : List DisclosedGap := [.unbridgedSemantics "v2026_06_01_concrete_mir"]
    let gapsSpin : List DisclosedGap :=
      [.unbridgedSemantics "v2026_06_01_concrete_mir",
       unsafeFnClassificationGapFor "crate::loops::silent_spin"]
    let gapsUnsafeAdd : List DisclosedGap :=
      [.unbridgedSemantics "v2026_06_01_concrete_mir",
       unsafeFnClassificationGapFor "crate::arith::add_unchecked"]
    let splitBrainProg : ConcreteMirProgram :=
      { bodies := [callerCallHelper, helperStepMut], callees := [helperStepGood] }
    let dupCalleeProg : ConcreteMirProgram :=
      { bodies := [callerCallHelper], callees := [helperStepGood, helperStepMut] }
    let spinEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::loops::silent_spin"
        sig := 1
        contract :=
          { safetyPre := fun q => loopAccumPre q.1 q.2
            behaviorPre := fun _ => True
            effects := { terminates := true, noUnwind := true, noAbort := true } } }
    let safeAddPre : (List Value × Memory) → Prop :=
      fun q => ∃ x y : Nat, Nat.add x y < scalarModulus 4 ∧
        q.1 = [u32Val x, u32Val y] ∧ q.2.borrows = []
    let unsafeAddEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::arith::add_unchecked"
        sig := 2
        contract :=
          { safetyPre := safeAddPre
            behaviorPre := fun _ => True
            effects := { terminates := true, noUnwind := true, noAbort := true } } }
    let stuckEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::loops::sum_to_n"
        sig := 1
        contract :=
          { behaviorPre := fun q => loopAccumPre q.1 q.2
            effects := { terminates := true, noUnwind := true, noAbort := true } } }
    v2026ConcreteExecModel.programAdmitted splitBrainProg = false ∧
    (∀ entries stubs refs shapes,
      ¬ EnvelopeTheorem
          (mkEnvelope v2026ConcreteExecModel splitBrainProg entries stubs refs shapes gaps)) ∧
    v2026ConcreteExecModel.programAdmitted dupCalleeProg = false ∧
    (∀ entries stubs refs shapes,
      ¬ EnvelopeTheorem
          (mkEnvelope v2026ConcreteExecModel dupCalleeProg entries stubs refs shapes gaps)) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope (v2026ConcreteExecModelWithUnsafe (fun b => b.defPath == "crate::loops::silent_spin"))
          { bodies := [loopSilentSpin], callees := [] }
          [spinEntry] [] [] [.forallSafety, .termination] gapsSpin) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope unsafeAddExecModel
          { bodies := [addUncheckedBuggyBody], callees := [] }
          [unsafeAddEntry] [] [] [.forallSafety, .termination] gapsUnsafeAdd) ∧
    dualPolarLoopStuck.MutantBacked ∧
    dualPolarLoopStuck.Realistic ∧
    ¬ dualPolarLoopStuck.PostAdequate ∧
    loopAccumMutStuck ≠ loopAccumGood ∧
    ¬ LoopInvNonVacuouslyMaintained loopAccumMutStuck []
        { name := "true_bb1", headBlock := 1, inv := fun _ => True }
        [u32Val 3] (initMemoryOfBody loopAccumMutStuck) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [loopAccumMutStuck], callees := [] }
          [stuckEntry] [] [] [.forallSafety, .termination] gaps) := by
  intro gaps gapsSpin gapsUnsafeAdd splitBrainProg dupCalleeProg
    spinEntry safeAddPre unsafeAddEntry stuckEntry
  exact ⟨rfl,
    (fun _ _ _ _ => not_envelopeTheorem_of_programAdmitted_false
      (isUnsafe := fun _ => false) rfl),
    rfl,
    (fun _ _ _ _ => not_envelopeTheorem_of_programAdmitted_false
      (isUnsafe := fun _ => false) rfl),
    refute_singleBody_envelopeTheorem_of_diverges_withUnsafe
      (isUnsafe := fun b => b.defPath == "crate::loops::silent_spin")
      loopSilentSpinDiverges.toDivergeWitness (List.Mem.head _)
      (fun _ => rfl) True.intro rfl,
    refute_singleBody_envelopeTheorem_withUnsafe (List.Mem.head _)
      (refute_bodySatisfiesEntry_of_execFault_withUnsafe
        (isUnsafe := isUnsafeAddUnchecked) (fuel := 12)
        (args := [u32Val u32MaxBits, u32Val 0])
        (mem₀ := initMemoryOfBody addUncheckedBuggyBody) (fk := .ub) (tr := [])
        rfl rfl rfl ⟨u32Val_valid rfl, u32Val_valid rfl, True.intro⟩
        (rootEntryMemoryFor_initMemoryOfBody rfl True.intro)
        (fun _ => ⟨u32MaxBits, 0, Nat.le_of_ble_eq_true rfl, rfl, rfl⟩)
        rfl),
    True.intro, True.intro, (fun h => h),
    bodyMut_ne_bodyGood_of_diverges loopAccumAdmitDeclared loopAccumMutStuckDiverges rfl rfl,
    not_loopInvNonVacuouslyMaintained_of_diverges loopAccumMutStuckDiverges,
    refute_singleBody_envelopeTheorem_of_diverges loopAccumMutStuckDiverges
      (List.Mem.head _) rfl rfl⟩

/-- Test 25: ITree divergence hierarchy (`testQuotAllowed`, ZERO `Classical.choice`):
- BOTH silent (`loopSilentSpin`) and observable (`loopAccumMutStuck`) diverging
  bodies satisfy `TreeSafe`, `∀ tr out, ¬ ReachesRet`, AND vacuously satisfy
  `StatefulClaim.holds` even for `post := fun _ _ _ _ => False`!
- `loopAccumMutStuck` (emitting a `SwitchInt` observation every cycle) STILL
  satisfies `Productive` (separating reactive productivity from finite
  termination), whereas `loopSilentSpin` constructively refutes `Productive`. -/
theorem test_itree_divergence_hierarchy_partial_vs_productive :
    let pinStuck : List Value → Memory → Prop :=
      fun a m => a = [u32Val 3] ∧ m = initMemoryOfBody loopAccumMutStuck
    let pinSpin : List Value → Memory → Prop :=
      fun a m => a = [u32Val 3] ∧ m = initMemoryOfBody loopSilentSpin
    (∀ tr out, ¬ ReachesRet
      (mirStatefulTreeWithCallees loopAccumMutStuck [u32Val 3]
        (initMemoryOfBody loopAccumMutStuck) []) tr out) ∧
    (∀ tr out, ¬ ReachesRet
      (mirStatefulTreeWithCallees loopSilentSpin [u32Val 3]
        (initMemoryOfBody loopSilentSpin) []) tr out) ∧
    ({ body := loopAccumMutStuck, pre := pinStuck,
       post := fun _ _ _ _ => False } : StatefulClaim).holds ∧
    ({ body := loopSilentSpin, pre := pinSpin,
       post := fun _ _ _ _ => False } : StatefulClaim).holds ∧
    Productive
      (mirStatefulTreeWithCallees loopAccumMutStuck [u32Val 3]
        (initMemoryOfBody loopAccumMutStuck) []) ∧
    ¬ Productive
        (mirStatefulTreeWithCallees loopSilentSpin [u32Val 3]
          (initMemoryOfBody loopSilentSpin) []) := by
  intro pinStuck pinSpin
  let wStuckPin : ConcreteDivergeWitness loopAccumMutStuck [] pinStuck :=
    { loopAccumMutStuckDiverges with h_pre := ⟨rfl, rfl⟩ }
  let wSpinPin : ConcreteDivergeWitness loopSilentSpin [] pinSpin :=
    { loopSilentSpinDiverges.toDivergeWitness with h_pre := ⟨rfl, rfl⟩ }
  exact ⟨execMirConcrete_not_reachesRet_of_all_outOfFuel loopAccumMutStuckDiverges.outOfFuel,
    execMirConcrete_not_reachesRet_of_all_outOfFuel
      loopSilentSpinDiverges.toDivergeWitness.outOfFuel,
    statefulClaim_holds_vacuously_of_diverges wStuckPin (fun _ _ h => h),
    statefulClaim_holds_vacuously_of_diverges wSpinPin (fun _ _ h => h),
    execMirConcrete_productive_of_obsCycle loopAccumMutStuckDiverges.h_stem
      loopAccumMutStuckDiverges.h_cycle (fun h => by cases h),
    execMirConcrete_not_productive_of_tauCycle loopSilentSpinDiverges.h_stem
      loopSilentSpinDiverges.h_cycle⟩

/-- Test 26: Thin `TotalClaim` refutation of silent lasso divergence
(`testClassicalAllowed`; zero `Classical.choice` in proof — derived strictly
from `¬ Productive` via `refute_totalClaim_of_silentDiverges`). -/
theorem test_totalClaim_refutes_silent_lasso_divergence :
    let tcSpin : TotalClaim :=
      { body := loopSilentSpin, pre := loopAccumPre, post := fun _ _ _ _ => True }
    ¬ tcSpin.holds ∧
    ¬ TotalVerificationResult tcSpin := by
  intro tcSpin
  have hNot : ¬ tcSpin.holds :=
    refute_totalClaim_of_silentDiverges (c := tcSpin) loopSilentSpinDiverges
  exact ⟨hNot, refute_totalVerificationResult_of_not_holds hNot⟩

/-! ### 5n. Counterexample Realism: Tampered Immutable Static Image -/

/-- Immutable `static ANSWER: u32 = 42` captured as allocation `0`. -/
def staticAnswerAlloc : CapturedAllocation :=
  { allocId := 0
    bytes := [some 42, some 0, some 0, some 0]
    relocations := []
    align := { bytes := 4 }
    mutability := .not }

/-- The same allocation with its bytes tampered to `7`. -/
def staticAnswerTampered : CapturedAllocation :=
  { staticAnswerAlloc with bytes := [some 7, some 0, some 0, some 0] }

/-- CORRECT body `fn answer() -> u32 { ANSWER }`: reads the immutable static
through a `ConstValue.indirect` operand. -/
def readStaticAnswer : CapturedMir :=
  { mkBody "crate::statics::answer" 0
      [ mkDecl tyU32 (some "ret") ]
      [ mkBb
          [ mkStmt (.assign (loc 0)
              (.use (.constant { ty := tyU32, val := .indirect 0 0 }))) ]
          .return_ ]
    with allocations := [staticAnswerAlloc] }

/-- Entry memory identical to the body's own image except for the tampered
immutable static. -/
def tamperedStaticMem : Memory :=
  { initMemoryOfBody readStaticAnswer with globals := [staticAnswerTampered] }

/-- Test 27: counterexample realism for program statics (pure `[propext]`):
- the CORRECT body returns `42` from its own static image, but `7` from
  `tamperedStaticMem`;
- `tamperedStaticMem` passes every conjunct of the pre-B3 root-entry check
  (`RootEntryMemory`, matching `traitImpls`, borrow disjointness), so it used to
  be a valid entry: a spurious counterexample refuting correct code;
- `RootEntryMemoryFor` now rejects it (`StaticsIntact`), so no
  `ConcreteRefuteWitness` / `BodySatisfiesEntry` refutation can be built on it,
  while the genuine image is still admitted. -/
theorem test_tampered_immutable_static_is_not_a_valid_entry :
    execMirConcreteWithCallees 8 readStaticAnswer [] [] (initMemoryOfBody readStaticAnswer) =
      .returned (u32Val 42) (initMemoryOfBody readStaticAnswer) [] ∧
    execMirConcreteWithCallees 8 readStaticAnswer [] [] tamperedStaticMem =
      .returned (u32Val 7) tamperedStaticMem [] ∧
    (RootEntryMemory tamperedStaticMem ∧
      tamperedStaticMem.traitImpls = readStaticAnswer.traitImpls ∧
      borrowsDisjointFromRootLocals tamperedStaticMem.borrows
        (Trusted.Sequence.length readStaticAnswer.localDecls) = true) ∧
    ¬ RootEntryMemoryFor readStaticAnswer tamperedStaticMem ∧
    RootEntryMemoryFor readStaticAnswer (initMemoryOfBody readStaticAnswer) ∧
    (∀ (pre : List Value → Memory → Prop)
       (post : List Value → Memory → Value → Memory → Prop)
       (w : ConcreteAdmitWitness readStaticAnswer [] pre post),
      w.mem₀ ≠ tamperedStaticMem) := by
  have hNot : ¬ RootEntryMemoryFor readStaticAnswer tamperedStaticMem := by
    refine not_rootEntryMemoryFor_of_tampered_static (a := staticAnswerAlloc)
      (rest := []) rfl rfl ?_
    intro hEq
    change some staticAnswerTampered = some staticAnswerAlloc at hEq
    injection hEq with hA
    have hB := congrArg (fun a : CapturedAllocation => a.bytes) hA
    injection hB with hHd _
    injection hHd with hByte
    exact Nat.ne_of_beq_eq_false (n := 7) (m := 42) rfl (congrArg UInt8.toNat hByte)
  exact ⟨rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, hNot,
    rootEntryMemoryFor_initMemoryOfBody rfl ⟨rfl, True.intro⟩,
    (fun _ _ w hEq => hNot (hEq ▸ w.h_root.1))⟩

/-! ### 5o. Hardened Mutable Statics, Linked-Callee Statics, Phantom Protectors, Smuggled `exposedAllocIds`, and General `ModularClaim` Refutation -/

/-- Mutable `static mut COUNTER: u32 = 0` captured as allocation `0` (4 bytes, align 4). -/
def staticMutCounterAlloc : CapturedAllocation :=
  { allocId := 0
    bytes := [some 0, some 0, some 0, some 0]
    relocations := []
    align := { bytes := 4 }
    mutability := .mut }

/-- Legitimate updated ambient value `COUNTER = 99` (preserves `.mut`, len 4, align 4). -/
def staticMutCounterUpdated : CapturedAllocation :=
  { staticMutCounterAlloc with bytes := [some 99, some 0, some 0, some 0] }

/-- Corrupted entry memory #1: flips `mutability` from `.mut` to `.not` (causes UB on `&mut` retag). -/
def staticMutCounterFlipped : CapturedAllocation :=
  { staticMutCounterAlloc with mutability := .not }

/-- Corrupted entry memory #2: truncates `bytes` from 4 to 0 bytes (causes UB on `&mut` retag / read). -/
def staticMutCounterTruncated : CapturedAllocation :=
  { staticMutCounterAlloc with bytes := [] }

/-- Corrupted entry memory #3: alters alignment from 4 to 1. -/
def staticMutCounterBadAlign : CapturedAllocation :=
  { staticMutCounterAlloc with align := { bytes := 1 } }

/-- CORRECT `V2026_06_01` body taking `_1 : &mut u32` (pointing to `static mut COUNTER`),
retagging `_1` (`StatementKind.retag .default (loc 1)`), and returning `COUNTER` via
`ConstValue.indirect 0 0`. -/
def retagStaticMut : CapturedMir :=
  { mkBody "crate::statics::retag_mut_counter" 1
      [ mkDecl tyU32 (some "ret"),
        mkDecl tyMutRefU32 (some "p_counter") ]
      [ mkBb
          [ mkStmt (.retag .default (loc 1)),
            mkStmt (.assign (loc 0)
              (.use (.constant { ty := tyU32, val := .indirect 0 0 }))) ]
          .return_ ]
    with allocations := [staticMutCounterAlloc] }

def staticMutUpdatedMem : Memory :=
  { initMemoryOfBody retagStaticMut with globals := [staticMutCounterUpdated] }

def staticMutFlippedMem : Memory :=
  { initMemoryOfBody retagStaticMut with globals := [staticMutCounterFlipped] }

def staticMutTruncatedMem : Memory :=
  { initMemoryOfBody retagStaticMut with globals := [staticMutCounterTruncated] }

def staticMutBadAlignMem : Memory :=
  { initMemoryOfBody retagStaticMut with globals := [staticMutCounterBadAlign] }

/-- Test 28: mutable-static metadata intactness closes spurious UB from
flipped-mutability / truncated-length / altered-align mutable statics while
admitting legitimate mutated byte contents (pure `[propext]`):
- on its own memory (`COUNTER = 0`) and on `staticMutUpdatedMem` (`COUNTER = 99`),
  `retagStaticMut` returns `0` / `99` and passes `RootEntryMemoryFor`;
- on `staticMutFlippedMem` and `staticMutTruncatedMem`, the CORRECT body faults
  with `.faulted .ub []`;
- all three corrupted memories satisfied B3's `.isSome = true` check, yet all
  three are now rejected by `not_rootEntryMemoryFor_of_corrupt_mut_static`. -/
theorem test_corrupt_mutable_static_spurious_ub_blocked :
    let argPtr : List Value := [.ptr { allocId := 0, offsetBytes := 0 } 8]
    execMirConcreteWithCallees 8 retagStaticMut [] argPtr (initMemoryOfBody retagStaticMut) =
      .returned (u32Val 0) (initMemoryOfBody retagStaticMut) [] ∧
    execMirConcreteWithCallees 8 retagStaticMut [] argPtr staticMutUpdatedMem =
      .returned (u32Val 99) staticMutUpdatedMem [] ∧
    RootEntryMemoryFor retagStaticMut (initMemoryOfBody retagStaticMut) ∧
    RootEntryMemoryFor retagStaticMut staticMutUpdatedMem ∧
    execMirConcreteWithCallees 8 retagStaticMut [] argPtr staticMutFlippedMem =
      .faulted .ub [] ∧
    execMirConcreteWithCallees 8 retagStaticMut [] argPtr staticMutTruncatedMem =
      .faulted .ub [] ∧
    (lookupGlobalAlloc staticMutFlippedMem.globals 0).isSome = true ∧
    (lookupGlobalAlloc staticMutTruncatedMem.globals 0).isSome = true ∧
    (lookupGlobalAlloc staticMutBadAlignMem.globals 0).isSome = true ∧
    ¬ RootEntryMemoryFor retagStaticMut staticMutFlippedMem ∧
    ¬ RootEntryMemoryFor retagStaticMut staticMutTruncatedMem ∧
    ¬ RootEntryMemoryFor retagStaticMut staticMutBadAlignMem := by
  have hNotFlip : ¬ RootEntryMemoryFor retagStaticMut staticMutFlippedMem :=
    not_rootEntryMemoryFor_of_corrupt_mut_static (a := staticMutCounterAlloc) (rest := [])
      rfl rfl (fun h => by cases h.1)
  have hNotTrunc : ¬ RootEntryMemoryFor retagStaticMut staticMutTruncatedMem :=
    not_rootEntryMemoryFor_of_corrupt_mut_static (a := staticMutCounterAlloc) (rest := [])
      rfl rfl (fun h => by
        have hLen : (0 : Nat) = 4 := h.2.1
        cases hLen)
  have hNotAlign : ¬ RootEntryMemoryFor retagStaticMut staticMutBadAlignMem :=
    not_rootEntryMemoryFor_of_corrupt_mut_static (a := staticMutCounterAlloc) (rest := [])
      rfl rfl (fun h => by
        have hB := congrArg (fun a : Align => a.bytes) h.2.2
        have hNe : (1 : Nat) ≠ 4 := Nat.ne_of_beq_eq_false rfl
        exact hNe hB)
  exact ⟨rfl, rfl,
    rootEntryMemoryFor_initMemoryOfBody rfl ⟨⟨rfl, rfl, rfl⟩, True.intro⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      ⟨⟨rfl, rfl, rfl⟩, True.intro⟩⟩,
    rfl, rfl, rfl, rfl, rfl, hNotFlip, hNotTrunc, hNotAlign⟩

/-- Caller with empty `allocations` calling linked callee `readStaticAnswer`
(which reads immutable `static ANSWER = 42` from `allocations = [staticAnswerAlloc]`). -/
def callerCallStaticHelper : CapturedMir :=
  let answerFnTy : Ty := { kind := .fnDef "crate::statics::answer" [], layoutIdx := 0 }
  let answerFnOp : Operand := .constant { ty := answerFnTy, val := .zeroSized }
  mkBody "crate::statics::caller_answer" 0
    [ mkDecl tyU32 (some "ret") ]
    [ mkBb [] (.call answerFnOp [] (loc 0) (some 1) .continue_),
      mkBb [] .return_ ]

/-- Properly linked version of `callerCallStaticHelper` carrying the callee's
captured static allocation table. -/
def callerCallStaticHelperWithAlloc : CapturedMir :=
  { callerCallStaticHelper with allocations := [staticAnswerAlloc] }

/-- Test 29: linked-callee static intactness (`AllStaticsIntact`,
`RootEntryMemoryForProgram`, and `v2026ConcreteExecModel`'s `allCalleeStaticsCovered`
+ `allStaticsIntact_of_programAdmitted_and_entryDom`) (pure `[propext]`):
- `callerCallStaticHelper` + `[readStaticAnswer]` returns `42` on intact memory,
  `7` on `tamperedStaticMem`, and `.faulted .unsupported` on `emptyMemory`;
- both `tamperedStaticMem` and `emptyMemory` pass 1-body `RootEntryMemoryFor`,
  yet BOTH are rejected by `RootEntryMemoryForProgram`;
- `{ bodies := [callerCallStaticHelper], callees := [readStaticAnswer] }` fails
  `programAdmitted = false` (`¬ EnvelopeTheorem`), whereas
  `{ bodies := [callerCallStaticHelperWithAlloc], callees := [readStaticAnswer] }`
  is admitted and `allStaticsIntact_of_programAdmitted_and_entryDom` automatically
  enforces `AllStaticsIntact [readStaticAnswer] mem.globals` from `entryDom`. -/
theorem test_interprocedural_callee_static_integrity_and_execModel_bridge :
    let intactMem : Memory := initMemoryOfBody readStaticAnswer
    let unlinkedProg : ConcreteMirProgram :=
      { bodies := [callerCallStaticHelper], callees := [readStaticAnswer] }
    let linkedProg : ConcreteMirProgram :=
      { bodies := [callerCallStaticHelperWithAlloc], callees := [readStaticAnswer] }
    execMirConcreteWithCallees 16 callerCallStaticHelper [readStaticAnswer] [] intactMem =
      .returned (u32Val 42)
        { intactMem with callees := [readStaticAnswer], activeCallee := some callerCallStaticHelper } [] ∧
    execMirConcreteWithCallees 16 callerCallStaticHelper [readStaticAnswer] [] tamperedStaticMem =
      .returned (u32Val 7)
        { tamperedStaticMem with callees := [readStaticAnswer], activeCallee := some callerCallStaticHelper } [] ∧
    execMirConcreteWithCallees 16 callerCallStaticHelper [readStaticAnswer] [] emptyMemory =
      .faulted .unsupported [] ∧
    RootEntryMemoryFor callerCallStaticHelper tamperedStaticMem ∧
    RootEntryMemoryFor callerCallStaticHelper emptyMemory ∧
    ¬ RootEntryMemoryForProgram callerCallStaticHelper [readStaticAnswer] tamperedStaticMem ∧
    ¬ RootEntryMemoryForProgram callerCallStaticHelper [readStaticAnswer] emptyMemory ∧
    RootEntryMemoryForProgram callerCallStaticHelper [readStaticAnswer] intactMem ∧
    v2026ConcreteExecModel.programAdmitted unlinkedProg = false ∧
    (∀ entries stubs refs shapes gaps,
      ¬ EnvelopeTheorem (mkEnvelope v2026ConcreteExecModel unlinkedProg entries stubs refs shapes gaps)) ∧
    v2026ConcreteExecModel.programAdmitted linkedProg = true ∧
    (∀ q, v2026ConcreteExecModel.entryDom callerCallStaticHelperWithAlloc q →
      RootEntryMemoryForProgram callerCallStaticHelperWithAlloc [readStaticAnswer] q.2) := by
  have hNotTampered :
      ¬ RootEntryMemoryForProgram callerCallStaticHelper [readStaticAnswer] tamperedStaticMem := by
    refine not_rootEntryMemoryForProgram_of_tampered_callee_static
      (c := readStaticAnswer) (restCallees := []) (a := staticAnswerAlloc) (restAllocs := [])
      rfl rfl rfl ?_
    intro hEq
    change some staticAnswerTampered = some staticAnswerAlloc at hEq
    injection hEq with hA
    have hB := congrArg (fun a : CapturedAllocation => a.bytes) hA
    injection hB with hHd _
    injection hHd with hByte
    exact Nat.ne_of_beq_eq_false (n := 7) (m := 42) rfl (congrArg UInt8.toNat hByte)
  have hNotEmpty :
      ¬ RootEntryMemoryForProgram callerCallStaticHelper [readStaticAnswer] emptyMemory :=
    not_rootEntryMemoryForProgram_of_tampered_callee_static
      (c := readStaticAnswer) (restCallees := []) (a := staticAnswerAlloc) (restAllocs := [])
      rfl rfl rfl (fun h => by cases h)
  exact ⟨rfl, rfl, rfl,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩,
    ⟨rootMem_empty, rfl, rfl, True.intro⟩,
    hNotTampered, hNotEmpty,
    ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩,
      ⟨⟨rfl, True.intro⟩, True.intro⟩⟩,
    rfl,
    (fun _ _ _ _ _ => not_envelopeTheorem_of_programAdmitted_false rfl),
    rfl,
    (fun _ hDom => allStaticsIntact_of_programAdmitted_and_entryDom
      (prog := { bodies := [callerCallStaticHelperWithAlloc], callees := [readStaticAnswer] })
      (defId := 0) rfl rfl hDom)⟩

private def tySharedRefU32 : Ty := { kind := .ref .not (.uint .u32), layoutIdx := 2 }
private def tyRawConstU32 : Ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 2 }
private def tyUsize64 : Ty := { kind := .uint .usize, layoutIdx := 5 }

/-- CORRECT `V2026_06_01` body taking `_1 : &u32` and `_2 : &mut u32`:
retags `_2` with `RetagKind.fnEntry` (allocating `protId := mem.nextProtector`),
then reads `*_1`. -/
def retagOtherThenReadTarget : CapturedMir :=
  mkBody "crate::borrows::retag_and_read" 2
    [ mkDecl tyU32 (some "ret"),
      mkDecl tySharedRefU32 (some "r_target"),
      mkDecl tyMutRefU32 (some "r_other") ]
    [ mkBb
        [ mkStmt (.retag .fnEntry (loc 2)),
          mkStmt (.assign (loc 0) (.use (.copy (derefLoc 1)))) ]
        .return_ ]

/-- Clean caller memory with tag `1` (`.frozen` on slot 3), tag `2` (`.unique` on
slot 4), and unprotected sibling tag `3` (`.unique` on slot 3, `protector := none`). -/
def cleanSiblingBorrowMem : Memory :=
  { emptyMemory with
    borrows := [
      { tag := 1, targetLocal := 3, targetProjection := [], perm := .frozen,
        protector := none, parentTag := none, targetFrameDepth := 0, allocDead := false },
      { tag := 2, targetLocal := 4, targetProjection := [], perm := .unique,
        protector := none, parentTag := none, targetFrameDepth := 0, allocDead := false },
      { tag := 3, targetLocal := 3, targetProjection := [], perm := .unique,
        protector := none, parentTag := none, targetFrameDepth := 0, allocDead := false } ]
    nextTag := 4
    nextProtector := 1
    callerLocals := [
      .dead, .dead, .dead,
      .init (u32Val 42),
      .init (u32Val 99) ] }

/-- Smuggled phantom-protector entry memory: identical to `cleanSiblingBorrowMem`
except tag `3` carries stale `protector := some 1` while `activeProtectors = []`.
When `retagOtherThenReadTarget` executes `RetagKind.fnEntry` on `_2`, `nextProtector = 1`
is pushed into `activeProtectors`, retroactively activating tag `3`'s phantom protector
and turning the legal read of `*_1` into `.faulted .ub`! -/
def phantomProtectorMem : Memory :=
  { cleanSiblingBorrowMem with
    borrows := [
      { tag := 1, targetLocal := 3, targetProjection := [], perm := .frozen,
        protector := none, parentTag := none, targetFrameDepth := 0, allocDead := false },
      { tag := 2, targetLocal := 4, targetProjection := [], perm := .unique,
        protector := none, parentTag := none, targetFrameDepth := 0, allocDead := false },
      { tag := 3, targetLocal := 3, targetProjection := [], perm := .unique,
        protector := some 1, parentTag := none, targetFrameDepth := 0, allocDead := false } ] }

/-- `V2026_06_01` body casting forged address `65536usize` (`allocId = 1, off = 0`)
via `CastKind.pointerWithExposedProvenance` to `*const u32`. -/
def castForgedExposedAddr : CapturedMir :=
  { mkBody "crate::prov::forged_int2ptr" 0
      [ mkDecl tyRawConstU32 (some "ret") ]
      [ mkBb
          [ mkStmt (.assign (loc 0)
              (.cast .pointerWithExposedProvenance
                (.constant { ty := tyUsize64, val := .scalar (.int { bits := 65536, sizeBytes := 8 }) })
                tyRawConstU32)) ]
          .return_ ]
      ptrLayout
    with layouts := { stdLayouts with entries := stdLayouts.entries ++ [mkPrimLayout 8 false] } }

def smuggledExposedMem : Memory :=
  { emptyMemory with exposedAllocIds := [1] }

/-- Legitimate post-prior-call memory: tag `3` retains an inactive historical
protector `some 1` while `nextProtector := 2` (`0 < 1 < 2`) and
`activeProtectors := []`. Must be ADMITTED (not over-restricted!). -/
def historicalProtectorMem : Memory :=
  { phantomProtectorMem with nextProtector := 2 }

/-- Legitimate memory where global `allocId = 0` (`static ANSWER`) was exposed
before entry (`0 ∈ globals`). Must be ADMITTED (not over-restricted!). -/
def exposedGlobalZeroMem : Memory :=
  { initMemoryOfBody readStaticAnswer with exposedAllocIds := [0] }

def futureParentTagMem : Memory :=
  { cleanSiblingBorrowMem with
    borrows := [
      { tag := 1, targetLocal := 3, targetProjection := [], perm := .unique,
        protector := none, parentTag := some 4, targetFrameDepth := 0, allocDead := false } ] }

/-- 2-node `parentTag` cycle (`tag 1 -> parentTag := some 2`,
`tag 2 -> parentTag := some 1`): violates strict creation-order DAG `0 < p < tag`. -/
def cyclicParentTagMem : Memory :=
  { cleanSiblingBorrowMem with
    borrows := [
      { tag := 1, targetLocal := 3, targetProjection := [], perm := .unique,
        protector := none, parentTag := some 2, targetFrameDepth := 0, allocDead := false },
      { tag := 2, targetLocal := 4, targetProjection := [], perm := .unique,
        protector := none, parentTag := some 1, targetFrameDepth := 0, allocDead := false } ] }

def zeroNextTagMem : Memory := { emptyMemory with nextTag := 0 }
def zeroNextProtMem : Memory := { emptyMemory with nextProtector := 0 }

/-- Test 30: exact operational `RootEntryMemory` invariants — rejects phantom
future borrow protectors, fabricated `exposedAllocIds`, future/cyclic `parentTag`
(including 2-cycles), and zero `nextTag`/`nextProtector`, WITHOUT over-restricting
legitimate historical returned-call protectors (`0 < p < nextProtector`) or
legitimately exposed global `allocId = 0` (pure `[propext]`):
- on `cleanSiblingBorrowMem` AND `historicalProtectorMem` (`protector = some 1`,
  `nextProtector = 2`), `retagOtherThenReadTarget` returns `42` and BOTH pass
  `RootEntryMemoryFor`;
- on `phantomProtectorMem` (`protector = some 1`, `nextProtector = 1`),
  `RetagKind.fnEntry` allocates `protId = 1`, retroactively activating tag `3`'s
  phantom protector and turning the legal read into `.faulted .ub []`;
  `RootEntryMemory` rejects it;
- `castForgedExposedAddr` returns provenance-less `.scalar ⟨65536, 8⟩` on
  `emptyMemory`, but fabricates `.ptr { allocId := 1, offsetBytes := 0 } 8` on
  `smuggledExposedMem`; `RootEntryMemory` rejects `smuggledExposedMem`,
  `futureParentTagMem`, `cyclicParentTagMem`, `zeroNextTagMem`, and
  `zeroNextProtMem`, while admitting `exposedGlobalZeroMem`. -/
theorem test_phantom_borrow_protector_future_parentTag_and_exposedAllocIds_blocked :
    let retagArgs : List Value :=
      [.ptr { allocId := 1, offsetBytes := 0 } 8,
       .ptr { allocId := 2, offsetBytes := 0 } 8]
    (∃ m₁, execMirConcreteWithCallees 8 retagOtherThenReadTarget [] retagArgs
        cleanSiblingBorrowMem = .returned (u32Val 42) m₁ []) ∧
    RootEntryMemoryFor retagOtherThenReadTarget cleanSiblingBorrowMem ∧
    (∃ m₁, execMirConcreteWithCallees 8 retagOtherThenReadTarget [] retagArgs
        historicalProtectorMem = .returned (u32Val 42) m₁ []) ∧
    RootEntryMemoryFor retagOtherThenReadTarget historicalProtectorMem ∧
    execMirConcreteWithCallees 8 retagOtherThenReadTarget [] retagArgs
        phantomProtectorMem = .faulted .ub [] ∧
    ¬ RootEntryMemory phantomProtectorMem ∧
    execMirConcreteWithCallees 8 castForgedExposedAddr [] [] emptyMemory =
      .returned (.scalar { bits := 65536, sizeBytes := 8 }) emptyMemory [] ∧
    execMirConcreteWithCallees 8 castForgedExposedAddr [] [] smuggledExposedMem =
      .returned (.ptr { allocId := 1, offsetBytes := 0 } 8) smuggledExposedMem [] ∧
    RootEntryMemory exposedGlobalZeroMem ∧
    ¬ RootEntryMemory smuggledExposedMem ∧
    ¬ RootEntryMemory futureParentTagMem ∧
    ¬ RootEntryMemory cyclicParentTagMem ∧
    ¬ RootEntryMemory zeroNextTagMem ∧
    ¬ RootEntryMemory zeroNextProtMem := by
  have hCleanRet : ∃ m₁, execMirConcreteWithCallees 8 retagOtherThenReadTarget []
      [.ptr { allocId := 1, offsetBytes := 0 } 8,
       .ptr { allocId := 2, offsetBytes := 0 } 8]
      cleanSiblingBorrowMem = .returned (u32Val 42) m₁ [] :=
    ⟨_, rfl⟩
  have hHistRet : ∃ m₁, execMirConcreteWithCallees 8 retagOtherThenReadTarget []
      [.ptr { allocId := 1, offsetBytes := 0 } 8,
       .ptr { allocId := 2, offsetBytes := 0 } 8]
      historicalProtectorMem = .returned (u32Val 42) m₁ [] :=
    ⟨_, rfl⟩
  have hNotPhantom : ¬ RootEntryMemory phantomProtectorMem := by
    intro h; have h' : false = true := h.2.2.2.2.2.2.2.2.1; cases h'
  have hNotExposed : ¬ RootEntryMemory smuggledExposedMem := by
    intro h; have h' : false = true := h.2.2.2.2.2.2.2.2.2.2; cases h'
  have hNotFutureParent : ¬ RootEntryMemory futureParentTagMem := by
    intro h; have h' : false = true := h.2.2.2.2.2.2.2.2.1; cases h'
  have hNotCyclicParent : ¬ RootEntryMemory cyclicParentTagMem := by
    intro h; have h' : false = true := h.2.2.2.2.2.2.2.2.1; cases h'
  have hNotZeroTag : ¬ RootEntryMemory zeroNextTagMem := by
    intro h; have h' : false = true := h.2.2.2.2.2.2.1; cases h'
  have hNotZeroProt : ¬ RootEntryMemory zeroNextProtMem := by
    intro h; have h' : false = true := h.2.2.2.2.2.2.2.1; cases h'
  exact ⟨hCleanRet,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩,
    hHistRet,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, True.intro⟩,
    rfl, hNotPhantom, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hNotExposed, hNotFutureParent, hNotCyclicParent, hNotZeroTag, hNotZeroProt⟩

/-- Test 31: general `ModularClaim` refutation on branching observable (`MirObsE`)
returns and UB-faulting bodies (`testQuotAllowed`, ZERO `Classical.choice`, ZERO
`funext` outside `Trusted.CoInd.CoInd.{cofix,fold}`). -/
theorem test_modularClaim_refutes_branching_return_and_fault :
    let mcWrong : ModularClaim :=
      { body := clampAddMutWrongRet
        envAssumed := fun _ => True
        pre := clampAddPre
        post := clampAddPost }
    let mcUb : ModularClaim :=
      { body := clampAddMutUb
        envAssumed := fun _ => True
        pre := clampAddPre
        post := clampAddPost }
    ¬ mcWrong.holds ∧
    ¬ ModularVerificationResult mcWrong ∧
    ¬ mcUb.holds ∧
    ¬ ModularVerificationResult mcUb := by
  intro mcWrong mcUb
  have hEnvWrong : ModularClaimEnvSatisfiable mcWrong :=
    ⟨fun req => ITree.ret (.panicked req.memory), True.intro⟩
  have hEnvUb : ModularClaimEnvSatisfiable mcUb :=
    ⟨fun req => ITree.ret (.panicked req.memory), True.intro⟩
  have hBad43 : ¬ clampAddPost [u32Val 10, u32Val 32] (initMemoryOfBody clampAddGood)
      (u32Val 43) (initMemoryOfBody clampAddGood) :=
    fun hPost => u32Val_ne_of_beq_false (a := 43) (b := 42) rfl (hPost.2 10 32 rfl)
  have hPreOvf : clampAddPre [u32Val u32MaxBits, u32Val 1] (initMemoryOfBody clampAddMutUb) :=
    ⟨u32MaxBits, 1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
  have hNotWrong : ¬ mcWrong.holds :=
    refute_modularClaim_of_execReturn (c := mcWrong) (fuel := 16)
      (args := [u32Val 10, u32Val 32]) (mem₀ := initMemoryOfBody clampAddGood)
      (retVal := u32Val 43) (mem' := initMemoryOfBody clampAddGood)
      (tr := [⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      hEnvWrong clampAddAdmitNormal.h_pre rfl hBad43
  have hNotUb : ¬ mcUb.holds :=
    refute_modularClaim_of_execFault (c := mcUb) (fuel := 8)
      (args := [u32Val u32MaxBits, u32Val 1]) (mem₀ := initMemoryOfBody clampAddMutUb)
      (fk := .ub) (tr := []) hEnvUb hPreOvf rfl
  exact ⟨hNotWrong, refute_modularVerificationResult_of_not_holds hNotWrong,
    hNotUb, refute_modularVerificationResult_of_not_holds hNotUb⟩

/-! ### 5p. Self-Recursive & Mutually-Linked Multi-Body Crates (`linkCrateBodies := true`) -/

/-- Genuine self-recursive `V2026_06_01` `CapturedMir` body:
`fn sum_rec(n: u32) -> u32 { if n == 0 { 0 } else { n + sum_rec(n - 1) } }`. -/
def countdownSumRec : CapturedMir :=
  let recFnTy : Ty := { kind := .fnDef "crate::rec::sum_rec" [], layoutIdx := 0 }
  let recFnOp : Operand := .constant { ty := recFnTy, val := .zeroSized }
  mkBody "crate::rec::sum_rec" 1
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "n"),
      mkDecl tyU32 (some "n_minus_1"),
      mkDecl tyU32 (some "sub") ]
    [ mkBb []
        (.switchInt (.copy (loc 1)) { branches := [(0, 1)], otherwise := 2 }),
      mkBb [ mkStmt (.assign (loc 0) (.use (u32ConstOp 0))) ]
        .return_,
      mkBb [ mkStmt (.storageLive 2),
             mkStmt (.assign (loc 2) (.binaryOp .sub (.copy (loc 1)) (u32ConstOp 1))),
             mkStmt (.storageLive 3) ]
        (.call recFnOp [.copy (loc 2)] (loc 3) (some 3) .continue_),
      mkBb [ mkStmt (.assign (loc 0) (.binaryOp .add (.copy (loc 1)) (.copy (loc 3)))),
             mkStmt (.storageDead 3),
             mkStmt (.storageDead 2) ]
        .return_ ]

/-- Buggy self-recursive mutant: adds `n + 1 + sum_rec(n - 1)` instead of
`n + sum_rec(n - 1)` (returns `5` instead of `3` on `n = 2`). -/
def countdownSumRecMut : CapturedMir :=
  let recFnTy : Ty := { kind := .fnDef "crate::rec::sum_rec" [], layoutIdx := 0 }
  let recFnOp : Operand := .constant { ty := recFnTy, val := .zeroSized }
  mkBody "crate::rec::sum_rec" 1
    [ mkDecl tyU32 (some "ret"),
      mkDecl tyU32 (some "n"),
      mkDecl tyU32 (some "n_minus_1"),
      mkDecl tyU32 (some "sub"),
      mkDecl tyU32 (some "tmp") ]
    [ mkBb []
        (.switchInt (.copy (loc 1)) { branches := [(0, 1)], otherwise := 2 }),
      mkBb [ mkStmt (.assign (loc 0) (.use (u32ConstOp 0))) ]
        .return_,
      mkBb [ mkStmt (.storageLive 2),
             mkStmt (.assign (loc 2) (.binaryOp .sub (.copy (loc 1)) (u32ConstOp 1))),
             mkStmt (.storageLive 3) ]
        (.call recFnOp [.copy (loc 2)] (loc 3) (some 3) .continue_),
      mkBb [ mkStmt (.storageLive 4),
             mkStmt (.assign (loc 4) (.binaryOp .add (.copy (loc 1)) (u32ConstOp 1))),
             mkStmt (.assign (loc 0) (.binaryOp .add (.copy (loc 4)) (.copy (loc 3)))),
             mkStmt (.storageDead 4),
             mkStmt (.storageDead 3),
             mkStmt (.storageDead 2) ]
        .return_ ]

private theorem countdownSumRec_exec :
    execMirConcreteWithCallees 32 countdownSumRec [countdownSumRec]
      [u32Val 2] (initMemoryOfBody countdownSumRec) =
    .returned (u32Val 3)
      { initMemoryOfBody countdownSumRec with
        callees := [countdownSumRec], activeCallee := some countdownSumRec }
      [⟨.inr (.inl (.emit (.event 2))), PUnit.unit⟩,
       ⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩,
       ⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩] := rfl

private theorem countdownSumRecMut_exec :
    execMirConcreteWithCallees 32 countdownSumRecMut [countdownSumRecMut]
      [u32Val 2] (initMemoryOfBody countdownSumRecMut) =
    .returned (u32Val 5)
      { initMemoryOfBody countdownSumRecMut with
        callees := [countdownSumRecMut], activeCallee := some countdownSumRecMut }
      [⟨.inr (.inl (.emit (.event 2))), PUnit.unit⟩,
       ⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩,
       ⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩] := rfl

/-- Test 32: `ConcreteMirProgram.linkCrateBodies := true` closes the
self-recursion & mutually-linked multi-body crate completeness gap WITHOUT
reopening split-brain callee spoofing (pure `[propext]`):
- self-recursive `countdownSumRec` in `{ bodies := [countdownSumRec], linkCrateBodies := true }`
  has `programAdmitted = true`, executes inline across 3 recursive call frames
  (`n = 2 -> 1 -> 0`) to return `3`, and constructs a `ConcreteAdmitWitness` +
  `NonVacuousEntry`;
- buggy self-recursive `countdownSumRecMut` returns `5` and refutes
  `BodySatisfiesEntry` + `EnvelopeTheorem` on `v2026ConcreteExecModel`;
- mutually-linked 2-body crate `{ bodies := [callerCallHelper, helperStepGood], linkCrateBodies := true }`
  has `programAdmitted = true` and resolves `helperStepGood` inline via
  `effectiveCallees` with zero duplication in `callees`;
- split-brain spoofing `{ bodies := [callerCallHelper, helperStepMut], callees := [helperStepGood], linkCrateBodies := true }`
  STILL fails `programAdmitted = false` (`¬ EnvelopeTheorem`). -/
theorem test_self_recursive_and_mutually_linked_crate_programs :
    let gaps : List DisclosedGap := [.unbridgedSemantics "v2026_06_01_concrete_mir"]
    let recProgGood : ConcreteMirProgram :=
      { bodies := [countdownSumRec], callees := [], linkCrateBodies := true }
    let recProgMut : ConcreteMirProgram :=
      { bodies := [countdownSumRecMut], callees := [], linkCrateBodies := true }
    let mutualProg : ConcreteMirProgram :=
      { bodies := [callerCallHelper, helperStepGood], callees := [], linkCrateBodies := true }
    let splitProg : ConcreteMirProgram :=
      { bodies := [callerCallHelper, helperStepMut], callees := [helperStepGood], linkCrateBodies := true }
    let recPre : List Value → Memory → Prop :=
      fun a m => a = [u32Val 2] ∧ m = initMemoryOfBody countdownSumRec
    let recPost : List Value → Memory → Value → Memory → Prop :=
      fun _ _ r _ => r = u32Val 3
    let recEntry : VerifiedEntry Nat (List Value × Memory) Value Memory :=
      { identity := "crate::rec::sum_rec"
        sig := 1
        contract :=
          { behaviorPre := fun q => recPre q.1 q.2
            postReturn := fun q r m => recPost q.1 q.2 r m
            effects := { terminates := true, noUnwind := true, noAbort := true } } }
    v2026ConcreteExecModel.programAdmitted recProgGood = true ∧
    (∃ m₁ tr, execMirConcreteWithCallees 32 countdownSumRec recProgGood.effectiveCallees
        [u32Val 2] (initMemoryOfBody countdownSumRec) = .returned (u32Val 3) m₁ tr) ∧
    NonVacuousEntry v2026ConcreteExecModel countdownSumRec (fun q => recPre q.1 q.2) ∧
    (∃ m₁ tr, execMirConcreteWithCallees 32 countdownSumRecMut recProgMut.effectiveCallees
        [u32Val 2] (initMemoryOfBody countdownSumRecMut) = .returned (u32Val 5) m₁ tr) ∧
    ¬ EnvelopeTheorem (mkEnvelope v2026ConcreteExecModel recProgMut
        [recEntry] [] [] [.forallSafety, .termination] gaps) ∧
    v2026ConcreteExecModel.programAdmitted mutualProg = true ∧
    (∃ m₁, execMirConcreteWithCallees 16 callerCallHelper mutualProg.effectiveCallees
        [u32Val 41] (initMemoryOfBody callerCallHelper) = .returned (u32Val 42) m₁ []) ∧
    v2026ConcreteExecModel.programAdmitted splitProg = false ∧
    (∀ entries stubs refs shapes gaps',
      ¬ EnvelopeTheorem (mkEnvelope v2026ConcreteExecModel splitProg entries stubs refs shapes gaps')) := by
  intro gaps recProgGood recProgMut mutualProg splitProg recPre recPost recEntry
  let wGood : ConcreteAdmitWitness countdownSumRec [countdownSumRec] recPre recPost :=
    { fuel := 32
      args := [u32Val 2]
      mem₀ := initMemoryOfBody countdownSumRec
      retVal := u32Val 3
      mem₁ := { initMemoryOfBody countdownSumRec with
                callees := [countdownSumRec], activeCallee := some countdownSumRec }
      trace := [⟨.inr (.inl (.emit (.event 2))), PUnit.unit⟩,
                ⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩,
                ⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩]
      h_wf := rfl
      h_callees_wf := rfl
      h_arity := rfl
      h_args_ty := ⟨u32Val_valid rfl, True.intro⟩
      h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, ⟨True.intro, True.intro⟩⟩
      h_pre := ⟨rfl, rfl⟩
      h_exec := countdownSumRec_exec
      h_post := rfl }
  have hNotSatMut :
      ¬ BodySatisfiesEntry v2026ConcreteExecModel recProgMut 0 gaps
          countdownSumRecMut recEntry :=
    refute_bodySatisfiesEntry_of_execReturn (prog := recProgMut) (defId := 0) (fuel := 32)
      (args := [u32Val 2]) (mem₀ := initMemoryOfBody countdownSumRecMut)
      (retVal' := u32Val 5)
      (mem₁' := { initMemoryOfBody countdownSumRecMut with
                  callees := [countdownSumRecMut], activeCallee := some countdownSumRecMut })
      (tr := [⟨.inr (.inl (.emit (.event 2))), PUnit.unit⟩,
              ⟨.inr (.inl (.emit (.event 1))), PUnit.unit⟩,
              ⟨.inr (.inl (.emit (.event 0))), PUnit.unit⟩])
      rfl rfl rfl ⟨u32Val_valid rfl, True.intro⟩
      (rootEntryMemoryFor_initMemoryOfBody rfl True.intro) ⟨rfl, rfl⟩ countdownSumRecMut_exec
      (fun hEq => u32Val_ne_of_beq_false (a := 5) (b := 3) rfl hEq)
  have hNotEnvMut :
      ¬ EnvelopeTheorem (mkEnvelope v2026ConcreteExecModel recProgMut
          [recEntry] [] [] [.forallSafety, .termination] gaps) :=
    refute_envelopeTheorem_of_no_bodySatisfiesEntry (List.Mem.head _) ⟨hNotSatMut, True.intro⟩
  exact ⟨rfl, ⟨_, _, countdownSumRec_exec⟩, no_vacuous_precondition_v2026 wGood,
    ⟨_, _, countdownSumRecMut_exec⟩, hNotEnvMut, rfl, ⟨_, rfl⟩, rfl,
    (fun _ _ _ _ _ => not_envelopeTheorem_of_programAdmitted_false rfl)⟩

/-! ## 6. Self-Tested Trailing `run_cmd` Axiom, Hygiene & Transitive-Source Gate

Kernel-replays EVERY constant of BOTH `Anneal.Diag.ConcreteRefuteV2026` AND this
test module into fresh import environments via `Lean.Kernel.Environment.replay`
(checking zero shadowed base constants, zero dropped entries, and post-replay
presence in the returned `Kernel.Environment`), enforces trailing-gate integrity
(exact single uncommented gate summary marker, zero trailing tokens on the
marker's line after its closing quote, and strictly the closing `end` afterward),
self-tests 27 independent detectors with exact diagnostic fragments
(`Classical.choice`, real `withoutModifyingEnv`+`addDecl`+`auditConst` probes
for `sorryAx`, `Lean.ofReduceNat`, `Lean.ofReduceBool`, and `Lean.trustCompiler`,
unsafe-rec companion name, sparse-cases body reference, `Quot.sound` under
`propextOnly`, `unsafe`, `opaque`/`partial`, `axiom`, unauthorized `Quot.sound`
transitive source, unauthorized `Classical.choice` transitive source,
`Lean`-module transitive leak, unpinned `Lean`-prefixed constants
(`Lean.reduceBool`, `Lean.Order.*` outside `Trusted.ITree.Diverges`, and
`Lean.injEq_helper` outside compiler-generated `*.injEq` theorems), direct
`checkNoLeanModule` foreign-dialect probe (`Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn`),
non-thin allowlist entries, strict AST-type-checked generated-theorem classifier
with real `addDecl` spoof probes including `clampAddGood.eq_1 : clampAddGood = clampAddGood`,
`replayConstMapInto` ill-typed + shadowed-base probes, and trailing-gate
after-gate / duplicate-marker / same-line-code / commented-marker probes), then
audits EVERY declaration of `Anneal.Diag.ConcreteRefuteV2026` AND this test
module (including strict zero-`Lean.*` non-`injEq` `Diverges`-pruned checks on
BOTH modules), O(V+E) `allowOpaque := true` transitive-source isolation,
statement-level inheritance of every allowlisted non-`propext` axiom, the pinned
`V2026_06_01` dialect, and exact user-theorem coverage bijections. -/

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
    [``sorryAx, ``Lean.ofReduceBool, ``Lean.ofReduceNat, ``Lean.trustCompiler]
  -- Strict AST-type-checked generated-theorem classifier. ONLY genuine
  -- compiler-generated theorems matching both their exact name/parent kind AND
  -- their exact compiler-generated statement shape are exempt from the coverage
  -- bijection, closing spoofs like `clampAddGood.eq_1 : True`,
  -- `clampAddGood.eq_def : True`, `ConcreteRun.refl.injEq : True`,
  -- `ConcreteOutcome.outOfFuel.injEq : True`, `ConcreteOutcome.brecOn : True`,
  -- and unreferenced `foo._proof_99 : True`.
  let isNumSuffix (pfx s : String) : Bool :=
    let cs := s.toList
    let ps := pfx.toList
    s.startsWith pfx && cs.length > ps.length && (cs.drop ps.length).all Char.isDigit
  let rec stripForall (e : Expr) : Expr :=
    match e with
    | .forallE _ _ b _ => stripForall b
    | _ => e
  let isPropSort (ty : Expr) : Bool :=
    match stripForall ty with
    | .sort .zero => true
    | _ => false
  let hasEqOfCtor (p : Name) (e : Expr) : Bool :=
    let rec go (e : Expr) : Bool :=
      match e with
      | .forallE _ dom b _ =>
        let domFn := dom.getAppFn.constName?
        let domArgs := dom.getAppArgs
        let isEqCtor :=
          domFn == some ``Eq && domArgs.size == 3 &&
          domArgs[1]!.getAppFn.constName? == some p &&
          domArgs[2]!.getAppFn.constName? == some p
        isEqCtor || go b
      | _ => false
    go e
  let isGeneratedThmIn (e : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
    e.isProjectionFn c ||
    (match c with
     | .str p s =>
       match e.find? p with
       | none => false
       | some pci =>
         let body := stripForall ci.type
         let head := body.getAppFn.constName?
         let args := body.getAppArgs
         match pci with
         | .ctorInfo cti =>
           let nonProp :=
             match e.find? cti.induct with
             | some (.inductInfo ii) => !isPropSort ii.type
             | _ => false
           if !nonProp then false
           else if s == "sizeOf_spec" then
             head == some ``Eq && args.size == 3 &&
               args[1]!.getAppFn.constName? == some ``SizeOf.sizeOf &&
               ci.type.getUsedConstants.contains p
           else if s == "injEq" then
             cti.numFields > 0 && head == some ``Eq && args.size == 3 &&
               args[1]!.getAppFn.constName? == some ``Eq &&
               args[1]!.getAppArgs.size == 3 &&
               args[1]!.getAppArgs[1]!.getAppFn.constName? == some p &&
               args[1]!.getAppArgs[2]!.getAppFn.constName? == some p
           else if s == "inj" then
             cti.numFields > 0 && hasEqOfCtor p ci.type
           else false
         | .inductInfo _ =>
           (s == "brecOn" || s == "binductionOn") &&
             ci.type.getUsedConstants.contains (Name.str p "below")
         | .defnInfo _ =>
           let parentRefs : Bool :=
             pci.type.getUsedConstants.contains c ||
             (match pci.value? (allowOpaque := true) with
              | some v => v.getUsedConstants.contains c
              | none => false)
           isNumSuffix "_proof_" s && parentRefs
         | _ => false
     | _ => false)
  let isGeneratedThm (c : Name) (ci : ConstantInfo) : Bool :=
    isGeneratedThmIn env c ci
  -- Dialect pin: every `Trusted.Rustc.<dialect>.*` module reachable from the
  -- audited constants must be the pinned `V2026_06_01` dialect.
  let isForeignDialect (mname : Name) : Bool :=
    let comps := mname.components
    comps.length ≥ 3 && comps[0]! == `Trusted && comps[1]! == `Rustc &&
      comps[2]! != `V2026_06_01
  -- The only `Lean`-prefixed constant allowed outside `Trusted.ITree.Diverges`
  -- (the `injEq` helper used by compiler-generated `injEq` theorems).
  let leanPrefixAllowed : List Name := [`Lean.injEq_helper]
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
  -- Transitive `Lean`-module / `Lean`-prefix / foreign-dialect audit. `stops`
  -- prunes the BFS; `allowOrder` additionally admits `Lean.Order.*` constants of
  -- `Init.Internal.Order.Basic` (reachable ONLY through the `coinductive_fixpoint`
  -- inside `Trusted.ITree.Diverges`); `allowInjEq` additionally admits
  -- `Init.Core`'s `Lean.injEq_helper` (reachable ONLY through compiler-generated
  -- `*.injEq` theorems). With `allowOrder := false` and `allowInjEq := false`,
  -- strictly ZERO `Lean`-prefixed constants of any kind are permitted.
  let checkNoLeanModule (loc : String) (roots : Array Name) (stops : NameSet)
      (allowOrder : Bool) (allowInjEq : Bool := true) :
      CommandElabM (Nat × List Name) := do
    let mut vis : NameSet := {}
    let mut q : Array Name := roots
    let mut i : Nat := 0
    let mut transUnsafe : List Name := []
    while i < q.size do
      let cur := q[i]!
      i := i + 1
      if vis.contains cur || stops.contains cur then continue
      vis := vis.insert cur
      if hasUnsafeRec cur then transUnsafe := cur :: transUnsafe
      if let some midx := env.getModuleIdxFor? cur then
        let mname := env.header.moduleNames[midx.toNat]!
        if mname.getRoot == `Lean then
          throwError "audit: Lean-module dependency {cur} (from {mname}) in {loc}"
        if isForeignDialect mname then
          throwError "audit: foreign-dialect dependency {cur} (from {mname}) in {loc}"
        if cur.getRoot == `Lean then
          let isInj : Bool := allowInjEq && leanPrefixAllowed.contains cur
          let isOrder : Bool :=
            allowOrder && mname == `Init.Internal.Order.Basic &&
              (`Lean.Order).isPrefixOf cur
          unless isInj || isOrder do
            throwError "audit: unpinned Lean-prefixed dependency {cur} (from {mname}) in {loc}"
      if let some ci := env.find? cur then
        let deps := ci.type.getUsedConstants ++
          match ci.value? (allowOpaque := true) with
          | some v => v.getUsedConstants
          | none => #[]
        for d in deps do
          if !vis.contains d && !stops.contains d then q := q.push d
    return (vis.size, transUnsafe)
  -- Statement-level inheritance: an allowlisted constant may only carry a
  -- non-`propext` axiom if its STATEMENT TYPE already depends on one of the
  -- pinned immutable `Trusted.*` sources (a "thin wrapper"), never merely its
  -- proof.
  let checkThinWrapper (loc label : String) (c : Name) (sources : List Name) :
      CommandElabM Unit := do
    let some ci := env.find? c
      | throwError "audit: allowlisted {c} not found in {loc}"
    let tyRoots := ci.type.getUsedConstants
    unless sources.any (fun src => (findSourceLeak tyRoots {} src).isSome) do
      throwError "audit: non-thin {label} allowlist entry {c} in {loc}"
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
  -- Kernel replay: re-check every constant with the kernel in a FRESH
  -- environment built from the module's own imports. `collectAxioms` trusts the
  -- environment as given, so a declaration admitted under
  -- `set_option debug.skipKernelTC true` (or a stale / tampered `.olean`) would
  -- otherwise pass with zero axioms even when its statement is false.
  -- Also rejects any constant already present in `base` (closing `Lean.Replay`'s
  -- duplicate-theorem silent skip) and verifies every replayed name lands in
  -- the returned `Kernel.Environment` (closing any silent skip).
  let replayConstMapInto (label : String) (base : Environment)
      (entries : Array (Name × ConstantInfo)) : CommandElabM Nat := do
    let mut consts : Std.HashMap Name ConstantInfo := {}
    for (c, ci) in entries do
      if base.contains c then
        throwError "audit: kernel replay: {c} already exists in replay base for {label}"
      if consts.contains c then
        throwError "audit: kernel replay: duplicate constant {c} in {label}"
      consts := consts.insert c ci
    if consts.size != entries.size then
      throwError "audit: kernel replay: count mismatch in {label}"
    let r : Except IO.Error Kernel.Environment ←
      ((base.toKernelEnv.replay consts).toBaseIO : BaseIO _)
    match r with
    | Except.ok replayedEnv =>
      for (c, _) in entries do
        unless (replayedEnv.find? c).isSome do
          throwError "audit: kernel replay silently skipped {c} in {label}"
      pure consts.size
    | Except.error e => throwError "audit: kernel replay rejected {label}: {e.toString}"
  let replayInto (label : String) (base : Environment) (names : Array Name) :
      CommandElabM Nat := do
    let mut entries : Array (Name × ConstantInfo) := #[]
    for c in names do
      let some ci := env.find? c
        | throwError "audit: kernel replay: {c} not found in {label}"
      entries := entries.push (c, ci)
    replayConstMapInto label base entries
  let some theoryModIdx := env.getModuleIdx? `Anneal.Diag.ConcreteRefuteV2026
    | throwError "audit: Anneal.Diag.ConcreteRefuteV2026 is not imported"
  let theoryBase ←
    importModules env.header.moduleData[theoryModIdx.toNat]!.imports {} (loadExts := false)
  let selfTestCount ← IO.mkRef (0 : Nat)
  let expectThrow (label expectedFrag : String) (act : CommandElabM Unit) :
      CommandElabM Unit := do
    selfTestCount.modify (· + 1)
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
  -- End-to-end synthetic-theorem probe through real `addDecl` + `collectAxioms`
  -- + `auditConst` inside `withoutModifyingEnv` (zero env residue, zero warnings).
  let selfTestRealThm (label expectedFrag : String) (allowed : List Name)
      (thmName : Name) (ty val : Expr) : CommandElabM Unit := do
    expectThrow label expectedFrag do
      withoutModifyingEnv do
        liftCoreM <| withOptions (fun o => o.setBool (Name.mkStr2 "warn" ("sor" ++ "ry")) false) do
          addDecl <| .thmDecl {
            name := thmName
            levelParams := []
            type := ty
            value := val
          }
        let env' ← getEnv
        let some ci := env'.find? thmName
          | throwError "audit self-test: failed to add probe theorem {thmName}"
        let _ ← auditConst "self-test" allowed thmName ci
        pure ()
  -- 20 detector self-tests:
  selfTestConst "Classical.choice" "depends on forbidden axiom Classical.choice"
    constructive ``Classical.em
  selfTestRealThm "sorryAx (real collectAxioms)" "depends on forbidden axiom sorryAx"
    totalAllowed `_auditProbeSorry (mkConst ``False)
    (mkApp2 (mkConst ``sorryAx [Level.zero]) (mkConst ``False) (mkConst ``false))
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
    let _ ← checkNoLeanModule "self-test" #[``Lean.Elab.Command.elabCommand] {} true
    pure ()
  let some rnCi := env.find? ``Lean.ofReduceNat
    | throwError "audit self-test: Lean.ofReduceNat missing"
  selfTestRealThm "Lean.ofReduceNat (real collectAxioms)"
    "depends on forbidden axiom Lean.ofReduceNat"
    totalAllowed `_auditProbeReduceNat rnCi.type (mkConst ``Lean.ofReduceNat)
  let some rbCi := env.find? ``Lean.ofReduceBool
    | throwError "audit self-test: Lean.ofReduceBool missing"
  selfTestRealThm "Lean.ofReduceBool (real collectAxioms)"
    "depends on forbidden axiom Lean.ofReduceBool"
    totalAllowed `_auditProbeReduceBool rbCi.type (mkConst ``Lean.ofReduceBool)
  let some tcCi := env.find? ``Lean.trustCompiler
    | throwError "audit self-test: Lean.trustCompiler missing"
  selfTestRealThm "Lean.trustCompiler (real collectAxioms)"
    "depends on forbidden axiom Lean.trustCompiler"
    totalAllowed `_auditProbeTrustCompiler tcCi.type (mkConst ``Lean.trustCompiler)
  expectThrow "unpinned Lean-prefixed constant (Lean.reduceBool)"
      "unpinned Lean-prefixed dependency" do
    let _ ← checkNoLeanModule "self-test" #[``Lean.reduceBool] {} true
    pure ()
  expectThrow "Lean.Order outside Trusted.ITree.Diverges"
      "unpinned Lean-prefixed dependency" do
    let _ ← checkNoLeanModule "self-test" #[``Trusted.ITree.Diverges] {} false
    pure ()
  expectThrow "foreign-dialect dependency (real V2026_08_01)"
      "foreign-dialect dependency" do
    let _ ← checkNoLeanModule "self-test"
      #[``Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn] {} true
    pure ()
  expectThrow "foreign-dialect allow-pinned check" "foreign-dialect pinned verified" do
    if isForeignDialect `Trusted.Rustc.V2026_06_01.MirSemantics.Machine ||
        isForeignDialect `Trusted.MirSemantics ||
        isForeignDialect `Anneal.Diag.ConcreteRefuteV2026 then
      throwError "pinned dialect module was flagged"
    throwError "foreign-dialect pinned verified"
  expectThrow "non-thin allowlist entry" "non-thin Quot.sound allowlist entry"
    (checkThinWrapper "self-test" "Quot.sound" ``Trusted.CoInd.CoInd.approx_eq
      [``Trusted.CoInd.CoInd.cofix, ``Trusted.CoInd.CoInd.fold])
  expectThrow "generated-theorem classifier" "generated-theorem classifier verified" do
    let expectClassExisting (label : String) (c : Name) (expected : Bool) :
        CommandElabM Unit := do
      let some ci := env.find? c
        | throwError "classifier sample missing for {label} ({c})"
      unless isGeneratedThm c ci == expected do
        throwError "classifier mismatch on {label} ({c})"
    let expectSpoofRejected (label : String) (c : Name) :
        CommandElabM Unit := do
      withoutModifyingEnv do
        liftCoreM <| addDecl <| .thmDecl {
          name := c
          levelParams := []
          type := mkConst ``True
          value := mkConst ``True.intro
        }
        let env' ← getEnv
        let some ci := env'.find? c
          | throwError "classifier spoof missing for {label} ({c})"
        if isGeneratedThmIn env' c ci then
          throwError "classifier accepted spoof {label} ({c})"
    expectClassExisting "constructor injEq"
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteOutcome.returned.injEq true
    expectClassExisting "structure projection"
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteAdmitWitness.h_post true
    expectClassExisting "defn numbered proof auxiliary"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.ConcreteAdmitWitness.ofStateless
        "_proof_1") true
    expectClassExisting "inductive brecOn"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.ConcreteRun "brecOn") true
    expectClassExisting "user theorem"
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant false
    -- Real `addDecl` spoof theorems that MUST all be rejected (`false`):
    expectSpoofRejected "eq_-prefixed hidden helper"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.ConcreteAdmitWitness "eq_hidden")
    expectSpoofRejected "underscore-prefixed hidden helper"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant "_hidden")
    expectSpoofRejected "inj under a non-constructor"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant "inj")
    expectSpoofRejected "non-numeric _proof_ suffix"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.ConcreteAdmitWitness.ofStateless "_proof_x")
    expectSpoofRejected "unreferenced numbered _proof_ helper"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.ConcreteAdmitWitness.ofStateless "_proof_99")
    expectSpoofRejected "thmInfo eq_1 spoof"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant "eq_1")
    expectSpoofRejected "thmInfo eq_def spoof"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant "eq_def")
    expectSpoofRejected "thmInfo congr_eq_1 spoof"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant "congr_eq_1")
    expectSpoofRejected "thmInfo _proof_1 spoof"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant "_proof_1")
    expectSpoofRejected "defn eq_1 spoof (: True)"
      (Name.str ``clampAddGood "eq_1")
    expectSpoofRejected "defn eq_def spoof (: True)"
      (Name.str ``clampAddGood "eq_def")
    expectSpoofRejected "defn congr_eq_1 spoof (: True)"
      (Name.str ``clampAddGood "congr_eq_1")
    expectSpoofRejected "Prop-ctor injEq spoof (: True)"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.ConcreteRun.refl "injEq")
    expectSpoofRejected "Prop-ctor sizeOf_spec spoof (: True)"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.ConcreteRun.refl "sizeOf_spec")
    expectSpoofRejected "0-ary ctor injEq spoof (: True)"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.ConcreteOutcome.outOfFuel "injEq")
    expectSpoofRejected "fake brecOn spoof (: True)"
      (Name.str ``Anneal.Diag.ConcreteRefuteV2026.ConcreteOutcome "brecOn")
    -- Shape-matching `eq_1` spoof (`clampAddGood = clampAddGood := rfl`) MUST ALSO be rejected:
    withoutModifyingEnv do
      let c := Name.str ``clampAddGood "eq_1"
      let eqTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero])
        (mkConst ``Trusted.Rustc.V2026_06_01.MirAst.CapturedMir)
        (mkConst ``clampAddGood) (mkConst ``clampAddGood)
      let eqVal := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
        (mkConst ``Trusted.Rustc.V2026_06_01.MirAst.CapturedMir)
        (mkConst ``clampAddGood)
      liftCoreM <| addDecl <| .thmDecl {
        name := c, levelParams := [], type := eqTy, value := eqVal
      }
      let env' ← getEnv
      let some ci := env'.find? c
        | throwError "classifier eq_1 spoof missing"
      if isGeneratedThmIn env' c ci then
        throwError "classifier accepted shape-matching eq_1 spoof ({c})"
    throwError "generated-theorem classifier verified"
  expectThrow "kernel replay of an ill-typed theorem" "kernel replay rejected" do
    let bogus : ConstantInfo := .thmInfo
      { name := `auditReplaySelfTestBogus, levelParams := []
        type := mkConst ``False, value := mkConst ``True.intro }
    let _ ← replayConstMapInto "self-test" theoryBase #[(`auditReplaySelfTestBogus, bogus)]
    pure ()
  expectThrow "kernel replay of shadowed base constant" "already exists in replay base" do
    let some divCi := env.find? ``Trusted.ITree.Diverges
      | throwError "audit self-test: Trusted.ITree.Diverges missing"
    let _ ← replayConstMapInto "self-test" theoryBase #[(``Trusted.ITree.Diverges, divCi)]
    pure ()
  -- Trailing-position check: this gate only audits constants that exist when
  -- it runs, so ANY command placed after it (or ANY same-line `; ...` statement
  -- appended after the `logInfo` call on the marker line!) would escape every
  -- check above. The gate summary marker must occur exactly once in the source
  -- on an uncommented line, with zero trailing tokens after its closing quote
  -- on that line, and followed ONLY by the closing `end` of the namespace.
  let gateMarker : String := "GATE " ++ "PASSED: " ++ "selfTests="
  let closingEnd : String := "end " ++ "Anneal.Mir.ConcreteRefuteAndSpecAdequacyTests"
  let checkNothingAfterGate (src : String) : CommandElabM Unit := do
    let parts := src.splitOn gateMarker
    if parts.length != 2 then
      throwError "audit: gate summary marker must occur exactly once (found {parts.length - 1})"
    let beforeMarker := parts.head!
    let markerLinePrefix := (beforeMarker.splitOn "\n").getLast!
    let trimmedPrefix := markerLinePrefix.trimAscii.toString
    if !trimmedPrefix.startsWith "logInfo m!\"" || (trimmedPrefix.splitOn "\"").length != 2 then
      throwError "audit: malformed or commented-out gate summary line"
    let afterMarker := parts.getLast!
    let afterLines := afterMarker.splitOn "\n"
    let markerLineTail := afterLines.head!
    let quoteParts := markerLineTail.splitOn "\""
    if quoteParts.length != 2 || quoteParts.getLast!.trimAscii.toString != "" then
      throwError "audit: trailing tokens on gate summary line escape the audit"
    let rest := "\n".intercalate (afterLines.drop 1)
    unless rest.trimAscii.toString == closingEnd do
      throwError "audit: commands after the trailing gate escape the audit"
  expectThrow "declaration after the trailing gate" "escape the audit"
    (checkNothingAfterGate
      ("run_cmd do\n  logInfo m!\"" ++ gateMarker ++ "1\"\n\n" ++
        "theorem afterGate : (2 : Nat) + 2 = 5 := by decide +kernel\n\n" ++
        closingEnd ++ "\n"))
  expectThrow "duplicated gate summary marker" "must occur exactly once"
    (checkNothingAfterGate
      ("run_cmd do\n  logInfo m!\"" ++ gateMarker ++ "1\"\n" ++
        "theorem afterGate : True := trivial\n" ++
        "run_cmd Lean.logInfo m!\"" ++ gateMarker ++ "2\"\n" ++ closingEnd ++ "\n"))
  expectThrow "same-line statement after gate logInfo" "trailing tokens on gate summary line"
    (checkNothingAfterGate
      ("run_cmd do\n  logInfo m!\"" ++ gateMarker ++ "1\"; liftCoreM (pure ())\n\n" ++
        closingEnd ++ "\n"))
  expectThrow "commented-out gate summary line" "commented-out gate summary line"
    (checkNothingAfterGate
      ("run_cmd do\n  -- logInfo m!\"" ++ gateMarker ++ "1\"\n\n" ++
        closingEnd ++ "\n"))
  expectThrow "Lean.injEq_helper outside *.injEq" "unpinned Lean-prefixed dependency" do
    let _ ← checkNoLeanModule "self-test" #[`Lean.injEq_helper] {} false false
    pure ()
  checkNothingAfterGate (← getFileMap).source
  if (← selfTestCount.get) != 27 then
    throwError "audit self-test: expected 27 detector self-tests, ran {← selfTestCount.get}"
  -- Exact allowlists for `Anneal.Diag.ConcreteRefuteV2026`:
  let mirTreeQuotAllowed : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.elim_cofix_unfold,
      ``Anneal.Diag.ConcreteRefuteV2026.elim_fold_unfold,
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
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_not_reachesRet_of_all_outOfFuel,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_treeSafe_of_all_outOfFuel,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_not_productive_of_tauCycle,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_productive_of_obsCycle,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_handled_reachesRet,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_handled_not_treeSafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_claim_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_claim_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_statefulClaim_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_statefulClaim_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_verificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_statefulVerificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularVerificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.interp_reachesRet_of_tauStar_ret,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularClaim_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularClaim_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularClaim_of_silentExecReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.statefulClaim_holds_vacuously_of_diverges,
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant_refutes_statefulClaim,
      ``Anneal.Diag.ConcreteRefuteV2026.loopInvViolation_reaches_mirTree ]
  let totalClaimClassicalAllowed : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.refute_totalClaim_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_totalClaim_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_totalClaim_of_execPanic,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_totalClaim_of_execAbort,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_totalClaim_of_silentDiverges,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_totalVerificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant_refutes_totalClaim ]
  let modularFoldOnly : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.elim_fold_unfold,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_handled_reachesRet,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcrete_handled_not_treeSafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularClaim_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularClaim_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularClaim_of_silentExecReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_modularVerificationResult_of_not_holds ]
  checkNoDup "mirTreeQuotAllowed" mirTreeQuotAllowed
  checkNoDup "totalClaimClassicalAllowed" totalClaimClassicalAllowed
  -- Exact user-theorem coverage pins for `Anneal.Diag.ConcreteRefuteV2026`:
  let theoryZeroPublicPins : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.rootEntryMemoryForProgram_nil,
      ``Anneal.Diag.ConcreteRefuteV2026.not_rootEntryMemoryFor_of_tampered_static,
      ``Anneal.Diag.ConcreteRefuteV2026.not_rootEntryMemoryFor_of_corrupt_mut_static,
      ``Anneal.Diag.ConcreteRefuteV2026.not_rootEntryMemoryForProgram_of_tampered_callee_static,
      ``Anneal.Diag.ConcreteRefuteV2026.capturedAllocationEq_sound,
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteOutcome.prependTrace_outOfFuel,
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteOutcome.prependEvent_eq_outOfFuel_inv,
      ``Anneal.Diag.ConcreteRefuteV2026.initMachineStateWithCallees_eq_withMemory,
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
      ``Anneal.Diag.ConcreteRefuteV2026.rootEntryMemory_effective_callees,
      ``Anneal.Diag.ConcreteRefuteV2026.rootEntryMemoryFor_effective_traitImpls,
      ``Anneal.Diag.ConcreteRefuteV2026.rootEntryMemoryFor_initMemoryOfBody,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_allCrateItemsHold_head,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_allCrateItemsHold_tail,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_crateClaim_of_empty,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_crateVerificationResult_of_not_holds,
      ``Anneal.Diag.ConcreteRefuteV2026.not_returnFixed_dichotomy_of_ambientMemoryInsensitive,
      ``Anneal.Diag.ConcreteRefuteV2026.ambient_frame_non_vacuity,
      ``Anneal.Diag.ConcreteRefuteV2026.ambientFrameNonVacuousExactOn_implies_adequacy,
      ``Anneal.Diag.ConcreteRefuteV2026.not_ambientFrameNonVacuousExactOn_of_unsat_pre,
      ``Anneal.Diag.ConcreteRefuteV2026.not_ambientFrameNonVacuousExactOn_of_unsat_post,
      ``Anneal.Diag.ConcreteRefuteV2026.not_ambientFrameNonVacuousExactOn_of_const_obs,
      ``Anneal.Diag.ConcreteRefuteV2026.not_ambientFrameNonVacuousExactOn_of_returnBlind,
      ``Anneal.Diag.ConcreteRefuteV2026.conjoinClauses_mem,
      ``Anneal.Diag.ConcreteRefuteV2026.conjoinClauses_subset,
      ``Anneal.Diag.ConcreteRefuteV2026.not_ambientFrameRefute_of_ambientInsensitive,
      ``Anneal.Diag.ConcreteRefuteV2026.vacuity_deadPrecondition_sound,
      ``Anneal.Diag.ConcreteRefuteV2026.vacuity_trivialPostcondition_sound ]
  let theoryPropextPublicPins : List Name :=
    [ ``Anneal.Diag.ConcreteRefuteV2026.approx_interp_reachesRet_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.approx_interp_not_treeSafe_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.calleesStaticsCoveredByBody_of_get?,
      ``Anneal.Diag.ConcreteRefuteV2026.allStaticsIntact_of_programAdmitted_and_entryDom,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_outOfFuel_of_runSteps,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_outOfFuel_of_cycle,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteRunSteps_add,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteRunSteps_split,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteTauSteps_add,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteTauSteps_prefix,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteTauSteps_to_runSteps,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteTauSteps_all_of_cycle,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_outOfFuel_of_tauCycle,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteRunSteps_approx_reaches,
      ``Anneal.Diag.ConcreteRefuteV2026.approx_reaches_steps_of_all_outOfFuel,
      ``Anneal.Diag.ConcreteRefuteV2026.approx_not_reachesRet_of_all_outOfFuel,
      ``Anneal.Diag.ConcreteRefuteV2026.approx_treeSafe_of_all_outOfFuel,
      ``Anneal.Diag.ConcreteRefuteV2026.approx_tauStar_preserves_infTau,
      ``Anneal.Diag.ConcreteRefuteV2026.approx_not_productive_of_tauCycle,
      ``Anneal.Diag.ConcreteRefuteV2026.approx_tauStar_stabilizes_of_runSteps_nonEmpty,
      ``Anneal.Diag.ConcreteRefuteV2026.approx_productive_of_obsCycle,
      ``Anneal.Diag.ConcreteRefuteV2026.bodyMut_ne_bodyGood_of_diverges,
      ``Anneal.Diag.ConcreteRefuteV2026.not_bodySatisfiesEntry_of_undisclosed_unsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.not_bodyRefutesUB_of_undisclosed_unsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteDivergeWitness.outOfFuel,
      ``Anneal.Diag.ConcreteRefuteV2026.not_loopInvNonVacuouslyMaintained_of_diverges,
      ``Anneal.Diag.ConcreteRefuteV2026.not_concreteAdmitWitness_of_diverges,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_diverges_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_diverges,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_singleBody_envelopeTheorem_of_diverges_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_singleBody_envelopeTheorem_of_diverges,
      ``Anneal.Diag.ConcreteRefuteV2026.not_concreteDivergeWitness_of_terminal,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteStatelessWithCallees_eq_withCallees,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_zero,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_step_tau,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_step_obs,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_of_tauSteps,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_of_runSteps,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_fuel_mono,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_det_across_fuel,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteWithCallees_det,
      ``Anneal.Diag.ConcreteRefuteV2026.bodyMut_ne_bodyGood_of_outcome_ne,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_sound,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesRet,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesPanic,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesAbort,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesFault,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesExternalCall,
      ``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState_approx_reachesRet_unique,
      ``Anneal.Diag.ConcreteRefuteV2026.forall_get?_of_allItemsAt,
      ``Anneal.Diag.ConcreteRefuteV2026.forall_get?_of_allBodiesAt,
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteRefuteWitness.input_pre,
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteRefuteWitness.wellFormed_of_mutantBacked,
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteRefuteWitness.postconditionDichotomy_of_postDiscriminatingAt,
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteRefuteWitness.not_postDiscriminatingAt_of_forwardOutputInsensitive,
      ``Anneal.Diag.ConcreteRefuteV2026.DualPolarWitness.bodies_ne_and_wf_of_stronglyPostAdequate,
      ``Anneal.Diag.ConcreteRefuteV2026.DualPolarWitness.postconditionDichotomy_of_postAdequate,
      ``Anneal.Diag.ConcreteRefuteV2026.DualPolarWitness.not_postAdequate_of_forwardOutputInsensitive,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_allCrateItemsHold_of_get?,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_crateClaim_of_not_item,
      ``Anneal.Diag.ConcreteRefuteV2026.bodyRefutesUB_of_execFault_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.bodyRefutesUB_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.not_bodyRefutesUB_of_unsafe_safetyPre_blocks,
      ``Anneal.Diag.ConcreteRefuteV2026.not_faultsUB_of_exec_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.not_faultsUB_of_exec,
      ``Anneal.Diag.ConcreteRefuteV2026.not_faultsUB_of_missing_body,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execReturn_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execReturn,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execFault_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execExternalCall_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execExternalCall,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execPanic_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execPanic,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execPanic_postUnwind_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execPanic_postUnwind,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execAbort_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execAbort,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execAbort_postAbort_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_bodySatisfiesEntry_of_execAbort_postAbort,
      ``Anneal.Diag.ConcreteRefuteV2026.not_envelopeTheorem_of_programAdmitted_false,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_envelopeTheorem_of_no_bodySatisfiesEntry_withUnsafe,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_envelopeTheorem_of_no_bodySatisfiesEntry,
      ``Anneal.Diag.ConcreteRefuteV2026.refute_singleBody_envelopeTheorem_withUnsafe,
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
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant_bodies_ne,
      ``Anneal.Diag.ConcreteRefuteV2026.spec_distinguishes_mutant_not_envelope,
      ``Anneal.Diag.ConcreteRefuteV2026.ambient_frame_non_vacuity_of_mutant,
      ``Anneal.Diag.ConcreteRefuteV2026.ambientFrameExactOn_rejects_corruption,
      ``Anneal.Diag.ConcreteRefuteV2026.not_ambientFrameExactOn_of_admits_both,
      ``Anneal.Diag.ConcreteRefuteV2026.not_ambientFrameExactOn_of_ambientMemoryInsensitive,
      ``Anneal.Diag.ConcreteRefuteV2026.ambient_frame_exact_kills_mutant,
      ``Anneal.Diag.ConcreteRefuteV2026.kani5238_dropped_clause_adequacy_gap,
      ``Anneal.Diag.ConcreteRefuteV2026.concreteNextState_some_inv,
      ``Anneal.Diag.ConcreteRefuteV2026.ConcreteRun.trans,
      ``Anneal.Diag.ConcreteRefuteV2026.concreteRun_approx_reaches,
      ``Anneal.Diag.ConcreteRefuteV2026.headInvOnRun_of_collectHeadsSteps,
      ``Anneal.Diag.ConcreteRefuteV2026.headInvOnRun_of_collectHeadsToEnd,
      ``Anneal.Diag.ConcreteRefuteV2026.concreteRun_of_collectHeadsSteps,
      ``Anneal.Diag.ConcreteRefuteV2026.mem_collectHeadsSteps_reaches,
      ``Anneal.Diag.ConcreteRefuteV2026.mem_collectHeadsToEnd_reaches,
      ``Anneal.Diag.ConcreteRefuteV2026.not_loopInvNonVacuouslyMaintained_of_false_inv,
      ``Anneal.Diag.ConcreteRefuteV2026.not_loopInvNonVacuouslyMaintained_of_execFault,
      ``Anneal.Diag.ConcreteRefuteV2026.not_loopInvNonVacuouslyMaintained_of_execExternalCall,
      ``Anneal.Diag.ConcreteRefuteV2026.not_loopInvNonVacuouslyMaintained_of_unvisited_head,
      ``Anneal.Diag.ConcreteRefuteV2026.loopHeadVisited_of_collectHeadsSteps,
      ``Anneal.Diag.ConcreteRefuteV2026.loopHeadVisited_of_collectHeadsToEnd,
      ``Anneal.Diag.ConcreteRefuteV2026.conjoinLoopInvs_mem,
      ``Anneal.Diag.ConcreteRefuteV2026.conjoinLoopInvs_subset,
      ``Anneal.Diag.ConcreteRefuteV2026.not_loopInvMaintained_of_violation,
      ``Anneal.Diag.ConcreteRefuteV2026.kani5238_dropped_loop_invariant_gap,
      ``Anneal.Diag.ConcreteRefuteV2026.kani5238_dropped_loop_invariant_list_gap,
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
  let theoryReplayed ← replayInto "Anneal.Diag.ConcreteRefuteV2026" theoryBase theoryConsts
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
      if !isGeneratedThm c ci then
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
  if tThm != 352 || tDef != 362 || tAux != 51 || tPrivZero != 33 then
    throwError "audit: ConcreteRefuteV2026 count drift: thms={tThm}, defs={tDef}, aux={tAux}, privZero={tPrivZero}"
  -- Transitive audits over `Anneal.Diag.ConcreteRefuteV2026`:
  let (theoryVisited, transUnsafe) ←
    checkNoLeanModule "Anneal.Diag.ConcreteRefuteV2026" theoryConsts {} true
  unless transUnsafe.isEmpty do
    throwError "audit: ConcreteRefuteV2026 transitive unsafe_rec leak: {transUnsafe}"
  -- With `Trusted.ITree.Diverges` pruned, ZERO `Lean.Order.*` constants remain;
  -- and across ALL non-`*.injEq` constants, strictly ZERO `Lean`-prefixed
  -- constants of any kind (including `Lean.injEq_helper`) exist.
  let (theoryVisitedNoDiverges, _) ←
    checkNoLeanModule "Anneal.Diag.ConcreteRefuteV2026 (Diverges pruned)"
      theoryConsts cStopsAll false true
  let theoryNonInj := theoryConsts.filter fun c =>
    match c with | .str _ "injEq" => false | _ => true
  let _ ←
    checkNoLeanModule "Anneal.Diag.ConcreteRefuteV2026 (non-injEq, Diverges pruned)"
      theoryNonInj cStopsAll false false
  -- Dialect pin: the concrete executor genuinely steps the `V2026_06_01` machine.
  if (findSourceLeak #[``Anneal.Diag.ConcreteRefuteV2026.execMirConcreteFromState] {}
      ``Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn).isNone then
    throwError "audit: execMirConcreteFromState does not step V2026_06_01 stepMirFn"
  -- Statement-level inheritance of every allowlisted non-`propext` axiom.
  for q in mirTreeQuotAllowed do
    checkThinWrapper "Anneal.Diag.ConcreteRefuteV2026" "Quot.sound" q
      [``Trusted.CoInd.CoInd.cofix, ``Trusted.CoInd.CoInd.fold]
  for cl in totalClaimClassicalAllowed do
    checkThinWrapper "Anneal.Diag.ConcreteRefuteV2026" "Classical.choice" cl
      [``Trusted.ITree.Diverges]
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
      ``test_veil226_statefulClaim_refutes_ambient_mutant,
      ``test_kani5238_loop_head_violation_reaches_mirTree,
      ``test_itree_divergence_hierarchy_partial_vs_productive,
      ``test_modularClaim_refutes_branching_return_and_fault ]
  let testClassicalAllowed : List Name :=
    [ ``test_clampAdd_totalClaim_and_crateClaim_refutations,
      ``test_totalClaim_refutes_silent_lasso_divergence ]
  let testZeroPins : List Name :=
    [ ``str_nonEmpty_of_beq_false,
      ``ble_eq_false_of_lt,
      ``wrapScalarBits_lt,
      ``rootMem_empty ]
  let testPropextPins : List Name :=
    [ ``countdownSumRec_exec,
      ``countdownSumRecMut_exec,
      ``test_self_recursive_and_mutually_linked_crate_programs,
      ``test_corrupt_mutable_static_spurious_ub_blocked,
      ``test_interprocedural_callee_static_integrity_and_execModel_bridge,
      ``test_phantom_borrow_protector_future_parentTag_and_exposedAllocIds_blocked,
      ``test_tampered_immutable_static_is_not_a_valid_entry,
      ``test_outOfFuel_vs_lasso_divergence_pure,
      ``test_unsafe_classification_must_be_disclosed,
      ``test_splitBrain_callee_spoofing_and_withUnsafe_refutation_parity,
      ``u32Val_ne_of_beq_false,
      ``u32Val_valid,
      ``mutRefU32_valid,
      ``test_clampAdd_dualPolar_pure,
      ``test_crateClaim_pure_and_vacuous_negative_controls,
      ``loopAccumGood_exec,
      ``loopAccumMutDroppedInv_exec,
      ``test_kani5238_dropped_loop_invariant_pure,
      ``test_veil226_ambient_frame_non_vacuity_pure,
      ``addOneGoodSilent_exec_all,
      ``test_assuranceConservation_v2026_live_bridges,
      ``extCallOnly_exec_all,
      ``test_execModel_failClosed_extCall_semanticGap_and_unwindFrame,
      ``test_rootEntryMemory_rejects_smuggled_callee_table,
      ``test_dualPolar_postAdequacy_and_realism,
      ``localSlots_ne_of_get?_ne,
      ``test_veil226_subtly_weakened_frame_predicate,
      ``loopAccumMutBrokenInv_exec,
      ``loopAccumGood_maintains_loopInv,
      ``loopAccumGood_visits_head,
      ``test_kani5238_dropped_loop_head_invariant_pure,
      ``test_dialect_pin_v2026_06_01,
      ``test_rootEntryMemory_blocks_unwindCeiling_and_metadata_smuggling,
      ``test_dualPolar_stronglyPostAdequate_blocks_ambientFrame_bypass,
      ``addUncheckedSafeBody_exec_safe,
      ``test_unsafe_fn_safetyPre_and_malformed_callees,
      ``loopAccumGood_maintains_bound,
      ``loopAccumMutBrokenInv_maintains_bound,
      ``test_loopInv_nonVacuity_and_ambientFrameNonVacuousExactOn,
      ``test_interprocedural_linked_callee_admit_refute_and_loopHead_isolation ]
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
    unless c == ``test_clampAdd_claims_and_extCall_bridges ||
        c == ``test_modularClaim_refutes_branching_return_and_fault do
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
      if !isGeneratedThm c ci then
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
  if testThms != 151 || testDefs != 162 || testAux != 0 then
    throwError "audit: test count drift: thms={testThms}, defs={testDefs}, aux={testAux}"
  for q in testQuotAllowed do
    checkThinWrapper "ConcreteRefuteAndSpecAdequacyTests" "Quot.sound" q
      [``Trusted.CoInd.CoInd.cofix, ``Trusted.CoInd.CoInd.fold]
  for cl in testClassicalAllowed do
    checkThinWrapper "ConcreteRefuteAndSpecAdequacyTests" "Classical.choice" cl
      [``Trusted.ITree.Diverges]
  let (testVisited, testTransUnsafe) ←
    checkNoLeanModule "ConcreteRefuteAndSpecAdequacyTests" testRoots {} true
  unless testTransUnsafe.isEmpty do
    throwError "audit: test transitive unsafe_rec leak: {testTransUnsafe}"
  -- With `Trusted.ITree.Diverges` pruned, strictly ZERO `Lean`-prefixed
  -- constants of any kind (neither `Lean.Order.*` nor `Lean.injEq_helper`)
  -- remain in the test module either.
  let (testVisitedNoDiverges, _) ←
    checkNoLeanModule "ConcreteRefuteAndSpecAdequacyTests (Diverges pruned, zero Lean.*)"
      testRoots cStopsAll false false
  checkTransitiveSource "ConcreteRefuteAndSpecAdequacyTests" "Quot.sound"
    testRoots qStopsAll ``Quot.sound
  checkTransitiveSource "ConcreteRefuteAndSpecAdequacyTests (non-ModularClaim)" "Quot.sound"
    testNoFoldRoots qStopsNoFold ``Quot.sound
  checkTransitiveSource "ConcreteRefuteAndSpecAdequacyTests" "Classical.choice"
    testRoots cStopsAll ``Classical.choice
  -- Kernel replay of EVERY constant of this test module, in a fresh environment
  -- built from this file's own imports.
  let testBase ← importModules env.imports {} (loadExts := false)
  let testReplayed ← replayInto "ConcreteRefuteAndSpecAdequacyTests" testBase testRoots
  logInfo m!"CONCRETE REFUTE V2026 AXIOM & HYGIENE GATE PASSED: selfTests={← selfTestCount.get}, ConcreteRefuteV2026(thms={tThm}, defs={tDef}, aux={tAux}, kernelReplayed={theoryReplayed}, pubPinned={tPubUserPinned}, privZero={tPrivZero}, mirTreeQuot={mirTreeQuotAllowed.length}, totalClass={totalClaimClassicalAllowed.length}, transitiveVisited={theoryVisited}, divergesPrunedVisited={theoryVisitedNoDiverges}, transUnsafeRec=0, leanModLeaks=0, unpinnedLeanPrefix=0, foreignDialect=0, nonThinAllowlist=0, qSourceLeaks=0, cSourceLeaks=0), Tests(thms={testThms}, defs={testDefs}, aux={testAux}, kernelReplayed={testReplayed}, userPinned={testUserPinned}, testQuot={testQuotAllowed.length}, testClass={testClassicalAllowed.length}, transitiveVisited={testVisited}, divergesPrunedVisited={testVisitedNoDiverges}, transUnsafeRec=0, leanModLeaks=0, unpinnedLeanPrefix=0, foreignDialect=0, nonThinAllowlist=0, qSourceLeaks=0, cSourceLeaks=0)"

end Anneal.Mir.ConcreteRefuteAndSpecAdequacyTests
