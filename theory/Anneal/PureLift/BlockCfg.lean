-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core
import Init.Data.List.Basic
import Init.Data.Nat.Basic
import Anneal.PureLift.Lens
import Anneal.PureLift.PermTree
import Anneal.PureLift.LoanGraph
import Anneal.PureLift.SpatialPin
import Anneal.PureLift.Plan

namespace Anneal.PureLift

/-!
# Constructive Loop Cutpoints and Block-Indexed CFG Certificates (`BlockCfg`)

Provides two complementary control-flow verification mechanisms over `FlowPlan`:
- `runWhileFlowSteps_cutpoint_sound`: proves that any `FlowPlan.whileLoop`
  satisfying an inductive loop invariant `Inv` and a ranking measure
  `rank : SymState Val → Nat` that strictly decreases on each taken iteration
  terminates in `.ok (.continuing sFinal)` with `Inv sFinal` and exit condition
  `false`, whenever the loop's fuel is at least the initial rank.
- `BasicBlock`, `stepBasicBlock`, `runBlockCfg`, and `modular_block_cfg_sound`:
  verify unstructured or multi-block control-flow graphs in $O(N)$ per-block
  verification conditions (`LocalBlockVC`), where each basic block's body is a
  `FlowPlan Val` evaluated via `evalPlan`.
-/

theorem runWhileFlowSteps_zero {Val : Type} (alg : ValAlgebra Val)
    (cond : RvalOp Val)
    (evalBody : SymState Val → EvalOutcome (ExecFlow Val))
    (s : SymState Val) :
    runWhileFlowSteps alg cond evalBody 0 s =
      (match evalRval alg cond s with
       | some cv =>
         match alg.asBool cv with
         | some false => .ok (.continuing s)
         | _ => .fail
       | none => .fail) := rfl

theorem runWhileFlowSteps_succ {Val : Type} (alg : ValAlgebra Val)
    (cond : RvalOp Val)
    (evalBody : SymState Val → EvalOutcome (ExecFlow Val))
    (k : Nat) (s : SymState Val) :
    runWhileFlowSteps alg cond evalBody (k + 1) s =
      (match evalRval alg cond s with
       | some cv =>
         match alg.asBool cv with
         | some false => .ok (.continuing s)
         | some true =>
           match evalBody s with
           | .ok (.continuing s') =>
             runWhileFlowSteps alg cond evalBody k s'
           | .ok (.returned out c m) => .ok (.returned out c m)
           | .ok (.guardedContinuing wrap1 s' c1 wrapMut1) =>
             prependGuardedWrap wrap1 c1 wrapMut1
               (runWhileFlowSteps alg cond evalBody k s')
           | .fail => .fail
         | none => .fail
       | none => .fail) := rfl

/-- `none = some a` is impossible. -/
private theorem option_none_ne_some {α : Type} {a : α} {P : Prop}
    (h : (none : Option α) = some a) : P := by
  injection h

/-- `EvalOutcome.fail = .ok a` is impossible. -/
private theorem evalOutcome_fail_ne_ok {α : Type} {a : α} {P : Prop}
    (h : (EvalOutcome.fail : EvalOutcome α) = .ok a) : P := by
  injection h

/-- A `.returned` flow cannot equal `.continuing`. -/
private theorem execFlow_returned_ne_continuing {Val : Type}
    {out : FuncOut Val} {c : Bool} {m : Option (MutRetSummary Val)}
    {st : SymState Val} {P : Prop}
    (h : ExecFlow.returned out c m = .continuing st) : P := by
  injection h

/-- A `.guardedContinuing` flow cannot equal `.continuing`. -/
private theorem execFlow_guarded_ne_continuing {Val : Type}
    {w : FuncOut Val → FuncOut Val} {s : SymState Val} {c : Bool}
    {wm : Option (MutRetSummary Val) → Option (MutRetSummary Val)}
    {st : SymState Val} {P : Prop}
    (h : ExecFlow.guardedContinuing w s c wm = .continuing st) : P := by
  injection h

/-- A `match` on an `Option` that is `some a` takes its `some` arm. -/
private theorem optionMatch_some {α β : Type} {o : Option α} {a : α}
    (h : o = some a) (f : α → β) (d : β) :
    (match (generalizing := false) o with
     | some x => f x
     | none => d) = f a :=
  congrArg (fun x => match (generalizing := false) x with
    | some v => f v
    | none => d) h

/-- Inversion of a successful `match` on an `Option` whose `none` arm
fails. -/
private theorem optionMatch_ok_elim {α β : Type} {o : Option α}
    {f : α → EvalOutcome β} {y : β} {P : Prop}
    (k : ∀ a, o = some a → f a = .ok y → P) :
    (match (generalizing := false) o with
     | some a => f a
     | none => .fail) = .ok y → P := by
  cases o with
  | none => exact evalOutcome_fail_ne_ok
  | some a => exact k a rfl

/-- Inversion of a successful `match` on an `Option Bool` whose `none` arm
fails. -/
private theorem optionBoolMatch_ok_elim {β : Type} {o : Option Bool}
    {e t : EvalOutcome β} {y : β} {P : Prop}
    (kF : o = some false → e = .ok y → P)
    (kT : o = some true → t = .ok y → P) :
    (match (generalizing := false) o with
     | some false => e
     | some true => t
     | none => .fail) = .ok y → P := by
  cases o with
  | none => exact evalOutcome_fail_ne_ok
  | some b =>
    cases b with
    | false => exact kF rfl
    | true => exact kT rfl

/-- `prependGuardedWrap` never falls through without a pending guard. -/
private theorem prependGuardedWrap_ne_continuing {Val : Type}
    {wrap1 : FuncOut Val → FuncOut Val} {clean1 : Bool}
    {wrapMut1 : Option (MutRetSummary Val) → Option (MutRetSummary Val)}
    {res : EvalOutcome (ExecFlow Val)} {st : SymState Val} {P : Prop} :
    prependGuardedWrap wrap1 clean1 wrapMut1 res = .ok (.continuing st) →
      P := by
  cases res with
  | fail => exact evalOutcome_fail_ne_ok
  | ok flow =>
    cases flow with
    | continuing _ =>
      intro h; exact execFlow_guarded_ne_continuing (EvalOutcome.ok.inj h)
    | returned _ _ _ =>
      intro h; exact execFlow_returned_ne_continuing (EvalOutcome.ok.inj h)
    | guardedContinuing _ _ _ _ =>
      intro h; exact execFlow_guarded_ne_continuing (EvalOutcome.ok.inj h)

/-- A `match` on an `Option Bool` (`some false` first) that is `some b` takes
the arm of `b`. -/
private theorem optionBoolMatchFT_some {β : Type} {o : Option Bool} {b : Bool}
    (h : o = some b) (e t d : β) :
    (match (generalizing := false) o with
     | some false => e
     | some true => t
     | none => d) = bif b then t else e := by
  subst h
  cases b <;> rfl

/-- A loop whose condition is `false` falls through at once, whatever its
fuel. -/
private theorem runWhileFlowSteps_exit {Val : Type} {alg : ValAlgebra Val}
    {cond : RvalOp Val} {s : SymState Val} {cv : Val}
    (evalBody : SymState Val → EvalOutcome (ExecFlow Val))
    (hCond : evalRval alg cond s = some cv)
    (hBool : alg.asBool cv = some false) (fuel : Nat) :
    runWhileFlowSteps alg cond evalBody fuel s = .ok (.continuing s) := by
  cases fuel with
  | zero =>
    refine (runWhileFlowSteps_zero alg cond evalBody s).trans
      ((optionMatch_some hCond _ _).trans ?_)
    exact congrArg (fun ob => match ob with
      | some false => EvalOutcome.ok (ExecFlow.continuing s)
      | _ => .fail) hBool
  | succ k =>
    exact (runWhileFlowSteps_succ alg cond evalBody k s).trans
      ((optionMatch_some hCond _ _).trans (optionBoolMatchFT_some hBool _ _ _))

/-- A loop iteration whose condition is `true` and whose body falls through
continues from the final state of the body with one unit less fuel. -/
private theorem runWhileFlowSteps_iter {Val : Type} {alg : ValAlgebra Val}
    {cond : RvalOp Val} {s s' : SymState Val} {cv : Val}
    {evalBody : SymState Val → EvalOutcome (ExecFlow Val)}
    (hCond : evalRval alg cond s = some cv)
    (hBool : alg.asBool cv = some true)
    (hBody : evalBody s = .ok (.continuing s')) (k : Nat) :
    runWhileFlowSteps alg cond evalBody (k + 1) s =
      runWhileFlowSteps alg cond evalBody k s' := by
  refine (runWhileFlowSteps_succ alg cond evalBody k s).trans
    ((optionMatch_some hCond _ _).trans
      ((optionBoolMatchFT_some hBool _ _ _).trans ?_))
  rw [hBody]
  rfl

/-- Inversion of a `runWhileFlowSteps` run without fuel that falls through:
the condition is `false` in the final state, which is the initial one. -/
private theorem runWhileFlowSteps_zero_elim {Val : Type}
    {alg : ValAlgebra Val} {cond : RvalOp Val}
    {evalBody : SymState Val → EvalOutcome (ExecFlow Val)}
    {s sF : SymState Val} {P : SymState Val → Prop}
    (h : runWhileFlowSteps alg cond evalBody 0 s = .ok (.continuing sF))
    (hExit : ∀ cv, evalRval alg cond sF = some cv →
      alg.asBool cv = some false → P sF) : P s := by
  revert h
  rw [runWhileFlowSteps_zero]
  refine optionMatch_ok_elim fun cv hCond => ?_
  cases hBool : alg.asBool cv with
  | none => exact evalOutcome_fail_ne_ok
  | some b =>
    cases b with
    | true => exact evalOutcome_fail_ne_ok
    | false =>
      intro h
      have hSt : s = sF := ExecFlow.continuing.inj (EvalOutcome.ok.inj h)
      exact hSt ▸ hExit cv (hSt ▸ hCond) hBool

/-- Inversion of a `runWhileFlowSteps` run with fuel `k + 1` that falls
through: either the condition is `false` in the final state, which is the
initial one, or the condition is `true`, the body falls through, and the rest
of the run falls through with fuel `k`. -/
private theorem runWhileFlowSteps_succ_elim {Val : Type}
    {alg : ValAlgebra Val} {cond : RvalOp Val}
    {evalBody : SymState Val → EvalOutcome (ExecFlow Val)} {k : Nat}
    {s sF : SymState Val} {P : SymState Val → Prop}
    (h : runWhileFlowSteps alg cond evalBody (k + 1) s = .ok (.continuing sF))
    (hExit : ∀ cv, evalRval alg cond sF = some cv →
      alg.asBool cv = some false → P sF)
    (hIter : ∀ cv s', evalRval alg cond s = some cv →
      alg.asBool cv = some true →
      evalBody s = .ok (.continuing s') →
      runWhileFlowSteps alg cond evalBody k s' = .ok (.continuing sF) → P s) :
    P s := by
  revert h
  rw [runWhileFlowSteps_succ]
  refine optionMatch_ok_elim fun cv hCond => ?_
  refine optionBoolMatch_ok_elim
    (fun hBool h =>
      have hSt : s = sF := ExecFlow.continuing.inj (EvalOutcome.ok.inj h)
      hSt ▸ hExit cv (hSt ▸ hCond) hBool)
    (fun hBool => ?_)
  cases hBody : evalBody s with
  | fail => exact evalOutcome_fail_ne_ok
  | ok flow =>
    cases flow with
    | continuing s' => exact hIter cv s' hCond hBool hBody
    | returned _ _ _ =>
      intro h; exact execFlow_returned_ne_continuing (EvalOutcome.ok.inj h)
    | guardedContinuing _ _ _ _ => exact prependGuardedWrap_ne_continuing

/-- Constructive loop cutpoint theorem for `runWhileFlowSteps`. If every state
satisfying `Inv` either exits (the condition is `false`) or takes an iteration
to a state that satisfies `Inv` and has strictly smaller `rank`, then from any
`Inv` state whose rank is at most the loop's `fuel`, the loop exits normally
in a state satisfying `Inv`. The fuel need only bound the number of
iterations; it need not equal it. -/
theorem runWhileFlowSteps_cutpoint_sound {Val : Type} (alg : ValAlgebra Val)
    (cond : RvalOp Val)
    (evalBody : SymState Val → EvalOutcome (ExecFlow Val))
    (Inv : SymState Val → Prop) (rank : SymState Val → Nat)
    (hStep : ∀ s, Inv s →
      Exists fun cv => evalRval alg cond s = some cv ∧
        (alg.asBool cv = some false ∨
         (alg.asBool cv = some true ∧
          Exists fun s' =>
            evalBody s = .ok (.continuing s') ∧
            Inv s' ∧ rank s' < rank s))) :
    ∀ fuel s, Inv s → rank s ≤ fuel →
      Exists fun sFinal =>
        runWhileFlowSteps alg cond evalBody fuel s =
          .ok (.continuing sFinal) ∧
        Inv sFinal ∧
        (Exists fun cv =>
          evalRval alg cond sFinal = some cv ∧ alg.asBool cv = some false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hInv hRank
    exact (hStep s hInv).elim fun cv hcv =>
      hcv.2.elim
        (fun hBool =>
          ⟨s, runWhileFlowSteps_exit evalBody hcv.1 hBool 0, hInv, cv,
            hcv.1, hBool⟩)
        (fun hTrue =>
          hTrue.2.elim fun s' hs' =>
            absurd (Nat.lt_of_lt_of_le hs'.2.2 hRank)
              (Nat.not_lt_zero (rank s')))
  | succ k ih =>
    intro s hInv hRank
    exact (hStep s hInv).elim fun cv hcv =>
      hcv.2.elim
        (fun hBool =>
          ⟨s, runWhileFlowSteps_exit evalBody hcv.1 hBool (k + 1), hInv, cv,
            hcv.1, hBool⟩)
        (fun hTrue =>
          hTrue.2.elim fun s' hs' =>
            (ih s' hs'.2.1
              (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hs'.2.2 hRank))).elim
              fun sFinal h =>
                ⟨sFinal,
                  (runWhileFlowSteps_iter hcv.1 hTrue.1 hs'.1 k).trans h.1,
                  h.2⟩)

/-- Terminator of a `BasicBlock Val`. -/
inductive BlockTerm (Val : Type) where
  | goto (target : BlockId) : BlockTerm Val
  | branch (cond : RvalOp Val) (thenTarget elseTarget : BlockId) :
      BlockTerm Val
  | ret (retExpr : RvalOp Val) : BlockTerm Val

/-- Basic block whose straight-line or structured body is a `FlowPlan Val` and
whose exit is a `BlockTerm Val`. -/
structure BasicBlock (Val : Type) where
  body : FlowPlan Val
  term : BlockTerm Val

/-- Result of running one block for `runBlockCfg`, with states `State` and
return values `Ret`:
- `.jump nextBb st'`: continue at block `nextBb` in state `st'`,
- `.jumpWrapped wrapRet nextBb st'`: continue at `nextBb` in `st'`, and pass
  the value that the rest of the run returns through `wrapRet`. The wrapper
  folds in early returns that are pending on some paths (a symbolic branch in
  the block returned on one side only); it may reject the combined value
  (`none`), and then the run faults,
- `.convergedJump armSteps wrapRet nextBb st'`: a symbolic branch whose two
  arms reconverged at `nextBb` in joined state `st'` after executing at most
  `armSteps` basic blocks inside the arms; charges `armSteps` units of CFG fuel
  before continuing at `nextBb` and passes the eventual return value through
  `wrapRet`,
- `.branchJump mergeRet thenBb elseBb st'`: a branch on a symbolic condition.
  Both successors run from `st'`, and `mergeRet` combines their return values
  or rejects the combination (`none`), which makes the run fault,
- `.ret val`: return `val`, and
- `.fault`: the block failed. -/
inductive BlockStepResult (State Ret : Type) where
  | jump (nextBb : Nat) (st' : State)
  | jumpWrapped (wrapRet : Ret → Option Ret) (nextBb : Nat) (st' : State)
  | convergedJump (armSteps : Nat) (wrapRet : Ret → Option Ret)
      (nextBb : Nat) (st' : State)
  | branchJump (mergeRet : Ret → Ret → Option Ret) (thenBb elseBb : Nat)
      (st' : State)
  | ret (val : Ret)
  | fault

inductive BlockCfgOutcome (Ret : Type) where
  | ret (val : Ret)
  | diverged
  | fault

def listGetOpt {α : Type} (idx : Nat) (xs : List α) : Option α :=
  xs.foldr
    (fun x ih n =>
      match n with
      | 0 => some x
      | n' + 1 => ih n')
    (fun _ => none)
    idx

/-- `some out` if `out` is free of borrow handles (`handleFreeOut`), and `none`
otherwise. -/
def handleFreeOutOpt {Val : Type} (alg : ValAlgebra Val) (out : FuncOut Val) :
    Option (FuncOut Val) :=
  if handleFreeOut alg out then some out else none

/-- Trace the sequence of basic block indices reachable on the forward exit
spine from `bbIdx` within `fuel` steps, avoiding `visited` cycles. Follows
`.goto tgt`, and at `.branch _ tTgt fTgt` continues from the first common
convergence block of `tTgt` and `fTgt` (or records both arms' reachable blocks
if only one arm continues). -/
def traceExitPath {Val : Type} (blocks : List (BasicBlock Val))
    (fuel : Nat) (bbIdx : BlockId) (visited : List BlockId) : List BlockId :=
  natFold (fun _ _ => [])
    (fun _ ih cur vis =>
      if elemLoanId cur vis then []
      else
        match listGetOpt cur blocks with
        | none => []
        | some bb =>
          let vis' := cur :: vis
          match bb.term with
          | .ret _ => [cur]
          | .goto tgt => cur :: ih tgt vis'
          | .branch _ tTgt fTgt =>
            if tTgt == fTgt then cur :: ih tTgt vis'
            else
              let pathT := ih tTgt vis'
              let pathF := ih fTgt vis'
              match pathT.find? (fun b => elemLoanId b pathF) with
              | some joinBb => cur :: ih joinBb vis'
              | none => cur :: (pathT ++ pathF))
    fuel bbIdx visited

/-- Find the first common convergence basic block on the forward exit spines of
`tTgt` and `fTgt`, if any. -/
def findConvergenceBlock {Val : Type} (blocks : List (BasicBlock Val))
    (fuel : Nat) (tTgt fTgt : BlockId) (visited : List BlockId) :
    Option BlockId :=
  let pathT := traceExitPath blocks fuel tTgt visited
  let pathF := traceExitPath blocks fuel fTgt visited
  pathT.find? (fun b => elemLoanId b pathF)

/-- Prepend one basic-block transition and an optional guarded early-return
wrapper onto the `(steps, flow)` result of an `evalArmToJoin` recursive call. -/
def prependArmStep {Val : Type}
    (wrapOpt : Option ((FuncOut Val → FuncOut Val) × Bool ×
      (Option (Val × (Val → Option (List Val))) →
        Option (Val × (Val → Option (List Val))))))
    (res : EvalOutcome (Nat × ExecFlow Val)) :
    EvalOutcome (Nat × ExecFlow Val) :=
  match res with
  | .fail => .fail
  | .ok (steps, flow) =>
    match wrapOpt with
    | none => .ok (steps + 1, flow)
    | some (wrapOut, valClean, wrapMut) =>
      match prependGuardedWrap wrapOut valClean wrapMut (.ok flow) with
      | .ok flow' => .ok (steps + 1, flow')
      | .fail => .fail

/-- Evaluate a branch arm starting at `bbIdx` in state `st` up to (but not
including) `joinBb`, within `fuel` block transitions, returning both the number
of basic-block transitions executed inside the arm and the resulting `ExecFlow`.
When `bbIdx == joinBb`, stops immediately with `.ok (0, .continuing st)` so
`joinBb` is evaluated once after the two arms join. -/
def evalArmToJoin {Val : Type} (alg : ValAlgebra Val)
    (blocks : List (BasicBlock Val)) (fuel : Nat) (joinBb : BlockId)
    (bbIdx : BlockId) (st : SymState Val) :
    EvalOutcome (Nat × ExecFlow Val) :=
  natFold (fun _ _ _ => .fail)
    (fun _ ih stopBb cur curSt =>
      if cur == stopBb then .ok (0, .continuing curSt)
      else
        match listGetOpt cur blocks with
        | none => .fail
        | some bb =>
          let stepAfterBody
              (wOpt : Option ((FuncOut Val → FuncOut Val) × Bool ×
                (Option (Val × (Val → Option (List Val))) →
                  Option (Val × (Val → Option (List Val))))))
              (st' : SymState Val) : EvalOutcome (Nat × ExecFlow Val) :=
            match bb.term with
            | .goto tgt =>
              prependArmStep wOpt (ih stopBb tgt st')
            | .ret retExpr =>
              if !stateCleanAtReturn st' then .fail
              else
                match evalRval alg retExpr st' with
                | some rv =>
                  let baseOut : FuncOut Val :=
                    ⟨rv, collectRootMutVals st'.loans⟩
                  let out :=
                    match wOpt with
                    | some (wrapOut, _, _) => wrapOut baseOut
                    | none => baseOut
                  if !handleFreeOut alg out then .fail
                  else .ok (1, .returned out true none)
                | none => .fail
            | .branch cond tTgt fTgt =>
              match evalRval alg cond st' with
              | none => .fail
              | some cv =>
                match alg.asBool cv with
                | some true =>
                  prependArmStep wOpt (ih stopBb tTgt st')
                | some false =>
                  prependArmStep wOpt (ih stopBb fTgt st')
                | none =>
                  if tTgt == fTgt then
                    prependArmStep wOpt (ih stopBb tTgt st')
                  else
                    let innerConv :=
                      if (tTgt == stopBb) || (fTgt == stopBb) then some stopBb
                      else findConvergenceBlock blocks fuel tTgt fTgt [cur]
                    match innerConv with
                    | some midBb =>
                      match ih midBb tTgt st', ih midBb fTgt st' with
                      | .ok (kT, flowT), .ok (kF, flowF) =>
                        let kArms := Nat.max kT kF
                        match joinExecFlow alg cv flowT flowF with
                        | some (.continuing stMid) =>
                          match ih stopBb midBb stMid with
                          | .ok (kAfter, flowAfter) =>
                            prependArmStep wOpt
                              (.ok (kArms + kAfter, flowAfter))
                          | .fail => .fail
                        | some (.guardedContinuing wM stMid cM wmM) =>
                          match ih stopBb midBb stMid with
                          | .ok (kAfter, flowAfter) =>
                            match prependGuardedWrap wM cM wmM
                                (.ok flowAfter) with
                            | .ok flowAfter' =>
                              prependArmStep wOpt
                                (.ok (kArms + kAfter, flowAfter'))
                            | .fail => .fail
                          | .fail => .fail
                        | some (.returned outM cM mM) =>
                          prependArmStep wOpt
                            (.ok (kArms, .returned outM cM mM))
                        | none => .fail
                      | _, _ => .fail
                    | none =>
                      match ih stopBb tTgt st', ih stopBb fTgt st' with
                      | .ok (kT, flowT), .ok (kF, flowF) =>
                        let kArms := Nat.max kT kF
                        match joinExecFlow alg cv flowT flowF with
                        | some joined =>
                          prependArmStep wOpt (.ok (kArms, joined))
                        | none => .fail
                      | _, _ => .fail
          match evalPlan alg bb.body curSt with
          | .fail => .fail
          | .ok (.returned out valClean mutRet) =>
            if !valClean || !handleFreeOut alg out then .fail
            else .ok (1, .returned out true mutRet)
          | .ok (.guardedContinuing wrapOut st' valClean wrapMut) =>
            if !valClean then .fail
            else stepAfterBody (some (wrapOut, true, wrapMut)) st'
          | .ok (.continuing st') =>
            stepAfterBody none st')
    fuel joinBb bbIdx st

/-- Convert the joined `ExecFlow` at convergence block `joinBb` into a
`BlockStepResult` that charges `armSteps` basic-block transitions against CFG
fuel, optionally applying an outer pending early-return wrapper `outerWrap` from
the branching block itself. Returns `none` when both arms returned before
reaching `joinBb` so the caller falls back to `.branchJump`. -/
def finishConvergedBranch {Val : Type} (alg : ValAlgebra Val)
    (armSteps : Nat)
    (outerWrap : Option (FuncOut Val → FuncOut Val))
    (joinBb : BlockId) (joined : ExecFlow Val) :
    Option (BlockStepResult (SymState Val) (FuncOut Val)) :=
  let applyOuter (out : FuncOut Val) : FuncOut Val :=
    match outerWrap with
    | some w => w out
    | none => out
  match joined with
  | .returned _ _ _ => none
  | .continuing stJoined =>
    some
      (.convergedJump armSteps
        (fun out => handleFreeOutOpt alg (applyOuter out))
        joinBb stJoined)
  | .guardedContinuing wrapJoined stJoined valClean _ =>
    if !valClean then some .fault
    else
      some
        (.convergedJump armSteps
          (fun out => handleFreeOutOpt alg (applyOuter (wrapJoined out)))
          joinBb stJoined)

/-- Execute one `BasicBlock Val` by running `evalPlan alg bb.body st` and
dispatching on `bb.term`. When a symbolic `.branch cond tTgt fTgt` reconverges
at a common block `joinBb` (`findConvergenceBlock`), both arms are evaluated up
to `joinBb` (`evalArmToJoin`), joined via `joinExecFlow`, and execution jumps
once to `joinBb` in the joined state via `.convergedJump` (charging
`Nat.max kT kF` arm steps against CFG fuel) so the post-join tail is not
duplicated. As in `evalFnValue`, every `FuncOut` that the CFG returns must be
free of borrow handles (`handleFreeOut`): a `.ret` terminator checks the value
it returns, and the wrappers of `.jumpWrapped`, `.convergedJump`, and
`.branchJump` check the value after merging in pending early returns or the
other successor's value. The merged value needs its own check: a pending early
return may hold a handle that the later block's value lacks, and no `ValAlgebra`
law makes a merge of handle-free values handle-free
(`runBlockCfg_stepBasicBlock_handleFree` states the result). -/
def stepBasicBlock {Val : Type} (alg : ValAlgebra Val)
    (blocks : List (BasicBlock Val)) (bbIdx : BlockId)
    (st : SymState Val) : BlockStepResult (SymState Val) (FuncOut Val) :=
  match listGetOpt bbIdx blocks with
  | none => .fault
  | some bb =>
    match evalPlan alg bb.body st with
    | .fail => .fault
    | .ok (.returned out valClean _) =>
      if !valClean || !handleFreeOut alg out then .fault else .ret out
    | .ok (.guardedContinuing wrapOut st' valClean _) =>
      if !valClean then .fault
      else
        let wrapChecked (out : FuncOut Val) : Option (FuncOut Val) :=
          handleFreeOutOpt alg (wrapOut out)
        match bb.term with
        | .goto tgt => .jumpWrapped wrapChecked tgt st'
        | .branch cond tTgt fTgt =>
          match evalRval alg cond st' with
          | some cv =>
            match alg.asBool cv with
            | some true => .jumpWrapped wrapChecked tTgt st'
            | some false => .jumpWrapped wrapChecked fTgt st'
            | none =>
              -- Both successors coincide: run the target once instead of
              -- evaluating it twice and merging identical results.
              if tTgt == fTgt then .jumpWrapped wrapChecked tTgt st'
              else
                let convStep :
                    Option (BlockStepResult (SymState Val) (FuncOut Val)) :=
                  match findConvergenceBlock blocks (blocks.length + 1)
                      tTgt fTgt [bbIdx] with
                  | some joinBb =>
                    match evalArmToJoin alg blocks (blocks.length + 1)
                            joinBb tTgt st',
                          evalArmToJoin alg blocks (blocks.length + 1)
                            joinBb fTgt st' with
                    | .ok (kT, flowT), .ok (kF, flowF) =>
                      match joinExecFlow alg cv flowT flowF with
                      | some joined =>
                        finishConvergedBranch alg (Nat.max kT kF) (some wrapOut)
                          joinBb joined
                      | none => none
                    | _, _ => none
                  | none => none
                match convStep with
                | some res => res
                | none =>
                  .branchJump
                    (fun tOut fOut =>
                      handleFreeOutOpt alg
                        (wrapOut (mergeFuncOut alg cv tOut fOut)))
                    tTgt fTgt st'
          | none => .fault
        | .ret retExpr =>
          if !stateCleanAtReturn st' then .fault
          else
            match evalRval alg retExpr st' with
            | some rv =>
              let out := wrapOut ⟨rv, collectRootMutVals st'.loans⟩
              if !handleFreeOut alg out then .fault else .ret out
            | none => .fault
    | .ok (.continuing st') =>
      match bb.term with
      | .goto tgt => .jump tgt st'
      | .branch cond tTgt fTgt =>
        match evalRval alg cond st' with
        | some cv =>
          match alg.asBool cv with
          | some true => .jump tTgt st'
          | some false => .jump fTgt st'
          | none =>
            if tTgt == fTgt then .jump tTgt st'
            else
              let convStep :
                  Option (BlockStepResult (SymState Val) (FuncOut Val)) :=
                match findConvergenceBlock blocks (blocks.length + 1)
                    tTgt fTgt [bbIdx] with
                | some joinBb =>
                  match evalArmToJoin alg blocks (blocks.length + 1)
                          joinBb tTgt st',
                        evalArmToJoin alg blocks (blocks.length + 1)
                          joinBb fTgt st' with
                  | .ok (kT, flowT), .ok (kF, flowF) =>
                    match joinExecFlow alg cv flowT flowF with
                    | some joined =>
                      finishConvergedBranch alg (Nat.max kT kF) none
                        joinBb joined
                    | none => none
                  | _, _ => none
                | none => none
              match convStep with
              | some res => res
              | none =>
                .branchJump
                  (fun tOut fOut =>
                    handleFreeOutOpt alg (mergeFuncOut alg cv tOut fOut))
                  tTgt fTgt st'
        | none => .fault
      | .ret retExpr =>
        if !stateCleanAtReturn st' then .fault
        else
          match evalRval alg retExpr st' with
          | some rv =>
            let out : FuncOut Val := ⟨rv, collectRootMutVals st'.loans⟩
            if !handleFreeOut alg out then .fault else .ret out
          | none => .fault

/-- Internal fuel-and-delay loop for `runBlockCfg`. When `wait = wait' + 1`,
consumes one unit of `fuel` for an already-evaluated converged branch arm step
before executing `bb0`. -/
def runBlockCfgLoop {State Ret : Type}
    (stepBb : Nat → State → BlockStepResult State Ret)
    (fuel : Nat) (wait : Nat) (bb : Nat) (st : State) :
    BlockCfgOutcome Ret :=
  @Nat.recCompiled (fun _ => Nat → Nat → State → BlockCfgOutcome Ret)
    (fun _ _ _ => .diverged)
    (fun _ ih wait0 bb0 st0 =>
      match wait0 with
      | wait' + 1 => ih wait' bb0 st0
      | 0 =>
        match stepBb bb0 st0 with
        | .fault => .fault
        | .ret v => .ret v
        | .jump nextBb st' => ih 0 nextBb st'
        | .jumpWrapped wrapRet nextBb st' =>
          match ih 0 nextBb st' with
          | .ret v =>
            match wrapRet v with
            | some v' => .ret v'
            | none => .fault
          | .diverged => .diverged
          | .fault => .fault
        | .convergedJump armSteps wrapRet nextBb st' =>
          match ih armSteps nextBb st' with
          | .ret v =>
            match wrapRet v with
            | some v' => .ret v'
            | none => .fault
          | .diverged => .diverged
          | .fault => .fault
        | .branchJump mergeRet thenBb elseBb st' =>
          match ih 0 thenBb st', ih 0 elseBb st' with
          | .ret vt, .ret vf =>
            match mergeRet vt vf with
            | some v => .ret v
            | none => .fault
          | .fault, _ => .fault
          | _, .fault => .fault
          | _, _ => .diverged)
    fuel wait bb st

/-- Run a block-indexed CFG for `fuel` basic-block transitions. A wrapper or
merge function that rejects its value makes the run fault. -/
def runBlockCfg {State Ret : Type}
    (stepBb : Nat → State → BlockStepResult State Ret)
    (bb : Nat) (st : State) (fuel : Nat) : BlockCfgOutcome Ret :=
  runBlockCfgLoop stepBb fuel 0 bb st

def BlockCfgPartialSpec {Ret : Type} (out : BlockCfgOutcome Ret)
    (PostRet : Ret → Prop) : Prop :=
  match out with
  | .ret v => PostRet v
  | .diverged => True
  | .fault => False

/-- Per-block verification condition (`LocalBlockVC`) for compositional $O(N)$
CFG verification. A wrapper or merge function must accept every combination
of values satisfying `PostRet`, and produce a value satisfying `PostRet`. -/
def LocalBlockVC {State Ret : Type}
    (stepBb : Nat → State → BlockStepResult State Ret)
    (BlockInv : Nat → State → Prop) (PostRet : Ret → Prop) : Prop :=
  ∀ bb st,
    BlockInv bb st →
    match stepBb bb st with
    | .fault => False
    | .ret v => PostRet v
    | .jump nextBb st' => BlockInv nextBb st'
    | .jumpWrapped wrapRet nextBb st' =>
      BlockInv nextBb st' ∧
      (∀ v, PostRet v →
        match wrapRet v with
        | some v' => PostRet v'
        | none => False)
    | .convergedJump _ wrapRet nextBb st' =>
      BlockInv nextBb st' ∧
      (∀ v, PostRet v →
        match wrapRet v with
        | some v' => PostRet v'
        | none => False)
    | .branchJump mergeRet thenBb elseBb st' =>
      BlockInv thenBb st' ∧ BlockInv elseBb st' ∧
      (∀ vt vf, PostRet vt → PostRet vf →
        match mergeRet vt vf with
        | some v => PostRet v
        | none => False)

theorem runBlockCfgLoop_succ_wait {State Ret : Type}
    (stepBb : Nat → State → BlockStepResult State Ret)
    (fuel' wait' bb : Nat) (st : State) :
    runBlockCfgLoop stepBb (fuel' + 1) (wait' + 1) bb st =
      runBlockCfgLoop stepBb fuel' wait' bb st := rfl

theorem runBlockCfg_succ {State Ret : Type}
    (stepBb : Nat → State → BlockStepResult State Ret)
    (bb : Nat) (st : State) (fuel' : Nat) :
    runBlockCfg stepBb bb st (fuel' + 1) =
      (match stepBb bb st with
       | .fault => .fault
       | .ret v => .ret v
       | .jump nextBb st' => runBlockCfg stepBb nextBb st' fuel'
       | .jumpWrapped wrapRet nextBb st' =>
         match runBlockCfg stepBb nextBb st' fuel' with
         | .ret v =>
           match wrapRet v with
           | some v' => .ret v'
           | none => .fault
         | .diverged => .diverged
         | .fault => .fault
       | .convergedJump armSteps wrapRet nextBb st' =>
         match runBlockCfgLoop stepBb fuel' armSteps nextBb st' with
         | .ret v =>
           match wrapRet v with
           | some v' => .ret v'
           | none => .fault
         | .diverged => .diverged
         | .fault => .fault
       | .branchJump mergeRet thenBb elseBb st' =>
         match runBlockCfg stepBb thenBb st' fuel',
               runBlockCfg stepBb elseBb st' fuel' with
         | .ret vt, .ret vf =>
           match mergeRet vt vf with
           | some v => .ret v
           | none => .fault
         | .fault, _ => .fault
         | _, .fault => .fault
         | _, _ => .diverged) := rfl

/-- Unfolding one step of `runBlockCfg` when `stepBb bb st = r`. -/
private theorem runBlockCfg_step_eq {State Ret : Type}
    {stepBb : Nat → State → BlockStepResult State Ret} {bb : Nat}
    {st : State} {r : BlockStepResult State Ret}
    (h : stepBb bb st = r) (fuel : Nat) :
    runBlockCfg stepBb bb st (fuel + 1) =
      (match (generalizing := false) r with
       | .fault => .fault
       | .ret v => .ret v
       | .jump nextBb st' => runBlockCfg stepBb nextBb st' fuel
       | .jumpWrapped wrapRet nextBb st' =>
         match runBlockCfg stepBb nextBb st' fuel with
         | .ret v =>
           match wrapRet v with
           | some v' => .ret v'
           | none => .fault
         | .diverged => .diverged
         | .fault => .fault
       | .convergedJump armSteps wrapRet nextBb st' =>
         match runBlockCfgLoop stepBb fuel armSteps nextBb st' with
         | .ret v =>
           match wrapRet v with
           | some v' => .ret v'
           | none => .fault
         | .diverged => .diverged
         | .fault => .fault
       | .branchJump mergeRet thenBb elseBb st' =>
         match runBlockCfg stepBb thenBb st' fuel,
               runBlockCfg stepBb elseBb st' fuel with
         | .ret vt, .ret vf =>
           match mergeRet vt vf with
           | some v => .ret v
           | none => .fault
         | .fault, _ => .fault
         | _, .fault => .fault
         | _, _ => .diverged) :=
  h ▸ runBlockCfg_succ stepBb bb st fuel

/-- A step of `runBlockCfg` through a block that jumps. -/
private theorem runBlockCfg_succ_of_jump {State Ret : Type}
    {stepBb : Nat → State → BlockStepResult State Ret} {bb nextBb : Nat}
    {st st' : State} (h : stepBb bb st = .jump nextBb st') (fuel : Nat) :
    runBlockCfg stepBb bb st (fuel + 1) =
      runBlockCfg stepBb nextBb st' fuel :=
  runBlockCfg_step_eq h fuel

/-- A step of `runBlockCfg` through a block that returns. -/
private theorem runBlockCfg_succ_of_ret {State Ret : Type}
    {stepBb : Nat → State → BlockStepResult State Ret} {bb : Nat}
    {st : State} {v : Ret} (h : stepBb bb st = .ret v) (fuel : Nat) :
    runBlockCfg stepBb bb st (fuel + 1) = .ret v :=
  runBlockCfg_step_eq h fuel

/-- Partial correctness of a CFG run: a returned value satisfies `PostRet`,
divergence is allowed, and a fault is allowed exactly when `onFault` holds
(`False` for `BlockCfgPartialSpec`, `True` for handle-freedom). -/
private def BlockCfgSpec {Ret : Type} (onFault : Prop)
    (out : BlockCfgOutcome Ret) (PostRet : Ret → Prop) : Prop :=
  match out with
  | .ret v => PostRet v
  | .diverged => True
  | .fault => onFault

/-- Verification condition of one block step result: `LocalBlockVC` at one
block, with `onFault` in place of `False`. -/
private def StepSpecVC {State Ret : Type} (onFault : Prop)
    (BlockInv : Nat → State → Prop) (PostRet : Ret → Prop)
    (r : BlockStepResult State Ret) : Prop :=
  match r with
  | .fault => onFault
  | .ret v => PostRet v
  | .jump nextBb st' => BlockInv nextBb st'
  | .jumpWrapped wrapRet nextBb st' =>
    BlockInv nextBb st' ∧
    (∀ v, PostRet v →
      match wrapRet v with
      | some v' => PostRet v'
      | none => onFault)
  | .convergedJump _ wrapRet nextBb st' =>
    BlockInv nextBb st' ∧
    (∀ v, PostRet v →
      match wrapRet v with
      | some v' => PostRet v'
      | none => onFault)
  | .branchJump mergeRet thenBb elseBb st' =>
    BlockInv thenBb st' ∧ BlockInv elseBb st' ∧
    (∀ vt vf, PostRet vt → PostRet vf →
      match mergeRet vt vf with
      | some v => PostRet v
      | none => onFault)

/-- Postcondition `BlockCfgSpec` on one `runBlockCfgLoop` step dispatch. -/
private def RunStepSpec {State Ret : Type} (onFault : Prop)
    (PostRet : Ret → Prop) (run : Nat → Nat → State → BlockCfgOutcome Ret)
    (r : BlockStepResult State Ret) : Prop :=
  BlockCfgSpec onFault
    (match r with
     | .fault => .fault
     | .ret v => .ret v
     | .jump nextBb st' => run 0 nextBb st'
     | .jumpWrapped wrapRet nextBb st' =>
       match run 0 nextBb st' with
       | .ret v =>
         match wrapRet v with
         | some v' => .ret v'
         | none => .fault
       | .diverged => .diverged
       | .fault => .fault
     | .convergedJump armSteps wrapRet nextBb st' =>
       match run armSteps nextBb st' with
       | .ret v =>
         match wrapRet v with
         | some v' => .ret v'
         | none => .fault
       | .diverged => .diverged
       | .fault => .fault
     | .branchJump mergeRet thenBb elseBb st' =>
       match run 0 thenBb st', run 0 elseBb st' with
       | .ret vt, .ret vf =>
         match mergeRet vt vf with
         | some v => .ret v
         | none => .fault
       | .fault, _ => .fault
       | _, .fault => .fault
       | _, _ => .diverged) PostRet

/-- The result of a wrapper or merge function meets `BlockCfgSpec` when the
function preserved `PostRet`, or rejected its value and faults are allowed. -/
private theorem optionRet_spec_sound {Ret : Type} {onFault : Prop}
    {PostRet : Ret → Prop} (o : Option Ret)
    (h : match o with
      | some v => PostRet v
      | none => onFault) :
    BlockCfgSpec onFault
      (match (generalizing := false) o with
       | some v => .ret v
       | none => .fault) PostRet := by
  cases o <;> exact h

/-- A wrapped run (`.jumpWrapped` / `.convergedJump`) meets `BlockCfgSpec`
when the inner run does and the wrapper preserves `PostRet`. -/
private theorem wrapped_spec_sound {Ret : Type} {onFault : Prop}
    {PostRet : Ret → Prop} (wrapRet : Ret → Option Ret)
    (r : BlockCfgOutcome Ret) (hr : BlockCfgSpec onFault r PostRet)
    (hWrap : ∀ v, PostRet v →
      match wrapRet v with
      | some v' => PostRet v'
      | none => onFault) :
    BlockCfgSpec onFault
      (match r with
       | .ret v =>
         match wrapRet v with
         | some v' => .ret v'
         | none => .fault
       | .diverged => .diverged
       | .fault => .fault) PostRet := by
  cases r with
  | ret v => exact optionRet_spec_sound (wrapRet v) (hWrap v hr)
  | diverged => exact True.intro
  | fault => exact hr

/-- A `.branchJump` run meets `BlockCfgSpec` when both successor runs do and
the merge function preserves `PostRet`. -/
private theorem branch_spec_sound {Ret : Type} {onFault : Prop}
    {PostRet : Ret → Prop} (mergeRet : Ret → Ret → Option Ret)
    (rT rF : BlockCfgOutcome Ret) (hT : BlockCfgSpec onFault rT PostRet)
    (hF : BlockCfgSpec onFault rF PostRet)
    (hMerge : ∀ vt vf, PostRet vt → PostRet vf →
      match mergeRet vt vf with
      | some v => PostRet v
      | none => onFault) :
    BlockCfgSpec onFault
      (match rT, rF with
       | .ret vt, .ret vf =>
         match mergeRet vt vf with
         | some v => .ret v
         | none => .fault
       | .fault, _ => .fault
       | _, .fault => .fault
       | _, _ => .diverged) PostRet := by
  cases rT with
  | fault => exact hT
  | diverged => cases rF with
    | fault => exact hF
    | diverged | ret _ => exact True.intro
  | ret vt => cases rF with
    | fault => exact hF
    | diverged => exact True.intro
    | ret vf =>
      exact optionRet_spec_sound (mergeRet vt vf) (hMerge vt vf hT hF)

/-- A step of `runBlockCfgLoop` meets `BlockCfgSpec` when the step result
meets `StepSpecVC` and every continuation `run` of an invariant-satisfying
block state meets `BlockCfgSpec`. -/
private theorem stepResult_spec_sound {State Ret : Type} {onFault : Prop}
    {BlockInv : Nat → State → Prop} {PostRet : Ret → Prop}
    (run : Nat → Nat → State → BlockCfgOutcome Ret)
    (hRun : ∀ wait bb st, BlockInv bb st →
      BlockCfgSpec onFault (run wait bb st) PostRet)
    (r : BlockStepResult State Ret)
    (hVC : StepSpecVC onFault BlockInv PostRet r) :
    RunStepSpec onFault PostRet run r := by
  cases r with
  | fault => exact hVC
  | ret v => exact hVC
  | jump nextBb st' => exact hRun 0 nextBb st' hVC
  | jumpWrapped wrapRet nextBb st' =>
    exact wrapped_spec_sound wrapRet _ (hRun 0 nextBb st' hVC.1) hVC.2
  | convergedJump armSteps wrapRet nextBb st' =>
    exact wrapped_spec_sound wrapRet _ (hRun armSteps nextBb st' hVC.1) hVC.2
  | branchJump mergeRet thenBb elseBb st' =>
    exact branch_spec_sound mergeRet _ _ (hRun 0 thenBb st' hVC.1)
      (hRun 0 elseBb st' hVC.2.1) hVC.2.2

/-- `runBlockCfgLoop` meets `BlockCfgSpec` from every invariant-satisfying
block state when every block step meets `StepSpecVC`: the shared core of
`modular_block_cfg_loop_sound` and `runBlockCfgLoop_stepBasicBlock_handleFree`.
-/
private theorem runBlockCfgLoop_spec_sound {State Ret : Type}
    {onFault : Prop}
    (stepBb : Nat → State → BlockStepResult State Ret)
    (BlockInv : Nat → State → Prop)
    (PostRet : Ret → Prop)
    (hLocal : ∀ bb st, BlockInv bb st →
      StepSpecVC onFault BlockInv PostRet (stepBb bb st)) :
    ∀ (fuel wait : Nat) (bb : Nat) (st : State),
      BlockInv bb st →
      BlockCfgSpec onFault (runBlockCfgLoop stepBb fuel wait bb st)
        PostRet := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ => True.intro
  | succ fuel' ih =>
    intro wait bb st hInv
    cases wait with
    | zero =>
      exact stepResult_spec_sound (runBlockCfgLoop stepBb fuel') ih
        (stepBb bb st) (hLocal bb st hInv)
    | succ wait' => exact ih wait' bb st hInv

theorem modular_block_cfg_loop_sound {State Ret : Type}
    (stepBb : Nat → State → BlockStepResult State Ret)
    (BlockInv : Nat → State → Prop)
    (PostRet : Ret → Prop)
    (hLocal : LocalBlockVC stepBb BlockInv PostRet) :
    ∀ (fuel wait : Nat) (bb : Nat) (st : State),
      BlockInv bb st →
      BlockCfgPartialSpec (runBlockCfgLoop stepBb fuel wait bb st) PostRet :=
  runBlockCfgLoop_spec_sound (onFault := False) stepBb BlockInv PostRet hLocal

/-- Compositional CFG soundness: if `LocalBlockVC` holds for every block, then
any `fuel`-step execution from an invariant-satisfying block state never faults
and satisfies `PostRet` whenever it returns. -/
theorem modular_block_cfg_sound {State Ret : Type}
    (stepBb : Nat → State → BlockStepResult State Ret)
    (BlockInv : Nat → State → Prop)
    (PostRet : Ret → Prop)
    (hLocal : LocalBlockVC stepBb BlockInv PostRet) :
    ∀ (fuel : Nat) (bb : Nat) (st : State),
      BlockInv bb st →
      BlockCfgPartialSpec (runBlockCfg stepBb bb st fuel) PostRet :=
  fun fuel bb st hInv =>
    modular_block_cfg_loop_sound stepBb BlockInv PostRet hLocal
      fuel 0 bb st hInv

/-- The promise a block result makes about the values the run returns through
it: a returned value, and every value that its wrapper or merge function
accepts, is free of borrow handles. -/
def StepReturnsHandleFree {Val : Type} (alg : ValAlgebra Val) :
    BlockStepResult (SymState Val) (FuncOut Val) → Prop
  | .jump _ _ => True
  | .jumpWrapped wrapRet _ _ =>
    ∀ v out, wrapRet v = some out → handleFreeOut alg out = true
  | .convergedJump _ wrapRet _ _ =>
    ∀ v out, wrapRet v = some out → handleFreeOut alg out = true
  | .branchJump mergeRet _ _ _ =>
    ∀ vt vf out, mergeRet vt vf = some out → handleFreeOut alg out = true
  | .ret out => handleFreeOut alg out = true
  | .fault => True

theorem handleFreeOutOpt_eq_some {Val : Type} (alg : ValAlgebra Val)
    (out out' : FuncOut Val) (h : handleFreeOutOpt alg out = some out') :
    handleFreeOut alg out' = true := by
  unfold handleFreeOutOpt at h
  revert h
  cases hFree : handleFreeOut alg out with
  | true =>
    intro h
    exact Option.some.inj h ▸ hFree
  | false =>
    exact option_none_ne_some

/-- Transfer `StepReturnsHandleFree` across `some r = some res`. -/
private theorem stepReturnsHandleFree_of_some_eq {Val : Type}
    {alg : ValAlgebra Val}
    {r res : BlockStepResult (SymState Val) (FuncOut Val)}
    (hr : StepReturnsHandleFree alg r) (h : some r = some res) :
    StepReturnsHandleFree alg res :=
  Option.some.inj h ▸ hr

theorem finishConvergedBranch_returnsHandleFree {Val : Type}
    (alg : ValAlgebra Val)
    (armSteps : Nat)
    (outerWrap : Option (FuncOut Val → FuncOut Val))
    (joinBb : BlockId) (joined : ExecFlow Val)
    (res : BlockStepResult (SymState Val) (FuncOut Val))
    (hFin :
      finishConvergedBranch alg armSteps outerWrap joinBb joined = some res) :
    StepReturnsHandleFree alg res := by
  revert hFin
  cases joined with
  | returned _ _ _ => exact option_none_ne_some
  | continuing stJoined =>
    exact stepReturnsHandleFree_of_some_eq
      (fun _ out h => handleFreeOutOpt_eq_some alg _ out h)
  | guardedContinuing wrapJoined stJoined valClean _ =>
    cases valClean with
    | false => exact stepReturnsHandleFree_of_some_eq True.intro
    | true =>
      exact stepReturnsHandleFree_of_some_eq
        (fun _ out h => handleFreeOutOpt_eq_some alg _ out h)

/-- A `match` on an `Option` step result with fallback `fb` returns only
handle-free values when both the `some` value and `fb` do. -/
private theorem optionFallback_returnsHandleFree {Val : Type}
    {alg : ValAlgebra Val}
    {o : Option (BlockStepResult (SymState Val) (FuncOut Val))}
    {fb : BlockStepResult (SymState Val) (FuncOut Val)}
    (hSome : ∀ res, o = some res → StepReturnsHandleFree alg res)
    (hNone : StepReturnsHandleFree alg fb) :
    StepReturnsHandleFree alg
      (match (generalizing := false) o with
       | some res => res
       | none => fb) := by
  cases o with
  | none => exact hNone
  | some res => exact hSome res rfl

/-- The symbolic-branch tail of `stepBasicBlock`, shared by its
`.guardedContinuing` (`outerWrap = some wrapOut`) and `.continuing`
(`outerWrap = none`) cases, over the convergence block `conv`, the arm runs
`armT` and `armF`, and the flow join `join`: the converged step, or else
`.branchJump mergeW`, returns only handle-free values whenever `mergeW` does. -/
private theorem convergedBranch_returnsHandleFree {Val : Type}
    (alg : ValAlgebra Val) (conv : Option BlockId)
    (armT armF : BlockId → EvalOutcome (Nat × ExecFlow Val))
    (join : ExecFlow Val → ExecFlow Val → Option (ExecFlow Val))
    (outerWrap : Option (FuncOut Val → FuncOut Val))
    (mergeW : FuncOut Val → FuncOut Val → Option (FuncOut Val))
    (tTgt fTgt : BlockId) (st' : SymState Val)
    (hMerge :
      ∀ vt vf out, mergeW vt vf = some out → handleFreeOut alg out = true) :
    StepReturnsHandleFree alg
      (match
          (match conv with
            | some joinBb =>
              match armT joinBb, armF joinBb with
              | .ok (kT, flowT), .ok (kF, flowF) =>
                match join flowT flowF with
                | some joined =>
                  finishConvergedBranch alg (Nat.max kT kF) outerWrap
                    joinBb joined
                | none => none
              | _, _ => none
            | none => none) with
        | some res => res
        | none => .branchJump mergeW tTgt fTgt st') := by
  refine optionFallback_returnsHandleFree (fun res => ?_) hMerge
  cases conv with
  | none => exact option_none_ne_some
  | some joinBb =>
    dsimp only
    cases armT joinBb with
    | fail => exact option_none_ne_some
    | ok resT =>
      cases armF joinBb with
      | fail => exact option_none_ne_some
      | ok resF =>
        dsimp only
        cases join resT.2 resF.2 with
        | none => exact option_none_ne_some
        | some joined =>
          exact finishConvergedBranch_returnsHandleFree alg
            (Nat.max resT.1 resF.1) outerWrap joinBb joined res

/-- A `match` on an `Option` whose `none` arm faults returns only handle-free
values when its `some` arm does. -/
private theorem optionFault_returnsHandleFree {α Val : Type}
    {alg : ValAlgebra Val} {o : Option α}
    {f : α → BlockStepResult (SymState Val) (FuncOut Val)}
    (h : ∀ a, StepReturnsHandleFree alg (f a)) :
    StepReturnsHandleFree alg
      (match (generalizing := false) o with
       | some a => f a
       | none => .fault) := by
  cases o with
  | none => exact True.intro
  | some a => exact h a

/-- A `match` on an `Option Bool` returns only handle-free values when all
three arms do. -/
private theorem optionBoolStep_returnsHandleFree {Val : Type}
    {alg : ValAlgebra Val} {o : Option Bool}
    {t e n : BlockStepResult (SymState Val) (FuncOut Val)}
    (ht : StepReturnsHandleFree alg t) (he : StepReturnsHandleFree alg e)
    (hn : StepReturnsHandleFree alg n) :
    StepReturnsHandleFree alg
      (match (generalizing := false) o with
       | some true => t
       | some false => e
       | none => n) := by
  cases o with
  | none => exact hn
  | some b => cases b with
    | true => exact ht
    | false => exact he

/-- An `if` between two block step results returns only handle-free values
when both branches do. -/
private theorem iteStep_returnsHandleFree {Val : Type}
    {alg : ValAlgebra Val} {b : Bool}
    {t e : BlockStepResult (SymState Val) (FuncOut Val)}
    (ht : StepReturnsHandleFree alg t) (he : StepReturnsHandleFree alg e) :
    StepReturnsHandleFree alg (if b then t else e) := by
  cases b with
  | true => exact ht
  | false => exact he

/-- A handle-freedom-guarded `.ret` returns only handle-free values. -/
private theorem retIfHandleFree_returnsHandleFree {Val : Type}
    (alg : ValAlgebra Val) (out : FuncOut Val) :
    StepReturnsHandleFree alg
      (if !handleFreeOut alg out then .fault else .ret out) := by
  cases hFree : handleFreeOut alg out with
  | false => exact True.intro
  | true => exact hFree

/-- Handle-freedom statement for the terminator dispatch of `stepBasicBlock`. -/
private def BlockTermHandleFree {Val : Type} (alg : ValAlgebra Val)
    (blocks : List (BasicBlock Val)) (bbIdx : BlockId)
    (term : BlockTerm Val) (st' : SymState Val)
    (mk : BlockId → BlockStepResult (SymState Val) (FuncOut Val))
    (outerWrap : Option (FuncOut Val → FuncOut Val))
    (mergeW : Val → FuncOut Val → FuncOut Val → Option (FuncOut Val))
    (g : FuncOut Val → FuncOut Val) : Prop :=
  StepReturnsHandleFree alg
    (match term with
     | .goto tgt => mk tgt
     | .branch cond tTgt fTgt =>
       match evalRval alg cond st' with
       | some cv =>
         match alg.asBool cv with
         | some true => mk tTgt
         | some false => mk fTgt
         | none =>
           if tTgt == fTgt then mk tTgt
           else
             match
                 (match findConvergenceBlock blocks (blocks.length + 1)
                     tTgt fTgt [bbIdx] with
                   | some joinBb =>
                     match evalArmToJoin alg blocks (blocks.length + 1)
                             joinBb tTgt st',
                           evalArmToJoin alg blocks (blocks.length + 1)
                             joinBb fTgt st' with
                     | .ok (kT, flowT), .ok (kF, flowF) =>
                       match joinExecFlow alg cv flowT flowF with
                       | some joined =>
                         finishConvergedBranch alg (Nat.max kT kF)
                           outerWrap joinBb joined
                       | none => none
                     | _, _ => none
                   | none => none) with
             | some res => res
             | none => .branchJump (mergeW cv) tTgt fTgt st'
       | none => .fault
     | .ret retExpr =>
       if !stateCleanAtReturn st' then .fault
       else
         match evalRval alg retExpr st' with
         | some rv =>
           if !handleFreeOut alg (g ⟨rv, collectRootMutVals st'.loans⟩)
           then .fault
           else .ret (g ⟨rv, collectRootMutVals st'.loans⟩)
         | none => .fault)

/-- The terminator dispatch of `stepBasicBlock` after a body that did not
return, shared by its `.guardedContinuing` and `.continuing` cases: `mk` builds
a concrete jump, `outerWrap` and `mergeW` handle a symbolic branch, and `g`
wraps the fall-through return value. -/
private theorem blockTerm_returnsHandleFree {Val : Type}
    (alg : ValAlgebra Val) (blocks : List (BasicBlock Val)) (bbIdx : BlockId)
    (term : BlockTerm Val) (st' : SymState Val)
    (mk : BlockId → BlockStepResult (SymState Val) (FuncOut Val))
    (outerWrap : Option (FuncOut Val → FuncOut Val))
    (mergeW : Val → FuncOut Val → FuncOut Val → Option (FuncOut Val))
    (g : FuncOut Val → FuncOut Val)
    (hMk : ∀ tgt, StepReturnsHandleFree alg (mk tgt))
    (hMerge :
      ∀ cv vt vf out,
        mergeW cv vt vf = some out → handleFreeOut alg out = true) :
    BlockTermHandleFree alg blocks bbIdx term st' mk outerWrap mergeW g := by
  cases term with
  | goto tgt => exact hMk tgt
  | branch cond tTgt fTgt =>
    exact optionFault_returnsHandleFree fun cv =>
      optionBoolStep_returnsHandleFree (hMk tTgt) (hMk fTgt)
        (iteStep_returnsHandleFree (hMk tTgt)
          (convergedBranch_returnsHandleFree alg
            (findConvergenceBlock blocks (blocks.length + 1) tTgt fTgt [bbIdx])
            (fun j => evalArmToJoin alg blocks (blocks.length + 1) j tTgt st')
            (fun j => evalArmToJoin alg blocks (blocks.length + 1) j fTgt st')
            (joinExecFlow alg cv) outerWrap (mergeW cv) tTgt fTgt st'
            (hMerge cv)))
  | ret retExpr =>
    exact iteStep_returnsHandleFree True.intro
      (optionFault_returnsHandleFree fun rv =>
        retIfHandleFree_returnsHandleFree alg
          (g ⟨rv, collectRootMutVals st'.loans⟩))

/-- Handle-freedom statement for the body-outcome dispatch of
`stepBasicBlock`. -/
private def BlockBodyFlowHandleFree {Val : Type} (alg : ValAlgebra Val)
    (bb : BasicBlock Val) (r : EvalOutcome (ExecFlow Val))
    (guarded :
      BasicBlock Val → (FuncOut Val → FuncOut Val) → SymState Val →
        BlockStepResult (SymState Val) (FuncOut Val))
    (cont :
      BasicBlock Val → SymState Val →
        BlockStepResult (SymState Val) (FuncOut Val)) : Prop :=
  StepReturnsHandleFree alg
    (match r with
     | .fail => .fault
     | .ok (.returned out valClean _) =>
       if !valClean || !handleFreeOut alg out then .fault else .ret out
     | .ok (.guardedContinuing wrapOut st' valClean _) =>
       if !valClean then .fault else guarded bb wrapOut st'
     | .ok (.continuing st') => cont bb st')

/-- The body-outcome dispatch of `stepBasicBlock` returns only handle-free
values when its terminator steps `guarded` and `cont` do. -/
private theorem blockBodyFlow_returnsHandleFree {Val : Type}
    (alg : ValAlgebra Val) (bb : BasicBlock Val)
    (r : EvalOutcome (ExecFlow Val))
    (guarded :
      BasicBlock Val → (FuncOut Val → FuncOut Val) → SymState Val →
        BlockStepResult (SymState Val) (FuncOut Val))
    (cont :
      BasicBlock Val → SymState Val →
        BlockStepResult (SymState Val) (FuncOut Val))
    (hGuarded :
      ∀ bb wrapOut st', StepReturnsHandleFree alg (guarded bb wrapOut st'))
    (hCont : ∀ bb st', StepReturnsHandleFree alg (cont bb st')) :
    BlockBodyFlowHandleFree alg bb r guarded cont := by
  cases r with
  | fail => exact True.intro
  | ok flow =>
    cases flow with
    | returned out valClean _ =>
      cases valClean with
      | false => exact True.intro
      | true => exact retIfHandleFree_returnsHandleFree alg out
    | guardedContinuing wrapOut st' valClean _ =>
      exact iteStep_returnsHandleFree True.intro (hGuarded bb wrapOut st')
    | continuing st' => exact hCont bb st'

/-- The dispatch of `stepBasicBlock` on a block and the outcome of its body:
`guarded` and `cont` step the terminator after a body that did not return,
with and without a pending early return. -/
private theorem blockBody_returnsHandleFree {Val : Type}
    (alg : ValAlgebra Val) (o : Option (BasicBlock Val))
    (ev : BasicBlock Val → EvalOutcome (ExecFlow Val))
    (guarded :
      BasicBlock Val → (FuncOut Val → FuncOut Val) → SymState Val →
        BlockStepResult (SymState Val) (FuncOut Val))
    (cont :
      BasicBlock Val → SymState Val →
        BlockStepResult (SymState Val) (FuncOut Val))
    (hGuarded :
      ∀ bb wrapOut st', StepReturnsHandleFree alg (guarded bb wrapOut st'))
    (hCont : ∀ bb st', StepReturnsHandleFree alg (cont bb st')) :
    StepReturnsHandleFree alg
      (match o with
       | none => .fault
       | some bb =>
         match ev bb with
         | .fail => .fault
         | .ok (.returned out valClean _) =>
           if !valClean || !handleFreeOut alg out then .fault else .ret out
         | .ok (.guardedContinuing wrapOut st' valClean _) =>
           if !valClean then .fault else guarded bb wrapOut st'
         | .ok (.continuing st') => cont bb st') := by
  cases o with
  | none => exact True.intro
  | some bb =>
    exact blockBodyFlow_returnsHandleFree alg bb (ev bb) guarded cont
      hGuarded hCont

theorem stepBasicBlock_returnsHandleFree {Val : Type} (alg : ValAlgebra Val)
    (blocks : List (BasicBlock Val)) (bbIdx : BlockId) (st : SymState Val) :
    StepReturnsHandleFree alg (stepBasicBlock alg blocks bbIdx st) :=
  blockBody_returnsHandleFree alg (listGetOpt bbIdx blocks)
    (fun bb => evalPlan alg bb.body st) _ _
    (fun bb wrapOut st' =>
      blockTerm_returnsHandleFree alg blocks bbIdx bb.term st' _ (some wrapOut)
        _ wrapOut
        (fun _ _ out h => handleFreeOutOpt_eq_some alg _ out h)
        (fun _ _ _ out h => handleFreeOutOpt_eq_some alg _ out h))
    (fun bb st' =>
      blockTerm_returnsHandleFree alg blocks bbIdx bb.term st' _ none _ id
        (fun _ => True.intro)
        (fun _ _ _ out h => handleFreeOutOpt_eq_some alg _ out h))

/-- A `match` on an `Option` meets a postcondition when its `some` arm does
whenever the `Option` is `some`, and the `none` arm is trivial. -/
private theorem optionSpec_of_eq_some {α : Type} {Q : α → Prop}
    (o : Option α) (h : ∀ a, o = some a → Q a) :
    match (generalizing := false) o with
    | some a => Q a
    | none => True := by
  cases o with
  | none => exact True.intro
  | some a => exact h a rfl

/-- A block step result that returns only handle-free values meets
`StepSpecVC` for the handle-freedom postcondition, when faults are allowed. -/
private theorem stepSpecVC_of_returnsHandleFree {Val : Type}
    (alg : ValAlgebra Val)
    (r : BlockStepResult (SymState Val) (FuncOut Val))
    (h : StepReturnsHandleFree alg r) :
    StepSpecVC True (fun _ _ => True)
      (fun out => handleFreeOut alg out = true) r := by
  cases r with
  | fault => exact True.intro
  | ret v => exact h
  | jump _ _ => exact True.intro
  | jumpWrapped wrapRet _ _ =>
    exact ⟨True.intro, fun v _ => optionSpec_of_eq_some _ (h v)⟩
  | convergedJump _ wrapRet _ _ =>
    exact ⟨True.intro, fun v _ => optionSpec_of_eq_some _ (h v)⟩
  | branchJump mergeRet _ _ _ =>
    exact ⟨True.intro, True.intro,
      fun vt vf _ _ => optionSpec_of_eq_some _ (h vt vf)⟩

theorem runBlockCfgLoop_stepBasicBlock_handleFree {Val : Type}
    (alg : ValAlgebra Val) (blocks : List (BasicBlock Val)) :
    ∀ (fuel wait : Nat) (bb : Nat) (st : SymState Val) (out : FuncOut Val),
      runBlockCfgLoop (stepBasicBlock alg blocks) fuel wait bb st = .ret out →
      handleFreeOut alg out = true :=
  fun fuel wait bb st _ hRun =>
    Eq.mp
      (congrArg
        (fun r => BlockCfgSpec True r (fun o => handleFreeOut alg o = true))
        hRun)
      (runBlockCfgLoop_spec_sound (onFault := True)
        (stepBasicBlock alg blocks) (fun _ _ => True)
        (fun out => handleFreeOut alg out = true)
        (fun bb st _ =>
          stepSpecVC_of_returnsHandleFree alg _
            (stepBasicBlock_returnsHandleFree alg blocks bb st))
        fuel wait bb st True.intro)

/-- Every value that a CFG of basic blocks returns is free of borrow handles,
as `evalFnValue` requires of its result: no path through `.jumpWrapped`,
`.convergedJump`, or `.branchJump` skips the check. -/
theorem runBlockCfg_stepBasicBlock_handleFree {Val : Type}
    (alg : ValAlgebra Val) (blocks : List (BasicBlock Val)) :
    ∀ (fuel : Nat) (bb : Nat) (st : SymState Val) (out : FuncOut Val),
      runBlockCfg (stepBasicBlock alg blocks) bb st fuel = .ret out →
      handleFreeOut alg out = true :=
  fun fuel bb st out h =>
    runBlockCfgLoop_stepBasicBlock_handleFree alg blocks fuel 0 bb st out h

/-!
## CFG-to-`FlowPlan` Equivalence Certificates (`CfgCertificate`)
-/

/-- Certificate pairing a block-indexed CFG (`blocks`, `entryBb`, `fuel`) with
a structured `FlowPlan Val` and return expression `retExpr`, together with the
evidence `sound` that relates their executions: whenever the structured plan
returns `out` from an entry state, the CFG run for `fuel` block steps from the
same entry state returns the same `out`. Possessing a `CfgCertificate` thus
certifies the CFG-to-plan correspondence; it cannot be built for an unrelated
CFG and plan without proving `sound`. -/
structure CfgCertificate {Val : Type} (alg : ValAlgebra Val) where
  blocks : List (BasicBlock Val)
  entryBb : BlockId
  fuel : Nat
  plan : FlowPlan Val
  retExpr : RvalOp Val
  sound :
    ∀ (params : List (ParamInput Val)) (st0 : SymState Val)
      (out : FuncOut Val),
      initFnState alg params = .ok st0 →
      evalFnValue alg params plan retExpr = .ok out →
      runBlockCfg (stepBasicBlock alg blocks) entryBb st0 fuel = .ret out

/-- A `.ret` guard of `evalFnValue` that succeeds makes the matching guard of
`stepBasicBlock` return the same value. -/
private theorem guardRet_of_guardOk {Val : Type} (b : Bool)
    (o out : FuncOut Val)
    (h : (if b then EvalOutcome.fail else .ok o) = .ok out) :
    (if b then BlockStepResult.fault else .ret o) =
      (.ret out : BlockStepResult (SymState Val) (FuncOut Val)) := by
  revert h
  cases b with
  | true => exact evalOutcome_fail_ne_ok
  | false =>
    intro h
    exact EvalOutcome.ok.inj h ▸ rfl

/-- The fall-through return tail of `evalFnValue`, for a return wrapper `g`
(`id` for `.continuing`, the pending early-return wrapper for
`.guardedContinuing`), succeeds only when the `.ret` terminator tail of
`stepBasicBlock` returns the same value. -/
private theorem retTail_of_evalTail {Val : Type} (alg : ValAlgebra Val)
    (retExpr : RvalOp Val) (stF : SymState Val) (c : Bool)
    (g : FuncOut Val → FuncOut Val) (out : FuncOut Val)
    (h :
      (if !c then EvalOutcome.fail
       else
         match evalRval alg retExpr stF with
         | some retVal =>
           if !handleFreeOut alg (g ⟨retVal, collectRootMutVals stF.loans⟩)
           then .fail
           else .ok (g ⟨retVal, collectRootMutVals stF.loans⟩)
         | none => .fail) = .ok out) :
    (if !c then BlockStepResult.fault
     else
       match evalRval alg retExpr stF with
       | some rv =>
         if !handleFreeOut alg (g ⟨rv, collectRootMutVals stF.loans⟩)
         then .fault
         else .ret (g ⟨rv, collectRootMutVals stF.loans⟩)
       | none => .fault) =
      (.ret out : BlockStepResult (SymState Val) (FuncOut Val)) := by
  revert h
  cases c with
  | false => exact evalOutcome_fail_ne_ok
  | true =>
    cases evalRval alg retExpr stF with
    | none => exact evalOutcome_fail_ne_ok
    | some retVal =>
      exact guardRet_of_guardOk
        (!handleFreeOut alg (g ⟨retVal, collectRootMutVals stF.loans⟩))
        (g ⟨retVal, collectRootMutVals stF.loans⟩) out

/-- A `match` on an initial-state outcome that is `.ok st` takes its `.ok`
arm. -/
private theorem initStateMatch_ok {Val β : Type}
    {e : EvalOutcome (SymState Val)} {st : SymState Val}
    (h : e = .ok st) (d : β) (f : SymState Val → β) :
    (match (generalizing := false) e with
     | .fail => d
     | .ok x => f x) = f st :=
  congrArg (fun x => match (generalizing := false) x with
    | .fail => d
    | .ok s => f s) h

/-- Two `match`es on the outcome of a plan, one with the arms of `evalFnValue`
and one with the arms of `stepBasicBlock`, are related by `R` when their
corresponding arms are. -/
private theorem execFlowMatch_rel {Val α β : Type} {R : α → β → Prop}
    (res : EvalOutcome (ExecFlow Val)) {d : α} {d' : β}
    {fr : FuncOut Val → Bool → Option (MutRetSummary Val) → α}
    {fr' : FuncOut Val → Bool → Option (MutRetSummary Val) → β}
    {fc : SymState Val → α} {fc' : SymState Val → β}
    {fg : (FuncOut Val → FuncOut Val) → SymState Val → Bool →
      (Option (MutRetSummary Val) → Option (MutRetSummary Val)) → α}
    {fg' : (FuncOut Val → FuncOut Val) → SymState Val → Bool →
      (Option (MutRetSummary Val) → Option (MutRetSummary Val)) → β}
    (hd : R d d') (hr : ∀ out c m, R (fr out c m) (fr' out c m))
    (hc : ∀ st, R (fc st) (fc' st))
    (hg : ∀ w st c m, R (fg w st c m) (fg' w st c m)) :
    R (match res with
       | .fail => d
       | .ok (.returned out c m) => fr out c m
       | .ok (.continuing st) => fc st
       | .ok (.guardedContinuing w st c m) => fg w st c m)
      (match res with
       | .fail => d'
       | .ok (.returned out c m) => fr' out c m
       | .ok (.guardedContinuing w st c m) => fg' w st c m
       | .ok (.continuing st) => fc' st) := by
  cases res with
  | fail => exact hd
  | ok flow =>
    cases flow with
    | returned out c m => exact hr out c m
    | continuing st => exact hc st
    | guardedContinuing w st c m => exact hg w st c m

/-- Peel the outer `!c1` guard on the `.guardedContinuing` return tail of
`evalFnValue` and `stepBasicBlock`. -/
private theorem guarded_eval_rel {Val : Type} {c1 c2 : Bool}
    {e : EvalOutcome (FuncOut Val)}
    {s : BlockStepResult (SymState Val) (FuncOut Val)} {out : FuncOut Val}
    (h : (if !c2 then EvalOutcome.fail else e) = .ok out →
      (if !c2 then BlockStepResult.fault else s) = .ret out) :
    (if !c1 || !c2 then EvalOutcome.fail else e) = .ok out →
    (if !c1 then BlockStepResult.fault
     else if !c2 then .fault else s) = .ret out := by
  cases c1 with
  | false => exact evalOutcome_fail_ne_ok
  | true => exact h

/-- Single-block CFG equivalence (`cfg_certificate_step_sound`): executing a
1-block CFG `[⟨plan, .ret retExpr⟩]` for 1 step via `runBlockCfg` produces `.ret
out` whenever `evalFnValue alg params plan retExpr = .ok out`. -/
theorem cfg_certificate_step_sound {Val : Type} (alg : ValAlgebra Val)
    (params : List (ParamInput Val)) (plan : FlowPlan Val)
    (retExpr : RvalOp Val) (st0 : SymState Val) (out : FuncOut Val)
    (hInit : initFnState alg params = .ok st0)
    (hEval : evalFnValue alg params plan retExpr = .ok out) :
    runBlockCfg (stepBasicBlock alg [⟨plan, .ret retExpr⟩]) 0 st0 1 =
      .ret out :=
  runBlockCfg_succ_of_ret
    (execFlowMatch_rel
      (R := fun (e : EvalOutcome (FuncOut Val))
        (s : BlockStepResult (SymState Val) (FuncOut Val)) =>
          e = .ok out → s = .ret out)
      (evalPlan alg plan st0)
      evalOutcome_fail_ne_ok
      (fun out' valClean _ =>
        guardRet_of_guardOk (!valClean || !handleFreeOut alg out') out' out)
      (fun stF =>
        retTail_of_evalTail alg retExpr stF (stateCleanAtReturn stF) id out)
      (fun guards stF valClean _ =>
        guarded_eval_rel (c1 := valClean)
          (retTail_of_evalTail alg retExpr stF (stateCleanAtReturn stF)
            guards out))
      ((initStateMatch_ok hInit _ _).symm.trans hEval))
    0

/-- Single-block `CfgCertificate`: the 1-block CFG `[⟨plan, .ret retExpr⟩]`
run for one step, certified by `cfg_certificate_step_sound`. -/
def CfgCertificate.singleBlock {Val : Type} (alg : ValAlgebra Val)
    (plan : FlowPlan Val) (retExpr : RvalOp Val) : CfgCertificate alg where
  blocks := [⟨plan, .ret retExpr⟩]
  entryBb := 0
  fuel := 1
  plan := plan
  retExpr := retExpr
  sound := fun params st0 out hInit hEval =>
    cfg_certificate_step_sound alg params plan retExpr st0 out hInit hEval

/-- The `.ret` terminator tail of `stepBasicBlock` after a body that fell
through returns the value of `retExpr` when the state is clean and the value is
free of borrow handles. -/
private theorem retTail_eq_ret {Val : Type} {alg : ValAlgebra Val}
    {retExpr : RvalOp Val} {st : SymState Val} {rv : Val}
    (hClean : stateCleanAtReturn st = true)
    (hRet : evalRval alg retExpr st = some rv)
    (hFree : handleFreeOut alg ⟨rv, collectRootMutVals st.loans⟩ = true) :
    (if !stateCleanAtReturn st then BlockStepResult.fault
     else
       match evalRval alg retExpr st with
       | some rv =>
         if !handleFreeOut alg ⟨rv, collectRootMutVals st.loans⟩ then .fault
         else .ret ⟨rv, collectRootMutVals st.loans⟩
       | none => .fault) =
      (.ret ⟨rv, collectRootMutVals st.loans⟩ :
        BlockStepResult (SymState Val) (FuncOut Val)) := by
  rw [hClean, hRet]
  exact congrArg
    (fun b => if !b then BlockStepResult.fault
      else BlockStepResult.ret
        (⟨rv, collectRootMutVals st.loans⟩ : FuncOut Val))
    hFree

/-- Sequential 2-block CFG equivalence (`cfg_seq_blocks_equiv`): a 2-block CFG
`[⟨p1, .goto 1⟩, ⟨p2, .ret retExpr⟩]` executed for 2 steps matches `evalPlan
alg (.seq p1 p2) st0` when `p1` falls through to `p2`. -/
theorem cfg_seq_blocks_equiv {Val : Type} (alg : ValAlgebra Val)
    (p1 p2 : FlowPlan Val) (retExpr : RvalOp Val)
    (st0 st1 stF : SymState Val) (retVal : Val)
    (hWf1 : WfPlan alg p1) (hWf2 : WfPlan alg p2)
    (h1 : evalPlan alg p1 st0 = .ok (.continuing st1))
    (h2 : evalPlan alg p2 st1 = .ok (.continuing stF))
    (hClean : stateCleanAtReturn stF = true)
    (hRet : evalRval alg retExpr stF = some retVal)
    (hFree : handleFreeOut alg ⟨retVal, collectRootMutVals stF.loans⟩ = true) :
    runBlockCfg
      (stepBasicBlock alg [⟨p1, .goto 1⟩, ⟨p2, .ret retExpr⟩])
      0 st0 2 =
      .ret ⟨retVal, collectRootMutVals stF.loans⟩ ∧
    evalPlan alg (.seq p1 p2) st0 = .ok (.continuing stF) := by
  have hStep1 :
      stepBasicBlock alg [⟨p1, .goto 1⟩, ⟨p2, .ret retExpr⟩] 0 st0 =
        .jump 1 st1 := by
    dsimp [stepBasicBlock, listGetOpt]
    rw [h1]
  have hStep2 :
      stepBasicBlock alg [⟨p1, .goto 1⟩, ⟨p2, .ret retExpr⟩] 1 st1 =
        .ret ⟨retVal, collectRootMutVals stF.loans⟩ := by
    dsimp [stepBasicBlock, listGetOpt]
    rw [h2]
    exact retTail_eq_ret hClean hRet hFree
  refine ⟨(runBlockCfg_succ_of_jump hStep1 1).trans
    (runBlockCfg_succ_of_ret hStep2 0), ?_⟩
  rw [evalPlan_seq alg p1 p2 st0 hWf1 hWf2, h1]
  exact h2

/-- A `match` on an `Option Bool` (`some true` first) that is `some b` takes
the arm of `b`. -/
private theorem optionBoolMatchTF_some {β : Type} {o : Option Bool} {b : Bool}
    (h : o = some b) (t e d : β) :
    (match (generalizing := false) o with
     | some true => t
     | some false => e
     | none => d) = bif b then t else e := by
  subst h
  cases b <;> rfl

/-- Block `0` of the loop CFG in `cfg_certificate_while_sound` jumps to the
body block `1` when `cond` is `true`, and to the exit block `2` when it is
`false`. -/
private theorem whileCfg_step_cond {Val : Type} (alg : ValAlgebra Val)
    (cond : RvalOp Val) (body : FlowPlan Val) (retExpr : RvalOp Val)
    (st : SymState Val) (cv : Val) (b : Bool)
    (hCond : evalRval alg cond st = some cv)
    (hBool : alg.asBool cv = some b) :
    stepBasicBlock alg
      [⟨.skip, .branch cond 1 2⟩,
       ⟨body, .goto 0⟩,
       ⟨.skip, .ret retExpr⟩] 0 st =
      bif b then .jump 1 st else .jump 2 st :=
  (optionMatch_some hCond _ _).trans (optionBoolMatchTF_some hBool _ _ _)

/-- Exit path of the loop CFG in `cfg_certificate_while_sound`: when `cond`
is `false`, block `0` jumps to block `2`, which returns. -/
private theorem whileCfg_run_exit {Val : Type} (alg : ValAlgebra Val)
    (cond : RvalOp Val) (body : FlowPlan Val) (retExpr : RvalOp Val)
    (n : Nat) (st : SymState Val) (cv retVal : Val)
    (hCond : evalRval alg cond st = some cv)
    (hBool : alg.asBool cv = some false)
    (hClean : stateCleanAtReturn st = true)
    (hRet : evalRval alg retExpr st = some retVal)
    (hFree : handleFreeOut alg ⟨retVal, collectRootMutVals st.loans⟩ = true) :
    runBlockCfg
      (stepBasicBlock alg
        [⟨.skip, .branch cond 1 2⟩,
         ⟨body, .goto 0⟩,
         ⟨.skip, .ret retExpr⟩])
      0 st (n + 1 + 1) =
      .ret ⟨retVal, collectRootMutVals st.loans⟩ :=
  (runBlockCfg_succ_of_jump
    (whileCfg_step_cond alg cond body retExpr st cv false hCond hBool)
    (n + 1)).trans
    (runBlockCfg_succ_of_ret (retTail_eq_ret hClean hRet hFree) n)

/-- Iteration path of the loop CFG in `cfg_certificate_while_sound`: when
`cond` is `true` and `body` continues in `st'`, two steps reach block `0` in
`st'`. -/
private theorem whileCfg_run_body {Val : Type} (alg : ValAlgebra Val)
    (cond : RvalOp Val) (body : FlowPlan Val) (retExpr : RvalOp Val)
    (n : Nat) (st st' : SymState Val) (cv : Val)
    (hCond : evalRval alg cond st = some cv)
    (hBool : alg.asBool cv = some true)
    (hBody : evalPlan alg body st = .ok (.continuing st')) :
    runBlockCfg
      (stepBasicBlock alg
        [⟨.skip, .branch cond 1 2⟩,
         ⟨body, .goto 0⟩,
         ⟨.skip, .ret retExpr⟩])
      0 st (n + 1 + 1) =
      runBlockCfg
        (stepBasicBlock alg
          [⟨.skip, .branch cond 1 2⟩,
           ⟨body, .goto 0⟩,
           ⟨.skip, .ret retExpr⟩])
        0 st' n := by
  have hStep2 :
      stepBasicBlock alg
        [⟨.skip, .branch cond 1 2⟩,
         ⟨body, .goto 0⟩,
         ⟨.skip, .ret retExpr⟩] 1 st =
        .jump 0 st' := by
    dsimp [stepBasicBlock, listGetOpt]
    rw [hBody]
  exact
    (runBlockCfg_succ_of_jump
      (whileCfg_step_cond alg cond body retExpr st cv true hCond hBool)
      (n + 1)).trans (runBlockCfg_succ_of_jump hStep2 n)

/-- Loop CFG equivalence (`cfg_certificate_while_sound`): for the 3-block loop
CFG `[⟨.skip, .branch cond 1 2⟩, ⟨body, .goto 0⟩, ⟨.skip, .ret retExpr⟩]`
(block `0` branches to body block `1` on `true` and to exit block `2` on
`false`), every execution of `runWhileFlowSteps alg cond (evalPlan alg body)
fuel st` that terminates in `.ok (.continuing stFinal)` with a clean return
state reaches `.ret` in `runBlockCfg` within `2 * fuel + 2` basic-block steps
with the same `FuncOut Val`. -/
theorem cfg_certificate_while_sound {Val : Type} (alg : ValAlgebra Val)
    (cond : RvalOp Val) (body : FlowPlan Val) (retExpr : RvalOp Val) :
    ∀ (fuel : Nat) (st stFinal : SymState Val) (retVal : Val),
      runWhileFlowSteps alg cond (evalPlan alg body) fuel st =
        .ok (.continuing stFinal) →
      stateCleanAtReturn stFinal = true →
      evalRval alg retExpr stFinal = some retVal →
      handleFreeOut alg ⟨retVal, collectRootMutVals stFinal.loans⟩ = true →
      runBlockCfg
        (stepBasicBlock alg
          [⟨.skip, .branch cond 1 2⟩,
           ⟨body, .goto 0⟩,
           ⟨.skip, .ret retExpr⟩])
        0 st (2 * fuel + 2) =
        .ret ⟨retVal, collectRootMutVals stFinal.loans⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro st stFinal retVal hWhile hClean hRet hFree
    exact runWhileFlowSteps_zero_elim
      (P := fun s =>
        runBlockCfg
          (stepBasicBlock alg
            [⟨.skip, .branch cond 1 2⟩,
             ⟨body, .goto 0⟩,
             ⟨.skip, .ret retExpr⟩])
          0 s 2 =
          .ret ⟨retVal, collectRootMutVals stFinal.loans⟩)
      hWhile fun cv hCond hBool =>
        whileCfg_run_exit alg cond body retExpr 0 stFinal cv retVal
          hCond hBool hClean hRet hFree
  | succ k ih =>
    intro st stFinal retVal hWhile hClean hRet hFree
    exact runWhileFlowSteps_succ_elim
      (P := fun s =>
        runBlockCfg
          (stepBasicBlock alg
            [⟨.skip, .branch cond 1 2⟩,
             ⟨body, .goto 0⟩,
             ⟨.skip, .ret retExpr⟩])
          0 s (2 * (k + 1) + 2) =
          .ret ⟨retVal, collectRootMutVals stFinal.loans⟩)
      hWhile
      (fun cv hCond hBool =>
        whileCfg_run_exit alg cond body retExpr (2 * k + 2) stFinal cv retVal
          hCond hBool hClean hRet hFree)
      (fun cv st' hCond hBool hBody hRec =>
        (whileCfg_run_body alg cond body retExpr (2 * k + 2) st st' cv
          hCond hBool hBody).trans
          (ih st' stFinal retVal hRec hClean hRet hFree))

/-!
## Kernel-Checked Unit Tests
-/

theorem test_listGetOpt :
    listGetOpt 0 [10, 20, 30] = some 10 ∧
    listGetOpt 2 [10, 20, 30] = some 30 ∧
    listGetOpt 3 [10, 20, 30] = none :=
  ⟨rfl, rfl, rfl⟩

def testCfgStep (bb : Nat) (st : Nat) : BlockStepResult Nat Nat :=
  match bb with
  | 0 => if st == 0 then .jump 2 st else .jump 1 (st - 1)
  | 1 => .jump 0 st
  | 2 => .ret (st + 100)
  | _ => .fault

theorem test_runBlockCfg_countdown :
    runBlockCfg testCfgStep 0 3 10 = .ret 100 ∧
    runBlockCfg testCfgStep 0 3 2 = .diverged ∧
    runBlockCfg testCfgStep 99 0 1 = .fault :=
  ⟨rfl, rfl, rfl⟩

/-- Unit tests for `stepBasicBlock` and `runBlockCfg` across
`.jumpWrapped` (when `evalPlan` returns `.guardedContinuing` before a `.goto` or
`.branch` terminator) and `.branchJump` (when a `.branch` terminator has a
symbolic condition `alg.asBool cv = none`). -/
theorem test_blockCfg_jumpWrapped_and_symbolic_branchJump :
    let guardedGotoBlocks : List (BasicBlock LensTestVal) :=
      [ ⟨.branch (.use (.localSub 0 []))
           (.earlyReturn [] [] (.constVal (.atom 10)))
           (.act (.assign (.localSub 1 []) (.constVal (.atom 20)))),
         .goto 1⟩
      , ⟨.act (.assign (.localSub 1 []) (.constVal (.atom 30))),
         .ret (.use (.localSub 1 []))⟩ ]
    let symBranchBlocks : List (BasicBlock LensTestVal) :=
      [ ⟨.skip, .branch (.use (.localSub 0 [])) 1 2⟩
      , ⟨.act (.assign (.localSub 1 []) (.constVal (.atom 111))),
         .ret (.use (.localSub 1 []))⟩
      , ⟨.act (.assign (.localSub 1 []) (.constVal (.atom 222))),
         .ret (.use (.localSub 1 []))⟩ ]
    let symDiamondBlocks : List (BasicBlock LensTestVal) :=
      [ ⟨.skip, .branch (.use (.localSub 0 [])) 1 2⟩
      , ⟨.act (.assign (.localSub 1 []) (.constVal (.atom 111))),
         .goto 3⟩
      , ⟨.act (.assign (.localSub 1 []) (.constVal (.atom 222))),
         .goto 3⟩
      , ⟨.skip, .ret (.constVal (.atom 1))⟩ ]
    (match initFnState lensTestValAlg [⟨.byVal, .node (.atom 1) (.atom 0)⟩] with
     | .ok stSym =>
       runBlockCfg (stepBasicBlock lensTestValAlg guardedGotoBlocks) 0 stSym 3 =
         .ret
           ⟨lensTestValAlg.zipVal (.node (.atom 1) (.atom 0))
              (.atom 10) (.atom 30), []⟩ ∧
       runBlockCfg (stepBasicBlock lensTestValAlg symBranchBlocks) 0 stSym 3 =
         .ret
           ⟨lensTestValAlg.zipVal (.node (.atom 1) (.atom 0))
              (.atom 111) (.atom 222), []⟩ ∧
       runBlockCfg (stepBasicBlock lensTestValAlg symDiamondBlocks) 0 stSym 2 =
         .diverged ∧
       runBlockCfg (stepBasicBlock lensTestValAlg symDiamondBlocks) 0 stSym 3 =
         .ret ⟨.atom 1, []⟩
     | .fail => False) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Anneal.PureLift
