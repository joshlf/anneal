-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.
import Trusted
import Anneal.Refinement
import Anneal.Effect
import Anneal.ITree
import Anneal.EffectWP
import Anneal.ITreeWP
import Anneal.Pass
import Anneal.Rustc.V2026_06_01.Lower
import Anneal.Rustc.V2026_06_01.SymbolicEval

namespace Anneal.PanicContracts

open Trusted.Refinement
open Trusted.Effect
open Trusted.ITree
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Trusted.VerificationResult
open Anneal.Refinement
open Anneal.Effect
open Anneal.ITree
open Anneal.Pass
open Anneal.EffectWP
open Anneal.ITreeWP
open Anneal.Rustc.V2026_06_01.Lower
open Anneal.Rustc.V2026_06_01.SymbolicEval

/-!
First-class panic contracts and call-boundary preservation for interaction
trees and captured MIR.

A safe Rust function may panic on some inputs (an out-of-range index, checked
arithmetic overflow, an explicit `assert!`) while remaining free of undefined
behavior on every input. The certificates in `Trusted.VerificationResult`
constrain normal returns only: a partial-correctness claim admits any panic or
abort, and a total-correctness claim forbids all of them. The contracts below
state when a panic may happen, when it must happen, and that every execution
(including the panicking and the diverging ones) is fault-free.

1. `AbortPolicy` and the outcome classifiers `PolicyOutcomeOk`,
   `PanicOutcomeOk`, `PanicAbortOutcomeOk`, and `ExactPolicyOutcome`.
2. Tree-level contracts over `Inp → ITree E (Outcome Val)`: `PanicsOnlyIf`,
   `PanicsIf`, `AbortsIf`, `FailsIf`, `ExactPanicContract`,
   `TotalExactPanicContract`, `NeverPanics`, and the policy-parameterized family
   `PanicsWithPolicyOnlyIf`, `PanicsOrAbortsOnlyIf`, `ExactPanicAbortContract`,
   `ExactPolicyPanicContract`, `TotalExactPolicyPanicContract`.
3. Captured-MIR tree families (`mirTrees`, `mirStatefulTrees`,
   `mirHandledTrees`) and bridges to `VerificationResult`,
   `StatefulVerificationResult`, `TotalVerificationResult`, and
   `ModularVerificationResult`.
4. Adequacy of `DWLP` / `DWP` and of the bounded evaluators of
   `Anneal.Rustc.V2026_06_01.Lower` for these contracts.
5. Panic call contracts (`PanicMirCallContract`), caller–callee composition
   through `linkCalleeHandler` (`panicsOnlyIf_call_compose`), the
   frame-restoring `linkCalleeWithCalleesHandler`, and the borrow-isolated
   frame-restoring `linkCalleeBorrowIsolatedHandler`, the memory a linked
   callee presents on unwind, and finite counterexample / witness traces of a
   linked system (`ReachesLinkedFault`, `ReachesLinkedOutcome`).
   `linkCalleeHandler` runs the callee from the request memory unchanged, so it
   is meaningful only for requests from the root frame: from a nested frame the
   machine steps the body named by `activeCallee`
   (`stepMirFn_eq_of_activeCallee_some`). Both `linkCalleeHandler` and
   `linkCalleeWithCalleesHandler` run the callee at call depth `0` on the
   caller's borrows without the caller's `StackFrame.locals`, so (a) callee
   teardown disables live depth-0 caller borrows (Gap #8) and (b) dereferencing
   a caller stack reference aliases into the callee's own local frame (Gap #10).
   `linkCalleeBorrowIsolatedHandler` avoids Gap #8 and Gap #9 for
   value-passing / global-memory callees and faults (`.ub`) when the callee
   dereferences a caller stack reference. It is a handler of this file, not part
   of the trusted linking semantics; Section 8 provides a cross-effect
   `ExactPass` bridge (`exactPass_erase_of_same_unique_outcome`) for concrete
   value-passing programs whose inlined and linked value outcomes agree.
6. The runtime call-boundary guard `CalleeTableExcludes`, under which
   `evalTerminator` emits a `MirCallE` request instead of entering a callee
   body. The guard is established for initial states, used at each call
   terminator, and preserved across **every** step of `stepMirState`
   (statements, rvalues, intrinsics, internal helper calls, unwinds, and
   resumption of external calls whose contract carries `withTraitsPreserved`),
   yielding a multi-step execution invariant (`ReachableExecState.calleeTableExcludes`),
   its relativization to calls in a contract's precondition
   (`ReachableExecStateOn.calleeTableExcludes_of_withTraitsPreserved`), and
   automatic upgrade from any modular `DWLP`/`DWP`/`wpMirModularSym` proof to
   unconstrained `ReachableExecState`
   (`ReachableExecState.calleeTableExcludes_of_dwlp_withTraitsPreserved`).
7. The syntactic call-boundary guards `CallBoundaryPreserved`,
   `CalleesCallBoundaryPreserved`, the counted `CallSitesPreserved` and
   `CalleesCallSitesPreserved`, the CFG-reachable guards
   `ReachableCallBoundaryPreserved`, `ReachableCallSitesPreserved`,
   `ReachableCalleesCallBoundaryPreserved`, and
   `ReachableCalleesCallSitesPreserved`, the single-hop helper-chain guard
   `HelperChainCallBoundaryPreserved`, and the arbitrary-length chain guard
   `CallChainCallBoundaryPreserved`. The `Callees*` guards inspect `callees`
   only and do not look at the caller. The chain guards follow hops through
   `findCallee?`, so they hold as intended only with
   `ChainHopsNotTraitDispatched`.
8. Transfer of the contracts across `CompilerPass`, `VerifierPass`, and
   `ExactPass`, plus cross-effect value-outcome `ExactPass` adequacy
   (`exactPass_erase_of_same_unique_outcome`).
-/

universe u w w'

/-! ## 1. `AbortPolicy` and Outcome Classification -/

/--
How a contract treats a defined abort (`Outcome.abort`). There is no boolean
"aborts allowed" flag: an unconditional waiver has to be requested by name
(`waiveAbortUnchecked`), and a `-C panic=abort` contract states its abort
condition (`abortOnlyIf cond`).

Reference (The Rust Reference, "Panic"):
<https://doc.rust-lang.org/1.98.0/reference/panic.html>

> "There are two panic strategies defined by Rust: `unwind` and `abort`."
-/
inductive AbortPolicy (Ctx : Type w) : Type w where
  /-- No execution may abort. -/
  | forbidAbort : AbortPolicy Ctx
  /-- An execution from context `ctx` may abort only if `cond ctx`. -/
  | abortOnlyIf (cond : Ctx → Prop) : AbortPolicy Ctx
  /-- Every abort is accepted without any condition. -/
  | waiveAbortUnchecked : AbortPolicy Ctx

namespace AbortPolicy

variable {Ctx : Type w} {Ctx' : Type w'}

/-- Whether `policy` accepts an abort of an execution from context `ctx`. -/
def allowsAbort : AbortPolicy Ctx → Ctx → Prop
  | .forbidAbort, _ => False
  | .abortOnlyIf cond, ctx => cond ctx
  | .waiveAbortUnchecked, _ => True

theorem allowsAbort_forbidAbort (ctx : Ctx) :
    ¬ (forbidAbort : AbortPolicy Ctx).allowsAbort ctx :=
  fun h => h

@[simp]
theorem allowsAbort_abortOnlyIf (cond : Ctx → Prop) (ctx : Ctx) :
    (abortOnlyIf cond).allowsAbort ctx ↔ cond ctx :=
  Iff.rfl

theorem allowsAbort_waiveAbortUnchecked (ctx : Ctx) :
    (waiveAbortUnchecked : AbortPolicy Ctx).allowsAbort ctx :=
  trivial

/-- `p ≤ q` when every abort accepted by `p` is accepted by `q`. -/
instance : LE (AbortPolicy Ctx) where
  le p q := ∀ ctx, p.allowsAbort ctx → q.allowsAbort ctx

theorem le_iff (p q : AbortPolicy Ctx) :
    p ≤ q ↔ ∀ ctx, p.allowsAbort ctx → q.allowsAbort ctx :=
  Iff.rfl

/-- Equal policies are comparable; reflexivity is the case `h := rfl`. -/
theorem le_of_eq {p q : AbortPolicy Ctx} (h : p = q) : p ≤ q :=
  fun _ hp => h ▸ hp

theorem le_trans {p q r : AbortPolicy Ctx} (hpq : p ≤ q) (hqr : q ≤ r) : p ≤ r :=
  fun ctx h => hqr ctx (hpq ctx h)

/-- `forbidAbort` is the least policy. -/
theorem forbidAbort_le (p : AbortPolicy Ctx) : forbidAbort ≤ p :=
  fun _ h => False.elim h

/-- `waiveAbortUnchecked` is the greatest policy. -/
theorem le_waiveAbortUnchecked (p : AbortPolicy Ctx) : p ≤ waiveAbortUnchecked :=
  fun _ _ => trivial

theorem abortOnlyIf_le_abortOnlyIf_iff (c₁ c₂ : Ctx → Prop) :
    abortOnlyIf c₁ ≤ abortOnlyIf c₂ ↔ ∀ ctx, c₁ ctx → c₂ ctx :=
  Iff.rfl

/-- `abortOnlyIf cond` is as strict as `forbidAbort` exactly when `cond` never holds. -/
theorem abortOnlyIf_le_forbidAbort_iff (cond : Ctx → Prop) :
    abortOnlyIf cond ≤ forbidAbort ↔ ∀ ctx, ¬ cond ctx :=
  Iff.rfl

/-- The unconditional waiver is strictly weaker than `forbidAbort` on any inhabited context. -/
theorem not_waiveAbortUnchecked_le_forbidAbort (ctx : Ctx) :
    ¬ ((waiveAbortUnchecked : AbortPolicy Ctx) ≤ forbidAbort) :=
  fun h => h ctx trivial

/-- The unconditional waiver is weaker than `abortOnlyIf cond` unless `cond` always holds. -/
theorem waiveAbortUnchecked_le_abortOnlyIf_iff (cond : Ctx → Prop) :
    waiveAbortUnchecked ≤ abortOnlyIf cond ↔ ∀ ctx, cond ctx :=
  ⟨fun h ctx => h ctx trivial, fun h ctx _ => h ctx⟩

/-- Reindex a policy along `f : Ctx' → Ctx`. -/
def comap (f : Ctx' → Ctx) : AbortPolicy Ctx → AbortPolicy Ctx'
  | .forbidAbort => .forbidAbort
  | .abortOnlyIf cond => .abortOnlyIf (fun ctx => cond (f ctx))
  | .waiveAbortUnchecked => .waiveAbortUnchecked

@[simp]
theorem allowsAbort_comap (f : Ctx' → Ctx) (p : AbortPolicy Ctx) (ctx : Ctx') :
    (p.comap f).allowsAbort ctx ↔ p.allowsAbort (f ctx) := by
  cases p <;> exact Iff.rfl

end AbortPolicy

section OutcomeClassifiers

variable {Ctx : Type w} {Val : Type u}

/--
Outcome classifier of a policy-parameterized panic contract: a normal return
satisfies `post`, a panic implies `panicCond`, and an abort is accepted only as
far as `policy` allows it from `ctx`.
-/
def PolicyOutcomeOk (policy : AbortPolicy Ctx) (ctx : Ctx)
    (post : Val → Prop) (panicCond : Prop) : Outcome Val → Prop
  | .normal v => post v
  | .panic => panicCond
  | .abort => policy.allowsAbort ctx

/-- Outcome classifier of an unwinding panic contract: aborts are forbidden. -/
def PanicOutcomeOk (post : Val → Prop) (panicCond : Prop) : Outcome Val → Prop
  | .normal v => post v
  | .panic => panicCond
  | .abort => False

/-- Outcome classifier of a panic contract with an explicit abort condition. -/
def PanicAbortOutcomeOk (post : Val → Prop) (panicCond abortCond : Prop) :
    Outcome Val → Prop
  | .normal v => post v
  | .panic => panicCond
  | .abort => abortCond

/--
Exact outcome classifier: the kind of outcome is determined by `panicCond` and
by whether `policy` accepts an abort from `ctx`. A panic requires `panicCond`
and excludes the abort condition, an abort requires the abort condition and
excludes `panicCond`, and a normal return excludes both and satisfies `post`.
-/
def ExactPolicyOutcome (policy : AbortPolicy Ctx) (ctx : Ctx)
    (post : Val → Prop) (panicCond : Prop) : Outcome Val → Prop
  | .normal v => ¬ panicCond ∧ ¬ policy.allowsAbort ctx ∧ post v
  | .panic => panicCond ∧ ¬ policy.allowsAbort ctx
  | .abort => policy.allowsAbort ctx ∧ ¬ panicCond

/--
Exact outcome classifier of an unwinding panic contract: a panic requires
`panicCond`, a normal return excludes it and satisfies `post`, and aborts are
forbidden.
-/
def ExactPanicOutcome (post : Val → Prop) (panicCond : Prop) : Outcome Val → Prop
  | .normal v => ¬ panicCond ∧ post v
  | .panic => panicCond
  | .abort => False

theorem exactPolicyOutcome_forbidAbort_iff (ctx : Ctx) (post : Val → Prop)
    (panicCond : Prop) (out : Outcome Val) :
    ExactPolicyOutcome .forbidAbort ctx post panicCond out ↔
      ExactPanicOutcome post panicCond out := by
  cases out with
  | normal v => exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun ha => ha, h.2⟩⟩
  | panic => exact ⟨fun h => h.1, fun h => ⟨h, fun ha => ha⟩⟩
  | abort => exact ⟨fun h => h.1, fun h => False.elim h⟩

/-- An exactly classified outcome satisfies the unwinding only-if classifier. -/
theorem ExactPanicOutcome.toPanicOutcomeOk {post : Val → Prop} {panicCond : Prop}
    {out : Outcome Val} (h : ExactPanicOutcome post panicCond out) :
    PanicOutcomeOk post panicCond out := by
  cases out with
  | normal v => exact h.2
  | panic => exact h
  | abort => exact h

theorem policyOutcomeOk_forbidAbort_iff (ctx : Ctx) (post : Val → Prop)
    (panicCond : Prop) (out : Outcome Val) :
    PolicyOutcomeOk .forbidAbort ctx post panicCond out ↔
      PanicOutcomeOk post panicCond out := by
  cases out <;> exact Iff.rfl

theorem policyOutcomeOk_abortOnlyIf_iff (cond : Ctx → Prop) (ctx : Ctx)
    (post : Val → Prop) (panicCond : Prop) (out : Outcome Val) :
    PolicyOutcomeOk (.abortOnlyIf cond) ctx post panicCond out ↔
      PanicAbortOutcomeOk post panicCond (cond ctx) out := by
  cases out <;> exact Iff.rfl

/-- Under the unconditional waiver only normal returns and panics are constrained. -/
theorem policyOutcomeOk_waiveAbortUnchecked_iff (ctx : Ctx) (post : Val → Prop)
    (panicCond : Prop) (out : Outcome Val) :
    PolicyOutcomeOk .waiveAbortUnchecked ctx post panicCond out ↔
      (∀ v, out = .normal v → post v) ∧ (out = .panic → panicCond) := by
  cases out with
  | normal v =>
    exact ⟨fun h => ⟨fun v' hv => by cases hv; exact h, fun hv => nomatch hv⟩,
      fun h => h.1 v rfl⟩
  | panic =>
    exact ⟨fun h => ⟨fun _ hv => (nomatch hv), fun _ => h⟩, fun h => h.2 rfl⟩
  | abort =>
    exact ⟨fun _ => ⟨fun _ hv => (nomatch hv), fun hv => (nomatch hv)⟩, fun _ => trivial⟩

/-- `PolicyOutcomeOk` as a three-way case split on the outcome. -/
theorem policyOutcomeOk_iff (policy : AbortPolicy Ctx) (ctx : Ctx)
    (post : Val → Prop) (panicCond : Prop) (out : Outcome Val) :
    PolicyOutcomeOk policy ctx post panicCond out ↔
      (∃ v, out = .normal v ∧ post v) ∨ (out = .panic ∧ panicCond) ∨
        (out = .abort ∧ policy.allowsAbort ctx) := by
  cases out with
  | normal v =>
    refine ⟨fun h => Or.inl ⟨v, rfl, h⟩, ?_⟩
    rintro (⟨v', hv, hp⟩ | ⟨hv, _⟩ | ⟨hv, _⟩)
    · cases hv; exact hp
    · nomatch hv
    · nomatch hv
  | panic =>
    refine ⟨fun h => Or.inr (Or.inl ⟨rfl, h⟩), ?_⟩
    rintro (⟨_, hv, _⟩ | ⟨_, hp⟩ | ⟨hv, _⟩)
    · nomatch hv
    · exact hp
    · nomatch hv
  | abort =>
    refine ⟨fun h => Or.inr (Or.inr ⟨rfl, h⟩), ?_⟩
    rintro (⟨_, hv, _⟩ | ⟨hv, _⟩ | ⟨_, hp⟩)
    · nomatch hv
    · nomatch hv
    · exact hp

/-- `PanicOutcomeOk` as a two-way case split on the outcome. -/
theorem panicOutcomeOk_iff (post : Val → Prop) (panicCond : Prop) (out : Outcome Val) :
    PanicOutcomeOk post panicCond out ↔
      (∃ v, out = .normal v ∧ post v) ∨ (out = .panic ∧ panicCond) := by
  cases out with
  | normal v =>
    refine ⟨fun h => Or.inl ⟨v, rfl, h⟩, ?_⟩
    rintro (⟨v', hv, hp⟩ | ⟨hv, _⟩)
    · cases hv; exact hp
    · nomatch hv
  | panic =>
    refine ⟨fun h => Or.inr ⟨rfl, h⟩, ?_⟩
    rintro (⟨_, hv, _⟩ | ⟨_, hp⟩)
    · nomatch hv
    · exact hp
  | abort =>
    refine ⟨fun h => False.elim h, ?_⟩
    rintro (⟨_, hv, _⟩ | ⟨hv, _⟩)
    · nomatch hv
    · nomatch hv

/-- With an unsatisfiable panic condition only normal returns remain. -/
theorem panicOutcomeOk_false_iff (post : Val → Prop) (out : Outcome Val) :
    PanicOutcomeOk post False out ↔ ∃ v, out = .normal v ∧ post v := by
  rw [panicOutcomeOk_iff]
  exact ⟨fun h => h.elim id (fun h' => False.elim h'.2), Or.inl⟩

/-- `PolicyOutcomeOk` is monotone in `post`, `panicCond`, and the policy. -/
theorem PolicyOutcomeOk.mono {p q : AbortPolicy Ctx} {ctx : Ctx}
    {post post' : Val → Prop} {panicCond panicCond' : Prop} {out : Outcome Val}
    (hPolicy : p ≤ q) (hPost : ∀ v, post v → post' v)
    (hPanic : panicCond → panicCond')
    (h : PolicyOutcomeOk p ctx post panicCond out) :
    PolicyOutcomeOk q ctx post' panicCond' out := by
  cases out with
  | normal v => exact hPost v h
  | panic => exact hPanic h
  | abort => exact hPolicy ctx h

/-- `PanicOutcomeOk` is monotone in `post` and `panicCond`. -/
theorem PanicOutcomeOk.mono {post post' : Val → Prop} {panicCond panicCond' : Prop}
    {out : Outcome Val} (hPost : ∀ v, post v → post' v)
    (hPanic : panicCond → panicCond')
    (h : PanicOutcomeOk post panicCond out) :
    PanicOutcomeOk post' panicCond' out := by
  cases out with
  | normal v => exact hPost v h
  | panic => exact hPanic h
  | abort => exact h

/-- `PanicAbortOutcomeOk` is monotone in `post`, `panicCond`, and `abortCond`. -/
theorem PanicAbortOutcomeOk.mono {post post' : Val → Prop}
    {panicCond panicCond' abortCond abortCond' : Prop}
    {out : Outcome Val} (hPost : ∀ v, post v → post' v)
    (hPanic : panicCond → panicCond') (hAbort : abortCond → abortCond')
    (h : PanicAbortOutcomeOk post panicCond abortCond out) :
    PanicAbortOutcomeOk post' panicCond' abortCond' out := by
  cases out with
  | normal v => exact hPost v h
  | panic => exact hPanic h
  | abort => exact hAbort h

/-- An unwinding panic contract outcome is accepted under every abort policy. -/
theorem PanicOutcomeOk.toPolicy {post : Val → Prop} {panicCond : Prop}
    {out : Outcome Val} (policy : AbortPolicy Ctx) (ctx : Ctx)
    (h : PanicOutcomeOk post panicCond out) :
    PolicyOutcomeOk policy ctx post panicCond out :=
  PolicyOutcomeOk.mono (AbortPolicy.forbidAbort_le policy) (fun _ hv => hv) id
    ((policyOutcomeOk_forbidAbort_iff ctx post panicCond out).2 h)

/-- An exactly classified outcome satisfies the corresponding only-if classifier. -/
theorem ExactPolicyOutcome.toPolicyOutcomeOk {policy : AbortPolicy Ctx} {ctx : Ctx}
    {post : Val → Prop} {panicCond : Prop} {out : Outcome Val}
    (h : ExactPolicyOutcome policy ctx post panicCond out) :
    PolicyOutcomeOk policy ctx post panicCond out := by
  cases out with
  | normal v => exact h.2.2
  | panic => exact h.1
  | abort => exact h.1

/-- An exact classifier with `forbidAbort` never accepts an abort. -/
theorem not_exactPolicyOutcome_forbidAbort_abort (ctx : Ctx) (post : Val → Prop)
    (panicCond : Prop) :
    ¬ ExactPolicyOutcome .forbidAbort ctx post panicCond (.abort : Outcome Val) :=
  fun h => h.1

/--
An exact classifier with the unconditional waiver accepts neither a normal
return nor a panic.
-/
theorem exactPolicyOutcome_waiveAbortUnchecked_iff (ctx : Ctx) (post : Val → Prop)
    (panicCond : Prop) (out : Outcome Val) :
    ExactPolicyOutcome .waiveAbortUnchecked ctx post panicCond out ↔
      out = .abort ∧ ¬ panicCond := by
  cases out with
  | normal v => exact ⟨fun h => False.elim (h.2.1 trivial), fun h => nomatch h.1⟩
  | panic => exact ⟨fun h => False.elim (h.2 trivial), fun h => nomatch h.1⟩
  | abort => exact ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨trivial, h.2⟩⟩

/-- `ExactPolicyOutcome` as a three-way exclusive case split on the outcome. -/
theorem exactPolicyOutcome_iff (policy : AbortPolicy Ctx) (ctx : Ctx)
    (post : Val → Prop) (panicCond : Prop) (out : Outcome Val) :
    ExactPolicyOutcome policy ctx post panicCond out ↔
      (∃ v, out = .normal v ∧ ¬ panicCond ∧ ¬ policy.allowsAbort ctx ∧ post v) ∨
        (out = .panic ∧ panicCond ∧ ¬ policy.allowsAbort ctx) ∨
        (out = .abort ∧ policy.allowsAbort ctx ∧ ¬ panicCond) := by
  cases out with
  | normal v =>
    refine ⟨fun h => Or.inl ⟨v, rfl, h⟩, ?_⟩
    rintro (⟨v', hv, hp⟩ | ⟨hv, _⟩ | ⟨hv, _⟩)
    · cases hv; exact hp
    · nomatch hv
    · nomatch hv
  | panic =>
    refine ⟨fun h => Or.inr (Or.inl ⟨rfl, h⟩), ?_⟩
    rintro (⟨_, hv, _⟩ | ⟨_, hp⟩ | ⟨hv, _⟩)
    · nomatch hv
    · exact hp
    · nomatch hv
  | abort =>
    refine ⟨fun h => Or.inr (Or.inr ⟨rfl, h⟩), ?_⟩
    rintro (⟨_, hv, _⟩ | ⟨hv, _⟩ | ⟨_, hp⟩)
    · nomatch hv
    · nomatch hv
    · exact hp

/-- `ExactPanicOutcome` as a two-way exclusive case split on the outcome. -/
theorem exactPanicOutcome_iff (post : Val → Prop) (panicCond : Prop) (out : Outcome Val) :
    ExactPanicOutcome post panicCond out ↔
      (∃ v, out = .normal v ∧ ¬ panicCond ∧ post v) ∨ (out = .panic ∧ panicCond) := by
  cases out with
  | normal v =>
    refine ⟨fun h => Or.inl ⟨v, rfl, h⟩, ?_⟩
    rintro (⟨v', hv, hp⟩ | ⟨hv, _⟩)
    · cases hv; exact hp
    · nomatch hv
  | panic =>
    refine ⟨fun h => Or.inr ⟨rfl, h⟩, ?_⟩
    rintro (⟨_, hv, _⟩ | ⟨_, hp⟩)
    · nomatch hv
    · exact hp
  | abort =>
    refine ⟨fun h => False.elim h, ?_⟩
    rintro (⟨_, hv, _⟩ | ⟨hv, _⟩)
    · nomatch hv
    · nomatch hv

end OutcomeClassifiers

/-! ## 2. Tree-Level Panic Contracts -/

section TreeContracts

variable {E : Effect.{u}} [FaultEffect E] {R Val : Type u} {Inp : Type w}

/--
Fault freedom stated on requests: no residual reachable from `t` is a `.vis`
node whose request is a fault. For MIR effects the fault requests are exactly
`.fail .ub`, `.fail .unsupported`, and `.fail .outOfFuel`.
-/
def NoFault (t : ITree E R) : Prop :=
  ∀ tr u i k, Reaches t tr u → u.observe = .vis i k → ¬ FaultEffect.isFault i

/-- `TreeSafe` is fault freedom on every reachable request. -/
theorem treeSafe_iff_noFault (t : ITree E R) : TreeSafe t ↔ NoFault t := by
  constructor
  · intro hs tr u i k hr hobs hf
    exact hs tr u hr ⟨u, i, k, .refl u, hobs, hf⟩
  · rintro hn tr u hr ⟨u', i, k, htau, hobs, hf⟩
    exact hn (tr ++ []) u' i k (reaches_trans hr (Reaches.of_tauStar htau (.refl u')))
      hobs hf

/--
Policy-parameterized only-if panic contract. For every input `x` satisfying
`pre`, the tree `tree x` is fault-free on every reachable branch (the returning,
the panicking, and the diverging ones), every normal return satisfies `post x`,
every panic implies `panicCond x`, and every abort is accepted by `policy`.
-/
def PanicsWithPolicyOnlyIf (tree : Inp → ITree E (Outcome Val)) (pre : Inp → Prop)
    (post : Inp → Val → Prop) (panicCond : Inp → Prop) (policy : AbortPolicy Inp) :
    Prop :=
  ∀ x, pre x →
    TreeSafe (tree x) ∧
      ∀ tr out, ReachesRet (tree x) tr out →
        PolicyOutcomeOk policy x (post x) (panicCond x) out

/--
Only-if panic contract (`panics_only_if`). For every input `x` satisfying
`pre`, the tree `tree x` is fault-free on every reachable branch, no execution
aborts, every normal return satisfies `post x`, and every panic implies
`panicCond x`.

Reference (The Rust Reference, "Behavior considered undefined"):
<https://doc.rust-lang.org/1.98.0/reference/behavior-considered-undefined.html>

> "Rust code is incorrect if it exhibits any of the behaviors in the following
> list. This includes code within unsafe blocks and unsafe functions."
-/
def PanicsOnlyIf (tree : Inp → ITree E (Outcome Val)) (pre : Inp → Prop)
    (post : Inp → Val → Prop) (panicCond : Inp → Prop) : Prop :=
  ∀ x, pre x →
    TreeSafe (tree x) ∧
      ∀ tr out, ReachesRet (tree x) tr out →
        PanicOutcomeOk (post x) (panicCond x) out

/--
Only-if panic contract with an explicit abort condition (`-C panic=abort`,
`UnwindAction.terminate`): as `PanicsOnlyIf`, except that an execution may abort
when `abortCond x`.
-/
def PanicsOrAbortsOnlyIf (tree : Inp → ITree E (Outcome Val)) (pre : Inp → Prop)
    (post : Inp → Val → Prop) (panicCond abortCond : Inp → Prop) : Prop :=
  ∀ x, pre x →
    TreeSafe (tree x) ∧
      ∀ tr out, ReachesRet (tree x) tr out →
        PanicAbortOutcomeOk (post x) (panicCond x) (abortCond x) out

/--
Panic trigger (`panics_if`): every input satisfying `pre` and `panicCond` has an
execution that reaches `.panic`. The witness is a completed trace, so a tree
that merely never diverges silently (a reactive loop of visible requests) does
not satisfy it.
-/
def PanicsIf (tree : Inp → ITree E (Outcome Val)) (pre panicCond : Inp → Prop) :
    Prop :=
  ∀ x, pre x → panicCond x → ∃ tr, ReachesRet (tree x) tr .panic

/--
Abort trigger: every input satisfying `pre` and `abortCond` has an execution
that reaches `.abort`.
-/
def AbortsIf (tree : Inp → ITree E (Outcome Val)) (pre abortCond : Inp → Prop) :
    Prop :=
  ∀ x, pre x → abortCond x → ∃ tr, ReachesRet (tree x) tr .abort

/--
Failure trigger independent of the panic strategy: every input satisfying `pre`
and `failCond` has an execution that reaches `.panic` or `.abort`.
-/
def FailsIf (tree : Inp → ITree E (Outcome Val)) (pre failCond : Inp → Prop) :
    Prop :=
  ∀ x, pre x → failCond x →
    ∃ tr, ReachesRet (tree x) tr .panic ∨ ReachesRet (tree x) tr .abort

/--
Return trigger: every input satisfying `pre` and `retCond` has an execution
that returns normally.
-/
def ReturnsIf (tree : Inp → ITree E (Outcome Val)) (pre retCond : Inp → Prop) :
    Prop :=
  ∀ x, pre x → retCond x → ∃ tr v, ReachesRet (tree x) tr (.normal v)

/-- `PanicsOnlyIf` with an unsatisfiable panic condition. -/
def NeverPanics (tree : Inp → ITree E (Outcome Val)) (pre : Inp → Prop)
    (post : Inp → Val → Prop) : Prop :=
  PanicsOnlyIf tree pre post (fun _ => False)

/-- Exact panic contract: `PanicsOnlyIf` together with `PanicsIf`. -/
def ExactPanicContract (tree : Inp → ITree E (Outcome Val)) (pre : Inp → Prop)
    (post : Inp → Val → Prop) (panicCond : Inp → Prop) : Prop :=
  PanicsOnlyIf tree pre post panicCond ∧ PanicsIf tree pre panicCond

/-- Exact panic-or-abort contract: `PanicsOrAbortsOnlyIf` with both triggers. -/
def ExactPanicAbortContract (tree : Inp → ITree E (Outcome Val)) (pre : Inp → Prop)
    (post : Inp → Val → Prop) (panicCond abortCond : Inp → Prop) : Prop :=
  PanicsOrAbortsOnlyIf tree pre post panicCond abortCond ∧
    PanicsIf tree pre panicCond ∧ AbortsIf tree pre abortCond

/--
Exact policy contract: `PanicsWithPolicyOnlyIf` together with the panic trigger
and the abort trigger of `policy`. With `waiveAbortUnchecked` the abort trigger
is unconditional, so every input satisfying `pre` must be able to abort.
-/
def ExactPolicyPanicContract (tree : Inp → ITree E (Outcome Val)) (pre : Inp → Prop)
    (post : Inp → Val → Prop) (panicCond : Inp → Prop) (policy : AbortPolicy Inp) :
    Prop :=
  PanicsWithPolicyOnlyIf tree pre post panicCond policy ∧
    PanicsIf tree pre panicCond ∧ AbortsIf tree pre policy.allowsAbort

/--
Termination on `pre`: every reachable residual stabilizes after finitely many
silent steps and no reachable residual diverges silently.
-/
def TerminatesOn (tree : Inp → ITree E (Outcome Val)) (pre : Inp → Prop) : Prop :=
  ∀ x, pre x → Productive (tree x) ∧ ¬ MayDiverge (tree x)

/--
Total exact panic contract: an `ExactPanicContract` whose executions terminate,
return normally on every input outside `panicCond`, and never return normally on
an input inside `panicCond`.
-/
structure TotalExactPanicContract (tree : Inp → ITree E (Outcome Val))
    (pre : Inp → Prop) (post : Inp → Val → Prop) (panicCond : Inp → Prop) :
    Prop where
  /-- The only-if contract and the panic trigger. -/
  exact : ExactPanicContract tree pre post panicCond
  /-- Executions on `pre` terminate. -/
  terminates : TerminatesOn tree pre
  /-- Inputs outside `panicCond` return normally. -/
  returnsIf : ReturnsIf tree pre (fun x => ¬ panicCond x)
  /-- Inputs inside `panicCond` never return normally. -/
  noReturnIfPanics :
    ∀ x, pre x → panicCond x → ∀ tr v, ¬ ReachesRet (tree x) tr (.normal v)

/--
Total exact policy contract: an `ExactPolicyPanicContract` whose executions
terminate, return normally on every input outside both the panic and the abort
condition, and whose every outcome is classified by `ExactPolicyOutcome`.
-/
structure TotalExactPolicyPanicContract (tree : Inp → ITree E (Outcome Val))
    (pre : Inp → Prop) (post : Inp → Val → Prop) (panicCond : Inp → Prop)
    (policy : AbortPolicy Inp) : Prop where
  /-- The only-if contract, the panic trigger, and the abort trigger. -/
  exact : ExactPolicyPanicContract tree pre post panicCond policy
  /-- Executions on `pre` terminate. -/
  terminates : TerminatesOn tree pre
  /-- Inputs outside both conditions return normally. -/
  returnsIf : ReturnsIf tree pre (fun x => ¬ panicCond x ∧ ¬ policy.allowsAbort x)
  /-- Every outcome has the kind its conditions determine. -/
  exclusive :
    ∀ x, pre x → ∀ tr out, ReachesRet (tree x) tr out →
      ExactPolicyOutcome policy x (post x) (panicCond x) out

variable {tree : Inp → ITree E (Outcome Val)} {pre : Inp → Prop}
  {post : Inp → Val → Prop} {panicCond abortCond : Inp → Prop}
  {policy : AbortPolicy Inp}

/-! ### Specialization of the policy family -/

/-- `PanicsWithPolicyOnlyIf` with `forbidAbort` is `PanicsOnlyIf`. -/
theorem panicsWithPolicyOnlyIf_forbidAbort_iff :
    PanicsWithPolicyOnlyIf tree pre post panicCond .forbidAbort ↔
      PanicsOnlyIf tree pre post panicCond := by
  constructor
  · intro h x hx
    exact ⟨(h x hx).1, fun tr out hr =>
      (policyOutcomeOk_forbidAbort_iff x (post x) (panicCond x) out).1 ((h x hx).2 tr out hr)⟩
  · intro h x hx
    exact ⟨(h x hx).1, fun tr out hr =>
      (policyOutcomeOk_forbidAbort_iff x (post x) (panicCond x) out).2 ((h x hx).2 tr out hr)⟩

/-- `PanicsWithPolicyOnlyIf` with `abortOnlyIf abortCond` is `PanicsOrAbortsOnlyIf`. -/
theorem panicsWithPolicyOnlyIf_abortOnlyIf_iff :
    PanicsWithPolicyOnlyIf tree pre post panicCond (.abortOnlyIf abortCond) ↔
      PanicsOrAbortsOnlyIf tree pre post panicCond abortCond := by
  constructor
  · intro h x hx
    exact ⟨(h x hx).1, fun tr out hr =>
      (policyOutcomeOk_abortOnlyIf_iff abortCond x (post x) (panicCond x) out).1
        ((h x hx).2 tr out hr)⟩
  · intro h x hx
    exact ⟨(h x hx).1, fun tr out hr =>
      (policyOutcomeOk_abortOnlyIf_iff abortCond x (post x) (panicCond x) out).2
        ((h x hx).2 tr out hr)⟩

/-- The abort trigger of `forbidAbort` holds of every tree family. -/
theorem abortsIf_forbidAbort (tree : Inp → ITree E (Outcome Val)) (pre : Inp → Prop) :
    AbortsIf tree pre (AbortPolicy.forbidAbort : AbortPolicy Inp).allowsAbort :=
  fun _ _ h => False.elim h

/-- `ExactPolicyPanicContract` with `forbidAbort` is `ExactPanicContract`. -/
theorem exactPolicyPanicContract_forbidAbort_iff :
    ExactPolicyPanicContract tree pre post panicCond .forbidAbort ↔
      ExactPanicContract tree pre post panicCond :=
  ⟨fun h => ⟨panicsWithPolicyOnlyIf_forbidAbort_iff.1 h.1, h.2.1⟩,
   fun h => ⟨panicsWithPolicyOnlyIf_forbidAbort_iff.2 h.1, h.2, abortsIf_forbidAbort tree pre⟩⟩

/-- `ExactPolicyPanicContract` with `abortOnlyIf abortCond` is `ExactPanicAbortContract`. -/
theorem exactPolicyPanicContract_abortOnlyIf_iff :
    ExactPolicyPanicContract tree pre post panicCond (.abortOnlyIf abortCond) ↔
      ExactPanicAbortContract tree pre post panicCond abortCond :=
  ⟨fun h => ⟨panicsWithPolicyOnlyIf_abortOnlyIf_iff.1 h.1, h.2.1, h.2.2⟩,
   fun h => ⟨panicsWithPolicyOnlyIf_abortOnlyIf_iff.2 h.1, h.2.1, h.2.2⟩⟩

/-! ### Monotonicity -/

/--
`PanicsWithPolicyOnlyIf` is antitone in `pre` and monotone in `post`,
`panicCond`, and the policy.
-/
theorem PanicsWithPolicyOnlyIf.mono {pre' : Inp → Prop} {post' : Inp → Val → Prop}
    {panicCond' : Inp → Prop} {policy' : AbortPolicy Inp}
    (hPre : ∀ x, pre' x → pre x)
    (hPost : ∀ x v, pre' x → post x v → post' x v)
    (hPanic : ∀ x, pre' x → panicCond x → panicCond' x)
    (hPolicy : policy ≤ policy')
    (h : PanicsWithPolicyOnlyIf tree pre post panicCond policy) :
    PanicsWithPolicyOnlyIf tree pre' post' panicCond' policy' :=
  fun x hx =>
    ⟨(h x (hPre x hx)).1, fun tr out hr =>
      PolicyOutcomeOk.mono hPolicy (fun v => hPost x v hx) (hPanic x hx)
        ((h x (hPre x hx)).2 tr out hr)⟩

/-- `PanicsOnlyIf` is antitone in `pre` and monotone in `post` and `panicCond`. -/
theorem PanicsOnlyIf.mono {pre' : Inp → Prop} {post' : Inp → Val → Prop}
    {panicCond' : Inp → Prop}
    (hPre : ∀ x, pre' x → pre x)
    (hPost : ∀ x v, pre' x → post x v → post' x v)
    (hPanic : ∀ x, pre' x → panicCond x → panicCond' x)
    (h : PanicsOnlyIf tree pre post panicCond) :
    PanicsOnlyIf tree pre' post' panicCond' :=
  fun x hx =>
    ⟨(h x (hPre x hx)).1, fun tr out hr =>
      PanicOutcomeOk.mono (fun v => hPost x v hx) (hPanic x hx)
        ((h x (hPre x hx)).2 tr out hr)⟩

/-- An unwinding only-if contract holds under every abort policy. -/
theorem PanicsOnlyIf.toPolicy (policy : AbortPolicy Inp)
    (h : PanicsOnlyIf tree pre post panicCond) :
    PanicsWithPolicyOnlyIf tree pre post panicCond policy :=
  PanicsWithPolicyOnlyIf.mono (fun _ hx => hx) (fun _ _ _ hv => hv) (fun _ _ hp => hp)
    (AbortPolicy.forbidAbort_le policy) (panicsWithPolicyOnlyIf_forbidAbort_iff.2 h)

/-- `PanicsIf` is antitone in both `pre` and `panicCond`. -/
theorem PanicsIf.mono {pre' panicCond' : Inp → Prop}
    (hPre : ∀ x, pre' x → pre x)
    (hPanic : ∀ x, pre' x → panicCond' x → panicCond x)
    (h : PanicsIf tree pre panicCond) :
    PanicsIf tree pre' panicCond' :=
  fun x hx hp => h x (hPre x hx) (hPanic x hx hp)

/-- `AbortsIf` is antitone in both `pre` and `abortCond`. -/
theorem AbortsIf.mono {pre' abortCond' : Inp → Prop}
    (hPre : ∀ x, pre' x → pre x)
    (hAbort : ∀ x, pre' x → abortCond' x → abortCond x)
    (h : AbortsIf tree pre abortCond) :
    AbortsIf tree pre' abortCond' :=
  fun x hx hp => h x (hPre x hx) (hAbort x hx hp)

/-! ### Consequences of the only-if contracts -/

theorem PanicsWithPolicyOnlyIf.treeSafe {x : Inp}
    (h : PanicsWithPolicyOnlyIf tree pre post panicCond policy) (hx : pre x) :
    TreeSafe (tree x) :=
  (h x hx).1

/-- No reachable request of a contracted tree is a fault. -/
theorem PanicsWithPolicyOnlyIf.noFault {x : Inp}
    (h : PanicsWithPolicyOnlyIf tree pre post panicCond policy) (hx : pre x) :
    NoFault (tree x) :=
  (treeSafe_iff_noFault (tree x)).1 (h x hx).1

theorem PanicsWithPolicyOnlyIf.post_of_returns {x : Inp} {tr : List (Event E)} {v : Val}
    (h : PanicsWithPolicyOnlyIf tree pre post panicCond policy) (hx : pre x)
    (hr : ReachesRet (tree x) tr (.normal v)) : post x v :=
  (h x hx).2 tr _ hr

theorem PanicsWithPolicyOnlyIf.panicCond_of_panics {x : Inp} {tr : List (Event E)}
    (h : PanicsWithPolicyOnlyIf tree pre post panicCond policy) (hx : pre x)
    (hr : ReachesRet (tree x) tr .panic) : panicCond x :=
  (h x hx).2 tr _ hr

theorem PanicsWithPolicyOnlyIf.allowsAbort_of_aborts {x : Inp} {tr : List (Event E)}
    (h : PanicsWithPolicyOnlyIf tree pre post panicCond policy) (hx : pre x)
    (hr : ReachesRet (tree x) tr .abort) : policy.allowsAbort x :=
  (h x hx).2 tr _ hr

theorem PanicsOnlyIf.treeSafe {x : Inp}
    (h : PanicsOnlyIf tree pre post panicCond) (hx : pre x) : TreeSafe (tree x) :=
  (h x hx).1

/-- No reachable request of a contracted tree is a fault. -/
theorem PanicsOnlyIf.noFault {x : Inp}
    (h : PanicsOnlyIf tree pre post panicCond) (hx : pre x) : NoFault (tree x) :=
  (treeSafe_iff_noFault (tree x)).1 (h x hx).1

theorem PanicsOnlyIf.post_of_returns {x : Inp} {tr : List (Event E)} {v : Val}
    (h : PanicsOnlyIf tree pre post panicCond) (hx : pre x)
    (hr : ReachesRet (tree x) tr (.normal v)) : post x v :=
  (h x hx).2 tr _ hr

theorem PanicsOnlyIf.panicCond_of_panics {x : Inp} {tr : List (Event E)}
    (h : PanicsOnlyIf tree pre post panicCond) (hx : pre x)
    (hr : ReachesRet (tree x) tr .panic) : panicCond x :=
  (h x hx).2 tr _ hr

/-- An unwinding only-if contract makes `.abort` unreachable. -/
theorem PanicsOnlyIf.not_reaches_abort {x : Inp} {tr : List (Event E)}
    (h : PanicsOnlyIf tree pre post panicCond) (hx : pre x) :
    ¬ ReachesRet (tree x) tr .abort :=
  fun hr => (h x hx).2 tr _ hr

/-! ### `NeverPanics` -/

/-- `NeverPanics` says that every completed execution returns normally and satisfies `post`. -/
theorem neverPanics_iff :
    NeverPanics tree pre post ↔
      ∀ x, pre x →
        TreeSafe (tree x) ∧
          ∀ tr out, ReachesRet (tree x) tr out → ∃ v, out = .normal v ∧ post x v := by
  constructor
  · intro h x hx
    exact ⟨(h x hx).1, fun tr out hr =>
      (panicOutcomeOk_false_iff (post x) out).1 ((h x hx).2 tr out hr)⟩
  · intro h x hx
    exact ⟨(h x hx).1, fun tr out hr =>
      (panicOutcomeOk_false_iff (post x) out).2 ((h x hx).2 tr out hr)⟩

/-- `NeverPanics` implies `PanicsOnlyIf` for every panic condition. -/
theorem NeverPanics.toPanicsOnlyIf (panicCond : Inp → Prop)
    (h : NeverPanics tree pre post) : PanicsOnlyIf tree pre post panicCond :=
  PanicsOnlyIf.mono (fun _ hx => hx) (fun _ _ _ hv => hv) (fun _ _ hp => False.elim hp) h

theorem NeverPanics.not_reaches_panic {x : Inp} {tr : List (Event E)}
    (h : NeverPanics tree pre post) (hx : pre x) :
    ¬ ReachesRet (tree x) tr .panic :=
  fun hr => (h x hx).2 tr _ hr

/-- When `panicCond` is unsatisfiable on `pre`, `PanicsOnlyIf` is `NeverPanics`. -/
theorem panicsOnlyIf_iff_neverPanics_of_not_panicCond
    (hNo : ∀ x, pre x → ¬ panicCond x) :
    PanicsOnlyIf tree pre post panicCond ↔ NeverPanics tree pre post :=
  ⟨PanicsOnlyIf.mono (fun _ hx => hx) (fun _ _ _ hv => hv) (fun x hx hp => hNo x hx hp),
   NeverPanics.toPanicsOnlyIf panicCond⟩

/-! ### Triggers -/

theorem PanicsIf.toFailsIf (h : PanicsIf tree pre panicCond) : FailsIf tree pre panicCond :=
  fun x hx hp => (h x hx hp).elim fun tr hr => ⟨tr, Or.inl hr⟩

theorem AbortsIf.toFailsIf (h : AbortsIf tree pre abortCond) : FailsIf tree pre abortCond :=
  fun x hx hp => (h x hx hp).elim fun tr hr => ⟨tr, Or.inr hr⟩

/-- A panic trigger and an abort trigger give a failure trigger for the union of the conditions. -/
theorem FailsIf.of_panicsIf_abortsIf (hp : PanicsIf tree pre panicCond)
    (ha : AbortsIf tree pre abortCond) :
    FailsIf tree pre (fun x => panicCond x ∨ abortCond x) :=
  fun x hx hc => hc.elim (hp.toFailsIf x hx) (ha.toFailsIf x hx)

/-- Under an unwinding only-if contract every failure is a panic. -/
theorem FailsIf.toPanicsIf {failCond : Inp → Prop}
    (hOnly : PanicsOnlyIf tree pre post panicCond) (h : FailsIf tree pre failCond) :
    PanicsIf tree pre failCond :=
  fun x hx hf => (h x hx hf).elim fun tr hr =>
    hr.elim (fun hp => ⟨tr, hp⟩) (fun ha => False.elim (hOnly.not_reaches_abort hx ha))

/-- A tree with no completed execution refutes every panic trigger that fires on it. -/
theorem not_panicsIf_of_no_reachesRet {x : Inp} (hx : pre x) (hp : panicCond x)
    (hNo : ∀ tr out, ¬ ReachesRet (tree x) tr out) :
    ¬ PanicsIf tree pre panicCond :=
  fun h => (h x hx hp).elim fun tr hr => hNo tr _ hr

/-- A panic trigger that fires on some input contradicts `NeverPanics`. -/
theorem not_panicsIf_of_neverPanics {x : Inp} (hx : pre x) (hp : panicCond x)
    (hNever : NeverPanics tree pre post) :
    ¬ PanicsIf tree pre panicCond :=
  fun h => (h x hx hp).elim fun _ hr => hNever.not_reaches_panic hx hr

/-! ### Reactive self-loops -/

section ReactiveLoop

variable {S : Type u} {step : S → ITreeF E R S} {st : S} {i : E.I}

omit [FaultEffect E] in
private theorem observe_cofix_selfLoop (hStep : step st = .vis i (fun _ => st)) :
    (ITree.cofix step st).observe = .vis i (fun _ => ITree.cofix step st) := by
  rw [ITree.observe_cofix, hStep]
  rfl

/--
A coalgebra state whose step is a visible request that returns to the same state
unfolds to a reactive loop: every residual reachable from it is the loop itself.
-/
theorem reaches_cofix_selfLoop (hStep : step st = .vis i (fun _ => st))
    {tr : List (Event E)} {u : ITree E R} (h : Reaches (ITree.cofix step st) tr u) :
    u = ITree.cofix step st := by
  generalize hT : ITree.cofix step st = t at h
  induction h with
  | refl => rfl
  | tau hTau _ _ =>
    rw [← hT, observe_cofix_selfLoop hStep] at hTau
    nomatch hTau
  | vis hVis _ o _ ih =>
    rw [← hT, observe_cofix_selfLoop hStep] at hVis
    injection hVis with hi hk
    subst hi
    have hk' := eq_of_heq hk
    subst hk'
    exact (ih rfl).trans hT

/-- A reactive self-loop is productive: it never takes a silent step. -/
theorem productive_cofix_selfLoop (hStep : step st = .vis i (fun _ => st)) :
    Productive (ITree.cofix step st) := by
  intro tr u hr
  rw [reaches_cofix_selfLoop hStep hr]
  refine ⟨_, .refl _, fun w hw => ?_⟩
  rw [observe_cofix_selfLoop hStep] at hw
  nomatch hw

/-- A reactive self-loop never diverges silently. -/
theorem not_mayDiverge_cofix_selfLoop (hStep : step st = .vis i (fun _ => st)) :
    ¬ MayDiverge (ITree.cofix step st) :=
  productive_not_mayDiverge (productive_cofix_selfLoop hStep)

/-- A reactive self-loop has no completed execution. -/
theorem not_reachesRet_cofix_selfLoop (hStep : step st = .vis i (fun _ => st))
    (tr : List (Event E)) (r : R) : ¬ ReachesRet (ITree.cofix step st) tr r := by
  rintro ⟨u, hr, hu⟩
  rw [reaches_cofix_selfLoop hStep hr, observe_cofix_selfLoop hStep] at hu
  nomatch hu

end ReactiveLoop

/--
Productivity and absence of silent divergence do not imply a panic trigger: a
tree family that is a reactive self-loop on some input satisfying `pre` and
`panicCond` is productive and never diverges there, yet refutes `PanicsIf`. This
is why the triggers ask for a completed trace.
-/
theorem not_panicsIf_of_selfLoop {S : Type u} {step : S → ITreeF E (Outcome Val) S}
    {st : S} {i : E.I} {x : Inp}
    (hTree : tree x = ITree.cofix step st) (hStep : step st = .vis i (fun _ => st))
    (hx : pre x) (hp : panicCond x) :
    Productive (tree x) ∧ ¬ MayDiverge (tree x) ∧ ¬ PanicsIf tree pre panicCond :=
  ⟨hTree ▸ productive_cofix_selfLoop hStep, hTree ▸ not_mayDiverge_cofix_selfLoop hStep,
    not_panicsIf_of_no_reachesRet hx hp fun tr out hr =>
      not_reachesRet_cofix_selfLoop hStep tr out (hTree ▸ hr)⟩

/-! ### Exact contracts -/

/-- Under an exact contract, `panicCond` holds exactly on the inputs that can panic. -/
theorem ExactPanicContract.panics_iff {x : Inp}
    (h : ExactPanicContract tree pre post panicCond) (hx : pre x) :
    panicCond x ↔ ∃ tr, ReachesRet (tree x) tr .panic :=
  ⟨h.2 x hx, fun ⟨_, hr⟩ => h.1.panicCond_of_panics hx hr⟩

/-- An exact contract with an unsatisfiable panic condition is `NeverPanics`. -/
theorem exactPanicContract_false_iff :
    ExactPanicContract tree pre post (fun _ => False) ↔ NeverPanics tree pre post :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ hp => False.elim hp⟩⟩

theorem ExactPanicAbortContract.panics_iff {x : Inp}
    (h : ExactPanicAbortContract tree pre post panicCond abortCond) (hx : pre x) :
    panicCond x ↔ ∃ tr, ReachesRet (tree x) tr .panic :=
  ⟨h.2.1 x hx, fun ⟨tr, hr⟩ => (h.1 x hx).2 tr _ hr⟩

theorem ExactPanicAbortContract.aborts_iff {x : Inp}
    (h : ExactPanicAbortContract tree pre post panicCond abortCond) (hx : pre x) :
    abortCond x ↔ ∃ tr, ReachesRet (tree x) tr .abort :=
  ⟨h.2.2 x hx, fun ⟨tr, hr⟩ => (h.1 x hx).2 tr _ hr⟩

theorem ExactPolicyPanicContract.panics_iff {x : Inp}
    (h : ExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x) :
    panicCond x ↔ ∃ tr, ReachesRet (tree x) tr .panic :=
  ⟨h.2.1 x hx, fun ⟨_, hr⟩ => h.1.panicCond_of_panics hx hr⟩

theorem ExactPolicyPanicContract.aborts_iff {x : Inp}
    (h : ExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x) :
    policy.allowsAbort x ↔ ∃ tr, ReachesRet (tree x) tr .abort :=
  ⟨h.2.2 x hx, fun ⟨_, hr⟩ => h.1.allowsAbort_of_aborts hx hr⟩

/-! ### Outcome determinism and mutual exclusion of the conditions -/

/-- All completed executions of `t` return the same value. -/
def DeterministicRet (t : ITree E R) : Prop :=
  ∀ tr₁ tr₂ r₁ r₂, ReachesRet t tr₁ r₁ → ReachesRet t tr₂ r₂ → r₁ = r₂

/--
On a tree with deterministic outcomes, an exact panic-or-abort contract makes
`panicCond` and `abortCond` mutually exclusive on `pre`.
-/
theorem ExactPanicAbortContract.conds_disjoint_of_deterministic {x : Inp}
    (h : ExactPanicAbortContract tree pre post panicCond abortCond) (hx : pre x)
    (hDet : DeterministicRet (tree x)) :
    ¬ (panicCond x ∧ abortCond x) := by
  rintro ⟨hp, ha⟩
  obtain ⟨tr₁, hr₁⟩ := h.2.1 x hx hp
  obtain ⟨tr₂, hr₂⟩ := h.2.2 x hx ha
  exact nomatch hDet tr₁ tr₂ _ _ hr₁ hr₂

/--
On a tree with deterministic outcomes, an exact policy contract makes
`panicCond` and the abort condition of the policy mutually exclusive on `pre`.
-/
theorem ExactPolicyPanicContract.conds_disjoint_of_deterministic {x : Inp}
    (h : ExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x)
    (hDet : DeterministicRet (tree x)) :
    ¬ (panicCond x ∧ policy.allowsAbort x) := by
  rintro ⟨hp, ha⟩
  obtain ⟨tr₁, hr₁⟩ := h.2.1 x hx hp
  obtain ⟨tr₂, hr₂⟩ := h.2.2 x hx ha
  exact nomatch hDet tr₁ tr₂ _ _ hr₁ hr₂

/--
The unconditional waiver is incompatible with normal returns in an exact
contract: on a tree with deterministic outcomes, an exact policy contract with
`waiveAbortUnchecked` has no normally returning execution on `pre`.
-/
theorem ExactPolicyPanicContract.not_returns_of_waiveAbortUnchecked {x : Inp}
    {tr : List (Event E)} {v : Val}
    (h : ExactPolicyPanicContract tree pre post panicCond .waiveAbortUnchecked)
    (hx : pre x) (hDet : DeterministicRet (tree x)) :
    ¬ ReachesRet (tree x) tr (.normal v) := by
  intro hr
  obtain ⟨tr₂, hr₂⟩ := h.2.2 x hx trivial
  exact nomatch hDet tr tr₂ _ _ hr hr₂

/--
On a tree with deterministic outcomes, an exact policy contract with
`waiveAbortUnchecked` forces `panicCond` to be unsatisfiable on `pre`.
-/
theorem ExactPolicyPanicContract.not_panicCond_of_waiveAbortUnchecked {x : Inp}
    (h : ExactPolicyPanicContract tree pre post panicCond .waiveAbortUnchecked)
    (hx : pre x) (hDet : DeterministicRet (tree x)) :
    ¬ panicCond x :=
  fun hp => h.conds_disjoint_of_deterministic hx hDet ⟨hp, trivial⟩

/-- On a tree with deterministic outcomes, an input inside `panicCond` never returns normally. -/
theorem ExactPanicContract.not_returns_of_panicCond {x : Inp} {tr : List (Event E)}
    {v : Val} (h : ExactPanicContract tree pre post panicCond) (hx : pre x)
    (hp : panicCond x) (hDet : DeterministicRet (tree x)) :
    ¬ ReachesRet (tree x) tr (.normal v) := by
  intro hr
  obtain ⟨tr₂, hr₂⟩ := h.2 x hx hp
  exact nomatch hDet tr tr₂ _ _ hr hr₂

/--
An exact contract on trees with deterministic outcomes is total once its
executions terminate and inputs outside `panicCond` return.
-/
theorem TotalExactPanicContract.of_deterministic
    (h : ExactPanicContract tree pre post panicCond)
    (hTerm : TerminatesOn tree pre)
    (hRet : ReturnsIf tree pre (fun x => ¬ panicCond x))
    (hDet : ∀ x, pre x → DeterministicRet (tree x)) :
    TotalExactPanicContract tree pre post panicCond :=
  ⟨h, hTerm, hRet, fun x hx hp _ _ => h.not_returns_of_panicCond hx hp (hDet x hx)⟩

/-! ### Total exact contracts -/

/-- Under a total exact contract, `panicCond` holds exactly on the inputs that can panic. -/
theorem TotalExactPanicContract.panics_iff {x : Inp}
    (h : TotalExactPanicContract tree pre post panicCond) (hx : pre x) :
    panicCond x ↔ ∃ tr, ReachesRet (tree x) tr .panic :=
  h.exact.panics_iff hx

/--
Under a total exact contract, `panicCond` fails exactly on the inputs that can
return normally, and every such return satisfies `post`.
-/
theorem TotalExactPanicContract.returns_iff {x : Inp}
    (h : TotalExactPanicContract tree pre post panicCond) (hx : pre x) :
    ¬ panicCond x ↔ ∃ tr v, ReachesRet (tree x) tr (.normal v) ∧ post x v := by
  constructor
  · intro hnp
    obtain ⟨tr, v, hr⟩ := h.returnsIf x hx hnp
    exact ⟨tr, v, hr, h.exact.1.post_of_returns hx hr⟩
  · rintro ⟨tr, v, hr, _⟩ hp
    exact h.noReturnIfPanics x hx hp tr v hr

/-- Under a total exact contract every completed execution has the kind `panicCond` determines. -/
theorem TotalExactPanicContract.outcome_eq {x : Inp} {tr : List (Event E)}
    {out : Outcome Val}
    (h : TotalExactPanicContract tree pre post panicCond) (hx : pre x)
    (hr : ReachesRet (tree x) tr out) :
    (panicCond x ∧ out = .panic) ∨ (¬ panicCond x ∧ ∃ v, out = .normal v ∧ post x v) := by
  cases out with
  | normal v =>
    exact Or.inr ⟨fun hp => h.noReturnIfPanics x hx hp tr v hr, v, rfl,
      h.exact.1.post_of_returns hx hr⟩
  | panic => exact Or.inl ⟨h.exact.1.panicCond_of_panics hx hr, rfl⟩
  | abort => exact False.elim (h.exact.1.not_reaches_abort hx hr)

/-- The total exact policy contract with `forbidAbort` is the total exact panic contract. -/
theorem totalExactPolicyPanicContract_forbidAbort_iff :
    TotalExactPolicyPanicContract tree pre post panicCond .forbidAbort ↔
      TotalExactPanicContract tree pre post panicCond := by
  constructor
  · intro h
    refine ⟨exactPolicyPanicContract_forbidAbort_iff.1 h.exact, h.terminates,
      fun x hx hnp => h.returnsIf x hx ⟨hnp, fun ha => ha⟩, fun x hx hp tr v hr => ?_⟩
    exact (h.exclusive x hx tr _ hr).1 hp
  · intro h
    refine ⟨exactPolicyPanicContract_forbidAbort_iff.2 h.exact, h.terminates,
      fun x hx hc => h.returnsIf x hx hc.1, fun x hx tr out hr => ?_⟩
    cases out with
    | normal v =>
      exact ⟨fun hp => h.noReturnIfPanics x hx hp tr v hr, fun ha => ha,
        h.exact.1.post_of_returns hx hr⟩
    | panic => exact ⟨h.exact.1.panicCond_of_panics hx hr, fun ha => ha⟩
    | abort => exact False.elim (h.exact.1.not_reaches_abort hx hr)

theorem TotalExactPolicyPanicContract.panics_iff {x : Inp}
    (h : TotalExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x) :
    panicCond x ↔ ∃ tr, ReachesRet (tree x) tr .panic :=
  h.exact.panics_iff hx

theorem TotalExactPolicyPanicContract.aborts_iff {x : Inp}
    (h : TotalExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x) :
    policy.allowsAbort x ↔ ∃ tr, ReachesRet (tree x) tr .abort :=
  h.exact.aborts_iff hx

/--
Under a total exact policy contract, the inputs outside both conditions are
exactly the inputs that can return normally, and every such return satisfies
`post`.
-/
theorem TotalExactPolicyPanicContract.returns_iff {x : Inp}
    (h : TotalExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x) :
    (¬ panicCond x ∧ ¬ policy.allowsAbort x) ↔
      ∃ tr v, ReachesRet (tree x) tr (.normal v) ∧ post x v := by
  constructor
  · intro hc
    obtain ⟨tr, v, hr⟩ := h.returnsIf x hx hc
    exact ⟨tr, v, hr, h.exact.1.post_of_returns hx hr⟩
  · rintro ⟨tr, v, hr, _⟩
    exact ⟨(h.exclusive x hx tr _ hr).1, (h.exclusive x hx tr _ hr).2.1⟩

/--
A total exact policy contract makes `panicCond` and the abort condition of the
policy mutually exclusive on `pre`, without any determinism assumption.
-/
theorem TotalExactPolicyPanicContract.conds_disjoint {x : Inp}
    (h : TotalExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x) :
    ¬ (panicCond x ∧ policy.allowsAbort x) := by
  rintro ⟨hp, ha⟩
  obtain ⟨tr, hr⟩ := h.exact.2.1 x hx hp
  exact (h.exclusive x hx tr _ hr).2 ha

/--
The unconditional waiver is incompatible with normal returns: a total exact
policy contract with `waiveAbortUnchecked` has no normally returning execution
on `pre`.
-/
theorem TotalExactPolicyPanicContract.not_returns_of_waiveAbortUnchecked {x : Inp}
    {tr : List (Event E)} {v : Val}
    (h : TotalExactPolicyPanicContract tree pre post panicCond .waiveAbortUnchecked)
    (hx : pre x) :
    ¬ ReachesRet (tree x) tr (.normal v) :=
  fun hr => (h.exclusive x hx tr _ hr).2.1 trivial

/-- A total exact policy contract with `waiveAbortUnchecked` aborts on every input in `pre`. -/
theorem TotalExactPolicyPanicContract.outcome_eq_abort_of_waiveAbortUnchecked {x : Inp}
    {tr : List (Event E)} {out : Outcome Val}
    (h : TotalExactPolicyPanicContract tree pre post panicCond .waiveAbortUnchecked)
    (hx : pre x) (hr : ReachesRet (tree x) tr out) :
    out = .abort :=
  ((exactPolicyOutcome_waiveAbortUnchecked_iff x (post x) (panicCond x) out).1
    (h.exclusive x hx tr out hr)).1

/--
Under a total exact panic contract, every input satisfying `pre` has at least
one completed execution, and its outcome matches `ExactPanicOutcome`.
-/
theorem TotalExactPanicContract.reaches_outcome {x : Inp}
    (h : TotalExactPanicContract tree pre post panicCond) (hx : pre x) :
    ∃ tr out, ReachesRet (tree x) tr out ∧ ExactPanicOutcome (post x) (panicCond x) out := by
  by_cases hp : panicCond x
  · obtain ⟨tr, hr⟩ := h.exact.2 x hx hp
    exact ⟨tr, .panic, hr, hp⟩
  · obtain ⟨tr, v, hr⟩ := h.returnsIf x hx hp
    exact ⟨tr, .normal v, hr, hp, h.exact.1.post_of_returns hx hr⟩

/--
Under a total exact policy contract, every completed execution has the outcome
kind determined by `panicCond` and `policy` (three-way exclusive trichotomy).
-/
theorem TotalExactPolicyPanicContract.outcome_eq {x : Inp} {tr : List (Event E)}
    {out : Outcome Val}
    (h : TotalExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x)
    (hr : ReachesRet (tree x) tr out) :
    (panicCond x ∧ ¬ policy.allowsAbort x ∧ out = .panic) ∨
      (policy.allowsAbort x ∧ ¬ panicCond x ∧ out = .abort) ∨
      (¬ panicCond x ∧ ¬ policy.allowsAbort x ∧ ∃ v, out = .normal v ∧ post x v) := by
  have hEx := h.exclusive x hx tr out hr
  cases out with
  | normal v => exact Or.inr (Or.inr ⟨hEx.1, hEx.2.1, v, rfl, hEx.2.2⟩)
  | panic => exact Or.inl ⟨hEx.1, hEx.2, rfl⟩
  | abort => exact Or.inr (Or.inl ⟨hEx.1, hEx.2, rfl⟩)

/--
Under a total exact policy contract, every input satisfying `pre` has at least
one completed execution, and its outcome matches `ExactPolicyOutcome`.
-/
theorem TotalExactPolicyPanicContract.reaches_outcome {x : Inp}
    (h : TotalExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x) :
    ∃ tr out, ReachesRet (tree x) tr out ∧
      ExactPolicyOutcome policy x (post x) (panicCond x) out := by
  by_cases hp : panicCond x
  · obtain ⟨tr, hr⟩ := h.exact.2.1 x hx hp
    exact ⟨tr, .panic, hr, h.exclusive x hx tr _ hr⟩
  · by_cases ha : policy.allowsAbort x
    · obtain ⟨tr, hr⟩ := h.exact.2.2 x hx ha
      exact ⟨tr, .abort, hr, h.exclusive x hx tr _ hr⟩
    · obtain ⟨tr, v, hr⟩ := h.returnsIf x hx ⟨hp, ha⟩
      exact ⟨tr, .normal v, hr, h.exclusive x hx tr _ hr⟩

/--
An exact policy contract on trees with deterministic outcomes is total once its
executions terminate and inputs outside both conditions return normally.
-/
theorem TotalExactPolicyPanicContract.of_deterministic
    (h : ExactPolicyPanicContract tree pre post panicCond policy)
    (hTerm : TerminatesOn tree pre)
    (hRet : ReturnsIf tree pre (fun x => ¬ panicCond x ∧ ¬ policy.allowsAbort x))
    (hDet : ∀ x, pre x → DeterministicRet (tree x)) :
    TotalExactPolicyPanicContract tree pre post panicCond policy := by
  refine ⟨h, hTerm, hRet, fun x hx tr out hr => ?_⟩
  cases out with
  | normal v =>
    refine ⟨?_, ?_, h.1.post_of_returns hx hr⟩
    · intro hp
      obtain ⟨tr', hr'⟩ := h.2.1 x hx hp
      exact nomatch hDet x hx tr tr' _ _ hr hr'
    · intro ha
      obtain ⟨tr', hr'⟩ := h.2.2 x hx ha
      exact nomatch hDet x hx tr tr' _ _ hr hr'
  | panic =>
    refine ⟨h.1.panicCond_of_panics hx hr, fun ha => ?_⟩
    exact h.conds_disjoint_of_deterministic hx (hDet x hx) ⟨h.1.panicCond_of_panics hx hr, ha⟩
  | abort =>
    refine ⟨h.1.allowsAbort_of_aborts hx hr, fun hp => ?_⟩
    exact h.conds_disjoint_of_deterministic hx (hDet x hx) ⟨hp, h.1.allowsAbort_of_aborts hx hr⟩

end TreeContracts

/-! ### Effects with deterministic answers -/

section Determinism

variable {E : Effect.{u}} [FaultEffect E] {R : Type u}

/--
Every non-fault request of `E` has at most one answer, so a tree over `E` has
no environment nondeterminism.
-/
class DeterministicAnswers (E : Effect.{u}) [FaultEffect E] : Prop where
  /-- Any two answers to a non-fault request coincide. -/
  answer_unique : ∀ (i : E.I), ¬ FaultEffect.isFault i → ∀ o₁ o₂ : E.O i, o₁ = o₂

private theorem reaches_ret_unique [DeterministicAnswers E]
    {t u₁ u₂ : ITree E R} {tr₁ tr₂ : List (Event E)} {r₁ r₂ : R}
    (h₁ : Reaches t tr₁ u₁) (hr₁ : u₁.observe = .ret r₁)
    (h₂ : Reaches t tr₂ u₂) (hr₂ : u₂.observe = .ret r₂) : r₁ = r₂ := by
  induction h₁ generalizing tr₂ u₂ with
  | refl t =>
    cases h₂ with
    | refl => rw [hr₁] at hr₂; injection hr₂
    | tau ht _ => rw [hr₁] at ht; nomatch ht
    | vis hv _ _ _ => rw [hr₁] at hv; nomatch hv
  | tau ht _ ih =>
    cases h₂ with
    | refl => rw [ht] at hr₂; nomatch hr₂
    | tau ht₂ hrest =>
      rw [ht] at ht₂; injection ht₂ with heq; subst heq
      exact ih hr₁ hrest hr₂
    | vis hv _ _ _ => rw [ht] at hv; nomatch hv
  | vis hv hnf o _ ih =>
    cases h₂ with
    | refl => rw [hv] at hr₂; nomatch hr₂
    | tau ht₂ _ => rw [hv] at ht₂; nomatch ht₂
    | vis hv₂ _ o₂ hrest =>
      rw [hv] at hv₂
      injection hv₂ with hi hk
      subst hi
      have hk' := eq_of_heq hk
      subst hk'
      have ho : o = o₂ := DeterministicAnswers.answer_unique _ hnf o o₂
      subst ho
      exact ih hr₁ hrest hr₂

/-- Over an effect with deterministic answers every tree has deterministic outcomes. -/
theorem deterministicRet_of_deterministicAnswers [DeterministicAnswers E]
    (t : ITree E R) : DeterministicRet t :=
  fun _ _ _ _ ⟨_, h₁, hr₁⟩ ⟨_, h₂, hr₂⟩ => reaches_ret_unique h₁ hr₁ h₂ hr₂

end Determinism

private theorem reaches_ret_unique_of_dwlp_mirNoCallWP {R : Type}
    {t u₁ u₂ : ITree MirEffect R} {tr₁ tr₂ : List (Event MirEffect)} {r₁ r₂ : R}
    (hD : DWLP mirNoCallWP t (fun _ _ => True) PUnit.unit)
    (h₁ : Reaches t tr₁ u₁) (hr₁ : u₁.observe = .ret r₁)
    (h₂ : Reaches t tr₂ u₂) (hr₂ : u₂.observe = .ret r₂) : r₁ = r₂ := by
  induction h₁ generalizing tr₂ u₂ with
  | refl t =>
    cases h₂ with
    | refl => rw [hr₁] at hr₂; injection hr₂
    | tau ht _ => rw [hr₁] at ht; nomatch ht
    | vis hv _ _ _ => rw [hr₁] at hv; nomatch hv
  | tau ht _ ih =>
    rw [DWLP.unfold_eq, ht] at hD
    cases h₂ with
    | refl => rw [ht] at hr₂; nomatch hr₂
    | tau ht₂ hrest =>
      rw [ht] at ht₂; injection ht₂ with heq; subst heq
      exact ih hD hr₁ hrest hr₂
    | vis hv _ _ _ => rw [ht] at hv; nomatch hv
  | @vis x _ i k _ hv hnf o _ ih =>
    rw [DWLP.unfold_eq, hv] at hD
    cases h₂ with
    | refl => rw [hv] at hr₂; nomatch hr₂
    | tau ht₂ _ => rw [hv] at ht₂; nomatch ht₂
    | vis hv₂ _ o₂ hrest =>
      rw [hv] at hv₂
      injection hv₂ with hi hk
      subst hi
      have hk' := eq_of_heq hk
      subst hk'
      cases i with
      | inl _ => exact False.elim hD
      | inr i' =>
        cases i' with
        | inr _ => exact False.elim hD
        | inl obs =>
          cases obs with
          | emit _ =>
            cases o
            cases o₂
            exact ih hD hr₁ hrest hr₂

/--
A call-free `MirEffect` tree (one satisfying `DWLP mirNoCallWP`) has
deterministic outcomes: every reachable visible step is a `MirObsE` observation
whose answer is `PUnit.unit`.
-/
theorem deterministicRet_of_dwlp_mirNoCallWP {R : Type} {t : ITree MirEffect R}
    {Q : R → PUnit → Prop} (hD : DWLP mirNoCallWP t Q PUnit.unit) :
    DeterministicRet t :=
  fun _ _ _ _ ⟨_, h₁, hr₁⟩ ⟨_, h₂, hr₂⟩ =>
    reaches_ret_unique_of_dwlp_mirNoCallWP (DWLP.mono (fun _ _ _ => trivial) hD)
      h₁ hr₁ h₂ hr₂

/-- `MirClosedEffect` has deterministic answers: faults have none and observations answer `()`. -/
instance : DeterministicAnswers MirClosedEffect where
  answer_unique
    | .inl _, hnf, _, _ => False.elim (hnf trivial)
    | .inr (.emit _), _, .unit, .unit => rfl

/-- Every non-fault request of `MirEffect` has an answer. -/
theorem mirEffect_nonFault_nonempty :
    ∀ i : MirEffect.I, ¬ FaultEffect.isFault i → Nonempty (MirEffect.O i)
  | .inl _, hnf => False.elim (hnf trivial)
  | .inr (.inl (.emit _)), _ => ⟨PUnit.unit⟩
  | .inr (.inr (.call _)), _ => ⟨MirCallAns.aborted⟩

/-- Every non-fault request of `MirClosedEffect` has an answer. -/
theorem mirClosedEffect_nonFault_nonempty :
    ∀ i : MirClosedEffect.I, ¬ FaultEffect.isFault i → Nonempty (MirClosedEffect.O i)
  | .inl _, hnf => False.elim (hnf trivial)
  | .inr (.emit _), _ => ⟨PUnit.unit⟩

/--
`NoFault` on a `MirEffect` tree: no reachable residual is a `.fail` request of
any `FailureKind` (`.ub`, `.unsupported`, or `.outOfFuel`).
-/
theorem mir_noFault_iff {R : Type} (t : ITree MirEffect R) :
    NoFault t ↔
      ∀ tr u (fk : FailureKind) k, Reaches t tr u →
        u.observe ≠ .vis (.inl (.fail fk)) k := by
  constructor
  · intro h tr u fk k hr hobs
    exact h tr u _ k hr hobs trivial
  · intro h tr u i k hr hobs hf
    match i, k, hobs, hf with
    | .inl (.fail fk), k, hobs, _ => exact h tr u fk k hr hobs
    | .inr (.inl _), _, _, hf => exact hf
    | .inr (.inr _), _, _, hf => exact hf

/--
`NoFault` on a `MirClosedEffect` tree: no reachable residual is a `.fail`
request of any `FailureKind`.
-/
theorem mirClosed_noFault_iff {R : Type} (t : ITree MirClosedEffect R) :
    NoFault t ↔
      ∀ tr u (fk : FailureKind) k, Reaches t tr u →
        u.observe ≠ .vis (.inl (.fail fk)) k := by
  constructor
  · intro h tr u fk k hr hobs
    exact h tr u _ k hr hobs trivial
  · intro h tr u i k hr hobs hf
    match i, k, hobs, hf with
    | .inl (.fail fk), k, hobs, _ => exact h tr u fk k hr hobs
    | .inr _, _, _, hf => exact hf

/-! ## 3. Captured-MIR Panic Contracts -/

/-- Input of a memory-aware MIR contract: argument values and initial memory. -/
abbrev MirInput : Type := List Value × Memory

/-- Tree family of `body` unfolded from the initial machine states `init x`. -/
def mirTreesFrom {Inp : Type w} (body : CapturedMir) (init : Inp → MachineState) :
    Inp → ITree MirEffect MirOutcome :=
  fun x => mirTree body (init x)

/--
`Claim`-style tree family of `body`: the tree of `body` on `args` from its
initial memory, with linked callee table `callees`.
-/
def mirTrees (body : CapturedMir) (callees : List CapturedMir := .nil) :
    List Value → ITree MirEffect MirOutcome :=
  mirTreesFrom body (fun args => initMachineStateWithCallees body args callees)

/--
`StatefulClaim`-style tree family of `body`: the tree of `body` from
`(args, mem)`, with default callee table `callees`.
-/
def mirStatefulTrees (body : CapturedMir) (callees : List CapturedMir := .nil) :
    MirInput → ITree MirEffect MirOutcome :=
  mirTreesFrom body
    (fun x => initMachineStateWithMemoryAndCallees body x.1 x.2 callees)

theorem mirTrees_apply (body : CapturedMir) (callees : List CapturedMir)
    (args : List Value) :
    mirTrees body callees args = mirCallTreeWithCallees body args callees :=
  rfl

theorem mirStatefulTrees_apply (body : CapturedMir) (callees : List CapturedMir)
    (x : MirInput) :
    mirStatefulTrees body callees x = mirStatefulTreeWithCallees body x.1 x.2 callees :=
  rfl

/--
`ModularClaim`-style tree family of `body`: the tree of `body` from
`(args, mem)` with every external call answered by the handler `h`.
-/
def mirHandledTrees (body : CapturedMir) (h : ExternalCallHandler)
    (callees : List CapturedMir := .nil) :
    MirInput → ITree MirClosedEffect MirOutcome :=
  fun x => mirHandledTreeWithCallees body x.1 x.2 callees h

theorem mirHandledTrees_apply (body : CapturedMir) (h : ExternalCallHandler)
    (callees : List CapturedMir) (x : MirInput) :
    mirHandledTrees body h callees x =
      ITree.interp (handleMirExternalCalls h) (mirStatefulTrees body callees x) :=
  rfl

/--
Rely–guarantee only-if policy contract: for every handler `h` satisfying
`envAssumed`, the handled trees of `body` satisfy `PanicsWithPolicyOnlyIf`.
-/
def MirModularPanicsWithPolicyOnlyIf (body : CapturedMir)
    (envAssumed : ExternalCallHandler → Prop)
    (pre : MirInput → Prop) (post : MirInput → MirReturn → Prop)
    (panicCond : MirInput → Prop) (policy : AbortPolicy MirInput)
    (callees : List CapturedMir := .nil) : Prop :=
  ∀ h, envAssumed h →
    PanicsWithPolicyOnlyIf (mirHandledTrees body h callees) pre post panicCond policy

/--
Rely–guarantee only-if contract: for every handler `h` satisfying `envAssumed`,
the handled trees of `body` satisfy `PanicsOnlyIf`.
-/
def MirModularPanicsOnlyIf (body : CapturedMir)
    (envAssumed : ExternalCallHandler → Prop)
    (pre : MirInput → Prop) (post : MirInput → MirReturn → Prop)
    (panicCond : MirInput → Prop) (callees : List CapturedMir := .nil) : Prop :=
  ∀ h, envAssumed h → PanicsOnlyIf (mirHandledTrees body h callees) pre post panicCond

/--
Rely–guarantee panic trigger: for every handler `h` satisfying `envAssumed`, the
handled trees of `body` satisfy `PanicsIf`.
-/
def MirModularPanicsIf (body : CapturedMir)
    (envAssumed : ExternalCallHandler → Prop)
    (pre panicCond : MirInput → Prop) (callees : List CapturedMir := .nil) : Prop :=
  ∀ h, envAssumed h → PanicsIf (mirHandledTrees body h callees) pre panicCond

/-- Rely–guarantee `NeverPanics`. -/
def MirModularNeverPanics (body : CapturedMir)
    (envAssumed : ExternalCallHandler → Prop)
    (pre : MirInput → Prop) (post : MirInput → MirReturn → Prop)
    (callees : List CapturedMir := .nil) : Prop :=
  ∀ h, envAssumed h → NeverPanics (mirHandledTrees body h callees) pre post

/-- Rely–guarantee exact contract: `MirModularPanicsOnlyIf` together with `MirModularPanicsIf`. -/
def MirModularExactPanicContract (body : CapturedMir)
    (envAssumed : ExternalCallHandler → Prop)
    (pre : MirInput → Prop) (post : MirInput → MirReturn → Prop)
    (panicCond : MirInput → Prop) (callees : List CapturedMir := .nil) : Prop :=
  ∀ h, envAssumed h →
    ExactPanicContract (mirHandledTrees body h callees) pre post panicCond

/-- Rely–guarantee only-if contract with an explicit abort condition. -/
def MirModularPanicsOrAbortsOnlyIf (body : CapturedMir)
    (envAssumed : ExternalCallHandler → Prop)
    (pre : MirInput → Prop) (post : MirInput → MirReturn → Prop)
    (panicCond abortCond : MirInput → Prop) (callees : List CapturedMir := .nil) : Prop :=
  ∀ h, envAssumed h →
    PanicsOrAbortsOnlyIf (mirHandledTrees body h callees) pre post panicCond abortCond

/-- Rely–guarantee abort trigger. -/
def MirModularAbortsIf (body : CapturedMir)
    (envAssumed : ExternalCallHandler → Prop)
    (pre abortCond : MirInput → Prop) (callees : List CapturedMir := .nil) : Prop :=
  ∀ h, envAssumed h → AbortsIf (mirHandledTrees body h callees) pre abortCond

/-- Rely–guarantee exact policy contract. -/
def MirModularExactPolicyPanicContract (body : CapturedMir)
    (envAssumed : ExternalCallHandler → Prop)
    (pre : MirInput → Prop) (post : MirInput → MirReturn → Prop)
    (panicCond : MirInput → Prop) (policy : AbortPolicy MirInput)
    (callees : List CapturedMir := .nil) : Prop :=
  ∀ h, envAssumed h →
    ExactPolicyPanicContract (mirHandledTrees body h callees) pre post panicCond policy

/-- Rely–guarantee exact panic-or-abort contract. -/
def MirModularExactPanicAbortContract (body : CapturedMir)
    (envAssumed : ExternalCallHandler → Prop)
    (pre : MirInput → Prop) (post : MirInput → MirReturn → Prop)
    (panicCond abortCond : MirInput → Prop) (callees : List CapturedMir := .nil) : Prop :=
  ∀ h, envAssumed h →
    ExactPanicAbortContract (mirHandledTrees body h callees) pre post panicCond abortCond

theorem mirModularPanicsWithPolicyOnlyIf_forbidAbort_iff {body : CapturedMir}
    {envAssumed : ExternalCallHandler → Prop} {pre : MirInput → Prop}
    {post : MirInput → MirReturn → Prop} {panicCond : MirInput → Prop}
    {callees : List CapturedMir} :
    MirModularPanicsWithPolicyOnlyIf body envAssumed pre post panicCond .forbidAbort
        callees ↔
      MirModularPanicsOnlyIf body envAssumed pre post panicCond callees :=
  ⟨fun h hdl hEnv => panicsWithPolicyOnlyIf_forbidAbort_iff.1 (h hdl hEnv),
   fun h hdl hEnv => panicsWithPolicyOnlyIf_forbidAbort_iff.2 (h hdl hEnv)⟩

theorem mirModularExactPanicContract_iff {body : CapturedMir}
    {envAssumed : ExternalCallHandler → Prop} {pre : MirInput → Prop}
    {post : MirInput → MirReturn → Prop} {panicCond : MirInput → Prop}
    {callees : List CapturedMir} :
    MirModularExactPanicContract body envAssumed pre post panicCond callees ↔
      MirModularPanicsOnlyIf body envAssumed pre post panicCond callees ∧
        MirModularPanicsIf body envAssumed pre panicCond callees :=
  ⟨fun h => ⟨fun hdl hEnv => (h hdl hEnv).1, fun hdl hEnv => (h hdl hEnv).2⟩,
   fun h hdl hEnv => ⟨h.1 hdl hEnv, h.2 hdl hEnv⟩⟩

theorem mirModularExactPolicyPanicContract_forbidAbort_iff {body : CapturedMir}
    {envAssumed : ExternalCallHandler → Prop} {pre : MirInput → Prop}
    {post : MirInput → MirReturn → Prop} {panicCond : MirInput → Prop}
    {callees : List CapturedMir} :
    MirModularExactPolicyPanicContract body envAssumed pre post panicCond .forbidAbort
        callees ↔
      MirModularExactPanicContract body envAssumed pre post panicCond callees :=
  ⟨fun h hdl hEnv => exactPolicyPanicContract_forbidAbort_iff.1 (h hdl hEnv),
   fun h hdl hEnv => exactPolicyPanicContract_forbidAbort_iff.2 (h hdl hEnv)⟩

theorem mirModularExactPolicyPanicContract_abortOnlyIf_iff {body : CapturedMir}
    {envAssumed : ExternalCallHandler → Prop} {pre : MirInput → Prop}
    {post : MirInput → MirReturn → Prop} {panicCond abortCond : MirInput → Prop}
    {callees : List CapturedMir} :
    MirModularExactPolicyPanicContract body envAssumed pre post panicCond
        (.abortOnlyIf abortCond) callees ↔
      MirModularExactPanicAbortContract body envAssumed pre post panicCond abortCond
        callees :=
  ⟨fun h hdl hEnv => exactPolicyPanicContract_abortOnlyIf_iff.1 (h hdl hEnv),
   fun h hdl hEnv => exactPolicyPanicContract_abortOnlyIf_iff.2 (h hdl hEnv)⟩

/-! ### Bridges to `Trusted.VerificationResult` -/

/--
A stateless only-if contract with any panic condition and any abort policy
yields the partial-correctness certificate of the claim with the same `pre` and
`post`.
-/
theorem PanicsWithPolicyOnlyIf.toVerificationResult (c : Claim)
    {panicCond : List Value → Prop} {policy : AbortPolicy (List Value)}
    (h : PanicsWithPolicyOnlyIf (mirTrees c.body c.callees) c.pre
      (fun args r => c.post args r.1) panicCond policy) :
    VerificationResult c := by
  refine ⟨fun args h_pre => ⟨(h args h_pre).1, ?_⟩⟩
  intro outPair h_ret _ retVal mem' h_out
  have hOk := (h args h_pre).2 outPair.1 outPair.2 h_ret
  rw [h_out] at hOk
  exact hOk

theorem PanicsOnlyIf.toVerificationResult (c : Claim)
    {panicCond : List Value → Prop}
    (h : PanicsOnlyIf (mirTrees c.body c.callees) c.pre
      (fun args r => c.post args r.1) panicCond) :
    VerificationResult c :=
  (h.toPolicy .forbidAbort).toVerificationResult c

/--
Round trip for stateless claims: `NeverPanics` is the partial-correctness
certificate together with the absence of panicking and aborting executions.
-/
theorem neverPanics_iff_verificationResult (c : Claim) :
    NeverPanics (mirTrees c.body c.callees) c.pre (fun args r => c.post args r.1) ↔
      VerificationResult c ∧
        ∀ args, c.pre args → ∀ tr out,
          ReachesRet (mirTrees c.body c.callees args) tr out → ∃ r, out = .normal r := by
  constructor
  · intro h
    refine ⟨PanicsOnlyIf.toVerificationResult c h, fun args h_pre tr out h_ret => ?_⟩
    obtain ⟨r, hr, _⟩ := (neverPanics_iff.1 h args h_pre).2 tr out h_ret
    exact ⟨r, hr⟩
  · rintro ⟨hVer, hNormal⟩
    refine neverPanics_iff.2 fun args h_pre => ?_
    obtain ⟨h_safe, h_val⟩ := hVer.proof args h_pre
    refine ⟨h_safe, fun tr out h_ret => ?_⟩
    obtain ⟨r, hr⟩ := hNormal args h_pre tr out h_ret
    exact ⟨r, hr, h_val (tr, out) h_ret h_pre r.1 r.2 hr⟩

/--
A memory-aware only-if contract with any panic condition and any abort policy
yields the stateful partial-correctness certificate.
-/
theorem PanicsWithPolicyOnlyIf.toStatefulVerificationResult (c : StatefulClaim)
    {panicCond : MirInput → Prop} {policy : AbortPolicy MirInput}
    (h : PanicsWithPolicyOnlyIf (mirStatefulTrees c.body c.callees)
      (fun x => c.pre x.1 x.2) (fun x r => c.post x.1 x.2 r.1 r.2) panicCond policy) :
    StatefulVerificationResult c := by
  refine ⟨fun args mem h_pre => ⟨(h (args, mem) h_pre).1, ?_⟩⟩
  intro outPair h_ret _ retVal mem' h_out
  have hOk := (h (args, mem) h_pre).2 outPair.1 outPair.2 h_ret
  rw [h_out] at hOk
  exact hOk

theorem PanicsOnlyIf.toStatefulVerificationResult (c : StatefulClaim)
    {panicCond : MirInput → Prop}
    (h : PanicsOnlyIf (mirStatefulTrees c.body c.callees)
      (fun x => c.pre x.1 x.2) (fun x r => c.post x.1 x.2 r.1 r.2) panicCond) :
    StatefulVerificationResult c :=
  (h.toPolicy .forbidAbort).toStatefulVerificationResult c

/--
Round trip for stateful claims: `NeverPanics` is the stateful
partial-correctness certificate together with the absence of panicking and
aborting executions.
-/
theorem neverPanics_iff_statefulVerificationResult (c : StatefulClaim) :
    NeverPanics (mirStatefulTrees c.body c.callees)
        (fun x => c.pre x.1 x.2) (fun x r => c.post x.1 x.2 r.1 r.2) ↔
      StatefulVerificationResult c ∧
        ∀ x : MirInput, c.pre x.1 x.2 → ∀ tr out,
          ReachesRet (mirStatefulTrees c.body c.callees x) tr out →
            ∃ r, out = .normal r := by
  constructor
  · intro h
    refine ⟨PanicsOnlyIf.toStatefulVerificationResult c h, fun x h_pre tr out h_ret => ?_⟩
    obtain ⟨r, hr, _⟩ := (neverPanics_iff.1 h x h_pre).2 tr out h_ret
    exact ⟨r, hr⟩
  · rintro ⟨hVer, hNormal⟩
    refine neverPanics_iff.2 fun x h_pre => ?_
    obtain ⟨h_safe, h_val⟩ := hVer.proof x.1 x.2 h_pre
    refine ⟨h_safe, fun tr out h_ret => ?_⟩
    obtain ⟨r, hr⟩ := hNormal x h_pre tr out h_ret
    exact ⟨r, hr, h_val (tr, out) h_ret h_pre r.1 r.2 hr⟩

/--
Round trip for total-correctness claims: the certificate is exactly
`NeverPanics` together with termination.
-/
theorem totalVerificationResult_iff_neverPanics (c : TotalClaim) :
    TotalVerificationResult c ↔
      NeverPanics (mirStatefulTrees c.body c.callees)
          (fun x => c.pre x.1 x.2) (fun x r => c.post x.1 x.2 r.1 r.2) ∧
        TerminatesOn (mirStatefulTrees c.body c.callees) (fun x => c.pre x.1 x.2) := by
  constructor
  · intro hVer
    refine ⟨neverPanics_iff.2 fun x h_pre => ?_, fun x h_pre => ?_⟩
    · obtain ⟨h_safe, _, _, h_ret⟩ := hVer.proof x.1 x.2 h_pre
      refine ⟨h_safe, fun tr out hr => ?_⟩
      obtain ⟨retVal, mem', h_out, h_post⟩ := h_ret tr out hr
      exact ⟨(retVal, mem'), h_out, h_post⟩
    · obtain ⟨_, h_prod, h_div, _⟩ := hVer.proof x.1 x.2 h_pre
      exact ⟨h_prod, h_div⟩
  · rintro ⟨hNever, hTerm⟩
    refine ⟨fun args mem h_pre => ?_⟩
    obtain ⟨h_safe, h_ret⟩ := neverPanics_iff.1 hNever (args, mem) h_pre
    obtain ⟨h_prod, h_div⟩ := hTerm (args, mem) h_pre
    refine ⟨h_safe, h_prod, h_div, fun tr out hr => ?_⟩
    obtain ⟨r, h_out, h_post⟩ := h_ret tr out hr
    exact ⟨r.1, r.2, h_out, h_post⟩

/--
A total exact contract with an unsatisfiable panic condition yields the
total-correctness certificate.
-/
theorem TotalExactPanicContract.toTotalVerificationResult (c : TotalClaim)
    (h : TotalExactPanicContract (mirStatefulTrees c.body c.callees)
      (fun x => c.pre x.1 x.2) (fun x r => c.post x.1 x.2 r.1 r.2) (fun _ => False)) :
    TotalVerificationResult c :=
  (totalVerificationResult_iff_neverPanics c).2 ⟨h.exact.1, h.terminates⟩

/--
A rely–guarantee only-if contract with any panic condition and any abort policy
yields the modular partial-correctness certificate.
-/
theorem MirModularPanicsWithPolicyOnlyIf.toModularVerificationResult (c : ModularClaim)
    {panicCond : MirInput → Prop} {policy : AbortPolicy MirInput}
    (h : MirModularPanicsWithPolicyOnlyIf c.body c.envAssumed
      (fun x => c.pre x.1 x.2) (fun x r => c.post x.1 x.2 r.1 r.2) panicCond policy
      c.callees) :
    ModularVerificationResult c := by
  refine ⟨fun hdl hEnv args mem h_pre => ⟨(h hdl hEnv (args, mem) h_pre).1, ?_⟩⟩
  intro outPair h_ret _ retVal mem' h_out
  have hOk := (h hdl hEnv (args, mem) h_pre).2 outPair.1 outPair.2 h_ret
  rw [h_out] at hOk
  exact hOk

/--
Round trip for modular claims: rely–guarantee `NeverPanics` is the modular
partial-correctness certificate together with the absence of panicking and
aborting executions under every assumed handler.
-/
theorem mirModularNeverPanics_iff_modularVerificationResult (c : ModularClaim) :
    MirModularNeverPanics c.body c.envAssumed
        (fun x => c.pre x.1 x.2) (fun x r => c.post x.1 x.2 r.1 r.2) c.callees ↔
      ModularVerificationResult c ∧
        ∀ hdl, c.envAssumed hdl → ∀ x : MirInput, c.pre x.1 x.2 → ∀ tr out,
          ReachesRet (mirHandledTrees c.body hdl c.callees x) tr out →
            ∃ r, out = .normal r := by
  constructor
  · intro h
    refine ⟨MirModularPanicsWithPolicyOnlyIf.toModularVerificationResult c
      (panicCond := fun _ => False) (policy := .forbidAbort)
      (fun hdl hEnv => (h hdl hEnv).toPolicy .forbidAbort), ?_⟩
    intro hdl hEnv x h_pre tr out h_ret
    obtain ⟨r, hr, _⟩ := (neverPanics_iff.1 (h hdl hEnv) x h_pre).2 tr out h_ret
    exact ⟨r, hr⟩
  · rintro ⟨hVer, hNormal⟩ hdl hEnv
    refine neverPanics_iff.2 fun x h_pre => ?_
    obtain ⟨h_safe, h_val⟩ := hVer.proof hdl hEnv x.1 x.2 h_pre
    refine ⟨h_safe, fun tr out h_ret => ?_⟩
    obtain ⟨r, hr⟩ := hNormal hdl hEnv x h_pre tr out h_ret
    exact ⟨r, hr, h_val (tr, out) h_ret h_pre r.1 r.2 hr⟩

/--
Exact round trip to `TraceVerificationResult`: a memory-aware
`PanicsWithPolicyOnlyIf` contract is directly equivalent to a trusted
`TraceVerificationResult` whose trace-oblivious postcondition is
`PolicyOutcomeOk`.
-/
theorem panicsWithPolicyOnlyIf_iff_traceVerificationResult (body : CapturedMir)
    (callees : List CapturedMir) (pre : MirInput → Prop)
    (post : MirInput → MirReturn → Prop) (panicCond : MirInput → Prop)
    (policy : AbortPolicy MirInput) :
    PanicsWithPolicyOnlyIf (mirStatefulTrees body callees) pre post panicCond policy ↔
      TraceVerificationResult
        { body := body
          pre := fun args mem => pre (args, mem)
          post := fun args mem _ out =>
            PolicyOutcomeOk policy (args, mem) (post (args, mem)) (panicCond (args, mem)) out
          callees := callees } := by
  constructor
  · intro h
    exact ⟨fun args mem hPre =>
      ⟨(h (args, mem) hPre).1, fun outPair hRet => (h (args, mem) hPre).2 outPair.1 outPair.2 hRet⟩⟩
  · intro hVer x hPre
    obtain ⟨hSafe, hPost⟩ := hVer.proof x.1 x.2 hPre
    exact ⟨hSafe, fun tr out hRet => hPost (tr, out) hRet⟩

/-! ## 4. Predicate-Transformer Adequacy -/

section Adequacy

variable {E : Effect.{u}} [FaultEffect E] {R Val : Type u} {Inp : Type w}
  {tree : Inp → ITree E (Outcome Val)} {pre : Inp → Prop}
  {post : Inp → Val → Prop} {panicCond : Inp → Prop} {policy : AbortPolicy Inp}

/-- `DWLP` under a sound stateless transformer establishes `PanicsWithPolicyOnlyIf`. -/
theorem panicsWithPolicyOnlyIf_of_dwlp {ewp : EffectWP E} [PureSoundWP ewp]
    (h : ∀ x, pre x →
      DWLP ewp (tree x)
        (fun out _ => PolicyOutcomeOk policy x (post x) (panicCond x) out) PUnit.unit) :
    PanicsWithPolicyOnlyIf tree pre post panicCond policy :=
  fun x hx => dwlp_pure_adequacy (h x hx)

/-- `DWLP` under a sound stateless transformer establishes `PanicsOnlyIf`. -/
theorem panicsOnlyIf_of_dwlp {ewp : EffectWP E} [PureSoundWP ewp]
    (h : ∀ x, pre x →
      DWLP ewp (tree x)
        (fun out _ => PanicOutcomeOk (post x) (panicCond x) out) PUnit.unit) :
    PanicsOnlyIf tree pre post panicCond :=
  fun x hx => dwlp_pure_adequacy (h x hx)

/-- `DWLP` under a sound stateless transformer establishes `NeverPanics`. -/
theorem neverPanics_of_dwlp {ewp : EffectWP E} [PureSoundWP ewp]
    (h : ∀ x, pre x →
      DWLP ewp (tree x)
        (fun out _ => ∃ v, out = .normal v ∧ post x v) PUnit.unit) :
    NeverPanics tree pre post :=
  neverPanics_iff.2 fun x hx => dwlp_pure_adequacy (h x hx)

/--
A total-correctness proof exhibits a completed execution: if every non-fault
request has an answer, `DWP` yields a trace reaching a return value that
satisfies the postcondition.
-/
theorem exists_reachesRet_of_dwp {ewp : EffectWP E} [PureSoundWP ewp]
    (hAns : ∀ i : E.I, ¬ FaultEffect.isFault i → Nonempty (E.O i))
    {t : ITree E R} {Q : R → Prop}
    (h : DWP ewp t (fun r _ => Q r) PUnit.unit) :
    ∃ tr r, ReachesRet t tr r ∧ Q r := by
  refine DWP.induct (fun x _ => ∃ tr r, ReachesRet x tr r ∧ Q r) ?_ h
  intro x _ hx
  cases h_obs : x.observe with
  | ret r =>
    simp only [h_obs] at hx
    exact ⟨[], r, ⟨x, .refl x, h_obs⟩, hx⟩
  | tau x' =>
    simp only [h_obs] at hx
    obtain ⟨tr, r, ⟨u, hr, hu⟩, hq⟩ := hx
    exact ⟨tr, r, ⟨u, .tau h_obs hr, hu⟩, hq⟩
  | vis i k =>
    simp only [h_obs] at hx
    obtain ⟨hnf, hAll⟩ := PureSoundWP.sound hx
    obtain ⟨o⟩ := hAns i hnf
    obtain ⟨tr, r, ⟨u, hr, hu⟩, hq⟩ := hAll o
    exact ⟨⟨i, o⟩ :: tr, r, ⟨u, .vis h_obs hnf o hr, hu⟩, hq⟩

/-- `DWP` under a sound stateless transformer establishes termination. -/
theorem terminatesOn_of_dwp {ewp : EffectWP E} [PureSoundWP ewp]
    {Q : Inp → Outcome Val → Prop}
    (h : ∀ x, pre x → DWP ewp (tree x) (fun out _ => Q x out) PUnit.unit) :
    TerminatesOn tree pre :=
  fun x hx =>
    have hAdeq := dwp_pure_adequacy (h x hx)
    ⟨hAdeq.2.1, hAdeq.2.2.1⟩

/--
One total-correctness obligation with the exact classifier establishes the
total exact policy contract: the only-if contract, both triggers, termination,
the return trigger, and exclusivity of the outcome kinds.
-/
theorem totalExactPolicyPanicContract_of_dwp {ewp : EffectWP E} [PureSoundWP ewp]
    (hAns : ∀ i : E.I, ¬ FaultEffect.isFault i → Nonempty (E.O i))
    (h : ∀ x, pre x →
      DWP ewp (tree x)
        (fun out _ => ExactPolicyOutcome policy x (post x) (panicCond x) out) PUnit.unit) :
    TotalExactPolicyPanicContract tree pre post panicCond policy := by
  have hAll : ∀ x, pre x → ∀ tr out, ReachesRet (tree x) tr out →
      ExactPolicyOutcome policy x (post x) (panicCond x) out :=
    fun x hx => (dwp_pure_adequacy (h x hx)).2.2.2
  have hSome : ∀ x, pre x → ∃ tr out, ReachesRet (tree x) tr out ∧
      ExactPolicyOutcome policy x (post x) (panicCond x) out :=
    fun x hx => exists_reachesRet_of_dwp hAns (h x hx)
  refine ⟨⟨fun x hx => ⟨(dwp_pure_adequacy (h x hx)).1, fun tr out hr =>
      (hAll x hx tr out hr).toPolicyOutcomeOk⟩, ?_, ?_⟩, terminatesOn_of_dwp h, ?_, hAll⟩
  · intro x hx hp
    obtain ⟨tr, out, hr, hc⟩ := hSome x hx
    cases out with
    | normal v => exact False.elim (hc.1 hp)
    | panic => exact ⟨tr, hr⟩
    | abort => exact False.elim (hc.2 hp)
  · intro x hx ha
    obtain ⟨tr, out, hr, hc⟩ := hSome x hx
    cases out with
    | normal v => exact False.elim (hc.2.1 ha)
    | panic => exact False.elim (hc.2 ha)
    | abort => exact ⟨tr, hr⟩
  · intro x hx hc
    obtain ⟨tr, out, hr, hOut⟩ := hSome x hx
    cases out with
    | normal v => exact ⟨tr, v, hr⟩
    | panic => exact False.elim (hc.1 hOut.1)
    | abort => exact False.elim (hc.2 hOut.1)

/--
One total-correctness obligation with the exact classifier establishes the
total exact panic contract.
-/
theorem totalExactPanicContract_of_dwp {ewp : EffectWP E} [PureSoundWP ewp]
    (hAns : ∀ i : E.I, ¬ FaultEffect.isFault i → Nonempty (E.O i))
    (h : ∀ x, pre x →
      DWP ewp (tree x)
        (fun out _ => ExactPanicOutcome (post x) (panicCond x) out) PUnit.unit) :
    TotalExactPanicContract tree pre post panicCond :=
  totalExactPolicyPanicContract_forbidAbort_iff.1
    (totalExactPolicyPanicContract_of_dwp hAns fun x hx =>
      DWP.mono (fun out _ hOut =>
        (exactPolicyOutcome_forbidAbort_iff x (post x) (panicCond x) out).2 hOut) (h x hx))

end Adequacy

/-! ### Bounded evaluators of `Anneal.Rustc.V2026_06_01.Lower` -/

section MirAdequacy

variable {Inp : Type w} {body : CapturedMir} {init : Inp → MachineState}
  {pre : Inp → Prop} {post : Inp → MirReturn → Prop} {panicCond : Inp → Prop}
  {policy : AbortPolicy Inp}

/-- `wpMirBounded` establishes `PanicsWithPolicyOnlyIf` on `mirTreesFrom body init`. -/
theorem panicsWithPolicyOnlyIf_of_wpMirBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirBounded fuel body (init x)
        (PolicyOutcomeOk policy x (post x) (panicCond x))) :
    PanicsWithPolicyOnlyIf (mirTreesFrom body init) pre post panicCond policy :=
  panicsWithPolicyOnlyIf_of_dwlp (ewp := mirDefaultWP)
    fun x hx => dwlp_cofix_of_wpCoalBounded (h x hx)

/-- `wpMirBounded` establishes `PanicsOnlyIf` on `mirTreesFrom body init`. -/
theorem panicsOnlyIf_of_wpMirBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirBounded fuel body (init x) (PanicOutcomeOk (post x) (panicCond x))) :
    PanicsOnlyIf (mirTreesFrom body init) pre post panicCond :=
  panicsOnlyIf_of_dwlp (ewp := mirDefaultWP)
    fun x hx => dwlp_cofix_of_wpCoalBounded (h x hx)

/-- `wpMirBounded` establishes `NeverPanics` on `mirTreesFrom body init`. -/
theorem neverPanics_of_wpMirBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirBounded fuel body (init x) (fun out => ∃ r, out = .normal r ∧ post x r)) :
    NeverPanics (mirTreesFrom body init) pre post :=
  neverPanics_of_dwlp (ewp := mirDefaultWP)
    fun x hx => dwlp_cofix_of_wpCoalBounded (h x hx)

/--
`wpMirBounded` with the exact classifier establishes the total exact policy
contract on `mirTreesFrom body init`.
-/
theorem totalExactPolicyPanicContract_of_wpMirBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirBounded fuel body (init x)
        (ExactPolicyOutcome policy x (post x) (panicCond x))) :
    TotalExactPolicyPanicContract (mirTreesFrom body init) pre post panicCond policy :=
  totalExactPolicyPanicContract_of_dwp (ewp := mirDefaultWP) mirEffect_nonFault_nonempty
    fun x hx => dwp_cofix_of_wpCoalBounded fuel (h x hx)

/--
`wpMirBounded` with the exact classifier establishes the total exact panic
contract on `mirTreesFrom body init`.
-/
theorem totalExactPanicContract_of_wpMirBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirBounded fuel body (init x) (ExactPanicOutcome (post x) (panicCond x))) :
    TotalExactPanicContract (mirTreesFrom body init) pre post panicCond :=
  totalExactPanicContract_of_dwp (ewp := mirDefaultWP) mirEffect_nonFault_nonempty
    fun x hx => dwp_cofix_of_wpCoalBounded fuel (h x hx)

/-- `wpMirNoCallBounded` establishes `PanicsWithPolicyOnlyIf` on `mirTreesFrom body init`. -/
theorem panicsWithPolicyOnlyIf_of_wpMirNoCallBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallBounded fuel body (init x)
        (PolicyOutcomeOk policy x (post x) (panicCond x))) :
    PanicsWithPolicyOnlyIf (mirTreesFrom body init) pre post panicCond policy :=
  panicsWithPolicyOnlyIf_of_dwlp (ewp := mirNoCallWP)
    fun x hx => dwlp_cofix_of_wpCoalBounded (h x hx)

/-- `wpMirNoCallBounded` establishes `PanicsOnlyIf` on `mirTreesFrom body init`. -/
theorem panicsOnlyIf_of_wpMirNoCallBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallBounded fuel body (init x) (PanicOutcomeOk (post x) (panicCond x))) :
    PanicsOnlyIf (mirTreesFrom body init) pre post panicCond :=
  panicsOnlyIf_of_dwlp (ewp := mirNoCallWP)
    fun x hx => dwlp_cofix_of_wpCoalBounded (h x hx)

/-- `wpMirNoCallBounded` establishes `NeverPanics` on `mirTreesFrom body init`. -/
theorem neverPanics_of_wpMirNoCallBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallBounded fuel body (init x) (fun out => ∃ r, out = .normal r ∧ post x r)) :
    NeverPanics (mirTreesFrom body init) pre post :=
  neverPanics_of_dwlp (ewp := mirNoCallWP)
    fun x hx => dwlp_cofix_of_wpCoalBounded (h x hx)

/--
`wpMirNoCallBounded` with the exact classifier establishes the total exact
policy contract on `mirTreesFrom body init`.
-/
theorem totalExactPolicyPanicContract_of_wpMirNoCallBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallBounded fuel body (init x)
        (ExactPolicyOutcome policy x (post x) (panicCond x))) :
    TotalExactPolicyPanicContract (mirTreesFrom body init) pre post panicCond policy :=
  totalExactPolicyPanicContract_of_dwp (ewp := mirNoCallWP) mirEffect_nonFault_nonempty
    fun x hx => dwp_cofix_of_wpCoalBounded fuel (h x hx)

/--
`wpMirNoCallBounded` with the exact classifier establishes the total exact
panic contract on `mirTreesFrom body init`.
-/
theorem totalExactPanicContract_of_wpMirNoCallBounded (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallBounded fuel body (init x) (ExactPanicOutcome (post x) (panicCond x))) :
    TotalExactPanicContract (mirTreesFrom body init) pre post panicCond :=
  totalExactPanicContract_of_dwp (ewp := mirNoCallWP) mirEffect_nonFault_nonempty
    fun x hx => dwp_cofix_of_wpCoalBounded fuel (h x hx)

/-! Single-pass symbolic evaluators of `Anneal.Rustc.V2026_06_01.SymbolicEval`. -/

/-- `wpMirNoCallSym` establishes `PanicsWithPolicyOnlyIf` on `mirTreesFrom body init`. -/
theorem panicsWithPolicyOnlyIf_of_wpMirNoCallSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallSym fuel body (init x) (PolicyOutcomeOk policy x (post x) (panicCond x))) :
    PanicsWithPolicyOnlyIf (mirTreesFrom body init) pre post panicCond policy :=
  panicsWithPolicyOnlyIf_of_wpMirNoCallBounded fuel fun x hx =>
    (wpMirNoCallSym_eq_wpMirNoCallBounded fuel body (init x) _) ▸ h x hx

/-- `wpMirNoCallSym` establishes `PanicsOnlyIf` on `mirTreesFrom body init`. -/
theorem panicsOnlyIf_of_wpMirNoCallSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallSym fuel body (init x) (PanicOutcomeOk (post x) (panicCond x))) :
    PanicsOnlyIf (mirTreesFrom body init) pre post panicCond :=
  panicsOnlyIf_of_wpMirNoCallBounded fuel fun x hx =>
    (wpMirNoCallSym_eq_wpMirNoCallBounded fuel body (init x) _) ▸ h x hx

/-- `wpMirNoCallSym` establishes `NeverPanics` on `mirTreesFrom body init`. -/
theorem neverPanics_of_wpMirNoCallSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallSym fuel body (init x) (fun out => ∃ r, out = .normal r ∧ post x r)) :
    NeverPanics (mirTreesFrom body init) pre post :=
  neverPanics_of_wpMirNoCallBounded fuel fun x hx =>
    (wpMirNoCallSym_eq_wpMirNoCallBounded fuel body (init x) _) ▸ h x hx

/--
`wpMirNoCallSym` with the exact classifier establishes the total exact policy
contract on `mirTreesFrom body init`.
-/
theorem totalExactPolicyPanicContract_of_wpMirNoCallSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallSym fuel body (init x) (ExactPolicyOutcome policy x (post x) (panicCond x))) :
    TotalExactPolicyPanicContract (mirTreesFrom body init) pre post panicCond policy :=
  totalExactPolicyPanicContract_of_wpMirNoCallBounded fuel fun x hx =>
    (wpMirNoCallSym_eq_wpMirNoCallBounded fuel body (init x) _) ▸ h x hx

/--
`wpMirNoCallSym` with the exact classifier establishes the total exact panic
contract on `mirTreesFrom body init`.
-/
theorem totalExactPanicContract_of_wpMirNoCallSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirNoCallSym fuel body (init x) (ExactPanicOutcome (post x) (panicCond x))) :
    TotalExactPanicContract (mirTreesFrom body init) pre post panicCond :=
  totalExactPanicContract_of_wpMirNoCallBounded fuel fun x hx =>
    (wpMirNoCallSym_eq_wpMirNoCallBounded fuel body (init x) _) ▸ h x hx

/-- `wpMirSym` establishes `PanicsWithPolicyOnlyIf` on `mirTreesFrom body init`. -/
theorem panicsWithPolicyOnlyIf_of_wpMirSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirSym fuel body (init x) (PolicyOutcomeOk policy x (post x) (panicCond x))) :
    PanicsWithPolicyOnlyIf (mirTreesFrom body init) pre post panicCond policy :=
  panicsWithPolicyOnlyIf_of_wpMirBounded fuel fun x hx =>
    (wpMirSym_eq_wpMirBounded fuel body (init x) _) ▸ h x hx

/-- `wpMirSym` establishes `PanicsOnlyIf` on `mirTreesFrom body init`. -/
theorem panicsOnlyIf_of_wpMirSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirSym fuel body (init x) (PanicOutcomeOk (post x) (panicCond x))) :
    PanicsOnlyIf (mirTreesFrom body init) pre post panicCond :=
  panicsOnlyIf_of_wpMirBounded fuel fun x hx =>
    (wpMirSym_eq_wpMirBounded fuel body (init x) _) ▸ h x hx

/-- `wpMirSym` establishes `NeverPanics` on `mirTreesFrom body init`. -/
theorem neverPanics_of_wpMirSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirSym fuel body (init x) (fun out => ∃ r, out = .normal r ∧ post x r)) :
    NeverPanics (mirTreesFrom body init) pre post :=
  neverPanics_of_wpMirBounded fuel fun x hx =>
    (wpMirSym_eq_wpMirBounded fuel body (init x) _) ▸ h x hx

/--
`wpMirSym` with the exact classifier establishes the total exact policy contract
on `mirTreesFrom body init`.
-/
theorem totalExactPolicyPanicContract_of_wpMirSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirSym fuel body (init x) (ExactPolicyOutcome policy x (post x) (panicCond x))) :
    TotalExactPolicyPanicContract (mirTreesFrom body init) pre post panicCond policy :=
  totalExactPolicyPanicContract_of_wpMirBounded fuel fun x hx =>
    (wpMirSym_eq_wpMirBounded fuel body (init x) _) ▸ h x hx

/--
`wpMirSym` with the exact classifier establishes the total exact panic contract
on `mirTreesFrom body init`.
-/
theorem totalExactPanicContract_of_wpMirSym (fuel : Nat)
    (h : ∀ x, pre x →
      wpMirSym fuel body (init x) (ExactPanicOutcome (post x) (panicCond x))) :
    TotalExactPanicContract (mirTreesFrom body init) pre post panicCond :=
  totalExactPanicContract_of_wpMirBounded fuel fun x hx =>
    (wpMirSym_eq_wpMirBounded fuel body (init x) _) ▸ h x hx

end MirAdequacy

/-! ### Closed and handled trees -/

section ClosedAdequacy

variable {Inp : Type w} {tree : Inp → ITree MirClosedEffect MirOutcome}
  {pre : Inp → Prop} {post : Inp → MirReturn → Prop} {panicCond : Inp → Prop}
  {policy : AbortPolicy Inp}

/--
On closed MIR trees `PanicsWithPolicyOnlyIf` is exactly `DWLP mirClosedWP` with
the policy classifier.
-/
theorem panicsWithPolicyOnlyIf_iff_dwlp_mirClosedWP :
    PanicsWithPolicyOnlyIf tree pre post panicCond policy ↔
      ∀ x, pre x →
        DWLP mirClosedWP (tree x)
          (fun out _ => PolicyOutcomeOk policy x (post x) (panicCond x) out) PUnit.unit :=
  ⟨fun h x hx => dwlp_mirClosedWP_of_treeSafe_reachesRet (h x hx).1 (h x hx).2,
   panicsWithPolicyOnlyIf_of_dwlp⟩

/-- On closed MIR trees `PanicsOnlyIf` is exactly `DWLP mirClosedWP` with the panic classifier. -/
theorem panicsOnlyIf_iff_dwlp_mirClosedWP :
    PanicsOnlyIf tree pre post panicCond ↔
      ∀ x, pre x →
        DWLP mirClosedWP (tree x)
          (fun out _ => PanicOutcomeOk (post x) (panicCond x) out) PUnit.unit :=
  ⟨fun h x hx => dwlp_mirClosedWP_of_treeSafe_reachesRet (h x hx).1 (h x hx).2,
   panicsOnlyIf_of_dwlp⟩

/-- Closed MIR trees have deterministic outcomes. -/
theorem mirClosed_deterministicRet {R : Type} (t : ITree MirClosedEffect R) :
    DeterministicRet t :=
  deterministicRet_of_deterministicAnswers t

private theorem dwp_mirClosedWP_of_reaches {R : Type} {t u : ITree MirClosedEffect R}
    {tr : List (Event MirClosedEffect)} {r : R} {Q : R → Prop}
    (h_reach : Reaches t tr u) (hu : u.observe = .ret r) (hQ : Q r) :
    DWP mirClosedWP t (fun r' _ => Q r') PUnit.unit := by
  induction h_reach with
  | refl =>
    rw [DWP.unfold_eq, hu]
    exact hQ
  | tau hTau _ ih =>
    rw [DWP.unfold_eq, hTau]
    exact ih hu
  | @vis x _ i k _ hVis hnf o _ ih =>
    rw [DWP.unfold_eq, hVis]
    cases i with
    | inl _ => exact False.elim (hnf trivial)
    | inr obs =>
      cases obs with
      | emit _ =>
        cases o
        exact ih hu

/--
Because every non-fault request of `MirClosedEffect` has singleton answer type
`PUnit`, reaching a return satisfying `Q` already establishes total correctness
`DWP mirClosedWP`.
-/
theorem dwp_mirClosedWP_of_reachesRet {R : Type} {t : ITree MirClosedEffect R}
    {tr : List (Event MirClosedEffect)} {r : R} {Q : R → Prop}
    (hr : ReachesRet t tr r) (hQ : Q r) :
    DWP mirClosedWP t (fun r' _ => Q r') PUnit.unit :=
  let ⟨_, h_reach, hu⟩ := hr
  dwp_mirClosedWP_of_reaches h_reach hu hQ

/--
On `MirClosedEffect`, `DWP mirClosedWP` is equivalent to the existence of a
completed execution satisfying the postcondition.
-/
theorem dwp_mirClosedWP_iff_exists_reachesRet {R : Type} (t : ITree MirClosedEffect R)
    (Q : R → Prop) :
    DWP mirClosedWP t (fun r _ => Q r) PUnit.unit ↔ ∃ tr r, ReachesRet t tr r ∧ Q r :=
  ⟨exists_reachesRet_of_dwp mirClosedEffect_nonFault_nonempty,
   fun ⟨_, _, hr, hQ⟩ => dwp_mirClosedWP_of_reachesRet hr hQ⟩

/--
On closed MIR trees an exact panic-or-abort contract makes the panic and the
abort condition mutually exclusive on `pre`.
-/
theorem mirClosed_exactPanicAbortContract_conds_disjoint {abortCond : Inp → Prop}
    {x : Inp} (h : ExactPanicAbortContract tree pre post panicCond abortCond)
    (hx : pre x) : ¬ (panicCond x ∧ abortCond x) :=
  h.conds_disjoint_of_deterministic hx (mirClosed_deterministicRet (tree x))

/--
On closed MIR trees an exact policy contract makes the panic condition and the
abort condition of the policy mutually exclusive on `pre`.
-/
theorem mirClosed_exactPolicyPanicContract_conds_disjoint {x : Inp}
    (h : ExactPolicyPanicContract tree pre post panicCond policy) (hx : pre x) :
    ¬ (panicCond x ∧ policy.allowsAbort x) :=
  h.conds_disjoint_of_deterministic hx (mirClosed_deterministicRet (tree x))

/--
On closed MIR trees an exact policy contract with `waiveAbortUnchecked` has no
normally returning execution on `pre`.
-/
theorem mirClosed_not_returns_of_exactPolicy_waiveAbortUnchecked {x : Inp}
    {tr : List (Event MirClosedEffect)} {r : MirReturn}
    (h : ExactPolicyPanicContract tree pre post panicCond .waiveAbortUnchecked)
    (hx : pre x) : ¬ ReachesRet (tree x) tr (.normal r) :=
  h.not_returns_of_waiveAbortUnchecked hx (mirClosed_deterministicRet (tree x))

end ClosedAdequacy

/-- Handler link for partial correctness: a handler satisfying `C` discharges `mirModularWP C`. -/
private theorem handleMirExternalCalls_links_dwlp
    (C : CallContract MirCallReq (fun _ => MirCallAns))
    (hdl : ExternalCallHandler) (hEnv : envSatisfiesContract C hdl) :
    ∀ (i : MirEffect.I) (Q : MirEffect.O i → PUnit → Prop) (u : PUnit),
      (mirModularWP C).wp i Q u →
      DWLP mirClosedWP (handleMirExternalCalls hdl i) Q u
  | .inl (.fail _), _, .unit, h_wp => False.elim h_wp
  | .inr (.inl (.emit _)), _, .unit, h_wp => DWLP.vis (DWLP.ret h_wp)
  | .inr (.inr (.call req)), Q, .unit, h_wp => hEnv req Q h_wp.1 h_wp.2

/--
A handler implements `C` totally when, on every request satisfying `C.pre`, it
is fault-free, terminates, and answers within `C.post`.
-/
def _root_.Trusted.VerificationResult.MirCallContract.holdsTotallyOn
    (C : MirCallContract) (hdl : ExternalCallHandler) : Prop :=
  ∀ req : MirCallReq, C.pre req →
    DWP mirClosedWP (hdl req) (fun ans _ => C.post req ans) PUnit.unit

/-- A total implementation of `C` is an implementation of `C`. -/
theorem holdsOn_of_holdsTotallyOn {C : MirCallContract} {hdl : ExternalCallHandler}
    (h : C.holdsTotallyOn hdl) : C.holdsOn hdl :=
  fun req hPre => dwlp_pure_adequacy (h req hPre).toDWLP

/-- A total implementation of `C` has a completed execution on every request satisfying `C.pre`. -/
theorem exists_reachesRet_of_holdsTotallyOn {C : MirCallContract}
    {hdl : ExternalCallHandler} (h : C.holdsTotallyOn hdl) {req : MirCallReq}
    (hPre : C.pre req) :
    ∃ tr ans, ReachesRet (hdl req) tr ans ∧ C.post req ans :=
  exists_reachesRet_of_dwp mirClosedEffect_nonFault_nonempty (h req hPre)

/--
Handler link for total correctness: a total implementation of `C` discharges
`mirModularWP C`.
-/
private theorem handleMirExternalCalls_links_dwp
    (C : MirCallContract) (hdl : ExternalCallHandler) (hTot : C.holdsTotallyOn hdl) :
    ∀ (i : MirEffect.I) (Q : MirEffect.O i → PUnit → Prop) (u : PUnit),
      (mirModularWP C.toCallContract).wp i Q u →
      DWP mirClosedWP (handleMirExternalCalls hdl i) Q u
  | .inl (.fail _), _, .unit, h_wp => False.elim h_wp
  | .inr (.inl (.emit _)), _, .unit, h_wp => DWP.vis (DWP.ret h_wp)
  | .inr (.inr (.call req)), _, .unit, h_wp =>
    DWP.mono (fun ans _ hPost => h_wp.2 ans hPost) (hTot req h_wp.1)

/-- Total-correctness soundness of the symbolic modular evaluator `wpMirModularSym`. -/
theorem dwp_of_wpMirModularSym {C : MirCallContract} {fuel : Nat} {body : CapturedMir}
    {s : MachineState} {Q : MirOutcome → Prop}
    (h : wpMirModularSym C fuel body s Q) :
    DWP (mirModularWP C.toCallContract) (mirTree body s) (fun out _ => Q out) PUnit.unit :=
  dwp_cofix_of_wpCoalBounded fuel
    ((wpMirExecModularSym_eq_wpCoalBounded C fuel body (.running s) Q) ▸ h)

/-- Total-correctness soundness of the symbolic call-free evaluator `wpMirNoCallSym`. -/
theorem dwp_of_wpMirNoCallSym {fuel : Nat} {body : CapturedMir} {s : MachineState}
    {Q : MirOutcome → Prop} (h : wpMirNoCallSym fuel body s Q) :
    DWP mirNoCallWP (mirTree body s) (fun out _ => Q out) PUnit.unit := by
  rw [wpMirNoCallSym_eq_wpMirNoCallBounded] at h
  exact dwp_cofix_of_wpCoalBounded fuel h

section ModularAdequacy

variable {body : CapturedMir} {callees : List CapturedMir}
  {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
  {panicCond : MirInput → Prop} {policy : AbortPolicy MirInput}

/--
`DWLP (mirModularWP C)` on the open tree of `body` establishes the
rely–guarantee policy contract against every handler implementing `C`.
-/
theorem mirModularPanicsWithPolicyOnlyIf_of_dwlp (C : MirCallContract)
    (h : ∀ x, pre x →
      DWLP (mirModularWP C.toCallContract) (mirStatefulTrees body callees x)
        (fun out _ => PolicyOutcomeOk policy x (post x) (panicCond x) out) PUnit.unit) :
    MirModularPanicsWithPolicyOnlyIf body C.holdsOn pre post panicCond policy callees :=
  fun hdl hOn =>
    panicsWithPolicyOnlyIf_of_dwlp (ewp := mirClosedWP) fun x hx =>
      dwlp_interp (handleMirExternalCalls hdl)
        (handleMirExternalCalls_links_dwlp C.toCallContract hdl
          (envSatisfiesContract_of_holdsOn C hdl hOn))
        (h x hx)

/--
`DWLP (mirModularWP C)` on the open tree of `body` establishes the
rely–guarantee only-if contract against every handler implementing `C`.
-/
theorem mirModularPanicsOnlyIf_of_dwlp (C : MirCallContract)
    (h : ∀ x, pre x →
      DWLP (mirModularWP C.toCallContract) (mirStatefulTrees body callees x)
        (fun out _ => PanicOutcomeOk (post x) (panicCond x) out) PUnit.unit) :
    MirModularPanicsOnlyIf body C.holdsOn pre post panicCond callees :=
  fun hdl hOn =>
    panicsOnlyIf_of_dwlp (ewp := mirClosedWP) fun x hx =>
      dwlp_interp (handleMirExternalCalls hdl)
        (handleMirExternalCalls_links_dwlp C.toCallContract hdl
          (envSatisfiesContract_of_holdsOn C hdl hOn))
        (h x hx)

/--
`wpMirModularBounded` establishes the rely–guarantee policy contract against
every handler implementing `C`.
-/
theorem mirModularPanicsWithPolicyOnlyIf_of_wpMirModularBounded (C : MirCallContract)
    (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularBounded fuel C.toCallContract body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (PolicyOutcomeOk policy x (post x) (panicCond x))) :
    MirModularPanicsWithPolicyOnlyIf body C.holdsOn pre post panicCond policy callees :=
  mirModularPanicsWithPolicyOnlyIf_of_dwlp C
    fun x hx => dwlp_cofix_of_wpCoalBounded (h x hx)

/--
`wpMirModularBounded` establishes the rely–guarantee only-if contract against
every handler implementing `C`.
-/
theorem mirModularPanicsOnlyIf_of_wpMirModularBounded (C : MirCallContract)
    (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularBounded fuel C.toCallContract body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (PanicOutcomeOk (post x) (panicCond x))) :
    MirModularPanicsOnlyIf body C.holdsOn pre post panicCond callees :=
  mirModularPanicsOnlyIf_of_dwlp C
    fun x hx => dwlp_cofix_of_wpCoalBounded (h x hx)

/--
Exact composition: `DWP (mirModularWP C)` with the exact classifier on the open
tree of `body`, linked with a total implementation of `C`, establishes the total
exact policy contract of the handled trees.
-/
theorem mirHandled_totalExactPolicyPanicContract_of_dwp (C : MirCallContract)
    {hdl : ExternalCallHandler} (hTot : C.holdsTotallyOn hdl)
    (h : ∀ x, pre x →
      DWP (mirModularWP C.toCallContract) (mirStatefulTrees body callees x)
        (fun out _ => ExactPolicyOutcome policy x (post x) (panicCond x) out)
        PUnit.unit) :
    TotalExactPolicyPanicContract (mirHandledTrees body hdl callees) pre post panicCond
      policy :=
  totalExactPolicyPanicContract_of_dwp (ewp := mirClosedWP)
    mirClosedEffect_nonFault_nonempty fun x hx =>
      dwp_interp (handleMirExternalCalls hdl)
        (handleMirExternalCalls_links_dwp C hdl hTot) (h x hx)

/--
Exact composition from the bounded modular evaluator: `wpMirModularBounded` with
the exact classifier, linked with a total implementation of `C`, establishes the
total exact policy contract of the handled trees.
-/
theorem mirHandled_totalExactPolicyPanicContract_of_wpMirModularBounded
    (C : MirCallContract) {hdl : ExternalCallHandler} (hTot : C.holdsTotallyOn hdl)
    (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularBounded fuel C.toCallContract body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (ExactPolicyOutcome policy x (post x) (panicCond x))) :
    TotalExactPolicyPanicContract (mirHandledTrees body hdl callees) pre post panicCond
      policy :=
  mirHandled_totalExactPolicyPanicContract_of_dwp C hTot
    fun x hx => dwp_cofix_of_wpCoalBounded fuel (h x hx)

/--
`wpMirModularSym` establishes the rely–guarantee policy contract against every
handler implementing `C`.
-/
theorem mirModularPanicsWithPolicyOnlyIf_of_wpMirModularSym (C : MirCallContract)
    (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularSym C fuel body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (PolicyOutcomeOk policy x (post x) (panicCond x))) :
    MirModularPanicsWithPolicyOnlyIf body C.holdsOn pre post panicCond policy callees :=
  mirModularPanicsWithPolicyOnlyIf_of_wpMirModularBounded C fuel fun x hx => by
    rw [wpMirModularBounded, ← wpMirExecModularSym_eq_wpCoalBounded]
    exact h x hx

/--
`wpMirModularSym` establishes the rely–guarantee only-if contract against every
handler implementing `C`.
-/
theorem mirModularPanicsOnlyIf_of_wpMirModularSym (C : MirCallContract)
    (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularSym C fuel body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (PanicOutcomeOk (post x) (panicCond x))) :
    MirModularPanicsOnlyIf body C.holdsOn pre post panicCond callees :=
  mirModularPanicsOnlyIf_of_wpMirModularBounded C fuel fun x hx => by
    rw [wpMirModularBounded, ← wpMirExecModularSym_eq_wpCoalBounded]
    exact h x hx

/--
Exact composition from the symbolic modular evaluator: `wpMirModularSym` with
the exact classifier, linked with a total implementation of `C`, establishes the
total exact policy contract of the handled trees.
-/
theorem mirHandled_totalExactPolicyPanicContract_of_wpMirModularSym
    (C : MirCallContract) {hdl : ExternalCallHandler} (hTot : C.holdsTotallyOn hdl)
    (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularSym C fuel body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (ExactPolicyOutcome policy x (post x) (panicCond x))) :
    TotalExactPolicyPanicContract (mirHandledTrees body hdl callees) pre post panicCond
      policy :=
  mirHandled_totalExactPolicyPanicContract_of_wpMirModularBounded C hTot fuel
    fun x hx => by
      rw [wpMirModularBounded, ← wpMirExecModularSym_eq_wpCoalBounded]
      exact h x hx

/-- `DWLP (mirModularWP C)` establishes rely–guarantee `NeverPanics`. -/
theorem mirModularNeverPanics_of_dwlp (C : MirCallContract)
    (h : ∀ x, pre x →
      DWLP (mirModularWP C.toCallContract) (mirStatefulTrees body callees x)
        (fun out _ => ∃ r, out = .normal r ∧ post x r) PUnit.unit) :
    MirModularNeverPanics body C.holdsOn pre post callees :=
  fun hdl hOn =>
    neverPanics_of_dwlp (ewp := mirClosedWP) fun x hx =>
      dwlp_interp (handleMirExternalCalls hdl)
        (handleMirExternalCalls_links_dwlp C.toCallContract hdl
          (envSatisfiesContract_of_holdsOn C hdl hOn))
        (h x hx)

/-- `wpMirModularBounded` establishes rely–guarantee `NeverPanics`. -/
theorem mirModularNeverPanics_of_wpMirModularBounded (C : MirCallContract) (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularBounded fuel C.toCallContract body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (fun out => ∃ r, out = .normal r ∧ post x r)) :
    MirModularNeverPanics body C.holdsOn pre post callees :=
  mirModularNeverPanics_of_dwlp C
    fun x hx => dwlp_cofix_of_wpCoalBounded (h x hx)

/-- `wpMirModularSym` establishes rely–guarantee `NeverPanics`. -/
theorem mirModularNeverPanics_of_wpMirModularSym (C : MirCallContract) (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularSym C fuel body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (fun out => ∃ r, out = .normal r ∧ post x r)) :
    MirModularNeverPanics body C.holdsOn pre post callees :=
  mirModularNeverPanics_of_wpMirModularBounded C fuel fun x hx => by
    rw [wpMirModularBounded, ← wpMirExecModularSym_eq_wpCoalBounded]
    exact h x hx

/-- Exact unwinding composition from `DWP (mirModularWP C)`. -/
theorem mirHandled_totalExactPanicContract_of_dwp (C : MirCallContract)
    {hdl : ExternalCallHandler} (hTot : C.holdsTotallyOn hdl)
    (h : ∀ x, pre x →
      DWP (mirModularWP C.toCallContract) (mirStatefulTrees body callees x)
        (fun out _ => ExactPanicOutcome (post x) (panicCond x) out) PUnit.unit) :
    TotalExactPanicContract (mirHandledTrees body hdl callees) pre post panicCond :=
  totalExactPolicyPanicContract_forbidAbort_iff.1
    (mirHandled_totalExactPolicyPanicContract_of_dwp C hTot fun x hx =>
      DWP.mono (fun out _ hOut =>
        (exactPolicyOutcome_forbidAbort_iff x (post x) (panicCond x) out).2 hOut) (h x hx))

/-- Exact unwinding composition from `wpMirModularBounded`. -/
theorem mirHandled_totalExactPanicContract_of_wpMirModularBounded (C : MirCallContract)
    {hdl : ExternalCallHandler} (hTot : C.holdsTotallyOn hdl) (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularBounded fuel C.toCallContract body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (ExactPanicOutcome (post x) (panicCond x))) :
    TotalExactPanicContract (mirHandledTrees body hdl callees) pre post panicCond :=
  mirHandled_totalExactPanicContract_of_dwp C hTot
    fun x hx => dwp_cofix_of_wpCoalBounded fuel (h x hx)

/-- Exact unwinding composition from `wpMirModularSym`. -/
theorem mirHandled_totalExactPanicContract_of_wpMirModularSym (C : MirCallContract)
    {hdl : ExternalCallHandler} (hTot : C.holdsTotallyOn hdl) (fuel : Nat)
    (h : ∀ x : MirInput, pre x →
      wpMirModularSym C fuel body
        (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)
        (ExactPanicOutcome (post x) (panicCond x))) :
    TotalExactPanicContract (mirHandledTrees body hdl callees) pre post panicCond :=
  mirHandled_totalExactPanicContract_of_wpMirModularBounded C hTot fuel fun x hx => by
    rw [wpMirModularBounded, ← wpMirExecModularSym_eq_wpCoalBounded]
    exact h x hx

end ModularAdequacy

/-! ## 5. Panic Call Contracts and Caller–Callee Composition -/

/--
Panic contract of an external callee, stated on call requests. `pre` is the
caller's obligation at the call site, `post` constrains a normal return,
`panicCond` over-approximates the requests on which the callee may unwind, and
`panicMemInv` constrains the memory the callee presents when it unwinds.

Reference (The Rust Reference, "Call expressions"):
<https://doc.rust-lang.org/1.98.0/reference/expressions/call-expr.html>

> "If the function eventually returns, then the expression completes."
-/
structure PanicMirCallContract : Type where
  /-- Obligation of the caller at the call site. -/
  pre : MirCallReq → Prop := fun _ => True
  /-- Guarantee on a normal return with value `retVal` and memory `memAfter`. -/
  post : MirCallReq → Value → Memory → Prop := fun _ _ _ => True
  /-- The callee unwinds only on requests satisfying `panicCond`. -/
  panicCond : MirCallReq → Prop := fun _ => False
  /-- Invariant of the memory presented to the caller on unwind. -/
  panicMemInv : MirCallReq → Memory → Prop := fun _ _ => True

namespace PanicMirCallContract

/--
Lower a panic call contract to a `MirCallContract` under an abort policy: a
return satisfies `post`, an unwind implies `panicCond` and `panicMemInv`, and an
abort is accepted only as far as `policy` allows.
-/
def toPolicyMirCallContract (P : PanicMirCallContract)
    (policy : AbortPolicy MirCallReq) : MirCallContract where
  pre := P.pre
  post req ans :=
    match ans with
    | .returned retVal memAfter => P.post req retVal memAfter
    | .panicked memAfter => P.panicCond req ∧ P.panicMemInv req memAfter
    | .aborted => policy.allowsAbort req

/-- Lower a panic call contract to a `MirCallContract` that forbids aborts. -/
def toMirCallContract (P : PanicMirCallContract) : MirCallContract :=
  P.toPolicyMirCallContract .forbidAbort

/--
Lower a panic call contract to the exact `MirCallContract` under an abort
policy: the kind of answer is determined by `panicCond` and by the abort
condition of `policy`, which exclude each other.
-/
def toExactPolicyMirCallContract (P : PanicMirCallContract)
    (policy : AbortPolicy MirCallReq) : MirCallContract where
  pre := P.pre
  post req ans :=
    match ans with
    | .returned retVal memAfter =>
      ¬ P.panicCond req ∧ ¬ policy.allowsAbort req ∧ P.post req retVal memAfter
    | .panicked memAfter =>
      (P.panicCond req ∧ ¬ policy.allowsAbort req) ∧ P.panicMemInv req memAfter
    | .aborted => policy.allowsAbort req ∧ ¬ P.panicCond req

/--
Strengthen a panic call contract with `callFramePreserved`: on return and on
unwind the callee hands back the caller's `callees`, `callStack`,
`activeCallee`, `activeProtectors`, and existing `fnPtrs`.
-/
def withFramePreserved (P : PanicMirCallContract) : PanicMirCallContract where
  pre := P.pre
  post req retVal memAfter :=
    P.post req retVal memAfter ∧ callFramePreserved req.memory memAfter
  panicCond := P.panicCond
  panicMemInv req memAfter :=
    P.panicMemInv req memAfter ∧ callFramePreserved req.memory memAfter

/--
Strengthen a panic call contract with `callFramePreserved` and with
preservation of `traitImpls`. `callFramePreserved` alone leaves `traitImpls`
unconstrained, so a first call could register a `TraitImplEntry` that makes
`lookupCallee` resolve the target of a later call to a body in `callees`.
-/
def withTraitsPreserved (P : PanicMirCallContract) : PanicMirCallContract where
  pre := P.pre
  post req retVal memAfter :=
    P.post req retVal memAfter ∧ callFrameAndTraitsPreserved req.memory memAfter
  panicCond := P.panicCond
  panicMemInv req memAfter :=
    P.panicMemInv req memAfter ∧ callFrameAndTraitsPreserved req.memory memAfter

variable (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)

@[simp]
theorem toPolicyMirCallContract_pre (req : MirCallReq) :
    (P.toPolicyMirCallContract policy).pre req ↔ P.pre req :=
  Iff.rfl

@[simp]
theorem toPolicyMirCallContract_post_returned (req : MirCallReq) (retVal : Value)
    (memAfter : Memory) :
    (P.toPolicyMirCallContract policy).post req (.returned retVal memAfter) ↔
      P.post req retVal memAfter :=
  Iff.rfl

@[simp]
theorem toPolicyMirCallContract_post_panicked (req : MirCallReq) (memAfter : Memory) :
    (P.toPolicyMirCallContract policy).post req (.panicked memAfter) ↔
      P.panicCond req ∧ P.panicMemInv req memAfter :=
  Iff.rfl

@[simp]
theorem toPolicyMirCallContract_post_aborted (req : MirCallReq) :
    (P.toPolicyMirCallContract policy).post req .aborted ↔ policy.allowsAbort req :=
  Iff.rfl

/-- The contract that forbids aborts never accepts `MirCallAns.aborted`. -/
theorem not_toMirCallContract_post_aborted (req : MirCallReq) :
    ¬ P.toMirCallContract.post req .aborted :=
  fun h => h

/-- The exact contract refines the only-if contract with the same policy. -/
theorem toPolicy_post_of_toExactPolicy_post {req : MirCallReq} {ans : MirCallAns}
    (h : (P.toExactPolicyMirCallContract policy).post req ans) :
    (P.toPolicyMirCallContract policy).post req ans := by
  cases ans with
  | returned retVal memAfter => exact h.2.2
  | panicked memAfter => exact ⟨h.1.1, h.2⟩
  | aborted => exact h.1

/-- The only-if contract is monotone in the abort policy. -/
theorem toPolicy_post_mono {policy policy' : AbortPolicy MirCallReq}
    (hLe : policy ≤ policy') {req : MirCallReq} {ans : MirCallAns}
    (h : (P.toPolicyMirCallContract policy).post req ans) :
    (P.toPolicyMirCallContract policy').post req ans := by
  cases ans with
  | returned retVal memAfter => exact h
  | panicked memAfter => exact h
  | aborted => exact hLe req h

/-- Strengthening with trait preservation refines the original contract. -/
theorem toPolicy_post_of_withTraitsPreserved {req : MirCallReq} {ans : MirCallAns}
    (h : (P.withTraitsPreserved.toPolicyMirCallContract policy).post req ans) :
    (P.toPolicyMirCallContract policy).post req ans := by
  cases ans with
  | returned retVal memAfter => exact h.1
  | panicked memAfter => exact ⟨h.1, h.2.1⟩
  | aborted => exact h

/-- Strengthening with frame preservation refines the original contract. -/
theorem toPolicy_post_of_withFramePreserved {req : MirCallReq} {ans : MirCallAns}
    (h : (P.withFramePreserved.toPolicyMirCallContract policy).post req ans) :
    (P.toPolicyMirCallContract policy).post req ans := by
  cases ans with
  | returned retVal memAfter => exact h.1
  | panicked memAfter => exact ⟨h.1, h.2.1⟩
  | aborted => exact h

/-- Trait preservation implies frame preservation. -/
theorem withFramePreserved_post_of_withTraitsPreserved {req : MirCallReq}
    {ans : MirCallAns}
    (h : (P.withTraitsPreserved.toPolicyMirCallContract policy).post req ans) :
    (P.withFramePreserved.toPolicyMirCallContract policy).post req ans := by
  cases ans with
  | returned retVal memAfter => exact ⟨h.1, h.2.1⟩
  | panicked memAfter => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | aborted => exact h

/-- A return accepted by a trait-preserving contract preserves the call frame and `traitImpls`. -/
theorem callFrameAndTraitsPreserved_of_returned {req : MirCallReq} {retVal : Value}
    {memAfter : Memory}
    (h : (P.withTraitsPreserved.toPolicyMirCallContract policy).post req
      (.returned retVal memAfter)) :
    callFrameAndTraitsPreserved req.memory memAfter :=
  h.2

/-- An unwind accepted by a trait-preserving contract preserves the call frame and `traitImpls`. -/
theorem callFrameAndTraitsPreserved_of_panicked {req : MirCallReq} {memAfter : Memory}
    (h : (P.withTraitsPreserved.toPolicyMirCallContract policy).post req
      (.panicked memAfter)) :
    callFrameAndTraitsPreserved req.memory memAfter :=
  h.2.2

/-- Trait preservation on an exact policy contract refines the un-strengthened exact contract. -/
theorem toExactPolicy_post_of_withTraitsPreserved {req : MirCallReq} {ans : MirCallAns}
    (h : (P.withTraitsPreserved.toExactPolicyMirCallContract policy).post req ans) :
    (P.toExactPolicyMirCallContract policy).post req ans := by
  cases ans with
  | returned retVal memAfter => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | panicked memAfter => exact ⟨h.1, h.2.1⟩
  | aborted => exact h

/--
A return accepted by a trait-preserving exact policy contract preserves frame
and `traitImpls`.
-/
theorem callFrameAndTraitsPreserved_of_toExactPolicy_returned {req : MirCallReq}
    {retVal : Value} {memAfter : Memory}
    (h : (P.withTraitsPreserved.toExactPolicyMirCallContract policy).post req
      (.returned retVal memAfter)) :
    callFrameAndTraitsPreserved req.memory memAfter :=
  h.2.2.2

/--
An unwind accepted by a trait-preserving exact policy contract preserves frame
and `traitImpls`.
-/
theorem callFrameAndTraitsPreserved_of_toExactPolicy_panicked {req : MirCallReq}
    {memAfter : Memory}
    (h : (P.withTraitsPreserved.toExactPolicyMirCallContract policy).post req
      (.panicked memAfter)) :
    callFrameAndTraitsPreserved req.memory memAfter :=
  h.2.2

/-- A return accepted by a frame-preserving contract preserves the call frame. -/
theorem callFramePreserved_of_returned {req : MirCallReq} {retVal : Value}
    {memAfter : Memory}
    (h : (P.withFramePreserved.toPolicyMirCallContract policy).post req
      (.returned retVal memAfter)) :
    callFramePreserved req.memory memAfter :=
  h.2

/-- An unwind accepted by a frame-preserving contract preserves the call frame. -/
theorem callFramePreserved_of_panicked {req : MirCallReq} {memAfter : Memory}
    (h : (P.withFramePreserved.toPolicyMirCallContract policy).post req
      (.panicked memAfter)) :
    callFramePreserved req.memory memAfter :=
  h.2.2

variable {P} {policy}

theorem holdsOn_toPolicy_of_holdsOn_toExactPolicy {hdl : ExternalCallHandler}
    (h : (P.toExactPolicyMirCallContract policy).holdsOn hdl) :
    (P.toPolicyMirCallContract policy).holdsOn hdl :=
  fun req hPre =>
    ⟨(h req hPre).1, fun tr ans hr =>
      P.toPolicy_post_of_toExactPolicy_post policy ((h req hPre).2 tr ans hr)⟩

theorem holdsOn_toPolicy_mono {policy' : AbortPolicy MirCallReq}
    {hdl : ExternalCallHandler} (hLe : policy ≤ policy')
    (h : (P.toPolicyMirCallContract policy).holdsOn hdl) :
    (P.toPolicyMirCallContract policy').holdsOn hdl :=
  fun req hPre =>
    ⟨(h req hPre).1, fun tr ans hr => P.toPolicy_post_mono hLe ((h req hPre).2 tr ans hr)⟩

theorem holdsOn_of_holdsOn_withTraitsPreserved {hdl : ExternalCallHandler}
    (h : (P.withTraitsPreserved.toPolicyMirCallContract policy).holdsOn hdl) :
    (P.toPolicyMirCallContract policy).holdsOn hdl :=
  fun req hPre =>
    ⟨(h req hPre).1, fun tr ans hr =>
      P.toPolicy_post_of_withTraitsPreserved policy ((h req hPre).2 tr ans hr)⟩

/--
Under the exact contract, the panic condition and the abort condition of the
policy exclude each other on every request whose handler tree completes.
-/
theorem not_panicCond_and_allowsAbort_of_holdsOn_toExactPolicy
    {hdl : ExternalCallHandler} {req : MirCallReq} {tr : List (Event MirClosedEffect)}
    {ans : MirCallAns}
    (h : (P.toExactPolicyMirCallContract policy).holdsOn hdl) (hPre : P.pre req)
    (hr : ReachesRet (hdl req) tr ans) :
    ¬ (P.panicCond req ∧ policy.allowsAbort req) := by
  rintro ⟨hp, ha⟩
  have hPost := (h req hPre).2 tr ans hr
  cases ans with
  | returned retVal memAfter => exact hPost.1 hp
  | panicked memAfter => exact hPost.1.2 ha
  | aborted => exact hPost.2 hp

/--
The unconditional waiver is inconsistent with a normally returning handler under
the exact contract.
-/
theorem not_holdsOn_toExactPolicy_waiveAbortUnchecked_of_returns
    {hdl : ExternalCallHandler} {req : MirCallReq} {tr : List (Event MirClosedEffect)}
    {retVal : Value} {memAfter : Memory} (hPre : P.pre req)
    (hr : ReachesRet (hdl req) tr (.returned retVal memAfter)) :
    ¬ (P.toExactPolicyMirCallContract .waiveAbortUnchecked).holdsOn hdl :=
  fun h => ((h req hPre).2 tr _ hr).2.1 trivial

/--
The unconditional waiver is inconsistent with an unwinding handler under the
exact contract.
-/
theorem not_holdsOn_toExactPolicy_waiveAbortUnchecked_of_panics
    {hdl : ExternalCallHandler} {req : MirCallReq} {tr : List (Event MirClosedEffect)}
    {memAfter : Memory} (hPre : P.pre req)
    (hr : ReachesRet (hdl req) tr (.panicked memAfter)) :
    ¬ (P.toExactPolicyMirCallContract .waiveAbortUnchecked).holdsOn hdl :=
  fun h => ((h req hPre).2 tr _ hr).1.2 trivial

/--
Call rule of the modular transformer for a panic call contract: the caller
establishes `pre` and continues from each kind of answer under the matching
assumption.
-/
theorem mirModularWP_call_iff (P : PanicMirCallContract)
    (policy : AbortPolicy MirCallReq) (req : MirCallReq)
    (Q : MirCallAns → PUnit → Prop) :
    (mirModularWP (P.toPolicyMirCallContract policy).toCallContract).wp
        (.inr (.inr (.call req))) Q PUnit.unit ↔
      P.pre req ∧
        (∀ retVal memAfter, P.post req retVal memAfter →
          Q (.returned retVal memAfter) PUnit.unit) ∧
        (∀ memAfter, P.panicCond req → P.panicMemInv req memAfter →
          Q (.panicked memAfter) PUnit.unit) ∧
        (policy.allowsAbort req → Q .aborted PUnit.unit) := by
  constructor
  · rintro ⟨hPre, hAll⟩
    exact ⟨hPre, fun retVal memAfter hp => hAll (.returned retVal memAfter) hp,
      fun memAfter hc hi => hAll (.panicked memAfter) ⟨hc, hi⟩,
      fun ha => hAll .aborted ha⟩
  · rintro ⟨hPre, hRet, hPanic, hAbort⟩
    refine ⟨hPre, fun resp hp => ?_⟩
    cases resp with
    | returned retVal memAfter => exact hRet retVal memAfter hp
    | panicked memAfter => exact hPanic memAfter hp.1 hp.2
    | aborted => exact hAbort hp

end PanicMirCallContract

/-! ### The answer a linked callee presents -/

@[simp]
theorem outcomeToCallAns_normal (memFallback : Memory) (retVal : Value) (mem' : Memory) :
    outcomeToCallAns memFallback (.normal (retVal, mem')) = .returned retVal mem' :=
  rfl

/-- A panicking callee outcome is presented with the fallback memory. -/
@[simp]
theorem outcomeToCallAns_panic (memFallback : Memory) :
    outcomeToCallAns memFallback .panic = .panicked memFallback :=
  rfl

@[simp]
theorem outcomeToCallAns_abort (memFallback : Memory) :
    outcomeToCallAns memFallback .abort = .aborted :=
  rfl

/--
The policy call contract of the answer a linked callee presents for outcome
`out`, as the policy classifier of `out`. The unwind invariant is evaluated at
the request memory, because `outcomeToCallAns` presents `req.memory` on panic.
-/
theorem PanicMirCallContract.toPolicy_post_outcomeToCallAns_iff
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq) (req : MirCallReq)
    (out : MirOutcome) :
    (P.toPolicyMirCallContract policy).post req (outcomeToCallAns req.memory out) ↔
      PolicyOutcomeOk policy req (fun r => P.post req r.1 r.2)
        (P.panicCond req ∧ P.panicMemInv req req.memory) out := by
  cases out with
  | normal r => exact Iff.rfl
  | panic => exact Iff.rfl
  | abort => exact Iff.rfl

/-- Exact policy call contract of `outcomeToCallAns req.memory out` as `ExactPolicyOutcome`. -/
theorem PanicMirCallContract.toExactPolicy_post_outcomeToCallAns_iff
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq) (req : MirCallReq)
    (out : MirOutcome)
    (hPanicInv : P.panicCond req → P.panicMemInv req req.memory) :
    (P.toExactPolicyMirCallContract policy).post req (outcomeToCallAns req.memory out) ↔
      ExactPolicyOutcome policy req (fun r => P.post req r.1 r.2) (P.panicCond req) out := by
  cases out with
  | normal r => exact Iff.rfl
  | panic =>
    exact ⟨fun h => h.1, fun h => ⟨h, hPanicInv h.1⟩⟩
  | abort => exact Iff.rfl

/-- `outcomeToRestoredCallAns` on a normal return restores the caller's frame and trait table. -/
@[simp]
theorem outcomeToRestoredCallAns_normal (callerMem : Memory) (retVal : Value) (mem' : Memory) :
    outcomeToRestoredCallAns callerMem (.normal (retVal, mem')) =
      .returned retVal (restoreCallerMemoryFrame callerMem mem') :=
  rfl

/-- `outcomeToRestoredCallAns` also presents `callerMem` on panic. -/
@[simp]
theorem outcomeToRestoredCallAns_panic (callerMem : Memory) :
    outcomeToRestoredCallAns callerMem .panic = .panicked callerMem :=
  rfl

@[simp]
theorem outcomeToRestoredCallAns_abort (callerMem : Memory) :
    outcomeToRestoredCallAns callerMem .abort = .aborted :=
  rfl

/--
The lowered call contract of the frame-restored answer
`outcomeToRestoredCallAns req.memory out`, as an outcome classifier on the
isolated callee: a return is judged on the memory with the caller's frame
restored, and a panic presents `req.memory`.
-/
theorem PanicMirCallContract.toPolicy_post_outcomeToRestoredCallAns_iff
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq) (req : MirCallReq)
    (out : MirOutcome) :
    (P.toPolicyMirCallContract policy).post req
        (outcomeToRestoredCallAns req.memory out) ↔
      PolicyOutcomeOk policy req
        (fun r => P.post req r.1 (restoreCallerMemoryFrame req.memory r.2))
        (P.panicCond req ∧ P.panicMemInv req req.memory) out := by
  cases out with
  | normal r => exact Iff.rfl
  | panic => exact Iff.rfl
  | abort => exact Iff.rfl

section AnyAnswer

variable {E : Effect.{u}} {R A B : Type u}

/--
Transformer that accepts every request and quantifies over all of its answers.
Its `DWLP` constrains the returned values of a tree without requiring fault
freedom.
-/
def anyAnswerWP (E : Effect.{u}) : EffectWP E where
  wp _ Q s := ∀ o, Q o s
  mono h_imp h_wp := fun o => h_imp o _ (h_wp o)

/-- A postcondition that holds of every value holds under `anyAnswerWP`. -/
theorem dwlp_anyAnswerWP_of_forall (t : ITree E R) {Q : R → PUnit → Prop}
    (hQ : ∀ r s, Q r s) (s : PUnit) : DWLP (anyAnswerWP E) t Q s := by
  refine DWLP.coinduct (fun _ _ => True) ?_ trivial
  intro x s₀ _
  cases x.observe with
  | ret r => exact hQ r s₀
  | tau _ => trivial
  | vis _ _ => exact fun _ => trivial

private theorem dwlp_anyAnswerWP_reaches [FaultEffect E] {t u : ITree E R}
    {tr : List (Event E)} {Q : R → PUnit → Prop}
    (h_reach : Reaches t tr u) (h : DWLP (anyAnswerWP E) t Q PUnit.unit) :
    DWLP (anyAnswerWP E) u Q PUnit.unit := by
  induction h_reach with
  | refl => exact h
  | tau ht _ ih => rw [DWLP.unfold_eq, ht] at h; exact ih h
  | vis hv _ o _ ih => rw [DWLP.unfold_eq, hv] at h; exact ih (h o)

/-- `DWLP (anyAnswerWP E)` holds of every returned value, on faulting trees too. -/
theorem reachesRet_of_dwlp_anyAnswerWP [FaultEffect E] {t : ITree E R}
    {Q : R → Prop} {tr : List (Event E)} {r : R}
    (h : DWLP (anyAnswerWP E) t (fun r _ => Q r) PUnit.unit)
    (hr : ReachesRet t tr r) : Q r := by
  obtain ⟨u, h_reach, h_ret⟩ := hr
  have hu := dwlp_anyAnswerWP_reaches h_reach h
  rw [DWLP.unfold_eq, h_ret] at hu
  exact hu

/-- Every value returned by `t >>= fun a => pure (f a)` is in the image of `f`. -/
theorem exists_eq_of_reachesRet_bind_pure [FaultEffect E] {t : ITree E A} {f : A → B}
    {tr : List (Event E)} {b : B}
    (hr : ReachesRet (t >>= fun a => (pure (f a) : ITree E B)) tr b) :
    ∃ a, b = f a :=
  have hD : DWLP (anyAnswerWP E) (t >>= fun a => (pure (f a) : ITree E B))
      (fun b _ => ∃ a, b = f a) PUnit.unit :=
    DWLP.bind (dwlp_anyAnswerWP_of_forall t (fun a _ => DWLP.ret ⟨a, rfl⟩) PUnit.unit)
  reachesRet_of_dwlp_anyAnswerWP (Q := fun b => ∃ a, b = f a) hD hr

end AnyAnswer

/-- Every answer of a closed callee tree is `outcomeToCallAns` of some callee outcome. -/
theorem closeMirTreeAsCallAns_reachesRet_eq {memFallback : Memory}
    {t : ITree MirEffect MirOutcome} {tr : List (Event MirClosedEffect)}
    {ans : MirCallAns}
    (hr : ReachesRet (closeMirTreeAsCallAns memFallback t) tr ans) :
    ∃ out, ans = outcomeToCallAns memFallback out :=
  exists_eq_of_reachesRet_bind_pure hr

/--
A closed callee tree unwinds with the fallback memory: `MirOutcome.panic`
carries no `Memory`, so whatever the callee wrote before panicking is absent
from the answer.
-/
theorem closeMirTreeAsCallAns_panicked_memory_eq {memFallback : Memory}
    {t : ITree MirEffect MirOutcome} {tr : List (Event MirClosedEffect)}
    {memAfter : Memory}
    (hr : ReachesRet (closeMirTreeAsCallAns memFallback t) tr (.panicked memAfter)) :
    memAfter = memFallback := by
  obtain ⟨out, hOut⟩ := closeMirTreeAsCallAns_reachesRet_eq hr
  cases out with
  | normal r => nomatch hOut
  | panic => injection hOut
  | abort => nomatch hOut

/-- `linkCalleeHandler` runs the callee on requests that target it. -/
theorem linkCalleeHandler_of_defPath_eq (calleeBody : CapturedMir)
    (fallback : ExternalCallHandler) {req : MirCallReq}
    (hEq : req.defPath = calleeBody.defPath) :
    linkCalleeHandler calleeBody fallback req =
      closeMirTreeAsCallAns req.memory
        (mirStatefulTree calleeBody req.args req.memory) := by
  unfold linkCalleeHandler
  split
  · rfl
  · next hNe => exact False.elim (hNe hEq)

/-- `linkCalleeHandler` defers to the fallback handler on every other request. -/
theorem linkCalleeHandler_of_defPath_ne (calleeBody : CapturedMir)
    (fallback : ExternalCallHandler) {req : MirCallReq}
    (hNe : req.defPath ≠ calleeBody.defPath) :
    linkCalleeHandler calleeBody fallback req = fallback req := by
  unfold linkCalleeHandler
  split
  · next hEq => exact False.elim (hNe hEq)
  · rfl

/--
Pre-panic memory rollback boundary of modular linking. When a linked callee
unwinds, `linkCalleeHandler` presents the caller with exactly `req.memory`, the
memory at the call site. A caller's `UnwindAction.cleanup` block therefore runs
on the pre-call memory, whereas the same callee inlined through `Memory.callees`
unwinds into the cleanup block with every write it performed before panicking
(for example through a `&mut` argument).
-/
theorem linkCalleeHandler_panicked_memory_eq_request_memory (calleeBody : CapturedMir)
    (fallback : ExternalCallHandler) {req : MirCallReq}
    {tr : List (Event MirClosedEffect)} {memAfter : Memory}
    (hEq : req.defPath = calleeBody.defPath)
    (hr : ReachesRet (linkCalleeHandler calleeBody fallback req) tr (.panicked memAfter)) :
    memAfter = req.memory := by
  rw [linkCalleeHandler_of_defPath_eq calleeBody fallback hEq] at hr
  exact closeMirTreeAsCallAns_panicked_memory_eq hr

/--
A linked callee satisfies the unwind invariant `memAfter = req.memory` whatever
it wrote before panicking, so this invariant says nothing about the callee's
writes.
-/
theorem holdsOn_linkCalleeHandler_panicMemInv_request_memory
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    (calleeBody : CapturedMir) (fallback : ExternalCallHandler)
    (hTarget : ∀ req, P.pre req → req.defPath = calleeBody.defPath)
    (h : (P.toPolicyMirCallContract policy).holdsOn
      (linkCalleeHandler calleeBody fallback)) :
    ({ P with panicMemInv := fun req memAfter => memAfter = req.memory }
        |>.toPolicyMirCallContract policy).holdsOn
      (linkCalleeHandler calleeBody fallback) := by
  intro req hPre
  refine ⟨(h req hPre).1, fun tr ans hr => ?_⟩
  have hPost := (h req hPre).2 tr ans hr
  cases ans with
  | returned retVal memAfter => exact hPost
  | panicked memAfter =>
    exact ⟨hPost.1, linkCalleeHandler_panicked_memory_eq_request_memory calleeBody
      fallback (hTarget req hPre) hr⟩
  | aborted => exact hPost

/--
Every answer of `closeMirTreeRestoringFrame` is `outcomeToRestoredCallAns` of
some callee outcome.
-/
theorem closeMirTreeRestoringFrame_reachesRet_eq {callerMem : Memory}
    {t : ITree MirEffect MirOutcome} {tr : List (Event MirClosedEffect)}
    {ans : MirCallAns}
    (hr : ReachesRet (closeMirTreeRestoringFrame callerMem t) tr ans) :
    ∃ out, ans = outcomeToRestoredCallAns callerMem out :=
  exists_eq_of_reachesRet_bind_pure hr

/--
Frame-restoring callee linking (`closeMirTreeRestoringFrame`) exhibits the same
pre-panic memory rollback boundary: `.panic` carries no `Memory`, so the answer
always presents `callerMem`.
-/
theorem closeMirTreeRestoringFrame_panicked_memory_eq {callerMem : Memory}
    {t : ITree MirEffect MirOutcome} {tr : List (Event MirClosedEffect)}
    {memAfter : Memory}
    (hr : ReachesRet (closeMirTreeRestoringFrame callerMem t) tr (.panicked memAfter)) :
    memAfter = callerMem := by
  obtain ⟨out, hOut⟩ := closeMirTreeRestoringFrame_reachesRet_eq hr
  cases out with
  | normal r => nomatch hOut
  | panic => injection hOut
  | abort => nomatch hOut

theorem linkCalleeWithCalleesHandler_of_defPath_eq (calleeBody : CapturedMir)
    (calleeCallees : List CapturedMir) (fallback : ExternalCallHandler) {req : MirCallReq}
    (hEq : req.defPath = calleeBody.defPath) :
    linkCalleeWithCalleesHandler calleeBody calleeCallees fallback req =
      closeMirTreeRestoringFrame req.memory
        (mirExternalCalleeTree calleeBody req.args req.memory calleeCallees) := by
  unfold linkCalleeWithCalleesHandler
  split
  · rfl
  · next hNe => exact False.elim (hNe hEq)

theorem linkCalleeWithCalleesHandler_of_defPath_ne (calleeBody : CapturedMir)
    (calleeCallees : List CapturedMir) (fallback : ExternalCallHandler) {req : MirCallReq}
    (hNe : req.defPath ≠ calleeBody.defPath) :
    linkCalleeWithCalleesHandler calleeBody calleeCallees fallback req = fallback req := by
  unfold linkCalleeWithCalleesHandler
  split
  · next hEq => exact False.elim (hNe hEq)
  · rfl

/--
Pre-panic memory rollback boundary for `linkCalleeWithCalleesHandler`: on
unwind, the caller receives `req.memory` regardless of pre-panic mutations.
-/
theorem linkCalleeWithCalleesHandler_panicked_memory_eq_request_memory
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler) {req : MirCallReq}
    {tr : List (Event MirClosedEffect)} {memAfter : Memory}
    (hEq : req.defPath = calleeBody.defPath)
    (hr : ReachesRet (linkCalleeWithCalleesHandler calleeBody calleeCallees fallback req)
      tr (.panicked memAfter)) :
    memAfter = req.memory := by
  rw [linkCalleeWithCalleesHandler_of_defPath_eq calleeBody calleeCallees fallback hEq] at hr
  exact closeMirTreeRestoringFrame_panicked_memory_eq hr

/-! ### Verified callees as handlers -/

private theorem failUnlinkedCalls_links_dwlp :
    ∀ (i : MirEffect.I) (Q : MirEffect.O i → PUnit → Prop) (u : PUnit),
      mirNoCallWP.wp i Q u →
      DWLP mirClosedWP (failUnlinkedCalls i) Q u
  | .inl (.fail _), _, .unit, h_wp => False.elim h_wp
  | .inr (.inl (.emit _)), _, .unit, h_wp => DWLP.vis (DWLP.ret h_wp)
  | .inr (.inr (.call _)), _, .unit, h_wp => False.elim h_wp

private theorem failUnlinkedCalls_links_dwp :
    ∀ (i : MirEffect.I) (Q : MirEffect.O i → PUnit → Prop) (u : PUnit),
      mirNoCallWP.wp i Q u →
      DWP mirClosedWP (failUnlinkedCalls i) Q u
  | .inl (.fail _), _, .unit, h_wp => False.elim h_wp
  | .inr (.inl (.emit _)), _, .unit, h_wp => DWP.vis (DWP.ret h_wp)
  | .inr (.inr (.call _)), _, .unit, h_wp => False.elim h_wp

/--
Closed trees of a callee on call requests: the tree of `calleeBody` from
`(req.args, req.memory)` with every nested unlinked call failing closed. This is
the tree `linkCalleeHandler` runs before converting the outcome to an answer.
-/
def mirClosedCalleeTrees (calleeBody : CapturedMir) :
    MirCallReq → ITree MirClosedEffect MirOutcome :=
  fun req =>
    ITree.interp failUnlinkedCalls (mirStatefulTree calleeBody req.args req.memory)

section ClosedCallee

variable {calleeBody : CapturedMir} {pre : MirCallReq → Prop}
  {post : MirCallReq → MirReturn → Prop} {panicCond : MirCallReq → Prop}
  {policy : AbortPolicy MirCallReq}

/--
`DWLP mirNoCallWP` on the open callee tree establishes the policy contract of
the closed callee trees.
-/
theorem mirClosedCalleeTrees_panicsWithPolicyOnlyIf_of_dwlp
    (h : ∀ req, pre req →
      DWLP mirNoCallWP (mirStatefulTree calleeBody req.args req.memory)
        (fun out _ => PolicyOutcomeOk policy req (post req) (panicCond req) out)
        PUnit.unit) :
    PanicsWithPolicyOnlyIf (mirClosedCalleeTrees calleeBody) pre post panicCond policy :=
  panicsWithPolicyOnlyIf_of_dwlp (ewp := mirClosedWP) fun req hPre =>
    dwlp_interp failUnlinkedCalls failUnlinkedCalls_links_dwlp (h req hPre)

/-- `wpMirNoCallBounded` establishes the policy contract of the closed callee trees. -/
theorem mirClosedCalleeTrees_panicsWithPolicyOnlyIf_of_wpMirNoCallBounded (fuel : Nat)
    (h : ∀ req, pre req →
      wpMirNoCallBounded fuel calleeBody
        (initMachineStateWithMemory calleeBody req.args req.memory)
        (PolicyOutcomeOk policy req (post req) (panicCond req))) :
    PanicsWithPolicyOnlyIf (mirClosedCalleeTrees calleeBody) pre post panicCond policy :=
  mirClosedCalleeTrees_panicsWithPolicyOnlyIf_of_dwlp
    fun req hPre => dwlp_cofix_of_wpCoalBounded (h req hPre)

/-- `wpMirNoCallBounded` establishes the only-if contract of the closed callee trees. -/
theorem mirClosedCalleeTrees_panicsOnlyIf_of_wpMirNoCallBounded (fuel : Nat)
    (h : ∀ req, pre req →
      wpMirNoCallBounded fuel calleeBody
        (initMachineStateWithMemory calleeBody req.args req.memory)
        (PanicOutcomeOk (post req) (panicCond req))) :
    PanicsOnlyIf (mirClosedCalleeTrees calleeBody) pre post panicCond :=
  panicsOnlyIf_of_dwlp (ewp := mirClosedWP) fun req hPre =>
    dwlp_interp failUnlinkedCalls failUnlinkedCalls_links_dwlp
      (dwlp_cofix_of_wpCoalBounded (h req hPre))

/-- `wpMirNoCallSym` establishes the policy contract of the closed callee trees. -/
theorem mirClosedCalleeTrees_panicsWithPolicyOnlyIf_of_wpMirNoCallSym (fuel : Nat)
    (h : ∀ req, pre req →
      wpMirNoCallSym fuel calleeBody
        (initMachineStateWithMemory calleeBody req.args req.memory)
        (PolicyOutcomeOk policy req (post req) (panicCond req))) :
    PanicsWithPolicyOnlyIf (mirClosedCalleeTrees calleeBody) pre post panicCond policy :=
  mirClosedCalleeTrees_panicsWithPolicyOnlyIf_of_wpMirNoCallBounded fuel fun req hPre =>
    (wpMirNoCallSym_eq_wpMirNoCallBounded fuel calleeBody _ _) ▸ h req hPre

/-- `wpMirNoCallSym` establishes the only-if contract of the closed callee trees. -/
theorem mirClosedCalleeTrees_panicsOnlyIf_of_wpMirNoCallSym (fuel : Nat)
    (h : ∀ req, pre req →
      wpMirNoCallSym fuel calleeBody
        (initMachineStateWithMemory calleeBody req.args req.memory)
        (PanicOutcomeOk (post req) (panicCond req))) :
    PanicsOnlyIf (mirClosedCalleeTrees calleeBody) pre post panicCond :=
  mirClosedCalleeTrees_panicsOnlyIf_of_wpMirNoCallBounded fuel fun req hPre =>
    (wpMirNoCallSym_eq_wpMirNoCallBounded fuel calleeBody _ _) ▸ h req hPre

end ClosedCallee

/--
A callee whose closed trees satisfy the policy contract of `P` induces a
`linkCalleeHandler` that implements the lowered call contract. The callee's
unwind obligation is `panicMemInv` at the request memory, the memory
`outcomeToCallAns` presents on panic. Requests that do not target `calleeBody`
are the fallback handler's obligation.
-/
theorem holdsOn_linkCalleeHandler_of_panicsWithPolicyOnlyIf
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    (calleeBody : CapturedMir) (fallback : ExternalCallHandler)
    (hCallee : PanicsWithPolicyOnlyIf (mirClosedCalleeTrees calleeBody)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 r.2)
      (fun req => P.panicCond req ∧ P.panicMemInv req req.memory) policy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      TreeSafe (fallback req) ∧
        ∀ tr ans, ReachesRet (fallback req) tr ans →
          (P.toPolicyMirCallContract policy).post req ans) :
    (P.toPolicyMirCallContract policy).holdsOn
      (linkCalleeHandler calleeBody fallback) := by
  intro req hPre
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeHandler_of_defPath_eq calleeBody fallback hEq]
    have hC := hCallee req ⟨hPre, hEq⟩
    have hD : DWLP mirClosedWP
        (closeMirTreeAsCallAns req.memory
          (mirStatefulTree calleeBody req.args req.memory))
        (fun ans _ => (P.toPolicyMirCallContract policy).post req ans) PUnit.unit := by
      unfold closeMirTreeAsCallAns
      apply DWLP.bind
      exact dwlp_mirClosedWP_of_treeSafe_reachesRet hC.1 fun tr out hr =>
        DWLP.ret ((P.toPolicy_post_outcomeToCallAns_iff policy req out).2 (hC.2 tr out hr))
    exact dwlp_pure_adequacy hD
  · rw [linkCalleeHandler_of_defPath_ne calleeBody fallback hEq]
    exact hFallback req hPre hEq

/--
Variant of `holdsOn_linkCalleeHandler_of_panicsWithPolicyOnlyIf` for a contract
whose `pre` already pins the callee, so no fallback obligation remains.
-/
theorem holdsOn_linkCalleeHandler_of_pre_targets
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    (calleeBody : CapturedMir) (fallback : ExternalCallHandler)
    (hTarget : ∀ req, P.pre req → req.defPath = calleeBody.defPath)
    (hCallee : PanicsWithPolicyOnlyIf (mirClosedCalleeTrees calleeBody) P.pre
      (fun req r => P.post req r.1 r.2)
      (fun req => P.panicCond req ∧ P.panicMemInv req req.memory) policy) :
    (P.toPolicyMirCallContract policy).holdsOn
      (linkCalleeHandler calleeBody fallback) :=
  holdsOn_linkCalleeHandler_of_panicsWithPolicyOnlyIf P policy calleeBody fallback
    (hCallee.mono (fun _ h => h.1) (fun _ _ _ hv => hv) (fun _ _ hp => hp)
      (AbortPolicy.le_of_eq rfl))
    (fun req hPre hNe => False.elim (hNe (hTarget req hPre)))

/--
A callee that satisfies `C` totally on its own requests, linked over a fallback
handler that satisfies `C` totally on the others, implements `C` totally.
-/
theorem holdsTotallyOn_linkCalleeHandler (C : MirCallContract)
    (calleeBody : CapturedMir) (fallback : ExternalCallHandler)
    (hCallee : ∀ req, C.pre req → req.defPath = calleeBody.defPath →
      DWP mirNoCallWP (mirStatefulTree calleeBody req.args req.memory)
        (fun out _ => C.post req (outcomeToCallAns req.memory out)) PUnit.unit)
    (hFallback : ∀ req, C.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req) (fun ans _ => C.post req ans) PUnit.unit) :
    C.holdsTotallyOn (linkCalleeHandler calleeBody fallback) := by
  intro req hPre
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeHandler_of_defPath_eq calleeBody fallback hEq]
    unfold closeMirTreeAsCallAns
    apply DWP.bind
    exact DWP.mono (fun _ _ hq => DWP.ret hq)
      (dwp_interp failUnlinkedCalls failUnlinkedCalls_links_dwp (hCallee req hPre hEq))
  · rw [linkCalleeHandler_of_defPath_ne calleeBody fallback hEq]
    exact hFallback req hPre hEq

/-- `holdsTotallyOn_linkCalleeHandler` from the bounded call-free evaluator. -/
theorem holdsTotallyOn_linkCalleeHandler_of_wpMirNoCallBounded (C : MirCallContract)
    (calleeBody : CapturedMir) (fallback : ExternalCallHandler) (fuel : Nat)
    (hTarget : ∀ req, C.pre req → req.defPath = calleeBody.defPath)
    (hCallee : ∀ req, C.pre req →
      wpMirNoCallBounded fuel calleeBody
        (initMachineStateWithMemory calleeBody req.args req.memory)
        (fun out => C.post req (outcomeToCallAns req.memory out))) :
    C.holdsTotallyOn (linkCalleeHandler calleeBody fallback) :=
  holdsTotallyOn_linkCalleeHandler C calleeBody fallback
    (fun req hPre _ => dwp_cofix_of_wpCoalBounded fuel (hCallee req hPre))
    (fun req hPre hNe => False.elim (hNe (hTarget req hPre)))

/-- `holdsTotallyOn_linkCalleeHandler` from the symbolic call-free evaluator. -/
theorem holdsTotallyOn_linkCalleeHandler_of_wpMirNoCallSym (C : MirCallContract)
    (calleeBody : CapturedMir) (fallback : ExternalCallHandler) (fuel : Nat)
    (hTarget : ∀ req, C.pre req → req.defPath = calleeBody.defPath)
    (hCallee : ∀ req, C.pre req →
      wpMirNoCallSym fuel calleeBody
        (initMachineStateWithMemory calleeBody req.args req.memory)
        (fun out => C.post req (outcomeToCallAns req.memory out))) :
    C.holdsTotallyOn (linkCalleeHandler calleeBody fallback) :=
  holdsTotallyOn_linkCalleeHandler_of_wpMirNoCallBounded C calleeBody fallback fuel hTarget
    fun req hPre => (wpMirNoCallSym_eq_wpMirNoCallBounded fuel calleeBody _ _) ▸ hCallee req hPre

/--
Contract-level total linking: a callee whose closed trees satisfy
`TotalExactPolicyPanicContract` (with `panicMemInv` holding on `req.memory`)
induces a `linkCalleeHandler` that satisfies `toExactPolicyMirCallContract`
totally, without dropping down to raw `DWP mirNoCallWP`.
-/
theorem holdsTotallyOn_linkCalleeHandler_of_totalExactPolicy
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    (calleeBody : CapturedMir) (fallback : ExternalCallHandler)
    (hPanicInv : ∀ req, P.pre req → req.defPath = calleeBody.defPath →
      P.panicCond req → P.panicMemInv req req.memory)
    (hCallee : TotalExactPolicyPanicContract (mirClosedCalleeTrees calleeBody)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 r.2) P.panicCond policy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req)
        (fun ans _ => (P.toExactPolicyMirCallContract policy).post req ans) PUnit.unit) :
    (P.toExactPolicyMirCallContract policy).holdsTotallyOn
      (linkCalleeHandler calleeBody fallback) := by
  intro req hPre
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeHandler_of_defPath_eq calleeBody fallback hEq]
    obtain ⟨tr, out, hr, hEx⟩ := hCallee.reaches_outcome ⟨hPre, hEq⟩
    unfold closeMirTreeAsCallAns
    apply DWP.bind
    exact dwp_mirClosedWP_of_reachesRet
      (Q := fun out' =>
        DWP mirClosedWP (pure (outcomeToCallAns req.memory out'))
          (fun ans _ => (P.toExactPolicyMirCallContract policy).post req ans) PUnit.unit)
      hr
      (DWP.ret ((P.toExactPolicy_post_outcomeToCallAns_iff policy req out
        (hPanicInv req hPre hEq)).2 hEx))
  · rw [linkCalleeHandler_of_defPath_ne calleeBody fallback hEq]
    exact hFallback req hPre hEq

/--
Closed trees of an isolated external callee (`mirExternalCalleeTree`), matching
the tree `linkCalleeWithCalleesHandler` runs before restoring the caller's frame.
-/
def mirExternalClosedCalleeTrees (calleeBody : CapturedMir)
    (calleeCallees : List CapturedMir := .nil) :
    MirCallReq → ITree MirClosedEffect MirOutcome :=
  fun req =>
    ITree.interp failUnlinkedCalls
      (mirExternalCalleeTree calleeBody req.args req.memory calleeCallees)

section ExternalClosedCallee

variable {calleeBody : CapturedMir} {calleeCallees : List CapturedMir}
  {pre : MirCallReq → Prop} {post : MirCallReq → MirReturn → Prop}
  {panicCond : MirCallReq → Prop} {policy : AbortPolicy MirCallReq}

/--
`DWLP mirNoCallWP` on the isolated callee tree establishes the policy contract
of the isolated closed callee trees.
-/
theorem mirExternalClosedCalleeTrees_panicsWithPolicyOnlyIf_of_dwlp
    (h : ∀ req, pre req →
      DWLP mirNoCallWP (mirExternalCalleeTree calleeBody req.args req.memory calleeCallees)
        (fun out _ => PolicyOutcomeOk policy req (post req) (panicCond req) out)
        PUnit.unit) :
    PanicsWithPolicyOnlyIf (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      pre post panicCond policy :=
  panicsWithPolicyOnlyIf_of_dwlp (ewp := mirClosedWP) fun req hPre =>
    dwlp_interp failUnlinkedCalls failUnlinkedCalls_links_dwlp (h req hPre)

/-- `wpMirNoCallBounded` establishes the policy contract of the isolated closed callee trees. -/
theorem mirExternalClosedCalleeTrees_panicsWithPolicyOnlyIf_of_wpMirNoCallBounded
    (fuel : Nat)
    (h : ∀ req, pre req →
      wpMirNoCallBounded fuel calleeBody
        (enterExternalCalleeState calleeBody req.args req.memory calleeCallees)
        (PolicyOutcomeOk policy req (post req) (panicCond req))) :
    PanicsWithPolicyOnlyIf (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      pre post panicCond policy :=
  mirExternalClosedCalleeTrees_panicsWithPolicyOnlyIf_of_dwlp
    fun req hPre => dwlp_cofix_of_wpCoalBounded (h req hPre)

/-- `wpMirNoCallSym` establishes the policy contract of the isolated closed callee trees. -/
theorem mirExternalClosedCalleeTrees_panicsWithPolicyOnlyIf_of_wpMirNoCallSym
    (fuel : Nat)
    (h : ∀ req, pre req →
      wpMirNoCallSym fuel calleeBody
        (enterExternalCalleeState calleeBody req.args req.memory calleeCallees)
        (PolicyOutcomeOk policy req (post req) (panicCond req))) :
    PanicsWithPolicyOnlyIf (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      pre post panicCond policy :=
  mirExternalClosedCalleeTrees_panicsWithPolicyOnlyIf_of_wpMirNoCallBounded fuel
    fun req hPre => (wpMirNoCallSym_eq_wpMirNoCallBounded fuel calleeBody _ _) ▸ h req hPre

/-- `wpMirNoCallBounded` establishes the only-if contract of the isolated closed callee trees. -/
theorem mirExternalClosedCalleeTrees_panicsOnlyIf_of_wpMirNoCallBounded (fuel : Nat)
    (h : ∀ req, pre req →
      wpMirNoCallBounded fuel calleeBody
        (enterExternalCalleeState calleeBody req.args req.memory calleeCallees)
        (PanicOutcomeOk (post req) (panicCond req))) :
    PanicsOnlyIf (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      pre post panicCond :=
  panicsOnlyIf_of_dwlp (ewp := mirClosedWP) fun req hPre =>
    dwlp_interp failUnlinkedCalls failUnlinkedCalls_links_dwlp
      (dwlp_cofix_of_wpCoalBounded (h req hPre))

/-- `wpMirNoCallSym` establishes the only-if contract of the isolated closed callee trees. -/
theorem mirExternalClosedCalleeTrees_panicsOnlyIf_of_wpMirNoCallSym (fuel : Nat)
    (h : ∀ req, pre req →
      wpMirNoCallSym fuel calleeBody
        (enterExternalCalleeState calleeBody req.args req.memory calleeCallees)
        (PanicOutcomeOk (post req) (panicCond req))) :
    PanicsOnlyIf (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      pre post panicCond :=
  mirExternalClosedCalleeTrees_panicsOnlyIf_of_wpMirNoCallBounded fuel fun req hPre =>
    (wpMirNoCallSym_eq_wpMirNoCallBounded fuel calleeBody _ _) ▸ h req hPre

end ExternalClosedCallee

/--
A callee whose isolated closed trees satisfy the frame-restored policy contract
of `P` induces a `linkCalleeWithCalleesHandler` implementing the lowered call
contract.
-/
theorem holdsOn_linkCalleeWithCalleesHandler_of_panicsWithPolicyOnlyIf
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler)
    (hCallee : PanicsWithPolicyOnlyIf (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 (restoreCallerMemoryFrame req.memory r.2))
      (fun req => P.panicCond req ∧ P.panicMemInv req req.memory) policy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      TreeSafe (fallback req) ∧
        ∀ tr ans, ReachesRet (fallback req) tr ans →
          (P.toPolicyMirCallContract policy).post req ans) :
    (P.toPolicyMirCallContract policy).holdsOn
      (linkCalleeWithCalleesHandler calleeBody calleeCallees fallback) := by
  intro req hPre
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeWithCalleesHandler_of_defPath_eq calleeBody calleeCallees fallback hEq]
    have hC := hCallee req ⟨hPre, hEq⟩
    have hD : DWLP mirClosedWP
        (closeMirTreeRestoringFrame req.memory
          (mirExternalCalleeTree calleeBody req.args req.memory calleeCallees))
        (fun ans _ => (P.toPolicyMirCallContract policy).post req ans) PUnit.unit := by
      unfold closeMirTreeRestoringFrame
      apply DWLP.bind
      exact dwlp_mirClosedWP_of_treeSafe_reachesRet hC.1 fun tr out hr => by
        have hOk := hC.2 tr out hr
        cases out with
        | normal r => exact DWLP.ret hOk
        | panic => exact DWLP.ret hOk
        | abort => exact DWLP.ret hOk
    exact dwlp_pure_adequacy hD
  · rw [linkCalleeWithCalleesHandler_of_defPath_ne calleeBody calleeCallees fallback hEq]
    exact hFallback req hPre hEq

/--
Total handler linking for `linkCalleeWithCalleesHandler`: handles arbitrary
caller `callStack` / `activeCallee` / `activeProtectors` and restores the
caller's call frame and `traitImpls` upon return.
-/
theorem holdsTotallyOn_linkCalleeWithCalleesHandler (C : MirCallContract)
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler)
    (hCallee : ∀ req, C.pre req → req.defPath = calleeBody.defPath →
      DWP mirNoCallWP
        (mirExternalCalleeTree calleeBody req.args req.memory calleeCallees)
        (fun out _ => C.post req (outcomeToRestoredCallAns req.memory out)) PUnit.unit)
    (hFallback : ∀ req, C.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req) (fun ans _ => C.post req ans) PUnit.unit) :
    C.holdsTotallyOn (linkCalleeWithCalleesHandler calleeBody calleeCallees fallback) := by
  intro req hPre
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeWithCalleesHandler_of_defPath_eq calleeBody calleeCallees fallback hEq]
    unfold closeMirTreeRestoringFrame
    apply DWP.bind
    exact DWP.mono (fun _ _ hq => DWP.ret hq)
      (dwp_interp failUnlinkedCalls failUnlinkedCalls_links_dwp (hCallee req hPre hEq))
  · rw [linkCalleeWithCalleesHandler_of_defPath_ne calleeBody calleeCallees fallback hEq]
    exact hFallback req hPre hEq

/-- `holdsTotallyOn_linkCalleeWithCalleesHandler` from `wpMirNoCallSym`. -/
theorem holdsTotallyOn_linkCalleeWithCalleesHandler_of_wpMirNoCallSym (C : MirCallContract)
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler) (fuel : Nat)
    (hTarget : ∀ req, C.pre req → req.defPath = calleeBody.defPath)
    (hCallee : ∀ req, C.pre req →
      wpMirNoCallSym fuel calleeBody
        (enterExternalCalleeState calleeBody req.args req.memory calleeCallees)
        (fun out => C.post req (outcomeToRestoredCallAns req.memory out))) :
    C.holdsTotallyOn (linkCalleeWithCalleesHandler calleeBody calleeCallees fallback) :=
  holdsTotallyOn_linkCalleeWithCalleesHandler C calleeBody calleeCallees fallback
    (fun req hPre _ => dwp_of_wpMirNoCallSym (hCallee req hPre))
    (fun req hPre hNe => False.elim (hNe (hTarget req hPre)))

/-! ### Horizontal composition -/

section Compose

variable {callerBody calleeBody : CapturedMir} {callees : List CapturedMir}
  {fallback : ExternalCallHandler}
  {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
  {panicCond : MirInput → Prop} {policy : AbortPolicy MirInput}

/--
Horizontal composition of policy contracts. A caller verified against every
handler implementing the lowered contract of `P`, linked through
`linkCalleeHandler` with a callee whose closed trees satisfy the policy contract
of `P`, satisfies its own policy contract: the linked system is fault-free on
every branch, and its panics and aborts are the ones the caller's contract
admits.
-/
theorem panicsWithPolicyOnlyIf_call_compose (P : PanicMirCallContract)
    (calleePolicy : AbortPolicy MirCallReq)
    (hCaller : MirModularPanicsWithPolicyOnlyIf callerBody
      (P.toPolicyMirCallContract calleePolicy).holdsOn pre post panicCond policy callees)
    (hCallee : PanicsWithPolicyOnlyIf (mirClosedCalleeTrees calleeBody)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 r.2)
      (fun req => P.panicCond req ∧ P.panicMemInv req req.memory) calleePolicy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      TreeSafe (fallback req) ∧
        ∀ tr ans, ReachesRet (fallback req) tr ans →
          (P.toPolicyMirCallContract calleePolicy).post req ans) :
    PanicsWithPolicyOnlyIf
      (mirHandledTrees callerBody (linkCalleeHandler calleeBody fallback) callees)
      pre post panicCond policy :=
  hCaller _
    (holdsOn_linkCalleeHandler_of_panicsWithPolicyOnlyIf P calleePolicy calleeBody
      fallback hCallee hFallback)

/--
Horizontal composition of unwinding panic contracts. A caller satisfying
`MirModularPanicsOnlyIf` against the lowered contract of `P`, linked with a
callee satisfying `PanicsOnlyIf` on its closed trees, satisfies `PanicsOnlyIf`:
the linked system is fault-free on every branch, never aborts, and panics only
under the caller's `panicCond`.
-/
theorem panicsOnlyIf_call_compose (P : PanicMirCallContract)
    (hCaller : MirModularPanicsOnlyIf callerBody P.toMirCallContract.holdsOn
      pre post panicCond callees)
    (hCallee : PanicsOnlyIf (mirClosedCalleeTrees calleeBody)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 r.2)
      (fun req => P.panicCond req ∧ P.panicMemInv req req.memory))
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      TreeSafe (fallback req) ∧
        ∀ tr ans, ReachesRet (fallback req) tr ans →
          P.toMirCallContract.post req ans) :
    PanicsOnlyIf
      (mirHandledTrees callerBody (linkCalleeHandler calleeBody fallback) callees)
      pre post panicCond :=
  hCaller _
    (holdsOn_linkCalleeHandler_of_panicsWithPolicyOnlyIf P .forbidAbort calleeBody
      fallback (panicsWithPolicyOnlyIf_forbidAbort_iff.2 hCallee) hFallback)

/--
Horizontal composition for a caller verified with the modular transformer:
`DWLP (mirModularWP …)` on the caller's open tree and a verified callee give the
policy contract of the linked system.
-/
theorem panicsWithPolicyOnlyIf_call_compose_of_dwlp (P : PanicMirCallContract)
    (calleePolicy : AbortPolicy MirCallReq)
    (hCaller : ∀ x, pre x →
      DWLP (mirModularWP (P.toPolicyMirCallContract calleePolicy).toCallContract)
        (mirStatefulTrees callerBody callees x)
        (fun out _ => PolicyOutcomeOk policy x (post x) (panicCond x) out) PUnit.unit)
    (hCallee : PanicsWithPolicyOnlyIf (mirClosedCalleeTrees calleeBody)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 r.2)
      (fun req => P.panicCond req ∧ P.panicMemInv req req.memory) calleePolicy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      TreeSafe (fallback req) ∧
        ∀ tr ans, ReachesRet (fallback req) tr ans →
          (P.toPolicyMirCallContract calleePolicy).post req ans) :
    PanicsWithPolicyOnlyIf
      (mirHandledTrees callerBody (linkCalleeHandler calleeBody fallback) callees)
      pre post panicCond policy :=
  panicsWithPolicyOnlyIf_call_compose P calleePolicy
    (mirModularPanicsWithPolicyOnlyIf_of_dwlp _ hCaller) hCallee hFallback

/--
Exact horizontal composition. A caller verified with `DWP (mirModularWP C)`
against the exact classifier, linked with a callee that implements `C` totally,
satisfies the total exact policy contract: besides fault freedom, the linked
system panics exactly under `panicCond`, aborts exactly under the abort
condition of the policy, and returns otherwise.
-/
theorem totalExactPolicyPanicContract_call_compose (C : MirCallContract)
    (hCaller : ∀ x, pre x →
      DWP (mirModularWP C.toCallContract) (mirStatefulTrees callerBody callees x)
        (fun out _ => ExactPolicyOutcome policy x (post x) (panicCond x) out)
        PUnit.unit)
    (hCallee : ∀ req, C.pre req → req.defPath = calleeBody.defPath →
      DWP mirNoCallWP (mirStatefulTree calleeBody req.args req.memory)
        (fun out _ => C.post req (outcomeToCallAns req.memory out)) PUnit.unit)
    (hFallback : ∀ req, C.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req) (fun ans _ => C.post req ans) PUnit.unit) :
    TotalExactPolicyPanicContract
      (mirHandledTrees callerBody (linkCalleeHandler calleeBody fallback) callees)
      pre post panicCond policy :=
  mirHandled_totalExactPolicyPanicContract_of_dwp C
    (holdsTotallyOn_linkCalleeHandler C calleeBody fallback hCallee hFallback) hCaller

/--
Contract-level exact horizontal composition: links a modularly verified caller
directly against a callee's `TotalExactPolicyPanicContract` on its closed trees.
-/
theorem totalExactPolicyPanicContract_call_compose_of_callee_contract
    (P : PanicMirCallContract) (calleePolicy : AbortPolicy MirCallReq)
    (hCaller : ∀ x, pre x →
      DWP (mirModularWP (P.toExactPolicyMirCallContract calleePolicy).toCallContract)
        (mirStatefulTrees callerBody callees x)
        (fun out _ => ExactPolicyOutcome policy x (post x) (panicCond x) out)
        PUnit.unit)
    (hPanicInv : ∀ req, P.pre req → req.defPath = calleeBody.defPath →
      P.panicCond req → P.panicMemInv req req.memory)
    (hCallee : TotalExactPolicyPanicContract (mirClosedCalleeTrees calleeBody)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 r.2) P.panicCond calleePolicy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req)
        (fun ans _ => (P.toExactPolicyMirCallContract calleePolicy).post req ans)
        PUnit.unit) :
    TotalExactPolicyPanicContract
      (mirHandledTrees callerBody (linkCalleeHandler calleeBody fallback) callees)
      pre post panicCond policy :=
  mirHandled_totalExactPolicyPanicContract_of_dwp
    (P.toExactPolicyMirCallContract calleePolicy)
    (holdsTotallyOn_linkCalleeHandler_of_totalExactPolicy P calleePolicy calleeBody
      fallback hPanicInv hCallee hFallback)
    hCaller

/-- Exact unwinding horizontal composition specializing `policy = .forbidAbort`. -/
theorem totalExactPanicContract_call_compose (C : MirCallContract)
    (hCaller : ∀ x, pre x →
      DWP (mirModularWP C.toCallContract) (mirStatefulTrees callerBody callees x)
        (fun out _ => ExactPanicOutcome (post x) (panicCond x) out) PUnit.unit)
    (hCallee : ∀ req, C.pre req → req.defPath = calleeBody.defPath →
      DWP mirNoCallWP (mirStatefulTree calleeBody req.args req.memory)
        (fun out _ => C.post req (outcomeToCallAns req.memory out)) PUnit.unit)
    (hFallback : ∀ req, C.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req) (fun ans _ => C.post req ans) PUnit.unit) :
    TotalExactPanicContract
      (mirHandledTrees callerBody (linkCalleeHandler calleeBody fallback) callees)
      pre post panicCond :=
  totalExactPolicyPanicContract_forbidAbort_iff.1
    (totalExactPolicyPanicContract_call_compose C
      (fun x hx => DWP.mono
        (fun out _ hOut => (exactPolicyOutcome_forbidAbort_iff x (post x) (panicCond x) out).2 hOut)
        (hCaller x hx))
      hCallee hFallback)

/-- Horizontal policy composition via frame-restoring `linkCalleeWithCalleesHandler`. -/
theorem panicsWithPolicyOnlyIf_call_compose_withCallees (P : PanicMirCallContract)
    (calleePolicy : AbortPolicy MirCallReq) (calleeCallees : List CapturedMir)
    (hCaller : MirModularPanicsWithPolicyOnlyIf callerBody
      (P.toPolicyMirCallContract calleePolicy).holdsOn pre post panicCond policy callees)
    (hCallee : PanicsWithPolicyOnlyIf (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 (restoreCallerMemoryFrame req.memory r.2))
      (fun req => P.panicCond req ∧ P.panicMemInv req req.memory) calleePolicy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      TreeSafe (fallback req) ∧
        ∀ tr ans, ReachesRet (fallback req) tr ans →
          (P.toPolicyMirCallContract calleePolicy).post req ans) :
    PanicsWithPolicyOnlyIf
      (mirHandledTrees callerBody
        (linkCalleeWithCalleesHandler calleeBody calleeCallees fallback) callees)
      pre post panicCond policy :=
  hCaller _
    (holdsOn_linkCalleeWithCalleesHandler_of_panicsWithPolicyOnlyIf P calleePolicy calleeBody
      calleeCallees fallback hCallee hFallback)

/-- Horizontal unwinding composition via frame-restoring `linkCalleeWithCalleesHandler`. -/
theorem panicsOnlyIf_call_compose_withCallees (P : PanicMirCallContract)
    (calleeCallees : List CapturedMir)
    (hCaller : MirModularPanicsOnlyIf callerBody P.toMirCallContract.holdsOn
      pre post panicCond callees)
    (hCallee : PanicsOnlyIf (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 (restoreCallerMemoryFrame req.memory r.2))
      (fun req => P.panicCond req ∧ P.panicMemInv req req.memory))
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      TreeSafe (fallback req) ∧
        ∀ tr ans, ReachesRet (fallback req) tr ans →
          P.toMirCallContract.post req ans) :
    PanicsOnlyIf
      (mirHandledTrees callerBody
        (linkCalleeWithCalleesHandler calleeBody calleeCallees fallback) callees)
      pre post panicCond :=
  hCaller _
    (holdsOn_linkCalleeWithCalleesHandler_of_panicsWithPolicyOnlyIf P .forbidAbort calleeBody
      calleeCallees fallback (panicsWithPolicyOnlyIf_forbidAbort_iff.2 hCallee) hFallback)

/--
Contract-level total handler linking for `linkCalleeWithCalleesHandler`: a callee
whose isolated closed trees satisfy `TotalExactPolicyPanicContract` on the
frame-restored postcondition induces a `linkCalleeWithCalleesHandler`
implementing `P.toExactPolicyMirCallContract calleePolicy` totally.
-/
theorem holdsTotallyOn_linkCalleeWithCalleesHandler_of_totalExactPolicy
    (P : PanicMirCallContract) (calleePolicy : AbortPolicy MirCallReq)
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler)
    (hPanicInv : ∀ req, P.pre req → req.defPath = calleeBody.defPath →
      P.panicCond req → P.panicMemInv req req.memory)
    (hCallee : TotalExactPolicyPanicContract (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 (restoreCallerMemoryFrame req.memory r.2))
      P.panicCond calleePolicy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req)
        (fun ans _ => (P.toExactPolicyMirCallContract calleePolicy).post req ans) PUnit.unit) :
    (P.toExactPolicyMirCallContract calleePolicy).holdsTotallyOn
      (linkCalleeWithCalleesHandler calleeBody calleeCallees fallback) := by
  intro req hPre
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeWithCalleesHandler_of_defPath_eq calleeBody calleeCallees fallback hEq]
    unfold closeMirTreeRestoringFrame
    apply DWP.bind
    obtain ⟨tr, out, hRet, hEx⟩ := hCallee.reaches_outcome ⟨hPre, hEq⟩
    exact dwp_mirClosedWP_of_reachesRet
      (Q := fun out' =>
        DWP mirClosedWP (pure (outcomeToRestoredCallAns req.memory out'))
          (fun ans _ => (P.toExactPolicyMirCallContract calleePolicy).post req ans) PUnit.unit)
      hRet (by
        apply DWP.ret
        cases out with
        | normal r => exact hEx
        | panic => exact ⟨hEx, hPanicInv req hPre hEq hEx.1⟩
        | abort => exact hEx)
  · rw [linkCalleeWithCalleesHandler_of_defPath_ne calleeBody calleeCallees fallback hEq]
    exact hFallback req hPre hEq

/--
Contract-level exact horizontal composition via `linkCalleeWithCalleesHandler`:
links a modularly verified caller directly against a callee's
`TotalExactPolicyPanicContract` on `mirExternalClosedCalleeTrees`.
-/
theorem totalExactPolicyPanicContract_call_compose_withCallees_of_callee_contract
    (P : PanicMirCallContract) (calleePolicy : AbortPolicy MirCallReq)
    (calleeCallees : List CapturedMir)
    (hCaller : ∀ x, pre x →
      DWP (mirModularWP (P.toExactPolicyMirCallContract calleePolicy).toCallContract)
        (mirStatefulTrees callerBody callees x)
        (fun out _ => ExactPolicyOutcome policy x (post x) (panicCond x) out)
        PUnit.unit)
    (hPanicInv : ∀ req, P.pre req → req.defPath = calleeBody.defPath →
      P.panicCond req → P.panicMemInv req req.memory)
    (hCallee : TotalExactPolicyPanicContract (mirExternalClosedCalleeTrees calleeBody calleeCallees)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 (restoreCallerMemoryFrame req.memory r.2))
      P.panicCond calleePolicy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req)
        (fun ans _ => (P.toExactPolicyMirCallContract calleePolicy).post req ans)
        PUnit.unit) :
    TotalExactPolicyPanicContract
      (mirHandledTrees callerBody
        (linkCalleeWithCalleesHandler calleeBody calleeCallees fallback) callees)
      pre post panicCond policy :=
  mirHandled_totalExactPolicyPanicContract_of_dwp
    (P.toExactPolicyMirCallContract calleePolicy)
    (holdsTotallyOn_linkCalleeWithCalleesHandler_of_totalExactPolicy P calleePolicy calleeBody
      calleeCallees fallback hPanicInv hCallee hFallback)
    hCaller

/-! #### Borrow-isolated frame-restoring handler (`linkCalleeBorrowIsolatedHandler`) -/

/--
Enter `calleeBody` in an isolated external-call frame that clears `borrows`
in addition to resetting `callees`, `callStack`, `activeCallee`, and
`activeProtectors`.

Unlike `enterExternalCalleeState`, running on `borrows := .nil` prevents the
callee's depth-0 `storageLive` / `return_` teardown from disabling live depth-0
borrows of the caller (Gap #8) and fails closed (`.ub`) if the callee attempts
to dereference a caller stack reference whose referent `StackFrame.locals` is
absent from `MirCallReq` (Gap #10).
-/
def enterBorrowIsolatedCalleeState
    (calleeBody : CapturedMir) (args : List Value)
    (callerMem : Memory) (calleeCallees : List CapturedMir := .nil) : MachineState :=
  enterExternalCalleeState calleeBody args { callerMem with borrows := .nil } calleeCallees

/-- Interaction tree for `calleeBody` in a borrow-isolated external-call frame. -/
def mirBorrowIsolatedCalleeTree
    (calleeBody : CapturedMir) (args : List Value)
    (callerMem : Memory) (calleeCallees : List CapturedMir := .nil) :
    ITree MirEffect MirOutcome :=
  ITree.cofix (stepMirState calleeBody)
    (.running (enterBorrowIsolatedCalleeState calleeBody args callerMem calleeCallees))

/-- Closed borrow-isolated callee tree family indexed by `MirCallReq`. -/
def mirBorrowIsolatedClosedCalleeTrees
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir := .nil) :
    MirCallReq → ITree MirClosedEffect MirOutcome := fun req =>
  ITree.interp failUnlinkedCalls
    (mirBorrowIsolatedCalleeTree calleeBody req.args req.memory calleeCallees)

/--
Restore both the caller's frame fields (`callees`, `traitImpls`, `callStack`,
`activeCallee`, `activeProtectors`) and the caller's `borrows` table on normal
return from a borrow-isolated callee.
-/
def restoreCallerMemoryFrameAndBorrows (before after : Memory) : Memory :=
  { restoreCallerMemoryFrame before after with borrows := before.borrows }

theorem callFrameAndTraitsPreserved_restoreCallerMemoryFrameAndBorrows
    (before after : Memory) (fresh : List FnPtrEntry)
    (h_fnPtrs : after.fnPtrs = List.append fresh before.fnPtrs) :
    callFrameAndTraitsPreserved before (restoreCallerMemoryFrameAndBorrows before after) ∧
      (restoreCallerMemoryFrameAndBorrows before after).borrows = before.borrows :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, fresh, h_fnPtrs⟩, rfl⟩, rfl⟩

/-- Map a borrow-isolated callee outcome to `MirCallAns`, restoring frame and borrows. -/
def outcomeToBorrowIsolatedCallAns (callerMem : Memory) : MirOutcome → MirCallAns
  | .normal (retVal, mem') =>
    .returned retVal (restoreCallerMemoryFrameAndBorrows callerMem mem')
  | .panic => .panicked callerMem
  | .abort => .aborted

/-- Wrap a call-free borrow-isolated callee tree as an `ITree MirClosedEffect MirCallAns`. -/
def closeMirTreeBorrowIsolated
    (callerMem : Memory) (t : ITree MirEffect MirOutcome) :
    ITree MirClosedEffect MirCallAns :=
  ITree.interp failUnlinkedCalls t >>= fun out =>
    pure (outcomeToBorrowIsolatedCallAns callerMem out)

/--
Borrow-isolated, frame-restoring `ExternalCallHandler`: executes `calleeBody`
from `enterBorrowIsolatedCalleeState`, which avoids both the depth-0 caller-borrow
collision and the nested-frame `activeCallee` confusion, and restores the
caller's frame fields, `traitImpls`, and `borrows` on normal return.

This handler is a modeling choice of this file, not part of the trusted linking
semantics, and no theorem here relates it to inlined execution. A contract
proved for `mirHandledTrees body (linkCalleeBorrowIsolatedHandler …)` is a fact
about that linked system. In particular:

* the callee cannot dereference a reference to a caller local (it faults, so
  such callees cannot be linked this way at all);
* the borrow entries the callee creates are discarded on return; and
* on unwind the caller receives the request memory, as for every handler built
  on `outcomeToCallAns` (pre-panic writes are rolled back).
-/
def linkCalleeBorrowIsolatedHandler
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler) : ExternalCallHandler := fun req =>
  if req.defPath = calleeBody.defPath then
    closeMirTreeBorrowIsolated req.memory
      (mirBorrowIsolatedCalleeTree calleeBody req.args req.memory calleeCallees)
  else
    fallback req

theorem closeMirTreeBorrowIsolated_reachesRet_eq {callerMem : Memory}
    {t : ITree MirEffect MirOutcome} {tr : List (Event MirClosedEffect)}
    {ans : MirCallAns}
    (hr : ReachesRet (closeMirTreeBorrowIsolated callerMem t) tr ans) :
    ∃ out, ans = outcomeToBorrowIsolatedCallAns callerMem out :=
  exists_eq_of_reachesRet_bind_pure hr

theorem closeMirTreeBorrowIsolated_panicked_memory_eq {callerMem : Memory}
    {t : ITree MirEffect MirOutcome} {tr : List (Event MirClosedEffect)}
    {memAfter : Memory}
    (hr : ReachesRet (closeMirTreeBorrowIsolated callerMem t) tr (.panicked memAfter)) :
    memAfter = callerMem := by
  obtain ⟨out, hOut⟩ := closeMirTreeBorrowIsolated_reachesRet_eq hr
  cases out with
  | normal _ => nomatch hOut
  | panic => injection hOut
  | abort => nomatch hOut

theorem linkCalleeBorrowIsolatedHandler_of_defPath_eq (calleeBody : CapturedMir)
    (calleeCallees : List CapturedMir) (fallback : ExternalCallHandler) {req : MirCallReq}
    (hEq : req.defPath = calleeBody.defPath) :
    linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback req =
      closeMirTreeBorrowIsolated req.memory
        (mirBorrowIsolatedCalleeTree calleeBody req.args req.memory calleeCallees) := by
  unfold linkCalleeBorrowIsolatedHandler
  split
  · rfl
  · next hNe => exact False.elim (hNe hEq)

theorem linkCalleeBorrowIsolatedHandler_of_defPath_ne (calleeBody : CapturedMir)
    (calleeCallees : List CapturedMir) (fallback : ExternalCallHandler) {req : MirCallReq}
    (hNe : req.defPath ≠ calleeBody.defPath) :
    linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback req = fallback req := by
  unfold linkCalleeBorrowIsolatedHandler
  split
  · next hEq => exact False.elim (hNe hEq)
  · rfl

theorem linkCalleeBorrowIsolatedHandler_panicked_memory_eq_request_memory
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler) {req : MirCallReq}
    {tr : List (Event MirClosedEffect)} {memAfter : Memory}
    (hEq : req.defPath = calleeBody.defPath)
    (hr : ReachesRet (linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback req)
      tr (.panicked memAfter)) :
    memAfter = req.memory := by
  rw [linkCalleeBorrowIsolatedHandler_of_defPath_eq calleeBody calleeCallees fallback hEq] at hr
  exact closeMirTreeBorrowIsolated_panicked_memory_eq hr

theorem dwlp_closeMirTreeBorrowIsolated {callerMem : Memory}
    {t : ITree MirEffect MirOutcome} {Q : MirCallAns → PUnit → Prop}
    (h : DWLP mirNoCallWP t
      (fun out _ => Q (outcomeToBorrowIsolatedCallAns callerMem out) PUnit.unit) PUnit.unit) :
    DWLP mirClosedWP (closeMirTreeBorrowIsolated callerMem t) Q PUnit.unit := by
  unfold closeMirTreeBorrowIsolated
  apply DWLP.bind
  exact DWLP.mono (fun _ _ hq => DWLP.ret hq)
    (dwlp_interp failUnlinkedCalls failUnlinkedCalls_links_dwlp h)

theorem dwp_closeMirTreeBorrowIsolated {callerMem : Memory}
    {t : ITree MirEffect MirOutcome} {Q : MirCallAns → PUnit → Prop}
    (h : DWP mirNoCallWP t
      (fun out _ => Q (outcomeToBorrowIsolatedCallAns callerMem out) PUnit.unit) PUnit.unit) :
    DWP mirClosedWP (closeMirTreeBorrowIsolated callerMem t) Q PUnit.unit := by
  unfold closeMirTreeBorrowIsolated
  apply DWP.bind
  exact DWP.mono (fun _ _ hq => DWP.ret hq)
    (dwp_interp failUnlinkedCalls failUnlinkedCalls_links_dwp h)

theorem mirBorrowIsolatedClosedCalleeTrees_panicsWithPolicyOnlyIf_of_dwlp
    {calleeBody : CapturedMir} {calleeCallees : List CapturedMir}
    {pre : MirCallReq → Prop} {post : MirCallReq → MirReturn → Prop}
    {panicCond : MirCallReq → Prop} {policy : AbortPolicy MirCallReq}
    (h : ∀ req, pre req →
      DWLP mirNoCallWP
        (mirBorrowIsolatedCalleeTree calleeBody req.args req.memory calleeCallees)
        (fun out _ => PolicyOutcomeOk policy req (post req) (panicCond req) out)
        PUnit.unit) :
    PanicsWithPolicyOnlyIf (mirBorrowIsolatedClosedCalleeTrees calleeBody calleeCallees)
      pre post panicCond policy := by
  intro req hPre
  exact dwlp_pure_adequacy (ewp := mirClosedWP)
    (dwlp_interp failUnlinkedCalls failUnlinkedCalls_links_dwlp (h req hPre))

theorem mirBorrowIsolatedClosedCalleeTrees_panicsWithPolicyOnlyIf_of_wpMirNoCallSym
    {calleeBody : CapturedMir} {calleeCallees : List CapturedMir}
    {pre : MirCallReq → Prop} {post : MirCallReq → MirReturn → Prop}
    {panicCond : MirCallReq → Prop} {policy : AbortPolicy MirCallReq}
    (fuel : Nat)
    (h : ∀ req, pre req →
      wpMirNoCallSym fuel calleeBody
        (enterBorrowIsolatedCalleeState calleeBody req.args req.memory calleeCallees)
        (PolicyOutcomeOk policy req (post req) (panicCond req))) :
    PanicsWithPolicyOnlyIf (mirBorrowIsolatedClosedCalleeTrees calleeBody calleeCallees)
      pre post panicCond policy :=
  mirBorrowIsolatedClosedCalleeTrees_panicsWithPolicyOnlyIf_of_dwlp
    fun req hPre => dwlp_cofix_of_wpCoalBounded
      ((wpMirNoCallSym_eq_wpMirNoCallBounded fuel calleeBody _ _) ▸ h req hPre)

theorem holdsOn_linkCalleeBorrowIsolatedHandler_of_panicsWithPolicyOnlyIf
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler)
    (hPanicInv : ∀ req, P.pre req → req.defPath = calleeBody.defPath →
      P.panicCond req → P.panicMemInv req req.memory)
    (hCallee : PanicsWithPolicyOnlyIf (mirBorrowIsolatedClosedCalleeTrees calleeBody calleeCallees)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 (restoreCallerMemoryFrameAndBorrows req.memory r.2))
      P.panicCond policy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      TreeSafe (fallback req) ∧
        ∀ tr ans, ReachesRet (fallback req) tr ans →
          (P.toPolicyMirCallContract policy).post req ans) :
    (P.toPolicyMirCallContract policy).holdsOn
      (linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback) := by
  intro req hPre
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeBorrowIsolatedHandler_of_defPath_eq calleeBody calleeCallees fallback hEq]
    have hDwlp :
        DWLP mirClosedWP
          (mirBorrowIsolatedClosedCalleeTrees calleeBody calleeCallees req)
          (fun out _ => PolicyOutcomeOk policy req
            (fun r => P.post req r.1 (restoreCallerMemoryFrameAndBorrows req.memory r.2))
            (P.panicCond req) out)
          PUnit.unit :=
      (panicsWithPolicyOnlyIf_iff_dwlp_mirClosedWP.1 hCallee) req ⟨hPre, hEq⟩
    have hBound :
        DWLP mirClosedWP
          (closeMirTreeBorrowIsolated req.memory
            (mirBorrowIsolatedCalleeTree calleeBody req.args req.memory calleeCallees))
          (fun ans _ => (P.toPolicyMirCallContract policy).post req ans)
          PUnit.unit := by
      unfold closeMirTreeBorrowIsolated
      apply DWLP.bind
      refine DWLP.mono (fun out _ hOk => DWLP.ret ?_) hDwlp
      cases out with
      | normal r => exact hOk
      | panic => exact ⟨hOk, hPanicInv req hPre hEq hOk⟩
      | abort => exact hOk
    exact dwlp_pure_adequacy (ewp := mirClosedWP) hBound
  · rw [linkCalleeBorrowIsolatedHandler_of_defPath_ne calleeBody calleeCallees fallback hEq]
    exact hFallback req hPre hEq

theorem holdsTotallyOn_linkCalleeBorrowIsolatedHandler (C : MirCallContract)
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler)
    (hCallee : ∀ req, C.pre req → req.defPath = calleeBody.defPath →
      DWP mirNoCallWP
        (mirBorrowIsolatedCalleeTree calleeBody req.args req.memory calleeCallees)
        (fun out _ => C.post req (outcomeToBorrowIsolatedCallAns req.memory out))
        PUnit.unit)
    (hFallback : ∀ req, C.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req) (fun ans _ => C.post req ans) PUnit.unit) :
    C.holdsTotallyOn (linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback) := by
  intro req hPre
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeBorrowIsolatedHandler_of_defPath_eq calleeBody calleeCallees fallback hEq]
    exact dwp_closeMirTreeBorrowIsolated (hCallee req hPre hEq)
  · rw [linkCalleeBorrowIsolatedHandler_of_defPath_ne calleeBody calleeCallees fallback hEq]
    exact hFallback req hPre hEq

theorem holdsTotallyOn_linkCalleeBorrowIsolatedHandler_of_wpMirNoCallSym
    (C : MirCallContract) (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler) (fuel : Nat)
    (hTarget : ∀ req, C.pre req → req.defPath = calleeBody.defPath)
    (hCallee : ∀ req, C.pre req →
      wpMirNoCallSym fuel calleeBody
        (enterBorrowIsolatedCalleeState calleeBody req.args req.memory calleeCallees)
        (fun out => C.post req (outcomeToBorrowIsolatedCallAns req.memory out))) :
    C.holdsTotallyOn (linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback) :=
  holdsTotallyOn_linkCalleeBorrowIsolatedHandler C calleeBody calleeCallees fallback
    (fun req hPre _ =>
      dwp_cofix_of_wpCoalBounded fuel
        (show wpMirNoCallBounded fuel calleeBody
            (enterBorrowIsolatedCalleeState calleeBody req.args req.memory calleeCallees)
            (fun out => C.post req (outcomeToBorrowIsolatedCallAns req.memory out)) from
          (wpMirNoCallSym_eq_wpMirNoCallBounded fuel calleeBody _ _) ▸ hCallee req hPre))
    (fun req hPre hNe => False.elim (hNe (hTarget req hPre)))

theorem holdsTotallyOn_linkCalleeBorrowIsolatedHandler_of_totalExactPolicy
    (P : PanicMirCallContract) (calleePolicy : AbortPolicy MirCallReq)
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler)
    (hPanicInv : ∀ req, P.pre req → req.defPath = calleeBody.defPath →
      P.panicCond req → P.panicMemInv req req.memory)
    (hCallee : TotalExactPolicyPanicContract
      (mirBorrowIsolatedClosedCalleeTrees calleeBody calleeCallees)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 (restoreCallerMemoryFrameAndBorrows req.memory r.2))
      P.panicCond calleePolicy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req)
        (fun ans _ => (P.toExactPolicyMirCallContract calleePolicy).post req ans) PUnit.unit) :
    (P.toExactPolicyMirCallContract calleePolicy).holdsTotallyOn
      (linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback) := by
  intro req hPre
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeBorrowIsolatedHandler_of_defPath_eq calleeBody calleeCallees fallback hEq]
    unfold closeMirTreeBorrowIsolated
    apply DWP.bind
    obtain ⟨tr, out, hRet, hEx⟩ := hCallee.reaches_outcome ⟨hPre, hEq⟩
    exact dwp_mirClosedWP_of_reachesRet
      (Q := fun out' =>
        DWP mirClosedWP (pure (outcomeToBorrowIsolatedCallAns req.memory out'))
          (fun ans _ => (P.toExactPolicyMirCallContract calleePolicy).post req ans) PUnit.unit)
      hRet (by
        apply DWP.ret
        cases out with
        | normal r => exact hEx
        | panic => exact ⟨hEx, hPanicInv req hPre hEq hEx.1⟩
        | abort => exact hEx)
  · rw [linkCalleeBorrowIsolatedHandler_of_defPath_ne calleeBody calleeCallees fallback hEq]
    exact hFallback req hPre hEq

/-- Horizontal only-if composition through `linkCalleeBorrowIsolatedHandler`. -/
theorem panicsWithPolicyOnlyIf_call_compose_borrowIsolated
    (P : PanicMirCallContract) (calleePolicy : AbortPolicy MirCallReq)
    (calleeCallees : List CapturedMir)
    (hCaller : MirModularPanicsWithPolicyOnlyIf callerBody
      (P.toPolicyMirCallContract calleePolicy).holdsOn pre post panicCond policy callees)
    (hPanicInv : ∀ req, P.pre req → req.defPath = calleeBody.defPath →
      P.panicCond req → P.panicMemInv req req.memory)
    (hCallee : PanicsWithPolicyOnlyIf
      (mirBorrowIsolatedClosedCalleeTrees calleeBody calleeCallees)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 (restoreCallerMemoryFrameAndBorrows req.memory r.2))
      P.panicCond calleePolicy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      TreeSafe (fallback req) ∧
        ∀ tr ans, ReachesRet (fallback req) tr ans →
          (P.toPolicyMirCallContract calleePolicy).post req ans) :
    PanicsWithPolicyOnlyIf
      (mirHandledTrees callerBody
        (linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback) callees)
      pre post panicCond policy :=
  hCaller (linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback)
    (holdsOn_linkCalleeBorrowIsolatedHandler_of_panicsWithPolicyOnlyIf P calleePolicy calleeBody
      calleeCallees fallback hPanicInv hCallee hFallback)

/-- Contract-level exact horizontal composition via `linkCalleeBorrowIsolatedHandler`. -/
theorem totalExactPolicyPanicContract_call_compose_borrowIsolated_of_callee_contract
    (P : PanicMirCallContract) (calleePolicy : AbortPolicy MirCallReq)
    (calleeCallees : List CapturedMir)
    (hCaller : ∀ x, pre x →
      DWP (mirModularWP (P.toExactPolicyMirCallContract calleePolicy).toCallContract)
        (mirStatefulTrees callerBody callees x)
        (fun out _ => ExactPolicyOutcome policy x (post x) (panicCond x) out)
        PUnit.unit)
    (hPanicInv : ∀ req, P.pre req → req.defPath = calleeBody.defPath →
      P.panicCond req → P.panicMemInv req req.memory)
    (hCallee : TotalExactPolicyPanicContract
      (mirBorrowIsolatedClosedCalleeTrees calleeBody calleeCallees)
      (fun req => P.pre req ∧ req.defPath = calleeBody.defPath)
      (fun req r => P.post req r.1 (restoreCallerMemoryFrameAndBorrows req.memory r.2))
      P.panicCond calleePolicy)
    (hFallback : ∀ req, P.pre req → req.defPath ≠ calleeBody.defPath →
      DWP mirClosedWP (fallback req)
        (fun ans _ => (P.toExactPolicyMirCallContract calleePolicy).post req ans)
        PUnit.unit) :
    TotalExactPolicyPanicContract
      (mirHandledTrees callerBody
        (linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback) callees)
      pre post panicCond policy :=
  mirHandled_totalExactPolicyPanicContract_of_dwp
    (P.toExactPolicyMirCallContract calleePolicy)
    (holdsTotallyOn_linkCalleeBorrowIsolatedHandler_of_totalExactPolicy P calleePolicy calleeBody
      calleeCallees fallback hPanicInv hCallee hFallback)
    hCaller

end Compose

/-! ### Refuting linked contracts -/

section BindReach

variable {E : Effect.{u}} [FaultEffect E] {A B : Type u}

/-- Reachability is preserved by sequencing a continuation after the tree. -/
theorem reaches_bind {t u : ITree E A} {tr : List (Event E)} (f : A → ITree E B)
    (h : Reaches t tr u) : Reaches (t >>= f) tr (u >>= f) := by
  induction h with
  | refl x => exact .refl _
  | @tau x x' _ _ hTau _ ih =>
    have hx : x = ITree.tau x' :=
      ITree.eq_of_observe_eq (hTau.trans (ITree.observe_tau _).symm)
    rw [hx, tau_bind]
    exact .tau (ITree.observe_tau _) ih
  | @vis x _ i k _ hVis hnf o _ ih =>
    have hx : x = ITree.vis i k :=
      ITree.eq_of_observe_eq (hVis.trans (ITree.observe_vis _ _).symm)
    rw [hx, vis_bind]
    exact .vis (ITree.observe_vis _ _) hnf o ih

/-- A completed execution of `t` with result `a` continues as `f a` in `t >>= f`. -/
theorem reaches_bind_of_reachesRet {t : ITree E A} {tr : List (Event E)} {a : A}
    (f : A → ITree E B) (h : ReachesRet t tr a) : Reaches (t >>= f) tr (f a) := by
  obtain ⟨u, hr, hu⟩ := h
  have hx : u = ITree.ret a :=
    ITree.eq_of_observe_eq (hu.trans (ITree.observe_ret a).symm)
  have hb := reaches_bind f hr
  rwa [hx, ret_bind] at hb

/-- A fault reached silently by `t` is reached silently by `t >>= f`. -/
theorem faultNow_bind {t : ITree E A} (f : A → ITree E B) (h : FaultNow t) :
    FaultNow (t >>= f) := by
  obtain ⟨u, i, k, hTau, hObs, hF⟩ := h
  have hu : u = ITree.vis i k :=
    ITree.eq_of_observe_eq (hObs.trans (ITree.observe_vis _ _).symm)
  refine ⟨u >>= f, i, fun o => k o >>= f, TauStar.bind f hTau, ?_, hF⟩
  rw [hu, vis_bind, ITree.observe_vis]

/-- Sequencing a continuation cannot repair a fault of the first tree. -/
theorem not_treeSafe_bind {t : ITree E A} (f : A → ITree E B) (h : ¬ TreeSafe t) :
    ¬ TreeSafe (t >>= f) := fun hs =>
  h fun tr u hr hF => hs tr (u >>= f) (reaches_bind f hr) (faultNow_bind f hF)

/-- A tree whose first step is silent is safe only if its residual is. -/
theorem treeSafe_of_treeSafe_tau {t : ITree E A} (h : TreeSafe (ITree.tau t)) :
    TreeSafe t :=
  treeSafe_residual h (Reaches.tau (ITree.observe_tau t) (.refl t))

end BindReach

section InterpCofix

variable {S : Type} {E₁ E₂ : Effect.{0}} {R : Type}

private theorem interp_cofix_tau (H : (i : E₁.I) → ITree E₂ (E₁.O i))
    {step : S → ITreeF E₁ R S} {st st' : S} (h : step st = .tau st') :
    ITree.interp H (ITree.cofix step st) =
      ITree.tau (ITree.interp H (ITree.cofix step st')) := by
  have hEq : ITree.cofix step st = ITree.tau (ITree.cofix step st') := by
    apply ITree.eq_of_observe_eq
    rw [ITree.observe_cofix, h, ITree.observe_tau]
    rfl
  rw [hEq, interp_tau]

private theorem interp_cofix_vis (H : (i : E₁.I) → ITree E₂ (E₁.O i))
    {step : S → ITreeF E₁ R S} {st : S} {i : E₁.I} {k : E₁.O i → S}
    (h : step st = .vis i k) :
    ITree.interp H (ITree.cofix step st) =
      (H i >>= fun o => ITree.tau (ITree.interp H (ITree.cofix step (k o)))) := by
  have hEq : ITree.cofix step st = ITree.vis i (fun o => ITree.cofix step (k o)) := by
    apply ITree.eq_of_observe_eq
    rw [ITree.observe_cofix, h, ITree.observe_vis]
    rfl
  rw [hEq, interp_vis]

end InterpCofix

private theorem reachesRet_emit_mirClosed (obs : MirObs) :
    ∃ tr, ReachesRet (ITree.emit (E := MirClosedEffect) obs) tr PUnit.unit := by
  unfold ITree.emit ITree.triggerSub
  exact ⟨_, _, .vis (ITree.observe_vis _ _) (fun hF => hF) PUnit.unit (.refl _),
    ITree.observe_ret _⟩

/--
Residual of `body` from the execution state `st` with every external call
answered by the handler `h`.
-/
def mirHandledFrom (body : CapturedMir) (h : ExternalCallHandler) (st : MirExecState) :
    ITree MirClosedEffect MirOutcome :=
  ITree.interp (handleMirExternalCalls h) (ITree.cofix (stepMirState body) st)

/-- `mirHandledTrees` is the handled residual from the initial state. -/
theorem mirHandledTrees_eq_mirHandledFrom (body : CapturedMir) (h : ExternalCallHandler)
    (callees : List CapturedMir) (x : MirInput) :
    mirHandledTrees body h callees x =
      mirHandledFrom body h
        (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)) :=
  rfl

/--
The linked execution of `body` from `st` under the handler `h` reaches a fault.
Each constructor follows one step of `stepMirState`: a fault, a silent step, an
observation, an external call answered by a completed execution of `h`, or an
external call on which `h` itself is not fault-free.

A derivation is a finite counterexample trace. It refutes every panic contract
of the linked system on a precondition that contains the input, whatever the
postcondition, the panic condition, and the abort policy.
-/
inductive ReachesLinkedFault (body : CapturedMir) (h : ExternalCallHandler) :
    MirExecState → Prop where
  /-- The next step is a fault request. -/
  | fail {st : MirExecState} {f : FailReq FailureKind} {k : PEmpty → MirExecState} :
      stepMirState body st = .vis (.inl f) k → ReachesLinkedFault body h st
  /-- The next step is silent and the residual reaches a fault. -/
  | tau {st st' : MirExecState} :
      stepMirState body st = .tau st' → ReachesLinkedFault body h st' →
      ReachesLinkedFault body h st
  /-- The next step is an observation and the residual reaches a fault. -/
  | obs {st : MirExecState} {ev : ObsReq MirObs} {k : PUnit → MirExecState} :
      stepMirState body st = .vis (.inr (.inl ev)) k →
      ReachesLinkedFault body h (k PUnit.unit) → ReachesLinkedFault body h st
  /-- The next step is a call, `h` answers `ans`, and the resumed residual reaches a fault. -/
  | call {st : MirExecState} {req : MirCallReq} {k : MirCallAns → MirExecState}
      {tr : List (Event MirClosedEffect)} {ans : MirCallAns} :
      stepMirState body st = MirStepNode.extCall req k →
      ReachesRet (h req) tr ans → ReachesLinkedFault body h (k ans) →
      ReachesLinkedFault body h st
  /-- The next step is a call on which `h` is not fault-free. -/
  | handler {st : MirExecState} {req : MirCallReq} {k : MirCallAns → MirExecState} :
      stepMirState body st = MirStepNode.extCall req k → ¬ TreeSafe (h req) →
      ReachesLinkedFault body h st

/-- A linked fault makes the handled residual unsafe. -/
theorem ReachesLinkedFault.not_treeSafe {body : CapturedMir} {h : ExternalCallHandler}
    {st : MirExecState} (hF : ReachesLinkedFault body h st) :
    ¬ TreeSafe (mirHandledFrom body h st) := by
  induction hF with
  | @fail st f k hStep =>
    intro hs
    unfold mirHandledFrom at hs
    cases f with
    | fail fk =>
      rw [interp_cofix_vis (E₁ := MirEffect) (handleMirExternalCalls h)
        (i := Sum.inl (FailReq.fail fk)) (k := k) hStep] at hs
      exact hs [] _ (.refl _) (faultNow_bind _ (faultNow_fail fk))
  | @tau st st' hStep _ ih =>
    intro hs
    unfold mirHandledFrom at hs
    rw [interp_cofix_tau (handleMirExternalCalls h) hStep] at hs
    exact ih (treeSafe_of_treeSafe_tau hs)
  | @obs st ev k hStep _ ih =>
    intro hs
    unfold mirHandledFrom at hs
    rw [interp_cofix_vis (E₁ := MirEffect) (handleMirExternalCalls h)
      (i := Sum.inr (Sum.inl ev)) (k := k) hStep] at hs
    cases ev with
    | emit obsEv =>
      obtain ⟨tr, hEmit⟩ := reachesRet_emit_mirClosed obsEv
      exact ih (treeSafe_of_treeSafe_tau
        (treeSafe_residual hs (reaches_bind_of_reachesRet _ hEmit)))
  | @call st req k tr ans hStep hAns _ ih =>
    intro hs
    unfold mirHandledFrom at hs
    rw [interp_cofix_vis (E₁ := MirEffect) (handleMirExternalCalls h)
      (i := Sum.inr (Sum.inr (CallReq.call req))) (k := k) hStep] at hs
    exact ih (treeSafe_of_treeSafe_tau
      (treeSafe_residual hs (reaches_bind_of_reachesRet _ hAns)))
  | @handler st req k hStep hBad =>
    intro hs
    unfold mirHandledFrom at hs
    rw [interp_cofix_vis (E₁ := MirEffect) (handleMirExternalCalls h)
      (i := Sum.inr (Sum.inr (CallReq.call req))) (k := k) hStep] at hs
    exact not_treeSafe_bind _ hBad hs

/--
A fault found by the call-free bounded detector `reachesFaultExecBounded` is a
linked fault under every handler: the detector follows silent steps and
observations only, so no handler answer is involved.
-/
theorem ReachesLinkedFault.of_reachesFaultExecBounded {body : CapturedMir}
    (h : ExternalCallHandler) (fuel : Nat) {st : MirExecState}
    (hFault : reachesFaultExecBounded fuel body st = true) :
    ReachesLinkedFault body h st := by
  induction fuel generalizing st with
  | zero => nomatch hFault
  | succ fuel' ih =>
    unfold reachesFaultExecBounded at hFault
    rw [stepMirStatePeriodic_eq] at hFault
    cases hStep : stepMirState body st with
    | ret _ =>
      simp only [hStep] at hFault
      nomatch hFault
    | tau st' =>
      simp only [hStep] at hFault
      exact .tau hStep (ih hFault)
    | vis i k =>
      rcases i with f | (e | c)
      · exact .fail hStep
      · simp only [hStep] at hFault
        exact .obs hStep (ih hFault)
      · simp only [hStep] at hFault
        nomatch hFault

/-- The handler that answers no request: every call faults with `.unsupported`. -/
def failAllCalls : ExternalCallHandler := fun _ =>
  ITree.fail (E := MirClosedEffect) FailureKind.unsupported

/-- `failUnlinkedCalls`, which closes a callee tree, handles calls as `failAllCalls`. -/
theorem failUnlinkedCalls_eq_handleMirExternalCalls :
    failUnlinkedCalls = handleMirExternalCalls failAllCalls := by
  funext i
  rcases i with ⟨fk⟩ | ⟨⟨obs⟩⟩ | ⟨⟨req⟩⟩ <;> rfl

/-- `failAllCalls` is not fault-free on any request. -/
theorem not_treeSafe_failAllCalls (req : MirCallReq) : ¬ TreeSafe (failAllCalls req) :=
  fun hs => hs [] _ (.refl _) (faultNow_fail FailureKind.unsupported)

/-- The closed callee trees are handled residuals under `failAllCalls`. -/
theorem mirClosedCalleeTrees_eq_mirHandledFrom (calleeBody : CapturedMir) (req : MirCallReq) :
    mirClosedCalleeTrees calleeBody req =
      mirHandledFrom calleeBody failAllCalls
        (.running (initMachineStateWithMemory calleeBody req.args req.memory)) := by
  unfold mirClosedCalleeTrees mirHandledFrom
  rw [failUnlinkedCalls_eq_handleMirExternalCalls]
  rfl

/--
A fault of the callee run from the request memory, with nested calls failing
closed, makes `linkCalleeHandler` itself unsafe on that request.
-/
theorem not_treeSafe_linkCalleeHandler_of_reachesLinkedFault {calleeBody : CapturedMir}
    (fallback : ExternalCallHandler) {req : MirCallReq}
    (hEq : req.defPath = calleeBody.defPath)
    (hF : ReachesLinkedFault calleeBody failAllCalls
      (.running (initMachineStateWithMemory calleeBody req.args req.memory))) :
    ¬ TreeSafe (linkCalleeHandler calleeBody fallback req) := by
  rw [linkCalleeHandler_of_defPath_eq calleeBody fallback hEq]
  unfold closeMirTreeAsCallAns
  refine not_treeSafe_bind _ ?_
  have hT := hF.not_treeSafe
  unfold mirHandledFrom at hT
  rw [← failUnlinkedCalls_eq_handleMirExternalCalls] at hT
  exact hT

/--
Scope limit of `linkCalleeHandler` for requests from a nested frame: the machine
steps the body named by `activeCallee`, so with `activeCallee = some b` the
linked `calleeBody` does not execute at all; `b`'s code runs on the callee's
locals instead. `linkCalleeWithCalleesHandler` resets `activeCallee` through
`enterExternalCalleeState`.
-/
theorem stepMirFn_eq_of_activeCallee_some (body₁ body₂ : CapturedMir) {s : MachineState}
    {b : CapturedMir} (hActive : s.memory.activeCallee = some b) :
    stepMirFn body₁ s = stepMirFn body₂ s := by
  unfold stepMirFn
  rw [hActive]
  rfl

section LinkedRefutation

variable {body : CapturedMir} {h : ExternalCallHandler} {callees : List CapturedMir}
  {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
  {panicCond : MirInput → Prop} {policy : AbortPolicy MirInput} {x : MirInput}

/--
A linked fault from the initial state of an input in `pre` refutes every policy
contract of the linked system, for every `post`, `panicCond`, and `policy`.
-/
theorem not_panicsWithPolicyOnlyIf_of_reachesLinkedFault (hx : pre x)
    (hF : ReachesLinkedFault body h
      (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees))) :
    ¬ PanicsWithPolicyOnlyIf (mirHandledTrees body h callees) pre post panicCond policy :=
  fun hC => hF.not_treeSafe (hC x hx).1

/-- A linked fault from the initial state of an input in `pre` refutes `PanicsOnlyIf`. -/
theorem not_panicsOnlyIf_of_reachesLinkedFault (hx : pre x)
    (hF : ReachesLinkedFault body h
      (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees))) :
    ¬ PanicsOnlyIf (mirHandledTrees body h callees) pre post panicCond :=
  fun hC => hF.not_treeSafe (hC x hx).1

/--
A rely–guarantee policy contract is refuted by one handler that satisfies the
rely and under which the linked execution of an input in `pre` reaches a fault.
-/
theorem not_mirModularPanicsWithPolicyOnlyIf_of_reachesLinkedFault
    {envAssumed : ExternalCallHandler → Prop} (hEnv : envAssumed h) (hx : pre x)
    (hF : ReachesLinkedFault body h
      (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees))) :
    ¬ MirModularPanicsWithPolicyOnlyIf body envAssumed pre post panicCond policy callees :=
  fun hC => not_panicsWithPolicyOnlyIf_of_reachesLinkedFault hx hF (hC h hEnv)

/--
A rely–guarantee only-if contract is refuted by one handler that satisfies the
rely and under which the linked execution of an input in `pre` reaches a fault.
-/
theorem not_mirModularPanicsOnlyIf_of_reachesLinkedFault
    {envAssumed : ExternalCallHandler → Prop} (hEnv : envAssumed h) (hx : pre x)
    (hF : ReachesLinkedFault body h
      (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees))) :
    ¬ MirModularPanicsOnlyIf body envAssumed pre post panicCond callees :=
  fun hC => not_panicsOnlyIf_of_reachesLinkedFault hx hF (hC h hEnv)

end LinkedRefutation

/-- A handler that answers `answer req` immediately completes with that answer. -/
theorem reachesRet_pure_handler (answer : MirCallAns) :
    ReachesRet (pure answer : ITree MirClosedEffect MirCallAns) [] answer :=
  ⟨_, .refl _, ITree.observe_ret answer⟩

/--
A handler that answers every request immediately implements every call contract
its answers satisfy.
-/
theorem holdsOn_pure_handler (C : MirCallContract) (answer : MirCallReq → MirCallAns)
    (h : ∀ req, C.pre req → C.post req (answer req)) :
    C.holdsOn (fun req => pure (answer req)) :=
  fun req hPre => dwlp_pure_adequacy (ewp := mirClosedWP) (DWLP.ret (h req hPre))

/--
The linked execution of `body` from `st` under the handler `h` reaches the
terminal outcome `out`. Mirrors `ReachesLinkedFault` for fault-free executions,
yielding both finite outcome-violation counterexamples (spurious panic,
disallowed abort, or wrong return value) and positive trigger witnesses
(`PanicsIf`, `AbortsIf`).
-/
inductive ReachesLinkedOutcome (body : CapturedMir) (h : ExternalCallHandler) :
    MirExecState → MirOutcome → Prop where
  /-- The next step returns `out`. -/
  | ret {st : MirExecState} {out : MirOutcome} :
      stepMirState body st = .ret out → ReachesLinkedOutcome body h st out
  /-- The next step is silent and the residual reaches `out`. -/
  | tau {st st' : MirExecState} {out : MirOutcome} :
      stepMirState body st = .tau st' → ReachesLinkedOutcome body h st' out →
      ReachesLinkedOutcome body h st out
  /-- The next step is an observation and the residual reaches `out`. -/
  | obs {st : MirExecState} {ev : ObsReq MirObs} {k : PUnit → MirExecState} {out : MirOutcome} :
      stepMirState body st = .vis (.inr (.inl ev)) k →
      ReachesLinkedOutcome body h (k PUnit.unit) out →
      ReachesLinkedOutcome body h st out
  /-- The next step is a call, `h` answers `ans`, and the resumed residual reaches `out`. -/
  | call {st : MirExecState} {req : MirCallReq} {k : MirCallAns → MirExecState}
      {tr : List (Event MirClosedEffect)} {ans : MirCallAns} {out : MirOutcome} :
      stepMirState body st = MirStepNode.extCall req k →
      ReachesRet (h req) tr ans → ReachesLinkedOutcome body h (k ans) out →
      ReachesLinkedOutcome body h st out

private theorem interp_cofix_ret {S : Type} {E₁ E₂ : Effect.{0}} {R : Type}
    (H : (i : E₁.I) → ITree E₂ (E₁.O i))
    {step : S → ITreeF E₁ R S} {st : S} {r : R}
    (h : step st = .ret r) :
    ITree.interp H (ITree.cofix step st) = ITree.ret r := by
  have hEq : ITree.cofix step st = ITree.ret r := by
    apply ITree.eq_of_observe_eq
    rw [ITree.observe_cofix, h, ITree.observe_ret]
    rfl
  rw [hEq, interp_ret]

/-- A linked-outcome derivation yields an existential `ReachesRet` witness on `mirHandledFrom`. -/
theorem ReachesLinkedOutcome.exists_reachesRet {body : CapturedMir} {h : ExternalCallHandler}
    {st : MirExecState} {out : MirOutcome} (hO : ReachesLinkedOutcome body h st out) :
    ∃ tr, ReachesRet (mirHandledFrom body h st) tr out := by
  induction hO with
  | @ret st out hStep =>
    refine ⟨[], ITree.ret out, ?_, ITree.observe_ret out⟩
    unfold mirHandledFrom
    rw [interp_cofix_ret (handleMirExternalCalls h) hStep]
    exact .refl _
  | @tau st st' out hStep _ ih =>
    obtain ⟨tr, u, hr, hu⟩ := ih
    refine ⟨tr, u, ?_, hu⟩
    unfold mirHandledFrom
    rw [interp_cofix_tau (handleMirExternalCalls h) hStep]
    exact .tau (ITree.observe_tau _) hr
  | @obs st ev k out hStep _ ih =>
    obtain ⟨tr₂, u, hr₂, hu⟩ := ih
    cases ev with
    | emit obsEv =>
      obtain ⟨tr₁, hEmit⟩ := reachesRet_emit_mirClosed obsEv
      refine ⟨tr₁ ++ tr₂, u, ?_, hu⟩
      unfold mirHandledFrom
      rw [interp_cofix_vis (E₁ := MirEffect) (handleMirExternalCalls h)
        (i := Sum.inr (Sum.inl (ObsReq.emit obsEv))) (k := k) hStep]
      exact reaches_trans (reaches_bind_of_reachesRet _ hEmit) (.tau (ITree.observe_tau _) hr₂)
  | @call st req k tr₁ ans out hStep hAns _ ih =>
    obtain ⟨tr₂, u, hr₂, hu⟩ := ih
    refine ⟨tr₁ ++ tr₂, u, ?_, hu⟩
    unfold mirHandledFrom
    rw [interp_cofix_vis (E₁ := MirEffect) (handleMirExternalCalls h)
      (i := Sum.inr (Sum.inr (CallReq.call req))) (k := k) hStep]
    exact reaches_trans (reaches_bind_of_reachesRet _ hAns) (.tau (ITree.observe_tau _) hr₂)

section LinkedOutcomeRefutation

variable {body : CapturedMir} {h : ExternalCallHandler} {callees : List CapturedMir}
  {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
  {panicCond : MirInput → Prop} {policy : AbortPolicy MirInput} {x : MirInput}
  {out : MirOutcome}

/-- Reaching a disallowed outcome from an input in `pre` refutes `PanicsWithPolicyOnlyIf`. -/
theorem not_panicsWithPolicyOnlyIf_of_reachesLinkedOutcome (hx : pre x)
    (hO : ReachesLinkedOutcome body h
      (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)) out)
    (hBad : ¬ PolicyOutcomeOk policy x (post x) (panicCond x) out) :
    ¬ PanicsWithPolicyOnlyIf (mirHandledTrees body h callees) pre post panicCond policy := by
  intro hC
  obtain ⟨tr, hr⟩ := hO.exists_reachesRet
  exact hBad ((hC x hx).2 tr out hr)

/-- Reaching a disallowed outcome from an input in `pre` refutes `PanicsOnlyIf`. -/
theorem not_panicsOnlyIf_of_reachesLinkedOutcome (hx : pre x)
    (hO : ReachesLinkedOutcome body h
      (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)) out)
    (hBad : ¬ PanicOutcomeOk (post x) (panicCond x) out) :
    ¬ PanicsOnlyIf (mirHandledTrees body h callees) pre post panicCond := by
  intro hC
  obtain ⟨tr, hr⟩ := hO.exists_reachesRet
  exact hBad ((hC x hx).2 tr out hr)

/-- Reaching `.panic` on an input in `pre` refutes `NeverPanics`. -/
theorem not_neverPanics_of_reachesLinkedPanic (hx : pre x)
    (hO : ReachesLinkedOutcome body h
      (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)) .panic) :
    ¬ NeverPanics (mirHandledTrees body h callees) pre post :=
  not_panicsOnlyIf_of_reachesLinkedOutcome hx hO (fun hF => hF)

/-- One handler reaching a disallowed outcome refutes `MirModularPanicsWithPolicyOnlyIf`. -/
theorem not_mirModularPanicsWithPolicyOnlyIf_of_reachesLinkedOutcome
    {envAssumed : ExternalCallHandler → Prop} (hEnv : envAssumed h) (hx : pre x)
    (hO : ReachesLinkedOutcome body h
      (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)) out)
    (hBad : ¬ PolicyOutcomeOk policy x (post x) (panicCond x) out) :
    ¬ MirModularPanicsWithPolicyOnlyIf body envAssumed pre post panicCond policy callees :=
  fun hC => not_panicsWithPolicyOnlyIf_of_reachesLinkedOutcome hx hO hBad (hC h hEnv)

/-- One handler reaching a disallowed outcome refutes `MirModularPanicsOnlyIf`. -/
theorem not_mirModularPanicsOnlyIf_of_reachesLinkedOutcome
    {envAssumed : ExternalCallHandler → Prop} (hEnv : envAssumed h) (hx : pre x)
    (hO : ReachesLinkedOutcome body h
      (.running (initMachineStateWithMemoryAndCallees body x.1 x.2 callees)) out)
    (hBad : ¬ PanicOutcomeOk (post x) (panicCond x) out) :
    ¬ MirModularPanicsOnlyIf body envAssumed pre post panicCond callees :=
  fun hC => not_panicsOnlyIf_of_reachesLinkedOutcome hx hO hBad (hC h hEnv)

end LinkedOutcomeRefutation

/--
`disableFrameBorrows` leaves `borrows` unchanged whenever no entry targets a
local `< nLocals` in frame `depth`.
-/
theorem disableFrameBorrows_eq_self :
    ∀ (borrows : List BorrowEntry) (depth nLocals : Nat),
      (∀ b, b ∈ borrows → b.targetFrameDepth ≠ depth ∨ nLocals ≤ b.targetLocal) →
      disableFrameBorrows borrows depth nLocals = borrows
  | .nil, _, _, _ => rfl
  | entry :: rest, depth, nLocals, h => by
    unfold disableFrameBorrows
    have hHead : entry.targetFrameDepth ≠ depth ∨ nLocals ≤ entry.targetLocal :=
      h entry (List.mem_cons_self)
    have hCond : Bool.and (Nat.beq entry.targetFrameDepth depth)
        (Nat.blt entry.targetLocal nLocals) = false := by
      rcases hHead with hNe | hGe
      · have hEqF : Nat.beq entry.targetFrameDepth depth = false := by
          cases hB : Nat.beq entry.targetFrameDepth depth with
          | false => rfl
          | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hB))
        rw [hEqF]
        rfl
      · have hLtF : Nat.blt entry.targetLocal nLocals = false := by
          cases hB : Nat.blt entry.targetLocal nLocals with
          | false => rfl
          | true =>
            have hLt : entry.targetLocal < nLocals := by
              unfold Nat.blt at hB
              exact Nat.le_of_ble_eq_true hB
            exact False.elim ((Nat.not_lt.2 hGe) hLt)
        rw [hLtF, Bool.and_false]
    rw [hCond]
    exact congrArg (entry :: ·)
      (disableFrameBorrows_eq_self rest depth nLocals
        (fun b hb => h b (List.mem_cons_of_mem entry hb)))

/-! ### Unwind actions at an external call site -/

section UnwindActions

variable (s : MachineState) (localsAfterArgs : List LocalSlot) (destination : Place)
  (targetBb : BasicBlockIdx) (memAfter : Memory)

/-- An unwinding answer dispatches the call's `UnwindAction`. -/
theorem resumeExternalCall_panicked (unwind : UnwindAction) :
    resumeExternalCall s localsAfterArgs destination targetBb unwind
        (.panicked memAfter) =
      applyUnwindAction s localsAfterArgs memAfter unwind :=
  rfl

/-- An aborting answer halts the caller with `.abort`, whatever the `UnwindAction`. -/
theorem resumeExternalCall_aborted (unwind : UnwindAction) :
    resumeExternalCall s localsAfterArgs destination targetBb unwind .aborted =
      .halted .abort :=
  rfl

/--
`UnwindAction.continue_` in the root frame: a callee panic becomes a panic of
the caller, so the caller's panic condition has to cover the callee's.
-/
theorem resumeExternalCall_panicked_continue (hRoot : memAfter.callStack = .nil) :
    resumeExternalCall s localsAfterArgs destination targetBb .continue_
        (.panicked memAfter) =
      .halted .panic := by
  rw [resumeExternalCall_panicked]
  unfold applyUnwindAction
  rw [hRoot]
  rfl

/--
`UnwindAction.cleanup`: a callee panic resumes the caller at the cleanup block
with the memory the callee presented.
-/
theorem resumeExternalCall_panicked_cleanup (cleanupBb : BasicBlockIdx) :
    resumeExternalCall s localsAfterArgs destination targetBb (.cleanup cleanupBb)
        (.panicked memAfter) =
      .running
        { frame :=
            { s.frame with
              blockIdx := cleanupBb
              stmtIdx := 0
              locals := localsAfterArgs }
          memory := memAfter } :=
  rfl

/--
`UnwindAction.terminate`: a callee panic becomes an abort of the caller, so the
caller's abort policy has to admit it.
-/
theorem resumeExternalCall_panicked_terminate :
    resumeExternalCall s localsAfterArgs destination targetBb .terminate
        (.panicked memAfter) =
      .halted .abort :=
  rfl

/-- `UnwindAction.unreachable`: a callee panic is undefined behavior of the caller. -/
theorem resumeExternalCall_panicked_unreachable :
    resumeExternalCall s localsAfterArgs destination targetBb .unreachable
        (.panicked memAfter) =
      .faulted .ub :=
  rfl

/-- A diverging call dispatches an unwinding answer in the same way. -/
theorem resumeExternalDivergingCall_panicked (unwind : UnwindAction) :
    resumeExternalDivergingCall s localsAfterArgs unwind (.panicked memAfter) =
      applyUnwindAction s localsAfterArgs memAfter unwind :=
  rfl

/-- A normal return from a diverging call is undefined behavior. -/
theorem resumeExternalDivergingCall_returned (unwind : UnwindAction) (retVal : Value) :
    resumeExternalDivergingCall s localsAfterArgs unwind (.returned retVal memAfter) =
      .faulted .ub :=
  rfl

/-- An aborting answer to a diverging call halts with `.abort`. -/
theorem resumeExternalDivergingCall_aborted (unwind : UnwindAction) :
    resumeExternalDivergingCall s localsAfterArgs unwind .aborted = .halted .abort :=
  rfl

/-- At the root frame, a normal return from a tail call halts with that return value and memory. -/
theorem resumeExternalTailCall_returned_root (retVal : Value)
    (hRoot : memAfter.callStack = .nil) :
    resumeExternalTailCall (.returned retVal memAfter) =
      .halted (.normal (retVal, memAfter)) := by
  simp only [resumeExternalTailCall, hRoot]

/-- At the root frame, an unwinding tail call halts with `.panic`. -/
theorem resumeExternalTailCall_panicked_root (hRoot : memAfter.callStack = .nil) :
    resumeExternalTailCall (.panicked memAfter) = .halted .panic := by
  simp only [resumeExternalTailCall, hRoot, unwindFromCallStack]

/-- An aborting tail call halts with `.abort`. -/
theorem resumeExternalTailCall_aborted :
    resumeExternalTailCall .aborted = .halted .abort :=
  rfl

/-! ### Preservation of `callees` and `traitImpls` across call resumption -/

private theorem commitForeignFrameLocals_preserves_tables
    {mem mem' : Memory} {target : ForeignFrameTarget} {locals' : List LocalSlot}
    (h : commitForeignFrameLocals mem target locals' = .some mem') :
    mem'.callees = mem.callees ∧ mem'.traitImpls = mem.traitImpls := by
  unfold commitForeignFrameLocals at h
  split at h
  · injection h with hEq; subst hEq; exact ⟨rfl, rfl⟩
  · split at h
    · split at h
      · injection h with hEq; subst hEq; exact ⟨rfl, rfl⟩
      · contradiction
    · contradiction

private theorem foreignFrameDerefWrite_preserves_tables
    {locals₁ locals₂ : List LocalSlot} {mem₁ mem₂ : Memory} {dst : Place}
    {restProj : List ProjectionElem} {val : Value} {localDecls : List LocalDecl}
    {layouts : LayoutTable}
    (h : foreignFrameDerefWrite locals₁ mem₁ dst restProj val localDecls layouts =
      .ok locals₂ mem₂) :
    mem₂.callees = mem₁.callees ∧ mem₂.traitImpls = mem₁.traitImpls := by
  unfold foreignFrameDerefWrite at h
  repeat' (first | contradiction | split at h)
  all_goals
    rename_i hCommit
    injection h with _ hMem
    subst hMem
    have hTab := commitForeignFrameLocals_preserves_tables hCommit
    exact hTab

private theorem writeReturnDestination_preserves_tables
    {callerLocals updatedLocals : List LocalSlot} {mem mem' : Memory} {dst : Place}
    {retVal : Value} {localDecls : List LocalDecl} {layouts : LayoutTable}
    (h : writeReturnDestination callerLocals mem dst retVal localDecls layouts =
      .ok updatedLocals mem') :
    mem'.callees = mem.callees ∧ mem'.traitImpls = mem.traitImpls := by
  unfold writeReturnDestination at h
  cases hProj : dst.projection with
  | nil =>
    simp only [hProj] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · injection h with _ hMem; subst hMem; exact ⟨rfl, rfl⟩
        · contradiction
    · contradiction
  | cons p rest =>
    cases p with
    | deref =>
      simp only [hProj] at h
      split at h
      · split at h
        · contradiction
        · injection h with _ hMem; subst hMem; exact ⟨rfl, rfl⟩
      · exact foreignFrameDerefWrite_preserves_tables h
      · contradiction
    | _ =>
      simp only [hProj] at h
      split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · split at h
            · injection h with _ hMem; subst hMem; exact ⟨rfl, rfl⟩
            · contradiction
          · contradiction
          · contradiction

/-- Unwinding up the call stack never modifies `callees` or `traitImpls`. -/
theorem unwindFromCallStack_preserves_tables :
    ∀ (stack : List SavedCallerFrame) (mem : Memory) (nextState : MachineState),
      unwindFromCallStack stack mem = .running nextState →
      nextState.memory.callees = mem.callees ∧ nextState.memory.traitImpls = mem.traitImpls
  | .nil, _, _, h => nomatch h
  | caller :: restStack, mem, nextState, h => by
    simp only [unwindFromCallStack] at h
    cases hUnw : caller.returnUnwind with
    | unreachable => simp only [hUnw] at h; nomatch h
    | terminate => simp only [hUnw] at h; nomatch h
    | continue_ =>
      simp only [hUnw] at h
      have hRec := unwindFromCallStack_preserves_tables restStack _ nextState h
      exact hRec
    | cleanup cleanupBb =>
      simp only [hUnw] at h
      injection h with hEq
      subst hEq
      exact ⟨rfl, rfl⟩

/-- Dispatching an `UnwindAction` never modifies `callees` or `traitImpls`. -/
theorem applyUnwindAction_preserves_tables (unwind : UnwindAction)
    {nextState : MachineState}
    (h : applyUnwindAction s localsAfterArgs memAfter unwind = .running nextState) :
    nextState.memory.callees = memAfter.callees ∧
      nextState.memory.traitImpls = memAfter.traitImpls := by
  cases unwind with
  | unreachable => nomatch h
  | terminate => nomatch h
  | continue_ => exact unwindFromCallStack_preserves_tables memAfter.callStack memAfter nextState h
  | cleanup cleanupBb =>
    injection h with hEq
    subst hEq
    exact ⟨rfl, rfl⟩

/--
Resuming after a returning external call (`resumeExternalCall`) preserves the
answer memory's `callees` and `traitImpls` into the resumed caller state.
-/
theorem resumeExternalCall_returned_preserves_tables (unwind : UnwindAction)
    {retVal : Value} {nextState : MachineState}
    (h : resumeExternalCall s localsAfterArgs destination targetBb unwind
        (.returned retVal memAfter) = .running nextState) :
    nextState.memory.callees = memAfter.callees ∧
      nextState.memory.traitImpls = memAfter.traitImpls := by
  simp only [resumeExternalCall] at h
  cases hProj : destination.projection with
  | nil =>
    simp only [hProj] at h
    split at h
    · injection h with hEq; subst hEq; exact ⟨rfl, rfl⟩
    · contradiction
    · contradiction
  | cons p rest =>
    cases p with
    | deref =>
      simp only [hProj] at h
      split at h
      · split at h
        · contradiction
        · injection h with hEq; subst hEq; exact ⟨rfl, rfl⟩
      · cases hFor : foreignFrameDerefWrite localsAfterArgs memAfter destination rest retVal with
        | ok updatedLocals mem' =>
          simp only [hFor] at h
          injection h with hEq
          subst hEq
          exact foreignFrameDerefWrite_preserves_tables hFor
        | ub => simp only [hFor] at h; nomatch h
        | unsupported => simp only [hFor] at h; nomatch h
      · contradiction
    | _ =>
      simp only [hProj] at h
      split at h
      · injection h with hEq; subst hEq; exact ⟨rfl, rfl⟩
      · contradiction
      · contradiction

/--
Resuming after an unwinding external call preserves the answer memory's
`callees` and `traitImpls` into the resumed cleanup state.
-/
theorem resumeExternalCall_panicked_preserves_tables (unwind : UnwindAction)
    {nextState : MachineState}
    (h : resumeExternalCall s localsAfterArgs destination targetBb unwind
        (.panicked memAfter) = .running nextState) :
    nextState.memory.callees = memAfter.callees ∧
      nextState.memory.traitImpls = memAfter.traitImpls :=
  applyUnwindAction_preserves_tables s localsAfterArgs memAfter unwind h

/--
Resuming after a diverging external call preserves the answer memory's
`callees` and `traitImpls` into the resumed cleanup state.
-/
theorem resumeExternalDivergingCall_panicked_preserves_tables (unwind : UnwindAction)
    {nextState : MachineState}
    (h : resumeExternalDivergingCall s localsAfterArgs unwind (.panicked memAfter) =
      .running nextState) :
    nextState.memory.callees = memAfter.callees ∧
      nextState.memory.traitImpls = memAfter.traitImpls :=
  applyUnwindAction_preserves_tables s localsAfterArgs memAfter unwind h

/--
Resuming after a tail call preserves the answer memory's `callees` and
`traitImpls` whenever execution continues in a suspended caller frame.
-/
theorem resumeExternalTailCall_returned_preserves_tables {retVal : Value}
    {nextState : MachineState}
    (h : resumeExternalTailCall (.returned retVal memAfter) = .running nextState) :
    nextState.memory.callees = memAfter.callees ∧
      nextState.memory.traitImpls = memAfter.traitImpls := by
  simp only [resumeExternalTailCall] at h
  cases hStack : memAfter.callStack with
  | nil => simp only [hStack] at h; nomatch h
  | cons caller restStack =>
    simp only [hStack] at h
    cases hDiv : caller.isDiverging with
    | true => simp only [hDiv] at h; nomatch h
    | false =>
      simp only [hDiv] at h
      cases hWr : writeReturnDestination caller.frame.locals
          { memAfter with
            callStack := restStack
            activeCallee := .some caller.callerBody
            activeProtectors := restoreCallerProtectors caller }
          caller.destination retVal caller.callerBody.localDecls
          caller.callerBody.layouts with
      | ok updatedLocals mem' =>
        simp only [hWr] at h
        injection h with hEq
        subst hEq
        have hTab := writeReturnDestination_preserves_tables hWr
        exact hTab
      | ub => simp only [hWr] at h; nomatch h
      | unsupported => simp only [hWr] at h; nomatch h

theorem resumeExternalTailCall_panicked_preserves_tables {nextState : MachineState}
    (h : resumeExternalTailCall (.panicked memAfter) = .running nextState) :
    nextState.memory.callees = memAfter.callees ∧
      nextState.memory.traitImpls = memAfter.traitImpls :=
  unwindFromCallStack_preserves_tables memAfter.callStack memAfter nextState h

end UnwindActions

/-! ## 6. Runtime Call-Boundary Guard (`CalleeTableExcludes`) -/

/--
Runtime call-boundary guard for `targetDefPath`: `lookupCallee` finds no body
for `targetDefPath` in `mem.callees` under `mem.traitImpls`, for every caller
`LayoutTable` and every list of type arguments. The guard reads only the callee
table and the trait-implementation table of `mem`, so it does not depend on the
active frame, the call stack, or the borrow state.

While the guard holds, a call to `targetDefPath` cannot step into a body: it
leaves the machine as a `MirCallE` request, where a call contract applies.

Reference (`compiler/rustc_middle/src/mir/syntax.rs` at commit
`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`):
<https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/mir/syntax.rs#L1192-L1203>

> "Block ends with the call of a function."
-/
def CalleeTableExcludes (mem : Memory) (targetDefPath : DefPath) : Prop :=
  ∀ (callerLayouts : LayoutTable) (typeArgs : List RigidTy),
    lookupCallee mem.callees callerLayouts targetDefPath typeArgs mem.traitImpls = .none

/-- Runtime call-boundary guard for every contracted callee in `targets`. -/
def RuntimeCallBoundaryGuarded (mem : Memory) (targets : List DefPath) : Prop :=
  ∀ targetDefPath, targetDefPath ∈ targets → CalleeTableExcludes mem targetDefPath

theorem RuntimeCallBoundaryGuarded.excludes {mem : Memory} {targets : List DefPath}
    {targetDefPath : DefPath} (h : RuntimeCallBoundaryGuarded mem targets)
    (hMem : targetDefPath ∈ targets) : CalleeTableExcludes mem targetDefPath :=
  h targetDefPath hMem

/-- The guard depends only on `callees` and `traitImpls`. -/
theorem CalleeTableExcludes.of_tables_eq {mem mem' : Memory} {targetDefPath : DefPath}
    (hCallees : mem'.callees = mem.callees) (hTraits : mem'.traitImpls = mem.traitImpls)
    (h : CalleeTableExcludes mem targetDefPath) :
    CalleeTableExcludes mem' targetDefPath := by
  intro callerLayouts typeArgs
  rw [hCallees, hTraits]
  exact h callerLayouts typeArgs

/-- The guard is preserved in both directions by a memory change that keeps both tables. -/
theorem calleeTableExcludes_iff_of_tables_eq {mem mem' : Memory} {targetDefPath : DefPath}
    (hCallees : mem'.callees = mem.callees) (hTraits : mem'.traitImpls = mem.traitImpls) :
    CalleeTableExcludes mem' targetDefPath ↔ CalleeTableExcludes mem targetDefPath :=
  ⟨CalleeTableExcludes.of_tables_eq hCallees.symm hTraits.symm,
   CalleeTableExcludes.of_tables_eq hCallees hTraits⟩

/-- `RuntimeCallBoundaryGuarded` depends only on `callees` and `traitImpls`. -/
theorem RuntimeCallBoundaryGuarded.of_tables_eq {mem mem' : Memory}
    {targets : List DefPath}
    (hCallees : mem'.callees = mem.callees) (hTraits : mem'.traitImpls = mem.traitImpls)
    (h : RuntimeCallBoundaryGuarded mem targets) :
    RuntimeCallBoundaryGuarded mem' targets :=
  fun p hp => (h p hp).of_tables_eq hCallees hTraits

/--
The guard survives an external call whose answer preserves the call frame and
`traitImpls`.
-/
theorem CalleeTableExcludes.of_callFrameAndTraitsPreserved {before after : Memory}
    {targetDefPath : DefPath}
    (hPres : callFrameAndTraitsPreserved before after)
    (h : CalleeTableExcludes before targetDefPath) :
    CalleeTableExcludes after targetDefPath :=
  h.of_tables_eq hPres.1.1 hPres.2

/--
Sequential external calls: the guard holds in the memory returned by a call
whose contract was strengthened with `withTraitsPreserved`.
-/
theorem CalleeTableExcludes.of_withTraitsPreserved_returned
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {req : MirCallReq} {retVal : Value} {memAfter : Memory} {targetDefPath : DefPath}
    (hPost : (P.withTraitsPreserved.toPolicyMirCallContract policy).post req
      (.returned retVal memAfter))
    (h : CalleeTableExcludes req.memory targetDefPath) :
    CalleeTableExcludes memAfter targetDefPath :=
  h.of_callFrameAndTraitsPreserved
    (P.callFrameAndTraitsPreserved_of_returned policy hPost)

/--
Sequential external calls: the guard holds in the memory presented by an
unwinding call whose contract was strengthened with `withTraitsPreserved`.
-/
theorem CalleeTableExcludes.of_withTraitsPreserved_panicked
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {req : MirCallReq} {memAfter : Memory} {targetDefPath : DefPath}
    (hPost : (P.withTraitsPreserved.toPolicyMirCallContract policy).post req
      (.panicked memAfter))
    (h : CalleeTableExcludes req.memory targetDefPath) :
    CalleeTableExcludes memAfter targetDefPath :=
  h.of_callFrameAndTraitsPreserved
    (P.callFrameAndTraitsPreserved_of_panicked policy hPost)

/--
End-to-end call-resumption guard preservation: after an external call whose
contract carries `withTraitsPreserved`, `resumeExternalCall` preserves
`CalleeTableExcludes` into the resumed caller state (across both normal
destination writeback and unwind cleanup dispatch).
-/
theorem CalleeTableExcludes.of_resumeExternalCall_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {s nextState : MachineState} {localsAfterArgs : List LocalSlot}
    {destination : Place} {targetBb : BasicBlockIdx} {unwind : UnwindAction}
    {req : MirCallReq} {ans : MirCallAns} {targetDefPath : DefPath}
    (hPost : (P.withTraitsPreserved.toPolicyMirCallContract policy).post req ans)
    (hRes : resumeExternalCall s localsAfterArgs destination targetBb unwind ans =
      .running nextState)
    (h : CalleeTableExcludes req.memory targetDefPath) :
    CalleeTableExcludes nextState.memory targetDefPath := by
  cases ans with
  | returned retVal memAfter =>
    obtain ⟨hC, hT⟩ :=
      resumeExternalCall_returned_preserves_tables s localsAfterArgs destination targetBb
        memAfter unwind hRes
    exact (h.of_withTraitsPreserved_returned P policy hPost).of_tables_eq hC hT
  | panicked memAfter =>
    obtain ⟨hC, hT⟩ :=
      resumeExternalCall_panicked_preserves_tables s localsAfterArgs destination targetBb
        memAfter unwind hRes
    exact (h.of_withTraitsPreserved_panicked P policy hPost).of_tables_eq hC hT
  | aborted => nomatch hRes

/-- End-to-end guard preservation across `resumeExternalDivergingCall`. -/
theorem CalleeTableExcludes.of_resumeExternalDivergingCall_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {s nextState : MachineState} {localsAfterArgs : List LocalSlot}
    {unwind : UnwindAction} {req : MirCallReq} {ans : MirCallAns}
    {targetDefPath : DefPath}
    (hPost : (P.withTraitsPreserved.toPolicyMirCallContract policy).post req ans)
    (hRes : resumeExternalDivergingCall s localsAfterArgs unwind ans = .running nextState)
    (h : CalleeTableExcludes req.memory targetDefPath) :
    CalleeTableExcludes nextState.memory targetDefPath := by
  cases ans with
  | returned _ _ => nomatch hRes
  | panicked memAfter =>
    obtain ⟨hC, hT⟩ :=
      resumeExternalDivergingCall_panicked_preserves_tables s localsAfterArgs memAfter
        unwind hRes
    exact (h.of_withTraitsPreserved_panicked P policy hPost).of_tables_eq hC hT
  | aborted => nomatch hRes

/-- End-to-end guard preservation across `resumeExternalTailCall`. -/
theorem CalleeTableExcludes.of_resumeExternalTailCall_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {nextState : MachineState} {req : MirCallReq} {ans : MirCallAns}
    {targetDefPath : DefPath}
    (hPost : (P.withTraitsPreserved.toPolicyMirCallContract policy).post req ans)
    (hRes : resumeExternalTailCall ans = .running nextState)
    (h : CalleeTableExcludes req.memory targetDefPath) :
    CalleeTableExcludes nextState.memory targetDefPath := by
  cases ans with
  | returned retVal memAfter =>
    obtain ⟨hC, hT⟩ := resumeExternalTailCall_returned_preserves_tables memAfter hRes
    exact (h.of_withTraitsPreserved_returned P policy hPost).of_tables_eq hC hT
  | panicked memAfter =>
    obtain ⟨hC, hT⟩ := resumeExternalTailCall_panicked_preserves_tables memAfter hRes
    exact (h.of_withTraitsPreserved_panicked P policy hPost).of_tables_eq hC hT
  | aborted => nomatch hRes

/-- Disabling the borrows of a torn-down frame does not affect the guard. -/
theorem CalleeTableExcludes.with_borrows {mem : Memory} {targetDefPath : DefPath}
    (borrows : List BorrowEntry) (h : CalleeTableExcludes mem targetDefPath) :
    CalleeTableExcludes { mem with borrows := borrows } targetDefPath :=
  h.of_tables_eq rfl rfl

/-! ### Full-step and multi-step preservation of `callees` and `traitImpls` -/

section StepTablesPreservation

/-- Two memories agree on both `callees` and `traitImpls`. -/
def TablesPreserved (m₁ m₂ : Memory) : Prop :=
  m₂.callees = m₁.callees ∧ m₂.traitImpls = m₁.traitImpls

theorem TablesPreserved.trans {m₁ m₂ m₃ : Memory}
    (h₁ : TablesPreserved m₁ m₂) (h₂ : TablesPreserved m₂ m₃) :
    TablesPreserved m₁ m₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem CalleeTableExcludes.of_tablesPreserved {m₁ m₂ : Memory} {targetDefPath : DefPath}
    (hTab : TablesPreserved m₁ m₂) (h : CalleeTableExcludes m₁ targetDefPath) :
    CalleeTableExcludes m₂ targetDefPath :=
  h.of_tables_eq hTab.1 hTab.2

/-- An `RvalueEvalResult` preserves `mem`'s callee and trait-impl tables if it succeeds. -/
def RvaluePreservesTables (mem : Memory) : RvalueEvalResult → Prop
  | .ok _ _ mem' => TablesPreserved mem mem'
  | .ub | .unsupported => True

/-- A `MirExecState` preserves `mem`'s callee and trait-impl tables if it is `.running`. -/
def ExecStatePreservesTables (mem : Memory) : MirExecState → Prop
  | .running s' => TablesPreserved mem s'.memory
  | .halted _ | .faulted _ => True

/-- A `MirCallAns` preserves `reqMem`'s callee and trait-impl tables on return/unwind. -/
def CallAnsPreservesTables (reqMem : Memory) : MirCallAns → Prop
  | .returned _ m | .panicked m => TablesPreserved reqMem m
  | .aborted => True

/--
A one-step `MirStepNode` preserves `mem`'s callee and trait-impl tables across
silent transitions, visible observations, and external calls (carrying `mem`'s
tables into the emitted `MirCallReq` and, for every table-preserving answer,
into the resumed `MirExecState`).
-/
def StepNodePreservesTables (mem : Memory) : MirStepNode → Prop
  | .ret _ => True
  | .tau st' => ExecStatePreservesTables mem st'
  | .vis (.inl _) _ => True
  | .vis (.inr (.inl _)) k => ExecStatePreservesTables mem (k PUnit.unit)
  | .vis (.inr (.inr (.call req))) k =>
    TablesPreserved mem req.memory ∧
      ∀ ans, CallAnsPreservesTables req.memory ans → ExecStatePreservesTables mem (k ans)

/-- Optional step node (e.g. `evalDirectRustIntrinsic?`) preserves tables when `.some`. -/
def OptStepNodePreservesTables (mem : Memory) : Option MirStepNode → Prop
  | .none => True
  | .some node => StepNodePreservesTables mem node

private theorem OptStepNodePreservesTables.some_of {mem : Memory} {node : MirStepNode}
    (h : StepNodePreservesTables mem node) : OptStepNodePreservesTables mem (.some node) :=
  h

private theorem StepNodePreservesTables.extCall_of {mem : Memory} {req : MirCallReq}
    {k : MirCallAns → MirExecState}
    (hReq : TablesPreserved mem req.memory)
    (hK : ∀ ans, CallAnsPreservesTables req.memory ans → ExecStatePreservesTables mem (k ans)) :
    StepNodePreservesTables mem (MirStepNode.extCall req k) :=
  ⟨hReq, hK⟩

private theorem StepNodePreservesTables.emitStep {mem : Memory} {obs : MirObs}
    {s' : MachineState} (h : TablesPreserved mem s'.memory) :
    StepNodePreservesTables mem (MirStepNode.emitStep obs s') := by
  cases obs <;> exact h

private theorem StepNodePreservesTables.mono {m₁ m₂ : Memory} {node : MirStepNode}
    (h : TablesPreserved m₁ m₂) (hn : StepNodePreservesTables m₂ node) :
    StepNodePreservesTables m₁ node := by
  cases node with
  | ret _ => trivial
  | tau st' =>
    cases st' with
    | running s' => exact h.trans hn
    | halted _ | faulted _ => trivial
  | vis i k =>
    rcases i with f | (e | ⟨req⟩)
    · trivial
    · cases hK : k PUnit.unit with
      | running s' =>
        simp only [StepNodePreservesTables, hK, ExecStatePreservesTables] at hn ⊢
        exact h.trans hn
      | halted _ | faulted _ =>
        simp only [StepNodePreservesTables, hK, ExecStatePreservesTables]
    · refine ⟨h.trans hn.1, fun ans hAns => ?_⟩
      have hK := hn.2 ans hAns
      cases hk : k ans with
      | running s' =>
        simp only [hk, ExecStatePreservesTables] at hK ⊢
        exact h.trans hK
      | halted _ | faulted _ =>
        simp only [ExecStatePreservesTables]

private theorem internFnPtr_preserves_tables (mem : Memory) (defPath : DefPath)
    (typeArgs : List RigidTy) (fnSig : Option RigidTy) :
    TablesPreserved mem (internFnPtr mem defPath typeArgs fnSig).2 := by
  unfold internFnPtr; try dsimp only
  split <;> exact ⟨rfl, rfl⟩

private theorem evalUnaryNot_preserves_tables (sc : ScalarInt) (optTy : Option Ty)
    (locals : List LocalSlot) (mem : Memory) :
    RvaluePreservesTables mem (evalUnaryNot sc optTy locals mem) := by
  unfold evalUnaryNot; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalSignedDiv_preserves_tables (a b sz : Nat) (locals : List LocalSlot)
    (mem : Memory) :
    RvaluePreservesTables mem (evalSignedDiv a b sz locals mem) := by
  unfold evalSignedDiv; try dsimp only
  split <;> first | exact trivial | exact ⟨rfl, rfl⟩

private theorem evalSignedRem_preserves_tables (a b sz : Nat) (locals : List LocalSlot)
    (mem : Memory) :
    RvaluePreservesTables mem (evalSignedRem a b sz locals mem) := by
  unfold evalSignedRem; try dsimp only
  split <;> first | exact trivial | exact ⟨rfl, rfl⟩

private theorem evalScalarBinOp_preserves_tables (op : BinOp) (lhs rhs : ScalarInt)
    (locals : List LocalSlot) (mem : Memory) (isSigned : Bool) :
    RvaluePreservesTables mem (evalScalarBinOp op lhs rhs locals mem isSigned) := by
  unfold evalScalarBinOp; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalSignedDiv_preserves_tables _ _ _ _ _
    | exact evalSignedRem_preserves_tables _ _ _ _ _
    | split)

private theorem evalByteCast_preserves_tables (locals : List LocalSlot) (op : Operand)
    (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem (evalByteCast locals op targetTy mem localDecls layouts) := by
  unfold evalByteCast; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalUnsafeFnPointer_preserves_tables (locals : List LocalSlot) (op : Operand)
    (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalUnsafeFnPointer locals op targetTy mem localDecls layouts) := by
  unfold evalUnsafeFnPointer; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem deriveStackElemThinPtr_preserves_tables (locals : List LocalSlot) (mem : Memory)
    (ptrVal : ProvenancePtr) (parentEntry : BorrowEntry) (elemCountOpt : Option Nat)
    (ptrBytes : Nat) :
    RvaluePreservesTables mem
      (deriveStackElemThinPtr locals mem ptrVal parentEntry elemCountOpt ptrBytes) := by
  unfold deriveStackElemThinPtr; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalUnsizeCoercion_preserves_tables (locals : List LocalSlot) (op : Operand)
    (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem (evalUnsizeCoercion locals op targetTy mem localDecls layouts) := by
  unfold evalUnsizeCoercion; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact deriveStackElemThinPtr_preserves_tables _ _ _ _ _ _
    | split)

private theorem evalReifyFnPointer_preserves_tables (locals : List LocalSlot) (op : Operand)
    (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable)
    (coercionKind : String) :
    RvaluePreservesTables mem
      (evalReifyFnPointer locals op targetTy mem localDecls layouts coercionKind) := by
  unfold evalReifyFnPointer; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalUnsizeCoercion_preserves_tables _ _ _ _ _ _
    | exact evalUnsafeFnPointer_preserves_tables _ _ _ _ _ _
    | exact deriveStackElemThinPtr_preserves_tables _ _ _ _ _ _
    | (have hI := internFnPtr_preserves_tables mem _ _ _; split; exact hI)
    | split)

private theorem evalFnPtrToPtr_preserves_tables (locals : List LocalSlot) (op : Operand)
    (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem (evalFnPtrToPtr locals op targetTy mem localDecls layouts) := by
  unfold evalFnPtrToPtr; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalPlaceLen_preserves_tables (locals : List LocalSlot) (place : Place)
    (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem (evalPlaceLen locals place mem localDecls layouts) := by
  unfold evalPlaceLen; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalWidePtrRelBinOp_preserves_tables (op : BinOp)
    (lhsThin lhsMeta rhsThin rhsMeta : Value) (locals₂ : List LocalSlot) (mem : Memory)
    (localDecls : List LocalDecl) (layouts : LayoutTable) (ptrBytes : Nat) :
    RvaluePreservesTables mem
      (evalWidePtrRelBinOp op lhsThin lhsMeta rhsThin rhsMeta locals₂ mem localDecls layouts
        ptrBytes) := by
  unfold evalWidePtrRelBinOp; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalScalarBinOp_preserves_tables _ _ _ _ _ _
    | split)

private theorem evalWidePtrAggregateRelBinOp_preserves_tables (op : BinOp) (lhsOp : Operand)
    (lhsVar : Nat) (lhsFields : List Value) (rhsVar : Nat) (rhsFields : List Value)
    (locals₂ : List LocalSlot) (mem : Memory) (localDecls : List LocalDecl)
    (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalWidePtrAggregateRelBinOp op lhsOp lhsVar lhsFields rhsVar rhsFields locals₂ mem
        localDecls layouts) := by
  unfold evalWidePtrAggregateRelBinOp; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalWidePtrRelBinOp_preserves_tables _ _ _ _ _ _ _ _ _ _
    | split)

private theorem evalScalarPtrOffsetBinOp_preserves_tables (locals₂ : List LocalSlot)
    (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) (lhsOp : Operand)
    (lhs rhs : ScalarInt) :
    RvaluePreservesTables mem
      (evalScalarPtrOffsetBinOp locals₂ mem localDecls layouts lhsOp lhs rhs) := by
  unfold evalScalarPtrOffsetBinOp; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalPtrOffsetBinOp_preserves_tables (locals₂ : List LocalSlot) (mem : Memory)
    (localDecls : List LocalDecl) (layouts : LayoutTable) (lhsOp : Operand)
    (ptrVal : ProvenancePtr) (sz : Nat) (offsetSc : ScalarInt) :
    RvaluePreservesTables mem
      (evalPtrOffsetBinOp locals₂ mem localDecls layouts lhsOp ptrVal sz offsetSc) := by
  unfold evalPtrOffsetBinOp; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalSliceFatPtrDerefBorrow_preserves_tables
    (locals : List LocalSlot) (mem : Memory) (parentPtr : ProvenancePtr) (ptrSz : Nat)
    (lenSc : ScalarInt) (restProj : List ProjectionElem) (perm : TreeBorrowPerm)
    (isMut : Bool) (pointeeTyOpt : Option Ty) (layouts : LayoutTable)
    (checkPerm : Bool) (localDecls : List LocalDecl)
    (accessedTyOpt : Option Ty) (checkResultRefAlign : Bool) :
    RvaluePreservesTables mem
      (evalSliceFatPtrDerefBorrow locals mem parentPtr ptrSz lenSc restProj perm
        isMut pointeeTyOpt layouts checkPerm localDecls accessedTyOpt checkResultRefAlign) := by
  unfold evalSliceFatPtrDerefBorrow; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalGlobalThinPtrDerefBorrow_preserves_tables
    (locals : List LocalSlot) (mem : Memory) (alloc : CapturedAllocation)
    (parentPtr : ProvenancePtr) (ptrSz : Nat) (restProj : List ProjectionElem)
    (isMut : Bool) (pointeeTyOpt : Option Ty) (layouts : LayoutTable)
    (localDecls : List LocalDecl) (rawPtrMode : Bool) (accessedTyOpt : Option Ty) :
    RvaluePreservesTables mem
      (evalGlobalThinPtrDerefBorrow locals mem alloc parentPtr ptrSz restProj isMut
        pointeeTyOpt layouts localDecls rawPtrMode accessedTyOpt) := by
  unfold evalGlobalThinPtrDerefBorrow; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalScalarSliceFatPtrDerefRaw_preserves_tables
    (locals : List LocalSlot) (mem : Memory) (addrSc lenSc : ScalarInt)
    (restProj : List ProjectionElem) (pointeeTyOpt : Option Ty)
    (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalScalarSliceFatPtrDerefRaw locals mem addrSc lenSc restProj pointeeTyOpt
        localDecls layouts) := by
  unfold evalScalarSliceFatPtrDerefRaw; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalPlaceDiscriminant_preserves_tables (val : Value) (locals' : List LocalSlot)
    (mem : Memory) (place : Place) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalPlaceDiscriminant val locals' mem place localDecls layouts) := by
  unfold evalPlaceDiscriminant; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalRvalueRefDeref_preserves_tables (locals : List LocalSlot)
    (borrowKind : BorrowKind) (place : Place) (restProj : List ProjectionElem)
    (perm : TreeBorrowPerm) (mem : Memory) (localDecls : List LocalDecl)
    (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalRvalueRefDeref locals borrowKind place restProj perm mem localDecls layouts) := by
  unfold evalRvalueRefDeref; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalSliceFatPtrDerefBorrow_preserves_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | exact evalGlobalThinPtrDerefBorrow_preserves_tables _ _ _ _ _ _ _ _ _ _ _ _
    | split)

private theorem evalRvalueRawPtr_preserves_tables (locals : List LocalSlot)
    (mutability : Mutability) (place : Place) (mem : Memory) (localDecls : List LocalDecl)
    (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalRvalueRawPtr locals mutability place mem localDecls layouts) := by
  unfold evalRvalueRawPtr; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalSliceFatPtrDerefBorrow_preserves_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | exact evalGlobalThinPtrDerefBorrow_preserves_tables _ _ _ _ _ _ _ _ _ _ _ _
    | exact evalScalarSliceFatPtrDerefRaw_preserves_tables _ _ _ _ _ _ _ _
    | split)

private theorem evalCastPtrToPtr_preserves_tables (locals : List LocalSlot) (op : Operand)
    (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem (evalCastPtrToPtr locals op targetTy mem localDecls layouts) := by
  unfold evalCastPtrToPtr; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact deriveStackElemThinPtr_preserves_tables _ _ _ _ _ _
    | split)

private theorem evalPointerExposeProvenance_preserves_tables (locals : List LocalSlot)
    (op : Operand) (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl)
    (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalPointerExposeProvenance locals op targetTy mem localDecls layouts) := by
  unfold evalPointerExposeProvenance; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalPointerWithExposedProvenance_preserves_tables (locals : List LocalSlot)
    (op : Operand) (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl)
    (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalPointerWithExposedProvenance locals op targetTy mem localDecls layouts) := by
  unfold evalPointerWithExposedProvenance; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalAggregateRawPtr_preserves_tables (locals : List LocalSlot) (pointeeTy : Ty)
    (ops : List Operand) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalAggregateRawPtr locals pointeeTy ops mem localDecls layouts) := by
  unfold evalAggregateRawPtr; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalUnaryPtrMetadata_preserves_tables (locals : List LocalSlot) (op : Operand)
    (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem (evalUnaryPtrMetadata locals op mem localDecls layouts) := by
  unfold evalUnaryPtrMetadata; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalAggregateAdt_preserves_tables (locals : List LocalSlot) (defPath : DefPath)
    (variantIdx : VariantIdx) (activeField : Option FieldIdx) (ops : List Operand)
    (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalAggregateAdt locals defPath variantIdx activeField ops mem localDecls layouts) := by
  unfold evalAggregateAdt; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalFloatCastRvalue_preserves_tables (locals : List LocalSlot) (kind : CastKind)
    (op : Operand) (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl)
    (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalFloatCastRvalue locals kind op targetTy mem localDecls layouts) := by
  unfold evalFloatCastRvalue; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalNullaryOp_preserves_tables (locals : List LocalSlot) (op : NullOp)
    (argTy : Ty) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem (evalNullaryOp locals op argTy mem localDecls layouts) := by
  unfold evalNullaryOp; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalUseRvalue_preserves_tables (locals : List LocalSlot) (op : Operand)
    (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem (evalUseRvalue locals op mem localDecls layouts) := by
  unfold evalUseRvalue; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalShallowInitBox_preserves_tables (locals : List LocalSlot) (op : Operand)
    (contentTy : Ty) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalShallowInitBox locals op contentTy mem localDecls layouts) := by
  have hUse := evalUseRvalue_preserves_tables locals op mem localDecls layouts
  unfold evalShallowInitBox; try dsimp only
  cases h : evalUseRvalue locals op mem localDecls layouts with
  | ok v l' m' =>
    rw [h] at hUse
    dsimp only
    repeat' (first | exact trivial | exact hUse | split)
  | ub | unsupported =>
    dsimp only
    repeat' (first | exact trivial | split)

private theorem evalWrapUnsafeBinder_preserves_tables (locals : List LocalSlot) (op : Operand)
    (targetTy : Ty) (mem : Memory) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem
      (evalWrapUnsafeBinder locals op targetTy mem localDecls layouts) := by
  have hUse := evalUseRvalue_preserves_tables locals op mem localDecls layouts
  unfold evalWrapUnsafeBinder; try dsimp only
  cases h : evalUseRvalue locals op mem localDecls layouts with
  | ok v l' m' =>
    rw [h] at hUse
    dsimp only
    repeat' (first | exact trivial | exact hUse | split)
  | ub | unsupported =>
    dsimp only
    repeat' (first | exact trivial | split)

/-- Every `Rvalue` evaluation preserves `mem.callees` and `mem.traitImpls`. -/
theorem evalRvalue_preserves_tables (locals : List LocalSlot) (rv : Rvalue) (mem : Memory)
    (localDecls : List LocalDecl) (layouts : LayoutTable) :
    RvaluePreservesTables mem (evalRvalue locals rv mem localDecls layouts) := by
  unfold evalRvalue; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalUnaryNot_preserves_tables _ _ _ _
    | exact evalScalarBinOp_preserves_tables _ _ _ _ _ _
    | exact evalByteCast_preserves_tables _ _ _ _ _ _
    | exact evalUnsafeFnPointer_preserves_tables _ _ _ _ _ _
    | exact evalUnsizeCoercion_preserves_tables _ _ _ _ _ _
    | exact evalReifyFnPointer_preserves_tables _ _ _ _ _ _ _
    | exact evalFnPtrToPtr_preserves_tables _ _ _ _ _ _
    | exact evalPlaceLen_preserves_tables _ _ _ _ _
    | exact evalWidePtrAggregateRelBinOp_preserves_tables _ _ _ _ _ _ _ _ _ _
    | exact evalScalarPtrOffsetBinOp_preserves_tables _ _ _ _ _ _ _
    | exact evalPtrOffsetBinOp_preserves_tables _ _ _ _ _ _ _ _
    | exact evalPlaceDiscriminant_preserves_tables _ _ _ _ _ _
    | exact evalRvalueRefDeref_preserves_tables _ _ _ _ _ _ _ _
    | exact evalRvalueRawPtr_preserves_tables _ _ _ _ _ _
    | exact evalCastPtrToPtr_preserves_tables _ _ _ _ _ _
    | exact evalPointerExposeProvenance_preserves_tables _ _ _ _ _ _
    | exact evalPointerWithExposedProvenance_preserves_tables _ _ _ _ _ _
    | exact evalAggregateRawPtr_preserves_tables _ _ _ _ _ _
    | exact evalUnaryPtrMetadata_preserves_tables _ _ _ _ _
    | exact evalAggregateAdt_preserves_tables _ _ _ _ _ _ _ _
    | exact evalFloatCastRvalue_preserves_tables _ _ _ _ _ _ _
    | exact evalNullaryOp_preserves_tables _ _ _ _ _ _
    | exact evalUseRvalue_preserves_tables _ _ _ _ _
    | exact evalShallowInitBox_preserves_tables _ _ _ _ _ _
    | exact evalWrapUnsafeBinder_preserves_tables _ _ _ _ _ _
    | split)

private theorem commitCopyDstPlaceWrite_preserves_tables (s : MachineState) (dstPlace : Place)
    (dstTargetLocal : LocalIdx) (dstTag : Nat) (locals₃ : List LocalSlot) (newVal : Value)
    (localDecls : List LocalDecl) (layouts : LayoutTable) :
    StepNodePreservesTables s.memory
      (commitCopyDstPlaceWrite s dstPlace dstTargetLocal dstTag locals₃ newVal localDecls
        layouts) := by
  unfold commitCopyDstPlaceWrite; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalCopySingleDirect_preserves_tables (s : MachineState) (src dst : Operand)
    (localDecls : List LocalDecl) (layouts : LayoutTable)
    (srcPtr dstPtr : ProvenancePtr) (srcEntry dstEntry : BorrowEntry)
    (locals₃ : List LocalSlot) :
    StepNodePreservesTables s.memory
      (evalCopySingleDirect s src dst localDecls layouts srcPtr dstPtr srcEntry dstEntry
        locals₃) := by
  unfold evalCopySingleDirect; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact commitCopyDstPlaceWrite_preserves_tables _ _ _ _ _ _ _ _
    | split)

private theorem evalCopyUnionBytes_preserves_tables (s : MachineState) (src dst : Operand)
    (localDecls : List LocalDecl) (layouts : LayoutTable)
    (srcPtr dstPtr : ProvenancePtr) (srcEntry dstEntry : BorrowEntry)
    (srcUnionOpt dstUnionOpt : Option UnionPlaceInfo) (n : Nat)
    (locals₃ : List LocalSlot) :
    StepNodePreservesTables s.memory
      (evalCopyUnionBytes s src dst localDecls layouts srcPtr dstPtr srcEntry dstEntry
        srcUnionOpt dstUnionOpt n locals₃) := by
  unfold evalCopyUnionBytes; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact commitCopyDstPlaceWrite_preserves_tables _ _ _ _ _ _ _ _
    | split)

private theorem evalCopyNonOverlappingPermOk_preserves_tables (s : MachineState)
    (src dst : Operand) (localDecls : List LocalDecl) (layouts : LayoutTable)
    (srcPtr dstPtr : ProvenancePtr) (srcEntry dstEntry : BorrowEntry)
    (countBits : Nat) (locals₃ : List LocalSlot) :
    StepNodePreservesTables s.memory
      (evalCopyNonOverlappingPermOk s src dst localDecls layouts srcPtr dstPtr srcEntry dstEntry
        countBits locals₃) := by
  unfold evalCopyNonOverlappingPermOk; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalCopySingleDirect_preserves_tables _ _ _ _ _ _ _ _ _ _
    | exact evalCopyUnionBytes_preserves_tables _ _ _ _ _ _ _ _ _ _ _ _ _
    | exact commitCopyDstPlaceWrite_preserves_tables _ _ _ _ _ _ _ _
    | split)

private theorem evalForeignFrameCopySingleDirect_preserves_tables (s : MachineState)
    (src dst : Operand) (localDecls : List LocalDecl) (layouts : LayoutTable)
    (srcPtr dstPtr : ProvenancePtr) (srcEntry dstEntry : BorrowEntry)
    (countBits : Nat) (locals₃ : List LocalSlot) :
    StepNodePreservesTables s.memory
      (evalForeignFrameCopySingleDirect s src dst localDecls layouts srcPtr dstPtr srcEntry
        dstEntry countBits locals₃) := by
  unfold evalForeignFrameCopySingleDirect; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | (rename_i hC; exact commitForeignFrameLocals_preserves_tables hC)
    | split)

private theorem evalCopyNonOverlappingWithCount_preserves_tables (s : MachineState)
    (src dst : Operand) (localDecls : List LocalDecl) (layouts : LayoutTable)
    (srcVal dstVal : Value) (countBits : Nat) (locals₃ : List LocalSlot) :
    StepNodePreservesTables s.memory
      (evalCopyNonOverlappingWithCount s src dst localDecls layouts srcVal dstVal countBits
        locals₃) := by
  unfold evalCopyNonOverlappingWithCount; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalCopyNonOverlappingPermOk_preserves_tables _ _ _ _ _ _ _ _ _ _ _
    | exact evalForeignFrameCopySingleDirect_preserves_tables _ _ _ _ _ _ _ _ _ _ _
    | split)

private theorem evalCopyNonOverlapping_preserves_tables (s : MachineState)
    (src dst count : Operand) (localDecls : List LocalDecl) (layouts : LayoutTable) :
    StepNodePreservesTables s.memory
      (evalCopyNonOverlapping s src dst count localDecls layouts) := by
  unfold evalCopyNonOverlapping; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalCopyNonOverlappingWithCount_preserves_tables _ _ _ _ _ _ _ _ _
    | split)

private theorem evalFnEntryRetag_preserves_tables (s : MachineState)
    (localDecls : List LocalDecl) (layouts : LayoutTable) (place : Place)
    (ptrVal : ProvenancePtr) (sz : Nat) (parentEntry : BorrowEntry)
    (locals' : List LocalSlot) :
    StepNodePreservesTables s.memory
      (evalFnEntryRetag s localDecls layouts place ptrVal sz parentEntry locals') := by
  unfold evalFnEntryRetag; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalNonFnEntryRetag_preserves_tables (retagKind : RetagKind) (s : MachineState)
    (localDecls : List LocalDecl) (layouts : LayoutTable) (place : Place)
    (ptrVal : ProvenancePtr) (sz : Nat) (parentEntry : BorrowEntry)
    (locals' : List LocalSlot) :
    StepNodePreservesTables s.memory
      (evalNonFnEntryRetag retagKind s localDecls layouts place ptrVal sz parentEntry
        locals') := by
  unfold evalNonFnEntryRetag; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalSetDiscriminantLocal_preserves_tables (s : MachineState) (loc : Local)
    (variantIdx : Nat) (fields : List Value) :
    StepNodePreservesTables s.memory
      (evalSetDiscriminantLocal s loc variantIdx fields) := by
  unfold evalSetDiscriminantLocal; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalForeignFrameDerefWrite_preserves_tables (s : MachineState)
    (locals₁ : List LocalSlot) (mem₁ : Memory) (dst : Place)
    (restProj : List ProjectionElem) (val : Value) (localDecls : List LocalDecl)
    (layouts : LayoutTable) (hM : TablesPreserved s.memory mem₁) :
    StepNodePreservesTables s.memory
      (evalForeignFrameDerefWrite s locals₁ mem₁ dst restProj val localDecls layouts) := by
  unfold evalForeignFrameDerefWrite; try dsimp only
  cases h : foreignFrameDerefWrite locals₁ mem₁ dst restProj val localDecls layouts with
  | ub => exact trivial
  | unsupported => exact trivial
  | ok _ m' => exact hM.trans (foreignFrameDerefWrite_preserves_tables h)

private theorem evalSetDiscriminantDerefWrite_preserves_tables (s : MachineState)
    (locals₁ : List LocalSlot) (p : Place) (rest : List ProjectionElem) (newVal : Value)
    (localDecls : List LocalDecl) (layouts : LayoutTable) :
    StepNodePreservesTables s.memory
      (evalSetDiscriminantDerefWrite s locals₁ p rest newVal localDecls layouts) := by
  unfold evalSetDiscriminantDerefWrite; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact evalForeignFrameDerefWrite_preserves_tables _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩
    | split)

/-- Every MIR statement preserves `s.memory.callees` and `s.memory.traitImpls`. -/
theorem evalStmt_preserves_tables (s : MachineState) (stmt : Statement)
    (localDecls : List LocalDecl) (layouts : LayoutTable) :
    StepNodePreservesTables s.memory (evalStmt s stmt localDecls layouts) := by
  cases stmt with
  | mk kind span =>
    cases kind with
    | assign dst rv =>
      have hRv := evalRvalue_preserves_tables s.frame.locals rv s.memory localDecls layouts
      unfold evalStmt; try dsimp only
      cases hR : evalRvalue s.frame.locals rv s.memory localDecls layouts with
      | ub => dsimp only; exact trivial
      | unsupported => dsimp only; exact trivial
      | ok val locals₁ mem₁ =>
        rw [hR] at hRv
        dsimp only
        repeat' (first
          | exact trivial
          | exact hRv
          | exact evalForeignFrameDerefWrite_preserves_tables _ _ _ _ _ _ _ _ hRv
          | split)
    | setDiscriminant place variantIdx =>
      unfold evalStmt; try dsimp only
      repeat' (first
        | exact trivial
        | exact ⟨rfl, rfl⟩
        | exact evalSetDiscriminantLocal_preserves_tables _ _ _ _
        | exact evalSetDiscriminantDerefWrite_preserves_tables _ _ _ _ _ _ _
        | split)
    | storageLive loc =>
      unfold evalStmt; try dsimp only
      repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)
    | storageDead loc =>
      unfold evalStmt; try dsimp only
      repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)
    | retag retagKind place =>
      unfold evalStmt; try dsimp only
      repeat' (first
        | exact trivial
        | exact ⟨rfl, rfl⟩
        | exact evalFnEntryRetag_preserves_tables _ _ _ _ _ _ _ _
        | exact evalNonFnEntryRetag_preserves_tables _ _ _ _ _ _ _ _ _
        | split)
    | intrinsic intr =>
      cases intr with
      | assume op =>
        simp only [evalStmt]
        repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)
      | copyNonOverlapping src dst count =>
        simp only [evalStmt]
        exact evalCopyNonOverlapping_preserves_tables s src dst count localDecls layouts
    | deinit place =>
      simp only [evalStmt]
      repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)
    | placeMention _ =>
      simp only [evalStmt]
      repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)
    | nop | backwardIncompatibleDropHint _ | constEvalCounter | coverage =>
      simp only [evalStmt]
      exact ⟨rfl, rfl⟩

private theorem invalidateDirectDestWriteBorrows_preserves_tables (mem : Memory)
    (locals : List LocalSlot) (dst : Place) :
    TablesPreserved mem (invalidateDirectDestWriteBorrows mem locals dst) := by
  unfold invalidateDirectDestWriteBorrows; try dsimp only
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

private theorem writeIntrinsicReturn_preserves_tables (s : MachineState)
    (locals' : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx)
    (retVal : Value) :
    StepNodePreservesTables s.memory
      (writeIntrinsicReturn s locals' destination targetBb retVal) := by
  unfold writeIntrinsicReturn; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact invalidateDirectDestWriteBorrows_preserves_tables _ _ _
    | (rename_i hF; exact foreignFrameDerefWrite_preserves_tables hF)
    | split)

private theorem writeIntrinsicScalarResult_preserves_tables (s : MachineState)
    (locals' : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx)
    (resOpt : Option ScalarInt) :
    StepNodePreservesTables s.memory
      (writeIntrinsicScalarResult s locals' destination targetBb resOpt) := by
  unfold writeIntrinsicScalarResult; try dsimp only
  repeat' (first
    | exact trivial
    | exact writeIntrinsicReturn_preserves_tables _ _ _ _ _
    | split)

private theorem intrinsicUnresolvedLayoutStep_preserves_tables (mem : Memory) (ty : RigidTy) :
    StepNodePreservesTables mem (intrinsicUnresolvedLayoutStep ty) := by
  unfold intrinsicUnresolvedLayoutStep; split <;> exact trivial

private theorem intrinsicWidePointeeStep_preserves_tables (mem : Memory) (ty : RigidTy) :
    StepNodePreservesTables mem (intrinsicWidePointeeStep ty) := by
  unfold intrinsicWidePointeeStep; split <;> exact trivial

private theorem intrinsicMissingPointeeStep_preserves_tables (mem : Memory)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable) (argOps : List Operand) :
    StepNodePreservesTables mem
      (intrinsicMissingPointeeStep bodyLocalDecls bodyLayouts argOps) := by
  unfold intrinsicMissingPointeeStep; try dsimp only
  repeat' (first
    | exact trivial
    | exact intrinsicWidePointeeStep_preserves_tables _ _
    | split)

private theorem evalNonSelectIntrinsicCall_preserves_tables (kind : RustIntrinsicKind)
    (s : MachineState) (target : ResolvedCallTarget) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (argOps : List Operand) (argVals : List Value)
    (locals' : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx) :
    StepNodePreservesTables s.memory
      (evalNonSelectIntrinsicCall kind s target bodyLocalDecls bodyLayouts argOps argVals
        locals' destination targetBb) := by
  unfold evalNonSelectIntrinsicCall; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact writeIntrinsicReturn_preserves_tables _ _ _ _ _
    | exact writeIntrinsicScalarResult_preserves_tables _ _ _ _ _
    | exact intrinsicUnresolvedLayoutStep_preserves_tables _ _
    | exact intrinsicWidePointeeStep_preserves_tables _ _
    | exact intrinsicMissingPointeeStep_preserves_tables _ _ _ _
    | split)

private theorem finishMemIntrinsicCall_preserves_tables (s : MachineState) (node : MirStepNode)
    (destination : Place) (targetBb : BasicBlockIdx)
    (hNode : StepNodePreservesTables s.memory node) :
    StepNodePreservesTables s.memory
      (finishMemIntrinsicCall s node destination targetBb) := by
  unfold finishMemIntrinsicCall
  cases node with
  | tau st' =>
    cases st' with
    | running s' =>
      exact StepNodePreservesTables.mono hNode
        (writeIntrinsicReturn_preserves_tables s' s'.frame.locals destination targetBb .unit)
    | halted _ | faulted _ => exact trivial
  | ret _ => exact trivial
  | vis i k =>
    rcases i with f | (e | ⟨req⟩)
    · exact trivial
    · exact hNode
    · exact hNode

private theorem evalCopyNonOverlappingCall_preserves_tables (s : MachineState)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable) (argOps : List Operand)
    (argVals : List Value) (locals' : List LocalSlot) (destination : Place)
    (targetBb : BasicBlockIdx) :
    StepNodePreservesTables s.memory
      (evalCopyNonOverlappingCall s bodyLocalDecls bodyLayouts argOps argVals locals'
        destination targetBb) := by
  unfold evalCopyNonOverlappingCall; try dsimp only
  repeat' (first
    | exact trivial
    | exact finishMemIntrinsicCall_preserves_tables _ _ _ _
        (evalCopyNonOverlappingWithCount_preserves_tables _ _ _ _ _ _ _ _ _)
    | split)

private theorem commitWriteBytesDstPlaceWrite_preserves_tables (s : MachineState)
    (dstPlace : Place) (dstTag : Nat) (locals₃ : List LocalSlot) (newVal : Value)
    (localDecls : List LocalDecl) (layouts : LayoutTable) :
    StepNodePreservesTables s.memory
      (commitWriteBytesDstPlaceWrite s dstPlace dstTag locals₃ newVal localDecls layouts) := by
  unfold commitWriteBytesDstPlaceWrite; try dsimp only
  repeat' (first | exact trivial | exact ⟨rfl, rfl⟩ | split)

private theorem evalWriteBytesCall_preserves_tables (s : MachineState)
    (target : ResolvedCallTarget) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value) (locals' : List LocalSlot)
    (destination : Place) (targetBb : BasicBlockIdx) :
    StepNodePreservesTables s.memory
      (evalWriteBytesCall s target bodyLocalDecls bodyLayouts argOps argVals locals'
        destination targetBb) := by
  unfold evalWriteBytesCall; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact writeIntrinsicReturn_preserves_tables _ _ _ _ _
    | exact finishMemIntrinsicCall_preserves_tables _ _ _ _
        (commitWriteBytesDstPlaceWrite_preserves_tables _ _ _ _ _ _ _)
    | split)

private theorem pushCalleeFrame_preserves_tables (s : MachineState) (callerBody : CapturedMir)
    (localsAfterArgs : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx)
    (calleeBody : CapturedMir) (argVals : List Value) (unwind : UnwindAction) :
    TablesPreserved s.memory
      (pushCalleeFrame s callerBody localsAfterArgs destination targetBb calleeBody argVals
        unwind).memory := by
  unfold pushCalleeFrame; try dsimp only
  exact ⟨rfl, rfl⟩

private theorem pushDivergingCalleeFrame_preserves_tables (s : MachineState)
    (callerBody : CapturedMir) (localsAfterArgs : List LocalSlot) (destination : Place)
    (unwind : UnwindAction) (calleeBody : CapturedMir) (argVals : List Value) :
    TablesPreserved s.memory
      (pushDivergingCalleeFrame s callerBody localsAfterArgs destination unwind calleeBody
        argVals).memory := by
  unfold pushDivergingCalleeFrame; try dsimp only
  exact ⟨rfl, rfl⟩

private theorem enterTailCalleeFrame_preserves_tables (mem : Memory) (calleeBody : CapturedMir)
    (argVals : List Value) :
    TablesPreserved mem (enterTailCalleeFrame mem calleeBody argVals).memory := by
  unfold enterTailCalleeFrame; try dsimp only
  exact ⟨rfl, rfl⟩

private theorem resumeExternalCall_exec_preserves_tables (s : MachineState)
    (locals' : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx)
    (unwind : UnwindAction) (ans : MirCallAns)
    (hAns : CallAnsPreservesTables s.memory ans) :
    ExecStatePreservesTables s.memory
      (resumeExternalCall s locals' destination targetBb unwind ans) := by
  cases ans with
  | returned retVal memAfter =>
    cases hR : resumeExternalCall s locals' destination targetBb unwind
        (.returned retVal memAfter) with
    | running s' =>
      exact hAns.trans (resumeExternalCall_returned_preserves_tables s locals' destination
        targetBb memAfter unwind hR)
    | halted _ | faulted _ => exact trivial
  | panicked memAfter =>
    cases hR : resumeExternalCall s locals' destination targetBb unwind
        (.panicked memAfter) with
    | running s' =>
      exact hAns.trans (resumeExternalCall_panicked_preserves_tables s locals' destination
        targetBb memAfter unwind hR)
    | halted _ | faulted _ => exact trivial
  | aborted => exact trivial

private theorem resumeExternalDivergingCall_exec_preserves_tables (s : MachineState)
    (locals' : List LocalSlot) (unwind : UnwindAction) (ans : MirCallAns)
    (hAns : CallAnsPreservesTables s.memory ans) :
    ExecStatePreservesTables s.memory (resumeExternalDivergingCall s locals' unwind ans) := by
  cases ans with
  | returned _ _ => exact trivial
  | panicked memAfter =>
    cases hR : resumeExternalDivergingCall s locals' unwind (.panicked memAfter) with
    | running s' =>
      exact hAns.trans
        (resumeExternalDivergingCall_panicked_preserves_tables s locals' memAfter unwind hR)
    | halted _ | faulted _ => exact trivial
  | aborted => exact trivial

private theorem resumeExternalTailCall_exec_preserves_tables (mem : Memory) (ans : MirCallAns)
    (hAns : CallAnsPreservesTables mem ans) :
    ExecStatePreservesTables mem (resumeExternalTailCall ans) := by
  cases ans with
  | returned retVal memAfter =>
    cases hR : resumeExternalTailCall (.returned retVal memAfter) with
    | running s' =>
      exact hAns.trans (resumeExternalTailCall_returned_preserves_tables memAfter hR)
    | halted _ | faulted _ => exact trivial
  | panicked memAfter =>
    cases hR : resumeExternalTailCall (.panicked memAfter) with
    | running s' =>
      exact hAns.trans (resumeExternalTailCall_panicked_preserves_tables memAfter hR)
    | halted _ | faulted _ => exact trivial
  | aborted => exact trivial

private theorem frameWrite_bool_ub_ne_ok (b : Bool) (l : List LocalSlot) (m : Memory) :
    (match b with | true => FrameWriteResult.unsupported | false => FrameWriteResult.ub) ≠
      .ok l m := by
  cases b <;> intro h <;> cases h

private theorem frameWrite_opt_preserves_tables {locals₂ : List LocalSlot} {mem mem₂ : Memory}
    {opt : Option (List LocalSlot)} {onNone : FrameWriteResult}
    (hNone : ∀ l m, onNone ≠ .ok l m)
    (h : (match opt with | .some l => FrameWriteResult.ok l mem | .none => onNone) =
      .ok locals₂ mem₂) :
    TablesPreserved mem mem₂ := by
  cases opt with
  | some l =>
    injection h with _ hMem
    subst hMem
    exact ⟨rfl, rfl⟩
  | none => exact False.elim (hNone locals₂ mem₂ h)

private theorem frameWrite_commit_preserves_tables {locals locals₂ : List LocalSlot}
    {mem mem₂ : Memory} {ft : ForeignFrameTarget}
    {opt : Option (List LocalSlot)} {onNone : FrameWriteResult}
    (hNone : ∀ l m, onNone ≠ .ok l m)
    (h : (match opt with
          | .some tl =>
            match commitForeignFrameLocals mem ft tl with
            | .some m₂ => FrameWriteResult.ok locals m₂
            | .none => FrameWriteResult.ub
          | .none => onNone) = .ok locals₂ mem₂) :
    TablesPreserved mem mem₂ := by
  cases opt with
  | none => exact False.elim (hNone locals₂ mem₂ h)
  | some tl =>
    cases hC : commitForeignFrameLocals mem ft tl with
    | none => rw [hC] at h; cases h
    | some m₂ =>
      rw [hC] at h
      injection h with _ hMem
      subst hMem
      exact commitForeignFrameLocals_preserves_tables hC

private theorem atomicStackTypedStore_preserves_tables
    {cls : AtomicValueClass} {sz ptrBytes : Nat} {locals locals₂ : List LocalSlot}
    {mem mem₂ : Memory} {entry : BorrowEntry} {ptr : ProvenancePtr} {elemTy : Ty}
    {val : Value} {bodyLocalDecls : List LocalDecl} {bodyLayouts : LayoutTable}
    (h : atomicStackTypedStore cls sz ptrBytes locals mem entry ptr elemTy val
      bodyLocalDecls bodyLayouts = .ok locals₂ mem₂) :
    TablesPreserved mem mem₂ := by
  unfold atomicStackTypedStore at h
  cases hAct : activeFrameSlot? locals mem.callStack entry.targetFrameDepth entry.targetLocal with
  | some _ =>
    rw [hAct] at h
    dsimp only at h
    cases hW : writeStackThinPtrTypedDeref locals locals entry ptr .nil val
        bodyLocalDecls bodyLayouts (.some elemTy) (.some elemTy) with
    | ok _ =>
      rw [hW] at h
      dsimp only at h
      injection h with _ hMem
      subst hMem
      exact ⟨rfl, rfl⟩
    | unsupported =>
      rw [hW] at h
      dsimp only at h
      exact frameWrite_opt_preserves_tables (fun _ _ hEq => by cases hEq) h
    | ub =>
      rw [hW] at h
      dsimp only at h
      exact frameWrite_opt_preserves_tables (frameWrite_bool_ub_ne_ok _) h
  | none =>
    rw [hAct] at h
    dsimp only at h
    cases hDyn : projHasDynamicIndex entry.targetProjection with
    | true => rw [hDyn] at h; cases h
    | false =>
      rw [hDyn] at h
      dsimp only at h
      cases hFt : foreignFrameTarget? mem.callStack mem.callerLocals
          entry.targetFrameDepth entry.targetLocal with
      | none => rw [hFt] at h; cases h
      | some frameTarget =>
        rw [hFt] at h
        dsimp only at h
        cases hFdl : foreignFrameDeclsAndLayouts mem.callStack bodyLayouts
            entry.targetFrameDepth entry.targetLocal with
        | mk targetDecls targetLayouts =>
          rw [hFdl] at h
          dsimp only at h
          cases hW : writeStackThinPtrTypedDeref locals frameTarget.locals entry ptr .nil val
              bodyLocalDecls bodyLayouts (.some elemTy) (.some elemTy)
              targetDecls targetLayouts with
          | ok targetLocals₂ =>
            rw [hW] at h
            dsimp only at h
            cases hC : commitForeignFrameLocals mem frameTarget targetLocals₂ with
            | none => rw [hC] at h; cases h
            | some m₂ =>
              rw [hC] at h
              dsimp only at h
              injection h with _ hMem
              subst hMem
              exact commitForeignFrameLocals_preserves_tables hC
          | unsupported =>
            rw [hW] at h
            dsimp only at h
            exact frameWrite_commit_preserves_tables (fun _ _ hEq => by cases hEq) h
          | ub =>
            rw [hW] at h
            dsimp only at h
            exact frameWrite_commit_preserves_tables (frameWrite_bool_ub_ne_ok _) h

private theorem writeAtomicIntrinsicReturn_preserves_tables (s : MachineState)
    (locals' : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx)
    (retVal : Value) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable) :
    StepNodePreservesTables s.memory
      (writeAtomicIntrinsicReturn s locals' destination targetBb retVal
        bodyLocalDecls bodyLayouts) := by
  rcases destination with ⟨dLoc, dProj⟩
  have h_main :
      StepNodePreservesTables s.memory
        (match writeReturnDestination locals' s.memory ⟨dLoc, dProj⟩ retVal
            bodyLocalDecls bodyLayouts with
         | .ok updatedLocals mem' =>
           MirStepNode.step {
             frame := { s.frame with blockIdx := targetBb, stmtIdx := 0, locals := updatedLocals }
             memory := mem'
           }
         | .ub =>
           match dProj with
           | .deref :: _ =>
             match zeroSizedNonBorrowDerefWriteOk locals' s.memory.borrows s.memory.globals
                     ⟨dLoc, dProj⟩ retVal bodyLocalDecls bodyLayouts with
             | true =>
               MirStepNode.step {
                 frame := { s.frame with blockIdx := targetBb, stmtIdx := 0, locals := locals' }
                 memory := s.memory
               }
             | false => MirStepNode.fail .ub
           | _ => MirStepNode.fail .ub
         | .unsupported => MirStepNode.unsupported) := by
    cases hWr : writeReturnDestination locals' s.memory ⟨dLoc, dProj⟩ retVal
        bodyLocalDecls bodyLayouts with
    | ok _ _ => exact writeReturnDestination_preserves_tables hWr
    | unsupported => exact trivial
    | ub =>
      cases dProj with
      | nil => exact trivial
      | cons hd tl =>
        cases hd with
        | deref =>
          cases zeroSizedNonBorrowDerefWriteOk locals' s.memory.borrows s.memory.globals
              ⟨dLoc, .deref :: tl⟩ retVal bodyLocalDecls bodyLayouts with
          | true => exact ⟨rfl, rfl⟩
          | false => exact trivial
        | _ => exact trivial
  unfold writeAtomicIntrinsicReturn
  dsimp only
  cases dProj with
  | nil =>
    cases bodyLocalDecls with
    | nil => exact h_main
    | cons hd tl =>
      dsimp only
      cases validateValueForTy? bodyLayouts (placeTy (hd :: tl) bodyLayouts ⟨dLoc, []⟩) retVal with
      | false => exact trivial
      | true => exact h_main
  | cons _ _ => exact h_main

private theorem writeAtomicIntrinsicReturn_borrows_preserves_tables (s : MachineState)
    (borrows : List BorrowEntry) (locals' : List LocalSlot) (destination : Place)
    (targetBb : BasicBlockIdx) (retVal : Value)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable) :
    StepNodePreservesTables s.memory
      (writeAtomicIntrinsicReturn { s with memory := { s.memory with borrows := borrows } }
        locals' destination targetBb retVal bodyLocalDecls bodyLayouts) :=
  StepNodePreservesTables.mono ⟨rfl, rfl⟩
    (writeAtomicIntrinsicReturn_preserves_tables
      { s with memory := { s.memory with borrows := borrows } }
      locals' destination targetBb retVal bodyLocalDecls bodyLayouts)

private theorem evalAtomicGlobalOp_preserves_tables (isRelaxedLoad : Bool)
    (op : AtomicMemOp) (cls : AtomicValueClass) (sz ptrBytes : Nat) (elemTy : Ty)
    (s : MachineState) (alloc : CapturedAllocation) (dstPtr : ProvenancePtr)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (locals' : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx) :
    StepNodePreservesTables s.memory
      (evalAtomicGlobalOp isRelaxedLoad op cls sz ptrBytes elemTy s alloc dstPtr
        bodyLocalDecls bodyLayouts locals' destination targetBb) := by
  unfold evalAtomicGlobalOp; try dsimp only
  repeat' (first
    | exact trivial
    | exact writeAtomicIntrinsicReturn_preserves_tables _ _ _ _ _ _ _
    | split)

private theorem evalAtomicStackOp_preserves_tables (kind : RustIntrinsicKind)
    (op : AtomicMemOp) (cls : AtomicValueClass) (sz ptrBytes : Nat) (elemTy : Ty)
    (s : MachineState) (entry : BorrowEntry) (dstPtr : ProvenancePtr)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (locals' : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx) :
    StepNodePreservesTables s.memory
      (evalAtomicStackOp kind op cls sz ptrBytes elemTy s entry dstPtr
        bodyLocalDecls bodyLayouts locals' destination targetBb) := by
  have h_store (borrows₂ : List BorrowEntry) (newVal retVal : Value) :
      StepNodePreservesTables s.memory
        (match atomicStackTypedStore cls sz ptrBytes locals' s.memory entry dstPtr elemTy
            newVal bodyLocalDecls bodyLayouts with
         | .ok locals₂ mem₂ =>
           writeAtomicIntrinsicReturn
             { s with memory := { mem₂ with borrows := borrows₂ } }
             locals₂ destination targetBb retVal bodyLocalDecls bodyLayouts
         | .ub => MirStepNode.fail .ub
         | .unsupported => MirStepNode.unsupported) := by
    cases hSt : atomicStackTypedStore cls sz ptrBytes locals' s.memory entry dstPtr elemTy
        newVal bodyLocalDecls bodyLayouts with
    | ok locals₂ mem₂ =>
      exact StepNodePreservesTables.mono
        ((atomicStackTypedStore_preserves_tables hSt).trans ⟨rfl, rfl⟩)
        (writeAtomicIntrinsicReturn_preserves_tables
          { s with memory := { mem₂ with borrows := borrows₂ } }
          locals₂ destination targetBb retVal bodyLocalDecls bodyLayouts)
    | ub => exact trivial
    | unsupported => exact trivial
  unfold evalAtomicStackOp
  dsimp only
  cases op with
  | load =>
    cases atomicReadBorrows? s.memory.borrows s.memory.activeProtectors dstPtr.tag with
    | none => exact trivial
    | some borrows₁ =>
      dsimp only
      cases atomicStackTypedLoad cls sz ptrBytes locals' s.memory entry dstPtr elemTy
          bodyLocalDecls bodyLayouts with
      | ub => exact trivial
      | unsupported => exact trivial
      | ok oldVal _ =>
        dsimp only
        cases atomicValueOk cls sz ptrBytes oldVal with
        | false => exact trivial
        | true => exact writeAtomicIntrinsicReturn_borrows_preserves_tables ..
  | store val =>
    cases atomicWriteBorrows? s.memory.borrows s.memory.activeProtectors dstPtr.tag with
    | none => exact trivial
    | some borrows₂ => exact h_store borrows₂ val .unit
  | rmw rhs =>
    cases atomicReadBorrows? s.memory.borrows s.memory.activeProtectors dstPtr.tag with
    | none => exact trivial
    | some borrows₁ =>
      dsimp only
      cases atomicWriteBorrows? borrows₁ s.memory.activeProtectors dstPtr.tag with
      | none => exact trivial
      | some borrows₂ =>
        dsimp only
        cases atomicStackTypedLoad cls sz ptrBytes locals' s.memory entry dstPtr elemTy
            bodyLocalDecls bodyLayouts with
        | ub => exact trivial
        | unsupported => exact trivial
        | ok oldVal _ =>
          dsimp only
          cases atomicValueOk cls sz ptrBytes oldVal with
          | false => exact trivial
          | true =>
            dsimp only
            cases atomicRmwNewValue? kind cls sz ptrBytes oldVal rhs with
            | none => exact trivial
            | some newVal => exact h_store borrows₂ newVal oldVal
  | cxchg weak expected newVal =>
    cases atomicReadBorrows? s.memory.borrows s.memory.activeProtectors dstPtr.tag with
    | none => exact trivial
    | some borrows₁ =>
      dsimp only
      cases atomicStackTypedLoad cls sz ptrBytes locals' s.memory entry dstPtr elemTy
          bodyLocalDecls bodyLayouts with
      | ub => exact trivial
      | unsupported => exact trivial
      | ok oldVal _ =>
        dsimp only
        cases atomicValueOk cls sz ptrBytes oldVal with
        | false => exact trivial
        | true =>
          dsimp only
          cases atomicValuesEq? ptrBytes oldVal expected with
          | none => exact trivial
          | some eqBool =>
            cases eqBool with
            | false => exact writeAtomicIntrinsicReturn_borrows_preserves_tables ..
            | true =>
              dsimp only
              cases atomicWriteBorrows? borrows₁ s.memory.activeProtectors dstPtr.tag with
              | none => exact trivial
              | some borrows₂ =>
                cases weak with
                | true => exact trivial
                | false =>
                  exact h_store borrows₂ newVal (.aggregate 0 (oldVal :: .scalar ⟨1, 1⟩ :: .nil))

private theorem evalAtomicIntrinsicCall_preserves_tables (kind : RustIntrinsicKind)
    (s : MachineState) (target : ResolvedCallTarget) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (argOps : List Operand) (argVals : List Value)
    (locals' : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx) :
    StepNodePreservesTables s.memory
      (evalAtomicIntrinsicCall kind s target bodyLocalDecls bodyLayouts argOps argVals
        locals' destination targetBb) := by
  unfold evalAtomicIntrinsicCall; try dsimp only
  repeat' (first
    | exact trivial
    | exact writeAtomicIntrinsicReturn_preserves_tables _ _ _ _ _ _ _
    | exact evalAtomicGlobalOp_preserves_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | exact evalAtomicStackOp_preserves_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | split)

private theorem evalInlineIntrinsicCall_preserves_tables (kind : RustIntrinsicKind)
    (s : MachineState) (target : ResolvedCallTarget) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable) (argOps : List Operand) (argVals : List Value)
    (locals' : List LocalSlot) (destination : Place) (targetBb : BasicBlockIdx) :
    StepNodePreservesTables s.memory
      (evalInlineIntrinsicCall kind s target bodyLocalDecls bodyLayouts argOps argVals
        locals' destination targetBb) := by
  unfold evalInlineIntrinsicCall
  cases isAtomicIntrinsicKind kind with
  | true => exact evalAtomicIntrinsicCall_preserves_tables _ _ _ _ _ _ _ _ _ _
  | false => exact evalNonSelectIntrinsicCall_preserves_tables _ _ _ _ _ _ _ _ _ _

private theorem evalDirectRustIntrinsic_preserves_tables (s : MachineState)
    (currentBody : Option CapturedMir) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable) (argOps : List Operand)
    (argVals : List Value) (locals' : List LocalSlot) (destination : Place)
    (targetBb : BasicBlockIdx) (unwind : UnwindAction) :
    OptStepNodePreservesTables s.memory
      (evalDirectRustIntrinsic? s currentBody target bodyLocalDecls bodyLayouts argOps argVals
        locals' destination targetBb unwind) := by
  unfold evalDirectRustIntrinsic?; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact pushCalleeFrame_preserves_tables _ _ _ _ _ _ _ _
    | exact writeIntrinsicReturn_preserves_tables _ _ _ _ _
    | exact OptStepNodePreservesTables.some_of
        (writeIntrinsicScalarResult_preserves_tables _ _ _ _ _)
    | exact OptStepNodePreservesTables.some_of
        (evalInlineIntrinsicCall_preserves_tables _ _ _ _ _ _ _ _ _ _)
    | exact evalInlineIntrinsicCall_preserves_tables _ _ _ _ _ _ _ _ _ _
    | exact evalNonSelectIntrinsicCall_preserves_tables _ _ _ _ _ _ _ _ _ _
    | exact evalCopyNonOverlappingCall_preserves_tables _ _ _ _ _ _ _ _
    | exact evalWriteBytesCall_preserves_tables _ _ _ _ _ _ _ _ _
    | exact OptStepNodePreservesTables.some_of
        (StepNodePreservesTables.extCall_of ⟨rfl, rfl⟩
          (fun ans hAns => resumeExternalCall_exec_preserves_tables _ _ _ _ _ ans hAns))
    | (rename_i hA; exact applyUnwindAction_preserves_tables _ _ _ _ hA)
    | split)

private theorem evalDirectRustIntrinsic_some_preserves_tables {s : MachineState}
    {currentBody : Option CapturedMir} {target : ResolvedCallTarget}
    {bodyLocalDecls : List LocalDecl} {bodyLayouts : LayoutTable} {argOps : List Operand}
    {argVals : List Value} {locals' : List LocalSlot} {destination : Place}
    {targetBb : BasicBlockIdx} {unwind : UnwindAction} {node : MirStepNode}
    (h : evalDirectRustIntrinsic? s currentBody target bodyLocalDecls bodyLayouts argOps argVals
      locals' destination targetBb unwind = .some node) :
    StepNodePreservesTables s.memory node := by
  have hD := evalDirectRustIntrinsic_preserves_tables s currentBody target bodyLocalDecls
    bodyLayouts argOps argVals locals' destination targetBb unwind
  rw [h] at hD
  exact hD

private theorem evalTailCallTerminator_preserves_tables (s : MachineState) (func : Operand)
    (argOps : List Operand) (currentBody : Option CapturedMir) :
    StepNodePreservesTables s.memory
      (evalTailCallTerminator s func argOps currentBody) := by
  unfold evalTailCallTerminator; try dsimp only
  repeat' (first
    | exact trivial
    | exact ⟨rfl, rfl⟩
    | exact enterTailCalleeFrame_preserves_tables _ _ _
    | (refine ⟨⟨rfl, rfl⟩, fun ans hAns => ?_⟩
       exact resumeExternalTailCall_exec_preserves_tables _ ans hAns)
    | split)

/-- Every MIR terminator preserves `s.memory.callees` and `s.memory.traitImpls`. -/
theorem evalTerminator_preserves_tables (s : MachineState) (term : Terminator)
    (currentBody : Option CapturedMir) :
    StepNodePreservesTables s.memory (evalTerminator s term currentBody) := by
  cases term with
  | mk kind span =>
    cases kind with
    | goto target =>
      unfold evalTerminator; exact ⟨rfl, rfl⟩
    | switchInt discr targets =>
      unfold evalTerminator; try dsimp only
      repeat' (first
        | exact trivial
        | exact ⟨rfl, rfl⟩
        | exact StepNodePreservesTables.emitStep ⟨rfl, rfl⟩
        | split)
    | unwindResume =>
      unfold evalTerminator; try dsimp only
      repeat' (first
        | exact trivial
        | exact ⟨rfl, rfl⟩
        | (rename_i hU; exact unwindFromCallStack_preserves_tables _ _ _ hU)
        | split)
    | unwindTerminate | unreachable | inlineAsm _ _ _ =>
      unfold evalTerminator; exact trivial
    | return_ =>
      unfold evalTerminator; try dsimp only
      repeat' (first
        | exact trivial
        | exact ⟨rfl, rfl⟩
        | (rename_i hW; have hTab := writeReturnDestination_preserves_tables hW; exact hTab)
        | split)
    | drop place target unwind =>
      unfold evalTerminator; try dsimp only
      repeat' (first
        | exact trivial
        | exact ⟨rfl, rfl⟩
        | (rename_i hU; exact applyUnwindAction_preserves_tables _ _ _ _ hU)
        | split)
    | call func argOps destination target unwind =>
      cases target with
      | some targetBb =>
        unfold evalTerminator; try dsimp only
        repeat' (first
          | exact trivial
          | exact ⟨rfl, rfl⟩
          | exact writeIntrinsicReturn_preserves_tables _ _ _ _ _
          | exact pushCalleeFrame_preserves_tables _ _ _ _ _ _ _ _
          | exact StepNodePreservesTables.extCall_of ⟨rfl, rfl⟩
              (fun ans hAns => resumeExternalCall_exec_preserves_tables _ _ _ _ _ ans hAns)
          | (rename_i hU; exact applyUnwindAction_preserves_tables _ _ _ _ hU)
          | (rename_i hI; exact evalDirectRustIntrinsic_some_preserves_tables hI)
          | split)
      | none =>
        unfold evalTerminator; try dsimp only
        repeat' (first
          | exact trivial
          | exact ⟨rfl, rfl⟩
          | exact pushDivergingCalleeFrame_preserves_tables _ _ _ _ _ _ _
          | exact StepNodePreservesTables.extCall_of ⟨rfl, rfl⟩
              (fun ans hAns => resumeExternalDivergingCall_exec_preserves_tables _ _ _ ans hAns)
          | (rename_i hU; exact applyUnwindAction_preserves_tables _ _ _ _ hU)
          | split)
    | tailCall func argOps =>
      unfold evalTerminator; dsimp only
      exact evalTailCallTerminator_preserves_tables s func argOps currentBody
    | assert cond expected target unwind =>
      unfold evalTerminator; try dsimp only
      repeat' (first
        | exact trivial
        | exact ⟨rfl, rfl⟩
        | (rename_i hU; exact applyUnwindAction_preserves_tables _ _ _ _ hU)
        | split)

/-- Every single-step transition of `stepMirFn` preserves `callees` and `traitImpls`. -/
theorem stepMirFn_preserves_tables (body : CapturedMir) (s : MachineState) :
    StepNodePreservesTables s.memory (stepMirFn body s) := by
  unfold stepMirFn; try dsimp only
  repeat' (first
    | exact trivial
    | exact evalStmt_preserves_tables _ _ _ _
    | exact evalTerminator_preserves_tables _ _ _
    | split)

/-- Every single-step transition of `stepMirState` preserves `callees` and `traitImpls`. -/
theorem stepMirState_preserves_tables (body : CapturedMir) (s : MachineState) :
    StepNodePreservesTables s.memory (stepMirState body (.running s)) :=
  stepMirFn_preserves_tables body s

/-- A silent `stepMirState` transition preserves `callees` and `traitImpls`. -/
theorem stepMirState_tau_preserves_tables {body : CapturedMir} {s s' : MachineState}
    (h : stepMirState body (.running s) = .tau (.running s')) :
    TablesPreserved s.memory s'.memory := by
  have hS := stepMirState_preserves_tables body s
  rw [h] at hS
  exact hS

/-- An observable `stepMirState` transition preserves `callees` and `traitImpls`. -/
theorem stepMirState_obs_preserves_tables {body : CapturedMir} {s s' : MachineState}
    {ev : ObsReq MirObs} {k : PUnit → MirExecState}
    (h : stepMirState body (.running s) = .vis (.inr (.inl ev)) k)
    (hk : k PUnit.unit = .running s') :
    TablesPreserved s.memory s'.memory := by
  have hS := stepMirState_preserves_tables body s
  rw [h] at hS
  simp only [StepNodePreservesTables, hk, ExecStatePreservesTables] at hS
  exact hS

/--
An external-call `stepMirState` transition carries `s.memory`'s `callees` and
`traitImpls` into `req.memory`, and preserves them into any resumed running
state whenever the answer preserves `req.memory`'s tables.
-/
theorem stepMirState_extCall_preserves_tables {body : CapturedMir} {s : MachineState}
    {req : MirCallReq} {k : MirCallAns → MirExecState}
    (h : stepMirState body (.running s) = MirStepNode.extCall req k) :
    TablesPreserved s.memory req.memory ∧
      ∀ ans s', CallAnsPreservesTables req.memory ans →
        k ans = .running s' →
        TablesPreserved s.memory s'.memory := by
  have hS := stepMirState_preserves_tables body s
  rw [h] at hS
  refine ⟨hS.1, fun ans s' hAns hk => ?_⟩
  have hK := hS.2 ans hAns
  rw [hk] at hK
  exact hK

/--
An external-call handler preserves `callees` and `traitImpls` on every returned
or panicked answer it can produce.
-/
def HandlerPreservesTables (h : ExternalCallHandler) : Prop :=
  ∀ req tr ans, ReachesRet (h req) tr ans → CallAnsPreservesTables req.memory ans

/--
Any handler satisfying a `withTraitsPreserved` contract on every request it
answers preserves `callees` and `traitImpls`.
-/
theorem handlerPreservesTables_of_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq) (h : ExternalCallHandler)
    (hHolds : (P.withTraitsPreserved.toPolicyMirCallContract policy).holdsOn h)
    (hAllPre : ∀ req, P.pre req) :
    HandlerPreservesTables h := by
  intro req tr ans hRet
  have hPost := (hHolds req (hAllPre req)).2 tr ans hRet
  cases ans with
  | returned retVal memAfter =>
    exact ⟨hPost.2.1.1, hPost.2.2⟩
  | panicked memAfter =>
    exact ⟨hPost.2.2.1.1, hPost.2.2.2⟩
  | aborted => exact trivial

/--
`linkCalleeWithCalleesHandler` preserves `callees` and `traitImpls` whenever
`fallback` does, regardless of what the linked callee body executes.
-/
theorem handlerPreservesTables_linkCalleeWithCalleesHandler
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler)
    (hFallback : HandlerPreservesTables fallback) :
    HandlerPreservesTables (linkCalleeWithCalleesHandler calleeBody calleeCallees fallback) := by
  intro req tr ans hRet
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeWithCalleesHandler_of_defPath_eq calleeBody calleeCallees fallback hEq] at hRet
    obtain ⟨out, hAnsEq⟩ := closeMirTreeRestoringFrame_reachesRet_eq hRet
    subst hAnsEq
    cases out with
    | normal r => exact ⟨rfl, rfl⟩
    | panic => exact ⟨rfl, rfl⟩
    | abort => exact trivial
  · rw [linkCalleeWithCalleesHandler_of_defPath_ne calleeBody calleeCallees fallback hEq] at hRet
    exact hFallback req tr ans hRet

/--
`linkCalleeBorrowIsolatedHandler` preserves `callees` and `traitImpls` whenever
`fallback` does, regardless of what the linked callee body executes.
-/
theorem handlerPreservesTables_linkCalleeBorrowIsolatedHandler
    (calleeBody : CapturedMir) (calleeCallees : List CapturedMir)
    (fallback : ExternalCallHandler)
    (hFallback : HandlerPreservesTables fallback) :
    HandlerPreservesTables
      (linkCalleeBorrowIsolatedHandler calleeBody calleeCallees fallback) := by
  intro req tr ans hRet
  by_cases hEq : req.defPath = calleeBody.defPath
  · rw [linkCalleeBorrowIsolatedHandler_of_defPath_eq calleeBody calleeCallees fallback hEq] at hRet
    obtain ⟨out, hAnsEq⟩ := closeMirTreeBorrowIsolated_reachesRet_eq hRet
    subst hAnsEq
    cases out with
    | normal _ => exact ⟨rfl, rfl⟩
    | panic => exact ⟨rfl, rfl⟩
    | abort => exact trivial
  · rw [linkCalleeBorrowIsolatedHandler_of_defPath_ne calleeBody calleeCallees fallback hEq] at hRet
    exact hFallback req tr ans hRet

/--
Multi-step execution reachability of `body` under external-call handler `h`,
stepping through arbitrary silent steps (statements, expressions, intrinsics,
internal helper calls, unwinds), visible observations, and external calls
answered by `h`.
-/
inductive ReachableExecState (body : CapturedMir) (h : ExternalCallHandler) :
    MirExecState → MirExecState → Prop where
  /-- Zero steps. -/
  | refl (st : MirExecState) : ReachableExecState body h st st
  /-- One silent step followed by zero or more steps. -/
  | tau {st st₁ st₂ : MirExecState} :
      stepMirState body st = .tau st₁ →
      ReachableExecState body h st₁ st₂ →
      ReachableExecState body h st st₂
  /-- One visible observation followed by zero or more steps. -/
  | obs {st st₂ : MirExecState} {ev : ObsReq MirObs} {k : PUnit → MirExecState} :
      stepMirState body st = .vis (.inr (.inl ev)) k →
      ReachableExecState body h (k PUnit.unit) st₂ →
      ReachableExecState body h st st₂
  /-- One external call answered by `h`, followed by zero or more steps. -/
  | call {st st₂ : MirExecState} {req : MirCallReq} {k : MirCallAns → MirExecState}
      {tr : List (Event MirClosedEffect)} {ans : MirCallAns} :
      stepMirState body st = MirStepNode.extCall req k →
      ReachesRet (h req) tr ans →
      ReachableExecState body h (k ans) st₂ →
      ReachableExecState body h st st₂

/--
Multi-step table invariance: starting from any `.running s`, every `.running s'`
reachable through any sequence of MIR statements, intrinsics, internal helper
calls, unwinds, observations, and table-preserving external calls has the exact
same `callees` and `traitImpls` tables as `s`.
-/
theorem ReachableExecState.preserves_tables {body : CapturedMir} {h : ExternalCallHandler}
    (hH : HandlerPreservesTables h) {st₁ st₂ : MirExecState}
    (hReach : ReachableExecState body h st₁ st₂) :
    ∀ s₁ s₂, st₁ = .running s₁ → st₂ = .running s₂ →
      TablesPreserved s₁.memory s₂.memory := by
  induction hReach with
  | refl st =>
    intro s₁ s₂ h₁ h₂
    rw [h₁] at h₂
    injection h₂ with hEq
    subst hEq
    exact ⟨rfl, rfl⟩
  | @tau st st₁ st₂ hStep _ ih =>
    intro s₁ s₂ h₁ h₂
    subst h₁
    cases st₁ with
    | running sMid =>
      exact (stepMirState_tau_preserves_tables hStep).trans (ih sMid s₂ rfl h₂)
    | halted out =>
      -- `.halted out` steps to `.ret out` only, so it can never reach `.running s₂`.
      rename_i hRest
      cases hRest with
      | refl => nomatch h₂
      | tau hT _ => simp only [stepMirState] at hT; nomatch hT
      | obs hO _ => simp only [stepMirState] at hO; nomatch hO
      | call hC _ _ => simp only [stepMirState] at hC; nomatch hC
    | faulted fk =>
      rename_i hRest
      cases hRest with
      | refl => nomatch h₂
      | tau hT _ => simp only [stepMirState, MirStepNode.fail] at hT; nomatch hT
      | obs hO _ => simp only [stepMirState, MirStepNode.fail] at hO; nomatch hO
      | call hC _ _ => simp only [stepMirState, MirStepNode.fail] at hC; nomatch hC
  | @obs st st₂ ev k hStep _ ih =>
    intro s₁ s₂ h₁ h₂
    subst h₁
    cases hK : k PUnit.unit with
    | running sMid =>
      exact (stepMirState_obs_preserves_tables hStep hK).trans (ih sMid s₂ hK h₂)
    | halted out =>
      rename_i hRest
      rw [hK] at hRest
      cases hRest with
      | refl => nomatch h₂
      | tau hT _ => simp only [stepMirState] at hT; nomatch hT
      | obs hO _ => simp only [stepMirState] at hO; nomatch hO
      | call hC _ _ => simp only [stepMirState] at hC; nomatch hC
    | faulted fk =>
      rename_i hRest
      rw [hK] at hRest
      cases hRest with
      | refl => nomatch h₂
      | tau hT _ => simp only [stepMirState, MirStepNode.fail] at hT; nomatch hT
      | obs hO _ => simp only [stepMirState, MirStepNode.fail] at hO; nomatch hO
      | call hC _ _ => simp only [stepMirState, MirStepNode.fail] at hC; nomatch hC
  | @call st st₂ req k tr ans hStep hAns hRest ih =>
    intro s₁ s₂ h₁ h₂
    subst h₁
    have ⟨_, hRes⟩ := stepMirState_extCall_preserves_tables hStep
    cases hK : k ans with
    | running sMid =>
      exact (hRes ans sMid (hH req tr ans hAns) hK).trans (ih sMid s₂ hK h₂)
    | halted out =>
      rw [hK] at hRest
      cases hRest with
      | refl => nomatch h₂
      | tau hT _ => simp only [stepMirState] at hT; nomatch hT
      | obs hO _ => simp only [stepMirState] at hO; nomatch hO
      | call hC _ _ => simp only [stepMirState] at hC; nomatch hC
    | faulted fk =>
      rw [hK] at hRest
      cases hRest with
      | refl => nomatch h₂
      | tau hT _ => simp only [stepMirState, MirStepNode.fail] at hT; nomatch hT
      | obs hO _ => simp only [stepMirState, MirStepNode.fail] at hO; nomatch hO
      | call hC _ _ => simp only [stepMirState, MirStepNode.fail] at hC; nomatch hC

/--
Global multi-step runtime call-boundary invariance: if `CalleeTableExcludes`
holds initially and every external-call handler preserves `callees` and
`traitImpls`, then `CalleeTableExcludes` holds at **every** reachable
`MachineState` along every execution trace (across all statements, expressions,
intrinsics, internal helper calls, unwinds, and external calls).
-/
theorem ReachableExecState.calleeTableExcludes {body : CapturedMir} {h : ExternalCallHandler}
    {s₁ s₂ : MachineState} {targetDefPath : DefPath}
    (hH : HandlerPreservesTables h)
    (hReach : ReachableExecState body h (.running s₁) (.running s₂))
    (hExcl : CalleeTableExcludes s₁.memory targetDefPath) :
    CalleeTableExcludes s₂.memory targetDefPath :=
  hExcl.of_tablesPreserved (hReach.preserves_tables hH s₁ s₂ rfl rfl)

/-- Multi-step preservation of `RuntimeCallBoundaryGuarded` for a list of targets. -/
theorem ReachableExecState.runtimeCallBoundaryGuarded {body : CapturedMir}
    {h : ExternalCallHandler} {s₁ s₂ : MachineState} {targets : List DefPath}
    (hH : HandlerPreservesTables h)
    (hReach : ReachableExecState body h (.running s₁) (.running s₂))
    (hGuard : RuntimeCallBoundaryGuarded s₁.memory targets) :
    RuntimeCallBoundaryGuarded s₂.memory targets :=
  fun target hMem => hReach.calleeTableExcludes hH (hGuard target hMem)

/-! #### Handlers that preserve the tables only on the requests a contract admits -/

/--
`h` preserves `callees` and `traitImpls` on every answer to a request that
satisfies `callPre`. A handler that implements a `withTraitsPreserved`
contract has this property for `callPre := P.pre`, without any condition on
requests outside the contract.
-/
def HandlerPreservesTablesOn (callPre : MirCallReq → Prop) (h : ExternalCallHandler) :
    Prop :=
  ∀ req, callPre req → ∀ tr ans, ReachesRet (h req) tr ans →
    CallAnsPreservesTables req.memory ans

/-- `HandlerPreservesTables` is the case of an unconstrained request set. -/
theorem handlerPreservesTablesOn_iff (h : ExternalCallHandler) :
    HandlerPreservesTablesOn (fun _ => True) h ↔ HandlerPreservesTables h :=
  ⟨fun hOn req tr ans hRet => hOn req trivial tr ans hRet,
    fun hAll req _ tr ans hRet => hAll req tr ans hRet⟩

/--
A handler implementing a `withTraitsPreserved` policy contract preserves the
tables on every request in the contract's precondition.
-/
theorem handlerPreservesTablesOn_of_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq) {h : ExternalCallHandler}
    (hHolds : (P.withTraitsPreserved.toPolicyMirCallContract policy).holdsOn h) :
    HandlerPreservesTablesOn P.pre h := by
  intro req hPre tr ans hRet
  have hPost := (hHolds req hPre).2 tr ans hRet
  cases ans with
  | returned retVal memAfter => exact ⟨hPost.2.1.1, hPost.2.2⟩
  | panicked memAfter => exact ⟨hPost.2.2.1.1, hPost.2.2.2⟩
  | aborted => exact trivial

/--
Multi-step reachability in which every external call answered along the way
satisfies `callPre`. A modularly verified caller only issues requests in the
contract's precondition, so `callPre := C.pre` describes its executions.
-/
inductive ReachableExecStateOn (body : CapturedMir) (h : ExternalCallHandler)
    (callPre : MirCallReq → Prop) : MirExecState → MirExecState → Prop where
  /-- Zero steps. -/
  | refl (st : MirExecState) : ReachableExecStateOn body h callPre st st
  /-- One silent step followed by zero or more steps. -/
  | tau {st st₁ st₂ : MirExecState} :
      stepMirState body st = .tau st₁ →
      ReachableExecStateOn body h callPre st₁ st₂ →
      ReachableExecStateOn body h callPre st st₂
  /-- One visible observation followed by zero or more steps. -/
  | obs {st st₂ : MirExecState} {ev : ObsReq MirObs} {k : PUnit → MirExecState} :
      stepMirState body st = .vis (.inr (.inl ev)) k →
      ReachableExecStateOn body h callPre (k PUnit.unit) st₂ →
      ReachableExecStateOn body h callPre st st₂
  /-- One external call in `callPre`, answered by `h`, followed by zero or more steps. -/
  | call {st st₂ : MirExecState} {req : MirCallReq} {k : MirCallAns → MirExecState}
      {tr : List (Event MirClosedEffect)} {ans : MirCallAns} :
      stepMirState body st = MirStepNode.extCall req k → callPre req →
      ReachesRet (h req) tr ans →
      ReachableExecStateOn body h callPre (k ans) st₂ →
      ReachableExecStateOn body h callPre st st₂

open Classical in
/-- `h` on the requests in `callPre`, and a fault on every other request. -/
noncomputable def restrictHandler (callPre : MirCallReq → Prop) (h : ExternalCallHandler) :
    ExternalCallHandler := fun req =>
  if callPre req then h req else ITree.fail (E := MirClosedEffect) FailureKind.unsupported

private theorem not_reachesRet_fail_mirClosed {R : Type} {tr : List (Event MirClosedEffect)}
    {r : R} : ¬ ReachesRet (ITree.fail (E := MirClosedEffect) (R := R)
      FailureKind.unsupported) tr r := by
  rintro ⟨u, hr, hu⟩
  generalize hT : (ITree.fail (E := MirClosedEffect) (R := R) FailureKind.unsupported) = t
    at hr
  cases hr with
  | refl =>
    subst hT
    unfold ITree.fail ITree.triggerSub at hu
    rw [vis_bind, ITree.observe_vis] at hu
    nomatch hu
  | tau hTau _ =>
    subst hT
    unfold ITree.fail ITree.triggerSub at hTau
    rw [vis_bind, ITree.observe_vis] at hTau
    nomatch hTau
  | vis hVis hnf _ _ =>
    subst hT
    unfold ITree.fail ITree.triggerSub at hVis
    rw [vis_bind, ITree.observe_vis] at hVis
    injection hVis with hi
    subst hi
    exact hnf trivial

theorem handlerPreservesTables_restrictHandler {callPre : MirCallReq → Prop}
    {h : ExternalCallHandler} (hOn : HandlerPreservesTablesOn callPre h) :
    HandlerPreservesTables (restrictHandler callPre h) := by
  intro req tr ans hRet
  by_cases hPre : callPre req
  · simp only [restrictHandler, hPre, ↓reduceIte] at hRet
    exact hOn req hPre tr ans hRet
  · simp only [restrictHandler, hPre, ↓reduceIte] at hRet
    exact False.elim (not_reachesRet_fail_mirClosed hRet)

/-- `failAllCalls` never answers, so it preserves the tables vacuously. -/
theorem handlerPreservesTables_failAllCalls : HandlerPreservesTables failAllCalls :=
  fun _ _ _ hRet => False.elim (not_reachesRet_fail_mirClosed hRet)

theorem ReachableExecStateOn.toReachableExecState {body : CapturedMir}
    {h : ExternalCallHandler} {callPre : MirCallReq → Prop} {st₁ st₂ : MirExecState}
    (hReach : ReachableExecStateOn body h callPre st₁ st₂) :
    ReachableExecState body (restrictHandler callPre h) st₁ st₂ := by
  induction hReach with
  | refl st => exact .refl st
  | tau hStep _ ih => exact .tau hStep ih
  | obs hStep _ ih => exact .obs hStep ih
  | @call st st₂ req k tr ans hStep hPre hAns _ ih =>
    refine .call (tr := tr) hStep ?_ ih
    simp only [restrictHandler, hPre, ↓reduceIte]
    exact hAns

/--
Relativized multi-step table invariance: along every execution whose external
calls satisfy `callPre`, against a handler that preserves the tables on
`callPre`, every reachable running state has the tables of the start state.
-/
theorem ReachableExecStateOn.preserves_tables {body : CapturedMir}
    {h : ExternalCallHandler} {callPre : MirCallReq → Prop}
    (hOn : HandlerPreservesTablesOn callPre h) {s₁ s₂ : MachineState}
    (hReach : ReachableExecStateOn body h callPre (.running s₁) (.running s₂)) :
    TablesPreserved s₁.memory s₂.memory :=
  hReach.toReachableExecState.preserves_tables (handlerPreservesTables_restrictHandler hOn)
    s₁ s₂ rfl rfl

/--
Relativized runtime guard: a handler implementing a `withTraitsPreserved`
contract keeps `CalleeTableExcludes` along every execution whose calls satisfy
the contract's precondition.
-/
theorem ReachableExecStateOn.calleeTableExcludes_of_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {body : CapturedMir} {h : ExternalCallHandler} {s₁ s₂ : MachineState}
    {targetDefPath : DefPath}
    (hHolds : (P.withTraitsPreserved.toPolicyMirCallContract policy).holdsOn h)
    (hReach : ReachableExecStateOn body h P.pre (.running s₁) (.running s₂))
    (hExcl : CalleeTableExcludes s₁.memory targetDefPath) :
    CalleeTableExcludes s₂.memory targetDefPath :=
  hExcl.of_tablesPreserved
    (hReach.preserves_tables (handlerPreservesTablesOn_of_withTraitsPreserved P policy hHolds))

/-! #### Automatic discharge of `ReachableExecStateOn` from a modular `DWLP` proof -/

private theorem dwlp_cofix_step_tau {C : CallContract MirCallReq (fun _ => MirCallAns)}
    {body : CapturedMir} {st st₁ : MirExecState} {Q : MirOutcome → PUnit → Prop}
    (hStep : stepMirState body st = .tau st₁)
    (hDwlp : DWLP (mirModularWP C) (ITree.cofix (stepMirState body) st) Q PUnit.unit) :
    DWLP (mirModularWP C) (ITree.cofix (stepMirState body) st₁) Q PUnit.unit := by
  have hEq : ITree.cofix (stepMirState body) st = .tau (ITree.cofix (stepMirState body) st₁) := by
    apply ITree.eq_of_observe_eq
    rw [ITree.observe_cofix, hStep, ITree.observe_tau]
    rfl
  rw [hEq] at hDwlp
  exact (DWLP.tau_iff _ _ _ _).1 hDwlp

private theorem dwlp_cofix_step_obs {C : CallContract MirCallReq (fun _ => MirCallAns)}
    {body : CapturedMir} {st : MirExecState} {ev : ObsReq MirObs}
    {k : PUnit → MirExecState} {Q : MirOutcome → PUnit → Prop}
    (hStep : stepMirState body st = .vis (.inr (.inl ev)) k)
    (hDwlp : DWLP (mirModularWP C) (ITree.cofix (stepMirState body) st) Q PUnit.unit) :
    DWLP (mirModularWP C) (ITree.cofix (stepMirState body) (k PUnit.unit)) Q PUnit.unit := by
  have hEq :
      ITree.cofix (stepMirState body) st =
        .vis (E := MirEffect) (.inr (.inl ev))
          (fun o => ITree.cofix (stepMirState body) (k o)) := by
    apply ITree.eq_of_observe_eq
    rw [ITree.observe_cofix, hStep]
    exact (ITree.observe_vis (E := MirEffect) (.inr (.inl ev)) _).symm
  rw [hEq] at hDwlp
  exact (DWLP.vis_iff _ _ _ _ _).1 hDwlp

private theorem dwlp_cofix_step_call {C : CallContract MirCallReq (fun _ => MirCallAns)}
    {body : CapturedMir} {st : MirExecState} {req : MirCallReq}
    {k : MirCallAns → MirExecState} {Q : MirOutcome → PUnit → Prop}
    (hStep : stepMirState body st = MirStepNode.extCall req k)
    (hDwlp : DWLP (mirModularWP C) (ITree.cofix (stepMirState body) st) Q PUnit.unit) :
    C.pre req ∧
      ∀ ans, C.post req ans →
        DWLP (mirModularWP C) (ITree.cofix (stepMirState body) (k ans)) Q PUnit.unit := by
  have hEq :
      ITree.cofix (stepMirState body) st =
        .vis (E := MirEffect) (.inr (.inr (.call req)))
          (fun ans => ITree.cofix (stepMirState body) (k ans)) := by
    apply ITree.eq_of_observe_eq
    rw [ITree.observe_cofix, hStep]
    dsimp only [MirStepNode.extCall, ITreeF.map]
    exact (ITree.observe_vis (E := MirEffect) (.inr (.inr (.call req))) _).symm
  rw [hEq] at hDwlp
  exact (DWLP.vis_iff _ _ _ _ _).1 hDwlp

/--
Every unconstrained multi-step execution `ReachableExecState` of a modularly
verified caller (`DWLP (mirModularWP C.toCallContract)`) against a handler
implementing `C` automatically satisfies the relativized reachability
`ReachableExecStateOn body h C.pre`, and preserves the modular `DWLP` invariant
at every reached state.
-/
theorem ReachableExecState.toReachableExecStateOn_of_dwlp
    {C : MirCallContract} {body : CapturedMir} {h : ExternalCallHandler}
    {st₁ st₂ : MirExecState} {Q : MirOutcome → PUnit → Prop}
    (hHolds : C.holdsOn h)
    (hDwlp : DWLP (mirModularWP C.toCallContract)
      (ITree.cofix (stepMirState body) st₁) Q PUnit.unit)
    (hReach : ReachableExecState body h st₁ st₂) :
    ReachableExecStateOn body h C.pre st₁ st₂ ∧
      DWLP (mirModularWP C.toCallContract)
        (ITree.cofix (stepMirState body) st₂) Q PUnit.unit := by
  induction hReach with
  | refl st => exact ⟨.refl st, hDwlp⟩
  | tau hStep _ ih =>
    obtain ⟨hOn, hEnd⟩ := ih (dwlp_cofix_step_tau hStep hDwlp)
    exact ⟨.tau hStep hOn, hEnd⟩
  | obs hStep _ ih =>
    obtain ⟨hOn, hEnd⟩ := ih (dwlp_cofix_step_obs hStep hDwlp)
    exact ⟨.obs hStep hOn, hEnd⟩
  | @call st st₂ req k tr ans hStep hAns _ ih =>
    obtain ⟨hPre, hCont⟩ := dwlp_cofix_step_call hStep hDwlp
    have hPost : C.post req ans := (hHolds req hPre).2 tr ans hAns
    obtain ⟨hOn, hEnd⟩ := ih (hCont ans hPost)
    exact ⟨.call hStep hPre hAns hOn, hEnd⟩

/--
Automatic unconstrained multi-step table invariance from a modular `DWLP` proof
against a `withTraitsPreserved` contract: no manual `ReachableExecStateOn`
hypothesis and no universal `∀ req, P.pre req` assumption are needed.
-/
theorem ReachableExecState.preserves_tables_of_dwlp_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {body : CapturedMir} {h : ExternalCallHandler} {s₁ s₂ : MachineState}
    {Q : MirOutcome → PUnit → Prop}
    (hHolds : (P.withTraitsPreserved.toPolicyMirCallContract policy).holdsOn h)
    (hDwlp : DWLP
      (mirModularWP (P.withTraitsPreserved.toPolicyMirCallContract policy).toCallContract)
      (ITree.cofix (stepMirState body) (.running s₁)) Q PUnit.unit)
    (hReach : ReachableExecState body h (.running s₁) (.running s₂)) :
    TablesPreserved s₁.memory s₂.memory :=
  (hReach.toReachableExecStateOn_of_dwlp hHolds hDwlp).1.preserves_tables
    (handlerPreservesTablesOn_of_withTraitsPreserved P policy hHolds)

/--
Automatic unconstrained runtime call-boundary guard from a modular `DWLP` proof
against a `withTraitsPreserved` contract: every reachable running state of the
linked execution retains `CalleeTableExcludes`.
-/
theorem ReachableExecState.calleeTableExcludes_of_dwlp_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {body : CapturedMir} {h : ExternalCallHandler} {s₁ s₂ : MachineState}
    {targetDefPath : DefPath} {Q : MirOutcome → PUnit → Prop}
    (hHolds : (P.withTraitsPreserved.toPolicyMirCallContract policy).holdsOn h)
    (hDwlp : DWLP
      (mirModularWP (P.withTraitsPreserved.toPolicyMirCallContract policy).toCallContract)
      (ITree.cofix (stepMirState body) (.running s₁)) Q PUnit.unit)
    (hReach : ReachableExecState body h (.running s₁) (.running s₂))
    (hExcl : CalleeTableExcludes s₁.memory targetDefPath) :
    CalleeTableExcludes s₂.memory targetDefPath :=
  hExcl.of_tablesPreserved
    (hReach.preserves_tables_of_dwlp_withTraitsPreserved P policy hHolds hDwlp)

/-- Automatic multi-target runtime guard from a modular `DWLP` proof. -/
theorem ReachableExecState.runtimeCallBoundaryGuarded_of_dwlp_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {body : CapturedMir} {h : ExternalCallHandler} {s₁ s₂ : MachineState}
    {targets : List DefPath} {Q : MirOutcome → PUnit → Prop}
    (hHolds : (P.withTraitsPreserved.toPolicyMirCallContract policy).holdsOn h)
    (hDwlp : DWLP
      (mirModularWP (P.withTraitsPreserved.toPolicyMirCallContract policy).toCallContract)
      (ITree.cofix (stepMirState body) (.running s₁)) Q PUnit.unit)
    (hReach : ReachableExecState body h (.running s₁) (.running s₂))
    (hGuard : RuntimeCallBoundaryGuarded s₁.memory targets) :
    RuntimeCallBoundaryGuarded s₂.memory targets :=
  fun target hMem =>
    hReach.calleeTableExcludes_of_dwlp_withTraitsPreserved P policy hHolds hDwlp
      (hGuard target hMem)

/-- Automatic unconstrained runtime guard from a modular `DWP` proof. -/
theorem ReachableExecState.calleeTableExcludes_of_dwp_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {body : CapturedMir} {h : ExternalCallHandler} {s₁ s₂ : MachineState}
    {targetDefPath : DefPath} {Q : MirOutcome → PUnit → Prop}
    (hHolds : (P.withTraitsPreserved.toPolicyMirCallContract policy).holdsOn h)
    (hDwp : DWP (mirModularWP (P.withTraitsPreserved.toPolicyMirCallContract policy).toCallContract)
      (ITree.cofix (stepMirState body) (.running s₁)) Q PUnit.unit)
    (hReach : ReachableExecState body h (.running s₁) (.running s₂))
    (hExcl : CalleeTableExcludes s₁.memory targetDefPath) :
    CalleeTableExcludes s₂.memory targetDefPath :=
  hReach.calleeTableExcludes_of_dwlp_withTraitsPreserved P policy hHolds hDwp.toDWLP hExcl

/-- Automatic unconstrained runtime guard directly from `wpMirModularSym`. -/
theorem ReachableExecState.calleeTableExcludes_of_wpMirModularSym_withTraitsPreserved
    (P : PanicMirCallContract) (policy : AbortPolicy MirCallReq)
    {fuel : Nat} {body : CapturedMir} {h : ExternalCallHandler} {s₁ s₂ : MachineState}
    {targetDefPath : DefPath} {Q : MirOutcome → Prop}
    (hHolds : (P.withTraitsPreserved.toPolicyMirCallContract policy).holdsOn h)
    (hWp : wpMirModularSym (P.withTraitsPreserved.toPolicyMirCallContract policy) fuel body s₁ Q)
    (hReach : ReachableExecState body h (.running s₁) (.running s₂))
    (hExcl : CalleeTableExcludes s₁.memory targetDefPath) :
    CalleeTableExcludes s₂.memory targetDefPath :=
  hReach.calleeTableExcludes_of_dwp_withTraitsPreserved P policy hHolds
    (dwp_of_wpMirModularSym hWp) hExcl

end StepTablesPreservation

private theorem collectMatchingTraitImpls_of_no_trait (callees : List CapturedMir)
    (defPath : DefPath) (typeArgs : List RigidTy) :
    ∀ (traitImpls : List TraitImplEntry)
      (acc : List (TraitImplEntry × Option (List RigidTy))),
      hasTraitImplForDefPath traitImpls defPath = false →
      collectMatchingTraitImpls callees traitImpls defPath typeArgs acc = acc
  | .nil, _, _ => rfl
  | entry :: rest, acc, h => by
    unfold hasTraitImplForDefPath at h
    unfold collectMatchingTraitImpls
    cases hEq : stringEq entry.traitRef.defPath defPath with
    | true => rw [hEq] at h; nomatch h
    | false =>
      rw [hEq] at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact collectMatchingTraitImpls_of_no_trait callees defPath typeArgs rest acc h

/--
Table-level sufficient condition for the guard: no body in `mem.callees` has
path `targetDefPath`, and no `TraitImplEntry` (in `mem.traitImpls` or attached to
a body in `mem.callees`) implements a trait method with path `targetDefPath`.
Both conditions are boolean checks on the tables.
-/
theorem calleeTableExcludes_of_no_callee_no_traitImpl {mem : Memory}
    {targetDefPath : DefPath}
    (hCallee : findCallee? mem.callees targetDefPath = .none)
    (hTrait : hasTraitImplForDefPath
      (mem.traitImpls ++ flatMapTraitImpls mem.callees) targetDefPath = false) :
    CalleeTableExcludes mem targetDefPath := by
  intro callerLayouts typeArgs
  have hResolve :
      resolveCalleeBodyAndArgs? mem.callees targetDefPath typeArgs mem.traitImpls =
        .none := by
    unfold resolveCalleeBodyAndArgs?
    split
    · rw [hCallee]
    · rw [hCallee]
    · simp only [collectMatchingTraitImpls_of_no_trait mem.callees targetDefPath _ _ _ hTrait,
        hCallee]
  unfold lookupCallee
  rw [hResolve]

/--
An empty callee table excludes every target, regardless of `mem.traitImpls`:
`resolveCalleeBodyAndArgs?` always looks up the resolved path in `callees`, so
`findCallee? .nil _ = .none` rejects every lookup unconditionally.
-/
theorem calleeTableExcludes_of_callees_nil {mem : Memory} {targetDefPath : DefPath}
    (hNil : mem.callees = .nil) :
    CalleeTableExcludes mem targetDefPath := by
  intro callerLayouts typeArgs
  have hResolve :
      resolveCalleeBodyAndArgs? .nil targetDefPath typeArgs mem.traitImpls = .none := by
    unfold resolveCalleeBodyAndArgs?
    cases typeArgs with
    | nil => rfl
    | cons firstArg restArgs =>
      cases firstArg with
      | param _ _ => rfl
      | _ =>
        simp only [findCallee?]
        split
        · rfl
        · split <;> rfl
  unfold lookupCallee
  rw [hNil, hResolve]

/-- Layout table of the active body, as `evalTerminator` reads it. -/
@[reducible]
def activeBodyLayouts : Option CapturedMir → LayoutTable
  | .some b => b.layouts
  | .none => emptyLayoutTable

/-- Step node of an execution state that a terminator computes inline. -/
def execStateStepNode : MirExecState → MirStepNode
  | .running nextState => MirStepNode.step nextState
  | .halted out => MirStepNode.retOutcome out
  | .faulted fk => MirStepNode.fail fk

section EvalTerminatorGuard

variable {s : MachineState} {term : Terminator} {currentBody : Option CapturedMir}
  {func : Operand} {argOps : List Operand} {destination : Place}
  {targetBb : BasicBlockIdx} {unwind : UnwindAction}
  {target : ResolvedCallTarget} {localsAfterFunc locals' : List LocalSlot}
  {argVals : List Value}

/--
Under the guard, a `TerminatorKind.call` with a return target emits an unlinked
`MirCallE` request carrying the call-site memory instead of pushing a callee
frame. The statement is in terms of the resolved target, so it covers every way
`resolveCallTarget` resolves `func`: a direct or polymorphic function item, a
trait method, a zero-sized function-item local, and a reified function pointer.

Two kinds of target are modeled inline by `evalTerminator` after `lookupCallee`
misses and are excluded: `core::intrinsics::exact_div`, and a direct call to an
intrinsic recognized by `classifyRustIntrinsic?`.
-/
theorem evalTerminator_call_extCall_of_calleeTableExcludes
    (hKind : term.kind = .call func argOps destination (.some targetBb) unwind)
    (hResolve :
      resolveCallTarget s func (Trusted.Sequence.length argOps)
        (bodyLocalDeclsOf currentBody) (activeBodyLayouts currentBody) =
        .ok target localsAfterFunc)
    (hArgs :
      evalOperands localsAfterFunc argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hExcl : CalleeTableExcludes s.memory target.defPath)
    (hNotExactDiv : isDirectExactDivTarget target = false)
    (hNotIntrinsic :
      target.isIndirect = true ∨ classifyRustIntrinsic? target.defPath = .none) :
    evalTerminator s term currentBody =
      MirStepNode.extCall
        { defPath := target.defPath, typeArgs := target.typeArgs, args := argVals,
          memory := s.memory }
        (resumeExternalCall s locals' destination targetBb unwind) := by
  have hLookup := hExcl (activeBodyLayouts currentBody) target.typeArgs
  cases currentBody <;>
  · unfold evalTerminator
    rw [hKind]
    simp only [bodyLocalDeclsOf, activeBodyLayouts] at hResolve hArgs hLookup ⊢
    simp only [hResolve, hArgs, hLookup, hNotExactDiv]
    rcases hNotIntrinsic with hInd | hCls
    · rw [hInd]
    · cases target.isIndirect with
      | true => rfl
      | false => simp only [evalDirectRustIntrinsic?, hCls]

/--
Under the guard, a diverging `TerminatorKind.call` (`target = .none`) emits an
unlinked `MirCallE` request resumed by `resumeExternalDivergingCall`.

Direct calls to `unreachable_unchecked` and to the panic entry points
(`isAbortingPanicDefPath`, `isUnwindingPanicDefPath`) are modeled inline by
`evalTerminator` after `lookupCallee` misses and are excluded.
-/
theorem evalTerminator_divergingCall_extCall_of_calleeTableExcludes
    (hKind : term.kind = .call func argOps destination .none unwind)
    (hResolve :
      resolveCallTarget s func (Trusted.Sequence.length argOps)
        (bodyLocalDeclsOf currentBody) (activeBodyLayouts currentBody) =
        .ok target localsAfterFunc)
    (hArgs :
      evalOperands localsAfterFunc argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hExcl : CalleeTableExcludes s.memory target.defPath)
    (hNotInline :
      target.isIndirect = true ∨
        (isUnreachableCallTarget target.defPath = false ∧
          isAbortingPanicDefPath target.defPath = false ∧
          isUnwindingPanicDefPath target.defPath = false)) :
    evalTerminator s term currentBody =
      MirStepNode.extCall
        { defPath := target.defPath, typeArgs := target.typeArgs, args := argVals,
          memory := s.memory }
        (resumeExternalDivergingCall s locals' unwind) := by
  have hLookup := hExcl (activeBodyLayouts currentBody) target.typeArgs
  cases currentBody <;>
  · unfold evalTerminator
    rw [hKind]
    simp only [bodyLocalDeclsOf, activeBodyLayouts] at hResolve hArgs hLookup ⊢
    simp only [hResolve, hArgs, hLookup]
    rcases hNotInline with hInd | ⟨hUnreach, hAbort, hUnwind⟩
    · rw [hInd]
    · cases target.isIndirect with
      | true => rfl
      | false => rw [hUnreach, hAbort, hUnwind]

/--
The guard does not turn `unreachable_unchecked` into a request: a direct
diverging call to an unreachable target faults with `.ub`.
-/
theorem evalTerminator_divergingCall_unreachable_of_calleeTableExcludes
    (hKind : term.kind = .call func argOps destination .none unwind)
    (hResolve :
      resolveCallTarget s func (Trusted.Sequence.length argOps)
        (bodyLocalDeclsOf currentBody) (activeBodyLayouts currentBody) =
        .ok target localsAfterFunc)
    (hArgs :
      evalOperands localsAfterFunc argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hExcl : CalleeTableExcludes s.memory target.defPath)
    (hDirect : target.isIndirect = false)
    (hUnreach : isUnreachableCallTarget target.defPath = true) :
    evalTerminator s term currentBody = MirStepNode.fail .ub := by
  have hLookup := hExcl (activeBodyLayouts currentBody) target.typeArgs
  cases currentBody <;>
  · unfold evalTerminator
    rw [hKind]
    simp only [bodyLocalDeclsOf, activeBodyLayouts] at hResolve hArgs hLookup ⊢
    simp only [hResolve, hArgs, hLookup]
    rw [hDirect, hUnreach]

/--
The guard does not turn an aborting panic entry point into a request: a direct
diverging call to `panic_nounwind` and its relatives halts with `.abort`.
-/
theorem evalTerminator_divergingCall_abortingPanic_of_calleeTableExcludes
    (hKind : term.kind = .call func argOps destination .none unwind)
    (hResolve :
      resolveCallTarget s func (Trusted.Sequence.length argOps)
        (bodyLocalDeclsOf currentBody) (activeBodyLayouts currentBody) =
        .ok target localsAfterFunc)
    (hArgs :
      evalOperands localsAfterFunc argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hExcl : CalleeTableExcludes s.memory target.defPath)
    (hDirect : target.isIndirect = false)
    (hReach : isUnreachableCallTarget target.defPath = false)
    (hAbort : isAbortingPanicDefPath target.defPath = true) :
    evalTerminator s term currentBody = MirStepNode.retOutcome .abort := by
  have hLookup := hExcl (activeBodyLayouts currentBody) target.typeArgs
  cases currentBody <;>
  · unfold evalTerminator
    rw [hKind]
    simp only [bodyLocalDeclsOf, activeBodyLayouts] at hResolve hArgs hLookup ⊢
    simp only [hResolve, hArgs, hLookup]
    rw [hDirect, hReach, hAbort]

/--
The guard does not turn an unwinding panic entry point into a request: a direct
diverging call to `core::panicking::panic` and its relatives applies the call's
`UnwindAction` to the call-site memory.
-/
theorem evalTerminator_divergingCall_unwindingPanic_of_calleeTableExcludes
    (hKind : term.kind = .call func argOps destination .none unwind)
    (hResolve :
      resolveCallTarget s func (Trusted.Sequence.length argOps)
        (bodyLocalDeclsOf currentBody) (activeBodyLayouts currentBody) =
        .ok target localsAfterFunc)
    (hArgs :
      evalOperands localsAfterFunc argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hExcl : CalleeTableExcludes s.memory target.defPath)
    (hDirect : target.isIndirect = false)
    (hReach : isUnreachableCallTarget target.defPath = false)
    (hAbort : isAbortingPanicDefPath target.defPath = false)
    (hUnwind : isUnwindingPanicDefPath target.defPath = true) :
    evalTerminator s term currentBody =
      execStateStepNode (applyUnwindAction s locals' s.memory unwind) := by
  have hLookup := hExcl (activeBodyLayouts currentBody) target.typeArgs
  cases currentBody <;>
  · unfold evalTerminator
    rw [hKind]
    simp only [bodyLocalDeclsOf, activeBodyLayouts] at hResolve hArgs hLookup ⊢
    simp only [hResolve, hArgs, hLookup]
    rw [hDirect, hReach, hAbort, hUnwind]
    cases applyUnwindAction s locals' s.memory unwind <;> rfl

/--
Under the guard, a `TerminatorKind.tailCall` whose frame teardown has no
protector conflict emits an unlinked `MirCallE` request. The caller frame is
torn down first: the request carries the memory with the frame's borrows
disabled (`disableFrameBorrows`). No intrinsic or panic entry point is modeled
inline on a tail call.
-/
theorem evalTerminator_tailCall_extCall_of_calleeTableExcludes
    (hKind : term.kind = .tailCall func argOps)
    (hResolve :
      resolveCallTarget s func (Trusted.Sequence.length argOps)
        (bodyLocalDeclsOf currentBody) (activeBodyLayouts currentBody) =
        .ok target localsAfterFunc)
    (hArgs :
      evalOperands localsAfterFunc argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hNoConflict :
      hasFrameDeallocProtectorConflict s.memory.borrows s.memory.activeProtectors
        (Trusted.Sequence.length s.memory.callStack)
        (Trusted.Sequence.length s.frame.locals) = false)
    (hExcl : CalleeTableExcludes s.memory target.defPath) :
    evalTerminator s term currentBody =
      MirStepNode.extCall
        { defPath := target.defPath, typeArgs := target.typeArgs, args := argVals,
          memory :=
            { s.memory with
              borrows :=
                disableFrameBorrows s.memory.borrows
                  (Trusted.Sequence.length s.memory.callStack)
                  (Trusted.Sequence.length s.frame.locals) } }
        resumeExternalTailCall := by
  have hLookup := hExcl (activeBodyLayouts currentBody) target.typeArgs
  cases currentBody <;>
  · unfold evalTerminator
    rw [hKind]
    simp only []
    unfold evalTailCallTerminator
    simp only [bodyLocalDeclsOf, activeBodyLayouts] at hResolve hArgs hLookup ⊢
    simp only [hResolve, hArgs, hNoConflict, hLookup]

/--
A `TerminatorKind.tailCall` whose frame teardown conflicts with an active
protector is undefined behavior, before any callee lookup and before any
`MirCallE` request.
-/
theorem evalTerminator_tailCall_ub_of_protectorConflict
    (hKind : term.kind = .tailCall func argOps)
    (hResolve :
      resolveCallTarget s func (Trusted.Sequence.length argOps)
        (bodyLocalDeclsOf currentBody) (activeBodyLayouts currentBody) =
        .ok target localsAfterFunc)
    (hArgs :
      evalOperands localsAfterFunc argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hConflict :
      hasFrameDeallocProtectorConflict s.memory.borrows s.memory.activeProtectors
        (Trusted.Sequence.length s.memory.callStack)
        (Trusted.Sequence.length s.frame.locals) = true) :
    evalTerminator s term currentBody = MirStepNode.fail .ub := by
  cases currentBody <;>
  · unfold evalTerminator
    rw [hKind]
    simp only []
    unfold evalTailCallTerminator
    simp only [bodyLocalDeclsOf, activeBodyLayouts] at hResolve hArgs ⊢
    simp only [hResolve, hArgs, hConflict]

end EvalTerminatorGuard

/-! ### How `resolveCallTarget` resolves each kind of call operand -/

/--
Direct, polymorphic, and trait-method calls: a constant operand of function-item
type `fnDef defPath typeArgs` resolves to the direct target
`(defPath, typeArgs)` without touching the frame.
-/
theorem resolveCallTarget_const_fnDef (s : MachineState) (c : ConstOperand)
    (defPath : DefPath) (typeArgs : List RigidTy) (argCount : Nat)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (hTy : c.ty.kind = .fnDef defPath typeArgs) :
    resolveCallTarget s (.constant c) argCount bodyLocalDecls bodyLayouts =
      .ok { defPath := defPath, typeArgs := typeArgs, fnSig := .none, isIndirect := false,
            constArgs := c.constArgs }
        s.frame.locals := by
  simp only [resolveCallTarget, extractCalleeDefPath?, extractCalleeTypeArgs,
    extractCalleeConstArgs, hTy]

/--
Zero-sized function-item locals: a `copy` or `move` operand that evaluates to
`()` and whose declared type is `fnDef defPath typeArgs` resolves to the direct
target `(defPath, typeArgs)`.
-/
theorem resolveCallTarget_fnItem_local (s : MachineState) (func : Operand)
    (defPath : DefPath) (typeArgs : List RigidTy) (argCount : Nat)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (localsAfterFunc : List LocalSlot)
    (hNotConst : extractCalleeDefPath? func = .none)
    (hEval :
      evalOperand s.frame.locals func s.memory.borrows s.memory.globals bodyLayouts
        s.memory.callerLocals (callStack := s.memory.callStack) =
        .ok .unit localsAfterFunc)
    (hTy :
      extractFnItemTarget? (operandTy bodyLocalDecls bodyLayouts func) =
        .some (defPath, typeArgs)) :
    resolveCallTarget s func argCount bodyLocalDecls bodyLayouts =
      .ok { defPath := defPath, typeArgs := typeArgs, fnSig := .none, isIndirect := false }
        localsAfterFunc := by
  simp only [resolveCallTarget, hNotConst, hEval, hTy]

/--
Zero-sized function-item locals represented as an empty aggregate
`.aggregate 0 .nil`: resolves identically to the `.unit` case.
-/
theorem resolveCallTarget_fnItem_local_aggregate (s : MachineState) (func : Operand)
    (defPath : DefPath) (typeArgs : List RigidTy) (argCount : Nat)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (localsAfterFunc : List LocalSlot)
    (hNotConst : extractCalleeDefPath? func = .none)
    (hEval :
      evalOperand s.frame.locals func s.memory.borrows s.memory.globals bodyLayouts
        s.memory.callerLocals (callStack := s.memory.callStack) =
        .ok (.aggregate 0 .nil) localsAfterFunc)
    (hTy :
      extractFnItemTarget? (operandTy bodyLocalDecls bodyLayouts func) =
        .some (defPath, typeArgs)) :
    resolveCallTarget s func argCount bodyLocalDecls bodyLayouts =
      .ok { defPath := defPath, typeArgs := typeArgs, fnSig := .none, isIndirect := false }
        localsAfterFunc := by
  simp only [resolveCallTarget, hNotConst, hEval, hTy]

/--
Indirect calls: an operand that evaluates to a function pointer registered in
`mem.fnPtrs` with a compatible signature resolves to the indirect target recorded
in its `FnPtrEntry`.
-/
theorem resolveCallTarget_fnPtr (s : MachineState) (func : Operand)
    (argCount : Nat) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (ptrVal : ProvenancePtr) (fnEntry : FnPtrEntry) (localsAfterFunc : List LocalSlot)
    (hNotConst : extractCalleeDefPath? func = .none)
    (hEval :
      evalOperand s.frame.locals func s.memory.borrows s.memory.globals bodyLayouts
        s.memory.callerLocals (callStack := s.memory.callStack) =
        .ok (.ptr ptrVal 8) localsAfterFunc)
    (hOffset : ptrVal.offsetBytes = 0)
    (hNoBorrow : lookupBorrow s.memory.borrows ptrVal.tag = .none)
    (hEntry : lookupFnPtr s.memory.fnPtrs ptrVal.allocId = .some fnEntry)
    (hCompat :
      fnEntryCompatibleWithCallSite fnEntry argCount
        (operandTy bodyLocalDecls bodyLayouts func) = true) :
    resolveCallTarget s func argCount bodyLocalDecls bodyLayouts =
      .ok
        { defPath := fnEntry.defPath, typeArgs := fnEntry.typeArgs,
          fnSig := fnEntry.fnSig, isIndirect := true }
        localsAfterFunc := by
  simp only [resolveCallTarget, hNotConst, hEval, hOffset, hNoBorrow, hEntry, hCompat]
  rfl

/-- An indirect target is never the inline-modeled `exact_div` intrinsic. -/
theorem isDirectExactDivTarget_indirect (defPath : DefPath) (typeArgs : List RigidTy)
    (fnSig : Option RigidTy) :
    isDirectExactDivTarget
      { defPath := defPath, typeArgs := typeArgs, fnSig := fnSig, isIndirect := true } =
      false :=
  rfl

/-! ## 7. Syntactic Call-Boundary Guard (`CallBoundaryPreserved`) -/

private theorem listByteEq_eq_true_iff :
    ∀ (xs ys : List UInt8), listByteEq xs ys = true ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | b₁ :: bs₁, b₂ :: bs₂ => by
    have ih := listByteEq_eq_true_iff bs₁ bs₂
    simp only [listByteEq]
    cases hb : Nat.beq b₁.toBitVec.toNat b₂.toBitVec.toNat with
    | false =>
      refine ⟨fun h => (nomatch h), fun h => ?_⟩
      injection h with hb₁ _
      subst hb₁
      rw [Nat.beq_refl] at hb
      nomatch hb
    | true =>
      have hByte : b₁ = b₂ :=
        UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb))
      subst hByte
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [ih.mp h]
      · injection h with _ h'
        exact ih.mpr h'

/-- The byte-wise `stringEq` of the trusted semantics decides equality of paths. -/
theorem stringEq_eq_true_iff (a b : String) : stringEq a b = true ↔ a = b := by
  constructor
  · intro h
    unfold stringEq at h
    exact String.toByteArray_inj.mp
      (ByteArray.ext (Array.toList_inj.mp ((listByteEq_eq_true_iff _ _).mp h)))
  · rintro rfl
    unfold stringEq
    exact (listByteEq_eq_true_iff _ _).mpr rfl

/--
Checker: `func` is a constant function-item operand that names `targetDefPath`,
as `extractCalleeDefPath?` reads it.
-/
def operandNamesDefPath (targetDefPath : DefPath) (func : Operand) : Bool :=
  match extractCalleeDefPath? func with
  | .some defPath => stringEq defPath targetDefPath
  | .none => false

/--
Checker: `term` is a `call` or `tailCall` whose function operand is a constant
function item naming `targetDefPath`.
-/
def terminatorCallsDefPath (targetDefPath : DefPath) (term : Terminator) : Bool :=
  match term.kind with
  | .call func _ _ _ _ => operandNamesDefPath targetDefPath func
  | .tailCall func _ => operandNamesDefPath targetDefPath func
  | _ => false

/-- Checker: some basic block of `body` ends in a direct call to `targetDefPath`. -/
def bodyCallsDefPath (targetDefPath : DefPath) (body : CapturedMir) : Bool :=
  body.basicBlocks.any (fun bb => terminatorCallsDefPath targetDefPath bb.terminator)

/--
`term` is a `call` or `tailCall` whose function operand is a constant function
item naming `targetDefPath`.

Reference (The Rust Reference, "Function item types"):
<https://doc.rust-lang.org/1.98.0/reference/types/function-item.html>

> "When referred to, a function item, or the constructor of a tuple-like struct
> or enum variant, yields a zero-sized value of its function item type. That
> type uniquely identifies the function"
-/
def TerminatorCallsDefPath (targetDefPath : DefPath) (term : Terminator) : Prop :=
  ∃ func, extractCalleeDefPath? func = .some targetDefPath ∧
    ((∃ args destination target unwind,
        term.kind = .call func args destination target unwind) ∨
      ∃ args, term.kind = .tailCall func args)

/-- Some basic block of `body` ends in a direct call to `targetDefPath`. -/
def BodyCallsDefPath (targetDefPath : DefPath) (body : CapturedMir) : Prop :=
  ∃ bb, bb ∈ body.basicBlocks ∧ TerminatorCallsDefPath targetDefPath bb.terminator

theorem operandNamesDefPath_iff (targetDefPath : DefPath) (func : Operand) :
    operandNamesDefPath targetDefPath func = true ↔
      extractCalleeDefPath? func = .some targetDefPath := by
  unfold operandNamesDefPath
  cases h : extractCalleeDefPath? func with
  | none => exact ⟨fun hf => (nomatch hf), fun hf => (nomatch hf)⟩
  | some defPath =>
    exact ⟨fun hEq => congrArg _ ((stringEq_eq_true_iff _ _).1 hEq),
      fun hEq => (stringEq_eq_true_iff _ _).2 (Option.some.inj hEq)⟩

/-- The terminator checker decides `TerminatorCallsDefPath`. -/
theorem terminatorCallsDefPath_iff (targetDefPath : DefPath) (term : Terminator) :
    terminatorCallsDefPath targetDefPath term = true ↔
      TerminatorCallsDefPath targetDefPath term := by
  unfold terminatorCallsDefPath TerminatorCallsDefPath
  constructor
  · intro h
    split at h
    · next func args destination target unwind hKind =>
      exact ⟨func, (operandNamesDefPath_iff _ _).1 h,
        Or.inl ⟨args, destination, target, unwind, hKind⟩⟩
    · next func args hKind =>
      exact ⟨func, (operandNamesDefPath_iff _ _).1 h, Or.inr ⟨args, hKind⟩⟩
    · nomatch h
  · rintro ⟨func, hFunc, ⟨args, destination, target, unwind, hKind⟩ | ⟨args, hKind⟩⟩
    · rw [hKind]
      exact (operandNamesDefPath_iff _ _).2 hFunc
    · rw [hKind]
      exact (operandNamesDefPath_iff _ _).2 hFunc

/-- The body checker decides `BodyCallsDefPath`. -/
theorem bodyCallsDefPath_iff (targetDefPath : DefPath) (body : CapturedMir) :
    bodyCallsDefPath targetDefPath body = true ↔ BodyCallsDefPath targetDefPath body := by
  unfold bodyCallsDefPath BodyCallsDefPath
  rw [List.any_eq_true]
  exact ⟨fun ⟨bb, hMem, h⟩ => ⟨bb, hMem, (terminatorCallsDefPath_iff _ _).1 h⟩,
    fun ⟨bb, hMem, h⟩ => ⟨bb, hMem, (terminatorCallsDefPath_iff _ _).2 h⟩⟩

/--
Capture-level call-boundary guard of `callerBody` for the contracted callee
`targetDefPath`, with linked callee table `callees`:

* the call site survives in the captured MIR (`BodyCallsDefPath`), so a
  pre-capture inlining pass did not erase it, and
* the callee table cannot resolve the call (no body with that path, and no
  trait implementation for it on the caller or on a linked body).

Reference (`compiler/rustc_middle/src/mir/syntax.rs` at commit
`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`):
<https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/mir/syntax.rs#L1192-L1203>

> "Block ends with the call of a function."
-/
structure CallBoundaryPreserved (callerBody : CapturedMir) (callees : List CapturedMir)
    (targetDefPath : DefPath) : Prop where
  /-- The captured caller still contains a direct call to the target. -/
  callSite : BodyCallsDefPath targetDefPath callerBody
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation of the caller or of a linked body dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Checker for `CallBoundaryPreserved`. -/
def callBoundaryPreserved (callerBody : CapturedMir) (callees : List CapturedMir)
    (targetDefPath : DefPath) : Bool :=
  bodyCallsDefPath targetDefPath callerBody &&
    ((findCallee? callees targetDefPath).isNone &&
      !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
        targetDefPath)

/-- The checker decides `CallBoundaryPreserved`. -/
theorem callBoundaryPreserved_iff (callerBody : CapturedMir) (callees : List CapturedMir)
    (targetDefPath : DefPath) :
    callBoundaryPreserved callerBody callees targetDefPath = true ↔
      CallBoundaryPreserved callerBody callees targetDefPath := by
  unfold callBoundaryPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨(bodyCallsDefPath_iff _ _).1 h₁, h₂, h₃⟩,
    fun h => ⟨(bodyCallsDefPath_iff _ _).2 h.callSite, h.notLinked, h.noTraitImpl⟩⟩

/--
Capture-level call-boundary guard for transitive helpers linked into `callees`:
1. every path in `expectedCallers` is actually present in `callees` (avoiding
   vacuity when a helper is missing from `callees`),
2. every linked body in `callees` whose path is in `expectedCallers` still
   contains a direct syntactic call to `targetDefPath`,
3. no linked body in `callees` has path `targetDefPath`, and
4. no trait implementation on `callerBody` or any linked body dispatches
   `targetDefPath`.
-/
structure CalleesCallBoundaryPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallers : List DefPath)
    (targetDefPath : DefPath) : Prop where
  /-- Every expected transitive helper is present in `callees`. -/
  expectedPresent :
    ∀ callerPath, callerPath ∈ expectedCallers →
      ∃ body, body ∈ callees ∧ body.defPath = callerPath
  /-- Every linked body matching an expected helper retains a direct call site. -/
  callerSites :
    ∀ body, body ∈ callees → body.defPath ∈ expectedCallers →
      BodyCallsDefPath targetDefPath body
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation on `callerBody` or `callees` dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Checker for `CalleesCallBoundaryPreserved`. -/
def calleesCallBoundaryPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallers : List DefPath)
    (targetDefPath : DefPath) : Bool :=
  expectedCallers.all (fun callerPath =>
      callees.any (fun body => stringEq body.defPath callerPath)) &&
    (callees.all (fun body =>
        !expectedCallers.any (fun caller => stringEq body.defPath caller) ||
          bodyCallsDefPath targetDefPath body) &&
      ((findCallee? callees targetDefPath).isNone &&
        !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
          targetDefPath))

/-- The checker decides `CalleesCallBoundaryPreserved`. -/
theorem calleesCallBoundaryPreserved_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallers : List DefPath)
    (targetDefPath : DefPath) :
    calleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath = true ↔
      CalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath := by
  unfold calleesCallBoundaryPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hPres, hSites, hNotLinked, hNoTrait⟩
    refine ⟨?_, ?_, hNotLinked, hNoTrait⟩
    · intro callerPath hMem
      obtain ⟨body, hBodyMem, hEq⟩ := hPres callerPath hMem
      exact ⟨body, hBodyMem, (stringEq_eq_true_iff _ _).1 hEq⟩
    · intro body hMem hCaller
      have hBody := hSites body hMem
      rw [Bool.or_eq_true] at hBody
      rcases hBody with hNot | hCalls
      · have hAny : expectedCallers.any (fun caller => stringEq body.defPath caller) = true :=
          List.any_eq_true.2 ⟨body.defPath, hCaller, (stringEq_eq_true_iff _ _).2 rfl⟩
        rw [hAny] at hNot
        nomatch hNot
      · exact (bodyCallsDefPath_iff _ _).1 hCalls
  · intro h
    refine ⟨?_, ?_, h.notLinked, h.noTraitImpl⟩
    · intro callerPath hMem
      obtain ⟨body, hBodyMem, hEq⟩ := h.expectedPresent callerPath hMem
      exact ⟨body, hBodyMem, (stringEq_eq_true_iff _ _).2 hEq⟩
    · intro body hMem
      rw [Bool.or_eq_true]
      cases hAny : expectedCallers.any (fun caller => stringEq body.defPath caller) with
      | false => exact Or.inl rfl
      | true =>
        obtain ⟨caller, hCallerMem, hEq⟩ := List.any_eq_true.1 hAny
        have hPath : body.defPath = caller := (stringEq_eq_true_iff _ _).1 hEq
        exact Or.inr ((bodyCallsDefPath_iff _ _).2 (h.callerSites body hMem (hPath ▸ hCallerMem)))

/--
Non-vacuity: omitting an expected helper from `callees` refutes
`CalleesCallBoundaryPreserved`.
-/
theorem not_calleesCallBoundaryPreserved_of_missing_caller {callerBody : CapturedMir}
    {callees : List CapturedMir} {expectedCallers : List DefPath}
    {targetDefPath callerPath : DefPath}
    (hMem : callerPath ∈ expectedCallers)
    (hMissing : ∀ body, body ∈ callees → body.defPath ≠ callerPath) :
    ¬ CalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath := by
  intro h
  obtain ⟨body, hBodyMem, hEq⟩ := h.expectedPresent callerPath hMem
  exact hMissing body hBodyMem hEq

/-- Soundness: linking `targetDefPath` into `callees` refutes `CalleesCallBoundaryPreserved`. -/
theorem not_calleesCallBoundaryPreserved_of_linked_target {callerBody : CapturedMir}
    {callees : List CapturedMir} {expectedCallers : List DefPath}
    {targetDefPath : DefPath} {targetBody : CapturedMir}
    (hLinked : findCallee? callees targetDefPath = .some targetBody) :
    ¬ CalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath := by
  intro h
  rw [h.notLinked] at hLinked
  nomatch hLinked

/-! ### Soundness of the syntactic layer -/

/--
A syntactic call site resolves at run time to the direct target it names: the
operand of a terminator accepted by `TerminatorCallsDefPath` is resolved by
`resolveCallTarget` to `targetDefPath` without evaluating anything.
-/
theorem resolveCallTarget_of_extractCalleeDefPath (s : MachineState) (func : Operand)
    (targetDefPath : DefPath) (argCount : Nat) (bodyLocalDecls : List LocalDecl)
    (bodyLayouts : LayoutTable)
    (hFunc : extractCalleeDefPath? func = .some targetDefPath) :
    resolveCallTarget s func argCount bodyLocalDecls bodyLayouts =
      .ok
        { defPath := targetDefPath, typeArgs := extractCalleeTypeArgs func,
          fnSig := .none, isIndirect := false, constArgs := extractCalleeConstArgs func }
        s.frame.locals := by
  simp only [resolveCallTarget, hFunc]

/--
The two layers together: at a syntactic call site of `targetDefPath`, under the
runtime guard, `evalTerminator` emits the `MirCallE` request for
`targetDefPath`. The target must not be an intrinsic that `evalTerminator`
models inline.
-/
theorem evalTerminator_extCall_of_call_site {s : MachineState} {term : Terminator}
    {currentBody : Option CapturedMir} {func : Operand} {argOps : List Operand}
    {destination : Place} {targetBb : BasicBlockIdx} {unwind : UnwindAction}
    {targetDefPath : DefPath} {locals' : List LocalSlot} {argVals : List Value}
    (hKind : term.kind = .call func argOps destination (.some targetBb) unwind)
    (hFunc : extractCalleeDefPath? func = .some targetDefPath)
    (hArgs :
      evalOperands s.frame.locals argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hExcl : CalleeTableExcludes s.memory targetDefPath)
    (hNotExactDiv : stringEq targetDefPath "core::intrinsics::exact_div" = false)
    (hNotIntrinsic : classifyRustIntrinsic? targetDefPath = .none) :
    evalTerminator s term currentBody =
      MirStepNode.extCall
        { defPath := targetDefPath, typeArgs := extractCalleeTypeArgs func,
          args := argVals, memory := s.memory }
        (resumeExternalCall s locals' destination targetBb unwind) :=
  evalTerminator_call_extCall_of_calleeTableExcludes
    (target :=
      { defPath := targetDefPath, typeArgs := extractCalleeTypeArgs func,
        fnSig := .none, isIndirect := false, constArgs := extractCalleeConstArgs func })
    hKind (resolveCallTarget_of_extractCalleeDefPath s func targetDefPath _ _ _ hFunc)
    hArgs hExcl hNotExactDiv (Or.inr hNotIntrinsic)

/-- Two-layer bridge for a syntactic diverging call site (`target = .none`). -/
theorem evalTerminator_divergingCall_extCall_of_call_site {s : MachineState}
    {term : Terminator} {currentBody : Option CapturedMir} {func : Operand}
    {argOps : List Operand} {destination : Place} {unwind : UnwindAction}
    {targetDefPath : DefPath} {locals' : List LocalSlot} {argVals : List Value}
    (hKind : term.kind = .call func argOps destination .none unwind)
    (hFunc : extractCalleeDefPath? func = .some targetDefPath)
    (hArgs :
      evalOperands s.frame.locals argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hExcl : CalleeTableExcludes s.memory targetDefPath)
    (hNotUnreach : isUnreachableCallTarget targetDefPath = false)
    (hNotAbort : isAbortingPanicDefPath targetDefPath = false)
    (hNotUnwind : isUnwindingPanicDefPath targetDefPath = false) :
    evalTerminator s term currentBody =
      MirStepNode.extCall
        { defPath := targetDefPath, typeArgs := extractCalleeTypeArgs func,
          args := argVals, memory := s.memory }
        (resumeExternalDivergingCall s locals' unwind) :=
  evalTerminator_divergingCall_extCall_of_calleeTableExcludes
    (target :=
      { defPath := targetDefPath, typeArgs := extractCalleeTypeArgs func,
        fnSig := .none, isIndirect := false, constArgs := extractCalleeConstArgs func })
    hKind (resolveCallTarget_of_extractCalleeDefPath s func targetDefPath _ _ _ hFunc)
    hArgs hExcl (Or.inr ⟨hNotUnreach, hNotAbort, hNotUnwind⟩)

/-- Two-layer bridge for a syntactic tail-call site (`TerminatorKind.tailCall`). -/
theorem evalTerminator_tailCall_extCall_of_call_site {s : MachineState}
    {term : Terminator} {currentBody : Option CapturedMir} {func : Operand}
    {argOps : List Operand} {targetDefPath : DefPath} {locals' : List LocalSlot}
    {argVals : List Value}
    (hKind : term.kind = .tailCall func argOps)
    (hFunc : extractCalleeDefPath? func = .some targetDefPath)
    (hArgs :
      evalOperands s.frame.locals argOps s.memory.borrows s.memory.globals
        (activeBodyLayouts currentBody) s.memory.callerLocals
        (callStack := s.memory.callStack) = .ok argVals locals')
    (hNoConflict :
      hasFrameDeallocProtectorConflict s.memory.borrows s.memory.activeProtectors
        (Trusted.Sequence.length s.memory.callStack)
        (Trusted.Sequence.length s.frame.locals) = false)
    (hExcl : CalleeTableExcludes s.memory targetDefPath) :
    evalTerminator s term currentBody =
      MirStepNode.extCall
        { defPath := targetDefPath, typeArgs := extractCalleeTypeArgs func,
          args := argVals,
          memory :=
            { s.memory with
              borrows :=
                disableFrameBorrows s.memory.borrows
                  (Trusted.Sequence.length s.memory.callStack)
                  (Trusted.Sequence.length s.frame.locals) } }
        resumeExternalTailCall :=
  evalTerminator_tailCall_extCall_of_calleeTableExcludes
    (target :=
      { defPath := targetDefPath, typeArgs := extractCalleeTypeArgs func,
        fnSig := .none, isIndirect := false, constArgs := extractCalleeConstArgs func })
    hKind (resolveCallTarget_of_extractCalleeDefPath s func targetDefPath _ _ _ hFunc)
    hArgs hNoConflict hExcl

/--
The capture-level guard establishes the runtime guard in the initial memory of
`callerBody` linked with `callees`.
-/
theorem CallBoundaryPreserved.calleeTableExcludes_init {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath}
    (h : CallBoundaryPreserved callerBody callees targetDefPath) (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath := by
  cases callees with
  | nil =>
    exact calleeTableExcludes_of_callees_nil rfl
  | cons c cs =>
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

/--
When `callees` is nonempty, `initMachineStateWithMemoryAndCallees` replaces
`mem.callees` and `mem.traitImpls`, so `CallBoundaryPreserved` establishes the
runtime guard for any initial memory `mem`. When `callees = []`,
`initMachineStateWithMemoryAndCallees` keeps `mem` untouched and the caller
must establish `CalleeTableExcludes mem targetDefPath` directly.
-/
theorem CallBoundaryPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir} {targetDefPath : DefPath}
    (h : CallBoundaryPreserved callerBody callees targetDefPath)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes
      (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact False.elim (hNe rfl)
  | cons c cs =>
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

/--
The transitive helper boundary guard establishes the runtime guard in the
initial memory of `callerBody` linked with `callees`.
-/
theorem CalleesCallBoundaryPreserved.calleeTableExcludes_init {callerBody : CapturedMir}
    {callees : List CapturedMir} {expectedCallers : List DefPath}
    {targetDefPath : DefPath}
    (h : CalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath)
    (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath := by
  cases callees with
  | nil =>
    exact calleeTableExcludes_of_callees_nil rfl
  | cons c cs =>
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

theorem CalleesCallBoundaryPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallers : List DefPath} {targetDefPath : DefPath}
    (h : CalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes
      (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact False.elim (hNe rfl)
  | cons c cs =>
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

/-! ### Scope limits of the syntactic layer -/

/--
The checker sees only constant function-item operands. A call through a `copy`
operand (a function pointer, or a zero-sized function-item local) is never
reported, whatever it resolves to at run time.
-/
theorem not_terminatorCallsDefPath_of_copy (targetDefPath : DefPath) (place : Place)
    (args : List Operand) (destination : Place) (target : Option BasicBlockIdx)
    (unwind : UnwindAction) (span : String) :
    terminatorCallsDefPath targetDefPath
      { kind := .call (.copy place) args destination target unwind, span := span } =
      false :=
  rfl

/-- A call through a `move` operand is never reported either. -/
theorem not_terminatorCallsDefPath_of_move (targetDefPath : DefPath) (place : Place)
    (args : List Operand) (destination : Place) (target : Option BasicBlockIdx)
    (unwind : UnwindAction) (span : String) :
    terminatorCallsDefPath targetDefPath
      { kind := .call (.move place) args destination target unwind, span := span } =
      false :=
  rfl

/-- A tail call through a `copy` or `move` operand is never reported. -/
theorem not_terminatorCallsDefPath_of_indirect_tailCall (targetDefPath : DefPath)
    (place : Place) (args : List Operand) (span : String) :
    terminatorCallsDefPath targetDefPath
        { kind := .tailCall (.copy place) args, span := span } = false ∧
      terminatorCallsDefPath targetDefPath
        { kind := .tailCall (.move place) args, span := span } = false :=
  ⟨rfl, rfl⟩

/--
The checker is purely syntactic: a block that calls `targetDefPath` satisfies it
wherever the block sits, so an unreachable decoy block appended to a body from
which the real call was inlined away is accepted.
-/
theorem bodyCallsDefPath_append_block (targetDefPath : DefPath) (body : CapturedMir)
    (decoy : BasicBlockData)
    (hDecoy : terminatorCallsDefPath targetDefPath decoy.terminator = true) :
    bodyCallsDefPath targetDefPath
      { body with basicBlocks := body.basicBlocks ++ [decoy] } = true := by
  unfold bodyCallsDefPath
  rw [List.any_eq_true]
  exact ⟨decoy, List.mem_append_right _ (List.mem_singleton.2 rfl), hDecoy⟩

/-- A body without basic blocks calls nothing. -/
theorem not_bodyCallsDefPath_of_no_blocks (targetDefPath : DefPath) (body : CapturedMir)
    (hNil : body.basicBlocks = .nil) : bodyCallsDefPath targetDefPath body = false := by
  unfold bodyCallsDefPath
  rw [hNil]
  rfl

/-! ### Call-site counts -/

/-- Number of basic blocks of `body` that end in a direct call to `targetDefPath`. -/
def bodyCallSiteCount (targetDefPath : DefPath) (body : CapturedMir) : Nat :=
  body.basicBlocks.countP (fun bb => terminatorCallsDefPath targetDefPath bb.terminator)

/-- A body calls the target exactly when it has at least one direct call site. -/
theorem bodyCallsDefPath_iff_bodyCallSiteCount_pos (targetDefPath : DefPath)
    (body : CapturedMir) :
    bodyCallsDefPath targetDefPath body = true ↔
      0 < bodyCallSiteCount targetDefPath body := by
  unfold bodyCallsDefPath bodyCallSiteCount
  rw [List.any_eq_true, List.countP_pos_iff]

/--
Capture-level call-boundary guard with a call-site count.
`CallBoundaryPreserved` asks for one surviving direct call, so a caller with
several calls to the target still satisfies it after all but one of them were
inlined before capture. This guard pins the number of direct call sites to
`expectedSites`, the number recorded for the caller before optimization.

The count is syntactic, as `BodyCallsDefPath` is: it does not distinguish a
reachable call from an unreachable decoy block.
-/
structure CallSitesPreserved (callerBody : CapturedMir) (callees : List CapturedMir)
    (targetDefPath : DefPath) (expectedSites : Nat) : Prop where
  /-- The captured caller has exactly `expectedSites` direct calls to the target. -/
  siteCount : bodyCallSiteCount targetDefPath callerBody = expectedSites
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation of the caller or of a linked body dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Checker for `CallSitesPreserved`. -/
def callSitesPreserved (callerBody : CapturedMir) (callees : List CapturedMir)
    (targetDefPath : DefPath) (expectedSites : Nat) : Bool :=
  Nat.beq (bodyCallSiteCount targetDefPath callerBody) expectedSites &&
    ((findCallee? callees targetDefPath).isNone &&
      !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
        targetDefPath)

/-- The checker decides `CallSitesPreserved`. -/
theorem callSitesPreserved_iff (callerBody : CapturedMir) (callees : List CapturedMir)
    (targetDefPath : DefPath) (expectedSites : Nat) :
    callSitesPreserved callerBody callees targetDefPath expectedSites = true ↔
      CallSitesPreserved callerBody callees targetDefPath expectedSites := by
  unfold callSitesPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨Nat.eq_of_beq_eq_true h₁, h₂, h₃⟩,
    fun h => ⟨h.siteCount ▸ Nat.beq_refl _, h.notLinked, h.noTraitImpl⟩⟩

/-- With at least one expected site, the counted guard implies `CallBoundaryPreserved`. -/
theorem CallSitesPreserved.toCallBoundaryPreserved {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath} {expectedSites : Nat}
    (h : CallSitesPreserved callerBody callees targetDefPath expectedSites)
    (hPos : 0 < expectedSites) :
    CallBoundaryPreserved callerBody callees targetDefPath :=
  ⟨(bodyCallsDefPath_iff _ _).1
      ((bodyCallsDefPath_iff_bodyCallSiteCount_pos _ _).2 (h.siteCount ▸ hPos)),
    h.notLinked, h.noTraitImpl⟩

/-- The counted guard rejects a caller whose number of direct call sites changed. -/
theorem not_callSitesPreserved_of_count_ne {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath} {expectedSites : Nat}
    (hNe : bodyCallSiteCount targetDefPath callerBody ≠ expectedSites) :
    ¬ CallSitesPreserved callerBody callees targetDefPath expectedSites :=
  fun h => hNe h.siteCount

/--
Scope limit of `CallBoundaryPreserved`: it holds for every positive number of
surviving call sites, so it cannot tell a caller with all `n + 1` sites from one
in which `n` of them were inlined.
-/
theorem callBoundaryPreserved_iff_exists_callSitesPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (targetDefPath : DefPath) :
    CallBoundaryPreserved callerBody callees targetDefPath ↔
      ∃ n, 0 < n ∧ CallSitesPreserved callerBody callees targetDefPath n :=
  ⟨fun h =>
      ⟨bodyCallSiteCount targetDefPath callerBody,
        (bodyCallsDefPath_iff_bodyCallSiteCount_pos _ _).1
          ((bodyCallsDefPath_iff _ _).2 h.callSite),
        rfl, h.notLinked, h.noTraitImpl⟩,
    fun ⟨_, hPos, h⟩ => h.toCallBoundaryPreserved hPos⟩

/--
The counted guard implies the runtime guard on the initial stateless machine
state, even when `expectedSites = 0`.
-/
theorem CallSitesPreserved.calleeTableExcludes_init {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath} {expectedSites : Nat}
    (h : CallSitesPreserved callerBody callees targetDefPath expectedSites) (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact calleeTableExcludes_of_callees_nil rfl
  | cons c cs => exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

/--
The counted guard implies the runtime guard on the initial stateful machine
state whenever `callees` is non-empty, even when `expectedSites = 0`.
-/
theorem CallSitesPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir} {targetDefPath : DefPath}
    {expectedSites : Nat}
    (h : CallSitesPreserved callerBody callees targetDefPath expectedSites)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact False.elim (hNe rfl)
  | cons c cs =>
    change CalleeTableExcludes
      { mem with callees := c :: cs, traitImpls := callerBody.traitImpls } targetDefPath
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

/--
Counted capture-level call-boundary guard for transitive helpers linked into
`callees`: pins the exact direct call-site count for every `(callerPath, count)`
pair in `expectedCallerCounts`, requires every expected helper to be present in
`callees`, and excludes `targetDefPath` from both `callees` and `traitImpls`.
-/
structure CalleesCallSitesPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallerCounts : List (DefPath × Nat))
    (targetDefPath : DefPath) : Prop where
  /-- Every `(callerPath, _)` expected helper is present in `callees`. -/
  expectedPresent :
    ∀ p, p ∈ expectedCallerCounts → ∃ body, body ∈ callees ∧ body.defPath = p.1
  /-- Every linked body matching an expected `(callerPath, expectedSites)` has exact count. -/
  callerSiteCounts :
    ∀ body p, body ∈ callees → p ∈ expectedCallerCounts → body.defPath = p.1 →
      bodyCallSiteCount targetDefPath body = p.2
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation on `callerBody` or `callees` dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Checker for `CalleesCallSitesPreserved`. -/
def calleesCallSitesPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallerCounts : List (DefPath × Nat))
    (targetDefPath : DefPath) : Bool :=
  expectedCallerCounts.all (fun p =>
      callees.any (fun body => stringEq body.defPath p.1)) &&
    (callees.all (fun body =>
        expectedCallerCounts.all (fun p =>
          !stringEq body.defPath p.1 ||
            Nat.beq (bodyCallSiteCount targetDefPath body) p.2)) &&
      ((findCallee? callees targetDefPath).isNone &&
        !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
          targetDefPath))

/-- The checker decides `CalleesCallSitesPreserved`. -/
theorem calleesCallSitesPreserved_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallerCounts : List (DefPath × Nat))
    (targetDefPath : DefPath) :
    calleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath = true ↔
      CalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath := by
  unfold calleesCallSitesPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hPres, hCounts, hNotLinked, hNoTrait⟩
    refine ⟨?_, ?_, hNotLinked, hNoTrait⟩
    · intro p hp
      obtain ⟨body, hMem, hEq⟩ := hPres p hp
      exact ⟨body, hMem, (stringEq_eq_true_iff _ _).1 hEq⟩
    · intro body p hBodyMem hp hEq
      have hOr := hCounts body hBodyMem p hp
      rw [Bool.or_eq_true] at hOr
      rcases hOr with hNot | hBeq
      · have hStr : stringEq body.defPath p.1 = true := (stringEq_eq_true_iff _ _).2 hEq
        rw [hStr] at hNot
        nomatch hNot
      · exact Nat.eq_of_beq_eq_true hBeq
  · intro h
    refine ⟨?_, ?_, h.notLinked, h.noTraitImpl⟩
    · intro p hp
      obtain ⟨body, hMem, hEq⟩ := h.expectedPresent p hp
      exact ⟨body, hMem, (stringEq_eq_true_iff _ _).2 hEq⟩
    · intro body hBodyMem p hp
      rw [Bool.or_eq_true]
      cases hStr : stringEq body.defPath p.1 with
      | false => exact Or.inl rfl
      | true =>
        have hEq := (stringEq_eq_true_iff _ _).1 hStr
        exact Or.inr (h.callerSiteCounts body p hBodyMem hp hEq ▸ Nat.beq_refl _)

/--
When every expected helper count is positive, `CalleesCallSitesPreserved`
implies `CalleesCallBoundaryPreserved`.
-/
theorem CalleesCallSitesPreserved.toCalleesCallBoundaryPreserved {callerBody : CapturedMir}
    {callees : List CapturedMir} {expectedCallerCounts : List (DefPath × Nat)}
    {targetDefPath : DefPath}
    (h : CalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath)
    (hPos : ∀ p, p ∈ expectedCallerCounts → 0 < p.2) :
    CalleesCallBoundaryPreserved callerBody callees (expectedCallerCounts.map Prod.fst)
      targetDefPath := by
  refine ⟨?_, ?_, h.notLinked, h.noTraitImpl⟩
  · intro callerPath hMem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hMem
    exact h.expectedPresent p hp
  · intro body hBodyMem hCaller
    obtain ⟨p, hp, hEq⟩ := List.mem_map.1 hCaller
    have hCount := h.callerSiteCounts body p hBodyMem hp hEq.symm
    exact (bodyCallsDefPath_iff _ _).1
      ((bodyCallsDefPath_iff_bodyCallSiteCount_pos _ _).2 (hCount ▸ hPos p hp))

theorem CalleesCallSitesPreserved.calleeTableExcludes_init {callerBody : CapturedMir}
    {callees : List CapturedMir} {expectedCallerCounts : List (DefPath × Nat)}
    {targetDefPath : DefPath}
    (h : CalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath)
    (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact calleeTableExcludes_of_callees_nil rfl
  | cons c cs => exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

theorem CalleesCallSitesPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallerCounts : List (DefPath × Nat)} {targetDefPath : DefPath}
    (h : CalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact False.elim (hNe rfl)
  | cons c cs =>
    change CalleeTableExcludes
      { mem with callees := c :: cs, traitImpls := callerBody.traitImpls } targetDefPath
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

theorem not_calleesCallSitesPreserved_of_count_ne {callerBody : CapturedMir}
    {callees : List CapturedMir} {expectedCallerCounts : List (DefPath × Nat)}
    {targetDefPath : DefPath} {body : CapturedMir} {p : DefPath × Nat}
    (hBodyMem : body ∈ callees) (hp : p ∈ expectedCallerCounts) (hPath : body.defPath = p.1)
    (hNe : bodyCallSiteCount targetDefPath body ≠ p.2) :
    ¬ CalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath :=
  fun h => hNe (h.callerSiteCounts body p hBodyMem hp hPath)

/-! ### CFG-reachable call-site guards -/

/-- Basic-block successor introduced by an `UnwindAction`, if any. -/
def unwindSuccessors : UnwindAction → List BasicBlockIdx
  | .cleanup bb => [bb]
  | _ => []

/-- Static CFG successor block indices of a MIR `Terminator`. -/
def terminatorSuccessors (term : Terminator) : List BasicBlockIdx :=
  match term.kind with
  | .goto bb => [bb]
  | .switchInt _ targets => targets.otherwise :: targets.branches.map Prod.snd
  | .unwindResume | .unwindTerminate | .return_ | .unreachable | .tailCall _ _ => []
  | .drop _ target unwind => target :: unwindSuccessors unwind
  | .call _ _ _ (.some target) unwind => target :: unwindSuccessors unwind
  | .call _ _ _ .none unwind => unwindSuccessors unwind
  | .assert _ _ target unwind => target :: unwindSuccessors unwind
  | .inlineAsm _ targets unwind => targets ++ unwindSuccessors unwind

/-- In-bounds CFG successors of basic block `bb` in `body`. -/
def blockSuccessors (body : CapturedMir) (bb : BasicBlockIdx) : List BasicBlockIdx :=
  match Trusted.Sequence.get? body.basicBlocks bb with
  | .none => []
  | .some block =>
    (terminatorSuccessors block.terminator).filter (fun next =>
      Nat.blt next body.basicBlocks.length)

/-- Inductive CFG reachability of basic block index `bb` from the entry block `0`. -/
inductive ReachableBlock (body : CapturedMir) : BasicBlockIdx → Prop where
  /-- The entry block `0` is reachable whenever `body.basicBlocks` is non-empty. -/
  | entry : 0 < body.basicBlocks.length → ReachableBlock body 0
  /-- Any in-bounds static CFG successor of a reachable block is reachable. -/
  | step {u v : BasicBlockIdx} :
      ReachableBlock body u → v ∈ blockSuccessors body u → ReachableBlock body v

private def addUniqueNat (xs : List Nat) (x : Nat) : List Nat :=
  if xs.any (Nat.beq x) then xs else x :: xs

private def unionUniqueNat (xs ys : List Nat) : List Nat :=
  ys.foldl addUniqueNat xs

private def reachableStep (body : CapturedMir) (visited : List BasicBlockIdx) :
    List BasicBlockIdx :=
  visited.foldl (fun acc bb => unionUniqueNat acc (blockSuccessors body bb)) visited

private def reachableBlocksAux (body : CapturedMir) :
    Nat → List BasicBlockIdx → List BasicBlockIdx
  | 0, visited => visited
  | n + 1, visited =>
    let next := reachableStep body visited
    if Nat.beq next.length visited.length then visited else reachableBlocksAux body n next

/-- Computable list of basic block indices CFG-reachable from block `0`. -/
def reachableBlocks (body : CapturedMir) : List BasicBlockIdx :=
  match body.basicBlocks with
  | [] => []
  | _ :: _ => reachableBlocksAux body body.basicBlocks.length [0]

private theorem mem_addUniqueNat_iff (xs : List Nat) (x y : Nat) :
    y ∈ addUniqueNat xs x ↔ y = x ∨ y ∈ xs := by
  unfold addUniqueNat
  cases hAny : xs.any (Nat.beq x) with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨z, hz, hBeq⟩ := List.any_eq_true.1 hAny
    have hx : x = z := Nat.eq_of_beq_eq_true hBeq
    exact ⟨Or.inr, fun h => h.elim (fun hy => hy ▸ hx ▸ hz) id⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]

private theorem addUniqueNat_nodup {xs : List Nat} (hNd : xs.Nodup) (x : Nat) :
    (addUniqueNat xs x).Nodup := by
  unfold addUniqueNat
  cases hAny : xs.any (Nat.beq x) with
  | true => simp only [↓reduceIte]; exact hNd
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
    refine ⟨fun hx => ?_, hNd⟩
    have hT : xs.any (Nat.beq x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
    rw [hT] at hAny
    nomatch hAny

private theorem addUniqueNat_length_ge (xs : List Nat) (x : Nat) :
    xs.length ≤ (addUniqueNat xs x).length := by
  unfold addUniqueNat
  cases xs.any (Nat.beq x) <;> simp

private theorem mem_unionUniqueNat_iff :
    ∀ (ys xs : List Nat) (z : Nat), z ∈ unionUniqueNat xs ys ↔ z ∈ xs ∨ z ∈ ys
  | [], xs, z => by simp [unionUniqueNat]
  | y :: ys, xs, z => by
    unfold unionUniqueNat
    simp only [List.foldl_cons]
    rw [show ys.foldl addUniqueNat (addUniqueNat xs y) =
      unionUniqueNat (addUniqueNat xs y) ys from rfl]
    rw [mem_unionUniqueNat_iff ys (addUniqueNat xs y) z, mem_addUniqueNat_iff, List.mem_cons]
    constructor
    · rintro ((rfl | hxs) | hys)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hxs
      · exact Or.inr (Or.inr hys)
    · rintro (hxs | (rfl | hys))
      · exact Or.inl (Or.inr hxs)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hys

private theorem unionUniqueNat_nodup :
    ∀ (ys xs : List Nat), xs.Nodup → (unionUniqueNat xs ys).Nodup
  | [], _, h => h
  | y :: ys, xs, h => unionUniqueNat_nodup ys (addUniqueNat xs y) (addUniqueNat_nodup h y)

private theorem unionUniqueNat_length_ge :
    ∀ (ys xs : List Nat), xs.length ≤ (unionUniqueNat xs ys).length
  | [], _ => Nat.le_refl _
  | y :: ys, xs =>
    Nat.le_trans (addUniqueNat_length_ge xs y) (unionUniqueNat_length_ge ys (addUniqueNat xs y))

private theorem mem_reachableStep_fold (body : CapturedMir) :
    ∀ (work acc : List BasicBlockIdx) (z : BasicBlockIdx),
      z ∈ work.foldl (fun a bb => unionUniqueNat a (blockSuccessors body bb)) acc ↔
        z ∈ acc ∨ ∃ u, u ∈ work ∧ z ∈ blockSuccessors body u
  | [], acc, z => by simp
  | w :: ws, acc, z => by
    simp only [List.foldl_cons]
    rw [mem_reachableStep_fold body ws (unionUniqueNat acc (blockSuccessors body w)) z,
      mem_unionUniqueNat_iff]
    constructor
    · rintro ((hz | hSucc) | ⟨u, hu, hSucc⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨w, List.mem_cons_self, hSucc⟩
      · exact Or.inr ⟨u, List.mem_cons_of_mem w hu, hSucc⟩
    · rintro (hz | ⟨u, hu, hSucc⟩)
      · exact Or.inl (Or.inl hz)
      · rcases List.mem_cons.1 hu with rfl | hu'
        · exact Or.inl (Or.inr hSucc)
        · exact Or.inr ⟨u, hu', hSucc⟩

private theorem reachableStep_fold_nodup (body : CapturedMir) :
    ∀ (work acc : List BasicBlockIdx),
      acc.Nodup → (work.foldl (fun a bb => unionUniqueNat a (blockSuccessors body bb)) acc).Nodup
  | [], _, h => h
  | _ :: ws, acc, h =>
    reachableStep_fold_nodup body ws _ (unionUniqueNat_nodup _ acc h)

private theorem reachableStep_fold_length_ge (body : CapturedMir) :
    ∀ (work acc : List BasicBlockIdx),
      acc.length ≤ (work.foldl (fun a bb => unionUniqueNat a (blockSuccessors body bb)) acc).length
  | [], _ => Nat.le_refl _
  | _ :: ws, acc =>
    Nat.le_trans (unionUniqueNat_length_ge _ acc) (reachableStep_fold_length_ge body ws _)

private theorem mem_reachableStep_iff (body : CapturedMir) (visited : List BasicBlockIdx)
    (z : BasicBlockIdx) :
    z ∈ reachableStep body visited ↔
      z ∈ visited ∨ ∃ u, u ∈ visited ∧ z ∈ blockSuccessors body u :=
  mem_reachableStep_fold body visited visited z

private theorem blockSuccessors_lt (body : CapturedMir) {u v : BasicBlockIdx}
    (h : v ∈ blockSuccessors body u) : v < body.basicBlocks.length := by
  unfold blockSuccessors at h
  cases hG : Trusted.Sequence.get? body.basicBlocks u with
  | none => rw [hG] at h; nomatch h
  | some block =>
    rw [hG] at h
    have hF := (List.mem_filter.1 h).2
    unfold Nat.blt at hF
    exact Nat.le_of_ble_eq_true hF

private theorem nodup_length_le_of_lt :
    ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x, x ∈ l → x < N) → l.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hLt => False.elim (Nat.not_lt_zero x (hLt x List.mem_cons_self))
  | N + 1, l, hNd, hLt => by
    by_cases hMem : N ∈ l
    · have hEraseNd : (l.erase N).Nodup := hNd.erase N
      have hEraseLt : ∀ x, x ∈ l.erase N → x < N := by
        intro x hx
        have hSub : x ∈ l := List.mem_of_mem_erase hx
        have hNe : x ≠ N := fun hEq => by
          subst hEq
          exact (List.Nodup.not_mem_erase hNd) hx
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hLt x hSub)) hNe
      have hIH := nodup_length_le_of_lt N (l.erase N) hEraseNd hEraseLt
      have hLen : (l.erase N).length + 1 = l.length := by
        rw [List.length_erase_of_mem hMem]
        exact Nat.sub_add_cancel (List.length_pos_of_mem hMem)
      omega
    · have hLtN : ∀ x, x ∈ l → x < N := fun x hx =>
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hLt x hx)) (fun hEq => hMem (hEq ▸ hx))
      exact Nat.le_trans (nodup_length_le_of_lt N l hNd hLtN) (Nat.le_succ N)

private theorem list_subset_eq_length_mem :
    ∀ (xs ys : List Nat), xs.Nodup → ys.Nodup →
      (∀ x, x ∈ xs → x ∈ ys) → ys.length ≤ xs.length → ∀ y, y ∈ ys → y ∈ xs := by
  intro xs ys hNdX hNdY hSub hLen y hy
  by_cases hIn : y ∈ xs
  · exact hIn
  · exfalso
    have hSub' : ∀ x, x ∈ xs → x ∈ ys.erase y := fun x hx =>
      (List.mem_erase_of_ne (fun hEq => by subst hEq; exact hIn hx)).2 (hSub x hx)
    have hLe : xs.length ≤ (ys.erase y).length := by
      have hCard : ∀ (a b : List Nat), a.Nodup → (∀ x, x ∈ a → x ∈ b) → a.length ≤ b.length := by
        intro a
        induction a with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons hd tl ih =>
          intro b hNdA hSubA
          have ⟨hNotTl, hNdTl⟩ := List.nodup_cons.1 hNdA
          have hHdB : hd ∈ b := hSubA hd List.mem_cons_self
          have hTlSub : ∀ x, x ∈ tl → x ∈ b.erase hd := fun x hx =>
            (List.mem_erase_of_ne (fun hEq => by subst hEq; exact hNotTl hx)).2
              (hSubA x (List.mem_cons_of_mem hd hx))
          have hTlLe := ih (b.erase hd) hNdTl hTlSub
          have hBLen : (b.erase hd).length + 1 = b.length := by
            rw [List.length_erase_of_mem hHdB]
            exact Nat.sub_add_cancel (List.length_pos_of_mem hHdB)
          simp only [List.length_cons]
          omega
      exact hCard xs (ys.erase y) hNdX hSub'
    have hYLen : (ys.erase y).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hy]
      exact Nat.sub_add_cancel (List.length_pos_of_mem hy)
    omega

private theorem reachableBlocksAux_sound (body : CapturedMir) :
    ∀ (fuel : Nat) (visited : List BasicBlockIdx),
      (∀ bb, bb ∈ visited → ReachableBlock body bb) →
      ∀ bb, bb ∈ reachableBlocksAux body fuel visited → ReachableBlock body bb
  | 0, visited, hVis, bb, hMem => hVis bb hMem
  | n + 1, visited, hVis, bb, hMem => by
    unfold reachableBlocksAux at hMem
    dsimp only at hMem
    split at hMem
    · exact hVis bb hMem
    · refine reachableBlocksAux_sound body n (reachableStep body visited) (fun x hx => ?_) bb hMem
      rcases (mem_reachableStep_iff body visited x).1 hx with hOld | ⟨u, hu, hSucc⟩
      · exact hVis x hOld
      · exact .step (hVis u hu) hSucc

private theorem reachableBlocksAux_closed (body : CapturedMir) :
    ∀ (fuel : Nat) (visited : List BasicBlockIdx),
      visited.Nodup →
      (∀ x, x ∈ visited → x < body.basicBlocks.length) →
      body.basicBlocks.length ≤ visited.length + fuel →
      (∀ x, x ∈ visited → x ∈ reachableBlocksAux body fuel visited) ∧
        (∀ u v, u ∈ reachableBlocksAux body fuel visited → v ∈ blockSuccessors body u →
          v ∈ reachableBlocksAux body fuel visited)
  | 0, visited, hNd, hLt, hFuel => by
    refine ⟨fun x hx => hx, fun u v hu hSucc => ?_⟩
    have hNextNd : (reachableStep body visited).Nodup :=
      reachableStep_fold_nodup body visited visited hNd
    have hNextLt : ∀ x, x ∈ reachableStep body visited → x < body.basicBlocks.length := by
      intro x hx
      rcases (mem_reachableStep_iff body visited x).1 hx with hOld | ⟨w, _, hS⟩
      · exact hLt x hOld
      · exact blockSuccessors_lt body hS
    have hNextLe : (reachableStep body visited).length ≤ visited.length :=
      Nat.le_trans (nodup_length_le_of_lt _ _ hNextNd hNextLt) (by omega)
    have hVInNext : v ∈ reachableStep body visited :=
      (mem_reachableStep_iff body visited v).2 (Or.inr ⟨u, hu, hSucc⟩)
    exact list_subset_eq_length_mem visited (reachableStep body visited) hNd hNextNd
      (fun x hx => (mem_reachableStep_iff body visited x).2 (Or.inl hx)) hNextLe v hVInNext
  | n + 1, visited, hNd, hLt, hFuel => by
    unfold reachableBlocksAux
    dsimp only
    have hNextNd : (reachableStep body visited).Nodup :=
      reachableStep_fold_nodup body visited visited hNd
    have hNextLt : ∀ x, x ∈ reachableStep body visited → x < body.basicBlocks.length := by
      intro x hx
      rcases (mem_reachableStep_iff body visited x).1 hx with hOld | ⟨w, _, hS⟩
      · exact hLt x hOld
      · exact blockSuccessors_lt body hS
    have hNextGe : visited.length ≤ (reachableStep body visited).length :=
      reachableStep_fold_length_ge body visited visited
    cases hEq : Nat.beq (reachableStep body visited).length visited.length with
    | true =>
      simp only [↓reduceIte]
      have hLenEq : (reachableStep body visited).length = visited.length :=
        Nat.eq_of_beq_eq_true hEq
      refine ⟨fun x hx => hx, fun u v hu hSucc => ?_⟩
      have hVInNext : v ∈ reachableStep body visited :=
        (mem_reachableStep_iff body visited v).2 (Or.inr ⟨u, hu, hSucc⟩)
      exact list_subset_eq_length_mem visited (reachableStep body visited) hNd hNextNd
        (fun x hx => (mem_reachableStep_iff body visited x).2 (Or.inl hx))
        (Nat.le_of_eq hLenEq) v hVInNext
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hLenNe : (reachableStep body visited).length ≠ visited.length := fun hE => by
        rw [hE, Nat.beq_refl] at hEq
        nomatch hEq
      have hStrict : visited.length + 1 ≤ (reachableStep body visited).length := by omega
      have ⟨hSub, hCl⟩ := reachableBlocksAux_closed body n (reachableStep body visited)
        hNextNd hNextLt (by omega)
      exact ⟨fun x hx => hSub x ((mem_reachableStep_iff body visited x).2 (Or.inl hx)), hCl⟩

/-- `reachableBlocks` decides inductive CFG reachability from block `0`. -/
theorem mem_reachableBlocks_iff (body : CapturedMir) (bb : BasicBlockIdx) :
    bb ∈ reachableBlocks body ↔ ReachableBlock body bb := by
  unfold reachableBlocks
  cases hBlocks : body.basicBlocks with
  | nil =>
    dsimp only
    constructor
    · intro h; nomatch h
    · intro h
      induction h with
      | entry hPos => rw [hBlocks] at hPos; exact False.elim (Nat.not_lt_zero _ hPos)
      | step _ _ ih => nomatch ih
  | cons b0 rest =>
    dsimp only
    rw [← hBlocks]
    have hLenPos : 0 < body.basicBlocks.length := by rw [hBlocks]; exact Nat.zero_lt_succ _
    constructor
    · intro hMem
      refine reachableBlocksAux_sound body body.basicBlocks.length [0] (fun x hx => ?_) bb hMem
      rcases List.mem_singleton.1 hx with rfl
      exact .entry hLenPos
    · intro hReach
      have ⟨hSub, hCl⟩ := reachableBlocksAux_closed body body.basicBlocks.length [0]
        (by simp)
        (fun x hx => by rcases List.mem_singleton.1 hx with rfl; exact hLenPos)
        (by omega)
      induction hReach with
      | entry _ => exact hSub 0 List.mem_cons_self
      | step _ hSucc ih => exact hCl _ _ ih hSucc

/-- Number of CFG-reachable basic blocks of `body` ending in a direct call to `targetDefPath`. -/
def bodyReachableCallSiteCount (targetDefPath : DefPath) (body : CapturedMir) : Nat :=
  (reachableBlocks body).countP (fun bb =>
    match Trusted.Sequence.get? body.basicBlocks bb with
    | .some block => terminatorCallsDefPath targetDefPath block.terminator
    | .none => false)

/-- Boolean check: `body` contains at least one CFG-reachable direct call to `targetDefPath`. -/
def bodyReachableCallsDefPath (targetDefPath : DefPath) (body : CapturedMir) : Bool :=
  (reachableBlocks body).any (fun bb =>
    match Trusted.Sequence.get? body.basicBlocks bb with
    | .some block => terminatorCallsDefPath targetDefPath block.terminator
    | .none => false)

/-- Propositional specification: `body` has a CFG-reachable direct call to `targetDefPath`. -/
def BodyReachableCallsDefPath (targetDefPath : DefPath) (body : CapturedMir) : Prop :=
  ∃ bb block, ReachableBlock body bb ∧
    Trusted.Sequence.get? body.basicBlocks bb = .some block ∧
    TerminatorCallsDefPath targetDefPath block.terminator

/-- `bodyReachableCallsDefPath` decides `BodyReachableCallsDefPath`. -/
theorem bodyReachableCallsDefPath_iff (targetDefPath : DefPath) (body : CapturedMir) :
    bodyReachableCallsDefPath targetDefPath body = true ↔
      BodyReachableCallsDefPath targetDefPath body := by
  unfold bodyReachableCallsDefPath BodyReachableCallsDefPath
  rw [List.any_eq_true]
  constructor
  · rintro ⟨bb, hMem, hCall⟩
    cases hGet : Trusted.Sequence.get? body.basicBlocks bb with
    | none => rw [hGet] at hCall; nomatch hCall
    | some block =>
      rw [hGet] at hCall
      exact ⟨bb, block, (mem_reachableBlocks_iff body bb).1 hMem, hGet,
        (terminatorCallsDefPath_iff _ _).1 hCall⟩
  · rintro ⟨bb, block, hReach, hGet, hTerm⟩
    refine ⟨bb, (mem_reachableBlocks_iff body bb).2 hReach, ?_⟩
    rw [hGet]
    exact (terminatorCallsDefPath_iff _ _).2 hTerm

/-- A body has a reachable direct call iff its reachable call-site count is positive. -/
theorem bodyReachableCallsDefPath_iff_count_pos (targetDefPath : DefPath) (body : CapturedMir) :
    bodyReachableCallsDefPath targetDefPath body = true ↔
      0 < bodyReachableCallSiteCount targetDefPath body := by
  unfold bodyReachableCallsDefPath bodyReachableCallSiteCount
  rw [List.any_eq_true, List.countP_pos_iff]

private theorem mem_of_seq_get?_eq_some {α : Type} :
    ∀ (xs : List α) (i : Nat) (a : α), Trusted.Sequence.get? xs i = .some a → a ∈ xs
  | [], _, _, h => nomatch h
  | x :: _, 0, a, h => by injection h with hEq; subst hEq; exact List.mem_cons_self
  | x :: xs, i + 1, a, h => List.mem_cons_of_mem x (mem_of_seq_get?_eq_some xs i a h)

/-- Any CFG-reachable direct call site is in particular a syntactic direct call site. -/
theorem BodyReachableCallsDefPath.toBodyCallsDefPath {targetDefPath : DefPath}
    {body : CapturedMir} (h : BodyReachableCallsDefPath targetDefPath body) :
    BodyCallsDefPath targetDefPath body := by
  obtain ⟨bb, block, _, hGet, hTerm⟩ := h
  exact ⟨block, mem_of_seq_get?_eq_some body.basicBlocks bb block hGet, hTerm⟩

/--
CFG-reachable capture-level call-boundary guard: strengthens
`CallBoundaryPreserved` by requiring at least one direct call to `targetDefPath`
in a block CFG-reachable from `bb0` (defeating unreachable dead decoy blocks).
-/
structure ReachableCallBoundaryPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (targetDefPath : DefPath) : Prop where
  /-- The caller has at least one CFG-reachable direct call to the target. -/
  reachableCallSite : BodyReachableCallsDefPath targetDefPath callerBody
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation of the caller or of a linked body dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Checker for `ReachableCallBoundaryPreserved`. -/
def reachableCallBoundaryPreserved (callerBody : CapturedMir) (callees : List CapturedMir)
    (targetDefPath : DefPath) : Bool :=
  bodyReachableCallsDefPath targetDefPath callerBody &&
    ((findCallee? callees targetDefPath).isNone &&
      !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
        targetDefPath)

/-- The checker decides `ReachableCallBoundaryPreserved`. -/
theorem reachableCallBoundaryPreserved_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (targetDefPath : DefPath) :
    reachableCallBoundaryPreserved callerBody callees targetDefPath = true ↔
      ReachableCallBoundaryPreserved callerBody callees targetDefPath := by
  unfold reachableCallBoundaryPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨(bodyReachableCallsDefPath_iff _ _).1 h₁, h₂, h₃⟩,
    fun h => ⟨(bodyReachableCallsDefPath_iff _ _).2 h.reachableCallSite, h.notLinked,
      h.noTraitImpl⟩⟩

/-- `ReachableCallBoundaryPreserved` refines `CallBoundaryPreserved`. -/
theorem ReachableCallBoundaryPreserved.toCallBoundaryPreserved {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath}
    (h : ReachableCallBoundaryPreserved callerBody callees targetDefPath) :
    CallBoundaryPreserved callerBody callees targetDefPath :=
  ⟨h.reachableCallSite.toBodyCallsDefPath, h.notLinked, h.noTraitImpl⟩

theorem ReachableCallBoundaryPreserved.calleeTableExcludes_init {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath}
    (h : ReachableCallBoundaryPreserved callerBody callees targetDefPath) (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath :=
  h.toCallBoundaryPreserved.calleeTableExcludes_init args

theorem ReachableCallBoundaryPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir} {targetDefPath : DefPath}
    (h : ReachableCallBoundaryPreserved callerBody callees targetDefPath)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath :=
  h.toCallBoundaryPreserved.calleeTableExcludes_initStateful_of_ne_nil hNe args mem

theorem not_reachableCallBoundaryPreserved_of_zero_reachable_sites {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath}
    (hZero : bodyReachableCallSiteCount targetDefPath callerBody = 0) :
    ¬ ReachableCallBoundaryPreserved callerBody callees targetDefPath := by
  intro h
  have hPos := (bodyReachableCallsDefPath_iff_count_pos _ _).1
    ((bodyReachableCallsDefPath_iff _ _).2 h.reachableCallSite)
  rw [hZero] at hPos
  exact Nat.not_lt_zero 0 hPos

/--
Counted CFG-reachable capture-level call-boundary guard: pins the exact number
of CFG-reachable direct call sites to `expectedSites`, defeating both partial
inlining and unreachable dead-block decoys.
-/
structure ReachableCallSitesPreserved (callerBody : CapturedMir) (callees : List CapturedMir)
    (targetDefPath : DefPath) (expectedSites : Nat) : Prop where
  /-- Exact number of CFG-reachable direct call sites. -/
  reachableSiteCount : bodyReachableCallSiteCount targetDefPath callerBody = expectedSites
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation of the caller or of a linked body dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Checker for `ReachableCallSitesPreserved`. -/
def reachableCallSitesPreserved (callerBody : CapturedMir) (callees : List CapturedMir)
    (targetDefPath : DefPath) (expectedSites : Nat) : Bool :=
  Nat.beq (bodyReachableCallSiteCount targetDefPath callerBody) expectedSites &&
    ((findCallee? callees targetDefPath).isNone &&
      !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
        targetDefPath)

/-- The checker decides `ReachableCallSitesPreserved`. -/
theorem reachableCallSitesPreserved_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (targetDefPath : DefPath) (expectedSites : Nat) :
    reachableCallSitesPreserved callerBody callees targetDefPath expectedSites = true ↔
      ReachableCallSitesPreserved callerBody callees targetDefPath expectedSites := by
  unfold reachableCallSitesPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨Nat.eq_of_beq_eq_true h₁, h₂, h₃⟩,
    fun h => ⟨h.reachableSiteCount ▸ Nat.beq_refl _, h.notLinked, h.noTraitImpl⟩⟩

theorem ReachableCallSitesPreserved.toReachableCallBoundaryPreserved {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath} {expectedSites : Nat}
    (h : ReachableCallSitesPreserved callerBody callees targetDefPath expectedSites)
    (hPos : 0 < expectedSites) :
    ReachableCallBoundaryPreserved callerBody callees targetDefPath :=
  ⟨(bodyReachableCallsDefPath_iff _ _).1
      ((bodyReachableCallsDefPath_iff_count_pos _ _).2 (h.reachableSiteCount ▸ hPos)),
    h.notLinked, h.noTraitImpl⟩

theorem ReachableCallSitesPreserved.calleeTableExcludes_init {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath} {expectedSites : Nat}
    (h : ReachableCallSitesPreserved callerBody callees targetDefPath expectedSites)
    (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact calleeTableExcludes_of_callees_nil rfl
  | cons c cs => exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

theorem ReachableCallSitesPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir} {targetDefPath : DefPath}
    {expectedSites : Nat}
    (h : ReachableCallSitesPreserved callerBody callees targetDefPath expectedSites)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact False.elim (hNe rfl)
  | cons c cs =>
    change CalleeTableExcludes
      { mem with callees := c :: cs, traitImpls := callerBody.traitImpls } targetDefPath
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

theorem not_reachableCallSitesPreserved_of_count_ne {callerBody : CapturedMir}
    {callees : List CapturedMir} {targetDefPath : DefPath} {expectedSites : Nat}
    (hNe : bodyReachableCallSiteCount targetDefPath callerBody ≠ expectedSites) :
    ¬ ReachableCallSitesPreserved callerBody callees targetDefPath expectedSites :=
  fun h => hNe h.reachableSiteCount

/--
CFG-reachable capture-level call-boundary guard for transitive helpers in
`callees`: every expected helper path must be present in `callees`, every
linked helper matching `expectedCallers` must retain at least one direct call
to `targetDefPath` in a block reachable from its `bb0` (defeating unreachable
dead-block decoy calls inside transitive helpers), and `targetDefPath` must be
excluded from `callees` and `traitImpls`.
-/
structure ReachableCalleesCallBoundaryPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallers : List DefPath)
    (targetDefPath : DefPath) : Prop where
  /-- Every expected helper path is present in `callees`. -/
  expectedPresent :
    ∀ callerPath, callerPath ∈ expectedCallers → ∃ body, body ∈ callees ∧ body.defPath = callerPath
  /-- Every linked helper matching `expectedCallers` has a CFG-reachable direct call. -/
  callersReachablyCallTarget :
    ∀ body, body ∈ callees → body.defPath ∈ expectedCallers →
      BodyReachableCallsDefPath targetDefPath body
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation on `callerBody` or `callees` dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Checker for `ReachableCalleesCallBoundaryPreserved`. -/
def reachableCalleesCallBoundaryPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallers : List DefPath)
    (targetDefPath : DefPath) : Bool :=
  expectedCallers.all (fun callerPath =>
      callees.any (fun body => stringEq body.defPath callerPath)) &&
    (callees.all (fun body =>
        !(expectedCallers.any (fun p => stringEq body.defPath p)) ||
          bodyReachableCallsDefPath targetDefPath body) &&
      ((findCallee? callees targetDefPath).isNone &&
        !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
          targetDefPath))

/-- The checker decides `ReachableCalleesCallBoundaryPreserved`. -/
theorem reachableCalleesCallBoundaryPreserved_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallers : List DefPath)
    (targetDefPath : DefPath) :
    reachableCalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath = true ↔
      ReachableCalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath := by
  unfold reachableCalleesCallBoundaryPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hPres, hCall, hNotLinked, hNoTrait⟩
    refine ⟨?_, ?_, hNotLinked, hNoTrait⟩
    · intro cp hcp
      obtain ⟨body, hMem, hEq⟩ := hPres cp hcp
      exact ⟨body, hMem, (stringEq_eq_true_iff _ _).1 hEq⟩
    · intro body hBodyMem hInExp
      have hOr := hCall body hBodyMem
      rw [Bool.or_eq_true] at hOr
      rcases hOr with hNot | hCalls
      · have hAny : expectedCallers.any (fun p => stringEq body.defPath p) = true :=
          List.any_eq_true.2 ⟨body.defPath, hInExp, (stringEq_eq_true_iff _ _).2 rfl⟩
        rw [hAny] at hNot
        nomatch hNot
      · exact (bodyReachableCallsDefPath_iff _ _).1 hCalls
  · intro h
    refine ⟨?_, ?_, h.notLinked, h.noTraitImpl⟩
    · intro cp hcp
      obtain ⟨body, hMem, hEq⟩ := h.expectedPresent cp hcp
      exact ⟨body, hMem, (stringEq_eq_true_iff _ _).2 hEq⟩
    · intro body hBodyMem
      rw [Bool.or_eq_true]
      cases hAny : expectedCallers.any (fun p => stringEq body.defPath p) with
      | false => exact Or.inl rfl
      | true =>
        obtain ⟨p, hp, hEq⟩ := List.any_eq_true.1 hAny
        have hPath : body.defPath = p := (stringEq_eq_true_iff _ _).1 hEq
        exact Or.inr ((bodyReachableCallsDefPath_iff _ _).2
          (h.callersReachablyCallTarget body hBodyMem (hPath ▸ hp)))

theorem ReachableCalleesCallBoundaryPreserved.toCalleesCallBoundaryPreserved
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallers : List DefPath} {targetDefPath : DefPath}
    (h : ReachableCalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath) :
    CalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath :=
  ⟨h.expectedPresent,
   fun body hMem hIn => (h.callersReachablyCallTarget body hMem hIn).toBodyCallsDefPath,
   h.notLinked, h.noTraitImpl⟩

theorem ReachableCalleesCallBoundaryPreserved.calleeTableExcludes_init
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallers : List DefPath} {targetDefPath : DefPath}
    (h : ReachableCalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath)
    (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath :=
  h.toCalleesCallBoundaryPreserved.calleeTableExcludes_init args

theorem ReachableCalleesCallBoundaryPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallers : List DefPath} {targetDefPath : DefPath}
    (h : ReachableCalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath :=
  h.toCalleesCallBoundaryPreserved.calleeTableExcludes_initStateful_of_ne_nil hNe args mem

theorem not_reachableCalleesCallBoundaryPreserved_of_missing_caller
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallers : List DefPath} {targetDefPath : DefPath} {callerPath : DefPath}
    (hExp : callerPath ∈ expectedCallers)
    (hMissing : ∀ body, body ∈ callees → body.defPath ≠ callerPath) :
    ¬ ReachableCalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath :=
  fun h =>
    let ⟨body, hMem, hEq⟩ := h.expectedPresent callerPath hExp
    hMissing body hMem hEq

theorem not_reachableCalleesCallBoundaryPreserved_of_zero_reachable_sites
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallers : List DefPath} {targetDefPath : DefPath} {body : CapturedMir}
    (hBodyMem : body ∈ callees) (hExp : body.defPath ∈ expectedCallers)
    (hZero : bodyReachableCallSiteCount targetDefPath body = 0) :
    ¬ ReachableCalleesCallBoundaryPreserved callerBody callees expectedCallers targetDefPath := by
  intro h
  have hPos := (bodyReachableCallsDefPath_iff_count_pos targetDefPath body).1
    ((bodyReachableCallsDefPath_iff targetDefPath body).2
      (h.callersReachablyCallTarget body hBodyMem hExp))
  rw [hZero] at hPos
  exact Nat.lt_irrefl 0 hPos

/--
Counted CFG-reachable capture-level call-boundary guard for transitive helpers
in `callees`: pins the exact count of `bb0`-reachable direct call sites for
every `(callerPath, count)` pair in `expectedCallerCounts`, defeating both
partial inlining and unreachable dead-block call decoys inside linked helpers.
-/
structure ReachableCalleesCallSitesPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallerCounts : List (DefPath × Nat))
    (targetDefPath : DefPath) : Prop where
  /-- Every `(callerPath, _)` expected helper is present in `callees`. -/
  expectedPresent :
    ∀ p, p ∈ expectedCallerCounts → ∃ body, body ∈ callees ∧ body.defPath = p.1
  /-- Every linked helper matching an expected `(callerPath, count)` has exact reachable count. -/
  callerReachableSiteCounts :
    ∀ body p, body ∈ callees → p ∈ expectedCallerCounts → body.defPath = p.1 →
      bodyReachableCallSiteCount targetDefPath body = p.2
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation on `callerBody` or `callees` dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Checker for `ReachableCalleesCallSitesPreserved`. -/
def reachableCalleesCallSitesPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallerCounts : List (DefPath × Nat))
    (targetDefPath : DefPath) : Bool :=
  expectedCallerCounts.all (fun p =>
      callees.any (fun body => stringEq body.defPath p.1)) &&
    (callees.all (fun body =>
        expectedCallerCounts.all (fun p =>
          !stringEq body.defPath p.1 ||
            Nat.beq (bodyReachableCallSiteCount targetDefPath body) p.2)) &&
      ((findCallee? callees targetDefPath).isNone &&
        !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
          targetDefPath))

/-- The checker decides `ReachableCalleesCallSitesPreserved`. -/
theorem reachableCalleesCallSitesPreserved_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (expectedCallerCounts : List (DefPath × Nat))
    (targetDefPath : DefPath) :
    reachableCalleesCallSitesPreserved callerBody callees expectedCallerCounts
        targetDefPath = true ↔
      ReachableCalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath := by
  unfold reachableCalleesCallSitesPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hPres, hCounts, hNotLinked, hNoTrait⟩
    refine ⟨?_, ?_, hNotLinked, hNoTrait⟩
    · intro p hp
      obtain ⟨body, hMem, hEq⟩ := hPres p hp
      exact ⟨body, hMem, (stringEq_eq_true_iff _ _).1 hEq⟩
    · intro body p hBodyMem hp hEq
      have hOr := hCounts body hBodyMem p hp
      rw [Bool.or_eq_true] at hOr
      rcases hOr with hNot | hBeq
      · have hStr : stringEq body.defPath p.1 = true := (stringEq_eq_true_iff _ _).2 hEq
        rw [hStr] at hNot
        nomatch hNot
      · exact Nat.eq_of_beq_eq_true hBeq
  · intro h
    refine ⟨?_, ?_, h.notLinked, h.noTraitImpl⟩
    · intro p hp
      obtain ⟨body, hMem, hEq⟩ := h.expectedPresent p hp
      exact ⟨body, hMem, (stringEq_eq_true_iff _ _).2 hEq⟩
    · intro body hBodyMem p hp
      rw [Bool.or_eq_true]
      cases hStr : stringEq body.defPath p.1 with
      | false => exact Or.inl rfl
      | true =>
        have hEq := (stringEq_eq_true_iff _ _).1 hStr
        exact Or.inr (h.callerReachableSiteCounts body p hBodyMem hp hEq ▸ Nat.beq_refl _)

theorem ReachableCalleesCallSitesPreserved.toReachableCalleesCallBoundaryPreserved
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallerCounts : List (DefPath × Nat)} {targetDefPath : DefPath}
    (h : ReachableCalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath)
    (hPos : ∀ p, p ∈ expectedCallerCounts → 0 < p.2) :
    ReachableCalleesCallBoundaryPreserved callerBody callees
      (expectedCallerCounts.map Prod.fst) targetDefPath := by
  refine ⟨?_, ?_, h.notLinked, h.noTraitImpl⟩
  · intro callerPath hMem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hMem
    exact h.expectedPresent p hp
  · intro body hBodyMem hCaller
    obtain ⟨p, hp, hEq⟩ := List.mem_map.1 hCaller
    have hCount := h.callerReachableSiteCounts body p hBodyMem hp hEq.symm
    exact (bodyReachableCallsDefPath_iff _ _).1
      ((bodyReachableCallsDefPath_iff_count_pos _ _).2 (hCount ▸ hPos p hp))

theorem ReachableCalleesCallSitesPreserved.calleeTableExcludes_init
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallerCounts : List (DefPath × Nat)} {targetDefPath : DefPath}
    (h : ReachableCalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath)
    (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact calleeTableExcludes_of_callees_nil rfl
  | cons c cs => exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

theorem ReachableCalleesCallSitesPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallerCounts : List (DefPath × Nat)} {targetDefPath : DefPath}
    (h : ReachableCalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact False.elim (hNe rfl)
  | cons c cs =>
    change CalleeTableExcludes
      { mem with callees := c :: cs, traitImpls := callerBody.traitImpls } targetDefPath
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

theorem not_reachableCalleesCallSitesPreserved_of_count_ne
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {expectedCallerCounts : List (DefPath × Nat)} {targetDefPath : DefPath}
    {body : CapturedMir} {p : DefPath × Nat}
    (hBodyMem : body ∈ callees) (hp : p ∈ expectedCallerCounts) (hPath : body.defPath = p.1)
    (hNe : bodyReachableCallSiteCount targetDefPath body ≠ p.2) :
    ¬ ReachableCalleesCallSitesPreserved callerBody callees expectedCallerCounts targetDefPath :=
  fun h => hNe (h.callerReachableSiteCounts body p hBodyMem hp hPath)

/-! ### Helper chains -/

/--
Call-boundary guard for a contracted callee reached through a linked helper.

`CalleesCallBoundaryPreserved`, `CalleesCallSitesPreserved`, and their
CFG-reachable variants inspect only the bodies in `callees`; none of them looks
at `callerBody`. A caller from which the call to the helper was inlined away,
together with the helper's own call to the target, still satisfies all four,
although no call to the target is left on any path from the caller.

This guard checks a single-hop chain: the caller has a CFG-reachable direct call
to `helperPath`, that path is linked to a body with a CFG-reachable direct call
to `targetDefPath`, and the target itself is neither linked nor dispatched by a
trait implementation. Because `notLinked` forbids `targetDefPath` from appearing
in `callees`, multi-hop chains (`caller -> h₁ -> ... -> hₖ -> target`) cannot be
checked by applying this single-hop guard to intermediate linked hops; use
`CallChainCallBoundaryPreserved` below for chains of arbitrary length.
-/
structure HelperChainCallBoundaryPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (helperPath targetDefPath : DefPath) : Prop where
  /-- The caller has a CFG-reachable direct call to the helper. -/
  callerCallsHelper : BodyReachableCallsDefPath helperPath callerBody
  /-- The helper is linked and has a CFG-reachable direct call to the target. -/
  helperLinked : ∃ helper, findCallee? callees helperPath = .some helper ∧
    BodyReachableCallsDefPath targetDefPath helper
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation of the caller or of a linked body dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Checker for `HelperChainCallBoundaryPreserved`. -/
def helperChainCallBoundaryPreserved (callerBody : CapturedMir) (callees : List CapturedMir)
    (helperPath targetDefPath : DefPath) : Bool :=
  bodyReachableCallsDefPath helperPath callerBody &&
    ((match findCallee? callees helperPath with
      | .some helper => bodyReachableCallsDefPath targetDefPath helper
      | .none => false) &&
      ((findCallee? callees targetDefPath).isNone &&
        !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
          targetDefPath))

/-- The checker decides `HelperChainCallBoundaryPreserved`. -/
theorem helperChainCallBoundaryPreserved_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (helperPath targetDefPath : DefPath) :
    helperChainCallBoundaryPreserved callerBody callees helperPath targetDefPath = true ↔
      HelperChainCallBoundaryPreserved callerBody callees helperPath targetDefPath := by
  unfold helperChainCallBoundaryPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨(bodyReachableCallsDefPath_iff _ _).1 h₁, ?_, h₃, h₄⟩
    cases hF : findCallee? callees helperPath with
    | none => rw [hF] at h₂; nomatch h₂
    | some helper =>
      rw [hF] at h₂
      exact ⟨helper, rfl, (bodyReachableCallsDefPath_iff _ _).1 h₂⟩
  · intro h
    obtain ⟨helper, hF, hCalls⟩ := h.helperLinked
    refine ⟨(bodyReachableCallsDefPath_iff _ _).2 h.callerCallsHelper, ?_, h.notLinked,
      h.noTraitImpl⟩
    rw [hF]
    exact (bodyReachableCallsDefPath_iff _ _).2 hCalls

/-- A caller without a reachable call to the helper fails the chain guard. -/
theorem not_helperChainCallBoundaryPreserved_of_not_callsHelper {callerBody : CapturedMir}
    {callees : List CapturedMir} {helperPath targetDefPath : DefPath}
    (hNo : bodyReachableCallsDefPath helperPath callerBody = false) :
    ¬ HelperChainCallBoundaryPreserved callerBody callees helperPath targetDefPath := by
  intro h
  have hT := (bodyReachableCallsDefPath_iff _ _).2 h.callerCallsHelper
  rw [hNo] at hT
  nomatch hT

/-- The chain guard establishes the runtime guard in the initial state. -/
theorem HelperChainCallBoundaryPreserved.calleeTableExcludes_init {callerBody : CapturedMir}
    {callees : List CapturedMir} {helperPath targetDefPath : DefPath}
    (h : HelperChainCallBoundaryPreserved callerBody callees helperPath targetDefPath)
    (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact calleeTableExcludes_of_callees_nil rfl
  | cons c cs => exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

/-- The chain guard also establishes the runtime guard for stateful initial states. -/
theorem HelperChainCallBoundaryPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {helperPath targetDefPath : DefPath}
    (h : HelperChainCallBoundaryPreserved callerBody callees helperPath targetDefPath)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact False.elim (hNe rfl)
  | cons c cs =>
    change CalleeTableExcludes
      { mem with callees := c :: cs, traitImpls := callerBody.traitImpls } targetDefPath
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

/--
CFG-reachable direct call chain from `body` through every linked helper path in
`helperChain` to `targetDefPath`:
- `[]`: `body` has a `bb0`-reachable direct call to `targetDefPath`;
- `hPath :: rest`: `body` has a `bb0`-reachable direct call to `hPath`, `hPath`
  resolves in `callees` via `findCallee?` to a linked body `hBody`, and `hBody`
  continues the reachable call chain through `rest` to `targetDefPath`.
-/
def ReachableCallChain (body : CapturedMir) (callees : List CapturedMir) :
    List DefPath → DefPath → Prop
  | .nil, targetDefPath => BodyReachableCallsDefPath targetDefPath body
  | hPath :: rest, targetDefPath =>
    BodyReachableCallsDefPath hPath body ∧
      ∃ hBody, findCallee? callees hPath = .some hBody ∧
        ReachableCallChain hBody callees rest targetDefPath

/-- Computable checker for `ReachableCallChain`. -/
def reachableCallChain (body : CapturedMir) (callees : List CapturedMir) :
    List DefPath → DefPath → Bool
  | .nil, targetDefPath => bodyReachableCallsDefPath targetDefPath body
  | hPath :: rest, targetDefPath =>
    bodyReachableCallsDefPath hPath body &&
      match findCallee? callees hPath with
      | .some hBody => reachableCallChain hBody callees rest targetDefPath
      | .none => false

/-- The checker decides `ReachableCallChain`. -/
theorem reachableCallChain_iff (callees : List CapturedMir) (targetDefPath : DefPath) :
    ∀ (helperChain : List DefPath) (body : CapturedMir),
      reachableCallChain body callees helperChain targetDefPath = true ↔
        ReachableCallChain body callees helperChain targetDefPath
  | .nil, body => bodyReachableCallsDefPath_iff targetDefPath body
  | hPath :: rest, body => by
    unfold reachableCallChain ReachableCallChain
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨hCalls, hMatch⟩
      refine ⟨(bodyReachableCallsDefPath_iff _ _).1 hCalls, ?_⟩
      cases hF : findCallee? callees hPath with
      | none => rw [hF] at hMatch; nomatch hMatch
      | some hBody =>
        rw [hF] at hMatch
        exact ⟨hBody, rfl, (reachableCallChain_iff callees targetDefPath rest hBody).1 hMatch⟩
    · rintro ⟨hCalls, hBody, hF, hRest⟩
      refine ⟨(bodyReachableCallsDefPath_iff _ _).2 hCalls, ?_⟩
      rw [hF]
      exact (reachableCallChain_iff callees targetDefPath rest hBody).2 hRest

/--
Arbitrary-length CFG-reachable call-chain boundary guard: generalizes both
`ReachableCallBoundaryPreserved` (`helperChain = []`) and
`HelperChainCallBoundaryPreserved` (`helperChain = [h]`) to chains of any depth
`callerBody -> h₁ -> ... -> hₖ -> targetDefPath`, requiring every intermediate
hop to be CFG-reachable and linked in `callees` while excluding `targetDefPath`
from both `callees` and `traitImpls`.

Each hop is followed through `findCallee?`. At run time `lookupCallee` consults
the trait-implementation table first for a call with type arguments, so a hop
dispatched by a `TraitImplEntry` may run a different body from the one checked
here. Pair this guard with `ChainHopsNotTraitDispatched`.
-/
structure CallChainCallBoundaryPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (helperChain : List DefPath)
    (targetDefPath : DefPath) : Prop where
  /-- CFG-reachable direct call chain from `callerBody` through `helperChain` to `targetDefPath`. -/
  chain : ReachableCallChain callerBody callees helperChain targetDefPath
  /-- No linked body has the target's path. -/
  notLinked : findCallee? callees targetDefPath = .none
  /-- No trait implementation on `callerBody` or `callees` dispatches the target. -/
  noTraitImpl :
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
      targetDefPath = false

/-- Computable checker for `CallChainCallBoundaryPreserved`. -/
def callChainCallBoundaryPreserved (callerBody : CapturedMir)
    (callees : List CapturedMir) (helperChain : List DefPath)
    (targetDefPath : DefPath) : Bool :=
  reachableCallChain callerBody callees helperChain targetDefPath &&
    ((findCallee? callees targetDefPath).isNone &&
      !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees)
        targetDefPath)

/-- The checker decides `CallChainCallBoundaryPreserved`. -/
theorem callChainCallBoundaryPreserved_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (helperChain : List DefPath)
    (targetDefPath : DefPath) :
    callChainCallBoundaryPreserved callerBody callees helperChain targetDefPath = true ↔
      CallChainCallBoundaryPreserved callerBody callees helperChain targetDefPath := by
  unfold callChainCallBoundaryPreserved
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ =>
      ⟨(reachableCallChain_iff callees targetDefPath helperChain callerBody).1 h₁, h₂, h₃⟩,
    fun h =>
      ⟨(reachableCallChain_iff callees targetDefPath helperChain callerBody).2 h.chain,
       h.notLinked, h.noTraitImpl⟩⟩

/--
For an empty helper chain, `CallChainCallBoundaryPreserved` is
`ReachableCallBoundaryPreserved`.
-/
theorem callChainCallBoundaryPreserved_nil_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (targetDefPath : DefPath) :
    CallChainCallBoundaryPreserved callerBody callees [] targetDefPath ↔
      ReachableCallBoundaryPreserved callerBody callees targetDefPath :=
  ⟨fun h => ⟨h.chain, h.notLinked, h.noTraitImpl⟩,
   fun h => ⟨h.reachableCallSite, h.notLinked, h.noTraitImpl⟩⟩

/-- For a single helper, `CallChainCallBoundaryPreserved` is `HelperChainCallBoundaryPreserved`. -/
theorem callChainCallBoundaryPreserved_singleton_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (helperPath targetDefPath : DefPath) :
    CallChainCallBoundaryPreserved callerBody callees [helperPath] targetDefPath ↔
      HelperChainCallBoundaryPreserved callerBody callees helperPath targetDefPath :=
  ⟨fun h => ⟨h.chain.1, h.chain.2, h.notLinked, h.noTraitImpl⟩,
   fun h => ⟨⟨h.callerCallsHelper, h.helperLinked⟩, h.notLinked, h.noTraitImpl⟩⟩

/-- Prepending a caller hop onto a verified call chain extends the chain guard by one hop. -/
theorem CallChainCallBoundaryPreserved.cons {callerBody hBody : CapturedMir}
    {callees : List CapturedMir} {hPath : DefPath} {rest : List DefPath}
    {targetDefPath : DefPath}
    (hCalls : BodyReachableCallsDefPath hPath callerBody)
    (hLinked : findCallee? callees hPath = .some hBody)
    (hRest : ReachableCallChain hBody callees rest targetDefPath)
    (hNotLinked : findCallee? callees targetDefPath = .none)
    (hNoTrait : hasTraitImplForDefPath
      (callerBody.traitImpls ++ flatMapTraitImpls callees) targetDefPath = false) :
    CallChainCallBoundaryPreserved callerBody callees (hPath :: rest) targetDefPath :=
  ⟨⟨hCalls, hBody, hLinked, hRest⟩, hNotLinked, hNoTrait⟩

theorem CallChainCallBoundaryPreserved.calleeTableExcludes_init
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {helperChain : List DefPath} {targetDefPath : DefPath}
    (h : CallChainCallBoundaryPreserved callerBody callees helperChain targetDefPath)
    (args : List Value) :
    CalleeTableExcludes (initMachineStateWithCallees callerBody args callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact calleeTableExcludes_of_callees_nil rfl
  | cons c cs => exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

theorem CallChainCallBoundaryPreserved.calleeTableExcludes_initStateful_of_ne_nil
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {helperChain : List DefPath} {targetDefPath : DefPath}
    (h : CallChainCallBoundaryPreserved callerBody callees helperChain targetDefPath)
    (hNe : callees ≠ .nil) (args : List Value) (mem : Memory) :
    CalleeTableExcludes (initMachineStateWithMemoryAndCallees callerBody args mem callees).memory
      targetDefPath := by
  cases callees with
  | nil => exact False.elim (hNe rfl)
  | cons c cs =>
    change CalleeTableExcludes
      { mem with callees := c :: cs, traitImpls := callerBody.traitImpls } targetDefPath
    exact calleeTableExcludes_of_no_callee_no_traitImpl h.notLinked h.noTraitImpl

theorem not_callChainCallBoundaryPreserved_of_not_callsHead
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {hPath : DefPath} {rest : List DefPath} {targetDefPath : DefPath}
    (hNo : bodyReachableCallsDefPath hPath callerBody = false) :
    ¬ CallChainCallBoundaryPreserved callerBody callees (hPath :: rest) targetDefPath := by
  intro h
  have hT := (bodyReachableCallsDefPath_iff _ _).2 h.chain.1
  rw [hNo] at hT
  nomatch hT

theorem not_callChainCallBoundaryPreserved_of_missing_hop
    {callerBody : CapturedMir} {callees : List CapturedMir}
    {hPath : DefPath} {rest : List DefPath} {targetDefPath : DefPath}
    (hMiss : findCallee? callees hPath = .none) :
    ¬ CallChainCallBoundaryPreserved callerBody callees (hPath :: rest) targetDefPath := by
  intro h
  obtain ⟨_, hF, _⟩ := h.chain.2
  rw [hMiss] at hF
  nomatch hF

/--
No hop of `helperChain` is dispatched by a trait implementation of the caller or
of a linked body, so `lookupCallee` cannot redirect a hop to a body other than
the one `ReachableCallChain` follows.
-/
def ChainHopsNotTraitDispatched (callerBody : CapturedMir) (callees : List CapturedMir)
    (helperChain : List DefPath) : Prop :=
  ∀ hPath, hPath ∈ helperChain →
    hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees) hPath = false

/-- Checker for `ChainHopsNotTraitDispatched`. -/
def chainHopsNotTraitDispatched (callerBody : CapturedMir) (callees : List CapturedMir)
    (helperChain : List DefPath) : Bool :=
  helperChain.all fun hPath =>
    !hasTraitImplForDefPath (callerBody.traitImpls ++ flatMapTraitImpls callees) hPath

/-- The checker decides `ChainHopsNotTraitDispatched`. -/
theorem chainHopsNotTraitDispatched_iff (callerBody : CapturedMir)
    (callees : List CapturedMir) (helperChain : List DefPath) :
    chainHopsNotTraitDispatched callerBody callees helperChain = true ↔
      ChainHopsNotTraitDispatched callerBody callees helperChain := by
  unfold chainHopsNotTraitDispatched ChainHopsNotTraitDispatched
  simp only [List.all_eq_true, Bool.not_eq_true']

/-- An empty chain has no hop to dispatch. -/
theorem chainHopsNotTraitDispatched_nil (callerBody : CapturedMir)
    (callees : List CapturedMir) : ChainHopsNotTraitDispatched callerBody callees [] :=
  fun _ hMem => nomatch hMem

/-! ## 8. Transfer Across `Anneal.Pass` Refinements -/

section PassVariance

universe v₁ v₂

variable {Obs Val : Type u} {Inp : Type w}

/--
Behavior domain of a contracted program over `Anneal.Pass` behavior sets: for
each input, the UB-closed set of projected execution prefixes. It is ordered
pointwise by inclusion.
-/
abbrev PanicBehavior (Obs Val : Type u) (Inp : Type w) : Type (max u w) :=
  Inp → BehaviorSet (ObsPrefix Obs (Outcome Val))

/-- Behavior of a tree family under the observation projection `proj`. -/
def panicBehavior {E : Effect.{u}} [FaultEffect E] (proj : EffectObs E Obs)
    (tree : Inp → ITree E (Outcome Val)) : PanicBehavior Obs Val Inp :=
  fun x => UBClosedObsPrefixes proj (tree x)

/-- Behavior semantics of a family of programs with tree semantics `sem`. -/
def panicSemantics {Prog : Type v₁} {E : Effect.{u}} [FaultEffect E]
    (proj : EffectObs E Obs) (sem : Prog → Inp → ITree E (Outcome Val)) :
    Semantics Prog (PanicBehavior Obs Val Inp) :=
  fun p => panicBehavior proj (sem p)

/--
Classifier of an execution prefix under a policy contract: a running prefix is
accepted, a completed one is classified by `PolicyOutcomeOk`, and a faulting one
is rejected.
-/
def PolicyPrefixOk (policy : AbortPolicy Inp) (x : Inp) (post : Val → Prop)
    (panicCond : Prop) : TreePrefixOutcome (Outcome Val) → Prop
  | .running => True
  | .ret out => PolicyOutcomeOk policy x post panicCond out
  | .fault => False

/--
`PanicsWithPolicyOnlyIf` as a downward-closed specification on behaviors. It
depends on outcomes only, not on the observation trace.
-/
def PanicPolicySpec (pre : Inp → Prop) (post : Inp → Val → Prop)
    (panicCond : Inp → Prop) (policy : AbortPolicy Inp) :
    Spec (PanicBehavior Obs Val Inp) where
  holds B :=
    ∀ x, pre x → ∀ p, B x p → PolicyPrefixOk policy x (post x) (panicCond x) p.outcome
  downward_closed _ _ h_ref h_high x hx p hp := h_high x hx p (h_ref x p hp)

/-- `PanicsOnlyIf` as a downward-closed specification on behaviors. -/
def PanicSpec (pre : Inp → Prop) (post : Inp → Val → Prop) (panicCond : Inp → Prop) :
    Spec (PanicBehavior Obs Val Inp) :=
  PanicPolicySpec pre post panicCond .forbidAbort

section Trees

variable {E : Effect.{u}} [FaultEffect E] {tree : Inp → ITree E (Outcome Val)}
  {pre : Inp → Prop} {post : Inp → Val → Prop} {panicCond : Inp → Prop}
  {policy : AbortPolicy Inp}

/-- The specification holds of the behavior of a tree family exactly when the contract does. -/
theorem panicPolicySpec_holds_iff (proj : EffectObs E Obs) :
    (PanicPolicySpec pre post panicCond policy).holds (panicBehavior proj tree) ↔
      PanicsWithPolicyOnlyIf tree pre post panicCond policy := by
  constructor
  · intro h x hx
    refine ⟨fun tr u hru hfu => ?_, fun tr out hr => ?_⟩
    · exact h x hx ⟨tr.filterMap proj.obsOf, .fault⟩ (Or.inl ⟨tr, u, hru, hfu, rfl⟩)
    · exact h x hx ⟨tr.filterMap proj.obsOf, .ret out⟩ (Or.inl ⟨tr, hr, rfl⟩)
  · intro h x hx p hp
    obtain ⟨hs, hRet⟩ := h x hx
    have hp' : HasObsPrefix proj (tree x) p := by
      have hEq := ubClosedObsPrefixes_eq_of_treeSafe proj hs
      exact hEq ▸ hp
    cases ho : p.outcome with
    | running => trivial
    | ret out =>
      simp only [HasObsPrefix, ho] at hp'
      obtain ⟨tr, hr, _⟩ := hp'
      exact hRet tr out hr
    | fault =>
      simp only [HasObsPrefix, ho] at hp'
      obtain ⟨tr, u, hru, hfu, _⟩ := hp'
      exact hs tr u hru hfu

/-- The specification holds of the behavior of a tree family exactly when `PanicsOnlyIf` does. -/
theorem panicSpec_holds_iff (proj : EffectObs E Obs) :
    (PanicSpec pre post panicCond).holds (panicBehavior proj tree) ↔
      PanicsOnlyIf tree pre post panicCond :=
  (panicPolicySpec_holds_iff proj).trans panicsWithPolicyOnlyIf_forbidAbort_iff

/--
Generic trigger: every input satisfying `pre` and `cond` has a completed
execution whose outcome is in `kind`. `PanicsIf`, `AbortsIf`, `FailsIf`, and
`ReturnsIf` are instances.
-/
def ReachesOutcomeIf (tree : Inp → ITree E (Outcome Val)) (pre cond : Inp → Prop)
    (kind : Outcome Val → Prop) : Prop :=
  ∀ x, pre x → cond x → ∃ tr out, ReachesRet (tree x) tr out ∧ kind out

theorem panicsIf_iff_reachesOutcomeIf {cond : Inp → Prop} :
    PanicsIf tree pre cond ↔ ReachesOutcomeIf tree pre cond (fun out => out = .panic) :=
  ⟨fun h x hx hc => (h x hx hc).elim fun tr hr => ⟨tr, _, hr, rfl⟩,
   fun h x hx hc => by
     obtain ⟨tr, out, hr, hOut⟩ := h x hx hc
     exact ⟨tr, hOut ▸ hr⟩⟩

theorem abortsIf_iff_reachesOutcomeIf {cond : Inp → Prop} :
    AbortsIf tree pre cond ↔ ReachesOutcomeIf tree pre cond (fun out => out = .abort) :=
  ⟨fun h x hx hc => (h x hx hc).elim fun tr hr => ⟨tr, _, hr, rfl⟩,
   fun h x hx hc => by
     obtain ⟨tr, out, hr, hOut⟩ := h x hx hc
     exact ⟨tr, hOut ▸ hr⟩⟩

theorem failsIf_iff_reachesOutcomeIf {cond : Inp → Prop} :
    FailsIf tree pre cond ↔
      ReachesOutcomeIf tree pre cond (fun out => out = .panic ∨ out = .abort) :=
  ⟨fun h x hx hc => (h x hx hc).elim fun tr hr =>
     hr.elim (fun hp => ⟨tr, _, hp, Or.inl rfl⟩) (fun ha => ⟨tr, _, ha, Or.inr rfl⟩),
   fun h x hx hc => by
     obtain ⟨tr, out, hr, hOut⟩ := h x hx hc
     rcases hOut with hOut | hOut
     · exact ⟨tr, Or.inl (hOut ▸ hr)⟩
     · exact ⟨tr, Or.inr (hOut ▸ hr)⟩⟩

theorem returnsIf_iff_reachesOutcomeIf {cond : Inp → Prop} :
    ReturnsIf tree pre cond ↔
      ReachesOutcomeIf tree pre cond (fun out => ∃ v, out = .normal v) :=
  ⟨fun h x hx hc => by
     obtain ⟨tr, v, hr⟩ := h x hx hc
     exact ⟨tr, _, hr, v, rfl⟩,
   fun h x hx hc => by
     obtain ⟨tr, out, hr, v, hOut⟩ := h x hx hc
     exact ⟨tr, v, hOut ▸ hr⟩⟩

end Trees

section Transfer

variable {Prog₁ : Type v₁} {Prog₂ : Type v₂}
  {E₁ E₂ : Effect.{u}} [FaultEffect E₁] [FaultEffect E₂]
  {proj₁ : EffectObs E₁ Obs} {proj₂ : EffectObs E₂ Obs}
  {sem₁ : Prog₁ → Inp → ITree E₁ (Outcome Val)}
  {sem₂ : Prog₂ → Inp → ITree E₂ (Outcome Val)}
  {p₁ : Prog₁} {p₂ : Prog₂}
  {pre : Inp → Prop} {post : Inp → Val → Prop} {panicCond : Inp → Prop}
  {policy : AbortPolicy Inp}

/--
Completed executions pull back along behavior inclusion into a fault-free tree:
if every behavior of `t₂` is a behavior of `t₁` and `t₁` is fault-free, every
outcome `t₂` reaches is reached by `t₁`.
-/
theorem exists_reachesRet_of_ubClosedObsPrefixes_le {R : Type u}
    {t₁ : ITree E₁ R} {t₂ : ITree E₂ R}
    (hLe : UBClosedObsPrefixes proj₂ t₂ ≤ UBClosedObsPrefixes proj₁ t₁)
    (hSafe : TreeSafe t₁) {tr : List (Event E₂)} {r : R} (hr : ReachesRet t₂ tr r) :
    ∃ tr', ReachesRet t₁ tr' r := by
  have h₂ : UBClosedObsPrefixes proj₂ t₂ ⟨tr.filterMap proj₂.obsOf, .ret r⟩ :=
    Or.inl ⟨tr, hr, rfl⟩
  have h₁ : HasObsPrefix proj₁ t₁ ⟨tr.filterMap proj₂.obsOf, .ret r⟩ := by
    have hEq := ubClosedObsPrefixes_eq_of_treeSafe proj₁ hSafe
    exact hEq ▸ hLe _ h₂
  obtain ⟨tr', hr', _⟩ := h₁
  exact ⟨tr', hr'⟩

/--
A trigger transfers against behavior inclusion: if the behaviors of `tree₂` are
included in those of the fault-free `tree₁` on `pre`, a trigger of `tree₂` is a
trigger of `tree₁`.
-/
theorem ReachesOutcomeIf.of_behavior_le
    {tree₁ : Inp → ITree E₁ (Outcome Val)} {tree₂ : Inp → ITree E₂ (Outcome Val)}
    {cond : Inp → Prop} {kind : Outcome Val → Prop}
    (hLe : panicBehavior proj₂ tree₂ ≤ panicBehavior proj₁ tree₁)
    (hSafe : ∀ x, pre x → TreeSafe (tree₁ x))
    (h : ReachesOutcomeIf tree₂ pre cond kind) :
    ReachesOutcomeIf tree₁ pre cond kind := by
  intro x hx hc
  obtain ⟨tr, out, hr, hKind⟩ := h x hx hc
  obtain ⟨tr', hr'⟩ := exists_reachesRet_of_ubClosedObsPrefixes_le (hLe x) (hSafe x hx) hr
  exact ⟨tr', out, hr', hKind⟩

/-! ### Only-if contracts: forward across `CompilerPass`, backward across `VerifierPass` -/

/-- A compiler pass preserves `PanicsWithPolicyOnlyIf` from source to target. -/
theorem PanicsWithPolicyOnlyIf.compilerPass_forward
    {G₁ : Spec (PanicBehavior Obs Val Inp)}
    (hPass : CompilerPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₁ id
      p₁ p₂)
    (hGuard : G₁.holds (panicSemantics proj₁ sem₁ p₁))
    (h : PanicsWithPolicyOnlyIf (sem₁ p₁) pre post panicCond policy) :
    PanicsWithPolicyOnlyIf (sem₂ p₂) pre post panicCond policy :=
  (panicPolicySpec_holds_iff proj₂).1
    (GuardedRefines.transfer hPass hGuard (PanicPolicySpec pre post panicCond policy)
      ((panicPolicySpec_holds_iff proj₁).2 h))

/-- A compiler pass preserves `PanicsOnlyIf` from source to target. -/
theorem PanicsOnlyIf.compilerPass_forward
    {G₁ : Spec (PanicBehavior Obs Val Inp)}
    (hPass : CompilerPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₁ id
      p₁ p₂)
    (hGuard : G₁.holds (panicSemantics proj₁ sem₁ p₁))
    (h : PanicsOnlyIf (sem₁ p₁) pre post panicCond) :
    PanicsOnlyIf (sem₂ p₂) pre post panicCond :=
  panicsWithPolicyOnlyIf_forbidAbort_iff.1
    (PanicsWithPolicyOnlyIf.compilerPass_forward hPass hGuard
      (panicsWithPolicyOnlyIf_forbidAbort_iff.2 h))

/-- A verifier pass reflects `PanicsWithPolicyOnlyIf` from the verified model to the program. -/
theorem PanicsWithPolicyOnlyIf.verifierPass_backward
    {G₂ : Spec (PanicBehavior Obs Val Inp)}
    (hPass : VerifierPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₂ id
      p₁ p₂)
    (hGuard : G₂.holds (panicSemantics proj₂ sem₂ p₂))
    (h : PanicsWithPolicyOnlyIf (sem₂ p₂) pre post panicCond policy) :
    PanicsWithPolicyOnlyIf (sem₁ p₁) pre post panicCond policy :=
  (panicPolicySpec_holds_iff proj₁).1
    (GuardedRefines.transfer hPass hGuard (PanicPolicySpec pre post panicCond policy)
      ((panicPolicySpec_holds_iff proj₂).2 h))

/-- A verifier pass reflects `PanicsOnlyIf` from the verified model to the program. -/
theorem PanicsOnlyIf.verifierPass_backward
    {G₂ : Spec (PanicBehavior Obs Val Inp)}
    (hPass : VerifierPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₂ id
      p₁ p₂)
    (hGuard : G₂.holds (panicSemantics proj₂ sem₂ p₂))
    (h : PanicsOnlyIf (sem₂ p₂) pre post panicCond) :
    PanicsOnlyIf (sem₁ p₁) pre post panicCond :=
  panicsWithPolicyOnlyIf_forbidAbort_iff.1
    (PanicsWithPolicyOnlyIf.verifierPass_backward hPass hGuard
      (panicsWithPolicyOnlyIf_forbidAbort_iff.2 h))

/-- An exact pass preserves `PanicsWithPolicyOnlyIf` in both directions. -/
theorem panicsWithPolicyOnlyIf_exactPass_iff
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂) :
    PanicsWithPolicyOnlyIf (sem₁ p₁) pre post panicCond policy ↔
      PanicsWithPolicyOnlyIf (sem₂ p₂) pre post panicCond policy :=
  ⟨PanicsWithPolicyOnlyIf.compilerPass_forward (hPass.toCompilerPass Spec.top) trivial,
   PanicsWithPolicyOnlyIf.verifierPass_backward (hPass.toVerifierPass Spec.top) trivial⟩

/-- An exact pass preserves `PanicsOnlyIf` in both directions. -/
theorem panicsOnlyIf_exactPass_iff
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂) :
    PanicsOnlyIf (sem₁ p₁) pre post panicCond ↔ PanicsOnlyIf (sem₂ p₂) pre post panicCond :=
  ⟨PanicsOnlyIf.compilerPass_forward (hPass.toCompilerPass Spec.top) trivial,
   PanicsOnlyIf.verifierPass_backward (hPass.toVerifierPass Spec.top) trivial⟩

/-- A compiler pass preserves `PanicsOrAbortsOnlyIf` from source to target. -/
theorem PanicsOrAbortsOnlyIf.compilerPass_forward
    {G₁ : Spec (PanicBehavior Obs Val Inp)} {abortCond : Inp → Prop}
    (hPass : CompilerPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₁ id
      p₁ p₂)
    (hGuard : G₁.holds (panicSemantics proj₁ sem₁ p₁))
    (h : PanicsOrAbortsOnlyIf (sem₁ p₁) pre post panicCond abortCond) :
    PanicsOrAbortsOnlyIf (sem₂ p₂) pre post panicCond abortCond :=
  panicsWithPolicyOnlyIf_abortOnlyIf_iff.1
    (PanicsWithPolicyOnlyIf.compilerPass_forward hPass hGuard
      (panicsWithPolicyOnlyIf_abortOnlyIf_iff.2 h))

/-- A verifier pass reflects `PanicsOrAbortsOnlyIf` from the verified model to the program. -/
theorem PanicsOrAbortsOnlyIf.verifierPass_backward
    {G₂ : Spec (PanicBehavior Obs Val Inp)} {abortCond : Inp → Prop}
    (hPass : VerifierPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₂ id
      p₁ p₂)
    (hGuard : G₂.holds (panicSemantics proj₂ sem₂ p₂))
    (h : PanicsOrAbortsOnlyIf (sem₂ p₂) pre post panicCond abortCond) :
    PanicsOrAbortsOnlyIf (sem₁ p₁) pre post panicCond abortCond :=
  panicsWithPolicyOnlyIf_abortOnlyIf_iff.1
    (PanicsWithPolicyOnlyIf.verifierPass_backward hPass hGuard
      (panicsWithPolicyOnlyIf_abortOnlyIf_iff.2 h))

/-- An exact pass preserves `PanicsOrAbortsOnlyIf` in both directions. -/
theorem panicsOrAbortsOnlyIf_exactPass_iff {abortCond : Inp → Prop}
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂) :
    PanicsOrAbortsOnlyIf (sem₁ p₁) pre post panicCond abortCond ↔
      PanicsOrAbortsOnlyIf (sem₂ p₂) pre post panicCond abortCond :=
  ⟨PanicsOrAbortsOnlyIf.compilerPass_forward (hPass.toCompilerPass Spec.top) trivial,
   PanicsOrAbortsOnlyIf.verifierPass_backward (hPass.toVerifierPass Spec.top) trivial⟩

/-- A compiler pass preserves `NeverPanics` from source to target. -/
theorem NeverPanics.compilerPass_forward
    {G₁ : Spec (PanicBehavior Obs Val Inp)}
    (hPass : CompilerPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₁ id
      p₁ p₂)
    (hGuard : G₁.holds (panicSemantics proj₁ sem₁ p₁))
    (h : NeverPanics (sem₁ p₁) pre post) :
    NeverPanics (sem₂ p₂) pre post :=
  PanicsOnlyIf.compilerPass_forward hPass hGuard h

/-- A verifier pass reflects `NeverPanics` from the verified model to the program. -/
theorem NeverPanics.verifierPass_backward
    {G₂ : Spec (PanicBehavior Obs Val Inp)}
    (hPass : VerifierPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₂ id
      p₁ p₂)
    (hGuard : G₂.holds (panicSemantics proj₂ sem₂ p₂))
    (h : NeverPanics (sem₂ p₂) pre post) :
    NeverPanics (sem₁ p₁) pre post :=
  PanicsOnlyIf.verifierPass_backward hPass hGuard h

/-- An exact pass preserves `NeverPanics` in both directions. -/
theorem neverPanics_exactPass_iff
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂) :
    NeverPanics (sem₁ p₁) pre post ↔ NeverPanics (sem₂ p₂) pre post :=
  panicsOnlyIf_exactPass_iff hPass

/-! ### Triggers: backward across `CompilerPass`, forward across `VerifierPass` -/

/--
A compiler pass reflects triggers from target to source: an outcome the target
can reach is an outcome of the fault-free source. The converse fails, because a
compiler pass may remove executions.
-/
theorem ReachesOutcomeIf.compilerPass_backward
    {G₁ : Spec (PanicBehavior Obs Val Inp)} {cond : Inp → Prop}
    {kind : Outcome Val → Prop}
    (hPass : CompilerPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₁ id
      p₁ p₂)
    (hGuard : G₁.holds (panicSemantics proj₁ sem₁ p₁))
    (hSafe : ∀ x, pre x → TreeSafe (sem₁ p₁ x))
    (h : ReachesOutcomeIf (sem₂ p₂) pre cond kind) :
    ReachesOutcomeIf (sem₁ p₁) pre cond kind :=
  ReachesOutcomeIf.of_behavior_le (hPass hGuard) hSafe h

/--
A verifier pass preserves triggers from the program to the verified model: an
outcome the program can reach is an outcome of the fault-free model.
-/
theorem ReachesOutcomeIf.verifierPass_forward
    {G₂ : Spec (PanicBehavior Obs Val Inp)} {cond : Inp → Prop}
    {kind : Outcome Val → Prop}
    (hPass : VerifierPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₂ id
      p₁ p₂)
    (hGuard : G₂.holds (panicSemantics proj₂ sem₂ p₂))
    (hSafe : ∀ x, pre x → TreeSafe (sem₂ p₂ x))
    (h : ReachesOutcomeIf (sem₁ p₁) pre cond kind) :
    ReachesOutcomeIf (sem₂ p₂) pre cond kind :=
  ReachesOutcomeIf.of_behavior_le (hPass hGuard) hSafe h

/-- `PanicsIf` transfers backward across a compiler pass with a fault-free source. -/
theorem PanicsIf.compilerPass_backward
    {G₁ : Spec (PanicBehavior Obs Val Inp)}
    (hPass : CompilerPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₁ id
      p₁ p₂)
    (hGuard : G₁.holds (panicSemantics proj₁ sem₁ p₁))
    (hSafe : ∀ x, pre x → TreeSafe (sem₁ p₁ x))
    (h : PanicsIf (sem₂ p₂) pre panicCond) :
    PanicsIf (sem₁ p₁) pre panicCond :=
  panicsIf_iff_reachesOutcomeIf.2
    (ReachesOutcomeIf.compilerPass_backward hPass hGuard hSafe
      (panicsIf_iff_reachesOutcomeIf.1 h))

/-- `AbortsIf` transfers backward across a compiler pass with a fault-free source. -/
theorem AbortsIf.compilerPass_backward
    {G₁ : Spec (PanicBehavior Obs Val Inp)} {abortCond : Inp → Prop}
    (hPass : CompilerPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₁ id
      p₁ p₂)
    (hGuard : G₁.holds (panicSemantics proj₁ sem₁ p₁))
    (hSafe : ∀ x, pre x → TreeSafe (sem₁ p₁ x))
    (h : AbortsIf (sem₂ p₂) pre abortCond) :
    AbortsIf (sem₁ p₁) pre abortCond :=
  abortsIf_iff_reachesOutcomeIf.2
    (ReachesOutcomeIf.compilerPass_backward hPass hGuard hSafe
      (abortsIf_iff_reachesOutcomeIf.1 h))

/-- `FailsIf` transfers backward across a compiler pass with a fault-free source. -/
theorem FailsIf.compilerPass_backward
    {G₁ : Spec (PanicBehavior Obs Val Inp)} {failCond : Inp → Prop}
    (hPass : CompilerPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₁ id
      p₁ p₂)
    (hGuard : G₁.holds (panicSemantics proj₁ sem₁ p₁))
    (hSafe : ∀ x, pre x → TreeSafe (sem₁ p₁ x))
    (h : FailsIf (sem₂ p₂) pre failCond) :
    FailsIf (sem₁ p₁) pre failCond :=
  failsIf_iff_reachesOutcomeIf.2
    (ReachesOutcomeIf.compilerPass_backward hPass hGuard hSafe
      (failsIf_iff_reachesOutcomeIf.1 h))

/-- `PanicsIf` transfers forward across a verifier pass with a fault-free model. -/
theorem PanicsIf.verifierPass_forward
    {G₂ : Spec (PanicBehavior Obs Val Inp)}
    (hPass : VerifierPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₂ id
      p₁ p₂)
    (hGuard : G₂.holds (panicSemantics proj₂ sem₂ p₂))
    (hSafe : ∀ x, pre x → TreeSafe (sem₂ p₂ x))
    (h : PanicsIf (sem₁ p₁) pre panicCond) :
    PanicsIf (sem₂ p₂) pre panicCond :=
  panicsIf_iff_reachesOutcomeIf.2
    (ReachesOutcomeIf.verifierPass_forward hPass hGuard hSafe
      (panicsIf_iff_reachesOutcomeIf.1 h))

/-- `AbortsIf` transfers forward across a verifier pass with a fault-free model. -/
theorem AbortsIf.verifierPass_forward
    {G₂ : Spec (PanicBehavior Obs Val Inp)} {abortCond : Inp → Prop}
    (hPass : VerifierPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₂ id
      p₁ p₂)
    (hGuard : G₂.holds (panicSemantics proj₂ sem₂ p₂))
    (hSafe : ∀ x, pre x → TreeSafe (sem₂ p₂ x))
    (h : AbortsIf (sem₁ p₁) pre abortCond) :
    AbortsIf (sem₂ p₂) pre abortCond :=
  abortsIf_iff_reachesOutcomeIf.2
    (ReachesOutcomeIf.verifierPass_forward hPass hGuard hSafe
      (abortsIf_iff_reachesOutcomeIf.1 h))

/-- `FailsIf` transfers forward across a verifier pass with a fault-free model. -/
theorem FailsIf.verifierPass_forward
    {G₂ : Spec (PanicBehavior Obs Val Inp)} {failCond : Inp → Prop}
    (hPass : VerifierPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) G₂ id
      p₁ p₂)
    (hGuard : G₂.holds (panicSemantics proj₂ sem₂ p₂))
    (hSafe : ∀ x, pre x → TreeSafe (sem₂ p₂ x))
    (h : FailsIf (sem₁ p₁) pre failCond) :
    FailsIf (sem₂ p₂) pre failCond :=
  failsIf_iff_reachesOutcomeIf.2
    (ReachesOutcomeIf.verifierPass_forward hPass hGuard hSafe
      (failsIf_iff_reachesOutcomeIf.1 h))

/-- An exact pass preserves triggers in both directions between fault-free programs. -/
theorem reachesOutcomeIf_exactPass_iff {cond : Inp → Prop} {kind : Outcome Val → Prop}
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂)
    (hSafe₁ : ∀ x, pre x → TreeSafe (sem₁ p₁ x))
    (hSafe₂ : ∀ x, pre x → TreeSafe (sem₂ p₂ x)) :
    ReachesOutcomeIf (sem₁ p₁) pre cond kind ↔ ReachesOutcomeIf (sem₂ p₂) pre cond kind :=
  ⟨ReachesOutcomeIf.verifierPass_forward (hPass.toVerifierPass Spec.top) trivial hSafe₂,
   ReachesOutcomeIf.compilerPass_backward (hPass.toCompilerPass Spec.top) trivial hSafe₁⟩

/-- An exact pass preserves `PanicsIf` in both directions between fault-free programs. -/
theorem panicsIf_exactPass_iff
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂)
    (hSafe₁ : ∀ x, pre x → TreeSafe (sem₁ p₁ x))
    (hSafe₂ : ∀ x, pre x → TreeSafe (sem₂ p₂ x)) :
    PanicsIf (sem₁ p₁) pre panicCond ↔ PanicsIf (sem₂ p₂) pre panicCond :=
  panicsIf_iff_reachesOutcomeIf.trans
    ((reachesOutcomeIf_exactPass_iff hPass hSafe₁ hSafe₂).trans
      panicsIf_iff_reachesOutcomeIf.symm)

/-- An exact pass preserves `AbortsIf` in both directions between fault-free programs. -/
theorem abortsIf_exactPass_iff {abortCond : Inp → Prop}
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂)
    (hSafe₁ : ∀ x, pre x → TreeSafe (sem₁ p₁ x))
    (hSafe₂ : ∀ x, pre x → TreeSafe (sem₂ p₂ x)) :
    AbortsIf (sem₁ p₁) pre abortCond ↔ AbortsIf (sem₂ p₂) pre abortCond :=
  abortsIf_iff_reachesOutcomeIf.trans
    ((reachesOutcomeIf_exactPass_iff hPass hSafe₁ hSafe₂).trans
      abortsIf_iff_reachesOutcomeIf.symm)

/-- An exact pass preserves `FailsIf` in both directions between fault-free programs. -/
theorem failsIf_exactPass_iff {failCond : Inp → Prop}
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂)
    (hSafe₁ : ∀ x, pre x → TreeSafe (sem₁ p₁ x))
    (hSafe₂ : ∀ x, pre x → TreeSafe (sem₂ p₂ x)) :
    FailsIf (sem₁ p₁) pre failCond ↔ FailsIf (sem₂ p₂) pre failCond :=
  failsIf_iff_reachesOutcomeIf.trans
    ((reachesOutcomeIf_exactPass_iff hPass hSafe₁ hSafe₂).trans
      failsIf_iff_reachesOutcomeIf.symm)

/-! ### Exact contracts across `ExactPass` -/

/-- An exact pass preserves `ExactPanicContract` in both directions. -/
theorem exactPanicContract_exactPass_iff
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂) :
    ExactPanicContract (sem₁ p₁) pre post panicCond ↔
      ExactPanicContract (sem₂ p₂) pre post panicCond := by
  constructor
  · rintro ⟨hOnly, hIf⟩
    have hOnly₂ := (panicsOnlyIf_exactPass_iff hPass).1 hOnly
    exact ⟨hOnly₂, PanicsIf.verifierPass_forward (hPass.toVerifierPass Spec.top) trivial
      (fun x hx => (hOnly₂ x hx).1) hIf⟩
  · rintro ⟨hOnly, hIf⟩
    have hOnly₁ := (panicsOnlyIf_exactPass_iff hPass).2 hOnly
    exact ⟨hOnly₁, PanicsIf.compilerPass_backward (hPass.toCompilerPass Spec.top) trivial
      (fun x hx => (hOnly₁ x hx).1) hIf⟩

/-- An exact pass preserves `ExactPolicyPanicContract` in both directions. -/
theorem exactPolicyPanicContract_exactPass_iff
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂) :
    ExactPolicyPanicContract (sem₁ p₁) pre post panicCond policy ↔
      ExactPolicyPanicContract (sem₂ p₂) pre post panicCond policy := by
  constructor
  · rintro ⟨hOnly, hIf, hAb⟩
    have hOnly₂ := (panicsWithPolicyOnlyIf_exactPass_iff hPass).1 hOnly
    have hSafe₂ : ∀ x, pre x → TreeSafe (sem₂ p₂ x) := fun x hx => (hOnly₂ x hx).1
    exact ⟨hOnly₂,
      PanicsIf.verifierPass_forward (hPass.toVerifierPass Spec.top) trivial hSafe₂ hIf,
      AbortsIf.verifierPass_forward (hPass.toVerifierPass Spec.top) trivial hSafe₂ hAb⟩
  · rintro ⟨hOnly, hIf, hAb⟩
    have hOnly₁ := (panicsWithPolicyOnlyIf_exactPass_iff hPass).2 hOnly
    have hSafe₁ : ∀ x, pre x → TreeSafe (sem₁ p₁ x) := fun x hx => (hOnly₁ x hx).1
    exact ⟨hOnly₁,
      PanicsIf.compilerPass_backward (hPass.toCompilerPass Spec.top) trivial hSafe₁ hIf,
      AbortsIf.compilerPass_backward (hPass.toCompilerPass Spec.top) trivial hSafe₁ hAb⟩

/-- An exact pass preserves `ExactPanicAbortContract` in both directions. -/
theorem exactPanicAbortContract_exactPass_iff {abortCond : Inp → Prop}
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂) :
    ExactPanicAbortContract (sem₁ p₁) pre post panicCond abortCond ↔
      ExactPanicAbortContract (sem₂ p₂) pre post panicCond abortCond :=
  exactPolicyPanicContract_abortOnlyIf_iff.symm.trans
    ((exactPolicyPanicContract_exactPass_iff (policy := .abortOnlyIf abortCond) hPass).trans
      exactPolicyPanicContract_abortOnlyIf_iff)

/--
An exact pass carries a total exact panic contract forward once the target
terminates on `pre`. Termination is a separate hypothesis: sets of finite
prefixes do not distinguish a tree that diverges silently from one that keeps
making progress.
-/
theorem TotalExactPanicContract.exactPass_forward
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂)
    (hTerm : TerminatesOn (sem₂ p₂) pre)
    (h : TotalExactPanicContract (sem₁ p₁) pre post panicCond) :
    TotalExactPanicContract (sem₂ p₂) pre post panicCond := by
  have hExact₂ := (exactPanicContract_exactPass_iff hPass).1 h.exact
  have hSafe₁ : ∀ x, pre x → TreeSafe (sem₁ p₁ x) := fun x hx => (h.exact.1 x hx).1
  have hSafe₂ : ∀ x, pre x → TreeSafe (sem₂ p₂ x) := fun x hx => (hExact₂.1 x hx).1
  refine ⟨hExact₂, hTerm, ?_, ?_⟩
  · exact returnsIf_iff_reachesOutcomeIf.2
      (ReachesOutcomeIf.verifierPass_forward (hPass.toVerifierPass Spec.top) trivial hSafe₂
        (returnsIf_iff_reachesOutcomeIf.1 h.returnsIf))
  · intro x hx hp tr v hr
    obtain ⟨tr', hr'⟩ :=
      exists_reachesRet_of_ubClosedObsPrefixes_le (hPass.down_refines trivial x)
        (hSafe₁ x hx) hr
    exact h.noReturnIfPanics x hx hp tr' v hr'

/--
An exact pass carries a total exact panic contract backward once the source
terminates on `pre`.
-/
theorem TotalExactPanicContract.exactPass_backward
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂)
    (hTerm : TerminatesOn (sem₁ p₁) pre)
    (h : TotalExactPanicContract (sem₂ p₂) pre post panicCond) :
    TotalExactPanicContract (sem₁ p₁) pre post panicCond := by
  have hExact₁ := (exactPanicContract_exactPass_iff hPass).2 h.exact
  have hSafe₁ : ∀ x, pre x → TreeSafe (sem₁ p₁ x) := fun x hx => (hExact₁.1 x hx).1
  have hSafe₂ : ∀ x, pre x → TreeSafe (sem₂ p₂ x) := fun x hx => (h.exact.1 x hx).1
  refine ⟨hExact₁, hTerm, ?_, ?_⟩
  · exact returnsIf_iff_reachesOutcomeIf.2
      (ReachesOutcomeIf.compilerPass_backward (hPass.toCompilerPass Spec.top) trivial hSafe₁
        (returnsIf_iff_reachesOutcomeIf.1 h.returnsIf))
  · intro x hx hp tr v hr
    obtain ⟨tr', hr'⟩ :=
      exists_reachesRet_of_ubClosedObsPrefixes_le (hPass.up_refines trivial x)
        (hSafe₂ x hx) hr
    exact h.noReturnIfPanics x hx hp tr' v hr'

/--
An exact pass carries a total exact policy contract forward once the target
terminates on `pre`.
-/
theorem TotalExactPolicyPanicContract.exactPass_forward
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂)
    (hTerm : TerminatesOn (sem₂ p₂) pre)
    (h : TotalExactPolicyPanicContract (sem₁ p₁) pre post panicCond policy) :
    TotalExactPolicyPanicContract (sem₂ p₂) pre post panicCond policy := by
  have hExact₂ := (exactPolicyPanicContract_exactPass_iff hPass).1 h.exact
  have hSafe₁ : ∀ x, pre x → TreeSafe (sem₁ p₁ x) := fun x hx => (h.exact.1 x hx).1
  have hSafe₂ : ∀ x, pre x → TreeSafe (sem₂ p₂ x) := fun x hx => (hExact₂.1 x hx).1
  refine ⟨hExact₂, hTerm, ?_, ?_⟩
  · exact returnsIf_iff_reachesOutcomeIf.2
      (ReachesOutcomeIf.verifierPass_forward (hPass.toVerifierPass Spec.top) trivial hSafe₂
        (returnsIf_iff_reachesOutcomeIf.1 h.returnsIf))
  · intro x hx tr out hr
    obtain ⟨tr', hr'⟩ :=
      exists_reachesRet_of_ubClosedObsPrefixes_le (hPass.down_refines trivial x)
        (hSafe₁ x hx) hr
    exact h.exclusive x hx tr' out hr'

/--
An exact pass carries a total exact policy contract backward once the source
terminates on `pre`.
-/
theorem TotalExactPolicyPanicContract.exactPass_backward
    (hPass : ExactPass (panicSemantics proj₁ sem₁) (panicSemantics proj₂ sem₂) id id
      p₁ p₂)
    (hTerm : TerminatesOn (sem₁ p₁) pre)
    (h : TotalExactPolicyPanicContract (sem₂ p₂) pre post panicCond policy) :
    TotalExactPolicyPanicContract (sem₁ p₁) pre post panicCond policy := by
  have hExact₁ := (exactPolicyPanicContract_exactPass_iff hPass).2 h.exact
  have hSafe₁ : ∀ x, pre x → TreeSafe (sem₁ p₁ x) := fun x hx => (hExact₁.1 x hx).1
  have hSafe₂ : ∀ x, pre x → TreeSafe (sem₂ p₂ x) := fun x hx => (h.exact.1 x hx).1
  refine ⟨hExact₁, hTerm, ?_, ?_⟩
  · exact returnsIf_iff_reachesOutcomeIf.2
      (ReachesOutcomeIf.compilerPass_backward (hPass.toCompilerPass Spec.top) trivial hSafe₁
        (returnsIf_iff_reachesOutcomeIf.1 h.returnsIf))
  · intro x hx tr out hr
    obtain ⟨tr', hr'⟩ :=
      exists_reachesRet_of_ubClosedObsPrefixes_le (hPass.up_refines trivial x)
        (hSafe₂ x hx) hr
    exact h.exclusive x hx tr' out hr'

end Transfer

/-! ### Triggers are neither downward-closed nor upward-closed -/

section NonClosure

variable {E : Effect.{u}} [FaultEffect E]

private theorem reaches_spin_inv {R : Type u} {t u : ITree E R} {tr : List (Event E)}
    (h : Reaches t tr u) (ht : t = ITree.spin) : tr = [] ∧ u = ITree.spin := by
  induction h with
  | refl => exact ⟨rfl, ht⟩
  | tau hTau _ ih =>
    rw [ht, observe_spin] at hTau
    injection hTau with hEq
    exact ih hEq.symm
  | vis hVis _ _ _ _ =>
    rw [ht, observe_spin] at hVis
    nomatch hVis

/-- The silently diverging tree has no completed execution. -/
theorem not_reachesRet_spin {R : Type u} (tr : List (Event E)) (r : R) :
    ¬ ReachesRet (ITree.spin : ITree E R) tr r := by
  rintro ⟨u, hr, hu⟩
  obtain ⟨_, hEq⟩ := reaches_spin_inv hr rfl
  rw [hEq, observe_spin] at hu
  nomatch hu

/--
Triggers are not downward-closed. The silently diverging tree refines the tree
that panics immediately (its only prefix is the empty running one), yet it never
panics: a refinement may drop the panicking execution.
-/
theorem panic_trigger_not_downward_closed (proj : EffectObs E Obs) :
    UBClosedObsPrefixes proj (ITree.spin : ITree E (Outcome Val)) ≤
        UBClosedObsPrefixes proj (ITree.ret (.panic : Outcome Val)) ∧
      (∃ tr, ReachesRet (ITree.ret (E := E) (.panic : Outcome Val)) tr .panic) ∧
      ¬ ∃ tr, ReachesRet (ITree.spin : ITree E (Outcome Val)) tr .panic := by
  refine ⟨?_, ⟨[], _, .refl _, ITree.observe_ret _⟩, fun ⟨tr, hr⟩ => not_reachesRet_spin tr _ hr⟩
  intro p hp
  have hSafe : TreeSafe (ITree.spin : ITree E (Outcome Val)) := by
    rintro tr u hr ⟨u', i, k, hTau, hObs, _⟩
    obtain ⟨_, hEq⟩ := reaches_spin_inv (reaches_trans hr (Reaches.of_tauStar hTau (.refl u'))) rfl
    rw [hEq, observe_spin] at hObs
    nomatch hObs
  have hp' : HasObsPrefix proj (ITree.spin : ITree E (Outcome Val)) p := by
    have hEq := ubClosedObsPrefixes_eq_of_treeSafe proj hSafe
    exact hEq ▸ hp
  refine Or.inl ?_
  cases ho : p.outcome with
  | running =>
    simp only [HasObsPrefix, ho] at hp' ⊢
    obtain ⟨tr, u, hr, hTrace⟩ := hp'
    obtain ⟨hNil, _⟩ := reaches_spin_inv hr rfl
    subst hNil
    exact ⟨[], _, .refl _, hTrace⟩
  | ret r =>
    simp only [HasObsPrefix, ho] at hp'
    obtain ⟨tr, hr, _⟩ := hp'
    exact False.elim (not_reachesRet_spin tr r hr)
  | fault =>
    simp only [HasObsPrefix, ho] at hp'
    obtain ⟨tr, u, hr, hf, _⟩ := hp'
    exact False.elim (hSafe tr u hr hf)

/--
Triggers are not upward-closed along UB-closed refinement. A tree that panics
immediately refines a tree that faults immediately (a fault admits every
behavior), yet the faulting tree never panics: reaching `.panic` in the
behaviors of an unsafe program says nothing about its executions.
-/
theorem panic_trigger_not_upward_closed (proj : EffectObs E Obs) (i : E.I)
    (k : E.O i → ITree E (Outcome Val)) (hFault : FaultEffect.isFault i) :
    UBClosedObsPrefixes proj (ITree.ret (.panic : Outcome Val)) ≤
        UBClosedObsPrefixes proj (ITree.vis i k) ∧
      (∃ tr, ReachesRet (ITree.ret (E := E) (.panic : Outcome Val)) tr .panic) ∧
      ¬ ∃ tr, ReachesRet (ITree.vis i k) tr .panic := by
  refine ⟨fun p _ => Or.inr ⟨[], List.nil_prefix, ?_⟩,
    ⟨[], _, .refl _, ITree.observe_ret _⟩, ?_⟩
  · exact ⟨[], ITree.vis i k, .refl _, ⟨_, i, k, .refl _, ITree.observe_vis i k, hFault⟩, rfl⟩
  · rintro ⟨tr, u, hr, hu⟩
    cases hr with
    | refl => rw [ITree.observe_vis] at hu; nomatch hu
    | tau hTau _ => rw [ITree.observe_vis] at hTau; nomatch hTau
    | vis hVis hnf _ _ =>
      rw [ITree.observe_vis] at hVis
      injection hVis with hi _
      subst hi
      exact hnf hFault

end NonClosure

end PassVariance

/-! ### Captured-MIR instance -/

/--
Trace-erased behavior semantics of captured MIR bodies on `(args, mem)` inputs
with default callee table `callees`.
-/
def mirPanicSemantics (callees : List CapturedMir := .nil) :
    Semantics CapturedMir (PanicBehavior PUnit MirReturn MirInput) :=
  panicSemantics (EffectObs.erase MirEffect PUnit) (fun body => mirStatefulTrees body callees)

/--
Trace-erased behavior semantics of handled (closed-effect) captured MIR bodies
linked against handler `hdl`.
-/
def mirHandledPanicSemantics (hdl : ExternalCallHandler)
    (callees : List CapturedMir := .nil) :
    Semantics CapturedMir (PanicBehavior PUnit MirReturn MirInput) :=
  panicSemantics (EffectObs.erase MirClosedEffect PUnit)
    (fun body => mirHandledTrees body hdl callees)

/-- A compiler pass between captured MIR bodies preserves `PanicsWithPolicyOnlyIf` forward. -/
theorem mir_panicsWithPolicyOnlyIf_compilerPass_forward {callees₁ callees₂ : List CapturedMir}
    {G₁ : Spec (PanicBehavior PUnit MirReturn MirInput)} {src tgt : CapturedMir}
    {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
    {panicCond : MirInput → Prop} {policy : AbortPolicy MirInput}
    (hPass : CompilerPass (mirPanicSemantics callees₁) (mirPanicSemantics callees₂) G₁ id
      src tgt)
    (hGuard : G₁.holds (mirPanicSemantics callees₁ src))
    (h : PanicsWithPolicyOnlyIf (mirStatefulTrees src callees₁) pre post panicCond policy) :
    PanicsWithPolicyOnlyIf (mirStatefulTrees tgt callees₂) pre post panicCond policy :=
  PanicsWithPolicyOnlyIf.compilerPass_forward
    (sem₁ := fun body => mirStatefulTrees body callees₁)
    (sem₂ := fun body => mirStatefulTrees body callees₂) hPass hGuard h

/--
A compiler pass between captured MIR bodies (for example a MIR optimization
validated per program) preserves `PanicsOnlyIf` from the source body to the
target body.
-/
theorem mir_panicsOnlyIf_compilerPass_forward {callees₁ callees₂ : List CapturedMir}
    {G₁ : Spec (PanicBehavior PUnit MirReturn MirInput)} {src tgt : CapturedMir}
    {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
    {panicCond : MirInput → Prop}
    (hPass : CompilerPass (mirPanicSemantics callees₁) (mirPanicSemantics callees₂) G₁ id
      src tgt)
    (hGuard : G₁.holds (mirPanicSemantics callees₁ src))
    (h : PanicsOnlyIf (mirStatefulTrees src callees₁) pre post panicCond) :
    PanicsOnlyIf (mirStatefulTrees tgt callees₂) pre post panicCond :=
  PanicsOnlyIf.compilerPass_forward (sem₁ := fun body => mirStatefulTrees body callees₁)
    (sem₂ := fun body => mirStatefulTrees body callees₂) hPass hGuard h

/-- A verifier pass between captured MIR bodies reflects `PanicsOnlyIf` backward. -/
theorem mir_panicsOnlyIf_verifierPass_backward {callees₁ callees₂ : List CapturedMir}
    {G₂ : Spec (PanicBehavior PUnit MirReturn MirInput)} {src tgt : CapturedMir}
    {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
    {panicCond : MirInput → Prop}
    (hPass : VerifierPass (mirPanicSemantics callees₁) (mirPanicSemantics callees₂) G₂ id
      src tgt)
    (hGuard : G₂.holds (mirPanicSemantics callees₂ tgt))
    (h : PanicsOnlyIf (mirStatefulTrees tgt callees₂) pre post panicCond) :
    PanicsOnlyIf (mirStatefulTrees src callees₁) pre post panicCond :=
  PanicsOnlyIf.verifierPass_backward (sem₁ := fun body => mirStatefulTrees body callees₁)
    (sem₂ := fun body => mirStatefulTrees body callees₂) hPass hGuard h

/--
A compiler pass between captured MIR bodies reflects `PanicsIf` from the target
body to a fault-free source body.
-/
theorem mir_panicsIf_compilerPass_backward {callees₁ callees₂ : List CapturedMir}
    {G₁ : Spec (PanicBehavior PUnit MirReturn MirInput)} {src tgt : CapturedMir}
    {pre panicCond : MirInput → Prop}
    (hPass : CompilerPass (mirPanicSemantics callees₁) (mirPanicSemantics callees₂) G₁ id
      src tgt)
    (hGuard : G₁.holds (mirPanicSemantics callees₁ src))
    (hSafe : ∀ x, pre x → TreeSafe (mirStatefulTrees src callees₁ x))
    (h : PanicsIf (mirStatefulTrees tgt callees₂) pre panicCond) :
    PanicsIf (mirStatefulTrees src callees₁) pre panicCond :=
  PanicsIf.compilerPass_backward (sem₁ := fun body => mirStatefulTrees body callees₁)
    (sem₂ := fun body => mirStatefulTrees body callees₂) hPass hGuard hSafe h

/-- A verifier pass between captured MIR bodies preserves `PanicsIf` forward. -/
theorem mir_panicsIf_verifierPass_forward {callees₁ callees₂ : List CapturedMir}
    {G₂ : Spec (PanicBehavior PUnit MirReturn MirInput)} {src tgt : CapturedMir}
    {pre panicCond : MirInput → Prop}
    (hPass : VerifierPass (mirPanicSemantics callees₁) (mirPanicSemantics callees₂) G₂ id
      src tgt)
    (hGuard : G₂.holds (mirPanicSemantics callees₂ tgt))
    (hSafe : ∀ x, pre x → TreeSafe (mirStatefulTrees tgt callees₂ x))
    (h : PanicsIf (mirStatefulTrees src callees₁) pre panicCond) :
    PanicsIf (mirStatefulTrees tgt callees₂) pre panicCond :=
  PanicsIf.verifierPass_forward (sem₁ := fun body => mirStatefulTrees body callees₁)
    (sem₂ := fun body => mirStatefulTrees body callees₂) hPass hGuard hSafe h

/--
An exact pass between captured MIR bodies preserves `ExactPanicContract` in both
directions.
-/
theorem mir_exactPanicContract_exactPass_iff {callees₁ callees₂ : List CapturedMir}
    {src tgt : CapturedMir}
    {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
    {panicCond : MirInput → Prop}
    (hPass : ExactPass (mirPanicSemantics callees₁) (mirPanicSemantics callees₂) id id
      src tgt) :
    ExactPanicContract (mirStatefulTrees src callees₁) pre post panicCond ↔
      ExactPanicContract (mirStatefulTrees tgt callees₂) pre post panicCond :=
  exactPanicContract_exactPass_iff (sem₁ := fun body => mirStatefulTrees body callees₁)
    (sem₂ := fun body => mirStatefulTrees body callees₂) hPass

/--
An exact pass between captured MIR bodies transfers `TotalExactPanicContract`
forward given target termination.
-/
theorem mir_totalExactPanicContract_exactPass_forward {callees₁ callees₂ : List CapturedMir}
    {src tgt : CapturedMir}
    {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
    {panicCond : MirInput → Prop}
    (hPass : ExactPass (mirPanicSemantics callees₁) (mirPanicSemantics callees₂) id id
      src tgt)
    (hTerm : TerminatesOn (mirStatefulTrees tgt callees₂) pre)
    (h : TotalExactPanicContract (mirStatefulTrees src callees₁) pre post panicCond) :
    TotalExactPanicContract (mirStatefulTrees tgt callees₂) pre post panicCond :=
  TotalExactPanicContract.exactPass_forward
    (sem₁ := fun body => mirStatefulTrees body callees₁)
    (sem₂ := fun body => mirStatefulTrees body callees₂) hPass hTerm h

/--
An exact pass between captured MIR bodies transfers `TotalExactPanicContract`
backward given source termination.
-/
theorem mir_totalExactPanicContract_exactPass_backward {callees₁ callees₂ : List CapturedMir}
    {src tgt : CapturedMir}
    {pre : MirInput → Prop} {post : MirInput → MirReturn → Prop}
    {panicCond : MirInput → Prop}
    (hPass : ExactPass (mirPanicSemantics callees₁) (mirPanicSemantics callees₂) id id
      src tgt)
    (hTerm : TerminatesOn (mirStatefulTrees src callees₁) pre)
    (h : TotalExactPanicContract (mirStatefulTrees tgt callees₂) pre post panicCond) :
    TotalExactPanicContract (mirStatefulTrees src callees₁) pre post panicCond :=
  TotalExactPanicContract.exactPass_backward
    (sem₁ := fun body => mirStatefulTrees body callees₁)
    (sem₂ := fun body => mirStatefulTrees body callees₂) hPass hTerm h

/-! ### Cross-effect value-outcome equivalence and `ExactPass` bridge -/

/-- Project `MirOutcome` to its return value (forgetting final `Memory` internals). -/
def mirOutcomeValue : MirOutcome → Outcome Value
  | .normal (v, _) => .normal v
  | .panic => .panic
  | .abort => .abort

/-- Value-projected interaction tree forgetting final `Memory` internals. -/
def projectMirOutcomeValue {E : Effect.{0}} (t : ITree E MirOutcome) :
    ITree E (Outcome Value) :=
  t >>= fun out => pure (mirOutcomeValue out)

private theorem filterMap_erase_eq_nil {E : Effect.{u}} (tr : List (Event E)) :
    tr.filterMap (EffectObs.erase E PUnit).obsOf = [] := by
  induction tr with
  | nil => rfl
  | cons e rest ih => exact ih

private theorem ubClosedObsPrefixes_erase_iff_of_unique {E : Effect.{u}} [FaultEffect E]
    {R : Type u} {t : ITree E R} {out : R}
    (hSafe : TreeSafe t)
    (hReach : ∃ tr, ReachesRet t tr out)
    (hUniq : ∀ tr r, ReachesRet t tr r → r = out)
    (p : ObsPrefix PUnit R) :
    UBClosedObsPrefixes (EffectObs.erase E PUnit) t p ↔
      p.trace = [] ∧ (p.outcome = .running ∨ p.outcome = .ret out) := by
  constructor
  · intro hp
    rcases hp with hHas | ⟨trF, _, hF⟩
    · cases p with
      | mk tr o =>
        cases o with
        | running =>
          obtain ⟨raw, _, _, hMap⟩ := hHas
          rw [filterMap_erase_eq_nil] at hMap
          exact ⟨hMap.symm, Or.inl rfl⟩
        | ret r =>
          obtain ⟨raw, hr, hMap⟩ := hHas
          rw [filterMap_erase_eq_nil] at hMap
          exact ⟨hMap.symm, Or.inr (congrArg TreePrefixOutcome.ret (hUniq raw r hr))⟩
        | fault =>
          obtain ⟨raw, u, hr, hf, _⟩ := hHas
          exact False.elim (hSafe raw u hr hf)
    · obtain ⟨raw, u, hr, hf, _⟩ := hF
      exact False.elim (hSafe raw u hr hf)
  · rintro ⟨hTr, hOut⟩
    cases p with
    | mk tr o =>
      simp only at hTr hOut
      subst hTr
      refine Or.inl ?_
      rcases hOut with rfl | rfl
      · exact ⟨[], t, .refl t, rfl⟩
      · obtain ⟨raw, hr⟩ := hReach
        exact ⟨raw, hr, filterMap_erase_eq_nil raw⟩

/--
Cross-effect observational equivalence under `EffectObs.erase`: any two fault-free
trees over arbitrary (possibly distinct) effects `E₁`, `E₂` that deterministically
reach the same outcome `out` have identical `UBClosedObsPrefixes`.
-/
theorem ubClosedObsPrefixes_erase_eq_of_same_unique_outcome
    {E₁ E₂ : Effect.{u}} [FaultEffect E₁] [FaultEffect E₂] {R : Type u}
    {t₁ : ITree E₁ R} {t₂ : ITree E₂ R} {out : R}
    (hSafe₁ : TreeSafe t₁) (hReach₁ : ∃ tr, ReachesRet t₁ tr out)
    (hUniq₁ : ∀ tr r, ReachesRet t₁ tr r → r = out)
    (hSafe₂ : TreeSafe t₂) (hReach₂ : ∃ tr, ReachesRet t₂ tr out)
    (hUniq₂ : ∀ tr r, ReachesRet t₂ tr r → r = out) :
    UBClosedObsPrefixes (EffectObs.erase E₁ PUnit) t₁ =
      UBClosedObsPrefixes (EffectObs.erase E₂ PUnit) t₂ := by
  funext p
  exact propext
    ((ubClosedObsPrefixes_erase_iff_of_unique hSafe₁ hReach₁ hUniq₁ p).trans
      (ubClosedObsPrefixes_erase_iff_of_unique hSafe₂ hReach₂ hUniq₂ p).symm)

/--
Cross-effect `ExactPass` bridge: when two tree families (e.g., inlined `MirEffect`
trees vs. `linkCalleeBorrowIsolatedHandler` `MirClosedEffect` trees) are
fault-free and deterministically reach the same outcome on every input `x`, they
are related by an `ExactPass` over `panicSemantics (EffectObs.erase _ PUnit)`.
-/
theorem exactPass_erase_of_same_unique_outcome
    {Prog₁ : Type v₁} {Prog₂ : Type v₂} {E₁ E₂ : Effect.{u}}
    [FaultEffect E₁] [FaultEffect E₂] {Val : Type u} {Inp : Type w}
    {sem₁ : Prog₁ → Inp → ITree E₁ (Outcome Val)}
    {sem₂ : Prog₂ → Inp → ITree E₂ (Outcome Val)}
    {p₁ : Prog₁} {p₂ : Prog₂}
    (hSame : ∀ x : Inp, ∃ out : Outcome Val,
      TreeSafe (sem₁ p₁ x) ∧ (∃ tr, ReachesRet (sem₁ p₁ x) tr out) ∧
        (∀ tr r, ReachesRet (sem₁ p₁ x) tr r → r = out) ∧
      TreeSafe (sem₂ p₂ x) ∧ (∃ tr, ReachesRet (sem₂ p₂ x) tr out) ∧
        (∀ tr r, ReachesRet (sem₂ p₂ x) tr r → r = out)) :
    ExactPass
      (panicSemantics (EffectObs.erase E₁ PUnit) sem₁)
      (panicSemantics (EffectObs.erase E₂ PUnit) sem₂)
      id id p₁ p₂ where
  down_refines _ x := by
    obtain ⟨out, hs₁, hr₁, hu₁, hs₂, hr₂, hu₂⟩ := hSame x
    have hEq := ubClosedObsPrefixes_erase_eq_of_same_unique_outcome hs₁ hr₁ hu₁ hs₂ hr₂ hu₂
    intro pref hp
    change UBClosedObsPrefixes (EffectObs.erase E₂ PUnit) (sem₂ p₂ x) pref at hp
    change UBClosedObsPrefixes (EffectObs.erase E₁ PUnit) (sem₁ p₁ x) pref
    rwa [hEq]
  up_refines _ x := by
    obtain ⟨out, hs₁, hr₁, hu₁, hs₂, hr₂, hu₂⟩ := hSame x
    have hEq := ubClosedObsPrefixes_erase_eq_of_same_unique_outcome hs₁ hr₁ hu₁ hs₂ hr₂ hu₂
    intro pref hp
    change UBClosedObsPrefixes (EffectObs.erase E₁ PUnit) (sem₁ p₁ x) pref at hp
    change UBClosedObsPrefixes (EffectObs.erase E₂ PUnit) (sem₂ p₂ x) pref
    rwa [← hEq]

/--
Lift a `DWP` proof pinning `mirOutcomeValue out = targetOut` to `TreeSafe`,
existence, and uniqueness of `ReachesRet` on `projectMirOutcomeValue t`.
-/
theorem projectMirOutcomeValue_unique_of_dwp {E : Effect.{0}} [FaultEffect E]
    {ewp : EffectWP E} [PureSoundWP ewp]
    (hNonEmpty : ∀ i : E.I, ¬ FaultEffect.isFault i → Nonempty (E.O i))
    {t : ITree E MirOutcome} {targetOut : Outcome Value}
    (hDwp : DWP ewp t (fun out _ => mirOutcomeValue out = targetOut) PUnit.unit) :
    TreeSafe (projectMirOutcomeValue t) ∧
      (∃ tr, ReachesRet (projectMirOutcomeValue t) tr targetOut) ∧
      (∀ tr r, ReachesRet (projectMirOutcomeValue t) tr r → r = targetOut) := by
  have hProj : DWP ewp (projectMirOutcomeValue t) (fun r _ => r = targetOut) PUnit.unit := by
    unfold projectMirOutcomeValue
    exact DWP.bind (DWP.mono (fun _ _ hEq => DWP.ret hEq) hDwp)
  have ⟨hSafe, hPost⟩ := dwlp_pure_adequacy (ewp := ewp) hProj.toDWLP
  obtain ⟨tr, r, hr, hEq⟩ := exists_reachesRet_of_dwp hNonEmpty hProj
  subst hEq
  exact ⟨hSafe, ⟨tr, hr⟩, hPost⟩

end Anneal.PanicContracts
