-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core
import Init.NotationExtra
import Init.SimpLemmas
import Init.Data.Nat.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Int.Basic
import Trusted.Rustc.V2026_06_01.MirAst.Types
import Trusted.Rustc.V2026_06_01.MirAst.Rvalues
import Trusted.Rustc.V2026_06_01.MirSemantics.State
import Trusted.Rustc.V2026_06_01.MirSemantics.Scalars
import Anneal.InitLemmas
import Anneal.Framework.StepWp
import Anneal.Mir.ScalarShiftLemmasV2026

/-!
# Existential / Monotone Step-Fuel & Checked-Arithmetic Cuts
(`Anneal.Generic.FuelCut`)

Standalone `theory/` (`prelude` + targeted `Init.*` +
`Trusted.Rustc.V2026_06_01.MirSemantics.Scalars` + `Anneal.Framework.StepWp`,
pure `@Nat.rec`, trust base `⊆ [propext]`) fuel-hiding weakest-precondition
combinators parameterized over `Anneal.Framework.StepWp.StepResult State Out Fault`:

1. **`@Nat.rec` Fuel & Existential Cuts (`WpUntilFuel`, `WpFuel`,
   `WpWithinFuel`, `TerminatesWithinFuel`, `UniformWpWithinFuel`,
   `StepUntilFuel`, `StepWithinFuel`, `RelStepStar`):** Defines bounded-fuel
   weakest preconditions directly via `@Nat.rec` and hides concrete step counts
   behind `∃ fuel, ...`.
2. **Sequencing, Call, Loop, & Adequacy Combinators (`bind_block`,
   `bind_uniform`, `bind_state`, `step_rel`, `det_step`, `det_done`,
   `call_bracket`, `loop_nat`, `trace_safe`):** Composes relational and
   deterministic state-predicate cuts and `Nat`-ranked loops without leaking
   fuel polynomials into theorem statements.
3. **V2026 Checked Unsigned `subWithOverflow` & Two-Step Guard Sequencing
   (`evalScalarBinOp_subWithOverflow_unsigned_ok`,
   `evalScalarBinOp_subWithOverflow_unsigned_underflow`,
   `evalScalarBinOp_subWithOverflow_unsigned_underflow_eq`,
   `WpWithinFuel.step_subWithOverflow_assert`,
   `UniformWpWithinFuel.insert_checked_block`):** Proves exact
   `evalScalarBinOp .subWithOverflow` unsigned success and underflow laws
   across all nonzero byte widths (`sz > 0`, covering `u8`/`u16`/`u32`/`u64`/
   `u128`/`usize`) and absorbs a 2-step `subWithOverflow` + `assert` guard into
   `WpWithinFuel`.
-/

namespace Anneal.Generic

open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.InitLemmas
open Anneal.Framework.StepWp
open Anneal.Mir.ScalarShiftLemmasV2026

/-! ## 1. `@Nat.rec` Relational & Deterministic Fuel Predicates -/

/-- Bounded-fuel relational weakest precondition up to cut `stop` or terminal
`post`, defined directly via `@Nat.rec`. -/
def WpUntilFuel {State Out Fault : Type}
    (step : State → StepResult State Out Fault → Prop)
    (stop : State → Prop) (post : Out → Prop)
    (fuel : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun s0 => stop s0)
    (fun _ ih s0 =>
      stop s0 ∨
        ((∃ r, step s0 r) ∧
          ∀ r, step s0 r →
            match r with
            | .step s' => ih s'
            | .done out => post out
            | .fault _ => False))
    fuel s

/-- Bounded-fuel relational total termination predicate (`stop := False`),
defined directly via `@Nat.rec`. -/
def WpFuel {State Out Fault : Type}
    (step : State → StepResult State Out Fault → Prop)
    (post : Out → Prop) (fuel : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun _ => False)
    (fun _ ih s0 =>
      (∃ r, step s0 r) ∧
        ∀ r, step s0 r →
          match r with
          | .step s' => ih s'
          | .done out => post out
          | .fault _ => False)
    fuel s

/-- Pointwise existential-fuel relational weakest precondition up to `stop`. -/
def WpWithinFuel {State Out Fault : Type}
    (step : State → StepResult State Out Fault → Prop)
    (stop : State → Prop) (post : Out → Prop) (s : State) : Prop :=
  ∃ fuel, WpUntilFuel step stop post fuel s

/-- Pointwise existential-fuel total termination (`∃ fuel, WpFuel ...`). -/
def TerminatesWithinFuel {State Out Fault : Type}
    (step : State → StepResult State Out Fault → Prop)
    (post : Out → Prop) (s : State) : Prop :=
  ∃ fuel, WpFuel step post fuel s

/-- Uniform Hoare-triple relational cut `{pre} —within fuel→ {stop | post}`:
quantifies `∃ fuel` outside `∀ s, pre s → ...` so sequential and loop cuts
compose across nondeterministic transitions constructively. -/
def UniformWpWithinFuel {State Out Fault : Type}
    (step : State → StepResult State Out Fault → Prop)
    (pre stop : State → Prop) (post : Out → Prop) : Prop :=
  ∃ fuel, ∀ s, pre s → WpUntilFuel step stop post fuel s

/-- Bounded-fuel deterministic evaluator weakest precondition up to `stop`. -/
def StepUntilFuel {State Out Fault : Type}
    (eval : State → StepResult State Out Fault)
    (stop : State → Prop) (post : Out → Prop)
    (fuel : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun s0 => stop s0)
    (fun _ ih s0 =>
      stop s0 ∨
        match eval s0 with
        | .step s' => ih s'
        | .done out => post out
        | .fault _ => False)
    fuel s

/-- Pointwise existential-fuel deterministic weakest precondition. -/
def StepWithinFuel {State Out Fault : Type}
    (eval : State → StepResult State Out Fault)
    (stop : State → Prop) (post : Out → Prop) (s : State) : Prop :=
  ∃ fuel, StepUntilFuel eval stop post fuel s

/-! ## 2. Monotonicity, Termination Equivalence, & Trace Adequacy -/

theorem WpUntilFuel.stop {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {stop : State → Prop} {post : Out → Prop} {s : State}
    (hStop : stop s) : WpWithinFuel step stop post s :=
  ⟨0, hStop⟩

theorem WpUntilFuel.mono_fuel {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {stop : State → Prop} {post : Out → Prop} :
    ∀ {f₁ f₂ : Nat} {s : State},
      f₁ ≤ f₂ →
      WpUntilFuel step stop post f₁ s →
      WpUntilFuel step stop post f₂ s
  | 0, 0, _, _, h => h
  | 0, _ + 1, _, _, h => .inl h
  | _ + 1, 0, _, hLe, _ => by nomatch hLe
  | f₁ + 1, f₂ + 1, _, _, .inl hStop => .inl hStop
  | f₁ + 1, f₂ + 1, _, hLe, .inr ⟨hEx, hAll⟩ =>
    .inr ⟨hEx, fun r hr => by
      have hR := hAll r hr
      cases r with
      | step s' =>
        exact WpUntilFuel.mono_fuel (Nat.le_of_succ_le_succ hLe) hR
      | done _ => exact hR
      | fault _ => exact hR⟩

theorem WpUntilFuel.mono {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {stop₁ stop₂ : State → Prop} {post₁ post₂ : Out → Prop}
    (hStop : ∀ s, stop₁ s → stop₂ s)
    (hPost : ∀ o, post₁ o → post₂ o) :
    ∀ {fuel : Nat} {s : State},
      WpUntilFuel step stop₁ post₁ fuel s →
      WpUntilFuel step stop₂ post₂ fuel s
  | 0, s, h => hStop s h
  | _ + 1, s, .inl h => .inl (hStop s h)
  | _ + 1, _, .inr ⟨hEx, hAll⟩ =>
    .inr ⟨hEx, fun r hr => by
      have hR := hAll r hr
      cases r with
      | step s' => exact WpUntilFuel.mono hStop hPost hR
      | done o => exact hPost o hR
      | fault _ => exact hR⟩

theorem WpWithinFuel.mono {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {stop₁ stop₂ : State → Prop} {post₁ post₂ : Out → Prop} {s : State}
    (hStop : ∀ s', stop₁ s' → stop₂ s')
    (hPost : ∀ o, post₁ o → post₂ o)
    (hWp : WpWithinFuel step stop₁ post₁ s) :
    WpWithinFuel step stop₂ post₂ s := by
  cases hWp with
  | intro fuel h => exact ⟨fuel, WpUntilFuel.mono hStop hPost h⟩

theorem wpFuel_iff_wpUntilFuel_false {State Out Fault : Type}
    (step : State → StepResult State Out Fault → Prop) (post : Out → Prop) :
    ∀ (fuel : Nat) (s : State),
      WpFuel step post fuel s ↔
        WpUntilFuel step (fun _ => False) post fuel s
  | 0, _ => Iff.rfl
  | fuel + 1, s => by
    constructor
    · intro ⟨hEx, hAll⟩
      refine .inr ⟨hEx, fun r hr => ?_⟩
      have hR := hAll r hr
      cases r with
      | step s' => exact (wpFuel_iff_wpUntilFuel_false step post fuel s').mp hR
      | done _ => exact hR
      | fault _ => exact hR
    · intro h
      cases h with
      | inl hFalse => nomatch hFalse
      | inr hStep =>
        refine ⟨hStep.1, fun r hr => ?_⟩
        have hR := hStep.2 r hr
        cases r with
        | step s' =>
          exact (wpFuel_iff_wpUntilFuel_false step post fuel s').mpr hR
        | done _ => exact hR
        | fault _ => exact hR

/-- Equivalence between `TerminatesWithinFuel` and `WpWithinFuel` at
`stop := fun _ => False`. -/
theorem terminatesWithinFuel_iff {State Out Fault : Type}
    (step : State → StepResult State Out Fault → Prop) (post : Out → Prop)
    (s : State) :
    TerminatesWithinFuel step post s ↔
      WpWithinFuel step (fun _ => False) post s := by
  constructor
  · intro ⟨fuel, h⟩
    exact ⟨fuel, (wpFuel_iff_wpUntilFuel_false step post fuel s).mp h⟩
  · intro ⟨fuel, h⟩
    exact ⟨fuel, (wpFuel_iff_wpUntilFuel_false step post fuel s).mpr h⟩

/-- Reflexive-transitive closure of `.step` transitions in `step`. -/
inductive RelStepStar {State Out Fault : Type}
    (step : State → StepResult State Out Fault → Prop) : State → State → Prop where
  | refl (s : State) : RelStepStar step s s
  | tail {s₁ s₂ s₃ : State} :
      RelStepStar step s₁ s₂ → step s₂ (.step s₃) → RelStepStar step s₁ s₃

theorem wpFuel_step_inv {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop} {post : Out → Prop} :
    ∀ {fuel : Nat} {s s' : State},
      WpFuel step post fuel s →
      step s (.step s') →
      ∃ fuel', WpFuel step post fuel' s'
  | 0, _, _, h, _ => by nomatch h
  | fuel + 1, _, s', ⟨_, hAll⟩, hStep => ⟨fuel, hAll (.step s') hStep⟩

theorem TerminatesWithinFuel.preserved_by_star {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop} {post : Out → Prop}
    {s₀ s : State}
    (hTerm : TerminatesWithinFuel step post s₀)
    (hReach : RelStepStar step s₀ s) :
    TerminatesWithinFuel step post s := by
  induction hReach with
  | refl => exact hTerm
  | tail _ hStep ih =>
    cases ih with
    | intro fuel hF => exact wpFuel_step_inv hF hStep

/-- Trace safety adequacy: from any `TerminatesWithinFuel` start state `s₀`,
every reachable state can step, never faults (`.fault k`), and satisfies `post`
on every `.done out` transition. -/
theorem TerminatesWithinFuel.trace_safe {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop} {post : Out → Prop}
    {s₀ s : State}
    (hTerm : TerminatesWithinFuel step post s₀)
    (hReach : RelStepStar step s₀ s) :
    (∃ r, step s r) ∧
      (∀ r, step s r → ∀ k, r ≠ .fault k) ∧
      (∀ out, step s (.done out) → post out) := by
  cases hTerm.preserved_by_star hReach with
  | intro fuel hF =>
    cases fuel with
    | zero => nomatch hF
    | succ _ =>
      exact ⟨hF.1,
             fun r hr k hEq => by rw [hEq] at hr; exact hF.2 (.fault k) hr,
             fun out hDone => hF.2 (.done out) hDone⟩

/-- Exact equivalence between deterministic `StepUntilFuel` at
`stop := fun _ => False` and `Anneal.Framework.StepWp.execStepOutcome` with
fault predicate `fun _ => False`. -/
theorem stepUntilFuel_false_iff_execStepOutcome {State Out Fault : Type}
    (eval : State → StepResult State Out Fault) (post : Out → Prop) :
    ∀ (fuel : Nat) (s : State),
      StepUntilFuel eval (fun _ => False) post fuel s ↔
        execStepOutcome eval post (fun _ => False) fuel s
  | 0, _ => Iff.rfl
  | fuel + 1, s => by
    dsimp only [execStepOutcome]
    rw [execStepPred_succ_iff]
    constructor
    · intro h
      cases h with
      | inl hFalse => nomatch hFalse
      | inr hStep =>
        cases hEv : eval s with
        | step s' =>
          rw [hEv] at hStep
          exact (stepUntilFuel_false_iff_execStepOutcome eval post fuel s').mp hStep
        | done _ =>
          rw [hEv] at hStep
          exact hStep
        | fault _ =>
          rw [hEv] at hStep
          exact hStep
    · intro h
      refine .inr ?_
      cases hEv : eval s with
      | step s' =>
        rw [hEv] at h
        exact (stepUntilFuel_false_iff_execStepOutcome eval post fuel s').mpr h
      | done _ =>
        rw [hEv] at h
        exact h
      | fault _ =>
        rw [hEv] at h
        exact h

/-- `StepWithinFuel eval (fun _ => False) post s` is equivalent to
`∃ fuel, execStepOutcome eval post (fun _ => False) fuel s`. -/
theorem stepWithinFuel_false_iff_exists_execStepOutcome {State Out Fault : Type}
    (eval : State → StepResult State Out Fault) (post : Out → Prop) (s : State) :
    StepWithinFuel eval (fun _ => False) post s ↔
      ∃ fuel, execStepOutcome eval post (fun _ => False) fuel s := by
  constructor
  · intro ⟨fuel, h⟩
    exact ⟨fuel, (stepUntilFuel_false_iff_execStepOutcome eval post fuel s).mp h⟩
  · intro ⟨fuel, h⟩
    exact ⟨fuel, (stepUntilFuel_false_iff_execStepOutcome eval post fuel s).mpr h⟩

/-! ## 3. Sequencing (`bind_block`), Call, & Loop Combinators -/

theorem WpUntilFuel.trans {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {mid stop : State → Prop} {post : Out → Prop} :
    ∀ {f₁ f₂ : Nat} {s : State},
      WpUntilFuel step mid post f₁ s →
      (∀ s', mid s' → WpUntilFuel step stop post f₂ s') →
      WpUntilFuel step stop post (f₁ + f₂) s
  | 0, _, s, hMid, hCont => by
    rw [Nat.zero_add]
    exact hCont s hMid
  | f₁ + 1, f₂, s, .inl hMid, hCont =>
    WpUntilFuel.mono_fuel (Nat.le_add_left f₂ (f₁ + 1)) (hCont s hMid)
  | f₁ + 1, f₂, _, .inr ⟨hEx, hAll⟩, hCont => by
    rw [Nat.succ_add]
    refine .inr ⟨hEx, fun r hr => ?_⟩
    have hR := hAll r hr
    cases r with
    | step s' => exact WpUntilFuel.trans hR hCont
    | done _ => exact hR
    | fault _ => exact hR

/-- Relational basic-block sequencing (`bind_block`): composes `{pre} → {mid}`
and `{mid} → {stop}` with zero manual fuel addition. -/
theorem UniformWpWithinFuel.bind_block {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {pre mid stop : State → Prop} {post : Out → Prop}
    (h₁ : UniformWpWithinFuel step pre mid post)
    (h₂ : UniformWpWithinFuel step mid stop post) :
    UniformWpWithinFuel step pre stop post := by
  cases h₁ with
  | intro f₁ hf₁ =>
    cases h₂ with
    | intro f₂ hf₂ =>
      exact ⟨f₁ + f₂, fun s hPre => WpUntilFuel.trans (hf₁ s hPre) hf₂⟩

/-- Compose a pointwise `WpWithinFuel` prefix with a `UniformWpWithinFuel`
continuation. -/
theorem WpWithinFuel.bind_uniform {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {mid stop : State → Prop} {post : Out → Prop} {s : State}
    (h₁ : WpWithinFuel step mid post s)
    (h₂ : UniformWpWithinFuel step mid stop post) :
    WpWithinFuel step stop post s := by
  cases h₁ with
  | intro f₁ hf₁ =>
    cases h₂ with
    | intro f₂ hf₂ =>
      exact ⟨f₁ + f₂, WpUntilFuel.trans hf₁ hf₂⟩

/-- Pointwise single-state cut (`mid := fun s' => s' = s₁`). -/
theorem WpWithinFuel.bind_state {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {stop : State → Prop} {post : Out → Prop} {s₀ s₁ : State}
    (h₁ : WpWithinFuel step (fun s' => s' = s₁) post s₀)
    (h₂ : WpWithinFuel step stop post s₁) :
    WpWithinFuel step stop post s₀ :=
  h₁.bind_uniform
    (by
      cases h₂ with
      | intro f₂ hf₂ =>
        exact ⟨f₂, fun s' hEq => by rw [hEq]; exact hf₂⟩)

/-- Single relational transition into `WpWithinFuel`. -/
theorem WpWithinFuel.step_rel {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {stop : State → Prop} {post : Out → Prop} {s : State} {mid : State → Prop}
    (hEx : ∃ r, step s r)
    (hStep : ∀ r, step s r →
      match r with
      | .step s' => mid s'
      | .done out => post out
      | .fault _ => False)
    (hCont : UniformWpWithinFuel step mid stop post) :
    WpWithinFuel step stop post s := by
  cases hCont with
  | intro fCont hfCont =>
    refine ⟨fCont + 1, .inr ⟨hEx, fun r hr => ?_⟩⟩
    have hR := hStep r hr
    cases r with
    | step s' => exact hfCont s' hR
    | done _ => exact hR
    | fault _ => exact hR

/-- Bracket a call site (`pre → atCall → postCall → stop`) without surfacing
pre-call, call, or post-call fuel constants. -/
theorem UniformWpWithinFuel.call_bracket {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {pre atCall postCall stop : State → Prop} {post : Out → Prop}
    (hPre : UniformWpWithinFuel step pre atCall post)
    (hCall : ∀ s, atCall s →
      (∃ r, step s r) ∧
        ∀ r, step s r →
          match r with
          | .step s' => postCall s'
          | .done out => post out
          | .fault _ => False)
    (hPost : UniformWpWithinFuel step postCall stop post) :
    UniformWpWithinFuel step pre stop post := by
  have hCallU : UniformWpWithinFuel step atCall postCall post :=
    ⟨1, fun s hAt => by
      have ⟨hEx, hAll⟩ := hCall s hAt
      refine .inr ⟨hEx, fun r hr => ?_⟩
      have hR := hAll r hr
      cases r with
      | step _ => exact hR
      | done _ => exact hR
      | fault _ => exact hR⟩
  exact (hPre.bind_block hCallU).bind_block hPost

/-- Ranked `Nat`-induction loop combinator for relational semantics: if `inv 0`
reaches `exitInv` within uniform fuel and each `inv (n + 1)` body iteration
reaches `inv n ∨ exitInv` within uniform body fuel (regardless of whether the
body takes `k` or `k + 2` steps after overflow-check insertion), then every
`inv n` reaches `exitInv` within fuel. -/
theorem UniformWpWithinFuel.loop_nat {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {inv : Nat → State → Prop} {exitInv : State → Prop} {post : Out → Prop}
    (hBase : UniformWpWithinFuel step (inv 0) exitInv post)
    (hStep : ∃ bodyFuel, ∀ n s, inv (n + 1) s →
      WpUntilFuel step (fun s' => inv n s' ∨ exitInv s') post bodyFuel s) :
    ∀ n, UniformWpWithinFuel step (inv n) exitInv post := by
  cases hStep with
  | intro bodyFuel hB =>
    intro n
    induction n with
    | zero => exact hBase
    | succ k ih =>
      cases ih with
      | intro fK hfK =>
        refine ⟨bodyFuel + fK, fun s hInv => ?_⟩
        exact WpUntilFuel.trans (hB k s hInv) (fun s' hOr => by
          cases hOr with
          | inl hNext => exact hfK s' hNext
          | inr hExit =>
            exact WpUntilFuel.mono_fuel (Nat.zero_le fK) hExit)

/-- Deterministic pointwise `StepWithinFuel.bind_block`: requires no uniform
fuel bound across `mid` states because `eval` is deterministic. -/
theorem StepWithinFuel.bind_block {State Out Fault : Type}
    {eval : State → StepResult State Out Fault}
    {mid stop : State → Prop} {post : Out → Prop} {s₀ : State}
    (h₁ : StepWithinFuel eval mid post s₀)
    (h₂ : ∀ s₁, mid s₁ → StepWithinFuel eval stop post s₁) :
    StepWithinFuel eval stop post s₀ := by
  cases h₁ with
  | intro f₁ hf₁ =>
    induction f₁ generalizing s₀ with
    | zero => exact h₂ s₀ hf₁
    | succ k ih =>
      cases hf₁ with
      | inl hMid => exact h₂ s₀ hMid
      | inr hStep =>
        cases hEv : eval s₀ with
        | step s' =>
          rw [hEv] at hStep
          cases ih hStep with
          | intro f₂ hf₂ =>
            refine ⟨f₂ + 1, .inr ?_⟩
            rw [hEv]
            exact hf₂
        | done out =>
          rw [hEv] at hStep
          refine ⟨1, .inr ?_⟩
          rw [hEv]
          exact hStep
        | fault _ =>
          rw [hEv] at hStep
          nomatch hStep

theorem StepWithinFuel.det_step {State Out Fault : Type}
    {eval : State → StepResult State Out Fault}
    {stop : State → Prop} {post : Out → Prop} {s s' : State}
    (hEv : eval s = .step s')
    (hNext : StepWithinFuel eval stop post s') :
    StepWithinFuel eval stop post s := by
  cases hNext with
  | intro f hf =>
    refine ⟨f + 1, .inr ?_⟩
    rw [hEv]
    exact hf

theorem StepWithinFuel.det_done {State Out Fault : Type}
    {eval : State → StepResult State Out Fault}
    {stop : State → Prop} {post : Out → Prop} {s : State} {out : Out}
    (hEv : eval s = .done out) (hPost : post out) :
    StepWithinFuel eval stop post s := by
  refine ⟨1, .inr ?_⟩
  rw [hEv]
  exact hPost

/-- Deterministic ranked `Nat` loop combinator (no uniform body-fuel hypothesis
needed). -/
theorem StepWithinFuel.loop_nat {State Out Fault : Type}
    {eval : State → StepResult State Out Fault}
    {inv : Nat → State → Prop} {exitInv : State → Prop} {post : Out → Prop}
    (hBase : ∀ s, inv 0 s → StepWithinFuel eval exitInv post s)
    (hBody : ∀ n s, inv (n + 1) s →
      StepWithinFuel eval (fun s' => inv n s' ∨ exitInv s') post s) :
    ∀ n s, inv n s → StepWithinFuel eval exitInv post s
  | 0, s, hInv => hBase s hInv
  | n + 1, s, hInv =>
    (hBody n s hInv).bind_block (fun s' hOr => by
      cases hOr with
      | inl hNext => exact StepWithinFuel.loop_nat hBase hBody n s' hNext
      | inr hExit => exact ⟨0, hExit⟩)

/-! ## 4. V2026 Checked Unsigned `subWithOverflow` & Block-Insertion Invariance -/

/-- Exact non-overflowing `evalScalarBinOp .subWithOverflow` evaluation on
unsigned integers `b ≤ a < scalarModulus sz` across all nonzero byte widths
`sz > 0` (`u8`/`u16`/`u32`/`u64`/`u128`/`usize`): produces `(a - b, 0)`. -/
theorem evalScalarBinOp_subWithOverflow_unsigned_ok {sz a b : Nat}
    (hsz : 0 < sz) (hLe : b ≤ a) (hBound : a < scalarModulus sz)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.aggregate 0 [.scalar ⟨a - b, sz⟩, .scalar ⟨0, 1⟩]) locals mem :=
  evalScalarBinOp_subWithOverflow_unsigned_of_le (Nat.ne_of_gt hsz) hBound hLe
    locals mem

/-- Exact underflowing `evalScalarBinOp .subWithOverflow` evaluation on
unsigned integers `a < b` across all nonzero byte widths `sz > 0`
(`u8`/`u16`/`u32`/`u64`/`u128`/`usize`): sets the overflow flag to `⟨1, 1⟩`
without faulting, for all `a < b` without extra upper-bound assumptions. -/
theorem evalScalarBinOp_subWithOverflow_unsigned_underflow {sz a b : Nat}
    (hsz : 0 < sz) (hLt : a < b) (locals : List LocalSlot) (mem : Memory) :
    ∃ wrapped : ScalarInt,
      wrapped.sizeBytes = sz ∧
      evalScalarBinOp .subWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
        .ok (.aggregate 0 [.scalar wrapped, .scalar ⟨1, 1⟩]) locals mem := by
  have hNe : sz ≠ 0 := Nat.ne_of_gt hsz
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hNe, nat_beq_refl sz]
  dsimp only
  rw [(nat_ble_false_iff b a).mpr hLt]
  exact ⟨_, rfl, rfl⟩

/-- Exact underflowing `evalScalarBinOp .subWithOverflow` evaluation on
unsigned integers `a < b < scalarModulus sz` across all nonzero byte widths:
the wrapped difference is exactly `scalarModulus sz - (b - a)` (two's-complement
wrap-around) and the overflow flag is `⟨1, 1⟩`. -/
theorem evalScalarBinOp_subWithOverflow_unsigned_underflow_eq {sz a b : Nat}
    (hsz : 0 < sz) (hLt : a < b) (hb : b < scalarModulus sz)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .subWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
      .ok (.aggregate 0
        [.scalar ⟨scalarModulus sz - (b - a), sz⟩, .scalar ⟨1, 1⟩]) locals mem := by
  have hNe : sz ≠ 0 := Nat.ne_of_gt hsz
  have ha : a < scalarModulus sz := Nat.lt_trans hLt hb
  have ⟨d, hbd⟩ : ∃ d, b = d + a :=
    ⟨b - a, (Nat.sub_add_cancel (Nat.le_of_lt hLt)).symm⟩
  have hdPos : 0 < d := by
    cases d with
    | zero =>
      rw [hbd, Nat.zero_add] at hLt
      exact absurd hLt (Nat.lt_irrefl a)
    | succ _ => exact Nat.zero_lt_succ _
  have hDiff : scalarModulus sz + a - b = scalarModulus sz - (b - a) := by
    rw [hbd, Nat.add_sub_cancel, Nat.add_sub_add_right]
  have hWrapLt : scalarModulus sz - (b - a) < scalarModulus sz := by
    rw [hbd, Nat.add_sub_cancel]
    exact Nat.sub_lt (scalarModulus_pos sz) hdPos
  unfold evalScalarBinOp
  rw [nat_beq_zero_false_of_ne hNe, nat_beq_refl sz]
  dsimp only
  rw [(nat_ble_false_iff b a).mpr hLt, wrapScalarBits_of_lt ha,
    wrapScalarBits_of_lt hb]
  show RvalueEvalResult.ok (.aggregate 0
      [.scalar ⟨wrapScalarBits (scalarModulus sz + a - b) (scalarModulus sz), sz⟩,
       .scalar ⟨1, 1⟩]) locals mem = _
  rw [hDiff, wrapScalarBits_of_lt hWrapLt]

/-- Checked unsigned subtraction + `assert(!ovf)` two-step combinator over
`Trusted.Rustc.V2026_06_01.MirSemantics.evalScalarBinOp`:
1. When `b ≤ a < scalarModulus sz` (`sz > 0`), `evalScalarBinOp .subWithOverflow`
   produces `(a - b, 0)`, the `assert` takes its normal branch `sOk (a - b)`
   with overflow flag `false`, and `WpWithinFuel` absorbs the 2 guard steps.
2. When `a < b` (underflow) and `post outAbort` holds, `evalScalarBinOp`
   produces `(wrapped, 1)` and `assert` cleanly aborts into `post`. -/
theorem WpWithinFuel.step_subWithOverflow_assert {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {stop : State → Prop} {post : Out → Prop}
    {sz a b : Nat} {s₀ : State}
    (locals : List LocalSlot) (mem : Memory)
    (sMid : ScalarInt → Bool → State) (sOk : Nat → State)
    (outAbort : Out)
    (hsz : 0 < sz)
    (hBoundA : a < scalarModulus sz)
    (hStepArith : ∀ sv ovfBit,
      evalScalarBinOp .subWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ locals mem false =
        .ok (.aggregate 0 [.scalar sv, .scalar ⟨ovfBit, 1⟩]) locals mem →
      (∃ r, step s₀ r) ∧
        ∀ r, step s₀ r → r = .step (sMid sv (!Nat.beq ovfBit 0)))
    (hStepAssert : ∀ sv ovf,
      (∃ r, step (sMid sv ovf) r) ∧
        ∀ r, step (sMid sv ovf) r →
          if ovf then r = .done outAbort
          else r = .step (sOk sv.bits))
    (hOkCont : b ≤ a → WpWithinFuel step stop post (sOk (a - b)))
    (hAbortOk : a < b → post outAbort) :
    WpWithinFuel step stop post s₀ := by
  cases Nat.lt_or_ge a b with
  | inr hLe =>
    have hArith :=
      evalScalarBinOp_subWithOverflow_unsigned_ok hsz hLe hBoundA locals mem
    have ⟨hEx1, hAll1⟩ := hStepArith ⟨a - b, sz⟩ 0 hArith
    have ⟨hEx2, hAll2⟩ := hStepAssert ⟨a - b, sz⟩ false
    cases hOkCont hLe with
    | intro fCont hfCont =>
      refine ⟨fCont + 2, .inr ⟨hEx1, fun r1 hr1 => ?_⟩⟩
      rw [hAll1 r1 hr1]
      refine .inr ⟨hEx2, fun r2 hr2 => ?_⟩
      have hR2 : r2 = .step (sOk (a - b)) := hAll2 r2 hr2
      rw [hR2]
      exact hfCont
  | inl hLt =>
    have ⟨sv, _, hArith⟩ :=
      evalScalarBinOp_subWithOverflow_unsigned_underflow hsz hLt locals mem
    have ⟨hEx1, hAll1⟩ := hStepArith sv 1 hArith
    have ⟨hEx2, hAll2⟩ := hStepAssert sv true
    refine ⟨2, .inr ⟨hEx1, fun r1 hr1 => ?_⟩⟩
    rw [hAll1 r1 hr1]
    refine .inr ⟨hEx2, fun r2 hr2 => ?_⟩
    have hR2 : r2 = .done outAbort := hAll2 r2 hr2
    rw [hR2]
    exact hAbortOk hLt

/-- Block-insertion invariance: replacing a direct unchecked transition
`{pre} → {mid}` with a multi-step checked-arithmetic guard block `{pre} → {mid}`
leaves the composed specification `UniformWpWithinFuel step pre stop post`
completely unchanged. -/
theorem UniformWpWithinFuel.insert_checked_block {State Out Fault : Type}
    {step : State → StepResult State Out Fault → Prop}
    {pre mid stop : State → Prop} {post : Out → Prop}
    (hGuardBlock : UniformWpWithinFuel step pre mid post)
    (hDownstream : UniformWpWithinFuel step mid stop post) :
    UniformWpWithinFuel step pre stop post :=
  hGuardBlock.bind_block hDownstream

end Anneal.Generic
