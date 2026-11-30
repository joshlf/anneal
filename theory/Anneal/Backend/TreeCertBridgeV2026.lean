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
import Init.Data.Nat.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.List.Basic
import Init.Data.Option.Basic
import Anneal.InitLemmas
import Anneal.PTree
import Anneal.Framework.StepWp
import Anneal.Hybrid
import Anneal.LinearArith
import Anneal.LinearArithIndexed
import Anneal.FarkasMirCert
import Anneal.Backend
import Anneal.Backend.TreeCert
import Anneal.Backend.TreeCert.Canaries
import Anneal.Mir.OverflowTrapRefinement
import Anneal.HybridCertBridgesV2026

/-!
# Log-Depth `TreeCert` Unified V2026_06_01 Bridges (`TreeCertBridgeV2026`)

Wires `Anneal.Backend.treeBlockOptGate` (log-depth `IdxTrie`/`BinSeq` e-graph
certificate validation) into `Anneal.HybridCertBridgesV2026`'s unified
`V2026_06_01` ecosystem (`CertifiedGate`, `withFallback`, `firstAccepted`,
`transformChunkGate`/`foldStreamPrefix`, `farkasMirGate`, `natCutIdxGate`,
`MirOutcomeRefines`, `MirExactOutcomeRefines`, and Layer 1A `ITree.toPartial`)
with zero `Classical.choice` and zero `._unsafe_rec`:

1. **Total Fallback & Gate Laws:** `treeBaselineIdentityPass` (`VerifiedPass`)
   and `treeBlockOptWithFallback` (`withFallback` over `firstAccepted`), plus
   `treeBlockOptGate_cut_sound`, `treeBlockOptGate_rejects_oversized`, and
   `treeBlockOptGate_rejects_forged`.
2. **Prefix-Safe Streaming (`foldStreamPrefix`):** `treeBlockOptChunkGate`
   (direct `TreeSourceBlockUnit` transform stream via sound `@Nat.rec` equality
   `treeSourceBlockBeq`) and `treeBlockOptIdChunkGate` (`Nat`-indexed via
   `gateComapY`), instantiating `transformStream_all_emitted_valid` and
   `transformStream_emitted_prefix`. `treeSourceBlockBeq_refl` proves the
   fuel-bounded equality reflexive on every arena within `RawTreeDepthLt 20`
   (all `idxTrieSet`-built tries), which gives the exact completeness theorem
   `treeBlockOptStream_complete_exact`; deeper arenas halt fail-closed.
3. **Exact `IdxTrie` <-> `List DagNode` Agreement & Dual-Backend Gates:**
   proves `evalTreeNode env (dagListToTrie arena) nid = evalArenaNode ...`
   (and agreement with the `TreeCert.Canaries.trieOfList` fixture builder) at
   EVERY node id for topologically ordered arenas of length `≤ 65535` (a tight
   bound: `neg_idxTrie_out_of_range_indices_alias`), and lifts
   `SourceBlockUnit` via `listToTreeSourceBlock`. `treeOrListBlockGate`
   (of type `TreeOrListBlockGate`) unifies `treeBlockOptGate` and
   `blockOptGate` over linear sources, including the cross-backend arm where a
   `BinSeq` witness certifies a LINEAR `CompiledBlockUnit` that synthesizes
   nodes `blockOptGate` cannot express. `unifiedBlockGate` additionally accepts
   NATIVE `TreeSourceBlockUnit` sources so the unified gate keeps log-depth
   scaling, with `withFallback` portfolios over both.
4. **`V2026_06_01` MIR Outcome Transport & Two-Gate Capstones:** proves
   `treeBlockOptGate_preserves_mirOutcomeRefines`,
   `treeBlockOptGate_preserves_mirExactOutcomeRefines` (with
   `unifiedBlockGate` and `treeOrListBlockGate` analogues covering every
   backend arm), and full `stepMirState` / Layer 1A `ITree.toPartial`
   transport; chains BOTH `farkasMirGate` AND `natCutIdxGate`
   (`evalScalarBinOp` overflow/underflow freedom + `.proven` `CtxFact`) with
   `treeBlockOptGate` (`srcBound` node synthesis) via `rfl` capstones for
   unchecked AND wrapping targets, at range-restricted and unrestricted
   (`any_env`) environments; lifts the `262`-node / `515`-step certificate of
   `TreeCert.Canaries` through the bridged gates; and proves negative
   counterexamples for undischarged guard elision, panic-strategy separation,
   unproven `.fuzz`/`.sorryStub` facts, and forged/oversized witnesses.
-/

namespace Anneal.Backend.TreeCertBridgeV2026

open Anneal.InitLemmas
open Anneal.PTree
open Anneal.Hybrid
open Anneal.LinearArith
open Anneal.AiPcc
open Anneal.FarkasMirCert
open Anneal.Backend
open Anneal.Mir.OverflowTrapRefinement
open Anneal.HybridCertBridgesV2026
open Trusted.Refinement
open Trusted.ITree
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics

private theorem nat_ble_false_of_lt_bridge {a b : Nat} (h : a < b) :
    Nat.ble b a = false := by
  cases hb : Nat.ble b a with
  | false => rfl
  | true => exact False.elim (Nat.not_le_of_gt h (Nat.le_of_ble_eq_true hb))

private theorem nat_lt_of_ble_false_bridge {a b : Nat}
    (h : Nat.ble b a = false) : a < b :=
  Nat.lt_of_not_le (fun hLe => by
    rw [Nat.ble_eq_true_of_le hLe] at h
    nomatch h)

/-! ## 1. Total Fallback Pass & `treeBlockOptGate` Laws -/

/-- Unmodified identity fallback pass for `TreeSourceBlockUnit`: preserves
`guards`, `arena`, and `srcRetId` unchanged, proved sound directly without
invoking `treeBlockOptGate`. -/
def treeBaselineIdentityPass :
    VerifiedPass TreeSourceBlockUnit TreeCompiledBlockUnit (fun _ => True)
      (fun src out =>
        SemRefinesUnder (TreeSourceEntryPre src)
          (evalTreeSourceBlock src)
          (evalTreeCompiledBlock src.srcBound out)) where
  run := fun src =>
    { guardsOut := src.guards
      arenaOut := src.arena
      retId := src.srcRetId }
  sound := fun src _ => semRefinesUnder_refl (TreeSourceEntryPre src) _

/-- Total portfolio optimizer combining `firstAccepted (treeBlockOptGate ...)`
with `treeBaselineIdentityPass` via `Anneal.Hybrid.withFallback`. -/
def treeBlockOptWithFallback {E : Type} (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit)
    (rs : List (RawOutcome E TreeCompiledBlockUnit
      (BinSeq (Nat × TreeStep)))) : TreeCompiledBlockUnit :=
  withFallback src (firstAccepted (treeBlockOptGate maxStepsPerNode) src rs)
    treeBaselineIdentityPass.run

/-- `treeBlockOptWithFallback` is total and unconditionally sound under
`TreeSourceEntryPre src` for ANY producer list `rs`. -/
theorem treeBlockOptWithFallback_sound {E : Type} (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit)
    (rs : List (RawOutcome E TreeCompiledBlockUnit
      (BinSeq (Nat × TreeStep)))) :
    SemRefinesUnder (TreeSourceEntryPre src)
      (evalTreeSourceBlock src)
      (evalTreeCompiledBlock src.srcBound
        (treeBlockOptWithFallback maxStepsPerNode src rs)) :=
  withFallback_firstAccepted_sound (treeBlockOptGate maxStepsPerNode) src rs
    treeBaselineIdentityPass.run True.intro treeBaselineIdentityPass.sound

/-- When every producer in `rs` is rejected, `treeBlockOptWithFallback` returns
the identity fallback block. -/
theorem treeBlockOptWithFallback_fallback_of_all_rejected {E : Type}
    (maxStepsPerNode : Nat) (src : TreeSourceBlockUnit)
    (rs : List (RawOutcome E TreeCompiledBlockUnit (BinSeq (Nat × TreeStep))))
    (hAll : ∀ r, r ∈ rs → ∀ y,
      evalGate (treeBlockOptGate maxStepsPerNode) src r ≠ .ok y) :
    treeBlockOptWithFallback maxStepsPerNode src rs =
      treeBaselineIdentityPass.run src := by
  dsimp only [treeBlockOptWithFallback]
  cases hFirst : firstAccepted (treeBlockOptGate maxStepsPerNode) src rs with
  | error _ => rfl
  | ok y =>
    have ⟨r, hMem, hEv⟩ :=
      firstAccepted_ok_mem (treeBlockOptGate maxStepsPerNode) src rs y hFirst
    exact False.elim (hAll r hMem y hEv)

/-- When the first producer supplies an accepted candidate,
`treeBlockOptWithFallback` returns that candidate directly. -/
theorem treeBlockOptWithFallback_head_accepted {E : Type}
    (maxStepsPerNode : Nat) (src : TreeSourceBlockUnit)
    (out : TreeCompiledBlockUnit) (steps : BinSeq (Nat × TreeStep))
    (rest : List (RawOutcome E TreeCompiledBlockUnit
      (BinSeq (Nat × TreeStep))))
    (hOk : evalGate (E := E) (treeBlockOptGate maxStepsPerNode) src
      (.candidate out steps) = .ok out) :
    treeBlockOptWithFallback maxStepsPerNode src
      (.candidate out steps :: rest) = out := by
  dsimp only [treeBlockOptWithFallback, firstAccepted]
  rw [firstAcceptedOpt_cons]
  dsimp only [firstAcceptedStep]
  rw [hOk]
  rfl

/-- One-`rfl` `BoolCertCut` discharge through `treeBlockOptGate`. -/
theorem treeBlockOptGate_cut_sound (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit) (out : TreeCompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (src, out, steps)) :
    SemRefinesUnder (TreeSourceEntryPre src)
      (evalTreeSourceBlock src)
      (evalTreeCompiledBlock src.srcBound out) :=
  certGateCut_sound (treeBlockOptGate maxStepsPerNode) True.intro hCut

/-- Size-bound rejection for `treeBlockOptGate` without consulting the checker.
-/
theorem treeBlockOptGate_rejects_oversized {E : Type} (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit) (out : TreeCompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hOver : maxStepsPerNode * (src.srcBound + 1) < binSeqSize steps) :
    evalGate (E := E) (treeBlockOptGate maxStepsPerNode) src
      (.candidate out steps) =
      .error (.witnessOversized (binSeqSize steps)
        (maxStepsPerNode * (src.srcBound + 1))) :=
  evalGate_rejects_oversized (treeBlockOptGate maxStepsPerNode) src out steps
    hOver

/-- Forged-certificate rejection for `treeBlockOptGate`. -/
theorem treeBlockOptGate_rejects_forged {E : Type} (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit) (out : TreeCompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hFit : binSeqSize steps ≤ maxStepsPerNode * (src.srcBound + 1))
    (hBad : (treeBlockOptGate maxStepsPerNode).check src out steps = false) :
    evalGate (E := E) (treeBlockOptGate maxStepsPerNode) src
      (.candidate out steps) = .error .rejectedByChecker := by
  dsimp only [evalGate]
  change
    (match Nat.ble (binSeqSize steps)
        (maxStepsPerNode * (src.srcBound + 1)) with
     | false =>
       Except.error (HybridErr.witnessOversized (binSeqSize steps)
         (maxStepsPerNode * (src.srcBound + 1)))
     | true =>
       match (treeBlockOptGate maxStepsPerNode).check src out steps with
       | true => Except.ok out
       | false => Except.error HybridErr.rejectedByChecker) =
      Except.error HybridErr.rejectedByChecker
  rw [Nat.ble_eq_true_of_le hFit, hBad]

/-! ## 2. Streaming `treeBlockOptChunkGate` under `foldStreamPrefix` -/

/-- Structural Boolean equality on `TrustTier` (nested match, `0`
`_sparseCasesOn`). -/
def trustTierBeq (t1 t2 : TrustTier) : Bool :=
  match t1 with
  | .proven =>
    match t2 with | .proven => true | .fuzz => false | .sorryStub => false
  | .fuzz =>
    match t2 with | .proven => false | .fuzz => true | .sorryStub => false
  | .sorryStub =>
    match t2 with | .proven => false | .fuzz => false | .sorryStub => true

theorem trustTierBeq_eq {t1 t2 : TrustTier} (h : trustTierBeq t1 t2 = true) :
    t1 = t2 := by
  cases t1 <;> cases t2 <;> first | rfl | nomatch h

theorem trustTierBeq_refl (t : TrustTier) : trustTierBeq t t = true := by
  cases t <;> rfl

/-- Structural Boolean equality on `CtxFact` (nested match, `0`
`_sparseCasesOn`). -/
def ctxFactBeq (f1 f2 : CtxFact) : Bool :=
  match f1 with
  | .ltPow2 n1 e1 =>
    match f2 with
    | .ltPow2 n2 e2 => Nat.beq n1 n2 && Nat.beq e1 e2
    | .addNoOverflow _ _ => false
    | .subNoUnderflow _ _ => false
  | .addNoOverflow a1 b1 =>
    match f2 with
    | .ltPow2 _ _ => false
    | .addNoOverflow a2 b2 => Nat.beq a1 a2 && Nat.beq b1 b2
    | .subNoUnderflow _ _ => false
  | .subNoUnderflow a1 b1 =>
    match f2 with
    | .ltPow2 _ _ => false
    | .addNoOverflow _ _ => false
    | .subNoUnderflow a2 b2 => Nat.beq a1 a2 && Nat.beq b1 b2

theorem ctxFactBeq_eq {f1 f2 : CtxFact} (h : ctxFactBeq f1 f2 = true) :
    f1 = f2 := by
  cases f1 with
  | ltPow2 n1 e1 =>
    cases f2 with
    | ltPow2 n2 e2 =>
      dsimp only [ctxFactBeq] at h
      rw [nat_eq_of_beq (bool_and_left h), nat_eq_of_beq (bool_and_right h)]
    | addNoOverflow _ _ => nomatch h
    | subNoUnderflow _ _ => nomatch h
  | addNoOverflow a1 b1 =>
    cases f2 with
    | ltPow2 _ _ => nomatch h
    | addNoOverflow a2 b2 =>
      dsimp only [ctxFactBeq] at h
      rw [nat_eq_of_beq (bool_and_left h), nat_eq_of_beq (bool_and_right h)]
    | subNoUnderflow _ _ => nomatch h
  | subNoUnderflow a1 b1 =>
    cases f2 with
    | ltPow2 _ _ => nomatch h
    | addNoOverflow _ _ => nomatch h
    | subNoUnderflow a2 b2 =>
      dsimp only [ctxFactBeq] at h
      rw [nat_eq_of_beq (bool_and_left h), nat_eq_of_beq (bool_and_right h)]

theorem ctxFactBeq_refl (f : CtxFact) : ctxFactBeq f f = true := by
  cases f with
  | ltPow2 n e =>
    dsimp only [ctxFactBeq]
    rw [Anneal.InitLemmas.nat_beq_refl n, Anneal.InitLemmas.nat_beq_refl e]
    rfl
  | addNoOverflow a b =>
    dsimp only [ctxFactBeq]
    rw [Anneal.InitLemmas.nat_beq_refl a, Anneal.InitLemmas.nat_beq_refl b]
    rfl
  | subNoUnderflow a b =>
    dsimp only [ctxFactBeq]
    rw [Anneal.InitLemmas.nat_beq_refl a, Anneal.InitLemmas.nat_beq_refl b]
    rfl

/-- Structural Boolean equality on `CandidateFact`. -/
def candidateFactBeq (c1 c2 : CandidateFact) : Bool :=
  trustTierBeq c1.tier c2.tier && ctxFactBeq c1.fact c2.fact

theorem candidateFactBeq_eq {c1 c2 : CandidateFact}
    (h : candidateFactBeq c1 c2 = true) : c1 = c2 := by
  cases c1 with
  | mk t1 f1 =>
    cases c2 with
    | mk t2 f2 =>
      dsimp only [candidateFactBeq] at h
      rw [trustTierBeq_eq (bool_and_left h), ctxFactBeq_eq (bool_and_right h)]

/-- Structural Boolean equality on `List CandidateFact` (`List.foldr`,
`0` `._unsafe_rec`). -/
def candidateFactListBeq (xs ys : List CandidateFact) : Bool :=
  List.foldr
    (fun c1 ih zs =>
      match zs with
      | [] => false
      | c2 :: zs' => candidateFactBeq c1 c2 && ih zs')
    (fun zs =>
      match zs with
      | [] => true
      | _ :: _ => false)
    xs ys

theorem candidateFactListBeq_eq :
    ∀ (xs ys : List CandidateFact), candidateFactListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | c1 :: xs', c2 :: ys', h => by
    change (candidateFactBeq c1 c2 && candidateFactListBeq xs' ys') = true at h
    rw [candidateFactBeq_eq (bool_and_left h),
        candidateFactListBeq_eq xs' ys' (bool_and_right h)]

/-- Fuel-bounded sound structural equality on `RawTree DagNode` (`@Nat.rec`,
`0` `._unsafe_rec`). Returning `false` at `fuel = 0` keeps equality sound for
every `RawTree` (any tree of depth `< fuel` satisfies reflexivity). -/
def rawTreeDagNodeBeqFuel (fuel0 : Nat) :
    IdxTrie DagNode → IdxTrie DagNode → Bool :=
  @Nat.rec (fun _ => IdxTrie DagNode → IdxTrie DagNode → Bool)
    (fun _ _ => false)
    (fun _ ih t1 t2 =>
      match t1 with
      | .leaf =>
        match t2 with
        | .leaf => true
        | .node _ _ _ => false
      | .node l1 v1 r1 =>
        match t2 with
        | .leaf => false
        | .node l2 v2 r2 =>
          optDagNodeBeq v1 v2 && ih l1 l2 && ih r1 r2)
    fuel0

theorem rawTreeDagNodeBeqFuel_eq :
    ∀ (fuel : Nat) (t1 t2 : IdxTrie DagNode),
      rawTreeDagNodeBeqFuel fuel t1 t2 = true → t1 = t2
  | 0, _, _, h => by nomatch h
  | _ + 1, .leaf, .leaf, _ => rfl
  | _ + 1, .leaf, .node _ _ _, h => by nomatch h
  | _ + 1, .node _ _ _, .leaf, h => by nomatch h
  | f + 1, .node l1 v1 r1, .node l2 v2 r2, h => by
    change (optDagNodeBeq v1 v2 &&
      rawTreeDagNodeBeqFuel f l1 l2 &&
      rawTreeDagNodeBeqFuel f r1 r2) = true at h
    have hR := rawTreeDagNodeBeqFuel_eq f r1 r2 (bool_and_right h)
    have c1 := bool_and_left h
    have hL := rawTreeDagNodeBeqFuel_eq f l1 l2 (bool_and_right c1)
    have hV := eq_of_optDagNodeBeq (bool_and_left c1)
    rw [hL, hV, hR]

/-- Sound structural equality on `TreeSourceBlockUnit` (`fuel = 20` covers all
`idxTrieSet` tries of depth `≤ 17` with headroom). -/
def treeSourceBlockBeq (s1 s2 : TreeSourceBlockUnit) : Bool :=
  guardListBeq s1.guards s2.guards &&
  rawTreeDagNodeBeqFuel 20 s1.arena s2.arena &&
  Nat.beq s1.srcBound s2.srcBound &&
  Nat.beq s1.srcRetId s2.srcRetId &&
  candidateFactListBeq s1.candidates s2.candidates

theorem treeSourceBlockBeq_eq (s1 s2 : TreeSourceBlockUnit)
    (h : treeSourceBlockBeq s1 s2 = true) : s1 = s2 := by
  cases s1 with
  | mk g1 a1 b1 r1 c1 =>
    cases s2 with
    | mk g2 a2 b2 r2 c2 =>
      dsimp only [treeSourceBlockBeq] at h
      have hC := candidateFactListBeq_eq c1 c2 (bool_and_right h)
      have q3 := bool_and_left h
      have hR := nat_eq_of_beq (bool_and_right q3)
      have q2 := bool_and_left q3
      have hB := nat_eq_of_beq (bool_and_right q2)
      have q1 := bool_and_left q2
      have hA := rawTreeDagNodeBeqFuel_eq 20 a1 a2 (bool_and_right q1)
      have hG := eq_of_guardListBeq g1 g2 (bool_and_left q1)
      rw [hG, hA, hB, hR, hC]

/-! ### Reflexivity of `treeSourceBlockBeq` on Depth-Bounded Tries

`rawTreeDagNodeBeqFuel` is fuel-bounded, so it is reflexive exactly on tries
whose depth fits the fuel. `RawTreeDepthLt` states that bound, every
`idxTrieSet`-built trie satisfies it at `18 ≤ 20`, and deeper tries are
rejected fail-closed (`neg_rawTreeDagNodeBeqFuel_deep_not_refl`). -/

/-- `RawTreeDepthLt n t`: every root-to-`.leaf` path of `t` passes through
fewer than `n` `.node`s, so a fuel-`n` traversal of `t` never exhausts its
fuel. -/
inductive RawTreeDepthLt {α : Type} : Nat → IdxTrie α → Prop where
  | leaf (n : Nat) : RawTreeDepthLt (n + 1) .leaf
  | node {n : Nat} {l r : IdxTrie α} (v : Option α)
      (hl : RawTreeDepthLt n l) (hr : RawTreeDepthLt n r) :
      RawTreeDepthLt (n + 1) (.node l v r)

theorem rawTreeDepthLt_succ {α : Type} :
    ∀ {n : Nat} {t : IdxTrie α},
      RawTreeDepthLt n t → RawTreeDepthLt (n + 1) t
  | _, _, .leaf n => .leaf (n + 1)
  | _, _, .node v hl hr =>
    .node v (rawTreeDepthLt_succ hl) (rawTreeDepthLt_succ hr)

theorem rawTreeDepthLt_add {α : Type} {n : Nat} {t : IdxTrie α}
    (h : RawTreeDepthLt n t) : ∀ k : Nat, RawTreeDepthLt (n + k) t
  | 0 => h
  | k + 1 => rawTreeDepthLt_succ (rawTreeDepthLt_add h k)

/-- `rawTreeSetFuel fuel` preserves the depth bound `fuel + 1`. -/
theorem rawTreeDepthLt_setFuel {α : Type} :
    ∀ (fuel : Nat) (t : IdxTrie α) (p : Pos) (val : α),
      RawTreeDepthLt (fuel + 1) t →
      RawTreeDepthLt (fuel + 1) (rawTreeSetFuel fuel t p val)
  | 0, _, _, _, h => h
  | f + 1, .leaf, .xH, val, _ => .node (some val) (.leaf f) (.leaf f)
  | f + 1, .leaf, .xO p', val, _ =>
    .node none (rawTreeDepthLt_setFuel f .leaf p' val (.leaf f)) (.leaf f)
  | f + 1, .leaf, .xI p', val, _ =>
    .node none (.leaf f) (rawTreeDepthLt_setFuel f .leaf p' val (.leaf f))
  | _ + 1, .node _ _ _, .xH, val, .node _ hl hr => .node (some val) hl hr
  | f + 1, .node l v _, .xO p', val, .node _ hl hr =>
    .node v (rawTreeDepthLt_setFuel f l p' val hl) hr
  | f + 1, .node _ v r, .xI p', val, .node _ hl hr =>
    .node v hl (rawTreeDepthLt_setFuel f r p' val hr)

/-- `idxTrieSet` (`fuel = 17`) preserves the depth bound `18`. -/
theorem rawTreeDepthLt_idxTrieSet {α : Type} (t : IdxTrie α) (n : Nat) (v : α)
    (h : RawTreeDepthLt 18 t) : RawTreeDepthLt 18 (idxTrieSet t n v) :=
  rawTreeDepthLt_setFuel 17 t (idxToPos16 n) v h

/-- `RawTree.make` preserves the depth bound `n + 1` of its children. -/
theorem rawTreeDepthLt_make {α : Type} {n : Nat} {l r : IdxTrie α}
    (v : Option α) (hl : RawTreeDepthLt n l) (hr : RawTreeDepthLt n r) :
    RawTreeDepthLt (n + 1) (RawTree.make l v r) := by
  cases v with
  | some x => exact .node (some x) hl hr
  | none =>
    cases l with
    | leaf =>
      cases r with
      | leaf => exact .leaf n
      | node _ _ _ => exact .node none hl hr
    | node _ _ _ => exact .node none hl hr

/-- Every top-down tabulated trie (`RawTree.tabulateGo depth`) fits depth bound
`depth + 1`, so `scale262Arena` (`depth = 9`) satisfies `RawTreeDepthLt 20`. -/
theorem rawTreeDepthLt_tabulateGo {α : Type} :
    ∀ (depth base stride : Nat) (f : Nat → Option α),
      RawTreeDepthLt (depth + 1) (RawTree.tabulateGo depth base stride f)
  | 0, _, _, _ => .leaf 0
  | d + 1, base, stride, f =>
    rawTreeDepthLt_make (f (base + stride - 1))
      (rawTreeDepthLt_tabulateGo d base (2 * stride) f)
      (rawTreeDepthLt_tabulateGo d (base + stride) (2 * stride) f)

theorem optDagNodeBeq_refl : ∀ o : Option DagNode, optDagNodeBeq o o = true
  | none => rfl
  | some d => by
    dsimp only [optDagNodeBeq]
    rw [ssaOp_beq_refl d.op, natListBeq_refl d.args]
    rfl

/-- `rawTreeDagNodeBeqFuel fuel` is reflexive on every trie within the depth
bound `fuel`. -/
theorem rawTreeDagNodeBeqFuel_refl :
    ∀ {fuel : Nat} {t : IdxTrie DagNode},
      RawTreeDepthLt fuel t → rawTreeDagNodeBeqFuel fuel t t = true
  | _, _, .leaf _ => rfl
  | _, _, .node (n := n) (l := l) (r := r) v hl hr => by
    change (optDagNodeBeq v v &&
      rawTreeDagNodeBeqFuel n l l &&
      rawTreeDagNodeBeqFuel n r r) = true
    rw [optDagNodeBeq_refl v, rawTreeDagNodeBeqFuel_refl hl,
        rawTreeDagNodeBeqFuel_refl hr]
    rfl

theorem guardCondBeq_refl : ∀ g : GuardCond, GuardCond.beq g g = true
  | .addNoOverflow a b => by
    dsimp only [GuardCond.beq]
    rw [Anneal.InitLemmas.nat_beq_refl a, Anneal.InitLemmas.nat_beq_refl b]
    rfl
  | .subNoUnderflow a b => by
    dsimp only [GuardCond.beq]
    rw [Anneal.InitLemmas.nat_beq_refl a, Anneal.InitLemmas.nat_beq_refl b]
    rfl
  | .shiftLt64 a => Anneal.InitLemmas.nat_beq_refl a
  | .ltPow2 n e => by
    dsimp only [GuardCond.beq]
    rw [Anneal.InitLemmas.nat_beq_refl n, Anneal.InitLemmas.nat_beq_refl e]
    rfl

theorem guardListBeq_refl : ∀ gs : List GuardCond, guardListBeq gs gs = true
  | [] => rfl
  | g :: gs => by
    change (GuardCond.beq g g && guardListBeq gs gs) = true
    rw [guardCondBeq_refl g, guardListBeq_refl gs]
    rfl

theorem candidateFactBeq_refl (c : CandidateFact) :
    candidateFactBeq c c = true := by
  dsimp only [candidateFactBeq]
  rw [trustTierBeq_refl c.tier, ctxFactBeq_refl c.fact]
  rfl

theorem candidateFactListBeq_refl :
    ∀ xs : List CandidateFact, candidateFactListBeq xs xs = true
  | [] => rfl
  | c :: xs => by
    change (candidateFactBeq c c && candidateFactListBeq xs xs) = true
    rw [candidateFactBeq_refl c, candidateFactListBeq_refl xs]
    rfl

/-- `treeSourceBlockBeq` is reflexive on every source whose arena fits the
`fuel = 20` depth bound, which includes every arena built from `.leaf` by
`idxTrieSet` (`rawTreeDepthLt_idxTrieSet`). -/
theorem treeSourceBlockBeq_refl (s : TreeSourceBlockUnit)
    (hDepth : RawTreeDepthLt 20 s.arena) : treeSourceBlockBeq s s = true := by
  dsimp only [treeSourceBlockBeq]
  rw [guardListBeq_refl s.guards, rawTreeDagNodeBeqFuel_refl hDepth,
      Anneal.InitLemmas.nat_beq_refl s.srcBound,
      Anneal.InitLemmas.nat_beq_refl s.srcRetId,
      candidateFactListBeq_refl s.candidates]
  rfl

/-- Left spine of `n` empty `.node`s (`@Nat.rec`, `0` `._unsafe_rec`). -/
def leftSpineTrie (n : Nat) : IdxTrie DagNode :=
  @Nat.rec (fun _ => IdxTrie DagNode) .leaf (fun _ ih => .node ih none .leaf) n

/-- The depth bound is necessary: `rawTreeDagNodeBeqFuel 20` accepts the
depth-`19` spine but rejects the depth-`20` spine even against itself, so
`treeBlockOptChunkGate` halts fail-closed (never unsoundly) on over-deep
arenas. -/
theorem neg_rawTreeDagNodeBeqFuel_deep_not_refl :
    rawTreeDagNodeBeqFuel 20 (leftSpineTrie 19) (leftSpineTrie 19) = true ∧
    rawTreeDagNodeBeqFuel 20 (leftSpineTrie 20) (leftSpineTrie 20) = false :=
  ⟨rfl, rfl⟩

/-- Prefix-safe streaming chunk gate directly over `TreeSourceBlockUnit` via
`Anneal.HybridCertBridgesV2026.transformChunkGate`. -/
def treeBlockOptChunkGate (maxStepsPerNode : Nat) :
    CertifiedGate (Unit × TreeSourceBlockUnit)
      (Unit × (TreeSourceBlockUnit × TreeCompiledBlockUnit))
      (BinSeq (Nat × TreeStep))
      (fun _ => True)
      (fun _ sxy =>
        True ∧
        SemRefinesUnder (TreeSourceEntryPre sxy.2.1)
          (evalTreeSourceBlock sxy.2.1)
          (evalTreeCompiledBlock sxy.2.1.srcBound sxy.2.2)) :=
  transformChunkGate (treeBlockOptGate maxStepsPerNode)
    treeSourceBlockBeq treeSourceBlockBeq_eq

/-- Every `(src, out)` pair emitted by `foldStreamPrefix` through
`treeBlockOptChunkGate` satisfies `SemRefinesUnder (TreeSourceEntryPre src)`,
even if the stream halts early (`transformStream_all_emitted_valid`). -/
theorem treeBlockOptStream_all_emitted_valid {E : Type}
    (maxStepsPerNode : Nat)
    (pChunk : Unit → TreeSourceBlockUnit →
      RawOutcome E (Unit × (TreeSourceBlockUnit × TreeCompiledBlockUnit))
        (BinSeq (Nat × TreeStep)))
    (us : List TreeSourceBlockUnit) :
    ∀ xy, xy ∈ (foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate maxStepsPerNode) pChunk () us).1 →
      SemRefinesUnder (TreeSourceEntryPre xy.1)
        (evalTreeSourceBlock xy.1)
        (evalTreeCompiledBlock xy.1.srcBound xy.2) :=
  transformStream_all_emitted_valid (treeBlockOptGate maxStepsPerNode)
    treeSourceBlockBeq treeSourceBlockBeq_eq pChunk us

/-- Exact prefix-and-halt characterization for `treeBlockOptChunkGate` under
`foldStreamPrefix` for ANY producer (`transformStream_emitted_prefix`). -/
theorem treeBlockOptStream_emitted_prefix {E : Type}
    (maxStepsPerNode : Nat)
    (pChunk : Unit → TreeSourceBlockUnit →
      RawOutcome E (Unit × (TreeSourceBlockUnit × TreeCompiledBlockUnit))
        (BinSeq (Nat × TreeStep)))
    (us : List TreeSourceBlockUnit) :
    ∃ rest : List TreeSourceBlockUnit,
      us = ((foldStreamPrefix (AccInv := fun _ => True)
        (ValidChunk := fun p =>
          SemRefinesUnder (TreeSourceEntryPre p.1)
            (evalTreeSourceBlock p.1)
            (evalTreeCompiledBlock p.1.srcBound p.2))
        (treeBlockOptChunkGate maxStepsPerNode) pChunk () us).1.map Prod.fst) ++
        rest ∧
      ((foldStreamPrefix (AccInv := fun _ => True)
        (ValidChunk := fun p =>
          SemRefinesUnder (TreeSourceEntryPre p.1)
            (evalTreeSourceBlock p.1)
            (evalTreeCompiledBlock p.1.srcBound p.2))
        (treeBlockOptChunkGate maxStepsPerNode) pChunk () us).2 = none →
        rest = []) ∧
      (∀ e, (foldStreamPrefix (AccInv := fun _ => True)
        (ValidChunk := fun p =>
          SemRefinesUnder (TreeSourceEntryPre p.1)
            (evalTreeSourceBlock p.1)
            (evalTreeCompiledBlock p.1.srcBound p.2))
        (treeBlockOptChunkGate maxStepsPerNode) pChunk () us).2 = some e →
        ∃ u rest', rest = u :: rest' ∧
          evalGate (treeBlockOptChunkGate maxStepsPerNode) ((), u)
            (pChunk () u) = .error e) :=
  transformStream_emitted_prefix (treeBlockOptGate maxStepsPerNode)
    treeSourceBlockBeq treeSourceBlockBeq_eq pChunk us

/-- Exact full-list completeness for `transformChunkGate` when `beqX` is
reflexive on the stream's OWN inputs (weaker than the global reflexivity
required by `transformStream_complete_exact`). -/
theorem transformStream_complete_exact_of_mem_refl {X Y W E : Type}
    {Spec : X → Y → Prop} (g : CertifiedGate X Y W (fun _ => True) Spec)
    (beqX : X → X → Bool) (hBeq : ∀ x y, beqX x y = true → x = y)
    (entryOf : X → Option (Y × W)) (yOf : X → Y) (eMissing : E) :
    ∀ us : List X,
      (∀ x, x ∈ us → beqX x x = true ∧
        ∃ w, entryOf x = some (yOf x, w) ∧
          gateCheckBounded g (x, yOf x, w) = true) →
      foldStreamPrefix (AccInv := fun _ => True)
        (ValidChunk := fun p => Spec p.1 p.2)
        (transformChunkGate g beqX hBeq)
        (transformTableProducer entryOf eMissing) () us =
        (us.map (fun x => (x, yOf x)), none)
  | [], _ => rfl
  | u :: us, hAll => by
    have ⟨hRefl, w, hEnt, hChk⟩ := hAll u (List.Mem.head _)
    have hChk' : (Nat.ble (g.wSize w) (g.maxWitness u) && g.check u (yOf u) w) =
        true := hChk
    have hCheck : (beqX u u && g.check u (yOf u) w) = true := by
      rw [hRefl, bool_and_right hChk']
      rfl
    have hEv :
        evalGate (transformChunkGate g beqX hBeq) ((), u)
          (transformTableProducer entryOf eMissing () u) =
          .ok ((), (u, yOf u)) := by
      dsimp only [transformTableProducer]
      rw [hEnt]
      exact (evalGate_candidate_ok_iff
        (transformChunkGate g beqX hBeq) ((), u) ((), (u, yOf u)) w
        ((), (u, yOf u))).2
        ⟨rfl, Nat.le_of_ble_eq_true (bool_and_left hChk'), hCheck⟩
    rw [foldStreamPrefix_cons, hEv]
    dsimp only [List.map]
    rw [transformStream_complete_exact_of_mem_refl g beqX hBeq entryOf yOf
      eMissing us (fun x hMem => hAll x (List.Mem.tail _ hMem))]

/-- Exact completeness for the direct `treeBlockOptChunkGate` stream: when
every source in `us` has an arena within the `fuel = 20` equality depth bound
and a table entry accepted by `treeBlockOptGate`, the stream completes with
`err = none` and emits exactly `us.map (fun s => (s, yOf s))`. -/
theorem treeBlockOptStream_complete_exact {E : Type} (maxStepsPerNode : Nat)
    (entryOf : TreeSourceBlockUnit →
      Option (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)))
    (yOf : TreeSourceBlockUnit → TreeCompiledBlockUnit) (eMissing : E)
    (us : List TreeSourceBlockUnit)
    (hAll : ∀ s, s ∈ us → RawTreeDepthLt 20 s.arena ∧
      ∃ w, entryOf s = some (yOf s, w) ∧
        gateCheckBounded (treeBlockOptGate maxStepsPerNode) (s, yOf s, w) =
          true) :
    foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate maxStepsPerNode)
      (transformTableProducer entryOf eMissing) () us =
      (us.map (fun s => (s, yOf s)), none) :=
  transformStream_complete_exact_of_mem_refl
    (treeBlockOptGate maxStepsPerNode) treeSourceBlockBeq treeSourceBlockBeq_eq
    entryOf yOf eMissing us
    (fun s hMem =>
      ⟨treeSourceBlockBeq_refl s (hAll s hMem).1, (hAll s hMem).2⟩)

/-- `Nat`-indexed streaming chunk gate for `treeBlockOptGate` using `gateComapY`
and `O(1)` `Nat.beq` key checks (handles arbitrarily deep tries). -/
def treeBlockOptIdChunkGate (maxStepsPerNode : Nat)
    (blockOf : Nat → TreeSourceBlockUnit) :
    CertifiedGate (Unit × Nat) (Unit × (Nat × TreeCompiledBlockUnit))
      (BinSeq (Nat × TreeStep))
      (fun _ => True)
      (fun _ sxy =>
        True ∧
        SemRefinesUnder (TreeSourceEntryPre (blockOf sxy.2.1))
          (evalTreeSourceBlock (blockOf sxy.2.1))
          (evalTreeCompiledBlock (blockOf sxy.2.1).srcBound sxy.2.2)) :=
  transformChunkGate (gateComapY blockOf (treeBlockOptGate maxStepsPerNode))
    Nat.beq (fun _ _ h => nat_eq_of_beq h)

theorem treeBlockOptIdStream_all_emitted_valid {E : Type}
    (maxStepsPerNode : Nat) (blockOf : Nat → TreeSourceBlockUnit)
    (pChunk : Unit → Nat →
      RawOutcome E (Unit × (Nat × TreeCompiledBlockUnit))
        (BinSeq (Nat × TreeStep)))
    (ids : List Nat) :
    ∀ xy, xy ∈ (foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre (blockOf p.1))
          (evalTreeSourceBlock (blockOf p.1))
          (evalTreeCompiledBlock (blockOf p.1).srcBound p.2))
      (treeBlockOptIdChunkGate maxStepsPerNode blockOf) pChunk () ids).1 →
      SemRefinesUnder (TreeSourceEntryPre (blockOf xy.1))
        (evalTreeSourceBlock (blockOf xy.1))
        (evalTreeCompiledBlock (blockOf xy.1).srcBound xy.2) :=
  transformStream_all_emitted_valid
    (gateComapY blockOf (treeBlockOptGate maxStepsPerNode))
    Nat.beq (fun _ _ h => nat_eq_of_beq h) pChunk ids

theorem treeBlockOptIdStream_complete_exact {E : Type}
    (maxStepsPerNode : Nat) (blockOf : Nat → TreeSourceBlockUnit)
    (entryOf : Nat → Option (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)))
    (yOf : Nat → TreeCompiledBlockUnit) (eMissing : E)
    (ids : List Nat)
    (hAll : ∀ i, i ∈ ids → ∃ w, entryOf i = some (yOf i, w) ∧
      gateCheckBounded (treeBlockOptGate maxStepsPerNode)
        (blockOf i, yOf i, w) = true) :
    foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre (blockOf p.1))
          (evalTreeSourceBlock (blockOf p.1))
          (evalTreeCompiledBlock (blockOf p.1).srcBound p.2))
      (treeBlockOptIdChunkGate maxStepsPerNode blockOf)
      (transformTableProducer entryOf eMissing) () ids =
      (ids.map (fun i => (i, yOf i)), none) :=
  transformStream_complete_exact
    (gateComapY blockOf (treeBlockOptGate maxStepsPerNode))
    Nat.beq (fun _ _ h => nat_eq_of_beq h) Anneal.InitLemmas.nat_beq_refl
    entryOf yOf eMissing ids hAll

/-! ## 3. Exact `IdxTrie` <-> `List DagNode` Agreement & Dual-Backend Gate -/

/-- Populate an `IdxTrie DagNode` from a `List DagNode` at indices
`idx0, idx0 + 1, ...` (`List.foldr`, `0` `._unsafe_rec`). -/
def dagListToTrieAux (ds0 : List DagNode) (idx0 : Nat)
    (t0 : IdxTrie DagNode) : IdxTrie DagNode :=
  List.foldr (fun d ih idx t => ih (idx + 1) (idxTrieSet t idx d))
    (fun _ t => t) ds0 idx0 t0

/-- Convert a linear `List DagNode` arena into a `0`-based `IdxTrie DagNode`.
-/
def dagListToTrie (arena : List DagNode) : IdxTrie DagNode :=
  dagListToTrieAux arena 0 .leaf

/-- Pair each element of a list with its index starting at `idx0`
(`List.foldr`, `0` `._unsafe_rec`). -/
def listIndexPairsAux {α : Type} (xs0 : List α) (idx0 : Nat) :
    List (Nat × α) :=
  List.foldr (fun x ih idx => (idx, x) :: ih (idx + 1)) (fun _ => []) xs0 idx0

theorem dagListToTrieAux_eq_foldl :
    ∀ (ds : List DagNode) (idx : Nat) (t : IdxTrie DagNode),
      dagListToTrieAux ds idx t =
        List.foldl (fun acc p => idxTrieSet acc p.1 p.2) t
          (listIndexPairsAux ds idx)
  | [], _, _ => rfl
  | d :: rest, idx, t =>
    dagListToTrieAux_eq_foldl rest (idx + 1) (idxTrieSet t idx d)

/-- `dagListToTrie` agrees identically with the `TreeCert.Canaries` fixture
builder `trieOfList` applied to `listIndexPairsAux arena 0`. -/
theorem dagListToTrie_eq_trieOfList (arena : List DagNode) :
    dagListToTrie arena =
      TreeCert.Canaries.trieOfList (listIndexPairsAux arena 0) :=
  dagListToTrieAux_eq_foldl arena 0 .leaf

theorem rawTreeDepthLt_dagListToTrieAux :
    ∀ (ds : List DagNode) (idx : Nat) (t : IdxTrie DagNode),
      RawTreeDepthLt 18 t → RawTreeDepthLt 18 (dagListToTrieAux ds idx t)
  | [], _, _, h => h
  | d :: rest, idx, t, h =>
    rawTreeDepthLt_dagListToTrieAux rest (idx + 1) (idxTrieSet t idx d)
      (rawTreeDepthLt_idxTrieSet t idx d h)

/-- Every lifted linear arena fits the `fuel = 20` equality depth bound, so
`treeSourceBlockBeq` is reflexive on every `listToTreeSourceBlock` source. -/
theorem rawTreeDepthLt_dagListToTrie (arena : List DagNode) :
    RawTreeDepthLt 20 (dagListToTrie arena) :=
  rawTreeDepthLt_add
    (rawTreeDepthLt_dagListToTrieAux arena 0 .leaf (.leaf 17)) 2

theorem idxTrieGet_dagListToTrieAux :
    ∀ (ds : List DagNode) (idx : Nat) (t : IdxTrie DagNode),
      idx + ds.length ≤ 65535 →
      ∀ (k : Nat),
        idxTrieGet (dagListToTrieAux ds idx t) k =
          match Nat.ble idx k with
          | false => idxTrieGet t k
          | true =>
            match listNthOpt ds (k - idx) with
            | some d => some d
            | none => idxTrieGet t k
  | [], idx, t, _, k => by
    dsimp only [dagListToTrieAux, List.foldr]
    cases Nat.ble idx k <;> rfl
  | d :: rest, idx, t, hBound, k => by
    have hIdxLt : idx < 65535 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos rest.length))
        hBound
    have hRestBound : (idx + 1) + rest.length ≤ 65535 := by
      rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
      exact hBound
    have ih := idxTrieGet_dagListToTrieAux rest (idx + 1)
      (idxTrieSet t idx d) hRestBound k
    change idxTrieGet (dagListToTrieAux rest (idx + 1) (idxTrieSet t idx d)) k
      = _
    rw [ih]
    cases hLe : Nat.ble idx k with
    | false =>
      have hKLt : k < idx := nat_lt_of_ble_false_bridge hLe
      have hLe1 : Nat.ble (idx + 1) k = false :=
        nat_ble_false_of_lt_bridge (Nat.lt_succ_of_lt hKLt)
      rw [hLe1]
      exact idxTrieGet_set_other_of_lt t d hIdxLt (Nat.ne_of_gt hKLt)
    | true =>
      have hIdxLe : idx ≤ k := Nat.le_of_ble_eq_true hLe
      cases Nat.eq_or_lt_of_le hIdxLe with
      | inl hEq =>
        rw [← hEq]
        have hLe1 : Nat.ble (idx + 1) idx = false :=
          nat_ble_false_of_lt_bridge (Nat.lt_succ_self idx)
        rw [hLe1, Nat.sub_self]
        exact idxTrieGet_set_same t idx d
      | inr hLt =>
        have hSuccLe : idx + 1 ≤ k := hLt
        rw [Nat.ble_eq_true_of_le hSuccLe]
        have hSub : k - idx = (k - (idx + 1)) + 1 := by
          have h1 : k - (idx + 1) = (k - idx) - 1 := Nat.sub_sub k idx 1
          have hPos : 1 ≤ k - idx := by
            have h0 : 0 < k - idx := Nat.sub_pos_of_lt hLt
            exact h0
          rw [h1, Nat.sub_add_cancel hPos]
        rw [hSub]
        change (match listNthOpt rest (k - (idx + 1)) with
                | some x => some x
                | none => idxTrieGet (idxTrieSet t idx d) k) =
               (match listNthOpt rest (k - (idx + 1)) with
                | some x => some x
                | none => idxTrieGet t k)
        cases listNthOpt rest (k - (idx + 1)) with
        | some _ => rfl
        | none =>
          exact idxTrieGet_set_other_of_lt t d hIdxLt (Nat.ne_of_lt hLt)

/-- Exact lookup agreement at EVERY index `k`: for any `arena` with
`arena.length ≤ 65535`, looking up `k` in `dagListToTrie arena` equals
`listNthOpt arena k`, including out-of-range `k ≥ 65535` (which never alias
an in-range key, `idxToPos16_ne_of_lt_of_ge`). -/
theorem idxTrieGet_dagListToTrie (arena : List DagNode)
    (hLen : arena.length ≤ 65535) (k : Nat) :
    idxTrieGet (dagListToTrie arena) k = listNthOpt arena k := by
  have h := idxTrieGet_dagListToTrieAux arena 0 .leaf
    (by rw [Nat.zero_add]; exact hLen) k
  dsimp only [dagListToTrie]
  rw [h]
  have hB : Nat.ble 0 k = true := Nat.ble_eq_true_of_le (Nat.zero_le k)
  rw [hB, Nat.sub_zero]
  cases listNthOpt arena k with
  | some _ => rfl
  | none => exact idxTrieGet_leaf k

private theorem evalSsaOp_ge3 (env : Nat → Nat) (op : SsaOp)
    (a b c : PoisonOr Nat) (rest : List (PoisonOr Nat)) :
    evalSsaOp env op (a :: b :: c :: rest) = .poison := by
  cases op <;> rfl

private theorem listNthOpt_none_of_ge {α : Type} :
    ∀ (xs : List α) (n : Nat), xs.length ≤ n → listNthOpt xs n = none
  | [], _, _ => rfl
  | _ :: _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: xs', k + 1, h => listNthOpt_none_of_ge xs' k (Nat.le_of_succ_le_succ h)

private theorem length_le_of_listNthOpt_none {α : Type} :
    ∀ (xs : List α) (n : Nat), listNthOpt xs n = none → xs.length ≤ n
  | [], _, _ => Nat.zero_le _
  | _ :: _, 0, h => by nomatch h
  | _ :: xs', k + 1, h =>
    Nat.succ_le_succ (length_le_of_listNthOpt_none xs' k h)

private theorem evalArena_length (env : Nat → Nat) (arena : List DagNode) :
    (evalArena env arena).length = arena.length := by
  have ⟨suf, hEq, hLen, _⟩ := evalArenaAux_ext env arena []
  dsimp only [evalArena]
  rw [hEq, List.nil_append, hLen]

private theorem checkArgsBefore_of_checkArenaTopoAux :
    ∀ (ds : List DagNode) (idx k : Nat) (d : DagNode),
      checkArenaTopoAux ds idx = true →
      listNthOpt ds k = some d →
      checkArgsBefore (idx + k) d.args = true
  | [], _, _, _, _, hNth => by nomatch hNth
  | d0 :: rest, idx, 0, d, hTopo, hNth => by
    dsimp only [listNthOpt] at hNth
    injection hNth with hEq
    rw [← hEq, Nat.add_zero]
    exact bool_and_left hTopo
  | _ :: rest, idx, k + 1, d, hTopo, hNth => by
    have h := checkArgsBefore_of_checkArenaTopoAux rest (idx + 1) k d
      (bool_and_right hTopo) hNth
    rw [Nat.add_assoc, Nat.add_comm 1 k] at h
    exact h

private theorem checkArgsBefore_of_checkArenaTopo (arena : List DagNode)
    {nid : Nat} {d : DagNode} (hTopo : checkArenaTopo arena = true)
    (hNth : listNthOpt arena nid = some d) :
    checkArgsBefore nid d.args = true := by
  have h := checkArgsBefore_of_checkArenaTopoAux arena 0 nid d hTopo hNth
  rw [Nat.zero_add] at h
  exact h

/-- Fuel-parametric exact semantic agreement between `evalTreeNodeFuel` on
`dagListToTrie arena` and `evalArenaNode` on `arena`. -/
theorem evalTreeNodeFuel_dagListToTrie_eq_evalArenaNode (env : Nat → Nat)
    (arena : List DagNode) (hTopo : checkArenaTopo arena = true)
    (hLen : arena.length ≤ 65535) :
    ∀ (fuel nid : Nat), nid < fuel →
      evalTreeNodeFuel env (dagListToTrie arena) fuel nid =
        evalArenaNode env arena nid
  | 0, _, hF => absurd hF (Nat.not_lt_zero _)
  | f + 1, nid, hF => by
    rw [evalTreeNodeFuel_step, idxTrieGet_dagListToTrie arena hLen nid]
    cases hNth : listNthOpt arena nid with
    | none =>
      have hGe : arena.length ≤ nid :=
        length_le_of_listNthOpt_none arena nid hNth
      have hNone : listNthOpt (evalArena env arena) nid = none :=
        listNthOpt_none_of_ge (evalArena env arena) nid
          (by rw [evalArena_length]; exact hGe)
      dsimp only [evalArenaNode]
      rw [hNone]
      rfl
    | some d =>
      have hEvEq := evalArenaAux_node_eq env arena [] hTopo nid d hNth
      dsimp only [List.length] at hEvEq
      rw [Nat.zero_add] at hEvEq
      have hNode : evalArenaNode env arena nid =
          evalNodeFromVals env (evalArena env arena) d := by
        dsimp only [evalArenaNode, evalArena]
        rw [hEvEq]
        rfl
      rw [hNode]
      dsimp only [evalNodeFromVals]
      have hArgsLt : ∀ a, a ∈ d.args → a < nid :=
        checkArgsBefore_lt d.args
          (checkArgsBefore_of_checkArenaTopo arena hTopo hNth)
      cases hArgs : d.args with
      | nil => rfl
      | cons a0 r1 =>
        cases r1 with
        | nil =>
          have ha0 : a0 < nid :=
            hArgsLt a0 (by rw [hArgs]; exact List.Mem.head _)
          have hBlt : Nat.blt a0 nid = true := (nat_blt_iff a0 nid).2 ha0
          dsimp only
          rw [hBlt]
          dsimp only [List.map]
          have ih0 := evalTreeNodeFuel_dagListToTrie_eq_evalArenaNode env arena
            hTopo hLen f a0 (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ hF))
          rw [ih0]
          rfl
        | cons a1 r2 =>
          cases r2 with
          | nil =>
            have ha0 : a0 < nid :=
              hArgsLt a0 (by rw [hArgs]; exact List.Mem.head _)
            have ha1 : a1 < nid :=
              hArgsLt a1
                (by rw [hArgs]; exact List.Mem.tail _ (List.Mem.head _))
            have hBlt : (Nat.blt a0 nid && Nat.blt a1 nid) = true := by
              rw [(nat_blt_iff a0 nid).2 ha0, (nat_blt_iff a1 nid).2 ha1]; rfl
            dsimp only
            rw [hBlt]
            dsimp only [List.map]
            have ih0 :=
              evalTreeNodeFuel_dagListToTrie_eq_evalArenaNode env arena hTopo
                hLen f a0 (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ hF))
            have ih1 :=
              evalTreeNodeFuel_dagListToTrie_eq_evalArenaNode env arena hTopo
                hLen f a1 (Nat.lt_of_lt_of_le ha1 (Nat.le_of_lt_succ hF))
            rw [ih0, ih1]
            rfl
          | cons a2 r3 =>
            dsimp only [List.map]
            exact (evalSsaOp_ge3 env d.op _ _ _ _).symm

/-- Exact denotational agreement between `evalTreeNode` on `dagListToTrie arena`
(equivalently `trieOfList (listIndexPairsAux arena 0)`) and `evalArenaNode` on
`arena : List DagNode`, at EVERY node id `nid` (no `nid < 65535` side
condition: out-of-range ids are absent from both representations). -/
theorem evalTreeNode_dagListToTrie_eq_evalArenaNode (env : Nat → Nat)
    (arena : List DagNode) (hTopo : checkArenaTopo arena = true)
    (hLen : arena.length ≤ 65535) (nid : Nat) :
    evalTreeNode env (dagListToTrie arena) nid = evalArenaNode env arena nid :=
  evalTreeNodeFuel_dagListToTrie_eq_evalArenaNode env arena hTopo hLen
    (nid + 1) nid (Nat.lt_succ_self nid)

/-- Exact denotational agreement between `evalTreeNode` on the
`TreeCert.Canaries.trieOfList` trie of an index-paired `List DagNode` and the
linear `evalArenaNode` on that list. -/
theorem evalTreeNode_trieOfList_eq_evalArenaNode (env : Nat → Nat)
    (arena : List DagNode) (hTopo : checkArenaTopo arena = true)
    (hLen : arena.length ≤ 65535) (nid : Nat) :
    evalTreeNode env
        (TreeCert.Canaries.trieOfList (listIndexPairsAux arena 0)) nid =
      evalArenaNode env arena nid := by
  rw [← dagListToTrie_eq_trieOfList]
  exact evalTreeNode_dagListToTrie_eq_evalArenaNode env arena hTopo hLen nid

private theorem list_eq_of_nthOpt_eq_bridge {α : Type} :
    ∀ (xs ys : List α),
      xs.length = ys.length →
      (∀ k, k < ys.length → listNthOpt xs k = listNthOpt ys k) →
      xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | _ :: xs', _ :: ys', hLen, hAt => by
    have h0 := hAt 0 (Nat.zero_lt_succ _)
    dsimp only [listNthOpt] at h0
    injection h0 with hXY
    rw [hXY, list_eq_of_nthOpt_eq_bridge xs' ys' (Nat.succ.inj hLen)
      (fun k hk => hAt (k + 1) (Nat.succ_lt_succ hk))]

/-- Exact prefix-value agreement: `valsOfPrefix` on `dagListToTrie arena` equals
`evalArena env arena`. -/
theorem valsOfPrefix_dagListToTrie_eq_evalArena (env : Nat → Nat)
    (arena : List DagNode) (hTopo : checkArenaTopo arena = true)
    (hLen : arena.length ≤ 65535) :
    valsOfPrefix env (dagListToTrie arena) arena.length =
      evalArena env arena := by
  refine list_eq_of_nthOpt_eq_bridge _ _ ?_ ?_
  · rw [valsOfPrefix_length, evalArena_length]
  · intro k hk
    rw [evalArena_length] at hk
    rw [listNthOpt_valsOfPrefix env (dagListToTrie arena) hk,
        evalTreeNode_dagListToTrie_eq_evalArenaNode env arena hTopo hLen k]
    have hKLen : k < (evalArena env arena).length := by
      rw [evalArena_length]; exact hk
    cases hNth : listNthOpt (evalArena env arena) k with
    | none =>
      exact False.elim
        (Nat.not_le_of_gt hKLen (length_le_of_listNthOpt_none _ _ hNth))
    | some v =>
      dsimp only [evalArenaNode]
      rw [hNth]
      rfl

/-- Lift a linear `SourceBlockUnit` into a log-depth `TreeSourceBlockUnit`. -/
def listToTreeSourceBlock (src : SourceBlockUnit) : TreeSourceBlockUnit :=
  { guards := src.guards
    arena := dagListToTrie src.arena
    srcBound := src.arena.length
    srcRetId := src.srcRetId
    candidates := src.candidates }

/-- `treeSourceBlockBeq` is reflexive on EVERY lifted linear source, so
`treeBlockOptStream_complete_exact` applies to all `listToTreeSourceBlock`
streams. -/
theorem treeSourceBlockBeq_refl_listToTree (src : SourceBlockUnit) :
    treeSourceBlockBeq (listToTreeSourceBlock src)
      (listToTreeSourceBlock src) = true :=
  treeSourceBlockBeq_refl (listToTreeSourceBlock src)
    (rawTreeDepthLt_dagListToTrie src.arena)

/-- Lift a linear `CompiledBlockUnit` into a `TreeCompiledBlockUnit`. -/
def listToTreeCompiledBlock (u : CompiledBlockUnit) : TreeCompiledBlockUnit :=
  { guardsOut := u.guardsOut
    arenaOut := dagListToTrie u.arenaOut
    retId := u.retId }

/-- Exact entry-precondition agreement across `listToTreeSourceBlock`. -/
theorem treeSourceEntryPre_listToTree_eq (src : SourceBlockUnit)
    (hTopo : checkArenaTopo src.arena = true)
    (hLen : src.arena.length ≤ 65535) (env : Nat → Nat) :
    TreeSourceEntryPre (listToTreeSourceBlock src) env =
      SourceEntryPre src env := by
  dsimp only [TreeSourceEntryPre, listToTreeSourceBlock, SourceEntryPre,
    EntryFactsHold]
  rw [valsOfPrefix_dagListToTrie_eq_evalArena env src.arena hTopo hLen]

/-- Exact block-semantics agreement across `listToTreeSourceBlock`. -/
theorem evalTreeSourceBlock_listToTree_eq (src : SourceBlockUnit)
    (hTopo : checkArenaTopo src.arena = true)
    (hLen : src.arena.length ≤ 65535)
    (env : Nat → Nat) (out : ExecOutcome Nat Unit) :
    evalTreeSourceBlock (listToTreeSourceBlock src) env out =
      evalSourceBlockUnit src env out := by
  dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards,
    listToTreeSourceBlock, evalSourceBlockUnit, evalBlockWithGuards]
  rw [valsOfPrefix_dagListToTrie_eq_evalArena env src.arena hTopo hLen,
      evalTreeNode_dagListToTrie_eq_evalArenaNode env src.arena hTopo hLen
        src.srcRetId]
  cases evalGuards (evalArena env src.arena) src.guards with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true => cases evalArenaNode env src.arena src.srcRetId <;> rfl

/-- Exact block-semantics agreement across `listToTreeCompiledBlock`. -/
theorem evalTreeCompiledBlock_listToTree_eq (u : CompiledBlockUnit)
    (hTopo : checkArenaTopo u.arenaOut = true)
    (hLen : u.arenaOut.length ≤ 65535)
    (env : Nat → Nat) (out : ExecOutcome Nat Unit) :
    evalTreeCompiledBlock u.arenaOut.length (listToTreeCompiledBlock u)
        env out =
      evalCompiledBlockUnit u env out := by
  dsimp only [evalTreeCompiledBlock, evalTreeBlockWithGuards,
    listToTreeCompiledBlock, evalCompiledBlockUnit, evalBlockWithGuards]
  rw [valsOfPrefix_dagListToTrie_eq_evalArena env u.arenaOut hTopo hLen,
      evalTreeNode_dagListToTrie_eq_evalArenaNode env u.arenaOut hTopo hLen
        u.retId]
  cases evalGuards (evalArena env u.arenaOut) u.guardsOut with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true => cases evalArenaNode env u.arenaOut u.retId <;> rfl

/-- Identity-fallback commutation across backends: lifting a guarded linear
source and running `treeBaselineIdentityPass` produces the exact lift of
`baselineIdentityPass.run src` and preserves its block semantics (exercising
`evalTreeCompiledBlock_listToTree_eq` on non-empty residual guards). -/
theorem treeBaselineIdentity_commutes_listToTree (src : SourceBlockUnit)
    (hTopo : checkArenaTopo src.arena = true)
    (hLen : src.arena.length ≤ 65535)
    (env : Nat → Nat) (out : ExecOutcome Nat Unit) :
    treeBaselineIdentityPass.run (listToTreeSourceBlock src) =
      listToTreeCompiledBlock (baselineIdentityPass.run src) ∧
    evalTreeCompiledBlock src.arena.length
        (treeBaselineIdentityPass.run (listToTreeSourceBlock src)) env out =
      evalCompiledBlockUnit (baselineIdentityPass.run src) env out :=
  ⟨rfl,
   evalTreeCompiledBlock_listToTree_eq (baselineIdentityPass.run src)
     hTopo hLen env out⟩

/-- Guard-free compiled blocks agree across `listToTreeCompiledBlock` at EVERY
`srcBound`: the prefix bound only feeds guard evaluation, so (unlike
`evalTreeCompiledBlock_listToTree_eq`) this is the form `treeBlockOptGate`
needs, where the bound is the SOURCE's `srcBound`. -/
theorem evalTreeCompiledBlock_listToTree_eq_of_noGuards (u : CompiledBlockUnit)
    (hG : u.guardsOut = [])
    (hTopo : checkArenaTopo u.arenaOut = true)
    (hLen : u.arenaOut.length ≤ 65535)
    (srcBound : Nat) (env : Nat → Nat) (out : ExecOutcome Nat Unit) :
    evalTreeCompiledBlock srcBound (listToTreeCompiledBlock u) env out =
      evalCompiledBlockUnit u env out := by
  dsimp only [evalTreeCompiledBlock, evalTreeBlockWithGuards,
    listToTreeCompiledBlock, evalCompiledBlockUnit, evalBlockWithGuards]
  rw [hG]
  dsimp only [evalGuards, List.foldr]
  rw [evalTreeNode_dagListToTrie_eq_evalArenaNode env u.arenaOut hTopo hLen
    u.retId]
  cases evalArenaNode env u.arenaOut u.retId <;> rfl

/-- Transport a refinement proved against the lifted `listToTreeSourceBlock src`
back to the linear `SourceBlockUnit` semantics, for ANY target semantics. -/
theorem semRefinesUnder_of_listToTreeSource (src : SourceBlockUnit)
    (hTopo : checkArenaTopo src.arena = true)
    (hLen : src.arena.length ≤ 65535)
    {semTgt : (Nat → Nat) → ExecOutcome Nat Unit → Prop}
    (hRef : SemRefinesUnder (TreeSourceEntryPre (listToTreeSourceBlock src))
      (evalTreeSourceBlock (listToTreeSourceBlock src)) semTgt) :
    SemRefinesUnder (SourceEntryPre src) (evalSourceBlockUnit src) semTgt := by
  intro env hPre hNoUb
  have hPreT : TreeSourceEntryPre (listToTreeSourceBlock src) env := by
    rw [treeSourceEntryPre_listToTree_eq src hTopo hLen env]
    exact hPre
  have hNoUbT :
      ¬ evalTreeSourceBlock (listToTreeSourceBlock src) env .faultUB := by
    rw [evalTreeSourceBlock_listToTree_eq src hTopo hLen env]
    exact hNoUb
  have hPair := hRef env hPreT hNoUbT
  refine ⟨hPair.1, fun res hRes => ?_⟩
  rw [← evalTreeSourceBlock_listToTree_eq src hTopo hLen env]
  exact hPair.2 res hRes

/-- Every candidate accepted by `treeBlockOptGate` has no residual guards. -/
theorem treeBlockOptGate_check_guardsOut_nil (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit) (out : TreeCompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hChk : (treeBlockOptGate maxStepsPerNode).check src out steps = true) :
    out.guardsOut = [] :=
  eq_of_guardListBeq out.guardsOut []
    (bool_and_left (bool_and_left (bool_and_left (bool_and_left
      (bool_and_left hChk)))))

/-- Cross-backend certification from a log-depth source: a `BinSeq` witness
accepted by `treeBlockOptGate` on `listToTreeCompiledBlock u` certifies the
LINEAR `CompiledBlockUnit` `u` against `evalCompiledBlockUnit`. -/
theorem treeBlockOptGate_certifies_listCompiled (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit) (u : CompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hTopoU : checkArenaTopo u.arenaOut = true)
    (hLenU : u.arenaOut.length ≤ 65535)
    (hCap : binSeqSize steps ≤ maxStepsPerNode * (src.srcBound + 1))
    (hChk : (treeBlockOptGate maxStepsPerNode).check src
      (listToTreeCompiledBlock u) steps = true) :
    SemRefinesUnder (TreeSourceEntryPre src) (evalTreeSourceBlock src)
      (evalCompiledBlockUnit u) := by
  have hG : u.guardsOut = [] :=
    treeBlockOptGate_check_guardsOut_nil maxStepsPerNode src
      (listToTreeCompiledBlock u) steps hChk
  have hRef := (treeBlockOptGate maxStepsPerNode).sound src
    (listToTreeCompiledBlock u) steps True.intro hCap hChk
  intro env hPre hNoUb
  have hPair := hRef env hPre hNoUb
  refine ⟨fun hUb => hPair.1 ?_, fun res hRes => hPair.2 res ?_⟩
  · rw [evalTreeCompiledBlock_listToTree_eq_of_noGuards u hG hTopoU hLenU]
    exact hUb
  · rw [evalTreeCompiledBlock_listToTree_eq_of_noGuards u hG hTopoU hLenU]
    exact hRes

/-- Soundness of `treeBlockOptGate` against the LINEAR `SourceBlockUnit`
semantics: any tree check accepted on `listToTreeSourceBlock src` refines
`evalSourceBlockUnit src` under `SourceEntryPre src`. -/
theorem treeBlockOptGate_sound_listSource (maxStepsPerNode : Nat)
    (src : SourceBlockUnit) (u : TreeCompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hTopo : checkArenaTopo src.arena = true)
    (hLen : src.arena.length ≤ 65535)
    (hCap : binSeqSize steps ≤ maxStepsPerNode * (src.arena.length + 1))
    (hChk : (treeBlockOptGate maxStepsPerNode).check
      (listToTreeSourceBlock src) u steps = true) :
    SemRefinesUnder (SourceEntryPre src) (evalSourceBlockUnit src)
      (evalTreeCompiledBlock src.arena.length u) :=
  semRefinesUnder_of_listToTreeSource src hTopo hLen
    ((treeBlockOptGate maxStepsPerNode).sound (listToTreeSourceBlock src) u
      steps True.intro hCap hChk)

/-- Cross-backend certification between two LINEAR blocks: a `BinSeq` witness
accepted by the log-depth `treeBlockOptGate` on the lifted blocks certifies
`SemRefinesUnder` between `evalSourceBlockUnit src` and
`evalCompiledBlockUnit u`. Unlike `blockOptGate` (which requires
`u.arenaOut.length = src.arena.length`), `u.arenaOut` may synthesize nodes at
indices `≥ src.arena.length`. -/
theorem treeBlockOptGate_certifies_listCompiled_listSource
    (maxStepsPerNode : Nat) (src : SourceBlockUnit) (u : CompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hTopo : checkArenaTopo src.arena = true)
    (hLen : src.arena.length ≤ 65535)
    (hTopoU : checkArenaTopo u.arenaOut = true)
    (hLenU : u.arenaOut.length ≤ 65535)
    (hCap : binSeqSize steps ≤ maxStepsPerNode * (src.arena.length + 1))
    (hChk : (treeBlockOptGate maxStepsPerNode).check
      (listToTreeSourceBlock src) (listToTreeCompiledBlock u) steps = true) :
    SemRefinesUnder (SourceEntryPre src) (evalSourceBlockUnit src)
      (evalCompiledBlockUnit u) :=
  semRefinesUnder_of_listToTreeSource src hTopo hLen
    (treeBlockOptGate_certifies_listCompiled maxStepsPerNode
      (listToTreeSourceBlock src) u steps hTopoU hLenU hCap hChk)

/-! ### Unified `TreeOrListBlockGate` & Dual-Backend Portfolios -/

/-- Compiled block output from either the log-depth `IdxTrie` backend or the
linear `List` backend. -/
inductive UnifiedCompiledBlock where
  | tree (u : TreeCompiledBlockUnit)
  | list (u : CompiledBlockUnit)

/-- Denotational semantics of a `UnifiedCompiledBlock`. -/
def evalUnifiedCompiledBlock (srcBound : Nat) :
    UnifiedCompiledBlock → (Nat → Nat) → ExecOutcome Nat Unit → Prop
  | .tree u => evalTreeCompiledBlock srcBound u
  | .list u => evalCompiledBlockUnit u

/-- Proof witness dispatched to either `treeBlockOptGate` (`BinSeq`) or
`blockOptGate` (`List DagStep`). -/
inductive TreeOrListWitness where
  | tree (steps : BinSeq (Nat × TreeStep))
  | list (steps : List DagStep)

/-- Witness size shared by `TreeOrListWitness`. -/
def treeOrListWitnessSize : TreeOrListWitness → Nat
  | .tree steps => binSeqSize steps
  | .list steps => steps.length

/-- Type of the unified dual-backend gate over linear `SourceBlockUnit`s: one
`CertifiedGate` and one `SemRefinesUnder` spec shared by both backends. -/
abbrev TreeOrListBlockGate : Type :=
  CertifiedGate SourceBlockUnit UnifiedCompiledBlock TreeOrListWitness
    (fun _ => True)
    (fun src out =>
      SemRefinesUnder (SourceEntryPre src)
        (evalSourceBlockUnit src)
        (evalUnifiedCompiledBlock src.arena.length out))

/-- Unified dual-backend `CertifiedGate` over `SourceBlockUnit` combining
`treeBlockOptGate` (log-depth `IdxTrie`/`BinSeq` via `listToTreeSourceBlock`)
and `blockOptGate` (linear `List DagStep`) under one `SemRefinesUnder` spec:

- `.tree u` + `.tree steps`: log-depth output certified by a `BinSeq` witness;
- `.list u` + `.list steps`: linear output certified by `blockOptGate`;
- `.list u` + `.tree steps`: LINEAR output certified by a `BinSeq` witness
  (`treeBlockOptGate_certifies_listCompiled_listSource`), which may synthesize
  nodes above `src.arena.length` that `blockOptGate` cannot express;
- `.tree u` + `.list steps`: rejected. -/
def treeOrListBlockGate (maxStepsPerNode : Nat) : TreeOrListBlockGate where
  maxWitness := fun src => maxStepsPerNode * (src.arena.length + 1)
  wSize := treeOrListWitnessSize
  check := fun src out w =>
    match out, w with
    | .tree u, .tree steps =>
      checkArenaTopo src.arena &&
      Nat.ble src.arena.length 65535 &&
      (treeBlockOptGate maxStepsPerNode).check (listToTreeSourceBlock src) u
        steps
    | .list u, .list steps =>
      (blockOptGate maxStepsPerNode).check src u steps
    | .list u, .tree steps =>
      checkArenaTopo src.arena &&
      Nat.ble src.arena.length 65535 &&
      checkArenaTopo u.arenaOut &&
      Nat.ble u.arenaOut.length 65535 &&
      (treeBlockOptGate maxStepsPerNode).check (listToTreeSourceBlock src)
        (listToTreeCompiledBlock u) steps
    | .tree _, .list _ => false
  sound := by
    intro src out w _ hCap hChk
    cases out with
    | list u =>
      cases w with
      | list steps =>
        exact (blockOptGate maxStepsPerNode).sound src u steps True.intro hCap
          hChk
      | tree steps =>
        have hTreeChk := bool_and_right hChk
        have q3 := bool_and_left hChk
        have hLenU := Nat.le_of_ble_eq_true (bool_and_right q3)
        have q2 := bool_and_left q3
        have hTopoU := bool_and_right q2
        have q1 := bool_and_left q2
        have hLenLe := Nat.le_of_ble_eq_true (bool_and_right q1)
        have hTopo := bool_and_left q1
        exact treeBlockOptGate_certifies_listCompiled_listSource
          maxStepsPerNode src u steps hTopo hLenLe hTopoU hLenU hCap hTreeChk
    | tree u =>
      cases w with
      | list _ => nomatch hChk
      | tree steps =>
        have hTreeChk := bool_and_right hChk
        have q1 := bool_and_left hChk
        have hLenLe := Nat.le_of_ble_eq_true (bool_and_right q1)
        have hTopo := bool_and_left q1
        exact treeBlockOptGate_sound_listSource maxStepsPerNode src u steps
          hTopo hLenLe hCap hTreeChk

/-- One-`rfl` `BoolCertCut` discharge through `treeOrListBlockGate`. -/
theorem treeOrListBlockGate_cut_sound (maxStepsPerNode : Nat)
    (src : SourceBlockUnit) (out : UnifiedCompiledBlock)
    (w : TreeOrListWitness)
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeOrListBlockGate maxStepsPerNode)) (src, out, w)) :
    SemRefinesUnder (SourceEntryPre src)
      (evalSourceBlockUnit src)
      (evalUnifiedCompiledBlock src.arena.length out) :=
  certGateCut_sound (treeOrListBlockGate maxStepsPerNode) True.intro hCut

/-- Map the accepted value of a gate result, preserving every error. -/
def mapGateResult {E Y Y' : Type} (f : Y → Y') :
    Except (HybridErr E) Y → Except (HybridErr E) Y'
  | .ok y => .ok (f y)
  | .error e => .error e

/-- `evalGate` on a candidate factors through any second gate with the same
witness size, the same size bound, and the same check verdict. -/
theorem evalGate_candidate_map {X X' Y Y' W W' E : Type}
    {Pre : X → Prop} {Spec : X → Y → Prop}
    {Pre' : X' → Prop} {Spec' : X' → Y' → Prop}
    (g : CertifiedGate X Y W Pre Spec) (g' : CertifiedGate X' Y' W' Pre' Spec')
    (f : Y' → Y) (x : X) (x' : X') (y' : Y') (w : W) (w' : W')
    (hSize : g.wSize w = g'.wSize w')
    (hMax : g.maxWitness x = g'.maxWitness x')
    (hChk : g.check x (f y') w = g'.check x' y' w') :
    evalGate (E := E) g x (.candidate (f y') w) =
      mapGateResult f (evalGate (E := E) g' x' (.candidate y' w')) := by
  change
    (match Nat.ble (g.wSize w) (g.maxWitness x) with
     | false =>
       (Except.error (HybridErr.witnessOversized (g.wSize w) (g.maxWitness x)) :
         Except (HybridErr E) Y)
     | true =>
       match g.check x (f y') w with
       | true => Except.ok (f y')
       | false => Except.error HybridErr.rejectedByChecker) =
    mapGateResult f
      (match Nat.ble (g'.wSize w') (g'.maxWitness x') with
       | false =>
         (Except.error
           (HybridErr.witnessOversized (g'.wSize w') (g'.maxWitness x')) :
             Except (HybridErr E) Y')
       | true =>
         match g'.check x' y' w' with
         | true => Except.ok y'
         | false => Except.error HybridErr.rejectedByChecker)
  rw [hSize, hMax, hChk]
  cases Nat.ble (g'.wSize w') (g'.maxWitness x') with
  | false => rfl
  | true => cases g'.check x' y' w' <;> rfl

/-- Backend tag agreement across all four arms:
1. `.list`/`.list` candidates match `blockOptGate` identically;
2. on topologically ordered arenas (`≤ 65535`), `.tree`/`.tree` candidates
   match `treeBlockOptGate` on `listToTreeSourceBlock src`;
3. `.list`/`.tree` candidates with topologically ordered, in-range outputs
   match `treeBlockOptGate` on the lifted pair;
4. `.tree`/`.list` candidates with fitting witness size are rejected. -/
theorem treeOrListBlockGate_agrees {E : Type} (maxStepsPerNode : Nat)
    (src : SourceBlockUnit) :
    (∀ u steps,
      evalGate (E := E) (treeOrListBlockGate maxStepsPerNode) src
          (.candidate (.list u) (.list steps)) =
        mapGateResult UnifiedCompiledBlock.list
          (evalGate (E := E) (blockOptGate maxStepsPerNode) src
            (.candidate u steps))) ∧
    (checkArenaTopo src.arena = true →
     src.arena.length ≤ 65535 →
     ∀ u steps,
       evalGate (E := E) (treeOrListBlockGate maxStepsPerNode) src
           (.candidate (.tree u) (.tree steps)) =
         mapGateResult UnifiedCompiledBlock.tree
           (evalGate (E := E) (treeBlockOptGate maxStepsPerNode)
             (listToTreeSourceBlock src) (.candidate u steps))) ∧
    (checkArenaTopo src.arena = true →
     src.arena.length ≤ 65535 →
     ∀ u steps,
       checkArenaTopo u.arenaOut = true →
       u.arenaOut.length ≤ 65535 →
       evalGate (E := E) (treeOrListBlockGate maxStepsPerNode) src
           (.candidate (.list u) (.tree steps)) =
         mapGateResult (fun _ => UnifiedCompiledBlock.list u)
           (evalGate (E := E) (treeBlockOptGate maxStepsPerNode)
             (listToTreeSourceBlock src)
             (.candidate (listToTreeCompiledBlock u) steps))) ∧
    (∀ (u : TreeCompiledBlockUnit) (steps : List DagStep),
      steps.length ≤ maxStepsPerNode * (src.arena.length + 1) →
      evalGate (E := E) (treeOrListBlockGate maxStepsPerNode) src
          (.candidate (.tree u) (.list steps)) =
        .error .rejectedByChecker) := by
  refine ⟨fun u steps => ?_, fun hTopo hLen u steps => ?_,
    fun hTopo hLen u steps hTopoU hLenU => ?_, fun u steps hFit => ?_⟩
  · exact evalGate_candidate_map (treeOrListBlockGate maxStepsPerNode)
      (blockOptGate maxStepsPerNode) UnifiedCompiledBlock.list src src u
      (.list steps) steps rfl rfl rfl
  · refine evalGate_candidate_map (treeOrListBlockGate maxStepsPerNode)
      (treeBlockOptGate maxStepsPerNode) UnifiedCompiledBlock.tree src
      (listToTreeSourceBlock src) u (.tree steps) steps rfl rfl ?_
    change (checkArenaTopo src.arena && Nat.ble src.arena.length 65535 &&
      (treeBlockOptGate maxStepsPerNode).check (listToTreeSourceBlock src) u
        steps) = _
    rw [hTopo, Nat.ble_eq_true_of_le hLen]
    rfl
  · refine evalGate_candidate_map (treeOrListBlockGate maxStepsPerNode)
      (treeBlockOptGate maxStepsPerNode)
      (fun _ => UnifiedCompiledBlock.list u) src
      (listToTreeSourceBlock src) (listToTreeCompiledBlock u) (.tree steps)
      steps rfl rfl ?_
    change (checkArenaTopo src.arena && Nat.ble src.arena.length 65535 &&
      checkArenaTopo u.arenaOut && Nat.ble u.arenaOut.length 65535 &&
      (treeBlockOptGate maxStepsPerNode).check (listToTreeSourceBlock src)
        (listToTreeCompiledBlock u) steps) = _
    rw [hTopo, Nat.ble_eq_true_of_le hLen, hTopoU,
      Nat.ble_eq_true_of_le hLenU]
    rfl
  · dsimp only [evalGate, treeOrListBlockGate, treeOrListWitnessSize]
    rw [Nat.ble_eq_true_of_le hFit]

/-- Total dual-backend portfolio combining `firstAccepted (treeOrListBlockGate)`
with `baselineIdentityPass` via `withFallback`. -/
def treeOrListBlockPortfolio {E : Type} (maxStepsPerNode : Nat)
    (src : SourceBlockUnit)
    (rs : List (RawOutcome E UnifiedCompiledBlock TreeOrListWitness)) :
    UnifiedCompiledBlock :=
  withFallback src (firstAccepted (treeOrListBlockGate maxStepsPerNode) src rs)
    (fun s => .list (baselineIdentityPass.run s))

theorem treeOrListBlockPortfolio_sound {E : Type} (maxStepsPerNode : Nat)
    (src : SourceBlockUnit)
    (rs : List (RawOutcome E UnifiedCompiledBlock TreeOrListWitness)) :
    SemRefinesUnder (SourceEntryPre src)
      (evalSourceBlockUnit src)
      (evalUnifiedCompiledBlock src.arena.length
        (treeOrListBlockPortfolio maxStepsPerNode src rs)) :=
  withFallback_firstAccepted_sound (treeOrListBlockGate maxStepsPerNode) src rs
    (fun s => .list (baselineIdentityPass.run s)) True.intro
    (fun s _ => baselineIdentityPass.sound s True.intro)

/-- Two-stage `withFallback` portfolio: tries log-depth `treeBlockOptGate`
producers first (guarded only by `checkArenaTopo` and `arena.length ≤ 65535`,
the two hypotheses of the `IdxTrie` <-> `List` agreement theorems), falls back
to linear `blockOptGate` producers, and finally falls back to
`baselineIdentityPass`. -/
def treeThenListPortfolio {E : Type} (maxStepsPerNode : Nat)
    (src : SourceBlockUnit)
    (rsTree : List (RawOutcome E TreeCompiledBlockUnit
      (BinSeq (Nat × TreeStep))))
    (rsList : List (RawOutcome E CompiledBlockUnit (List DagStep))) :
    UnifiedCompiledBlock :=
  let primaryRes : Except (HybridErr E) UnifiedCompiledBlock :=
    match checkArenaTopo src.arena && Nat.ble src.arena.length 65535 with
    | false => .error .rejectedByChecker
    | true =>
      match firstAccepted (treeBlockOptGate maxStepsPerNode)
          (listToTreeSourceBlock src) rsTree with
      | .ok u => .ok (.tree u)
      | .error e => .error e
  withFallback src primaryRes (fun s =>
    match firstAccepted (blockOptGate maxStepsPerNode) s rsList with
    | .ok u => .list u
    | .error _ => .list (baselineIdentityPass.run s))

theorem treeThenListPortfolio_sound {E : Type} (maxStepsPerNode : Nat)
    (src : SourceBlockUnit)
    (rsTree : List (RawOutcome E TreeCompiledBlockUnit
      (BinSeq (Nat × TreeStep))))
    (rsList : List (RawOutcome E CompiledBlockUnit (List DagStep))) :
    SemRefinesUnder (SourceEntryPre src)
      (evalSourceBlockUnit src)
      (evalUnifiedCompiledBlock src.arena.length
        (treeThenListPortfolio maxStepsPerNode src rsTree rsList)) := by
  dsimp only [treeThenListPortfolio]
  refine withFallback_sound_of
    (Spec := fun s out =>
      SemRefinesUnder (SourceEntryPre s)
        (evalSourceBlockUnit s)
        (evalUnifiedCompiledBlock s.arena.length out))
    src _ _ ?_ ?_
  · intro out hPrim
    cases hGuard :
      (checkArenaTopo src.arena && Nat.ble src.arena.length 65535) with
    | false => rw [hGuard] at hPrim; nomatch hPrim
    | true =>
      rw [hGuard] at hPrim
      have hLenLe := Nat.le_of_ble_eq_true (bool_and_right hGuard)
      have hTopo := bool_and_left hGuard
      cases hAcc : firstAccepted (treeBlockOptGate maxStepsPerNode)
          (listToTreeSourceBlock src) rsTree with
      | error _ => rw [hAcc] at hPrim; nomatch hPrim
      | ok u =>
        rw [hAcc] at hPrim
        injection hPrim with hEq
        rw [← hEq]
        have ⟨r, _, hEv⟩ :=
          firstAccepted_ok_mem (treeBlockOptGate maxStepsPerNode)
            (listToTreeSourceBlock src) rsTree u hAcc
        cases r with
        | trapped => cases hEv
        | prodErr _ => cases hEv
        | candidate uc wc =>
          have h := (evalGate_candidate_ok_iff _ _ _ _ _).1 hEv
          rw [h.1]
          exact treeBlockOptGate_sound_listSource maxStepsPerNode src uc wc
            hTopo hLenLe h.2.1 h.2.2
  · cases hList : firstAccepted (blockOptGate maxStepsPerNode) src rsList with
    | ok u =>
      exact firstAccepted_sound (blockOptGate maxStepsPerNode) src rsList u
        True.intro hList
    | error _ =>
      exact baselineIdentityPass.sound src True.intro

/-- When `src` is topologically ordered (`≤ 65535`) and the primary tree
portfolio accepts `u`, `treeThenListPortfolio` returns `.tree u` without
consulting the linear fallback. -/
theorem treeThenListPortfolio_primary_accepted {E : Type}
    (maxStepsPerNode : Nat) (src : SourceBlockUnit)
    (rsTree : List (RawOutcome E TreeCompiledBlockUnit
      (BinSeq (Nat × TreeStep))))
    (rsList : List (RawOutcome E CompiledBlockUnit (List DagStep)))
    (u : TreeCompiledBlockUnit)
    (hTopo : checkArenaTopo src.arena = true)
    (hLen : src.arena.length ≤ 65535)
    (hPrim : firstAccepted (treeBlockOptGate maxStepsPerNode)
      (listToTreeSourceBlock src) rsTree = .ok u) :
    treeThenListPortfolio maxStepsPerNode src rsTree rsList = .tree u := by
  dsimp only [treeThenListPortfolio]
  rw [hTopo, Nat.ble_eq_true_of_le hLen]
  change
    withFallback src
      (match firstAccepted (treeBlockOptGate maxStepsPerNode)
          (listToTreeSourceBlock src) rsTree with
       | .ok u => Except.ok (UnifiedCompiledBlock.tree u)
       | .error e => Except.error e)
      _ = UnifiedCompiledBlock.tree u
  rw [hPrim]
  rfl

/-! ### `unifiedBlockGate`: Native Log-Depth Sources Beside Linear Sources

`treeOrListBlockGate` reaches the log-depth backend through
`listToTreeSourceBlock`, so its source is still a linear `List DagNode` and
its `rfl` discharge inherits the `List` recursion-depth cliff that `TreeCert`
exists to avoid. `unifiedBlockGate` additionally accepts a NATIVE
`TreeSourceBlockUnit`, which keeps the `IdxTrie`/`BinSeq` scaling of
`treeBlockOptGate` end to end (see `canary_scale262_515_unifiedBlockGate`). -/

/-- Source block in either the log-depth `IdxTrie` representation or the
linear `List` representation. -/
inductive UnifiedSourceBlock where
  | tree (s : TreeSourceBlockUnit)
  | list (s : SourceBlockUnit)

/-- Source prefix bound of a `UnifiedSourceBlock`. -/
def unifiedSrcBound : UnifiedSourceBlock → Nat
  | .tree s => s.srcBound
  | .list s => s.arena.length

/-- Entry precondition of a `UnifiedSourceBlock`. -/
def UnifiedSourceEntryPre : UnifiedSourceBlock → (Nat → Nat) → Prop
  | .tree s => TreeSourceEntryPre s
  | .list s => SourceEntryPre s

/-- Denotational semantics of a `UnifiedSourceBlock`. -/
def evalUnifiedSourceBlock :
    UnifiedSourceBlock → (Nat → Nat) → ExecOutcome Nat Unit → Prop
  | .tree s => evalTreeSourceBlock s
  | .list s => evalSourceBlockUnit s

/-- Dual-backend `CertifiedGate` over BOTH source representations. `.list`
sources defer to `treeOrListBlockGate`; `.tree` sources run `treeBlockOptGate`
natively (`.tree` output) or through
`treeBlockOptGate_certifies_listCompiled` (`.list` output with a `BinSeq`
witness). A `List DagStep` witness never certifies a `.tree` source. -/
def unifiedBlockGate (maxStepsPerNode : Nat) :
    CertifiedGate UnifiedSourceBlock UnifiedCompiledBlock TreeOrListWitness
      (fun _ => True)
      (fun src out =>
        SemRefinesUnder (UnifiedSourceEntryPre src)
          (evalUnifiedSourceBlock src)
          (evalUnifiedCompiledBlock (unifiedSrcBound src) out)) where
  maxWitness := fun src => maxStepsPerNode * (unifiedSrcBound src + 1)
  wSize := treeOrListWitnessSize
  check := fun src out w =>
    match src, out, w with
    | .list s, out, w => (treeOrListBlockGate maxStepsPerNode).check s out w
    | .tree s, .tree u, .tree steps =>
      (treeBlockOptGate maxStepsPerNode).check s u steps
    | .tree s, .list u, .tree steps =>
      checkArenaTopo u.arenaOut &&
      Nat.ble u.arenaOut.length 65535 &&
      (treeBlockOptGate maxStepsPerNode).check s (listToTreeCompiledBlock u)
        steps
    | .tree _, _, .list _ => false
  sound := by
    intro src out w _ hCap hChk
    cases src with
    | list s =>
      exact (treeOrListBlockGate maxStepsPerNode).sound s out w True.intro hCap
        hChk
    | tree s =>
      cases w with
      | list _ => cases out <;> nomatch hChk
      | tree steps =>
        cases out with
        | tree u =>
          exact (treeBlockOptGate maxStepsPerNode).sound s u steps True.intro
            hCap hChk
        | list u =>
          have hTreeChk := bool_and_right hChk
          have q1 := bool_and_left hChk
          have hLenU := Nat.le_of_ble_eq_true (bool_and_right q1)
          have hTopoU := bool_and_left q1
          exact treeBlockOptGate_certifies_listCompiled maxStepsPerNode s u
            steps hTopoU hLenU hCap hTreeChk

/-- One-`rfl` `BoolCertCut` discharge through `unifiedBlockGate`. -/
theorem unifiedBlockGate_cut_sound (maxStepsPerNode : Nat)
    (src : UnifiedSourceBlock) (out : UnifiedCompiledBlock)
    (w : TreeOrListWitness)
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (unifiedBlockGate maxStepsPerNode)) (src, out, w)) :
    SemRefinesUnder (UnifiedSourceEntryPre src)
      (evalUnifiedSourceBlock src)
      (evalUnifiedCompiledBlock (unifiedSrcBound src) out) :=
  certGateCut_sound (unifiedBlockGate maxStepsPerNode) True.intro hCut

/-- `unifiedBlockGate` characterizes all four source/output/witness arms:
1. `.list` sources evaluate identically to `treeOrListBlockGate`;
2. native `.tree` sources with `.tree` outputs evaluate identically to
   `treeBlockOptGate`;
3. native `.tree` sources with topologically ordered, in-range `.list` outputs
   and `.tree` witnesses match `treeBlockOptGate` on `listToTreeCompiledBlock`;
4. native `.tree` sources reject any fitting `.list` witness. -/
theorem unifiedBlockGate_agrees {E : Type} (maxStepsPerNode : Nat) :
    (∀ (s : SourceBlockUnit)
        (raw : RawOutcome E UnifiedCompiledBlock TreeOrListWitness),
      evalGate (unifiedBlockGate maxStepsPerNode) (.list s) raw =
        evalGate (treeOrListBlockGate maxStepsPerNode) s raw) ∧
    (∀ (s : TreeSourceBlockUnit) (u : TreeCompiledBlockUnit)
        (steps : BinSeq (Nat × TreeStep)),
      evalGate (E := E) (unifiedBlockGate maxStepsPerNode) (.tree s)
          (.candidate (.tree u) (.tree steps)) =
        mapGateResult UnifiedCompiledBlock.tree
          (evalGate (E := E) (treeBlockOptGate maxStepsPerNode) s
            (.candidate u steps))) ∧
    (∀ (s : TreeSourceBlockUnit) (u : CompiledBlockUnit)
        (steps : BinSeq (Nat × TreeStep)),
      checkArenaTopo u.arenaOut = true →
      u.arenaOut.length ≤ 65535 →
      evalGate (E := E) (unifiedBlockGate maxStepsPerNode) (.tree s)
          (.candidate (.list u) (.tree steps)) =
        mapGateResult (fun _ => UnifiedCompiledBlock.list u)
          (evalGate (E := E) (treeBlockOptGate maxStepsPerNode) s
            (.candidate (listToTreeCompiledBlock u) steps))) ∧
    (∀ (s : TreeSourceBlockUnit) (out : UnifiedCompiledBlock)
        (steps : List DagStep),
      steps.length ≤ maxStepsPerNode * (s.srcBound + 1) →
      evalGate (E := E) (unifiedBlockGate maxStepsPerNode) (.tree s)
          (.candidate out (.list steps)) = .error .rejectedByChecker) := by
  refine ⟨fun s raw => ?_, fun s u steps => ?_,
    fun s u steps hTopoU hLenU => ?_, fun s out steps hFit => ?_⟩
  · cases raw <;> rfl
  · exact evalGate_candidate_map (unifiedBlockGate maxStepsPerNode)
      (treeBlockOptGate maxStepsPerNode) UnifiedCompiledBlock.tree (.tree s) s
      u (.tree steps) steps rfl rfl rfl
  · refine evalGate_candidate_map (unifiedBlockGate maxStepsPerNode)
      (treeBlockOptGate maxStepsPerNode)
      (fun _ => UnifiedCompiledBlock.list u) (.tree s) s
      (listToTreeCompiledBlock u) (.tree steps) steps rfl rfl ?_
    change (checkArenaTopo u.arenaOut && Nat.ble u.arenaOut.length 65535 &&
      (treeBlockOptGate maxStepsPerNode).check s (listToTreeCompiledBlock u)
        steps) = _
    rw [hTopoU, Nat.ble_eq_true_of_le hLenU]
    rfl
  · dsimp only [evalGate, unifiedBlockGate, unifiedSrcBound,
      treeOrListWitnessSize]
    rw [Nat.ble_eq_true_of_le hFit]
    cases out <;> rfl

/-- Identity fallback in the representation of the source. -/
def unifiedBaselineIdentity : UnifiedSourceBlock → UnifiedCompiledBlock
  | .tree s => .tree (treeBaselineIdentityPass.run s)
  | .list s => .list (baselineIdentityPass.run s)

/-- Total portfolio over `unifiedBlockGate` with a representation-preserving
identity fallback. -/
def unifiedBlockPortfolio {E : Type} (maxStepsPerNode : Nat)
    (src : UnifiedSourceBlock)
    (rs : List (RawOutcome E UnifiedCompiledBlock TreeOrListWitness)) :
    UnifiedCompiledBlock :=
  withFallback src (firstAccepted (unifiedBlockGate maxStepsPerNode) src rs)
    unifiedBaselineIdentity

/-- `unifiedBlockPortfolio` is total and sound for ANY producer list. -/
theorem unifiedBlockPortfolio_sound {E : Type} (maxStepsPerNode : Nat)
    (src : UnifiedSourceBlock)
    (rs : List (RawOutcome E UnifiedCompiledBlock TreeOrListWitness)) :
    SemRefinesUnder (UnifiedSourceEntryPre src)
      (evalUnifiedSourceBlock src)
      (evalUnifiedCompiledBlock (unifiedSrcBound src)
        (unifiedBlockPortfolio maxStepsPerNode src rs)) :=
  withFallback_firstAccepted_sound (unifiedBlockGate maxStepsPerNode) src rs
    unifiedBaselineIdentity True.intro
    (fun s _ => by
      cases s with
      | tree t => exact treeBaselineIdentityPass.sound t True.intro
      | list l => exact baselineIdentityPass.sound l True.intro)

/-! ## 4. `V2026_06_01` MIR Outcome Transport for `treeBlockOptGate` -/

/-- Deterministic operational form of `evalTreeBlockWithGuards`. -/
def evalTreeBlockWithGuardsDet (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat) :
    ExecOutcome Nat Unit :=
  match evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => .faultUB
  | some false => .aborted ()
  | some true =>
    match evalTreeNode env arena retId with
    | .poison => .faultUB
    | .val v => .returned v ()

theorem evalTreeBlockWithGuards_iff_det (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat)
    (out : ExecOutcome Nat Unit) :
    evalTreeBlockWithGuards guards arena srcBound retId env out ↔
      out = evalTreeBlockWithGuardsDet guards arena srcBound retId env := by
  dsimp only [evalTreeBlockWithGuards, evalTreeBlockWithGuardsDet]
  cases evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => exact Iff.rfl
  | some b =>
    cases b with
    | false => exact Iff.rfl
    | true =>
      cases evalTreeNode env arena retId with
      | poison => exact Iff.rfl
      | val _ => exact Iff.rfl

theorem evalTreeBlockWithGuards_det (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat)
    {o₁ o₂ : ExecOutcome Nat Unit}
    (h₁ : evalTreeBlockWithGuards guards arena srcBound retId env o₁)
    (h₂ : evalTreeBlockWithGuards guards arena srcBound retId env o₂) :
    o₁ = o₂ := by
  rw [evalTreeBlockWithGuards_iff_det] at h₁ h₂
  rw [h₁, h₂]

/-- Direct `MirOutcomeClass Value` semantics of a guarded `IdxTrie` block. -/
def evalTreeBlockMirClass (guards : List GuardCond) (arena : IdxTrie DagNode)
    (srcBound retId : Nat) (env : Nat → Nat) : MirOutcomeClass Value :=
  match evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => .ub
  | some false => .trap
  | some true =>
    match evalTreeNode env arena retId with
    | .poison => .ub
    | .val v => .ret (execOutcomeToMirValue v)

/-- Direct strategy-exact `MirExactOutcomeClass Value` (`PanicStrategy.abort`)
semantics of a guarded `IdxTrie` block. -/
def evalTreeBlockMirExactClass (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat) :
    MirExactOutcomeClass Value :=
  match evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => .ub
  | some false => .trap .abort
  | some true =>
    match evalTreeNode env arena retId with
    | .poison => .ub
    | .val v => .ret (execOutcomeToMirValue v)

theorem execOutcomeToMirClass?_evalTreeBlockDet (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat) :
    execOutcomeToMirClass?
        (evalTreeBlockWithGuardsDet guards arena srcBound retId env) =
      some (evalTreeBlockMirClass guards arena srcBound retId env) := by
  dsimp only [evalTreeBlockWithGuardsDet, evalTreeBlockMirClass]
  cases evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      cases evalTreeNode env arena retId with
      | poison => rfl
      | val _ => rfl

theorem execOutcomeToMirExactClass?_evalTreeBlockDet (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat) :
    execOutcomeToMirExactClass?
        (evalTreeBlockWithGuardsDet guards arena srcBound retId env) =
      some (evalTreeBlockMirExactClass guards arena srcBound retId env) := by
  dsimp only [evalTreeBlockWithGuardsDet, evalTreeBlockMirExactClass]
  cases evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      cases evalTreeNode env arena retId with
      | poison => rfl
      | val _ => rfl

theorem evalTreeBlockMirExactClass_forget (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat) :
    (evalTreeBlockMirExactClass guards arena srcBound retId
        env).forgetTrapKind =
      evalTreeBlockMirClass guards arena srcBound retId env := by
  dsimp only [evalTreeBlockMirExactClass, evalTreeBlockMirClass]
  cases evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      cases evalTreeNode env arena retId with
      | poison => rfl
      | val _ => rfl

theorem evalTreeBlockMirExactClass_ne_trap_panic (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat) :
    evalTreeBlockMirExactClass guards arena srcBound retId env ≠
      .trap .panic := by
  dsimp only [evalTreeBlockMirExactClass]
  cases evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => intro h; nomatch h
  | some b =>
    cases b with
    | false => intro h; nomatch h
    | true =>
      cases evalTreeNode env arena retId with
      | poison => intro h; nomatch h
      | val _ => intro h; nomatch h

theorem evalTreeBlockMirExactClass_ne_unsupported (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat) :
    evalTreeBlockMirExactClass guards arena srcBound retId env ≠
      .unsupported := by
  dsimp only [evalTreeBlockMirExactClass]
  cases evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => intro h; nomatch h
  | some b =>
    cases b with
    | false => intro h; nomatch h
    | true =>
      cases evalTreeNode env arena retId with
      | poison => intro h; nomatch h
      | val _ => intro h; nomatch h

theorem evalTreeBlockMirClass_corresponds_of_exact {guards : List GuardCond}
    {arena : IdxTrie DagNode} {srcBound retId : Nat} {env : Nat → Nat}
    {st : MirExecState}
    (hExact : evalTreeBlockMirExactClass guards arena srcBound retId env =
      classifyMirExecStateExact st) :
    evalTreeBlockMirClass guards arena srcBound retId env =
      classifyMirExecState .abort st := by
  have hNoPanic : classifyMirExecStateExact st ≠ .trap .panic := by
    rw [← hExact]
    exact evalTreeBlockMirExactClass_ne_trap_panic guards arena srcBound retId
      env
  rw [classifyMirExecState_abort_eq_forget hNoPanic, ← hExact,
      evalTreeBlockMirExactClass_forget]

/-! ### Tree <-> List Agreement of the Direct MIR Classifications -/

/-- The strategy-exact MIR classification of a lifted `List DagNode` block
agrees exactly with `evalBlockMirExactClass` on the linear block. -/
theorem evalTreeBlockMirExactClass_dagListToTrie (guards : List GuardCond)
    (arena : List DagNode) (hTopo : checkArenaTopo arena = true)
    (hLen : arena.length ≤ 65535) (retId : Nat) (env : Nat → Nat) :
    evalTreeBlockMirExactClass guards (dagListToTrie arena) arena.length retId
        env =
      evalBlockMirExactClass guards arena retId env := by
  dsimp only [evalTreeBlockMirExactClass, evalBlockMirExactClass]
  rw [valsOfPrefix_dagListToTrie_eq_evalArena env arena hTopo hLen,
      evalTreeNode_dagListToTrie_eq_evalArenaNode env arena hTopo hLen retId]
  cases evalGuards (evalArena env arena) guards with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true => cases evalArenaNode env arena retId <;> rfl

/-- The trap-erased MIR classification of a lifted `List DagNode` block agrees
exactly with `evalBlockMirClass` on the linear block. -/
theorem evalTreeBlockMirClass_dagListToTrie (guards : List GuardCond)
    (arena : List DagNode) (hTopo : checkArenaTopo arena = true)
    (hLen : arena.length ≤ 65535) (retId : Nat) (env : Nat → Nat) :
    evalTreeBlockMirClass guards (dagListToTrie arena) arena.length retId env =
      evalBlockMirClass guards arena retId env := by
  dsimp only [evalTreeBlockMirClass, evalBlockMirClass]
  rw [valsOfPrefix_dagListToTrie_eq_evalArena env arena hTopo hLen,
      evalTreeNode_dagListToTrie_eq_evalArenaNode env arena hTopo hLen retId]
  cases evalGuards (evalArena env arena) guards with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true => cases evalArenaNode env arena retId <;> rfl

/-- Guard-free blocks (every output `treeBlockOptGate` accepts) agree with the
linear classification at EVERY `srcBound`. -/
theorem evalTreeBlockMirExactClass_dagListToTrie_noGuards
    (arena : List DagNode) (hTopo : checkArenaTopo arena = true)
    (hLen : arena.length ≤ 65535) (retId srcBound : Nat) (env : Nat → Nat) :
    evalTreeBlockMirExactClass [] (dagListToTrie arena) srcBound retId env =
      evalBlockMirExactClass [] arena retId env := by
  dsimp only [evalTreeBlockMirExactClass, evalBlockMirExactClass, evalGuards,
    List.foldr]
  rw [evalTreeNode_dagListToTrie_eq_evalArenaNode env arena hTopo hLen retId]
  cases evalArenaNode env arena retId <;> rfl

/-- Check that every node id referenced by a `GuardCond` lies below `bound`. -/
def checkGuardBounded (bound : Nat) : GuardCond → Bool
  | .addNoOverflow lid rid => Nat.blt lid bound && Nat.blt rid bound
  | .subNoUnderflow lid rid => Nat.blt lid bound && Nat.blt rid bound
  | .shiftLt64 aid => Nat.blt aid bound
  | .ltPow2 nid _ => Nat.blt nid bound

/-- Check that every guard in `gs` references only nodes below `bound`
(`List.foldr`, `0` `._unsafe_rec`). -/
def checkGuardsBounded (bound : Nat) (gs : List GuardCond) : Bool :=
  List.foldr (fun g acc => checkGuardBounded bound g && acc) true gs

theorem evalGuard_of_nth_agree {v1 v2 : List (PoisonOr Nat)} {k : Nat}
    (hAgree : ∀ j, j < k → listNthOpt v1 j = listNthOpt v2 j)
    {g : GuardCond} (hBnd : checkGuardBounded k g = true) :
    evalGuard v1 g = evalGuard v2 g := by
  cases g with
  | addNoOverflow lid rid =>
    dsimp only [checkGuardBounded] at hBnd
    have hL := (nat_blt_iff lid k).1 (bool_and_left hBnd)
    have hR := (nat_blt_iff rid k).1 (bool_and_right hBnd)
    dsimp only [evalGuard]
    rw [hAgree lid hL, hAgree rid hR]
  | subNoUnderflow lid rid =>
    dsimp only [checkGuardBounded] at hBnd
    have hL := (nat_blt_iff lid k).1 (bool_and_left hBnd)
    have hR := (nat_blt_iff rid k).1 (bool_and_right hBnd)
    dsimp only [evalGuard]
    rw [hAgree lid hL, hAgree rid hR]
  | shiftLt64 aid =>
    have hA := (nat_blt_iff aid k).1 hBnd
    dsimp only [evalGuard]
    rw [hAgree aid hA]
  | ltPow2 nid e =>
    have hN := (nat_blt_iff nid k).1 hBnd
    dsimp only [evalGuard]
    rw [hAgree nid hN]

theorem evalGuards_of_nth_agree {v1 v2 : List (PoisonOr Nat)} {k : Nat}
    (hAgree : ∀ j, j < k → listNthOpt v1 j = listNthOpt v2 j) :
    ∀ gs : List GuardCond, checkGuardsBounded k gs = true →
      evalGuards v1 gs = evalGuards v2 gs
  | [], _ => rfl
  | g :: gs, hBnd => by
    change (checkGuardBounded k g && checkGuardsBounded k gs) = true at hBnd
    dsimp only [evalGuards, List.foldr]
    rw [evalGuard_of_nth_agree hAgree (bool_and_left hBnd)]
    have ih := evalGuards_of_nth_agree hAgree gs (bool_and_right hBnd)
    dsimp only [evalGuards] at ih
    rw [ih]

theorem ctxFactHolds_of_nth_agree {v1 v2 : List (PoisonOr Nat)} {k : Nat}
    (hAgree : ∀ j, j < k → listNthOpt v1 j = listNthOpt v2 j)
    {f : CtxFact} (hBnd : checkCtxFactBounded k f = true) :
    CtxFactHolds v1 f ↔ CtxFactHolds v2 f := by
  cases f with
  | ltPow2 nid e =>
    have hN := (nat_blt_iff nid k).1 hBnd
    dsimp only [CtxFactHolds]
    rw [hAgree nid hN]
  | addNoOverflow lid rid =>
    dsimp only [checkCtxFactBounded] at hBnd
    have hL := (nat_blt_iff lid k).1 (bool_and_left hBnd)
    have hR := (nat_blt_iff rid k).1 (bool_and_right hBnd)
    dsimp only [CtxFactHolds]
    rw [hAgree lid hL, hAgree rid hR]
  | subNoUnderflow lid rid =>
    dsimp only [checkCtxFactBounded] at hBnd
    have hL := (nat_blt_iff lid k).1 (bool_and_left hBnd)
    have hR := (nat_blt_iff rid k).1 (bool_and_right hBnd)
    dsimp only [CtxFactHolds]
    rw [hAgree lid hL, hAgree rid hR]

theorem allCtxFactsHold_of_nth_agree {v1 v2 : List (PoisonOr Nat)} {k : Nat}
    (hAgree : ∀ j, j < k → listNthOpt v1 j = listNthOpt v2 j) :
    ∀ cs : List CtxFact, checkAllCtxFactsBounded k cs = true →
      (AllCtxFactsHold v1 cs ↔ AllCtxFactsHold v2 cs)
  | [], _ =>
    Iff.intro (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
  | c :: cs, hBnd => by
    change (checkCtxFactBounded k c && checkAllCtxFactsBounded k cs) = true
      at hBnd
    have hC := ctxFactHolds_of_nth_agree hAgree (bool_and_left hBnd)
    have hRest := allCtxFactsHold_of_nth_agree hAgree cs (bool_and_right hBnd)
    constructor
    · intro hAll idx f hNth
      cases idx with
      | zero =>
        dsimp only [listNthOpt] at hNth
        injection hNth with hEq
        rw [← hEq]
        exact hC.1 (hAll 0 c rfl)
      | succ i =>
        exact hRest.1 (fun j g hj => hAll (j + 1) g hj) i f hNth
    · intro hAll idx f hNth
      cases idx with
      | zero =>
        dsimp only [listNthOpt] at hNth
        injection hNth with hEq
        rw [← hEq]
        exact hC.2 (hAll 0 c rfl)
      | succ i =>
        exact hRest.2 (fun j g hj => hAll (j + 1) g hj) i f hNth

/-- Prefix lookup agreement on `valsOfPrefix`: whenever two `IdxTrie` arenas
agree on all indices `< k` and `k ≤ m`, their `valsOfPrefix` lists agree on
every index `< k`. -/
theorem listNthOpt_valsOfPrefix_prefix_agree (env : Nat → Nat)
    (a1 a2 : IdxTrie DagNode) {k m : Nat}
    (hAgree : ∀ i, i < k → idxTrieGet a1 i = idxTrieGet a2 i)
    (hKm : k ≤ m) :
    ∀ j, j < k →
      listNthOpt (valsOfPrefix env a1 k) j =
        listNthOpt (valsOfPrefix env a2 m) j := by
  intro j hj
  rw [listNthOpt_valsOfPrefix env a1 hj,
      listNthOpt_valsOfPrefix env a2 (Nat.lt_of_lt_of_le hj hKm),
      evalTreeNode_prefix_eq env a1 a2 hAgree hj]

/-- Prefix invariance of `evalTreeBlockMirExactClass`: extending a trie arena
with synthesized nodes at indices `≥ k` leaves the strategy-exact MIR
classification unchanged when all guards and `retId` stay below `k`. -/
theorem evalTreeBlockMirExactClass_prefix_eq (guards : List GuardCond)
    (a1 a2 : IdxTrie DagNode) {k m retId : Nat}
    (hAgree : ∀ i, i < k → idxTrieGet a1 i = idxTrieGet a2 i)
    (hKm : k ≤ m) (hG : checkGuardsBounded k guards = true) (hRet : retId < k)
    (env : Nat → Nat) :
    evalTreeBlockMirExactClass guards a1 k retId env =
      evalTreeBlockMirExactClass guards a2 m retId env := by
  dsimp only [evalTreeBlockMirExactClass]
  rw [evalGuards_of_nth_agree
        (listNthOpt_valsOfPrefix_prefix_agree env a1 a2 hAgree hKm) guards hG,
      evalTreeNode_prefix_eq env a1 a2 hAgree hRet]

/-- Core `MirOutcomeRefines` preservation for `treeBlockOptGate`: any
`BoolCertCut` accepted by `treeBlockOptGate` preserves `MirOutcomeRefines` and
Layer 1A `Partial` order at every environment satisfying `TreeSourceEntryPre`.
-/
theorem treeBlockOptGate_preserves_mirOutcomeRefines (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit) (out : TreeCompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode)) (src, out, steps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre src env) :
    MirOutcomeRefines
      (evalTreeBlockMirClass src.guards src.arena src.srcBound src.srcRetId env)
      (evalTreeBlockMirClass out.guardsOut out.arenaOut src.srcBound out.retId
        env) ∧
    (evalTreeBlockMirClass out.guardsOut out.arenaOut src.srcBound out.retId
        env).toPartial ≤
      (evalTreeBlockMirClass src.guards src.arena src.srcBound src.srcRetId
        env).toPartial := by
  have hRef := treeBlockOptGate_cut_sound maxStepsPerNode src out steps hCut
  have hSrc :
      evalTreeSourceBlock src env
        (evalTreeBlockWithGuardsDet src.guards src.arena src.srcBound
          src.srcRetId env) :=
    (evalTreeBlockWithGuards_iff_det _ _ _ _ _ _).2 rfl
  have hTgt :
      evalTreeCompiledBlock src.srcBound out env
        (evalTreeBlockWithGuardsDet out.guardsOut out.arenaOut src.srcBound
          out.retId env) :=
    (evalTreeBlockWithGuards_iff_det _ _ _ _ _ _).2 rfl
  have hOpt :=
    semRefinesUnder_preserves_mirOptRefines hRef hEntry
      (fun _ _ h₁ h₂ => evalTreeBlockWithGuards_det _ _ _ _ _ h₁ h₂) hSrc hTgt
  rw [execOutcomeToMirClass?_evalTreeBlockDet,
      execOutcomeToMirClass?_evalTreeBlockDet] at hOpt
  exact ⟨hOpt.1, (mirOutcomeRefines_iff_partial_le _ _).1 hOpt.1⟩

/-- Core strategy-exact `MirExactOutcomeRefines` preservation for
`treeBlockOptGate`: any accepted `BoolCertCut` preserves
`MirExactOutcomeRefines` and Layer 1A `Partial` order under
`PanicStrategy.abort`. -/
theorem treeBlockOptGate_preserves_mirExactOutcomeRefines
    (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit) (out : TreeCompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode)) (src, out, steps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre src env) :
    MirExactOutcomeRefines
      (evalTreeBlockMirExactClass src.guards src.arena src.srcBound
        src.srcRetId env)
      (evalTreeBlockMirExactClass out.guardsOut out.arenaOut src.srcBound
        out.retId env) ∧
    (evalTreeBlockMirExactClass out.guardsOut out.arenaOut src.srcBound
        out.retId env).toPartial ≤
      (evalTreeBlockMirExactClass src.guards src.arena src.srcBound
        src.srcRetId env).toPartial := by
  have hRef := treeBlockOptGate_cut_sound maxStepsPerNode src out steps hCut
  have hSrc :
      evalTreeSourceBlock src env
        (evalTreeBlockWithGuardsDet src.guards src.arena src.srcBound
          src.srcRetId env) :=
    (evalTreeBlockWithGuards_iff_det _ _ _ _ _ _).2 rfl
  have hTgt :
      evalTreeCompiledBlock src.srcBound out env
        (evalTreeBlockWithGuardsDet out.guardsOut out.arenaOut src.srcBound
          out.retId env) :=
    (evalTreeBlockWithGuards_iff_det _ _ _ _ _ _).2 rfl
  have hOpt :=
    semRefinesUnder_preserves_mirOptRefines hRef hEntry
      (fun _ _ h₁ h₂ => evalTreeBlockWithGuards_det _ _ _ _ _ h₁ h₂) hSrc hTgt
  rw [execOutcomeToMirExactClass?_evalTreeBlockDet,
      execOutcomeToMirExactClass?_evalTreeBlockDet] at hOpt
  exact ⟨hOpt.2, (mirExactOutcomeRefines_iff_partial_le _ _).1 hOpt.2⟩

/-- Deterministic operational semantics of a `UnifiedSourceBlock`. -/
def evalUnifiedSourceDet (src : UnifiedSourceBlock) (env : Nat → Nat) :
    ExecOutcome Nat Unit :=
  match src with
  | .tree s =>
    evalTreeBlockWithGuardsDet s.guards s.arena s.srcBound s.srcRetId env
  | .list s => evalBlockWithGuardsDet s.guards s.arena s.srcRetId env

/-- Deterministic operational semantics of a `UnifiedCompiledBlock`. -/
def evalUnifiedCompiledDet (srcBound : Nat) (out : UnifiedCompiledBlock)
    (env : Nat → Nat) : ExecOutcome Nat Unit :=
  match out with
  | .tree u =>
    evalTreeBlockWithGuardsDet u.guardsOut u.arenaOut srcBound u.retId env
  | .list u => evalBlockWithGuardsDet u.guardsOut u.arenaOut u.retId env

/-- Direct `MirOutcomeClass Value` semantics of a `UnifiedSourceBlock`. -/
def evalUnifiedSourceMirClass (src : UnifiedSourceBlock) (env : Nat → Nat) :
    MirOutcomeClass Value :=
  match src with
  | .tree s => evalTreeBlockMirClass s.guards s.arena s.srcBound s.srcRetId env
  | .list s => evalBlockMirClass s.guards s.arena s.srcRetId env

/-- Direct `MirExactOutcomeClass Value` semantics of a `UnifiedSourceBlock`. -/
def evalUnifiedSourceMirExactClass (src : UnifiedSourceBlock)
    (env : Nat → Nat) : MirExactOutcomeClass Value :=
  match src with
  | .tree s =>
    evalTreeBlockMirExactClass s.guards s.arena s.srcBound s.srcRetId env
  | .list s => evalBlockMirExactClass s.guards s.arena s.srcRetId env

/-- Direct `MirOutcomeClass Value` semantics of a `UnifiedCompiledBlock`. -/
def evalUnifiedCompiledMirClass (srcBound : Nat) (out : UnifiedCompiledBlock)
    (env : Nat → Nat) : MirOutcomeClass Value :=
  match out with
  | .tree u =>
    evalTreeBlockMirClass u.guardsOut u.arenaOut srcBound u.retId env
  | .list u => evalBlockMirClass u.guardsOut u.arenaOut u.retId env

/-- Direct `MirExactOutcomeClass Value` semantics of a `UnifiedCompiledBlock`.
-/
def evalUnifiedCompiledMirExactClass (srcBound : Nat)
    (out : UnifiedCompiledBlock) (env : Nat → Nat) :
    MirExactOutcomeClass Value :=
  match out with
  | .tree u =>
    evalTreeBlockMirExactClass u.guardsOut u.arenaOut srcBound u.retId env
  | .list u => evalBlockMirExactClass u.guardsOut u.arenaOut u.retId env

/-- Representation independence of the unified source classification: a
topologically ordered linear source and its `listToTreeSourceBlock` lift have
the same strategy-exact MIR classification at every environment. -/
theorem evalUnifiedSourceMirExactClass_listToTree (src : SourceBlockUnit)
    (hTopo : checkArenaTopo src.arena = true)
    (hLen : src.arena.length ≤ 65535) (env : Nat → Nat) :
    evalUnifiedSourceMirExactClass (.tree (listToTreeSourceBlock src)) env =
      evalUnifiedSourceMirExactClass (.list src) env :=
  evalTreeBlockMirExactClass_dagListToTrie src.guards src.arena hTopo hLen
    src.srcRetId env

/-- Representation independence of the unified source classification for the
trap-erased `MirOutcomeClass`. -/
theorem evalUnifiedSourceMirClass_listToTree (src : SourceBlockUnit)
    (hTopo : checkArenaTopo src.arena = true)
    (hLen : src.arena.length ≤ 65535) (env : Nat → Nat) :
    evalUnifiedSourceMirClass (.tree (listToTreeSourceBlock src)) env =
      evalUnifiedSourceMirClass (.list src) env :=
  evalTreeBlockMirClass_dagListToTrie src.guards src.arena hTopo hLen
    src.srcRetId env

private theorem evalUnifiedSource_iff_det (src : UnifiedSourceBlock)
    (env : Nat → Nat) (out : ExecOutcome Nat Unit) :
    evalUnifiedSourceBlock src env out ↔
      out = evalUnifiedSourceDet src env := by
  cases src with
  | tree s => exact evalTreeBlockWithGuards_iff_det _ _ _ _ _ _
  | list s => exact evalBlockWithGuards_iff_det _ _ _ _ _

private theorem evalUnifiedCompiled_iff_det (srcBound : Nat)
    (u : UnifiedCompiledBlock) (env : Nat → Nat) (out : ExecOutcome Nat Unit) :
    evalUnifiedCompiledBlock srcBound u env out ↔
      out = evalUnifiedCompiledDet srcBound u env := by
  cases u with
  | tree t => exact evalTreeBlockWithGuards_iff_det _ _ _ _ _ _
  | list l => exact evalBlockWithGuards_iff_det _ _ _ _ _

private theorem execOutcomeToMirClass?_unifiedSourceDet
    (src : UnifiedSourceBlock) (env : Nat → Nat) :
    execOutcomeToMirClass? (evalUnifiedSourceDet src env) =
      some (evalUnifiedSourceMirClass src env) := by
  cases src with
  | tree s => exact execOutcomeToMirClass?_evalTreeBlockDet _ _ _ _ _
  | list s => exact execOutcomeToMirClass?_evalBlockDet _ _ _ _

private theorem execOutcomeToMirExactClass?_unifiedSourceDet
    (src : UnifiedSourceBlock) (env : Nat → Nat) :
    execOutcomeToMirExactClass? (evalUnifiedSourceDet src env) =
      some (evalUnifiedSourceMirExactClass src env) := by
  cases src with
  | tree s => exact execOutcomeToMirExactClass?_evalTreeBlockDet _ _ _ _ _
  | list s => exact execOutcomeToMirExactClass?_evalBlockDet _ _ _ _

private theorem execOutcomeToMirClass?_unifiedCompiledDet (srcBound : Nat)
    (out : UnifiedCompiledBlock) (env : Nat → Nat) :
    execOutcomeToMirClass? (evalUnifiedCompiledDet srcBound out env) =
      some (evalUnifiedCompiledMirClass srcBound out env) := by
  cases out with
  | tree u => exact execOutcomeToMirClass?_evalTreeBlockDet _ _ _ _ _
  | list u => exact execOutcomeToMirClass?_evalBlockDet _ _ _ _

private theorem execOutcomeToMirExactClass?_unifiedCompiledDet (srcBound : Nat)
    (out : UnifiedCompiledBlock) (env : Nat → Nat) :
    execOutcomeToMirExactClass? (evalUnifiedCompiledDet srcBound out env) =
      some (evalUnifiedCompiledMirExactClass srcBound out env) := by
  cases out with
  | tree u => exact execOutcomeToMirExactClass?_evalTreeBlockDet _ _ _ _ _
  | list u => exact execOutcomeToMirExactClass?_evalBlockDet _ _ _ _

/-- `MirOutcomeRefines` preservation directly through `unifiedBlockGate`
(`unifiedBlockGate_cut_sound`). -/
theorem unifiedBlockGate_preserves_mirOutcomeRefines (maxStepsPerNode : Nat)
    (src : UnifiedSourceBlock) (out : UnifiedCompiledBlock)
    (w : TreeOrListWitness)
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (unifiedBlockGate maxStepsPerNode)) (src, out, w))
    (env : Nat → Nat) (hEntry : UnifiedSourceEntryPre src env) :
    MirOutcomeRefines
      (evalUnifiedSourceMirClass src env)
      (evalUnifiedCompiledMirClass (unifiedSrcBound src) out env) ∧
    (evalUnifiedCompiledMirClass (unifiedSrcBound src) out env).toPartial ≤
      (evalUnifiedSourceMirClass src env).toPartial := by
  have hRef := unifiedBlockGate_cut_sound maxStepsPerNode src out w hCut
  have hDet : ∀ o₁ o₂, evalUnifiedSourceBlock src env o₁ →
      evalUnifiedSourceBlock src env o₂ → o₁ = o₂ := by
    intro o₁ o₂ h₁ h₂
    rw [evalUnifiedSource_iff_det] at h₁ h₂
    rw [h₁, h₂]
  have hOpt :=
    semRefinesUnder_preserves_mirOptRefines hRef hEntry hDet
      ((evalUnifiedSource_iff_det src env _).2 rfl)
      ((evalUnifiedCompiled_iff_det (unifiedSrcBound src) out env _).2 rfl)
  rw [execOutcomeToMirClass?_unifiedSourceDet,
      execOutcomeToMirClass?_unifiedCompiledDet] at hOpt
  exact ⟨hOpt.1, (mirOutcomeRefines_iff_partial_le _ _).1 hOpt.1⟩

/-- Strategy-exact `MirExactOutcomeRefines` preservation directly through
`unifiedBlockGate` (`unifiedBlockGate_cut_sound`). -/
theorem unifiedBlockGate_preserves_mirExactOutcomeRefines
    (maxStepsPerNode : Nat)
    (src : UnifiedSourceBlock) (out : UnifiedCompiledBlock)
    (w : TreeOrListWitness)
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (unifiedBlockGate maxStepsPerNode)) (src, out, w))
    (env : Nat → Nat) (hEntry : UnifiedSourceEntryPre src env) :
    MirExactOutcomeRefines
      (evalUnifiedSourceMirExactClass src env)
      (evalUnifiedCompiledMirExactClass (unifiedSrcBound src) out env) ∧
    (evalUnifiedCompiledMirExactClass (unifiedSrcBound src) out
        env).toPartial ≤
      (evalUnifiedSourceMirExactClass src env).toPartial := by
  have hRef := unifiedBlockGate_cut_sound maxStepsPerNode src out w hCut
  have hDet : ∀ o₁ o₂, evalUnifiedSourceBlock src env o₁ →
      evalUnifiedSourceBlock src env o₂ → o₁ = o₂ := by
    intro o₁ o₂ h₁ h₂
    rw [evalUnifiedSource_iff_det] at h₁ h₂
    rw [h₁, h₂]
  have hOpt :=
    semRefinesUnder_preserves_mirOptRefines hRef hEntry hDet
      ((evalUnifiedSource_iff_det src env _).2 rfl)
      ((evalUnifiedCompiled_iff_det (unifiedSrcBound src) out env _).2 rfl)
  rw [execOutcomeToMirExactClass?_unifiedSourceDet,
      execOutcomeToMirExactClass?_unifiedCompiledDet] at hOpt
  exact ⟨hOpt.2, (mirExactOutcomeRefines_iff_partial_le _ _).1 hOpt.2⟩

/-- `MirOutcomeRefines`, `MirExactOutcomeRefines`, and Layer 1A `Partial` order
preservation through the list-sourced `treeOrListBlockGate` (all three accepting
arms, including the cross-backend `.list` output with a `BinSeq` witness), as
the `.list` instance of the `unifiedBlockGate` transport theorems. -/
theorem treeOrListBlockGate_preserves_mirRefines (maxStepsPerNode : Nat)
    (src : SourceBlockUnit) (out : UnifiedCompiledBlock)
    (w : TreeOrListWitness)
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeOrListBlockGate maxStepsPerNode)) (src, out, w))
    (env : Nat → Nat) (hEntry : SourceEntryPre src env) :
    MirOutcomeRefines
      (evalBlockMirClass src.guards src.arena src.srcRetId env)
      (evalUnifiedCompiledMirClass src.arena.length out env) ∧
    MirExactOutcomeRefines
      (evalBlockMirExactClass src.guards src.arena src.srcRetId env)
      (evalUnifiedCompiledMirExactClass src.arena.length out env) ∧
    (evalUnifiedCompiledMirClass src.arena.length out env).toPartial ≤
      (evalBlockMirClass src.guards src.arena src.srcRetId env).toPartial ∧
    (evalUnifiedCompiledMirExactClass src.arena.length out env).toPartial ≤
      (evalBlockMirExactClass src.guards src.arena src.srcRetId
        env).toPartial :=
  have hCutU :
      Anneal.Framework.StepWp.BoolCertCut
        (gateCheckBounded (unifiedBlockGate maxStepsPerNode))
        (.list src, out, w) :=
    Anneal.Framework.StepWp.BoolCertCut.seal _ _ hCut.unseal
  have h1 := unifiedBlockGate_preserves_mirOutcomeRefines maxStepsPerNode
    (.list src) out w hCutU env hEntry
  have h2 := unifiedBlockGate_preserves_mirExactOutcomeRefines maxStepsPerNode
    (.list src) out w hCutU env hEntry
  ⟨h1.1, h2.1, h1.2, h2.2⟩

private theorem evalUnifiedSourceMirExactClass_ne_unsupported
    (src : UnifiedSourceBlock) (env : Nat → Nat) :
    evalUnifiedSourceMirExactClass src env ≠ .unsupported := by
  cases src with
  | tree s => exact evalTreeBlockMirExactClass_ne_unsupported _ _ _ _ _
  | list s => exact evalBlockMirExactClass_ne_unsupported _ _ _ _

private theorem evalUnifiedCompiledMirExactClass_ne_unsupported
    (srcBound : Nat) (out : UnifiedCompiledBlock) (env : Nat → Nat) :
    evalUnifiedCompiledMirExactClass srcBound out env ≠ .unsupported := by
  cases out with
  | tree u => exact evalTreeBlockMirExactClass_ne_unsupported _ _ _ _ _
  | list u => exact evalBlockMirExactClass_ne_unsupported _ _ _ _

private theorem evalUnifiedSourceMirExactClass_ne_trap_panic
    (src : UnifiedSourceBlock) (env : Nat → Nat) :
    evalUnifiedSourceMirExactClass src env ≠ .trap .panic := by
  cases src with
  | tree s => exact evalTreeBlockMirExactClass_ne_trap_panic _ _ _ _ _
  | list s => exact evalBlockMirExactClass_ne_trap_panic _ _ _ _

private theorem evalUnifiedCompiledMirExactClass_ne_trap_panic
    (srcBound : Nat) (out : UnifiedCompiledBlock) (env : Nat → Nat) :
    evalUnifiedCompiledMirExactClass srcBound out env ≠ .trap .panic := by
  cases out with
  | tree u => exact evalTreeBlockMirExactClass_ne_trap_panic _ _ _ _ _
  | list u => exact evalBlockMirExactClass_ne_trap_panic _ _ _ _

/-- Layer 1A `ITree.toPartial` and `runMirCall` certificate transport directly
through `unifiedBlockGate` across ALL backend arms (native `.tree`, linear
`.list`, and cross-backend `.list` output certified by a `BinSeq` witness). -/
theorem unifiedBlockGate_cut_transports_to_mirCallTree_toPartial
    (maxStepsPerNode : Nat) (src : UnifiedSourceBlock)
    (out : UnifiedCompiledBlock) (w : TreeOrListWitness)
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (unifiedBlockGate maxStepsPerNode)) (src, out, w))
    (env : Nat → Nat) (hEntry : UnifiedSourceEntryPre src env)
    {bSrc bTgt : CapturedMir} {fSrc fTgt : Nat} {args : List Value}
    (hSrcCorr : evalUnifiedSourceMirExactClass src env =
      classifyMirExecStateExact (runMirCall bSrc fSrc args))
    (hTgtCorr : evalUnifiedCompiledMirExactClass (unifiedSrcBound src) out env =
      classifyMirExecStateExact (runMirCall bTgt fTgt args))
    (hMem : ∀ v₁ m₁ v₂ m₂,
      runMirCall bSrc fSrc args = .halted (.normal (v₁, m₁)) →
      runMirCall bTgt fTgt args = .halted (.normal (v₂, m₂)) → m₁ = m₂) :
    MirExactOutcomeRefines
      (classifyMirExecStateExact (runMirCall bSrc fSrc args))
      (classifyMirExecStateExact (runMirCall bTgt fTgt args)) ∧
    MirOutcomeRefines
      (classifyMirExecState .abort (runMirCall bSrc fSrc args))
      (classifyMirExecState .abort (runMirCall bTgt fTgt args)) ∧
    (mirCallTree bTgt args).toPartial ≤
      (mirCallTree bSrc args).toPartial := by
  have hExact :=
    (unifiedBlockGate_preserves_mirExactOutcomeRefines maxStepsPerNode src out w
      hCut env hEntry).1
  rw [hSrcCorr, hTgtCorr] at hExact
  have hSrcSet : SettledExec (runMirCall bSrc fSrc args) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [← hSrcCorr]
      exact evalUnifiedSourceMirExactClass_ne_unsupported src env)
  have hTgtSet : SettledExec (runMirCall bTgt fTgt args) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [← hTgtCorr]
      exact evalUnifiedCompiledMirExactClass_ne_unsupported _ out env)
  have hSrcNoP :
      classifyMirExecStateExact (runMirCall bSrc fSrc args) ≠ .trap .panic := by
    rw [← hSrcCorr]
    exact evalUnifiedSourceMirExactClass_ne_trap_panic src env
  have hTgtNoP :
      classifyMirExecStateExact (runMirCall bTgt fTgt args) ≠ .trap .panic := by
    rw [← hTgtCorr]
    exact evalUnifiedCompiledMirExactClass_ne_trap_panic _ out env
  have hErased :
      MirOutcomeRefines
        (classifyMirExecState .abort (runMirCall bSrc fSrc args))
        (classifyMirExecState .abort (runMirCall bTgt fTgt args)) := by
    rw [classifyMirExecState_abort_eq_forget hSrcNoP,
        classifyMirExecState_abort_eq_forget hTgtNoP]
    exact mirExactOutcomeRefines_forget hExact
  exact ⟨hExact, hErased,
    (mirExactOutcomeRefines_iff_mirCallTree_toPartial_le hSrcSet hTgtSet).1
      (mirExactOutcomeRefines_to_full_outcome hExact hMem)⟩

/-- Layer 1A `ITree.toPartial` and `runMirCall` certificate transport directly
through `treeOrListBlockGate` (the `.list`-source instance of
`unifiedBlockGate_cut_transports_to_mirCallTree_toPartial`). -/
theorem treeOrListBlockGate_cut_transports_to_mirCallTree_toPartial
    (maxStepsPerNode : Nat) (src : SourceBlockUnit)
    (out : UnifiedCompiledBlock) (w : TreeOrListWitness)
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeOrListBlockGate maxStepsPerNode)) (src, out, w))
    (env : Nat → Nat) (hEntry : SourceEntryPre src env)
    {bSrc bTgt : CapturedMir} {fSrc fTgt : Nat} {args : List Value}
    (hSrcCorr : evalBlockMirExactClass src.guards src.arena src.srcRetId env =
      classifyMirExecStateExact (runMirCall bSrc fSrc args))
    (hTgtCorr : evalUnifiedCompiledMirExactClass src.arena.length out env =
      classifyMirExecStateExact (runMirCall bTgt fTgt args))
    (hMem : ∀ v₁ m₁ v₂ m₂,
      runMirCall bSrc fSrc args = .halted (.normal (v₁, m₁)) →
      runMirCall bTgt fTgt args = .halted (.normal (v₂, m₂)) → m₁ = m₂) :
    MirExactOutcomeRefines
      (classifyMirExecStateExact (runMirCall bSrc fSrc args))
      (classifyMirExecStateExact (runMirCall bTgt fTgt args)) ∧
    MirOutcomeRefines
      (classifyMirExecState .abort (runMirCall bSrc fSrc args))
      (classifyMirExecState .abort (runMirCall bTgt fTgt args)) ∧
    (mirCallTree bTgt args).toPartial ≤
      (mirCallTree bSrc args).toPartial :=
  unifiedBlockGate_cut_transports_to_mirCallTree_toPartial maxStepsPerNode
    (.list src) out w (Anneal.Framework.StepWp.BoolCertCut.seal _ _ hCut.unseal)
    env hEntry hSrcCorr hTgtCorr hMem

/-- `evalGate`-level MIR outcome preservation for any producer outcome accepted
by `treeBlockOptGate`. -/
theorem treeBlockOptGate_evalGate_preserves_mirRefines {E : Type}
    (maxStepsPerNode : Nat) (src : TreeSourceBlockUnit)
    (raw : RawOutcome E TreeCompiledBlockUnit (BinSeq (Nat × TreeStep)))
    (out : TreeCompiledBlockUnit)
    (hOk : evalGate (treeBlockOptGate maxStepsPerNode) src raw = .ok out)
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre src env) :
    MirOutcomeRefines
      (evalTreeBlockMirClass src.guards src.arena src.srcBound src.srcRetId env)
      (evalTreeBlockMirClass out.guardsOut out.arenaOut src.srcBound out.retId
        env) ∧
    MirExactOutcomeRefines
      (evalTreeBlockMirExactClass src.guards src.arena src.srcBound
        src.srcRetId env)
      (evalTreeBlockMirExactClass out.guardsOut out.arenaOut src.srcBound
        out.retId env) := by
  cases raw with
  | trapped => cases hOk
  | prodErr _ => cases hOk
  | candidate yc wc =>
    have h := (evalGate_candidate_ok_iff _ _ _ _ _).1 hOk
    rw [h.1]
    have hBnd : gateCheckBounded (treeBlockOptGate maxStepsPerNode)
        (src, yc, wc) = true := by
      dsimp only [gateCheckBounded]
      rw [Nat.ble_eq_true_of_le h.2.1, h.2.2]
      rfl
    have hCut := Anneal.Framework.StepWp.BoolCertCut.seal _ _ hBnd
    exact
      ⟨(treeBlockOptGate_preserves_mirOutcomeRefines maxStepsPerNode src yc wc
          hCut env hEntry).1,
       (treeBlockOptGate_preserves_mirExactOutcomeRefines maxStepsPerNode src yc
          wc hCut env hEntry).1⟩

/-- Transport ANY accepted `treeBlockOptGate` `BoolCertCut` across pointwise
`stepMirState` correspondences to `MirExactOutcomeRefines` and
`MirOutcomeRefines`. -/
theorem treeBlockOptGate_cut_transports_to_mirExecState (maxStepsPerNode : Nat)
    (src : TreeSourceBlockUnit) (out : TreeCompiledBlockUnit)
    (steps : BinSeq (Nat × TreeStep))
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode)) (src, out, steps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre src env)
    {stSrc stTgt : MirExecState}
    (hSrcCorr : evalTreeBlockMirExactClass src.guards src.arena src.srcBound
      src.srcRetId env = classifyMirExecStateExact stSrc)
    (hTgtCorr : evalTreeBlockMirExactClass out.guardsOut out.arenaOut
      src.srcBound out.retId env = classifyMirExecStateExact stTgt) :
    MirExactOutcomeRefines (classifyMirExecStateExact stSrc)
      (classifyMirExecStateExact stTgt) ∧
    MirOutcomeRefines (classifyMirExecState .abort stSrc)
      (classifyMirExecState .abort stTgt) := by
  have hExact :=
    (treeBlockOptGate_preserves_mirExactOutcomeRefines maxStepsPerNode src out
      steps hCut env hEntry).1
  have hErased :=
    (treeBlockOptGate_preserves_mirOutcomeRefines maxStepsPerNode src out steps
      hCut env hEntry).1
  rw [hSrcCorr, hTgtCorr] at hExact
  rw [evalTreeBlockMirClass_corresponds_of_exact hSrcCorr,
      evalTreeBlockMirClass_corresponds_of_exact hTgtCorr] at hErased
  exact ⟨hExact, hErased⟩

/-- Transport ANY accepted `treeBlockOptGate` `BoolCertCut` to bidirectional
`MirExactOutcomeEquiv` and `MirOutcomeEquiv` when the source run is defined
(non-UB). -/
theorem treeBlockOptGate_cut_transports_to_mirExecState_equiv
    (maxStepsPerNode : Nat) (src : TreeSourceBlockUnit)
    (out : TreeCompiledBlockUnit) (steps : BinSeq (Nat × TreeStep))
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode)) (src, out, steps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre src env)
    {stSrc stTgt : MirExecState}
    (hSrcCorr : evalTreeBlockMirExactClass src.guards src.arena src.srcBound
      src.srcRetId env = classifyMirExecStateExact stSrc)
    (hTgtCorr : evalTreeBlockMirExactClass out.guardsOut out.arenaOut
      src.srcBound out.retId env = classifyMirExecStateExact stTgt)
    (hSrcDefined : classifyMirExecStateExact stSrc ≠ .ub) :
    MirExactOutcomeEquiv (classifyMirExecStateExact stSrc)
      (classifyMirExecStateExact stTgt) ∧
    MirOutcomeEquiv (classifyMirExecState .abort stSrc)
      (classifyMirExecState .abort stTgt) := by
  have hFwd := treeBlockOptGate_cut_transports_to_mirExecState maxStepsPerNode
    src out steps hCut env hEntry hSrcCorr hTgtCorr
  have hSrcSettled : classifyMirExecStateExact stSrc ≠ .unsupported := by
    rw [← hSrcCorr]
    exact evalTreeBlockMirExactClass_ne_unsupported _ _ _ _ _
  have hEquiv :=
    mirExactOutcomeEquiv_of_refines_of_defined hFwd.1 hSrcDefined hSrcSettled
  have hSrcNoPanic : classifyMirExecStateExact stSrc ≠ .trap .panic := by
    rw [← hSrcCorr]
    exact evalTreeBlockMirExactClass_ne_trap_panic _ _ _ _ _
  have hTgtNoPanic : classifyMirExecStateExact stTgt ≠ .trap .panic := by
    rw [← hTgtCorr]
    exact evalTreeBlockMirExactClass_ne_trap_panic _ _ _ _ _
  refine ⟨hEquiv, hFwd.2, ?_⟩
  rw [classifyMirExecState_abort_eq_forget hSrcNoPanic,
      classifyMirExecState_abort_eq_forget hTgtNoPanic]
  exact mirExactOutcomeRefines_forget hEquiv.2

/-- Layer 1A `ITree.toPartial` certificate transport for `treeBlockOptGate`. -/
theorem treeBlockOptGate_cut_transports_to_mirCallTree_toPartial
    (maxStepsPerNode : Nat) (src : TreeSourceBlockUnit)
    (out : TreeCompiledBlockUnit) (steps : BinSeq (Nat × TreeStep))
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode)) (src, out, steps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre src env)
    {bSrc bTgt : CapturedMir} {fSrc fTgt : Nat} {args : List Value}
    (hSrcCorr : evalTreeBlockMirExactClass src.guards src.arena src.srcBound
      src.srcRetId env = classifyMirExecStateExact (runMirCall bSrc fSrc args))
    (hTgtCorr : evalTreeBlockMirExactClass out.guardsOut out.arenaOut
      src.srcBound out.retId env =
        classifyMirExecStateExact (runMirCall bTgt fTgt args))
    (hMem : ∀ v₁ m₁ v₂ m₂,
      runMirCall bSrc fSrc args = .halted (.normal (v₁, m₁)) →
      runMirCall bTgt fTgt args = .halted (.normal (v₂, m₂)) → m₁ = m₂) :
    (mirCallTree bTgt args).toPartial ≤ (mirCallTree bSrc args).toPartial := by
  have hRef := (treeBlockOptGate_cut_transports_to_mirExecState maxStepsPerNode
    src out steps hCut env hEntry hSrcCorr hTgtCorr).1
  have hSrcSet : SettledExec (runMirCall bSrc fSrc args) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [← hSrcCorr]
      exact evalTreeBlockMirExactClass_ne_unsupported _ _ _ _ _)
  have hTgtSet : SettledExec (runMirCall bTgt fTgt args) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [← hTgtCorr]
      exact evalTreeBlockMirExactClass_ne_unsupported _ _ _ _ _)
  exact (mirExactOutcomeRefines_iff_mirCallTree_toPartial_le hSrcSet hTgtSet).1
    (mirExactOutcomeRefines_to_full_outcome hRef hMem)

/-- Bidirectional Layer 1A `ITree.toPartial` transport for `treeBlockOptGate`
when the source run is defined (non-UB). -/
theorem treeBlockOptGate_cut_transports_to_mirCallTree_toPartial_equiv
    (maxStepsPerNode : Nat) (src : TreeSourceBlockUnit)
    (out : TreeCompiledBlockUnit) (steps : BinSeq (Nat × TreeStep))
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode)) (src, out, steps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre src env)
    {bSrc bTgt : CapturedMir} {fSrc fTgt : Nat} {args : List Value}
    (hSrcCorr : evalTreeBlockMirExactClass src.guards src.arena src.srcBound
      src.srcRetId env = classifyMirExecStateExact (runMirCall bSrc fSrc args))
    (hTgtCorr : evalTreeBlockMirExactClass out.guardsOut out.arenaOut
      src.srcBound out.retId env =
        classifyMirExecStateExact (runMirCall bTgt fTgt args))
    (hSrcDefined : classifyMirExecStateExact (runMirCall bSrc fSrc args) ≠ .ub)
    (hMem : ∀ v₁ m₁ v₂ m₂,
      runMirCall bSrc fSrc args = .halted (.normal (v₁, m₁)) →
      runMirCall bTgt fTgt args = .halted (.normal (v₂, m₂)) → m₁ = m₂) :
    (mirCallTree bTgt args).toPartial ≤ (mirCallTree bSrc args).toPartial ∧
    (mirCallTree bSrc args).toPartial ≤ (mirCallTree bTgt args).toPartial := by
  have hEq := (treeBlockOptGate_cut_transports_to_mirExecState_equiv
    maxStepsPerNode src out steps hCut env hEntry hSrcCorr hTgtCorr
    hSrcDefined).1
  have hSrcSet : SettledExec (runMirCall bSrc fSrc args) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [← hSrcCorr]
      exact evalTreeBlockMirExactClass_ne_unsupported _ _ _ _ _)
  have hTgtSet : SettledExec (runMirCall bTgt fTgt args) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [← hTgtCorr]
      exact evalTreeBlockMirExactClass_ne_unsupported _ _ _ _ _)
  exact
    ⟨(mirExactOutcomeRefines_iff_mirCallTree_toPartial_le hSrcSet hTgtSet).1
       (mirExactOutcomeRefines_to_full_outcome hEq.1 hMem),
     (mirExactOutcomeRefines_iff_mirCallTree_toPartial_le hTgtSet hSrcSet).1
       (mirExactOutcomeRefines_to_full_outcome hEq.2
         (fun v₁ m₁ v₂ m₂ hT hS => (hMem v₂ m₂ v₁ m₁ hS hT).symm))⟩

/-! ## 5. Concrete Two-Gate `V2026_06_01` Capstones -/

/-- Source `TreeSourceBlockUnit` (`srcBound = 3`, nodes `0..2` only) for
checked `u64` addition. The target `u64UncheckedAddTreeOpt` synthesizes
node `3` (`addNuw`) above `srcBound = 3`. -/
def u64CheckedAddTreeSrcAt (tier : TrustTier) : TreeSourceBlockUnit :=
  { guards := [.addNoOverflow 0 1]
    arena :=
      dagListToTrie
        [ { op := .var 0, args := [] },       -- 0: a
          { op := .var 1, args := [] },       -- 1: b
          { op := .addWrap, args := [0, 1] } ] -- 2: a +_w b
    srcBound := 3
    srcRetId := 2
    candidates := [{ tier := tier, fact := .addNoOverflow 0 1 }] }

def u64CheckedAddTreeSrc : TreeSourceBlockUnit :=
  u64CheckedAddTreeSrcAt .proven

/-- Guard-elided unchecked `u64` addition synthesizing node `3` (`a +_nuw b`)
at index `≥ srcBound = 3`. -/
def u64UncheckedAddTreeOpt : TreeCompiledBlockUnit :=
  { guardsOut := []
    arenaOut :=
      idxTrieSet u64CheckedAddTreeSrc.arena 3 { op := .addNuw, args := [0, 1] }
    retId := 3 }

/-- Guard-elided wrapping `u64` addition reusing synthesized node `3` in its
proof trace (`2 ≡ 3 ⊑ 2`). -/
def u64WrappingAddTreeOpt : TreeCompiledBlockUnit :=
  { guardsOut := []
    arenaOut := u64UncheckedAddTreeOpt.arenaOut
    retId := 2 }

def u64CheckedAddTreeToUncheckedSteps : BinSeq (Nat × TreeStep) :=
  .single (0, .biRule (.promoteAddNuw 0 0 1) 2 3)

def u64CheckedAddTreeToWrappingSteps : BinSeq (Nat × TreeStep) :=
  .branch
    (.branch
      (.single (0, .biRule (.promoteAddNuw 0 0 1) 2 3))
      (.single (1, .dirRule (.dropAddNuw 0 1) 3 2)))
    (.single (2, .trans 0 1))

/-- Source `TreeSourceBlockUnit` (`srcBound = 3`, nodes `0..2` only) for
checked `u64` subtraction. -/
def u64CheckedSubTreeSrcAt (tier : TrustTier) : TreeSourceBlockUnit :=
  { guards := [.subNoUnderflow 0 1]
    arena :=
      dagListToTrie
        [ { op := .var 0, args := [] },       -- 0: a
          { op := .var 1, args := [] },       -- 1: b
          { op := .subWrap, args := [0, 1] } ] -- 2: a -_w b
    srcBound := 3
    srcRetId := 2
    candidates := [{ tier := tier, fact := .subNoUnderflow 0 1 }] }

def u64CheckedSubTreeSrc : TreeSourceBlockUnit :=
  u64CheckedSubTreeSrcAt .proven

/-- Guard-elided unchecked `u64` subtraction synthesizing node `3` (`a -_nuw b`)
at index `≥ srcBound = 3`. -/
def u64UncheckedSubTreeOpt : TreeCompiledBlockUnit :=
  { guardsOut := []
    arenaOut :=
      idxTrieSet u64CheckedSubTreeSrc.arena 3 { op := .subNuw, args := [0, 1] }
    retId := 3 }

/-- Guard-elided wrapping `u64` subtraction. -/
def u64WrappingSubTreeOpt : TreeCompiledBlockUnit :=
  { guardsOut := []
    arenaOut := u64UncheckedSubTreeOpt.arenaOut
    retId := 2 }

def u64CheckedSubTreeToUncheckedSteps : BinSeq (Nat × TreeStep) :=
  .single (0, .biRule (.promoteSubNuw 0 0 1) 2 3)

def u64CheckedSubTreeToWrappingSteps : BinSeq (Nat × TreeStep) :=
  .branch
    (.branch
      (.single (0, .biRule (.promoteSubNuw 0 0 1) 2 3))
      (.single (1, .dirRule (.dropSubNuw 0 1) 3 2)))
    (.single (2, .trans 0 1))

private theorem treeCanonMem_checked_add (a b : Nat) {v : Value} {m : Memory}
    (h : runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
      (uintArgs2 .u64 a b) = .halted (.normal (v, m))) :
    m = canonInitMemory := by
  cases hB : Nat.ble (modPow2 (uintWidth .u64)) (a + b) with
  | false =>
    have hOk := runMirCall_checked_add_ok .u64 .abort a b
      (nat_lt_of_ble_false_bridge hB)
    dsimp only [PanicStrategy.toUnwindAction] at hOk
    rw [hOk] at h
    injection h with hN; injection hN with hP
    exact (congrArg Prod.snd hP).symm
  | true =>
    have hTr := runMirCall_checked_add_trap .u64 .abort a b
      (Nat.le_of_ble_eq_true hB)
    dsimp only [PanicStrategy.toUnwindAction,
      PanicStrategy.toTrapOutcome] at hTr
    rw [hTr] at h; nomatch h

private theorem treeCanonMem_unchecked_add (a b : Nat) {v : Value} {m : Memory}
    (h : runMirCall (mkUncheckedArithBody .u64 .add) 2
      (uintArgs2 .u64 a b) = .halted (.normal (v, m))) :
    m = canonInitMemory := by
  cases hB : Nat.ble (modPow2 (uintWidth .u64)) (a + b) with
  | false =>
    rw [runMirCall_unchecked_add_ok .u64 a b
      (nat_lt_of_ble_false_bridge hB)] at h
    injection h with hN; injection hN with hP
    exact (congrArg Prod.snd hP).symm
  | true =>
    rw [runMirCall_unchecked_add_ub .u64 a b (Nat.le_of_ble_eq_true hB)] at h
    nomatch h

private theorem treeCanonMem_wrapping_add (a b : Nat) {v : Value} {m : Memory}
    (h : runMirCall (mkWrappingArithBody .u64 .add) 2
      (uintArgs2 .u64 a b) = .halted (.normal (v, m))) :
    m = canonInitMemory := by
  rw [runMirCall_wrapping_add .u64 a b] at h
  injection h with hN; injection hN with hP
  exact (congrArg Prod.snd hP).symm

private theorem treeCanonMem_checked_sub (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64))
    {v : Value} {m : Memory}
    (h : runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
      (uintArgs2 .u64 a b) = .halted (.normal (v, m))) :
    m = canonInitMemory := by
  cases hB : Nat.ble b a with
  | true =>
    have hOk := runMirCall_checked_sub_ok .u64 .abort a b ha hb
      (Nat.le_of_ble_eq_true hB)
    dsimp only [PanicStrategy.toUnwindAction] at hOk
    rw [hOk] at h
    injection h with hN; injection hN with hP
    exact (congrArg Prod.snd hP).symm
  | false =>
    have hTr := runMirCall_checked_sub_trap .u64 .abort a b ha hb
      (nat_lt_of_ble_false_bridge hB)
    dsimp only [PanicStrategy.toUnwindAction,
      PanicStrategy.toTrapOutcome] at hTr
    rw [hTr] at h; nomatch h

private theorem treeCanonMem_unchecked_sub (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) {v : Value} {m : Memory}
    (h : runMirCall (mkUncheckedArithBody .u64 .sub) 2
      (uintArgs2 .u64 a b) = .halted (.normal (v, m))) :
    m = canonInitMemory := by
  cases hB : Nat.ble b a with
  | true =>
    rw [runMirCall_unchecked_sub_ok .u64 a b ha
      (Nat.le_of_ble_eq_true hB)] at h
    injection h with hN; injection hN with hP
    exact (congrArg Prod.snd hP).symm
  | false =>
    rw [runMirCall_unchecked_sub_ub .u64 a b
      (nat_lt_of_ble_false_bridge hB)] at h
    nomatch h

private theorem u64CheckedAddTreeSrc_prefix_agree (i : Nat) (hi : i < 3) :
    idxTrieGet u64CheckedAddTreeSrc.arena i =
      idxTrieGet (dagListToTrie u64CheckedAddArena) i :=
  eq_of_optDagNodeBeq
    (checkRange16_sound
      (fun k =>
        optDagNodeBeq (idxTrieGet u64CheckedAddTreeSrc.arena k)
          (idxTrieGet (dagListToTrie u64CheckedAddArena) k))
      (n := 3) rfl i hi)

private theorem u64CheckedSubTreeSrc_prefix_agree (i : Nat) (hi : i < 3) :
    idxTrieGet u64CheckedSubTreeSrc.arena i =
      idxTrieGet (dagListToTrie u64CheckedSubArena) i :=
  eq_of_optDagNodeBeq
    (checkRange16_sound
      (fun k =>
        optDagNodeBeq (idxTrieGet u64CheckedSubTreeSrc.arena k)
          (idxTrieGet (dagListToTrie u64CheckedSubArena) k))
      (n := 3) rfl i hi)

/-- `TreeSourceEntryPre u64CheckedAddTreeSrc (env2 a b)` holds iff
`a + b < 2^64` for all `u64`-ranged `a, b`, transported from the linear
`sourceEntryPre_u64CheckedAdd_iff` through prefix invariance and
`valsOfPrefix_dagListToTrie_eq_evalArena`. -/
theorem treeSourceEntryPre_u64CheckedAdd_iff (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    TreeSourceEntryPre u64CheckedAddTreeSrc (env2 a b) ↔
      a + b < modPow2 (uintWidth .u64) := by
  have hPref :=
    allCtxFactsHold_of_nth_agree
      (listNthOpt_valsOfPrefix_prefix_agree (env2 a b)
        u64CheckedAddTreeSrc.arena (dagListToTrie u64CheckedAddArena)
        (k := 3) (m := u64CheckedAddArena.length)
        u64CheckedAddTreeSrc_prefix_agree (Nat.le_of_ble_eq_true rfl))
      [.addNoOverflow 0 1] rfl
  rw [valsOfPrefix_dagListToTrie_eq_evalArena (env2 a b) u64CheckedAddArena rfl
    (Nat.le_of_ble_eq_true rfl)] at hPref
  exact hPref.trans (sourceEntryPre_u64CheckedAdd_iff a b ha hb)

/-- `TreeSourceEntryPre u64CheckedSubTreeSrc (env2 a b)` holds iff `b ≤ a` for
all `u64`-ranged `a, b`, transported from `sourceEntryPre_u64CheckedSub_iff`.
-/
theorem treeSourceEntryPre_u64CheckedSub_iff (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    TreeSourceEntryPre u64CheckedSubTreeSrc (env2 a b) ↔ b ≤ a := by
  have hPref :=
    allCtxFactsHold_of_nth_agree
      (listNthOpt_valsOfPrefix_prefix_agree (env2 a b)
        u64CheckedSubTreeSrc.arena (dagListToTrie u64CheckedSubArena)
        (k := 3) (m := u64CheckedSubArena.length)
        u64CheckedSubTreeSrc_prefix_agree (Nat.le_of_ble_eq_true rfl))
      [.subNoUnderflow 0 1] rfl
  rw [valsOfPrefix_dagListToTrie_eq_evalArena (env2 a b) u64CheckedSubArena rfl
    (Nat.le_of_ble_eq_true rfl)] at hPref
  exact hPref.trans (sourceEntryPre_u64CheckedSub_iff a b ha hb)

/-- `u64CheckedAddTreeSrc` corresponds to
`mkCheckedArithBody .u64 .add .terminate`, transported from the linear
`u64CheckedAddSrc_corresponds_stepMirState` through
`evalTreeBlockMirExactClass_prefix_eq` and
`evalTreeBlockMirExactClass_dagListToTrie`. -/
theorem u64CheckedAddTreeSrc_corresponds_stepMirState (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    evalTreeBlockMirExactClass u64CheckedAddTreeSrc.guards
        u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
        u64CheckedAddTreeSrc.srcRetId (env2 a b) =
      classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)) :=
  (evalTreeBlockMirExactClass_prefix_eq [.addNoOverflow 0 1]
      u64CheckedAddTreeSrc.arena (dagListToTrie u64CheckedAddArena)
      u64CheckedAddTreeSrc_prefix_agree (Nat.le_of_ble_eq_true rfl) rfl
      (Nat.le_of_ble_eq_true rfl) (env2 a b)).trans
    ((evalTreeBlockMirExactClass_dagListToTrie [.addNoOverflow 0 1]
        u64CheckedAddArena rfl (Nat.le_of_ble_eq_true rfl) 2 (env2 a b)).trans
      (u64CheckedAddSrc_corresponds_stepMirState a b ha hb))

/-- `u64UncheckedAddTreeOpt` corresponds to `mkUncheckedArithBody .u64 .add`,
transported from the linear `u64UncheckedAddOpt` correspondence through
`evalTreeBlockMirExactClass_dagListToTrie_noGuards`. -/
theorem u64UncheckedAddTreeOpt_corresponds_stepMirState (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    evalTreeBlockMirExactClass u64UncheckedAddTreeOpt.guardsOut
        u64UncheckedAddTreeOpt.arenaOut u64CheckedAddTreeSrc.srcBound
        u64UncheckedAddTreeOpt.retId (env2 a b) =
      classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 a b)) :=
  (evalTreeBlockMirExactClass_dagListToTrie_noGuards u64CheckedAddArena rfl
      (Nat.le_of_ble_eq_true rfl) 3 3 (env2 a b)).trans
    (u64UncheckedAddOpt_corresponds_stepMirState a b ha hb)

/-- `u64WrappingAddTreeOpt` corresponds to `mkWrappingArithBody .u64 .add`,
transported from the linear `u64WrappingAddOpt` correspondence. -/
theorem u64WrappingAddTreeOpt_corresponds_stepMirState (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    evalTreeBlockMirExactClass u64WrappingAddTreeOpt.guardsOut
        u64WrappingAddTreeOpt.arenaOut u64CheckedAddTreeSrc.srcBound
        u64WrappingAddTreeOpt.retId (env2 a b) =
      classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .add) 2
          (uintArgs2 .u64 a b)) :=
  (evalTreeBlockMirExactClass_dagListToTrie_noGuards u64CheckedAddArena rfl
      (Nat.le_of_ble_eq_true rfl) 2 3 (env2 a b)).trans
    (u64WrappingAddOpt_corresponds_stepMirState a b ha hb)

/-- `u64CheckedSubTreeSrc` corresponds to
`mkCheckedArithBody .u64 .sub .terminate`, transported from the linear
`u64CheckedSubSrc_corresponds_stepMirState` through
`evalTreeBlockMirExactClass_prefix_eq` and
`evalTreeBlockMirExactClass_dagListToTrie`. -/
theorem u64CheckedSubTreeSrc_corresponds_stepMirState (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    evalTreeBlockMirExactClass u64CheckedSubTreeSrc.guards
        u64CheckedSubTreeSrc.arena u64CheckedSubTreeSrc.srcBound
        u64CheckedSubTreeSrc.srcRetId (env2 a b) =
      classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)) :=
  (evalTreeBlockMirExactClass_prefix_eq [.subNoUnderflow 0 1]
      u64CheckedSubTreeSrc.arena (dagListToTrie u64CheckedSubArena)
      u64CheckedSubTreeSrc_prefix_agree (Nat.le_of_ble_eq_true rfl) rfl
      (Nat.le_of_ble_eq_true rfl) (env2 a b)).trans
    ((evalTreeBlockMirExactClass_dagListToTrie [.subNoUnderflow 0 1]
        u64CheckedSubArena rfl (Nat.le_of_ble_eq_true rfl) 2 (env2 a b)).trans
      (u64CheckedSubSrc_corresponds_stepMirState a b ha hb))

/-- `u64UncheckedSubTreeOpt` corresponds to `mkUncheckedArithBody .u64 .sub`,
transported from the linear `u64UncheckedSubOpt` correspondence. -/
theorem u64UncheckedSubTreeOpt_corresponds_stepMirState (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    evalTreeBlockMirExactClass u64UncheckedSubTreeOpt.guardsOut
        u64UncheckedSubTreeOpt.arenaOut u64CheckedSubTreeSrc.srcBound
        u64UncheckedSubTreeOpt.retId (env2 a b) =
      classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 a b)) :=
  (evalTreeBlockMirExactClass_dagListToTrie_noGuards u64CheckedSubArena rfl
      (Nat.le_of_ble_eq_true rfl) 3 3 (env2 a b)).trans
    (u64UncheckedSubOpt_corresponds_stepMirState a b ha hb)

/-- Standalone `treeBlockOptGate` transport for checked-to-unchecked `u64`
addition at every non-overflowing input `a + b < 2^64`. Shared by both
two-gate capstones (`farkasMirGate` / `natCutIdxGate`) and the unrestricted
`any_env` transport. -/
theorem u64_add_treeBlockOpt_cut_to_stepMirState
    (maxStepsPerNode : Nat) (treeSteps : BinSeq (Nat × TreeStep))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedAddTreeSrc, u64UncheckedAddTreeOpt, treeSteps))
    (a b : Nat) (hSum : a + b < modPow2 (uintWidth .u64)) :
    TreeSourceEntryPre u64CheckedAddTreeSrc (env2 a b) ∧
    SemRefinesUnder (TreeSourceEntryPre u64CheckedAddTreeSrc)
      (evalTreeSourceBlock u64CheckedAddTreeSrc)
      (evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound
        u64UncheckedAddTreeOpt) ∧
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 a b))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 a b)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial := by
  have hA : a < modPow2 (uintWidth .u64) :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hSum
  have hB : b < modPow2 (uintWidth .u64) :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSum
  have hEntry := (treeSourceEntryPre_u64CheckedAdd_iff a b hA hB).2 hSum
  have hOk := runMirCall_checked_add_ok .u64 .abort a b hSum
  dsimp only [PanicStrategy.toUnwindAction] at hOk
  have hDef :
      classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)) ≠ .ub := by
    rw [hOk]; intro h; nomatch h
  have hEq :=
    treeBlockOptGate_cut_transports_to_mirExecState_equiv maxStepsPerNode
      u64CheckedAddTreeSrc u64UncheckedAddTreeOpt treeSteps hTree (env2 a b)
      hEntry (u64CheckedAddTreeSrc_corresponds_stepMirState a b hA hB)
      (u64UncheckedAddTreeOpt_corresponds_stepMirState a b hA hB) hDef
  have hPart :=
    treeBlockOptGate_cut_transports_to_mirCallTree_toPartial_equiv
      maxStepsPerNode u64CheckedAddTreeSrc u64UncheckedAddTreeOpt treeSteps
      hTree (env2 a b) hEntry
      (u64CheckedAddTreeSrc_corresponds_stepMirState a b hA hB)
      (u64UncheckedAddTreeOpt_corresponds_stepMirState a b hA hB) hDef
      (fun _ _ _ _ hS hT =>
        (treeCanonMem_checked_add a b hS).trans
          (treeCanonMem_unchecked_add a b hT).symm)
  exact ⟨hEntry, treeBlockOptGate_cut_sound maxStepsPerNode _ _ _ hTree,
    hEq.2, hEq.1, hPart.1, hPart.2⟩

/-- Standalone `treeBlockOptGate` transport for checked-to-unchecked `u64`
subtraction at every non-underflowing input `b ≤ a < 2^64`. Shared by both
two-gate capstones (`farkasMirGate` / `natCutIdxGate`) and `any_env`. -/
theorem u64_sub_treeBlockOpt_cut_to_stepMirState
    (maxStepsPerNode : Nat) (treeSteps : BinSeq (Nat × TreeStep))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedSubTreeSrc, u64UncheckedSubTreeOpt, treeSteps))
    (a b : Nat) (hA : a < modPow2 (uintWidth .u64)) (hLe : b ≤ a) :
    TreeSourceEntryPre u64CheckedSubTreeSrc (env2 a b) ∧
    SemRefinesUnder (TreeSourceEntryPre u64CheckedSubTreeSrc)
      (evalTreeSourceBlock u64CheckedSubTreeSrc)
      (evalTreeCompiledBlock u64CheckedSubTreeSrc.srcBound
        u64UncheckedSubTreeOpt) ∧
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 a b))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 a b)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial := by
  have hB : b < modPow2 (uintWidth .u64) := Nat.lt_of_le_of_lt hLe hA
  have hEntry := (treeSourceEntryPre_u64CheckedSub_iff a b hA hB).2 hLe
  have hOk := runMirCall_checked_sub_ok .u64 .abort a b hA hB hLe
  dsimp only [PanicStrategy.toUnwindAction] at hOk
  have hDef :
      classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)) ≠ .ub := by
    rw [hOk]; intro h; nomatch h
  have hEq :=
    treeBlockOptGate_cut_transports_to_mirExecState_equiv maxStepsPerNode
      u64CheckedSubTreeSrc u64UncheckedSubTreeOpt treeSteps hTree (env2 a b)
      hEntry (u64CheckedSubTreeSrc_corresponds_stepMirState a b hA hB)
      (u64UncheckedSubTreeOpt_corresponds_stepMirState a b hA hB) hDef
  have hPart :=
    treeBlockOptGate_cut_transports_to_mirCallTree_toPartial_equiv
      maxStepsPerNode u64CheckedSubTreeSrc u64UncheckedSubTreeOpt treeSteps
      hTree (env2 a b) hEntry
      (u64CheckedSubTreeSrc_corresponds_stepMirState a b hA hB)
      (u64UncheckedSubTreeOpt_corresponds_stepMirState a b hA hB) hDef
      (fun _ _ _ _ hS hT =>
        (treeCanonMem_checked_sub a b hA hB hS).trans
          (treeCanonMem_unchecked_sub a b hA hT).symm)
  exact ⟨hEntry, treeBlockOptGate_cut_sound maxStepsPerNode _ _ _ hTree,
    hEq.2, hEq.1, hPart.1, hPart.2⟩

/-- Two-gate `V2026_06_01` capstone connecting `farkasMirGate`
(`evalScalarBinOp` overflow freedom + `.proven` `CtxFact`) with ANY accepted
`treeBlockOptGate` `BoolCertCut` (`srcBound` synthesis + guard elision ->
`MirOutcomeEquiv`, `MirExactOutcomeEquiv`, and Layer 1A `ITree.toPartial`). -/
theorem u64_add_farkasMirGate_and_treeBlockOpt_to_stepMirState
    (maxSteps maxStepsPerNode : Nat)
    (hyps : List NatCutIneq) (lhsExpr rhsExpr : NatLinExpr)
    (cert : FarkasMirCert) (treeSteps : BinSeq (Nat × TreeStep))
    (hFarkas : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (farkasMirGate maxSteps))
      (.uintAddNoOverflow .u64 hyps lhsExpr rhsExpr, (), cert))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedAddTreeSrc, u64UncheckedAddTreeOpt, treeSteps))
    (env : List Nat) (locals : List LocalSlot) (mem : Memory) :
    HypsImp (NatCutIneq.holds env) hyps
      (evalScalarBinOp .addUnchecked
          ⟨lhsExpr.eval env, uintBytes .u64⟩ ⟨rhsExpr.eval env, uintBytes .u64⟩
          locals mem false =
          .ok (.scalar ⟨lhsExpr.eval env + rhsExpr.eval env, uintBytes .u64⟩)
            locals mem ∧
       evalScalarBinOp .addWithOverflow
          ⟨lhsExpr.eval env, uintBytes .u64⟩ ⟨rhsExpr.eval env, uintBytes .u64⟩
          locals mem false =
          .ok (.aggregate 0
            [.scalar ⟨lhsExpr.eval env + rhsExpr.eval env, uintBytes .u64⟩,
             .scalar ⟨0, 1⟩]) locals mem ∧
       TreeSourceEntryPre u64CheckedAddTreeSrc
          (env2 (lhsExpr.eval env) (rhsExpr.eval env)) ∧
       SemRefinesUnder (TreeSourceEntryPre u64CheckedAddTreeSrc)
          (evalTreeSourceBlock u64CheckedAddTreeSrc)
          (evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound
            u64UncheckedAddTreeOpt) ∧
       MirOutcomeEquiv
          (classifyMirExecState .abort
            (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecState .abort
            (runMirCall (mkUncheckedArithBody .u64 .add) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       MirExactOutcomeEquiv
          (classifyMirExecStateExact
            (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecStateExact
            (runMirCall (mkUncheckedArithBody .u64 .add) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       (mirCallTree (mkUncheckedArithBody .u64 .add)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ∧
       (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkUncheckedArithBody .u64 .add)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial) :=
  hypsImp_concl_mono
    (fun hDen =>
      ⟨hDen.2.2.1, hDen.2.2.2,
       u64_add_treeBlockOpt_cut_to_stepMirState maxStepsPerNode treeSteps hTree
         (lhsExpr.eval env) (rhsExpr.eval env) hDen.1⟩)
    (farkasMirGate_cut_sound maxSteps
      (.uintAddNoOverflow .u64 hyps lhsExpr rhsExpr) cert hFarkas
      env locals mem)

/-- Two-gate `V2026_06_01` capstone connecting `natCutIdxGate`
(`evalScalarBinOp` overflow freedom + `.proven` `CtxFact`) with ANY accepted
`treeBlockOptGate` `BoolCertCut` for `u64` addition. -/
theorem u64_add_natCutIdxGate_and_treeBlockOpt_to_stepMirState
    (maxSteps maxStepsPerNode : Nat)
    (hyps : List NatCutIneq) (lhsExpr rhsExpr : NatLinExpr)
    (cutSteps : List CutStep) (treeSteps : BinSeq (Nat × TreeStep))
    (hIdx : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (natCutIdxGate maxSteps))
      (⟨hyps, ⟨.add (.add lhsExpr rhsExpr) (.cst 1),
        .cst (modPow2 (uintWidth .u64))⟩⟩, (), cutSteps))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedAddTreeSrc, u64UncheckedAddTreeOpt, treeSteps))
    (env : List Nat) (locals : List LocalSlot) (mem : Memory) :
    HypsImp (NatCutIneq.holds env) hyps
      (evalScalarBinOp .addUnchecked
          ⟨lhsExpr.eval env, uintBytes .u64⟩ ⟨rhsExpr.eval env, uintBytes .u64⟩
          locals mem false =
          .ok (.scalar ⟨lhsExpr.eval env + rhsExpr.eval env, uintBytes .u64⟩)
            locals mem ∧
       evalScalarBinOp .addWithOverflow
          ⟨lhsExpr.eval env, uintBytes .u64⟩ ⟨rhsExpr.eval env, uintBytes .u64⟩
          locals mem false =
          .ok (.aggregate 0
            [.scalar ⟨lhsExpr.eval env + rhsExpr.eval env, uintBytes .u64⟩,
             .scalar ⟨0, 1⟩]) locals mem ∧
       TreeSourceEntryPre u64CheckedAddTreeSrc
          (env2 (lhsExpr.eval env) (rhsExpr.eval env)) ∧
       SemRefinesUnder (TreeSourceEntryPre u64CheckedAddTreeSrc)
          (evalTreeSourceBlock u64CheckedAddTreeSrc)
          (evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound
            u64UncheckedAddTreeOpt) ∧
       MirOutcomeEquiv
          (classifyMirExecState .abort
            (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecState .abort
            (runMirCall (mkUncheckedArithBody .u64 .add) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       MirExactOutcomeEquiv
          (classifyMirExecStateExact
            (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecStateExact
            (runMirCall (mkUncheckedArithBody .u64 .add) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       (mirCallTree (mkUncheckedArithBody .u64 .add)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ∧
       (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkUncheckedArithBody .u64 .add)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial) :=
  hypsImp_concl_mono
    (fun hDen =>
      ⟨hDen.2.2.1, hDen.2.2.2,
       u64_add_treeBlockOpt_cut_to_stepMirState maxStepsPerNode treeSteps hTree
         (lhsExpr.eval env) (rhsExpr.eval env) hDen.1⟩)
    (natCutIdxGate_discharges_uint_add_no_overflow maxSteps .u64 hyps lhsExpr
      rhsExpr cutSteps hIdx env locals mem)

/-- Two-gate `V2026_06_01` capstone connecting `farkasMirGate`
(`evalScalarBinOp` underflow freedom + `.proven` `CtxFact`) with ANY accepted
`treeBlockOptGate` `BoolCertCut` for certified `u64` subtraction. -/
theorem u64_sub_farkasMirGate_and_treeBlockOpt_to_stepMirState
    (maxSteps maxStepsPerNode : Nat)
    (hyps : List NatCutIneq) (lhsExpr rhsExpr : NatLinExpr)
    (cert : FarkasMirCert) (treeSteps : BinSeq (Nat × TreeStep))
    (hFarkas : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (farkasMirGate maxSteps))
      (.uintSubNoUnderflowCertified .u64 hyps lhsExpr rhsExpr, (), cert))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedSubTreeSrc, u64UncheckedSubTreeOpt, treeSteps))
    (env : List Nat) (locals : List LocalSlot) (mem : Memory) :
    HypsImp (NatCutIneq.holds env) hyps
      (evalScalarBinOp .subUnchecked
          ⟨lhsExpr.eval env, uintBytes .u64⟩ ⟨rhsExpr.eval env, uintBytes .u64⟩
          locals mem false =
          .ok (.scalar ⟨lhsExpr.eval env - rhsExpr.eval env, uintBytes .u64⟩)
            locals mem ∧
       evalScalarBinOp .subWithOverflow
          ⟨lhsExpr.eval env, uintBytes .u64⟩ ⟨rhsExpr.eval env, uintBytes .u64⟩
          locals mem false =
          .ok (.aggregate 0
            [.scalar ⟨lhsExpr.eval env - rhsExpr.eval env, uintBytes .u64⟩,
             .scalar ⟨0, 1⟩]) locals mem ∧
       TreeSourceEntryPre u64CheckedSubTreeSrc
          (env2 (lhsExpr.eval env) (rhsExpr.eval env)) ∧
       SemRefinesUnder (TreeSourceEntryPre u64CheckedSubTreeSrc)
          (evalTreeSourceBlock u64CheckedSubTreeSrc)
          (evalTreeCompiledBlock u64CheckedSubTreeSrc.srcBound
            u64UncheckedSubTreeOpt) ∧
       MirOutcomeEquiv
          (classifyMirExecState .abort
            (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecState .abort
            (runMirCall (mkUncheckedArithBody .u64 .sub) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       MirExactOutcomeEquiv
          (classifyMirExecStateExact
            (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecStateExact
            (runMirCall (mkUncheckedArithBody .u64 .sub) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       (mirCallTree (mkUncheckedArithBody .u64 .sub)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ∧
       (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkUncheckedArithBody .u64 .sub)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial) :=
  hypsImp_concl_mono
    (fun hDen =>
      ⟨hDen.2.2.2.1, hDen.2.2.2.2,
       u64_sub_treeBlockOpt_cut_to_stepMirState maxStepsPerNode treeSteps hTree
         (lhsExpr.eval env) (rhsExpr.eval env) hDen.1 hDen.2.1⟩)
    (farkasMirGate_cut_sound maxSteps
      (.uintSubNoUnderflowCertified .u64 hyps lhsExpr rhsExpr) cert hFarkas
      env locals mem)

/-- Two-gate `V2026_06_01` capstone connecting `natCutIdxGate`
(`evalScalarBinOp` underflow freedom + `.proven` `CtxFact`) with ANY accepted
`treeBlockOptGate` `BoolCertCut` for certified `u64` subtraction. -/
theorem u64_sub_natCutIdxGate_and_treeBlockOpt_to_stepMirState
    (maxSteps maxStepsPerNode : Nat)
    (hyps : List NatCutIneq) (lhsExpr rhsExpr : NatLinExpr)
    (stepsLe stepsRange : List CutStep) (treeSteps : BinSeq (Nat × TreeStep))
    (hIdxLe : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (natCutIdxGate maxSteps))
      (⟨hyps, ⟨rhsExpr, lhsExpr⟩⟩, (), stepsLe))
    (hIdxRange : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (natCutIdxGate maxSteps))
      (⟨hyps, ⟨.add lhsExpr (.cst 1), .cst (modPow2 (uintWidth .u64))⟩⟩,
        (), stepsRange))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedSubTreeSrc, u64UncheckedSubTreeOpt, treeSteps))
    (env : List Nat) (locals : List LocalSlot) (mem : Memory) :
    HypsImp (NatCutIneq.holds env) hyps
      (evalScalarBinOp .subUnchecked
          ⟨lhsExpr.eval env, uintBytes .u64⟩ ⟨rhsExpr.eval env, uintBytes .u64⟩
          locals mem false =
          .ok (.scalar ⟨lhsExpr.eval env - rhsExpr.eval env, uintBytes .u64⟩)
            locals mem ∧
       evalScalarBinOp .subWithOverflow
          ⟨lhsExpr.eval env, uintBytes .u64⟩ ⟨rhsExpr.eval env, uintBytes .u64⟩
          locals mem false =
          .ok (.aggregate 0
            [.scalar ⟨lhsExpr.eval env - rhsExpr.eval env, uintBytes .u64⟩,
             .scalar ⟨0, 1⟩]) locals mem ∧
       TreeSourceEntryPre u64CheckedSubTreeSrc
          (env2 (lhsExpr.eval env) (rhsExpr.eval env)) ∧
       SemRefinesUnder (TreeSourceEntryPre u64CheckedSubTreeSrc)
          (evalTreeSourceBlock u64CheckedSubTreeSrc)
          (evalTreeCompiledBlock u64CheckedSubTreeSrc.srcBound
            u64UncheckedSubTreeOpt) ∧
       MirOutcomeEquiv
          (classifyMirExecState .abort
            (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecState .abort
            (runMirCall (mkUncheckedArithBody .u64 .sub) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       MirExactOutcomeEquiv
          (classifyMirExecStateExact
            (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecStateExact
            (runMirCall (mkUncheckedArithBody .u64 .sub) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       (mirCallTree (mkUncheckedArithBody .u64 .sub)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ∧
       (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkUncheckedArithBody .u64 .sub)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial) :=
  hypsImp_concl_mono
    (fun hDen =>
      ⟨hDen.2.2.2.1, hDen.2.2.2.2,
       u64_sub_treeBlockOpt_cut_to_stepMirState maxStepsPerNode treeSteps hTree
         (lhsExpr.eval env) (rhsExpr.eval env) hDen.1 hDen.2.1⟩)
    (natCutIdxGate_discharges_uint_sub_no_underflow_certified maxSteps .u64
      hyps lhsExpr rhsExpr stepsLe stepsRange hIdxLe hIdxRange
      env locals mem)

/-! ### Concrete Non-Vacuous `rfl` Capstones & Asymmetric Transport -/

/-- Concrete `rfl`-discharged two-gate `V2026_06_01` capstone (`farkasMirGate`
+ `treeBlockOptGate`) for `u64` addition (`a ≤ 1000`, `b ≤ 2000`), discharging
both `evalScalarBinOp` overflow freedom and `srcBound`-synthesizing guard
elision into `MirOutcomeEquiv`, `MirExactOutcomeEquiv`, and bidirectional
Layer 1A `ITree.toPartial` equivalence. -/
theorem canary_v2026_u64_add_farkas_and_treeBlockOpt (a b : Nat)
    (locals : List LocalSlot) (mem : Memory)
    (ha : a ≤ 1000) (hb : b ≤ 2000) :
    evalScalarBinOp .addUnchecked
        ⟨a, uintBytes .u64⟩ ⟨b, uintBytes .u64⟩ locals mem false =
        .ok (.scalar ⟨a + b, uintBytes .u64⟩) locals mem ∧
    evalScalarBinOp .addWithOverflow
        ⟨a, uintBytes .u64⟩ ⟨b, uintBytes .u64⟩ locals mem false =
        .ok (.aggregate 0 [.scalar ⟨a + b, uintBytes .u64⟩, .scalar ⟨0, 1⟩])
          locals mem ∧
    TreeSourceEntryPre u64CheckedAddTreeSrc (env2 a b) ∧
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 a b))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 a b)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial := by
  have h :=
    u64_add_farkasMirGate_and_treeBlockOpt_to_stepMirState 8 2
      [⟨.var 0, .cst 1000⟩, ⟨.var 1, .cst 2000⟩] (.var 0) (.var 1)
      (.single [.hyp 0, .hyp 1, .comb 0 1 1 1, .hyp 4, .comb 2 1 3 1])
      u64CheckedAddTreeToUncheckedSteps
      (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
      (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
      [a, b] locals mem ha hb
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩

/-- Concrete `rfl`-discharged two-gate `V2026_06_01` capstone (`natCutIdxGate`
+ `treeBlockOptGate`) for `u64` addition (`a ≤ 1000`, `b ≤ 2000`), including
bidirectional Layer 1A `ITree.toPartial` equivalence. -/
theorem canary_v2026_u64_add_natCutIdx_and_treeBlockOpt (a b : Nat)
    (locals : List LocalSlot) (mem : Memory)
    (ha : a ≤ 1000) (hb : b ≤ 2000) :
    evalScalarBinOp .addUnchecked
        ⟨a, uintBytes .u64⟩ ⟨b, uintBytes .u64⟩ locals mem false =
        .ok (.scalar ⟨a + b, uintBytes .u64⟩) locals mem ∧
    TreeSourceEntryPre u64CheckedAddTreeSrc (env2 a b) ∧
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 a b))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 a b)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial := by
  have h :=
    u64_add_natCutIdxGate_and_treeBlockOpt_to_stepMirState 8 2
      [⟨.var 0, .cst 1000⟩, ⟨.var 1, .cst 2000⟩] (.var 0) (.var 1)
      [.hyp 0, .hyp 1, .comb 0 1 1 1, .hyp 4, .comb 2 1 3 1]
      u64CheckedAddTreeToUncheckedSteps
      (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
      (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
      [a, b] locals mem ha hb
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩

/-- Concrete `rfl`-discharged two-gate `V2026_06_01` capstone (`farkasMirGate`
+ `treeBlockOptGate`) for certified `u64` subtraction (`b + 4 ≤ a`,
`a ≤ 1000`), including bidirectional Layer 1A `ITree.toPartial` equivalence. -/
theorem canary_v2026_u64_sub_farkas_and_treeBlockOpt (a b : Nat)
    (locals : List LocalSlot) (mem : Memory)
    (hGap : b + 4 ≤ a) (ha : a ≤ 1000) :
    evalScalarBinOp .subUnchecked
        ⟨a, uintBytes .u64⟩ ⟨b, uintBytes .u64⟩ locals mem false =
        .ok (.scalar ⟨a - b, uintBytes .u64⟩) locals mem ∧
    evalScalarBinOp .subWithOverflow
        ⟨a, uintBytes .u64⟩ ⟨b, uintBytes .u64⟩ locals mem false =
        .ok (.aggregate 0 [.scalar ⟨a - b, uintBytes .u64⟩, .scalar ⟨0, 1⟩])
          locals mem ∧
    TreeSourceEntryPre u64CheckedSubTreeSrc (env2 a b) ∧
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 a b))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 a b)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial := by
  have h :=
    u64_sub_farkasMirGate_and_treeBlockOpt_to_stepMirState 8 2
      [⟨.add (.var 1) (.cst 4), .var 0⟩, ⟨.var 0, .cst 1000⟩]
      (.var 0) (.var 1)
      (.pair [.hyp 0, .hyp 4, .comb 0 1 1 1] [.hyp 1, .hyp 4, .comb 0 1 1 1])
      u64CheckedSubTreeToUncheckedSteps
      (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
      (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
      [a, b] locals mem hGap ha
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩

/-- Concrete `rfl`-discharged two-gate `V2026_06_01` capstone (`natCutIdxGate`
+ `treeBlockOptGate`) for certified `u64` subtraction (`b + 4 ≤ a`,
`a ≤ 1000`), including `MirOutcomeEquiv`, `MirExactOutcomeEquiv`, and
bidirectional Layer 1A `ITree.toPartial` equivalence. -/
theorem canary_v2026_u64_sub_natCutIdx_and_treeBlockOpt (a b : Nat)
    (locals : List LocalSlot) (mem : Memory)
    (hGap : b + 4 ≤ a) (ha : a ≤ 1000) :
    evalScalarBinOp .subUnchecked
        ⟨a, uintBytes .u64⟩ ⟨b, uintBytes .u64⟩ locals mem false =
        .ok (.scalar ⟨a - b, uintBytes .u64⟩) locals mem ∧
    evalScalarBinOp .subWithOverflow
        ⟨a, uintBytes .u64⟩ ⟨b, uintBytes .u64⟩ locals mem false =
        .ok (.aggregate 0 [.scalar ⟨a - b, uintBytes .u64⟩, .scalar ⟨0, 1⟩])
          locals mem ∧
    TreeSourceEntryPre u64CheckedSubTreeSrc (env2 a b) ∧
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 a b))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 a b)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial := by
  have h :=
    u64_sub_natCutIdxGate_and_treeBlockOpt_to_stepMirState 8 2
      [⟨.add (.var 1) (.cst 4), .var 0⟩, ⟨.var 0, .cst 1000⟩]
      (.var 0) (.var 1)
      [.hyp 0, .hyp 4, .comb 0 1 1 1]
      [.hyp 1, .hyp 4, .comb 0 1 1 1]
      u64CheckedSubTreeToUncheckedSteps
      (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
      (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
      (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
      [a, b] locals mem hGap ha
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩

/-- Non-vacuity witness inhabiting both concrete `u64` addition and subtraction
capstone preconditions simultaneously. -/
theorem canary_v2026_capstones_inhabited :
    (∃ a b : Nat, a ≤ 1000 ∧ b ≤ 2000 ∧
      TreeSourceEntryPre u64CheckedAddTreeSrc (env2 a b)) ∧
    (∃ a b : Nat, b + 4 ≤ a ∧ a ≤ 1000 ∧
      TreeSourceEntryPre u64CheckedSubTreeSrc (env2 a b)) :=
  ⟨⟨42, 100, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
    (canary_v2026_u64_add_farkas_and_treeBlockOpt 42 100 [] canonInitMemory
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).2.2.1⟩,
   ⟨20, 8, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
    (canary_v2026_u64_sub_natCutIdx_and_treeBlockOpt 20 8 [] canonInitMemory
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).2.2.1⟩⟩

/-- Unchecked (`addNuw`) `TreeSourceBlockUnit` with no guards, exercising
genuinely asymmetric `.ub ⊑ .ret` transport through `treeBlockOptGate`. -/
def u64UncheckedAddTreeSrc : TreeSourceBlockUnit :=
  { guards := []
    arena := u64UncheckedAddTreeOpt.arenaOut
    srcBound := 4
    srcRetId := 3
    candidates := [] }

theorem canary_v2026_u64_addNuw_to_addWrap_tree_asymmetric (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    MirExactOutcomeRefines
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .add) 2 (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .add) 2 (uintArgs2 .u64 a b))) ∧
    MirOutcomeRefines
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .add) 2 (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkWrappingArithBody .u64 .add) 2 (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkWrappingArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial ∧
    ¬ MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .add) 2
            (uintArgs2 .u64 u64Max 1)))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .add) 2
            (uintArgs2 .u64 u64Max 1))) := by
  have hCut :
      Anneal.Framework.StepWp.BoolCertCut
        (gateCheckBounded (treeBlockOptGate 2))
        (u64UncheckedAddTreeSrc, u64WrappingAddTreeOpt,
          .single (0, .dirRule (.dropAddNuw 0 1) 3 2)) :=
    Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl
  have hEntry : TreeSourceEntryPre u64UncheckedAddTreeSrc (env2 a b) :=
    fun _ _ h => nomatch h
  have hSrcCorr :
      evalTreeBlockMirExactClass u64UncheckedAddTreeSrc.guards
          u64UncheckedAddTreeSrc.arena u64UncheckedAddTreeSrc.srcBound
          u64UncheckedAddTreeSrc.srcRetId (env2 a b) =
        classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .add) 2
            (uintArgs2 .u64 a b)) :=
    u64UncheckedAddTreeOpt_corresponds_stepMirState a b ha hb
  have hTgtCorr :
      evalTreeBlockMirExactClass u64WrappingAddTreeOpt.guardsOut
          u64WrappingAddTreeOpt.arenaOut u64UncheckedAddTreeSrc.srcBound
          u64WrappingAddTreeOpt.retId (env2 a b) =
        classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .add) 2 (uintArgs2 .u64 a b)) :=
    u64WrappingAddTreeOpt_corresponds_stepMirState a b ha hb
  have hTr :=
    treeBlockOptGate_cut_transports_to_mirExecState 2
      u64UncheckedAddTreeSrc u64WrappingAddTreeOpt
      (.single (0, .dirRule (.dropAddNuw 0 1) 3 2)) hCut (env2 a b) hEntry
      hSrcCorr hTgtCorr
  have hPart :=
    treeBlockOptGate_cut_transports_to_mirCallTree_toPartial 2
      u64UncheckedAddTreeSrc u64WrappingAddTreeOpt
      (.single (0, .dirRule (.dropAddNuw 0 1) 3 2)) hCut (env2 a b) hEntry
      hSrcCorr hTgtCorr
      (fun _ _ _ _ hS hT =>
        (treeCanonMem_unchecked_add a b hS).trans
          (treeCanonMem_wrapping_add a b hT).symm)
  have hOv : modPow2 (uintWidth .u64) ≤ u64Max + 1 := Nat.le_of_ble_eq_true rfl
  have hMirU := runMirCall_unchecked_add_ub .u64 u64Max 1 hOv
  have hMirW := runMirCall_wrapping_add .u64 u64Max 1
  refine ⟨hTr.1, hTr.2, hPart, ?_⟩
  rw [hMirW, hMirU]
  intro h; exact False.elim h

/-! ### Streaming, Portfolio, & Dual-Backend `rfl` Canaries -/

/-- Concrete `rfl` canary exercising `treeBlockOptChunkGate` under
`foldStreamPrefix`: accepts a 2-block stream (`add` + `sub`) and halts
mid-stream on a forged candidate without emitting it. -/
theorem canary_treeBlockOptChunkGate_stream :
    let entryOk : TreeSourceBlockUnit →
        Option (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)) :=
      fun s =>
        match treeSourceBlockBeq s u64CheckedAddTreeSrc with
        | true =>
          some (u64UncheckedAddTreeOpt, u64CheckedAddTreeToUncheckedSteps)
        | false =>
          match treeSourceBlockBeq s u64CheckedSubTreeSrc with
          | true =>
            some (u64UncheckedSubTreeOpt, u64CheckedSubTreeToUncheckedSteps)
          | false => none
    let entryForged : TreeSourceBlockUnit →
        Option (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)) :=
      fun s =>
        match treeSourceBlockBeq s u64CheckedAddTreeSrc with
        | true =>
          some (u64UncheckedAddTreeOpt, u64CheckedAddTreeToUncheckedSteps)
        | false =>
          some (u64UncheckedSubTreeOpt, .single (0, .refl 2))
    (foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate 2)
      (transformTableProducer entryOk ()) ()
      [u64CheckedAddTreeSrc, u64CheckedSubTreeSrc]).2 = none ∧
    (foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate 2)
      (transformTableProducer entryOk ()) ()
      [u64CheckedAddTreeSrc, u64CheckedSubTreeSrc]).1.length = 2 ∧
    (foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate 2)
      (transformTableProducer entryForged ()) ()
      [u64CheckedAddTreeSrc, u64CheckedSubTreeSrc]).2 =
      some .rejectedByChecker ∧
    (foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate 2)
      (transformTableProducer entryForged ()) ()
      [u64CheckedAddTreeSrc, u64CheckedSubTreeSrc]).1.length = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete `rfl` canary exercising `treeOrListBlockGate`,
`treeOrListBlockPortfolio`, and `treeThenListPortfolio` on `u64CheckedAddSrc`
across BOTH `.tree` and `.list` backends plus fallback. -/
theorem canary_treeOrListBlockGate_dual_and_fallback :
    let treeOut : TreeCompiledBlockUnit :=
      { guardsOut := []
        arenaOut := (listToTreeSourceBlock u64CheckedAddSrc).arena
        retId := 3 }
    let treeW : BinSeq (Nat × TreeStep) :=
      .single (0, .biRule (.promoteAddNuw 0 0 1) 2 3)
    gateCheckBounded (treeOrListBlockGate 2)
      (u64CheckedAddSrc, .tree treeOut, .tree treeW) = true ∧
    gateCheckBounded (treeOrListBlockGate 2)
      (u64CheckedAddSrc, .list u64UncheckedAddOpt,
        .list u64CheckedAddToUncheckedSteps) = true ∧
    gateCheckBounded (treeOrListBlockGate 2)
      (u64CheckedAddSrc, .tree treeOut,
        .list u64CheckedAddToUncheckedSteps) = false ∧
    treeOrListBlockPortfolio (E := Unit) 2 u64CheckedAddSrc
      [.trapped, .candidate (.tree treeOut) (.tree treeW)] = .tree treeOut ∧
    treeThenListPortfolio (E := Unit) 2 u64CheckedAddSrc
      [.candidate treeOut treeW] [] = .tree treeOut ∧
    treeThenListPortfolio (E := Unit) 2 u64CheckedAddSrc
      [.trapped] [.candidate u64UncheckedAddOpt u64CheckedAddToUncheckedSteps] =
      .list u64UncheckedAddOpt ∧
    treeThenListPortfolio (E := Unit) 2 u64CheckedAddSrc [.trapped] [] =
      .list (baselineIdentityPass.run u64CheckedAddSrc) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Checked -> Wrapping Guard Elision & Subtraction Parity -/

/-- The synthesized tree output arenas are exactly the lifted canonical 4-node
linear arenas of `Anneal.HybridCertBridgesV2026`. -/
theorem u64TreeOptArena_eq_dagListToTrie :
    u64UncheckedAddTreeOpt.arenaOut = dagListToTrie u64CheckedAddArena ∧
    u64UncheckedSubTreeOpt.arenaOut = dagListToTrie u64CheckedSubArena :=
  ⟨rfl, rfl⟩

/-- `u64WrappingSubTreeOpt` corresponds to `mkWrappingArithBody .u64 .sub`,
transported from the linear `u64WrappingSubOpt` correspondence through
`evalTreeBlockMirExactClass_dagListToTrie_noGuards`. -/
theorem u64WrappingSubTreeOpt_corresponds_stepMirState (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    evalTreeBlockMirExactClass u64WrappingSubTreeOpt.guardsOut
        u64WrappingSubTreeOpt.arenaOut u64CheckedSubTreeSrc.srcBound
        u64WrappingSubTreeOpt.retId (env2 a b) =
      classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .sub) 2
          (uintArgs2 .u64 a b)) :=
  (evalTreeBlockMirExactClass_dagListToTrie_noGuards u64CheckedSubArena rfl
      (Nat.le_of_ble_eq_true rfl) 2 3 (env2 a b)).trans
    (u64WrappingSubOpt_corresponds_stepMirState a b ha hb)

private theorem treeCanonMem_wrapping_sub (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64))
    {v : Value} {m : Memory}
    (h : runMirCall (mkWrappingArithBody .u64 .sub) 2
      (uintArgs2 .u64 a b) = .halted (.normal (v, m))) :
    m = canonInitMemory := by
  rw [runMirCall_wrapping_sub .u64 a b ha hb] at h
  injection h with hN; injection hN with hP
  exact (congrArg Prod.snd hP).symm

/-- Certificate transport for guard elision to the WRAPPING `u64` addition
target: ANY accepted `treeBlockOptGate` `BoolCertCut` for
`(u64CheckedAddTreeSrc, u64WrappingAddTreeOpt)` yields bidirectional
`MirOutcomeEquiv`, `MirExactOutcomeEquiv`, and Layer 1A `ITree.toPartial`
equivalence at every `a + b < 2^64`. -/
theorem u64_add_treeBlockOpt_cut_to_stepMirState_wrapping
    (maxStepsPerNode : Nat) (treeSteps : BinSeq (Nat × TreeStep))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedAddTreeSrc, u64WrappingAddTreeOpt, treeSteps))
    (a b : Nat) (hSum : a + b < modPow2 (uintWidth .u64)) :
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkWrappingArithBody .u64 .add) 2 (uintArgs2 .u64 a b))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .add) 2 (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkWrappingArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 a b)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkWrappingArithBody .u64 .add)
        (uintArgs2 .u64 a b)).toPartial := by
  have hA : a < modPow2 (uintWidth .u64) :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hSum
  have hB : b < modPow2 (uintWidth .u64) :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSum
  have hEntry := (treeSourceEntryPre_u64CheckedAdd_iff a b hA hB).2 hSum
  have hOk := runMirCall_checked_add_ok .u64 .abort a b hSum
  dsimp only [PanicStrategy.toUnwindAction] at hOk
  have hDef :
      classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 a b)) ≠ .ub := by
    rw [hOk]; intro h; nomatch h
  have hEq :=
    treeBlockOptGate_cut_transports_to_mirExecState_equiv maxStepsPerNode
      u64CheckedAddTreeSrc u64WrappingAddTreeOpt treeSteps hTree (env2 a b)
      hEntry (u64CheckedAddTreeSrc_corresponds_stepMirState a b hA hB)
      (u64WrappingAddTreeOpt_corresponds_stepMirState a b hA hB) hDef
  have hPart :=
    treeBlockOptGate_cut_transports_to_mirCallTree_toPartial_equiv
      maxStepsPerNode u64CheckedAddTreeSrc u64WrappingAddTreeOpt treeSteps
      hTree (env2 a b) hEntry
      (u64CheckedAddTreeSrc_corresponds_stepMirState a b hA hB)
      (u64WrappingAddTreeOpt_corresponds_stepMirState a b hA hB) hDef
      (fun _ _ _ _ hS hT =>
        (treeCanonMem_checked_add a b hS).trans
          (treeCanonMem_wrapping_add a b hT).symm)
  exact ⟨hEq.2, hEq.1, hPart.1, hPart.2⟩

/-- Certificate transport for guard elision to the WRAPPING `u64` subtraction
target: ANY accepted `treeBlockOptGate` `BoolCertCut` for
`(u64CheckedSubTreeSrc, u64WrappingSubTreeOpt)` yields bidirectional
`MirOutcomeEquiv`, `MirExactOutcomeEquiv`, and Layer 1A `ITree.toPartial`
equivalence at every `b ≤ a < 2^64`. -/
theorem u64_sub_treeBlockOpt_cut_to_stepMirState_wrapping
    (maxStepsPerNode : Nat) (treeSteps : BinSeq (Nat × TreeStep))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedSubTreeSrc, u64WrappingSubTreeOpt, treeSteps))
    (a b : Nat) (hA : a < modPow2 (uintWidth .u64)) (hLe : b ≤ a) :
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkWrappingArithBody .u64 .sub) 2 (uintArgs2 .u64 a b))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .sub) 2 (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkWrappingArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 a b)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkWrappingArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial := by
  have hB : b < modPow2 (uintWidth .u64) := Nat.lt_of_le_of_lt hLe hA
  have hEntry := (treeSourceEntryPre_u64CheckedSub_iff a b hA hB).2 hLe
  have hOk := runMirCall_checked_sub_ok .u64 .abort a b hA hB hLe
  dsimp only [PanicStrategy.toUnwindAction] at hOk
  have hDef :
      classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 a b)) ≠ .ub := by
    rw [hOk]; intro h; nomatch h
  have hEq :=
    treeBlockOptGate_cut_transports_to_mirExecState_equiv maxStepsPerNode
      u64CheckedSubTreeSrc u64WrappingSubTreeOpt treeSteps hTree (env2 a b)
      hEntry (u64CheckedSubTreeSrc_corresponds_stepMirState a b hA hB)
      (u64WrappingSubTreeOpt_corresponds_stepMirState a b hA hB) hDef
  have hPart :=
    treeBlockOptGate_cut_transports_to_mirCallTree_toPartial_equiv
      maxStepsPerNode u64CheckedSubTreeSrc u64WrappingSubTreeOpt treeSteps
      hTree (env2 a b) hEntry
      (u64CheckedSubTreeSrc_corresponds_stepMirState a b hA hB)
      (u64WrappingSubTreeOpt_corresponds_stepMirState a b hA hB) hDef
      (fun _ _ _ _ hS hT =>
        (treeCanonMem_checked_sub a b hA hB hS).trans
          (treeCanonMem_wrapping_sub a b hA hB hT).symm)
  exact ⟨hEq.2, hEq.1, hPart.1, hPart.2⟩

/-- Concrete `rfl`-sealed checked -> wrapping capstones: the three-step
`BinSeq` traces `u64CheckedAddTreeToWrappingSteps` and
`u64CheckedSubTreeToWrappingSteps` (`2 ≡ 3 ⊑ 2` through the synthesized `nuw`
node) are accepted by `treeBlockOptGate 2` and transport to
`MirExactOutcomeEquiv` on every non-overflowing / non-underflowing input. -/
theorem canary_v2026_u64_checked_to_wrapping_treeBlockOpt (a b : Nat) :
    (a + b < modPow2 (uintWidth .u64) →
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
            (uintArgs2 .u64 a b)))
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .add) 2
            (uintArgs2 .u64 a b)))) ∧
    (a < modPow2 (uintWidth .u64) → b ≤ a →
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
            (uintArgs2 .u64 a b)))
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .sub) 2
            (uintArgs2 .u64 a b)))) :=
  ⟨fun hSum =>
     (u64_add_treeBlockOpt_cut_to_stepMirState_wrapping 2
       u64CheckedAddTreeToWrappingSteps
       (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl) a b hSum).2.1,
   fun hA hLe =>
     (u64_sub_treeBlockOpt_cut_to_stepMirState_wrapping 2
       u64CheckedSubTreeToWrappingSteps
       (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl) a b hA hLe).2.1⟩

/-- Two-gate `V2026_06_01` wrapping capstone connecting `farkasMirGate` with
ANY accepted wrapping `treeBlockOptGate` `BoolCertCut` for `u64` addition. -/
theorem u64_add_farkasMirGate_and_treeBlockOpt_wrapping_to_stepMirState
    (maxSteps maxStepsPerNode : Nat)
    (hyps : List NatCutIneq) (lhsExpr rhsExpr : NatLinExpr)
    (cert : FarkasMirCert) (treeSteps : BinSeq (Nat × TreeStep))
    (hFarkas : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (farkasMirGate maxSteps))
      (.uintAddNoOverflow .u64 hyps lhsExpr rhsExpr, (), cert))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedAddTreeSrc, u64WrappingAddTreeOpt, treeSteps))
    (env : List Nat) (locals : List LocalSlot) (mem : Memory) :
    HypsImp (NatCutIneq.holds env) hyps
      (MirOutcomeEquiv
          (classifyMirExecState .abort
            (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecState .abort
            (runMirCall (mkWrappingArithBody .u64 .add) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       MirExactOutcomeEquiv
          (classifyMirExecStateExact
            (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecStateExact
            (runMirCall (mkWrappingArithBody .u64 .add) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       (mirCallTree (mkWrappingArithBody .u64 .add)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ∧
       (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkWrappingArithBody .u64 .add)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial) :=
  hypsImp_concl_mono
    (fun hDen =>
      u64_add_treeBlockOpt_cut_to_stepMirState_wrapping maxStepsPerNode
        treeSteps hTree (lhsExpr.eval env) (rhsExpr.eval env) hDen.1)
    (farkasMirGate_cut_sound maxSteps
      (.uintAddNoOverflow .u64 hyps lhsExpr rhsExpr) cert hFarkas
      env locals mem)

/-- Two-gate `V2026_06_01` wrapping capstone connecting `natCutIdxGate` with
ANY accepted wrapping `treeBlockOptGate` `BoolCertCut` for `u64` addition. -/
theorem u64_add_natCutIdxGate_and_treeBlockOpt_wrapping_to_stepMirState
    (maxSteps maxStepsPerNode : Nat)
    (hyps : List NatCutIneq) (lhsExpr rhsExpr : NatLinExpr)
    (cutSteps : List CutStep) (treeSteps : BinSeq (Nat × TreeStep))
    (hIdx : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (natCutIdxGate maxSteps))
      (⟨hyps, ⟨.add (.add lhsExpr rhsExpr) (.cst 1),
        .cst (modPow2 (uintWidth .u64))⟩⟩, (), cutSteps))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedAddTreeSrc, u64WrappingAddTreeOpt, treeSteps))
    (env : List Nat) (locals : List LocalSlot) (mem : Memory) :
    HypsImp (NatCutIneq.holds env) hyps
      (MirOutcomeEquiv
          (classifyMirExecState .abort
            (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecState .abort
            (runMirCall (mkWrappingArithBody .u64 .add) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       MirExactOutcomeEquiv
          (classifyMirExecStateExact
            (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecStateExact
            (runMirCall (mkWrappingArithBody .u64 .add) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       (mirCallTree (mkWrappingArithBody .u64 .add)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ∧
       (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkWrappingArithBody .u64 .add)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial) :=
  hypsImp_concl_mono
    (fun hDen =>
      u64_add_treeBlockOpt_cut_to_stepMirState_wrapping maxStepsPerNode
        treeSteps hTree (lhsExpr.eval env) (rhsExpr.eval env) hDen.1)
    (natCutIdxGate_discharges_uint_add_no_overflow maxSteps .u64 hyps lhsExpr
      rhsExpr cutSteps hIdx env locals mem)

/-- Two-gate `V2026_06_01` wrapping capstone connecting `farkasMirGate` with
ANY accepted wrapping `treeBlockOptGate` `BoolCertCut` for certified `u64`
subtraction. -/
theorem u64_sub_farkasMirGate_and_treeBlockOpt_wrapping_to_stepMirState
    (maxSteps maxStepsPerNode : Nat)
    (hyps : List NatCutIneq) (lhsExpr rhsExpr : NatLinExpr)
    (cert : FarkasMirCert) (treeSteps : BinSeq (Nat × TreeStep))
    (hFarkas : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (farkasMirGate maxSteps))
      (.uintSubNoUnderflowCertified .u64 hyps lhsExpr rhsExpr, (), cert))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedSubTreeSrc, u64WrappingSubTreeOpt, treeSteps))
    (env : List Nat) (locals : List LocalSlot) (mem : Memory) :
    HypsImp (NatCutIneq.holds env) hyps
      (MirOutcomeEquiv
          (classifyMirExecState .abort
            (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecState .abort
            (runMirCall (mkWrappingArithBody .u64 .sub) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       MirExactOutcomeEquiv
          (classifyMirExecStateExact
            (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecStateExact
            (runMirCall (mkWrappingArithBody .u64 .sub) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       (mirCallTree (mkWrappingArithBody .u64 .sub)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ∧
       (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkWrappingArithBody .u64 .sub)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial) :=
  hypsImp_concl_mono
    (fun hDen =>
      u64_sub_treeBlockOpt_cut_to_stepMirState_wrapping maxStepsPerNode
        treeSteps hTree (lhsExpr.eval env) (rhsExpr.eval env) hDen.1 hDen.2.1)
    (farkasMirGate_cut_sound maxSteps
      (.uintSubNoUnderflowCertified .u64 hyps lhsExpr rhsExpr) cert hFarkas
      env locals mem)

/-- Two-gate `V2026_06_01` wrapping capstone connecting `natCutIdxGate` with
ANY accepted wrapping `treeBlockOptGate` `BoolCertCut` for certified `u64`
subtraction. -/
theorem u64_sub_natCutIdxGate_and_treeBlockOpt_wrapping_to_stepMirState
    (maxSteps maxStepsPerNode : Nat)
    (hyps : List NatCutIneq) (lhsExpr rhsExpr : NatLinExpr)
    (stepsLe stepsRange : List CutStep) (treeSteps : BinSeq (Nat × TreeStep))
    (hIdxLe : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (natCutIdxGate maxSteps))
      (⟨hyps, ⟨rhsExpr, lhsExpr⟩⟩, (), stepsLe))
    (hIdxRange : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (natCutIdxGate maxSteps))
      (⟨hyps, ⟨.add lhsExpr (.cst 1), .cst (modPow2 (uintWidth .u64))⟩⟩,
        (), stepsRange))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedSubTreeSrc, u64WrappingSubTreeOpt, treeSteps))
    (env : List Nat) (locals : List LocalSlot) (mem : Memory) :
    HypsImp (NatCutIneq.holds env) hyps
      (MirOutcomeEquiv
          (classifyMirExecState .abort
            (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecState .abort
            (runMirCall (mkWrappingArithBody .u64 .sub) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       MirExactOutcomeEquiv
          (classifyMirExecStateExact
            (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))))
          (classifyMirExecStateExact
            (runMirCall (mkWrappingArithBody .u64 .sub) 2
              (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env)))) ∧
       (mirCallTree (mkWrappingArithBody .u64 .sub)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ∧
       (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
          (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial ≤
         (mirCallTree (mkWrappingArithBody .u64 .sub)
           (uintArgs2 .u64 (lhsExpr.eval env) (rhsExpr.eval env))).toPartial) :=
  hypsImp_concl_mono
    (fun hDen =>
      u64_sub_treeBlockOpt_cut_to_stepMirState_wrapping maxStepsPerNode
        treeSteps hTree (lhsExpr.eval env) (rhsExpr.eval env) hDen.1 hDen.2.1)
    (natCutIdxGate_discharges_uint_sub_no_underflow_certified maxSteps .u64
      hyps lhsExpr rhsExpr stepsLe stepsRange hIdxLe hIdxRange
      env locals mem)

/-- Unrestricted every-environment reduction for `u64CheckedAddTreeSrc`: every
`env : Nat → Nat` yields the exact same prefix values as
`env2 (word64 (env 0)) (word64 (env 1))`. -/
theorem u64CheckedAddTreeSrc_valsOfPrefix_any_env (env : Nat → Nat) :
    valsOfPrefix env u64CheckedAddTreeSrc.arena 3 =
      valsOfPrefix (env2 (word64 (env 0)) (word64 (env 1)))
        u64CheckedAddTreeSrc.arena 3 := by
  let env' : Nat → Nat := env2 (word64 (env 0)) (word64 (env 1))
  have h0 : word64 (env' 0) = word64 (env 0) := word64_idem (env 0)
  have h1 : word64 (env' 1) = word64 (env 1) := word64_idem (env 1)
  change
    [ .val (word64 (env 0)),
      .val (word64 (env 1)),
      evalSsaOp (fun _ => 0) .addWrap
        [.val (word64 (env 0)), .val (word64 (env 1))] ] =
    [ .val (word64 (env' 0)),
      .val (word64 (env' 1)),
      evalSsaOp (fun _ => 0) .addWrap
        [.val (word64 (env' 0)), .val (word64 (env' 1))] ]
  rw [h0, h1]

/-- Unrestricted every-environment reduction for `u64CheckedSubTreeSrc`. -/
theorem u64CheckedSubTreeSrc_valsOfPrefix_any_env (env : Nat → Nat) :
    valsOfPrefix env u64CheckedSubTreeSrc.arena 3 =
      valsOfPrefix (env2 (word64 (env 0)) (word64 (env 1)))
        u64CheckedSubTreeSrc.arena 3 := by
  let env' : Nat → Nat := env2 (word64 (env 0)) (word64 (env 1))
  have h0 : word64 (env' 0) = word64 (env 0) := word64_idem (env 0)
  have h1 : word64 (env' 1) = word64 (env 1) := word64_idem (env 1)
  change
    [ .val (word64 (env 0)),
      .val (word64 (env 1)),
      evalSsaOp (fun _ => 0) .subWrap
        [.val (word64 (env 0)), .val (word64 (env 1))] ] =
    [ .val (word64 (env' 0)),
      .val (word64 (env' 1)),
      evalSsaOp (fun _ => 0) .subWrap
        [.val (word64 (env' 0)), .val (word64 (env' 1))] ]
  rw [h0, h1]

theorem treeSourceEntryPre_u64CheckedAdd_any_env_iff (env : Nat → Nat) :
    TreeSourceEntryPre u64CheckedAddTreeSrc env ↔
      TreeSourceEntryPre u64CheckedAddTreeSrc
        (env2 (word64 (env 0)) (word64 (env 1))) := by
  dsimp only [TreeSourceEntryPre]
  change AllCtxFactsHold (valsOfPrefix env u64CheckedAddTreeSrc.arena 3) _ ↔
    AllCtxFactsHold
      (valsOfPrefix (env2 (word64 (env 0)) (word64 (env 1)))
        u64CheckedAddTreeSrc.arena 3) _
  rw [u64CheckedAddTreeSrc_valsOfPrefix_any_env env]

theorem treeSourceEntryPre_u64CheckedSub_any_env_iff (env : Nat → Nat) :
    TreeSourceEntryPre u64CheckedSubTreeSrc env ↔
      TreeSourceEntryPre u64CheckedSubTreeSrc
        (env2 (word64 (env 0)) (word64 (env 1))) := by
  dsimp only [TreeSourceEntryPre]
  change AllCtxFactsHold (valsOfPrefix env u64CheckedSubTreeSrc.arena 3) _ ↔
    AllCtxFactsHold
      (valsOfPrefix (env2 (word64 (env 0)) (word64 (env 1)))
        u64CheckedSubTreeSrc.arena 3) _
  rw [u64CheckedSubTreeSrc_valsOfPrefix_any_env env]

/-- Unrestricted every-environment transport for `u64` checked-to-unchecked
addition (NO `env 0, env 1 < 2^64` range hypotheses): ANY accepted
`treeBlockOptGate` certificate transports to `stepMirState` and bidirectional
`ITree.toPartial` equivalence on `word64 (env 0), word64 (env 1)`. -/
theorem u64_add_treeBlockOpt_cut_to_stepMirState_any_env
    (maxStepsPerNode : Nat) (treeSteps : BinSeq (Nat × TreeStep))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedAddTreeSrc, u64UncheckedAddTreeOpt, treeSteps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre u64CheckedAddTreeSrc env) :
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial :=
  have h :=
    u64_add_treeBlockOpt_cut_to_stepMirState maxStepsPerNode treeSteps hTree
      (word64 (env 0)) (word64 (env 1))
      ((treeSourceEntryPre_u64CheckedAdd_iff _ _ (word64_lt (env 0))
          (word64_lt (env 1))).1
        ((treeSourceEntryPre_u64CheckedAdd_any_env_iff env).1 hEntry))
  ⟨h.2.2.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Unrestricted every-environment transport for `u64` checked-to-wrapping
addition (NO range hypotheses). -/
theorem u64_add_treeBlockOpt_cut_to_stepMirState_wrapping_any_env
    (maxStepsPerNode : Nat) (treeSteps : BinSeq (Nat × TreeStep))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedAddTreeSrc, u64WrappingAddTreeOpt, treeSteps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre u64CheckedAddTreeSrc env) :
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
      (classifyMirExecState .abort
        (runMirCall (mkWrappingArithBody .u64 .add) 2
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
      (classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .add) 2
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
    (mirCallTree (mkWrappingArithBody .u64 .add)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ≤
      (mirCallTree (mkWrappingArithBody .u64 .add)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial :=
  u64_add_treeBlockOpt_cut_to_stepMirState_wrapping maxStepsPerNode treeSteps
    hTree (word64 (env 0)) (word64 (env 1))
    ((treeSourceEntryPre_u64CheckedAdd_iff _ _ (word64_lt (env 0))
        (word64_lt (env 1))).1
      ((treeSourceEntryPre_u64CheckedAdd_any_env_iff env).1 hEntry))

/-- Unrestricted every-environment transport for `u64` checked-to-unchecked
subtraction (NO range hypotheses). -/
theorem u64_sub_treeBlockOpt_cut_to_stepMirState_any_env
    (maxStepsPerNode : Nat) (treeSteps : BinSeq (Nat × TreeStep))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedSubTreeSrc, u64UncheckedSubTreeOpt, treeSteps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre u64CheckedSubTreeSrc env) :
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial :=
  have h :=
    u64_sub_treeBlockOpt_cut_to_stepMirState maxStepsPerNode treeSteps hTree
      (word64 (env 0)) (word64 (env 1)) (word64_lt (env 0))
      ((treeSourceEntryPre_u64CheckedSub_iff _ _ (word64_lt (env 0))
          (word64_lt (env 1))).1
        ((treeSourceEntryPre_u64CheckedSub_any_env_iff env).1 hEntry))
  ⟨h.2.2.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Unrestricted every-environment transport for `u64` checked-to-wrapping
subtraction (NO range hypotheses). -/
theorem u64_sub_treeBlockOpt_cut_to_stepMirState_wrapping_any_env
    (maxStepsPerNode : Nat) (treeSteps : BinSeq (Nat × TreeStep))
    (hTree : Anneal.Framework.StepWp.BoolCertCut
      (gateCheckBounded (treeBlockOptGate maxStepsPerNode))
      (u64CheckedSubTreeSrc, u64WrappingSubTreeOpt, treeSteps))
    (env : Nat → Nat) (hEntry : TreeSourceEntryPre u64CheckedSubTreeSrc env) :
    MirOutcomeEquiv
      (classifyMirExecState .abort
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
      (classifyMirExecState .abort
        (runMirCall (mkWrappingArithBody .u64 .sub) 2
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
      (classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .sub) 2
          (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
    (mirCallTree (mkWrappingArithBody .u64 .sub)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial ≤
      (mirCallTree (mkWrappingArithBody .u64 .sub)
        (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))).toPartial :=
  u64_sub_treeBlockOpt_cut_to_stepMirState_wrapping maxStepsPerNode treeSteps
    hTree (word64 (env 0)) (word64 (env 1)) (word64_lt (env 0))
    ((treeSourceEntryPre_u64CheckedSub_iff _ _ (word64_lt (env 0))
        (word64_lt (env 1))).1
      ((treeSourceEntryPre_u64CheckedSub_any_env_iff env).1 hEntry))

/-- Concrete `rfl`-sealed canary exercising ALL FOUR two-gate wrapping capstones
(`{farkasMirGate, natCutIdxGate}` x `{add, sub}` + wrapping `treeBlockOptGate`)
and all four unrestricted `any_env` capstones (including an unreduced input
`env 0 = u64Mod + 20` above `2^64`). -/
theorem canary_v2026_wrapping_and_any_env_capstones (a b : Nat)
    (locals : List LocalSlot) (mem : Memory) :
    (a ≤ 1000 → b ≤ 2000 →
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
            (uintArgs2 .u64 a b)))
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .add) 2
            (uintArgs2 .u64 a b))) ∧
      (mirCallTree (mkWrappingArithBody .u64 .add)
          (uintArgs2 .u64 a b)).toPartial ≤
        (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
          (uintArgs2 .u64 a b)).toPartial) ∧
    (b + 4 ≤ a → a ≤ 1000 →
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
            (uintArgs2 .u64 a b)))
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .sub) 2
            (uintArgs2 .u64 a b))) ∧
      (mirCallTree (mkWrappingArithBody .u64 .sub)
          (uintArgs2 .u64 a b)).toPartial ≤
        (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
          (uintArgs2 .u64 a b)).toPartial) ∧
    (∀ env : Nat → Nat, TreeSourceEntryPre u64CheckedAddTreeSrc env →
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .add) 2
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .add) 2
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))) ∧
    (∀ env : Nat → Nat, TreeSourceEntryPre u64CheckedSubTreeSrc env →
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .sub) 2
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1))))) ∧
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .sub) 2
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))) ∧
    TreeSourceEntryPre u64CheckedAddTreeSrc (env2 (u64Mod + 20) 8) ∧
    TreeSourceEntryPre u64CheckedSubTreeSrc (env2 (u64Mod + 20) 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha hb
    exact
      ⟨(u64_add_farkasMirGate_and_treeBlockOpt_wrapping_to_stepMirState 8 2
          [⟨.var 0, .cst 1000⟩, ⟨.var 1, .cst 2000⟩] (.var 0) (.var 1)
          (.single [.hyp 0, .hyp 1, .comb 0 1 1 1, .hyp 4, .comb 2 1 3 1])
          u64CheckedAddTreeToWrappingSteps
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
          [a, b] locals mem ha hb).2.1,
       (u64_add_natCutIdxGate_and_treeBlockOpt_wrapping_to_stepMirState 8 2
          [⟨.var 0, .cst 1000⟩, ⟨.var 1, .cst 2000⟩] (.var 0) (.var 1)
          [.hyp 0, .hyp 1, .comb 0 1 1 1, .hyp 4, .comb 2 1 3 1]
          u64CheckedAddTreeToWrappingSteps
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
          [a, b] locals mem ha hb).2.2.1⟩
  · intro hGap ha
    exact
      ⟨(u64_sub_natCutIdxGate_and_treeBlockOpt_wrapping_to_stepMirState 8 2
          [⟨.add (.var 1) (.cst 4), .var 0⟩, ⟨.var 0, .cst 1000⟩]
          (.var 0) (.var 1)
          [.hyp 0, .hyp 4, .comb 0 1 1 1]
          [.hyp 1, .hyp 4, .comb 0 1 1 1]
          u64CheckedSubTreeToWrappingSteps
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
          [a, b] locals mem hGap ha).2.1,
       (u64_sub_farkasMirGate_and_treeBlockOpt_wrapping_to_stepMirState 8 2
          [⟨.add (.var 1) (.cst 4), .var 0⟩, ⟨.var 0, .cst 1000⟩]
          (.var 0) (.var 1)
          (.pair [.hyp 0, .hyp 4, .comb 0 1 1 1]
            [.hyp 1, .hyp 4, .comb 0 1 1 1])
          u64CheckedSubTreeToWrappingSteps
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)
          [a, b] locals mem hGap ha).2.2.1⟩
  · intro env hEntry
    exact
      ⟨(u64_add_treeBlockOpt_cut_to_stepMirState_any_env 2
          u64CheckedAddTreeToUncheckedSteps
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl) env hEntry).1,
       (u64_add_treeBlockOpt_cut_to_stepMirState_wrapping_any_env 2
          u64CheckedAddTreeToWrappingSteps
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl) env hEntry).2.1⟩
  · intro env hEntry
    exact
      ⟨(u64_sub_treeBlockOpt_cut_to_stepMirState_any_env 2
          u64CheckedSubTreeToUncheckedSteps
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl) env hEntry).1,
       (u64_sub_treeBlockOpt_cut_to_stepMirState_wrapping_any_env 2
          u64CheckedSubTreeToWrappingSteps
          (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl) env hEntry).2.1⟩
  · exact (treeSourceEntryPre_u64CheckedAdd_any_env_iff _).2
      ((treeSourceEntryPre_u64CheckedAdd_iff _ _ (word64_lt _) (word64_lt _)).2
        (Nat.le_of_ble_eq_true rfl))
  · exact (treeSourceEntryPre_u64CheckedSub_any_env_iff _).2
      ((treeSourceEntryPre_u64CheckedSub_iff _ _ (word64_lt _) (word64_lt _)).2
        (Nat.le_of_ble_eq_true rfl))

/-- Unchecked (`subNuw`) `TreeSourceBlockUnit` with no guards, exercising
genuinely asymmetric `.ub ⊑ .ret` transport for subtraction. -/
def u64UncheckedSubTreeSrc : TreeSourceBlockUnit :=
  { guards := []
    arena := u64UncheckedSubTreeOpt.arenaOut
    srcBound := 4
    srcRetId := 3
    candidates := [] }

/-- Asymmetric `.ub ⊑ .ret` transport for subtraction through
`treeBlockOptGate`: dropping `nuw` refines `mkUncheckedArithBody .u64 .sub` to
`mkWrappingArithBody .u64 .sub` for ALL `u64`-ranged `a, b`, and at `(0, 1)`
the converse strictly fails. -/
theorem canary_v2026_u64_subNuw_to_subWrap_tree_asymmetric (a b : Nat)
    (ha : a < modPow2 (uintWidth .u64)) (hb : b < modPow2 (uintWidth .u64)) :
    MirExactOutcomeRefines
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2 (uintArgs2 .u64 a b)))
      (classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .sub) 2 (uintArgs2 .u64 a b))) ∧
    MirOutcomeRefines
      (classifyMirExecState .abort
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2 (uintArgs2 .u64 a b)))
      (classifyMirExecState .abort
        (runMirCall (mkWrappingArithBody .u64 .sub) 2 (uintArgs2 .u64 a b))) ∧
    (mirCallTree (mkWrappingArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 a b)).toPartial ∧
    ¬ MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .sub) 2
            (uintArgs2 .u64 0 1)))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .sub) 2
            (uintArgs2 .u64 0 1))) := by
  have hCut :
      Anneal.Framework.StepWp.BoolCertCut
        (gateCheckBounded (treeBlockOptGate 2))
        (u64UncheckedSubTreeSrc, u64WrappingSubTreeOpt,
          .single (0, .dirRule (.dropSubNuw 0 1) 3 2)) :=
    Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl
  have hEntry : TreeSourceEntryPre u64UncheckedSubTreeSrc (env2 a b) :=
    fun _ _ h => nomatch h
  have hSrcCorr :
      evalTreeBlockMirExactClass u64UncheckedSubTreeSrc.guards
          u64UncheckedSubTreeSrc.arena u64UncheckedSubTreeSrc.srcBound
          u64UncheckedSubTreeSrc.srcRetId (env2 a b) =
        classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .sub) 2
            (uintArgs2 .u64 a b)) :=
    u64UncheckedSubTreeOpt_corresponds_stepMirState a b ha hb
  have hTgtCorr :
      evalTreeBlockMirExactClass u64WrappingSubTreeOpt.guardsOut
          u64WrappingSubTreeOpt.arenaOut u64UncheckedSubTreeSrc.srcBound
          u64WrappingSubTreeOpt.retId (env2 a b) =
        classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .sub) 2 (uintArgs2 .u64 a b)) :=
    u64WrappingSubTreeOpt_corresponds_stepMirState a b ha hb
  have hTr :=
    treeBlockOptGate_cut_transports_to_mirExecState 2
      u64UncheckedSubTreeSrc u64WrappingSubTreeOpt
      (.single (0, .dirRule (.dropSubNuw 0 1) 3 2)) hCut (env2 a b) hEntry
      hSrcCorr hTgtCorr
  have hPart :=
    treeBlockOptGate_cut_transports_to_mirCallTree_toPartial 2
      u64UncheckedSubTreeSrc u64WrappingSubTreeOpt
      (.single (0, .dirRule (.dropSubNuw 0 1) 3 2)) hCut (env2 a b) hEntry
      hSrcCorr hTgtCorr
      (fun _ _ _ _ hS hT =>
        (treeCanonMem_unchecked_sub a b ha hS).trans
          (treeCanonMem_wrapping_sub a b ha hb hT).symm)
  have h0Lt : 0 < modPow2 (uintWidth .u64) := Nat.le_of_ble_eq_true rfl
  have h1Lt : 1 < modPow2 (uintWidth .u64) := Nat.le_of_ble_eq_true rfl
  have hMirU :=
    runMirCall_unchecked_sub_ub .u64 0 1 (Nat.le_of_ble_eq_true rfl)
  have hMirW := runMirCall_wrapping_sub .u64 0 1 h0Lt h1Lt
  refine ⟨hTr.1, hTr.2, hPart, ?_⟩
  rw [hMirW, hMirU]
  intro h; exact False.elim h

/-! ### Fallback, `Nat`-Indexed Stream, Cross-Backend, & Scaling Canaries -/

/-- Concrete `rfl` canary for `treeBlockOptWithFallback`: the first ACCEPTED
candidate wins past a trapped producer and a forged witness; when every
producer is rejected (trap, producer error, forged witness, or an unproven
`.fuzz` fact) the total optimizer returns the identity block. -/
theorem canary_treeBlockOptWithFallback :
    treeBlockOptWithFallback (E := Unit) 2 u64CheckedAddTreeSrc
      [.trapped,
       .candidate u64UncheckedAddTreeOpt (.single (0, .refl 2)),
       .candidate u64UncheckedAddTreeOpt u64CheckedAddTreeToUncheckedSteps] =
      u64UncheckedAddTreeOpt ∧
    treeBlockOptWithFallback (E := Unit) 2 u64CheckedAddTreeSrc
      [.trapped, .prodErr (),
       .candidate u64UncheckedAddTreeOpt (.single (0, .refl 2))] =
      treeBaselineIdentityPass.run u64CheckedAddTreeSrc ∧
    treeBlockOptWithFallback (E := Unit) 2 (u64CheckedAddTreeSrcAt .fuzz)
      [.candidate u64UncheckedAddTreeOpt u64CheckedAddTreeToUncheckedSteps] =
      treeBaselineIdentityPass.run (u64CheckedAddTreeSrcAt .fuzz) ∧
    (treeBaselineIdentityPass.run u64CheckedAddTreeSrc).guardsOut =
      [.addNoOverflow 0 1] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Block table for the `Nat`-indexed stream canary. -/
def canaryBlockOf : Nat → TreeSourceBlockUnit
  | 0 => u64CheckedAddTreeSrc
  | _ => u64CheckedSubTreeSrc

/-- Certificate table for the `Nat`-indexed stream canary (`2` is missing). -/
def canaryEntryOf :
    Nat → Option (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))
  | 0 => some (u64UncheckedAddTreeOpt, u64CheckedAddTreeToUncheckedSteps)
  | 1 => some (u64UncheckedSubTreeOpt, u64CheckedSubTreeToUncheckedSteps)
  | _ => none

/-- Concrete `rfl` canary for `treeBlockOptIdChunkGate`: a fully certified id
stream completes exactly, and a stream with a missing table entry halts at
that id after emitting only the certified prefix. -/
theorem canary_treeBlockOptIdChunkGate_stream :
    foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre (canaryBlockOf p.1))
          (evalTreeSourceBlock (canaryBlockOf p.1))
          (evalTreeCompiledBlock (canaryBlockOf p.1).srcBound p.2))
      (treeBlockOptIdChunkGate 2 canaryBlockOf)
      (transformTableProducer canaryEntryOf ()) () [0, 1] =
      ([(0, u64UncheckedAddTreeOpt), (1, u64UncheckedSubTreeOpt)], none) ∧
    foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre (canaryBlockOf p.1))
          (evalTreeSourceBlock (canaryBlockOf p.1))
          (evalTreeCompiledBlock (canaryBlockOf p.1).srcBound p.2))
      (treeBlockOptIdChunkGate 2 canaryBlockOf)
      (transformTableProducer canaryEntryOf ()) () [0, 2, 1] =
      ([(0, u64UncheckedAddTreeOpt)], some (.producerFailed ())) :=
  ⟨rfl, rfl⟩

/-- Certificate table for the direct `TreeSourceBlockUnit` stream canary. -/
def canaryTreeEntryOf (s : TreeSourceBlockUnit) :
    Option (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)) :=
  match treeSourceBlockBeq s u64CheckedAddTreeSrc with
  | true => some (u64UncheckedAddTreeOpt, u64CheckedAddTreeToUncheckedSteps)
  | false =>
    match treeSourceBlockBeq s u64CheckedSubTreeSrc with
    | true => some (u64UncheckedSubTreeOpt, u64CheckedSubTreeToUncheckedSteps)
    | false => none

/-- Expected outputs for the direct `TreeSourceBlockUnit` stream canary. -/
def canaryTreeYOf (s : TreeSourceBlockUnit) : TreeCompiledBlockUnit :=
  match treeSourceBlockBeq s u64CheckedAddTreeSrc with
  | true => u64UncheckedAddTreeOpt
  | false => u64UncheckedSubTreeOpt

/-- `treeBlockOptStream_complete_exact` instantiated on the certified 2-block
stream: its depth-bound and table premises are inhabited, and it pins the
exact emitted `(source, optimized)` list. -/
theorem canary_treeBlockOptStream_complete_exact :
    foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate 2)
      (transformTableProducer (E := Unit) canaryTreeEntryOf ()) ()
      [u64CheckedAddTreeSrc, u64CheckedSubTreeSrc] =
      ([(u64CheckedAddTreeSrc, u64UncheckedAddTreeOpt),
        (u64CheckedSubTreeSrc, u64UncheckedSubTreeOpt)], none) :=
  treeBlockOptStream_complete_exact 2 canaryTreeEntryOf canaryTreeYOf ()
    [u64CheckedAddTreeSrc, u64CheckedSubTreeSrc]
    (fun s hMem => by
      cases hMem with
      | head => exact ⟨rawTreeDepthLt_dagListToTrie _, _, rfl, rfl⟩
      | tail _ h =>
        cases h with
        | head => exact ⟨rawTreeDepthLt_dagListToTrie _, _, rfl, rfl⟩
        | tail _ h' => nomatch h')

/-- Sparse-context canary for `insertTreeFactEntries`: a fact stored at the
explicit, non-contiguous trie index `7` drives `promoteAddNuw` through
`verifyTreeDagGoal`; without that entry the same step is rejected; and
`insertTreeFactEntries_holds` with `verifyTreeDagGoal_sound_refines` turns the
accepted check into `RefinesProp` at every environment where the fact holds.
-/
theorem canary_insertTreeFactEntries_sparse_ctx :
    verifyTreeDagGoal u64UncheckedAddTreeOpt.arenaOut
      (insertTreeFactEntries [⟨7, .addNoOverflow 0 1⟩] .leaf)
      (.single (0, .biRule (.promoteAddNuw 7 0 1) 2 3)) 2 3 .refines = true ∧
    verifyTreeDagGoal u64UncheckedAddTreeOpt.arenaOut .leaf
      (.single (0, .biRule (.promoteAddNuw 7 0 1) 2 3)) 2 3 .refines = false ∧
    (∀ env : Nat → Nat,
      TreeCtxFactHolds env u64UncheckedAddTreeOpt.arenaOut
        (.addNoOverflow 0 1) →
      RefinesProp (evalTreeNode env u64UncheckedAddTreeOpt.arenaOut 2)
        (evalTreeNode env u64UncheckedAddTreeOpt.arenaOut 3)) :=
  ⟨rfl, rfl, fun env hFact =>
    verifyTreeDagGoal_sound_refines env u64UncheckedAddTreeOpt.arenaOut
      (insertTreeFactEntries [⟨7, .addNoOverflow 0 1⟩] .leaf)
      (.single (0, .biRule (.promoteAddNuw 7 0 1) 2 3)) 2 3
      (insertTreeFactEntries_holds env u64UncheckedAddTreeOpt.arenaOut
        [⟨7, .addNoOverflow 0 1⟩] .leaf
        (fun e hMem => by
          cases hMem with
          | head => exact hFact
          | tail _ h => nomatch h)
        (treeCtxLeaf_holds env u64UncheckedAddTreeOpt.arenaOut))
      rfl⟩

/-- Linear 3-node checked `u64` addition source WITHOUT the `addNuw` node, so
guard elision must synthesize node `3` above `arena.length = 3`. -/
def u64CheckedAddSrc3 : SourceBlockUnit :=
  { guards := [.addNoOverflow 0 1]
    arena :=
      [ { op := .var 0, args := [] },       -- 0: a
        { op := .var 1, args := [] },       -- 1: b
        { op := .addWrap, args := [0, 1] } ] -- 2: a +_w b
    srcRetId := 2
    candidates := [{ tier := .proven, fact := .addNoOverflow 0 1 }] }

/-- The linear `blockOptGate` checker can NEVER certify the node-synthesizing
elision `u64CheckedAddSrc3 -> u64UncheckedAddOpt` (`arenaOut.length = 4 ≠ 3`),
for any `List DagStep` witness. -/
theorem neg_blockOptGate_cannot_synthesize (maxStepsPerNode : Nat)
    (steps : List DagStep) :
    (blockOptGate maxStepsPerNode).check u64CheckedAddSrc3 u64UncheckedAddOpt
      steps = false := by
  cases hChk : (blockOptGate maxStepsPerNode).check u64CheckedAddSrc3
      u64UncheckedAddOpt steps with
  | false => rfl
  | true =>
    have hLen : Nat.beq 4 3 = true := bool_and_right (bool_and_left hChk)
    nomatch hLen

/-- Cross-backend canary: a `BinSeq` witness certifies the LINEAR output
`u64UncheckedAddOpt` for the 3-node linear source through
`treeOrListBlockGate` and `unifiedBlockGate` (yielding `SemRefinesUnder` on the
linear semantics), while list witnesses, an unproven `.fuzz` fact, and a
`.tree` output paired with a list witness are all rejected. -/
theorem canary_treeOrListBlockGate_cross_backend :
    gateCheckBounded (treeOrListBlockGate 2)
      (u64CheckedAddSrc3, .list u64UncheckedAddOpt,
        .tree u64CheckedAddTreeToUncheckedSteps) = true ∧
    gateCheckBounded (unifiedBlockGate 2)
      (.list u64CheckedAddSrc3, .list u64UncheckedAddOpt,
        .tree u64CheckedAddTreeToUncheckedSteps) = true ∧
    gateCheckBounded (unifiedBlockGate 2)
      (.tree u64CheckedAddTreeSrc, .list u64UncheckedAddOpt,
        .tree u64CheckedAddTreeToUncheckedSteps) = true ∧
    gateCheckBounded (treeOrListBlockGate 2)
      (u64CheckedAddSrc3, .list u64UncheckedAddOpt,
        .list u64CheckedAddToUncheckedSteps) = false ∧
    gateCheckBounded (treeOrListBlockGate 2)
      ({ u64CheckedAddSrc3 with
          candidates := [{ tier := .fuzz, fact := .addNoOverflow 0 1 }] },
        .list u64UncheckedAddOpt,
        .tree u64CheckedAddTreeToUncheckedSteps) = false ∧
    gateCheckBounded (unifiedBlockGate 2)
      (.tree u64CheckedAddTreeSrc, .tree u64UncheckedAddTreeOpt,
        .list u64CheckedAddToUncheckedSteps) = false ∧
    SemRefinesUnder (SourceEntryPre u64CheckedAddSrc3)
      (evalSourceBlockUnit u64CheckedAddSrc3)
      (evalCompiledBlockUnit u64UncheckedAddOpt) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   treeOrListBlockGate_cut_sound 2 u64CheckedAddSrc3
     (.list u64UncheckedAddOpt) (.tree u64CheckedAddTreeToUncheckedSteps)
     (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)⟩

/-- The tree capstone source is exactly the lift of the 3-node linear source,
so the cross-backend canaries and the `V2026_06_01` tree capstones certify the
same block. -/
theorem u64CheckedAddTreeSrc_eq_listToTree :
    u64CheckedAddTreeSrc = listToTreeSourceBlock u64CheckedAddSrc3 :=
  rfl

/-- Cross-backend MIR and Layer 1A `ITree.toPartial` transport canary: the
`BinSeq`-certified LINEAR elision `u64CheckedAddSrc3 -> u64UncheckedAddOpt`
(which `blockOptGate` can never certify, `neg_blockOptGate_cannot_synthesize`)
lifts through `treeOrListBlockGate_preserves_mirRefines` and
`treeOrListBlockGate_cut_transports_to_mirCallTree_toPartial` to both linear
MIR classifications and real `runMirCall` / `ITree.toPartial` refinement. -/
theorem canary_cross_backend_mirRefines :
    (∀ env : Nat → Nat, SourceEntryPre u64CheckedAddSrc3 env →
      MirOutcomeRefines
        (evalBlockMirClass u64CheckedAddSrc3.guards u64CheckedAddSrc3.arena
          u64CheckedAddSrc3.srcRetId env)
        (evalBlockMirClass u64UncheckedAddOpt.guardsOut
          u64UncheckedAddOpt.arenaOut u64UncheckedAddOpt.retId env) ∧
      MirExactOutcomeRefines
        (evalBlockMirExactClass u64CheckedAddSrc3.guards
          u64CheckedAddSrc3.arena u64CheckedAddSrc3.srcRetId env)
        (evalBlockMirExactClass u64UncheckedAddOpt.guardsOut
          u64UncheckedAddOpt.arenaOut u64UncheckedAddOpt.retId env) ∧
      (evalBlockMirExactClass u64UncheckedAddOpt.guardsOut
          u64UncheckedAddOpt.arenaOut u64UncheckedAddOpt.retId env).toPartial ≤
        (evalBlockMirExactClass u64CheckedAddSrc3.guards
          u64CheckedAddSrc3.arena u64CheckedAddSrc3.srcRetId env).toPartial) ∧
    (∀ a b : Nat, a + b < modPow2 (uintWidth .u64) →
      MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
            (uintArgs2 .u64 a b)))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .add) 2
            (uintArgs2 .u64 a b))) ∧
      (mirCallTree (mkUncheckedArithBody .u64 .add)
          (uintArgs2 .u64 a b)).toPartial ≤
        (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
          (uintArgs2 .u64 a b)).toPartial) ∧
    (∃ env : Nat → Nat, SourceEntryPre u64CheckedAddSrc3 env) := by
  have hCut :
      Anneal.Framework.StepWp.BoolCertCut
        (gateCheckBounded (treeOrListBlockGate 2))
        (u64CheckedAddSrc3, .list u64UncheckedAddOpt,
          .tree u64CheckedAddTreeToUncheckedSteps) :=
    Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl
  refine ⟨fun env hEntry => ?_, fun a b hSum => ?_, env2 0 0, ?_⟩
  · have h := treeOrListBlockGate_preserves_mirRefines 2 u64CheckedAddSrc3
      (.list u64UncheckedAddOpt) (.tree u64CheckedAddTreeToUncheckedSteps)
      hCut env hEntry
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · have hA : a < modPow2 (uintWidth .u64) :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hSum
    have hB : b < modPow2 (uintWidth .u64) :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSum
    have hEntry : SourceEntryPre u64CheckedAddSrc3 (env2 a b) := by
      rw [← treeSourceEntryPre_listToTree_eq u64CheckedAddSrc3 rfl
        (Nat.le_of_ble_eq_true rfl) (env2 a b)]
      exact (treeSourceEntryPre_u64CheckedAdd_iff a b hA hB).2 hSum
    have hSrcCorr :
        evalBlockMirExactClass u64CheckedAddSrc3.guards
            u64CheckedAddSrc3.arena u64CheckedAddSrc3.srcRetId (env2 a b) =
          classifyMirExecStateExact
            (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
              (uintArgs2 .u64 a b)) :=
      (evalTreeBlockMirExactClass_dagListToTrie u64CheckedAddSrc3.guards
          u64CheckedAddSrc3.arena rfl (Nat.le_of_ble_eq_true rfl) 2
          (env2 a b)).symm.trans
        (u64CheckedAddTreeSrc_corresponds_stepMirState a b hA hB)
    have hTr := treeOrListBlockGate_cut_transports_to_mirCallTree_toPartial 2
      u64CheckedAddSrc3 (.list u64UncheckedAddOpt)
      (.tree u64CheckedAddTreeToUncheckedSteps) hCut (env2 a b) hEntry
      hSrcCorr (u64UncheckedAddOpt_corresponds_stepMirState a b hA hB)
      (fun _ _ _ _ hS hT =>
        (treeCanonMem_checked_add a b hS).trans
          (treeCanonMem_unchecked_add a b hT).symm)
    exact ⟨hTr.1, hTr.2.2⟩
  · rw [← treeSourceEntryPre_listToTree_eq u64CheckedAddSrc3 rfl
      (Nat.le_of_ble_eq_true rfl) (env2 0 0)]
    exact (treeSourceEntryPre_u64CheckedAdd_iff 0 0 (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)).2 (Nat.le_of_ble_eq_true rfl)

/-- Concrete `evalTreeNode` (on the `TreeCert.Canaries.trieOfList` trie) vs
linear `evalArenaNode` agreement on the canonical 4-node arena at every node
and environment, plus the `rfl` identification of that trie with the
synthesized `treeBlockOptGate` output arena. -/
theorem canary_trieOfList_agrees_u64CheckedAddArena (env : Nat → Nat)
    (nid : Nat) :
    TreeCert.Canaries.trieOfList (listIndexPairsAux u64CheckedAddArena 0) =
      u64UncheckedAddTreeOpt.arenaOut ∧
    evalTreeNode env u64UncheckedAddTreeOpt.arenaOut nid =
      evalArenaNode env u64CheckedAddArena nid :=
  ⟨rfl,
   evalTreeNode_trieOfList_eq_evalArenaNode env u64CheckedAddArena rfl
     (Nat.le_of_ble_eq_true rfl) nid⟩

/-- `262`-node guarded source over `TreeCert.Canaries.scale262Arena`: returns
node `261` under the runtime guard `x + 1` does not overflow (nodes `0`, `2`),
discharged by a `.proven` fact. -/
def scale262TreeSrc : TreeSourceBlockUnit :=
  { guards := [.addNoOverflow 0 2]
    arena := TreeCert.Canaries.scale262Arena
    srcBound := 262
    srcRetId := 261
    candidates := [{ tier := .proven, fact := .addNoOverflow 0 2 }] }

/-- Guard-elided `262`-node target collapsing the `256`-stage chain to node
`0`. -/
def scale262TreeOpt : TreeCompiledBlockUnit :=
  { guardsOut := []
    arenaOut := TreeCert.Canaries.scale262Arena
    retId := 0 }

/-- `TreeSourceEntryPre scale262TreeSrc` is satisfiable (`env := fun _ => 0`).
-/
theorem scale262TreeSrc_entry_satisfiable :
    ∃ env : Nat → Nat, TreeSourceEntryPre scale262TreeSrc env := by
  refine ⟨fun _ => 0, fun idx f hNth => ?_⟩
  cases idx with
  | succ _ => nomatch hNth
  | zero =>
    dsimp only [scale262TreeSrc, extractProvenFacts, List.foldr, listNthOpt]
      at hNth
    injection hNth with hf
    rw [← hf]
    intro x y hx hy
    change listNthOpt
      (valsOfPrefix (fun _ => 0) TreeCert.Canaries.scale262Arena 262) 0 =
        some (.val x) at hx
    change listNthOpt
      (valsOfPrefix (fun _ => 0) TreeCert.Canaries.scale262Arena 262) 2 =
        some (.val y) at hy
    rw [listNthOpt_valsOfPrefix _ _ (Nat.zero_lt_succ 261)] at hx
    rw [listNthOpt_valsOfPrefix _ _
      (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 259)))] at hy
    have hx' : (PoisonOr.val 0 : PoisonOr Nat) = .val x :=
      Option.some.inj hx
    have hy' : (PoisonOr.val 1 : PoisonOr Nat) = .val y :=
      Option.some.inj hy
    injection hx' with hxEq
    injection hy' with hyEq
    rw [← hxEq, ← hyEq]
    exact Nat.le_of_ble_eq_true rfl

/-- Scaling canary genuinely routed THROUGH `unifiedBlockGate`: a single
`BoolCertCut` on `unifiedBlockGate 2` for the `262`-node / `515`-step
guard-eliding certificate yields `SemRefinesUnder`, `MirOutcomeRefines`, and
`MirExactOutcomeRefines` via `unifiedBlockGate_cut_sound`,
`unifiedBlockGate_preserves_mirOutcomeRefines`, and
`unifiedBlockGate_preserves_mirExactOutcomeRefines`. -/
theorem canary_scale262_515_unifiedBlockGate :
    gateCheckBounded (unifiedBlockGate 2)
      (.tree scale262TreeSrc, .tree scale262TreeOpt,
        .tree TreeCert.Canaries.scale515Steps) = true ∧
    SemRefinesUnder (TreeSourceEntryPre scale262TreeSrc)
      (evalTreeSourceBlock scale262TreeSrc)
      (evalTreeCompiledBlock 262 scale262TreeOpt) ∧
    (∀ env : Nat → Nat, TreeSourceEntryPre scale262TreeSrc env →
      MirOutcomeRefines
        (evalTreeBlockMirClass scale262TreeSrc.guards scale262TreeSrc.arena
          262 261 env)
        (evalTreeBlockMirClass [] scale262TreeOpt.arenaOut 262 0 env) ∧
      MirExactOutcomeRefines
        (evalTreeBlockMirExactClass scale262TreeSrc.guards
          scale262TreeSrc.arena 262 261 env)
        (evalTreeBlockMirExactClass [] scale262TreeOpt.arenaOut 262 0 env)) ∧
    (∃ env : Nat → Nat, TreeSourceEntryPre scale262TreeSrc env) := by
  have hCut :
      Anneal.Framework.StepWp.BoolCertCut
        (gateCheckBounded (unifiedBlockGate 2))
        (.tree scale262TreeSrc, .tree scale262TreeOpt,
          .tree TreeCert.Canaries.scale515Steps) :=
    Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl
  exact ⟨rfl,
    unifiedBlockGate_cut_sound 2 (.tree scale262TreeSrc)
      (.tree scale262TreeOpt) (.tree TreeCert.Canaries.scale515Steps) hCut,
    fun env hEntry =>
      ⟨(unifiedBlockGate_preserves_mirOutcomeRefines 2 (.tree scale262TreeSrc)
          (.tree scale262TreeOpt) (.tree TreeCert.Canaries.scale515Steps)
          hCut env hEntry).1,
       (unifiedBlockGate_preserves_mirExactOutcomeRefines 2
          (.tree scale262TreeSrc) (.tree scale262TreeOpt)
          (.tree TreeCert.Canaries.scale515Steps) hCut env hEntry).1⟩,
    scale262TreeSrc_entry_satisfiable⟩

/-- Concrete `rfl` canary exercising `unifiedBlockPortfolio` across native
`.tree` scaling (`262`-node / `515`-step), cross-backend `.list` source ->
`.list` output with `.tree` witness, and identity fallback on both `.tree` and
`.list` sources. -/
theorem canary_unifiedBlockPortfolio :
    unifiedBlockPortfolio (E := Unit) 2 (.tree scale262TreeSrc)
      [.trapped,
       .candidate (.tree scale262TreeOpt)
         (.tree TreeCert.Canaries.scale515Steps)] =
      .tree scale262TreeOpt ∧
    unifiedBlockPortfolio (E := Unit) 2 (.list u64CheckedAddSrc3)
      [.candidate (.list u64UncheckedAddOpt)
         (.list u64CheckedAddToUncheckedSteps),
       .candidate (.list u64UncheckedAddOpt)
         (.tree u64CheckedAddTreeToUncheckedSteps)] =
      .list u64UncheckedAddOpt ∧
    unifiedBlockPortfolio (E := Unit) 2 (.tree u64CheckedAddTreeSrc)
      [.candidate (.tree u64UncheckedAddTreeOpt)
         (.list u64CheckedAddToUncheckedSteps)] =
      .tree (treeBaselineIdentityPass.run u64CheckedAddTreeSrc) ∧
    unifiedBlockPortfolio (E := Unit) 2 (.list u64CheckedAddSrc3) [.trapped] =
      .list (baselineIdentityPass.run u64CheckedAddSrc3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `scale262TreeSrc.arena` (`RawTree.tabulateGo 9`) fits `RawTreeDepthLt 20`,
so `treeSourceBlockBeq` is reflexive on `scale262TreeSrc` and
`treeBlockOptStream_complete_exact` streams the `262`-node / `515`-step block
directly without hitting the `List` recursion cliff. -/
theorem rawTreeDepthLt_scale262Arena :
    RawTreeDepthLt 20 scale262TreeSrc.arena :=
  rawTreeDepthLt_add
    (rawTreeDepthLt_tabulateGo 9 0 1 TreeCert.Canaries.scale262NodeFn) 10

theorem canary_scale262_stream_complete_exact :
    let entryOf : TreeSourceBlockUnit →
        Option (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)) :=
      fun _ => some (scale262TreeOpt, TreeCert.Canaries.scale515Steps)
    foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate 2)
      (transformTableProducer (E := Unit) entryOf ()) ()
      [scale262TreeSrc] =
      ([(scale262TreeSrc, scale262TreeOpt)], none) :=
  treeBlockOptStream_complete_exact 2
    (fun _ => some (scale262TreeOpt, TreeCert.Canaries.scale515Steps))
    (fun _ => scale262TreeOpt) () [scale262TreeSrc]
    (fun s hMem => by
      cases hMem with
      | head => exact ⟨rawTreeDepthLt_scale262Arena, _, rfl, rfl⟩
      | tail _ h => nomatch h)

/-! ## 6. Negative Counterexamples (Elision, Unproven Tiers, Forged/Sized) -/

theorem treeSourceEntryPre_u64CheckedAddSrcAt_unproven (tier : TrustTier)
    (hTier : tier ≠ .proven) (env : Nat → Nat) :
    TreeSourceEntryPre (u64CheckedAddTreeSrcAt tier) env := by
  cases tier with
  | proven => exact False.elim (hTier rfl)
  | fuzz => intro idx f hNth; nomatch hNth
  | sorryStub => intro idx f hNth; nomatch hNth

theorem treeSourceEntryPre_u64CheckedSubSrcAt_unproven (tier : TrustTier)
    (hTier : tier ≠ .proven) (env : Nat → Nat) :
    TreeSourceEntryPre (u64CheckedSubTreeSrcAt tier) env := by
  cases tier with
  | proven => exact False.elim (hTier rfl)
  | fuzz => intro idx f hNth; nomatch hNth
  | sorryStub => intro idx f hNth; nomatch hNth

/-- Negative counterexample 1: eliding an undischarged `addNoOverflow 0 1`
guard at `(u64Max, 1)` breaks `SemRefines`, `MirOutcomeRefines`,
`MirExactOutcomeRefines` (on both `TreeCert` blocks and real `runMirCall`), and
Layer 1A `ITree.toPartial` for BOTH wrapping and unchecked targets. -/
theorem neg_tree_u64_add_undischarged_guard_elision_unsound :
    evalTreeSourceBlock u64CheckedAddTreeSrc (env2 u64Max 1) (.aborted ()) ∧
    evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound u64WrappingAddTreeOpt
      (env2 u64Max 1) (.returned 0 ()) ∧
    evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound u64UncheckedAddTreeOpt
      (env2 u64Max 1) .faultUB ∧
    ¬ SemRefines (evalTreeSourceBlock u64CheckedAddTreeSrc)
        (evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound
          u64WrappingAddTreeOpt) ∧
    ¬ SemRefines (evalTreeSourceBlock u64CheckedAddTreeSrc)
        (evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound
          u64UncheckedAddTreeOpt) ∧
    ¬ MirOutcomeRefines
        (evalTreeBlockMirClass u64CheckedAddTreeSrc.guards
          u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
          u64CheckedAddTreeSrc.srcRetId (env2 u64Max 1))
        (evalTreeBlockMirClass u64WrappingAddTreeOpt.guardsOut
          u64WrappingAddTreeOpt.arenaOut u64CheckedAddTreeSrc.srcBound
          u64WrappingAddTreeOpt.retId (env2 u64Max 1)) ∧
    ¬ MirOutcomeRefines
        (evalTreeBlockMirClass u64CheckedAddTreeSrc.guards
          u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
          u64CheckedAddTreeSrc.srcRetId (env2 u64Max 1))
        (evalTreeBlockMirClass u64UncheckedAddTreeOpt.guardsOut
          u64UncheckedAddTreeOpt.arenaOut u64CheckedAddTreeSrc.srcBound
          u64UncheckedAddTreeOpt.retId (env2 u64Max 1)) ∧
    ¬ MirExactOutcomeRefines
        (evalTreeBlockMirExactClass u64CheckedAddTreeSrc.guards
          u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
          u64CheckedAddTreeSrc.srcRetId (env2 u64Max 1))
        (evalTreeBlockMirExactClass u64WrappingAddTreeOpt.guardsOut
          u64WrappingAddTreeOpt.arenaOut u64CheckedAddTreeSrc.srcBound
          u64WrappingAddTreeOpt.retId (env2 u64Max 1)) ∧
    ¬ MirExactOutcomeRefines
        (evalTreeBlockMirExactClass u64CheckedAddTreeSrc.guards
          u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
          u64CheckedAddTreeSrc.srcRetId (env2 u64Max 1))
        (evalTreeBlockMirExactClass u64UncheckedAddTreeOpt.guardsOut
          u64UncheckedAddTreeOpt.arenaOut u64CheckedAddTreeSrc.srcBound
          u64UncheckedAddTreeOpt.retId (env2 u64Max 1)) ∧
    ¬ MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
            (uintArgs2 .u64 u64Max 1)))
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .add) 2
            (uintArgs2 .u64 u64Max 1))) ∧
    ¬ MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
            (uintArgs2 .u64 u64Max 1)))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .add) 2
            (uintArgs2 .u64 u64Max 1))) ∧
    ¬ ((mirCallTree (mkWrappingArithBody .u64 .add)
          (uintArgs2 .u64 u64Max 1)).toPartial ≤
        (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
          (uintArgs2 .u64 u64Max 1)).toPartial) ∧
    ¬ ((mirCallTree (mkUncheckedArithBody .u64 .add)
          (uintArgs2 .u64 u64Max 1)).toPartial ≤
        (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
          (uintArgs2 .u64 u64Max 1)).toPartial) := by
  have hOv : modPow2 (uintWidth .u64) ≤ u64Max + 1 := Nat.le_of_ble_eq_true rfl
  have hMirC := runMirCall_checked_add_trap .u64 .abort u64Max 1 hOv
  have hMirW := runMirCall_wrapping_add .u64 u64Max 1
  have hMirU := runMirCall_unchecked_add_ub .u64 u64Max 1 hOv
  dsimp only [PanicStrategy.toUnwindAction, PanicStrategy.toTrapOutcome]
    at hMirC
  have ⟨uC, hTauC, hObsC⟩ := runMirSteps_halted_to_tauStar _ 6 _ _ hMirC
  have hSetC : SettledExec
      (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
        (uintArgs2 .u64 u64Max 1)) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [hMirC]; intro h; nomatch h)
  have hSetW : SettledExec
      (runMirCall (mkWrappingArithBody .u64 .add) 2
        (uintArgs2 .u64 u64Max 1)) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [hMirW]; intro h; nomatch h)
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hRef
    have hNoUb :
        ¬ evalTreeSourceBlock u64CheckedAddTreeSrc (env2 u64Max 1) .faultUB :=
      fun h => by nomatch h
    have hSub := (hRef (env2 u64Max 1) True.intro hNoUb).2 (.returned 0 ()) rfl
    nomatch hSub
  · intro hRef
    have hNoUb :
        ¬ evalTreeSourceBlock u64CheckedAddTreeSrc (env2 u64Max 1) .faultUB :=
      fun h => by nomatch h
    exact (hRef (env2 u64Max 1) True.intro hNoUb).1 rfl
  · intro h; nomatch h
  · intro h; nomatch h
  · intro h; nomatch h
  · intro h; nomatch h
  · rw [hMirC, hMirW]; intro h; nomatch h
  · rw [hMirC, hMirU]; intro h; nomatch h
  · intro hLe
    have hRef :=
      (mirExactOutcomeRefines_iff_mirCallTree_toPartial_le hSetC hSetW).2 hLe
    rw [hMirC, hMirW] at hRef
    exact False.elim hRef
  · exact not_toPartial_le_of_faultNow_ret (runMirCall_ub_faultNow hMirU)
      hTauC hObsC

/-- Negative counterexample 2: eliding an undischarged `subNoUnderflow 0 1`
guard at `(0, 1)` breaks `SemRefines`, `MirOutcomeRefines`,
`MirExactOutcomeRefines` (on both `TreeCert` blocks and real `runMirCall`), and
Layer 1A `ITree.toPartial` for BOTH wrapping and unchecked targets. -/
theorem neg_tree_u64_sub_undischarged_guard_elision_unsound :
    evalTreeSourceBlock u64CheckedSubTreeSrc (env2 0 1) (.aborted ()) ∧
    evalTreeCompiledBlock u64CheckedSubTreeSrc.srcBound u64WrappingSubTreeOpt
      (env2 0 1) (.returned u64Max ()) ∧
    evalTreeCompiledBlock u64CheckedSubTreeSrc.srcBound u64UncheckedSubTreeOpt
      (env2 0 1) .faultUB ∧
    ¬ SemRefines (evalTreeSourceBlock u64CheckedSubTreeSrc)
        (evalTreeCompiledBlock u64CheckedSubTreeSrc.srcBound
          u64WrappingSubTreeOpt) ∧
    ¬ SemRefines (evalTreeSourceBlock u64CheckedSubTreeSrc)
        (evalTreeCompiledBlock u64CheckedSubTreeSrc.srcBound
          u64UncheckedSubTreeOpt) ∧
    ¬ MirOutcomeRefines
        (evalTreeBlockMirClass u64CheckedSubTreeSrc.guards
          u64CheckedSubTreeSrc.arena u64CheckedSubTreeSrc.srcBound
          u64CheckedSubTreeSrc.srcRetId (env2 0 1))
        (evalTreeBlockMirClass u64WrappingSubTreeOpt.guardsOut
          u64WrappingSubTreeOpt.arenaOut u64CheckedSubTreeSrc.srcBound
          u64WrappingSubTreeOpt.retId (env2 0 1)) ∧
    ¬ MirOutcomeRefines
        (evalTreeBlockMirClass u64CheckedSubTreeSrc.guards
          u64CheckedSubTreeSrc.arena u64CheckedSubTreeSrc.srcBound
          u64CheckedSubTreeSrc.srcRetId (env2 0 1))
        (evalTreeBlockMirClass u64UncheckedSubTreeOpt.guardsOut
          u64UncheckedSubTreeOpt.arenaOut u64CheckedSubTreeSrc.srcBound
          u64UncheckedSubTreeOpt.retId (env2 0 1)) ∧
    ¬ MirExactOutcomeRefines
        (evalTreeBlockMirExactClass u64CheckedSubTreeSrc.guards
          u64CheckedSubTreeSrc.arena u64CheckedSubTreeSrc.srcBound
          u64CheckedSubTreeSrc.srcRetId (env2 0 1))
        (evalTreeBlockMirExactClass u64WrappingSubTreeOpt.guardsOut
          u64WrappingSubTreeOpt.arenaOut u64CheckedSubTreeSrc.srcBound
          u64WrappingSubTreeOpt.retId (env2 0 1)) ∧
    ¬ MirExactOutcomeRefines
        (evalTreeBlockMirExactClass u64CheckedSubTreeSrc.guards
          u64CheckedSubTreeSrc.arena u64CheckedSubTreeSrc.srcBound
          u64CheckedSubTreeSrc.srcRetId (env2 0 1))
        (evalTreeBlockMirExactClass u64UncheckedSubTreeOpt.guardsOut
          u64UncheckedSubTreeOpt.arenaOut u64CheckedSubTreeSrc.srcBound
          u64UncheckedSubTreeOpt.retId (env2 0 1)) ∧
    ¬ MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
            (uintArgs2 .u64 0 1)))
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .sub) 2
            (uintArgs2 .u64 0 1))) ∧
    ¬ MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
            (uintArgs2 .u64 0 1)))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .sub) 2
            (uintArgs2 .u64 0 1))) ∧
    ¬ ((mirCallTree (mkWrappingArithBody .u64 .sub)
          (uintArgs2 .u64 0 1)).toPartial ≤
        (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
          (uintArgs2 .u64 0 1)).toPartial) ∧
    ¬ ((mirCallTree (mkUncheckedArithBody .u64 .sub)
          (uintArgs2 .u64 0 1)).toPartial ≤
        (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
          (uintArgs2 .u64 0 1)).toPartial) := by
  have ha : 0 < modPow2 (uintWidth .u64) := Nat.le_of_ble_eq_true rfl
  have hb : 1 < modPow2 (uintWidth .u64) := Nat.le_of_ble_eq_true rfl
  have hUnd : 0 < 1 := Nat.le_of_ble_eq_true rfl
  have hMirC := runMirCall_checked_sub_trap .u64 .abort 0 1 ha hb hUnd
  have hMirW := runMirCall_wrapping_sub .u64 0 1 ha hb
  have hMirU := runMirCall_unchecked_sub_ub .u64 0 1 hUnd
  dsimp only [PanicStrategy.toUnwindAction, PanicStrategy.toTrapOutcome]
    at hMirC
  have ⟨uC, hTauC, hObsC⟩ := runMirSteps_halted_to_tauStar _ 6 _ _ hMirC
  have hSetC : SettledExec
      (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
        (uintArgs2 .u64 0 1)) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [hMirC]; intro h; nomatch h)
  have hSetW : SettledExec
      (runMirCall (mkWrappingArithBody .u64 .sub) 2
        (uintArgs2 .u64 0 1)) :=
    settledExec_of_classifyExact_ne_unsupported (by
      rw [hMirW]; intro h; nomatch h)
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hRef
    have hNoUb :
        ¬ evalTreeSourceBlock u64CheckedSubTreeSrc (env2 0 1) .faultUB :=
      fun h => by nomatch h
    have hSub := (hRef (env2 0 1) True.intro hNoUb).2 (.returned u64Max ()) rfl
    nomatch hSub
  · intro hRef
    have hNoUb :
        ¬ evalTreeSourceBlock u64CheckedSubTreeSrc (env2 0 1) .faultUB :=
      fun h => by nomatch h
    exact (hRef (env2 0 1) True.intro hNoUb).1 rfl
  · intro h; nomatch h
  · intro h; nomatch h
  · intro h; nomatch h
  · intro h; nomatch h
  · rw [hMirC, hMirW]; intro h; nomatch h
  · rw [hMirC, hMirU]; intro h; nomatch h
  · intro hLe
    have hRef :=
      (mirExactOutcomeRefines_iff_mirCallTree_toPartial_le hSetC hSetW).2 hLe
    rw [hMirC, hMirW] at hRef
    exact False.elim hRef
  · exact not_toPartial_le_of_faultNow_ret (runMirCall_ub_faultNow hMirU)
      hTauC hObsC

/-- Negative counterexample 2b: strategy separation on `TreeCert` blocks — at
`(u64Max, 1)`, `u64CheckedAddTreeSrc` refines
`mkCheckedArithBody .u64 .add .terminate` (`-C panic=abort`), does NOT refine
`.continue_` (`-C panic=unwind`), and `.continue_` does NOT refine
`u64CheckedAddTreeSrc`. -/
theorem neg_tree_aborted_strategy_separation :
    MirExactOutcomeRefines
      (evalTreeBlockMirExactClass u64CheckedAddTreeSrc.guards
        u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
        u64CheckedAddTreeSrc.srcRetId (env2 u64Max 1))
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 u64Max 1))) ∧
    ¬ MirExactOutcomeRefines
        (evalTreeBlockMirExactClass u64CheckedAddTreeSrc.guards
          u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
          u64CheckedAddTreeSrc.srcRetId (env2 u64Max 1))
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .continue_) 6
            (uintArgs2 .u64 u64Max 1))) ∧
    ¬ MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .continue_) 6
            (uintArgs2 .u64 u64Max 1)))
        (evalTreeBlockMirExactClass u64CheckedAddTreeSrc.guards
          u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
          u64CheckedAddTreeSrc.srcRetId (env2 u64Max 1)) := by
  have hOv : modPow2 (uintWidth .u64) ≤ u64Max + 1 := Nat.le_of_ble_eq_true rfl
  have hAbort := runMirCall_checked_add_trap .u64 .abort u64Max 1 hOv
  have hUnwind := runMirCall_checked_add_trap .u64 .unwind u64Max 1 hOv
  dsimp only [PanicStrategy.toUnwindAction, PanicStrategy.toTrapOutcome]
    at hAbort hUnwind
  refine ⟨?_, ?_, ?_⟩
  · rw [hAbort]; rfl
  · rw [hUnwind]; intro h; nomatch h
  · rw [hUnwind]; intro h; nomatch h

/-- Negative counterexample 2c: the `arena.length ≤ 65535` bound of the
`IdxTrie` <-> `List` agreement theorems is tight. The out-of-range indices
`65535` and `131071` share one `Pos` key, so a node written at `65535` is
observed at `131071`, which no linear `List DagNode` can do. In-range keys
never alias anything (`idxToPos16_inj`, `idxToPos16_ne_of_lt_of_ge`), which is
why the agreement theorems need no bound on the node id itself. -/
theorem neg_idxTrie_out_of_range_indices_alias (d : DagNode) :
    idxToPos16 65535 = idxToPos16 131071 ∧
    idxTrieGet (idxTrieSet (.leaf : IdxTrie DagNode) 65535 d) 131071 =
      some d ∧
    idxTrieGet (idxTrieSet (.leaf : IdxTrie DagNode) 65534 d) 131070 = none :=
  ⟨rfl, rfl, rfl⟩

/-- Negative counterexample 3: with an unproven (`.fuzz` or `.sorryStub`)
`addNoOverflow` candidate, NO `BinSeq` certificate of ANY size is ever accepted
by `treeBlockOptGate` for either wrapping or unchecked guard elision. -/
theorem neg_tree_u64_add_unproven_never_certified (tier : TrustTier)
    (hTier : tier ≠ .proven) (maxStepsPerNode : Nat)
    (steps : BinSeq (Nat × TreeStep)) :
    gateCheckBounded (treeBlockOptGate maxStepsPerNode)
      (u64CheckedAddTreeSrcAt tier, u64WrappingAddTreeOpt, steps) = false ∧
    gateCheckBounded (treeBlockOptGate maxStepsPerNode)
      (u64CheckedAddTreeSrcAt tier, u64UncheckedAddTreeOpt, steps) = false := by
  have hEntry :=
    treeSourceEntryPre_u64CheckedAddSrcAt_unproven tier hTier (env2 u64Max 1)
  have hNoUb :
      ¬ evalTreeSourceBlock (u64CheckedAddTreeSrcAt tier) (env2 u64Max 1)
        .faultUB :=
    fun h => by nomatch h
  constructor
  · cases hChk : gateCheckBounded (treeBlockOptGate maxStepsPerNode)
        (u64CheckedAddTreeSrcAt tier, u64WrappingAddTreeOpt, steps) with
    | false => rfl
    | true =>
      have hRef := treeBlockOptGate_cut_sound maxStepsPerNode _ _ _
        (Anneal.Framework.StepWp.BoolCertCut.seal _ _ hChk)
      have hSub :=
        (hRef (env2 u64Max 1) hEntry hNoUb).2 (.returned 0 ()) rfl
      nomatch hSub
  · cases hChk : gateCheckBounded (treeBlockOptGate maxStepsPerNode)
        (u64CheckedAddTreeSrcAt tier, u64UncheckedAddTreeOpt, steps) with
    | false => rfl
    | true =>
      have hRef := treeBlockOptGate_cut_sound maxStepsPerNode _ _ _
        (Anneal.Framework.StepWp.BoolCertCut.seal _ _ hChk)
      exact False.elim ((hRef (env2 u64Max 1) hEntry hNoUb).1 rfl)

/-- Negative counterexample 4: with an unproven (`.fuzz` or `.sorryStub`)
`subNoUnderflow` candidate, NO `BinSeq` certificate of ANY size is ever
accepted by `treeBlockOptGate`. -/
theorem neg_tree_u64_sub_unproven_never_certified (tier : TrustTier)
    (hTier : tier ≠ .proven) (maxStepsPerNode : Nat)
    (steps : BinSeq (Nat × TreeStep)) :
    gateCheckBounded (treeBlockOptGate maxStepsPerNode)
      (u64CheckedSubTreeSrcAt tier, u64WrappingSubTreeOpt, steps) = false ∧
    gateCheckBounded (treeBlockOptGate maxStepsPerNode)
      (u64CheckedSubTreeSrcAt tier, u64UncheckedSubTreeOpt, steps) = false := by
  have hEntry :=
    treeSourceEntryPre_u64CheckedSubSrcAt_unproven tier hTier (env2 0 1)
  have hNoUb :
      ¬ evalTreeSourceBlock (u64CheckedSubTreeSrcAt tier) (env2 0 1)
        .faultUB :=
    fun h => by nomatch h
  constructor
  · cases hChk : gateCheckBounded (treeBlockOptGate maxStepsPerNode)
        (u64CheckedSubTreeSrcAt tier, u64WrappingSubTreeOpt, steps) with
    | false => rfl
    | true =>
      have hRef := treeBlockOptGate_cut_sound maxStepsPerNode _ _ _
        (Anneal.Framework.StepWp.BoolCertCut.seal _ _ hChk)
      have hSub :=
        (hRef (env2 0 1) hEntry hNoUb).2 (.returned u64Max ()) rfl
      nomatch hSub
  · cases hChk : gateCheckBounded (treeBlockOptGate maxStepsPerNode)
        (u64CheckedSubTreeSrcAt tier, u64UncheckedSubTreeOpt, steps) with
    | false => rfl
    | true =>
      have hRef := treeBlockOptGate_cut_sound maxStepsPerNode _ _ _
        (Anneal.Framework.StepWp.BoolCertCut.seal _ _ hChk)
      exact False.elim ((hRef (env2 0 1) hEntry hNoUb).1 rfl)

/-- Negative counterexample 5: concrete `rfl` rejections for unproven `.fuzz` /
`.sorryStub` facts, forged `BinSeq` steps, and oversized `BinSeq` witnesses on
`u64CheckedAddTreeSrc`. -/
theorem neg_tree_u64_add_concrete_rejections :
    evalGate (E := Unit) (treeBlockOptGate 2) (u64CheckedAddTreeSrcAt .fuzz)
      (.candidate u64UncheckedAddTreeOpt u64CheckedAddTreeToUncheckedSteps) =
      .error .rejectedByChecker ∧
    evalGate (E := Unit) (treeBlockOptGate 2)
      (u64CheckedAddTreeSrcAt .sorryStub)
      (.candidate u64UncheckedAddTreeOpt u64CheckedAddTreeToUncheckedSteps) =
      .error .rejectedByChecker ∧
    evalGate (E := Unit) (treeBlockOptGate 2) u64CheckedAddTreeSrc
      (.candidate u64UncheckedAddTreeOpt (.single (0, .refl 2))) =
      .error .rejectedByChecker ∧
    evalGate (E := Unit) (treeBlockOptGate 1) u64CheckedAddTreeSrc
      (.candidate u64UncheckedAddTreeOpt
        (.branch
          (.branch (.single (0, .refl 0)) (.single (1, .refl 0)))
          (.branch (.single (2, .refl 0))
            (.branch (.single (3, .refl 0)) (.single (4, .refl 0)))))) =
      .error (.witnessOversized 5 4) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative counterexample 6: universal unproven-tier rejection through BOTH
`unifiedBlockGate` and `treeOrListBlockGate` for ANY `TreeOrListWitness`
(`.tree` OR `.list`) of ANY size: an unproven `.fuzz` or `.sorryStub`
candidate never certifies wrapping or unchecked guard elision. -/
theorem neg_unifiedBlockGate_unproven_never_certified (tier : TrustTier)
    (hTier : tier ≠ .proven) (maxStepsPerNode : Nat)
    (w : TreeOrListWitness) :
    let srcL : SourceBlockUnit :=
      { u64CheckedAddSrc3 with
        candidates := [{ tier := tier, fact := .addNoOverflow 0 1 }] }
    gateCheckBounded (unifiedBlockGate maxStepsPerNode)
      (.tree (u64CheckedAddTreeSrcAt tier), .tree u64UncheckedAddTreeOpt, w) =
        false ∧
    gateCheckBounded (unifiedBlockGate maxStepsPerNode)
      (.tree (u64CheckedAddTreeSrcAt tier), .list u64UncheckedAddOpt, w) =
        false ∧
    gateCheckBounded (treeOrListBlockGate maxStepsPerNode)
      (srcL, .list u64UncheckedAddOpt, w) = false ∧
    gateCheckBounded (treeOrListBlockGate maxStepsPerNode)
      (srcL, .list u64WrappingAddOpt, w) = false := by
  intro srcL
  have hEntryT :=
    treeSourceEntryPre_u64CheckedAddSrcAt_unproven tier hTier (env2 u64Max 1)
  have hEntryL : SourceEntryPre srcL (env2 u64Max 1) := by
    cases tier with
    | proven => exact False.elim (hTier rfl)
    | fuzz => intro idx f hNth; nomatch hNth
    | sorryStub => intro idx f hNth; nomatch hNth
  have hNoUbT :
      ¬ evalTreeSourceBlock (u64CheckedAddTreeSrcAt tier) (env2 u64Max 1)
        .faultUB :=
    fun h => by nomatch h
  have hNoUbL : ¬ evalSourceBlockUnit srcL (env2 u64Max 1) .faultUB :=
    fun h => by nomatch h
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hChk : gateCheckBounded (unifiedBlockGate maxStepsPerNode)
        (.tree (u64CheckedAddTreeSrcAt tier),
          .tree u64UncheckedAddTreeOpt, w) with
    | false => rfl
    | true =>
      have hRef := unifiedBlockGate_cut_sound maxStepsPerNode _ _ _
        (Anneal.Framework.StepWp.BoolCertCut.seal _ _ hChk)
      exact False.elim ((hRef (env2 u64Max 1) hEntryT hNoUbT).1 rfl)
  · cases hChk : gateCheckBounded (unifiedBlockGate maxStepsPerNode)
        (.tree (u64CheckedAddTreeSrcAt tier),
          .list u64UncheckedAddOpt, w) with
    | false => rfl
    | true =>
      have hRef := unifiedBlockGate_cut_sound maxStepsPerNode _ _ _
        (Anneal.Framework.StepWp.BoolCertCut.seal _ _ hChk)
      exact False.elim ((hRef (env2 u64Max 1) hEntryT hNoUbT).1 rfl)
  · cases hChk : gateCheckBounded (treeOrListBlockGate maxStepsPerNode)
        (srcL, .list u64UncheckedAddOpt, w) with
    | false => rfl
    | true =>
      have hRef := treeOrListBlockGate_cut_sound maxStepsPerNode _ _ _
        (Anneal.Framework.StepWp.BoolCertCut.seal _ _ hChk)
      exact False.elim ((hRef (env2 u64Max 1) hEntryL hNoUbL).1 rfl)
  · cases hChk : gateCheckBounded (treeOrListBlockGate maxStepsPerNode)
        (srcL, .list u64WrappingAddOpt, w) with
    | false => rfl
    | true =>
      have hRef := treeOrListBlockGate_cut_sound maxStepsPerNode _ _ _
        (Anneal.Framework.StepWp.BoolCertCut.seal _ _ hChk)
      have hSub :=
        (hRef (env2 u64Max 1) hEntryL hNoUbL).2 (.returned 0 ()) rfl
      nomatch hSub

/-- Concrete non-vacuous coverage canary exercising every Section 1-3 bridge
law (`treeBlockOptWithFallback_*`, `treeBlockOptGate_rejects_*`, streaming
validity/prefix/id-completeness, `treeSourceBlockBeq_refl_listToTree`,
`treeBaselineIdentity_commutes_listToTree`, `treeOrListBlockGate_agrees`,
`unifiedBlockGate_agrees`, portfolio soundness, `treeThenListPortfolio_*`,
representation-independence of unified MIR classes, and
`treeBlockOptGate_evalGate_preserves_mirRefines`) on inhabited blocks. -/
theorem canary_bridge_laws_coverage :
    let bigW : BinSeq (Nat × TreeStep) :=
      .branch
        (.branch (.single (0, .refl 0)) (.single (1, .refl 0)))
        (.branch (.single (2, .refl 0))
          (.branch (.single (3, .refl 0)) (.single (4, .refl 0))))
    SemRefinesUnder (TreeSourceEntryPre u64CheckedAddTreeSrc)
      (evalTreeSourceBlock u64CheckedAddTreeSrc)
      (evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound
        (treeBlockOptWithFallback (E := Unit) 2 u64CheckedAddTreeSrc
          [.candidate u64UncheckedAddTreeOpt
            u64CheckedAddTreeToUncheckedSteps])) ∧
    treeBlockOptWithFallback (E := Unit) 2 u64CheckedAddTreeSrc
      [.trapped] = treeBaselineIdentityPass.run u64CheckedAddTreeSrc ∧
    treeBlockOptWithFallback (E := Unit) 2 u64CheckedAddTreeSrc
      [.candidate u64UncheckedAddTreeOpt u64CheckedAddTreeToUncheckedSteps] =
        u64UncheckedAddTreeOpt ∧
    evalGate (E := Unit) (treeBlockOptGate 1) u64CheckedAddTreeSrc
      (.candidate u64UncheckedAddTreeOpt bigW) =
        .error (.witnessOversized 5 4) ∧
    evalGate (E := Unit) (treeBlockOptGate 2) u64CheckedAddTreeSrc
      (.candidate u64UncheckedAddTreeOpt (.single (0, .refl 2))) =
        .error .rejectedByChecker ∧
    (∀ xy, xy ∈ (foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate 2)
      (transformTableProducer (E := Unit) canaryTreeEntryOf ()) ()
      [u64CheckedAddTreeSrc]).1 →
      SemRefinesUnder (TreeSourceEntryPre xy.1)
        (evalTreeSourceBlock xy.1)
        (evalTreeCompiledBlock xy.1.srcBound xy.2)) ∧
    (∃ rest : List TreeSourceBlockUnit,
      [u64CheckedAddTreeSrc] =
        ((foldStreamPrefix (AccInv := fun _ => True)
          (ValidChunk := fun p =>
            SemRefinesUnder (TreeSourceEntryPre p.1)
              (evalTreeSourceBlock p.1)
              (evalTreeCompiledBlock p.1.srcBound p.2))
          (treeBlockOptChunkGate 2)
          (transformTableProducer (E := Unit) canaryTreeEntryOf ()) ()
          [u64CheckedAddTreeSrc]).1.map Prod.fst) ++ rest) ∧
    (∀ xy, xy ∈ (foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre (canaryBlockOf p.1))
          (evalTreeSourceBlock (canaryBlockOf p.1))
          (evalTreeCompiledBlock (canaryBlockOf p.1).srcBound p.2))
      (treeBlockOptIdChunkGate 2 canaryBlockOf)
      (transformTableProducer (E := Unit) canaryEntryOf ()) () [0, 1]).1 →
      SemRefinesUnder (TreeSourceEntryPre (canaryBlockOf xy.1))
        (evalTreeSourceBlock (canaryBlockOf xy.1))
        (evalTreeCompiledBlock (canaryBlockOf xy.1).srcBound xy.2)) ∧
    foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre (canaryBlockOf p.1))
          (evalTreeSourceBlock (canaryBlockOf p.1))
          (evalTreeCompiledBlock (canaryBlockOf p.1).srcBound p.2))
      (treeBlockOptIdChunkGate 2 canaryBlockOf)
      (transformTableProducer (E := Unit) canaryEntryOf ()) () [0, 1] =
        ([(0, u64UncheckedAddTreeOpt), (1, u64UncheckedSubTreeOpt)], none) ∧
    treeSourceBlockBeq (listToTreeSourceBlock u64CheckedAddSrc3)
      (listToTreeSourceBlock u64CheckedAddSrc3) = true ∧
    evalTreeCompiledBlock u64CheckedAddSrc3.arena.length
      (treeBaselineIdentityPass.run (listToTreeSourceBlock u64CheckedAddSrc3))
      (env2 1 2) (.returned 3 ()) =
      evalCompiledBlockUnit (baselineIdentityPass.run u64CheckedAddSrc3)
        (env2 1 2) (.returned 3 ()) ∧
    (evalGate (E := Unit) (treeOrListBlockGate 2) u64CheckedAddSrc3
      (.candidate (.list u64UncheckedAddOpt)
        (.tree u64CheckedAddTreeToUncheckedSteps)) =
      mapGateResult (fun _ => UnifiedCompiledBlock.list u64UncheckedAddOpt)
        (evalGate (E := Unit) (treeBlockOptGate 2)
          (listToTreeSourceBlock u64CheckedAddSrc3)
          (.candidate (listToTreeCompiledBlock u64UncheckedAddOpt)
            u64CheckedAddTreeToUncheckedSteps)) ∧
     evalGate (E := Unit) (treeOrListBlockGate 2) u64CheckedAddSrc3
      (.candidate (.tree u64UncheckedAddTreeOpt)
        (.list u64CheckedAddToUncheckedSteps)) = .error .rejectedByChecker) ∧
    SemRefinesUnder (SourceEntryPre u64CheckedAddSrc3)
      (evalSourceBlockUnit u64CheckedAddSrc3)
      (evalUnifiedCompiledBlock u64CheckedAddSrc3.arena.length
        (treeOrListBlockPortfolio (E := Unit) 2 u64CheckedAddSrc3 [])) ∧
    SemRefinesUnder (SourceEntryPre u64CheckedAddSrc3)
      (evalSourceBlockUnit u64CheckedAddSrc3)
      (evalUnifiedCompiledBlock u64CheckedAddSrc3.arena.length
        (treeThenListPortfolio (E := Unit) 2 u64CheckedAddSrc3 [] [])) ∧
    treeThenListPortfolio (E := Unit) 2 u64CheckedAddSrc3
      [.candidate u64UncheckedAddTreeOpt u64CheckedAddTreeToUncheckedSteps]
      [] = .tree u64UncheckedAddTreeOpt ∧
    evalGate (E := Unit) (unifiedBlockGate 2) (.tree u64CheckedAddTreeSrc)
      (.candidate (.tree u64UncheckedAddTreeOpt)
        (.list u64CheckedAddToUncheckedSteps)) = .error .rejectedByChecker ∧
    SemRefinesUnder (UnifiedSourceEntryPre (.tree u64CheckedAddTreeSrc))
      (evalUnifiedSourceBlock (.tree u64CheckedAddTreeSrc))
      (evalUnifiedCompiledBlock (unifiedSrcBound (.tree u64CheckedAddTreeSrc))
        (unifiedBlockPortfolio (E := Unit) 2 (.tree u64CheckedAddTreeSrc)
          [])) ∧
    evalUnifiedSourceMirExactClass (.tree (listToTreeSourceBlock
        u64CheckedAddSrc3)) (env2 1 2) =
      evalUnifiedSourceMirExactClass (.list u64CheckedAddSrc3) (env2 1 2) ∧
    evalUnifiedSourceMirClass (.tree (listToTreeSourceBlock
        u64CheckedAddSrc3)) (env2 1 2) =
      evalUnifiedSourceMirClass (.list u64CheckedAddSrc3) (env2 1 2) ∧
    (MirOutcomeRefines
      (evalTreeBlockMirClass u64CheckedAddTreeSrc.guards
        u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
        u64CheckedAddTreeSrc.srcRetId (env2 1 2))
      (evalTreeBlockMirClass u64UncheckedAddTreeOpt.guardsOut
        u64UncheckedAddTreeOpt.arenaOut u64CheckedAddTreeSrc.srcBound
        u64UncheckedAddTreeOpt.retId (env2 1 2)) ∧
     MirExactOutcomeRefines
      (evalTreeBlockMirExactClass u64CheckedAddTreeSrc.guards
        u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
        u64CheckedAddTreeSrc.srcRetId (env2 1 2))
      (evalTreeBlockMirExactClass u64UncheckedAddTreeOpt.guardsOut
        u64UncheckedAddTreeOpt.arenaOut u64CheckedAddTreeSrc.srcBound
        u64UncheckedAddTreeOpt.retId (env2 1 2))) ∧
    u64UncheckedAddTreeOpt.arenaOut = dagListToTrie u64CheckedAddArena ∧
    u64CheckedAddTreeSrc = listToTreeSourceBlock u64CheckedAddSrc3 := by
  have hPref := treeBlockOptStream_emitted_prefix 2
    (transformTableProducer (E := Unit) canaryTreeEntryOf ())
    [u64CheckedAddTreeSrc]
  have ⟨rest, hRest, _, _⟩ := hPref
  have hEntry12 : TreeSourceEntryPre u64CheckedAddTreeSrc (env2 1 2) :=
    (treeSourceEntryPre_u64CheckedAdd_iff 1 2 (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)).2 (Nat.le_of_ble_eq_true rfl)
  exact
    ⟨treeBlockOptWithFallback_sound 2 u64CheckedAddTreeSrc _,
     treeBlockOptWithFallback_fallback_of_all_rejected 2 u64CheckedAddTreeSrc
       [.trapped] (fun r hMem y hEv => by
         cases hMem with
         | head => cases hEv
         | tail _ h => nomatch h),
     treeBlockOptWithFallback_head_accepted 2 u64CheckedAddTreeSrc
       u64UncheckedAddTreeOpt u64CheckedAddTreeToUncheckedSteps [] rfl,
     treeBlockOptGate_rejects_oversized 1 u64CheckedAddTreeSrc
       u64UncheckedAddTreeOpt _ (Nat.le_of_ble_eq_true rfl),
     treeBlockOptGate_rejects_forged 2 u64CheckedAddTreeSrc
       u64UncheckedAddTreeOpt (.single (0, .refl 2))
       (Nat.le_of_ble_eq_true rfl) rfl,
     treeBlockOptStream_all_emitted_valid 2
       (transformTableProducer (E := Unit) canaryTreeEntryOf ())
       [u64CheckedAddTreeSrc],
     ⟨rest, hRest⟩,
     treeBlockOptIdStream_all_emitted_valid 2 canaryBlockOf
       (transformTableProducer (E := Unit) canaryEntryOf ()) [0, 1],
     treeBlockOptIdStream_complete_exact 2 canaryBlockOf canaryEntryOf
       (fun i => match i with | 0 => u64UncheckedAddTreeOpt
                              | _ => u64UncheckedSubTreeOpt) () [0, 1]
       (fun i hi => by
         cases hi with
         | head => exact ⟨_, rfl, rfl⟩
         | tail _ h =>
           cases h with
           | head => exact ⟨_, rfl, rfl⟩
           | tail _ h' => nomatch h'),
     treeSourceBlockBeq_refl_listToTree u64CheckedAddSrc3,
     (treeBaselineIdentity_commutes_listToTree u64CheckedAddSrc3 rfl
       (Nat.le_of_ble_eq_true rfl) (env2 1 2) (.returned 3 ())).2,
     ⟨(treeOrListBlockGate_agrees (E := Unit) 2 u64CheckedAddSrc3).2.2.1 rfl
        (Nat.le_of_ble_eq_true rfl) u64UncheckedAddOpt
        u64CheckedAddTreeToUncheckedSteps rfl (Nat.le_of_ble_eq_true rfl),
      (treeOrListBlockGate_agrees (E := Unit) 2 u64CheckedAddSrc3).2.2.2
        u64UncheckedAddTreeOpt u64CheckedAddToUncheckedSteps
        (Nat.le_of_ble_eq_true rfl)⟩,
     treeOrListBlockPortfolio_sound 2 u64CheckedAddSrc3 [],
     treeThenListPortfolio_sound 2 u64CheckedAddSrc3 [] [],
     treeThenListPortfolio_primary_accepted 2 u64CheckedAddSrc3
       [.candidate u64UncheckedAddTreeOpt u64CheckedAddTreeToUncheckedSteps]
       [] u64UncheckedAddTreeOpt rfl (Nat.le_of_ble_eq_true rfl) rfl,
     (unifiedBlockGate_agrees (E := Unit) 2).2.2.2 u64CheckedAddTreeSrc
       (.tree u64UncheckedAddTreeOpt) u64CheckedAddToUncheckedSteps
       (Nat.le_of_ble_eq_true rfl),
     unifiedBlockPortfolio_sound 2 (.tree u64CheckedAddTreeSrc) [],
     evalUnifiedSourceMirExactClass_listToTree u64CheckedAddSrc3 rfl
       (Nat.le_of_ble_eq_true rfl) (env2 1 2),
     evalUnifiedSourceMirClass_listToTree u64CheckedAddSrc3 rfl
       (Nat.le_of_ble_eq_true rfl) (env2 1 2),
     treeBlockOptGate_evalGate_preserves_mirRefines (E := Unit) 2
       u64CheckedAddTreeSrc
       (.candidate u64UncheckedAddTreeOpt u64CheckedAddTreeToUncheckedSteps)
       u64UncheckedAddTreeOpt rfl (env2 1 2) hEntry12,
     u64TreeOptArena_eq_dagListToTrie.1,
     u64CheckedAddTreeSrc_eq_listToTree⟩

end Anneal.Backend.TreeCertBridgeV2026
