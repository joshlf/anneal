-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Anneal.Backend.TreeCert.Data
import Anneal.Backend.TreeCert
import Anneal.Backend.TreeCert.Canaries
import Anneal.Backend.TreeCertBridgeV2026
import Anneal.Framework.AssuranceConservation
import Anneal.Framework.AssuranceConservation.Canaries
import Anneal.Codec.Utf.Canaries
import Anneal.RepAlgebra.MemoryBridgeV2026
import Anneal.RepAlgebra.Canaries

/-!
# `TreeCert`, Assurance-Conservation, and Codec / Memory Integration Suite

Exercises the four converged `V2026_06_01` subsystems together with explicit
regression statements (zero `type_of%` re-exports) and compile-time axiom /
`._unsafe_rec` enforcement:

1. **`Anneal.Backend.TreeCert` + `TreeCertBridgeV2026`:** `262`-node /
   `515`-step `rfl` scaling canary (direct, sound at every environment, routed
   through `unifiedBlockGate` with both MIR outcome refinements, and streamed
   via `treeBlockOptChunkGate`), refutations `neg1`..`neg6` with positive
   controls, prefix-guard isolation, and the exact witness-cap boundary,
   `treeBlockOptWithFallback`, cross-backend `treeOrListBlockGate` /
   `unifiedBlockGate` (including MIR / `ITree.toPartial` transport), all four
   two-gate `farkasMirGate` / `natCutIdxGate` + `treeBlockOptGate` capstones
   (unchecked + wrapping + unrestricted `any_env` add/sub + asymmetric
   `subNuw -> subWrap` `.ub ⊑ .ret` transport) down to `runMirCall` and
   `ITree.toPartial`, and unproven-tier / undischarged-guard / panic-strategy
   counterexamples.
2. **`Anneal.Framework.AssuranceConservation` + `TreeCert`:** explicit
   regression assertions for Suites 1-6 of `AssuranceConservation.Canaries`
   (including `.forwardSim` termination disclosures, 2-hop `SimProvenance`
   conservation + `.subsetHyper` rejection, `NonVacuousEntry`, and
   `StubRealizable`), plus a genuine cross-subsystem bridge lifting
   `treeBlockOptGate 2` into an `InPlaceCertGate`
   (`InPlaceCertGate.ofCertifiedGate`, injective `encodeCall`) whose `.sound`
   invokes `(treeBlockOptGate 2).sound` directly to certify concrete block
   evaluations against pure source semantics (zero bypass of the gate in
   `closed_over_calls`). `rfl`-computed `dischargeFromPortfolios` upgrades the
   pinned solo ledger to `.coreVerified`; conversely `.coreVerified` forces
   `treeCertGate`, exact recorded calls, and a bounded `treeBlockOptGate 2`
   certificate + `SemRefinesUnder` for every job; at EVERY admissible
   environment the canonical certificate discharges symbolically to
   `.coreVerified` (with two-sided `TreeJobQueryPre` necessity) while any wrong
   output anywhere in an arbitrary multi-call batch stays blocked across every
   portfolio list; `noRing0PinnedGate`, `.callerGate`, oversized witnesses,
   forged certificates, tainted / boundary-gap ledgers, and tampering along all
   four `ofCertifiedGate` axes (`opId`, `coneSha256`, `encodeCall`, and
   `CertifiedGate`), paired with inhabited non-vacuity witnesses, never reach
   `.coreVerified`.
3. **`Anneal.Codec.Utf.Canaries` + `Anneal.RepAlgebra.MemoryBridgeV2026`:**
   explicit UTF-8 / UTF-16 / Stage-1 `char` and `RepAlgebra` oracle regression
   suites, plus cross-subsystem theorems on real `V2026ByteMem` buffers:
   connecting `DstSplitAtValid` on a `str`/`[u8]` slice spec directly to
   `strSplitAtChecked` and separated `mkFieldSubLensV2026` halves (framing
   `"€"` across every 1-byte left write, framing `"A"` across every 3-byte
   right write, rejoining valid UTF-8 on the full buffer, and contrasting
   provenance-bearing UTF-8 `str` acceptance with Stage-1 no-forge `char`
   rejection), demonstrating padded `DstSplitAt` aliasing corrupting `"€"` in a
   `Packet<[u8]>` tail when `.mut` validity fails, use-after-free, and both
   Stage-1 `char` decoders fed directly from `readV2026Bytes`.
4. **In-file axiom gate (`run_cmd`):** self-tested detectors (matching exact
   error diagnostics) plus full-module and transitive audit; see Section 4.
-/

namespace Anneal.Mir.TreeCertAssuranceAndCodecBridgeTests

/-! ## 1. `TreeCert` + `TreeCertBridgeV2026` -/

section TreeCertSection

open Anneal.InitLemmas Anneal.PTree Anneal.Hybrid Anneal.Backend
open Anneal.Backend.TreeCert.Canaries Anneal.Backend.TreeCertBridgeV2026
open Anneal.FarkasMirCert Anneal.Mir.OverflowTrapRefinement Anneal.AiPcc
open Anneal.HybridCertBridgesV2026 Trusted.Refinement Trusted.ITree
open Trusted.Rustc.V2026_06_01.MirAst Trusted.Rustc.V2026_06_01.MirSemantics

theorem test_treeCert_scale262_515_rfl :
    idxTrieGet scale262Arena 261 = some { op := .addWrap, args := [260, 4] } ∧
    idxTrieGet scale262Arena 262 = none ∧
    binSeqSize scale515Steps = 515 ∧
    verifyTreeDagGoal scale262Arena .leaf scale515Steps 261 0 .refines = true ∧
    verifyTreeDagGoal scale262Arena .leaf scale515Steps 261 0 .eqExact = false ∧
    verifyTreeDagGoal scale262Arena .leaf scale515Steps 261 1 .refines =
      false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `262`-node / `515`-step certificate is sound at every environment,
routes through `unifiedBlockGate 2` to yield `SemRefinesUnder` plus BOTH MIR
outcome refinements on an inhabited entry precondition, and completes cleanly
through `treeBlockOptChunkGate 2` (`foldStreamPrefix`). -/
theorem test_treeCert_scale262_515_sound_and_unified :
    (∀ env : Nat → Nat,
      RefinesProp (evalTreeNode env scale262Arena 261)
        (evalTreeNode env scale262Arena 0)) ∧
    gateCheckBounded (unifiedBlockGate 2)
      (.tree scale262TreeSrc, .tree scale262TreeOpt,
        .tree scale515Steps) = true ∧
    gateCheckBounded (unifiedBlockGate 2)
      (.tree scale262TreeSrc, .tree scale262TreeOpt,
        .tree (.branch scale515Steps (.single (515, .refl 0)))) = false ∧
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
    (∃ env : Nat → Nat, TreeSourceEntryPre scale262TreeSrc env) ∧
    foldStreamPrefix (AccInv := fun _ => True)
      (ValidChunk := fun p =>
        SemRefinesUnder (TreeSourceEntryPre p.1)
          (evalTreeSourceBlock p.1)
          (evalTreeCompiledBlock p.1.srcBound p.2))
      (treeBlockOptChunkGate 2)
      (transformTableProducer (E := Unit)
        (fun _ => some (scale262TreeOpt, scale515Steps)) ()) ()
      [scale262TreeSrc] =
      ([(scale262TreeSrc, scale262TreeOpt)], none) :=
  ⟨scale262_515_sound, rfl, rfl,
   canary_scale262_515_unifiedBlockGate.2.1,
   canary_scale262_515_unifiedBlockGate.2.2.1,
   canary_scale262_515_unifiedBlockGate.2.2.2,
   canary_scale262_stream_complete_exact⟩

/-- Refutations `neg1`..`neg3` re-checked by the kernel, each paired with a
positive control on the same arena showing the rejection is not vacuous. -/
theorem test_treeCert_neg1_to_neg3_with_controls :
    verifyTreeDagGoal refutationArena .leaf
      (.branch
        (.single (0, .dirRule (.landZero 0 1) 4 1))
        (.single (1, .symm 0)))
      1 4 .refines = false ∧
    verifyTreeDagGoal refutationArena .leaf
      (.single (0, .dirRule (.landZero 0 1) 4 1)) 4 1 .refines = true ∧
    verifyTreeDagGoal refutationArena .leaf
      (.single (0, .dirRule (.landZero 0 1) 4 1)) 4 1 .eqExact = false ∧
    verifyTreeDagGoal refutationArena .leaf
      (.branch
        (.single (0, .dirRule (.landZero 0 1) 4 1))
        (.single (1, .congUn 7 8 0)))
      7 8 .refines = false ∧
    verifyTreeDagGoal refutationArena .leaf
      (.branch
        (.single (0, .biRule (.mul4ToShl2 0 2 3) 5 6))
        (.single (1, .congUn 9 10 0)))
      9 10 .eqExact = true ∧
    verifyTreeDagGoal refutationArena .leaf
      (.branch (.single (0, .refl 11)) (.single (1, .congUn 11 11 0)))
      11 11 .eqExact = false ∧
    verifyTreeDagGoal refutationArena .leaf
      (.single (0, .refl 10)) 10 10 .eqExact = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Refutations `neg4`..`neg6` through `evalGate (treeBlockOptGate 2)`:
isolated `checkRange16` prefix guard (every other conjunct passes), unproven
`.fuzz`/`.sorryStub` facts, and the exact witness cap boundary (`18` steps
reach the checker, `19` are oversized). -/
theorem test_treeCert_neg4_to_neg6_gate_rejections :
    let tampered : TreeCompiledBlockUnit :=
      { guardsOut := []
        arenaOut :=
          idxTrieSet paddingSrc.arena 7 { op := .lit 0, args := [] }
        retId := 7 }
    let tamperedSteps : BinSeq (Nat × TreeStep) := .single (0, .refl 7)
    let ctxList := extractProvenFacts paddingSrc.candidates
    evalGate (E := Unit) (treeBlockOptGate 2) paddingSrc
      (.candidate paddingOpt paddingSteps) = .ok paddingOpt ∧
    (guardListBeq tampered.guardsOut [] &&
     Nat.blt paddingSrc.srcRetId paddingSrc.srcBound &&
     checkAllCtxFactsBounded paddingSrc.srcBound ctxList &&
     checkGuardsDischarged paddingSrc.guards ctxList &&
     verifyTreeDagGoal tampered.arenaOut (buildCtxTrie ctxList)
       tamperedSteps paddingSrc.srcRetId tampered.retId .refines) = true ∧
    evalGate (E := Unit) (treeBlockOptGate 2) paddingSrc
      (.candidate tampered tamperedSteps) = .error .rejectedByChecker ∧
    evalGate (E := Unit) (treeBlockOptGate 2)
      { paddingSrc with
        candidates :=
          [ { tier := .fuzz, fact := .subNoUnderflow 1 2 },
            { tier := .sorryStub, fact := .subNoUnderflow 1 2 } ] }
      (.candidate paddingOpt paddingSteps) = .error .rejectedByChecker ∧
    evalGate (E := Unit) (treeBlockOptGate 2) paddingSrc
      (.candidate paddingOpt
        (buildSeqRangeFuel (fun i => (i, TreeStep.refl 0)) 6 0 18)) =
      .error .rejectedByChecker ∧
    evalGate (E := Unit) (treeBlockOptGate 2) paddingSrc
      (.candidate paddingOpt
        (buildSeqRangeFuel (fun i => (i, TreeStep.refl 0)) 6 0 19)) =
      .error (.witnessOversized 19 18) ∧
    evalGate (E := Unit) (treeBlockOptGate 2) paddingSrc
      (.candidate { paddingOpt with retId := 9 } paddingSteps) =
      .error .rejectedByChecker ∧
    evalGate (E := Unit) (treeBlockOptGate 2) paddingSrc .trapped =
      .error .producerTrapped :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `treeBlockOptWithFallback` on `paddingSrc`: the first accepted candidate
wins past a trap, an oversized bomb, and a wrong-`retId` forgery; with every
producer rejected the total optimizer returns the identity block, and its
output is sound for ANY producer list. -/
theorem test_treeCert_withFallback_padding :
    treeBlockOptWithFallback (E := Unit) 2 paddingSrc
      [.trapped,
       .candidate paddingOpt
         (buildSeqRangeFuel (fun i => (i, TreeStep.refl 0)) 6 0 19),
       .candidate { paddingOpt with retId := 9 } paddingSteps,
       .candidate paddingOpt paddingSteps] = paddingOpt ∧
    treeBlockOptWithFallback (E := Unit) 2 paddingSrc
      [.trapped, .prodErr (),
       .candidate { paddingOpt with retId := 9 } paddingSteps] =
      treeBaselineIdentityPass.run paddingSrc ∧
    (treeBaselineIdentityPass.run paddingSrc).guardsOut =
      [.subNoUnderflow 1 2] ∧
    (∀ rs : List (RawOutcome Unit TreeCompiledBlockUnit
        (BinSeq (Nat × TreeStep))),
      SemRefinesUnder (TreeSourceEntryPre paddingSrc)
        (evalTreeSourceBlock paddingSrc)
        (evalTreeCompiledBlock paddingSrc.srcBound
          (treeBlockOptWithFallback 2 paddingSrc rs))) :=
  ⟨rfl, rfl, rfl, fun rs => treeBlockOptWithFallback_sound 2 paddingSrc rs⟩

/-- Cross-backend `treeOrListBlockGate` / `unifiedBlockGate` and
`unifiedBlockPortfolio`: a `BinSeq` witness certifies a LINEAR output that
`blockOptGate` can never certify; native `.tree` `paddingSrc` and `scale262`
pass `unifiedBlockGate` / `unifiedBlockPortfolio`, while `.list` witnesses for
`.tree` outputs and unproven `.fuzz` sources are rejected. -/
theorem test_treeCert_cross_backend_gates :
    gateCheckBounded (treeOrListBlockGate 2)
      (u64CheckedAddSrc3, .list u64UncheckedAddOpt,
        .tree u64CheckedAddTreeToUncheckedSteps) = true ∧
    (∀ steps : List DagStep,
      (blockOptGate 2).check u64CheckedAddSrc3 u64UncheckedAddOpt steps =
        false) ∧
    gateCheckBounded (unifiedBlockGate 2)
      (.tree paddingSrc, .tree paddingOpt, .tree paddingSteps) = true ∧
    gateCheckBounded (unifiedBlockGate 2)
      (.tree paddingSrc, .tree paddingOpt, .list []) = false ∧
    gateCheckBounded (unifiedBlockGate 2)
      (.tree (u64CheckedAddTreeSrcAt .fuzz), .tree u64UncheckedAddTreeOpt,
        .tree u64CheckedAddTreeToUncheckedSteps) = false ∧
    unifiedBlockPortfolio (E := Unit) 2 (.tree scale262TreeSrc)
      [.trapped, .candidate (.tree scale262TreeOpt) (.tree scale515Steps)] =
      .tree scale262TreeOpt ∧
    SemRefinesUnder (SourceEntryPre u64CheckedAddSrc3)
      (evalSourceBlockUnit u64CheckedAddSrc3)
      (evalCompiledBlockUnit u64UncheckedAddOpt) ∧
    u64CheckedAddTreeSrc = listToTreeSourceBlock u64CheckedAddSrc3 :=
  ⟨rfl, neg_blockOptGate_cannot_synthesize 2, rfl, rfl, rfl, rfl,
   canary_treeOrListBlockGate_cross_backend.2.2.2.2.2.2,
   u64CheckedAddTreeSrc_eq_listToTree⟩

/-- All four two-gate `V2026_06_01` capstones (`farkasMirGate` /
`natCutIdxGate` + `treeBlockOptGate`, both unchecked and wrapping targets),
unrestricted `any_env` add/sub transport, asymmetric `subNuw -> subWrap`
`.ub ⊑ .ret` transport (converse fails at `(0, 1)`), and cross-backend
`treeOrListBlockGate` MIR / `ITree.toPartial` transport down to real
`runMirCall`. -/
theorem test_treeCert_two_gate_v2026_capstones :
    evalScalarBinOp .addUnchecked
        ⟨42, uintBytes .u64⟩ ⟨100, uintBytes .u64⟩ [] canonInitMemory false =
      .ok (.scalar ⟨142, uintBytes .u64⟩) [] canonInitMemory ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 42 100)))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .add) 2
          (uintArgs2 .u64 42 100))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 42 100)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 42 100)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
        (uintArgs2 .u64 42 100)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .add)
        (uintArgs2 .u64 42 100)).toPartial ∧
    evalScalarBinOp .subUnchecked
        ⟨20, uintBytes .u64⟩ ⟨8, uintBytes .u64⟩ [] canonInitMemory false =
      .ok (.scalar ⟨12, uintBytes .u64⟩) [] canonInitMemory ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 20 8)))
      (classifyMirExecStateExact
        (runMirCall (mkUncheckedArithBody .u64 .sub) 2
          (uintArgs2 .u64 20 8))) ∧
    (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 20 8)).toPartial ≤
      (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 20 8)).toPartial ∧
    (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
        (uintArgs2 .u64 20 8)).toPartial ≤
      (mirCallTree (mkUncheckedArithBody .u64 .sub)
        (uintArgs2 .u64 20 8)).toPartial ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
          (uintArgs2 .u64 42 100)))
      (classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .add) 2
          (uintArgs2 .u64 42 100))) ∧
    MirExactOutcomeEquiv
      (classifyMirExecStateExact
        (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
          (uintArgs2 .u64 20 8)))
      (classifyMirExecStateExact
        (runMirCall (mkWrappingArithBody .u64 .sub) 2
          (uintArgs2 .u64 20 8))) ∧
    (∀ env : Nat → Nat, TreeSourceEntryPre u64CheckedAddTreeSrc env →
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .terminate) 6
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .add) 2
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))) ∧
    (∀ env : Nat → Nat, TreeSourceEntryPre u64CheckedSubTreeSrc env →
      MirExactOutcomeEquiv
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .sub .terminate) 6
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .sub) 2
            (uintArgs2 .u64 (word64 (env 0)) (word64 (env 1)))))) ∧
    (∀ a b : Nat,
      a < modPow2 (uintWidth .u64) → b < modPow2 (uintWidth .u64) →
      MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .sub) 2 (uintArgs2 .u64 a b)))
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .sub) 2
            (uintArgs2 .u64 a b))) ∧
      (mirCallTree (mkWrappingArithBody .u64 .sub)
          (uintArgs2 .u64 a b)).toPartial ≤
        (mirCallTree (mkUncheckedArithBody .u64 .sub)
          (uintArgs2 .u64 a b)).toPartial) ∧
    ¬ MirExactOutcomeRefines
        (classifyMirExecStateExact
          (runMirCall (mkWrappingArithBody .u64 .sub) 2 (uintArgs2 .u64 0 1)))
        (classifyMirExecStateExact
          (runMirCall (mkUncheckedArithBody .u64 .sub) 2
            (uintArgs2 .u64 0 1))) ∧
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
          (uintArgs2 .u64 a b)).toPartial) := by
  have hAddF := canary_v2026_u64_add_farkas_and_treeBlockOpt 42 100 []
    canonInitMemory (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have hAddN := canary_v2026_u64_add_natCutIdx_and_treeBlockOpt 42 100 []
    canonInitMemory (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have hSubF := canary_v2026_u64_sub_farkas_and_treeBlockOpt 20 8 []
    canonInitMemory (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have hSubN := canary_v2026_u64_sub_natCutIdx_and_treeBlockOpt 20 8 []
    canonInitMemory (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have hWrapAdd :=
    (canary_v2026_wrapping_and_any_env_capstones 42 100 [] canonInitMemory).1
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have hWrapSub :=
    (canary_v2026_wrapping_and_any_env_capstones 20 8 [] canonInitMemory).2.1
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have hAnyAdd :=
    (canary_v2026_wrapping_and_any_env_capstones 42 100 []
      canonInitMemory).2.2.1
  have hAnySub :=
    (canary_v2026_wrapping_and_any_env_capstones 20 8 []
      canonInitMemory).2.2.2.1
  have hAsym0 :=
    canary_v2026_u64_subNuw_to_subWrap_tree_asymmetric 0 1
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  exact ⟨hAddF.1, hAddF.2.2.2.2.1, hAddF.2.2.2.2.2.1, hAddN.2.2.2.2.2,
    hSubF.1, hSubF.2.2.2.2.1, hSubF.2.2.2.2.2.1, hSubN.2.2.2.2.2.2,
    hWrapAdd.1, hWrapSub.1,
    fun env hE => (hAnyAdd env hE).1,
    fun env hE => (hAnySub env hE).1,
    fun a b ha hb =>
      let hAs := canary_v2026_u64_subNuw_to_subWrap_tree_asymmetric a b ha hb
      ⟨hAs.1, hAs.2.2.1⟩,
    hAsym0.2.2.2,
    canary_cross_backend_mirRefines.2.1⟩

/-- Negative counterexamples: unproven (`.fuzz`/`.sorryStub`) facts never
certify add or sub guard elision through `treeBlockOptGate` or
`unifiedBlockGate` for ANY witness; undischarged guard elision at `(u64Max, 1)`
and `(0, 1)` breaks `SemRefines` and `ITree.toPartial`; and `-C panic=abort`
strictly separates from `-C panic=unwind`. -/
theorem test_treeCert_unproven_and_undischarged_negatives :
    (∀ (steps : BinSeq (Nat × TreeStep)),
      gateCheckBounded (treeBlockOptGate 2)
        (u64CheckedAddTreeSrcAt .fuzz, u64UncheckedAddTreeOpt, steps) =
        false) ∧
    (∀ (steps : BinSeq (Nat × TreeStep)),
      gateCheckBounded (treeBlockOptGate 2)
        (u64CheckedAddTreeSrcAt .sorryStub, u64WrappingAddTreeOpt, steps) =
        false) ∧
    (∀ (steps : BinSeq (Nat × TreeStep)),
      gateCheckBounded (treeBlockOptGate 2)
        (u64CheckedSubTreeSrcAt .fuzz, u64UncheckedSubTreeOpt, steps) =
        false) ∧
    (∀ (w : TreeOrListWitness),
      gateCheckBounded (unifiedBlockGate 2)
        (.tree (u64CheckedAddTreeSrcAt .fuzz), .list u64UncheckedAddOpt, w) =
        false) ∧
    ¬ SemRefines (evalTreeSourceBlock u64CheckedAddTreeSrc)
        (evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound
          u64WrappingAddTreeOpt) ∧
    ¬ SemRefines (evalTreeSourceBlock u64CheckedAddTreeSrc)
        (evalTreeCompiledBlock u64CheckedAddTreeSrc.srcBound
          u64UncheckedAddTreeOpt) ∧
    ¬ ((mirCallTree (mkUncheckedArithBody .u64 .add)
          (uintArgs2 .u64 u64Max 1)).toPartial ≤
        (mirCallTree (mkCheckedArithBody .u64 .add .terminate)
          (uintArgs2 .u64 u64Max 1)).toPartial) ∧
    ¬ SemRefines (evalTreeSourceBlock u64CheckedSubTreeSrc)
        (evalTreeCompiledBlock u64CheckedSubTreeSrc.srcBound
          u64UncheckedSubTreeOpt) ∧
    ¬ ((mirCallTree (mkUncheckedArithBody .u64 .sub)
          (uintArgs2 .u64 0 1)).toPartial ≤
        (mirCallTree (mkCheckedArithBody .u64 .sub .terminate)
          (uintArgs2 .u64 0 1)).toPartial) ∧
    ¬ MirExactOutcomeRefines
        (evalTreeBlockMirExactClass u64CheckedAddTreeSrc.guards
          u64CheckedAddTreeSrc.arena u64CheckedAddTreeSrc.srcBound
          u64CheckedAddTreeSrc.srcRetId (env2 u64Max 1))
        (classifyMirExecStateExact
          (runMirCall (mkCheckedArithBody .u64 .add .continue_) 6
            (uintArgs2 .u64 u64Max 1))) := by
  have hFuzz : (TrustTier.fuzz) ≠ .proven := fun h => TrustTier.noConfusion h
  have hStub : (TrustTier.sorryStub) ≠ .proven :=
    fun h => TrustTier.noConfusion h
  have hNegA := neg_tree_u64_add_undischarged_guard_elision_unsound
  have hNegS := neg_tree_u64_sub_undischarged_guard_elision_unsound
  exact ⟨fun steps => (neg_tree_u64_add_unproven_never_certified .fuzz hFuzz 2
      steps).2,
    fun steps => (neg_tree_u64_add_unproven_never_certified .sorryStub hStub
      2 steps).1,
    fun steps => (neg_tree_u64_sub_unproven_never_certified .fuzz hFuzz 2
      steps).2,
    fun w => (neg_unifiedBlockGate_unproven_never_certified .fuzz hFuzz 2
      w).2.1,
    hNegA.2.2.2.1, hNegA.2.2.2.2.1, hNegA.2.2.2.2.2.2.2.2.2.2.2.2,
    hNegS.2.2.2.2.1, hNegS.2.2.2.2.2.2.2.2.2.2.2.2,
    neg_tree_aborted_strategy_separation.2.1⟩

end TreeCertSection

/-! ## 2. `AssuranceConservation` + `TreeCert` Gate Integration -/

section AssuranceSection

open Anneal.InitLemmas Anneal.PTree Anneal.Hybrid Anneal.Backend
open Anneal.Backend.TreeCert.Canaries Anneal.Backend.TreeCertBridgeV2026
open Anneal.Framework.StepWp Anneal.Framework.AssuranceConservation
open Anneal.Framework.AssuranceConservation.Canaries

/-! ### 2a. Explicit Regression Suites for `AssuranceConservation` Suites 1-6 -/

/-- Suite 1: stuck, unadmitted, and external callees vacuously satisfy
`ModelTotal`, yet `AdmittedTotalBody` rejects every one of them. -/
theorem test_assurance_suite1_vacuous_callees :
    let mAdmittedStuck :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" true true false
    let mUnadmProg :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" false true false
    let mUnadmBody :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" true false false
    let mExternal :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" true true true
    EnvelopeTheorem
      (mkEnvelope mAdmittedStuck () [stuckImpossibleEntry] [] []
        [.forallSafety, .termination] [.unbridgedSemantics "stuck_c"]) ∧
    ModelTotal mUnadmProg ∧
    ModelTotal mUnadmBody ∧
    ModelTotal mExternal ∧
    ¬ AdmittedTotalBody mAdmittedStuck () 0 () ∧
    ¬ AdmittedTotalBody mUnadmProg () 0 () ∧
    ¬ AdmittedTotalBody mUnadmBody () 0 () ∧
    ¬ AdmittedTotalBody mExternal () 0 () :=
  canary_admittedTotalBody_rejects_all_vacuous_callees

/-- Suite 2: empty reference oracles are rejected universally,
`noPinnedBoundaryRef` forces `.unbridged`, guest gaps survive,
`noRing0PinnedBoundary` blocks `.coreVerified`, a root-pinned `.biFaultEquiv`
boundary preserves bridged grades to `.coreVerified`, `.forwardSim` termination
requires explicit disclosures, and abort-remapping cannot forge literal
termination. -/
theorem test_assurance_suite2_boundary :
    let tr := trapToOptionTransform Nat "wasm_trap"
    let wUnbridged :=
      withUnbridgedBoundary (trapToOptionTransform Nat "mir_profile_v2")
        unbridgedGuestModel
    let guestLedger : AssuranceLedger :=
      { effectiveGaps := [.unverifiedDownstream "llvm_codegen"]
        effectivePlugins := [] }
    let wFwdGuest := withUnbridgedBoundary tr forwardSimGuestModel
    let totalOptEntry : VerifiedEntry Unit Nat (Option Nat) Nat :=
      { identity := "guest_fn", sig := (),
        contract :=
          { behaviorPre := fun q => q = 0
            effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let baseGaps : List DisclosedGap :=
      [.unbridgedSemantics wFwdGuest.profileId,
       .unbridgedSemantics "wasm_trap",
       .unverifiedDownstream "wasm_trap",
       .unverifiedDownstream "llvm_codegen"]
    let fullTermGaps : List DisclosedGap :=
      .unbridgedSemantics "mir_fwd_guest" ::
        .configuredReferenceScope "lean_miri_fwd" :: baseGaps
    let hBi := faithfulTag_hostRef_biEquiv
    let pinnedBoundaryLedger :=
      withAttributedBoundaryLedger
        (fun r => r = hostOptionRefOracle)
        bridgedGuestModel faithfulTagTransform
        (.biFaultEquiv hostOptionRefOracle)
        ⟨rfl, str_nonEmpty_of_beq_false rfl, hBi⟩
        (isPinnedTransform := fun t => t = faithfulTagTransform)
        (.ring0Pinned rfl) rfl guestLedger (fun _ h => h)
    (∀ (MAny : ExecutionModel Unit Unit Unit Nat Nat Nat)
       (trAny : BoundaryTransform Nat (Option Nat)) (oid : String),
      ¬ BoundaryForwardSimBridge MAny trAny
          { oracleId := oid
            produces := fun _ _ _ => False
            diverges := fun _ _ => False
            faultsUB := fun _ _ => False }) ∧
    (∀ (trAny : BoundaryTransform Nat (Option Nat))
       (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
       (hValid :
         BoundaryBridgeValid noPinnedBoundaryRef bridgedGuestModel trAny kind),
      kind = .unbridged ∧
      (withAttributedBoundary noPinnedBoundaryRef trAny bridgedGuestModel kind
        hValid).oracleGrade =
        .unbridged (boundaryProfileId "mir_v1" trAny.adapterId)) ∧
    wUnbridged.profileId ≠ "mir_profile_v2" ∧
    (∀ gaps,
      EnvelopeCommonValid wUnbridged () [.forallSafety] gaps →
      .unbridgedSemantics "mir_profile_v2" ∈ gaps ∧
      .unverifiedDownstream "llvm_codegen" ∈ gaps) ∧
    (∀ (prov : BoundaryProvenance noRing0PinnedBoundary tr)
       (hProv : BoundaryProvenanceValid prov),
      classifyAssurance
        (withAttributedBoundaryLedger noPinnedBoundaryRef bridgedGuestModel tr
          .unbridged True.intro prov hProv guestLedger (fun _ h => h)) ≠
          .coreVerified) ∧
    classifyAssurance pinnedBoundaryLedger = .coreVerified ∧
    ¬ EnvelopeTheorem
        (mkEnvelope wFwdGuest () [totalOptEntry] [] []
          [.forallSafety, .termination]
          (.configuredReferenceScope "lean_miri_fwd" :: baseGaps)) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope wFwdGuest () [totalOptEntry] [] []
          [.forallSafety, .termination]
          (.unbridgedSemantics "mir_fwd_guest" :: baseGaps)) ∧
    EnvelopeTheorem
      (mkEnvelope wFwdGuest () [totalOptEntry] [] []
        [.forallSafety, .termination] fullTermGaps) ∧
    (∀ (trAny : BoundaryTransform Nat (Option Nat)),
      ¬ ((trAny.liftEffects
            { terminates := true, noUnwind := false, noAbort := false }
          ).terminates = true ∧
         (trAny.liftEffects
            { terminates := true, noUnwind := false, noAbort := false }
          ).noAbort = true)) := by
  have hB := canary_boundary_forbids_laundering_and_retains_guest_gaps
  have hV := canary_verified_sim_boundary_preserves_bridged_grades
  have hT := canary_forwardSim_boundary_termination_disclosures
  have hL := canary_liftEffects_abort_remapping
  exact ⟨hB.1, hB.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2,
    hV.2.2.2.2.2.2.2.2.2.2,
    hT.1, hT.2.1, hT.2.2.2.2.1,
    hL.2.2.2.2.2.2.2.2⟩

/-- Suite 3: 2-hop cross-language `SimProvenance` conservation (unpinned
`.callerAdapter` vs root-pinned `.ring0Pinned` erasing both
`.assumedExternalCallee` entries to `.coreVerified`), uninhabited
`.ring0Pinned` under `noRing0PinnedSim`, `existsWitness` caller rejection,
degenerate constant-return adapter blocking, and universal 2-hop
`.subsetHyper` rejection. -/
theorem test_assurance_suite3_simProvenance :
    let m0 := mkCallerWithStubModel "mir_v2" "layout::add_scaled_metadata"
      "c_checked_mul_add"
    let m1 := mkCallerWithStubModel "cpp_c11" "c_checked_mul_add"
      "asm_mul_add_u64"
    let m2 := mkLeafModel "elf_x86" "asm_mul_add_u64"
    let e0 : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "layout::add_scaled_metadata", sig := (),
        contract := addScaledFnContract }
    let s01 : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledFnContract }
    let e1 : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledFnContract }
    let s12 : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "asm_mul_add_u64", sig := (),
        contract := addScaledFnContract }
    let e2 : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "asm_mul_add_u64", sig := (),
        contract := addScaledFnContract }
    let L0 : AssuranceLedger :=
      { effectiveGaps :=
          [.unbridgedSemantics "mir_v2",
           .assumedExternalCallee "c_checked_mul_add"]
        effectivePlugins := [] }
    let L1 : AssuranceLedger :=
      { effectiveGaps :=
          [.unbridgedSemantics "cpp_c11",
           .assumedExternalCallee "asm_mul_add_u64"]
        effectivePlugins := [] }
    let L2 : AssuranceLedger :=
      { effectiveGaps := [.unbridgedSemantics "elf_x86"]
        effectivePlugins := [] }
    let sim12 := mkIdSimConv "sysv_asm_abi"
    let sim01 := mkIdSimConv "c_abi"
    let hAd01 :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim) (sim := sim01)
          (.callerAdapter "c_abi" "sha256:c_abi_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let hAd12 :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim) (sim := sim12)
          (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let L01Unp :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (.callerAdapter "c_abi" "sha256:c_abi_01") hAd01 L0 L1
    let L12Unp :=
      withAttributedSimAdapter "asm_mul_add_u64" sim12
        (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") hAd12 L1 L2
    let L012Unp :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (.callerAdapter "c_abi" "sha256:c_abi_01") hAd01 L0 L12Unp
    let L01Pin :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (isPinnedSim := fun s => s = sim01) (.ring0Pinned rfl) rfl L0 L1
    let L12Pin :=
      withAttributedSimAdapter "asm_mul_add_u64" sim12
        (isPinnedSim := fun s => s = sim12) (.ring0Pinned rfl) rfl L1 L2
    let L012Pin :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (isPinnedSim := fun s => s = sim01) (.ring0Pinned rfl) rfl L0 L12Pin
    let mBi0 : ExecutionModel Unit Bool Unit (Nat × Nat × Nat) Nat Unit :=
      { mkCallerWithStubModel "mir_bi" "layout::add_scaled_metadata"
          "c_checked_mul_add" with
        oracleGrade := .biFaultEquiv "lean_miri_v1" }
    let mFwd1 : ExecutionModel Unit Bool Unit (Nat × Nat × Nat) Nat Unit :=
      { mkCallerWithStubModel "cpp_fwd" "c_checked_mul_add"
          "asm_mul_add_u64" with
        oracleGrade := .forwardSim "c_oracle" }
    let e0S : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "layout::add_scaled_metadata", sig := (),
        contract := addScaledSafetyContract }
    let s01S : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledSafetyContract }
    let e1S : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledSafetyContract }
    let s12S : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "asm_mul_add_u64", sig := (),
        contract := addScaledSafetyContract }
    let e2S : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "asm_mul_add_u64", sig := (),
        contract := addScaledSafetyContract }
    let LA : AssuranceLedger :=
      { effectiveGaps := [.assumedExternalCallee "c_checked_mul_add"]
        effectivePlugins := [] }
    let simFwd01 :
        SimConv Unit (Nat × Nat × Nat) Nat Unit
                Unit (Nat × Nat × Nat) Nat Unit Unit :=
      { mkIdSimConv "c_abi_fwd" with grade := .forwardSim "c_oracle" }
    (∀ (prov : SimProvenance noRing0PinnedSim sim01),
      ¬ ∃ h, prov = .ring0Pinned h) ∧
    AttributedTwoHopLinkTheorem noRing0PinnedSim noRing0PinnedSim
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      m1 () [e1] [s12] [] [.forallSafety, .termination] L1
      m2 () [e2] [] [] [.forallSafety, .termination] L2
      sim01 (.callerAdapter "c_abi" "sha256:c_abi_01") s01 e1
      sim12 (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") s12 e2
      L01Unp L12Unp L012Unp ∧
    classifyAssurance L012Unp = .verifiedWithExtensions ∧
    AttributedTwoHopLinkTheorem (fun s => s = sim01) (fun s => s = sim12)
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      m1 () [e1] [s12] [] [.forallSafety, .termination] L1
      m2 () [e2] [] [] [.forallSafety, .termination] L2
      sim01 (.ring0Pinned rfl) s01 e1
      sim12 (.ring0Pinned rfl) s12 e2
      L01Pin L12Pin L012Pin ∧
    classifyAssurance L012Pin = .coreVerified ∧
    ¬ (.assumedExternalCallee "c_checked_mul_add" ∈ L012Pin.effectiveGaps) ∧
    ¬ (.assumedExternalCallee "asm_mul_add_u64" ∈ L012Pin.effectiveGaps) ∧
    (∀ (isPin :
          SimConv Unit (Nat × Nat × Nat) Nat Unit
                  Unit (Nat × Nat × Nat) Nat Unit Unit → Prop)
       (prov : SimProvenance isPin (mkIdSimConv "c_abi"))
       (LA' LB' outL : AssuranceLedger),
      ¬ AttributedSimLinkTheorem isPin
          (mkLeafModel "mir_v1" "caller") () [] [] []
            [.forallSafety, .existsWitness] LA'
          (mkLeafModel "elf_x86" "leaf") () [] [] [] [.forallSafety] LB'
          (mkIdSimConv "c_abi") prov
          { identity := "leaf", sig := (), contract := addScaledFnContract }
          { identity := "leaf", sig := (), contract := addScaledFnContract }
          outL) ∧
    (∀ (prov : SimProvenance noRing0PinnedSim degenConstReturnSim)
       (outL : AssuranceLedger),
      AttributedSimLinkTheorem noRing0PinnedSim
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        (mkConstZeroLeafModel "trivial_c" "c_checked_mul_add") ()
        [{ identity := "c_checked_mul_add", sig := (),
           contract := constZeroContract }]
        [] [] [.forallSafety, .termination]
        { effectiveGaps := [.unbridgedSemantics "trivial_c"]
          effectivePlugins := [] }
        degenConstReturnSim prov s01
        { identity := "c_checked_mul_add", sig := (),
          contract := constZeroContract }
        outL →
      classifyAssurance outL ≠ .coreVerified) ∧
    (∀ (isPinAB isPinBC :
          SimConv Unit (Nat × Nat × Nat) Nat Unit
                  Unit (Nat × Nat × Nat) Nat Unit Unit → Prop)
       (shapesB shapesC : List ClaimShape)
       (ledgerB ledgerC : AssuranceLedger)
       (provAB : SimProvenance isPinAB simFwd01)
       (provBC : SimProvenance isPinBC sim12)
       (ledgerABRaw ledgerBC outLedger : AssuranceLedger),
      ¬ AttributedTwoHopLinkTheorem isPinAB isPinBC
          mBi0 () [e0S] [s01S] [] [.forallSafety, .subsetHyper] LA
          mFwd1 () [e1S] [s12S] [] shapesB ledgerB
          m2 () [e2S] [] [] shapesC ledgerC
          simFwd01 provAB s01S e1S
          sim12 provBC s12S e2S
          ledgerABRaw ledgerBC outLedger) := by
  have h2Hop := canary_multi_hop_conservation_and_provenance
  have hDeg := canary_degen_constReturn_simAdapter_and_twoHop_subsetHyper
  exact ⟨fun _ ⟨h, _⟩ => False.elim h,
    h2Hop.2.1, h2Hop.2.2.1, h2Hop.2.2.2.2.1,
    h2Hop.2.2.2.2.2.2.2.1, h2Hop.2.2.2.2.2.2.2.2.1,
    h2Hop.2.2.2.2.2.2.2.2.2.1,
    canary_safetyOnly_abort_and_existsWitness_rejected.2,
    fun prov outL hL => (hDeg.2.2.1 prov outL hL).2,
    hDeg.2.2.2.2.2.2⟩

/-- Suites 4-5: call-site-bound `InPlaceCertGate` and `dischargeFromPortfolios`
on `zerocopy`'s `layout::add_scaled_metadata` gate (positive `.coreVerified`
upgrade, negative `noRing0PinnedGate`, permuted-encoder, and tampered-gate
anti-laundering). -/
theorem test_assurance_suite4_5_inPlaceCertGate :
    classifyAssurance
      (zcAddScaledSoloOb.dischargeFromPortfolios
        [zcAddScaledPort1, zcAddScaledPort2]) = .coreVerified ∧
    (∀ (Goal' : Prop)
       (obPerm : GateObligation isPinnedZcGate zcPermutedBadGate Goal')
       (wits : List Nat),
      (∀ p, p ∈ obPerm.preLedger.effectivePlugins →
        p ∈ (obPerm.discharge wits).effectivePlugins) ∧
      classifyAssurance (obPerm.discharge wits) ≠ .coreVerified) ∧
    (∀ (Goal' : Prop)
       (obZero : GateObligation isPinnedZcGate zcZeroSizeGate Goal')
       (wits : List Nat),
      (∀ p, p ∈ obZero.preLedger.effectivePlugins →
        p ∈ (obZero.discharge wits).effectivePlugins) ∧
      classifyAssurance (obZero.discharge wits) ≠ .coreVerified) ∧
    (∀ (Goal' : Prop)
       (obUnpin : GateObligation noRing0PinnedGate zcAddScaledGate Goal')
       (ports : List (List (RawOutcome Unit Nat Nat))),
      (∀ p, p ∈ obUnpin.preLedger.effectivePlugins →
        p ∈ (obUnpin.dischargeFromPortfolios ports).effectivePlugins) ∧
      classifyAssurance (obUnpin.dischargeFromPortfolios ports) ≠
        .coreVerified) := by
  have hSoloDelta :=
    dischargeFromPortfolios_conserves_delta zcAddScaledSoloOb []
      [zcAddScaledPort1, zcAddScaledPort2] [1, 1] rfl rfl
  have hZeroNe : zcZeroSizeCertifiedGate ≠ zcAddScaledGate.toCertifiedGate :=
    certifiedGate_ne_of_wSize_ne (w := 1) (fun h => Nat.noConfusion h)
  exact ⟨(hSoloDelta.2.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩,
    fun _ obPerm wits =>
      inPlaceCertGate_crossGate_preserves_other_pinned_assumption
        zcAddScaledGate zcPermutedBadGate_ne_zcAddScaledGate obPerm wits,
    fun _ obZero wits =>
      ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
        zcAddScaledGate.opId zcAddScaledGate.coneSha256 encodeAddScaledCall
        (fun _ _ h => encodeAddScaledCall_inj h) zcZeroSizeCertifiedGate
        (Or.inr (Or.inr (Or.inr hZeroNe))) obZero wits,
    fun _ ob ports =>
      dischargeFromPortfolios_unpinned_blocks_coreVerified ob ports⟩

/-- Suite 6: envelope spine refutation (`.biFaultEquiv` vs `.forwardSim`),
legacy `.rawLegacySpec`, `NonVacuousEntry` & `.waivedInhabitation`,
`BodySatisfiesStub` & `StubRealizable`, and `NoDupStrings` duplicate and
empty-identity rejections. -/
theorem test_assurance_suite6_envelope_spine :
    let gaps : List DisclosedGap := [.unverifiedDownstream "llvm_codegen"]
    let legacyGaps : List DisclosedGap :=
      [.rawLegacySpec, .unverifiedDownstream "llvm_codegen"]
    let waivedGaps : List DisclosedGap :=
      [.waivedInhabitation "guest_fn", .unverifiedDownstream "llvm_codegen"]
    let stubGaps : List DisclosedGap :=
      [.assumedExternalCallee "guest_fn",
       .unverifiedDownstream "llvm_codegen"]
    let vacuousEntry : VerifiedEntry Unit Nat Nat Nat :=
      { identity         := "guest_fn"
        sig              := ()
        contract         :=
          { behaviorPre := fun _ => False
            effects     :=
              { terminates := false, noUnwind := false, noAbort := false } }
        requireInhabited := true }
    let waivedEntry : VerifiedEntry Unit Nat Nat Nat :=
      { vacuousEntry with requireInhabited := false }
    let realizableStub : AssumedStub Unit Nat Nat Nat :=
      { identity := "guest_fn"
        sig      := ()
        contract :=
          { effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let unrealizableStub : AssumedStub Unit Nat Nat Nat :=
      { identity := "guest_fn"
        sig      := ()
        contract :=
          { postReturn := fun _ _ _ => False
            effects    :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    EnvelopeTheorem
      (mkEnvelope faultingGuestModel () [] [] [guestRefutation]
        [.existsWitness] gaps) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope faultingForwardSimGuestModel () [] [] [guestRefutation]
            [.existsWitness] gapsAny)) ∧
    EnvelopeTheorem
      (mkLegacyEnvelope bridgedGuestModel () (fun _ _ => True) (fun _ => True)
        [.forallSafety] legacyGaps) ∧
    ¬ EnvelopeTheorem
        (mkLegacyEnvelope bridgedGuestModel () (fun _ _ => True)
          (fun _ => True) [.forallSafety] gaps) ∧
    EnvelopeTheorem
      (mkEnvelope faultingGuestModel () [guestWeakEntry] [] []
        [.forallSafety, .existsWitness] gaps) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope faultingGuestModel () [guestWeakEntry] [] [guestRefutation]
          [.forallSafety, .existsWitness] gaps) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope bridgedGuestModel () [vacuousEntry] [] []
            [.forallSafety] gapsAny)) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope bridgedGuestModel () [waivedEntry] [] []
          [.forallSafety] gaps) ∧
    EnvelopeTheorem
      (mkEnvelope bridgedGuestModel () [waivedEntry] [] []
        [.forallSafety] waivedGaps) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope bridgedGuestModel () [] [realizableStub] []
            [.forallSafety] gapsAny)) ∧
    EnvelopeTheorem
      (mkEnvelope externalFaultingGuestModel () [] [realizableStub] []
        [.forallSafety] stubGaps) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope externalFaultingGuestModel () [] [realizableStub] []
          [.forallSafety] gaps) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope externalFaultingGuestModel () [] [unrealizableStub] []
            [.forallSafety] gapsAny)) ∧
    EnvelopeTheorem
      (mkEnvelope bridgedGuestModel () [guestWeakEntry] [] []
        [.forallSafety] gaps) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope emptyIdGuestModel ()
            [{ guestWeakEntry with identity := "" }] [] []
            [.forallSafety] gapsAny)) := by
  have hRef := canary_envelope_spine_refutation_and_legacy
  have hDup := canary_envelope_spine_nodup_positive_control
  have hNonVac := canary_envelope_spine_nonvacuous_stub_and_empty_id
  exact ⟨hRef.1, hRef.2.1, hRef.2.2.2.2.1, hRef.2.2.2.2.2.1,
    hDup.1, hDup.2,
    hNonVac.1, hNonVac.2.1, hNonVac.2.2.1,
    hNonVac.2.2.2.1, hNonVac.2.2.2.2.1, hNonVac.2.2.2.2.2.1,
    hNonVac.2.2.2.2.2.2.1,
    canary_envelope_spine_empty_id_positive_control,
    hNonVac.2.2.2.2.2.2.2⟩

/-! ### 2b. Genuine Cross-Subsystem Bridge: `treeBlockOptGate 2` as an
`InPlaceCertGate`

Each call `((job, x0, x1), y)` records a `TreeCert` optimization query over a
tabled `zerocopy`-derived source block `treeJobSrc job` at concrete 2-variable
environment `treeJobEnv x0 x1`, claiming output value `y : Nat`. The external
semantics `treeJobSrcEval` is PURE source-block evaluation (never mentioning
any optimized block or witness).

An untrusted optimizer supplies a witness `(out, steps)` consisting of BOTH a
candidate `TreeCompiledBlockUnit` and its `BinSeq (Nat × TreeStep)` proof.
`treeJobCertifiedGate.check` runs the real `(treeBlockOptGate 2).check` AND
evaluates `out` at `treeJobEnv x0 x1` to verify `y`; `treeJobCertifiedGate`'s
`.sound` invokes `(treeBlockOptGate 2).sound` directly to transport `out`'s
value back to `treeJobSrcEval` via `SemRefinesUnder`. `treeCertSoloOb`'s
`closed_over_calls` uses `AllCallsSound` directly with zero bypasses to
pre-proved canaries. -/

/-- Source blocks of the batch: the `zerocopy`-derived `TreeCert.Canaries`
models. -/
def treeJobSrc : Nat → TreeSourceBlockUnit
  | 0 => paddingSrc
  | 1 => splitAtRightBaseSrc
  | _ => splitAtRightLenSrc

/-- Concrete 2-variable environment for a `TreeCert` job query. -/
def treeJobEnv (x0 x1 : Nat) : Nat → Nat
  | 0 => x0
  | _ => x1

/-- Admissibility precondition: entry facts hold, source guards pass, and the
source block evaluates without poison. -/
def TreeJobQueryPre (q : Nat × Nat × Nat) : Prop :=
  let src := treeJobSrc q.1
  let env := treeJobEnv q.2.1 q.2.2
  TreeSourceEntryPre src env ∧
  evalGuards (valsOfPrefix env src.arena src.srcBound) src.guards = some true ∧
  ∃ v : Nat, evalTreeNode env src.arena src.srcRetId = .val v

/-- Pure source-block evaluation semantics (independent of any compiled block
or certificate). -/
def treeJobSrcEval (q : Nat × Nat × Nat) : Nat :=
  let src := treeJobSrc q.1
  let env := treeJobEnv q.2.1 q.2.2
  match evalTreeNode env src.arena src.srcRetId with
  | .val v => v
  | .poison => 0

/-- Semantic refinement of a candidate compiled block against `treeJobSrc job`.
-/
def TreeJobBlockRefines (job : Nat) (out : TreeCompiledBlockUnit) : Prop :=
  SemRefinesUnder (TreeSourceEntryPre (treeJobSrc job))
    (evalTreeSourceBlock (treeJobSrc job))
    (evalTreeCompiledBlock (treeJobSrc job).srcBound out)

/-- Genuine `CertifiedGate` family wrapping `treeBlockOptGate k`: its checker
runs `(treeBlockOptGate k).check` plus compiled-block evaluation, and its
`.sound` invokes `(treeBlockOptGate k).sound` directly to prove
`y = treeJobSrcEval q`. Only the witness cap depends on `k`. -/
def treeJobCertifiedGateAt (k : Nat) :
    CertifiedGate (Nat × Nat × Nat) Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))
      TreeJobQueryPre (extSemSpec treeJobSrcEval) where
  maxWitness := fun q => (treeBlockOptGate k).maxWitness (treeJobSrc q.1)
  wSize      := fun w => (treeBlockOptGate k).wSize w.2
  check      := fun q y w =>
    (treeBlockOptGate k).check (treeJobSrc q.1) w.1 w.2 &&
      match evalTreeNode (treeJobEnv q.2.1 q.2.2) w.1.arenaOut w.1.retId with
      | .val vo => Nat.beq y vo
      | .poison => false
  sound      := by
    intro q y w hPre hBnd hChk
    have hTreeChk := bool_and_left hChk
    have hEvalChk := bool_and_right hChk
    have hRef :=
      (treeBlockOptGate k).sound (treeJobSrc q.1) w.1 w.2 True.intro hBnd
        hTreeChk
    have hGuardsOut : w.1.guardsOut = [] :=
      eq_of_guardListBeq w.1.guardsOut []
        (bool_and_left (bool_and_left (bool_and_left
          (bool_and_left (bool_and_left hTreeChk)))))
    rcases hPre with ⟨hEntry, hGuard, vs, hSrcVal⟩
    have hNoUbSrc :
        ¬ evalTreeSourceBlock (treeJobSrc q.1) (treeJobEnv q.2.1 q.2.2)
            .faultUB := by
      intro hUb
      dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards] at hUb
      rw [hGuard, hSrcVal] at hUb
      cases hUb
    have hStep := hRef (treeJobEnv q.2.1 q.2.2) hEntry hNoUbSrc
    cases hOutVal :
        evalTreeNode (treeJobEnv q.2.1 q.2.2) w.1.arenaOut w.1.retId with
    | poison =>
      rw [hOutVal] at hEvalChk
      cases hEvalChk
    | val vo =>
      rw [hOutVal] at hEvalChk
      have hOutRet :
          evalTreeCompiledBlock (treeJobSrc q.1).srcBound w.1
            (treeJobEnv q.2.1 q.2.2) (.returned vo ()) := by
        dsimp only [evalTreeCompiledBlock, evalTreeBlockWithGuards]
        rw [hGuardsOut]
        dsimp only [evalGuards, List.foldr]
        rw [hOutVal]
      have hSrcRet := hStep.2 (.returned vo ()) hOutRet
      dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards] at hSrcRet
      rw [hGuard, hSrcVal] at hSrcRet
      injection hSrcRet with hVoVs
      dsimp only [extSemSpec, treeJobSrcEval]
      rw [hSrcVal]
      exact (nat_eq_of_beq hEvalChk).trans hVoVs

/-- The pinned instance: `treeBlockOptGate 2`'s exact witness cap. -/
def treeJobCertifiedGate :
    CertifiedGate (Nat × Nat × Nat) Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))
      TreeJobQueryPre (extSemSpec treeJobSrcEval) :=
  treeJobCertifiedGateAt 2

/-- Every bounded acceptance by `treeJobCertifiedGate` implies a real bounded
acceptance by `treeBlockOptGate 2`, `SemRefinesUnder` of the compiled block,
and exact value agreement on `w.1`. -/
theorem treeJobCertifiedGate_bounded_sound {q : Nat × Nat × Nat} {y : Nat}
    {w : TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)}
    (h : gateCheckBounded treeJobCertifiedGate (q, y, w) = true) :
    gateCheckBounded (treeBlockOptGate 2) (treeJobSrc q.1, w.1, w.2) = true ∧
    TreeJobBlockRefines q.1 w.1 ∧
    evalTreeNode (treeJobEnv q.2.1 q.2.2) w.1.arenaOut w.1.retId = .val y := by
  have hB := bool_and_left h
  have hC := bool_and_right h
  have hT := bool_and_left hC
  have hE := bool_and_right hC
  have hTree :
      gateCheckBounded (treeBlockOptGate 2) (treeJobSrc q.1, w.1, w.2) =
        true := by
    change (Nat.ble (binSeqSize w.2) (2 * ((treeJobSrc q.1).srcBound + 1)) &&
      (treeBlockOptGate 2).check (treeJobSrc q.1) w.1 w.2) = true
    have hB' :
        Nat.ble (binSeqSize w.2) (2 * ((treeJobSrc q.1).srcBound + 1)) =
          true := hB
    rw [hB', hT]
    rfl
  have hRef : TreeJobBlockRefines q.1 w.1 :=
    certGateCut_sound (treeBlockOptGate 2) True.intro
      (BoolCertCut.seal _ _ hTree)
  cases hOutVal :
      evalTreeNode (treeJobEnv q.2.1 q.2.2) w.1.arenaOut w.1.retId with
  | poison => rw [hOutVal] at hE; cases hE
  | val vo =>
    rw [hOutVal] at hE
    dsimp only at hE
    rw [nat_eq_of_beq hE]
    exact ⟨hTree, hRef, rfl⟩

/-- Length-framed, collision-free call encoder for `((job, x0, x1), y)`. -/
def encodeTreeJobCall (c : (Nat × Nat × Nat) × Nat) : String :=
  pairTagStr
    (pairTagStr (natTagStr c.1.1)
      (pairTagStr (natTagStr c.1.2.1) (natTagStr c.1.2.2)))
    (natTagStr c.2)

theorem encodeTreeJobCall_inj {c1 c2 : (Nat × Nat × Nat) × Nat}
    (h : encodeTreeJobCall c1 = encodeTreeJobCall c2) : c1 = c2 := by
  rcases c1 with ⟨⟨j1, a1, b1⟩, y1⟩
  rcases c2 with ⟨⟨j2, a2, b2⟩, y2⟩
  have ⟨hQ, hY⟩ := pairTagStr_inj h
  have ⟨hJ, hAB⟩ := pairTagStr_inj hQ
  have ⟨hA, hB⟩ := pairTagStr_inj hAB
  have hJe := natTagStr_inj hJ
  have hAe := natTagStr_inj hA
  have hBe := natTagStr_inj hB
  have hYe := natTagStr_inj hY
  subst hJe; subst hAe; subst hBe; subst hYe
  rfl

/-- Permuted injective encoder swapping output ahead of query (tampering axis
#4 of `ofCertifiedGate`). -/
def encodeTreeJobCallPerm (c : (Nat × Nat × Nat) × Nat) : String :=
  pairTagStr (natTagStr c.2)
    (pairTagStr (natTagStr c.1.1)
      (pairTagStr (natTagStr c.1.2.1) (natTagStr c.1.2.2)))

theorem encodeTreeJobCallPerm_inj {c1 c2 : (Nat × Nat × Nat) × Nat}
    (h : encodeTreeJobCallPerm c1 = encodeTreeJobCallPerm c2) : c1 = c2 := by
  rcases c1 with ⟨⟨j1, a1, b1⟩, y1⟩
  rcases c2 with ⟨⟨j2, a2, b2⟩, y2⟩
  have ⟨hY, hQ⟩ := pairTagStr_inj h
  have ⟨hJ, hAB⟩ := pairTagStr_inj hQ
  have ⟨hA, hB⟩ := pairTagStr_inj hAB
  have hJe := natTagStr_inj hJ
  have hAe := natTagStr_inj hA
  have hBe := natTagStr_inj hB
  have hYe := natTagStr_inj hY
  subst hJe; subst hAe; subst hBe; subst hYe
  rfl

/-- The `TreeCert` evaluation gate as a call-site-bound `InPlaceCertGate`,
built from `treeJobCertifiedGate` via `InPlaceCertGate.ofCertifiedGate`. -/
def treeCertGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))
      TreeJobQueryPre treeJobSrcEval :=
  InPlaceCertGate.ofCertifiedGate "anneal::backend::treeBlockOptGate_2"
    "sha256:treecert_ep2_01" encodeTreeJobCall
    (fun _ _ h => encodeTreeJobCall_inj h) treeJobCertifiedGate

/-- Root pinning predicate pinning strictly `treeCertGate`. -/
def isPinnedTreeCertGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))
      TreeJobQueryPre treeJobSrcEval → Prop :=
  fun cand => cand = treeCertGate

/-- Every batch accepted by `inPlaceGateCheckCalls treeCertGate` certifies,
for EVERY recorded call `((job, x0, x1), y)`, a bounded `treeBlockOptGate 2`
witness `(out, steps)`, `SemRefinesUnder` of `out` against `treeJobSrc job`,
and compiled-block evaluation to `y`. -/
theorem treeCertGate_checkCalls_sound :
    ∀ (calls : List ((Nat × Nat × Nat) × Nat))
      (wits : List (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))),
      inPlaceGateCheckCalls treeCertGate calls wits = true →
      ∀ c, c ∈ calls →
        ∃ (out : TreeCompiledBlockUnit) (steps : BinSeq (Nat × TreeStep)),
          gateCheckBounded (treeBlockOptGate 2)
            (treeJobSrc c.1.1, out, steps) = true ∧
          TreeJobBlockRefines c.1.1 out ∧
          evalTreeNode (treeJobEnv c.1.2.1 c.1.2.2) out.arenaOut out.retId =
            .val c.2 := by
  intro calls
  induction calls with
  | nil => intro _ _ c hMem; nomatch hMem
  | cons call rest ih =>
    intro wits h c hMem
    cases wits with
    | nil => exact Bool.noConfusion h
    | cons w ws =>
      have hU :
          (inPlaceGateBoundedCheck treeCertGate (call.1, call.2, w) &&
            inPlaceGateCheckCalls treeCertGate rest ws) = true := h
      cases hMem with
      | head =>
        have hS := treeJobCertifiedGate_bounded_sound (bool_and_left hU)
        exact ⟨w.1, w.2, hS.1, hS.2.1, hS.2.2⟩
      | tail _ hTl => exact ih ws (bool_and_right hU) c hTl

/-- Recorded 3-job `TreeCert` batch: `padding_needed_for(13, 8) = 3`,
`splitAtRightBase(10, 5) = 30`, and `splitAtRightLen(16, 5) = 11`. -/
def treeJobCalls : List ((Nat × Nat × Nat) × Nat) :=
  [((0, 13, 8), 3), ((1, 10, 5), 30), ((2, 16, 5), 11)]

/-- Admissibility proof for all three recorded `TreeCert` calls. -/
theorem treeJobCallsPre : AllCallsPre TreeJobQueryPre treeJobCalls :=
  ⟨⟨allCtxFactsHold_of_evalConcrete _ _ rfl, rfl, ⟨3, rfl⟩⟩,
   ⟨(fun _ _ h => nomatch h), rfl, ⟨30, rfl⟩⟩,
   ⟨(fun _ _ h => nomatch h), rfl, ⟨11, rfl⟩⟩,
   True.intro⟩

/-- The obligation goal: every recorded `TreeCert` source query evaluates to
its certified optimized result, discharged purely from `AllCallsSound`. -/
def treeJobGoal : Prop :=
  3 = treeJobSrcEval (0, 13, 8) ∧
  30 = treeJobSrcEval (1, 10, 5) ∧
  11 = treeJobSrcEval (2, 16, 5)

/-- Call-bound `.opGate` assumption for the batch. -/
def treeCertBatchAsm : ExtAssumption :=
  treeCertGate.batchAssumption "treecert_batch_01" "goal_treecert_3jobs"
    treeJobCalls

/-- Root-pinned solo obligation on `treeCertGate` whose `closed_over_calls`
uses `AllCallsSound` directly (zero bypass to pre-proved canaries). -/
def treeCertSoloOb :
    GateObligation isPinnedTreeCertGate treeCertGate treeJobGoal where
  prov              := .ring0Pinned rfl
  prov_valid        := rfl
  callBatchId       := "treecert_batch_01"
  goalDigest        := "goal_treecert_3jobs"
  calls             := treeJobCalls
  preLedger         :=
    { taintedRun       := false
      effectiveGaps    := [.selectedUnitScope]
      effectivePlugins := [treeCertBatchAsm] }
  batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
  goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
  calls_nonEmpty    := fun h => Nat.noConfusion (congrArg List.length h)
  has_assumption    := List.Mem.head _
  calls_admissible  := treeJobCallsPre
  closed_over_calls := fun hS => ⟨hS.1, hS.2.1, hS.2.2.1⟩

/-- The same pinned obligation with a residual plugin ahead of the batch
assumption. -/
def treeCertRestOb :
    GateObligation isPinnedTreeCertGate treeCertGate treeJobGoal :=
  { treeCertSoloOb with
    preLedger :=
      { taintedRun       := false
        effectiveGaps    := [.selectedUnitScope]
        effectivePlugins := [residualSimPlugin, treeCertBatchAsm] }
    has_assumption := List.Mem.tail _ (List.Mem.head _) }

/-- A `.callerGate` obligation on the genuine `treeCertGate` with the exact
same solo pre-ledger as `treeCertSoloOb`. -/
def treeCertCallerOb :
    GateObligation isPinnedTreeCertGate treeCertGate treeJobGoal :=
  { treeCertSoloOb with
    prov       := .callerGate treeCertGate.opId "sha256:caller_treecert_01"
    prov_valid := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩ }

/-- A forged `TreeCert` certificate: proves `7 ≡ 7` only. -/
def forgedTreeSteps : BinSeq (Nat × TreeStep) := .single (0, .refl 7)

/-- A `19`-step witness exceeding `treeBlockOptGate 2`'s `18`-step cap on
`paddingSrc`. -/
def bomb19Steps : BinSeq (Nat × TreeStep) :=
  buildSeqRangeFuel (fun i => (i, TreeStep.refl 0)) 6 0 19

/-- Poisoned producer portfolios, one per recorded job: job `0` skips a trap,
producer error, `19`-step oversized bomb, wrong output `4` with valid cert,
forged cert, and wrong-`retId` block before accepting
`(3, (paddingOpt, paddingSteps))`. -/
def treeJobPorts :
    List (List (RawOutcome Unit Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)))) :=
  [ [.trapped, .prodErr (),
     .candidate 3 (paddingOpt, bomb19Steps),
     .candidate 4 (paddingOpt, paddingSteps),
     .candidate 3 (paddingOpt, forgedTreeSteps),
     .candidate 3 ({ paddingOpt with retId := 9 }, paddingSteps),
     .candidate 3 (paddingOpt, paddingSteps)],
    [.candidate 30 (splitAtRightBaseOpt, forgedTreeSteps),
     .candidate 30 (splitAtRightBaseOpt, splitAtRightBaseSteps)],
    [.candidate 11 (splitAtRightLenOpt, splitAtRightLenSteps)] ]

/-- Portfolios whose first job has only rejected/oversized/wrong/forged
candidates. -/
def treeJobPortsBad :
    List (List (RawOutcome Unit Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)))) :=
  [ [.trapped,
     .candidate 3 (paddingOpt, bomb19Steps),
     .candidate 4 (paddingOpt, paddingSteps),
     .candidate 3 (paddingOpt, forgedTreeSteps)],
    [.candidate 30 (splitAtRightBaseOpt, splitAtRightBaseSteps)],
    [.candidate 11 (splitAtRightLenOpt, splitAtRightLenSteps)] ]

/-- Positive integration: the `TreeCert`-certified batch is discharged by
`rfl` through `dischargeFromPortfolios`, proving `treeJobGoal` purely through
`(treeBlockOptGate 2).sound`, erasing only the batch assumption, and upgrading
the pinned solo ledger to `.coreVerified`; a residual plugin blocks it. -/
theorem test_treeCertGate_dischargeFromPortfolios_coreVerified :
    treeCertGate.toCertifiedGate = treeJobCertifiedGate ∧
    firstAcceptedWitnesses treeCertGate treeJobCalls treeJobPorts =
      some [(paddingOpt, paddingSteps),
            (splitAtRightBaseOpt, splitAtRightBaseSteps),
            (splitAtRightLenOpt, splitAtRightLenSteps)] ∧
    AssuredObligation treeJobGoal
      (treeCertSoloOb.dischargeFromPortfolios treeJobPorts) ∧
    (treeCertSoloOb.dischargeFromPortfolios treeJobPorts).effectivePlugins =
      [] ∧
    (treeCertSoloOb.dischargeFromPortfolios treeJobPorts).effectiveGaps =
      [.selectedUnitScope] ∧
    classifyAssurance (treeCertSoloOb.dischargeFromPortfolios treeJobPorts) =
      .coreVerified ∧
    classifyAssurance treeCertSoloOb.preLedger = .verifiedWithExtensions ∧
    (treeCertRestOb.dischargeFromPortfolios treeJobPorts).effectivePlugins =
      [residualSimPlugin] ∧
    classifyAssurance (treeCertRestOb.dischargeFromPortfolios treeJobPorts) ≠
      .coreVerified := by
  have hSome :
      firstAcceptedWitnesses treeCertGate treeCertSoloOb.calls treeJobPorts =
        some [(paddingOpt, paddingSteps),
              (splitAtRightBaseOpt, splitAtRightBaseSteps),
              (splitAtRightLenOpt, splitAtRightLenSteps)] :=
    rfl
  have hDelta :=
    dischargeFromPortfolios_conserves_delta treeCertSoloOb [] treeJobPorts
      _ rfl hSome
  have hNoPre : ¬ (treeCertBatchAsm ∈ [residualSimPlugin]) :=
    not_mem_cons
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
      (fun h => by cases h)
  have hSplit :=
    dischargeFromPortfolios_conserves_split treeCertRestOb
      [residualSimPlugin] [] treeJobPorts _ rfl hNoPre hSome
  have hResBlock :=
    dischargeFromPortfolios_residual_plugin_blocks_coreVerified treeCertRestOb
      treeJobPorts (List.Mem.head _)
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
  exact ⟨rfl, rfl, (hDelta.2.2.2.2 rfl).1, hDelta.2.2.1, hDelta.2.2.2.1,
    (hDelta.2.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩, rfl,
    hSplit.2.2.1, hResBlock.2⟩

/-- Converse (anti-laundering): under root pinning, ANY obligation on ANY
gate whose pre-ledger is the solo batch assumption and that reaches
`.coreVerified` through `dischargeFromPortfolios` forces `g' = treeCertGate`,
exact `treeJobCalls`, and for every recorded call a real bounded
`treeBlockOptGate 2` witness `(out, steps)`, `SemRefinesUnder`, and exact
value agreement with `treeJobSrcEval`. -/
theorem test_treeCertGate_coreVerified_implies_treeBlockOptGate
    (g' : InPlaceCertGate (Nat × Nat × Nat) Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))
      TreeJobQueryPre treeJobSrcEval)
    {Goal' : Prop} (ob' : GateObligation isPinnedTreeCertGate g' Goal')
    (ports : List (List (RawOutcome Unit Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)))))
    (hSolo : ob'.preLedger.effectivePlugins = [treeCertBatchAsm])
    (hCore :
      classifyAssurance (ob'.dischargeFromPortfolios ports) = .coreVerified) :
    g' = treeCertGate ∧ ob'.calls = treeJobCalls ∧
    AllCallsSound treeJobSrcEval treeJobCalls ∧
    ∀ c, c ∈ treeJobCalls →
      ∃ (out : TreeCompiledBlockUnit) (steps : BinSeq (Nat × TreeStep)),
        gateCheckBounded (treeBlockOptGate 2)
          (treeJobSrc c.1.1, out, steps) = true ∧
        TreeJobBlockRefines c.1.1 out ∧
        evalTreeNode (treeJobEnv c.1.2.1 c.1.2.2) out.arenaOut out.retId =
          .val c.2 := by
  have ⟨hG, _, _, hCalls, _, ⟨wits, hW, _⟩, hSound⟩ :=
    dischargeFromPortfolios_pinned_solo_implies_firstAcceptedCallsOk
      treeCertGate "treecert_batch_01" "goal_treecert_3jobs" treeJobCalls ob'
      ports hSolo hCore
  have hChk :=
    (firstAcceptedWitnesses_some_evalGateCallsOk treeCertGate treeJobCalls
      ports wits hW).1
  exact ⟨hG, hCalls, hSound, fun c hMem =>
    treeCertGate_checkCalls_sound treeJobCalls wits hChk c hMem⟩

/-- Canonical untrusted-optimizer witness `(out, steps)` for each job. -/
def treeJobCanonWit : Nat → TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)
  | 0 => (paddingOpt, paddingSteps)
  | 1 => (splitAtRightBaseOpt, splitAtRightBaseSteps)
  | _ => (splitAtRightLenOpt, splitAtRightLenSteps)

/-- Symbolic (every-environment) bridge: for EVERY job and EVERY admissible
environment `(x0, x1)`, not just the three recorded calls, the canonical
`TreeCert` certificate is accepted by `treeJobCertifiedGate` and by
`inPlaceGateCheckCalls treeCertGate` at the optimized block's own value `y`,
and `(treeBlockOptGate 2).sound` forces `y = treeJobSrcEval`. Conversely,
NO witness of any shape certifies any output other than `treeJobSrcEval` at
any admissible environment. -/
theorem test_treeCertGate_every_env_complete_and_exact (j x0 x1 : Nat)
    (hPre : TreeJobQueryPre (j, x0, x1)) :
    (∃ y : Nat,
      evalTreeNode (treeJobEnv x0 x1) (treeJobCanonWit j).1.arenaOut
        (treeJobCanonWit j).1.retId = .val y ∧
      gateCheckBounded treeJobCertifiedGate
        ((j, x0, x1), y, treeJobCanonWit j) = true ∧
      inPlaceGateCheckCalls treeCertGate [((j, x0, x1), y)]
        [treeJobCanonWit j] = true ∧
      y = treeJobSrcEval (j, x0, x1)) ∧
    (∀ (y : Nat) (w : TreeCompiledBlockUnit × BinSeq (Nat × TreeStep)),
      y ≠ treeJobSrcEval (j, x0, x1) →
      gateCheckBounded treeJobCertifiedGate ((j, x0, x1), y, w) = false) := by
  have hTree :
      gateCheckBounded (treeBlockOptGate 2)
        (treeJobSrc j, (treeJobCanonWit j).1, (treeJobCanonWit j).2) =
        true := by
    match j with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have e1 : treeJobSrc (k + 2) = splitAtRightLenSrc := rfl
      have e2 : treeJobCanonWit (k + 2) =
          (splitAtRightLenOpt, splitAtRightLenSteps) := rfl
      rw [e1, e2]
      rfl
  have hVal :
      ∃ v, evalTreeNode (treeJobEnv x0 x1) (treeJobCanonWit j).1.arenaOut
        (treeJobCanonWit j).1.retId = .val v := by
    match j with
    | 0 => exact ⟨_, rfl⟩
    | 1 => exact ⟨_, rfl⟩
    | k + 2 =>
      have e2 : treeJobCanonWit (k + 2) =
          (splitAtRightLenOpt, splitAtRightLenSteps) := rfl
      rw [e2]
      exact ⟨_, rfl⟩
  have ⟨v, hV⟩ := hVal
  have hCheck :
      gateCheckBounded treeJobCertifiedGate
        ((j, x0, x1), v, treeJobCanonWit j) = true := by
    have hB := bool_and_left hTree
    have hT := bool_and_right hTree
    change (Nat.ble (binSeqSize (treeJobCanonWit j).2)
        (2 * ((treeJobSrc j).srcBound + 1)) &&
      ((treeBlockOptGate 2).check (treeJobSrc j) (treeJobCanonWit j).1
          (treeJobCanonWit j).2 &&
        match evalTreeNode (treeJobEnv x0 x1) (treeJobCanonWit j).1.arenaOut
            (treeJobCanonWit j).1.retId with
        | .val vo => Nat.beq v vo
        | .poison => false)) = true
    have hB' : Nat.ble (binSeqSize (treeJobCanonWit j).2)
        (2 * ((treeJobSrc j).srcBound + 1)) = true := hB
    rw [hB', hT, hV]
    exact nat_beq_refl v
  have hCalls :
      inPlaceGateCheckCalls treeCertGate [((j, x0, x1), v)]
        [treeJobCanonWit j] = true := by
    change (gateCheckBounded treeJobCertifiedGate
      ((j, x0, x1), v, treeJobCanonWit j) && true) = true
    rw [hCheck]
    rfl
  have hEq : v = treeJobSrcEval (j, x0, x1) :=
    treeJobCertifiedGate.sound _ _ _ hPre
      (Nat.le_of_ble_eq_true (bool_and_left hCheck)) (bool_and_right hCheck)
  refine ⟨⟨v, hV, hCheck, hCalls, hEq⟩, fun y w hNe => ?_⟩
  cases hC : gateCheckBounded treeJobCertifiedGate ((j, x0, x1), y, w) with
  | false => rfl
  | true =>
    exact absurd
      (treeJobCertifiedGate.sound _ _ _ hPre
        (Nat.le_of_ble_eq_true (bool_and_left hC)) (bool_and_right hC)) hNe

/-- Symbolic `GateObligation` + `dischargeFromPortfolios` and two-sided
`TreeJobQueryPre` necessity:
1. For EVERY admissible `(j, x0, x1)` (not just the three concrete calls), a
   root-pinned solo `GateObligation` on `[((j, x0, x1), y)]` discharges through
   `dischargeFromPortfolios` from a poisoned portfolio to `.coreVerified` with
   `AssuredObligation (y = treeJobSrcEval (j, x0, x1))` and `[]` plugins;
2. `TreeJobQueryPre` rejects both `paddingSrc` at `align = 0` (`(0, 13, 0)`)
   and `splitAtRightLenSrc` at underflow `(2, 5, 16)`; and
3. At underflow `(2, 5, 16)`, `treeJobCertifiedGate` accepts
   `splitAtRightLenOpt`'s wrapped output `u64Mod - 11`, which differs from
   `treeJobSrcEval (2, 5, 16)` (`= 0`), proving `TreeJobQueryPre` is strictly
   necessary in `.sound`. -/
theorem test_treeCertGate_symbolic_discharge_and_pre_necessity :
    (∀ (j x0 x1 : Nat), TreeJobQueryPre (j, x0, x1) →
      ∃ (y : Nat)
        (ob : GateObligation isPinnedTreeCertGate treeCertGate
          (y = treeJobSrcEval (j, x0, x1))),
        let port := [[RawOutcome.trapped (E := Unit),
          .candidate y (treeJobCanonWit j)]]
        AssuredObligation (y = treeJobSrcEval (j, x0, x1))
          (ob.dischargeFromPortfolios port) ∧
        (ob.dischargeFromPortfolios port).effectivePlugins = [] ∧
        classifyAssurance (ob.dischargeFromPortfolios port) =
          .coreVerified) ∧
    ¬ TreeJobQueryPre (0, 13, 0) ∧
    ¬ TreeJobQueryPre (2, 5, 16) ∧
    gateCheckBounded treeJobCertifiedGate
      ((2, 5, 16), word64 (u64Mod + 5 - 16),
        (splitAtRightLenOpt, splitAtRightLenSteps)) = true ∧
    word64 (u64Mod + 5 - 16) ≠ treeJobSrcEval (2, 5, 16) := by
  refine ⟨fun j x0 x1 hPre => ?_, ?_, ?_, rfl, ?_⟩
  · have ⟨⟨y, _, hChk, _, _⟩, _⟩ :=
      test_treeCertGate_every_env_complete_and_exact j x0 x1 hPre
    let asm := treeCertGate.batchAssumption "sym_batch" "sym_goal"
      [((j, x0, x1), y)]
    let ob : GateObligation isPinnedTreeCertGate treeCertGate
        (y = treeJobSrcEval (j, x0, x1)) :=
      { prov              := .ring0Pinned rfl
        prov_valid        := rfl
        callBatchId       := "sym_batch"
        goalDigest        := "sym_goal"
        calls             := [((j, x0, x1), y)]
        preLedger         :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [asm] }
        batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
        goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
        calls_nonEmpty    := fun h => Nat.noConfusion (congrArg List.length h)
        has_assumption    := List.Mem.head _
        calls_admissible  := ⟨hPre, True.intro⟩
        closed_over_calls := fun hS => hS.1 }
    have hSome :
        firstAcceptedWitnesses treeCertGate ob.calls
          [[RawOutcome.trapped (E := Unit),
            .candidate y (treeJobCanonWit j)]] =
          some [treeJobCanonWit j] := by
      dsimp only [ob, firstAcceptedWitnesses, firstAcceptedWitnessOpt,
        List.foldr]
      have hB :
          inPlaceGateBoundedCheck treeCertGate
            ((j, x0, x1), y, treeJobCanonWit j) = true := hChk
      rw [hB]
      dsimp only
      rw [hB]
    have hDelta :=
      dischargeFromPortfolios_conserves_delta ob []
        [[RawOutcome.trapped (E := Unit), .candidate y (treeJobCanonWit j)]]
        [treeJobCanonWit j] rfl hSome
    exact ⟨y, ob, (hDelta.2.2.2.2 rfl).1, hDelta.2.2.1,
      (hDelta.2.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩⟩
  · intro ⟨_, hGuard, _⟩
    cases hGuard
  · intro ⟨_, _, _, hVal⟩
    cases hVal
  · intro hEq
    exact Nat.noConfusion hEq

private theorem allCallsSound_mem {In Out : Type} {extSem : In → Out}
    {calls : List (In × Out)} {c : In × Out}
    (hS : AllCallsSound extSem calls) (hMem : c ∈ calls) :
    c.2 = extSem c.1 := by
  induction calls with
  | nil => nomatch hMem
  | cons hd tl ih =>
    cases hMem with
    | head => exact hS.1
    | tail _ hTl => exact ih hS.2 hTl

/-- Symbolic multi-call anti-laundering converse: for EVERY environment and
EVERY wrong output `y ≠ treeJobSrcEval (j, x0, x1)` appearing AT ANY POSITION
in an arbitrary multi-call batch `ob.calls` on `treeCertGate` (under ANY
pinning predicate, INCLUDING `isPinnedTreeCertGate` with `.ring0Pinned`
provenance, and for ANY goal), `ob.dischargeFromPortfolios ports` keeps its
pre-ledger and its call-bound assumption under EVERY portfolio list, and never
reaches `.coreVerified`. -/
theorem test_treeCertGate_symbolic_wrong_output_never_discharged
    (j x0 x1 y : Nat) (hNe : y ≠ treeJobSrcEval (j, x0, x1))
    (isPin : InPlaceCertGate (Nat × Nat × Nat) Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))
      TreeJobQueryPre treeJobSrcEval → Prop)
    {Goal' : Prop} (ob : GateObligation isPin treeCertGate Goal')
    (hMem : ((j, x0, x1), y) ∈ ob.calls)
    (ports : List (List (RawOutcome Unit Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))))) :
    ob.dischargeFromPortfolios ports = ob.preLedger ∧
    ob.assumption ∈ (ob.dischargeFromPortfolios ports).effectivePlugins ∧
    classifyAssurance (ob.dischargeFromPortfolios ports) ≠ .coreVerified := by
  have hBad : ¬ AllCallsSound treeJobSrcEval ob.calls :=
    fun hS => hNe (allCallsSound_mem hS hMem)
  exact dischargeFromPortfolios_not_allCallsSound_preserves_ledger ob ports
    hBad

/-- Tampered instance: `treeBlockOptGate 3`'s wider witness cap (same checker
and the same soundness argument). -/
def treeJobCertifiedGateCap3 :
    CertifiedGate (Nat × Nat × Nat) Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))
      TreeJobQueryPre (extSemSpec treeJobSrcEval) :=
  treeJobCertifiedGateAt 3

/-- The tampered wider-cap `InPlaceCertGate` (`maxWitness` bumped `2 -> 3`). -/
def treeCertGateCap3 :
    InPlaceCertGate (Nat × Nat × Nat) Nat
      (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))
      TreeJobQueryPre treeJobSrcEval :=
  InPlaceCertGate.ofCertifiedGate treeCertGate.opId treeCertGate.coneSha256
    encodeTreeJobCall (fun _ _ h => encodeTreeJobCall_inj h)
    treeJobCertifiedGateCap3

private theorem nat_ne_of_beq_false_t {a b : Nat}
    (h : Nat.beq a b = false) : a ≠ b := by
  intro hEq
  rw [hEq, nat_beq_refl] at h
  cases h

/-- Non-vacuity witnesses for the universal anti-laundering quantifiers:
1. A `.ring0Pinned` 3-call `GateObligation` on `treeCertGate` hiding a single
   wrong output `((0, 13, 8), 4)` between two valid calls IS inhabited and
   never reaches `.coreVerified` for ANY portfolio list; and
2. A `.callerGate` `GateObligation` on the widened-cap tampered gate
   `treeCertGateCap3` IS inhabited, its `firstAcceptedWitnesses` SUCCEEDS on
   `treeJobPorts`, yet `dischargeFromPortfolios` STILL preserves its plugin and
   never reaches `.coreVerified`. -/
theorem test_treeCertGate_anti_laundering_witnesses_inhabited :
    let badBatch : List ((Nat × Nat × Nat) × Nat) :=
      [((1, 10, 5), 30), ((0, 13, 8), 4), ((2, 16, 5), 11)]
    let badAsm :=
      treeCertGate.batchAssumption "bad_batch_3" "goal_true" badBatch
    let cap3Asm :=
      treeCertGateCap3.batchAssumption "cap3_batch" "goal_cap3" treeJobCalls
    (∃ ob : GateObligation isPinnedTreeCertGate treeCertGate True,
      ob.calls = badBatch ∧
      ((0, 13, 8), 4) ∈ ob.calls ∧
      ∀ (ports : List (List (RawOutcome Unit Nat
          (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))))),
        ob.dischargeFromPortfolios ports = ob.preLedger ∧
        badAsm ∈ (ob.dischargeFromPortfolios ports).effectivePlugins ∧
        classifyAssurance (ob.dischargeFromPortfolios ports) ≠
          .coreVerified) ∧
    (∃ obCap : GateObligation isPinnedTreeCertGate treeCertGateCap3 treeJobGoal,
      firstAcceptedWitnesses treeCertGateCap3 obCap.calls treeJobPorts =
        some [(paddingOpt, paddingSteps),
              (splitAtRightBaseOpt, splitAtRightBaseSteps),
              (splitAtRightLenOpt, splitAtRightLenSteps)] ∧
      cap3Asm ∈ (obCap.dischargeFromPortfolios treeJobPorts).effectivePlugins ∧
      classifyAssurance (obCap.dischargeFromPortfolios treeJobPorts) ≠
        .coreVerified) := by
  intro badBatch badAsm cap3Asm
  let obBad : GateObligation isPinnedTreeCertGate treeCertGate True :=
    { prov              := .ring0Pinned rfl
      prov_valid        := rfl
      callBatchId       := "bad_batch_3"
      goalDigest        := "goal_true"
      calls             := badBatch
      preLedger         :=
        { taintedRun       := false
          effectiveGaps    := [.selectedUnitScope]
          effectivePlugins := [badAsm] }
      batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
      goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
      calls_nonEmpty    := fun h => Nat.noConfusion (congrArg List.length h)
      has_assumption    := List.Mem.head _
      calls_admissible  :=
        ⟨treeJobCallsPre.2.1, treeJobCallsPre.1, treeJobCallsPre.2.2.1,
         True.intro⟩
      closed_over_calls := fun _ => True.intro }
  let obCap :
      GateObligation isPinnedTreeCertGate treeCertGateCap3 treeJobGoal :=
    { prov              := .callerGate treeCertGateCap3.opId "sha256:cap3_01"
      prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
      callBatchId       := "cap3_batch"
      goalDigest        := "goal_cap3"
      calls             := treeJobCalls
      preLedger         :=
        { taintedRun       := false
          effectiveGaps    := [.selectedUnitScope]
          effectivePlugins := [cap3Asm] }
      batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
      goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
      calls_nonEmpty    := fun h => Nat.noConfusion (congrArg List.length h)
      has_assumption    := List.Mem.head _
      calls_admissible  := treeJobCallsPre
      closed_over_calls := fun hS => ⟨hS.1, hS.2.1, hS.2.2.1⟩ }
  have hCapNe : treeJobCertifiedGateCap3 ≠ treeJobCertifiedGate :=
    certifiedGate_ne_of_maxWitness_ne (x := (0, 13, 8))
      (nat_ne_of_beq_false_t rfl)
  have hCapBlock :=
    dischargeFromPortfolios_tampered_preserves_pinned_assumption treeCertGate
      treeCertGate.opId treeCertGate.coneSha256 encodeTreeJobCall
      (fun _ _ h => encodeTreeJobCall_inj h) treeJobCertifiedGateCap3
      (Or.inr (Or.inr (Or.inr hCapNe))) obCap treeJobPorts
  have hMemBad : ((0, 13, 8), 4) ∈ obBad.calls :=
    List.Mem.tail _ (List.Mem.head _)
  refine ⟨⟨obBad, rfl, hMemBad, fun ports =>
      test_treeCertGate_symbolic_wrong_output_never_discharged 0 13 8 4
        (nat_ne_of_beq_false_t rfl) isPinnedTreeCertGate obBad hMemBad ports⟩,
    ⟨obCap, rfl, hCapBlock.1 cap3Asm (List.Mem.head _), hCapBlock.2⟩⟩

/-- Negative integration (anti-laundering):
1. under `noRing0PinnedGate`, every obligation keeps all plugins and never
   reaches `.coreVerified`;
2. under `.callerGate` on the genuine `treeCertGate`, the SAME `treeJobPorts`
   that upgrade `treeCertSoloOb` stay blocked;
3. `treeJobPortsBad` yields `none` and leaves the ledger untouched;
4. an oversized `19`-step witness fails closed in `evalGate` and in
   `certifiedGate_oversized_witness_preserves_ledger` without checking;
5. a wrong output `((0, 13, 8), 4)` is rejected by `inPlaceGateCheckCalls` for
   EVERY witness list `(out, steps)` by `(treeBlockOptGate 2).sound`;
6. tampering with ANY of all four `ofCertifiedGate` axes (`maxWitness`,
   `coneSha256`, `opId`, or permuted `encodeCall`) confers no pinning; and
7. tainted or boundary-gap ledgers cannot be laundered by `treeJobPorts`. -/
theorem test_treeCertGate_anti_laundering :
    (∀ (Goal' : Prop)
       (ob : GateObligation noRing0PinnedGate treeCertGate Goal')
       (ports : List (List (RawOutcome Unit Nat
         (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))))),
      (∀ p, p ∈ ob.preLedger.effectivePlugins →
        p ∈ (ob.dischargeFromPortfolios ports).effectivePlugins) ∧
      classifyAssurance (ob.dischargeFromPortfolios ports) ≠ .coreVerified) ∧
    (treeCertBatchAsm ∈
        (treeCertCallerOb.dischargeFromPortfolios
          treeJobPorts).effectivePlugins ∧
      classifyAssurance (treeCertCallerOb.dischargeFromPortfolios treeJobPorts)
        ≠ .coreVerified) ∧
    firstAcceptedWitnesses treeCertGate treeJobCalls treeJobPortsBad = none ∧
    treeCertSoloOb.dischargeFromPortfolios treeJobPortsBad =
      treeCertSoloOb.preLedger ∧
    classifyAssurance (treeCertSoloOb.dischargeFromPortfolios treeJobPortsBad)
      ≠ .coreVerified ∧
    evalGate (E := Unit) treeCertGate.toCertifiedGate (0, 13, 8)
      (.candidate 3 (paddingOpt, bomb19Steps)) =
      .error (.witnessOversized 19 18) ∧
    treeCertSoloOb.discharge
      [(paddingOpt, bomb19Steps),
       (splitAtRightBaseOpt, splitAtRightBaseSteps),
       (splitAtRightLenOpt, splitAtRightLenSteps)] =
      treeCertSoloOb.preLedger ∧
    evalGate (E := Unit) treeCertGate.toCertifiedGate (0, 13, 8)
      (.candidate 4 (paddingOpt, paddingSteps)) = .error .rejectedByChecker ∧
    evalGate (E := Unit) treeCertGate.toCertifiedGate (0, 13, 8)
      (.candidate 3 (paddingOpt, forgedTreeSteps)) =
      .error .rejectedByChecker ∧
    (∀ wits, inPlaceGateCheckCalls treeCertGate [((0, 13, 8), 4)] wits =
      false) ∧
    treeJobCertifiedGateCap3 ≠ treeJobCertifiedGate ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedTreeCertGate treeCertGateCap3 Goal')
       (ports : List (List (RawOutcome Unit Nat
         (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))))),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.dischargeFromPortfolios ports).effectivePlugins) ∧
      classifyAssurance (ob'.dischargeFromPortfolios ports) ≠
        .coreVerified) ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedTreeCertGate
         (InPlaceCertGate.ofCertifiedGate treeCertGate.opId
           "sha256:treecert_ep2_tampered" encodeTreeJobCall
           (fun _ _ h => encodeTreeJobCall_inj h) treeJobCertifiedGate)
         Goal')
       (wits : List (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.discharge wits).effectivePlugins) ∧
      classifyAssurance (ob'.discharge wits) ≠ .coreVerified) ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedTreeCertGate
         (InPlaceCertGate.ofCertifiedGate "anneal::backend::relabelled"
           treeCertGate.coneSha256 encodeTreeJobCall
           (fun _ _ h => encodeTreeJobCall_inj h)
           treeCertGate.toCertifiedGate)
         Goal')
       (wits : List (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.discharge wits).effectivePlugins) ∧
      classifyAssurance (ob'.discharge wits) ≠ .coreVerified) ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedTreeCertGate
         (InPlaceCertGate.ofCertifiedGate treeCertGate.opId
           treeCertGate.coneSha256 encodeTreeJobCallPerm
           (fun _ _ h => encodeTreeJobCallPerm_inj h) treeJobCertifiedGate)
         Goal')
       (ports : List (List (RawOutcome Unit Nat
         (TreeCompiledBlockUnit × BinSeq (Nat × TreeStep))))),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.dischargeFromPortfolios ports).effectivePlugins) ∧
      classifyAssurance (ob'.dischargeFromPortfolios ports) ≠
        .coreVerified) ∧
    (classifyAssurance
        (({ treeCertSoloOb with
            preLedger := { treeCertSoloOb.preLedger with taintedRun := true }
          }).dischargeFromPortfolios treeJobPorts) = .tainted ∧
      classifyAssurance
        (({ treeCertSoloOb with
            preLedger :=
              { treeCertSoloOb.preLedger with
                effectiveGaps :=
                  [.assumedExternalCallee "ext_fn", .selectedUnitScope] }
          }).dischargeFromPortfolios treeJobPorts) ≠ .coreVerified) := by
  have hCaller :=
    dischargeFromPortfolios_callerGate_preserves_all_plugins treeCertCallerOb
      treeJobPorts rfl
  have hNone :
      firstAcceptedWitnesses treeCertGate treeCertSoloOb.calls
        treeJobPortsBad = none := rfl
  have hBad :=
    dischargeFromPortfolios_none_preserves_ledger treeCertSoloOb
      treeJobPortsBad hNone
  have hOver :=
    certifiedGate_oversized_witness_preserves_ledger treeCertSoloOb []
      [((1, 10, 5), 30), ((2, 16, 5), 11)] []
      [(splitAtRightBaseOpt, splitAtRightBaseSteps),
       (splitAtRightLenOpt, splitAtRightLenSteps)]
      (0, 13, 8) 3 (paddingOpt, bomb19Steps) rfl rfl
      (Nat.le_of_ble_eq_true rfl)
  have hCapNe : treeJobCertifiedGateCap3 ≠ treeJobCertifiedGate :=
    certifiedGate_ne_of_maxWitness_ne (x := (0, 13, 8))
      (nat_ne_of_beq_false_t rfl)
  have hEncNe :
      ∃ c, encodeTreeJobCallPerm c ≠ treeCertGate.encodeCall c :=
    ⟨((0, 13, 8), 3), str_ne_of_beq_false rfl⟩
  have hWrongOut :
      ∀ wits, inPlaceGateCheckCalls treeCertGate [((0, 13, 8), 4)] wits =
        false := by
    intro wits
    cases hC : inPlaceGateCheckCalls treeCertGate [((0, 13, 8), 4)] wits with
    | false => rfl
    | true =>
      have hSound :=
        inPlaceGateCheckCalls_sound treeCertGate [((0, 13, 8), 4)] wits
          ⟨treeJobCallsPre.1, True.intro⟩ hC
      have h4Eq3 : (4 : Nat) = 3 := hSound.1
      exact absurd h4Eq3 (nat_ne_of_beq_false_t rfl)
  have hTaint :=
    dischargeFromPortfolios_tainted_preserves_tainted
      { treeCertSoloOb with
        preLedger := { treeCertSoloOb.preLedger with taintedRun := true } }
      treeJobPorts rfl
  have hBndGap :=
    dischargeFromPortfolios_boundaryGap_blocks_coreVerified
      { treeCertSoloOb with
        preLedger :=
          { treeCertSoloOb.preLedger with
            effectiveGaps :=
              [.assumedExternalCallee "ext_fn", .selectedUnitScope] } }
      treeJobPorts (List.Mem.head _) rfl
  exact ⟨fun _ ob ports =>
      dischargeFromPortfolios_unpinned_blocks_coreVerified ob ports,
    ⟨hCaller.1 treeCertBatchAsm (List.Mem.head _), hCaller.2⟩,
    rfl, hBad.1, hBad.2.2, rfl, hOver.1, rfl, rfl, hWrongOut, hCapNe,
    fun _ ob' ports =>
      dischargeFromPortfolios_tampered_preserves_pinned_assumption
        treeCertGate treeCertGate.opId treeCertGate.coneSha256
        encodeTreeJobCall (fun _ _ h => encodeTreeJobCall_inj h)
        treeJobCertifiedGateCap3 (Or.inr (Or.inr (Or.inr hCapNe)))
        ob' ports,
    fun _ ob' wits =>
      ofCertifiedGate_tampered_preserves_pinned_assumption treeCertGate
        treeCertGate.opId "sha256:treecert_ep2_tampered" encodeTreeJobCall
        (fun _ _ h => encodeTreeJobCall_inj h) treeJobCertifiedGate
        (Or.inr (Or.inl (str_ne_of_beq_false rfl))) ob' wits,
    fun _ ob' wits =>
      ofCertifiedGate_relabel_preserves_pinned_assumption treeCertGate
        "anneal::backend::relabelled" treeCertGate.coneSha256
        encodeTreeJobCall (fun _ _ h => encodeTreeJobCall_inj h)
        (str_ne_of_beq_false rfl) ob' wits,
    fun _ ob' ports =>
      dischargeFromPortfolios_tampered_preserves_pinned_assumption
        treeCertGate treeCertGate.opId treeCertGate.coneSha256
        encodeTreeJobCallPerm (fun _ _ h => encodeTreeJobCallPerm_inj h)
        treeJobCertifiedGate (Or.inr (Or.inr (Or.inl hEncNe))) ob' ports,
    ⟨hTaint.2.1, hBndGap.2⟩⟩

end AssuranceSection

/-! ## 3. `Codec.Utf` + `RepAlgebra.MemoryBridgeV2026` Memory Integration -/

section CodecMemorySection

open Trusted.Rustc.V2026_06_01.Layout Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.InitLemmas Anneal.BitValidity Anneal.Codec.Utf
open Anneal.Codec.Utf.Canaries
open Anneal.ParametricCore Anneal.PureLift.SpatialMemV2026
open Anneal.SepAC.RangeSpanV2026 Anneal.RepAlgebra Anneal.RepAlgebra.Canaries

/-! ### 3a. Explicit Regression Suite for `Codec.Utf.Canaries` -/

/-- Scalar validity, `FromZeros for str`, `strSplitAtChecked` /
`strGetChecked`, RFC 3629 ill-formed / surrogate / uninit rejections, and
UTF-16 strict / lossy transcoding with the universal `3×` `AbstractByte`
capacity bound. -/
theorem test_utf_scalar_split_get_utf16 (layouts : LayoutTable)
    (idx : LayoutIdx) :
    (∀ u : Nat, isUnicodeScalarNat u = isValidCharCode u) ∧
    isValidCharCode 0xD7FF = true ∧ isValidCharCode 0xD800 = false ∧
    isValidCharCode 0xDFFF = false ∧ isValidCharCode 0xE000 = true ∧
    isValidCharCode 0x10FFFF = true ∧ isValidCharCode 0x110000 = false ∧
    (∀ n : Nat, strTryFromBytesCheck (zeroInitBytes n) = true) ∧
    strSplitAtChecked (liftRawBytes [0xF0, 0x9F, 0x98, 0x80, 0x41]) 4 =
      some (liftRawBytes [0xF0, 0x9F, 0x98, 0x80], liftRawBytes [0x41]) ∧
    strSplitAtChecked (liftRawBytes [0xF0, 0x9F, 0x98, 0x80, 0x41]) 3 =
      none ∧
    strSplitAtChecked [.init 0x41 none, .uninit] 1 = none ∧
    strGetChecked (liftRawBytes [0x41, 0xE2, 0x82, 0xAC, 0x42]) 1 3 =
      some (liftRawBytes [0xE2, 0x82, 0xAC]) ∧
    strGetChecked (liftRawBytes [0x41, 0xE2, 0x82, 0xAC, 0x42]) 1 2 =
      none ∧
    validUtf8Bytes [0xC0, 0xAF] = false ∧
    validUtf8Bytes [0xED, 0xA0, 0x80] = false ∧
    validUtf8Bytes [0xF4, 0x90, 0x80, 0x80] = false ∧
    encodeUtf8LossyFromUtf16 [0x0041, 0x20AC] = [0x41, 0xE2, 0x82, 0xAC] ∧
    decodeUtf16Strict [0xD800] = none ∧
    decodeUtf16Strict [0xDC00, 0xD800] = none ∧
    decodeUtf16Strict [0xD83D, 0xDE00] = some [0x1F600] ∧
    encodeUtf8LossyFromUtf16 [0xDC00] = [0xEF, 0xBF, 0xBD] ∧
    (encodeUtf8 [0x20AC, 0xFFFF]).length =
      3 * (encodeUtf16 [0x20AC, 0xFFFF]).length ∧
    (∀ u16 : List UInt16,
      strTryFromBytesCheck (liftRawBytes (encodeUtf8LossyFromUtf16 u16)) =
        true ∧
      (liftRawBytes (encodeUtf8LossyFromUtf16 u16)).length ≤
        3 * u16.length) ∧
    (∀ u16 : List UInt16,
      decodeUtf16Strict u16 = some [0x41, 0x20AC, 0x1F600] →
      u16 = [0x41, 0x20AC, 0xD83D, 0xDE00]) ∧
    (∀ us : List Nat, AllUnicodeScalar us →
      decodeUtf16Lossy (encodeUtf16 us) = us ∧
      decodeUtf16Strict (encodeUtf16 us) = some us ∧
      encodeUtf8LossyFromUtf16 (encodeUtf16 us) = encodeUtf8 us) :=
  ⟨isUnicodeScalarNat_eq_isValidCharCode, rfl, rfl, rfl, rfl, rfl, rfl,
   zerocopy_str_isFromZeros, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl,
   fun u16 =>
     let h := strTryFromBytesCheck_utf16Lossy_len_and_chars u16 layouts idx
     ⟨h.1, h.2.1⟩,
   fun _ h => (encodeUtf16_of_decodeUtf16Strict h).symm,
   fun _ hAll =>
     ⟨decodeUtf16Lossy_encodeUtf16 hAll,
      decodeUtf16Strict_encodeUtf16 hAll,
      encodeUtf8LossyFromUtf16_encodeUtf16 hAll⟩⟩

/-- Stage-1 typed (`decodeTypedValueFromBytes`) and provenance-faithful
layout-level (`decodeScalarLayoutBytesNoForge`) `char` equivalence, trait
matrix, and `char` <-> `u32` transmute soundness. -/
theorem test_utf_stage1_char_and_traits (layouts : LayoutTable)
    (idx : LayoutIdx) :
    let charTy : Ty := { kind := .char, layoutIdx := idx }
    let provEuro := encodeLittleEndianBytes 0x20AC 4 (some (7, 1))
    IsTryFromBytesTyped layouts charTy
      (fun v => ∃ u, isUnicodeScalarNat u = true ∧ v = .scalar ⟨u, 4⟩) ∧
    IsFromZerosTyped layouts charTy ∧
    ¬ IsFromBytesTyped layouts charTy ∧
    (∀ bs,
      decodeTypedValueFromBytes defaultCodecFuel layouts charTy bs =
        decodeScalarLayoutBytesNoForge charScalarLayout bs) ∧
    decodeValueFromBytes defaultCodecFuel layouts charTy provEuro =
      some (.scalar ⟨0x20AC, 4⟩) ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts charTy provEuro = none ∧
    decodeScalarLayoutBytesNoForge charScalarLayout provEuro = none ∧
    decodeScalarLayoutBytesNoForge charScalarLayout
      (encodeLittleEndianBytes 0xD800 4 none) = none ∧
    decodeScalarLayoutBytes charScalarLayout
      (encodeLittleEndianBytes 0xD800 4 none) = some (.scalar ⟨0xD800, 4⟩) ∧
    ValidForTrait .tryFromBytes layouts charTy ∧
    ValidForTrait .fromZeros layouts charTy ∧
    ¬ ValidForTrait .fromBytes layouts charTy ∧
    ValidForTrait .intoBytes layouts charTy := by
  have hS := canary_char_typed_and_layout_noForge layouts idx
  have hMat := char_validForTrait_matrix layouts idx
  exact ⟨hS.1, hS.2.1, hS.2.2.1,
    decodeTypedValueFromBytes_char_eq_decodeScalarLayoutBytesNoForge
      layouts idx,
    hS.2.2.2.2.1, hS.2.2.2.2.2.1,
    decodeScalarLayoutBytesNoForge_char_none_of_prov rfl,
    hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1,
    hMat.1, hMat.2.1, hMat.2.2.1, hMat.2.2.2.1⟩

/-! ### 3b. Explicit Regression Suite for `RepAlgebra.MemoryBridgeV2026` -/

/-- Core `RepAlgebra` alignment, subobject bounds, sparse hole coverage,
partial overlap, ZST one-past-the-end, and pointer-cast oracles. -/
theorem test_repAlgebra_core_oracles :
    concreteAddrAligned (4096 + 0) 3 = true ∧
    symbolicOffsetAlignOk 0 0 3 = false ∧
    v2026Aligned underAlignedStackAllocV2026 0 (Nat.pow 2 3) = false ∧
    readV2026Bytes stackAlignOracleMemV2026 ⟨10, 0⟩ 8 (Nat.pow 2 3) = none ∧
    (IsDvd (Nat.pow 2 0) (misalignedBaseWitness 0 0 3) ∧
      concreteAddrAligned (misalignedBaseWitness 0 0 3 + 0) 3 = false) ∧
    (∀ off al,
      symbolicOffsetAlignOk 0 off al =
        v2026Aligned underAlignedStackAllocV2026 off (Nat.pow 2 al)) ∧
    subobjectContainsRange 0 8 0 16 = false ∧
    ByteSubLens.Separated
      (mkFieldSubLensV2026 1 0 0 4) (mkFieldSubLensV2026 1 0 4 4) ∧
    RangeDisjoint
      (byteSubLensToSepByteRangeV2026 (mkFieldSubLensV2026 1 0 0 4))
      (byteSubLensToSepByteRangeV2026 (mkFieldSubLensV2026 1 0 4 4)) ∧
    allocSpansOverlapPartial 1 0 8 1 4 8 = true ∧
    subobjectContainsRange 0 4 4 0 = true ∧
    strictDerefInSubobject 0 4 4 0 = false ∧
    allocCoversRangeV2026 sparseHoleAllocV2026 0 2 = true ∧
    allocCoversRangeV2026 sparseHoleAllocV2026 2 2 = false ∧
    ptrCastValid (some (2, 1)) 4097 2 = false ∧
    ptrCastValid (some (0, 0)) 4096 2 = false ∧
    ptrCastValid none 4096 2 = false ∧
    ptrCastValid (some (2, 4)) 4100 2 = true ∧
    ptrCastValid none 0 2 = true ∧
    (0 + 4 ≤ sparseHoleAllocV2026.extent ∧
      allocCoversRangeV2026 sparseHoleAllocV2026 0 4 = false ∧
      allocCoversRangeV2026 denseSampleAllocV2026 0 4 = true) := by
  have h1 := canary_stack_bump16_alignment_oracle
  have h2 := canary_projected_subobject_bounds_oracle
  have h4 := canary_zst_one_past_end_and_arith_oracle
  exact ⟨rfl, rfl, rfl, rfl, ⟨h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    rfl, h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    rfl, h4.1, h4.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    endpoint_bounds_not_storage_coverage⟩

/-- Exact `.mut` `DstSplitAt` lens iff, real-memory padded aliasing,
write-write non-commutation (`bmLR ≠ bmRL`), read-after-write, typed
store/load roundtrip, and use-after-free. -/
theorem test_repAlgebra_splitAt_aliasing_and_lifecycle :
    let payload : List AbstractByte :=
      [.init (UInt8.ofNat 1) none, .init (UInt8.ofNat 2) none,
       .init (UInt8.ofNat 3) none, .init (UInt8.ofNat 4) none]
    (∀ l_len : Nat, l_len ≤ 9 →
      (DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 l_len ↔
        ByteSubLens.Separated
          (mkFieldSubLensV2026 1 0 0
            (splitAtPrefixExtent zerocopyPacketSpec l_len))
          (mkFieldSubLensV2026 1 0
            (splitAtSuffixOffset zerocopyPacketSpec l_len)
            (splitAtSuffixExtent zerocopyPacketSpec 9 l_len)))) ∧
    ¬ DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 3 ∧
    ByteSubLens.Separated
      (mkFieldSubLensV2026 1 0 0 (splitAtPrefixExtent zerocopyPacketSpec 4))
      (mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 4)
        (splitAtSuffixExtent zerocopyPacketSpec 9 4)) ∧
    (∃ (bL bR : List AbstractByte) (bmL bmR bmLR bmRL : V2026ByteMem),
      bL.length = 6 ∧ bR.length = 6 ∧
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2 bL = some bmL ∧
      writeV2026Bytes bmL ⟨1, 5⟩ 1 bR = some bmLR ∧
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 5⟩ 1 bR = some bmR ∧
      writeV2026Bytes bmR ⟨1, 0⟩ 2 bL = some bmRL ∧
      bmLR ≠ bmRL) ∧
    (∀ bm' : V2026ByteMem,
      writeV2026Bytes frameOracleMemV2026 ⟨1, 4⟩ 2 payload = some bm' →
      byteSubGetterReadV2026 ⟨1, 4, 4, 1⟩ bm' = some payload ∧
      byteSubGetterReadV2026 ⟨1, 5, 2, 0⟩ bm' =
        some [.init (UInt8.ofNat 2) none, .init (UInt8.ofNat 3) none] ∧
      byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ bm' =
        byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleMemV2026) ∧
    (∀ bmS : V2026ByteMem,
      storeV2026Typed emptyLayoutsV2026 tyU32V2026 typedStructMemV2026 ⟨1, 4⟩
        (Nat.pow 2 2) (.scalar ⟨0x12345678, 4⟩) = some bmS →
      loadV2026Typed emptyLayoutsV2026 tyU16V2026 bmS ⟨1, 0⟩ 2 (Nat.pow 2 1) =
        some (.scalar ⟨0x0201, 2⟩) ∧
      loadV2026Typed emptyLayoutsV2026 tyU32V2026 bmS ⟨1, 4⟩ 4 (Nat.pow 2 2) =
        some (.scalar ⟨0x12345678, 4⟩)) ∧
    (∀ bmF : V2026ByteMem,
      deallocateV2026Stack typedStructMemV2026 ⟨1, 0⟩ = some bmF →
      loadV2026Typed emptyLayoutsV2026 tyUnitV2026 bmF ⟨1, 8⟩ 0
        (Nat.pow 2 0) = none) := by
  have hSp := canary_splitAt_mut_exact_and_aliasing_oracle
  have hAl := canary_splitAt_padded_alias_general
  have hRaw := canary_read_after_write_and_use_after_free_oracle
  have h10 := canary_lens_laws_zoom_uninit_typed_and_sparse_oracle
  exact ⟨hSp.1, hSp.2.2.2.2.2.2.2.2.1,
    hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hAl.2.2, hRaw.2.1,
    fun bmS hS =>
      let hSt := h10.2.2.2.2.2.2.2.2.2.2.1 bmS hS
      ⟨hSt.2.1, hSt.2.2.1⟩,
    h10.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### 3c. Cross-Subsystem: `DstSplitAt` + UTF-8 `str` Slices + Stage-1 `char`
in Real `V2026ByteMem`

1. A pure `[u8]` / `str` `TrailingSliceSpec` (`utf8SliceSpec`) proves
   `DstSplitAtValid utf8SliceSpec 0 true .mut 4 1`, producing separated
   `mkFieldSubLensV2026` halves `[0, 1)` and `[1, 4)` that match
   `strSplitAtChecked` on `"A€"` in `V2026ByteMem`.
2. Every 1-byte `writeV2026Bytes` into the left half updates the left getter,
   frames the right half as valid `"€"` with Stage-1 `char` validity, and
   rejoins as a valid 4-byte `str` whenever the left byte is valid UTF-8.
3. Conversely, on a padded `Packet<[u8]>` (`zerocopyPacketSpec`) holding `"€"`
   at the `l_len = 3` suffix offset `5`, ignoring `¬ DstSplitAtValid ... .mut`
   and writing through the left half `[0, 6)` overwrites byte `5` (`0xE2`) and
   corrupts `strTryFromBytesCheck` on the right half from `true` to `false`.
4. Stage-1 `char` decoders (`decodeTypedValueFromBytes` AND
   `decodeScalarLayoutBytesNoForge`) are fed directly from `readV2026Bytes` on
   a neighboring 4-aligned stack allocation. -/

/-- `TrailingSliceSpec` for a pure `1`-aligned `[u8]` / `str` byte slice. -/
def utf8SliceSpec : TrailingSliceSpec :=
  { outerAlignLog2 := 0
    offset         := 0
    elemSize       := 1
    sizeBase       := 0
    sizeAlignLog2  := 0
    sizePhase      := 0 }

theorem utf8SliceSpec_valid : ValidTrailingSliceSpec utf8SliceSpec :=
  ⟨Nat.zero_lt_succ 0, Nat.le_refl 0, Nat.zero_lt_succ 0,
   isDvd_one_left 0, Nat.le_refl 0⟩

/-- The `"€"` suffix as initialized, provenance-free `AbstractByte`s. -/
def euroAbs : List AbstractByte :=
  [.init 0xE2 none, .init 0x82 none, .init 0xAC none]

/-- `"A€"` as initialized, provenance-free `AbstractByte`s. -/
def utfAEuroBytes : List AbstractByte := .init 0x41 none :: euroAbs

/-- Fresh `4`-byte, `1`-aligned stack allocation in an empty memory. -/
def utfStack : V2026MemPlace × V2026ByteMem := allocV2026Stack {} 4 1

/-- The allocation after storing `"A€"`. -/
def utfMem : V2026ByteMem :=
  (writeV2026Bytes utfStack.2 utfStack.1 1 utfAEuroBytes).getD utfStack.2

/-- Left (`"A"`) and right (`"€"`) halves derived directly from
`utf8SliceSpec`'s `splitAtPrefixExtent` / `splitAtSuffixOffset` /
`splitAtSuffixExtent` at `totalElems = 4, l_len = 1`. -/
def utfLeftLens : ByteSubLens Nat :=
  mkFieldSubLensV2026 1 0 0 (splitAtPrefixExtent utf8SliceSpec 1)

def utfRightLens : ByteSubLens Nat :=
  mkFieldSubLensV2026 1 0 (splitAtSuffixOffset utf8SliceSpec 1)
    (splitAtSuffixExtent utf8SliceSpec 4 1)

/-- Read-only getters on the two `DstSplitAt` halves (alignment `2^0 = 1`). -/
def utfLeftG : ByteSubGetterV2026 := ByteSubGetterV2026.ofSubLens utfLeftLens 0
def utfRightG : ByteSubGetterV2026 :=
  ByteSubGetterV2026.ofSubLens utfRightLens 0

/-- Setup: `DstSplitAtValid` on `utf8SliceSpec` produces the exact separated
lenses matching `strSplitAtChecked` / `strGetChecked` on real `V2026ByteMem`.
-/
theorem test_utf_mem_split_matches_separated_lenses :
    DstSplitAtValid utf8SliceSpec 0 true .mut 4 1 ∧
    utfLeftLens = mkFieldSubLensV2026 1 0 0 1 ∧
    utfRightLens = mkFieldSubLensV2026 1 0 1 3 ∧
    utfStack.1 = ⟨1, 0⟩ ∧
    readV2026Bytes utfStack.2 utfStack.1 4 1 =
      some (List.replicate 4 .uninit) ∧
    strTryFromBytesCheck (List.replicate 4 .uninit) = false ∧
    writeV2026Bytes utfStack.2 utfStack.1 1 utfAEuroBytes = some utfMem ∧
    utfAEuroBytes = liftRawBytes (encodeUtf8 [0x41, 0x20AC]) ∧
    readV2026Bytes utfMem ⟨1, 0⟩ 4 1 = some utfAEuroBytes ∧
    strTryFromBytesCheck utfAEuroBytes = true ∧
    strSplitAtChecked utfAEuroBytes 1 = some ([.init 0x41 none], euroAbs) ∧
    strSplitAtChecked utfAEuroBytes 2 = none ∧
    strGetChecked utfAEuroBytes 1 3 = some euroAbs ∧
    strGetChecked utfAEuroBytes 0 2 = none ∧
    byteSubGetterReadV2026 utfLeftG utfMem = some [.init 0x41 none] ∧
    byteSubGetterReadV2026 utfRightG utfMem = some euroAbs ∧
    ByteSubLens.Separated utfLeftLens utfRightLens ∧
    RangeDisjoint (byteSubLensToSepByteRangeV2026 utfLeftLens)
      (byteSubLensToSepByteRangeV2026 utfRightLens) ∧
    ByteSubLens.natLensSeparatedBool (mkFieldSubLensV2026 1 0 0 2)
      utfRightLens = false := by
  have hSep : ByteSubLens.Separated utfLeftLens utfRightLens :=
    (natLensSeparatedBool_iff_separated _ _).mp rfl
  have hSplitValid : DstSplitAtValid utf8SliceSpec 0 true .mut 4 1 :=
    (dstSplitAt_mut_valid_iff_lenses_separated utf8SliceSpec 0 true 4 1
      utf8SliceSpec_valid (Nat.le_of_ble_eq_true rfl) (isDvd_one_left 0)
      (isDvd_one_left 1) (Nat.le_refl 0) 1 0
      (Or.inr (Nat.zero_lt_succ 3))).mpr hSep
  exact ⟨hSplitValid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, hSep,
    (natLensSeparatedBool_iff_rangeDisjoint _ _).mp rfl, rfl⟩

/-- Universal frame and rejoin theorem: for EVERY one-byte write `nb` into the
left half:
1. the left half reads back `nb` and the right half reads back unchanged as
   `euroAbs` (a valid `str` with Stage-1 `char` validity);
2. the full `4`-byte buffer reads back `nb ++ euroAbs`; and
3. whenever `strTryFromBytesCheck nb = true`, the full `4`-byte buffer in
   `bm'` also passes `strTryFromBytesCheck = true` and splits at byte `1` into
   `(nb, euroAbs)`. -/
theorem test_utf_mem_left_write_frames_right_str (nb : List AbstractByte)
    (bm' : V2026ByteMem) (hLen : nb.length = 1)
    (hW : writeV2026Bytes utfMem ⟨1, 0⟩ 1 nb = some bm')
    (layouts : LayoutTable) (idx : LayoutIdx) :
    byteSubGetterReadV2026 utfLeftG bm' = some nb ∧
    byteSubGetterReadV2026 utfRightG bm' = some euroAbs ∧
    readV2026Bytes bm' ⟨1, 0⟩ 4 1 = some (nb ++ euroAbs) ∧
    strTryFromBytesCheck euroAbs = true ∧
    isValidCharCode 0x20AC = true ∧
    (∃ raw us,
      initAbstractBytes? euroAbs = some raw ∧
      decodeUtf8 raw = some us ∧
      ∀ u, u ∈ us →
        decodeTypedValueFromBytes defaultCodecFuel layouts
          { kind := .char, layoutIdx := idx }
          (encodeLittleEndianBytes u 4 none) = some (.scalar ⟨u, 4⟩) ∧
        decodeScalarLayoutBytesNoForge charScalarLayout
          (encodeLittleEndianBytes u 4 none) = some (.scalar ⟨u, 4⟩)) ∧
    (strTryFromBytesCheck nb = true →
      strTryFromBytesCheck (nb ++ euroAbs) = true ∧
      strSplitAtChecked (nb ++ euroAbs) 1 = some (nb, euroAbs)) := by
  have hSelf : byteSubGetterReadV2026 utfLeftG bm' = some nb := by
    have hS := byteSubGetterReadV2026_writeV2026_self_of_le
      (writeAlignLog2 := 0) (alignLog2 := 0) hW (Nat.le_refl 0)
    rw [hLen] at hS
    exact hS
  have hDisj :
      RangeDisjoint ⟨(⟨1, 0⟩ : V2026MemPlace).allocId,
        (⟨1, 0⟩ : V2026MemPlace).offset, nb.length⟩ utfRightG.toByteRange := by
    rw [hLen]
    exact (rangeDisjointBool_iff _ _).mp rfl
  have hFrame :=
    byteSubGetterReadV2026_writeV2026_disjoint utfRightG utfMem bm' ⟨1, 0⟩ 1
      nb hDisj hW
  have hFull : readV2026Bytes bm' ⟨1, 0⟩ 4 1 = some (nb ++ euroAbs) := by
    have hZ := byteSubGetterReadV2026_zoom_writeV2026 (P := ⟨1, 0, 4, 0⟩)
      (old := utfAEuroBytes) (rel := 0) rfl
      (by rw [hLen]; exact Nat.le_of_ble_eq_true rfl) hW
    cases nb with
    | nil => cases hLen
    | cons b tl =>
      cases tl with
      | cons _ _ => cases hLen
      | nil => exact hZ
  have hValid : strTryFromBytesCheck euroAbs = true := rfl
  have hRejoin :
      strTryFromBytesCheck nb = true →
      strTryFromBytesCheck (nb ++ euroAbs) = true ∧
      strSplitAtChecked (nb ++ euroAbs) 1 = some (nb, euroAbs) := by
    intro hNbValid
    cases nb with
    | nil => cases hLen
    | cons b tl =>
      cases tl with
      | cons _ _ => cases hLen
      | nil =>
        cases b with
        | uninit => cases hNbValid
        | init b0 prov0 =>
          have ⟨rawL, usL, hInitL, hDecL⟩ :=
            (strTryFromBytesCheck_eq_true_iff_decodeUtf8 _).mp hNbValid
          have hRawEq : rawL = [b0] := by
            change some [b0] = some rawL at hInitL
            injection hInitL with hR
            exact hR.symm
          subst hRawEq
          have hDecBoth :
              decodeUtf8 ([b0] ++ [0xE2, 0x82, 0xAC]) =
                some (usL ++ [0x20AC]) :=
            decodeUtf8_append hDecL rfl
          have hInitBoth :
              initAbstractBytes? ([.init b0 prov0] ++ euroAbs) =
                some ([b0] ++ [0xE2, 0x82, 0xAC]) := rfl
          have hValidBoth :
              strTryFromBytesCheck ([.init b0 prov0] ++ euroAbs) = true :=
            (strTryFromBytesCheck_eq_true_iff_decodeUtf8 _).mpr
              ⟨[b0] ++ [0xE2, 0x82, 0xAC], usL ++ [0x20AC],
               hInitBoth, hDecBoth⟩
          have hBnd1 :
              isUtf8CharBoundary ([b0] ++ [0xE2, 0x82, 0xAC]) 1 = true := rfl
          have hSplit :=
            (strSplitAtChecked_eq_some_iff (bs := [.init b0 prov0] ++ euroAbs)
              (raw := [b0] ++ [0xE2, 0x82, 0xAC]) 1 [.init b0 prov0] euroAbs
              hInitBoth).mpr ⟨Nat.le_of_ble_eq_true rfl, hBnd1, rfl, rfl⟩
          exact ⟨hValidBoth, hSplit⟩
  exact ⟨hSelf, hFrame.trans rfl, hFull, hValid, rfl,
    strTryFromBytesCheck_stage1_char_sound hValid layouts idx, hRejoin⟩

/-- Symmetric universal frame theorem: for EVERY three-byte write `nb` into
the RIGHT half (valid UTF-8 or not), the left half still reads back `"A"`, a
valid `str` slice whose scalar `U+0041` is a valid `char` accepted by both
Stage-1 decoders; whenever `nb` is itself valid UTF-8, the whole buffer stays
a valid `str` that splits at byte `1` into `("A", nb)`. -/
theorem test_utf_mem_right_write_frames_left_str (nb : List AbstractByte)
    (bm' : V2026ByteMem) (hLen : nb.length = 3)
    (hW : writeV2026Bytes utfMem ⟨1, 1⟩ 1 nb = some bm')
    (layouts : LayoutTable) (idx : LayoutIdx) :
    byteSubGetterReadV2026 utfLeftG bm' = some [.init 0x41 none] ∧
    byteSubGetterReadV2026 utfRightG bm' = some nb ∧
    readV2026Bytes bm' ⟨1, 0⟩ 4 1 = some (.init 0x41 none :: nb) ∧
    strTryFromBytesCheck [.init 0x41 none] = true ∧
    isValidCharCode 0x41 = true ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts
      { kind := .char, layoutIdx := idx }
      (encodeLittleEndianBytes 0x41 4 none) = some (.scalar ⟨0x41, 4⟩) ∧
    decodeScalarLayoutBytesNoForge charScalarLayout
      (encodeLittleEndianBytes 0x41 4 none) = some (.scalar ⟨0x41, 4⟩) ∧
    (strTryFromBytesCheck nb = true →
      strTryFromBytesCheck (.init 0x41 none :: nb) = true ∧
      strSplitAtChecked (.init 0x41 none :: nb) 1 =
        some ([.init 0x41 none], nb)) := by
  have hDisj :
      RangeDisjoint ⟨(⟨1, 1⟩ : V2026MemPlace).allocId,
        (⟨1, 1⟩ : V2026MemPlace).offset, nb.length⟩ utfLeftG.toByteRange := by
    rw [hLen]
    exact (rangeDisjointBool_iff _ _).mp rfl
  have hFrame :=
    byteSubGetterReadV2026_writeV2026_disjoint utfLeftG utfMem bm' ⟨1, 1⟩ 1
      nb hDisj hW
  have hSelf : byteSubGetterReadV2026 utfRightG bm' = some nb := by
    have hS := byteSubGetterReadV2026_writeV2026_self_of_le
      (writeAlignLog2 := 0) (alignLog2 := 0) hW (Nat.le_refl 0)
    rw [hLen] at hS
    exact hS
  have hFull :
      readV2026Bytes bm' ⟨1, 0⟩ 4 1 = some (.init 0x41 none :: nb) := by
    have hZ := byteSubGetterReadV2026_zoom_writeV2026 (P := ⟨1, 0, 4, 0⟩)
      (old := utfAEuroBytes) (rel := 1) rfl
      (by rw [hLen]; exact Nat.le_of_ble_eq_true rfl) hW
    cases nb with
    | nil => cases hLen
    | cons b0 r1 =>
      cases r1 with
      | nil => cases hLen
      | cons b1 r2 =>
        cases r2 with
        | nil => cases hLen
        | cons b2 r3 =>
          cases r3 with
          | cons _ _ => cases hLen
          | nil => exact hZ
  have hA :
      decodeScalarLayoutBytesNoForge charScalarLayout
        (encodeLittleEndianBytes 0x41 4 none) = some (.scalar ⟨0x41, 4⟩) :=
    (decodeScalarLayoutBytesNoForge_char_encode4 (u := 0x41)
      (Nat.le_of_ble_eq_true rfl)).trans rfl
  have hRejoin :
      strTryFromBytesCheck nb = true →
      strTryFromBytesCheck (.init 0x41 none :: nb) = true ∧
      strSplitAtChecked (.init 0x41 none :: nb) 1 =
        some ([.init 0x41 none], nb) := by
    intro hNb
    have ⟨rawR, usR, hInitR, hDecR⟩ :=
      (strTryFromBytesCheck_eq_true_iff_decodeUtf8 _).mp hNb
    have hInitBoth :
        initAbstractBytes? ([.init 0x41 none] ++ nb) = some ([0x41] ++ rawR) :=
      by
        change (match initAbstractBytes? nb with
          | none => none
          | some rest => some (0x41 :: rest)) = some ([0x41] ++ rawR)
        rw [hInitR]
        rfl
    have hDecBoth :
        decodeUtf8 ([0x41] ++ rawR) = some ([0x41] ++ usR) :=
      decodeUtf8_append rfl hDecR
    have hValidBoth :
        strTryFromBytesCheck ([.init 0x41 none] ++ nb) = true :=
      (strTryFromBytesCheck_eq_true_iff_decodeUtf8 _).mpr
        ⟨[0x41] ++ rawR, [0x41] ++ usR, hInitBoth, hDecBoth⟩
    have hRawLen : rawR.length = 3 :=
      (initAbstractBytes?_length hInitR).trans hLen
    have hValR : validUtf8Bytes rawR = true := by
      have h := hNb
      unfold strTryFromBytesCheck at h
      rw [hInitR] at h
      exact h
    have hBnd0 : isUtf8CharBoundary rawR 0 = true :=
      (core_str_split_at_checked_iff hInitR hNb (Nat.zero_le _)).symm.trans
        (by
          show (validUtf8Bytes [] && validUtf8Bytes rawR) = true
          rw [hValR]
          rfl)
    have hBnd1 : isUtf8CharBoundary ([0x41] ++ rawR) 1 = true := by
      cases rawR with
      | nil => cases hRawLen
      | cons r0 rs =>
        have hR0 : isUtf8CharBoundary ([0x41] ++ r0 :: rs) 1 =
            isUtf8CharBoundary (r0 :: rs) 0 := rfl
        rw [hR0]
        exact hBnd0
    have hLe : 1 ≤ ([AbstractByte.init 0x41 none] ++ nb).length :=
      Nat.succ_le_succ (Nat.zero_le nb.length)
    have hSplit :=
      (strSplitAtChecked_eq_some_iff
        (bs := [AbstractByte.init 0x41 none] ++ nb)
        (raw := [0x41] ++ rawR) 1 [.init 0x41 none] nb hInitBoth).mpr
        ⟨hLe, hBnd1, rfl, rfl⟩
    exact ⟨hValidBoth, hSplit⟩
  exact ⟨hFrame.trans rfl, hSelf, hFull, rfl, rfl,
    (decodeTypedValueFromBytes_char_eq_decodeScalarLayoutBytesNoForge layouts
      idx _).trans hA, hA, hRejoin⟩

/-- Memory states after left writes (`"z"`, `.uninit`, `0x80`, provenance
`'A'`), non-disjoint writes, and right writes (`"¢A"`, `.uninit` x3, truncated
`0xE2 0x82 0x41`). -/
def utfMemZ : V2026ByteMem :=
  (writeV2026Bytes utfMem ⟨1, 0⟩ 1 [.init 0x7A none]).getD utfMem
def utfMemU : V2026ByteMem := (writeV2026Uninit utfMem ⟨1, 0⟩ 1 1).getD utfMem
def utfMemBad : V2026ByteMem :=
  (writeV2026Bytes utfMem ⟨1, 0⟩ 1 [.init 0x80 none]).getD utfMem
def utfMemProv : V2026ByteMem :=
  (writeV2026Bytes utfMem ⟨1, 0⟩ 1 [.init 0x41 (some (7, 1))]).getD utfMem
def utfMemMid : V2026ByteMem :=
  (writeV2026Bytes utfMem ⟨1, 2⟩ 1 [.init 0x41 none]).getD utfMem
def utfMemWide : V2026ByteMem :=
  (writeV2026Bytes utfMem ⟨1, 0⟩ 1 [.init 0x41 none, .init 0x41 none]).getD
    utfMem
def utfMemRightOk : V2026ByteMem :=
  (writeV2026Bytes utfMem ⟨1, 1⟩ 1
    [.init 0xC2 none, .init 0xA2 none, .init 0x41 none]).getD utfMem
def utfMemRightU : V2026ByteMem :=
  (writeV2026Uninit utfMem ⟨1, 1⟩ 3 1).getD utfMem
def utfMemRightBad : V2026ByteMem :=
  (writeV2026Bytes utfMem ⟨1, 1⟩ 1
    [.init 0xE2 none, .init 0x82 none, .init 0x41 none]).getD utfMem

/-- Concrete writes on `utfMem` in BOTH directions (reading back EVERY
modified slice from real `V2026ByteMem` before `strTryFromBytesCheck`,
including a provenance-carrying ASCII byte that stays valid UTF-8 in `str` in
contrast to Stage-1 no-forge `char` decoding). -/
theorem test_utf_mem_concrete_writes :
    writeV2026Bytes utfMem ⟨1, 0⟩ 1 [.init 0x7A none] = some utfMemZ ∧
    (byteSubGetterReadV2026 utfLeftG utfMemZ).map strTryFromBytesCheck =
      some true ∧
    (byteSubGetterReadV2026 utfRightG utfMemZ).map strTryFromBytesCheck =
      some true ∧
    (readV2026Bytes utfMemZ ⟨1, 0⟩ 4 1).map strTryFromBytesCheck = some true ∧
    writeV2026Uninit utfMem ⟨1, 0⟩ 1 1 = some utfMemU ∧
    (byteSubGetterReadV2026 utfLeftG utfMemU).map strTryFromBytesCheck =
      some false ∧
    (byteSubGetterReadV2026 utfRightG utfMemU).map strTryFromBytesCheck =
      some true ∧
    (readV2026Bytes utfMemU ⟨1, 0⟩ 4 1).map strTryFromBytesCheck = some false ∧
    writeV2026Bytes utfMem ⟨1, 0⟩ 1 [.init 0x80 none] = some utfMemBad ∧
    byteSubGetterReadV2026 utfLeftG utfMemBad = some [.init 0x80 none] ∧
    (byteSubGetterReadV2026 utfLeftG utfMemBad).map strTryFromBytesCheck =
      some false ∧
    (byteSubGetterReadV2026 utfRightG utfMemBad).map strTryFromBytesCheck =
      some true ∧
    (readV2026Bytes utfMemBad ⟨1, 0⟩ 4 1).map strTryFromBytesCheck =
      some false ∧
    writeV2026Bytes utfMem ⟨1, 0⟩ 1 [.init 0x41 (some (7, 1))] =
      some utfMemProv ∧
    (readV2026Bytes utfMemProv ⟨1, 0⟩ 4 1).map strTryFromBytesCheck =
      some true ∧
    (readV2026Bytes utfMemProv ⟨1, 0⟩ 4 1).bind (fun bs =>
      strSplitAtChecked bs 1) = some ([.init 0x41 (some (7, 1))], euroAbs) ∧
    (byteSubGetterReadV2026 utfRightG utfMemMid).map strTryFromBytesCheck =
      some false ∧
    (byteSubGetterReadV2026 utfRightG utfMemWide).map strTryFromBytesCheck =
      some false ∧
    (byteSubGetterReadV2026 utfLeftG utfMemRightOk).map strTryFromBytesCheck =
      some true ∧
    (byteSubGetterReadV2026 utfRightG utfMemRightOk).map strTryFromBytesCheck =
      some true ∧
    (readV2026Bytes utfMemRightOk ⟨1, 0⟩ 4 1).map strTryFromBytesCheck =
      some true ∧
    (byteSubGetterReadV2026 utfLeftG utfMemRightU).map strTryFromBytesCheck =
      some true ∧
    (byteSubGetterReadV2026 utfRightG utfMemRightU).map strTryFromBytesCheck =
      some false ∧
    (readV2026Bytes utfMemRightU ⟨1, 0⟩ 4 1).map strTryFromBytesCheck =
      some false ∧
    (byteSubGetterReadV2026 utfLeftG utfMemRightBad).map strTryFromBytesCheck =
      some true ∧
    (byteSubGetterReadV2026 utfRightG utfMemRightBad).map
      strTryFromBytesCheck = some false ∧
    (readV2026Bytes utfMemRightBad ⟨1, 0⟩ 4 1).map strTryFromBytesCheck =
      some false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `12`-byte `zerocopyPacketSpec` (`#[repr(C)] { hdr: u16, tail: [u8] }`,
`totalElems = 9`) holding `"abc"` at `[2, 5)` and `"€ABC"` at `[5, 11)`. -/
def utfPacketMem : V2026ByteMem :=
  { nextAllocId := 2
    allocs :=
      [ { allocId := 1
          alignBytes := 2
          mutability := .mut
          bytes :=
            [.init 0x00 none, .init 0x00 none,
             .init 0x61 none, .init 0x62 none, .init 0x63 none,
             .init 0xE2 none, .init 0x82 none, .init 0xAC none,
             .init 0x41 none, .init 0x42 none, .init 0x43 none,
             .init 0x00 none]
          live := true } ] }

/-- Padded `DstSplitAt` aliasing corrupts a valid UTF-8 `str` slice: on
`utfPacketMem` (`zerocopyPacketSpec`, `totalElems = 9`), splitting at
`l_len = 3` violates `.mut` validity (`paddingForElems = 1`), so writing the
left half `[0, 6)` overwrites byte `5` (`0xE2`, lead byte of `"€"`) and flips
`strTryFromBytesCheck` on the right half `[5, 11)` from `true` to `false`; at
`l_len = 4` (`DstSplitAtValid ... .mut` holds), writing `[0, 6)` preserves the
valid UTF-8 right half `[6, 11)` (`"ABC"` at `[8, 11)`). -/
theorem test_utf_mem_padded_splitAt_aliasing_corrupts_str :
    let left3 :=
      mkFieldSubLensV2026 1 0 0 (splitAtPrefixExtent zerocopyPacketSpec 3)
    let right3 :=
      mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 3)
        (splitAtSuffixExtent zerocopyPacketSpec 9 3)
    let rightG3 := ByteSubGetterV2026.ofSubLens right3 0
    let left4 :=
      mkFieldSubLensV2026 1 0 0 (splitAtPrefixExtent zerocopyPacketSpec 4)
    let right4 :=
      mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 4)
        (splitAtSuffixExtent zerocopyPacketSpec 9 4)
    let rightG4 := ByteSubGetterV2026.ofSubLens right4 0
    let payload6 : List AbstractByte :=
      [.init 0x00 none, .init 0x00 none, .init 0x61 none,
       .init 0x62 none, .init 0x63 none, .init 0x41 none]
    let bmAfter :=
      (writeV2026Bytes utfPacketMem ⟨left3.addr, left3.offset⟩ 2 payload6).getD
        utfPacketMem
    ¬ DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 3 ∧
    DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 4 ∧
    (byteSubGetterReadV2026 rightG3 utfPacketMem).map strTryFromBytesCheck =
      some true ∧
    writeV2026Bytes utfPacketMem ⟨left3.addr, left3.offset⟩ 2 payload6 =
      some bmAfter ∧
    (byteSubGetterReadV2026 rightG3 bmAfter).map strTryFromBytesCheck =
      some false ∧
    ByteSubLens.Separated left4 right4 ∧
    byteSubGetterReadV2026 rightG4 bmAfter =
      byteSubGetterReadV2026 rightG4 utfPacketMem := by
  have hSep4 :
      ByteSubLens.Separated
        (mkFieldSubLensV2026 1 0 0 (splitAtPrefixExtent zerocopyPacketSpec 4))
        (mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 4)
          (splitAtSuffixExtent zerocopyPacketSpec 9 4)) :=
    canary_splitAt_mut_exact_and_aliasing_oracle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hValid4 : DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 4 :=
    (canary_splitAt_mut_exact_and_aliasing_oracle.1 4
      (Nat.le_of_ble_eq_true rfl)).mpr hSep4
  exact ⟨canary_splitAt_mut_exact_and_aliasing_oracle.2.2.2.2.2.2.2.2.1,
    hValid4, rfl, rfl, rfl, hSep4, rfl⟩

/-- Use-after-free on the `str` buffer: after `deallocateV2026Stack`, every
read and write of the allocation fails, and a double free is rejected. -/
theorem test_utf_mem_use_after_free :
    (deallocateV2026Stack utfMem ⟨1, 0⟩).isSome = true ∧
    (∀ bmF, deallocateV2026Stack utfMem ⟨1, 0⟩ = some bmF →
      byteSubGetterReadV2026 utfRightG bmF = none ∧
      readV2026Bytes bmF ⟨1, 0⟩ 4 1 = none ∧
      writeV2026Bytes bmF ⟨1, 0⟩ 1 [.init 0x41 none] = none ∧
      deallocateV2026Stack bmF ⟨1, 0⟩ = none) ∧
    deallocateV2026Stack utfMem ⟨1, 1⟩ = none := by
  refine ⟨rfl, fun bmF hF => ?_, rfl⟩
  have hEq : deallocateV2026Stack utfMem ⟨1, 0⟩ = some
      ((deallocateV2026Stack utfMem ⟨1, 0⟩).getD utfMem) := rfl
  rw [hEq] at hF
  injection hF with hF'
  subst hF'
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A `4`-byte, `4`-aligned allocation next to the `str` buffer holding a
`char` image. -/
def charStack : V2026MemPlace × V2026ByteMem := allocV2026Stack utfMem 4 4

/-- Store a little-endian `4`-byte image into the `char` slot. -/
def charMemOf (img : List AbstractByte) : V2026ByteMem :=
  (writeV2026Bytes charStack.2 charStack.1 4 img).getD charStack.2

/-- Stage-1 `char` decode fed directly from `readV2026Bytes` on real
`V2026ByteMem`: `U+20AC` succeeds under BOTH `decodeTypedValueFromBytes` and
`decodeScalarLayoutBytesNoForge`, while surrogate, provenance-carrying, and
partially uninitialized memory images return `none` under BOTH decoders, and
the neighboring `"€"` `str` buffer stays intact. -/
theorem test_char_stage1_on_real_memory (layouts : LayoutTable)
    (idx : LayoutIdx) :
    let charTy : Ty := { kind := .char, layoutIdx := idx }
    let euroImg := encodeLittleEndianBytes 0x20AC 4 none
    let surrImg := encodeLittleEndianBytes 0xD800 4 none
    let provImg := encodeLittleEndianBytes 0x20AC 4 (some (7, 1))
    let uninitImg : List AbstractByte :=
      [.init 0xAC none, .uninit, .init 0 none, .init 0 none]
    charStack.1 = ⟨2, 0⟩ ∧
    (readV2026Bytes (charMemOf euroImg) ⟨2, 0⟩ 4 4).bind
      (decodeScalarLayoutBytesNoForge charScalarLayout) =
      some (.scalar ⟨0x20AC, 4⟩) ∧
    (readV2026Bytes (charMemOf euroImg) ⟨2, 0⟩ 4 4).bind
      (decodeTypedValueFromBytes defaultCodecFuel layouts charTy) =
      some (.scalar ⟨0x20AC, 4⟩) ∧
    (readV2026Bytes (charMemOf surrImg) ⟨2, 0⟩ 4 4).bind
      (decodeScalarLayoutBytesNoForge charScalarLayout) = none ∧
    (readV2026Bytes (charMemOf surrImg) ⟨2, 0⟩ 4 4).bind
      (decodeTypedValueFromBytes defaultCodecFuel layouts charTy) = none ∧
    (readV2026Bytes (charMemOf provImg) ⟨2, 0⟩ 4 4).bind
      (decodeScalarLayoutBytesNoForge charScalarLayout) = none ∧
    (readV2026Bytes (charMemOf provImg) ⟨2, 0⟩ 4 4).bind
      (decodeTypedValueFromBytes defaultCodecFuel layouts charTy) = none ∧
    (readV2026Bytes (charMemOf uninitImg) ⟨2, 0⟩ 4 4).bind
      (decodeScalarLayoutBytesNoForge charScalarLayout) = none ∧
    (readV2026Bytes (charMemOf uninitImg) ⟨2, 0⟩ 4 4).bind
      (decodeTypedValueFromBytes defaultCodecFuel layouts charTy) = none ∧
    byteSubGetterReadV2026 utfRightG (charMemOf euroImg) = some euroAbs := by
  intro charTy euroImg surrImg provImg uninitImg
  have hEqDec :=
    decodeTypedValueFromBytes_char_eq_decodeScalarLayoutBytesNoForge layouts idx
  have hReadE : readV2026Bytes (charMemOf euroImg) ⟨2, 0⟩ 4 4 = some euroImg :=
    rfl
  have hReadS : readV2026Bytes (charMemOf surrImg) ⟨2, 0⟩ 4 4 = some surrImg :=
    rfl
  have hReadP : readV2026Bytes (charMemOf provImg) ⟨2, 0⟩ 4 4 = some provImg :=
    rfl
  have hReadU :
      readV2026Bytes (charMemOf uninitImg) ⟨2, 0⟩ 4 4 = some uninitImg := rfl
  have hEuro :
      decodeScalarLayoutBytesNoForge charScalarLayout euroImg =
        some (.scalar ⟨0x20AC, 4⟩) :=
    (decodeScalarLayoutBytesNoForge_char_encode4 (u := 0x20AC)
      (Nat.le_of_ble_eq_true rfl)).trans rfl
  have hSurr :
      decodeScalarLayoutBytesNoForge charScalarLayout surrImg = none :=
    (decodeScalarLayoutBytesNoForge_char_encode4 (u := 0xD800)
      (Nat.le_of_ble_eq_true rfl)).trans rfl
  have hProv :
      decodeScalarLayoutBytesNoForge charScalarLayout provImg = none :=
    decodeScalarLayoutBytesNoForge_char_none_of_prov rfl
  have hUninit :
      decodeScalarLayoutBytesNoForge charScalarLayout uninitImg = none := rfl
  rw [hReadE, hReadS, hReadP, hReadU]
  exact ⟨rfl, hEuro, (hEqDec euroImg).trans hEuro,
    hSurr, (hEqDec surrImg).trans hSurr,
    hProv, (hEqDec provImg).trans hProv,
    hUninit, (hEqDec uninitImg).trans hUninit, rfl⟩

end CodecMemorySection

/-! ## 4. In-File Constructive Axiom & Zero-`._unsafe_rec` Gate

The `run_cmd` below first self-tests each detector on a known positive
sample and asserts the EXACT diagnostic message (`Classical.choice`,
`unsafe_rec` companion name, sparse-cases body reference, `Quot.sound` under a
`propext`-only bound, `unsafe` constant, `opaque`/compiled-`partial` constant,
and `axiom` declaration), then fails elaboration unless:
1. every constant of the `9` audited theory modules is safe, total, not an
   axiom or opaque, has no `._unsafe_rec` / sparse-cases companion in its
   name, type, or body, and depends only on `propext` (`Quot.sound` is
   additionally allowed in `TreeCertBridgeV2026` alone, pinned to an exact
   duplicate-free name allowlist plus `match_*` helpers); per-module theorem /
   definition / auxiliary counts and axiom sets are exact pins;
2. no transitive reachable constant has an `unsafe_rec` name, and no audited
   or test constant has an `unsafe_rec` companion or sparse-cases helper,
   following every `Anneal.*` constant reachable from them; the pre-existing
   base constants that do have one, and the base sparse-cases parents, are
   pinned exactly;
3. every constant of this test module depends only on `propext` and
   `Quot.sound`, with `Quot.sound` confined to an exact duplicate-free
   allowlist, at exact counts and axiom set; and EVERY user theorem (public,
   private, or nested) is in bijection with its exact axiom pin. -/

open Lean Elab Command Anneal.Backend.TreeCertBridgeV2026 in
run_cmd do
  let env ← getEnv
  let unsafeRecSuffix : String := "_" ++ "unsafe_rec"
  let sparseTag : String := "_" ++ "sparseCasesOn"
  let hasUnsafeRec (n : Name) : Bool :=
    (n.toString.splitOn unsafeRecSuffix).length > 1
  let isSparse (n : Name) : Bool := (n.toString.splitOn sparseTag).length > 1
  let hasTag (n : Name) : Bool := hasUnsafeRec n || isSparse n
  let sameSet (xs ys : List Name) : Bool :=
    xs.all ys.contains && ys.all xs.contains
  let checkNoDup (label : String) (xs : List Name) : CommandElabM Unit := do
    let mut seen : List Name := []
    for x in xs do
      if seen.contains x then
        throwError "audit: duplicate {label} entry {x}"
      seen := x :: seen
  let isMatchAuxOf (q c : Name) : Bool :=
    match c with
    | .str p s => p == q && s.startsWith "match_"
    | _ => false
  let forbidden : List Name :=
    [``Classical.choice, ``sorryAx, ``Lean.ofReduceBool, ``Lean.trustCompiler]
  let propextOnly : List Name := [``propext]
  let constructive : List Name := [``propext, ``Quot.sound]
  -- Exact `Quot.sound` allowlist in `TreeCertBridgeV2026` (`ITree.toPartial`).
  let bridgeQuotAllowed : List Name :=
    [ ``treeBlockOptGate_cut_transports_to_mirCallTree_toPartial,
      ``treeBlockOptGate_cut_transports_to_mirCallTree_toPartial_equiv,
      ``treeOrListBlockGate_cut_transports_to_mirCallTree_toPartial,
      ``unifiedBlockGate_cut_transports_to_mirCallTree_toPartial,
      ``u64_add_treeBlockOpt_cut_to_stepMirState,
      ``u64_add_treeBlockOpt_cut_to_stepMirState_wrapping,
      ``u64_sub_treeBlockOpt_cut_to_stepMirState,
      ``u64_sub_treeBlockOpt_cut_to_stepMirState_wrapping,
      ``u64_add_farkasMirGate_and_treeBlockOpt_to_stepMirState,
      ``u64_add_farkasMirGate_and_treeBlockOpt_wrapping_to_stepMirState,
      ``u64_add_natCutIdxGate_and_treeBlockOpt_to_stepMirState,
      ``u64_add_natCutIdxGate_and_treeBlockOpt_wrapping_to_stepMirState,
      ``u64_sub_farkasMirGate_and_treeBlockOpt_to_stepMirState,
      ``u64_sub_farkasMirGate_and_treeBlockOpt_wrapping_to_stepMirState,
      ``u64_sub_natCutIdxGate_and_treeBlockOpt_to_stepMirState,
      ``u64_sub_natCutIdxGate_and_treeBlockOpt_wrapping_to_stepMirState,
      ``u64_add_treeBlockOpt_cut_to_stepMirState_any_env,
      ``u64_add_treeBlockOpt_cut_to_stepMirState_wrapping_any_env,
      ``u64_sub_treeBlockOpt_cut_to_stepMirState_any_env,
      ``u64_sub_treeBlockOpt_cut_to_stepMirState_wrapping_any_env,
      ``canary_v2026_u64_add_farkas_and_treeBlockOpt,
      ``canary_v2026_u64_add_natCutIdx_and_treeBlockOpt,
      ``canary_v2026_u64_sub_farkas_and_treeBlockOpt,
      ``canary_v2026_u64_sub_natCutIdx_and_treeBlockOpt,
      ``canary_v2026_u64_checked_to_wrapping_treeBlockOpt,
      ``canary_v2026_u64_addNuw_to_addWrap_tree_asymmetric,
      ``canary_v2026_u64_subNuw_to_subWrap_tree_asymmetric,
      ``canary_v2026_wrapping_and_any_env_capstones,
      ``canary_v2026_capstones_inhabited,
      ``canary_cross_backend_mirRefines,
      ``neg_tree_u64_add_undischarged_guard_elision_unsound,
      ``neg_tree_u64_sub_undischarged_guard_elision_unsound ]
  checkNoDup "bridgeQuotAllowed" bridgeQuotAllowed
  -- Audit ONE constant: returns its kind (`1` theorem, `2` definition, `0`
  -- other) and its axioms.
  let auditConst (loc : String) (allowed : List Name) (c : Name)
      (ci : ConstantInfo) : CommandElabM (Nat × List Name) := do
    if hasTag c then
      throwError "audit: forbidden companion name {c} in {loc}"
    for u in ci.type.getUsedConstants do
      if hasTag u then throwError "audit: type of {c} in {loc} uses {u}"
    if let some v := ci.value? then
      for u in v.getUsedConstants do
        if hasTag u then throwError "audit: body of {c} in {loc} uses {u}"
    if ci.isUnsafe || ci.isPartial then
      throwError "audit: unsafe or partial constant {c} in {loc}"
    let kind : Nat ← match ci with
      | .axiomInfo _ => throwError "audit: forbidden axiom {c} in {loc}"
      | .opaqueInfo _ => throwError "audit: forbidden opaque {c} in {loc}"
      | .thmInfo _ => pure 1
      | .defnInfo _ => pure 2
      | _ => pure 0
    let axs := (← liftCoreM <| Lean.collectAxioms c).toList
    for a in axs do
      if forbidden.contains a || hasTag a then
        throwError "audit: {c} in {loc} depends on {a}"
      unless allowed.contains a do
        throwError "audit: {c} in {loc} uses axiom {a} (all={axs})"
    return (kind, axs)
  -- Detector self-test: `auditConst` must REJECT a known positive sample for
  -- each fault class WITH THE EXPECTED DIAGNOSTIC FRAGMENT, so one detector
  -- (e.g., `isUnsafe`) cannot silently mask a regression in another (`hasTag`).
  let selfTest (label expectedFrag : String) (allowed : List Name)
      (c : Name) : CommandElabM Unit := do
    let some ci := env.find? c
      | throwError "audit self-test: sample {c} ({label}) is missing"
    let matched ← try
        let _ ← auditConst "self-test" allowed c ci
        pure (some "did not throw")
      catch e =>
        let msg ← e.toMessageData.toString
        if (msg.splitOn expectedFrag).length > 1 then
          pure none
        else
          pure (some s!"wrong error: {msg}")
    if let some err := matched then
      throwError "audit self-test: {label} detector failed on {c} ({err})"
  selfTest "Classical.choice" "depends on Classical.choice" constructive
    ``Classical.em
  selfTest "unsafe_rec companion" "forbidden companion name" constructive
    (Name.str ``Anneal.FarkasMirCert.evalNatLinExpr unsafeRecSuffix)
  selfTest "sparse-cases reference" sparseTag constructive
    ``Anneal.Backend.evalBinaryPoison.match_1
  selfTest "Quot.sound in a pure module" "uses axiom Quot.sound" propextOnly
    ``treeBlockOptGate_cut_transports_to_mirCallTree_toPartial
  selfTest "unsafe declaration" "unsafe or partial constant" constructive
    ``unsafeCast
  selfTest "opaque/partial declaration" "forbidden opaque" constructive
    ``Lean.Elab.Command.elabCommand
  selfTest "axiom declaration" "forbidden axiom" constructive ``propext
  -- Audit EVERY constant of a module with exact count, axiom-set, and
  -- optional `Quot.sound` name-allowlist pins.
  let auditModule (mod : Name) (allowed expected quotAllow : List Name)
      (expThms expDefs expOther expQuotMatch : Nat) : CommandElabM String := do
    let some idx := env.getModuleIdx? mod
      | throwError "audit: module {mod} is not imported"
    let mut nThm : Nat := 0
    let mut nDef : Nat := 0
    let mut nOther : Nat := 0
    let mut quotActual : List Name := []
    let mut quotMatch : Nat := 0
    let mut used : List Name := []
    for c in env.header.moduleData[idx]!.constNames do
      let some ci := env.find? c
        | throwError "audit: {c} of {mod} is not in the environment"
      let (kind, axs) ← auditConst mod.toString allowed c ci
      if axs.contains ``Quot.sound then
        if quotAllow.contains c then
          quotActual := c :: quotActual
        else if quotAllow.any (fun q => isMatchAuxOf q c) then
          quotMatch := quotMatch + 1
        else
          throwError "audit: unexpected Quot.sound in {mod}: {c}"
      for a in axs do
        unless used.contains a do used := a :: used
      if kind == 1 then nThm := nThm + 1
      else if kind == 2 then nDef := nDef + 1
      else nOther := nOther + 1
    for q in quotAllow do
      unless quotActual.contains q do
        throwError "audit: stale quotAllow entry {q} in {mod}"
    if quotMatch != expQuotMatch then
      throwError "audit: {mod} quot match helpers drift: {quotMatch}"
    if nThm != expThms || nDef != expDefs || nOther != expOther then
      throwError
        "audit: {mod} count drift: thms={nThm}, defs={nDef}, aux={nOther}"
    unless sameSet used expected do
      throwError "audit: {mod} uses axioms {used}, expected {expected}"
    return s!"{mod}: {nThm} thms, {nDef} defs, {nOther} aux, axioms={used}"
  let r1 ← auditModule `Anneal.Backend.TreeCert.Data propextOnly
    propextOnly [] 32 60 8 0
  let r2 ← auditModule `Anneal.Backend.TreeCert propextOnly
    propextOnly [] 112 204 37 0
  let r3 ← auditModule `Anneal.Backend.TreeCert.Canaries propextOnly
    propextOnly [] 15 26 0 0
  let r4 ← auditModule `Anneal.Backend.TreeCertBridgeV2026 constructive
    constructive bridgeQuotAllowed 209 263 20 2
  let r5 ← auditModule `Anneal.Framework.AssuranceConservation
    propextOnly propextOnly [] 274 501 80 0
  let r6 ← auditModule `Anneal.Framework.AssuranceConservation.Canaries
    propextOnly propextOnly [] 51 106 0 0
  let r7 ← auditModule `Anneal.Codec.Utf.Canaries propextOnly
    propextOnly [] 224 215 5 0
  let r8 ← auditModule `Anneal.RepAlgebra.MemoryBridgeV2026 propextOnly
    propextOnly [] 125 132 6 0
  let r9 ← auditModule `Anneal.RepAlgebra.Canaries propextOnly
    propextOnly [] 19 34 0 0
  -- Transitive `unsafe_rec` / sparse-cases audit over every `Anneal.*`
  -- constant reachable from the audited modules and this test module.
  let theoryMods : List Name :=
    [ `Anneal.Backend.TreeCert.Data, `Anneal.Backend.TreeCert,
      `Anneal.Backend.TreeCert.Canaries, `Anneal.Backend.TreeCertBridgeV2026,
      `Anneal.Framework.AssuranceConservation,
      `Anneal.Framework.AssuranceConservation.Canaries,
      `Anneal.Codec.Utf.Canaries, `Anneal.RepAlgebra.MemoryBridgeV2026,
      `Anneal.RepAlgebra.Canaries ]
  let mut work : List Name := []
  for m in theoryMods do
    let some idx := env.getModuleIdx? m
      | throwError "audit: module {m} is not imported"
    for c in env.header.moduleData[idx]!.constNames do
      work := c :: work
  for (c, _) in env.constants.map₂.toList do
    if env.contains (Name.str c unsafeRecSuffix) then
      throwError "audit: test constant {c} has a companion"
    work := c :: work
  let mut visited : NameSet := {}
  let mut annealTransitive : Nat := 0
  let mut baseCompanions : List Name := []
  let mut baseSparse : List (Name × Nat) := []
  while !work.isEmpty do
    match work with
    | [] => pure ()
    | n :: rest =>
      work := rest
      if visited.contains n then
        pure ()
      else
        visited := visited.insert n
        if hasUnsafeRec n then
          throwError "audit: transitive forbidden unsafe_rec {n}"
        let modOf : Option Name :=
          match env.getModuleIdxFor? n with
          | none => none
          | some idx => some env.header.moduleNames[idx.toNat]!
        let owned : Bool :=
          match modOf with
          | none => true
          | some m => theoryMods.contains m
        if isSparse n then
          if owned then
            throwError "audit: audited sparse-cases helper {n}"
          let p := n.getPrefix
          baseSparse :=
            match baseSparse.find? (fun e => e.1 == p) with
            | none => (p, 1) :: baseSparse
            | some _ =>
              baseSparse.map (fun e => if e.1 == p then (p, e.2 + 1) else e)
        let inAnneal : Bool :=
          match modOf with
          | none => true
          | some m => m.getRoot == `Anneal
        if inAnneal then
          annealTransitive := annealTransitive + 1
          if env.contains (Name.str n unsafeRecSuffix) then
            if owned then
              throwError "audit: audited constant {n} has a companion"
            baseCompanions := n :: baseCompanions
          if let some ci := env.find? n then
            for u in ci.type.getUsedConstants do
              if !visited.contains u then work := u :: work
            if let some v := ci.value? then
              for u in v.getUsedConstants do
                if !visited.contains u then work := u :: work
  let expectedBaseCompanions : List Name :=
    [ ``Anneal.FarkasMirCert.checkNatSpecWitness,
      ``Anneal.FarkasMirCert.checkNatSpecFalsifies,
      ``Anneal.FarkasMirCert.checkIntSpecWitness,
      ``Anneal.FarkasMirCert.checkIntSpecFalsifies,
      ``Anneal.FarkasMirCert.evalNatLinExpr,
      ``Anneal.FarkasMirCert.evalIntLinExprSInt,
      ``Anneal.FarkasMirCert.listLookup?,
      ``Anneal.Mir.OverflowTrapRefinement.runMirSteps,
      ``Anneal.BitValidity.zeroInitBytes,
      ``Anneal.BitValidity.allBytesInitialized,
      ``Anneal.PureLift.SpatialMemV2026.replaceV2026Alloc,
      ``Anneal.PureLift.SpatialMemV2026.findV2026Alloc ]
  checkNoDup "expectedBaseCompanions" expectedBaseCompanions
  unless sameSet baseCompanions expectedBaseCompanions do
    throwError "audit: base constants with companions: {baseCompanions}"
  let expectedBaseSparse : List (Name × Nat) :=
    [ (``Anneal.LinearArith.stepCutWith, 1),
      (``Anneal.LinearArith.stepCut, 1),
      (``Anneal.LinearArith.boolXor, 2),
      (``Anneal.FarkasMirCert.checkFarkasMirGoal, 4),
      (``Anneal.FarkasMirCert.natLinSpecBeq, 2),
      (``Anneal.Mir.OverflowTrapRefinement.MirOutcomeRefines, 2),
      (``Anneal.Mir.OverflowTrapRefinement.MirExactOutcomeRefines, 2),
      (``Anneal.Backend.hasAddNoOverflowFact, 1),
      (``Anneal.Backend.hasSubNoUnderflowFact, 1),
      (``Anneal.Backend.hasLtPow2BoundFact, 1),
      (``Anneal.Backend.RelKind.beq, 1),
      (``Anneal.Backend.evalSsaOp, 2),
      (``Anneal.Backend.evalBinaryPoison, 1),
      (``Anneal.Backend.GuardCond.beq, 4),
      (``Anneal.Backend.SsaOp.beq, 13),
      (``Anneal.Hybrid.OracleGrade.licenses, 2),
      (``Anneal.BitValidity.tyAlignmentBytes, 5),
      (``Anneal.Codec.Utf.isReadyUtf8State, 1) ]
  unless baseSparse.length == expectedBaseSparse.length &&
      expectedBaseSparse.all (fun e => baseSparse.contains e) do
    throwError "audit: base sparse-cases helpers drift: {baseSparse}"
  -- Sweep every constant of this test module with an exact `Quot.sound`
  -- allowlist (plus their compiler-generated `match_*` auxiliaries).
  let testQuotAllowed : List Name :=
    [ ``test_treeCert_two_gate_v2026_capstones,
      ``test_treeCert_unproven_and_undischarged_negatives ]
  checkNoDup "testQuotAllowed" testQuotAllowed
  let mut testThms : Nat := 0
  let mut testDefs : Nat := 0
  let mut testOther : Nat := 0
  let mut testUsed : List Name := []
  let mut testQuotActual : List Name := []
  for (c, ci) in env.constants.map₂.toList do
    let (kind, axs) ← auditConst "the test module" constructive c ci
    if axs.contains ``Quot.sound then
      if testQuotAllowed.contains c then
        testQuotActual := c :: testQuotActual
      else if !testQuotAllowed.any (fun q => isMatchAuxOf q c) then
        throwError "audit: unexpected Quot.sound in test {c} (axs={axs})"
    for a in axs do
      unless testUsed.contains a do testUsed := a :: testUsed
    if kind == 1 then testThms := testThms + 1
    else if kind == 2 then testDefs := testDefs + 1
    else testOther := testOther + 1
  for tq in testQuotAllowed do
    unless testQuotActual.contains tq do
      throwError "audit: stale testQuotAllowed entry {tq}"
  if testThms != 55 || testDefs != 69 || testOther != 0 then
    throwError
      "audit: test drift: thms={testThms}, defs={testDefs}, aux={testOther}"
  unless sameSet testUsed constructive do
    throwError
      "audit: test module uses axioms {testUsed}, expected {constructive}"
  -- Exact axiom sets of EVERY user theorem of this module (public or private).
  let expectAxioms (expected : List Name) (cs : List Name) :
      CommandElabM Unit := do
    for c in cs do
      let axs := (← liftCoreM <| Lean.collectAxioms c).toList
      unless sameSet axs expected do
        throwError "audit: {c} uses axioms {axs}, expected {expected}"
  let zeroAxiomPins : List Name :=
    [ ``test_repAlgebra_core_oracles,
      ``test_utf_mem_use_after_free,
      ``utf8SliceSpec_valid,
      ``allCallsSound_mem,
      ``nat_ne_of_beq_false_t ]
  let propextPins : List Name :=
    [ ``test_treeCert_scale262_515_rfl,
      ``test_treeCert_scale262_515_sound_and_unified,
      ``test_treeCert_neg1_to_neg3_with_controls,
      ``test_treeCert_neg4_to_neg6_gate_rejections,
      ``test_treeCert_withFallback_padding,
      ``test_treeCert_cross_backend_gates,
      ``test_assurance_suite1_vacuous_callees,
      ``test_assurance_suite2_boundary,
      ``test_assurance_suite3_simProvenance,
      ``test_assurance_suite4_5_inPlaceCertGate,
      ``test_assurance_suite6_envelope_spine,
      ``treeJobCertifiedGate_bounded_sound,
      ``encodeTreeJobCall_inj,
      ``encodeTreeJobCallPerm_inj,
      ``treeCertGate_checkCalls_sound,
      ``treeJobCallsPre,
      ``test_treeCertGate_dischargeFromPortfolios_coreVerified,
      ``test_treeCertGate_coreVerified_implies_treeBlockOptGate,
      ``test_treeCertGate_every_env_complete_and_exact,
      ``test_treeCertGate_symbolic_discharge_and_pre_necessity,
      ``test_treeCertGate_symbolic_wrong_output_never_discharged,
      ``test_treeCertGate_anti_laundering_witnesses_inhabited,
      ``test_treeCertGate_anti_laundering,
      ``test_utf_scalar_split_get_utf16,
      ``test_utf_stage1_char_and_traits,
      ``test_repAlgebra_splitAt_aliasing_and_lifecycle,
      ``test_utf_mem_split_matches_separated_lenses,
      ``test_utf_mem_left_write_frames_right_str,
      ``test_utf_mem_right_write_frames_left_str,
      ``test_utf_mem_concrete_writes,
      ``test_utf_mem_padded_splitAt_aliasing_corrupts_str,
      ``test_char_stage1_on_real_memory ]
  let allPinned := zeroAxiomPins ++ propextPins ++ testQuotAllowed
  checkNoDup "axiom pins" allPinned
  expectAxioms [] zeroAxiomPins
  expectAxioms propextOnly propextPins
  expectAxioms constructive testQuotAllowed
  -- Coverage bijection: EVERY user theorem defined in this file (public,
  -- `private`, nested, or root-level) carries an exact pin, and `allPinned`
  -- contains ZERO foreign or stale entries (`nPinned == allPinned.length`).
  let mut nPinned : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    let userName : Name := (Lean.privateToUserName? c).getD c
    let isUserThm : Bool :=
      match ci, userName with
      | .thmInfo _, .str p s =>
        -- Only compiler-generated equation lemmas (`eq_<n>` / `eq_def`) of an
        -- existing constant are exempt; a user theorem dotted under a
        -- definition (e.g. `treeCertGate.lemma`) is NOT exempt.
        let parentIsConst : Bool :=
          env.contains p || env.contains (Lean.mkPrivateName env p)
        let isEqnLemma : Bool :=
          parentIsConst && (s == "eq_def" || s.startsWith "eq_")
        !s.startsWith "_" && !isEqnLemma
      | _, _ => false
    if isUserThm then
      unless allPinned.contains c do
        throwError "audit: user theorem {c} has no exact axiom pin"
      nPinned := nPinned + 1
  if nPinned != allPinned.length then
    throwError "audit: pin drift: {nPinned} != {allPinned.length}"
  let rT :=
    s!"test module: {testThms} thms, {testDefs} defs, {testOther} aux, " ++
    s!"axioms={testUsed}, userPinned={nPinned}, selfTests=7, " ++
    s!"bridgeQuot={bridgeQuotAllowed.length}+2m, " ++
    s!"annealTransitive={annealTransitive}, " ++
    s!"baseCompanions={baseCompanions.length}, " ++
    s!"baseSparseParents={baseSparse.length}"
  let report :=
    "\n  ".intercalate [r1, r2, r3, r4, r5, r6, r7, r8, r9, rT]
  logInfo m!"ALL 10 MODULES AUDITED CLEAN:\n  {report}"

end Anneal.Mir.TreeCertAssuranceAndCodecBridgeTests
