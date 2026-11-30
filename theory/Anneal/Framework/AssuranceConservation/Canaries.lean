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
import Init.Data.List.Basic
import Init.Data.Option.Basic
import Anneal.Hybrid
import Anneal.InitLemmas
import Anneal.Framework.StepWp
import Anneal.Framework.AssuranceConservation

/-!
# Positive and Negative Soundness Canaries
(`Anneal.Framework.AssuranceConservation.Canaries`)

Exercises every conservation law and counterexample rejection in
`Anneal.Framework.AssuranceConservation`:

1. **Vacuous, unadmitted, and external callee counterexamples
   (`AdmittedTotalBody`):** Proves two-sidedly that a silent-stuck model
   satisfies `EnvelopeTheorem` for `impossibleTotalContract` without
   `ModelTotal`, and that unadmitted-program, unadmitted-body, and external-body
   stuck models **vacuously satisfy `ModelTotal`**, while `AdmittedTotalBody`
   and `AttributedSimLinkTheorem` reject every one of them.
2. **Boundary grade-laundering, reference-pinning, `.forwardSim` termination
   disclosure, & abort-remapping `liftEffects` counterexamples
   (`BoundaryRefOracle`, `withAttributedBoundary`,
   `withAttributedBoundaryLedger`, `boundaryClaimShapeGaps`,
   `oracleGradeMeet`):** Proves that empty
   (`produces := False, diverges := False`) reference oracles are rejected by
   `BoundaryForwardSimBridge` across **all** guest models `M`, and that stuck
   (`¬ ModelTotal M`) or unadmitted guest models are forced to `.unbridged`
   across **all** `isPinnedRef`, `tr`, and `BoundaryBridgeKind`; proves that
   under `noPinnedBoundaryRef` **every** boundary transform and
   `BoundaryBridgeKind` is forced to `.unbridged`; proves that against an
   independently specified pinned `hostOptionRefOracle`, `trapToOptionTransform`
   is forced to `.unbridged` across **every** `BoundaryBridgeKind` (blocking
   self-referential `remap ∘ M.produces` laundering); proves that under
   `noRing0PinnedBoundary` every caller boundary adapter emits
   `.boundaryAdapter` and blocks `.coreVerified`; proves `.unbridged` guest gap
   retention, `.forwardSim` termination disclosures, abort-remapping
   `liftEffects` bounds, and composite two-oracle conservation + direct
   reference-relation transfer under `faithfulTagTransform`.
3. **Multi-hop cross-language conservation & pinned vs. caller-adapter
   provenance (`SimProvenance`, `withAttributedSimAdapter`,
   `AttributedSimLinkTheorem`, `AttributedTwoHopLinkTheorem`):** Constructs a
   3-node (`2`-hop) call chain anchored on `zerocopy`'s
   `layout::add_scaled_metadata` (`zerocopy/src/layout.rs:1874`), proving that
   under `noRing0PinnedSim` `.ring0Pinned` is uninhabited and **every** valid
   `SimProvenance` (including degenerate constant-return `degenConstReturnSim`
   and unpinned local `mkIdSimConv`) emits `.simAdapter` and is universally
   blocked from `.coreVerified`, while an explicit root-pinned predicate
   `(· = sim)` permits `.coreVerified` for the pinned convention yet still
   rejects `degenConstReturnSim`, plus 2-hop `.subsetHyper` laundering
   rejection, safety-only abort rejection, and `existsWitness` caller rejection.
4. **Call-site-bound `InPlaceCertGate` delta conservation & `GateProvenance`
   pinning on `layout::add_scaled_metadata` (`noRing0PinnedGate`,
   `GateProvenance`, `GateObligation`, `inPlaceGateCheckCalls`,
   `eraseOneExtAssumption`, `batchAssumption_inj`):** Exercises a multi-call
   `GateObligation` (`calls = [((64, 12, 8), 160), ((32, 4, 8), 64)]`), proving
   exact `AssuredObligation` proof coupling and `.coreVerified` upgrade under
   `(· = zcAddScaledGate)` when all recorded calls are certified and
   `restPlugins = []`, universal non-erasure and `.coreVerified` blocking under
   `noRing0PinnedGate` (including a cross-type forged `Unit × Unit` gate whose
   `batchAssumption` collides with an uncertified call), same-type
   permuted-encoder non-erasure and cross-gate anti-spoofing rejection under
   `(· = zcAddScaledGate)` and on `callBatchId` reuse (`True`, single-call
   `[(call1, 160)]`, or altered `goalDigest`), duplicate `.opGate`
   preservation, fail-closed rejection of single-point witnesses (`[1]`), bad
   outputs, oversized witnesses, and mismatched `callBatchId`s, constructive
   refutation of unrecorded external calls, and `AllCallsPre` rejection of
   overflowing inputs.
5. **`Anneal.Hybrid.CertifiedGate` bridge on `layout::add_scaled_metadata`
   (`InPlaceCertGate.toCertifiedGate`, `InPlaceCertGate.ofCertifiedGate`,
   `inPlaceGateCheckCalls_cons_of_certGateCut`, `EvalGateCallsOk`,
   `FirstAcceptedCallsOk`, `firstAcceptedWitnesses`,
   `certifiedGate_discharge_conserves_delta`,
   `certifiedGate_firstAcceptedWitnesses_discharge_conserves_delta`,
   `certifiedGate_firstAcceptedWitnesses_discharge_conserves_split`,
   `GateObligation.dischargeFromPortfolios`,
   `certifiedGate_oversized_witness_preserves_ledger`,
   `certifiedGate_pinned_solo_coreVerified_implies_evalGateCallsOk`,
   `ofCertifiedGate_tampered_preserves_pinned_assumption`,
   `extSemSpec_ratchet_pointwise_and_mask`):** Proves that `zcAddScaledGate`
   round-trips through its underlying `Anneal.Hybrid.CertifiedGate`, that
   per-call `BoolCertCut`s compose into multi-call batch cuts and project back
   to `EvalGateCallsOk` / `AllCallsSound`, that `Anneal.Hybrid.evalGate`,
   `toOption`, `firstAccepted` portfolios (skipping trapped, oversized, and
   wrong candidates, and failing closed on missing, extra, empty, or
   output-mismatched portfolios, including end-to-end via
   `GateObligation.dischargeFromPortfolios`), and `withFallback` all agree with
   `addScaledMetadataSpec` and drive exact `.coreVerified` upgrades and
   fail-closed oversized-witness, boundary-gap, and tainted-run rejections,
   that deterministic `HybridRefines` ratchets preserve exact outputs and
   `EffectMask.le`, and that tampering with ANY axis (`opId`, `coneSha256`,
   `encodeCall` colliding on a false call, or `maxWitness` / `wSize` / `check`
   in `CertifiedGate`, `ofCertifiedGate_eq_iff`) confers no pinning and never
   reaches `.coreVerified`, backed by concrete `.callerGate` obligations on
   every tampered gate. `dischargeFromPortfolios` keeps the cross-gate,
   `.callerGate`, solo-ledger (closing back to `FirstAcceptedCallsOk` and
   `EvalGateCallsOk`), split-ledger, taint-preservation, and boundary-gap laws:
   a `.callerGate` obligation on the genuine gate stays blocked from the same
   portfolios that upgrade the pinned obligation, and no portfolio untaints a
   tainted ledger or erases a boundary gap.
6. **Envelope spine arms not reached by suites 1-5 (`RefutationEntry`,
   `BodyRefutesUB`, `mkLegacyEnvelope`, `LegacyBodySatisfied`,
   `NonVacuousEntry`, `BodySatisfiesStub`, `StubRealizable`, `NoDupStrings`):**
   Proves two-sidedly that `EnvelopeTheorem` accepts an existential UB
   refutation under a `.biFaultEquiv` grade with `ClaimShape.existsWitness`
   declared and a faulting entry witness, rejects it for **every** gap ledger
   under a one-way `.forwardSim` grade, without the claim shape, on a
   never-faulting model, when `witnessPre` excludes the fault, when an `unsafe`
   body's `safetyPre` marks the fault as caller misuse, or on an external body
   (`bodyIsExternal = true`), while ignoring `safetyPre` on safe bodies; that
   it accepts a legacy `Specs` envelope with `.rawLegacySpec` disclosed and
   enforces `safetyFn` gating (applied only on `unsafe` bodies), `wellFormed`,
   `forallSafety`, `bodyIsExternal = false`, and `propertyFn`; that
   `NonVacuousEntry` rejects contradictory preconditions unless
   `requireInhabited = false` with `.waivedInhabitation` disclosed; that
   `BodySatisfiesStub` and `StubRealizable` reject local bodies, missing
   `.assumedExternalCallee` disclosures, and unrealizable external stubs while
   accepting realizable disclosed external stubs; and that `NoDupStrings`
   rejects both duplicate identities across `entries` and `refutations` (with a
   positive control showing the entry alone is accepted) and empty identities
   (with a positive control under the non-empty identity).
-/

namespace Anneal.Framework.AssuranceConservation.Canaries

open Anneal.Hybrid Anneal.InitLemmas Anneal.Framework.StepWp
open Anneal.Framework.AssuranceConservation

theorem str_nonEmpty_of_beq_false {s : String}
    (h : (s == "") = false) : s ≠ "" := by
  intro hEq
  rw [hEq] at h
  cases h

theorem str_ne_of_beq_false {a b : String}
    (h : (a == b) = false) : a ≠ b := by
  intro hEq
  rw [hEq, beq_self_eq_true b] at h
  cases h

theorem not_mem_cons {α : Type} {x y : α} {ys : List α}
    (hNe : x ≠ y) (hTl : ¬ (x ∈ ys)) (hMem : x ∈ y :: ys) : False := by
  cases hMem with
  | head _ => exact hNe rfl
  | tail _ h => exact hTl h

/-! ## 1. Vacuous, Unadmitted, and External Callee Counterexample Canaries -/

/-- Defective execution model whose operational relation forgot an arm
(`produces := False`, `diverges := False`, `wellFormed := True`). -/
def mkStuckCalleeModel (pid fnId : String)
    (progAdm bodyAdm isExt : Bool) :
    ExecutionModel Unit Unit Unit Nat Nat Unit where
  profileId        := pid
  oracleGrade      := .unbridged pid
  programAdmitted  := fun _ => progAdm
  bodyAdmitted     := fun _ _ => bodyAdm
  isPartialScope   := fun _ => false
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some ()
    | _ + 1 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => fnId
  bodyIsUnsafe     := fun _ => false
  bodyIsExternal   := fun _ => isExt
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := []
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ _ => True
  produces         := fun _ _ _ => False
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

def stuckImpossibleEntry : VerifiedEntry Unit Nat Nat Unit where
  identity         := "c_checked_mul_add"
  sig              := ()
  contract         := impossibleTotalContract Nat Nat Unit
  requireInhabited := true

/-- Two-sided `AdmittedTotalBody` anti-vacuity canary:
1. *Sensitivity:* Admitted `mkStuckCalleeModel ... true true false` satisfies
   `EnvelopeTheorem` on `impossibleTotalContract`; meanwhile, flipping
   `programAdmitted := false`, `bodyAdmitted := false`, or
   `bodyIsExternal := true` makes `ModelTotal` hold **vacuously**!
2. *Guard blocks all four:* `AdmittedTotalBody` rejects all four defective
   models (`¬ AdmittedTotalBody ... () 0 ()`). -/
theorem canary_admittedTotalBody_rejects_all_vacuous_callees :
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
    ¬ AdmittedTotalBody mExternal () 0 () := by
  intro mAdmittedStuck mUnadmProg mUnadmBody mExternal
  have hStuckEnv :
      EnvelopeTheorem
        (mkEnvelope mAdmittedStuck () [stuckImpossibleEntry] [] []
          [.forallSafety, .termination] [.unbridgedSemantics "stuck_c"]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ =>
        exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun _ h => h), (fun _ _ h => False.elim h),
          (fun _ h => False.elim h), (fun _ h => False.elim h)⟩
    · intro _ hMem; cases hMem
    · intro _ hMem; cases hMem
    · intro defId _ hAt
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hTotUnadmProg : ModelTotal mUnadmProg :=
    fun _ _ _ _ hP => nomatch hP
  have hTotUnadmBody : ModelTotal mUnadmBody :=
    fun _ _ _ _ _ _ hB => nomatch hB
  have hTotExt : ModelTotal mExternal :=
    fun _ _ _ _ _ _ _ hE => nomatch hE
  have hRejStuck : ¬ AdmittedTotalBody mAdmittedStuck () 0 () := by
    intro hAdm
    cases hAdm.executes_or_diverges (q := 0) True.intro True.intro with
    | inl hOut =>
      cases hOut with
      | intro _ hFalse => exact hFalse
    | inr hDiv => exact hDiv
  exact ⟨hStuckEnv,
    hTotUnadmProg,
    hTotUnadmBody,
    hTotExt,
    hRejStuck,
    not_admittedTotalBody_of_program_unadmitted mUnadmProg () 0 () rfl,
    not_admittedTotalBody_of_body_unadmitted mUnadmBody () 0 () rfl,
    not_admittedTotalBody_of_external mExternal () 0 () rfl⟩

/-! ## 2. `withAttributedBoundary` & `oracleGradeMeet` Laundering Canaries -/

def demoGuestEval (q : Nat) : TerminalOutcome Nat Nat :=
  match q with
  | 0 => .returned 42 7
  | _ + 1 => .aborted 9

/-- Bridged guest model (`oracleGrade := .biFaultEquiv "lean_miri_v1"`). -/
def bridgedGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat where
  profileId        := "mir_v1"
  oracleGrade      := .biFaultEquiv "lean_miri_v1"
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => false
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some ()
    | _ + 1 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => "guest_fn"
  bodyIsUnsafe     := fun _ => false
  bodyIsExternal   := fun _ => false
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := [.unverifiedDownstream "llvm_codegen"]
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ _ => True
  produces         := fun _ q out => demoGuestEval q = out
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

theorem bridgedGuestModel_admittedTotal :
    AdmittedTotalBody bridgedGuestModel () 0 () where
  program_admitted := rfl
  body_at          := rfl
  body_admitted    := rfl
  not_external     := rfl
  model_total      := fun _ _ _ q _ _ _ _ _ _ => Or.inl ⟨demoGuestEval q, rfl⟩

/-- Independently specified host FFI reference oracle (defined directly by
specification on `q`, without referencing `demoGuestEval` or `remap`): `q = 0`
returns `(some 42, 7)` and `q = n + 1` aborts at memory state `9`. -/
def hostOptionRefOracle :
    BoundaryRefOracle Unit Nat (Option Nat) Nat where
  oracleId := "host_ffi_oracle_v1"
  produces := fun _ q out' =>
    match q with
    | 0 => out' = .returned (some 42) 7
    | _ + 1 => out' = .aborted 9
  diverges := fun _ _ => False
  faultsUB := fun _ _ => False

/-- Unbridged guest model (`oracleGrade := .unbridged "mir_profile_v2"`) whose
`modelGaps` does NOT explicitly list `.unbridgedSemantics "mir_profile_v2"`. -/
def unbridgedGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { bridgedGuestModel with
    profileId   := "mir_profile_v2"
    oracleGrade := .unbridged "mir_profile_v2" }

theorem unbridgedGuestModel_admittedTotal :
    AdmittedTotalBody unbridgedGuestModel () 0 () where
  program_admitted := rfl
  body_at          := rfl
  body_admitted    := rfl
  not_external     := rfl
  model_total      := fun _ _ _ q _ _ _ _ _ _ => Or.inl ⟨demoGuestEval q, rfl⟩

/-- Two-sided boundary grade-laundering, reference-pinning, empty-oracle,
stuck/unadmitted guest, and `.boundaryAdapter` provenance canary:
1. Empty reference oracles (`produces := False, diverges := False`) are
   universally **rejected** by `BoundaryForwardSimBridge` across **all** guest
   models `MAny`, transforms `tr`, and `oid`, and stuck (`stuckBridgedGuest`) or
   unadmitted (`unadmBridgedGuest`) guest models are forced to `.unbridged`
   across **all** `isPinnedRef`, `tr`, and `BoundaryBridgeKind`.
2. Outside a root-pinned reference (`noPinnedBoundaryRef`), **every** `tr` and
   **every** `kind` satisfying `BoundaryBridgeValid` is forced to `.unbridged`.
3. Against the pinned `hostOptionRefOracle`
   (`isPinnedRef := (· = hostOptionRefOracle)`), `trapToOptionTransform` is
   forced to `.unbridged` across **every** `BoundaryBridgeKind` (blocking even
   self-referential `selfRef := tr.remap ∘ M.produces` laundering!), downgrading
   `oracleGrade` to `.unbridged` and forcing `.unbridgedSemantics "wasm_trap"`,
   `.unverifiedDownstream "wasm_trap"`, and
   `.unverifiedDownstream "llvm_codegen"` into `modelGaps`.
4. Wrapping `unbridgedGuestModel` retains `.unbridgedSemantics "mir_profile_v2"`
   even when `adapterId = "mir_profile_v2"`, with zero `profileId` collision.
5. Under `noRing0PinnedBoundary`, **every** valid `BoundaryProvenance` records a
   `.boundaryAdapter` `ExtAssumption` in `effectivePlugins` and blocks
   `.coreVerified`. -/
theorem canary_boundary_forbids_laundering_and_retains_guest_gaps :
    let tr := trapToOptionTransform Nat "wasm_trap"
    let wBridged := withUnbridgedBoundary tr bridgedGuestModel
    let trCollide := trapToOptionTransform Nat "mir_profile_v2"
    let wUnbridged := withUnbridgedBoundary trCollide unbridgedGuestModel
    let stuckBridgedGuest : ExecutionModel Unit Unit Unit Nat Nat Nat :=
      { bridgedGuestModel with
        produces := fun _ _ _ => False
        diverges := fun _ _ => False }
    let unadmBridgedGuest : ExecutionModel Unit Unit Unit Nat Nat Nat :=
      { bridgedGuestModel with
        programAdmitted := fun _ => false }
    let selfRef : BoundaryRefOracle Unit Nat (Option Nat) Nat :=
      { oracleId := "host_ffi_oracle_v1"
        produces := fun ep q out' =>
          ∃ out, bridgedGuestModel.produces ep q out ∧ tr.remap out = out'
        diverges := bridgedGuestModel.diverges
        faultsUB := bridgedGuestModel.faultsUB }
    let guestLedger : AssuranceLedger :=
      { effectiveGaps := [.unverifiedDownstream "llvm_codegen"]
        effectivePlugins := [] }
    (∀ (MAny : ExecutionModel Unit Unit Unit Nat Nat Nat)
       (trAny : BoundaryTransform Nat (Option Nat)) (oid : String),
      ¬ BoundaryForwardSimBridge MAny trAny
          { oracleId := oid
            produces := fun _ _ _ => False
            diverges := fun _ _ => False
            faultsUB := fun _ _ => False }) ∧
    (∀ (isPin : BoundaryRefOracle Unit Nat (Option Nat) Nat → Prop)
       (trAny : BoundaryTransform Nat (Option Nat))
       (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
       (hValid : BoundaryBridgeValid isPin stuckBridgedGuest trAny kind),
      kind = .unbridged ∧
      (withAttributedBoundary isPin trAny stuckBridgedGuest kind
        hValid).oracleGrade =
        .unbridged (boundaryProfileId "mir_v1" trAny.adapterId)) ∧
    (∀ (isPin : BoundaryRefOracle Unit Nat (Option Nat) Nat → Prop)
       (trAny : BoundaryTransform Nat (Option Nat))
       (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
       (hValid : BoundaryBridgeValid isPin unadmBridgedGuest trAny kind),
      kind = .unbridged ∧
      (withAttributedBoundary isPin trAny unadmBridgedGuest kind
        hValid).oracleGrade =
        .unbridged (boundaryProfileId "mir_v1" trAny.adapterId)) ∧
    (∀ (trAny : BoundaryTransform Nat (Option Nat))
       (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
       (hValid :
         BoundaryBridgeValid noPinnedBoundaryRef bridgedGuestModel trAny kind),
      kind = .unbridged ∧
      (withAttributedBoundary noPinnedBoundaryRef trAny bridgedGuestModel kind
        hValid).oracleGrade =
        .unbridged (boundaryProfileId "mir_v1" trAny.adapterId)) ∧
    selfRef ≠ hostOptionRefOracle ∧
    (∀ (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
       (hValid :
         BoundaryBridgeValid (fun r => r = hostOptionRefOracle)
           bridgedGuestModel tr kind),
      let w :=
        withAttributedBoundary (fun r => r = hostOptionRefOracle) tr
          bridgedGuestModel kind hValid
      kind = .unbridged ∧
      w.oracleGrade = .unbridged (boundaryProfileId "mir_v1" "wasm_trap") ∧
      .unbridgedSemantics "wasm_trap" ∈ w.modelGaps ∧
      .unverifiedDownstream "wasm_trap" ∈ w.modelGaps) ∧
    wBridged.oracleGrade.licenses .existsWitness = false ∧
    wBridged.oracleGrade.licenses .subsetHyper = false ∧
    (∀ gaps,
      EnvelopeCommonValid wBridged () [.forallSafety] gaps →
      .unbridgedSemantics "wasm_trap" ∈ gaps ∧
      .unverifiedDownstream "wasm_trap" ∈ gaps ∧
      .unverifiedDownstream "llvm_codegen" ∈ gaps) ∧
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
          .coreVerified) := by
  intro tr wBridged trCollide wUnbridged stuckBridgedGuest unadmBridgedGuest
    selfRef guestLedger
  have hNoEmpty :
      ∀ (MAny : ExecutionModel Unit Unit Unit Nat Nat Nat)
        (trAny : BoundaryTransform Nat (Option Nat)) (oid : String),
        ¬ BoundaryForwardSimBridge MAny trAny
            { oracleId := oid
              produces := fun _ _ _ => False
              diverges := fun _ _ => False
              faultsUB := fun _ _ => False } :=
    fun MAny trAny oid =>
      boundaryForwardSimBridge_rejects_empty_ref MAny trAny oid
        (fun _ _ => False)
  have hStuckForcedUnb :
      ∀ (isPin : BoundaryRefOracle Unit Nat (Option Nat) Nat → Prop)
        (trAny : BoundaryTransform Nat (Option Nat))
        (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
        (hValid : BoundaryBridgeValid isPin stuckBridgedGuest trAny kind),
        kind = .unbridged ∧
        (withAttributedBoundary isPin trAny stuckBridgedGuest kind
          hValid).oracleGrade =
          .unbridged (boundaryProfileId "mir_v1" trAny.adapterId) := by
    intro isPin trAny kind hValid
    cases kind with
    | unbridged =>
      exact ⟨rfl,
        oracleGradeMeet_unbridged_right
          (boundaryProfileId "mir_v1" trAny.adapterId) trAny.adapterId
          stuckBridgedGuest.oracleGrade⟩
    | forwardSim r =>
      have hTot :=
        (boundaryBridgeValid_bridged_requires_modelTotal isPin stuckBridgedGuest
          trAny (.forwardSim r) hValid (fun h => by cases h)).1
      cases hTot () 0 () 0 rfl rfl rfl rfl True.intro True.intro with
      | inl hProd =>
        cases hProd with
        | intro _ hFalse => exact False.elim hFalse
      | inr hDiv => exact False.elim hDiv
    | biFaultEquiv r =>
      have hTot :=
        (boundaryBridgeValid_bridged_requires_modelTotal isPin stuckBridgedGuest
          trAny (.biFaultEquiv r) hValid (fun h => by cases h)).1
      cases hTot () 0 () 0 rfl rfl rfl rfl True.intro True.intro with
      | inl hProd =>
        cases hProd with
        | intro _ hFalse => exact False.elim hFalse
      | inr hDiv => exact False.elim hDiv
  have hUnadmForcedUnb :
      ∀ (isPin : BoundaryRefOracle Unit Nat (Option Nat) Nat → Prop)
        (trAny : BoundaryTransform Nat (Option Nat))
        (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
        (hValid : BoundaryBridgeValid isPin unadmBridgedGuest trAny kind),
        kind = .unbridged ∧
        (withAttributedBoundary isPin trAny unadmBridgedGuest kind
          hValid).oracleGrade =
          .unbridged (boundaryProfileId "mir_v1" trAny.adapterId) := by
    intro isPin trAny kind hValid
    cases kind with
    | unbridged =>
      exact ⟨rfl,
        oracleGradeMeet_unbridged_right
          (boundaryProfileId "mir_v1" trAny.adapterId) trAny.adapterId
          unadmBridgedGuest.oracleGrade⟩
    | forwardSim r =>
      have ⟨_, _, _, _, hAdm, _, _⟩ :=
        (boundaryBridgeValid_bridged_requires_modelTotal isPin unadmBridgedGuest
          trAny (.forwardSim r) hValid (fun h => by cases h)).2
      exact False.elim
        (not_admittedTotalBody_of_program_unadmitted unadmBridgedGuest () _ ()
          rfl hAdm)
    | biFaultEquiv r =>
      have ⟨_, _, _, _, hAdm, _, _⟩ :=
        (boundaryBridgeValid_bridged_requires_modelTotal isPin unadmBridgedGuest
          trAny (.biFaultEquiv r) hValid (fun h => by cases h)).2
      exact False.elim
        (not_admittedTotalBody_of_program_unadmitted unadmBridgedGuest () _ ()
          rfl hAdm)
  have hSelfNe : selfRef ≠ hostOptionRefOracle := by
    intro hEq
    have hProdEq :=
      congrArg (fun r : BoundaryRefOracle Unit Nat (Option Nat) Nat =>
        r.produces () 1 (.aborted 9)) hEq
    have hHostTrue : hostOptionRefOracle.produces () 1 (.aborted 9) := rfl
    rw [← hProdEq] at hHostTrue
    cases hHostTrue with
    | intro out hBoth =>
      have hDemo : demoGuestEval 1 = out := hBoth.1
      rw [← hDemo] at hBoth
      cases hBoth.2
  have hTrapUnb :
      ∀ (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
        (hValid :
          BoundaryBridgeValid (fun r => r = hostOptionRefOracle)
            bridgedGuestModel tr kind),
        let w :=
          withAttributedBoundary (fun r => r = hostOptionRefOracle) tr
            bridgedGuestModel kind hValid
        kind = .unbridged ∧
        w.oracleGrade = .unbridged (boundaryProfileId "mir_v1" "wasm_trap") ∧
        .unbridgedSemantics "wasm_trap" ∈ w.modelGaps ∧
        .unverifiedDownstream "wasm_trap" ∈ w.modelGaps := by
    intro kind hValid
    cases kind with
    | unbridged =>
      exact ⟨rfl, rfl,
        List.Mem.tail _ (List.Mem.head _),
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
    | forwardSim r =>
      have hR : r = hostOptionRefOracle := hValid.1
      have hFwd := hValid.2.2
      rw [hR] at hFwd
      have ⟨out, _, hRemap⟩ :=
        hFwd.outcome_contain () 0 () 1 (.aborted 9)
          bridgedGuestModel_admittedTotal True.intro True.intro rfl
      cases out <;> cases hRemap
    | biFaultEquiv r =>
      have hR : r = hostOptionRefOracle := hValid.1
      have hFwd := hValid.2.2.forward_bridge
      rw [hR] at hFwd
      have ⟨out, _, hRemap⟩ :=
        hFwd.outcome_contain () 0 () 1 (.aborted 9)
          bridgedGuestModel_admittedTotal True.intro True.intro rfl
      cases out <;> cases hRemap
  refine ⟨hNoEmpty, hStuckForcedUnb, hUnadmForcedUnb,
    (fun trAny kind hValid =>
      unpinned_boundary_forces_unbridged bridgedGuestModel trAny kind hValid),
    hSelfNe, hTrapUnb, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro gaps hCommon
    have hEnf :=
      withUnbridgedBoundary_enforces_downgrade_and_gaps bridgedGuestModel tr
        gaps hCommon.2.2.2.2.2.2.2
    exact ⟨hEnf.2.2.1, hEnf.2.2.2.1,
      hEnf.2.2.2.2 _ (List.Mem.head _)⟩
  · exact (withAttributedBoundary_profileId_distinct noPinnedBoundaryRef
      unbridgedGuestModel trCollide .unbridged True.intro).2.1
  · intro gaps hCommon
    have hEnf :=
      withUnbridgedBoundary_enforces_downgrade_and_gaps unbridgedGuestModel
        trCollide gaps hCommon.2.2.2.2.2.2.2
    exact ⟨hEnf.2.2.2.2 _ (List.Mem.head _),
      hEnf.2.2.2.2 _ (List.Mem.tail _ (List.Mem.head _))⟩
  · intro prov hProv
    exact (unpinned_boundaryAdapter_blocks_coreVerified noPinnedBoundaryRef
      bridgedGuestModel tr .unbridged True.intro prov hProv guestLedger
      (fun _ h => h)).2

/-- Positive simulation-bridged boundary canary against independently specified
`hostOptionRefOracle` (`isPinnedRef := (· = hostOptionRefOracle)`): an injective
return-tagging transform (`some`) preserving `.unwound` and `.aborted` verbatim
inhabits both `BoundaryForwardSimBridge` and `BoundaryBiEquivBridge` against
`hostOptionRefOracle`, preserving composite two-oracle grades, conserving
`bridgedGuestModel.modelGaps`, and directly embedding
`hostOptionRefOracle.produces` inside the wrapped model's `produces` relation.
-/
def faithfulTagTransform : BoundaryTransform Nat (Option Nat) where
  adapterId := "opt_tag"
  onReturn  := some
  onUnwind  := .passUnwind
  onAbort   := .passAbort

theorem faithfulTag_hostRef_biEquiv :
    BoundaryBiEquivBridge bridgedGuestModel faithfulTagTransform
      hostOptionRefOracle := by
  refine BoundaryBiEquivBridge.ofEquiv
    ⟨(), 0, (), 0, bridgedGuestModel_admittedTotal, True.intro, True.intro⟩
    (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ q out' _ _ _ hRef => ?_)
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun _ _ _ out q _ _ _ hProd => ?_)
    (fun _ _ _ _ _ _ _ => Iff.rfl)
  · cases q with
    | zero =>
      exact ⟨.returned 42 7, rfl, hRef.symm⟩
    | succ n =>
      exact ⟨.aborted 9, rfl, hRef.symm⟩
  · cases q with
    | zero =>
      rw [← hProd]
      rfl
    | succ n =>
      rw [← hProd]
      rfl

theorem canary_verified_sim_boundary_preserves_bridged_grades :
    let hBi := faithfulTag_hostRef_biEquiv
    let hFwd := hBi.forward_bridge
    let wFwd :=
      withAttributedBoundary
        (fun r => r = hostOptionRefOracle)
        faithfulTagTransform bridgedGuestModel
        (.forwardSim hostOptionRefOracle)
        ⟨rfl, str_nonEmpty_of_beq_false rfl, hFwd⟩
    let wBi :=
      withAttributedBoundary
        (fun r => r = hostOptionRefOracle)
        faithfulTagTransform bridgedGuestModel
        (.biFaultEquiv hostOptionRefOracle)
        ⟨rfl, str_nonEmpty_of_beq_false rfl, hBi⟩
    let guestLedger : AssuranceLedger :=
      { effectiveGaps := [.unverifiedDownstream "llvm_codegen"]
        effectivePlugins := [] }
    let pinnedBoundaryLedger :=
      withAttributedBoundaryLedger
        (fun r => r = hostOptionRefOracle)
        bridgedGuestModel faithfulTagTransform
        (.biFaultEquiv hostOptionRefOracle)
        ⟨rfl, str_nonEmpty_of_beq_false rfl, hBi⟩
        (isPinnedTransform := fun t => t = faithfulTagTransform)
        (.ring0Pinned rfl) rfl guestLedger (fun _ h => h)
    wFwd.oracleGrade = .forwardSim "lean_miri_v1+host_ffi_oracle_v1" ∧
    oracleGradeMeet "composed" (.forwardSim "guest_fwd")
      (.biFaultEquiv "lean_miri_v1") =
      .forwardSim "guest_fwd+lean_miri_v1" ∧
    oracleAssuranceRank wFwd.oracleGrade = 1 ∧
    wFwd.oracleGrade.licenses .subsetHyper = true ∧
    wFwd.oracleGrade.licenses .existsWitness = false ∧
    wBi.oracleGrade = .biFaultEquiv "lean_miri_v1+host_ffi_oracle_v1" ∧
    oracleAssuranceRank wBi.oracleGrade = 2 ∧
    wBi.oracleGrade.licenses .existsWitness = true ∧
    wBi.produces () 0 (.returned (some 42) 7) ∧
    .unverifiedDownstream "llvm_codegen" ∈ wBi.modelGaps ∧
    classifyAssurance pinnedBoundaryLedger = .coreVerified := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, List.Mem.head _,
    rfl⟩

/-- Forward-simulation-only guest model
(`oracleGrade := .forwardSim "lean_miri_fwd"`), whose
`OracleGrade.licenses .termination` is `false`. -/
def forwardSimGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { bridgedGuestModel with
    profileId   := "mir_fwd_guest"
    oracleGrade := .forwardSim "lean_miri_fwd" }

/-- Paired positive and negative `.forwardSim` boundary termination canary:
1. *Negative (`.forwardSim` guest + `.unbridged` boundary):* Claiming
   `ClaimShape.termination` on `withUnbridgedBoundary tr forwardSimGuestModel`
   is **rejected** by `EnvelopeTheorem` whenever either
   `.unbridgedSemantics "mir_fwd_guest"` or
   `.configuredReferenceScope "lean_miri_fwd"` is omitted from `gaps`.
2. *Positive (`.forwardSim` guest):* `EnvelopeTheorem` **succeeds** on
   `[.forallSafety]` without those termination disclosures, and **succeeds** on
   `[.forallSafety, .termination]` once both guest-attributed termination
   disclosures are included in `gaps`.
3. *Symmetric `.forwardSim` boundary bridge over an `.unbridged` guest:*
   Claiming `ClaimShape.termination` is **rejected** without
   `.unbridgedSemantics "opt_tag"` and
   `.configuredReferenceScope "host_ffi_oracle_v1"`, and **succeeds** when both
   are disclosed. -/
theorem canary_forwardSim_boundary_termination_disclosures :
    let tr := trapToOptionTransform Nat "wasm_trap"
    let wFwdGuest := withUnbridgedBoundary tr forwardSimGuestModel
    let totalOptEntry : VerifiedEntry Unit Nat (Option Nat) Nat :=
      { identity := "guest_fn", sig := (),
        contract :=
          { behaviorPre := fun q => q = 0
            effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let abortingTotalOptEntry : VerifiedEntry Unit Nat (Option Nat) Nat :=
      { identity := "guest_fn", sig := (),
        contract :=
          { effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let safetyOptEntry : VerifiedEntry Unit Nat (Option Nat) Nat :=
      { identity := "guest_fn", sig := (),
        contract :=
          { effects :=
              { terminates := false, noUnwind := true, noAbort := true } } }
    let baseGaps : List DisclosedGap :=
      [.unbridgedSemantics wFwdGuest.profileId,
       .unbridgedSemantics "wasm_trap",
       .unverifiedDownstream "wasm_trap",
       .unverifiedDownstream "llvm_codegen"]
    let fullTermGaps : List DisclosedGap :=
      .unbridgedSemantics "mir_fwd_guest" ::
        .configuredReferenceScope "lean_miri_fwd" :: baseGaps
    let hUnbFwd :
        BoundaryForwardSimBridge unbridgedGuestModel faithfulTagTransform
          hostOptionRefOracle :=
      { model_total := unbridgedGuestModel_admittedTotal.model_total
        admitted_inhabited :=
          ⟨(), 0, (), 0, unbridgedGuestModel_admittedTotal, True.intro,
            True.intro⟩
        fault_reflect := fun _ _ _ _ _ _ _ h => h
        ref_complete := fun _ _ _ q _ _ _ =>
          match q with
          | 0 => Or.inl ⟨.returned (some 42) 7, rfl⟩
          | _ + 1 => Or.inl ⟨.aborted 9, rfl⟩
        outcome_contain := fun _ _ _ q _ _ _ _ hRef =>
          match q with
          | 0 => ⟨.returned 42 7, rfl, hRef.symm⟩
          | _ + 1 => ⟨.aborted 9, rfl, hRef.symm⟩ }
    let wUnbFwdAd :=
      withAttributedBoundary
        (fun r => r = hostOptionRefOracle)
        faithfulTagTransform unbridgedGuestModel
        (.forwardSim hostOptionRefOracle)
        ⟨rfl, str_nonEmpty_of_beq_false rfl, hUnbFwd⟩
    let unbBaseGaps : List DisclosedGap :=
      [.unbridgedSemantics wUnbFwdAd.profileId,
       .unbridgedSemantics "mir_profile_v2",
       .unverifiedDownstream "llvm_codegen"]
    ¬ EnvelopeTheorem
        (mkEnvelope wFwdGuest () [totalOptEntry] [] []
          [.forallSafety, .termination]
          (.configuredReferenceScope "lean_miri_fwd" :: baseGaps)) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope wFwdGuest () [totalOptEntry] [] []
          [.forallSafety, .termination]
          (.unbridgedSemantics "mir_fwd_guest" :: baseGaps)) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope wFwdGuest () [abortingTotalOptEntry] [] []
          [.forallSafety, .termination] fullTermGaps) ∧
    EnvelopeTheorem
      (mkEnvelope wFwdGuest () [safetyOptEntry] [] [] [.forallSafety]
        baseGaps) ∧
    EnvelopeTheorem
      (mkEnvelope wFwdGuest () [totalOptEntry] [] []
        [.forallSafety, .termination] fullTermGaps) ∧
    ¬ EnvelopeCommonValid wUnbFwdAd () [.forallSafety, .termination]
        (.configuredReferenceScope "host_ffi_oracle_v1" :: unbBaseGaps) ∧
    ¬ EnvelopeCommonValid wUnbFwdAd () [.forallSafety, .termination]
        (.unbridgedSemantics "opt_tag" :: unbBaseGaps) ∧
    EnvelopeCommonValid wUnbFwdAd () [.forallSafety, .termination]
      (.unbridgedSemantics "opt_tag" ::
        .configuredReferenceScope "host_ffi_oracle_v1" :: unbBaseGaps) := by
  intro tr wFwdGuest totalOptEntry abortingTotalOptEntry safetyOptEntry
    baseGaps fullTermGaps hUnbFwd wUnbFwdAd unbBaseGaps
  have hConGaps :=
    withAttributedBoundary_claimShapeGaps_conserved noPinnedBoundaryRef
      forwardSimGuestModel tr .unbridged True.intro
  have hConUnb :=
    withAttributedBoundary_claimShapeGaps_conserved
      (fun r => r = hostOptionRefOracle)
      unbridgedGuestModel faithfulTagTransform (.forwardSim hostOptionRefOracle)
      ⟨rfl, str_nonEmpty_of_beq_false rfl, hUnbFwd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEnv
    have hTermCs :=
      (hEnv.1.2.2.2.2.2.2.1 .termination
        (List.Mem.tail _ (List.Mem.head _))).2
    have hGuestUnb := (hConGaps.2.1 "lean_miri_fwd" _ rfl hTermCs).1
    exact (not_mem_cons (fun h => by cases h)
      (not_mem_cons
        (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
        (not_mem_cons
          (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
          (not_mem_cons (fun h => by cases h)
            (not_mem_cons (fun h => by cases h) (fun h => by cases h))))))
      hGuestUnb
  · intro hEnv
    have hTermCs :=
      (hEnv.1.2.2.2.2.2.2.1 .termination
        (List.Mem.tail _ (List.Mem.head _))).2
    have hRefScope := (hConGaps.2.1 "lean_miri_fwd" _ rfl hTermCs).2
    exact (not_mem_cons (fun h => by cases h)
      (not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h)
          (not_mem_cons (fun h => by cases h)
            (not_mem_cons (fun h => by cases h) (fun h => by cases h))))))
      hRefScope
  · intro hEnv
    have ⟨defId, _, hAt, hSat⟩ := hEnv.2.2.2.1 abortingTotalOptEntry
      (List.Mem.head _)
    cases defId with
    | succ _ => cases hAt
    | zero =>
      have hNoDiv :=
        (hSat.2.2.2.2.2.1 1 True.intro ⟨fun _ => True.intro, True.intro⟩).1 rfl
      exact hNoDiv (Or.inr ⟨rfl, 9, rfl⟩)
  · refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_, ?_⟩
      · intro cs hCs
        cases hCs with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
      · intro g hMod
        cases hMod with
        | head _ => exact List.Mem.head _
        | tail _ h1 =>
          cases h1 with
          | head _ => exact List.Mem.tail _ (List.Mem.head _)
          | tail _ h2 =>
            cases h2 with
            | head _ =>
              exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
            | tail _ h3 =>
              cases h3 with
              | head _ =>
                exact List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
        intro q _ _
        refine ⟨(fun h => by cases h), ?_, ?_, ?_⟩
        · intro r' m ⟨out, _, hMap⟩
          cases out with
          | returned r _ =>
            cases hMap
            exact ⟨Or.inl ⟨r, rfl, True.intro⟩, True.intro⟩
          | unwound _ => cases hMap
          | aborted _ =>
            cases hMap
            exact ⟨Or.inr ⟨Or.inr rfl, True.intro⟩, True.intro⟩
        · intro _ ⟨out, hDemo, hMap⟩
          cases out with
          | returned _ _ => cases hMap
          | aborted _ => cases hMap
          | unwound _ => cases q <;> cases hDemo
        · intro _ ⟨out, _, hMap⟩
          cases out <;> cases hMap
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  · refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h),
        ⟨rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ?_, ?_⟩
      · intro cs hCs
        cases hCs with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hTl =>
          cases hTl with
          | tail _ hNil => cases hNil
          | head _ =>
            refine ⟨rfl, ?_⟩
            intro g hCg
            cases hCg with
            | head _ => exact List.Mem.head _
            | tail _ hCg1 =>
              cases hCg1 with
              | head _ => exact List.Mem.tail _ (List.Mem.head _)
              | tail _ hNil => cases hNil
      · intro g hMod
        cases hMod with
        | head _ =>
          exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | tail _ h1 =>
          cases h1 with
          | head _ =>
            exact List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          | tail _ h2 =>
            cases h2 with
            | head _ =>
              exact List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
            | tail _ h3 =>
              cases h3 with
              | head _ =>
                exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
              | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ =>
        exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, rfl⟩⟩⟩
        intro q _ hBeh
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro _ hDivW
          cases hDivW with
          | inl hDivM => exact hDivM
          | inr hRemapAbt =>
            cases hRemapAbt.2 with
            | intro _ hDemo =>
              rw [hBeh.2] at hDemo
              cases hDemo
        · intro r' m ⟨out, _, hMap⟩
          cases out with
          | returned r _ =>
            cases hMap
            exact ⟨Or.inl ⟨r, rfl, True.intro⟩, True.intro⟩
          | unwound _ => cases hMap
          | aborted _ =>
            cases hMap
            exact ⟨Or.inr ⟨Or.inr rfl, True.intro⟩, True.intro⟩
        · intro _ ⟨out, hDemo, hMap⟩
          cases out with
          | returned _ _ => cases hMap
          | aborted _ => cases hMap
          | unwound _ => cases q <;> cases hDemo
        · intro _ ⟨out, _, hMap⟩
          cases out <;> cases hMap
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  · intro hCommon
    have hTermCs :=
      (hCommon.2.2.2.2.2.2.1 .termination
        (List.Mem.tail _ (List.Mem.head _))).2
    have hAdUnb := (hConUnb.2.2 hostOptionRefOracle _ rfl hTermCs).1
    exact (not_mem_cons (fun h => by cases h)
      (not_mem_cons
        (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
        (not_mem_cons
          (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
          (not_mem_cons (fun h => by cases h) (fun h => by cases h)))))
      hAdUnb
  · intro hCommon
    have hTermCs :=
      (hCommon.2.2.2.2.2.2.1 .termination
        (List.Mem.tail _ (List.Mem.head _))).2
    have hRefScope := (hConUnb.2.2 hostOptionRefOracle _ rfl hTermCs).2
    exact (not_mem_cons (fun h => by cases h)
      (not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h)
          (not_mem_cons (fun h => by cases h) (fun h => by cases h)))))
      hRefScope
  · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h),
      ⟨rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ?_, ?_⟩
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | tail _ hNil => cases hNil
        | head _ =>
          refine ⟨rfl, ?_⟩
          intro g hCg
          cases hCg with
          | head _ => exact List.Mem.head _
          | tail _ hCg1 =>
            cases hCg1 with
            | head _ => exact List.Mem.tail _ (List.Mem.head _)
            | tail _ hNil => cases hNil
    · intro g hMod
      cases hMod with
      | head _ =>
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | tail _ h1 =>
        cases h1 with
        | head _ =>
          exact List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        | tail _ h2 =>
          cases h2 with
          | head _ =>
            exact List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          | tail _ hNil => cases hNil

/-- Paired positive and negative abort-remapping `BoundaryTransform.liftEffects`
canary:
1. *Positive (abort-free guest OR abort-preserving transform):*
   `trapToOptionTransform` preserves `terminates = true` when the guest already
   guarantees `noAbort = true` (`abortFreeEff`), and `unwindToResultTransform`
   (`onAbort = .passAbort`) preserves `terminates = true` while keeping
   `noAbort = false` on `mayAbortEff`.
2. *Negative (abort-remapping transform on `noAbort = false` guest):*
   `trapToOptionTransform` raises `noAbort` to `true` while clearing
   `terminates` to `false` on `mayAbortEff` (and a 2-hop `abortToUnwind` →
   `unwindToResultTransform` chain likewise clears `terminates` to `false`), so
   no `BoundaryTransform` can manufacture a literal-termination mask
   (`terminates = true ∧ noAbort = true`) from `eff.noAbort = false`. -/
theorem canary_liftEffects_abort_remapping :
    let abortFreeEff : EffectMask :=
      { terminates := true, noUnwind := false, noAbort := true }
    let mayAbortEff : EffectMask :=
      { terminates := true, noUnwind := false, noAbort := false }
    let trTrap := trapToOptionTransform Nat "wasm_trap"
    let trUnw := unwindToResultTransform Nat "unw_res"
    let trAbtToUnw : BoundaryTransform Nat Nat :=
      { adapterId := "abt_unw"
        onReturn  := fun r => r
        onUnwind  := .passUnwind
        onAbort   := .passUnwind }
    EffectMask.le { terminates := true, noUnwind := false, noAbort := true }
      (trTrap.liftEffects abortFreeEff) ∧
    EffectMask.le { terminates := true, noUnwind := true, noAbort := false }
      (trUnw.liftEffects mayAbortEff) ∧
    (¬ (withUnbridgedBoundary trTrap bridgedGuestModel).diverges () 0 ∧
     ∀ m, ¬ (withUnbridgedBoundary trTrap bridgedGuestModel).produces () 0
       (.aborted m)) ∧
    (trTrap.liftEffects mayAbortEff).noAbort = true ∧
    (trTrap.liftEffects mayAbortEff).terminates = false ∧
    ¬ EffectMask.le { terminates := true, noUnwind := false, noAbort := true }
        (trTrap.liftEffects mayAbortEff) ∧
    ¬ EffectMask.le mayAbortEff (trTrap.liftEffects mayAbortEff) ∧
    (trUnw.liftEffects (trAbtToUnw.liftEffects mayAbortEff)).terminates =
      false ∧
    (∀ (tr : BoundaryTransform Nat (Option Nat)),
      ¬ ((tr.liftEffects mayAbortEff).terminates = true ∧
         (tr.liftEffects mayAbortEff).noAbort = true)) := by
  intro abortFreeEff mayAbortEff trTrap trUnw trAbtToUnw
  have hSound0 :=
    withAttributedBoundary_liftEffects_sound noPinnedBoundaryRef
      bridgedGuestModel trTrap .unbridged True.intro 0
      bridgedGuestModel_admittedTotal True.intro True.intro abortFreeEff
      (fun _ h => h)
      (fun h => by cases h)
      (fun _ _ h => by cases h)
  exact ⟨⟨(fun h => h), (fun h => by cases h), (fun h => h)⟩,
    ⟨(fun h => h), (fun _ => rfl), (fun h => by cases h)⟩,
    ⟨hSound0.1 rfl, hSound0.2.2.1 rfl⟩,
    rfl,
    rfl,
    (fun hLe => Bool.noConfusion (hLe.1 rfl)),
    (fun hLe => Bool.noConfusion (hLe.1 rfl)),
    rfl,
    (fun tr ⟨hT, hA⟩ =>
      Bool.noConfusion
        (liftEffects_literal_termination_requires_guest tr _ hT hA).2)⟩

/-! ## 3. Multi-Hop Conservation & Provenance Canaries (`zerocopy` Anchor) -/

/-- Exact 64-bit mathematical specification (`usize::MAX = 2^64 - 1`) of
`zerocopy`'s `layout::add_scaled_metadata(base, metadata, multiple)`
(`zerocopy/src/layout.rs:1874`). -/
def usizeMax64 : Nat := 18446744073709551615

def addScaledMetadataSpec (q : Nat × Nat × Nat) : Nat :=
  q.1 + q.2.1 * q.2.2

def AddScaledPre (q : Nat × Nat × Nat) : Prop :=
  addScaledMetadataSpec q ≤ usizeMax64

/-- Deterministic 2-body model (`defId = 0` local entry, `defId = 1` external
callee stub) over `(Nat × Nat × Nat)` queries. -/
def mkCallerWithStubModel (pid localId stubId : String) :
    ExecutionModel Unit Bool Unit (Nat × Nat × Nat) Nat Unit where
  profileId        := pid
  oracleGrade      := .unbridged pid
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => false
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some false
    | 1 => some true
    | _ + 2 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun isStub => if isStub then stubId else localId
  bodyIsUnsafe     := fun _ => true
  bodyIsExternal   := fun isStub => isStub
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := []
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ q => AddScaledPre q
  produces         := fun _ q out =>
    out = .returned (addScaledMetadataSpec q) ()
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

theorem mkCallerWithStubModel_total (pid localId stubId : String) :
    ModelTotal (mkCallerWithStubModel pid localId stubId) :=
  fun _ _ _ q _ _ _ _ _ _ =>
    Or.inl ⟨.returned (addScaledMetadataSpec q) (), rfl⟩

/-- Deterministic 1-body leaf model (`defId = 0` local entry, zero stubs). -/
def mkLeafModel (pid localId : String) :
    ExecutionModel Unit Unit Unit (Nat × Nat × Nat) Nat Unit where
  profileId        := pid
  oracleGrade      := .unbridged pid
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => false
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some ()
    | _ + 1 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => localId
  bodyIsUnsafe     := fun _ => true
  bodyIsExternal   := fun _ => false
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := []
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ q => AddScaledPre q
  produces         := fun _ q out =>
    out = .returned (addScaledMetadataSpec q) ()
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

theorem mkLeafModel_total (pid localId : String) :
    ModelTotal (mkLeafModel pid localId) :=
  fun _ _ _ q _ _ _ _ _ _ =>
    Or.inl ⟨.returned (addScaledMetadataSpec q) (), rfl⟩

def addScaledFnContract :
    FnContract (Nat × Nat × Nat) Nat Unit where
  safetyPre   := AddScaledPre
  behaviorPre := fun _ => True
  postReturn  := fun q r _ => r = addScaledMetadataSpec q ∧ r ≤ usizeMax64
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := true, noUnwind := true, noAbort := true }

def mkIdSimConv (cid : String) :
    SimConv Unit (Nat × Nat × Nat) Nat Unit
            Unit (Nat × Nat × Nat) Nat Unit Unit where
  convId    := cid
  grade     := .unbridged cid
  abiCompat := fun _ _ => true
  relQuery  := fun _ qa qb => qb = qa
  relReturn := fun _ rb mb ra ma => ra = rb ∧ ma = mb
  relUnwind := fun _ mb ma => ma = mb
  relAbort  := fun _ mb ma => ma = mb

private theorem proveCallerWithStubEnvelope (pid locId stubId : String)
    (hPid : (pid == "") = false)
    (hLoc : (locId == "") = false)
    (hStub : (stubId == "") = false)
    (hNe : (locId == stubId) = false) :
    EnvelopeTheorem
      (mkEnvelope (mkCallerWithStubModel pid locId stubId) ()
        [{ identity := locId, sig := (), contract := addScaledFnContract }]
        [{ identity := stubId, sig := (), contract := addScaledFnContract }]
        [] [.forallSafety, .termination]
        [.unbridgedSemantics pid, .assumedExternalCallee stubId]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨str_nonEmpty_of_beq_false hPid, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
      (fun _ h => by cases h)⟩
    intro cs hCs
    cases hCs with
    | head _ => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hTl =>
      cases hTl with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | head _ =>
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ hNil => cases hNil
  · refine ⟨str_nonEmpty_of_beq_false hLoc, ?_,
      str_nonEmpty_of_beq_false hStub, (fun _ h => by cases h), True.intro⟩
    intro _ hT
    cases hT with
    | head _ => exact str_ne_of_beq_false hNe
    | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head _ =>
      refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        (fun _ _ hS => hS rfl), ?_,
        Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
      intro q _ hBeh
      have hPre : AddScaledPre q := hBeh.1 rfl
      exact ⟨(fun _ h => h),
        (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hPre⟩),
        (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head _ =>
      refine ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        List.Mem.tail _ (List.Mem.head _), ?_⟩
      intro q _ hBeh
      exact Or.inr (Or.inl
        ⟨addScaledMetadataSpec q, (), True.intro, rfl, hBeh.1 rfl⟩)
  · intro _ hMem; cases hMem
  · intro idx _ hAt
    cases idx with
    | zero =>
      injection hAt with hB
      rw [← hB]
      exact List.Mem.head _
    | succ m =>
      cases m with
      | zero =>
        injection hAt with hB
        rw [← hB]
        exact List.Mem.tail _ (List.Mem.head _)
      | succ _ => cases hAt

private theorem proveLeafEnvelope (pid locId : String)
    (hPid : (pid == "") = false)
    (hLoc : (locId == "") = false) :
    EnvelopeTheorem
      (mkEnvelope (mkLeafModel pid locId) ()
        [{ identity := locId, sig := (), contract := addScaledFnContract }]
        [] [] [.forallSafety, .termination]
        [.unbridgedSemantics pid]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨str_nonEmpty_of_beq_false hPid, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
      (fun _ h => by cases h)⟩
    intro cs hCs
    cases hCs with
    | head _ => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hTl =>
      cases hTl with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | head _ =>
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ hNil => cases hNil
  · exact ⟨str_nonEmpty_of_beq_false hLoc, (fun _ h => by cases h), True.intro⟩
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head _ =>
      refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        (fun _ _ hS => hS rfl), ?_,
        Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
      intro q _ hBeh
      have hPre : AddScaledPre q := hBeh.1 rfl
      exact ⟨(fun _ h => h),
        (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hPre⟩),
        (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  · intro _ hMem; cases hMem
  · intro _ hMem; cases hMem
  · intro idx _ hAt
    cases idx with
    | zero => exact List.Mem.head _
    | succ _ => cases hAt

private theorem proveIdStubDischarged (cid sym : String) :
    StubDischargedByVerifiedCallee
      (mkIdSimConv cid) true true
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      { identity := sym, sig := (), contract := addScaledFnContract }
      { identity := sym, sig := (), contract := addScaledFnContract } := by
  refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
  intro qa _ hSafe
  refine ⟨⟨(), qa, rfl⟩, ?_⟩
  intro _ qb hEq
  rw [hEq]
  refine ⟨True.intro, ⟨hSafe, True.intro⟩, ?_,
    (fun h => by cases h), (fun h => by cases h)⟩
  intro rb mb _ hPost
  refine ⟨⟨rb, mb, rfl, rfl⟩, fun ra _ hR => ⟨True.intro, ?_⟩⟩
  intro _
  rw [hR.1]
  exact hPost

/-- Sound 2-hop (`3`-node) conservation & provenance canary on
`layout::add_scaled_metadata` (`rust_layout -> c_shim -> asm_leaf`):
1. *Default unpinned Ring-0 state (`noRing0PinnedSim`):* Because `mkIdSimConv`
   is a local `theory/` definition rather than a `Trusted.*` constant,
   `SimProvenance.ring0Pinned` is **uninhabited**
   (`∀ prov, ¬ ∃ h, prov = .ring0Pinned h`), and linking both hops under
   `.callerAdapter` erases both `.assumedExternalCallee` entries while recording
   `.simAdapter` plugins so `classifyAssurance = .verifiedWithExtensions`
   (`≠ .coreVerified`).
2. *Explicit root-pinned registry (`isPinnedAB := (· = sim01)` and
   `isPinnedBC := (· = sim12)`):* Modeling a future `Trusted.*` root theorem
   that explicitly pins `sim01` and `sim12` in its signature,
   `.ring0Pinned rfl` discharges both hops with zero plugin residue
   (`classifyAssurance = .coreVerified`), while still rejecting any unpinned
   `SimConv` (`convId ≠ "c_abi"`).
3. *Anti-vacuity:* Replacing `c_shim` with an unadmitted or stuck callee is
   **rejected** by `AttributedSimLinkTheorem` across all provenances. -/
theorem canary_multi_hop_conservation_and_provenance :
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
    let L01Unpinned :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (.callerAdapter "c_abi" "sha256:c_abi_01") hAd01 L0 L1
    let L12Unpinned :=
      withAttributedSimAdapter "asm_mul_add_u64" sim12
        (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") hAd12 L1 L2
    let L012Unpinned :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (.callerAdapter "c_abi" "sha256:c_abi_01") hAd01 L0 L12Unpinned
    let L01RootPin :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (isPinnedSim := fun s => s = sim01) (.ring0Pinned rfl) rfl L0 L1
    let L12RootPin :=
      withAttributedSimAdapter "asm_mul_add_u64" sim12
        (isPinnedSim := fun s => s = sim12) (.ring0Pinned rfl) rfl L1 L2
    let L012RootPin :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (isPinnedSim := fun s => s = sim01) (.ring0Pinned rfl) rfl L0
        L12RootPin
    let mBad :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" true true false
    (∀ (prov : SimProvenance noRing0PinnedSim sim01),
      ¬ ∃ h, prov = .ring0Pinned h) ∧
    AttributedTwoHopLinkTheorem noRing0PinnedSim noRing0PinnedSim
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      m1 () [e1] [s12] [] [.forallSafety, .termination] L1
      m2 () [e2] [] [] [.forallSafety, .termination] L2
      sim01 (.callerAdapter "c_abi" "sha256:c_abi_01") s01 e1
      sim12 (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") s12 e2
      L01Unpinned L12Unpinned L012Unpinned ∧
    classifyAssurance L012Unpinned = .verifiedWithExtensions ∧
    classifyAssurance L012Unpinned ≠ .coreVerified ∧
    AttributedTwoHopLinkTheorem (fun s => s = sim01) (fun s => s = sim12)
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      m1 () [e1] [s12] [] [.forallSafety, .termination] L1
      m2 () [e2] [] [] [.forallSafety, .termination] L2
      sim01 (.ring0Pinned rfl) s01 e1
      sim12 (.ring0Pinned rfl) s12 e2
      L01RootPin L12RootPin L012RootPin ∧
    (∀ (prov : SimProvenance (fun s => s = sim01) sim12),
      ¬ ∃ h, prov = .ring0Pinned h) ∧
    (∀ (LBad LOut : AssuranceLedger)
       (simBad : SimConv Unit (Nat × Nat × Nat) Nat Unit Unit Nat Nat Unit
         Unit)
       (provBad : SimProvenance noRing0PinnedSim simBad),
      ¬ AttributedSimLinkTheorem noRing0PinnedSim
          m0 () [e0] [s01] [] [.forallSafety, .termination] L0
          mBad () [stuckImpossibleEntry] [] [] [.forallSafety, .termination]
            LBad
          simBad provBad s01 stuckImpossibleEntry LOut) ∧
    classifyAssurance L012RootPin = .coreVerified ∧
    ¬ (.assumedExternalCallee "c_checked_mul_add" ∈
        L012RootPin.effectiveGaps) ∧
    ¬ (.assumedExternalCallee "asm_mul_add_u64" ∈
        L012RootPin.effectiveGaps) ∧
    .unbridgedSemantics "mir_v2" ∈ L012RootPin.effectiveGaps ∧
    .unbridgedSemantics "cpp_c11" ∈ L012RootPin.effectiveGaps ∧
    .unbridgedSemantics "elf_x86" ∈ L012RootPin.effectiveGaps := by
  intro m0 m1 m2 e0 s01 e1 s12 e2 L0 L1 L2 sim12 sim01 hAd01 hAd12
    L01Unpinned L12Unpinned L012Unpinned L01RootPin L12RootPin L012RootPin mBad
  have hEnv0 := proveCallerWithStubEnvelope "mir_v2"
    "layout::add_scaled_metadata" "c_checked_mul_add" rfl rfl rfl rfl
  have hEnv1 := proveCallerWithStubEnvelope "cpp_c11" "c_checked_mul_add"
    "asm_mul_add_u64" rfl rfl rfl rfl
  have hEnv2 := proveLeafEnvelope "elf_x86" "asm_mul_add_u64" rfl rfl
  have hCross01 :
      CrossLangLinkedTheorem
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0.effectiveGaps
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1.effectiveGaps
        sim01 s01 e1 L01RootPin.effectiveGaps := by
    refine ⟨hEnv0, hEnv1, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      ⟨rfl, List.Mem.head _⟩, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      not_mem_cons (str_ne_of_beq_false rfl) (fun h => by cases h),
      not_mem_cons (fun h => by cases h)
        (not_mem_cons
          (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
          (fun h => by cases h)),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hTl =>
        cases hTl with
        | head _ => rfl
        | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, false, rfl, rfl, ?_,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ?_, proveIdStubDischarged "c_abi" "c_checked_mul_add"⟩
      · exact ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.tail _ (List.Mem.head _),
          fun q _ hBeh => Or.inr (Or.inl
            ⟨addScaledMetadataSpec q, (), True.intro, rfl, hBeh.1 rfl⟩)⟩
      · refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        have hPre : AddScaledPre q := hBeh.1 rfl
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hPre⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  have hCross12 :
      CrossLangLinkedTheorem
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1.effectiveGaps
        m2 () [e2] [] [] [.forallSafety, .termination] L2.effectiveGaps
        sim12 s12 e2 L12RootPin.effectiveGaps := by
    refine ⟨hEnv1, hEnv2, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      ⟨rfl, List.Mem.head _⟩, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      (fun h => by cases h),
      not_mem_cons (fun h => by cases h) (fun h => by cases h),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hTl =>
        cases hTl with
        | head _ => rfl
        | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, (), rfl, rfl, ?_,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ?_, proveIdStubDischarged "sysv_asm_abi" "asm_mul_add_u64"⟩
      · exact ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.tail _ (List.Mem.head _),
          fun q _ hBeh => Or.inr (Or.inl
            ⟨addScaledMetadataSpec q, (), True.intro, rfl, hBeh.1 rfl⟩)⟩
      · refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        have hPre : AddScaledPre q := hBeh.1 rfl
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hPre⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  have hLink01Unp :
      AttributedSimLinkTheorem noRing0PinnedSim
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        sim01 (.callerAdapter "c_abi" "sha256:c_abi_01") s01 e1 L01Unpinned :=
    ⟨mkCallerWithStubModel_total "cpp_c11" "c_checked_mul_add"
      "asm_mul_add_u64", ⟨hAd01, hCross01, rfl⟩⟩
  have hLink12Unp :
      AttributedSimLinkTheorem noRing0PinnedSim
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        m2 () [e2] [] [] [.forallSafety, .termination] L2
        sim12 (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") s12 e2
        L12Unpinned :=
    ⟨mkLeafModel_total "elf_x86" "asm_mul_add_u64", ⟨hAd12, hCross12, rfl⟩⟩
  have hLink01Root :
      AttributedSimLinkTheorem (fun s => s = sim01)
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        sim01 (.ring0Pinned rfl) s01 e1 L01RootPin :=
    ⟨mkCallerWithStubModel_total "cpp_c11" "c_checked_mul_add"
      "asm_mul_add_u64", ⟨rfl, hCross01, rfl⟩⟩
  have hLink12Root :
      AttributedSimLinkTheorem (fun s => s = sim12)
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        m2 () [e2] [] [] [.forallSafety, .termination] L2
        sim12 (.ring0Pinned rfl) s12 e2 L12RootPin :=
    ⟨mkLeafModel_total "elf_x86" "asm_mul_add_u64", ⟨rfl, hCross12, rfl⟩⟩
  have hNoABInBC :
      ¬ (DisclosedGap.assumedExternalCallee "c_checked_mul_add" ∈
          L12RootPin.effectiveGaps) :=
    not_mem_cons (fun h => by cases h)
      (not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h)))
  have hNoBCInA :
      ¬ (DisclosedGap.assumedExternalCallee "asm_mul_add_u64" ∈
          L0.effectiveGaps) :=
    not_mem_cons (fun h => by cases h)
      (not_mem_cons
        (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
        (fun h => by cases h))
  have hTwoUnp :
      AttributedTwoHopLinkTheorem noRing0PinnedSim noRing0PinnedSim
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        m2 () [e2] [] [] [.forallSafety, .termination] L2
        sim01 (.callerAdapter "c_abi" "sha256:c_abi_01") s01 e1
        sim12 (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") s12 e2
        L01Unpinned L12Unpinned L012Unpinned :=
    ⟨hLink01Unp, hLink12Unp, (fun _ h => h), str_ne_of_beq_false rfl,
      hNoABInBC, ⟨hAd01, rfl⟩⟩
  have hTwoRoot :
      AttributedTwoHopLinkTheorem (fun s => s = sim01) (fun s => s = sim12)
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        m2 () [e2] [] [] [.forallSafety, .termination] L2
        sim01 (.ring0Pinned rfl) s01 e1
        sim12 (.ring0Pinned rfl) s12 e2
        L01RootPin L12RootPin L012RootPin :=
    ⟨hLink01Root, hLink12Root, (fun _ h => h), str_ne_of_beq_false rfl,
      hNoABInBC, ⟨rfl, rfl⟩⟩
  have hTwoCon := attributedTwoHopLink_conserves_ledger hTwoRoot hNoBCInA
  have hAdBlock :=
    withAttributedSimAdapter_callerAdapter_blocks_coreVerified
      "c_checked_mul_add" sim01 "c_abi" "sha256:c_abi_01" hAd01 L0
      L12Unpinned
  have hRejBad :
      ∀ (LBad LOut : AssuranceLedger)
        (simBad : SimConv Unit (Nat × Nat × Nat) Nat Unit Unit Nat Nat Unit
          Unit)
        (provBad : SimProvenance noRing0PinnedSim simBad),
        ¬ AttributedSimLinkTheorem noRing0PinnedSim
            m0 () [e0] [s01] [] [.forallSafety, .termination] L0
            mBad () [stuckImpossibleEntry] [] [] [.forallSafety, .termination]
              LBad
            simBad provBad s01 stuckImpossibleEntry LOut := by
    intro LBad LOut simBad provBad
    exact attributedSimLink_blocks_impossible_callee noRing0PinnedSim
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      mBad () [stuckImpossibleEntry] [] [] [.forallSafety, .termination] LBad
      simBad provBad s01 stuckImpossibleEntry LOut rfl
      (fun _ _ _ _ => ⟨(0, 0, 0), True.intro, fun _ => Nat.zero_le usizeMax64⟩)
  refine ⟨(fun _ ⟨h, _⟩ => h), hTwoUnp, rfl, hAdBlock.2, hTwoRoot, ?_,
    hRejBad, rfl, hTwoCon.2.2.1, hTwoCon.2.2.2.1, ?_, ?_, ?_⟩
  · intro _ ⟨hEq, _⟩
    have hCid := congrArg SimConv.convId hEq
    exact str_ne_of_beq_false rfl hCid
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-- Constant-`0` leaf model used to demonstrate how an unpinned degenerate
`SimConv` can erase `.assumedExternalCallee` against a trivial `return 0` body
yet is universally caught in `effectivePlugins` and blocked from
`.coreVerified`. -/
def mkConstZeroLeafModel (pid localId : String) :
    ExecutionModel Unit Unit Unit (Nat × Nat × Nat) Nat Unit :=
  { mkLeafModel pid localId with
    produces := fun _ _ out => out = .returned 0 () }

theorem mkConstZeroLeafModel_total (pid localId : String) :
    ModelTotal (mkConstZeroLeafModel pid localId) :=
  fun _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨.returned 0 (), rfl⟩

def constZeroContract : FnContract (Nat × Nat × Nat) Nat Unit where
  safetyPre   := AddScaledPre
  behaviorPre := fun _ => True
  postReturn  := fun _ r _ => r = 0
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := true, noUnwind := true, noAbort := true }

/-- Degenerate caller-chosen `SimConv` that stashes the caller query `qa` in
`Frame := Nat × Nat × Nat` and fabricates `ra = addScaledMetadataSpec frame`
inside `relReturn` while ignoring the callee's constant `0` return value. -/
def degenConstReturnSim :
    SimConv Unit (Nat × Nat × Nat) Nat Unit
            Unit (Nat × Nat × Nat) Nat Unit (Nat × Nat × Nat) where
  convId    := "degen_const_sim"
  grade     := .unbridged "degen_const_sim"
  abiCompat := fun _ _ => true
  relQuery  := fun frame qa qb => frame = qa ∧ qb = qa
  relReturn := fun frame _rb mb ra ma =>
    ra = addScaledMetadataSpec frame ∧ ma = mb
  relUnwind := fun _ mb ma => ma = mb
  relAbort  := fun _ mb ma => ma = mb

/-- Honest frame-carried identity `SimConv` (`convId := "c_abi_framed"`) used
to verify that even when a root pins a specific `SimConv` of the same type,
`degenConstReturnSim` still cannot claim `.ring0Pinned` or reach
`.coreVerified`. -/
def honestFramedSim :
    SimConv Unit (Nat × Nat × Nat) Nat Unit
            Unit (Nat × Nat × Nat) Nat Unit (Nat × Nat × Nat) where
  convId    := "c_abi_framed"
  grade     := .unbridged "c_abi_framed"
  abiCompat := fun _ _ => true
  relQuery  := fun frame qa qb => frame = qa ∧ qb = qa
  relReturn := fun _ rb mb ra ma => ra = rb ∧ ma = mb
  relUnwind := fun _ mb ma => ma = mb
  relAbort  := fun _ mb ma => ma = mb

def addScaledSafetyContract :
    FnContract (Nat × Nat × Nat) Nat Unit where
  safetyPre   := AddScaledPre
  behaviorPre := fun _ => True
  postReturn  := fun q r _ => r = addScaledMetadataSpec q ∧ r ≤ usizeMax64
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := false, noUnwind := true, noAbort := true }

/-- Degenerate constant-return `SimConv` universal provenance canary &
two-sided 2-hop `ClaimShape.subsetHyper` laundering rejection canary:
1. *Universal blocking of `degenConstReturnSim`:* Linking
   `layout::add_scaled_metadata` against `mkConstZeroLeafModel` (`return 0`) via
   `degenConstReturnSim`:
   - Satisfies `AttributedSimLinkTheorem noRing0PinnedSim` under
     `.callerAdapter "degen_const_sim" "sha256:degen_01"`, erasing
     `.assumedExternalCallee` into a `.simAdapter` `ExtAssumption`;
   - **Universally across ALL unpinned `prov` for `degenConstReturnSim` and ALL
     `outL`** (without assuming `prov` is `.callerAdapter`), NEVER reaches
     `.coreVerified`; and
   - **Even when a root theorem pins `(fun s => s = honestFramedSim)`**,
     `degenConstReturnSim` STILL cannot inhabit `.ring0Pinned` and NEVER reaches
     `.coreVerified` for ANY `prov`!
2. *Two-sided 2-hop `.subsetHyper` guard:* Hop 1 (`MA` `.biFaultEquiv` claiming
   `[.forallSafety, .subsetHyper]` → `MB` `.forwardSim` claiming
   `[.forallSafety]`) and Hop 2 (`MB` `[.forallSafety]` → `MC` `.unbridged`)
   each satisfy `AttributedSimLinkTheorem` individually when
   `shapesB = [.forallSafety]`, YET `AttributedTwoHopLinkTheorem` rejects
   **every** choice of `shapesB`, `shapesC`, `isPinnedAB`, and `isPinnedBC`
   because propagating `.subsetHyper` into `shapesB` forces Hop 2 to check
   `simUnb12.grade.licenses .subsetHyper = false`. -/
theorem canary_degen_constReturn_simAdapter_and_twoHop_subsetHyper :
    let m0 := mkCallerWithStubModel "mir_v2" "layout::add_scaled_metadata"
      "c_checked_mul_add"
    let mZero := mkConstZeroLeafModel "trivial_c" "c_checked_mul_add"
    let e0 : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "layout::add_scaled_metadata", sig := (),
        contract := addScaledFnContract }
    let s01 : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledFnContract }
    let eZero : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := constZeroContract }
    let L0 : AssuranceLedger :=
      { effectiveGaps :=
          [.unbridgedSemantics "mir_v2",
           .assumedExternalCallee "c_checked_mul_add"]
        effectivePlugins := [] }
    let LZero : AssuranceLedger :=
      { effectiveGaps := [.unbridgedSemantics "trivial_c"]
        effectivePlugins := [] }
    let hDegenProv :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim)
          (sim := degenConstReturnSim)
          (.callerAdapter "degen_const_sim" "sha256:degen_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let LDegen :=
      withAttributedSimAdapter "c_checked_mul_add" degenConstReturnSim
        (.callerAdapter "degen_const_sim" "sha256:degen_01") hDegenProv L0
        LZero
    let mBi0 : ExecutionModel Unit Bool Unit (Nat × Nat × Nat) Nat Unit :=
      { mkCallerWithStubModel "mir_bi" "layout::add_scaled_metadata"
          "c_checked_mul_add" with
        oracleGrade := .biFaultEquiv "lean_miri_v1" }
    let mFwd1 : ExecutionModel Unit Bool Unit (Nat × Nat × Nat) Nat Unit :=
      { mkCallerWithStubModel "cpp_fwd" "c_checked_mul_add"
          "asm_mul_add_u64" with
        oracleGrade := .forwardSim "c_oracle" }
    let mUnb2 := mkLeafModel "elf_x86" "asm_mul_add_u64"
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
    let LB : AssuranceLedger :=
      { effectiveGaps := [.assumedExternalCallee "asm_mul_add_u64"]
        effectivePlugins := [] }
    let LC : AssuranceLedger :=
      { effectiveGaps := [.unbridgedSemantics "elf_x86"]
        effectivePlugins := [] }
    let simFwd01 :
        SimConv Unit (Nat × Nat × Nat) Nat Unit
                Unit (Nat × Nat × Nat) Nat Unit Unit :=
      { mkIdSimConv "c_abi_fwd" with grade := .forwardSim "c_oracle" }
    let simUnb12 := mkIdSimConv "sysv_asm_abi"
    let hFwdAd :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim) (sim := simFwd01)
          (.callerAdapter "c_abi_fwd" "sha256:c_fwd_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let hUnbAd :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim) (sim := simUnb12)
          (.callerAdapter "sysv_asm_abi" "sha256:asm_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let LAB1 :=
      withAttributedSimAdapter "c_checked_mul_add" simFwd01
        (.callerAdapter "c_abi_fwd" "sha256:c_fwd_01") hFwdAd LA LB
    let LBC1 :=
      withAttributedSimAdapter "asm_mul_add_u64" simUnb12
        (.callerAdapter "sysv_asm_abi" "sha256:asm_01") hUnbAd LB LC
    AttributedSimLinkTheorem noRing0PinnedSim
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      mZero () [eZero] [] [] [.forallSafety, .termination] LZero
      degenConstReturnSim
      (.callerAdapter "degen_const_sim" "sha256:degen_01")
      s01 eZero LDegen ∧
    ¬ (.assumedExternalCallee "c_checked_mul_add" ∈ LDegen.effectiveGaps) ∧
    (∀ (prov : SimProvenance noRing0PinnedSim degenConstReturnSim)
       (outL : AssuranceLedger),
      AttributedSimLinkTheorem noRing0PinnedSim
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        mZero () [eZero] [] [] [.forallSafety, .termination] LZero
        degenConstReturnSim prov s01 eZero outL →
      (∃ sha,
        sha ≠ "" ∧
        { kind := .simAdapter,
          adapterId := "degen_const_sim",
          coneSha256 := sha } ∈ outL.effectivePlugins) ∧
      classifyAssurance outL ≠ .coreVerified) ∧
    (∀ (prov : SimProvenance (fun s => s = honestFramedSim)
          degenConstReturnSim)
       (outL : AssuranceLedger),
      AttributedSimLinkTheorem (fun s => s = honestFramedSim)
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        mZero () [eZero] [] [] [.forallSafety, .termination] LZero
        degenConstReturnSim prov s01 eZero outL →
      classifyAssurance outL ≠ .coreVerified) ∧
    AttributedSimLinkTheorem noRing0PinnedSim
      mBi0 () [e0S] [s01S] [] [.forallSafety, .subsetHyper] LA
      mFwd1 () [e1S] [s12S] [] [.forallSafety] LB
      simFwd01 (.callerAdapter "c_abi_fwd" "sha256:c_fwd_01") s01S e1S LAB1 ∧
    AttributedSimLinkTheorem noRing0PinnedSim
      mFwd1 () [e1S] [s12S] [] [.forallSafety] LB
      mUnb2 () [e2S] [] [] [.forallSafety] LC
      simUnb12 (.callerAdapter "sysv_asm_abi" "sha256:asm_01") s12S e2S LBC1 ∧
    (∀ (isPinAB isPinBC :
          SimConv Unit (Nat × Nat × Nat) Nat Unit
                  Unit (Nat × Nat × Nat) Nat Unit Unit → Prop)
       (shapesB shapesC : List ClaimShape)
       (ledgerB ledgerC : AssuranceLedger)
       (provAB : SimProvenance isPinAB simFwd01)
       (provBC : SimProvenance isPinBC simUnb12)
       (ledgerABRaw ledgerBC outLedger : AssuranceLedger),
      ¬ AttributedTwoHopLinkTheorem isPinAB isPinBC
          mBi0 () [e0S] [s01S] [] [.forallSafety, .subsetHyper] LA
          mFwd1 () [e1S] [s12S] [] shapesB ledgerB
          mUnb2 () [e2S] [] [] shapesC ledgerC
          simFwd01 provAB s01S e1S
          simUnb12 provBC s12S e2S
          ledgerABRaw ledgerBC outLedger) := by
  intro m0 mZero e0 s01 eZero L0 LZero hDegenProv LDegen mBi0 mFwd1 mUnb2 e0S
    s01S e1S s12S e2S LA LB LC simFwd01 simUnb12 hFwdAd hUnbAd LAB1 LBC1
  have hEnv0 := proveCallerWithStubEnvelope "mir_v2"
    "layout::add_scaled_metadata" "c_checked_mul_add" rfl rfl rfl rfl
  have hEnvZero :
      EnvelopeTheorem
        (mkEnvelope mZero () [eZero] [] [] [.forallSafety, .termination]
          LZero.effectiveGaps) := by
    refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ =>
        exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hDegenLink :
      AttributedSimLinkTheorem noRing0PinnedSim
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        mZero () [eZero] [] [] [.forallSafety, .termination] LZero
        degenConstReturnSim
        (.callerAdapter "degen_const_sim" "sha256:degen_01")
        s01 eZero LDegen := by
    refine ⟨mkConstZeroLeafModel_total "trivial_c" "c_checked_mul_add",
      ⟨hDegenProv, ?_, rfl⟩⟩
    refine ⟨hEnv0, hEnvZero, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      ⟨rfl, List.Mem.head _⟩, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      (fun h => by cases h),
      not_mem_cons (fun h => by cases h) (fun h => by cases h),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hTl =>
        cases hTl with
        | head _ => rfl
        | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, (), rfl, rfl, ?_,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ?_, ?_⟩
      · exact ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.tail _ (List.Mem.head _),
          fun q _ hBeh => Or.inr (Or.inl
            ⟨addScaledMetadataSpec q, (), True.intro, rfl, hBeh.1 rfl⟩)⟩
      · refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
      · refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
        intro qa _ hSafe
        refine ⟨⟨qa, qa, rfl, rfl⟩, ?_⟩
        intro frame qb ⟨hFr, hQb⟩
        rw [hFr, hQb]
        refine ⟨True.intro, ⟨hSafe, True.intro⟩, ?_,
          (fun h => by cases h), (fun h => by cases h)⟩
        intro _ mb _ _
        refine ⟨⟨addScaledMetadataSpec qa, mb, rfl, rfl⟩,
          fun ra _ hR => ⟨True.intro, fun _ => ?_⟩⟩
        rw [hR.1]
        exact ⟨rfl, hSafe rfl⟩
  have hDegenCon := attributedSimLink_conserves_ledger hDegenLink
  have hDegenHonestPinBlock :
      ∀ (prov : SimProvenance (fun s => s = honestFramedSim)
            degenConstReturnSim)
        (outL : AssuranceLedger),
        AttributedSimLinkTheorem (fun s => s = honestFramedSim)
          m0 () [e0] [s01] [] [.forallSafety, .termination] L0
          mZero () [eZero] [] [] [.forallSafety, .termination] LZero
          degenConstReturnSim prov s01 eZero outL →
        classifyAssurance outL ≠ .coreVerified := by
    intro prov outL hL
    have ⟨hProv, _, hOutEq⟩ := hL.2
    cases prov with
    | ring0Pinned hEq =>
      have hCid := congrArg SimConv.convId hEq
      exact False.elim (str_ne_of_beq_false rfl hCid)
    | callerAdapter adapterId coneSha256 =>
      rw [hOutEq]
      exact (withAttributedSimAdapter_callerAdapter_blocks_coreVerified
        "c_checked_mul_add" degenConstReturnSim adapterId coneSha256 hProv L0
        LZero).2
  have hEnvBi0 :
      EnvelopeTheorem
        (mkEnvelope mBi0 () [e0S] [s01S] [] [.forallSafety, .subsetHyper]
          LA.effectiveGaps) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · refine ⟨str_nonEmpty_of_beq_false rfl, ?_,
        str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
      intro _ hT
      cases hT with
      | head _ => exact str_ne_of_beq_false rfl
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        exact ⟨(fun h => by cases h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        exact ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.head _, fun _ _ _ => Or.inl rfl⟩
    · intro idx _ hAt
      cases idx with
      | zero => injection hAt with hB; rw [← hB]; exact List.Mem.head _
      | succ k =>
        cases k with
        | zero =>
          injection hAt with hB
          rw [← hB]
          exact List.Mem.tail _ (List.Mem.head _)
        | succ _ => cases hAt
  have hEnvFwd1 :
      EnvelopeTheorem
        (mkEnvelope mFwd1 () [e1S] [s12S] [] [.forallSafety]
          LB.effectiveGaps) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · refine ⟨str_nonEmpty_of_beq_false rfl, ?_,
        str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
      intro _ hT
      cases hT with
      | head _ => exact str_ne_of_beq_false rfl
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        exact ⟨(fun h => by cases h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        exact ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.head _, fun _ _ _ => Or.inl rfl⟩
    · intro idx _ hAt
      cases idx with
      | zero => injection hAt with hB; rw [← hB]; exact List.Mem.head _
      | succ k =>
        cases k with
        | zero =>
          injection hAt with hB
          rw [← hB]
          exact List.Mem.tail _ (List.Mem.head _)
        | succ _ => cases hAt
  have hEnvUnb2 :
      EnvelopeTheorem
        (mkEnvelope mUnb2 () [e2S] [] [] [.forallSafety]
          LC.effectiveGaps) := by
    refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        exact ⟨(fun h => by cases h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hDischIdS :
      ∀ (sim : SimConv Unit (Nat × Nat × Nat) Nat Unit
                       Unit (Nat × Nat × Nat) Nat Unit Unit)
        (sym : String),
        sim.abiCompat () () = true →
        (∀ u a b, sim.relQuery u a b ↔ b = a) →
        (∀ u rb mb ra ma, sim.relReturn u rb mb ra ma ↔ ra = rb ∧ ma = mb) →
        StubDischargedByVerifiedCallee sim true true
          (fun _ => True) (fun _ _ => True) (fun _ => True)
          (fun _ => True) (fun _ _ => True) (fun _ => True)
          { identity := sym, sig := (), contract := addScaledSafetyContract }
          { identity := sym, sig := (),
            contract := addScaledSafetyContract } := by
    intro sim sym hAbi hRQ hRR
    refine ⟨rfl, hAbi, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
    intro qa _ hSafe
    refine ⟨⟨(), qa, (hRQ () qa qa).2 rfl⟩, ?_⟩
    intro u qb hRel
    rw [(hRQ u qa qb).1 hRel]
    refine ⟨True.intro, ⟨hSafe, True.intro⟩, ?_,
      (fun h => by cases h), (fun h => by cases h)⟩
    intro rb mb _ hPost
    refine ⟨⟨rb, mb, (hRR u rb mb rb mb).2 ⟨rfl, rfl⟩⟩,
      fun ra ma hRet => ⟨True.intro, fun _ => ?_⟩⟩
    rw [((hRR u rb mb ra ma).1 hRet).1]
    exact hPost
  have hHop1Ok :
      AttributedSimLinkTheorem noRing0PinnedSim
        mBi0 () [e0S] [s01S] [] [.forallSafety, .subsetHyper] LA
        mFwd1 () [e1S] [s12S] [] [.forallSafety] LB
        simFwd01 (.callerAdapter "c_abi_fwd" "sha256:c_fwd_01") s01S e1S
        LAB1 := by
    refine ⟨mkCallerWithStubModel_total "cpp_fwd" "c_checked_mul_add"
      "asm_mul_add_u64", ⟨hFwdAd, ?_, rfl⟩⟩
    refine ⟨hEnvBi0, hEnvFwd1, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      str_nonEmpty_of_beq_false rfl, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      not_mem_cons (str_ne_of_beq_false rfl) (fun h => by cases h),
      not_mem_cons
        (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
        (fun h => by cases h),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hTl =>
        cases hTl with
        | head _ => rfl
        | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, false, rfl, rfl,
        ⟨rfl, rfl, rfl, (fun _ h => by cases h), List.Mem.head _,
          fun _ _ _ => Or.inl rfl⟩,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ hS => hS rfl),
          (fun q _ hBeh => ⟨(fun h => by cases h),
            (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
            (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩),
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩,
        hDischIdS simFwd01 "c_checked_mul_add" rfl
          (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl)⟩
  have hHop2Ok :
      AttributedSimLinkTheorem noRing0PinnedSim
        mFwd1 () [e1S] [s12S] [] [.forallSafety] LB
        mUnb2 () [e2S] [] [] [.forallSafety] LC
        simUnb12 (.callerAdapter "sysv_asm_abi" "sha256:asm_01") s12S e2S
        LBC1 := by
    refine ⟨mkLeafModel_total "elf_x86" "asm_mul_add_u64",
      ⟨hUnbAd, ?_, rfl⟩⟩
    refine ⟨hEnvFwd1, hEnvUnb2, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      ⟨rfl, List.Mem.head _⟩, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      (fun h => by cases h),
      not_mem_cons (fun h => by cases h) (fun h => by cases h),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h) (fun h => by cases h)
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, (), rfl, rfl,
        ⟨rfl, rfl, rfl, (fun _ h => by cases h), List.Mem.head _,
          fun _ _ _ => Or.inl rfl⟩,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ hS => hS rfl),
          (fun q _ hBeh => ⟨(fun h => by cases h),
            (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
            (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩),
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩,
        hDischIdS simUnb12 "asm_mul_add_u64" rfl
          (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl)⟩
  refine ⟨hDegenLink, hDegenCon.1,
    (fun _ _ hL => unpinned_simLink_blocks_coreVerified hL),
    hDegenHonestPinBlock, hHop1Ok, hHop2Ok, ?_⟩
  intro isPinAB isPinBC shapesB shapesC ledgerB ledgerC provAB provBC
    ledgerABRaw ledgerBC outLedger hTwo
  have hSubInB : ClaimShape.subsetHyper ∈ shapesB :=
    hTwo.2.2.1 .subsetHyper (List.Mem.tail _ (List.Mem.head _))
  have ⟨_, hCrossBC, _⟩ := hTwo.2.1.2
  have ⟨_, _, _, _, _, _, _, _, hSimBCLic, _, _, _, _, _, _, _, _, _⟩ :=
    hCrossBC
  have hFalse : simUnb12.grade.licenses .subsetHyper = true :=
    hSimBCLic .subsetHyper hSubInB
  cases hFalse

/-- Negative safety-only abort & `existsWitness` link-rejection canaries:
1. A callee (`partialBehaviorCallee`) whose `effects.noAbort = true` guarantee
   is restricted to `behaviorPre := (q = 0)`—so safety-only calls (`q = 1`)
   remain permitted to abort under `BodySatisfiesEntry`—is **rejected** by
   `StubDischargedByVerifiedCallee` when `safeCallerStub` requires
   `noAbort = true` across `safetyPre := True`.
2. Any caller envelope claiming `ClaimShape.existsWitness` is **rejected** by
   `AttributedSimLinkTheorem` across all `isPinned` and `prov`. -/
theorem canary_safetyOnly_abort_and_existsWitness_rejected :
    let safeCallerStub : AssumedStub Unit Nat Nat Unit :=
      { identity := "c_fn", sig := (),
        contract :=
          { safetyPre   := fun _ => True
            behaviorPre := fun q => q = 0
            postReturn  := fun _ r _ => r = 0
            postUnwind  := fun _ _ => False
            postAbort   := fun _ _ => False
            effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let partialBehaviorCallee : VerifiedEntry Unit Nat Nat Unit :=
      { identity := "c_fn", sig := (),
        contract :=
          { safetyPre   := fun _ => True
            behaviorPre := fun q => q = 0
            postReturn  := fun _ r _ => r = 0
            postUnwind  := fun _ _ => False
            postAbort   := fun _ _ => False
            effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let idNatSim : SimConv Unit Nat Nat Unit Unit Nat Nat Unit Unit :=
      { convId := "nat_c", grade := .unbridged "nat_c",
        abiCompat := fun _ _ => true,
        relQuery := fun _ qa qb => qb = qa,
        relReturn := fun _ rb mb ra ma => ra = rb ∧ ma = mb,
        relUnwind := fun _ mb ma => ma = mb,
        relAbort := fun _ mb ma => ma = mb }
    ¬ StubDischargedByVerifiedCallee idNatSim false false
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        safeCallerStub partialBehaviorCallee ∧
    (∀ (isPin :
          SimConv Unit (Nat × Nat × Nat) Nat Unit
                  Unit (Nat × Nat × Nat) Nat Unit Unit → Prop)
       (prov : SimProvenance isPin (mkIdSimConv "c_abi"))
       (L0 L2 outL : AssuranceLedger),
      ¬ AttributedSimLinkTheorem isPin
          (mkLeafModel "mir_v1" "caller") () [] [] []
            [.forallSafety, .existsWitness] L0
          (mkLeafModel "elf_x86" "leaf") () [] [] [] [.forallSafety] L2
          (mkIdSimConv "c_abi") prov
          { identity := "leaf", sig := (), contract := addScaledFnContract }
          { identity := "leaf", sig := (), contract := addScaledFnContract }
          outL) := by
  intro safeCallerStub partialBehaviorCallee idNatSim
  refine ⟨?_, ?_⟩
  · intro hDisch
    have hStep := (hDisch.2.2.2 1 True.intro (fun _ => True.intro)).2 () 1 rfl
    have hZero : (1 : Nat) = 0 := hStep.2.1.2
    cases hZero
  · intro isPin prov L0 L2 outL hLink
    have ⟨_, hCross, _⟩ := hLink.2
    exact hCross.2.2.2.1 (List.Mem.tail _ (List.Mem.head _))

/-! ## 4. Call-Site-Bound `InPlaceCertGate` Canaries (`zerocopy` Layout) -/

/-- Collision-free call-site encoder for
`((a, b, d), y) : (Nat × Nat × Nat) × Nat` built from `pairTagStr` and
`natTagStr`. -/
def encodeAddScaledCall (c : (Nat × Nat × Nat) × Nat) : String :=
  pairTagStr (natTagStr c.1.1)
    (pairTagStr (natTagStr c.1.2.1)
      (pairTagStr (natTagStr c.1.2.2) (natTagStr c.2)))

theorem encodeAddScaledCall_inj {c1 c2 : (Nat × Nat × Nat) × Nat}
    (h : encodeAddScaledCall c1 = encodeAddScaledCall c2) : c1 = c2 :=
  match c1, c2, h with
  | ((a1, b1, d1), y1), ((a2, b2, d2), y2), hEq => by
    have ⟨hA, hR1⟩ := pairTagStr_inj hEq
    have ⟨hB, hR2⟩ := pairTagStr_inj hR1
    have ⟨hD, hY⟩ := pairTagStr_inj hR2
    dsimp only at hA hB hD hY
    rw [natTagStr_inj hA, natTagStr_inj hB, natTagStr_inj hD, natTagStr_inj hY]

/-- Witness-bounded `InPlaceCertGate` for `zerocopy`'s
`layout::add_scaled_metadata` (`maxWitness := 1`, `wSize := id`). -/
def zcAddScaledGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec where
  opId           := "zerocopy::layout::add_scaled_metadata"
  coneSha256     := "sha256:zc_layout_05"
  encodeCall     := encodeAddScaledCall
  encodeCall_inj := fun _ _ h => encodeAddScaledCall_inj h
  maxWitness     := fun _ => 1
  wSize          := fun w => w
  check          := fun q y _ => Nat.beq y (q.1 + q.2.1 * q.2.2)
  sound          := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

def residualSimPlugin : ExtAssumption where
  kind       := .simAdapter
  adapterId  := "c_abi_shim"
  coneSha256 := "sha256:c_abi_01"

def mismatchedBatchPlugin : ExtAssumption :=
  zcAddScaledGate.batchAssumption "other_call_batch" "goal_add_scaled_2calls"
    [((64, 12, 8), 160), ((32, 4, 8), 64)]

def AddScaledSmallPre (q : Nat × Nat × Nat) : Prop :=
  addScaledMetadataSpec q ≤ 16

/-- Small-bound `InPlaceCertGate` variant used to verify in `O(1)` unary kernel
steps that an overflowing call batch containing `((10, 2, 4), 18)` passes raw
`inPlaceGateCheckCalls` yet violates `AllCallsPre AddScaledSmallPre`, blocking
`GateObligation` construction. -/
def zcAddScaledSmallGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledSmallPre
      addScaledMetadataSpec where
  opId           := "zerocopy::layout::add_scaled_metadata_small"
  coneSha256     := "sha256:zc_layout_small_01"
  encodeCall     := encodeAddScaledCall
  encodeCall_inj := fun _ _ h => encodeAddScaledCall_inj h
  maxWitness     := fun _ => 1
  wSize          := fun w => w
  check          := fun q y _ => Nat.beq y (q.1 + q.2.1 * q.2.2)
  sound          := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

/-- Alternative external operation semantics agreeing with
`addScaledMetadataSpec` at `(64, 12, 8)` (`160`) while returning `0` on inputs
with `q.1 ≠ 64`, constructively refuting any attempt to prove a 2-call
obligation from a single-call `AllCallsSound` list. -/
def partialExtSemCounterexample (q : Nat × Nat × Nat) : Nat :=
  match Nat.beq q.1 64 with
  | true  => addScaledMetadataSpec q
  | false => 0

/-- Forged `Unit × Unit` gate copying `zcAddScaledGate`'s `opId`, `coneSha256`,
and concrete call encoding for the false invocation `((64, 12, 8), 0)`
(`encodeCall_inj` holds trivially on `Unit × Unit`), exercising that
`noRing0PinnedGate` and `GateProvenance` preserve `forgedTargetAsm` intact and
block `.coreVerified`. -/
def forgedUnitBadGate :
    InPlaceCertGate Unit Unit Unit (fun _ => True) (fun _ => ()) where
  opId           := zcAddScaledGate.opId
  coneSha256     := zcAddScaledGate.coneSha256
  encodeCall     := fun _ => encodeAddScaledCall ((64, 12, 8), 0)
  encodeCall_inj := fun u1 u2 _ =>
    Prod.casesOn u1 (fun a1 b1 =>
      PUnit.casesOn a1 (PUnit.casesOn b1
        (Prod.casesOn u2 (fun a2 b2 =>
          PUnit.casesOn a2 (PUnit.casesOn b2 rfl)))))
  maxWitness     := fun _ => 0
  wSize          := fun _ => 0
  check          := fun _ _ _ => true
  sound          := fun _ y _ _ _ _ => PUnit.casesOn y rfl

/-- Boolean test identifying `(64, 12, 8)` for the permuted-encoder canary. -/
def isAddScaledTriple64_12_8 (q : Nat × Nat × Nat) : Bool :=
  Nat.beq q.1 64 && Nat.beq q.2.1 12 && Nat.beq q.2.2 8

/-- Involution on `((Nat × Nat × Nat) × Nat)` swapping `((64, 12, 8), 0)` and
`((64, 12, 8), 160)` while fixing all other pairs. -/
def swapForgedAddScaledCall
    (c : (Nat × Nat × Nat) × Nat) : (Nat × Nat × Nat) × Nat :=
  match isAddScaledTriple64_12_8 c.1 with
  | false => c
  | true  =>
    match Nat.beq c.2 0 with
    | true  => (c.1, 160)
    | false =>
      match Nat.beq c.2 160 with
      | true  => (c.1, 0)
      | false => c

theorem swapForgedAddScaledCall_involutive
    (c : (Nat × Nat × Nat) × Nat) :
    swapForgedAddScaledCall (swapForgedAddScaledCall c) = c :=
  match c with
  | (q, y) => by
    unfold swapForgedAddScaledCall
    cases hQ : isAddScaledTriple64_12_8 q with
    | false =>
      dsimp only
      rw [hQ]
    | true =>
      dsimp only
      cases h0 : Nat.beq y 0 with
      | true =>
        dsimp only
        rw [hQ]
        have hY : y = 0 := nat_eq_of_beq h0
        rw [hY]
      | false =>
        dsimp only
        cases h160 : Nat.beq y 160 with
        | true =>
          dsimp only
          rw [hQ]
          have hY : y = 160 := nat_eq_of_beq h160
          rw [hY]
        | false =>
          dsimp only
          rw [hQ, h0, h160]

/-- Injective permuted call encoder mapping `((64, 12, 8), 160)` onto the wire
encoding of the false call `((64, 12, 8), 0)`. -/
def encodePermutedAddScaledCall
    (c : (Nat × Nat × Nat) × Nat) : String :=
  encodeAddScaledCall (swapForgedAddScaledCall c)

theorem encodePermutedAddScaledCall_inj
    {c1 c2 : (Nat × Nat × Nat) × Nat}
    (h : encodePermutedAddScaledCall c1 = encodePermutedAddScaledCall c2) :
    c1 = c2 := by
  have hSwap := encodeAddScaledCall_inj h
  rw [← swapForgedAddScaledCall_involutive c1, hSwap,
      swapForgedAddScaledCall_involutive c2]

/-- Same-type `InPlaceCertGate` sharing `zcAddScaledGate`'s type parameters,
`AddScaledPre`, `addScaledMetadataSpec`, `opId`, and `coneSha256`, while
permuting `encodeCall` so the valid call `((64, 12, 8), 160)` produces the
exact same `batchAssumption` as `zcAddScaledGate` on the false call
`((64, 12, 8), 0)`. -/
def zcPermutedBadGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec where
  opId           := zcAddScaledGate.opId
  coneSha256     := zcAddScaledGate.coneSha256
  encodeCall     := encodePermutedAddScaledCall
  encodeCall_inj := fun _ _ h => encodePermutedAddScaledCall_inj h
  maxWitness     := fun _ => 1
  wSize          := fun w => w
  check          := fun q y _ => Nat.beq y (q.1 + q.2.1 * q.2.2)
  sound          := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

theorem zcPermutedBadGate_ne_zcAddScaledGate :
    zcPermutedBadGate ≠ zcAddScaledGate := by
  intro hEq
  have hEnc :
      encodeAddScaledCall ((64, 12, 8), 160) =
        encodeAddScaledCall ((64, 12, 8), 0) :=
    congrArg (fun g => g.encodeCall ((64, 12, 8), 0)) hEq
  have h160 : (160 : Nat) = 0 :=
    congrArg Prod.snd (encodeAddScaledCall_inj hEnc)
  cases h160

theorem zcPermutedBadGate_batchAssumption_forged :
    zcPermutedBadGate.batchAssumption "layout_calls_01" "goal_forged"
      [((64, 12, 8), 160)] =
    zcAddScaledGate.batchAssumption "layout_calls_01" "goal_forged"
      [((64, 12, 8), 0)] := by
  have hSwap :
      swapForgedAddScaledCall ((64, 12, 8), 160) = ((64, 12, 8), 0) := rfl
  have hEnc :
      zcPermutedBadGate.encodeCall ((64, 12, 8), 160) =
        zcAddScaledGate.encodeCall ((64, 12, 8), 0) :=
    congrArg encodeAddScaledCall hSwap
  unfold InPlaceCertGate.batchAssumption InPlaceCertGate.encodeCalls
    mapEncodeCalls
  dsimp only [List.foldr]
  rw [hEnc]
  rfl

/-- Root-level gate-pinning predicate pinning strictly `zcAddScaledGate`. -/
def isPinnedZcGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec → Prop :=
  fun cand => cand = zcAddScaledGate

/-- Two-sided call-site-, goal-, and provenance-bound `GateObligation`
delta-conservation canary on a multi-call
`zerocopy::layout::add_scaled_metadata` obligation
(`calls = [((64, 12, 8), 160), ((32, 4, 8), 64)]`):
1. *Full 2-call certification (`wits = [1, 1]`):* Proves `AssuredObligation` for
   both recorded calls; reduces `effectivePlugins` to `[residualSimPlugin]`
   (blocking `.coreVerified`) when `restPlugins` is non-empty, and upgrades to
   `.coreVerified` when `restPlugins = []` under `.ring0Pinned`.
2. *Single-point witness rejection (`wits = [1]`):* Passing a single witness for
   a 2-call `GateObligation` fails `inPlaceGateCheckCalls`, refutes
   `BoolCertCut`, leaves `preSolo` untouched, and blocks `.coreVerified`.
3. *Same-gate, cross-type, & permuted-encoder anti-spoofing:*
   - Reusing `"layout_calls_01"` with `calls := [(call1, 160)]` and `True`
     cannot inhabit `GateObligation` on `obSolo.preLedger` and preserves
     `batchAsm` (blocking `.coreVerified`) when `[spoofAsm, batchAsm]` is
     discharged with `[1]`.
   - Even though cross-type `forgedUnitBadGate` and same-type permuted
     `zcPermutedBadGate` both produce the **identical** `.opGate`
     `ExtAssumption` (`forgedTargetAsm`) as `zcAddScaledGate` on the false call
     `[((64, 12, 8), 0)]` and pass `inPlaceGateCheckCalls`, neither can erase
     `forgedTargetAsm` from `effectivePlugins` (`forgedTargetAsm` survives both
     discharges!) or reach `.coreVerified`, while under `isPinnedZcGate` any
     candidate gate `g'` reaching `.coreVerified` on `obSolo.preLedger` forces
     `g' = zcAddScaledGate`, `ob'.calls = calls`,
     `ob'.goalDigest = "goal_add_scaled_2calls"`, and
     `AllCallsSound addScaledMetadataSpec calls`.
4. *Duplicate `.opGate` assumption preservation:* When `effectivePlugins` holds
   two occurrences of `obSolo.assumption` (for example from caller + callee
   obligations), `eraseOneExtAssumption` removes only one occurrence and blocks
   `.coreVerified`.
5. *Unrecorded-call / hybrid refutation, bad output, oversized 2nd witness
   `[1, 2]`, mismatched batch ID, & out-of-domain `AllCallsPre`:* Every invalid
   case fails closed. -/
theorem canary_inPlaceCertGate_delta_conservation :
    let call1 := (64, 12, 8)
    let call2 := (32, 4, 8)
    let calls := [(call1, 160), (call2, 64)]
    let Goal : Prop :=
      (160 = addScaledMetadataSpec call1 ∧ 160 ≤ usizeMax64) ∧
      (64 = addScaledMetadataSpec call2 ∧ 64 ≤ usizeMax64)
    ∃ (hPre : AllCallsPre AddScaledPre calls),
      let goalDigest := "goal_add_scaled_2calls"
      let batchAsm :=
        zcAddScaledGate.batchAssumption "layout_calls_01" goalDigest calls
      let spoofSingleAsm :=
        zcAddScaledGate.batchAssumption "layout_calls_01" goalDigest
          [(call1, 160)]
      let forgedTargetAsm :=
        zcAddScaledGate.batchAssumption "layout_calls_01" "goal_forged"
          [(call1, 0)]
      let badOutAsm :=
        zcAddScaledGate.batchAssumption "layout_calls_01" "goal_bad_out"
          [(call1, 160), (call2, 65)]
      let coreGaps : List DisclosedGap :=
        [.selectedUnitScope, .unbridgedSemantics "mir_v2"]
      let hBatchNe : ("layout_calls_01" : String) ≠ "" :=
        str_nonEmpty_of_beq_false rfl
      let hGoalNe : goalDigest ≠ "" :=
        str_nonEmpty_of_beq_false rfl
      let hCallsNe : calls ≠ [] :=
        fun h => Nat.noConfusion (congrArg List.length h)
      let hClosed : AllCallsSound addScaledMetadataSpec calls → Goal :=
        fun hS =>
          ⟨⟨hS.1, by
              have hP1 : addScaledMetadataSpec call1 ≤ usizeMax64 := hPre.1
              have hE1 : 160 = addScaledMetadataSpec call1 := hS.1
              rw [← hE1] at hP1
              exact hP1⟩,
           ⟨hS.2.1, by
              have hP2 : addScaledMetadataSpec call2 ≤ usizeMax64 := hPre.2.1
              have hE2 : 64 = addScaledMetadataSpec call2 := hS.2.1
              rw [← hE2] at hP2
              exact hP2⟩⟩
      let obWithRest : GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { prov              := .ring0Pinned rfl
          prov_valid        := rfl
          callBatchId       := "layout_calls_01"
          goalDigest        := goalDigest
          calls             := calls
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [batchAsm, residualSimPlugin] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := hGoalNe
          calls_nonEmpty    := hCallsNe
          has_assumption    := List.Mem.head _
          calls_admissible  := hPre
          closed_over_calls := hClosed }
      let obAppended : GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { obWithRest with
          preLedger :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [residualSimPlugin, batchAsm] }
          has_assumption := List.Mem.tail _ (List.Mem.head _) }
      let obSolo : GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { obWithRest with
          preLedger :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [batchAsm] }
          has_assumption := List.Mem.head _ }
      let obDup : GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { obWithRest with
          preLedger :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [batchAsm, batchAsm] }
          has_assumption := List.Mem.head _ }
      let obWithOtherBatch :
          GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { obWithRest with
          preLedger :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [mismatchedBatchPlugin, batchAsm] }
          has_assumption := List.Mem.tail _ (List.Mem.head _) }
      let obSpoofSingleCall :
          GateObligation isPinnedZcGate zcAddScaledGate True :=
        { prov              := .ring0Pinned rfl
          prov_valid        := rfl
          callBatchId       := "layout_calls_01"
          goalDigest        := goalDigest
          calls             := [(call1, 160)]
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [spoofSingleAsm, batchAsm] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := hGoalNe
          calls_nonEmpty    := fun h => by cases h
          has_assumption    := List.Mem.head _
          calls_admissible  := ⟨hPre.1, True.intro⟩
          closed_over_calls := fun _ => True.intro }
      let obCallerForged :
          GateObligation noRing0PinnedGate forgedUnitBadGate True :=
        { prov              :=
            .callerGate forgedUnitBadGate.opId forgedUnitBadGate.coneSha256
          prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
          callBatchId       := "layout_calls_01"
          goalDigest        := "goal_forged"
          calls             := [((), ())]
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [forgedTargetAsm] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
          calls_nonEmpty    := fun h => by cases h
          has_assumption    := List.Mem.head _
          calls_admissible  := ⟨True.intro, True.intro⟩
          closed_over_calls := fun _ => True.intro }
      let obPermutedForged :
          GateObligation isPinnedZcGate zcPermutedBadGate True :=
        { prov              :=
            .callerGate zcPermutedBadGate.opId zcPermutedBadGate.coneSha256
          prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
          callBatchId       := "layout_calls_01"
          goalDigest        := "goal_forged"
          calls             := [(call1, 160)]
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [forgedTargetAsm] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
          calls_nonEmpty    := fun h => by cases h
          has_assumption    := by
            change
              zcPermutedBadGate.batchAssumption "layout_calls_01"
                "goal_forged" [((64, 12, 8), 160)] ∈ [forgedTargetAsm]
            rw [zcPermutedBadGate_batchAssumption_forged]
            exact List.Mem.head _
          calls_admissible  := ⟨hPre.1, True.intro⟩
          closed_over_calls := fun _ => True.intro }
      let obBadSecondOut :
          GateObligation isPinnedZcGate zcAddScaledGate
            (65 = addScaledMetadataSpec call2) :=
        { prov              := .ring0Pinned rfl
          prov_valid        := rfl
          callBatchId       := "layout_calls_01"
          goalDigest        := "goal_bad_out"
          calls             := [(call1, 160), (call2, 65)]
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [badOutAsm] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
          calls_nonEmpty    := fun h => by cases h
          has_assumption    := List.Mem.head _
          calls_admissible  := hPre
          closed_over_calls := fun hS => hS.2.1 }
      let postWithRest := obWithRest.discharge [1, 1]
      let postAppended := obAppended.discharge [1, 1]
      let postSolo := obSolo.discharge [1, 1]
      let postSinglePoint := obSolo.discharge [1]
      let postDup := obDup.discharge [1, 1]
      let postOtherBatch := obWithOtherBatch.discharge [1, 1]
      let postSpoofSingle := obSpoofSingleCall.discharge [1]
      let postCallerForged := obCallerForged.discharge [()]
      let postPermutedForged := obPermutedForged.discharge [1]
      let postBadOut := obBadSecondOut.discharge [1, 1]
      let postOversized := obSolo.discharge [1, 2]
      AssuredObligation Goal postSolo ∧
      postWithRest.effectivePlugins = [residualSimPlugin] ∧
      postAppended.effectivePlugins = [residualSimPlugin] ∧
      classifyAssurance postWithRest = .verifiedWithExtensions ∧
      classifyAssurance postWithRest ≠ .coreVerified ∧
      classifyAssurance postAppended ≠ .coreVerified ∧
      classifyAssurance obSolo.preLedger = .verifiedWithExtensions ∧
      postSolo.effectivePlugins = [] ∧
      classifyAssurance postSolo = .coreVerified ∧
      ¬ BoolCertCut (inPlaceGateCheckCalls zcAddScaledGate calls) [1] ∧
      postSinglePoint = obSolo.preLedger ∧
      classifyAssurance postSinglePoint ≠ .coreVerified ∧
      (∀ (Goal' : Prop)
         (ob' : GateObligation isPinnedZcGate zcAddScaledGate Goal'),
        ob'.preLedger = obSolo.preLedger →
        ob'.calls = calls ∧ ob'.goalDigest = goalDigest ∧
          ob'.callBatchId = "layout_calls_01") ∧
      (∀ (g' : InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
            addScaledMetadataSpec)
         (Goal' : Prop)
         (ob' : GateObligation isPinnedZcGate g' Goal')
         (wits : List Nat),
        ob'.preLedger = obSolo.preLedger →
        classifyAssurance (ob'.discharge wits) = .coreVerified →
        g' = zcAddScaledGate ∧
        ob'.callBatchId = "layout_calls_01" ∧
        ob'.goalDigest = goalDigest ∧
        ob'.calls = calls ∧
        AllCallsSound addScaledMetadataSpec calls) ∧
      forgedUnitBadGate.batchAssumption "layout_calls_01" "goal_forged"
          [((), ())] = forgedTargetAsm ∧
      inPlaceGateCheckCalls forgedUnitBadGate [((), ())] [()] = true ∧
      forgedTargetAsm ∈ postCallerForged.effectivePlugins ∧
      classifyAssurance postCallerForged = .verifiedWithExtensions ∧
      classifyAssurance postCallerForged ≠ .coreVerified ∧
      (∀ (Goal' : Prop)
         (obForged : GateObligation noRing0PinnedGate forgedUnitBadGate Goal')
         (wits : List Unit),
        (∀ p, p ∈ obForged.preLedger.effectivePlugins →
          p ∈ (obForged.discharge wits).effectivePlugins) ∧
        classifyAssurance (obForged.discharge wits) ≠ .coreVerified) ∧
      zcPermutedBadGate.batchAssumption "layout_calls_01" "goal_forged"
          [(call1, 160)] = forgedTargetAsm ∧
      inPlaceGateCheckCalls zcPermutedBadGate [(call1, 160)] [1] = true ∧
      forgedTargetAsm ∈ postPermutedForged.effectivePlugins ∧
      classifyAssurance postPermutedForged ≠ .coreVerified ∧
      (∀ (Goal' : Prop)
         (obPerm : GateObligation isPinnedZcGate zcPermutedBadGate Goal')
         (wits : List Nat),
        (∀ p, p ∈ obPerm.preLedger.effectivePlugins →
          p ∈ (obPerm.discharge wits).effectivePlugins) ∧
        classifyAssurance (obPerm.discharge wits) ≠ .coreVerified) ∧
      batchAsm ∈ postSpoofSingle.effectivePlugins ∧
      classifyAssurance postSpoofSingle ≠ .coreVerified ∧
      batchAsm ∈ postDup.effectivePlugins ∧
      classifyAssurance postDup ≠ .coreVerified ∧
      postOtherBatch.effectivePlugins = [mismatchedBatchPlugin] ∧
      classifyAssurance postOtherBatch ≠ .coreVerified ∧
      ¬ BoolCertCut
          (inPlaceGateCheckCalls zcAddScaledGate [(call1, 160), (call2, 65)])
          [1, 1] ∧
      postBadOut = obBadSecondOut.preLedger ∧
      classifyAssurance postBadOut ≠ .coreVerified ∧
      zcAddScaledGate.check call2 64 2 = true ∧
      ¬ BoolCertCut (inPlaceGateCheckCalls zcAddScaledGate calls) [1, 2] ∧
      postOversized = obSolo.preLedger ∧
      classifyAssurance postOversized ≠ .coreVerified ∧
      ¬ (∀ (extSem : Nat × Nat × Nat → Nat),
          AllCallsSound extSem [(call1, 160)] →
          160 = extSem call1 ∧ 64 = extSem call2) ∧
      inPlaceGateCheckCalls zcAddScaledSmallGate
        [((2, 2, 2), 6), ((10, 2, 4), 18)] [1, 1] = true ∧
      ¬ AllCallsPre AddScaledSmallPre [((2, 2, 2), 6), ((10, 2, 4), 18)] := by
  intro call1 call2 calls Goal
  have hPre1 : AddScaledPre (64, 12, 8) := Nat.le_of_ble_eq_true rfl
  have hPre2 : AddScaledPre (32, 4, 8) := Nat.le_of_ble_eq_true rfl
  have hPre : AllCallsPre AddScaledPre calls := ⟨hPre1, hPre2, True.intro⟩
  refine ⟨hPre, ?_⟩
  intro goalDigest batchAsm spoofSingleAsm forgedTargetAsm badOutAsm coreGaps
    hBatchNe hGoalNe hCallsNe hClosed obWithRest obAppended obSolo obDup
    obWithOtherBatch obSpoofSingleCall obCallerForged obPermutedForged
    obBadSecondOut postWithRest postAppended postSolo postSinglePoint postDup
    postOtherBatch postSpoofSingle postCallerForged postPermutedForged
    postBadOut postOversized
  have hNoPreRest : ¬ (batchAsm ∈ [residualSimPlugin]) :=
    not_mem_cons
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
      (fun h => by cases h)
  have hNoPreNil : ¬ (batchAsm ∈ ([] : List ExtAssumption)) :=
    fun h => by cases h
  have hMisNe : batchAsm ≠ mismatchedBatchPlugin :=
    fun hEq =>
      str_ne_of_beq_false rfl (zcAddScaledGate.batchAssumption_inj hEq).1
  have hNoPreMis : ¬ (batchAsm ∈ [mismatchedBatchPlugin]) :=
    not_mem_cons hMisNe (fun h => by cases h)
  have hCut :
      BoolCertCut (inPlaceGateCheckCalls zcAddScaledGate calls) [1, 1] :=
    BoolCertCut.seal (inPlaceGateCheckCalls zcAddScaledGate calls) [1, 1] rfl
  have hDeltaRest :=
    inPlaceCertGate_discharge_conserves_delta obWithRest [residualSimPlugin]
      [1, 1] rfl hCut
  have hPostRestVerdict :
      classifyAssurance postWithRest = .verifiedWithExtensions := by
    have hTaintEq : postWithRest.taintedRun = false := by
      unfold postWithRest GateObligation.discharge
      have hC : inPlaceGateCheckCalls zcAddScaledGate calls [1, 1] = true := rfl
      rw [hC]
    unfold classifyAssurance
    rw [hTaintEq, hDeltaRest.2.2.1, hDeltaRest.2.1]
    rfl
  have hPostForgedVerdict :
      classifyAssurance postCallerForged = .verifiedWithExtensions := by
    have hTaintEq : postCallerForged.taintedRun = false := by
      unfold postCallerForged GateObligation.discharge
      have hC :
          inPlaceGateCheckCalls forgedUnitBadGate [((), ())] [()] = true := rfl
      rw [hC]
    have hGapsEq : postCallerForged.effectiveGaps = coreGaps := by
      unfold postCallerForged GateObligation.discharge
      have hC :
          inPlaceGateCheckCalls forgedUnitBadGate [((), ())] [()] = true := rfl
      rw [hC]
    have hPluginsEq :
        postCallerForged.effectivePlugins =
          [forgedTargetAsm,
           { kind := .opGate
             adapterId := forgedUnitBadGate.opId
             coneSha256 := forgedUnitBadGate.coneSha256 }] := by
      unfold postCallerForged GateObligation.discharge
      have hC :
          inPlaceGateCheckCalls forgedUnitBadGate [((), ())] [()] = true := rfl
      rw [hC]
      rfl
    unfold classifyAssurance
    rw [hTaintEq, hGapsEq, hPluginsEq]
    rfl
  have hForgedBlock :=
    unpinned_certGate_blocks_coreVerified obCallerForged [()]
  have hPermBlock :=
    inPlaceCertGate_crossGate_preserves_other_pinned_assumption zcAddScaledGate
      zcPermutedBadGate_ne_zcAddScaledGate obPermutedForged [1]
  have hSplitApp :=
    inPlaceCertGate_discharge_conserves_split obAppended [residualSimPlugin] []
      [1, 1] rfl hNoPreRest hCut
  have hSplitOther :=
    inPlaceCertGate_discharge_conserves_split obWithOtherBatch
      [mismatchedBatchPlugin] [] [1, 1] rfl hNoPreMis hCut
  have hResBlock :=
    inPlaceCertGate_residual_plugin_blocks_coreVerified obWithRest [1, 1]
      (List.Mem.tail _ (List.Mem.head _))
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
  have hAppBlock :=
    inPlaceCertGate_residual_plugin_blocks_coreVerified obAppended [1, 1]
      (List.Mem.head _)
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
  have hOtherBlock :=
    inPlaceCertGate_residual_plugin_blocks_coreVerified obWithOtherBatch [1, 1]
      (List.Mem.head _) hMisNe.symm
  have hSpoofBlock :=
    inPlaceCertGate_spoofed_batch_blocks_discharge "layout_calls_01" goalDigest
      calls obSpoofSingleCall [1] (List.Mem.tail _ (List.Mem.head _))
      (Or.inl (fun hEq => by
        have hL : (1 : Nat) = 2 := congrArg List.length hEq
        cases hL))
  have hSoloBind :
      ∀ (Goal' : Prop)
        (ob' : GateObligation isPinnedZcGate zcAddScaledGate Goal'),
        ob'.preLedger = obSolo.preLedger →
        ob'.calls = calls ∧ ob'.goalDigest = goalDigest ∧
          ob'.callBatchId = "layout_calls_01" := by
    intro Goal' ob' hPreEq
    have hMem : ob'.assumption ∈ [batchAsm] := by
      change ob'.assumption ∈ obSolo.preLedger.effectivePlugins
      rw [← hPreEq]
      exact ob'.has_assumption
    have ⟨hB, hGd, hC⟩ :=
      zcAddScaledGate.batchAssumption_inj (eq_of_mem_singleton hMem)
    exact ⟨hC, hGd, hB⟩
  have hSoloSound :
      ∀ (g' : InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
            addScaledMetadataSpec)
        (Goal' : Prop)
        (ob' : GateObligation isPinnedZcGate g' Goal')
        (wits : List Nat),
        ob'.preLedger = obSolo.preLedger →
        classifyAssurance (ob'.discharge wits) = .coreVerified →
        g' = zcAddScaledGate ∧
        ob'.callBatchId = "layout_calls_01" ∧
        ob'.goalDigest = goalDigest ∧
        ob'.calls = calls ∧
        AllCallsSound addScaledMetadataSpec calls := by
    intro g' Goal' ob' wits hPreEq hCore
    have hPl : ob'.preLedger.effectivePlugins = [batchAsm] := by
      rw [hPreEq]
    exact
      inPlaceCertGate_pinned_solo_coreVerified_implies_allCallsSound
        zcAddScaledGate "layout_calls_01" goalDigest calls ob' wits hPl hCore
  have hDupBlock :=
    inPlaceCertGate_duplicate_assumption_blocks_coreVerified obDup []
      [batchAsm] [1, 1] rfl hNoPreNil (List.Mem.head _)
  have hDeltaSolo :=
    inPlaceCertGate_discharge_conserves_delta obSolo [] [1, 1] rfl hCut
  have hSoloAssur : AssuredObligation Goal postSolo :=
    (hDeltaSolo.2.2.2 rfl).1
  have hSoloCore : classifyAssurance postSolo = .coreVerified :=
    (hDeltaSolo.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩
  have hSingle :=
    inPlaceCertGate_invalid_cert_preserves_ledger obSolo [1] rfl
  have hBad :=
    inPlaceCertGate_invalid_cert_preserves_ledger obBadSecondOut [1, 1] rfl
  have hOver :=
    inPlaceCertGate_invalid_cert_preserves_ledger obSolo [1, 2] rfl
  have hNoUnrecorded :
      ¬ (∀ (extSem : Nat × Nat × Nat → Nat),
          AllCallsSound extSem [(call1, 160)] →
          160 = extSem call1 ∧ 64 = extSem call2) := by
    intro hAll
    have hBoth :=
      hAll partialExtSemCounterexample ⟨rfl, True.intro⟩
    have h64Eq0 : (64 : Nat) = 0 := hBoth.2
    cases h64Eq0
  have hNoSmallPre :
      ¬ AllCallsPre AddScaledSmallPre [((2, 2, 2), 6), ((10, 2, 4), 18)] :=
    fun hAllPre => Bool.noConfusion (Nat.ble_eq_true_of_le hAllPre.2.1)
  exact ⟨hSoloAssur,
    hDeltaRest.2.1,
    hSplitApp.2.1,
    hPostRestVerdict,
    hResBlock.2,
    hAppBlock.2,
    rfl,
    hDeltaSolo.2.1,
    hSoloCore,
    hSingle.1,
    hSingle.2.1,
    hSingle.2.2.2,
    hSoloBind,
    hSoloSound,
    rfl,
    rfl,
    hForgedBlock.1 forgedTargetAsm (List.Mem.head _),
    hPostForgedVerdict,
    hForgedBlock.2,
    fun _ obF ws => unpinned_certGate_blocks_coreVerified obF ws,
    zcPermutedBadGate_batchAssumption_forged,
    rfl,
    hPermBlock.1 forgedTargetAsm (List.Mem.head _),
    hPermBlock.2,
    fun _ obP ws =>
      inPlaceCertGate_crossGate_preserves_other_pinned_assumption
        zcAddScaledGate zcPermutedBadGate_ne_zcAddScaledGate obP ws,
    hSpoofBlock.1,
    hSpoofBlock.2,
    hDupBlock.1,
    hDupBlock.2,
    hSplitOther.2.1,
    hOtherBlock.2,
    hBad.1,
    hBad.2.1,
    hBad.2.2.2,
    rfl,
    hOver.1,
    hOver.2.1,
    hOver.2.2.2,
    hNoUnrecorded,
    rfl,
    hNoSmallPre⟩

/-! ## 5. `Anneal.Hybrid.CertifiedGate` Bridge Canaries (`zerocopy` Layout) -/

/-- `Anneal.Hybrid.CertifiedGate` checker for `zerocopy`'s
`layout::add_scaled_metadata`, stated over `extSemSpec addScaledMetadataSpec`
with no call-site binding metadata. -/
def zcAddScaledCertifiedGate :
    CertifiedGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      (extSemSpec addScaledMetadataSpec) where
  maxWitness := fun _ => 1
  wSize      := fun w => w
  check      := fun q y _ => Nat.beq y (q.1 + q.2.1 * q.2.2)
  sound      := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

/-- `zcAddScaledGate`'s exact underlying `CertifiedGate` (same checker, same
soundness proof, same `coneSha256`, same call encoder) re-labelled under a
different `opId`. -/
def zcRelabelledGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec :=
  InPlaceCertGate.ofCertifiedGate
    "zerocopy::layout::add_scaled_metadata_relabelled"
    zcAddScaledGate.coneSha256 encodeAddScaledCall
    (fun _ _ h => encodeAddScaledCall_inj h) zcAddScaledGate.toCertifiedGate

/-- First shared Suite 5 layout input `(64, 12, 8)` (`64 + 12 * 8 = 160`). -/
def zcAddScaledCall1 : Nat × Nat × Nat := (64, 12, 8)

/-- Second shared Suite 5 layout input `(32, 4, 8)` (`32 + 4 * 8 = 64`). -/
def zcAddScaledCall2 : Nat × Nat × Nat := (32, 4, 8)

/-- Shared two-call Suite 5 batch for `layout::add_scaled_metadata`. -/
def zcAddScaledCalls : List ((Nat × Nat × Nat) × Nat) :=
  [(zcAddScaledCall1, 160), (zcAddScaledCall2, 64)]

/-- Shared Suite 5 functional goal for `zcAddScaledCalls`. -/
def zcAddScaledGoal : Prop :=
  160 = addScaledMetadataSpec zcAddScaledCall1 ∧
    64 = addScaledMetadataSpec zcAddScaledCall2

/-- Shared Suite 5 call-bound `.opGate` assumption for `zcAddScaledCalls`. -/
def zcAddScaledBatchAsm : ExtAssumption :=
  zcAddScaledGate.batchAssumption "layout_calls_01" "goal_add_scaled_2calls"
    zcAddScaledCalls

/-- Shared Suite 5 admissibility proof for `zcAddScaledCalls`. -/
theorem zcAddScaledCallsPre : AllCallsPre AddScaledPre zcAddScaledCalls :=
  ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, True.intro⟩

/-- Shared Suite 5 root-pinned solo obligation on `zcAddScaledGate`. -/
def zcAddScaledSoloOb :
    GateObligation isPinnedZcGate zcAddScaledGate zcAddScaledGoal where
  prov              := .ring0Pinned rfl
  prov_valid        := rfl
  callBatchId       := "layout_calls_01"
  goalDigest        := "goal_add_scaled_2calls"
  calls             := zcAddScaledCalls
  preLedger         :=
    { taintedRun       := false
      effectiveGaps    := [.selectedUnitScope]
      effectivePlugins := [zcAddScaledBatchAsm] }
  batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
  goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
  calls_nonEmpty    := fun h => Nat.noConfusion (congrArg List.length h)
  has_assumption    := List.Mem.head _
  calls_admissible  := zcAddScaledCallsPre
  closed_over_calls := fun hS => ⟨hS.1, hS.2.1⟩

/-- Poisoned producer portfolio for `zcAddScaledCall1` ending in valid
`(.candidate 160 1)`. -/
def zcAddScaledPort1 : List (RawOutcome Unit Nat Nat) :=
  [.trapped, .prodErr (), .candidate 160 2, .candidate 161 1,
   .candidate 160 1]

/-- Poisoned producer portfolio for `zcAddScaledCall2` ending in valid
`(.candidate 64 1)`. -/
def zcAddScaledPort2 : List (RawOutcome Unit Nat Nat) :=
  [.candidate 65 1, .candidate 64 2, .candidate 64 1]

/-- Producer portfolio for `zcAddScaledCall1` with no accepted candidate. -/
def zcAddScaledPortBad : List (RawOutcome Unit Nat Nat) :=
  [.trapped, .prodErr (), .candidate 160 2, .candidate 161 1]

/-- Sound `CertifiedGate` identical to `zcAddScaledCertifiedGate` except with
`wSize := fun _ => 0` (accepting arbitrarily large witnesses). -/
def zcZeroSizeCertifiedGate :
    CertifiedGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      (extSemSpec addScaledMetadataSpec) where
  maxWitness := fun _ => 1
  wSize      := fun _ => 0
  check      := fun q y _ => Nat.beq y (q.1 + q.2.1 * q.2.2)
  sound      := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

/-- Sound `CertifiedGate` identical to `zcAddScaledCertifiedGate` except its
`check` also requires `w == 1` (rejecting witness `0`). -/
def zcWitCheckedCertifiedGate :
    CertifiedGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      (extSemSpec addScaledMetadataSpec) where
  maxWitness := fun _ => 1
  wSize      := fun w => w
  check      := fun q y w => Nat.beq y (q.1 + q.2.1 * q.2.2) && Nat.beq w 1
  sound      := fun _ _ _ _ _ hChk => nat_eq_of_beq (bool_and_left hChk)

/-- `zcZeroSizeCertifiedGate` wrapped with `zcAddScaledGate`'s exact binding
metadata, tampering **strictly** with `wSize`. -/
def zcZeroSizeGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec :=
  InPlaceCertGate.ofCertifiedGate zcAddScaledGate.opId
    zcAddScaledGate.coneSha256 encodeAddScaledCall
    (fun _ _ h => encodeAddScaledCall_inj h) zcZeroSizeCertifiedGate

/-- `zcWitCheckedCertifiedGate` wrapped with `zcAddScaledGate`'s exact binding
metadata, tampering **strictly** with `check`. -/
def zcWitCheckedGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec :=
  InPlaceCertGate.ofCertifiedGate zcAddScaledGate.opId
    zcAddScaledGate.coneSha256 encodeAddScaledCall
    (fun _ _ h => encodeAddScaledCall_inj h) zcWitCheckedCertifiedGate

/-- Two-sided `Anneal.Hybrid.CertifiedGate` bridge canary on the multi-call
`zerocopy::layout::add_scaled_metadata` obligation
(`calls = [((64, 12, 8), 160), ((32, 4, 8), 64)]`):
1. *Round trip:* `zcAddScaledGate.toCertifiedGate` is
   `zcAddScaledCertifiedGate`, and re-attaching `zcAddScaledGate`'s binding
   metadata to `zcAddScaledCertifiedGate` recovers `zcAddScaledGate`.
2. *`evalGate` verdicts:* `Anneal.Hybrid.evalGate` accepts the certified call
   `((64, 12, 8), 160)` with witness `1`, and rejects a bad output (`161`), an
   oversized witness (`2`), and a trapped producer with the matching
   `HybridErr`.
3. *Positional acceptance:* `EvalGateCallsOk` holds on `[1, 1]` and fails on a
   single-point witness list `[1]`, an oversized second witness `[1, 2]`, and a
   bad second output (`65`).
4. *Ledger conservation over `evalGate`:* `evalGate` acceptance of both recorded
   calls proves `AssuredObligation`, erases exactly the certified batch
   assumption, leaves `effectiveGaps` unchanged, and upgrades the pinned solo
   ledger to `.coreVerified`, while an unrelated `residualSimPlugin` ahead of
   the batch assumption survives the same discharge and blocks `.coreVerified`.
5. *Fail-closed rejection over `evalGate`:* the single-point witness list `[1]`
   leaves `preLedger` untouched, keeps `zcAddScaledBatchAsm`, and blocks
   `.coreVerified`.
6. *Re-labelling confers no pinning:* `zcRelabelledGate` shares
   `zcAddScaledGate`'s underlying `CertifiedGate`, so its checker **accepts**
   `[1, 1]`, yet its batch assumption differs from `zcAddScaledBatchAsm`, its
   own `.callerGate` obligation keeps `relabelAsm` after an accepted discharge,
   and under `isPinnedZcGate` it preserves every pre-ledger plugin and never
   reaches `.coreVerified` across **every** obligation and witness list; and
   under `noRing0PinnedGate` even the metadata-identical wrapping of
   `zcAddScaledCertifiedGate` is blocked. -/
theorem canary_certifiedGate_bridge_conserves_ledger :
    let obSolo := zcAddScaledSoloOb
    let obAppended : GateObligation isPinnedZcGate zcAddScaledGate
        zcAddScaledGoal :=
      { obSolo with
        preLedger :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [residualSimPlugin, zcAddScaledBatchAsm] }
        has_assumption := List.Mem.tail _ (List.Mem.head _) }
    let relabelAsm :=
      zcRelabelledGate.batchAssumption "layout_calls_01"
        "goal_add_scaled_2calls" zcAddScaledCalls
    let obRelabelled :
        GateObligation isPinnedZcGate zcRelabelledGate zcAddScaledGoal :=
      { prov              :=
          .callerGate zcRelabelledGate.opId zcRelabelledGate.coneSha256
        prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
        callBatchId       := "layout_calls_01"
        goalDigest        := "goal_add_scaled_2calls"
        calls             := zcAddScaledCalls
        preLedger         :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [relabelAsm] }
        batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
        goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
        calls_nonEmpty    :=
          fun h => Nat.noConfusion (congrArg List.length h)
        has_assumption    := List.Mem.head _
        calls_admissible  := zcAddScaledCallsPre
        closed_over_calls := fun hS => ⟨hS.1, hS.2.1⟩ }
    let rewrappedGate :=
      InPlaceCertGate.ofCertifiedGate zcAddScaledGate.opId
        zcAddScaledGate.coneSha256 encodeAddScaledCall
        (fun _ _ h => encodeAddScaledCall_inj h) zcAddScaledCertifiedGate
    zcAddScaledGate.toCertifiedGate = zcAddScaledCertifiedGate ∧
    rewrappedGate = zcAddScaledGate ∧
    evalGate (E := Unit) zcAddScaledCertifiedGate zcAddScaledCall1
        (.candidate 160 1) = .ok 160 ∧
    evalGate (E := Unit) zcAddScaledCertifiedGate zcAddScaledCall1
        (.candidate 161 1) = .error .rejectedByChecker ∧
    evalGate (E := Unit) zcAddScaledCertifiedGate zcAddScaledCall1
        (.candidate 160 2) = .error (.witnessOversized 2 1) ∧
    evalGate (E := Unit) zcAddScaledCertifiedGate zcAddScaledCall1 .trapped =
      .error .producerTrapped ∧
    EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls [1, 1] ∧
    ¬ EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls [1] ∧
    ¬ EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls [1, 2] ∧
    ¬ EvalGateCallsOk Unit zcAddScaledGate
        [(zcAddScaledCall1, 160), (zcAddScaledCall2, 65)] [1, 1] ∧
    AssuredObligation zcAddScaledGoal (obSolo.discharge [1, 1]) ∧
    (obSolo.discharge [1, 1]).effectivePlugins = [] ∧
    (obSolo.discharge [1, 1]).effectiveGaps = [.selectedUnitScope] ∧
    classifyAssurance (obSolo.discharge [1, 1]) = .coreVerified ∧
    (obAppended.discharge [1, 1]).effectivePlugins = [residualSimPlugin] ∧
    classifyAssurance (obAppended.discharge [1, 1]) ≠ .coreVerified ∧
    obSolo.discharge [1] = obSolo.preLedger ∧
    zcAddScaledBatchAsm ∈ (obSolo.discharge [1]).effectivePlugins ∧
    classifyAssurance (obSolo.discharge [1]) ≠ .coreVerified ∧
    zcRelabelledGate.toCertifiedGate = zcAddScaledGate.toCertifiedGate ∧
    zcRelabelledGate ≠ zcAddScaledGate ∧
    relabelAsm ≠ zcAddScaledBatchAsm ∧
    inPlaceGateCheckCalls zcRelabelledGate zcAddScaledCalls [1, 1] = true ∧
    relabelAsm ∈ (obRelabelled.discharge [1, 1]).effectivePlugins ∧
    classifyAssurance (obRelabelled.discharge [1, 1]) ≠ .coreVerified ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedZcGate zcRelabelledGate Goal')
       (wits : List Nat),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.discharge wits).effectivePlugins) ∧
      classifyAssurance (ob'.discharge wits) ≠ .coreVerified) ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation noRing0PinnedGate rewrappedGate Goal')
       (wits : List Nat),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.discharge wits).effectivePlugins) ∧
      classifyAssurance (ob'.discharge wits) ≠ .coreVerified) := by
  intro obSolo obAppended relabelAsm obRelabelled rewrappedGate
  have hAcc : EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls [1, 1] :=
    ⟨rfl, rfl, True.intro⟩
  have hRejOne :
      ¬ EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls [1] :=
    fun h => h.2
  have hRejOver :
      ¬ EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls [1, 2] := by
    intro h
    have hSnd :
        (Except.error (.witnessOversized 2 1) :
          Except (HybridErr Unit) Nat) = .ok 64 := h.2.1
    cases hSnd
  have hRejBadOut :
      ¬ EvalGateCallsOk Unit zcAddScaledGate
          [(zcAddScaledCall1, 160), (zcAddScaledCall2, 65)] [1, 1] := by
    intro h
    have hSnd :
        (Except.error .rejectedByChecker : Except (HybridErr Unit) Nat) =
          .ok 65 := h.2.1
    cases hSnd
  have hDelta :=
    certifiedGate_discharge_conserves_delta obSolo [] [1, 1] rfl hAcc
  have hNoPreRest : ¬ (zcAddScaledBatchAsm ∈ [residualSimPlugin]) :=
    not_mem_cons
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
      (fun h => by cases h)
  have hSplit :=
    certifiedGate_discharge_conserves_split obAppended [residualSimPlugin]
      [] [1, 1] rfl hNoPreRest hAcc
  have hAppBlock :=
    inPlaceCertGate_residual_plugin_blocks_coreVerified obAppended [1, 1]
      (List.Mem.head _)
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
  have hRej := certifiedGate_rejected_preserves_ledger obSolo [1] hRejOne
  have hRelabelNe : zcRelabelledGate ≠ zcAddScaledGate :=
    fun hEq =>
      str_ne_of_beq_false rfl (congrArg InPlaceCertGate.opId hEq)
  have hRelabelAsmNe : relabelAsm ≠ zcAddScaledBatchAsm :=
    fun hEq =>
      str_ne_of_beq_false rfl
        (gateBatchAdapterId_inj (congrArg ExtAssumption.adapterId hEq)).1
  have hRelBlock :=
    ofCertifiedGate_relabel_preserves_pinned_assumption zcAddScaledGate
      "zerocopy::layout::add_scaled_metadata_relabelled"
      zcAddScaledGate.coneSha256 encodeAddScaledCall
      (fun _ _ h => encodeAddScaledCall_inj h) (str_ne_of_beq_false rfl)
      obRelabelled [1, 1]
  exact ⟨rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    hAcc,
    hRejOne,
    hRejOver,
    hRejBadOut,
    (hDelta.2.2.2 rfl).1,
    hDelta.2.1,
    hDelta.2.2.1,
    (hDelta.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩,
    hSplit.2.1,
    hAppBlock.2,
    hRej.1,
    hRej.2.1,
    hRej.2.2,
    rfl,
    hRelabelNe,
    hRelabelAsmNe,
    rfl,
    hRelBlock.1 relabelAsm (List.Mem.head _),
    hRelBlock.2,
    fun _ ob' wits =>
      ofCertifiedGate_relabel_preserves_pinned_assumption zcAddScaledGate
        "zerocopy::layout::add_scaled_metadata_relabelled"
        zcAddScaledGate.coneSha256 encodeAddScaledCall
        (fun _ _ h => encodeAddScaledCall_inj h) (str_ne_of_beq_false rfl)
        ob' wits,
    fun _ ob' wits =>
      ofCertifiedGate_unpinned_blocks_coreVerified zcAddScaledGate.opId
        zcAddScaledGate.coneSha256 encodeAddScaledCall
        (fun _ _ h => encodeAddScaledCall_inj h) zcAddScaledCertifiedGate
        ob' wits⟩

/-- `zcAddScaledGate` re-wrapped with identical `opId`, `encodeCall`, and
underlying `CertifiedGate`, tampering **strictly** with `coneSha256`. -/
def zcTamperedConeGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec :=
  InPlaceCertGate.ofCertifiedGate zcAddScaledGate.opId
    "sha256:tampered_cone_99" encodeAddScaledCall
    (fun _ _ h => encodeAddScaledCall_inj h) zcAddScaledGate.toCertifiedGate

/-- `zcAddScaledGate` re-wrapped with identical `opId`, `coneSha256`, and
underlying `CertifiedGate`, tampering **strictly** with `encodeCall` via the
permuted encoder `encodePermutedAddScaledCall` (so its `batchAssumption` on the
valid call `((64, 12, 8), 160)` collides with `zcAddScaledGate`'s on the false
call `((64, 12, 8), 0)`). -/
def zcPermutedOfCertifiedGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec :=
  InPlaceCertGate.ofCertifiedGate zcAddScaledGate.opId
    zcAddScaledGate.coneSha256 encodePermutedAddScaledCall
    (fun _ _ h => encodePermutedAddScaledCall_inj h)
    zcAddScaledGate.toCertifiedGate

/-- `zcPermutedOfCertifiedGate` on the valid call `((64, 12, 8), 160)` produces
the same `batchAssumption` as `zcAddScaledGate` on the false call
`((64, 12, 8), 0)`, for every batch label and goal tag. The proof rewrites the
one permuted call encoding, as `zcPermutedBadGate_batchAssumption_forged` does,
so the kernel never evaluates the unary `natTagStr` digests. -/
theorem zcPermutedOfCertifiedGate_batchAssumption_forged
    (callBatchId goalDigest : String) :
    zcPermutedOfCertifiedGate.batchAssumption callBatchId goalDigest
      [((64, 12, 8), 160)] =
    zcAddScaledGate.batchAssumption callBatchId goalDigest
      [((64, 12, 8), 0)] := by
  have hSwap :
      swapForgedAddScaledCall ((64, 12, 8), 160) = ((64, 12, 8), 0) := rfl
  have hEnc :
      zcPermutedOfCertifiedGate.encodeCall ((64, 12, 8), 160) =
        zcAddScaledGate.encodeCall ((64, 12, 8), 0) :=
    congrArg encodeAddScaledCall hSwap
  unfold InPlaceCertGate.batchAssumption InPlaceCertGate.encodeCalls
    mapEncodeCalls
  dsimp only [List.foldr]
  rw [hEnc]
  rfl

/-- Sound `CertifiedGate` for `addScaledMetadataSpec` identical to
`zcAddScaledCertifiedGate` except with widened `maxWitness := fun _ => 2`. -/
def zcWidenedMaxWitCertifiedGate :
    CertifiedGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      (extSemSpec addScaledMetadataSpec) where
  maxWitness := fun _ => 2
  wSize      := fun w => w
  check      := fun q y _ => Nat.beq y (q.1 + q.2.1 * q.2.2)
  sound      := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

/-- `zcWidenedMaxWitCertifiedGate` wrapped with `zcAddScaledGate`'s exact
`opId`, `coneSha256`, and `encodeCall`, tampering **strictly** with the
underlying `CertifiedGate` (`maxWitness = 2` vs `1`). -/
def zcWidenedGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec :=
  InPlaceCertGate.ofCertifiedGate zcAddScaledGate.opId
    zcAddScaledGate.coneSha256 encodeAddScaledCall
    (fun _ _ h => encodeAddScaledCall_inj h) zcWidenedMaxWitCertifiedGate

/-- Extended `Anneal.Hybrid` bridge canary covering:
1. *Multi-call `BoolCertCut` composition & projection:* per-call
   `gateCheckBounded` `BoolCertCut`s compose via
   `inPlaceGateCheckCalls_cons_of_certGateCut` + `_nil_certGateCut` (and
   `_singleton_of_certGateCut`), project back via `_head_` / `_tail_`, seal
   `inPlaceCertGate_certGateCut_sound` and `evalGateCallsOk_sound`, and satisfy
   the solo-ledger converse
   `certifiedGate_pinned_solo_coreVerified_implies_evalGateCallsOk`.
2. *`firstAccepted` portfolio, `toOption`, and `withFallback`:* poisoned
   portfolios (trapped, producer error, oversized witness, wrong output before
   a valid candidate) extract witnesses by `rfl` via `firstAcceptedWitnessOpt`,
   discharge `obSolo` to `.coreVerified` via
   `certifiedGate_firstAccepted_discharge_conserves_delta`, and compose with
   `withFallback` and `toOption`.
3. *Oversized witness, boundary-gap, and taint fail-closed preservation:* an
   oversized witness at index `1` (`[1, 2]`) leaves `obSolo.preLedger` intact
   via `certifiedGate_oversized_witness_preserves_ledger`, and an accepted
   discharge on a boundary-gapped or tainted ledger still blocks
   `.coreVerified`.
4. *All 4 tampering axes on `ofCertifiedGate`:* tampering with `coneSha256`
   alone (`zcTamperedConeGate`), `encodeCall` alone
   (`zcPermutedOfCertifiedGate`, despite colliding `batchAssumption` with false
   call `((64, 12, 8), 0)`), or `maxWitness` alone (`zcWidenedGate`, despite
   accepting `[1, 2]`) is universally blocked under `isPinnedZcGate` via
   `ofCertifiedGate_tampered_preserves_pinned_assumption`.
5. *Deterministic `HybridRefines` ratchet & `EffectMask.le`:* ratcheting a
   single-producer component to a stronger-effect `firstAccepted` portfolio
   preserves exact pointwise outputs and yields `EffectMask.le` via
   `extSemSpec_ratchet_pointwise_and_mask`. -/
theorem canary_certifiedGate_combinators_tampering_and_ratchet :
    let obSolo := zcAddScaledSoloOb
    let obBoundGap :
        GateObligation isPinnedZcGate zcAddScaledGate zcAddScaledGoal :=
      { obSolo with
        preLedger :=
          { taintedRun       := false
            effectiveGaps    := [.assumedExternalCallee "unverified_helper"]
            effectivePlugins := [zcAddScaledBatchAsm] } }
    let obTainted :
        GateObligation isPinnedZcGate zcAddScaledGate zcAddScaledGoal :=
      { obSolo with
        preLedger :=
          { taintedRun       := true
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [zcAddScaledBatchAsm] } }
    let mWeak : EffectMask :=
      { terminates := false, noUnwind := true, noAbort := false }
    let mStrong : EffectMask :=
      { terminates := true, noUnwind := true, noAbort := true }
    let cOld : HybridComponent (Nat × Nat × Nat) Unit Nat :=
      { mask := mWeak
        run  := fun q =>
          evalGate zcAddScaledGate.toCertifiedGate q
            (.candidate (addScaledMetadataSpec q) 1) }
    let cNew : HybridComponent (Nat × Nat × Nat) Unit Nat :=
      { mask := mStrong
        run  := fun q =>
          firstAccepted zcAddScaledGate.toCertifiedGate q
            [.trapped, .candidate (addScaledMetadataSpec q) 2,
             .candidate (addScaledMetadataSpec q) 1] }
    -- 1. Multi-call BoolCertCut composition, projection, and converse
    BoolCertCut
        (inPlaceGateCheckCalls zcAddScaledGate [(zcAddScaledCall1, 160)])
        [1] ∧
    BoolCertCut (inPlaceGateCheckCalls zcAddScaledGate zcAddScaledCalls)
        [1, 1] ∧
    inPlaceGateBoundedCheck zcAddScaledGate (zcAddScaledCall1, 160, 1) =
      gateCheckBounded zcAddScaledGate.toCertifiedGate
        (zcAddScaledCall1, 160, 1) ∧
    160 = addScaledMetadataSpec zcAddScaledCall1 ∧
    64 = addScaledMetadataSpec zcAddScaledCall2 ∧
    AllCallsSound addScaledMetadataSpec zcAddScaledCalls ∧
    EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls [1, 1] ∧
    -- 2. firstAccepted portfolio, witness extraction, toOption, withFallback
    toOption
        (evalGate (E := Unit) zcAddScaledGate.toCertifiedGate zcAddScaledCall1
          (.candidate 160 1)) = some 160 ∧
    firstAcceptedWitnessOpt zcAddScaledGate zcAddScaledCall1 zcAddScaledPort1 =
      some (160, 1) ∧
    firstAcceptedWitnessOpt zcAddScaledGate zcAddScaledCall2 zcAddScaledPort2 =
      some (64, 1) ∧
    (∃ wits,
      EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls wits ∧
      classifyAssurance (obSolo.discharge wits) = .coreVerified) ∧
    withFallback zcAddScaledCall1
      (evalGate (E := Unit) zcAddScaledGate.toCertifiedGate zcAddScaledCall1
        .trapped)
      addScaledMetadataSpec = addScaledMetadataSpec zcAddScaledCall1 ∧
    withFallback zcAddScaledCall1
      (firstAccepted zcAddScaledGate.toCertifiedGate zcAddScaledCall1
        zcAddScaledPort1)
      addScaledMetadataSpec = addScaledMetadataSpec zcAddScaledCall1 ∧
    -- 3. Oversized witness, boundary-gap, and taint fail-closed preservation
    obSolo.discharge [1, 2] = obSolo.preLedger ∧
    zcAddScaledBatchAsm ∈ (obSolo.discharge [1, 2]).effectivePlugins ∧
    classifyAssurance (obSolo.discharge [1, 2]) ≠ .coreVerified ∧
    classifyAssurance (obBoundGap.discharge [1, 1]) ≠ .coreVerified ∧
    classifyAssurance (obTainted.discharge [1, 1]) = .tainted ∧
    -- 4. Tampered coneSha256, permuted encodeCall, and widened maxWitness
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedZcGate zcTamperedConeGate Goal')
       (wits : List Nat),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.discharge wits).effectivePlugins) ∧
      classifyAssurance (ob'.discharge wits) ≠ .coreVerified) ∧
    zcPermutedOfCertifiedGate.batchAssumption "layout_calls_01"
        "goal_add_scaled_1call" [(zcAddScaledCall1, 160)] =
      zcAddScaledGate.batchAssumption "layout_calls_01"
        "goal_add_scaled_1call" [(zcAddScaledCall1, 0)] ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedZcGate zcPermutedOfCertifiedGate Goal')
       (wits : List Nat),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.discharge wits).effectivePlugins) ∧
      classifyAssurance (ob'.discharge wits) ≠ .coreVerified) ∧
    inPlaceGateCheckCalls zcWidenedGate zcAddScaledCalls [1, 2] = true ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedZcGate zcWidenedGate Goal')
       (wits : List Nat),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.discharge wits).effectivePlugins) ∧
      classifyAssurance (ob'.discharge wits) ≠ .coreVerified) ∧
    -- 5. Deterministic HybridRefines ratchet and EffectMask.le equivalence
    EffectMask.le mWeak mStrong ∧
    (∀ q, AddScaledPre q → ∀ y, cOld.run q = .ok y → cNew.run q = .ok y) := by
  intro obSolo obBoundGap obTainted mWeak mStrong cOld cNew
  have hPre1 : AddScaledPre zcAddScaledCall1 := zcAddScaledCallsPre.1
  have hPre2 : AddScaledPre zcAddScaledCall2 := zcAddScaledCallsPre.2.1
  -- 1. Multi-call BoolCertCut composition, projection, and converse
  have hCut1 :
      BoolCertCut (gateCheckBounded zcAddScaledGate.toCertifiedGate)
        (zcAddScaledCall1, 160, 1) :=
    BoolCertCut.seal _ _ rfl
  have hCut2 :
      BoolCertCut (gateCheckBounded zcAddScaledGate.toCertifiedGate)
        (zcAddScaledCall2, 64, 1) :=
    BoolCertCut.seal _ _ rfl
  have hSing :
      BoolCertCut
        (inPlaceGateCheckCalls zcAddScaledGate [(zcAddScaledCall1, 160)])
        [1] :=
    inPlaceGateCheckCalls_singleton_of_certGateCut zcAddScaledGate hCut1
  have hBatch :
      BoolCertCut (inPlaceGateCheckCalls zcAddScaledGate zcAddScaledCalls)
        [1, 1] :=
    inPlaceGateCheckCalls_cons_of_certGateCut zcAddScaledGate hCut1
      (inPlaceGateCheckCalls_cons_of_certGateCut zcAddScaledGate hCut2
        (inPlaceGateCheckCalls_nil_certGateCut zcAddScaledGate))
  have hProj1 :
      BoolCertCut (gateCheckBounded zcAddScaledGate.toCertifiedGate)
        (zcAddScaledCall1, 160, 1) :=
    certGateCut_head_of_inPlaceGateCheckCalls zcAddScaledGate hBatch
  have hSound1 : 160 = addScaledMetadataSpec zcAddScaledCall1 :=
    inPlaceCertGate_certGateCut_sound zcAddScaledGate hPre1 hProj1
  have hTail :
      BoolCertCut
        (inPlaceGateCheckCalls zcAddScaledGate [(zcAddScaledCall2, 64)])
        [1] :=
    certGateCut_tail_of_inPlaceGateCheckCalls zcAddScaledGate hBatch
  have hSound2 : 64 = addScaledMetadataSpec zcAddScaledCall2 :=
    inPlaceCertGate_certGateCut_sound zcAddScaledGate hPre2
      (certGateCut_head_of_inPlaceGateCheckCalls zcAddScaledGate hTail)
  have hAccFromCut :
      EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls [1, 1] :=
    evalGateCallsOk_of_certGateCut Unit hBatch
  have hAllSound : AllCallsSound addScaledMetadataSpec zcAddScaledCalls :=
    evalGateCallsOk_sound zcAddScaledGate zcAddScaledCalls [1, 1]
      zcAddScaledCallsPre hAccFromCut
  have hSoloDelta :=
    certifiedGate_discharge_conserves_delta obSolo [] [1, 1] rfl hAccFromCut
  have hSoloCore :
      classifyAssurance (obSolo.discharge [1, 1]) = .coreVerified :=
    (hSoloDelta.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩
  have hConv :=
    certifiedGate_pinned_solo_coreVerified_implies_evalGateCallsOk Unit
      zcAddScaledGate "layout_calls_01" "goal_add_scaled_2calls"
      zcAddScaledCalls obSolo [1, 1] rfl hSoloCore
  -- 2. firstAccepted portfolio, toOption, and withFallback
  have hPortOk :
      FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1, zcAddScaledPort2] :=
    ⟨rfl, rfl, True.intro⟩
  have hPortDischarge :=
    certifiedGate_firstAccepted_discharge_conserves_delta obSolo []
      [zcAddScaledPort1, zcAddScaledPort2] rfl hPortOk
  have hPortWitness :
      ∃ wits,
        EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls wits ∧
        classifyAssurance (obSolo.discharge wits) = .coreVerified := by
    have ⟨wits, _, hAccW, hRestW⟩ := hPortDischarge
    exact ⟨wits, hAccW, (hRestW.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩⟩
  have hToOpt :
      toOption
        (evalGate (E := Unit) zcAddScaledGate.toCertifiedGate zcAddScaledCall1
          (.candidate 160 1)) = some 160 :=
    rfl
  have hBndEq :
      inPlaceGateBoundedCheck zcAddScaledGate (zcAddScaledCall1, 160, 1) =
        gateCheckBounded zcAddScaledGate.toCertifiedGate
          (zcAddScaledCall1, 160, 1) :=
    inPlaceGateBoundedCheck_eq_gateCheckBounded zcAddScaledGate
      (zcAddScaledCall1, 160, 1)
  have hFbTrap :=
    inPlaceCertGate_withFallback_sound zcAddScaledGate zcAddScaledCall1
      (.trapped : RawOutcome Unit Nat Nat) addScaledMetadataSpec hPre1
      (fun _ _ => rfl)
  have hFbPort :=
    inPlaceCertGate_withFallback_firstAccepted_sound zcAddScaledGate
      zcAddScaledCall1 zcAddScaledPort1 addScaledMetadataSpec hPre1
      (fun _ _ => rfl)
  -- 3. Oversized witness, boundary-gap, and taint fail-closed preservation
  have hOver :
      obSolo.discharge [1, 2] = obSolo.preLedger ∧
      zcAddScaledBatchAsm ∈ (obSolo.discharge [1, 2]).effectivePlugins ∧
      classifyAssurance (obSolo.discharge [1, 2]) ≠ .coreVerified :=
    certifiedGate_oversized_witness_preserves_ledger obSolo
      [(zcAddScaledCall1, 160)] [] [1] [] zcAddScaledCall2 64 2 rfl rfl
      (Nat.lt_succ_self 1)
  have hBoundDelta :=
    certifiedGate_discharge_conserves_delta obBoundGap [] [1, 1] rfl
      hAccFromCut
  have hBoundNoCore :
      classifyAssurance (obBoundGap.discharge [1, 1]) ≠ .coreVerified := by
    intro hCore
    have hNoB := ((hBoundDelta.2.2.2 rfl).2.1 hCore).2.2
    change true = false at hNoB
    cases hNoB
  -- 4. All tampering axes on ofCertifiedGate
  have hConeNe : "sha256:tampered_cone_99" ≠ zcAddScaledGate.coneSha256 :=
    str_ne_of_beq_false rfl
  have hEncNe :
      ∃ c, encodePermutedAddScaledCall c ≠ zcAddScaledGate.encodeCall c :=
    ⟨(zcAddScaledCall1, 160), fun hEq => by
      have hPair : (zcAddScaledCall1, 0) = (zcAddScaledCall1, 160) :=
        encodeAddScaledCall_inj hEq
      exact Nat.noConfusion (congrArg Prod.snd hPair)⟩
  have hWidenedNe :
      zcWidenedMaxWitCertifiedGate ≠ zcAddScaledGate.toCertifiedGate :=
    certifiedGate_ne_of_maxWitness_ne (x := zcAddScaledCall1)
      (fun hEq => Nat.noConfusion (Nat.succ.inj hEq))
  -- 5. Deterministic HybridRefines ratchet and EffectMask.le equivalence
  have hOldSound :
      ResultSound AddScaledPre (extSemSpec addScaledMetadataSpec) cOld.run :=
    inPlaceCertGate_evalGate_resultSound zcAddScaledGate
      (fun q => .candidate (addScaledMetadataSpec q) 1)
  have hNewSound :
      ResultSound AddScaledPre (extSemSpec addScaledMetadataSpec) cNew.run :=
    inPlaceCertGate_firstAccepted_resultSound zcAddScaledGate
      (fun q =>
        [.trapped, .candidate (addScaledMetadataSpec q) 2,
         .candidate (addScaledMetadataSpec q) 1])
  have hMaskLe : maskLe cOld.mask cNew.mask :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hRef : HybridRefines AddScaledPre (extSemSpec addScaledMetadataSpec)
      cOld cNew := by
    refine ⟨hMaskLe, hNewSound, ?_⟩
    intro q _ _ _
    refine ⟨addScaledMetadataSpec q, ?_⟩
    dsimp only [cNew, firstAccepted, firstAcceptedOpt, firstAcceptedStep,
      List.foldr, evalGate, InPlaceCertGate.toCertifiedGate, zcAddScaledGate,
      addScaledMetadataSpec]
    rw [nat_beq_refl (q.1 + q.2.1 * q.2.2)]
  have hRatchet := extSemSpec_ratchet_pointwise_and_mask hOldSound hRef
  exact ⟨hSing,
    hBatch,
    hBndEq,
    hSound1,
    hSound2,
    hAllSound,
    hConv.2.2.2.2.1,
    hToOpt,
    rfl,
    rfl,
    hPortWitness,
    hFbTrap,
    hFbPort,
    hOver.1,
    hOver.2.1,
    hOver.2.2,
    hBoundNoCore,
    rfl,
    fun _ ob' wits =>
      ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
        zcAddScaledGate.opId "sha256:tampered_cone_99" encodeAddScaledCall
        (fun _ _ h => encodeAddScaledCall_inj h)
        zcAddScaledGate.toCertifiedGate (Or.inr (Or.inl hConeNe)) ob' wits,
    zcPermutedOfCertifiedGate_batchAssumption_forged "layout_calls_01"
      "goal_add_scaled_1call",
    fun _ ob' wits =>
      ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
        zcAddScaledGate.opId zcAddScaledGate.coneSha256
        encodePermutedAddScaledCall
        (fun _ _ h => encodePermutedAddScaledCall_inj h)
        zcAddScaledGate.toCertifiedGate
        (Or.inr (Or.inr (Or.inl hEncNe))) ob' wits,
    rfl,
    fun _ ob' wits =>
      ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
        zcAddScaledGate.opId zcAddScaledGate.coneSha256 encodeAddScaledCall
        (fun _ _ h => encodeAddScaledCall_inj h) zcWidenedMaxWitCertifiedGate
        (Or.inr (Or.inr (Or.inr hWidenedNe))) ob' wits,
    hRatchet.1,
    hRatchet.2⟩

/-- Two-sided portfolio-extraction and `ofCertifiedGate`-tampering canary on
the multi-call `zerocopy::layout::add_scaled_metadata` obligation
(`calls = [((64, 12, 8), 160), ((32, 4, 8), 64)]`):
1. *Computed witnesses:* `firstAcceptedWitnesses` on the poisoned portfolios
   `[zcAddScaledPort1, zcAddScaledPort2]` (trapped, producer error, oversized
   witness, and wrong output ahead of each valid candidate) returns exactly
   `some [1, 1]`, and the batch named by
   `certifiedGate_firstAccepted_discharge_conserves_delta` is that list, which
   upgrades the pinned solo ledger to `.coreVerified`; `firstAccepted`
   acceptance also yields a bounded witness for `evalGate`.
2. *Fail-closed extraction:* `zcAddScaledPortBad` holds no accepted candidate,
   so `firstAcceptedWitnessOpt` extracts `none`, `firstAccepted` reports the
   last rejection and accepts no output, `firstAcceptedWitnesses` returns
   `none`, and `FirstAcceptedCallsOk` fails; a missing second portfolio fails
   the same way, and a wrong recorded output at the second position (`65`)
   yields `none` for **every** portfolio list.
3. *Error-type independence:* `EvalGateCallsOk` at producer-error type `Unit`
   transfers to `Nat`.
4. *Exact characterization and remaining axes:* `ofCertifiedGate_eq_iff`
   recovers `zcAddScaledGate` from its own four components and separates
   `zcTamperedConeGate` from it, and both round-trip laws hold on tampered
   gates too; a sound gate with `wSize := 0` (which accepts the oversized
   witnesses `[5, 9]`) and a sound gate whose `check` also inspects the
   witness each differ from `zcAddScaledGate.toCertifiedGate`, and wrapping
   either under `zcAddScaledGate`'s exact metadata is blocked under
   `isPinnedZcGate` across **every** obligation and witness list.
5. *Non-vacuous `CertifiedGate`-axis blocking:* `zcWidenedGate` shares
   `zcAddScaledGate`'s `opId`, `coneSha256`, and encoder, so its batch
   assumption **is** `zcAddScaledBatchAsm`, and it accepts the oversized
   witnesses `[1, 2]` that `zcAddScaledGate` rejects; a concrete `.callerGate`
   obligation on the pinned gate's own solo ledger is nevertheless left with
   `zcAddScaledBatchAsm` after that accepted discharge and classifies as
   `.verifiedWithExtensions`, never `.coreVerified`. -/
theorem canary_certifiedGate_portfolio_extraction_two_sided :
    let obSolo := zcAddScaledSoloOb
    let obWidened :
        GateObligation isPinnedZcGate zcWidenedGate zcAddScaledGoal :=
      { prov              :=
          .callerGate zcWidenedGate.opId zcWidenedGate.coneSha256
        prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
        callBatchId       := "layout_calls_01"
        goalDigest        := "goal_add_scaled_2calls"
        calls             := zcAddScaledCalls
        preLedger         :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [zcAddScaledBatchAsm] }
        batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
        goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
        calls_nonEmpty    :=
          fun h => Nat.noConfusion (congrArg List.length h)
        has_assumption    := List.Mem.head _
        calls_admissible  := zcAddScaledCallsPre
        closed_over_calls := fun hS => ⟨hS.1, hS.2.1⟩ }
    firstAcceptedWitnesses zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1, zcAddScaledPort2] = some [1, 1] ∧
    FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1, zcAddScaledPort2] ∧
    classifyAssurance (obSolo.discharge [1, 1]) = .coreVerified ∧
    AllCallsSound addScaledMetadataSpec zcAddScaledCalls ∧
    160 = addScaledMetadataSpec zcAddScaledCall1 ∧
    (∃ w : Nat,
      evalGate (E := Unit) zcAddScaledGate.toCertifiedGate zcAddScaledCall1
          (.candidate 160 w) = .ok 160 ∧
        inPlaceGateBoundedCheck zcAddScaledGate (zcAddScaledCall1, 160, w) =
          true) ∧
    firstAcceptedWitnessOpt zcAddScaledGate zcAddScaledCall1
        zcAddScaledPortBad = none ∧
    firstAccepted zcAddScaledGate.toCertifiedGate zcAddScaledCall1
        zcAddScaledPortBad = .error .rejectedByChecker ∧
    (∀ y, firstAccepted zcAddScaledGate.toCertifiedGate zcAddScaledCall1
        zcAddScaledPortBad ≠ .ok y) ∧
    firstAcceptedWitnesses zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPortBad, zcAddScaledPort2] = none ∧
    ¬ FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPortBad, zcAddScaledPort2] ∧
    firstAcceptedWitnesses zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1] = none ∧
    ¬ FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1] ∧
    firstAcceptedWitnesses zcAddScaledGate
        [(zcAddScaledCall1, 160), (zcAddScaledCall2, 65)]
        [zcAddScaledPort1, zcAddScaledPort2] = none ∧
    (∀ (ps : List (List (RawOutcome Unit Nat Nat))),
      firstAcceptedWitnesses zcAddScaledGate
        [(zcAddScaledCall1, 160), (zcAddScaledCall2, 65)] ps = none) ∧
    EvalGateCallsOk Nat zcAddScaledGate zcAddScaledCalls [1, 1] ∧
    InPlaceCertGate.ofCertifiedGate zcAddScaledGate.opId
        zcAddScaledGate.coneSha256 encodeAddScaledCall
        (fun _ _ h => encodeAddScaledCall_inj h) zcAddScaledCertifiedGate =
      zcAddScaledGate ∧
    zcTamperedConeGate ≠ zcAddScaledGate ∧
    zcZeroSizeGate.toCertifiedGate = zcZeroSizeCertifiedGate ∧
    InPlaceCertGate.ofCertifiedGate zcRelabelledGate.opId
        zcRelabelledGate.coneSha256 zcRelabelledGate.encodeCall
        zcRelabelledGate.encodeCall_inj zcRelabelledGate.toCertifiedGate =
      zcRelabelledGate ∧
    zcZeroSizeCertifiedGate ≠ zcAddScaledGate.toCertifiedGate ∧
    zcWitCheckedCertifiedGate ≠ zcAddScaledGate.toCertifiedGate ∧
    inPlaceGateCheckCalls zcZeroSizeGate zcAddScaledCalls [5, 9] = true ∧
    inPlaceGateCheckCalls zcAddScaledGate zcAddScaledCalls [5, 9] = false ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedZcGate zcZeroSizeGate Goal')
       (wits : List Nat),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.discharge wits).effectivePlugins) ∧
      classifyAssurance (ob'.discharge wits) ≠ .coreVerified) ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedZcGate zcWitCheckedGate Goal')
       (wits : List Nat),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.discharge wits).effectivePlugins) ∧
      classifyAssurance (ob'.discharge wits) ≠ .coreVerified) ∧
    zcWidenedGate.batchAssumption "layout_calls_01"
        "goal_add_scaled_2calls" zcAddScaledCalls = zcAddScaledBatchAsm ∧
    inPlaceGateCheckCalls zcWidenedGate zcAddScaledCalls [1, 2] = true ∧
    inPlaceGateCheckCalls zcAddScaledGate zcAddScaledCalls [1, 2] = false ∧
    zcAddScaledBatchAsm ∈ (obWidened.discharge [1, 2]).effectivePlugins ∧
    classifyAssurance (obWidened.discharge [1, 2]) =
      .verifiedWithExtensions ∧
    classifyAssurance (obWidened.discharge [1, 2]) ≠ .coreVerified := by
  intro obSolo obWidened
  have hPre1 : AddScaledPre zcAddScaledCall1 := zcAddScaledCallsPre.1
  have hPre2 : AddScaledPre zcAddScaledCall2 := zcAddScaledCallsPre.2.1
  have hExtract :
      firstAcceptedWitnesses zcAddScaledGate zcAddScaledCalls
          [zcAddScaledPort1, zcAddScaledPort2] = some [1, 1] :=
    rfl
  have hPortOk :
      FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1, zcAddScaledPort2] :=
    ⟨rfl, rfl, True.intro⟩
  have hPortCore :
      classifyAssurance (obSolo.discharge [1, 1]) = .coreVerified := by
    have ⟨wits, hSome, _, hRest⟩ :=
      certifiedGate_firstAccepted_discharge_conserves_delta obSolo []
        [zcAddScaledPort1, zcAddScaledPort2] rfl hPortOk
    have hWits : wits = [1, 1] :=
      Option.some.inj (Eq.trans hSome.symm hExtract)
    subst hWits
    exact (hRest.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩
  have hBadSecond :
      ¬ AllCallsSound addScaledMetadataSpec
          [(zcAddScaledCall1, 160), (zcAddScaledCall2, 65)] := by
    intro hS
    have hB : Nat.beq 65 64 = false := rfl
    have hEq : (65 : Nat) = 64 := hS.2.1
    rw [hEq, nat_beq_refl] at hB
    cases hB
  have hConeNe : zcTamperedConeGate ≠ zcAddScaledGate :=
    fun hEq =>
      str_ne_of_beq_false rfl
        ((ofCertifiedGate_eq_iff zcAddScaledGate zcAddScaledGate.opId
          "sha256:tampered_cone_99" encodeAddScaledCall
          (fun _ _ h => encodeAddScaledCall_inj h)
          zcAddScaledGate.toCertifiedGate).1 hEq).2.1
  have hZeroNe : zcZeroSizeCertifiedGate ≠ zcAddScaledGate.toCertifiedGate :=
    certifiedGate_ne_of_wSize_ne (w := 1) (fun hEq => Nat.noConfusion hEq)
  have hWitNe : zcWitCheckedCertifiedGate ≠ zcAddScaledGate.toCertifiedGate :=
    certifiedGate_ne_of_check_ne (x := zcAddScaledCall1) (y := 160) (w := 2)
      (fun hEq => Bool.noConfusion hEq)
  have hWidenedNe :
      zcWidenedMaxWitCertifiedGate ≠ zcAddScaledGate.toCertifiedGate :=
    certifiedGate_ne_of_maxWitness_ne (x := zcAddScaledCall1)
      (fun hEq => Nat.noConfusion (Nat.succ.inj hEq))
  have hWidenedBlock :=
    ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
      zcAddScaledGate.opId zcAddScaledGate.coneSha256 encodeAddScaledCall
      (fun _ _ h => encodeAddScaledCall_inj h) zcWidenedMaxWitCertifiedGate
      (Or.inr (Or.inr (Or.inr hWidenedNe))) obWidened [1, 2]
  exact ⟨hExtract,
    hPortOk,
    hPortCore,
    firstAcceptedCallsOk_sound zcAddScaledGate zcAddScaledCalls
      [zcAddScaledPort1, zcAddScaledPort2] zcAddScaledCallsPre hPortOk,
    inPlaceCertGate_firstAccepted_sound zcAddScaledGate zcAddScaledCall1
      zcAddScaledPort1 160 hPre1 rfl,
    inPlaceCertGate_firstAccepted_exists_witness zcAddScaledGate
      zcAddScaledCall1 zcAddScaledPort1 160 rfl,
    rfl,
    rfl,
    inPlaceCertGate_firstAccepted_ne_ok_of_witnessOpt_none zcAddScaledGate
      zcAddScaledCall1 zcAddScaledPortBad rfl,
    rfl,
    firstAcceptedCallsOk_false_of_witnesses_none zcAddScaledGate
      zcAddScaledCalls [zcAddScaledPortBad, zcAddScaledPort2] rfl,
    rfl,
    firstAcceptedCallsOk_false_of_witnesses_none zcAddScaledGate
      zcAddScaledCalls [zcAddScaledPort1] rfl,
    rfl,
    fun ps =>
      firstAcceptedWitnesses_none_of_not_allCallsSound zcAddScaledGate
        [(zcAddScaledCall1, 160), (zcAddScaledCall2, 65)] ps
        ⟨hPre1, hPre2, True.intro⟩ hBadSecond,
    (evalGateCallsOk_iff_err Unit Nat zcAddScaledGate zcAddScaledCalls
      [1, 1]).1 ⟨rfl, rfl, True.intro⟩,
    (ofCertifiedGate_eq_iff zcAddScaledGate zcAddScaledGate.opId
      zcAddScaledGate.coneSha256 encodeAddScaledCall
      (fun _ _ h => encodeAddScaledCall_inj h) zcAddScaledCertifiedGate).2
      ⟨rfl, rfl, rfl, rfl⟩,
    hConeNe,
    InPlaceCertGate.toCertifiedGate_ofCertifiedGate zcAddScaledGate.opId
      zcAddScaledGate.coneSha256 encodeAddScaledCall
      (fun _ _ h => encodeAddScaledCall_inj h) zcZeroSizeCertifiedGate,
    InPlaceCertGate.ofCertifiedGate_toCertifiedGate zcRelabelledGate,
    hZeroNe,
    hWitNe,
    rfl,
    rfl,
    fun _ ob' wits =>
      ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
        zcAddScaledGate.opId zcAddScaledGate.coneSha256 encodeAddScaledCall
        (fun _ _ h => encodeAddScaledCall_inj h) zcZeroSizeCertifiedGate
        (Or.inr (Or.inr (Or.inr hZeroNe))) ob' wits,
    fun _ ob' wits =>
      ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
        zcAddScaledGate.opId zcAddScaledGate.coneSha256 encodeAddScaledCall
        (fun _ _ h => encodeAddScaledCall_inj h) zcWitCheckedCertifiedGate
        (Or.inr (Or.inr (Or.inr hWitNe))) ob' wits,
    rfl,
    rfl,
    rfl,
    hWidenedBlock.1 zcAddScaledBatchAsm (List.Mem.head _),
    rfl,
    hWidenedBlock.2⟩

/-- Fail-closed mismatch extraction, direct existential-free portfolio
discharge, and concrete non-vacuous `.callerGate` obligations across all
remaining `ofCertifiedGate` tampering axes:
1. *Fail-closed recorded-output mismatch & extra-portfolio rejection:*
   `firstAcceptedWitnesses` rejects `[(zcAddScaledCall1, 161)]` against
   `[zcAddScaledPort1]` (even though `zcAddScaledPort1` has an accepted
   candidate `160`) via `firstAcceptedWitnesses_none_of_output_mismatch`, and
   rejects extra portfolios
   `[zcAddScaledPort1, zcAddScaledPort2, zcAddScaledPort1]`, refuting
   `FirstAcceptedCallsOk` in both cases.
2. *Direct existential-free portfolio discharge, end-to-end
   `dischargeFromPortfolios`, and `toOption`:*
   `firstAcceptedWitnesses_some_sound`,
   `firstAcceptedWitnesses_isSome_iff_firstAcceptedCallsOk`,
   `certifiedGate_firstAcceptedWitnesses_discharge_conserves_delta`, and
   `certifiedGate_firstAcceptedWitnesses_discharge_conserves_split` operate
   directly on `[1, 1]` with no existential unpacking (upgrading the solo
   ledger to `.coreVerified` while retaining `residualSimPlugin` on the split
   ledger), `GateObligation.dischargeFromPortfolios` upgrades the solo ledger
   and fails closed on rejected, wrong-output, unpinned, and tampered cases,
   and `inPlaceCertGate_toOption_evalGate_sound` establishes call 2.
3. *Concrete non-vacuous `.callerGate` obligations on every remaining tampered
   gate:*
   - `zcTamperedConeGate` (`coneSha256` tampered alone): accepts `[1, 1]`,
     retains both `coneAsm` and `zcAddScaledBatchAsm`, and classifies as
     `.verifiedWithExtensions ≠ .coreVerified`.
   - `zcPermutedOfCertifiedGate` (`encodeCall` tampered alone while reusing
     `zcAddScaledGate`'s `opId`, `coneSha256`, and `CertifiedGate`): its
     obligation for `[(zcAddScaledCall1, 160)]` collides with
     `zcAddScaledGate`'s assumption for the false call `((64, 12, 8), 0)`
     (`falseCallAsm`), accepts `[1]`, yet retains `falseCallAsm` and classifies
     as `.verifiedWithExtensions ≠ .coreVerified`.
   - `zcZeroSizeGate` (`wSize := 0` tampered alone, identical
     `zcAddScaledBatchAsm`): accepts oversized `[5, 9]` while `zcAddScaledGate`
     rejects `[5, 9]`, yet retains `zcAddScaledBatchAsm` and classifies as
     `.verifiedWithExtensions ≠ .coreVerified`.
   - `zcWitCheckedGate` (`check` tampered alone, identical
     `zcAddScaledBatchAsm`): rejects `[0, 0]` while `zcAddScaledGate` accepts
     `[0, 0]` (two-sided behavioral separation) and accepts `[1, 1]`, yet
     retains `zcAddScaledBatchAsm` and classifies as
     `.verifiedWithExtensions ≠ .coreVerified`. -/
theorem canary_certifiedGate_mismatch_and_concrete_tampering :
    let Goal1 : Prop := 160 = addScaledMetadataSpec zcAddScaledCall1
    let obSolo := zcAddScaledSoloOb
    let coneAsm :=
      zcTamperedConeGate.batchAssumption "layout_calls_01"
        "goal_add_scaled_2calls" zcAddScaledCalls
    let falseCallAsm :=
      zcAddScaledGate.batchAssumption "layout_calls_01"
        "goal_add_scaled_1call" [(zcAddScaledCall1, 0)]
    let badCalls := [(zcAddScaledCall1, 160), (zcAddScaledCall2, 65)]
    let badBatchAsm :=
      zcAddScaledGate.batchAssumption "layout_calls_01"
        "goal_add_scaled_bad2" badCalls
    let obBadOut : GateObligation isPinnedZcGate zcAddScaledGate True :=
      { prov              := .ring0Pinned rfl
        prov_valid        := rfl
        callBatchId       := "layout_calls_01"
        goalDigest        := "goal_add_scaled_bad2"
        calls             := badCalls
        preLedger         :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [badBatchAsm] }
        batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
        goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
        calls_nonEmpty    :=
          fun h => Nat.noConfusion (congrArg List.length h)
        has_assumption    := List.Mem.head _
        calls_admissible  := ⟨zcAddScaledCallsPre.1, zcAddScaledCallsPre.2.1,
                              True.intro⟩
        closed_over_calls := fun _ => True.intro }
    let obAppended :
        GateObligation isPinnedZcGate zcAddScaledGate zcAddScaledGoal :=
      { obSolo with
        preLedger :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [residualSimPlugin, zcAddScaledBatchAsm] }
        has_assumption := List.Mem.tail _ (List.Mem.head _) }
    let obCone :
        GateObligation isPinnedZcGate zcTamperedConeGate zcAddScaledGoal :=
      { prov              :=
          .callerGate zcTamperedConeGate.opId zcTamperedConeGate.coneSha256
        prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
        callBatchId       := "layout_calls_01"
        goalDigest        := "goal_add_scaled_2calls"
        calls             := zcAddScaledCalls
        preLedger         :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [coneAsm, zcAddScaledBatchAsm] }
        batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
        goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
        calls_nonEmpty    :=
          fun h => Nat.noConfusion (congrArg List.length h)
        has_assumption    := List.Mem.head _
        calls_admissible  := zcAddScaledCallsPre
        closed_over_calls := fun hS => ⟨hS.1, hS.2.1⟩ }
    let obPermOfCg :
        GateObligation isPinnedZcGate zcPermutedOfCertifiedGate Goal1 :=
      { prov              :=
          .callerGate zcPermutedOfCertifiedGate.opId
            zcPermutedOfCertifiedGate.coneSha256
        prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
        callBatchId       := "layout_calls_01"
        goalDigest        := "goal_add_scaled_1call"
        calls             := [(zcAddScaledCall1, 160)]
        preLedger         :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [falseCallAsm] }
        batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
        goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
        calls_nonEmpty    :=
          fun h => Nat.noConfusion (congrArg List.length h)
        has_assumption    := by
          dsimp only [zcAddScaledCall1, falseCallAsm]
          rw [zcPermutedOfCertifiedGate_batchAssumption_forged
                "layout_calls_01" "goal_add_scaled_1call"]
          exact List.Mem.head _
        calls_admissible  := ⟨zcAddScaledCallsPre.1, True.intro⟩
        closed_over_calls := fun hS => hS.1 }
    let obZeroSize :
        GateObligation isPinnedZcGate zcZeroSizeGate zcAddScaledGoal :=
      { prov              :=
          .callerGate zcZeroSizeGate.opId zcZeroSizeGate.coneSha256
        prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
        callBatchId       := "layout_calls_01"
        goalDigest        := "goal_add_scaled_2calls"
        calls             := zcAddScaledCalls
        preLedger         :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [zcAddScaledBatchAsm] }
        batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
        goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
        calls_nonEmpty    :=
          fun h => Nat.noConfusion (congrArg List.length h)
        has_assumption    := List.Mem.head _
        calls_admissible  := zcAddScaledCallsPre
        closed_over_calls := fun hS => ⟨hS.1, hS.2.1⟩ }
    let obWitChecked :
        GateObligation isPinnedZcGate zcWitCheckedGate zcAddScaledGoal :=
      { prov              :=
          .callerGate zcWitCheckedGate.opId zcWitCheckedGate.coneSha256
        prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
        callBatchId       := "layout_calls_01"
        goalDigest        := "goal_add_scaled_2calls"
        calls             := zcAddScaledCalls
        preLedger         :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [zcAddScaledBatchAsm] }
        batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
        goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
        calls_nonEmpty    :=
          fun h => Nat.noConfusion (congrArg List.length h)
        has_assumption    := List.Mem.head _
        calls_admissible  := zcAddScaledCallsPre
        closed_over_calls := fun hS => ⟨hS.1, hS.2.1⟩ }
    -- 1. Fail-closed recorded-output mismatch & extra-portfolio rejection
    firstAcceptedWitnesses zcAddScaledGate [(zcAddScaledCall1, 161)]
        [zcAddScaledPort1] = none ∧
    ¬ FirstAcceptedCallsOk Unit zcAddScaledGate [(zcAddScaledCall1, 161)]
        [zcAddScaledPort1] ∧
    firstAcceptedWitnesses zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1, zcAddScaledPort2, zcAddScaledPort1] = none ∧
    ¬ FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1, zcAddScaledPort2, zcAddScaledPort1] ∧
    -- 2. Direct existential-free portfolio discharge, iff, and toOption
    AllCallsSound addScaledMetadataSpec zcAddScaledCalls ∧
    FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1, zcAddScaledPort2] ∧
    64 = addScaledMetadataSpec zcAddScaledCall2 ∧
    (obSolo.discharge [1, 1]).effectivePlugins = [] ∧
    classifyAssurance (obSolo.discharge [1, 1]) = .coreVerified ∧
    (obAppended.discharge [1, 1]).effectivePlugins = [residualSimPlugin] ∧
    classifyAssurance (obAppended.discharge [1, 1]) ≠ .coreVerified ∧
    -- 2b. End-to-end dischargeFromPortfolios (positive, fail-closed, pinned)
    classifyAssurance
        (obSolo.dischargeFromPortfolios
          [zcAddScaledPort1, zcAddScaledPort2]) = .coreVerified ∧
    obSolo.dischargeFromPortfolios [zcAddScaledPortBad, zcAddScaledPort2] =
      obSolo.preLedger ∧
    (∀ (ps : List (List (RawOutcome Unit Nat Nat))),
      obBadOut.dischargeFromPortfolios ps = obBadOut.preLedger ∧
      badBatchAsm ∈ (obBadOut.dischargeFromPortfolios ps).effectivePlugins ∧
      classifyAssurance (obBadOut.dischargeFromPortfolios ps) ≠
        .coreVerified) ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation noRing0PinnedGate zcAddScaledGate Goal')
       (ps : List (List (RawOutcome Unit Nat Nat))),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.dischargeFromPortfolios ps).effectivePlugins) ∧
      classifyAssurance (ob'.dischargeFromPortfolios ps) ≠ .coreVerified) ∧
    (∀ (Goal' : Prop)
       (ob' : GateObligation isPinnedZcGate zcWidenedGate Goal')
       (ps : List (List (RawOutcome Unit Nat Nat))),
      (∀ p, p ∈ ob'.preLedger.effectivePlugins →
        p ∈ (ob'.dischargeFromPortfolios ps).effectivePlugins) ∧
      classifyAssurance (ob'.dischargeFromPortfolios ps) ≠ .coreVerified) ∧
    -- 3a. Concrete coneSha256-tampered obligation
    inPlaceGateCheckCalls zcTamperedConeGate zcAddScaledCalls [1, 1] = true ∧
    coneAsm ∈ (obCone.discharge [1, 1]).effectivePlugins ∧
    zcAddScaledBatchAsm ∈ (obCone.discharge [1, 1]).effectivePlugins ∧
    classifyAssurance (obCone.discharge [1, 1]) = .verifiedWithExtensions ∧
    classifyAssurance (obCone.discharge [1, 1]) ≠ .coreVerified ∧
    -- 3b. Concrete permuted-ofCertifiedGate obligation on false-call ledger
    inPlaceGateCheckCalls zcPermutedOfCertifiedGate [(zcAddScaledCall1, 160)]
        [1] = true ∧
    falseCallAsm ∈ (obPermOfCg.discharge [1]).effectivePlugins ∧
    classifyAssurance (obPermOfCg.discharge [1]) = .verifiedWithExtensions ∧
    classifyAssurance (obPermOfCg.discharge [1]) ≠ .coreVerified ∧
    -- 3c. Concrete wSize-tampered obligation accepting oversized [5, 9]
    inPlaceGateCheckCalls zcZeroSizeGate zcAddScaledCalls [5, 9] = true ∧
    inPlaceGateCheckCalls zcAddScaledGate zcAddScaledCalls [5, 9] = false ∧
    zcAddScaledBatchAsm ∈ (obZeroSize.discharge [5, 9]).effectivePlugins ∧
    classifyAssurance (obZeroSize.discharge [5, 9]) =
      .verifiedWithExtensions ∧
    classifyAssurance (obZeroSize.discharge [5, 9]) ≠ .coreVerified ∧
    -- 3d. Concrete check-tampered obligation (behavioral split on [0, 0])
    inPlaceGateCheckCalls zcWitCheckedGate zcAddScaledCalls [0, 0] = false ∧
    inPlaceGateCheckCalls zcAddScaledGate zcAddScaledCalls [0, 0] = true ∧
    inPlaceGateCheckCalls zcWitCheckedGate zcAddScaledCalls [1, 1] = true ∧
    zcAddScaledBatchAsm ∈ (obWitChecked.discharge [1, 1]).effectivePlugins ∧
    classifyAssurance (obWitChecked.discharge [1, 1]) =
      .verifiedWithExtensions ∧
    classifyAssurance (obWitChecked.discharge [1, 1]) ≠ .coreVerified := by
  intro Goal1 obSolo coneAsm falseCallAsm badCalls badBatchAsm obBadOut
    obAppended obCone obPermOfCg obZeroSize obWitChecked
  have hPre1 : AddScaledPre zcAddScaledCall1 := zcAddScaledCallsPre.1
  have hPre2 : AddScaledPre zcAddScaledCall2 := zcAddScaledCallsPre.2.1
  -- 1. Recorded-output mismatch and extra-portfolio fail-closed
  have hMismatchNone :
      firstAcceptedWitnesses zcAddScaledGate [(zcAddScaledCall1, 161)]
          [zcAddScaledPort1] = none :=
    firstAcceptedWitnesses_none_of_output_mismatch zcAddScaledGate
      zcAddScaledCall1 161 160 zcAddScaledPort1 [] [] hPre1 rfl
      (fun hEq => by
        have hB : Nat.beq 161 160 = false := rfl
        rw [hEq, nat_beq_refl] at hB
        cases hB)
  have hMismatchNoOk :
      ¬ FirstAcceptedCallsOk Unit zcAddScaledGate [(zcAddScaledCall1, 161)]
          [zcAddScaledPort1] :=
    firstAcceptedCallsOk_false_of_witnesses_none zcAddScaledGate
      [(zcAddScaledCall1, 161)] [zcAddScaledPort1] hMismatchNone
  have hExtraNone :
      firstAcceptedWitnesses zcAddScaledGate zcAddScaledCalls
          [zcAddScaledPort1, zcAddScaledPort2, zcAddScaledPort1] = none :=
    rfl
  have hExtraNoOk :
      ¬ FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls
          [zcAddScaledPort1, zcAddScaledPort2, zcAddScaledPort1] :=
    firstAcceptedCallsOk_false_of_witnesses_none zcAddScaledGate
      zcAddScaledCalls [zcAddScaledPort1, zcAddScaledPort2, zcAddScaledPort1]
      hExtraNone
  -- 2. Direct existential-free portfolio discharge, iff, and toOption
  have hSoundFromWits : AllCallsSound addScaledMetadataSpec zcAddScaledCalls :=
    firstAcceptedWitnesses_some_sound zcAddScaledGate zcAddScaledCalls
      [zcAddScaledPort1, zcAddScaledPort2] [1, 1] zcAddScaledCallsPre rfl
  have hIffOk :
      FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls
        [zcAddScaledPort1, zcAddScaledPort2] :=
    (firstAcceptedWitnesses_isSome_iff_firstAcceptedCallsOk zcAddScaledGate
      zcAddScaledCalls [zcAddScaledPort1, zcAddScaledPort2]
      zcAddScaledCallsPre).1 ⟨[1, 1], rfl⟩
  have hCall2ToOpt : 64 = addScaledMetadataSpec zcAddScaledCall2 :=
    inPlaceCertGate_toOption_evalGate_sound (E := Unit) zcAddScaledGate
      zcAddScaledCall2 (.candidate 64 1) 64 hPre2 rfl
  have hDirectDelta :=
    certifiedGate_firstAcceptedWitnesses_discharge_conserves_delta obSolo []
      [zcAddScaledPort1, zcAddScaledPort2] [1, 1] rfl rfl
  have hNoPreRest : ¬ (zcAddScaledBatchAsm ∈ [residualSimPlugin]) :=
    not_mem_cons
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
      (fun h => by cases h)
  have hDirectSplit :=
    certifiedGate_firstAcceptedWitnesses_discharge_conserves_split obAppended
      [residualSimPlugin] [] [zcAddScaledPort1, zcAddScaledPort2] [1, 1] rfl
      hNoPreRest rfl
  have hAppNoCore :
      classifyAssurance (obAppended.discharge [1, 1]) ≠ .coreVerified := by
    intro hCore
    have hPreNil := ((hDirectSplit.2.2.2 rfl).2.1 hCore).1
    cases hPreNil
  -- 2b. End-to-end dischargeFromPortfolios
  have hPortEndToEnd :=
    dischargeFromPortfolios_conserves_delta obSolo []
      [zcAddScaledPort1, zcAddScaledPort2] [1, 1] rfl rfl
  have hPortNone :=
    dischargeFromPortfolios_none_preserves_ledger obSolo
      [zcAddScaledPortBad, zcAddScaledPort2] rfl
  have hBadOutNotSound : ¬ AllCallsSound addScaledMetadataSpec badCalls := by
    intro hS
    have hB : Nat.beq 65 64 = false := rfl
    have hEq : (65 : Nat) = 64 := hS.2.1
    rw [hEq, nat_beq_refl] at hB
    cases hB
  have hWidenedNe :
      zcWidenedMaxWitCertifiedGate ≠ zcAddScaledGate.toCertifiedGate :=
    certifiedGate_ne_of_maxWitness_ne (x := zcAddScaledCall1)
      (fun hEq => Nat.noConfusion (Nat.succ.inj hEq))
  -- 3. Concrete non-vacuous .callerGate blocking on all 4 remaining axes
  have hConeNe : "sha256:tampered_cone_99" ≠ zcAddScaledGate.coneSha256 :=
    str_ne_of_beq_false rfl
  have hConeBlock :=
    ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
      zcAddScaledGate.opId "sha256:tampered_cone_99" encodeAddScaledCall
      (fun _ _ h => encodeAddScaledCall_inj h) zcAddScaledGate.toCertifiedGate
      (Or.inr (Or.inl hConeNe)) obCone [1, 1]
  have hEncNe :
      ∃ c, encodePermutedAddScaledCall c ≠ zcAddScaledGate.encodeCall c :=
    ⟨(zcAddScaledCall1, 160), fun hEq => by
      have hPair : (zcAddScaledCall1, 0) = (zcAddScaledCall1, 160) :=
        encodeAddScaledCall_inj hEq
      exact Nat.noConfusion (congrArg Prod.snd hPair)⟩
  have hPermBlock :=
    ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
      zcAddScaledGate.opId zcAddScaledGate.coneSha256
      encodePermutedAddScaledCall
      (fun _ _ h => encodePermutedAddScaledCall_inj h)
      zcAddScaledGate.toCertifiedGate (Or.inr (Or.inr (Or.inl hEncNe)))
      obPermOfCg [1]
  have hZeroNe : zcZeroSizeCertifiedGate ≠ zcAddScaledGate.toCertifiedGate :=
    certifiedGate_ne_of_wSize_ne (w := 1) (fun hEq => Nat.noConfusion hEq)
  have hZeroBlock :=
    ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
      zcAddScaledGate.opId zcAddScaledGate.coneSha256 encodeAddScaledCall
      (fun _ _ h => encodeAddScaledCall_inj h) zcZeroSizeCertifiedGate
      (Or.inr (Or.inr (Or.inr hZeroNe))) obZeroSize [5, 9]
  have hWitNe : zcWitCheckedCertifiedGate ≠ zcAddScaledGate.toCertifiedGate :=
    certifiedGate_ne_of_check_ne (x := zcAddScaledCall1) (y := 160) (w := 2)
      (fun hEq => Bool.noConfusion hEq)
  have hWitBlock :=
    ofCertifiedGate_tampered_preserves_pinned_assumption zcAddScaledGate
      zcAddScaledGate.opId zcAddScaledGate.coneSha256 encodeAddScaledCall
      (fun _ _ h => encodeAddScaledCall_inj h) zcWitCheckedCertifiedGate
      (Or.inr (Or.inr (Or.inr hWitNe))) obWitChecked [1, 1]
  exact ⟨hMismatchNone,
    hMismatchNoOk,
    hExtraNone,
    hExtraNoOk,
    hSoundFromWits,
    hIffOk,
    hCall2ToOpt,
    hDirectDelta.2.1,
    (hDirectDelta.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩,
    hDirectSplit.2.1,
    hAppNoCore,
    (hPortEndToEnd.2.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩,
    hPortNone.1,
    fun ps =>
      dischargeFromPortfolios_not_allCallsSound_preserves_ledger obBadOut ps
        hBadOutNotSound,
    fun _ ob' ps => dischargeFromPortfolios_unpinned_blocks_coreVerified ob' ps,
    fun _ ob' ps =>
      dischargeFromPortfolios_tampered_preserves_pinned_assumption
        zcAddScaledGate zcAddScaledGate.opId zcAddScaledGate.coneSha256
        encodeAddScaledCall (fun _ _ h => encodeAddScaledCall_inj h)
        zcWidenedMaxWitCertifiedGate (Or.inr (Or.inr (Or.inr hWidenedNe)))
        ob' ps,
    rfl,
    hConeBlock.1 coneAsm (List.Mem.head _),
    hConeBlock.1 zcAddScaledBatchAsm (List.Mem.tail _ (List.Mem.head _)),
    rfl,
    hConeBlock.2,
    rfl,
    hPermBlock.1 falseCallAsm (List.Mem.head _),
    rfl,
    hPermBlock.2,
    rfl,
    rfl,
    hZeroBlock.1 zcAddScaledBatchAsm (List.Mem.head _),
    rfl,
    hZeroBlock.2,
    rfl,
    rfl,
    rfl,
    hWitBlock.1 zcAddScaledBatchAsm (List.Mem.head _),
    rfl,
    hWitBlock.2⟩

/-- Provenance-, cross-gate-, solo-, split-, taint-, and boundary-gap canary
for `GateObligation.dischargeFromPortfolios` on `layout::add_scaled_metadata`:
1. *Cross-gate:* the permuted-encoder gate `zcPermutedBadGate` extracts the
   witness `[1]` for `[((64, 12, 8), 160)]` from a one-candidate portfolio, and
   its batch assumption for that call **is** `zcAddScaledGate`'s assumption
   for the false call `((64, 12, 8), 0)`; discharging from that portfolio still
   keeps the assumption and is not `.coreVerified`.
2. *Provenance decides:* a `.callerGate` obligation on the genuine
   `zcAddScaledGate` extracts `[1, 1]` from
   `[zcAddScaledPort1, zcAddScaledPort2]` exactly as the pinned obligation
   does, yet keeps `zcAddScaledBatchAsm` and is not `.coreVerified`, whereas
   the pinned `zcAddScaledSoloOb` reaches `.coreVerified` from the same
   portfolios.
3. *Solo ledger:* any obligation, for **any** gate and portfolio list, that
   starts from `zcAddScaledSoloOb.preLedger` and reaches `.coreVerified` is on
   `zcAddScaledGate`, records exactly `zcAddScaledCalls`, satisfies positional
   `FirstAcceptedCallsOk` and `EvalGateCallsOk`, and agrees with
   `addScaledMetadataSpec`.
4. *Split ledger:* with `residualSimPlugin` ahead of the batch assumption, the
   accepted discharge leaves exactly `[residualSimPlugin]` and is not
   `.coreVerified`.
5. *Taint & boundary-gap preservation:* for **every** portfolio list (including
   the valid `[zcAddScaledPort1, zcAddScaledPort2]`), a tainted pinned
   obligation stays `.tainted ≠ .coreVerified` and a boundary-gapped pinned
   obligation retains its `.assumedExternalCallee` gap and never classifies as
   `.coreVerified`. -/
theorem canary_dischargeFromPortfolios_provenance_solo_and_split :
    let forgedTargetAsm :=
      zcAddScaledGate.batchAssumption "layout_calls_01" "goal_forged"
        [((64, 12, 8), 0)]
    let portPerm : List (List (RawOutcome Unit Nat Nat)) :=
      [[.candidate 160 1]]
    let ports : List (List (RawOutcome Unit Nat Nat)) :=
      [zcAddScaledPort1, zcAddScaledPort2]
    let obPermuted : GateObligation isPinnedZcGate zcPermutedBadGate True :=
      { prov              :=
          .callerGate zcPermutedBadGate.opId zcPermutedBadGate.coneSha256
        prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
        callBatchId       := "layout_calls_01"
        goalDigest        := "goal_forged"
        calls             := [((64, 12, 8), 160)]
        preLedger         :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [forgedTargetAsm] }
        batch_nonEmpty    := str_nonEmpty_of_beq_false rfl
        goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
        calls_nonEmpty    := fun h => Nat.noConfusion (congrArg List.length h)
        has_assumption    := by
          change
            zcPermutedBadGate.batchAssumption "layout_calls_01"
              "goal_forged" [((64, 12, 8), 160)] ∈ [forgedTargetAsm]
          rw [zcPermutedBadGate_batchAssumption_forged]
          exact List.Mem.head _
        calls_admissible  := ⟨Nat.le_of_ble_eq_true rfl, True.intro⟩
        closed_over_calls := fun _ => True.intro }
    let obCallerGenuine :
        GateObligation isPinnedZcGate zcAddScaledGate zcAddScaledGoal :=
      { zcAddScaledSoloOb with
        prov       :=
          .callerGate zcAddScaledGate.opId zcAddScaledGate.coneSha256
        prov_valid := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩ }
    let obAppended :
        GateObligation isPinnedZcGate zcAddScaledGate zcAddScaledGoal :=
      { zcAddScaledSoloOb with
        preLedger      :=
          { taintedRun       := false
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [residualSimPlugin, zcAddScaledBatchAsm] }
        has_assumption := List.Mem.tail _ (List.Mem.head _) }
    let obTainted :
        GateObligation isPinnedZcGate zcAddScaledGate zcAddScaledGoal :=
      { zcAddScaledSoloOb with
        preLedger :=
          { taintedRun       := true
            effectiveGaps    := [.selectedUnitScope]
            effectivePlugins := [zcAddScaledBatchAsm] } }
    let obBoundGap :
        GateObligation isPinnedZcGate zcAddScaledGate zcAddScaledGoal :=
      { zcAddScaledSoloOb with
        preLedger :=
          { taintedRun       := false
            effectiveGaps    := [.assumedExternalCallee "unverified_helper"]
            effectivePlugins := [zcAddScaledBatchAsm] } }
    firstAcceptedWitnesses zcPermutedBadGate [((64, 12, 8), 160)] portPerm =
      some [1] ∧
    forgedTargetAsm ∈
      (obPermuted.dischargeFromPortfolios portPerm).effectivePlugins ∧
    classifyAssurance (obPermuted.dischargeFromPortfolios portPerm) ≠
      .coreVerified ∧
    firstAcceptedWitnesses zcAddScaledGate zcAddScaledCalls ports =
      some [1, 1] ∧
    zcAddScaledBatchAsm ∈
      (obCallerGenuine.dischargeFromPortfolios ports).effectivePlugins ∧
    classifyAssurance (obCallerGenuine.dischargeFromPortfolios ports) ≠
      .coreVerified ∧
    classifyAssurance (zcAddScaledSoloOb.dischargeFromPortfolios ports) =
      .coreVerified ∧
    (∀ (g' : InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
          addScaledMetadataSpec)
       (Goal' : Prop) (ob' : GateObligation isPinnedZcGate g' Goal')
       (ps : List (List (RawOutcome Unit Nat Nat))),
      ob'.preLedger = zcAddScaledSoloOb.preLedger →
      classifyAssurance (ob'.dischargeFromPortfolios ps) = .coreVerified →
      g' = zcAddScaledGate ∧ ob'.calls = zcAddScaledCalls ∧
        FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls ps ∧
        (∃ wits,
          firstAcceptedWitnesses zcAddScaledGate zcAddScaledCalls ps =
            some wits ∧
          EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls wits) ∧
        AllCallsSound addScaledMetadataSpec zcAddScaledCalls) ∧
    (obAppended.dischargeFromPortfolios ports).effectivePlugins =
      [residualSimPlugin] ∧
    classifyAssurance (obAppended.dischargeFromPortfolios ports) ≠
      .coreVerified ∧
    (∀ (ps : List (List (RawOutcome Unit Nat Nat))),
      (obTainted.dischargeFromPortfolios ps).taintedRun = true ∧
      classifyAssurance (obTainted.dischargeFromPortfolios ps) = .tainted ∧
      classifyAssurance (obTainted.dischargeFromPortfolios ps) ≠
        .coreVerified) ∧
    (∀ (ps : List (List (RawOutcome Unit Nat Nat))),
      DisclosedGap.assumedExternalCallee "unverified_helper" ∈
        (obBoundGap.dischargeFromPortfolios ps).effectiveGaps ∧
      classifyAssurance (obBoundGap.dischargeFromPortfolios ps) ≠
        .coreVerified) := by
  intro forgedTargetAsm portPerm ports obPermuted obCallerGenuine obAppended
    obTainted obBoundGap
  have hPermBlock :=
    dischargeFromPortfolios_crossGate_preserves_other_pinned_assumption
      zcAddScaledGate zcPermutedBadGate_ne_zcAddScaledGate obPermuted portPerm
  have hCallerBlock :=
    dischargeFromPortfolios_callerGate_preserves_all_plugins obCallerGenuine
      ports rfl
  have hSoloDelta :=
    dischargeFromPortfolios_conserves_delta zcAddScaledSoloOb [] ports [1, 1]
      rfl rfl
  have hSoloBind :
      ∀ (g' : InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
            addScaledMetadataSpec)
        (Goal' : Prop) (ob' : GateObligation isPinnedZcGate g' Goal')
        (ps : List (List (RawOutcome Unit Nat Nat))),
        ob'.preLedger = zcAddScaledSoloOb.preLedger →
        classifyAssurance (ob'.dischargeFromPortfolios ps) = .coreVerified →
        g' = zcAddScaledGate ∧ ob'.calls = zcAddScaledCalls ∧
          FirstAcceptedCallsOk Unit zcAddScaledGate zcAddScaledCalls ps ∧
          (∃ wits,
            firstAcceptedWitnesses zcAddScaledGate zcAddScaledCalls ps =
              some wits ∧
            EvalGateCallsOk Unit zcAddScaledGate zcAddScaledCalls wits) ∧
          AllCallsSound addScaledMetadataSpec zcAddScaledCalls := by
    intro g' Goal' ob' ps hPreEq hCore
    have hPl :
        ob'.preLedger.effectivePlugins =
          [zcAddScaledGate.batchAssumption "layout_calls_01"
            "goal_add_scaled_2calls" zcAddScaledCalls] :=
      Eq.trans (congrArg AssuranceLedger.effectivePlugins hPreEq) rfl
    have h :=
      dischargeFromPortfolios_pinned_solo_implies_firstAcceptedCallsOk
        zcAddScaledGate "layout_calls_01" "goal_add_scaled_2calls"
        zcAddScaledCalls ob' ps hPl hCore
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hNoPreRest : ¬ (zcAddScaledBatchAsm ∈ [residualSimPlugin]) :=
    not_mem_cons
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
      (fun h => by cases h)
  have hSplit :=
    dischargeFromPortfolios_conserves_split obAppended [residualSimPlugin] []
      ports [1, 1] rfl hNoPreRest rfl
  have hResBlock :=
    dischargeFromPortfolios_residual_plugin_blocks_coreVerified obAppended
      ports (List.Mem.head _)
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
  exact ⟨rfl,
    hPermBlock.1 forgedTargetAsm (List.Mem.head _),
    hPermBlock.2,
    rfl,
    hCallerBlock.1 zcAddScaledBatchAsm (List.Mem.head _),
    hCallerBlock.2,
    (hSoloDelta.2.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩,
    hSoloBind,
    hSplit.2.2.1,
    hResBlock.2,
    fun ps => dischargeFromPortfolios_tainted_preserves_tainted obTainted ps
      rfl,
    fun ps => dischargeFromPortfolios_boundaryGap_blocks_coreVerified
      obBoundGap ps (List.Mem.head _) rfl⟩

/-! ## 6. Envelope Spine Canaries (Refutation and Legacy Arms) -/

/-- `bridgedGuestModel` (`.biFaultEquiv "lean_miri_v1"`) with an undefined
behavior fault at entry `q = 1`, so an existential refutation has a witness. -/
def faultingGuestModel : ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { bridgedGuestModel with faultsUB := fun _ q => q = 1 }

/-- `faultingGuestModel` under a one-way `.forwardSim "lean_miri_fwd"` grade,
which never licenses `ClaimShape.existsWitness`. -/
def faultingForwardSimGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { faultingGuestModel with
    profileId   := "mir_fwd_guest"
    oracleGrade := .forwardSim "lean_miri_fwd" }

/-- Existential UB refutation entry for `guest_fn` (safe body, so `safetyPre`
is inert). -/
def guestRefutation : RefutationEntry Unit Nat where
  identity  := "guest_fn"
  sig       := ()
  safetyPre := fun _ => True

/-- Two-sided canary for the two `EnvelopeTheorem` arms that suites 1-5 never
instantiate:
1. *Refutation arm (`RefutationEntry`, `BodyRefutesUB`):* a `.biFaultEquiv`
   model with a fault at `q = 1` satisfies `EnvelopeTheorem` for
   `[guestRefutation]` under `[.existsWitness]`; the same refutation is
   **rejected** for every gap ledger under a one-way `.forwardSim` grade
   (which cannot license `existsWitness`), when `existsWitness` is not among
   the declared claim shapes, and on a model that never faults.
2. *Legacy arm (`mkLegacyEnvelope`, `LegacyBodySatisfied`):* a legacy `Specs`
   envelope is accepted once `.rawLegacySpec` is disclosed, and **rejected**
   when `.rawLegacySpec` is omitted, when `forallSafety` is not declared, and
   when `propertyFn` fails. -/
theorem canary_envelope_spine_refutation_and_legacy :
    let gaps : List DisclosedGap := [.unverifiedDownstream "llvm_codegen"]
    let legacyGaps : List DisclosedGap :=
      [.rawLegacySpec, .unverifiedDownstream "llvm_codegen"]
    let safetyFn : String → Nat → Prop := fun _ _ => True
    EnvelopeTheorem
      (mkEnvelope faultingGuestModel () [] [] [guestRefutation]
        [.existsWitness] gaps) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope faultingForwardSimGuestModel () [] [] [guestRefutation]
            [.existsWitness] gapsAny)) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope faultingGuestModel () [] [] [guestRefutation]
            [.forallSafety] gapsAny)) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope bridgedGuestModel () [] [] [guestRefutation]
            [.existsWitness] gapsAny)) ∧
    EnvelopeTheorem
      (mkLegacyEnvelope bridgedGuestModel () safetyFn (fun _ => True)
        [.forallSafety] legacyGaps) ∧
    ¬ EnvelopeTheorem
        (mkLegacyEnvelope bridgedGuestModel () safetyFn (fun _ => True)
          [.forallSafety] gaps) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkLegacyEnvelope bridgedGuestModel () safetyFn (fun _ => True)
            [] gapsAny)) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkLegacyEnvelope bridgedGuestModel () safetyFn (fun _ => False)
            [.forallSafety] gapsAny)) := by
  intro gaps legacyGaps safetyFn
  have hRefOk :
      EnvelopeTheorem
        (mkEnvelope faultingGuestModel () [] [] [guestRefutation]
          [.existsWitness] gaps) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ hMem; cases hMem
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem; cases hMem
    · intro _ hMem; cases hMem
    · intro r hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        exact ⟨List.Mem.head _, 0, (), rfl, rfl, rfl, rfl,
          (fun _ h => by cases h), 1, True.intro, (fun _ => True.intro),
          True.intro, rfl⟩
    · intro defId _ hAt
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hFwdRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope faultingForwardSimGuestModel () [] [] [guestRefutation]
              [.existsWitness] gapsAny) := by
    intro gapsAny hEnv
    have hLic : false = true :=
      (hEnv.1.2.2.2.2.2.2.1 .existsWitness (List.Mem.head _)).1
    cases hLic
  have hShapeRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope faultingGuestModel () [] [] [guestRefutation]
              [.forallSafety] gapsAny) := by
    intro gapsAny hEnv
    have hMem : ClaimShape.existsWitness ∈ [ClaimShape.forallSafety] :=
      (hEnv.2.2.2.2.2.1 guestRefutation (List.Mem.head _)).1
    cases hMem with
    | tail _ hNil => cases hNil
  have hNoFaultRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope bridgedGuestModel () [] [] [guestRefutation]
              [.existsWitness] gapsAny) := by
    intro gapsAny hEnv
    have ⟨_, _, _, hRef⟩ :=
      (hEnv.2.2.2.2.2.1 guestRefutation (List.Mem.head _)).2
    have ⟨_, _, _, _, hFault⟩ := hRef.2.2.2.2
    exact hFault
  have hLegacyOk :
      EnvelopeTheorem
        (mkLegacyEnvelope bridgedGuestModel () safetyFn (fun _ => True)
          [.forallSafety] legacyGaps) := by
    refine ⟨?_, List.Mem.head _, List.Mem.head _,
      (fun _ _ _ => ⟨rfl, (fun _ h => by cases h), fun _ _ _ => True.intro⟩),
      True.intro⟩
    refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
      (fun _ h => List.Mem.tail _ h)⟩
    intro cs hCs
    cases hCs with
    | head _ => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hNil => cases hNil
  have hLegacyNoDisclosure :
      ¬ EnvelopeTheorem
          (mkLegacyEnvelope bridgedGuestModel () safetyFn (fun _ => True)
            [.forallSafety] gaps) := by
    intro hEnv
    have hMem :
        DisclosedGap.rawLegacySpec ∈
          [DisclosedGap.unverifiedDownstream "llvm_codegen"] := hEnv.2.1
    cases hMem with
    | tail _ hNil => cases hNil
  have hLegacyNoShape :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkLegacyEnvelope bridgedGuestModel () safetyFn (fun _ => True)
              [] gapsAny) := by
    intro gapsAny hEnv
    have hMem : ClaimShape.forallSafety ∈ ([] : List ClaimShape) :=
      hEnv.2.2.1
    cases hMem
  have hLegacyNoProp :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkLegacyEnvelope bridgedGuestModel () safetyFn (fun _ => False)
              [.forallSafety] gapsAny) :=
    fun _ hEnv => hEnv.2.2.2.2
  exact ⟨hRefOk, hFwdRej, hShapeRej, hNoFaultRej, hLegacyOk,
    hLegacyNoDisclosure, hLegacyNoShape, hLegacyNoProp⟩

/-- `faultingGuestModel` marked `unsafe` (`bodyIsUnsafe := fun _ => true`), so
`RefutationEntry.safetyPre` gates whether a faulting witness is genuine UB or
expected caller misuse. -/
def unsafeFaultingGuestModel : ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { faultingGuestModel with bodyIsUnsafe := fun _ => true }

/-- `faultingGuestModel` marked external (`bodyIsExternal := fun _ => true`),
which both `BodyRefutesUB` and `LegacyBodySatisfied` must reject. -/
def externalFaultingGuestModel : ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { faultingGuestModel with bodyIsExternal := fun _ => true }

/-- Safe model that fails `wellFormed` at `q = 1`. -/
def safeIllFormedGuestModel : ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { bridgedGuestModel with wellFormed := fun _ q => q ≠ 1 }

/-- Unsafe model that fails `wellFormed` at `q = 1`, so `LegacyBodySatisfied`
holds iff `safetyFn` rules out `q = 1`. -/
def unsafeIllFormedGuestModel : ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { safeIllFormedGuestModel with bodyIsUnsafe := fun _ => true }

/-- Total-free contract entry for `guest_fn` (all effect bits `false`, default
`True` postconditions), satisfiable on `faultingGuestModel`. -/
def guestWeakEntry : VerifiedEntry Unit Nat Nat Nat where
  identity := "guest_fn"
  sig      := ()
  contract :=
    { effects := { terminates := false, noUnwind := false, noAbort := false } }

/-- Spine anti-laundering canary covering the `unsafe`/safe `safetyPre` and
`safetyFn` gating, `witnessPre` filtering, `bodyIsExternal = false`
enforcement, and `NoDupStrings` cross-list overlap invariants missed by
safe-trivial fixtures:
1. *`BodyRefutesUB` `safetyPre`, `witnessPre`, and `bodyIsExternal`:*
   - On `unsafeFaultingGuestModel` (faults strictly at `q = 1`),
     `safetyPre := (· ≠ 1)` rejects the refutation as caller misuse for every
     gap ledger, whereas `safetyPre := (· = 1)` accepts it;
   - On safe `faultingGuestModel`, `safetyPre := fun _ => False` is ignored, so
     the refutation is still accepted;
   - `witnessPre := (· ≠ 1)` excludes the only fault and is rejected for every
     gap ledger;
   - `externalFaultingGuestModel` (`bodyIsExternal = true`) is rejected for
     every gap ledger.
2. *`LegacyBodySatisfied` `safetyFn`, `wellFormed`, and `bodyIsExternal`:*
   - On `safeIllFormedGuestModel` (`wellFormed := (· ≠ 1)`, safe), even
     `safetyFn := fun _ q => q ≠ 1` is ignored and rejected for every gap
     ledger;
   - On `unsafeIllFormedGuestModel` (`wellFormed := (· ≠ 1)`, unsafe),
     `safetyFn := fun _ _ => True` is rejected while
     `safetyFn := fun _ q => q ≠ 1` is accepted;
   - `externalFaultingGuestModel` (`bodyIsExternal = true`) is rejected for
     every gap ledger.
3. *`NoDupStrings` cross-list overlap:* declaring `"guest_fn"` in both
   `entries` (`guestWeakEntry`) and `refutations` (`guestRefutation`) is
   rejected for every gap ledger. -/
theorem canary_envelope_spine_unsafe_external_and_nodup :
    let gaps : List DisclosedGap := [.unverifiedDownstream "llvm_codegen"]
    let legacyGaps : List DisclosedGap :=
      [.rawLegacySpec, .unverifiedDownstream "llvm_codegen"]
    let refCallerMisuse : RefutationEntry Unit Nat :=
      { identity := "guest_fn", sig := (), safetyPre := fun q => q ≠ 1 }
    let refInContract : RefutationEntry Unit Nat :=
      { identity := "guest_fn", sig := (), safetyPre := fun q => q = 1 }
    let refFalseSafety : RefutationEntry Unit Nat :=
      { identity := "guest_fn", sig := (), safetyPre := fun _ => False }
    let refWrongWitnessPre : RefutationEntry Unit Nat :=
      { identity   := "guest_fn"
        sig        := ()
        safetyPre  := fun _ => True
        witnessPre := fun q => q ≠ 1 }
    let safetyExclude1 : String → Nat → Prop := fun _ q => q ≠ 1
    let safetyTrivial : String → Nat → Prop := fun _ _ => True
    -- 1. BodyRefutesUB safetyPre, witnessPre, and bodyIsExternal
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope unsafeFaultingGuestModel () [] [] [refCallerMisuse]
            [.existsWitness] gapsAny)) ∧
    EnvelopeTheorem
      (mkEnvelope unsafeFaultingGuestModel () [] [] [refInContract]
        [.existsWitness] gaps) ∧
    EnvelopeTheorem
      (mkEnvelope faultingGuestModel () [] [] [refFalseSafety]
        [.existsWitness] gaps) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope faultingGuestModel () [] [] [refWrongWitnessPre]
            [.existsWitness] gapsAny)) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope externalFaultingGuestModel () [] [] [guestRefutation]
            [.existsWitness] gapsAny)) ∧
    -- 2. LegacyBodySatisfied safetyFn, wellFormed, and bodyIsExternal
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkLegacyEnvelope safeIllFormedGuestModel () safetyExclude1
            (fun _ => True) [.forallSafety] gapsAny)) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkLegacyEnvelope unsafeIllFormedGuestModel () safetyTrivial
            (fun _ => True) [.forallSafety] gapsAny)) ∧
    EnvelopeTheorem
      (mkLegacyEnvelope unsafeIllFormedGuestModel () safetyExclude1
        (fun _ => True) [.forallSafety] legacyGaps) ∧
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkLegacyEnvelope externalFaultingGuestModel () safetyTrivial
            (fun _ => True) [.forallSafety] gapsAny)) ∧
    -- 3. NoDupStrings cross-list overlap (entries ++ refutations)
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope faultingGuestModel () [guestWeakEntry] []
            [guestRefutation] [.forallSafety, .existsWitness] gapsAny)) := by
  intro gaps legacyGaps refCallerMisuse refInContract refFalseSafety
    refWrongWitnessPre safetyExclude1 safetyTrivial
  have hCommonBi :
      ∀ (M : ExecutionModel Unit Unit Unit Nat Nat Nat),
        M.profileId = bridgedGuestModel.profileId →
        M.programAdmitted () = true →
        (∀ defId body, M.bodyAt () defId = some body →
          M.bodyAdmitted () body = true) →
        M.uniqueIdentities () = true →
        M.isPartialScope () = false →
        M.oracleGrade = bridgedGuestModel.oracleGrade →
        M.claimShapeGaps = bridgedGuestModel.claimShapeGaps →
        M.modelGaps = gaps →
        EnvelopeCommonValid M () [.existsWitness] gaps := by
    intro M hPid hProg hBody hUniq hPart hGrade hCs hMod
    refine ⟨?_, hProg, hBody, hUniq, ?_, ?_, ?_, ?_⟩
    · rw [hPid]; exact str_nonEmpty_of_beq_false rfl
    · rw [hPart]; intro h; cases h
    · rw [hGrade]; exact str_nonEmpty_of_beq_false rfl
    · intro cs hMem
      cases hMem with
      | head _ =>
        rw [hGrade, hCs]
        exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · rw [hMod]; exact fun _ h => h
  have hUnsafeMisuseRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope unsafeFaultingGuestModel () [] [] [refCallerMisuse]
              [.existsWitness] gapsAny) := by
    intro gapsAny hEnv
    have ⟨_, _, _, hRef⟩ :=
      (hEnv.2.2.2.2.2.1 refCallerMisuse (List.Mem.head _)).2
    have ⟨q, _, hSafe, _, hFault⟩ := hRef.2.2.2.2
    exact hSafe rfl hFault
  have hUnsafeInContractOk :
      EnvelopeTheorem
        (mkEnvelope unsafeFaultingGuestModel () [] [] [refInContract]
          [.existsWitness] gaps) := by
    refine ⟨hCommonBi unsafeFaultingGuestModel rfl rfl (fun _ _ _ => rfl) rfl
        rfl rfl rfl rfl,
      (fun _ h => by cases h),
      ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩,
      (fun _ h => by cases h),
      (fun _ h => by cases h), ?_, ?_⟩
    · intro r hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        exact ⟨List.Mem.head _, 0, (), rfl, rfl, rfl, rfl,
          (fun _ h => by cases h), 1, True.intro, (fun _ => rfl), True.intro,
          rfl⟩
    · intro defId _ hAt
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hSafeFalseSafetyOk :
      EnvelopeTheorem
        (mkEnvelope faultingGuestModel () [] [] [refFalseSafety]
          [.existsWitness] gaps) := by
    refine ⟨hCommonBi faultingGuestModel rfl rfl (fun _ _ _ => rfl) rfl
        rfl rfl rfl rfl,
      (fun _ h => by cases h),
      ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩,
      (fun _ h => by cases h),
      (fun _ h => by cases h), ?_, ?_⟩
    · intro r hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        exact ⟨List.Mem.head _, 0, (), rfl, rfl, rfl, rfl,
          (fun _ h => by cases h), 1, True.intro, (fun h => by cases h),
          True.intro, rfl⟩
    · intro defId _ hAt
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hWrongWitPreRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope faultingGuestModel () [] [] [refWrongWitnessPre]
              [.existsWitness] gapsAny) := by
    intro gapsAny hEnv
    have ⟨_, _, _, hRef⟩ :=
      (hEnv.2.2.2.2.2.1 refWrongWitnessPre (List.Mem.head _)).2
    have ⟨q, _, _, hWitPre, hFault⟩ := hRef.2.2.2.2
    exact hWitPre hFault
  have hExtRefRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope externalFaultingGuestModel () [] [] [guestRefutation]
              [.existsWitness] gapsAny) := by
    intro gapsAny hEnv
    have ⟨_, _, _, hRef⟩ :=
      (hEnv.2.2.2.2.2.1 guestRefutation (List.Mem.head _)).2
    have hNotExt : true = false := hRef.1
    cases hNotExt
  have hSafeLegacyRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkLegacyEnvelope safeIllFormedGuestModel () safetyExclude1
              (fun _ => True) [.forallSafety] gapsAny) := by
    intro gapsAny hEnv
    have hLeg := hEnv.2.2.2.1 0 () rfl
    exact hLeg.2.2 1 True.intro (fun h => by cases h) rfl
  have hUnsafeLegacyTrivialRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkLegacyEnvelope unsafeIllFormedGuestModel () safetyTrivial
              (fun _ => True) [.forallSafety] gapsAny) := by
    intro gapsAny hEnv
    have hLeg := hEnv.2.2.2.1 0 () rfl
    exact hLeg.2.2 1 True.intro (fun _ => True.intro) rfl
  have hUnsafeLegacyOk :
      EnvelopeTheorem
        (mkLegacyEnvelope unsafeIllFormedGuestModel () safetyExclude1
          (fun _ => True) [.forallSafety] legacyGaps) := by
    refine ⟨?_, List.Mem.head _, List.Mem.head _, ?_, True.intro⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => List.Mem.tail _ h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ _ _
      exact ⟨rfl, (fun _ h => by cases h),
        fun q _ hSafe => hSafe rfl⟩
  have hExtLegacyRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkLegacyEnvelope externalFaultingGuestModel () safetyTrivial
              (fun _ => True) [.forallSafety] gapsAny) := by
    intro gapsAny hEnv
    have hLeg := hEnv.2.2.2.1 0 () rfl
    have hNotExt : true = false := hLeg.1
    cases hNotExt
  have hDupOverlapRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope faultingGuestModel () [guestWeakEntry] []
              [guestRefutation] [.forallSafety, .existsWitness] gapsAny) := by
    intro gapsAny hEnv
    have hNoDup : NoDupStrings ["guest_fn", "guest_fn"] := hEnv.2.2.1
    exact hNoDup.2.1 "guest_fn" (List.Mem.head _) rfl
  exact ⟨hUnsafeMisuseRej, hUnsafeInContractOk, hSafeFalseSafetyOk,
    hWrongWitPreRej, hExtRefRej, hSafeLegacyRej, hUnsafeLegacyTrivialRej,
    hUnsafeLegacyOk, hExtLegacyRej, hDupOverlapRej⟩

/-- Positive control for the `NoDupStrings` rejection in
`canary_envelope_spine_unsafe_external_and_nodup`: the entry alone is accepted
under the same claim shapes and gap ledger, and
`canary_envelope_spine_refutation_and_legacy` accepts the refutation alone, so
adding the refutation to the entry is rejected for the overlap and nothing
else. -/
theorem canary_envelope_spine_nodup_positive_control :
    EnvelopeTheorem
      (mkEnvelope faultingGuestModel () [guestWeakEntry] [] []
        [.forallSafety, .existsWitness]
        [.unverifiedDownstream "llvm_codegen"]) ∧
    ¬ EnvelopeTheorem
      (mkEnvelope faultingGuestModel () [guestWeakEntry] [] [guestRefutation]
        [.forallSafety, .existsWitness]
        [.unverifiedDownstream "llvm_codegen"]) := by
  refine ⟨?_, fun hEnv => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun h => by cases h), (fun _ _ _ => ⟨True.intro, True.intro⟩),
          (fun _ _ => ⟨True.intro, rfl, True.intro⟩),
          (fun _ _ => ⟨True.intro, rfl, True.intro⟩)⟩
    · intro _ hMem; cases hMem
    · intro _ hMem; cases hMem
    · intro defId _ hAt
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  · have hNoDup : NoDupStrings ["guest_fn", "guest_fn"] := hEnv.2.2.1
    exact hNoDup.2.1 "guest_fn" (List.Mem.head _) rfl

/-- `bridgedGuestModel` with empty body identity `""`, rejected by
`NoDupStrings`'s non-empty identity conjunct. -/
def emptyIdGuestModel : ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { bridgedGuestModel with bodyIdentity := fun _ => "" }

/-- Two-sided spine canary covering `NonVacuousEntry`, `BodySatisfiesStub`,
`StubRealizable`, and `NoDupStrings`'s non-empty identity guard:
1. *`NonVacuousEntry` & `.waivedInhabitation`:* on `bridgedGuestModel`
   (inhabited `entryDom`), a vacuous entry (`behaviorPre := False`,
   `requireInhabited := true`) is rejected for **every** gap ledger; setting
   `requireInhabited := false` is still rejected unless
   `.waivedInhabitation "guest_fn"` is disclosed, and accepted once it is.
2. *`BodySatisfiesStub` & `StubRealizable`:* a local body (`bridgedGuestModel`,
   `bodyIsExternal = false`) is rejected as an `AssumedStub` for **every** gap
   ledger; on an external body (`externalFaultingGuestModel`,
   `bodyIsExternal = true`), a realizable stub is accepted once
   `.assumedExternalCallee "guest_fn"` is disclosed and rejected when that gap
   is omitted, while an unrealizable stub (`postReturn := False` with all
   effect bits `true`) is rejected for **every** gap ledger.
3. *`NoDupStrings` non-empty identity:* declaring `identity := ""` on
   `emptyIdGuestModel` is rejected for **every** gap ledger. -/
theorem canary_envelope_spine_nonvacuous_stub_and_empty_id :
    let gaps : List DisclosedGap := [.unverifiedDownstream "llvm_codegen"]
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
    let emptyIdEntry : VerifiedEntry Unit Nat Nat Nat :=
      { guestWeakEntry with identity := "" }
    -- 1. NonVacuousEntry & .waivedInhabitation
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
    -- 2. BodySatisfiesStub & StubRealizable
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
    -- 3. NoDupStrings empty-identity guard
    (∀ gapsAny,
      ¬ EnvelopeTheorem
          (mkEnvelope emptyIdGuestModel () [emptyIdEntry] [] []
            [.forallSafety] gapsAny)) := by
  intro gaps waivedGaps stubGaps vacuousEntry waivedEntry realizableStub
    unrealizableStub emptyIdEntry
  have hVacRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope bridgedGuestModel () [vacuousEntry] [] []
              [.forallSafety] gapsAny) := by
    intro gapsAny hEnv
    have ⟨_, _, _, hSat⟩ := hEnv.2.2.2.1 vacuousEntry (List.Mem.head _)
    cases hSat.2.2.2.2.2.2 with
    | inr hW => cases hW.1
    | inl hNV =>
      cases hNV.2 with
      | inl hEx =>
        have ⟨_, _, _, hFalse⟩ := hEx
        exact hFalse
      | inr hEmpty => exact hEmpty 0 True.intro
  have hWaivedNoGapRej :
      ¬ EnvelopeTheorem
          (mkEnvelope bridgedGuestModel () [waivedEntry] [] []
            [.forallSafety] gaps) := by
    intro hEnv
    have ⟨_, _, _, hSat⟩ := hEnv.2.2.2.1 waivedEntry (List.Mem.head _)
    cases hSat.2.2.2.2.2.2 with
    | inl hReq => cases hReq.1
    | inr hW =>
      have hMem :
          DisclosedGap.waivedInhabitation "guest_fn" ∈
            [DisclosedGap.unverifiedDownstream "llvm_codegen"] := hW.2
      cases hMem with
      | tail _ hNil => cases hNil
  have hWaivedOk :
      EnvelopeTheorem
        (mkEnvelope bridgedGuestModel () [waivedEntry] [] []
          [.forallSafety] waivedGaps) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => List.Mem.tail _ h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), (fun _ _ hB => False.elim hB.2),
          Or.inr ⟨rfl, List.Mem.head _⟩⟩
    · intro _ hMem; cases hMem
    · intro _ hMem; cases hMem
    · intro defId _ hAt
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hLocalStubRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope bridgedGuestModel () [] [realizableStub] []
              [.forallSafety] gapsAny) := by
    intro gapsAny hEnv
    have ⟨_, _, _, hStub⟩ := hEnv.2.2.2.2.1 realizableStub (List.Mem.head _)
    have hExt : false = true := hStub.1
    cases hExt
  have hExtStubOk :
      EnvelopeTheorem
        (mkEnvelope externalFaultingGuestModel () [] [realizableStub] []
          [.forallSafety] stubGaps) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => List.Mem.tail _ h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ hMem; cases hMem
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem; cases hMem
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        exact ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.head _,
          fun _ _ _ => Or.inr (Or.inl ⟨0, 0, True.intro, True.intro⟩)⟩
    · intro _ hMem; cases hMem
    · intro defId _ hAt
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hExtStubNoGapRej :
      ¬ EnvelopeTheorem
          (mkEnvelope externalFaultingGuestModel () [] [realizableStub] []
            [.forallSafety] gaps) := by
    intro hEnv
    have ⟨_, _, _, hStub⟩ := hEnv.2.2.2.2.1 realizableStub (List.Mem.head _)
    have hMem :
        DisclosedGap.assumedExternalCallee "guest_fn" ∈
          [DisclosedGap.unverifiedDownstream "llvm_codegen"] := hStub.2.2.2.2.1
    cases hMem with
    | tail _ hNil => cases hNil
  have hUnrealizableStubRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope externalFaultingGuestModel () [] [unrealizableStub] []
              [.forallSafety] gapsAny) := by
    intro gapsAny hEnv
    have ⟨_, _, _, hStub⟩ := hEnv.2.2.2.2.1 unrealizableStub (List.Mem.head _)
    have hReal :=
      hStub.2.2.2.2.2 0 True.intro ⟨(fun h => by cases h), True.intro⟩
    cases hReal with
    | inl hT => cases hT
    | inr hR1 =>
      cases hR1 with
      | inl hRet =>
        have ⟨_, _, _, hFalse⟩ := hRet
        exact hFalse
      | inr hR2 =>
        cases hR2 with
        | inl hU => cases hU.1
        | inr hA => cases hA.1
  have hEmptyIdRej :
      ∀ gapsAny,
        ¬ EnvelopeTheorem
            (mkEnvelope emptyIdGuestModel () [emptyIdEntry] [] []
              [.forallSafety] gapsAny) := by
    intro gapsAny hEnv
    have hNoDup : NoDupStrings [""] := hEnv.2.2.1
    exact hNoDup.1 rfl
  exact ⟨hVacRej, hWaivedNoGapRej, hWaivedOk, hLocalStubRej, hExtStubOk,
    hExtStubNoGapRej, hUnrealizableStubRej, hEmptyIdRej⟩

/-- Positive control for the empty-identity rejection in
`canary_envelope_spine_nonvacuous_stub_and_empty_id`: on `bridgedGuestModel`,
whose body identity is `"guest_fn"`, the same entry under that identity
(`guestWeakEntry`) is accepted with the same claim shapes and gap ledger, so
the rejection on `emptyIdGuestModel` comes from the empty identity. -/
theorem canary_envelope_spine_empty_id_positive_control :
    EnvelopeTheorem
      (mkEnvelope bridgedGuestModel () [guestWeakEntry] [] []
        [.forallSafety] [.unverifiedDownstream "llvm_codegen"]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
      (fun _ h => h)⟩
    intro cs hCs
    cases hCs with
    | head _ => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
    | tail _ hNil => cases hNil
  · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head _ =>
      refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        (fun _ _ _ => True.intro), ?_,
        Or.inl ⟨rfl,
          Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
      intro _ _ _
      exact ⟨(fun h => by cases h), (fun _ _ _ => ⟨True.intro, True.intro⟩),
        (fun _ _ => ⟨True.intro, rfl, True.intro⟩),
        (fun _ _ => ⟨True.intro, rfl, True.intro⟩)⟩
  · intro _ hMem; cases hMem
  · intro _ hMem; cases hMem
  · intro defId _ hAt
    cases defId with
    | zero => exact List.Mem.head _
    | succ _ => cases hAt

end Anneal.Framework.AssuranceConservation.Canaries
