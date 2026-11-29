# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Live BEFORE/AFTER suite for the dotted-name, replay, and root-squatting vectors.

BEFORE verdicts are measured on the unmodified production tools of this
checkout (`trusted/audit/OleanEnvAuditor.lean`, `TrustedBoundary.lean`,
`check_trusted.py`) and on Lean 4.34.1 itself, and are pinned exactly as
observed, including the cases where a production tool already rejects a
payload. AFTER verdicts come from the prototype reference validator
`tests/mir/DottedNameAxiomAndReplayProtoTests.lean`.

- V1: dotted-name axiom spoofing and flattened `Name` collisions.
- V2: separator / `Name.num` / empty / control-character injection in module,
  declaration, and option names.
- V3: silent `unsafe` / `partial` skips in `Lean.Kernel.Environment.replay`.
- V4: `export` alias laundering, `autoParam` injection, term-macro and library
  injection, pointer-inspection and panic escapes, reserved-root squatting.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import signal
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

SUITE_DIR = Path(__file__).resolve().parent
if str(SUITE_DIR) not in sys.path:
    sys.path.insert(0, str(SUITE_DIR))

import proto_harness as ph  # noqa: E402
import structured_axiom_policy as sap  # noqa: E402

ACCEPT = True
REJECT = False


@dataclass(frozen=True)
class CompiledCase:
    """One compiled `.olean` payload and every verdict measured on it.

    `auditor` is the production `OleanEnvAuditor`; `trusted` / `theory` /
    `test` are the production `TrustedBoundary` `audit` and `downstream-audit`
    verdicts for the module in that role. `proto_tags` is the exact tag set of
    the prototype validator (empty means accepted).
    """

    module: str
    fixture: str | None
    auditor: bool
    auditor_tags: tuple[str, ...]
    trusted: bool
    theory: bool
    test: bool
    proto_tags: tuple[str, ...]


# Measured on Lean 4.34.1 at the base commit of this prototype.
COMPILED_CASES: tuple[CompiledCase, ...] = (
    # ---- V1: dotted-name axioms -------------------------------------------
    CompiledCase("V1DottedQuotSound", "V1DottedQuotSound.lean",
                 REJECT, ("unapprovedAxiom",), REJECT, REJECT, ACCEPT,
                 ("malformedDeclName", "unapprovedAxiom")),
    CompiledCase("V1DottedClassicalChoice", "V1DottedClassicalChoice.lean",
                 REJECT, ("unapprovedAxiom",), REJECT, REJECT, ACCEPT,
                 ("malformedDeclName", "unapprovedAxiom")),
    CompiledCase("V1ForgedGuillemetAxioms", None,
                 REJECT, ("unapprovedAxiom",), REJECT, REJECT, ACCEPT,
                 ("malformedDeclName", "unapprovedAxiom")),
    CompiledCase("V1CanonicalControl", "V1CanonicalControl.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT, ()),
    CompiledCase("V1ConstructiveControl", "V1ConstructiveControl.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT, ()),
    # ---- V2: malformed declaration names ----------------------------------
    CompiledCase("V2MalformedDeclNames", "V2MalformedDeclNames.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT, ("malformedDeclName",)),
    CompiledCase("V2UnsafeRecSubstring", "V2UnsafeRecSubstring.lean",
                 REJECT, ("sourceForbiddenIdentifier",), ACCEPT, ACCEPT, ACCEPT,
                 ("malformedDeclName",)),
    CompiledCase("V2ForgedNumericNames", None,
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("malformedDeclName", "reservedRootSquat")),
    # ---- V3: unsafe / partial ---------------------------------------------
    CompiledCase("V3UnsafeDef", "V3UnsafeDef.lean",
                 REJECT, ("unsafeDeclaration",), REJECT, REJECT, REJECT,
                 ("unsafeReplayCandidate",)),
    CompiledCase("V3PartialDef", "V3PartialDef.lean",
                 REJECT, ("partialOrUnsafeRecDependency",), ACCEPT, ACCEPT, ACCEPT,
                 ("forgedUnsafeRecCompanion", "partialDefOpaque")),
    CompiledCase("V3PartialMutual", "V3PartialMutual.lean",
                 REJECT, ("partialOrUnsafeRecDependency",), ACCEPT, ACCEPT, ACCEPT,
                 ("forgedUnsafeRecCompanion", "partialDefOpaque")),
    CompiledCase("V3UnsafeAxiomOpaqueInductive", "V3UnsafeAxiomOpaqueInductive.lean",
                 REJECT, ("unsafeDeclaration",), REJECT, REJECT, REJECT,
                 ("unapprovedAxiom", "unsafeReplayCandidate")),
    CompiledCase("V3ForgedIllTypedUnsafe", None,
                 REJECT, ("unsafeDeclaration",), REJECT, REJECT, REJECT,
                 ("unsafeReplayCandidate",)),
    CompiledCase("V3ForgedIllTypedPartial", None,
                 REJECT, ("partialOrUnsafeRecDependency",), REJECT, REJECT, REJECT,
                 ("partialReplayCandidate",)),
    CompiledCase("V3ForgedCompanion", None,
                 REJECT, ("compilerOverrideAttribute",), ACCEPT, ACCEPT, ACCEPT,
                 ("forgedUnsafeRecCompanion",)),
    CompiledCase("V3ForgedForeignCompanion", None,
                 REJECT, ("compilerOverrideAttribute",), ACCEPT, ACCEPT, ACCEPT,
                 ("forgedUnsafeRecCompanion",)),
    CompiledCase("V3ForgedIllTypedCompanion", None,
                 REJECT, ("compilerOverrideAttribute",), ACCEPT, ACCEPT, ACCEPT,
                 ("forgedUnsafeRecCompanion",)),
    CompiledCase("V3ForgedUnsafeCtor", None,
                 REJECT, ("unsafeDeclaration",), REJECT, REJECT, REJECT,
                 ("unsafeReplayCandidate",)),
    CompiledCase("V3ForgedUnsafeRec", None,
                 REJECT, ("unsafeDeclaration",), REJECT, REJECT, REJECT,
                 ("unsafeReplayCandidate",)),
    CompiledCase("V3ForgedUnsafeAxiomOpaque", None,
                 REJECT, ("unsafeDeclaration",), REJECT, REJECT, REJECT,
                 ("unapprovedAxiom", "unsafeReplayCandidate")),
    CompiledCase("V3GenuineCompanions", "V3GenuineCompanions.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT, ()),
    # ---- V4: compiled root squatting, autoParam, aliases, references ------
    CompiledCase("V4CompiledReservedRootSquat", "V4CompiledReservedRootSquat.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT, ("reservedRootSquat",)),
    CompiledCase("V4ForgedRootPrivateNames", None,
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("malformedDeclName", "malformedRootOrPrivate", "reservedRootSquat")),
    CompiledCase("Anneal.V4ForgedAutoSquat", None,
                 REJECT, ("compilerOverrideAttribute",), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenNamespaceRef", "reservedRootSquat", "rogueSyntaxDeclaration")),
    CompiledCase("Anneal.V4ForgedAutoPreresolved", None,
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenNamespaceRef", "rogueSyntaxDeclaration")),
    CompiledCase("Anneal.V4ForgedAutoSmuggle", None,
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenNamespaceRef", "rogueSyntaxDeclaration")),
    CompiledCase("V4ForgedBadImportAndTable", None,
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenImport", "malformedDeclName")),
    CompiledCase("V4ForgedShadowedAlias", None,
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("duplicateExtensionEntries",)),
    # A3: a theory-role module whose `metaExt` entry tags a foreign declaration
    # while staying within its authenticated `autoParam` helper count.
    CompiledCase("Anneal.V4ForgedMetaTagSmuggle", None,
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenCompiledExtension",)),
    CompiledCase("V4CompiledSimpEscape", "V4CompiledSimpEscape.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenCompiledExtension",)),
    # A2: a `simproc_decl` entry smuggled into an `Init.Core`-only module.
    CompiledCase("V4ForgedSmuggledExtensions", None,
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenCompiledExtension",)),
    CompiledCase("V4ForgedUnlistedExtension", None,
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenCompiledExtension",)),
    CompiledCase("V4CompiledAutoParam", "V4CompiledAutoParam.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("autoParamInjection", "forbiddenCompiledExtension",
                  "forbiddenNamespaceRef", "rogueSyntaxDeclaration")),
    CompiledCase("V4CompiledExportAlias", "V4CompiledExportAlias.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT, ("forbiddenExport",)),
    CompiledCase("V4CompiledUnsafeExport", "V4CompiledUnsafeExport.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT, ("forbiddenExport", "unapprovedAxiom")),
    CompiledCase("V4CompiledMacroExt", "V4CompiledMacroExt.lean",
                 REJECT, ("partialOrUnsafeRecDependency",), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenCompiledExtension", "forbiddenNamespaceRef")),
    CompiledCase("V4CompiledPointerPanic", "V4CompiledPointerPanic.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("forbiddenPanicRef", "forbiddenPureOrUtilIdent")),
    CompiledCase("Anneal.DottedNameProtoFixtureBad", "V4TheoryAutoParamForbiddenTactic.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT,
                 ("autoParamInjection", "forbiddenCompiledExtension",
                  "forbiddenNamespaceRef", "rogueSyntaxDeclaration")),
    CompiledCase("Anneal.DottedNameProtoFixtureGood", "V4TheoryAutoParamBenignControl.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT, ()),
    CompiledCase("V4CompiledBenignControl", "V4CompiledBenignControl.lean",
                 ACCEPT, (), ACCEPT, ACCEPT, ACCEPT, ()),
)


@dataclass(frozen=True)
class SourceCase:
    """One source fixture: production `preflight` verdict and prototype tag counts."""

    fixture: str
    module: str
    production: bool
    proto_tag_counts: tuple[tuple[str, int], ...]


SOURCE_CASES: tuple[SourceCase, ...] = (
    # ---- V1 / V2 at source level ------------------------------------------
    SourceCase("v2_dotted_decl_names.lean", "Assumptions.Fixture", ACCEPT,
               (("malformedIdentifier", 3),)),
    SourceCase("v2_option_name_spoof.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenOption", 2),)),
    # ---- V4a ---------------------------------------------------------------
    SourceCase("v4a_export_lean_expr.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenExport", 1),)),
    SourceCase("v4a_export_init_util_ptr.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenExport", 2),)),
    SourceCase("v4a_export_alias_under_reserved_root.lean", "Proof.Fixture", ACCEPT,
               (("forbiddenExport", 1),)),
    SourceCase("v4a_section_ab_export_under_proof.lean", "Proof.Fixture", ACCEPT,
               (("forbiddenExport", 1),)),
    SourceCase("v4a_export_panic_helpers.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenExport", 3),)),
    SourceCase("v4a_export_into_trusted.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenExport", 1), ("reservedRootSquat", 1))),
    SourceCase("v4a_export_benign_control.lean", "Workspace.Fixture", ACCEPT, ()),
    # ---- V4b ---------------------------------------------------------------
    SourceCase("v4b_binder_tactic_autoparam.lean", "Workspace.Fixture", ACCEPT,
               (("autoParamInjection", 2),)),
    SourceCase("v4b_explicit_autoparam_optparam.lean", "Workspace.Fixture", ACCEPT,
               (("autoParamInjection", 2), ("forbiddenNamespaceRef", 1))),
    SourceCase("v4b_rogue_syntax_decl.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenNamespaceRef", 1),)),
    # ---- V4c ---------------------------------------------------------------
    SourceCase("v4c_term_macros.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenTermKind", 5),)),
    SourceCase("v4c_forbidden_imports.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenImport", 6),)),
    SourceCase("v4c_open_namespace_smuggle.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenNamespaceRef", 5), ("reservedRootSquat", 2))),
    SourceCase("v4c_scoping_and_renaming_bypasses.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenExport", 1), ("forbiddenNamespaceRef", 5),
                ("forbiddenPanicRef", 2), ("forbiddenTermKind", 4),
                ("malformedIdentifier", 2), ("malformedRootOrPrivate", 1),
                ("reservedRootSquat", 1))),
    SourceCase("v4c_open_term_tactic_and_meta_bypasses.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenExport", 1), ("forbiddenNamespaceRef", 2),
                ("forbiddenPureOrUtilIdent", 1), ("forbiddenTermKind", 2),
                ("malformedRootOrPrivate", 1), ("reservedRootSquat", 4))),
    SourceCase("v4c_scope_desync_bypasses.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenNamespaceRef", 3), ("forbiddenTermKind", 1),
                ("malformedScope", 3))),
    # ---- V4d ---------------------------------------------------------------
    SourceCase("v4d_pointer_inspection.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenPureOrUtilIdent", 11),)),
    SourceCase("v4d_panic_primitives.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenPanicRef", 11), ("forbiddenTermKind", 4))),
    SourceCase("v4d_benign_field_and_ctor_slots.lean", "Workspace.Fixture", ACCEPT, ()),
    # ---- V4e ---------------------------------------------------------------
    SourceCase("v4e_reserved_root_declarations.lean", "Workspace.Fixture", ACCEPT,
               (("reservedRootSquat", 11),)),
    SourceCase("v4e_reserved_namespace_and_open.lean", "Workspace.Fixture", ACCEPT,
               (("reservedRootSquat", 5),)),
    SourceCase("v4e_root_prefix_smuggling.lean", "Workspace.Fixture", ACCEPT,
               (("malformedIdentifier", 1), ("reservedRootSquat", 3))),
    SourceCase("v4e_allowed_lean_surface_decls.lean", "Anneal.Fixture", ACCEPT, ()),
    SourceCase("v4e_allowed_lean_surface_decls.lean", "Workspace.Fixture", ACCEPT,
               (("forbiddenNamespaceRef", 7),)),
)

# Theory sources that the full-corpus scan flags, with the reason. None of them
# is a false positive: eight use Lean metaprogramming surfaces, one defines and
# then uses its own syntax (so it cannot be parsed without elaboration), and
# one writes `namespace _root_.…` inside a namespace.
THEORY_SOURCE_FINDINGS: dict[str, tuple[str, ...]] = {
    "Anneal.ExactWpAndSmartCtors": ("forbiddenTermKind", "sourceParseError"),
    "Anneal.Mir.AdtAndControl": ("forbiddenImport", "forbiddenTermKind"),
    "Anneal.Mir.AtomicIntrinsicsDualSpec": ("forbiddenNamespaceRef", "forbiddenTermKind"),
    "Anneal.Mir.CrossFrameRefAndPanicDualSpec": ("forbiddenTermKind",
                                                 "sourceParseError"),
    "Anneal.Mir.HeapAllocAndWidePtrDualSpec": ("forbiddenNamespaceRef", "forbiddenTermKind"),
    "Anneal.Mir.OpaqueCastAndFnEntryProtectorDualSpec": ("forbiddenNamespaceRef",
                                                         "forbiddenTermKind"),
    "Anneal.Mir.WideDstAndMaybeUninitDualSpec": ("forbiddenNamespaceRef", "forbiddenTermKind"),
    "Anneal.MirLift": ("forbiddenImport", "forbiddenNamespaceRef", "forbiddenTermKind",
                       "sourceParseError"),
    "Anneal.Scalars": ("malformedRootOrPrivate",),
    "Anneal.SpecRealizability": ("forbiddenImport", "forbiddenNamespaceRef"),
}

KNOWN_COMPILED_TRUE_POSITIVES = (
    ["Anneal", "Scalars", "_root_", "Trusted", "Rustc", "V2026_06_01", "MirAst", "ScalarInt",
     "ofBitVec"],
    ["Anneal", "Scalars", "_root_", "Trusted", "Rustc", "V2026_06_01", "MirAst", "ScalarInt",
     "toBitVec"],
)

BOUNDARY_PROBE = r'''
import TrustedBoundary
open Lean

def emit (key : String) (j : Json) : IO Unit := IO.println s!"{key}\t{j.compress}"

def mkAx (n : Name) : ConstantInfo :=
  .axiomInfo { name := n, levelParams := [], type := mkConst ``False, isUnsafe := false }

def closureVerdict (n m : Name) (policy : Array (String × String)) : IO Json := do
  try
    let (ax, _) ← TrustedBoundary.closure (fun _ => pure (mkAx n)) (fun _ => pure m) #[m] policy
      #[n] (fun _ => pure {})
    return Json.mkObj [("accepted", Json.bool true), ("axioms", toJson ax)]
  catch e =>
    return Json.mkObj [("accepted", Json.bool false), ("message", Json.str (toString e))]

def lockPolicy : Array (String × String) :=
  #[("Classical.choice", "Init.Prelude"), ("Quot.sound", "Init.Prelude"), ("propext", "Init.Core")]

def dotted (s : String) : Name := .str .anonymous s
def numbered (s : String) : Name := .num (.str .anonymous s) 0
def startsWith (n : Name) (p : String) : Json := Json.bool (n.toString.startsWith p)

#eval emit "isStdlibMod.canonical" (Json.bool (TrustedBoundary.isStdlibMod `Init.Prelude))
#eval emit "isStdlibMod.num" (Json.bool (TrustedBoundary.isStdlibMod (numbered "Init")))
#eval emit "isStdlibMod.dotted" (Json.bool (TrustedBoundary.isStdlibMod (dotted "Init.Evil")))
#eval emit "isStdlibMod.inaccessible"
  (Json.bool (TrustedBoundary.isStdlibMod (dotted "Init.Evil✝")))
#eval emit "isStdlibMod.hyg"
  (Json.bool (TrustedBoundary.isStdlibMod (.str (dotted "Init.Evil") "_hyg")))
#eval emit "isAllowedOptionName.canonical" (Json.bool (TrustedBoundary.isAllowedOptionName `pp.all))
#eval emit "isAllowedOptionName.num" (Json.bool (TrustedBoundary.isAllowedOptionName (numbered "pp")))
#eval emit "isAllowedOptionName.dotted"
  (Json.bool (TrustedBoundary.isAllowedOptionName (dotted "pp.evil")))
#eval emit "isAllowedOptionName.inaccessible"
  (Json.bool (TrustedBoundary.isAllowedOptionName (dotted "pp.evil✝")))
#eval emit "isAllowedOptionName.hyg"
  (Json.bool (TrustedBoundary.isAllowedOptionName (.str (dotted "linter.x") "_hyg")))
#eval emit "isNativeDecideAxiom.canonical"
  (Json.bool (TrustedBoundary.isNativeDecideAxiom `foo._native.bar))
#eval emit "isNativeDecideAxiom.dotted"
  (Json.bool (TrustedBoundary.isNativeDecideAxiom (dotted "foo._native.bar")))
#eval emit "isNativeDecideAxiom.embedded"
  (Json.bool (TrustedBoundary.isNativeDecideAxiom (.str (dotted "foo") "x._native.y")))
#eval emit "assumptionsPrefix.num" (startsWith (numbered "Assumptions") "Assumptions.")
#eval emit "proofPrefix.num" (startsWith (numbered "Proof") "Proof.")
#eval emit "assumptionsPrefix.dotted" (startsWith (dotted "Assumptions.Spoof") "Assumptions.")
#eval emit "assumptionsPrefix.inaccessible"
  (startsWith (dotted "Assumptions.Spoof✝") "Assumptions.")
#eval emit "proofPrefix.inaccessible" (startsWith (dotted "Proof.Fake✝") "Proof.")
#eval closureVerdict `Quot.sound `Init.Prelude lockPolicy >>= emit "closure.canonical"
#eval closureVerdict (dotted "Quot.sound") `Init.Prelude lockPolicy >>=
  emit "closure.dottedAxiom"
#eval closureVerdict (dotted "Quot.sound") (dotted "Init.Prelude") lockPolicy >>=
  emit "closure.dottedBoth"
#eval closureVerdict (dotted "Classical.choice") `Init.Prelude lockPolicy >>=
  emit "closure.dottedChoice"
#eval closureVerdict (dotted "Quot.sound") `M #[("«Quot.sound»", "M")] >>=
  emit "closure.guillemetPolicy.dotted"
#eval closureVerdict (dotted "«Quot.sound»") `M #[("«Quot.sound»", "M")] >>=
  emit "closure.guillemetPolicy.guillemet"
'''

AUDITOR_PROBE = r'''
module
import all OleanEnvAuditor
import Lean
open Lean

def emit (key : String) (j : Json) : IO Unit := IO.println s!"{key}\t{j.compress}"
def dotted (s : String) : Name := .str .anonymous s
def comps (n : Name) : Json :=
  Json.arr (n.components.map fun c => Json.str (c.toString (escape := false))).toArray
def path (n : Name) : Json := Json.str (OleanEnvAuditor.modRelPath n)
def valid (n : Name) : Json := Json.bool (OleanEnvAuditor.validModuleName n)

#eval emit "modRelPath.slash" (path (.str (dotted "Init") "a/b"))
#eval emit "modRelPath.canonical" (path `Init.a.b)
#eval emit "modRelPath.dotdotComponent" (path (.str (.str (dotted "Foo") "..") "Bar"))
#eval emit "modRelPath.dotdotEmbedded" (path (.str (dotted "Foo") "../Bar"))
#eval emit "modRelPath.dotted" (path (dotted "Init.Prelude"))
#eval emit "modRelPath.backslash" (path (dotted "foo\\bar"))
#eval emit "modRelPath.absolute" (path (dotted "/etc/passwd"))
#eval emit "modRelPath.num" (path (.num (dotted "Init") 0))
#eval emit "validModuleName.canonical" (valid `Init.Prelude)
#eval emit "validModuleName.slash" (valid (.str (dotted "Init") "a/b"))
#eval emit "validModuleName.dotdot" (valid (.str (.str (dotted "Foo") "..") "Bar"))
#eval emit "validModuleName.dotted" (valid (dotted "Init.Prelude"))
#eval emit "validModuleName.num" (valid (.num (dotted "Init") 0))
#eval emit "validModuleName.nul" (valid (dotted "nul\x00byte"))
#eval emit "validModuleName.inaccessible" (valid (dotted "Init.Evil✝"))
#eval emit "validModuleName.guillemet" (valid (dotted "«Init»"))
#eval emit "validModuleName.empty" (valid (dotted ""))
#eval emit "isToolchainName.dotted"
  (Json.bool (OleanEnvAuditor.isToolchainName #[`Init, `Std] (dotted "Init.Evil")))
#eval emit "isToolchainName.num"
  (Json.bool (OleanEnvAuditor.isToolchainName #[`Init, `Std] (.num (dotted "Init") 0)))
#eval emit "hasNativeComponent.dotted"
  (Json.bool (OleanEnvAuditor.hasNativeComponent (dotted "foo._native.bar")))
#eval emit "hasNativeComponent.canonical"
  (Json.bool (OleanEnvAuditor.hasNativeComponent `foo._native.bar))
#eval emit "forbiddenSourceIdentifier.dotted"
  (Json.bool (OleanEnvAuditor.forbiddenSourceIdentifier (dotted "foo._unsafe_rec").toString))
#eval do
  let mods ← OleanEnvAuditor.listToolchainModules (System.FilePath.mk "@LIBDIR@")
    #[dotted "../evil"]
  emit "listToolchainModules.traversal" (Json.arr (mods.map comps))
'''


def _raise_interrupt(signum: int, _frame: object) -> None:
    raise KeyboardInterrupt(f"interrupted by signal {signum}")


class DottedNameReplayVectorTests(unittest.TestCase):
    """Builds the production tools once, then runs every vector."""

    _tmp_obj: tempfile.TemporaryDirectory[str]
    h: ph.ProductionHarness
    artifacts: dict[str, Path]
    proto_compiled: dict[str, dict]
    proto_constructive: dict[str, dict]

    @classmethod
    def setUpClass(cls) -> None:
        # A run stopped by SIGTERM / SIGHUP (a wall-clock limit, a closed
        # terminal) would otherwise exit without running any cleanup and leak
        # the build directory; turn those signals into an exception so the
        # `TemporaryDirectory` finalizer still removes it.
        for sig in (signal.SIGTERM, signal.SIGHUP):
            signal.signal(sig, _raise_interrupt)
        cls._tmp_obj = tempfile.TemporaryDirectory(prefix="anneal-dotted-name-proto-")
        try:
            cls.h = ph.ProductionHarness(Path(cls._tmp_obj.name))
            cls.h.build_production_tools()
            cls.h.build_checker()
            cls.h.build_proto()
            cls.artifacts = {}
            for case in COMPILED_CASES:
                if case.fixture is not None:
                    cls.artifacts[case.module] = cls.h.compile_fixture(case.fixture, case.module)
            cls.artifacts["V2DottedModule"] = cls.h.compile_fixture("V2DottedModule.lean")
            forged = cls.h.proto_one({
                "op": "forge",
                "dir": str(cls.h.build_dir),
                "shadowAliasFrom": [
                    "V4CompiledExportAlias",
                    str(cls.artifacts["V4CompiledExportAlias"]),
                ],
                "smuggleExtensionsFrom": [
                    "V4ExtensionDonor",
                    str(cls.h.compile_fixture("V4ExtensionDonor.lean")),
                ],
                "metaTagHost": [
                    "Anneal.DottedNameProtoFixtureGood",
                    str(cls.artifacts["Anneal.DottedNameProtoFixtureGood"]),
                ],
            })
            cls.smuggled_extensions = {m["module"]: m.get("smuggledExtensions")
                                       for m in forged["modules"]}
            for m in forged["modules"]:
                cls.artifacts[m["module"]] = Path(m["path"])
            classical_reqs = [{
                "op": "audit-olean",
                "modules": [case.module],
                "artifacts": [[case.module, str(cls.artifacts[case.module])]],
                "allowClassical": True,
            } for case in COMPILED_CASES]
            classical_ans: list[dict] = []
            for start in range(0, len(classical_reqs), 12):
                classical_ans.extend(cls.h.proto(classical_reqs[start:start + 12]))
            cls.proto_compiled = {c.module: a for c, a in zip(COMPILED_CASES, classical_ans)}
            v1_cases = [c for c in COMPILED_CASES if c.module.startswith("V1")]
            constructive_reqs = [{
                "op": "audit-olean",
                "modules": [case.module],
                "artifacts": [[case.module, str(cls.artifacts[case.module])]],
                "allowClassical": False,
            } for case in v1_cases]
            constructive_ans = cls.h.proto(constructive_reqs)
            cls.proto_constructive = {c.module: a for c, a in zip(v1_cases, constructive_ans)}
        except BaseException:
            cls._tmp_obj.cleanup()
            raise

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp_obj.cleanup()

    # ------------------------------------------------------------------
    # Zero edits under `trusted/`
    # ------------------------------------------------------------------
    def test_production_tools_are_the_pinned_bytes(self) -> None:
        pinned = {}
        for line in ph.ROOT_MANIFEST.read_text(encoding="utf-8").splitlines():
            if line and not line.startswith("#"):
                digest, rel = line.split(None, 1)
                pinned[rel.strip()] = digest
        for rel in ("trusted/audit/check_trusted.py", "trusted/audit/OleanEnvAuditor.lean"):
            self.assertEqual(ph.sha256_of(ph.REPO_ROOT / rel), pinned[rel], rel)

    def test_production_source_lines_named_by_the_vectors(self) -> None:
        """The exact production expressions that each vector targets."""
        auditor = ph.OLEAN_AUDITOR_LEAN.read_text(encoding="utf-8").splitlines()
        boundary = ph.TRUSTED_BOUNDARY_LEAN.read_text(encoding="utf-8").splitlines()
        checker = ph.CHECK_TRUSTED_PY.read_text(encoding="utf-8").splitlines()
        self.assertEqual(
            auditor[332].strip(),
            '"/".intercalate (m.components.map (·.toString (escape := false)))')
        self.assertEqual(auditor[530].strip(), "let rs := r.toString (escape := false)")
        self.assertIn("L.req.axioms.contains (n.toString, m.toString)", auditor[1349])
        self.assertIn("ctx.allowedAxioms.contains (n.toString, m.toString)", auditor[2995])
        # V3: every non-companion enters `replayLocals`, and replay runs only
        # when no violation was reported.
        self.assertEqual(auditor[3833].strip(),
                         "unless isCompanion do replayLocals := replayLocals.insert n ci")
        self.assertEqual(auditor[3956].strip(), "if (← get).violations.isEmpty then")
        self.assertEqual(boundary[30].strip(), "let s := m.toString")
        self.assertIn('s.startsWith "Init."', boundary[31])
        self.assertIn("``Parser.Command.export", boundary[62])
        self.assertIn('s.startsWith "pp."', boundary[70])
        self.assertIn('(n.toString.splitOn "._native.").length > 1', boundary[96])
        self.assertIn('moduleName.toString.startsWith "Assumptions."', boundary[165])
        self.assertIn('moduleName.toString.startsWith "Proof."', boundary[167])
        self.assertIn("axioms.contains (n.toString, m.toString)", boundary[278])
        self.assertIn("axiomPolicy.contains (n.toString, modName.toString)", boundary[436])
        flat = 'n in {a[0] for a in self.lock["axioms"]} for n in result["axioms"]'
        self.assertIn(flat, checker[1033])
        self.assertIn(flat, checker[1058])

    # ------------------------------------------------------------------
    # Compiled payloads: production auditors (BEFORE) vs prototype (AFTER)
    # ------------------------------------------------------------------
    def test_compiled_payloads_before_and_after(self) -> None:
        for case in COMPILED_CASES:
            with self.subTest(module=case.module):
                olean = self.artifacts[case.module]
                auditor = self.h.olean_auditor([case.module], {case.module: olean})
                self.assertEqual(auditor.accepted, case.auditor,
                                 f"OleanEnvAuditor: {auditor.summary()} {auditor.message[:300]}")
                for tag in case.auditor_tags:
                    self.assertIn(tag, auditor.tags, auditor.message[:300])
                roles = self.h.boundary_roles(case.module, olean)
                for role, expected in (("trusted", case.trusted), ("theory", case.theory),
                                       ("test", case.test)):
                    self.assertEqual(roles[role].accepted, expected,
                                     f"TrustedBoundary as {role}: {roles[role].message[:300]}")
                proto = self.proto_compiled[case.module]
                self.assertEqual(tuple(proto["tags"]), case.proto_tags,
                                 json.dumps(proto["violations"])[:600])
                self.assertEqual(proto["ok"], not case.proto_tags)

    def test_meta_tag_on_foreign_declaration_is_detected(self) -> None:
        """`metaExt` entries must tag exactly the local authenticated
        `autoParam` helpers; a count bound alone admits a foreign tag."""
        forged = self.proto_compiled["Anneal.V4ForgedMetaTagSmuggle"]
        host = self.proto_compiled["Anneal.DottedNameProtoFixtureGood"]
        self.assertEqual(forged["autoTactics"], host["autoTactics"])
        self.assertGreater(forged["autoTactics"], 0)
        self.assertTrue(host["ok"])
        self.assertEqual(forged["tags"], ["forbiddenCompiledExtension"])
        self.assertIn("0 tag local authenticated autoParam helpers",
                      json.dumps(forged["violations"]))
        simp_esc = self.proto_compiled["V4CompiledSimpEscape"]
        self.assertEqual(simp_esc["declarations"], 1)
        self.assertEqual(simp_esc["tags"], ["forbiddenCompiledExtension"])
        self.assertIn("simpExtension references forbidden constant Lean.Syntax.atom.sizeOf_spec",
                      json.dumps(simp_esc["violations"]))

    def test_smuggled_simproc_decl_entry_is_detected(self) -> None:
        """Forged modules importing only `Init.Core` but carrying real
        `simprocDeclExt` or unlisted `delabAttribute` + target-role `metaExt`
        entries pass both production auditors in every role; the fail-closed
        extension allowlist catches both."""
        self.assertEqual(self.smuggled_extensions["V4ForgedSmuggledExtensions"], 1)
        proto = self.proto_compiled["V4ForgedSmuggledExtensions"]
        self.assertEqual(proto["tags"], ["forbiddenCompiledExtension"])
        self.assertIn("Lean.Meta.Simp.simprocDeclExt",
                      json.dumps(proto["violations"]))
        unlisted = self.proto_compiled["V4ForgedUnlistedExtension"]
        self.assertEqual(unlisted["tags"], ["forbiddenCompiledExtension"])
        unlisted_json = json.dumps(unlisted["violations"])
        self.assertIn("Lean.PrettyPrinter.Delaborator.delabAttribute", unlisted_json)
        self.assertIn("metaExt", unlisted_json)

    def test_every_tamper_payload_is_rejected_and_every_control_accepted(self) -> None:
        controls = {"V1CanonicalControl", "V1ConstructiveControl", "V3GenuineCompanions",
                    "Anneal.DottedNameProtoFixtureGood", "V4CompiledBenignControl"}
        for case in COMPILED_CASES:
            with self.subTest(module=case.module):
                proto = self.proto_compiled[case.module]
                self.assertEqual(proto["ok"], case.module in controls)
        # Payloads that a trust-gating production role accepts today
        # (`OleanEnvAuditor`, or `TrustedBoundary` for a Trusted or theory
        # module). The `test` role is left out: it admits file-local axioms by
        # design, so its acceptance of a dotted axiom is not a spoof.
        gaps = sorted(c.module for c in COMPILED_CASES
                      if c.proto_tags and (c.auditor or c.trusted or c.theory))
        self.assertEqual(gaps, sorted([
            "Anneal.DottedNameProtoFixtureBad", "Anneal.V4ForgedAutoPreresolved",
            "Anneal.V4ForgedAutoSmuggle", "Anneal.V4ForgedAutoSquat",
            "Anneal.V4ForgedMetaTagSmuggle", "V2ForgedNumericNames",
            "V2MalformedDeclNames", "V2UnsafeRecSubstring", "V3ForgedCompanion",
            "V3ForgedForeignCompanion", "V3ForgedIllTypedCompanion", "V3PartialDef",
            "V3PartialMutual", "V4CompiledAutoParam", "V4CompiledExportAlias",
            "V4CompiledMacroExt", "V4CompiledPointerPanic",
            "V4CompiledReservedRootSquat", "V4CompiledSimpEscape",
            "V4CompiledUnsafeExport", "V4ForgedBadImportAndTable",
            "V4ForgedRootPrivateNames", "V4ForgedShadowedAlias",
            "V4ForgedSmuggledExtensions", "V4ForgedUnlistedExtension"]))
        # Payloads that both production auditors accept in every role.
        accepted_everywhere = sorted(c.module for c in COMPILED_CASES
                                     if c.proto_tags and c.auditor and c.trusted and c.theory
                                     and c.test)
        self.assertEqual(accepted_everywhere, sorted([
            "Anneal.DottedNameProtoFixtureBad", "Anneal.V4ForgedAutoPreresolved",
            "Anneal.V4ForgedAutoSmuggle", "Anneal.V4ForgedMetaTagSmuggle",
            "V2ForgedNumericNames", "V2MalformedDeclNames", "V4CompiledAutoParam",
            "V4CompiledExportAlias", "V4CompiledPointerPanic",
            "V4CompiledReservedRootSquat", "V4CompiledSimpEscape",
            "V4CompiledUnsafeExport", "V4ForgedBadImportAndTable",
            "V4ForgedRootPrivateNames", "V4ForgedShadowedAlias",
            "V4ForgedSmuggledExtensions", "V4ForgedUnlistedExtension"]))
        # Payloads that only `TrustedBoundary` accepts (the compiled-environment
        # auditor rejects them).
        boundary_only = sorted(c.module for c in COMPILED_CASES
                               if c.proto_tags and not c.auditor and c.trusted and c.theory)
        self.assertEqual(boundary_only, [
            "Anneal.V4ForgedAutoSquat", "V2UnsafeRecSubstring", "V3ForgedCompanion",
            "V3ForgedForeignCompanion", "V3ForgedIllTypedCompanion",
            "V3PartialDef", "V3PartialMutual", "V4CompiledMacroExt"])
        # The dotted-axiom payloads are rejected by every trust-gating
        # production role.
        for case in COMPILED_CASES:
            if case.module.startswith("V1") and case.proto_tags:
                self.assertFalse(case.auditor or case.trusted or case.theory, case.module)

    # ------------------------------------------------------------------
    # V1
    # ------------------------------------------------------------------
    def test_v1_axiom_oracles_on_the_dotted_axiom(self) -> None:
        for module, flat in (("V1DottedQuotSound", "Quot.sound"),
                             ("V1DottedClassicalChoice", "Classical.choice")):
            with self.subTest(module=module):
                axioms = self.proto_compiled[module]["axioms"]
                self.assertEqual(len(axioms), 1)
                axiom = axioms[0]
                # One component, declared by the fixture module itself.
                self.assertEqual(axiom["axiomComponents"], [flat])
                self.assertEqual(axiom["moduleComponents"], [module])
                # BEFORE: the unescaped rendering is exactly the canonical name,
                # so an unescaped name-only checker admits the forged axiom.
                self.assertEqual(axiom["flatUnescaped"], flat)
                self.assertTrue(axiom["flatUnescapedNameOnlyAllowed"])
                # BEFORE: the escaped rendering differs, so the production
                # `(n.toString, m.toString)` pair checks reject it.
                self.assertEqual(axiom["flatEscaped"], f"«{flat}»")
                self.assertFalse(axiom["flatEscapedPairAllowed"])
                self.assertFalse(axiom["flatUnescapedPairAllowed"])
                # AFTER.
                self.assertFalse(axiom["structuredAllowed"])

    def test_v1_constructive_policy(self) -> None:
        """`allowClassical = false`: `Classical.choice` is rejected, canonical or dotted."""
        olean = self.artifacts["V1CanonicalControl"]
        before = self.h.olean_auditor(["V1CanonicalControl"], {"V1CanonicalControl": olean},
                                      allowClassicalChoice=False)
        self.assertFalse(before.accepted)
        self.assertIn("unapprovedAxiom", before.tags)
        self.assertEqual(self.proto_constructive["V1CanonicalControl"]["tags"],
                         ["unapprovedAxiom"])
        olean = self.artifacts["V1ConstructiveControl"]
        before = self.h.olean_auditor(["V1ConstructiveControl"],
                                      {"V1ConstructiveControl": olean},
                                      allowClassicalChoice=False)
        self.assertTrue(before.accepted, before.message)
        self.assertEqual(before.result["axioms"], ["Quot.sound", "propext"])
        self.assertTrue(self.proto_constructive["V1ConstructiveControl"]["ok"])
        for module in ("V1DottedQuotSound", "V1DottedClassicalChoice"):
            self.assertEqual(self.proto_constructive[module]["tags"],
                             ["malformedDeclName", "unapprovedAxiom"])

    def test_v1_escaped_rendering_is_ambiguous_in_the_production_verdict(self) -> None:
        """Two distinct forged axioms are reported under one identical rendering."""
        module = "V1ForgedGuillemetAxioms"
        before = self.h.olean_auditor([module], {module: self.artifacts[module]})
        self.assertFalse(before.accepted)
        self.assertIn("unapprovedAxiom=2", before.message)
        self.assertEqual(before.message.count("[unapprovedAxiom] «Quot.sound» ("), 2)
        reported = sorted(json.dumps(a["axiomComponents"], ensure_ascii=False)
                          for a in self.proto_compiled[module]["axioms"])
        self.assertEqual(reported, ['["Quot.sound"]', '["«Quot.sound»"]'])

    def test_v1_flat_string_validator_of_check_trusted(self) -> None:
        """Production `validate_result`: flat membership vs structured components."""
        module = "V1CanonicalControl"
        verdict = self.h.olean_auditor([module], {module: self.artifacts[module]})
        self.assertTrue(verdict.accepted, verdict.message)
        self.assertEqual(verdict.result["axioms"], ["Classical.choice", "Quot.sound", "propext"])
        fields = {"scope": "dotted-name-replay-proto", "modules": [module]}
        accepts = lambda axioms: self.h.flat_axiom_validator_accepts(  # noqa: E731
            verdict.result, fields, axioms)
        # The genuine verdict passes the production validator.
        self.assertTrue(accepts(verdict.result["axioms"]))
        # An auditor that renders with `escape := true` (both production
        # auditors) reports the forged axiom as `«Quot.sound»`: rejected.
        self.assertFalse(accepts(["«Quot.sound»"]))
        # An auditor that renders without escaping reports the *same forged
        # axiom* as the canonical string: the flat validator cannot tell and
        # accepts.
        forged = self.proto_compiled["V1DottedQuotSound"]["axioms"][0]
        self.assertEqual(forged["flatUnescaped"], "Quot.sound")
        self.assertTrue(accepts([forged["flatUnescaped"]]))
        lock = self.h.lock_axioms
        self.assertTrue(sap.flat_validator_accepts(lock, [forged["flatUnescaped"]]))
        self.assertFalse(sap.flat_validator_accepts(lock, [forged["flatEscaped"]]))
        # AFTER: the structured validator on the structured report.
        entry = lambda a: {"axiomComponents": a["axiomComponents"],  # noqa: E731
                           "moduleComponents": a["moduleComponents"]}
        self.assertFalse(sap.structured_validator_accepts(lock, [entry(forged)]))
        genuine = [entry(a) for a in self.proto_compiled[module]["axioms"]]
        self.assertTrue(sap.structured_validator_accepts(lock, genuine))
        self.assertFalse(sap.structured_validator_accepts(lock, genuine, allow_classical=False))
        constructive = [entry(a) for a in self.proto_compiled["V1ConstructiveControl"]["axioms"]]
        self.assertTrue(
            sap.structured_validator_accepts(lock, constructive, allow_classical=False))

    def test_v1_structured_python_validator_unit(self) -> None:
        lock = self.h.lock_axioms
        ok = {"axiomComponents": ["Quot", "sound"], "moduleComponents": ["Init", "Prelude"]}
        self.assertTrue(sap.structured_validator_accepts(lock, [ok]))
        bad_reports = [
            [{"axiomComponents": ["Quot.sound"], "moduleComponents": ["Init", "Prelude"]}],
            [{"axiomComponents": ["Quot", "sound"], "moduleComponents": ["Init.Prelude"]}],
            [{"axiomComponents": ["«Quot", "sound»"], "moduleComponents": ["Init", "Prelude"]}],
            [{"axiomComponents": ["Quot", 0], "moduleComponents": ["Init", "Prelude"]}],
            [{"axiomComponents": ["Quot", True], "moduleComponents": ["Init", "Prelude"]}],
            [{"axiomComponents": [], "moduleComponents": ["Init", "Prelude"]}],
            [{"axiomComponents": "Quot.sound", "moduleComponents": ["Init", "Prelude"]}],
            [{"axiomComponents": ["Quot", "sound"], "moduleComponents": ["Init", "Core"]}],
            [{"axiomComponents": ["Quot", "sound"]}],
            [{**ok, "extra": 1}],
            [ok, ok],
            ["Quot.sound"],
            "Quot.sound",
            [{"axiomComponents": ["Quot", "sound "], "moduleComponents": ["Init", "Prelude"]}],
            [{"axiomComponents": ["Quot", "sound\n"], "moduleComponents": ["Init", "Prelude"]}],
            [{"axiomComponents": ["sorryAx"], "moduleComponents": ["Init", "Prelude"]}],
        ]
        for report in bad_reports:
            with self.subTest(report=repr(report)[:80]):
                self.assertFalse(sap.structured_validator_accepts(lock, report))
        for text in ("«Quot.sound»", "Quot.«sound»", "Init.0", "", "Init..Prelude",
                     " Init.Prelude", "Init.Prelude\n", "Init/Prelude", "Init.Evil✝",
                     "_root_.Quot.sound", "_private.Quot.sound"):
            with self.subTest(text=text):
                with self.assertRaises(sap.StructuredAxiomError):
                    sap.parse_canonical_name(text)
        self.assertEqual(sap.parse_canonical_name("Quot.sound"), ("Quot", "sound"))
        with self.assertRaises(sap.StructuredAxiomError):
            sap.structured_policy([["«Quot.sound»", "Init.Prelude"]])
        # Raw JSON duplicate-key and non-finite constant rejection.
        good_raw = json.dumps([ok])
        self.assertTrue(sap.structured_validator_accepts_json(lock, good_raw))
        dup_key_raw = (
            '[{"axiomComponents":["Quot.sound"],"axiomComponents":["propext"],'
            '"moduleComponents":["Init","Core"]}]'
        )
        # Standard `json.loads` silently drops the first key and accepts; strict
        # parser rejects.
        self.assertTrue(sap.structured_validator_accepts(lock, json.loads(dup_key_raw)))
        self.assertFalse(sap.structured_validator_accepts_json(lock, dup_key_raw))
        nan_raw = '[{"axiomComponents":["Quot",NaN],"moduleComponents":["Init","Prelude"]}]'
        self.assertFalse(sap.structured_validator_accepts_json(lock, nan_raw))

    def test_v1_v2_production_boundary_functions(self) -> None:
        """Function-level probes of the compiled production `TrustedBoundary`."""
        out = self.h.lean_probe("boundary_probe", BOUNDARY_PROBE, self.h.boundary_olean_dir)
        expected = {
            # Controls.
            "isStdlibMod.canonical": True,
            "isAllowedOptionName.canonical": True,
            "isNativeDecideAxiom.canonical": True,
            # `Name.num` renders as a dotted suffix and passes every prefix
            # test.
            "isStdlibMod.num": True,
            "isAllowedOptionName.num": True,
            "assumptionsPrefix.num": True,
            "proofPrefix.num": True,
            # A dotted single component is escaped by default: prefix tests fail
            # closed …
            "isStdlibMod.dotted": False,
            "isAllowedOptionName.dotted": False,
            "assumptionsPrefix.dotted": False,
            # … unless escaping is switched off for the whole name.
            "isStdlibMod.inaccessible": True,
            "isStdlibMod.hyg": True,
            "isAllowedOptionName.inaccessible": True,
            "isAllowedOptionName.hyg": True,
            "assumptionsPrefix.inaccessible": True,
            "proofPrefix.inaccessible": True,
            # The `._native.` substring test survives escaping.
            "isNativeDecideAxiom.dotted": True,
            "isNativeDecideAxiom.embedded": True,
        }
        for key, value in expected.items():
            with self.subTest(key=key):
                self.assertEqual(out[key], value)
        # `closure`: the escaped `(name, module)` pair check rejects the dotted
        # axiom …
        self.assertEqual(out["closure.canonical"], {"accepted": True, "axioms": ["Quot.sound"]})
        for key in ("closure.dottedAxiom", "closure.dottedBoth", "closure.dottedChoice"):
            self.assertFalse(out[key]["accepted"], key)
            self.assertIn("unapproved axiom «", out[key]["message"])
        # … but one escaped policy string admits two distinct names.
        for key in ("closure.guillemetPolicy.dotted", "closure.guillemetPolicy.guillemet"):
            self.assertEqual(out[key], {"accepted": True, "axioms": ["«Quot.sound»"]})

    # ------------------------------------------------------------------
    # V2
    # ------------------------------------------------------------------
    def test_v2_production_auditor_functions(self) -> None:
        """Function-level probes of the compiled production `OleanEnvAuditor`."""
        lib = self.h.tmp / "traversal" / "lib"
        (lib / "lean").mkdir(parents=True)
        (lib / "evil").mkdir(parents=True)
        (lib / "evil" / "Pwn.olean").write_bytes(b"")
        code = AUDITOR_PROBE.replace("@LIBDIR@", str(lib / "lean"))
        out = self.h.lean_probe("auditor_probe", code, self.h.auditor_olean_dir)
        expected = {
            "modRelPath.canonical": "Init/a/b",
            "modRelPath.slash": "Init/a/b",
            "modRelPath.dotdotComponent": "Foo/../Bar",
            "modRelPath.dotdotEmbedded": "Foo/../Bar",
            "modRelPath.dotted": "Init.Prelude",
            "modRelPath.backslash": "foo\\bar",
            "modRelPath.absolute": "/etc/passwd",
            "modRelPath.num": "Init/0",
            # The request-level name gate rejects `/`, `\`, `.`, `..`, empty and
            # numeric components, but admits an embedded dot, NUL, and
            # guillemets.
            "validModuleName.canonical": True,
            "validModuleName.slash": False,
            "validModuleName.dotdot": False,
            "validModuleName.num": False,
            "validModuleName.empty": False,
            "validModuleName.dotted": True,
            "validModuleName.nul": True,
            "validModuleName.inaccessible": True,
            "validModuleName.guillemet": True,
            "isToolchainName.dotted": False,
            "isToolchainName.num": True,
            "hasNativeComponent.canonical": True,
            "hasNativeComponent.dotted": False,
            "forbiddenSourceIdentifier.dotted": True,
            # A forged toolchain root walks out of `<sysroot>/lib/lean`.
            "listToolchainModules.traversal": [["../evil", "Pwn"]],
        }
        for key, value in expected.items():
            with self.subTest(key=key):
                self.assertEqual(out[key], value)

    def test_v2_request_level_gates_of_the_production_auditor(self) -> None:
        olean = self.artifacts["V2DottedModule"]
        # The forged toolchain root never reaches `listToolchainModules`.
        gated = self.h.olean_auditor(["V2DottedModule"], {"V2DottedModule": olean},
                                     toolchainRoots=["«../evil»"])
        self.assertFalse(gated.accepted)
        self.assertIn("unsupported toolchain root", gated.message)
        # `String.toName` turns a numeric segment into `Name.num`; the gate
        # rejects it.
        numeric = self.h.olean_auditor(["Assumptions.0"], {"Assumptions.0": olean})
        self.assertFalse(numeric.accepted)
        self.assertIn("invalid artifact module name", numeric.message)
        # A one-component module name with an embedded dot passes the gate. Its
        # flattened path is `V2Dotted.Module`, so the artifact must be named so.
        dotted_olean = self.h.build_dir / "V2Dotted.Module.olean"
        dotted_olean.write_bytes(olean.read_bytes())
        dotted = self.h.olean_auditor(["«V2Dotted.Module»"], {"«V2Dotted.Module»": dotted_olean})
        self.assertTrue(dotted.accepted, dotted.message)
        self.assertEqual(dotted.result["modules"], ["«V2Dotted.Module»"])
        # AFTER: the prototype refuses the one-component name and the numeric
        # name.
        after = self.h.proto([
            {"op": "audit-olean", "modules": [["V2Dotted.Module"]],
             "artifacts": [[["V2Dotted.Module"], str(dotted_olean)]]},
            {"op": "audit-olean", "modules": ["«V2Dotted.Module»"], "artifacts": []},
            {"op": "audit-olean", "modules": ["Assumptions.0"], "artifacts": []},
        ])
        self.assertEqual(after[0]["tags"], ["malformedModuleName"])
        self.assertEqual(after[1]["tags"], ["malformedRequestName"])
        self.assertEqual(after[2]["tags"], ["malformedRequestName"])

    def test_v2_name_probe_structured_verdicts(self) -> None:
        names = {
            "canonicalInit": ["Init", "Prelude"],
            "numInit": ["Init", 0],
            "numAssumptions": ["Assumptions", 0],
            "numProof": ["Proof", 0],
            "numPp": ["pp", 0],
            "dottedAssumptions": ["Assumptions.Spoof"],
            "inaccessibleInit": ["Init.Evil✝"],
            "hygAssumptions": ["Assumptions.Spoof", "_hyg"],
            "slash": ["Init", "a/b"],
            "dotdot": ["Foo", "..", "Bar"],
            "nul": ["nul\u0000byte"],
            "empty": [""],
            "guillemet": ["«Init»"],
            "zeroWidth": ["Init\u200b"],
            "dotLookalike": ["Init\u2024Prelude"],
            "pseudoQuery": ["?Init"],
            "pseudoHash": ["#Init"],
            "emptyMacroCtx": ["x", "_@", "_hyg", 0],
            "strayHyg": ["Foo", "_hyg"],
            "strayHygCtx": ["Foo", "_hygCtx"],
            "nativeSubstring": ["foo._native.bar"],
            "nativeComponent": ["foo", "_native", "bar"],
            "nativeNumeric": ["Foo", "_native", 0],
            "nativeDottedPrefix": ["Foo.Bar", "_native", "dec"],
            "nativeRootedReduceBool": ["_root_", "Lean", "ofReduceBool"],
        }
        answer = self.h.proto_one({"op": "name-probe", "names": list(names.values())})
        rows = dict(zip(names, answer["names"]))
        self.assertTrue(rows["canonicalInit"]["isStdlibModStructured"])
        self.assertEqual(rows["canonicalInit"]["safeModRelPath"], "Init/Prelude")
        native_keys = {
            "nativeComponent", "nativeNumeric", "nativeDottedPrefix", "nativeRootedReduceBool",
        }
        for nk in native_keys:
            self.assertTrue(rows[nk]["isNativeDecideStructured"], nk)
        for key in names:
            if key in ("canonicalInit", "nativeComponent"):
                continue
            with self.subTest(name=key):
                row = rows[key]
                self.assertFalse(row["moduleTier"])
                self.assertFalse(row["optionTier"])
                if key != "nativeRootedReduceBool":
                    self.assertFalse(row["compiledDeclTier"])
                self.assertFalse(row["isStdlibModStructured"])
                self.assertFalse(row["isAssumptionsModStructured"])
                self.assertFalse(row["isProofModStructured"])
                self.assertFalse(row["isAllowedOptionStructured"])
                if key not in native_keys:
                    self.assertFalse(row["isNativeDecideStructured"])
                self.assertIsNone(row["safeModRelPath"])
        # The flat renderings that fool the production string tests.
        self.assertEqual(rows["numAssumptions"]["escaped"], "Assumptions.0")
        self.assertEqual(rows["inaccessibleInit"]["escaped"], "Init.Evil✝")
        self.assertEqual(rows["hygAssumptions"]["escaped"], "Assumptions.Spoof._hyg")
        self.assertEqual(rows["dottedAssumptions"]["unescaped"], "Assumptions.Spoof")
        self.assertFalse(rows["inaccessibleInit"]["toNameRoundTrip"])

    # ------------------------------------------------------------------
    # V3
    # ------------------------------------------------------------------
    def test_v3_in_memory_replay_matrix(self) -> None:
        rows = {r["label"]: r for r in self.h.proto_one({"op": "replay-probe"})["rows"]}
        flat = lambda names: [".".join(str(c) for c in n) for n in names]  # noqa: E731
        expected = {
            # label: (replay accepted, silently dropped, silently mismatched,
            # strict tags)
            "safe-def-control": (True, [], [], []),
            "safe-ill-typed-def-control": (False, [], [], ["kernelReplayFailed"]),
            "unsafe-ill-typed-def": (True, ["v3BadUnsafe"], [], ["unsafeReplayCandidate"]),
            "partial-ill-typed-def": (True, ["v3BadPartial"], [], ["partialReplayCandidate"]),
            "unsafe-axiom": (True, ["v3BadAxiom"], [], ["unsafeReplayCandidate"]),
            "unsafe-opaque": (True, ["v3BadOpaque"], [], ["unsafeReplayCandidate"]),
            "unsafe-inductive-family": (True, ["V3BadInd", "V3BadInd.mk"], [],
                                        ["unsafeReplayCandidate"]),
            "safe-inductive-with-forged-unsafe-ctor": (True, [], ["V3ForgedT.mk"],
                                                       ["unsafeReplayCandidate"]),
            "safe-inductive-with-forged-unsafe-rec": (True, [], ["V3ForgedRec.rec"],
                                                      ["unsafeReplayCandidate"]),
            "safe-theorem-using-skipped-unsafe": (False, [], [], ["unsafeReplayCandidate"]),
            "real-partial-def-shape": (True, ["v3PartialDef._unsafe_rec"], [],
                                       ["forgedUnsafeRecCompanion", "partialDefOpaque"]),
            "genuine-companion-control": (True, ["v3Total._unsafe_rec"], [], []),
            "forged-companion-type-mismatch": (True, ["v3Parent._unsafe_rec"], [],
                                               ["forgedUnsafeRecCompanion"]),
            "forged-companion-of-unsafe-parent": (
                True, ["v3UnsafeParent", "v3UnsafeParent._unsafe_rec"], [],
                ["forgedUnsafeRecCompanion", "unsafeReplayCandidate"]),
            "forged-companion-foreign-unsafe-rec": (
                True, ["v3ForeignParent._unsafe_rec"], [],
                ["forgedUnsafeRecCompanion"]),
            "forged-companion-open-expr": (
                True, ["v3OpenParent._unsafe_rec"], [],
                ["forgedUnsafeRecCompanion"]),
            "forged-companion-ill-typed": (
                True, ["v3IllParent._unsafe_rec"], [],
                ["forgedUnsafeRecCompanion"]),
            "forged-companion-undeclared-level": (
                True, ["v3UnivParent._unsafe_rec"], [],
                ["forgedUnsafeRecCompanion"]),
            "theorem-copy-undeclared-level-param": (
                False, [], [], ["theoremCopyProofRejected"]),
            "duplicate-base-theorem-bogus-proof": (True, [], ["Nat.add_comm"],
                                                   ["replayShadowsBase"]),
        }
        self.assertEqual(sorted(rows), sorted(expected))
        for label, (accepted, dropped, mismatched, tags) in expected.items():
            with self.subTest(label=label):
                row = rows[label]
                self.assertEqual(row["replayAccepted"], accepted)
                self.assertEqual(flat(row["silentlyDropped"]), dropped)
                self.assertEqual(flat(row["silentlyMismatched"]), mismatched)
                self.assertEqual(row["strictTags"], tags)
                self.assertEqual(row["strictOk"], not tags)
        # Every silent skip is a rejection of the strict replay, except the
        # genuine companion, which is tracked apart and never claimed as
        # replayed.
        for label, row in rows.items():
            if (row["silentlyDropped"] or row["silentlyMismatched"]) and row["replayAccepted"]:
                if label != "genuine-companion-control":
                    self.assertFalse(row["strictOk"], label)
        self.assertEqual(rows["genuine-companion-control"]["strictReplayed"], 1)

    def test_v3_replayed_counts_match_between_production_and_prototype(self) -> None:
        """On accepted modules the prototype replays exactly what production replays."""
        for module in ("V3GenuineCompanions", "V4CompiledBenignControl", "V1CanonicalControl"):
            with self.subTest(module=module):
                before = self.h.olean_auditor([module], {module: self.artifacts[module]})
                self.assertTrue(before.accepted, before.message)
                after = self.proto_compiled[module]
                self.assertEqual(after["replayed"], before.result["replayedDeclarations"])
                self.assertEqual(after["declarations"], before.result["auditedDeclarations"])
                self.assertEqual(after["companions"], before.result["codegenCompanions"])
        self.assertEqual(self.proto_compiled["V3GenuineCompanions"]["companions"], 2)

    def test_v3_partial_def_is_accepted_by_trusted_boundary_roles(self) -> None:
        """A real `partial def` passes every `TrustedBoundary` role: its `_unsafe_rec`
        is exempted as a code-generation companion although its parent is `opaque`."""
        module = "V3PartialDef"
        roles = self.h.boundary_roles(module, self.artifacts[module])
        self.assertTrue(roles["trusted"].accepted)
        self.assertEqual(roles["trusted"].result["kernelDeclarations"], 1)
        self.assertGreaterEqual(roles["trusted"].result["compilerOnlyNames"], 1)
        self.assertEqual(self.proto_compiled[module]["replayed"], 0)

    # ------------------------------------------------------------------
    # V4 (and V1 / V2) at source level
    # ------------------------------------------------------------------
    def test_source_fixtures_before_and_after(self) -> None:
        requests = [{"op": "audit-source", "module": case.module,
                     "path": str(ph.FIXTURES_DIR / case.fixture)} for case in SOURCE_CASES]
        answers = self.h.proto(requests)
        for case, after in zip(SOURCE_CASES, answers):
            with self.subTest(fixture=case.fixture, module=case.module):
                before = self.h.preflight(case.module, ph.FIXTURES_DIR / case.fixture)
                self.assertEqual(before.accepted, case.production, before.message[:300])
                self.assertTrue(after["parsed"], after)
                self.assertEqual(tuple(sorted(after["tagCounts"].items())),
                                 case.proto_tag_counts, json.dumps(after["violations"])[:800])
                self.assertEqual(after["ok"], not case.proto_tag_counts)

    def test_source_tamper_fixtures_are_all_accepted_by_production_preflight(self) -> None:
        tamper = [c for c in SOURCE_CASES if c.proto_tag_counts]
        self.assertEqual(len(tamper), 23)
        self.assertTrue(all(c.production for c in tamper))
        controls = [c for c in SOURCE_CASES if not c.proto_tag_counts]
        self.assertEqual(sorted(c.fixture for c in controls), [
            "v4a_export_benign_control.lean", "v4d_benign_field_and_ctor_slots.lean",
            "v4e_allowed_lean_surface_decls.lean"])
        # Trailing empty `(Lean.aliasExtension, #[])` blinds `getModuleEntries`
        # (`aliases == 0`), yet the raw `ModuleData.entries` scan catches it.
        shadow = self.proto_compiled["V4ForgedShadowedAlias"]
        self.assertEqual(shadow["aliases"], 0)
        self.assertEqual(shadow["tags"], ["duplicateExtensionEntries"])

    # ------------------------------------------------------------------
    # Live false-positive audit over the real corpus
    # ------------------------------------------------------------------
    def test_real_corpus_false_positive_audit(self) -> None:
        answer = self.h.proto_one({
            "op": "corpus-audit",
            "roots": ["Trusted", "Anneal"],
            "sourceDirs": [["trusted/lean", "Trusted"], ["theory", "Anneal"]],
        })
        compiled = answer["compiled"]
        self.assertGreaterEqual(compiled["modules"], 90)
        self.assertGreaterEqual(compiled["declarations"], 50000)
        self.assertGreater(compiled["companions"], 0)
        self.assertGreater(compiled["autoTactics"], 0)
        self.assertGreater(compiled["aliases"], 0)
        axioms = sorted(tuple(a["axiomComponents"]) for a in compiled["axioms"])
        self.assertEqual(axioms, [("Classical", "choice"), ("Quot", "sound"), ("propext",)])
        self.assertTrue(all(a["structuredAllowed"] for a in compiled["axioms"]))
        flagged = sorted(v["declaration"] for v in compiled["violations"])
        self.assertEqual(flagged, sorted(KNOWN_COMPILED_TRUE_POSITIVES))
        self.assertEqual(compiled["tagCounts"], {"malformedRootOrPrivate": 2})
        trusted, theory = answer["sources"]
        self.assertEqual(trusted["dir"], "trusted/lean/Trusted")
        self.assertEqual(trusted["flagged"], [])
        self.assertEqual(trusted["clean"], trusted["files"])
        self.assertGreaterEqual(trusted["files"], 39)
        findings = {f["module"]: tuple(f["tags"]) for f in theory["flagged"]}
        self.assertEqual(findings, THEORY_SOURCE_FINDINGS)
        self.assertEqual(theory["clean"], theory["files"] - len(THEORY_SOURCE_FINDINGS))
        print(
            "\n[corpus] compiled: "
            f"{compiled['modules']} modules, {compiled['declarations']} declarations, "
            f"{compiled['companions']} companions, {compiled['autoTactics']} autoParam tactics, "
            f"{compiled['aliases']} aliases in {compiled['elapsedMs']} ms; "
            f"sources: trusted {trusted['clean']}/{trusted['files']} clean "
            f"({trusted['commands']} commands, {trusted['elapsedMs']} ms), "
            f"theory {theory['clean']}/{theory['files']} clean "
            f"({theory['commands']} commands, {theory['elapsedMs']} ms)",
            file=sys.stderr,
        )

    # ------------------------------------------------------------------
    # Hygiene of the harness itself
    # ------------------------------------------------------------------
    def test_interrupted_run_removes_its_temporary_directory(self) -> None:
        """SIGTERM mid-run must not leak a temporary directory."""
        script = (
            "import signal, sys, tempfile, time\n"
            f"sys.path.insert(0, {str(SUITE_DIR)!r})\n"
            "import test_dotted_name_replay_vectors as t\n"
            "signal.signal(signal.SIGTERM, t._raise_interrupt)\n"
            "d = tempfile.TemporaryDirectory(prefix='anneal-dotted-name-sigterm-')\n"
            "print(d.name, flush=True)\n"
            "time.sleep(60)\n"
        )
        import subprocess
        proc = subprocess.Popen([sys.executable, "-B", "-c", script],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        assert proc.stdout is not None
        path = Path(proc.stdout.readline().strip())
        self.assertTrue(path.is_dir())
        proc.send_signal(signal.SIGTERM)
        proc.communicate(timeout=30)
        self.assertNotEqual(proc.returncode, 0)
        self.assertFalse(path.exists(), f"leaked {path}")

    def test_fixture_payloads_are_confined_to_fixtures(self) -> None:
        """Tamper keywords live only in `fixtures/`, never in the validator module."""
        text = ph.PROTO_LEAN.read_text(encoding="utf-8")
        self.assertNotIn("import V", text.replace("import Trusted", ""))
        for name in os.listdir(ph.FIXTURES_DIR):
            self.assertTrue(name.endswith(".lean"), name)
        used = {c.fixture for c in COMPILED_CASES if c.fixture} | {c.fixture
                                                                   for c in SOURCE_CASES}
        used.add("V2DottedModule.lean")
        used.add("V4ExtensionDonor.lean")
        self.assertEqual(sorted(used), sorted(os.listdir(ph.FIXTURES_DIR)))


if __name__ == "__main__":
    unittest.main()
