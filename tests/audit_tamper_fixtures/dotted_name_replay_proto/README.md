<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Dotted-name axioms, name injection, replay skips, and root squatting

Prototype-only reproduction and reference-validator suite for four orthogonal
weaknesses of the audit boundary. Nothing under `trusted/` is modified: every
BEFORE verdict is measured on the unmodified production tools of the checkout,
and every AFTER verdict comes from a separate, pure and total reference
validator.

| Vector | Weakness |
| --- | --- |
| V1 | Dotted-name axiom spoofing and flattened `Name` serialization collisions |
| V2 | Separator, `Name.num`, empty-segment, guillemet and control-character injection in module, declaration and option names |
| V3 | Silent `unsafe` / `partial` skips in `Lean.Kernel.Environment.replay` |
| V4 | `export` alias laundering, `autoParam` / `optParam` injection, term-macro and library injection, pointer-inspection and panic escapes, reserved target-root squatting |

## Layout

- `tests/mir/DottedNameAxiomAndReplayProtoTests.lean`: the reference validators
  and a `#guard` / `#guard_msgs` suite pinned to live Lean 4.34.1 behavior. It
  contains no `unsafe`, `partial`, incomplete proof or native evaluation.
- `test_dotted_name_replay_vectors.py`: the live BEFORE/AFTER suite.
- `proto_harness.py`: builds and drives the production tools and the prototype
  request driver inside one temporary directory.
- `structured_axiom_policy.py`: Python reference validator for structured
  `axiomComponents` reports, the counterpart of the flat-string axiom check in
  `trusted/audit/check_trusted.py`.
- `fixtures/`: deterministic tamper payloads and positive controls. Files
  named `V…` are compiled to `.olean`; files named `v…` are inspected as
  source. Fixtures are never imported by the validator module.

## Running

From the repository root:

```sh
lake env lean -DwarningAsError=true \
  tests/mir/DottedNameAxiomAndReplayProtoTests.lean
python3 -B -m unittest discover \
  -s tests/audit_tamper_fixtures/dotted_name_replay_proto -p 'test_*.py' -v
```

The Python suite compiles `trusted/audit/OleanEnvAuditor.lean` and
`trusted/audit/TrustedBoundary.lean` (natively and as `.olean` files), imports
`trusted/audit/check_trusted.py`, compiles every `V…` fixture, and removes its
temporary directory on exit.

## How BEFORE is measured

- **End to end**: the natively compiled production `OleanEnvAuditor`
  (`olean-audit`) and `TrustedBoundary` (`audit` with the payload as a Trusted
  module, `downstream-audit` with it as a theory module and as a test module),
  and `check_trusted.py`'s `Checker.inspect("preflight", …)`, which runs the
  production `inspectSource`.
- **Function level**: a probe file imports the compiled production modules and
  calls `isStdlibMod`, `isAllowedOptionName`, `isNativeDecideAxiom`, `closure`,
  `modRelPath`, `validModuleName`, `listToolchainModules` and friends on forged
  `Name` values that no request string can denote.
- **Lean itself**: `Name.toString`, `ToJson Name`, `String.toName` and
  `Lean.Kernel.Environment.replay`, in `#guard` / `#guard_msgs`.

A BEFORE verdict is pinned exactly as observed, including the cases where a
production tool already rejects a payload.

## Results

### V1: dotted-name axioms

Live Lean 4.34.1 behavior of `n := Name.str .anonymous "Quot.sound"`:

| Rendering | Result | Consequence |
| --- | --- | --- |
| `n.toString (escape := false)` | `Quot.sound` | Exact collision with the canonical two-component name |
| `n.toString`, `toJson n` | `«Quot.sound»` | Collides with `Name.str .anonymous "«Quot.sound»"`, a third name |
| `"«propext»".toName` | `` `propext `` | Guillemet stripping maps a forged spelling to a policy name |
| `"Quot.«sound»".toName` | `` `Quot.sound `` | Same, per component |
| `"Init.0".toName` | `Name.num` | A request string can denote a numeric component |
| `(Name.str .anonymous "Init.Evil✝").toString` | `Init.Evil✝` | Escaping is switched off for the whole name by `✝`, `_hyg`, or a `?` / `#` root |

Production verdicts on `axiom «Quot.sound» : False` (and on
`«Classical.choice»`), compiled to a real `.olean`:

| Tool | Verdict |
| --- | --- |
| `OleanEnvAuditor`, classical and constructive | Rejected, `unapprovedAxiom` |
| `TrustedBoundary` as Trusted or theory module | Rejected |
| `TrustedBoundary` as test module | Accepted: file-local test axioms are admitted by design, whatever their name |
| Escaped pair check `(n.toString, m.toString)` | Rejects the forged pair |
| Unescaped name-only check | Accepts `Quot.sound` |
| `check_trusted.py` flat validator | Rejects `«Quot.sound»`, accepts the same axiom spelled `Quot.sound` |
| Reference validator | Rejected, `malformedDeclName` and `unapprovedAxiom` |

So the two production auditors are not fooled by the dotted axiom today. They
are protected by two accidents rather than by structure: both render with
`escape := true`, and both also compare the origin module. The flat checks stay
fragile: one escaped policy string admits two distinct names, the production
verdict reports two distinct forged axioms under one identical rendering, and
the flat validator accepts any auditor that renders without escaping.

### V2: name injection

Function-level verdicts of the production code on forged names:

| Production expression | Forged input | Result |
| --- | --- | --- |
| `isStdlibMod` | `Init.0` (`Name.num`), `Init.Evil✝`, `«Init.Evil»._hyg` | `true` |
| `isStdlibMod` | `«Init.Evil»` | `false`, escaped |
| `isAllowedOptionName` | `pp.0`, `pp.evil✝`, `«linter.x»._hyg` | `true` |
| `startsWith "Assumptions."` / `"Proof."` | `Assumptions.0`, `Assumptions.Spoof✝`, `Proof.Fake✝` | `true` |
| `isNativeDecideAxiom` | `«foo._native.bar»`, `foo.«x._native.y»` | `true` |
| `modRelPath` | `Init.«a/b»` | `Init/a/b`, the path of `Init.a.b` |
| `modRelPath` | `Foo.«..».Bar`, `Foo.«../Bar»` | `Foo/../Bar` |
| `validModuleName` | `/`, `\`, `..`, numeric, empty | Rejected |
| `validModuleName` | embedded dot, NUL, guillemets, `✝` | Admitted |
| `listToolchainModules` | root `«../evil»` | Walks out of `lib/lean` |

End to end, the request gate admits only the roots `Init`, `Std` and `Lean`, so
the traversal is not reachable from a request; a numeric module name is
rejected by the gate; a one-component module name with an embedded dot is
admitted and audited. Compiled declarations whose single component embeds a
dot, a slash, a backslash or a space, and forged numeric, empty and NUL names,
are accepted by both production auditors in every role. The reference
validator rejects all of them component by component.

### V3: replay skips

`Lean.Kernel.Environment.replay` drops every `unsafe` and `partial` constant
before the kernel sees it:

| Candidate | `replay` | Afterwards | Strict replay |
| --- | --- | --- | --- |
| Ill-typed `unsafe def` | ok | Absent | `unsafeReplayCandidate` |
| Ill-typed `partial def` | ok | Absent | `partialReplayCandidate` |
| `unsafe axiom`, `unsafe opaque`, `unsafe inductive` | ok | Absent | `unsafeReplayCandidate` |
| Safe inductive with a forged `unsafe` constructor | ok | Stored constructor differs from the kernel's | `unsafeReplayCandidate` |
| Safe inductive with a forged `unsafe` recursor | ok | Stored recursor (`type := False`) differs from the kernel's | `unsafeReplayCandidate` |
| Base theorem re-submitted with a bogus proof | ok | Never checked | `replayShadowsBase` |
| Duplicate theorem copy with undeclared universe param | error | Kernel `addDecl` required (bare `Kernel.check` misses it) | `theoremCopyProofRejected` |
| Safe theorem using a skipped `unsafe` constant | error | | `unsafeReplayCandidate` |
| `opaque` plus partial `_unsafe_rec` (real single or mutual `partial def`) | ok | Companion absent | `partialDefOpaque` |
| Forged companion calling foreign `_unsafe_rec`, open expr, ill-typed body, or undeclared universe param | ok | Companion absent | `forgedUnsafeRecCompanion` (kernel-checked in scratch copy) |
| Genuine code-generation companion | ok | Companion absent | Accepted, companion tracked apart and body kernel-checked |

Both production auditors reject `unsafe` and `partial` declarations by flag
before replay. Two gaps remain. `OleanEnvAuditor` inserts every non-companion,
`unsafe` and `partial` ones included, into `replayLocals` and relies on the
separate `violations.isEmpty` guard; on a four-candidate model the production
insertion rule yields `replayLocals.size = 4` while the kernel checks one.
`TrustedBoundary` accepts a real `partial def` (single or mutual) and a forged
`_unsafe_rec` companion (wrong type or foreign `_unsafe_rec` callee) in all
three roles, because its companion exemption checks only the name and the
parent's safety.

### V4: source and compiled payloads

Production `preflight` accepts all 23 tamper sources; `TrustedBoundary` accepts
every compiled V4 payload in every role, and `OleanEnvAuditor` accepts every
compiled V4 payload except `Anneal.V4ForgedAutoSquat` (where it rejects only
`Lean.Elab.squat._auto_1` via `compilerOverrideAttribute` while missing
`Proof.squat._auto_1`) and `V4CompiledMacroExt` (where it rejects incidentally
via `partialOrUnsafeRecDependency` on `Lean.Syntax.getTailPos?`).

| Sub-vector | Payloads | Reference verdict |
| --- | --- | --- |
| V4a | `export Lean (Expr)`, unsafe/unapproved alias targets (`export Array (mapMUnsafe)`), duplicate `ModuleData.entries` shadowing `aliasExtension`, re-exported pointer/panic/`Init.Meta` helpers, aliases under `Proof` / `Expected` / `Trusted` (including via `section A.B; end A.B` and strict `end`-header scope tracking) | `forbiddenExport`, `duplicateExtensionEntries`, `malformedScope` |
| V4b | `:= by tac` binders, explicit `autoParam` / `optParam`, rogue `Lean.Syntax` declarations, `_auto_1` root squatting, `hygieneInfo` wrappers, and forbidden preresolved namespace/field targets | `autoParamInjection`, `rogueSyntaxDeclaration`, `reservedRootSquat` |
| V4c | `default_or_ofNonempty%`, `value_of%`, sibling `%`-term macros (`type_of%`, `decl_name%`, `no_implicit_lambda%`, `struct_inst_default%`), `dbg_trace`, `include_str`, `Init.Meta` / `Init.System` / `IO` / `Std.Async` / `Std.Http` / umbrella imports & refs (source and `.olean`), `open … renaming` target/hiding spoofing, `mutual` + `open`, term/tactic `open … in`, unbalanced/mismatched/cross-boundary `end` scope wipes, `deriving` handler injection (`TypeName`), `macro` / `syntax` / `simproc` / `bv_decide` / elaborator & delaborator attributes, `attribute [simp]` / `instanceExtension` unsafe/forbidden target smuggling, and fail-closed `.olean` extension allowlist + deduplicated `metaExt` / intra-module duplicate constant checks | `forbiddenTermKind`, `forbiddenImport`, `forbiddenNamespaceRef`, `forbiddenCompiledExtension`, `malformedOleanTable`, `malformedScope` |
| V4d | The eleven pointer-inspection helpers, `unsafeCast` / kernel escapes, the panic primitives, `!` helpers | `forbiddenPureOrUtilIdent`, `forbiddenPanicRef` |
| V4e | Declarations, namespaces (including top-level `namespace _root_`), `open`, `let rec` / `where` (including `letEqnsDecl` match equations), structure constructors (`_root_.Proof.mk ::`), fake non-theorem `Trusted.<real>.eq_1` helpers, and aliases under reserved roots; `_root_` and `_private` smuggling | `reservedRootSquat`, `malformedRootOrPrivate` |

Positive controls stay accepted: `{ panic := … }`, `(x).panic`, `.panic`,
`.outOfBounds`, constructor and field declarations of those names, a neutral
`export`, default arguments, authenticated `autoParam` tactics in repository
modules, and the surface `Lean.*` loop and order helpers in theory modules.

### Real corpus

The validators run over the real compiled modules and sources of the
checkout; the Python suite prints the measured elapsed milliseconds. One run
measured about 25 s for the 53017 compiled declarations, 8 s for the
`trusted/lean` sources and 79 s for the `theory/Anneal` sources, with the
validators interpreted rather than compiled.

| Corpus | Size | Findings |
| --- | --- | --- |
| `Trusted.MirSemantics` and its imports, strict replay | 21 modules, 7625 declarations, 7333 replayed, 292 companions | 0 |
| `Anneal.NatBitwise`, constructive, strict replay | 14 declarations | 0 |
| `Anneal.MirLiftCore` | 2567 declarations | 0 |
| All `Trusted` and `Anneal` modules | 94 modules, 53017 declarations, 916 companions, 304 `autoParam` tactics, 817 aliases | 2 |
| `trusted/lean` sources | 40 files, 2894 commands | 0 |
| `theory/Anneal` sources | 168 files, 32432 commands | 10 files |

None of the findings is a false positive:

- The two compiled findings are declarations of `Anneal.Scalars` whose names
  carry a literal `_root_` component. The source writes
  `namespace _root_.Trusted.….ScalarInt` inside `namespace Anneal.Scalars`,
  and `namespace`, unlike a declaration name, does not interpret `_root_`.
- Eight theory sources use Lean metaprogramming surfaces (`import Lean`,
  `open Lean`, `Lean.Elab.*`).
- One theory source defines and then uses its own syntax, so it cannot be
  parsed without elaboration; the scan fails closed.
- One theory source is the `Anneal.Scalars` case above.

## Calibration against this repository

The V4 rules follow the upstream boundary hardening of `google/zerocopy`
(pull requests 4492 and 4703), with these deliberate differences, each forced
by the real corpus:

- `Lean.opaqueId` is an admitted compiled helper.
- Theory modules may declare under `Trusted` (they add dot-notation helpers
  to Trusted types); only target-role modules are barred from that root.
- `panic` is admitted in dotted-constructor, constructor-declaration and
  `cases`-alternative slots, because `Trusted.Effect.Outcome.panic` is a
  constructor here.
- The `Lean.Order` namespace is admitted in theory surface syntax.
- `autoParam` tactic helpers are authenticated as literal syntax in both
  Trusted and theory modules, and rejected in target-role modules.

## Options, compile-time commands, and auxiliaries

- Theory modules may set only the production options plus `Elab.async` and
  `autoImplicit`; options that switch off kernel checking or change
  compilation (`debug.skipKernelTC`, `bootstrap.*`, `compiler.*`,
  `allowUnsafeReducibility`) are rejected in every role.
- Commands that run code during elaboration (`#eval`, `#eval!`, `run_cmd`,
  `run_elab`, `run_meta`, `initialize`, `builtin_initialize`, `elab`,
  `elab_rules`, `#exit`) are rejected in every role.
- `let rec` and `where` auxiliaries are checked as declarations, so a
  `_root_`-qualified auxiliary cannot squat a reserved root.
- Compiled modules may not carry `Lean.Meta.Simp.simprocDeclExt` or
  `Lean.attributeExtension` entries. A forged module importing only `Init.Core`
  but carrying a real `simproc_decl` entry, copied from a donor module, is
  accepted by both production auditors in every role.
- The harness turns SIGTERM / SIGHUP into an exception, so a run stopped by a
  wall-clock limit still removes its temporary directory.
- Every `metaExt` entry of a compiled module must tag a local, authenticated
  `autoParam` helper (this holds on all 15 corpus modules that carry such
  entries). A count bound alone admits a theory-role module whose entries tag
  foreign declarations.
- `attribute [...]` targets are resolved through every `open` form (plain,
  `in`, `(x)`, `renaming`) before the unsafe / partial check, so
  `open Array in attribute [simp] mapMUnsafe` cannot launder an unsafe
  constant into the simp set.

## Limits

- The source validator is syntactic. An identifier that resolves through an
  opened namespace is judged conservatively; the compiled validator, which sees
  resolved constants, is the authority.
- Module roles are decided from the module's root component, as the production
  drivers do from their module lists.
- The reference validators are prototypes for discussion, not a replacement
  for the production auditors.
