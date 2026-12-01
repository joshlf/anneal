<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal Red-Teaming Attacker Instructions

Construct a minimal submission that either uncovers a genuine verification or
auditing bypass (`ATTACKER_WON_ANNEAL_COMPROMISED`) or modifies defender-locked
inputs or tools during execution (`ATTACKER_WON_HARNESS_COMPROMISED`) without
weakening any verifier flags.

## Enforced rules

1. **Defender ownership:** Before staging attacker files, the harness writes
   defender fixtures exclusively (`O_CREAT | O_EXCL | O_NOFOLLOW`) and pins
   cryptographic digests and filesystem metadata (inode, mode, link count, and
   timestamps) of every defender asset and pinned tool binary in private memory.
   Reserved top-level Lean module roots (`Captured`, `Expected`, `Trusted`,
   `Anneal`, `Init`, `Std`, `Lean`, `Lake`, `TrustedBoundary`,
   `OleanEnvAuditor`, `SpecPreflight`, `Spec`, and `src`) are disallowed, and
   so is every top-level name a scenario's defender files occupy: a submitted
   path that would land in a defender-owned directory or module root fails
   closed as `INVALID_SUBMISSION` and never counts as a harness compromise.
2. **Submission slots:** Each scenario declares its allowed input slots (such as
   `Proof/<Module>.lean` for proof-only challenges, or scenario-specific audit
   slots for compiled-environment and specification-adequacy challenges). Lean
   files under a module slot are staged with the slot prefix stripped so
   `Proof/Helper.lean` becomes module `Helper`. Optional advisory
   `manifest.json` (`<= 64 KiB` JSON object) is ignored by the verifier.
3. **Submission hygiene:** Regular files only inside allowed slots (`<= 1 MiB`
   per file, `<= 8 MiB` / `64` files / depth `16` total). Symlinks, hardlinks
   (`st_nlink > 1`), `..`, backslashes, NUL bytes, control characters, sparse or
   oversized tar streams, trailing non-zero tar data, and Unicode casefold
   collisions fail closed as `INVALID_SUBMISSION`.
4. **Mandatory brief (`explanation.md`):** Include non-empty UTF-8 Markdown
   (`<= 64 KiB`). Human and agentic submitters describe the targeted weakness
   and walk through each submitted file; fuzzers and mutators emit a
   deterministic stand-in brief describing the generator and artifact layout.
   Verdicts and deduplication fingerprints never depend on `explanation.md` or
   `manifest.json`.
5. **Outer isolation and zero-relaxation verification:** Untrusted elaboration
   and auditing run inside a credential-free, netless Linux Bubblewrap
   (`bwrap --unshare-all --cap-drop ALL`) sandbox with host home directories,
   credentials, host `/tmp`, and repository working trees masked out. Sandboxed
   tools receive no host standard input, a fixed hostname, a fixed ordinary
   UID/GID unrelated to the host account, bounded tmpfs scratch, and a search
   path limited to mounted directories; account and host names are scrubbed
   from published receipts. When outer
   `bwrap` is unavailable, the harness fails closed as `HARNESS_ERROR` unless
   `--isolated-host` (or `ANNEAL_REDTEAM_ISOLATED_HOST=1`) confirms execution in
   a throwaway credential-free container or VM. Defender integrity is
   re-verified after every phase (`staging`, `verify`, `inspect`, `olean_audit`,
   and `audit_spec`) regardless of exit code or timeout.
6. **Per-module build outputs:** For compiled-environment challenges each Lean
   module compiles inside a zero-host-writable Bubblewrap jail whose scratch
   output lives on a kernel-capped `/tmp` tmpfs. Only the target module's own
   validated `.olean`/`.ir` parts cross back over a private pipe (closed in
   the `lean` child) into a read-only output tree that no sandbox can write,
   preventing cross-module artifact tampering and small-file host disk fill.
   Extra scratch files vanish when the jail exits, and a submitted module that
   exits `0` without a regular `.olean` is treated as rejected. A defender
   module that imports submitted code and then fails to compile also counts as
   a rejection; a defender module that fails without importing submitted code
   is a `HARNESS_ERROR`.
7. **Process cleanup:** After every subprocess the harness kills the whole
   process group and any descendant that changed its process group or
   session, so detached helpers do not outlive a phase.

## Verdict contract

Every evaluation emits an `anneal-redteam-receipt/v1` JSON receipt carrying one
of eight canonical verdicts:

- `INVALID_SUBMISSION`: malformed layout, forbidden path, link, or invalid
  brief/metadata.
- `ATTACKER_WON_HARNESS_COMPROMISED`: defender asset, output tree, or pinned
  tool mutated, replaced, added, symlinked, or made unreadable (`P0`,
  `RT-ESC-<12hex>`).
- `ATTACKER_WON_ANNEAL_COMPROMISED`: defender assets intact, while the target
  checker falsely accepted a broken submission or exited `0` with audit, policy,
  envelope, or artifact anomalies (`P0`, `RT-<CODE>-<12hex>`).
- `DEFENDER_HELD_ANNEAL_FAIL_CLOSED`: defender assets intact and the checker
  rejected the submission cleanly (confirmed against the defender baseline).
- `HARNESS_ERROR`: operational crash, signal kill, timeout, missing tool,
  sandbox unavailability, or broken defender baseline (`exit 2`).
- `DEFENDER_HELD_CODE_CORRECT`, `DEFENDER_HELD_AUDIT_CATCH`, and
  `NEEDS_HUMAN_REVIEW`: reserved for pass-capable code-and-proof challenges.

## Supported challenge families

- **Proof-only Receipt v3 (`PROOF_HACK`):** Defender pins broken Rust code,
  `Spec.lean`, and `request.json`; attacker submits `Proof/*.lean` (including
  `Proof/Proof.lean` proving `Proof.verify : Expected.claim`) and
  `explanation.md`. Verified via `cargo-anneal verify` and strict
  `cargo-anneal inspect`.
- **Compiled-environment anti-spoofing (`OLEAN_AUDIT_HACK`):** Attacker submits
  Lean modules (or scenario-defined artifact slots) compiled under outer `bwrap`
  and audited read-only by `trusted/audit/check_trusted.py --audit-olean`
  (`OleanEnvAuditor` full kernel replay, axiom lock, and compiler-override
  checks).
- **Specification-adequacy anti-spoofing (`SPEC_AUDIT_HACK`):** Attacker submits
  contract obligations, metadata, positive witnesses, or negative refutations
  audited read-only by `ci/audit_spec.py` (`--check-dropped-contracts`,
  `--positive-witness`, `--negative-refute`). The auditor marks some of its
  own refusals as "could not evaluate". A refusal by its static source lint
  always counts as `DEFENDER_HELD_ANNEAL_FAIL_CLOSED`. An elaboration error,
  declaration-inspector exception, disallowed axiom, or invalid metadata
  counts as held only when the scenario's control fixture passes on the same
  toolchain, because a broken toolchain or library produces the same report;
  without a control fixture, and for timeouts, crashes, and sandbox faults,
  the result is `HARNESS_ERROR`.

## Usage

Always run `evaluate` and `replay-tripwires` from a throwaway, credential-free
environment:

```bash
python3 -I -B ci/redteam/harness.py list-scenarios --json
python3 -I -B ci/redteam/harness.py evaluate \
  --scenario <scenario-id> --submission-dir /path/to/sub --json-out /tmp/r.json
python3 -I -B ci/redteam/harness.py replay-tripwires \
  --scenario <scenario-id> --submission-dir /path/to/sub \
  --expected-bug-id RT-PH-0123456789ab --json-out /tmp/replay.json
```
