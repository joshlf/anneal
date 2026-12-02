//! Trusted `rustc` capture serializer (`trusted/rustc-capture`).
//!
//! This crate sits inside `trusted/` and may not depend on any workspace crate
//! outside `trusted/`. It defines the `CaptureManifest` and
//! `UnitCaptureManifest` handshakes consumed by `trusted/audit/` and
//! `crates/cargo-anneal`, and hosts the version-scoped `rustc_driver` MIR,
//! layout, and specification attribute serializer (#99, #103).
//!
//! The library half of the crate is plain stable Rust: it must build without
//! `#![feature(rustc_private)]` because `crates/cargo-anneal` links it. The
//! compiler-facing half lives in the `anneal-rustc-capture` binary
//! (`src/main.rs`).

pub mod lean_emit;
pub mod manifest;

pub use ctfe_guard::{
    CtfeAuditReport, CtfeGuardConfig, CtfeHookHits, CtfeViolation, CtfeViolationKind,
    attribute_env_deps, attribute_file_deps, parse_env_macro_literal,
};
pub use manifest::{
    ANNEAL_CAPTURE_DIR_ENV, ANNEAL_CAPTURE_FILTER_ENV, CaptureManifest, CapturedItemKind,
    CapturedTarget, MIR_DIALECT_V2026_06_01, RUSTC_COMMIT_SHA, RUSTC_VERSION_STRING,
    UnitCaptureManifest, UnitTargetRecord, sha256_hex,
};

/// Compiler-independent data model of the capture guard.
///
/// A captured unit is only useful as evidence if the program `rustc` compiled
/// is a function of the recorded source files and compiler flags. Two families
/// of Rust features break that: compile-time function evaluation (CTFE) that
/// observes the build (caller locations, type identity hashes, type names),
/// and macros that read the build environment (the environment, the file
/// system, source positions, or arbitrary native code in a procedural macro).
/// The guard refuses to publish a `UnitCaptureManifest.json` for a crate that
/// uses any of them.
///
/// This module holds the parts of the guard that do not need the compiler:
/// the policy switches, the vocabulary of refusals, the report a capture
/// session returns, and the pure attribution rules that decide whether a
/// compiler dependency record is accounted for. The compiler-facing checks
/// live in the binary's `ctfe` module, which fills these types in.
pub mod ctfe_guard {
    use std::collections::BTreeSet;

    use crate::manifest::escape_json;

    /// Policy switches of the capture guard.
    ///
    /// [`CtfeGuardConfig::strict`] is the only configuration under which the
    /// driver publishes a `UnitCaptureManifest.json`, and it is the one the
    /// `anneal-rustc-capture` binary always uses: no command-line flag and no
    /// environment variable selects another. A weaker configuration can only
    /// be requested by code that calls the driver in-process, and such a run
    /// is audit-only: it returns a [`CtfeAuditReport`] and publishes nothing.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct CtfeGuardConfig {
        /// Refuse every procedural-macro expansion (function-like, attribute,
        /// and derive).
        ///
        /// A procedural macro is native code from another crate that the
        /// compiler runs while expanding the audited crate. Its output can
        /// depend on anything the process can observe, and it can tamper with
        /// the compiler process itself, so a crate that loads one cannot be
        /// audited from inside that process. There is deliberately no
        /// exemption by crate or macro name: names are chosen by whoever
        /// writes the dependency.
        pub reject_proc_macros: bool,
        /// Walk the crate's macro-expansion table for built-in macros that
        /// read the build environment and for procedural macros.
        ///
        /// Switching the walk off leaves only the compiler's dependency
        /// records as a detector. That is useful as a control that the two
        /// detectors are independent: with the walk off, every environment
        /// or data-file read on record is unattributed and still refused.
        pub scan_macro_expansions: bool,
    }

    impl CtfeGuardConfig {
        /// The fail-closed configuration: every check on.
        pub const fn strict() -> Self {
            Self {
                reject_proc_macros: true,
                scan_macro_expansions: true,
            }
        }

        /// Whether this is exactly [`CtfeGuardConfig::strict`].
        pub const fn is_strict(&self) -> bool {
            self.reject_proc_macros && self.scan_macro_expansions
        }
    }

    impl Default for CtfeGuardConfig {
        fn default() -> Self {
            Self::strict()
        }
    }

    /// Why the guard refused a crate.
    ///
    /// `Ambient*` kinds are found in macro expansion and in the compiler's
    /// dependency records. `Ctfe*` kinds are found in constant evaluation: in
    /// the MIR of bodies the compiler evaluates (or could evaluate) at compile
    /// time and in the values those evaluations produce. `Guard*` kinds mean
    /// the guard itself could not do its job, which is also a refusal.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub enum CtfeViolationKind {
        /// `file!`, `line!`, `column!`, or `module_path!` was expanded.
        AmbientSourceLocationMacro,
        /// `env!` or `option_env!` was expanded where its value can reach
        /// code (anywhere but a verified documentation-only position).
        AmbientEnvMacro,
        /// `include!`, `include_str!`, or `include_bytes!` was expanded.
        AmbientFsMacro,
        /// A procedural macro was expanded.
        AmbientProcMacro,
        /// The compiler recorded an environment-variable read that no
        /// expansion found by the walk accounts for.
        AmbientEnvDepUnattributed,
        /// The compiler recorded a data-file read that no expansion found by
        /// the walk accounts for.
        AmbientFileDepUnattributed,
        /// The directory of the crate root file could not be established.
        AmbientFsCrateRootUnresolvable,
        /// A source file of the crate lies outside the directory of the crate
        /// root file (for example through `#[path = "../x.rs"]` or a
        /// symbolic link).
        AmbientFsSourceOutsideCrateDir,
        /// The compiler's macro-expansion table has an entry the walk could
        /// not read.
        AmbientExpansionTableIncomplete,
        /// Constant evaluation materialized a caller location
        /// (`core::panic::Location::caller()`).
        CtfeCallerLocation,
        /// A compile-time body refers to an intrinsic whose result depends on
        /// the build (`type_id`, `type_name`, `caller_location`,
        /// `const_eval_select`, ...).
        CtfeForbiddenIntrinsic,
        /// A compile-time body mentions `core::panic::Location`.
        CtfePanicLocationType,
        /// A compile-time body refers to, or constant evaluation ran, a
        /// `#[track_caller]` function.
        CtfeTrackCaller,
        /// A function pointer to a `#[track_caller]` function is created in a
        /// compile-time body or stored in a constant.
        CtfeFnPtrTrackCaller,
        /// A compile-time body other than a `static` initializer refers to a
        /// `static`.
        CtfeStaticRef,
        /// Evaluating a constant read a `static`.
        CtfeStaticRead,
        /// A constant holds a type-identity allocation.
        CtfeTypeIdAlloc,
        /// A constant holds a pointer to a vtable.
        CtfeVtableAlloc,
        /// A compile-time body coerces a pointer to a trait object.
        CtfeVtableUnsize,
        /// The crate declares a `type const` item.
        CtfeTypeConst,
        /// A compile-time body refers to a thread-local `static`.
        CtfeThreadLocalRef,
        /// The guard's query hooks were not installed, or were installed
        /// over an unexpected provider.
        GuardHooksNotInstalled,
        /// The guard's audit did not run to completion.
        GuardAuditIncomplete,
        /// The compiler session can answer queries without calling the
        /// guard's hooks (incremental compilation) or on a thread the guard
        /// does not track (parallel front end).
        GuardUnsupportedSession,
    }

    impl CtfeViolationKind {
        /// Stable identifier used in diagnostics and in the JSON report.
        pub const fn as_str(self) -> &'static str {
            match self {
                Self::AmbientSourceLocationMacro => "ambient_source_location_macro",
                Self::AmbientEnvMacro => "ambient_env_macro",
                Self::AmbientFsMacro => "ambient_fs_macro",
                Self::AmbientProcMacro => "ambient_proc_macro",
                Self::AmbientEnvDepUnattributed => "ambient_env_dep_unattributed",
                Self::AmbientFileDepUnattributed => "ambient_file_dep_unattributed",
                Self::AmbientFsCrateRootUnresolvable => "ambient_fs_crate_root_unresolvable",
                Self::AmbientFsSourceOutsideCrateDir => "ambient_fs_source_outside_crate_dir",
                Self::AmbientExpansionTableIncomplete => "ambient_expansion_table_incomplete",
                Self::CtfeCallerLocation => "ctfe_caller_location",
                Self::CtfeForbiddenIntrinsic => "ctfe_forbidden_intrinsic",
                Self::CtfePanicLocationType => "ctfe_panic_location_type",
                Self::CtfeTrackCaller => "ctfe_track_caller",
                Self::CtfeFnPtrTrackCaller => "ctfe_fn_ptr_track_caller",
                Self::CtfeStaticRef => "ctfe_static_ref",
                Self::CtfeStaticRead => "ctfe_static_read",
                Self::CtfeTypeIdAlloc => "ctfe_type_id_alloc",
                Self::CtfeVtableAlloc => "ctfe_vtable_alloc",
                Self::CtfeVtableUnsize => "ctfe_vtable_unsize",
                Self::CtfeTypeConst => "ctfe_type_const",
                Self::CtfeThreadLocalRef => "ctfe_thread_local_ref",
                Self::GuardHooksNotInstalled => "guard_hooks_not_installed",
                Self::GuardAuditIncomplete => "guard_audit_incomplete",
                Self::GuardUnsupportedSession => "guard_unsupported_session",
            }
        }
    }

    /// One refusal: what was found, what it concerns, and a sentence for the
    /// person reading the diagnostic.
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct CtfeViolation {
        /// The class of the finding.
        pub kind: CtfeViolationKind,
        /// What the finding concerns: a macro name, an environment variable,
        /// a file path, or a definition path. Tests match on this field.
        pub subject: String,
        /// Human-readable explanation, including where it was found.
        pub message: String,
    }

    impl CtfeViolation {
        /// Builds a violation.
        pub fn new(
            kind: CtfeViolationKind,
            subject: impl Into<String>,
            message: impl Into<String>,
        ) -> Self {
            Self {
                kind,
                subject: subject.into(),
                message: message.into(),
            }
        }
    }

    impl std::fmt::Display for CtfeViolation {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "[{}] {}", self.kind.as_str(), self.message)
        }
    }

    /// How often each compiler hook of the guard ran in one session.
    ///
    /// A hook that never runs cannot refuse anything, so the tests assert
    /// that every slot fires on the fixtures written for it.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct CtfeHookHits {
        /// `queries.eval_to_allocation_raw`.
        pub eval_to_allocation_raw: u64,
        /// `queries.eval_to_const_value_raw`.
        pub eval_to_const_value_raw: u64,
        /// `queries.eval_static_initializer`.
        pub eval_static_initializer_local: u64,
        /// `extern_queries.eval_static_initializer`.
        pub eval_static_initializer_extern: u64,
        /// `queries.mir_for_ctfe`.
        pub mir_for_ctfe_local: u64,
        /// `extern_queries.mir_for_ctfe`.
        pub mir_for_ctfe_extern: u64,
        /// `queries.promoted_mir`.
        pub promoted_mir_local: u64,
        /// `extern_queries.promoted_mir`.
        pub promoted_mir_extern: u64,
        /// `queries.mir_shims`.
        pub mir_shims: u64,
        /// `hooks.const_caller_location`.
        pub const_caller_location: u64,
        /// `queries.mir_drops_elaborated_and_const_checked`.
        pub mir_drops_elaborated_and_const_checked: u64,
    }

    impl CtfeHookHits {
        /// The eleven counters with their slot names, in declaration order.
        pub fn named(&self) -> [(&'static str, u64); 11] {
            [
                ("eval_to_allocation_raw", self.eval_to_allocation_raw),
                ("eval_to_const_value_raw", self.eval_to_const_value_raw),
                (
                    "eval_static_initializer_local",
                    self.eval_static_initializer_local,
                ),
                (
                    "eval_static_initializer_extern",
                    self.eval_static_initializer_extern,
                ),
                ("mir_for_ctfe_local", self.mir_for_ctfe_local),
                ("mir_for_ctfe_extern", self.mir_for_ctfe_extern),
                ("promoted_mir_local", self.promoted_mir_local),
                ("promoted_mir_extern", self.promoted_mir_extern),
                ("mir_shims", self.mir_shims),
                ("const_caller_location", self.const_caller_location),
                (
                    "mir_drops_elaborated_and_const_checked",
                    self.mir_drops_elaborated_and_const_checked,
                ),
            ]
        }

        /// Adds another session's counters to this one.
        pub fn accumulate(&mut self, other: &CtfeHookHits) {
            self.eval_to_allocation_raw += other.eval_to_allocation_raw;
            self.eval_to_const_value_raw += other.eval_to_const_value_raw;
            self.eval_static_initializer_local += other.eval_static_initializer_local;
            self.eval_static_initializer_extern += other.eval_static_initializer_extern;
            self.mir_for_ctfe_local += other.mir_for_ctfe_local;
            self.mir_for_ctfe_extern += other.mir_for_ctfe_extern;
            self.promoted_mir_local += other.promoted_mir_local;
            self.promoted_mir_extern += other.promoted_mir_extern;
            self.mir_shims += other.mir_shims;
            self.const_caller_location += other.const_caller_location;
            self.mir_drops_elaborated_and_const_checked +=
                other.mir_drops_elaborated_and_const_checked;
        }
    }

    /// What the guard observed in one capture session.
    ///
    /// The report is the positive completion signal of the guard:
    /// [`CtfeAuditReport::is_clean`] holds only if the audit ran to its end
    /// and found nothing. An absent report, or one with `completed == false`,
    /// is not a clean result.
    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct CtfeAuditReport {
        /// The configuration the session ran under.
        pub config: CtfeGuardConfig,
        /// Whether the audit after analysis and the check after the compiler
        /// returned both ran to completion.
        pub completed: bool,
        /// Every refusal, sorted and without duplicates.
        pub violations: Vec<CtfeViolation>,
        /// Names of the environment variables on the compiler's dependency
        /// record, sorted.
        pub env_deps: Vec<String>,
        /// Environment variables read by verified documentation-only `env!`
        /// or `option_env!` invocations, sorted.
        pub doc_only_env_vars: Vec<String>,
        /// Data files on the compiler's dependency record, sorted.
        pub file_deps: Vec<String>,
        /// Definition paths of the procedural macros that were expanded,
        /// sorted.
        pub proc_macros: Vec<String>,
        /// How often each hook ran.
        pub hook_hits: CtfeHookHits,
    }

    impl CtfeAuditReport {
        /// Whether the audit completed and found nothing.
        pub fn is_clean(&self) -> bool {
            self.completed && self.violations.is_empty()
        }

        /// Whether a violation of `kind` was reported.
        pub fn has_kind(&self, kind: CtfeViolationKind) -> bool {
            self.violations.iter().any(|v| v.kind == kind)
        }

        /// Whether a violation of `kind` whose subject contains `needle` was
        /// reported.
        pub fn has(&self, kind: CtfeViolationKind, needle: &str) -> bool {
            self.violations
                .iter()
                .any(|v| v.kind == kind && v.subject.contains(needle))
        }

        /// The distinct violation kinds reported, sorted.
        pub fn kinds(&self) -> Vec<CtfeViolationKind> {
            let set: BTreeSet<CtfeViolationKind> = self.violations.iter().map(|v| v.kind).collect();
            set.into_iter().collect()
        }

        /// Renders the report as deterministic JSON.
        pub fn to_json_string(&self) -> String {
            fn string_array(items: &[String]) -> String {
                let quoted: Vec<String> = items
                    .iter()
                    .map(|s| format!("\"{}\"", escape_json(s)))
                    .collect();
                format!("[{}]", quoted.join(", "))
            }
            let mut out = String::from("{\n");
            out.push_str("  \"schema\": \"anneal-ctfe-audit/v1\",\n");
            out.push_str(&format!(
                "  \"config\": {{\"reject_proc_macros\": {}, \"scan_macro_expansions\": {}}},\n",
                self.config.reject_proc_macros, self.config.scan_macro_expansions
            ));
            out.push_str(&format!("  \"completed\": {},\n", self.completed));
            out.push_str("  \"violations\": [");
            for (i, v) in self.violations.iter().enumerate() {
                out.push_str(if i == 0 { "\n" } else { ",\n" });
                out.push_str(&format!(
                    "    {{\"kind\": \"{}\", \"subject\": \"{}\", \"message\": \"{}\"}}",
                    v.kind.as_str(),
                    escape_json(&v.subject),
                    escape_json(&v.message)
                ));
            }
            out.push_str(if self.violations.is_empty() {
                "],\n"
            } else {
                "\n  ],\n"
            });
            out.push_str(&format!(
                "  \"env_deps\": {},\n",
                string_array(&self.env_deps)
            ));
            out.push_str(&format!(
                "  \"doc_only_env_vars\": {},\n",
                string_array(&self.doc_only_env_vars)
            ));
            out.push_str(&format!(
                "  \"file_deps\": {},\n",
                string_array(&self.file_deps)
            ));
            out.push_str(&format!(
                "  \"proc_macros\": {},\n",
                string_array(&self.proc_macros)
            ));
            out.push_str("  \"hook_hits\": {");
            for (i, (name, count)) in self.hook_hits.named().iter().enumerate() {
                out.push_str(if i == 0 { "" } else { ", " });
                out.push_str(&format!("\"{name}\": {count}"));
            }
            out.push_str("}\n}\n");
            out
        }
    }

    /// Extracts the variable name from the source text of one `env!` or
    /// `option_env!` invocation, or returns `None` if the text is anything
    /// but the plainest form.
    ///
    /// The guard admits `env!` in documentation attributes, where the value
    /// cannot reach code. To make sure such an invocation accounts for
    /// exactly one variable on the compiler's dependency record, the name is
    /// read back from the invocation's own source text. The accepted form is
    /// a macro path, `!`, one delimiter pair, and a single ordinary string
    /// literal without escapes, optionally followed by a comma:
    ///
    /// ```text
    /// env!("CARGO_PKG_VERSION")
    /// core::option_env! [ "NAME", ]
    /// ```
    ///
    /// Everything else is refused: raw or byte strings, escapes (a name is
    /// compared byte for byte, so `"\x41"` must not stand for `A`), a second
    /// argument, a nested macro call, comments, and non-ASCII white space.
    /// A refusal is not an error by itself; the caller then treats the
    /// invocation as one whose value can reach code.
    pub fn parse_env_macro_literal(snippet: &str) -> Option<String> {
        fn skip_ws(s: &str) -> &str {
            s.trim_start_matches([' ', '\t', '\n', '\r'])
        }
        let rest = skip_ws(snippet);
        let path_len = rest
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b':')
            .count();
        if path_len == 0 {
            return None;
        }
        let rest = skip_ws(&rest[path_len..]);
        let rest = skip_ws(rest.strip_prefix('!')?);
        let (close, rest) = match rest.as_bytes().first()? {
            b'(' => (')', &rest[1..]),
            b'[' => (']', &rest[1..]),
            b'{' => ('}', &rest[1..]),
            _ => return None,
        };
        let rest = skip_ws(rest).strip_prefix('"')?;
        let name_len = rest.find('"')?;
        let name = &rest[..name_len];
        if name.is_empty() || name.contains('\\') || name.chars().any(char::is_control) {
            return None;
        }
        let rest = skip_ws(&rest[name_len + 1..]);
        let rest = skip_ws(rest.strip_prefix(',').unwrap_or(rest));
        let rest = rest.strip_prefix(close)?;
        if !skip_ws(rest).is_empty() {
            return None;
        }
        Some(name.to_owned())
    }

    /// Decides which environment-variable reads on the compiler's dependency
    /// record are unaccounted for.
    ///
    /// - `env_deps`: the variables the compiler recorded.
    /// - `doc_only_vars`: variables read by verified documentation-only
    ///   `env!` / `option_env!` invocations.
    /// - `value_bearing_vars`: variables named by the refused, value-bearing
    ///   invocations whose source text could be read back.
    /// - `opaque_value_bearing`: whether some refused invocation could not be
    ///   read back (its argument came out of another macro). Such an
    ///   invocation may have read any variable, so nothing more can be said
    ///   about the rest of the record; the crate is refused for that
    ///   invocation anyway.
    ///
    /// Each variable is attributed on its own. A documentation-only
    /// `env!("PATH")` therefore accounts for `PATH` and for nothing else: a
    /// procedural macro that reads `HOME` through `proc_macro::tracked`
    /// still leaves `HOME` unattributed.
    pub fn attribute_env_deps(
        env_deps: &BTreeSet<String>,
        doc_only_vars: &BTreeSet<String>,
        value_bearing_vars: &BTreeSet<String>,
        opaque_value_bearing: bool,
    ) -> Vec<CtfeViolation> {
        if opaque_value_bearing {
            return Vec::new();
        }
        env_deps
            .iter()
            .filter(|var| !doc_only_vars.contains(*var) && !value_bearing_vars.contains(*var))
            .map(|var| {
                CtfeViolation::new(
                    CtfeViolationKind::AmbientEnvDepUnattributed,
                    var.clone(),
                    format!(
                        "the compiler recorded a read of environment variable `{var}` that no \
                         `env!` or `option_env!` invocation found in the crate accounts for"
                    ),
                )
            })
            .collect()
    }

    /// Decides which data-file reads on the compiler's dependency record are
    /// unaccounted for.
    ///
    /// `include_str!` and `include_bytes!` are always refused, so a data file
    /// on record is expected to come with at least one such refusal
    /// (`fs_macro_refused`). A file on record without one means something
    /// else read it: the walk missed an expansion, or a procedural macro
    /// declared the file through `proc_macro::tracked`.
    pub fn attribute_file_deps(
        file_deps: &BTreeSet<String>,
        fs_macro_refused: bool,
    ) -> Vec<CtfeViolation> {
        if fs_macro_refused {
            return Vec::new();
        }
        file_deps
            .iter()
            .map(|path| {
                CtfeViolation::new(
                    CtfeViolationKind::AmbientFileDepUnattributed,
                    path.clone(),
                    format!(
                        "the compiler recorded a read of data file `{path}` that no \
                         `include_str!` or `include_bytes!` invocation found in the crate \
                         accounts for"
                    ),
                )
            })
            .collect()
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn set(items: &[&str]) -> BTreeSet<String> {
            items.iter().map(|s| (*s).to_owned()).collect()
        }

        #[test]
        fn strict_config_is_the_default_and_turns_every_check_on() {
            let strict = CtfeGuardConfig::strict();
            assert!(strict.reject_proc_macros);
            assert!(strict.scan_macro_expansions);
            assert!(strict.is_strict());
            assert_eq!(CtfeGuardConfig::default(), strict);
            for weaker in [
                CtfeGuardConfig {
                    reject_proc_macros: false,
                    ..strict
                },
                CtfeGuardConfig {
                    scan_macro_expansions: false,
                    ..strict
                },
            ] {
                assert!(!weaker.is_strict(), "{weaker:?}");
            }
        }

        #[test]
        fn env_macro_literal_parser_accepts_only_plain_literals() {
            for (snippet, expected) in [
                ("env!(\"CARGO_PKG_VERSION\")", "CARGO_PKG_VERSION"),
                ("option_env!(\"PATH\")", "PATH"),
                ("core::env!(\"A\")", "A"),
                ("::std::option_env!( \"A B\" , )", "A B"),
                ("env![\"X\"]", "X"),
                ("env! {\n    \"X\"\n}", "X"),
                ("alias!(\"HOME\")", "HOME"),
            ] {
                assert_eq!(
                    parse_env_macro_literal(snippet).as_deref(),
                    Some(expected),
                    "{snippet}"
                );
            }
            for snippet in [
                "",
                "env!",
                "env!()",
                "env!(\"\")",
                "env!(PATH)",
                "env!(r\"PATH\")",
                "env!(r#\"PATH\"#)",
                "env!(b\"PATH\")",
                "env!(\"PA\\x54H\")",
                "env!(\"PA\\u{54}H\")",
                "env!(\"PATH\\\n\")",
                "env!(concat!(\"PA\", \"TH\"))",
                "env!(\"PATH\", \"message\")",
                "env!(\"PATH\" \"HOME\")",
                "env!(\"PATH\",,)",
                "env!(/* c */ \"PATH\")",
                "env!(\"PATH\") + 1",
                "env!(\"PATH\"]",
                "env!(\"PATH\"",
                "env!(\"PA\nTH\")",
                "env\u{a0}!(\"PATH\")",
                "r#env!(\"PATH\")",
                "$crate::env!(\"PATH\")",
                "!(\"PATH\")",
            ] {
                assert_eq!(parse_env_macro_literal(snippet), None, "{snippet:?}");
            }
        }

        #[test]
        fn env_deps_are_attributed_one_variable_at_a_time() {
            let unattributed = |deps: &[&str], doc: &[&str], val: &[&str], opaque: bool| {
                attribute_env_deps(&set(deps), &set(doc), &set(val), opaque)
                    .into_iter()
                    .map(|v| {
                        assert_eq!(v.kind, CtfeViolationKind::AmbientEnvDepUnattributed);
                        v.subject
                    })
                    .collect::<Vec<_>>()
            };
            assert!(unattributed(&[], &[], &[], false).is_empty());
            assert!(unattributed(&["V"], &["V"], &[], false).is_empty());
            assert!(unattributed(&["V"], &[], &["V"], false).is_empty());
            // A documentation-only `env!("PATH")` does not account for a
            // read of `HOME`.
            assert_eq!(
                unattributed(&["HOME", "PATH"], &["PATH"], &[], false),
                ["HOME"]
            );
            // With the expansion walk off nothing is attributed.
            assert_eq!(unattributed(&["PATH"], &[], &[], false), ["PATH"]);
            // Attribution is by exact name.
            assert_eq!(
                unattributed(&["PATH"], &["path"], &["PAT"], false),
                ["PATH"]
            );
            // An unreadable value-bearing invocation may have read anything.
            assert!(unattributed(&["HOME"], &[], &[], true).is_empty());
        }

        #[test]
        fn file_deps_need_a_refused_include_macro() {
            assert!(attribute_file_deps(&set(&[]), false).is_empty());
            assert!(attribute_file_deps(&set(&["/x/data.txt"]), true).is_empty());
            let found = attribute_file_deps(&set(&["/x/a.txt", "/x/b.txt"]), false);
            assert_eq!(found.len(), 2);
            assert!(
                found
                    .iter()
                    .all(|v| v.kind == CtfeViolationKind::AmbientFileDepUnattributed)
            );
            assert_eq!(found[0].subject, "/x/a.txt");
        }

        #[test]
        fn report_is_clean_only_when_completed_without_violations() {
            let mut report = CtfeAuditReport::default();
            assert!(!report.is_clean(), "an audit that never completed");
            report.completed = true;
            assert!(report.is_clean());
            report.violations.push(CtfeViolation::new(
                CtfeViolationKind::CtfeTrackCaller,
                "demo::tracked",
                "a \"quoted\" message",
            ));
            assert!(!report.is_clean());
            assert!(report.has_kind(CtfeViolationKind::CtfeTrackCaller));
            assert!(report.has(CtfeViolationKind::CtfeTrackCaller, "tracked"));
            assert!(!report.has(CtfeViolationKind::CtfeStaticRef, "tracked"));
            assert_eq!(report.kinds(), [CtfeViolationKind::CtfeTrackCaller]);
            report.env_deps.push("CARGO_PKG_VERSION".to_owned());
            report.hook_hits.mir_shims = 3;
            let json = report.to_json_string();
            assert!(json.contains("\"schema\": \"anneal-ctfe-audit/v1\""));
            assert!(json.contains("\"completed\": true"));
            assert!(json.contains("\"kind\": \"ctfe_track_caller\""));
            assert!(json.contains("a \\\"quoted\\\" message"));
            assert!(json.contains("\"env_deps\": [\"CARGO_PKG_VERSION\"]"));
            assert!(json.contains("\"mir_shims\": 3"));
            assert_eq!(
                report.violations[0].to_string(),
                "[ctfe_track_caller] a \"quoted\" message"
            );
        }

        #[test]
        fn violation_kind_identifiers_are_distinct() {
            let kinds = [
                CtfeViolationKind::AmbientSourceLocationMacro,
                CtfeViolationKind::AmbientEnvMacro,
                CtfeViolationKind::AmbientFsMacro,
                CtfeViolationKind::AmbientProcMacro,
                CtfeViolationKind::AmbientEnvDepUnattributed,
                CtfeViolationKind::AmbientFileDepUnattributed,
                CtfeViolationKind::AmbientFsCrateRootUnresolvable,
                CtfeViolationKind::AmbientFsSourceOutsideCrateDir,
                CtfeViolationKind::AmbientExpansionTableIncomplete,
                CtfeViolationKind::CtfeCallerLocation,
                CtfeViolationKind::CtfeForbiddenIntrinsic,
                CtfeViolationKind::CtfePanicLocationType,
                CtfeViolationKind::CtfeTrackCaller,
                CtfeViolationKind::CtfeFnPtrTrackCaller,
                CtfeViolationKind::CtfeStaticRef,
                CtfeViolationKind::CtfeStaticRead,
                CtfeViolationKind::CtfeTypeIdAlloc,
                CtfeViolationKind::CtfeVtableAlloc,
                CtfeViolationKind::CtfeVtableUnsize,
                CtfeViolationKind::CtfeTypeConst,
                CtfeViolationKind::CtfeThreadLocalRef,
                CtfeViolationKind::GuardHooksNotInstalled,
                CtfeViolationKind::GuardAuditIncomplete,
                CtfeViolationKind::GuardUnsupportedSession,
            ];
            let names: BTreeSet<&str> = kinds.iter().map(|k| k.as_str()).collect();
            assert_eq!(names.len(), kinds.len());
        }
    }
}
