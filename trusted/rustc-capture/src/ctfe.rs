// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture guard: refuse crates whose compiled program depends on more than
//! the recorded sources and compiler flags.
//!
//! The pure data model (policy, violation vocabulary, report, attribution
//! rules) is in `anneal_rustc_capture::ctfe_guard`. This module is the
//! compiler-facing half for `rustc 1.98.0-nightly (14210df0e 2026-05-31)`.
//! It has three parts.
//!
//! 1. **Query hooks.** [`override_queries`] wraps the eleven provider slots
//!    through which the compiler evaluates constants and loads the MIR it
//!    evaluates. The hooks record what was evaluated, inspect the values that
//!    come back, and summarize every body the interpreter loads with
//!    `CtfeMirScanner`.
//! 2. **Whole-crate closure.** Hooks only see what the compiler happens to
//!    evaluate. A generic `const {}` block or an uncalled `pub const fn` is
//!    not evaluated in the crate that defines it. [`audit_after_analysis`]
//!    therefore seeds every local constant, static, `const fn`, `const`
//!    closure, and promoted body and walks their callees transitively.
//! 3. **Ambient channels.** [`audit_ambient_channels`] walks the
//!    macro-expansion table for built-in macros that read the build
//!    environment and for procedural macros, then cross-checks the walk
//!    against the compiler's own dependency records and the list of loaded
//!    source files.
//!
//! One capture session runs at a time in a process ([`SessionGuard`]), and
//! [`SessionGuard::finalize`] turns what the three parts recorded into a
//! `CtfeAuditReport` after the compiler has returned.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};

use rustc_data_structures::steal::Steal;
use rustc_hir::LangItem;
use rustc_hir::def::DefKind;
use rustc_index::IndexVec;
use rustc_metadata::creader::{CStore, LoadedMacro};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::interpret::{
    AllocId, ConstAllocation, EvalStaticInitializerRawResult, EvalToAllocationRawResult,
    EvalToConstValueResult, GlobalAlloc, GlobalId, Scalar,
};
use rustc_middle::mir::visit::{MutatingUseContext, PlaceContext, Visitor as MirVisitor};
use rustc_middle::mir::{self, ConstValue};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_middle::util::Providers;
use rustc_session::config::Input;
use rustc_span::def_id::{CrateNum, DefId, DefIndex, LOCAL_CRATE, LocalDefId};
use rustc_span::hygiene::{ExpnData, ExpnId, ExpnKind, LocalExpnId, MacroKind};
use rustc_span::{DUMMY_SP, FileName, Span, Symbol, sym};

use crate::ctfe_guard::{
    CtfeAuditReport, CtfeGuardConfig, CtfeHookHits, CtfeViolation, CtfeViolationKind,
    attribute_env_deps, attribute_file_deps, parse_env_macro_literal,
};

/// Bound on the nesting of pointer-like wrappers that
/// [`unsize_introduces_dynamic`] unwraps before it gives up and reports the
/// coercion.
const UNSIZE_DEPTH_LIMIT: usize = 64;

/// Bound on the nesting of owned composite types that
/// [`CtfePostAnalysisResolver::scan_const_drop_ty`] descends through when
/// searching for `const Drop` destructors. A type nested more deeply is
/// reported, not passed over.
const DROP_WALK_DEPTH_LIMIT: usize = 64;

/// Maximum call depth that [`resolve_body_targets`] follows when propagating
/// concrete generic arguments through polymorphic compile-time callees.
const INSTANTIATED_SCAN_DEPTH_LIMIT: usize = 16;

/// Maximum number of instantiated callee scans performed per root body in
/// [`resolve_body_targets`], bounding polymorphic recursion. A body whose
/// callees exceed this bound or [`INSTANTIATED_SCAN_DEPTH_LIMIT`] is
/// reported: the bounds limit the work, not what gets checked.
const INSTANTIATED_SCAN_BUDGET: usize = 256;

/// Deterministic key of one MIR body: a definition, or one of its promoted
/// constants.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct BodyKey {
    krate: u32,
    index: u32,
    promoted: Option<u32>,
}

impl BodyKey {
    fn new(def_id: DefId, promoted: Option<u32>) -> Self {
        Self {
            krate: def_id.krate.as_u32(),
            index: def_id.index.as_u32(),
            promoted,
        }
    }

    fn def_id(self) -> DefId {
        DefId {
            krate: CrateNum::from_u32(self.krate),
            index: DefIndex::from_u32(self.index),
        }
    }
}

type EvalAllocProvider = for<'tcx> fn(
    TyCtxt<'tcx>,
    ty::PseudoCanonicalInput<'tcx, GlobalId<'tcx>>,
) -> EvalToAllocationRawResult<'tcx>;
type EvalConstValProvider = for<'tcx> fn(
    TyCtxt<'tcx>,
    ty::PseudoCanonicalInput<'tcx, GlobalId<'tcx>>,
) -> EvalToConstValueResult<'tcx>;
type EvalStaticLocalProvider =
    for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> EvalStaticInitializerRawResult<'tcx>;
type EvalStaticExternProvider =
    for<'tcx> fn(TyCtxt<'tcx>, DefId) -> EvalStaticInitializerRawResult<'tcx>;
type MirForCtfeLocalProvider = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> &'tcx mir::Body<'tcx>;
type MirForCtfeExternProvider = for<'tcx> fn(TyCtxt<'tcx>, DefId) -> &'tcx mir::Body<'tcx>;
type PromotedLocalProvider =
    for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> &'tcx IndexVec<mir::Promoted, mir::Body<'tcx>>;
type PromotedExternProvider =
    for<'tcx> fn(TyCtxt<'tcx>, DefId) -> &'tcx IndexVec<mir::Promoted, mir::Body<'tcx>>;
type MirShimsProvider = for<'tcx> fn(TyCtxt<'tcx>, ty::InstanceKind<'tcx>) -> mir::Body<'tcx>;
type ConstCallerLocationProvider = for<'tcx> fn(TyCtxt<'tcx>, Symbol, u32, u32) -> ConstValue;
type MirDropsElaboratedProvider =
    for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> &'tcx Steal<mir::Body<'tcx>>;

/// The compiler's own providers for the eleven hooked slots.
///
/// Query providers and hooks are plain function pointers, so a hook cannot
/// capture the provider it wraps; it reads it from this process-wide cell.
struct OrigProviders {
    eval_alloc: EvalAllocProvider,
    eval_const_val: EvalConstValProvider,
    eval_static_local: EvalStaticLocalProvider,
    eval_static_extern: EvalStaticExternProvider,
    mir_for_ctfe_local: MirForCtfeLocalProvider,
    mir_for_ctfe_extern: MirForCtfeExternProvider,
    promoted_local: PromotedLocalProvider,
    promoted_extern: PromotedExternProvider,
    mir_shims: MirShimsProvider,
    const_caller_loc: ConstCallerLocationProvider,
    mir_drops_elaborated: MirDropsElaboratedProvider,
}

impl OrigProviders {
    fn read(providers: &Providers) -> Self {
        Self {
            eval_alloc: providers.queries.eval_to_allocation_raw,
            eval_const_val: providers.queries.eval_to_const_value_raw,
            eval_static_local: providers.queries.eval_static_initializer,
            eval_static_extern: providers.extern_queries.eval_static_initializer,
            mir_for_ctfe_local: providers.queries.mir_for_ctfe,
            mir_for_ctfe_extern: providers.extern_queries.mir_for_ctfe,
            promoted_local: providers.queries.promoted_mir,
            promoted_extern: providers.extern_queries.promoted_mir,
            mir_shims: providers.queries.mir_shims,
            const_caller_loc: providers.hooks.const_caller_location,
            mir_drops_elaborated: providers.queries.mir_drops_elaborated_and_const_checked,
        }
    }

    /// The addresses of the eleven providers, in slot order.
    fn addresses(&self) -> [usize; 11] {
        [
            self.eval_alloc as usize,
            self.eval_const_val as usize,
            self.eval_static_local as usize,
            self.eval_static_extern as usize,
            self.mir_for_ctfe_local as usize,
            self.mir_for_ctfe_extern as usize,
            self.promoted_local as usize,
            self.promoted_extern as usize,
            self.mir_shims as usize,
            self.const_caller_loc as usize,
            self.mir_drops_elaborated as usize,
        ]
    }

    /// The guard's own hooks, as an `OrigProviders`, for address comparison.
    fn hooks() -> Self {
        Self {
            eval_alloc: hook_eval_alloc,
            eval_const_val: hook_eval_const_val,
            eval_static_local: hook_eval_static_local,
            eval_static_extern: hook_eval_static_extern,
            mir_for_ctfe_local: hook_mir_for_ctfe_local,
            mir_for_ctfe_extern: hook_mir_for_ctfe_extern,
            promoted_local: hook_promoted_local,
            promoted_extern: hook_promoted_extern,
            mir_shims: hook_mir_shims,
            const_caller_loc: hook_const_caller_location,
            mir_drops_elaborated: hook_mir_drops_elaborated,
        }
    }
}

/// Names of the eleven hooked slots, in the order of
/// [`OrigProviders::addresses`].
const HOOK_SLOT_NAMES: [&str; 11] = [
    "queries.eval_to_allocation_raw",
    "queries.eval_to_const_value_raw",
    "queries.eval_static_initializer",
    "extern_queries.eval_static_initializer",
    "queries.mir_for_ctfe",
    "extern_queries.mir_for_ctfe",
    "queries.promoted_mir",
    "extern_queries.promoted_mir",
    "queries.mir_shims",
    "hooks.const_caller_location",
    "queries.mir_drops_elaborated_and_const_checked",
];

static ORIG: OnceLock<OrigProviders> = OnceLock::new();

/// Held for the whole of one capture session; see [`SessionGuard`].
static SESSION_LOCK: Mutex<()> = Mutex::new(());

/// What the hooks and audits of the current capture session have recorded.
/// `None` outside a session.
static CTFE_STATE: Mutex<Option<CtfeAuditState>> = Mutex::new(None);

#[derive(Clone, Copy, PartialEq, Eq)]
enum EvalKind {
    Const,
    Static,
}

/// One evaluation in progress: what kind it is and which body it evaluates.
#[derive(Clone, Copy)]
struct EvalFrame {
    kind: EvalKind,
    root: BodyKey,
}

thread_local! {
    /// The evaluations in progress on this thread, innermost last.
    static EVAL_STACK: RefCell<Vec<EvalFrame>> = const { RefCell::new(Vec::new()) };
    /// Re-entrancy guard while [`drain_worklist`] forces missing body
    /// summaries after analysis.
    static IN_CLOSURE: Cell<bool> = const { Cell::new(false) };
}

struct ClosureGuard;

impl ClosureGuard {
    fn try_enter() -> Option<Self> {
        IN_CLOSURE.with(|flag| {
            if flag.get() {
                None
            } else {
                flag.set(true);
                Some(Self)
            }
        })
    }
}

impl Drop for ClosureGuard {
    fn drop(&mut self) {
        IN_CLOSURE.with(|flag| flag.set(false));
    }
}

struct EvalGuard;

impl EvalGuard {
    fn enter(kind: EvalKind, root: BodyKey) -> Self {
        EVAL_STACK.with(|s| s.borrow_mut().push(EvalFrame { kind, root }));
        Self
    }
}

impl Drop for EvalGuard {
    fn drop(&mut self) {
        EVAL_STACK.with(|s| {
            let _ = s.borrow_mut().pop();
        });
    }
}

/// Whether the innermost evaluation in progress is that of a constant (as
/// opposed to a `static` initializer).
fn in_const_eval() -> bool {
    EVAL_STACK.with(|s| s.borrow().last().map(|frame| frame.kind) == Some(EvalKind::Const))
}

/// Whether any constant or `static` initializer is being evaluated on this
/// thread.
fn in_any_ctfe_eval() -> bool {
    EVAL_STACK.with(|s| !s.borrow().is_empty())
}

/// The body the innermost evaluation in progress evaluates.
fn current_eval_root() -> Option<BodyKey> {
    EVAL_STACK.with(|s| s.borrow().last().map(|frame| frame.root))
}

fn reset_eval_stack() {
    EVAL_STACK.with(|s| s.borrow_mut().clear());
    IN_CLOSURE.with(|flag| flag.set(false));
}

/// What scanning one MIR body found.
#[derive(Default)]
struct CtfeBodySummary {
    /// True only for the initializer of a `static` item and that item's own
    /// promoted constants. Those bodies may refer to other statics; no other
    /// body may, including a function first evaluated on behalf of a
    /// `static` initializer.
    is_static_initializer: bool,
    /// Whether the body belongs to the authenticated sysroot `core`
    /// ([`trusted_core_crate`]).
    in_trusted_core: bool,
    /// Whether this body mentions trait associated items, `Drop` terminators,
    /// or composite types whose concrete trait implementations or `const Drop`
    /// destructors must be resolved after analysis, by [`drain_worklist`]
    /// rather than by the hook that produced this summary.
    needs_post_analysis_resolve: bool,
    /// The body's definition path, kept so that the verdict, which is
    /// computed after the compiler is gone, can say how a body was reached.
    path: String,
    violations: Vec<CtfeViolation>,
    callees: Vec<BodyKey>,
}

struct CtfeAuditState {
    config: CtfeGuardConfig,
    hooks_installed: bool,
    install_error: Option<String>,
    eval_roots: BTreeSet<BodyKey>,
    static_roots: BTreeSet<BodyKey>,
    local_const_roots: BTreeSet<BodyKey>,
    selected_const_roots: BTreeSet<BodyKey>,
    /// Bodies whose summaries and transitive callees have already been forced
    /// by [`drain_worklist`].
    closed_bodies: BTreeSet<BodyKey>,
    /// Newly added roots or newly summarized bodies not yet drained by
    /// [`drain_worklist`].
    pending_closure: BTreeSet<BodyKey>,
    body_summaries: BTreeMap<BodyKey, CtfeBodySummary>,
    /// Findings on the MIR of a local body as it was before
    /// `mir_for_ctfe` rewrote `const_eval_select` calls. They count if the
    /// body turns out to be reachable from compile-time evaluation.
    pre_remap_findings: BTreeMap<BodyKey, Vec<CtfeViolation>>,
    /// Findings that hold regardless of reachability.
    unconditional: BTreeSet<CtfeViolation>,
    local_consts_seeded: bool,
    ambient_audited: bool,
    after_analysis_started: bool,
    after_analysis_completed: bool,
    env_deps: BTreeSet<String>,
    doc_only_env_vars: BTreeSet<String>,
    file_deps: BTreeSet<String>,
    proc_macros: BTreeSet<String>,
    hook_hits: CtfeHookHits,
    /// The answer of [`trusted_core_crate`] for this session, once
    /// computed.
    trusted_core: Option<Option<u32>>,
    /// Test-only: do not look for new bodies after the audit, so that a
    /// test can show what the report says about bodies nobody scanned.
    #[cfg(test)]
    skip_late_scans: bool,
}

#[cfg(test)]
thread_local! {
    /// Whether sessions entered on this thread skip the scans for new
    /// bodies that follow evaluations after the audit.
    static SKIP_LATE_SCANS_FOR_TEST: Cell<bool> = const { Cell::new(false) };
}

/// RAII guard that makes capture sessions entered on this thread skip the
/// scans for new bodies that follow evaluations after the audit, restoring
/// the previous setting on drop even if a test panics.
#[cfg(test)]
pub(crate) struct SkipLateScansGuard {
    prev: bool,
}

#[cfg(test)]
impl SkipLateScansGuard {
    pub(crate) fn enable() -> Self {
        let prev = SKIP_LATE_SCANS_FOR_TEST.with(|flag| {
            let old = flag.get();
            flag.set(true);
            old
        });
        Self { prev }
    }
}

#[cfg(test)]
impl Drop for SkipLateScansGuard {
    fn drop(&mut self) {
        SKIP_LATE_SCANS_FOR_TEST.with(|flag| flag.set(self.prev));
    }
}

impl CtfeAuditState {
    fn new(config: CtfeGuardConfig) -> Self {
        Self {
            config,
            hooks_installed: false,
            install_error: None,
            eval_roots: BTreeSet::new(),
            static_roots: BTreeSet::new(),
            local_const_roots: BTreeSet::new(),
            selected_const_roots: BTreeSet::new(),
            closed_bodies: BTreeSet::new(),
            pending_closure: BTreeSet::new(),
            body_summaries: BTreeMap::new(),
            pre_remap_findings: BTreeMap::new(),
            unconditional: BTreeSet::new(),
            local_consts_seeded: false,
            ambient_audited: false,
            after_analysis_started: false,
            after_analysis_completed: false,
            env_deps: BTreeSet::new(),
            doc_only_env_vars: BTreeSet::new(),
            file_deps: BTreeSet::new(),
            proc_macros: BTreeSet::new(),
            hook_hits: CtfeHookHits::default(),
            trusted_core: None,
            #[cfg(test)]
            skip_late_scans: SKIP_LATE_SCANS_FOR_TEST.with(Cell::get),
        }
    }
}

fn lock_state() -> MutexGuard<'static, Option<CtfeAuditState>> {
    // A panic while the lock was held (for example a compiler bug that
    // unwinds through a hook) poisons the mutex. The state is reset at the
    // start of every session, so the poison flag carries no information.
    CTFE_STATE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Runs `f` on the current session's state. Returns `None` when no capture
/// session is active.
fn with_state<R>(f: impl FnOnce(&mut CtfeAuditState) -> R) -> Option<R> {
    lock_state().as_mut().map(f)
}

/// Exclusive ownership of the process-wide guard state for one capture
/// session.
///
/// The hooks are function pointers and so keep their state in process-wide
/// cells, but `cargo test` runs many capture sessions of the driver on
/// parallel threads of one process. A `SessionGuard` serializes them: it
/// holds [`SESSION_LOCK`] from before the compiler starts until after
/// [`SessionGuard::finalize`], and it resets the state both when it is
/// created and when it is dropped, so a session can neither inherit findings
/// from the previous one nor leak its own into the next. Dropping during a
/// panic is safe: the reset does not depend on the session having finished,
/// and the next session ignores (and clears) the poison flag.
///
/// The stack of evaluations in progress is thread-local rather than part
/// of the locked state, and needs no hand-over between sessions: `rustc`
/// (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) runs every session on a
/// thread it spawns for that session
/// ([`compiler/rustc_interface/src/util.rs` lines 142-148](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_interface/src/util.rs#L142-L148)):
///
/// ```text
/// // The "thread pool" is a single spawned thread in the non-parallel
/// // compiler. We run on a spawned thread instead of the main thread (a) to
/// // provide control over the stack size, and (b) to increase similarity with
/// // the parallel compiler, in particular to ensure there is no accidental
/// // sharing of data between the main thread and the compilation thread
/// // (which might cause problems for the parallel compiler).
/// let builder = thread::Builder::new().name("rustc".to_string()).stack_size(thread_stack_size);
/// ```
///
/// [`override_queries`] clears the stack at the start of each session all
/// the same, and the guard clears the calling thread's when it is created
/// and dropped.
///
/// Sessions that do not capture (`--version`, build scripts, dependencies
/// that are passed through) never install the hooks and need no guard.
/// Entering a second `SessionGuard` on a thread that already holds one
/// deadlocks; the driver does not nest sessions.
pub struct SessionGuard {
    _serial: MutexGuard<'static, ()>,
}

impl SessionGuard {
    /// Waits for any other capture session in this process to end, then
    /// starts a fresh one under `config`.
    pub fn enter(config: CtfeGuardConfig) -> Self {
        let serial = SESSION_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
        SESSION_LOCK.clear_poison();
        CTFE_STATE.clear_poison();
        reset_eval_stack();
        *lock_state() = Some(CtfeAuditState::new(config));
        Self { _serial: serial }
    }

    /// Checks everything the session recorded and returns the report.
    ///
    /// Call this after `rustc_driver::run_compiler` has returned, so that
    /// constant evaluation during monomorphization and code generation is
    /// covered too. `compiler_succeeded` is the compiler's own verdict; a
    /// failed compilation is never reported as completed.
    pub fn finalize(&self, compiler_succeeded: bool) -> CtfeAuditReport {
        let mut guard = lock_state();
        match guard.as_mut() {
            Some(state) => build_report(state, compiler_succeeded),
            None => CtfeAuditReport {
                violations: vec![CtfeViolation::new(
                    CtfeViolationKind::GuardAuditIncomplete,
                    "session",
                    "the capture guard has no state for this session",
                )],
                ..CtfeAuditReport::default()
            },
        }
    }
}

impl Drop for SessionGuard {
    fn drop(&mut self) {
        *lock_state() = None;
        reset_eval_stack();
    }
}

/// Installs the guard's hooks into a new compiler session's provider table.
///
/// The driver passes this function as `Config::override_queries`, which
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) documents and calls
/// as follows
/// ([`compiler/rustc_interface/src/interface.rs` lines 350-352](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_interface/src/interface.rs#L350-L352),
/// [`compiler/rustc_interface/src/passes.rs` lines 962-967](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_interface/src/passes.rs#L962-L967)):
///
/// ```text
/// /// This is a callback from the driver that is called just after we have populated
/// /// the list of queries.
/// pub override_queries: Option<fn(&Session, &mut Providers)>,
/// ```
///
/// ```text
/// let mut providers = *DEFAULT_QUERY_PROVIDERS;
/// codegen_backend.provide(&mut providers);
///
/// if let Some(callback) = compiler.override_queries {
///     callback(sess, &mut providers);
/// }
/// ```
///
/// Every session therefore starts from a fresh copy of the default provider
/// table, and this function runs once per session on the compiler's thread.
///
/// The eleven slots are the ones through which constants are evaluated and
/// through which the interpreter obtains the MIR it runs. `rustc` routes
/// constant evaluation through `eval_to_allocation_raw` and
/// `eval_to_const_value_raw`, whose documentation names the wrappers that
/// funnel into them
/// ([`compiler/rustc_middle/src/queries.rs` lines 1304-1352](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/queries.rs#L1304-L1352)):
///
/// ```text
/// /// **Do not call this query** directly, use [`Self::eval_to_const_value_raw`] or
/// /// [`Self::eval_to_valtree`] instead.
/// ```
///
/// ```text
/// /// **Do not call this** directly, use one of the following wrappers:
/// /// [`TyCtxt::const_eval_poly`], [`TyCtxt::const_eval_resolve`],
/// /// [`TyCtxt::const_eval_instance`], or [`TyCtxt::const_eval_global_id`].
/// ```
///
/// The compile-time interpreter loads MIR only through `promoted_mir`,
/// `mir_for_ctfe`, and (via `instance_mir`) `mir_shims`
/// ([`compiler/rustc_const_eval/src/interpret/eval_context.rs` lines 311-322](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_const_eval/src/interpret/eval_context.rs#L311-L322),
/// [`compiler/rustc_const_eval/src/const_eval/machine.rs` lines 414-422](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_const_eval/src/const_eval/machine.rs#L414-L422)):
///
/// ```text
/// let body = if let Some(promoted) = promoted {
///     let def = instance.def_id();
///     &self.tcx.promoted_mir(def)[promoted]
/// } else {
///     M::load_mir(self, instance)
/// };
/// ```
///
/// ```text
/// match instance {
///     ty::InstanceKind::Item(def) => ecx.tcx.mir_for_ctfe(def),
///     _ => ecx.tcx.instance_mir(instance),
/// }
/// ```
///
/// `const_caller_location` is not a query but a hook, so it lives in
/// `providers.hooks`
/// ([`compiler/rustc_middle/src/hooks/mod.rs` line 59](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/hooks/mod.rs#L59)):
///
/// ```text
/// hook const_caller_location(file: rustc_span::Symbol, line: u32, col: u32) -> mir::ConstValue;
/// ```
///
/// What this function does beyond assignment:
///
/// - It saves the incoming providers in [`ORIG`] the first time and never
///   overwrites them. A later session must present the same eleven
///   providers; if it does not, or if a slot already holds one of the
///   guard's hooks (which would make a hook call itself), nothing is
///   installed and the session is recorded as unguarded. Such a session
///   fails closed in [`SessionGuard::finalize`]
///   (`GuardHooksNotInstalled`).
/// - It clears this thread's evaluation stack, because `rustc_driver` runs
///   each compiler session on a thread of its own.
///
/// Not covered: results the compiler takes from the incremental cache do not
/// call providers. The driver disables incremental compilation for capture
/// sessions and [`audit_ambient_channels`] refuses a session in which it is
/// on.
pub fn override_queries(_sess: &rustc_session::Session, providers: &mut Providers) {
    install_query_overrides(providers);
}

/// The body of [`override_queries`], which does not need the session.
pub(crate) fn install_query_overrides(providers: &mut Providers) {
    reset_eval_stack();
    let incoming = OrigProviders::read(providers);
    let incoming_addrs = incoming.addresses();
    let hook_addrs = OrigProviders::hooks().addresses();
    let mut error: Option<String> = None;
    for (slot, (incoming_addr, hook_addr)) in incoming_addrs.iter().zip(hook_addrs).enumerate() {
        if *incoming_addr == hook_addr {
            error = Some(format!(
                "provider slot `{}` already holds the capture guard's hook",
                HOOK_SLOT_NAMES[slot]
            ));
            break;
        }
    }
    if error.is_none() {
        let orig = ORIG.get_or_init(|| incoming);
        let orig_addrs = orig.addresses();
        for (slot, (incoming_addr, orig_addr)) in incoming_addrs.iter().zip(orig_addrs).enumerate()
        {
            if *incoming_addr != orig_addr {
                error = Some(format!(
                    "provider slot `{}` differs from the provider saved by an earlier session",
                    HOOK_SLOT_NAMES[slot]
                ));
                break;
            }
        }
    }
    let installed = error.is_none();
    let recorded = with_state(|s| {
        s.hooks_installed = installed;
        s.install_error = error;
    });
    if !installed || recorded.is_none() {
        // Without a session to report to, or with an unexpected provider
        // table, leave the compiler's providers alone.
        return;
    }
    providers.queries.eval_to_allocation_raw = hook_eval_alloc;
    providers.queries.eval_to_const_value_raw = hook_eval_const_val;
    providers.queries.eval_static_initializer = hook_eval_static_local;
    providers.extern_queries.eval_static_initializer = hook_eval_static_extern;
    providers.queries.mir_for_ctfe = hook_mir_for_ctfe_local;
    providers.extern_queries.mir_for_ctfe = hook_mir_for_ctfe_extern;
    providers.queries.promoted_mir = hook_promoted_local;
    providers.extern_queries.promoted_mir = hook_promoted_extern;
    providers.queries.mir_shims = hook_mir_shims;
    providers.hooks.const_caller_location = hook_const_caller_location;
    providers.queries.mir_drops_elaborated_and_const_checked = hook_mir_drops_elaborated;
}

fn orig_providers() -> &'static OrigProviders {
    ORIG.get()
        .expect("capture guard hooks run only after `override_queries` saved the providers")
}

/// Test-only: a provider table in which every hooked slot already holds
/// the guard's hook, as it would if `override_queries` ran twice on one
/// table.
#[cfg(test)]
pub(crate) fn hooked_providers_for_test() -> Providers {
    let mut providers = Providers::default();
    providers.queries.eval_to_allocation_raw = hook_eval_alloc;
    providers.queries.eval_to_const_value_raw = hook_eval_const_val;
    providers.queries.eval_static_initializer = hook_eval_static_local;
    providers.extern_queries.eval_static_initializer = hook_eval_static_extern;
    providers.queries.mir_for_ctfe = hook_mir_for_ctfe_local;
    providers.extern_queries.mir_for_ctfe = hook_mir_for_ctfe_extern;
    providers.queries.promoted_mir = hook_promoted_local;
    providers.extern_queries.promoted_mir = hook_promoted_extern;
    providers.queries.mir_shims = hook_mir_shims;
    providers.hooks.const_caller_location = hook_const_caller_location;
    providers.queries.mir_drops_elaborated_and_const_checked = hook_mir_drops_elaborated;
    providers
}

/// Test-only: whether a session's saved providers exist, that is, whether
/// some capture session of this process has installed the hooks.
#[cfg(test)]
pub(crate) fn providers_saved_for_test() -> bool {
    ORIG.get().is_some()
}

/// The path of `def_id` as diagnostics print it, without the path trimming
/// that `rustc` reserves for error messages.
fn def_path(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str(def_id))
}

/// The intrinsics a compile-time body must not refer to.
///
/// Their results depend on something other than the program text and flags:
/// the source position of a caller (`caller_location`), the compiler's
/// type-identity hashes and what can be derived from them (`type_id` and the
/// `type_id_*`, `type_of`, `size_of_type_id`, `field_*`, and `vtable_*`
/// families), diagnostic type formatting (`type_name`), the interpreter's
/// heap (`const_allocate`, `const_deallocate`, `const_make_global`), or on
/// whether the code runs at compile time at all (`ptr_guaranteed_cmp`,
/// `const_eval_select`, `is_val_statically_known`). The names are those of
/// the `#[rustc_intrinsic]` functions in `library/core/src/intrinsics/mod.rs`
/// of `14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`.
///
/// This list is a modeling choice of the guard, not a `rustc` guarantee: an
/// intrinsic added by a later compiler is not on it.
///
/// One consequence reaches run-time code. In this toolchain `TypeId::of`
/// computes the identifier in an inline constant
/// ([`library/core/src/any.rs` lines 767-769](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/library/core/src/any.rs#L767-L769)):
///
/// ```text
/// pub const fn of<T: ?Sized + 'static>() -> TypeId {
///     const { intrinsics::type_id::<T>() }
/// }
/// ```
///
/// A crate that calls `TypeId::of::<T>()` for a concrete `T` at run time
/// makes the compiler evaluate that constant. It is refused like a crate
/// that keeps a `TypeId` in a constant of its own: the hash would become
/// part of the captured bodies.
fn is_forbidden_ctfe_intrinsic(name: Symbol) -> bool {
    matches!(
        name,
        sym::caller_location
            | sym::type_name
            | sym::type_id
            | sym::type_id_eq
            | sym::type_id_vtable
            | sym::type_of
            | sym::size_of_type_id
            | sym::type_id_fields
            | sym::type_id_field_representing_type
            | sym::type_id_variants
            | sym::field_offset
            | sym::field_representing_type_actual_type_id
            | sym::vtable_size
            | sym::vtable_align
            | sym::const_allocate
            | sym::const_deallocate
            | sym::const_make_global
            | sym::ptr_guaranteed_cmp
            | sym::const_eval_select
            | sym::is_val_statically_known
    )
}

/// The crate number of the sysroot `core`, if this session has one that can
/// be told apart from a crate that merely calls itself `core`.
///
/// The guard exempts a few `core` functions from its rules (see
/// [`is_exempt_core_tracked_helper`] and
/// [`is_exempt_ctfe_diverging_panic_hook`]). A crate's name proves nothing:
/// any dependency can be built with `--crate-name=core`. The crate is
/// therefore identified by three facts together:
///
/// - it defines the `Sized` language item. `rustc`
///   (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) resolves each language
///   item to a single definition across the crate graph
///   ([`compiler/rustc_hir/src/lang_items.rs` line 155](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_hir/src/lang_items.rs#L155)):
///
///   ```text
///   Sized,                   sym::sized,               sized_trait,                Target::Trait,          GenericRequirement::Exact(0);
///   ```
///
/// - it is not the crate being compiled and it is named `core`;
/// - every artifact the compiler loaded it from lies in the session's
///   target library directory (`<sysroot>/lib/rustlib/<target>/lib`), after
///   resolving symbolic links.
///
/// Not covered: the contents of the sysroot are trusted as found. A
/// `--sysroot` that points at a directory someone else controls defeats the
/// third check; establishing which toolchain runs is outside this module.
fn trusted_core_crate(tcx: TyCtxt<'_>) -> Option<CrateNum> {
    if let Some(Some(cached)) = with_state(|s| s.trusted_core) {
        return cached.map(CrateNum::from_u32);
    }
    let computed = authenticate_core_crate(tcx);
    with_state(|s| s.trusted_core = Some(computed.map(CrateNum::as_u32)));
    computed
}

/// Computes [`trusted_core_crate`]; called once per session.
fn authenticate_core_crate(tcx: TyCtxt<'_>) -> Option<CrateNum> {
    let sized = tcx.lang_items().sized_trait()?;
    if sized.is_local() || tcx.crate_name(sized.krate) != sym::core {
        return None;
    }
    let tlib = std::fs::canonicalize(&tcx.sess.target_tlib_path.dir).ok()?;
    let source = tcx.used_crate_source(sized.krate);
    let artifacts = [&source.dylib, &source.rlib, &source.rmeta];
    let mut seen_any = false;
    for artifact in artifacts.into_iter().flatten() {
        let canonical = std::fs::canonicalize(artifact).ok()?;
        if !canonical.starts_with(&tlib) {
            return None;
        }
        seen_any = true;
    }
    seen_any.then_some(sized.krate)
}

/// Whether `def_id` is defined in the authenticated sysroot `core`
/// ([`trusted_core_crate`]).
fn is_trusted_core_crate(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    !def_id.is_local() && Some(def_id.krate) == trusted_core_crate(tcx)
}

/// The defining path of `def_id` if it belongs to the authenticated sysroot
/// `core`. The path is printed without re-export selection, so a public
/// re-export cannot stand in for the defining module.
fn core_def_path(tcx: TyCtxt<'_>, def_id: DefId) -> Option<String> {
    if !is_trusted_core_crate(tcx, def_id) {
        return None;
    }
    Some(rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(tcx.def_path_str(def_id))
    ))
}

/// Whether `def_id` is `core::panic::Location` or one of its inherent
/// associated items.
///
/// Comparing crates first keeps the hook from asking for the type of
/// arbitrary local `impl` blocks, which could start a query cycle.
fn is_panic_location_item(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let Some(loc_did) = tcx.lang_items().panic_location() else {
        return false;
    };
    if def_id == loc_did {
        return true;
    }
    if def_id.krate != loc_did.krate {
        return false;
    }
    if let Some(impl_did) = tcx.impl_of_assoc(def_id)
        && matches!(tcx.def_kind(impl_did), DefKind::Impl { of_trait: false })
        && let Some(adt) = tcx
            .type_of(impl_did)
            .instantiate_identity()
            .skip_normalization()
            .ty_adt_def()
    {
        return adt.did() == loc_did;
    }
    false
}

/// Whether calls to `def_id` receive an implicit caller location, that is,
/// whether it is `#[track_caller]` (directly or by inheriting the attribute
/// from a trait method declaration).
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) records the
/// attribute as a flag of the function's code generation attributes
/// ([`compiler/rustc_middle/src/middle/codegen_fn_attrs.rs` lines 184-185](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L184-L185)):
///
/// ```text
/// /// `#[track_caller]`: allow access to the caller location
/// const TRACK_CALLER              = 1 << 8;
/// ```
///
/// Only definition kinds that have such attributes are asked; for the
/// others the query would abort the compiler.
pub fn def_requires_caller_location(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    tcx.def_kind(def_id).has_codegen_attrs()
        && tcx
            .codegen_fn_attrs(def_id)
            .flags
            .contains(CodegenFnAttrFlags::TRACK_CALLER)
}

/// Whether a call to `def_id` is a diverging call to one of `core`'s panic
/// entry points.
///
/// A compile-time body that reaches such a call does not produce a value:
/// evaluation stops with an error. The callee is therefore neither checked
/// nor followed, which matters because the panic machinery itself asks for
/// the caller location. The exemption needs all of: the call has no return
/// block, the callee is in the authenticated `core`, its defining path is
/// under `core::panicking::` or `core::ub_checks::`, and its declared return
/// type is `!`.
fn is_exempt_ctfe_diverging_panic_hook(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    is_diverging_call: bool,
) -> bool {
    if !is_diverging_call {
        return false;
    }
    let Some(path) = core_def_path(tcx, def_id) else {
        return false;
    };
    (path.starts_with("core::panicking::") || path.starts_with("core::ub_checks::"))
        && tcx
            .fn_sig(def_id)
            .instantiate_identity()
            .skip_normalization()
            .skip_binder()
            .output()
            .is_never()
}

/// Whether `def_id` is a `#[track_caller]` function of the authenticated
/// `core` that the guard lets compile-time bodies call.
///
/// `core` marks many `const fn`s `#[track_caller]` only so that a panic
/// inside them points at the user's call (`Option::unwrap`,
/// `NonNull::new_unchecked`, ...). Refusing every such call would refuse
/// most constant code. The exemption does not trust those functions: their
/// bodies are still followed and scanned, and a caller location that is
/// actually materialized during evaluation is caught by
/// [`hook_const_caller_location`] whatever asked for it. Not exempt:
/// `core::panic::Location` items and the forbidden intrinsics.
fn is_exempt_core_tracked_helper(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    is_trusted_core_crate(tcx, def_id)
        && !is_panic_location_item(tcx, def_id)
        && tcx
            .intrinsic(def_id)
            .is_none_or(|intr| !is_forbidden_ctfe_intrinsic(intr.name))
        && matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
}

/// Whether `def_id` is one of `core`'s raw-pointer comparison functions
/// `guaranteed_eq` / `guaranteed_ne`.
///
/// They are the public face of the `ptr_guaranteed_cmp` intrinsic. Their
/// documentation in `core` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`)
/// says why a compile-time body must not use them
/// ([`library/core/src/ptr/const_ptr.rs` lines 783-787](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/library/core/src/ptr/const_ptr.rs#L783-L787)):
///
/// ```text
/// /// At runtime this function behaves like `Some(self != other)`.
/// /// However, in some contexts (e.g., compile-time evaluation),
/// /// it is not always possible to determine inequality of two pointers, so this function may
/// /// spuriously return `None` for pointers that later actually turn out to have its inequality known.
/// /// But when it returns `Some`, the pointers' inequality is guaranteed to be known.
/// ```
///
/// A caller can therefore tell compile time from run time by the `None`.
/// The functions are recognized by name inside the authenticated `core`
/// under `core::ptr::`; the name of an item in any other crate means
/// nothing.
fn is_core_guaranteed_cmp_api(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if !matches!(tcx.def_kind(def_id), DefKind::AssocFn) {
        return false;
    }
    let name = tcx.item_name(def_id);
    if !matches!(name.as_str(), "guaranteed_eq" | "guaranteed_ne") {
        return false;
    }
    core_def_path(tcx, def_id).is_some_and(|path| path.starts_with("core::ptr::"))
}

/// Records what a reference from the body summarized in `summary` to the
/// definition `target` means: a `core::panic::Location` item, a forbidden
/// intrinsic, or a `#[track_caller]` function that is not an exempt `core`
/// helper.
///
/// Two intrinsics are treated by who uses them:
///
/// - `ptr_guaranteed_cmp` compares two pointers and may answer "unknown" at
///   compile time where a run-time comparison would answer yes or no. `core`
///   uses it internally, for example in `<*const T>::is_null`, in ways that
///   either give the run-time answer or stop the evaluation, and the checks
///   `core` builds on it for unsafe preconditions are not even executed at
///   compile time.
/// - `is_val_statically_known` always returns `false` during constant
///   evaluation while LLVM may return `true` at run time; `rustc`
///   (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) implements it in
///   [`compiler/rustc_const_eval/src/const_eval/machine.rs` lines 544-548](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_const_eval/src/const_eval/machine.rs#L544-L548):
///
///   ```text
///   // The intrinsic represents whether the value is known to the optimizer (LLVM).
///   // We're not doing any optimizations here, so there is no optimizer that could know the value.
///   // (We know the value here in the machine of course, but this is the runtime of that code,
///   // not the optimization stage.)
///   sym::is_val_statically_known => ecx.write_scalar(Scalar::from_bool(false), dest)?,
///   ```
///
///   `core` uses it internally as a semantics-preserving optimization hint
///   (for example in integer `pow`).
///
/// A reference from a body of the authenticated `core` to either intrinsic is
/// therefore not reported; a reference from any other body to either
/// intrinsic or to the functions that expose `ptr_guaranteed_cmp`'s "unknown"
/// ([`is_core_guaranteed_cmp_api`]) is. This is a modeling choice: it trusts
/// `core` to keep its own compile-time and run-time behavior consistent, as
/// it already has to for the `const_eval_select` calls that are invisible in
/// its compiled MIR.
fn check_def_identity(
    tcx: TyCtxt<'_>,
    owner_path: &str,
    target: DefId,
    summary: &mut CtfeBodySummary,
) {
    if is_panic_location_item(tcx, target) {
        summary.violations.push(CtfeViolation::new(
            CtfeViolationKind::CtfePanicLocationType,
            def_path(tcx, target),
            format!(
                "compile-time body `{owner_path}` refers to `{}`; caller locations depend on \
                 build paths and source layout",
                def_path(tcx, target),
            ),
        ));
    }
    if let Some(intr) = tcx.intrinsic(target)
        && is_forbidden_ctfe_intrinsic(intr.name)
        && !(matches!(
            intr.name,
            sym::ptr_guaranteed_cmp | sym::is_val_statically_known
        ) && summary.in_trusted_core)
    {
        summary.violations.push(CtfeViolation::new(
            CtfeViolationKind::CtfeForbiddenIntrinsic,
            intr.name.as_str(),
            format!(
                "compile-time body `{owner_path}` refers to intrinsic `{}`, whose result \
                 depends on the build rather than on the program",
                intr.name,
            ),
        ));
    }
    if !summary.in_trusted_core && is_core_guaranteed_cmp_api(tcx, target) {
        summary.violations.push(CtfeViolation::new(
            CtfeViolationKind::CtfeForbiddenIntrinsic,
            sym::ptr_guaranteed_cmp.as_str(),
            format!(
                "compile-time body `{owner_path}` refers to `{}`, which answers \"unknown\" \
                 at compile time where a run-time comparison would not",
                def_path(tcx, target),
            ),
        ));
    }
    if !is_exempt_core_tracked_helper(tcx, target) && def_requires_caller_location(tcx, target) {
        summary.violations.push(CtfeViolation::new(
            CtfeViolationKind::CtfeTrackCaller,
            def_path(tcx, target),
            format!(
                "compile-time body `{owner_path}` refers to `#[track_caller]` item `{}`; \
                 caller locations depend on build paths and source layout",
                def_path(tcx, target),
            ),
        ));
    }
}

/// Scans the types, function items, closures, and unevaluated constants that
/// occur in `iter` (the walk of a type or of generic arguments).
fn scan_walk<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_path: &str,
    iter: impl Iterator<Item = ty::GenericArg<'tcx>>,
    summary: &mut CtfeBodySummary,
) {
    for arg in iter {
        if let Some(inner_ty) = arg.as_type() {
            match *inner_ty.kind() {
                ty::Adt(adt, _) => {
                    summary.needs_post_analysis_resolve = true;
                    if is_panic_location_item(tcx, adt.did()) {
                        summary.violations.push(CtfeViolation::new(
                            CtfeViolationKind::CtfePanicLocationType,
                            def_path(tcx, adt.did()),
                            format!(
                                "compile-time body `{owner_path}` mentions the type \
                                 `core::panic::Location`; caller locations depend on build paths \
                                 and source layout",
                            ),
                        ));
                    }
                }
                ty::FnDef(did, args) => {
                    if tcx.trait_of_assoc(did).is_some()
                        || tcx.is_lang_item(did, LangItem::DropGlue)
                        || !args.is_empty()
                    {
                        summary.needs_post_analysis_resolve = true;
                    }
                    check_def_identity(tcx, owner_path, did, summary);
                    summary.callees.push(BodyKey::new(did, None));
                }
                ty::Closure(did, _) => {
                    check_def_identity(tcx, owner_path, did, summary);
                    summary.callees.push(BodyKey::new(did, None));
                }
                ty::Alias(..) => {
                    summary.needs_post_analysis_resolve = true;
                }
                _ => {}
            }
        } else if let Some(ct) = arg.as_const()
            && let ty::ConstKind::Unevaluated(uv) = ct.kind()
        {
            if tcx.trait_of_assoc(uv.def).is_some() {
                summary.needs_post_analysis_resolve = true;
            }
            summary.callees.push(BodyKey::new(uv.def, None));
        }
    }
}

fn scan_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_path: &str,
    root_ty: ty::Ty<'tcx>,
    summary: &mut CtfeBodySummary,
) {
    scan_walk(tcx, owner_path, root_ty.walk(), summary);
}

fn scan_generic_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_path: &str,
    args: ty::GenericArgsRef<'tcx>,
    summary: &mut CtfeBodySummary,
) {
    for arg in args.iter() {
        scan_walk(tcx, owner_path, arg.walk(), summary);
    }
}

/// Scans the global allocations reachable from `stack` through pointers.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) defines what a
/// constant's pointer can point at
/// ([`compiler/rustc_middle/src/mir/interpret/mod.rs` lines 254-270](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/mir/interpret/mod.rs#L254-L270)):
///
/// ```text
/// pub enum GlobalAlloc<'tcx> {
///     /// The alloc ID is used as a function pointer.
///     Function { instance: Instance<'tcx> },
///     /// This alloc ID points to a symbolic (not-reified) vtable.
///     /// We remember the full dyn type, not just the principal trait, so that
///     /// const-eval and Miri can detect UB due to invalid transmutes of
///     /// `dyn Trait` types.
///     VTable(Ty<'tcx>, &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>),
///     /// The alloc ID points to a "lazy" static variable that did not get computed (yet).
///     /// This is also used to break the cycle in recursive statics.
///     Static(DefId),
///     /// The alloc ID points to memory.
///     Memory(ConstAllocation<'tcx>),
///     /// The first pointer-sized segment of a type id. On 64 bit systems, the 128 bit type id
///     /// is split into two segments, on 32 bit systems there are 4 segments, and so on.
///     TypeId { ty: Ty<'tcx> },
/// }
/// ```
///
/// Each variant maps to one rule: `Memory` is followed through its own
/// pointers; `Static` is a `CtfeStaticRef` unless `allow_static_refs`;
/// `TypeId` and `VTable` are refused; `Function` is scanned like a
/// reference to the function item, and a pointer to a `#[track_caller]`
/// function is refused even for the `core` helpers that may be called
/// directly, because the pointer's shim fixes the location of the coercion
/// as the caller.
fn scan_alloc_ids<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_path: &str,
    mut stack: Vec<AllocId>,
    allow_static_refs: bool,
    summary: &mut CtfeBodySummary,
) {
    let mut visited = BTreeSet::new();
    while let Some(alloc_id) = stack.pop() {
        if !visited.insert(alloc_id) {
            continue;
        }
        match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Memory(mem) => {
                stack.extend(
                    mem.inner()
                        .provenance()
                        .ptrs()
                        .iter()
                        .map(|(_, p)| p.alloc_id()),
                );
            }
            GlobalAlloc::Static(did) => {
                if !allow_static_refs {
                    summary.violations.push(CtfeViolation::new(
                        CtfeViolationKind::CtfeStaticRef,
                        def_path(tcx, did),
                        format!(
                            "`{owner_path}` refers to static `{}`; only a `static` \
                             initializer may refer to a static",
                            def_path(tcx, did),
                        ),
                    ));
                }
            }
            GlobalAlloc::TypeId { ty } => {
                summary.violations.push(CtfeViolation::new(
                    CtfeViolationKind::CtfeTypeIdAlloc,
                    format!("{ty}"),
                    format!(
                        "`{owner_path}` holds the type identity of `{ty}`, a hash that \
                         depends on the compiler build",
                    ),
                ));
            }
            GlobalAlloc::VTable(ty, _) => {
                summary.violations.push(CtfeViolation::new(
                    CtfeViolationKind::CtfeVtableAlloc,
                    format!("{ty}"),
                    format!("`{owner_path}` holds a pointer to a vtable of `{ty}`"),
                ));
            }
            GlobalAlloc::Function { instance } => {
                scan_generic_args(tcx, owner_path, instance.args, summary);
                let did = instance.def_id();
                check_def_identity(tcx, owner_path, did, summary);
                if instance.def.requires_caller_location(tcx)
                    || def_requires_caller_location(tcx, did)
                {
                    summary.violations.push(CtfeViolation::new(
                        CtfeViolationKind::CtfeFnPtrTrackCaller,
                        def_path(tcx, did),
                        format!(
                            "`{owner_path}` holds a function pointer to `#[track_caller]` \
                             item `{}`",
                            def_path(tcx, did),
                        ),
                    ));
                }
                summary.callees.push(BodyKey::new(did, None));
            }
        }
    }
}

fn scan_const_val<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_path: &str,
    val: ConstValue,
    allow_static_refs: bool,
    summary: &mut CtfeBodySummary,
) {
    let stack = match val {
        ConstValue::ZeroSized | ConstValue::Scalar(Scalar::Int(_)) => return,
        ConstValue::Scalar(Scalar::Ptr(ptr, _)) => {
            vec![ptr.prov_and_relative_offset().0.alloc_id()]
        }
        ConstValue::Indirect { alloc_id, .. } | ConstValue::Slice { alloc_id, .. } => {
            vec![alloc_id]
        }
    };
    scan_alloc_ids(tcx, owner_path, stack, allow_static_refs, summary);
}

fn scan_const_allocation<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_path: &str,
    alloc: ConstAllocation<'tcx>,
    allow_static_refs: bool,
    summary: &mut CtfeBodySummary,
) {
    let stack: Vec<AllocId> = alloc
        .inner()
        .provenance()
        .ptrs()
        .iter()
        .map(|(_, prov)| prov.alloc_id())
        .collect();
    if !stack.is_empty() {
        scan_alloc_ids(tcx, owner_path, stack, allow_static_refs, summary);
    }
}

/// Whether the `Unsize` coercion from `src` to `dst` can produce a pointer
/// to a trait object.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) records an unsizing
/// coercion in MIR only by its target type
/// ([`compiler/rustc_middle/src/ty/adjustment.rs` lines 29-39](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/ty/adjustment.rs#L29-L39)):
///
/// ```text
/// /// Unsize a pointer/reference value, e.g., `&[T; n]` to
/// /// `&[T]`. Note that the source could be a thin or wide pointer.
/// /// This will do things like convert thin pointers to wide
/// /// pointers, or convert structs containing thin pointers to
/// /// structs containing wide pointers, or convert between wide
/// /// pointers. We don't store the details of how the transform is
/// /// done (in fact, we don't know that, because it might depend on
/// /// the precise type parameters). We just store the target
/// /// type. Codegen backends and miri figure out what has to be done
/// /// based on the precise source/target type at hand.
/// Unsize,
/// ```
///
/// So the function has to find the pointee that changes by walking source
/// and target in lockstep. It unwraps references, raw pointers, pattern
/// types, tuples, and structs. Pattern types matter because
/// `core::ptr::NonNull<T>` is one on this toolchain
/// ([`library/core/src/ptr/non_null.rs` lines 74-76](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/library/core/src/ptr/non_null.rs#L74-L76)):
///
/// ```text
/// pub struct NonNull<T: PointeeSized> {
///     pointer: crate::pattern_type!(*const T is !null),
/// }
/// ```
///
/// For a struct every field is compared, not only the last one: a smart
/// pointer such as `struct P<T: ?Sized> { ptr: *const T, _m: PhantomData<T> }`
/// carries the pointer in its first field.
///
/// The answer is `false` only where the walk proves that no trait object is
/// introduced: the two types are equal, or the pointee goes from an array to
/// a slice (even a slice of trait objects: the elements are not coerced).
/// A trait object on the target side is `true`. Every shape the walk does
/// not recognize (type parameters, projections, enums, a nesting deeper
/// than `depth`) is also `true`: the caller refuses the coercion, which is
/// the safe direction.
fn unsize_introduces_dynamic<'tcx>(
    tcx: TyCtxt<'tcx>,
    src: ty::Ty<'tcx>,
    dst: ty::Ty<'tcx>,
    depth: usize,
) -> bool {
    if src == dst {
        return false;
    }
    if depth == 0 {
        return true;
    }
    match (src.kind(), dst.kind()) {
        (_, ty::Dynamic(..)) => true,
        (ty::Array(..), ty::Slice(..)) => false,
        (ty::Ref(_, a, _), ty::Ref(_, b, _))
        | (ty::Ref(_, a, _), ty::RawPtr(b, _))
        | (ty::RawPtr(a, _), ty::RawPtr(b, _))
        | (ty::Pat(a, _), ty::Pat(b, _)) => unsize_introduces_dynamic(tcx, *a, *b, depth - 1),
        (ty::Tuple(a), ty::Tuple(b)) if a.len() == b.len() => a
            .iter()
            .zip(b.iter())
            .any(|(x, y)| unsize_introduces_dynamic(tcx, x, y, depth - 1)),
        (ty::Adt(def_a, args_a), ty::Adt(def_b, args_b))
            if def_a.did() == def_b.did() && def_a.is_struct() =>
        {
            def_a.non_enum_variant().fields.iter().any(|field| {
                // `FieldDef::ty` returns `Unnormalized<TyCtxt, Ty>` on this
                // toolchain. The comparison below is structural and needs
                // no normalized type: an unnormalized projection that
                // differs between the two sides is an unrecognized shape
                // and is reported.
                let a = field.ty(tcx, args_a).skip_normalization();
                let b = field.ty(tcx, args_b).skip_normalization();
                unsize_introduces_dynamic(tcx, a, b, depth - 1)
            })
        }
        _ => true,
    }
}

fn check_fn_pointer_coercion_def(
    tcx: TyCtxt<'_>,
    owner_path: &str,
    did: DefId,
    summary: &mut CtfeBodySummary,
) {
    // Not limited to non-exempt functions: a pointer to
    // `Option::<T>::unwrap` calls it through a shim that reports the
    // coercion site as the caller.
    if def_requires_caller_location(tcx, did) {
        summary.violations.push(CtfeViolation::new(
            CtfeViolationKind::CtfeFnPtrTrackCaller,
            def_path(tcx, did),
            format!(
                "compile-time body `{owner_path}` turns `#[track_caller]` item `{}` into a \
                 function pointer",
                def_path(tcx, did),
            ),
        ));
    }
}

/// Visitor that summarizes one MIR body: what it refers to that the guard
/// refuses, and which other bodies it can reach.
struct CtfeMirScanner<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    owner_path: &'a str,
    body: &'a mir::Body<'tcx>,
    summary: CtfeBodySummary,
}

impl<'tcx> CtfeMirScanner<'_, 'tcx> {
    fn scan_mir_const(&mut self, constant: mir::Const<'tcx>) {
        scan_ty(self.tcx, self.owner_path, constant.ty(), &mut self.summary);
        match constant {
            mir::Const::Val(cv, _) => {
                // Record `CtfeStaticRef` unconditionally here so that
                // `collect_bfs_violations` is the sole place that exempts
                // static-to-static references (only on `static_roots` whose
                // summary has `is_static_initializer == true`).
                scan_const_val(self.tcx, self.owner_path, cv, false, &mut self.summary);
            }
            mir::Const::Unevaluated(uv, _) => {
                if self.tcx.trait_of_assoc(uv.def).is_some() || !uv.args.is_empty() {
                    self.summary.needs_post_analysis_resolve = true;
                }
                scan_generic_args(self.tcx, self.owner_path, uv.args, &mut self.summary);
                self.summary
                    .callees
                    .push(BodyKey::new(uv.def, uv.promoted.map(|p| p.as_u32())));
            }
            mir::Const::Ty(_, ct) => {
                scan_walk(self.tcx, self.owner_path, ct.walk(), &mut self.summary);
            }
        }
    }

    fn check_fn_pointer_coercion(&mut self, did: DefId) {
        check_fn_pointer_coercion_def(self.tcx, self.owner_path, did, &mut self.summary);
    }
}

impl<'tcx> MirVisitor<'tcx> for CtfeMirScanner<'_, 'tcx> {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>, _ctx: mir::visit::TyContext) {
        scan_ty(self.tcx, self.owner_path, ty, &mut self.summary);
    }

    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, location: mir::Location) {
        self.scan_mir_const(constant.const_);
        // Also run the default traversal, which visits the constant's type
        // through `visit_ty`. Without it a visitor that overrides this
        // method sees none of the types inside constant operands.
        self.super_const_operand(constant, location);
    }

    fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
        match rvalue {
            mir::Rvalue::ThreadLocalRef(did) => {
                self.summary.violations.push(CtfeViolation::new(
                    CtfeViolationKind::CtfeThreadLocalRef,
                    def_path(self.tcx, *did),
                    format!(
                        "compile-time body `{}` refers to thread-local `{}`",
                        self.owner_path,
                        def_path(self.tcx, *did),
                    ),
                ));
            }
            mir::Rvalue::Cast(mir::CastKind::PointerCoercion(coercion, _), operand, target_ty) => {
                let source_ty = operand.ty(self.body, self.tcx);
                match coercion {
                    PointerCoercion::ReifyFnPointer(_) => {
                        if let ty::FnDef(did, _) = *source_ty.kind() {
                            if self.tcx.trait_of_assoc(did).is_some() {
                                self.summary.needs_post_analysis_resolve = true;
                            }
                            self.check_fn_pointer_coercion(did);
                        }
                    }
                    PointerCoercion::ClosureFnPointer(_) => {
                        if let ty::Closure(did, _) = *source_ty.kind() {
                            self.check_fn_pointer_coercion(did);
                        }
                    }
                    PointerCoercion::Unsize => {
                        if unsize_introduces_dynamic(
                            self.tcx,
                            source_ty,
                            *target_ty,
                            UNSIZE_DEPTH_LIMIT,
                        ) {
                            self.summary.violations.push(CtfeViolation::new(
                                CtfeViolationKind::CtfeVtableUnsize,
                                format!("{target_ty}"),
                                format!(
                                    "compile-time body `{}` coerces `{source_ty}` to \
                                     `{target_ty}`, which needs a vtable",
                                    self.owner_path,
                                ),
                            ));
                        }
                    }
                    PointerCoercion::UnsafeFnPointer
                    | PointerCoercion::MutToConstPointer
                    | PointerCoercion::ArrayToPointer => {}
                }
            }
            _ => {}
        }
        self.super_rvalue(rvalue, location);
    }

    fn visit_terminator(&mut self, terminator: &mir::Terminator<'tcx>, location: mir::Location) {
        match &terminator.kind {
            mir::TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                // Look at the type of the callee operand rather than only at
                // constant operands: the callee can also be a local of
                // function-item type.
                let func_ty = func.ty(self.body, self.tcx);
                if let ty::FnDef(callee, callee_args) = *func_ty.kind() {
                    if is_exempt_ctfe_diverging_panic_hook(self.tcx, callee, target.is_none()) {
                        scan_generic_args(
                            self.tcx,
                            self.owner_path,
                            callee_args,
                            &mut self.summary,
                        );
                        for arg in args {
                            self.visit_operand(&arg.node, location);
                        }
                        self.visit_place(
                            destination,
                            PlaceContext::MutatingUse(MutatingUseContext::Call),
                            location,
                        );
                        return;
                    }
                    if self.tcx.trait_of_assoc(callee).is_some()
                        || self.tcx.is_lang_item(callee, LangItem::DropGlue)
                        || !callee_args.is_empty()
                    {
                        self.summary.needs_post_analysis_resolve = true;
                    }
                    check_def_identity(self.tcx, self.owner_path, callee, &mut self.summary);
                    self.summary.callees.push(BodyKey::new(callee, None));
                }
            }
            mir::TerminatorKind::Drop { .. } => {
                self.summary.needs_post_analysis_resolve = true;
            }
            _ => {}
        }
        self.super_terminator(terminator, location);
    }
}

/// Summarizes `body`, the MIR of `owner_def` (or, when `is_promoted` is
/// `true`, one of its promoted constants).
///
/// For non-promoted compile-time bodies (`const`, `static`, `const fn`,
/// `const` closures, and shims), `owner_def` itself is checked via
/// [`check_def_identity`] so uncalled `#[track_caller] pub const fn` items,
/// inherent `#[track_caller] const fn` methods, `const trait` defaults, and
/// cached `mir_for_ctfe` bodies cannot bypass call-site checks. Promoted
/// fragments are excluded from checking `owner_def` because an ordinary
/// run-time `#[track_caller] fn` may own innocent promoted literals.
fn summarize_mir_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def: DefId,
    body: &mir::Body<'tcx>,
    is_static_initializer: bool,
    is_promoted: bool,
) -> CtfeBodySummary {
    let owner_path = def_path(tcx, owner_def);
    let mut summary = CtfeBodySummary {
        is_static_initializer,
        in_trusted_core: is_trusted_core_crate(tcx, owner_def),
        path: owner_path.clone(),
        ..CtfeBodySummary::default()
    };
    if !is_promoted {
        check_def_identity(tcx, &owner_path, owner_def, &mut summary);
    }
    let mut scanner = CtfeMirScanner {
        tcx,
        owner_path: &owner_path,
        body,
        summary,
    };
    scanner.visit_body(body);
    if let Some(required_consts) = body.required_consts.as_deref() {
        for req in required_consts {
            scanner.scan_mir_const(req.const_);
        }
    }
    let mut summary = scanner.summary;
    summary.callees.sort();
    summary.callees.dedup();
    summary.violations.sort();
    summary.violations.dedup();
    summary
}

/// Resolves a trait associated function or constant `(did, raw_args)` to its
/// concrete implementation definition in `owner_def`'s post-analysis typing
/// environment, if one can be determined statically.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) accepts only function,
/// static, and constant definition kinds in `Instance::try_resolve`
/// ([`compiler/rustc_middle/src/ty/instance.rs` lines 500-521](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/ty/instance.rs#L500-L521)):
///
/// ```text
/// pub fn try_resolve(
///     tcx: TyCtxt<'tcx>,
///     typing_env: ty::TypingEnv<'tcx>,
///     def_id: DefId,
///     args: GenericArgsRef<'tcx>,
/// ) -> Result<Option<Instance<'tcx>>, ErrorGuaranteed> {
///     assert_matches!(
///         tcx.def_kind(def_id),
///         DefKind::Fn
///             | DefKind::AssocFn
///             | DefKind::Const { .. }
///             | DefKind::AssocConst { .. }
///             | DefKind::AnonConst
///             | DefKind::InlineConst
///             | DefKind::Static { .. }
///             | DefKind::Ctor(_, CtorKind::Fn)
///             | DefKind::Closure
///             | DefKind::SyntheticCoroutineBody,
///         "`Instance::try_resolve` should only be used to resolve instances of \
///         functions, statics, and consts; to resolve associated types, use \
///         `try_normalize_erasing_regions`."
///     );
/// ```
///
/// This helper runs only after analysis, from [`drain_worklist`], on a body
/// whose MIR is already cached, so trait selection cannot form a query
/// cycle with `mir_for_ctfe`. It is not always outside a query, though:
/// when the scan follows a late evaluation
/// ([`drain_post_analysis_if_idle`]) it runs inside the provider of the
/// evaluation query that just finished. Should trait selection ever ask
/// for that same evaluation, the compiler reports a query cycle as an
/// error, and the session fails without publishing a manifest. No such
/// cycle has been observed. It returns `None`
/// when `did` is not a trait associated function or constant, when arguments
/// contain escaping bound variables, inference variables, or errors, or when
/// resolution stays on `did` itself.
fn resolve_trait_assoc<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def: DefId,
    did: DefId,
    raw_args: ty::GenericArgsRef<'tcx>,
) -> Option<ty::Instance<'tcx>> {
    tcx.trait_of_assoc(did)?;
    if !matches!(
        tcx.def_kind(did),
        DefKind::AssocFn | DefKind::AssocConst { .. }
    ) {
        return None;
    }
    let erased = tcx.erase_and_anonymize_regions(raw_args);
    if erased.has_escaping_bound_vars()
        || erased.has_non_region_infer()
        || erased.references_error()
    {
        return None;
    }
    let resolve_env = if !erased.has_non_region_param() {
        TypingEnv::fully_monomorphized()
    } else {
        TypingEnv::post_analysis(tcx, owner_def)
    };
    let norm_args = tcx
        .try_normalize_erasing_regions(resolve_env, ty::Unnormalized::new_wip(erased))
        .unwrap_or(erased);
    if norm_args.has_escaping_bound_vars()
        || norm_args.has_non_region_infer()
        || norm_args.references_error()
    {
        return None;
    }
    let inst = ty::Instance::try_resolve(tcx, resolve_env, did, norm_args)
        .ok()
        .flatten()?;
    (inst.def_id() != did).then_some(inst)
}

fn instantiate_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    body_def: DefId,
    substs: Option<ty::GenericArgsRef<'tcx>>,
    raw_args: ty::GenericArgsRef<'tcx>,
) -> ty::GenericArgsRef<'tcx> {
    if let Some(s) = substs
        && s.len() == tcx.generics_of(body_def).count()
        && !raw_args.has_escaping_bound_vars()
    {
        ty::EarlyBinder::bind(raw_args)
            .instantiate(tcx, s)
            .skip_normalization()
    } else {
        raw_args
    }
}

fn instantiate_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    body_def: DefId,
    substs: Option<ty::GenericArgsRef<'tcx>>,
    raw_ty: ty::Ty<'tcx>,
) -> ty::Ty<'tcx> {
    if let Some(s) = substs
        && s.len() == tcx.generics_of(body_def).count()
        && !raw_ty.has_escaping_bound_vars()
    {
        ty::EarlyBinder::bind(raw_ty)
            .instantiate(tcx, s)
            .skip_normalization()
    } else {
        raw_ty
    }
}

/// Whether `args` specializes at least one type or const parameter to a
/// non-parameter argument (making an instantiated scan strictly more
/// informative than scanning the callee uninstantiated).
fn args_have_non_param_specialization<'tcx>(args: ty::GenericArgsRef<'tcx>) -> bool {
    args.iter().any(|arg| {
        arg.as_type()
            .is_some_and(|ty| !matches!(ty.kind(), ty::Param(_)))
            || arg
                .as_const()
                .is_some_and(|ct| !matches!(ct.kind(), ty::ConstKind::Param(_)))
    })
}

/// Post-analysis MIR visitor that resolves statically determinable trait
/// implementations (calls, associated constants, and function-pointer
/// coercions) and `const Drop` destructors reachable from a compile-time body,
/// including through polymorphic helper calls specialized with concrete
/// arguments.
///
/// Unmonomorphized generic `const { ... }` blocks and uncalled `const fn`
/// items are never executed by the interpreter in the defining crate, so
/// [`CtfeMirScanner`] sees only trait declarations (`Tr::f`, `HasConst::C`),
/// generic wrapper calls (`call_tr::<u8>()`), and composite local/drop types
/// (`Wrapper`). Running this visitor from [`drain_worklist`] after analysis,
/// on bodies whose MIR is already cached, closes those edges up to
/// [`INSTANTIATED_SCAN_DEPTH_LIMIT`] hops and [`INSTANTIATED_SCAN_BUDGET`]
/// instantiated scans per root body. [`resolve_trait_assoc`] describes the one
/// case in which it runs inside a query provider and what a query cycle would
/// lead to there.
struct CtfePostAnalysisResolver<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    /// Root body whose `param_env` owns any remaining generic parameters in
    /// `substs`.
    root_env_def: DefId,
    /// Definition owning the MIR `body` currently being walked.
    body_def: DefId,
    owner_path: &'a str,
    body: &'a mir::Body<'tcx>,
    substs: Option<ty::GenericArgsRef<'tcx>>,
    summary: CtfeBodySummary,
    visited_drop_tys: HashSet<ty::Ty<'tcx>>,
    instantiated_callees: Vec<(BodyKey, ty::GenericArgsRef<'tcx>)>,
}

impl<'tcx> CtfePostAnalysisResolver<'_, 'tcx> {
    fn maybe_enqueue_instantiated(
        &mut self,
        target_key: BodyKey,
        effective_args: ty::GenericArgsRef<'tcx>,
    ) {
        let target_def = target_key.def_id();
        if self.tcx.intrinsic(target_def).is_some() {
            return;
        }
        if target_key.promoted.is_none()
            && (!has_ctfe_mir(self.tcx, target_def)
                || trivial_const_value(self.tcx, target_def).is_some())
        {
            return;
        }
        let erased = self.tcx.erase_and_anonymize_regions(effective_args);
        if erased.is_empty()
            || erased.len() != self.tcx.generics_of(target_def).count()
            || erased.has_escaping_bound_vars()
            || erased.has_non_region_infer()
            || erased.references_error()
            || !args_have_non_param_specialization(erased)
        {
            return;
        }
        self.instantiated_callees.push((target_key, erased));
    }

    fn resolve_walk(&mut self, iter: impl Iterator<Item = ty::GenericArg<'tcx>>) {
        for arg in iter {
            if let Some(inner_ty) = arg.as_type()
                && let ty::FnDef(did, raw_args) = *inner_ty.kind()
            {
                let args = instantiate_args(self.tcx, self.body_def, self.substs, raw_args);
                if let Some(inst) = resolve_trait_assoc(self.tcx, self.root_env_def, did, args) {
                    let resolved = inst.def_id();
                    check_def_identity(self.tcx, self.owner_path, resolved, &mut self.summary);
                    self.summary.callees.push(BodyKey::new(resolved, None));
                    self.maybe_enqueue_instantiated(BodyKey::new(resolved, None), inst.args);
                } else {
                    self.maybe_enqueue_instantiated(BodyKey::new(did, None), args);
                }
            } else if let Some(ct) = arg.as_const()
                && let ty::ConstKind::Unevaluated(uv) = ct.kind()
            {
                let args = instantiate_args(self.tcx, self.body_def, self.substs, uv.args);
                if let Some(inst) = resolve_trait_assoc(self.tcx, self.root_env_def, uv.def, args) {
                    let resolved = inst.def_id();
                    self.summary.callees.push(BodyKey::new(resolved, None));
                    self.maybe_enqueue_instantiated(BodyKey::new(resolved, None), inst.args);
                } else {
                    self.maybe_enqueue_instantiated(BodyKey::new(uv.def, None), args);
                }
            }
        }
    }

    fn resolve_mir_const(&mut self, constant: mir::Const<'tcx>) {
        match constant {
            mir::Const::Val(..) => {}
            mir::Const::Unevaluated(uv, _) => {
                let args = instantiate_args(self.tcx, self.body_def, self.substs, uv.args);
                let promoted = uv.promoted.map(|p| p.as_u32());
                if uv.promoted.is_none()
                    && let Some(inst) =
                        resolve_trait_assoc(self.tcx, self.root_env_def, uv.def, args)
                {
                    let resolved = inst.def_id();
                    self.summary.callees.push(BodyKey::new(resolved, None));
                    self.maybe_enqueue_instantiated(BodyKey::new(resolved, None), inst.args);
                } else {
                    self.maybe_enqueue_instantiated(BodyKey::new(uv.def, promoted), args);
                }
                for arg in uv.args.iter() {
                    self.resolve_walk(arg.walk());
                }
            }
            mir::Const::Ty(_, ct) => {
                self.resolve_walk(ct.walk());
            }
        }
    }

    /// Walks owned composite types reachable from `root_ty` for `const Drop`
    /// implementations (`AdtDef::destructor` with compile-time MIR).
    ///
    /// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) exposes an ADT's
    /// `Drop` implementation through `AdtDef::destructor`
    /// ([`compiler/rustc_middle/src/ty/adt.rs` lines 735-737](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/ty/adt.rs#L735-L737)):
    ///
    /// ```text
    /// pub fn destructor(self, tcx: TyCtxt<'tcx>) -> Option<Destructor> {
    ///     tcx.adt_destructor(self.did())
    /// }
    /// ```
    ///
    /// Ordinary (non-`const`) `Drop` implementations cannot run during CTFE
    /// and are skipped (`!has_ctfe_mir`). References, raw pointers, unions,
    /// `ManuallyDrop`, and `PhantomData` do not drop their inner types and
    /// stop the descent.
    fn scan_const_drop_ty(&mut self, root_ty: ty::Ty<'tcx>) {
        self.scan_const_drop_ty_inner(root_ty, DROP_WALK_DEPTH_LIMIT);
    }

    fn scan_const_drop_ty_inner(&mut self, root_ty: ty::Ty<'tcx>, depth: usize) {
        if !self.visited_drop_tys.insert(root_ty) {
            return;
        }
        if depth == 0 {
            // Giving up in silence would let a deeply nested type hide a
            // destructor; the nesting is reported instead.
            self.summary.violations.push(CtfeViolation::new(
                CtfeViolationKind::GuardAuditIncomplete,
                self.owner_path,
                format!(
                    "a type that compile-time body `{}` owns nests more than \
                     {DROP_WALK_DEPTH_LIMIT} types deep; the destructors below that depth were \
                     not checked",
                    self.owner_path,
                ),
            ));
            return;
        }
        let ty = if matches!(root_ty.kind(), ty::Alias(..))
            && !root_ty.has_escaping_bound_vars()
            && !root_ty.has_non_region_infer()
            && !root_ty.references_error()
        {
            let erased = self.tcx.erase_and_anonymize_regions(root_ty);
            let env = if !erased.has_non_region_param() {
                TypingEnv::fully_monomorphized()
            } else {
                TypingEnv::post_analysis(self.tcx, self.root_env_def)
            };
            self.tcx
                .try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(erased))
                .unwrap_or(root_ty)
        } else {
            root_ty
        };
        if ty != root_ty && !self.visited_drop_tys.insert(ty) {
            return;
        }
        match *ty.kind() {
            ty::Adt(adt, adt_args) => {
                if let Some(dtor) = adt.destructor(self.tcx)
                    && has_ctfe_mir(self.tcx, dtor.did)
                {
                    check_def_identity(self.tcx, self.owner_path, dtor.did, &mut self.summary);
                    self.summary.callees.push(BodyKey::new(dtor.did, None));
                }
                if !adt.is_manually_drop() && !adt.is_phantom_data() && !adt.is_union() {
                    for variant in adt.variants() {
                        for field in &variant.fields {
                            let field_ty = field.ty(self.tcx, adt_args).skip_normalization();
                            self.scan_const_drop_ty_inner(field_ty, depth - 1);
                        }
                    }
                }
            }
            ty::Tuple(elems) => {
                for elem in elems.iter() {
                    self.scan_const_drop_ty_inner(elem, depth - 1);
                }
            }
            ty::Array(elem, _) | ty::Slice(elem) | ty::Pat(elem, _) => {
                self.scan_const_drop_ty_inner(elem, depth - 1);
            }
            ty::Closure(_, args) => {
                self.scan_const_drop_ty_inner(args.as_closure().tupled_upvars_ty(), depth - 1);
            }
            ty::CoroutineClosure(_, args) => {
                self.scan_const_drop_ty_inner(
                    args.as_coroutine_closure().tupled_upvars_ty(),
                    depth - 1,
                );
            }
            ty::Coroutine(_, args) => {
                self.scan_const_drop_ty_inner(args.as_coroutine().tupled_upvars_ty(), depth - 1);
            }
            _ => {}
        }
    }
}

impl<'tcx> MirVisitor<'tcx> for CtfePostAnalysisResolver<'_, 'tcx> {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>, _ctx: mir::visit::TyContext) {
        self.resolve_walk(ty.walk());
    }

    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, location: mir::Location) {
        self.resolve_mir_const(constant.const_);
        self.super_const_operand(constant, location);
    }

    fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
        if let mir::Rvalue::Cast(
            mir::CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _),
            operand,
            _,
        ) = rvalue
        {
            let source_ty = operand.ty(self.body, self.tcx);
            if let ty::FnDef(did, raw_args) = *source_ty.kind() {
                let args = instantiate_args(self.tcx, self.body_def, self.substs, raw_args);
                if let Some(inst) = resolve_trait_assoc(self.tcx, self.root_env_def, did, args) {
                    let resolved = inst.def_id();
                    check_fn_pointer_coercion_def(
                        self.tcx,
                        self.owner_path,
                        resolved,
                        &mut self.summary,
                    );
                    check_def_identity(self.tcx, self.owner_path, resolved, &mut self.summary);
                    self.summary.callees.push(BodyKey::new(resolved, None));
                    self.maybe_enqueue_instantiated(BodyKey::new(resolved, None), inst.args);
                }
            }
        }
        self.super_rvalue(rvalue, location);
    }

    fn visit_terminator(&mut self, terminator: &mir::Terminator<'tcx>, location: mir::Location) {
        match &terminator.kind {
            mir::TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                let func_ty = func.ty(self.body, self.tcx);
                if let ty::FnDef(callee, raw_callee_args) = *func_ty.kind() {
                    if is_exempt_ctfe_diverging_panic_hook(self.tcx, callee, target.is_none()) {
                        for arg in raw_callee_args.iter() {
                            self.resolve_walk(arg.walk());
                        }
                        for arg in args {
                            self.visit_operand(&arg.node, location);
                        }
                        self.visit_place(
                            destination,
                            PlaceContext::MutatingUse(MutatingUseContext::Call),
                            location,
                        );
                        return;
                    }
                    let callee_args =
                        instantiate_args(self.tcx, self.body_def, self.substs, raw_callee_args);
                    if let Some(inst) =
                        resolve_trait_assoc(self.tcx, self.root_env_def, callee, callee_args)
                    {
                        let resolved = inst.def_id();
                        check_def_identity(self.tcx, self.owner_path, resolved, &mut self.summary);
                        self.summary.callees.push(BodyKey::new(resolved, None));
                        self.maybe_enqueue_instantiated(BodyKey::new(resolved, None), inst.args);
                    } else {
                        self.maybe_enqueue_instantiated(BodyKey::new(callee, None), callee_args);
                    }
                    if self.tcx.is_lang_item(callee, LangItem::DropGlue)
                        && let Some(dropped_ty) = callee_args.types().next()
                    {
                        self.scan_const_drop_ty(dropped_ty);
                    }
                    for arg_ty in callee_args.types() {
                        self.scan_const_drop_ty(arg_ty);
                    }
                }
            }
            mir::TerminatorKind::Drop { place, .. } => {
                let raw_ty = place.ty(self.body, self.tcx).ty;
                let dropped_ty = instantiate_ty(self.tcx, self.body_def, self.substs, raw_ty);
                self.scan_const_drop_ty(dropped_ty);
            }
            _ => {}
        }
        self.super_terminator(terminator, location);
    }
}

fn fetch_ctfe_body<'tcx>(tcx: TyCtxt<'tcx>, key: BodyKey) -> Option<&'tcx mir::Body<'tcx>> {
    let def_id = key.def_id();
    match key.promoted {
        Some(idx) => promoted_bodies(tcx, def_id)?.get(mir::Promoted::from_u32(idx)),
        None => {
            if !has_ctfe_mir(tcx, def_id) || trivial_const_value(tcx, def_id).is_some() {
                return None;
            }
            Some(tcx.mir_for_ctfe(def_id))
        }
    }
}

/// Runs [`CtfePostAnalysisResolver`] on the compile-time MIR body of `key` and
/// on polymorphic callees reachable with specialized generic arguments (up to
/// [`INSTANTIATED_SCAN_DEPTH_LIMIT`] hops and [`INSTANTIATED_SCAN_BUDGET`]
/// instantiated scans), returning any additional violations and resolved
/// callees. If callees remain beyond those bounds, the body is reported as
/// incompletely audited (`GuardAuditIncomplete`).
fn resolve_body_targets<'tcx>(
    tcx: TyCtxt<'tcx>,
    key: BodyKey,
    def_id: DefId,
    owner_path: &str,
    in_trusted_core: bool,
) -> (Vec<CtfeViolation>, Vec<BodyKey>) {
    let mut all_violations = Vec::new();
    let mut all_callees = Vec::new();
    let mut pending: VecDeque<(BodyKey, Option<ty::GenericArgsRef<'tcx>>, usize)> = VecDeque::new();
    let mut seen_inst: HashSet<(BodyKey, ty::GenericArgsRef<'tcx>)> = HashSet::new();
    let mut inst_scans = 0usize;
    let mut gave_up = false;
    pending.push_back((key, None, 0));

    while let Some((cur_key, substs, depth)) = pending.pop_front() {
        let Some(body) = fetch_ctfe_body(tcx, cur_key) else {
            continue;
        };
        let cur_def = cur_key.def_id();
        let cur_path = if cur_def == def_id {
            owner_path.to_owned()
        } else {
            def_path(tcx, cur_def)
        };
        let cur_in_core = if cur_def == def_id {
            in_trusted_core
        } else {
            is_trusted_core_crate(tcx, cur_def)
        };
        let summary = CtfeBodySummary {
            in_trusted_core: cur_in_core,
            path: cur_path.clone(),
            ..CtfeBodySummary::default()
        };
        let mut resolver = CtfePostAnalysisResolver {
            tcx,
            root_env_def: def_id,
            body_def: cur_def,
            owner_path: &cur_path,
            body,
            substs,
            summary,
            visited_drop_tys: HashSet::new(),
            instantiated_callees: Vec::new(),
        };
        resolver.visit_body(body);
        if let Some(required_consts) = body.required_consts.as_deref() {
            for req in required_consts {
                resolver.resolve_mir_const(req.const_);
            }
        }
        for local in body.local_decls.iter() {
            let local_ty = instantiate_ty(tcx, cur_def, substs, local.ty);
            resolver.scan_const_drop_ty(local_ty);
        }
        all_violations.extend(resolver.summary.violations);
        all_callees.extend(resolver.summary.callees);
        for (next_key, next_args) in resolver.instantiated_callees {
            if seen_inst.contains(&(next_key, next_args)) {
                continue;
            }
            if depth >= INSTANTIATED_SCAN_DEPTH_LIMIT || inst_scans >= INSTANTIATED_SCAN_BUDGET {
                // The bounds keep this walk finite. What lies beyond them
                // was not checked, and saying nothing would let a long
                // enough chain of generic functions hide its last callee.
                gave_up = true;
                continue;
            }
            seen_inst.insert((next_key, next_args));
            inst_scans += 1;
            pending.push_back((next_key, Some(next_args), depth + 1));
        }
    }
    if gave_up {
        all_violations.push(CtfeViolation::new(
            CtfeViolationKind::GuardAuditIncomplete,
            owner_path,
            format!(
                "compile-time body `{owner_path}` reaches generic callees through more than \
                 {INSTANTIATED_SCAN_DEPTH_LIMIT} instantiations in a row or more than \
                 {INSTANTIATED_SCAN_BUDGET} in total; the callees beyond that were not checked \
                 with their generic arguments",
            ),
        ));
    }

    (all_violations, all_callees)
}

/// The violation for running `did`, a `#[track_caller]` function that is not
/// an exempt `core` helper, during constant evaluation; `None` if `did` is
/// not such a function.
fn evaluated_track_caller_violation(tcx: TyCtxt<'_>, did: DefId) -> Option<CtfeViolation> {
    if is_exempt_core_tracked_helper(tcx, did) || !def_requires_caller_location(tcx, did) {
        return None;
    }
    Some(CtfeViolation::new(
        CtfeViolationKind::CtfeTrackCaller,
        def_path(tcx, did),
        format!(
            "`#[track_caller]` item `{}` can run during constant evaluation; caller locations \
             depend on build paths and source layout",
            def_path(tcx, did),
        ),
    ))
}

// --- Query hooks ---------------------------------------------------------
//
// A hook must not start a query that can lead back to the query it wraps.
// The hooks therefore ask only for metadata and attributes (`def_kind`,
// `is_static`, `def_path_str`, `codegen_fn_attrs`, `intrinsic`,
// `global_alloc`), never for MIR or for the value of a constant.

fn record_hook_summary(summary: CtfeBodySummary, to_eval_roots: bool) {
    if summary.violations.is_empty() && summary.callees.is_empty() {
        return;
    }
    with_state(|s| {
        s.unconditional.extend(summary.violations);
        for callee in summary.callees {
            if to_eval_roots {
                s.eval_roots.insert(callee);
            } else {
                s.static_roots.insert(callee);
            }
            if !s.closed_bodies.contains(&callee) {
                s.pending_closure.insert(callee);
            }
        }
    });
}

/// What the two constant-evaluation hooks know about an evaluation before
/// it runs.
struct EvalRoot {
    key: BodyKey,
    is_static: bool,
    owner_path: String,
}

/// Shared prologue of the two constant-evaluation hooks.
///
/// A promoted constant of a `static` item belongs to that item's
/// initializer and is evaluated with the same permissions, so both count as
/// `static` evaluations. If the evaluation of a constant asks for the value
/// of a `static`, the read is reported at once: it happened.
fn begin_eval<'tcx>(
    tcx: TyCtxt<'tcx>,
    key: &ty::PseudoCanonicalInput<'tcx, GlobalId<'tcx>>,
) -> EvalRoot {
    let def_id = key.value.instance.def_id();
    let owner_path = def_path(tcx, def_id);
    let is_static = tcx.is_static(def_id);
    if is_static && in_const_eval() {
        let violation = CtfeViolation::new(
            CtfeViolationKind::CtfeStaticRead,
            owner_path.clone(),
            format!("evaluating a constant read static `{owner_path}`"),
        );
        with_state(|s| s.unconditional.insert(violation));
    }
    EvalRoot {
        key: BodyKey::new(def_id, key.value.promoted.map(|p| p.as_u32())),
        is_static,
        owner_path,
    }
}

/// Shared epilogue of the two constant-evaluation hooks, run when the
/// evaluation produced a value: records the evaluated body as a root and
/// scans the generic arguments it was evaluated with.
///
/// An evaluation that fails produces no value, so its body is not a root.
/// That matters for generic code: the capture and the compiler's own
/// optimizations try to evaluate constants whose arguments are still type
/// parameters, most such attempts end as "too generic", and their bodies
/// (`core::any::type_name::<T>`'s inline constant, say) say nothing about
/// what this crate computed. The same body evaluated later with concrete
/// arguments is a different query and comes through here again.
fn commit_eval_root<'tcx>(
    tcx: TyCtxt<'tcx>,
    key: &ty::PseudoCanonicalInput<'tcx, GlobalId<'tcx>>,
    root: &EvalRoot,
) {
    with_state(|s| {
        if root.is_static {
            s.static_roots.insert(root.key);
        } else {
            s.eval_roots.insert(root.key);
        }
        if !s.closed_bodies.contains(&root.key) {
            s.pending_closure.insert(root.key);
        }
    });
    let mut arg_summary = CtfeBodySummary::default();
    scan_generic_args(
        tcx,
        &root.owner_path,
        key.value.instance.args,
        &mut arg_summary,
    );
    record_hook_summary(arg_summary, !root.is_static);
}

fn hook_eval_alloc<'tcx>(
    tcx: TyCtxt<'tcx>,
    key: ty::PseudoCanonicalInput<'tcx, GlobalId<'tcx>>,
) -> EvalToAllocationRawResult<'tcx> {
    with_state(|s| s.hook_hits.eval_to_allocation_raw += 1);
    let root = begin_eval(tcx, &key);
    let kind = if root.is_static {
        EvalKind::Static
    } else {
        EvalKind::Const
    };
    let res = {
        let _guard = EvalGuard::enter(kind, root.key);
        (orig_providers().eval_alloc)(tcx, key)
    };
    if let Ok(const_alloc) = &res {
        commit_eval_root(tcx, &key, &root);
        let mut summary = CtfeBodySummary::default();
        scan_alloc_ids(
            tcx,
            &root.owner_path,
            vec![const_alloc.alloc_id],
            root.is_static,
            &mut summary,
        );
        record_hook_summary(summary, !root.is_static);
    }
    drain_post_analysis_if_idle(tcx);
    res
}

fn hook_eval_const_val<'tcx>(
    tcx: TyCtxt<'tcx>,
    key: ty::PseudoCanonicalInput<'tcx, GlobalId<'tcx>>,
) -> EvalToConstValueResult<'tcx> {
    with_state(|s| s.hook_hits.eval_to_const_value_raw += 1);
    let root = begin_eval(tcx, &key);
    let kind = if root.is_static {
        EvalKind::Static
    } else {
        EvalKind::Const
    };
    let res = {
        let _guard = EvalGuard::enter(kind, root.key);
        (orig_providers().eval_const_val)(tcx, key)
    };
    if let Ok(cv) = &res {
        commit_eval_root(tcx, &key, &root);
        let mut summary = CtfeBodySummary::default();
        scan_const_val(tcx, &root.owner_path, *cv, root.is_static, &mut summary);
        record_hook_summary(summary, !root.is_static);
    }
    drain_post_analysis_if_idle(tcx);
    res
}

fn hook_eval_static_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: LocalDefId,
) -> EvalStaticInitializerRawResult<'tcx> {
    let read_from_const = in_const_eval();
    let did = def_id.to_def_id();
    let owner_path = def_path(tcx, did);
    let root_key = BodyKey::new(did, None);
    with_state(|s| {
        s.hook_hits.eval_static_initializer_local += 1;
        s.static_roots.insert(root_key);
        if !s.closed_bodies.contains(&root_key) {
            s.pending_closure.insert(root_key);
        }
        if read_from_const {
            s.unconditional.insert(CtfeViolation::new(
                CtfeViolationKind::CtfeStaticRead,
                owner_path.clone(),
                format!("evaluating a constant read static `{owner_path}`"),
            ));
        }
    });
    let res = {
        let _guard = EvalGuard::enter(EvalKind::Static, root_key);
        (orig_providers().eval_static_local)(tcx, def_id)
    };
    if let Ok(alloc) = &res {
        let mut summary = CtfeBodySummary::default();
        scan_const_allocation(tcx, &owner_path, *alloc, true, &mut summary);
        record_hook_summary(summary, false);
    }
    drain_post_analysis_if_idle(tcx);
    res
}

fn hook_eval_static_extern<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> EvalStaticInitializerRawResult<'tcx> {
    let read_from_const = in_const_eval();
    let owner_path = def_path(tcx, def_id);
    let violation = read_from_const.then(|| {
        CtfeViolation::new(
            CtfeViolationKind::CtfeStaticRead,
            owner_path.clone(),
            format!("evaluating a constant read external static `{owner_path}`"),
        )
    });
    with_state(|s| {
        s.hook_hits.eval_static_initializer_extern += 1;
        s.unconditional.extend(violation);
    });
    let res = {
        let _guard = EvalGuard::enter(EvalKind::Static, BodyKey::new(def_id, None));
        (orig_providers().eval_static_extern)(tcx, def_id)
    };
    if let Ok(alloc) = &res {
        // Inspect the external static's allocation too: a local `static`
        // initializer can read an external `static` holding a `TypeId`,
        // vtable, or `#[track_caller]` function pointer and discard it.
        let mut summary = CtfeBodySummary::default();
        scan_const_allocation(tcx, &owner_path, *alloc, true, &mut summary);
        record_hook_summary(summary, false);
    }
    drain_post_analysis_if_idle(tcx);
    res
}

/// Stores the summary of a body the compiler just produced.
///
/// If an evaluation is in progress, the interpreter asked for the body. A
/// body it calls into is recorded as a root at once, whether or not the
/// evaluation later succeeds: the compiler caches the MIR, so if a later,
/// successful evaluation runs the same body, no hook sees it again. The
/// body being evaluated itself is different: every evaluation of it goes
/// through the evaluation hooks, which record it when it yields a value
/// ([`commit_eval_root`]).
fn record_mir_body_summary(key: BodyKey, summary: CtfeBodySummary) {
    let called_by_eval = in_any_ctfe_eval() && current_eval_root() != Some(key);
    let from_const = in_const_eval();
    with_state(|s| {
        s.body_summaries.insert(key, summary);
        if called_by_eval {
            if from_const {
                s.eval_roots.insert(key);
            } else {
                s.static_roots.insert(key);
            }
            if !s.closed_bodies.contains(&key) {
                s.pending_closure.insert(key);
            }
        }
    });
}

/// Reports `did` if it is a non-exempt `#[track_caller]` function whose MIR
/// the interpreter is loading during an evaluation.
///
/// The scanner checks call sites, but a call through a trait (`T::f()` in a
/// generic `const fn`, or the `Drop::drop` call inside drop glue) names the
/// trait method, not the implementation that runs. The implementation only
/// becomes visible when the interpreter loads its body, which is here.
fn check_evaluated_track_caller(tcx: TyCtxt<'_>, did: DefId) {
    if !in_any_ctfe_eval() {
        return;
    }
    if let Some(violation) = evaluated_track_caller_violation(tcx, did) {
        with_state(|s| s.unconditional.insert(violation));
    }
}

fn hook_mir_for_ctfe_local<'tcx>(tcx: TyCtxt<'tcx>, def_id: LocalDefId) -> &'tcx mir::Body<'tcx> {
    with_state(|s| s.hook_hits.mir_for_ctfe_local += 1);
    let body = (orig_providers().mir_for_ctfe_local)(tcx, def_id);
    let did = def_id.to_def_id();
    check_evaluated_track_caller(tcx, did);
    let summary = summarize_mir_body(tcx, did, body, tcx.is_static(did), false);
    record_mir_body_summary(BodyKey::new(did, None), summary);
    body
}

fn hook_mir_for_ctfe_extern<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> &'tcx mir::Body<'tcx> {
    with_state(|s| s.hook_hits.mir_for_ctfe_extern += 1);
    let body = (orig_providers().mir_for_ctfe_extern)(tcx, def_id);
    check_evaluated_track_caller(tcx, def_id);
    let summary = summarize_mir_body(tcx, def_id, body, tcx.is_static(def_id), false);
    record_mir_body_summary(BodyKey::new(def_id, None), summary);
    body
}

fn record_promoted_summaries<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
    bodies: &'tcx IndexVec<mir::Promoted, mir::Body<'tcx>>,
) {
    if bodies.is_empty() {
        return;
    }
    let active_eval = in_any_ctfe_eval();
    let evaluated_now = current_eval_root();
    let is_static_init = tcx.is_static(did);
    let from_const = in_const_eval() && !is_static_init;
    let summaries: Vec<(BodyKey, CtfeBodySummary)> = bodies
        .iter_enumerated()
        .map(|(p, b)| {
            (
                BodyKey::new(did, Some(p.as_u32())),
                summarize_mir_body(tcx, did, b, is_static_init, true),
            )
        })
        .collect();
    with_state(|s| {
        for (k, v) in summaries {
            s.body_summaries.insert(k, v);
            // As in `record_mir_body_summary`: the promoted constant being
            // evaluated is recorded by the evaluation hook when it yields
            // a value; its siblings are recorded here.
            if active_eval && evaluated_now != Some(k) {
                if from_const {
                    s.eval_roots.insert(k);
                } else {
                    s.static_roots.insert(k);
                }
                if !s.closed_bodies.contains(&k) {
                    s.pending_closure.insert(k);
                }
            }
        }
    });
}

fn hook_promoted_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: LocalDefId,
) -> &'tcx IndexVec<mir::Promoted, mir::Body<'tcx>> {
    with_state(|s| s.hook_hits.promoted_mir_local += 1);
    let bodies = (orig_providers().promoted_local)(tcx, def_id);
    record_promoted_summaries(tcx, def_id.to_def_id(), bodies);
    bodies
}

fn hook_promoted_extern<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> &'tcx IndexVec<mir::Promoted, mir::Body<'tcx>> {
    with_state(|s| s.hook_hits.promoted_mir_extern += 1);
    let bodies = (orig_providers().promoted_extern)(tcx, def_id);
    record_promoted_summaries(tcx, def_id, bodies);
    bodies
}

/// A shim (drop glue, a function-pointer or closure adapter, ...) has no
/// definition of its own to seed, so it is scanned when the interpreter
/// asks for it. Shims built for code generation, outside any evaluation,
/// are not compile-time bodies and are left alone.
fn hook_mir_shims<'tcx>(tcx: TyCtxt<'tcx>, inst: ty::InstanceKind<'tcx>) -> mir::Body<'tcx> {
    with_state(|s| s.hook_hits.mir_shims += 1);
    let body = (orig_providers().mir_shims)(tcx, inst);
    if in_any_ctfe_eval() {
        check_evaluated_track_caller(tcx, inst.def_id());
        record_hook_summary(
            summarize_mir_body(tcx, inst.def_id(), &body, false, false),
            in_const_eval(),
        );
    }
    body
}

/// Reports every caller location that constant evaluation materializes.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) implements the
/// `caller_location` intrinsic of the compile-time interpreter through this
/// hook
/// ([`compiler/rustc_const_eval/src/interpret/intrinsics.rs` lines 290-296](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_const_eval/src/interpret/intrinsics.rs#L290-L296),
/// [`compiler/rustc_middle/src/mir/consts.rs` lines 515-525](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/mir/consts.rs#L515-L525)):
///
/// ```text
/// sym::caller_location => {
///     let span = self.find_closest_untracked_caller_location();
///     let val = self.tcx.span_as_caller_location(span);
/// ```
///
/// ```text
/// pub fn span_as_caller_location(self, span: Span) -> ConstValue {
///     let topmost = span.ctxt().outer_expn().expansion_cause().unwrap_or(span);
///     let caller = self.sess.source_map().lookup_char_pos(topmost.lo());
///     self.const_caller_location(
///         Symbol::intern(
///             &caller.file.name.display(RemapPathScopeComponents::MACRO).to_string_lossy(),
///         ),
///         caller.line as u32,
///         caller.col_display as u32 + 1,
///     )
/// }
/// ```
///
/// The value is a file name, a line, and a column: facts about the build,
/// not about the program. Code generation calls the same hook to build the
/// locations that `panic!` reports at run time; those calls happen with no
/// evaluation in progress and are not reported.
fn hook_const_caller_location<'tcx>(
    tcx: TyCtxt<'tcx>,
    file: Symbol,
    line: u32,
    col: u32,
) -> ConstValue {
    let in_eval = in_any_ctfe_eval();
    with_state(|s| {
        s.hook_hits.const_caller_location += 1;
        if in_eval {
            s.unconditional.insert(CtfeViolation::new(
                CtfeViolationKind::CtfeCallerLocation,
                format!("{line}:{col}"),
                format!(
                    "constant evaluation materialized the caller location \
                     {file}:{line}:{col}, which depends on build paths and source layout",
                ),
            ));
        }
    });
    (orig_providers().const_caller_loc)(tcx, file, line, col)
}

/// Looks at a local body before `mir_for_ctfe` rewrites it.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) replaces every
/// direct call of the `const_eval_select` intrinsic when it derives the
/// compile-time or the run-time MIR from this query's result
/// ([`compiler/rustc_mir_transform/src/lib.rs` lines 253-263](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_mir_transform/src/lib.rs#L253-L263),
/// [line 507](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_mir_transform/src/lib.rs#L507)):
///
/// ```text
/// } if let ty::FnDef(def_id, _) = *const_.ty().kind()
///     && tcx.is_intrinsic(def_id, sym::const_eval_select) =>
/// {
///     let Ok([tupled_args, called_in_const, called_at_rt]) = take_array(args) else {
///         unreachable!()
///     };
///     let ty = tupled_args.node.ty(&body.local_decls, tcx);
///     let fields = ty.tuple_fields();
///     let num_args = fields.len();
///     let func =
///         if context == hir::Constness::Const { called_in_const } else { called_at_rt };
/// ```
///
/// ```text
/// let mut body = remap_mir_for_const_eval_select(tcx, body, hir::Constness::Const);
/// ```
///
/// After the rewrite the compile-time MIR calls one function and the
/// run-time MIR another, and neither mentions the intrinsic. A function
/// that behaves differently at compile time than at run time is exactly
/// what the captured run-time MIR cannot express, so the direct call has to
/// be seen here, with the same test `rustc` uses. The finding is stored
/// under the body's key and counts if that body is reachable from
/// compile-time evaluation ([`collect_bfs_violations`]).
///
/// The result is a `Steal`, which later queries consume
/// ([`compiler/rustc_data_structures/src/steal.rs` lines 14-15](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_data_structures/src/steal.rs#L14-L15)):
///
/// ```text
/// /// as much as we want (using `borrow()`), but you can also
/// /// `steal()`. Once you steal, any further attempt to read will panic.
/// ```
///
/// Borrowing it immediately after the provider returns is safe: nothing
/// can have stolen it yet.
///
/// Not covered: bodies from other crates. Their compile-time MIR is stored
/// in crate metadata after the rewrite, so a dependency's use of
/// `const_eval_select` is visible only when that dependency is itself
/// captured.
fn hook_mir_drops_elaborated<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
) -> &'tcx Steal<mir::Body<'tcx>> {
    let steal = (orig_providers().mir_drops_elaborated)(tcx, def);
    let did = def.to_def_id();
    let mut findings = Vec::new();
    {
        let body = steal.borrow();
        for block in body.basic_blocks.iter() {
            let Some(terminator) = &block.terminator else {
                continue;
            };
            if let mir::TerminatorKind::Call {
                func: mir::Operand::Constant(const_op),
                ..
            } = &terminator.kind
                && let ty::FnDef(callee, _) = *const_op.const_.ty().kind()
                && tcx.is_intrinsic(callee, sym::const_eval_select)
            {
                let owner_path = def_path(tcx, did);
                findings.push(CtfeViolation::new(
                    CtfeViolationKind::CtfeForbiddenIntrinsic,
                    sym::const_eval_select.as_str(),
                    format!(
                        "compile-time body `{owner_path}` calls intrinsic \
                         `const_eval_select`, which makes it behave differently at compile \
                         time than at run time",
                    ),
                ));
            }
        }
    }
    findings.sort();
    findings.dedup();
    with_state(|s| {
        s.hook_hits.mir_drops_elaborated_and_const_checked += 1;
        if !findings.is_empty() {
            s.pre_remap_findings
                .insert(BodyKey::new(did, None), findings);
        }
    });
    steal
}

// --- Whole-crate closure after analysis -----------------------------------

/// Whether asking for `mir_for_ctfe(def_id)` is meaningful and safe.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) aborts with an
/// internal error when `mir_for_ctfe` is asked for a body that is not a
/// compile-time context
/// ([`compiler/rustc_mir_transform/src/lib.rs` lines 498-505](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_mir_transform/src/lib.rs#L498-L505)):
///
/// ```text
/// let body = tcx.mir_drops_elaborated_and_const_checked(def);
/// let body = match tcx.hir_body_const_context(def) {
///     // consts and statics do not have `optimized_mir`, so we can steal the body instead of
///     // cloning it.
///     Some(hir::ConstContext::Const { .. } | hir::ConstContext::Static(_)) => body.steal(),
///     Some(hir::ConstContext::ConstFn) => body.borrow().clone(),
///     None => bug!("`mir_for_ctfe` called on non-const {def:?}"),
/// };
/// ```
///
/// and it likewise cannot build MIR for an item without a body, such as a
/// trait's associated constant that has no default value. This function
/// answers from the definition kind and the HIR alone:
///
/// - local constants, statics, `const fn`s, and `const` closures qualify if
///   they own a body (and, for functions, if that body is a compile-time
///   context);
/// - items of other crates qualify by kind; a trait item must have a
///   default. `TyCtxt::is_mir_available` cannot be used for them: it asks
///   for optimized MIR, which crate metadata does not hold for items that
///   only have compile-time MIR, such as inline constants;
/// - `type const` items, constructors, foreign items, and intrinsics that
///   must be overridden never qualify.
///
/// For another crate's item the answer has to agree with what that crate's
/// metadata holds, because the query panics on a missing entry. `rustc`
/// decides what to store per definition kind, as a pair (compile-time MIR,
/// optimized MIR)
/// ([`compiler/rustc_metadata/src/rmeta/encoder.rs` lines 1107-1131](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_metadata/src/rmeta/encoder.rs#L1107-L1131)):
///
/// ```text
/// match tcx.def_kind(def_id) {
///     // instance_mir uses mir_for_ctfe rather than optimized_mir for constructors
///     DefKind::Ctor(_, _) => (true, false),
///     // Constants
///     DefKind::AnonConst { .. }
///     | DefKind::InlineConst
///     | DefKind::AssocConst { .. }
///     | DefKind::Const { .. } => (true, false),
///     ...
///     // Full-fledged functions + closures
///     DefKind::AssocFn | DefKind::Fn | DefKind::Closure => {
///         ...
///         // The function has a `const` modifier or is in a `const trait`.
///         let is_const_fn = tcx.is_const_fn(def_id.to_def_id());
///         (is_const_fn, opt)
///     }
///     // The others don't have MIR.
///     _ => (false, false),
/// }
/// ```
///
/// That decision is taken for items that own a body, which is why a trait
/// item without a default is excluded here. Constructors do have
/// compile-time MIR; the guard does not scan it (a constructor only builds
/// a value), so they are excluded as well.
fn has_ctfe_mir(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let kind = tcx.def_kind(def_id);
    if matches!(
        kind,
        DefKind::Const {
            is_type_const: true
        } | DefKind::AssocConst {
            is_type_const: true
        }
    ) || tcx.is_constructor(def_id)
        || tcx.is_foreign_item(def_id)
    {
        return false;
    }
    if tcx
        .intrinsic(def_id)
        .is_some_and(|intr| intr.must_be_overridden)
    {
        return false;
    }
    let local_body = |def_id: DefId| {
        def_id
            .as_local()
            .map(|local| tcx.hir_maybe_body_owned_by(local).is_some())
    };
    match kind {
        DefKind::AssocConst { .. } => match local_body(def_id) {
            Some(has_body) => has_body,
            None => {
                let item = tcx.associated_item(def_id);
                item.container != ty::AssocContainer::Trait || item.defaultness(tcx).has_value()
            }
        },
        DefKind::Const { .. } | DefKind::AnonConst | DefKind::InlineConst => {
            local_body(def_id).unwrap_or(true)
        }
        DefKind::Static { .. } => local_body(def_id).unwrap_or(false),
        DefKind::Fn | DefKind::AssocFn | DefKind::Closure => {
            if tcx.is_coroutine(def_id) || !tcx.is_const_fn(def_id) {
                return false;
            }
            match def_id.as_local() {
                Some(local) => {
                    tcx.hir_maybe_body_owned_by(local).is_some()
                        && tcx.hir_body_const_context(local).is_some()
                }
                None => !tcx.opt_associated_item(def_id).is_some_and(|item| {
                    item.container == ty::AssocContainer::Trait
                        && !item.defaultness(tcx).has_value()
                }),
            }
        }
        _ => false,
    }
}

/// Whether `def_id` is a constant the compiler evaluates without MIR.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) has no compile-time
/// MIR for such "trivial" constants
/// ([`compiler/rustc_mir_transform/src/lib.rs` lines 484-487](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_mir_transform/src/lib.rs#L484-L487)):
///
/// ```text
/// fn mir_for_ctfe(tcx: TyCtxt<'_>, def_id: LocalDefId) -> &Body<'_> {
///     debug_assert!(!tcx.is_trivial_const(def_id), "Tried to get mir_for_ctfe of a trivial const");
///     tcx.arena.alloc(inner_mir_for_ctfe(tcx, def_id))
/// }
/// ```
///
/// The `trivial_const` query builds the item's MIR to decide, so it must
/// not be asked about an item without a body: for a trait's associated
/// constant without a default the compiler aborts with "can't type-check
/// body". Callers establish [`has_ctfe_mir`] first; this function repeats
/// the kind check so that it is safe on its own for local body owners.
fn trivial_const_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Option<(ConstValue, ty::Ty<'tcx>)> {
    if !matches!(
        tcx.def_kind(def_id),
        DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::AnonConst
    ) || !has_ctfe_mir(tcx, def_id)
    {
        return None;
    }
    tcx.trivial_const(def_id)
}

/// The promoted constants of `def_id`, or `None` if asking the compiler for
/// them would abort it.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) stores promoted
/// bodies in crate metadata only next to other MIR of the item
/// ([`compiler/rustc_metadata/src/rmeta/encoder.rs` lines 1842-1870](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_metadata/src/rmeta/encoder.rs#L1842-L1870)):
///
/// ```text
/// let mut is_trivial = false;
/// if encode_const {
///     if let Some((val, ty)) = tcx.trivial_const(def_id) {
///         is_trivial = true;
///         record!(self.tables.trivial_const[def_id.to_def_id()] <- (val, ty));
///     } else {
///         is_trivial = false;
///         record!(self.tables.mir_for_ctfe[def_id.to_def_id()] <- tcx.mir_for_ctfe(def_id));
///     }
/// ```
///
/// ```text
/// if !is_trivial {
///     record!(self.tables.promoted_mir[def_id.to_def_id()] <- tcx.promoted_mir(def_id));
/// }
/// ```
///
/// and the query for an item of another crate panics when the table has no
/// entry. So for another crate's item the promoted bodies exist exactly
/// when the item has optimized MIR in metadata (`is_mir_available`) or
/// compile-time MIR ([`has_ctfe_mir`]) that is not a trivial constant. For
/// a local item they exist when it owns a body that is not a trivial
/// constant, a `type const`, or a `global_asm!` block.
fn promoted_bodies<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Option<&'tcx IndexVec<mir::Promoted, mir::Body<'tcx>>> {
    let kind = tcx.def_kind(def_id);
    if matches!(
        kind,
        DefKind::GlobalAsm
            | DefKind::Const {
                is_type_const: true
            }
            | DefKind::AssocConst {
                is_type_const: true
            }
    ) || trivial_const_value(tcx, def_id).is_some()
    {
        return None;
    }
    let available = match def_id.as_local() {
        Some(local) => tcx.hir_maybe_body_owned_by(local).is_some(),
        None => tcx.is_mir_available(def_id) || has_ctfe_mir(tcx, def_id),
    };
    available.then(|| tcx.promoted_mir(def_id))
}

/// Seeds every compile-time body of the local crate, then makes sure a
/// summary exists for every body reachable from a known root.
///
/// The seeds are: every `AnonConst`, `Const`, `AssocConst`, `InlineConst`,
/// and `Static` that owns a body; every `const fn`, associated `const fn`,
/// and `const` closure; and the promoted constants of every body. Functions
/// are seeded even if nothing in the crate calls them at compile time: a
/// library's `pub const fn` is evaluated in the crates that use it, and
/// those crates see only its metadata.
///
/// A `type const` item is refused outright during seeding because its value
/// is part of the type system and has no body to scan. Every seeded
/// non-promoted compile-time body (`const`, `static`, `const fn`, `const`
/// trait impl or default method, `const` closure) also has its own identity
/// checked by `summarize_mir_body`, catching uncalled `#[track_caller]`
/// compile-time functions as well as cached `mir_for_ctfe` bodies.
///
/// The function may be called more than once in a session; seeding happens
/// the first time, the closure every time (new roots appear when the
/// capture itself evaluates constants).
pub fn audit_after_analysis(tcx: TyCtxt<'_>) {
    let need_seed = with_state(|s| {
        s.after_analysis_started = true;
        !s.local_consts_seeded
    })
    .unwrap_or(false);
    if need_seed {
        seed_local_roots(tcx);
    }
    drain_worklist(tcx);
    with_state(|s| s.after_analysis_completed = true);
}

/// Scans the bodies that became reachable through an evaluation after the
/// audit, while the compiler is still there to produce their MIR.
///
/// Constants are also evaluated after `after_analysis` has returned: a
/// generic `const { T::VAL }`, for example, is evaluated when code is
/// generated for an instance. Such an evaluation can load a body whose
/// untaken branch calls a function the evaluation never loads. That callee
/// is reachable and has to be scanned, and [`SessionGuard::finalize`]
/// cannot do it, because it runs after the compiler is gone. Every
/// outermost evaluation hook therefore calls this function when it is done.
///
/// This function keeps a clean session publishable; it is not what keeps a
/// session with unscanned bodies from being published. That is the check
/// in [`build_report`] (see [`unscanned_reachable_bodies`]).
fn drain_post_analysis_if_idle(tcx: TyCtxt<'_>) {
    if in_any_ctfe_eval() {
        return;
    }
    #[cfg(test)]
    if with_state(|s| s.skip_late_scans).unwrap_or(false) {
        return;
    }
    let should_drain = with_state(|s| s.after_analysis_completed && !s.pending_closure.is_empty())
        .unwrap_or(false);
    if should_drain {
        drain_worklist(tcx);
    }
}

/// Forces summaries for every root and reachable callee not yet in
/// `closed_bodies`.
fn drain_worklist(tcx: TyCtxt<'_>) {
    let Some(_guard) = ClosureGuard::try_enter() else {
        return;
    };
    loop {
        let mut worklist: VecDeque<BodyKey> = with_state(|s| {
            let mut initial: BTreeSet<BodyKey> = std::mem::take(&mut s.pending_closure);
            for &key in s
                .eval_roots
                .iter()
                .chain(s.local_const_roots.iter())
                .chain(s.static_roots.iter())
                .chain(s.selected_const_roots.iter())
            {
                if !s.closed_bodies.contains(&key) {
                    initial.insert(key);
                }
            }
            initial.into_iter().collect()
        })
        .unwrap_or_default();
        if worklist.is_empty() {
            break;
        }
        while let Some(key) = worklist.pop_front() {
            let already_closed = with_state(|s| !s.closed_bodies.insert(key)).unwrap_or(true);
            if already_closed {
                continue;
            }
            let def_id = key.def_id();
            let already_summarized =
                with_state(|s| s.body_summaries.contains_key(&key)).unwrap_or(true);
            if !already_summarized {
                force_summary(tcx, key, def_id);
            }
            let resolve_meta: Option<(String, bool)> = with_state(|s| {
                s.body_summaries
                    .get(&key)
                    .filter(|sum| sum.needs_post_analysis_resolve)
                    .map(|sum| (sum.path.clone(), sum.in_trusted_core))
            })
            .flatten();
            if let Some((owner_path, in_trusted_core)) = resolve_meta {
                let (extra_violations, extra_callees) =
                    resolve_body_targets(tcx, key, def_id, &owner_path, in_trusted_core);
                with_state(|s| {
                    if let Some(sum) = s.body_summaries.get_mut(&key) {
                        sum.needs_post_analysis_resolve = false;
                        if !extra_violations.is_empty() {
                            sum.violations.extend(extra_violations);
                            sum.violations.sort();
                            sum.violations.dedup();
                        }
                        if !extra_callees.is_empty() {
                            sum.callees.extend(extra_callees);
                            sum.callees.sort();
                            sum.callees.dedup();
                        }
                    }
                });
            }
            let callees: Vec<BodyKey> = with_state(|s| {
                s.body_summaries
                    .get(&key)
                    .map(|sum| {
                        sum.callees
                            .iter()
                            .copied()
                            .filter(|callee| !s.closed_bodies.contains(callee))
                            .collect()
                    })
                    .unwrap_or_default()
            })
            .unwrap_or_default();
            for callee in callees {
                worklist.push_back(callee);
            }
        }
    }
}

fn seed_local_roots(tcx: TyCtxt<'_>) {
    let mut local_consts = Vec::new();
    let mut local_statics = Vec::new();
    let mut findings = Vec::new();
    for def in tcx.iter_local_def_id() {
        if matches!(
            tcx.def_kind(def),
            DefKind::Const {
                is_type_const: true
            } | DefKind::AssocConst {
                is_type_const: true
            }
        ) {
            let path = def_path(tcx, def.to_def_id());
            findings.push(CtfeViolation::new(
                CtfeViolationKind::CtfeTypeConst,
                path.clone(),
                format!("`type const` item `{path}` is not supported by the capture guard"),
            ));
        }
    }
    for def in tcx.hir_body_owners() {
        let did = def.to_def_id();
        let kind = tcx.def_kind(def);
        let roots = if matches!(kind, DefKind::Static { .. }) {
            &mut local_statics
        } else {
            &mut local_consts
        };
        if has_ctfe_mir(tcx, did) {
            roots.push(BodyKey::new(did, None));
        }
        // Promoted constants are evaluated at compile time whatever body
        // they were lifted out of, so those of ordinary functions are
        // seeded too.
        if let Some(promoted) = promoted_bodies(tcx, did) {
            for p in promoted.indices() {
                roots.push(BodyKey::new(did, Some(p.as_u32())));
            }
        }
    }
    with_state(|s| {
        s.local_const_roots.extend(local_consts);
        s.static_roots.extend(local_statics);
        s.unconditional.extend(findings);
        s.local_consts_seeded = true;
    });
}

/// Produces the summary of the body `key` by asking the compiler for its
/// MIR, which runs the corresponding hook.
fn force_summary(tcx: TyCtxt<'_>, key: BodyKey, def_id: DefId) {
    if key.promoted.is_some() {
        // Asking for the promoted bodies runs the hook that summarizes
        // all of them.
        let _ = promoted_bodies(tcx, def_id);
        return;
    }
    if !has_ctfe_mir(tcx, def_id) {
        // No compile-time MIR to scan (a function that is not `const`, a
        // trait item without a body, a constructor, ...). The reference to
        // it was already checked where it occurred.
        return;
    }
    if let Some((triv_val, triv_ty)) = trivial_const_value(tcx, def_id) {
        let owner_path = def_path(tcx, def_id);
        let mut summary = CtfeBodySummary {
            in_trusted_core: is_trusted_core_crate(tcx, def_id),
            path: owner_path.clone(),
            ..CtfeBodySummary::default()
        };
        check_def_identity(tcx, &owner_path, def_id, &mut summary);
        scan_ty(
            tcx,
            &owner_path,
            tcx.type_of(def_id)
                .instantiate_identity()
                .skip_normalization(),
            &mut summary,
        );
        scan_ty(tcx, &owner_path, triv_ty, &mut summary);
        scan_const_val(tcx, &owner_path, triv_val, false, &mut summary);
        summary.callees.sort();
        summary.callees.dedup();
        summary.violations.sort();
        summary.violations.dedup();
        with_state(|s| s.body_summaries.insert(key, summary));
        return;
    }
    let _ = tcx.mir_for_ctfe(def_id);
}

// --- Constants evaluated by the capture itself ----------------------------

fn record_selected_const_root(key: BodyKey) {
    with_state(|s| {
        s.selected_const_roots.insert(key);
        if !s.closed_bodies.contains(&key) {
            s.pending_closure.insert(key);
        }
    });
}

/// Checks a constant value that the capture is about to write into a
/// captured body.
///
/// The value may have been computed where no hook of this session saw it:
/// the optimized MIR of a dependency can carry a constant as a finished
/// value. The memory the value points to is therefore scanned here, like
/// the result of an evaluation: type identifiers, vtables, and pointers to
/// `#[track_caller]` functions are refused. References to statics are
/// allowed, because the body that holds the constant may be ordinary
/// run-time code. Functions the value points to become roots.
///
/// Not covered: a value without pointers, such as an integer a dependency
/// computed from a source position. Nothing distinguishes it from a
/// literal; it is covered only when the dependency is itself captured.
fn check_serialized_const_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_path: &str,
    value: ConstValue,
) -> Result<ConstValue, String> {
    let mut summary = CtfeBodySummary::default();
    scan_const_val(tcx, owner_path, value, true, &mut summary);
    if !summary.callees.is_empty() {
        for callee in &summary.callees {
            record_selected_const_root(*callee);
        }
    }
    if !summary.violations.is_empty() {
        let first = summary.violations[0].message.clone();
        with_state(|s| s.unconditional.extend(summary.violations));
        return Err(first);
    }
    Ok(value)
}

/// Evaluates a MIR constant on behalf of the capture, under the guard.
///
/// The capture serializes the values of the constants that occur in the
/// bodies it emits. Evaluating one runs compile-time code like any other
/// constant evaluation, so it has to happen where the guard sees it:
///
/// - the session must be one in which the hooks are installed; otherwise
///   the constant is not evaluated and the session is marked as refused;
/// - the evaluation goes through the hooked queries, which record the
///   evaluated body as a root and scan the value that comes back;
/// - a constant that yields a value is recorded as a root here as well,
///   because the compiler answers from its cache, without calling the
///   hooks, when it evaluated the same constant earlier in the session.
///
/// The constant's type is not scanned (it belongs to the run-time body being
/// captured, where calling a run-time `#[track_caller]` function or taking a
/// run-time `&STATIC` is ordinary code). The resulting [`ConstValue`] *is*
/// scanned for ambient global allocations (`TypeId`, vtables, and
/// `#[track_caller]` function pointers) while permitting run-time `static`
/// references, so pre-folded `Const::Val` operands from dependencies cannot
/// smuggle ambient compile-time values into captured MIR.
///
/// Two shapes of constant are refused without asking the compiler, because
/// asking would abort it.
///
/// **A type-level constant that is not a value.** `rustc`
/// (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) evaluates a MIR constant as
/// follows
/// ([`compiler/rustc_middle/src/mir/consts.rs` lines 319-334](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/mir/consts.rs#L319-L334)):
///
/// ```text
/// Const::Ty(_, c) => {
///     if c.has_non_region_param() {
///         return Err(ErrorHandled::TooGeneric(span));
///     }
///
///     match c.kind() {
///         ConstKind::Value(cv) => Ok(tcx.valtree_to_const_val(cv)),
///         ConstKind::Expr(_) => {
///             bug!("Normalization of `ty::ConstKind::Expr` is unimplemented")
///         }
///         _ => Err(ReportedErrorInfo::non_const_eval_error(
///             tcx.dcx().delayed_bug("Unevaluated `ty::Const` in MIR body"),
///         )
///         .into()),
///     }
/// }
/// ```
///
/// The last two arms abort the compiler (immediately, or at the end of the
/// session), so a `Const::Ty` is evaluated only when it is a value.
///
/// **A promoted constant named through another body.** A promoted constant
/// is identified by the body it was lifted out of and an index. `rustc`
/// evaluates it under whatever instance that body's definition and the
/// generic arguments resolve to
/// ([`compiler/rustc_middle/src/mir/interpret/queries.rs` lines 75-79](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_middle/src/mir/interpret/queries.rs#L75-L79),
/// [`compiler/rustc_const_eval/src/interpret/eval_context.rs` lines 317-319](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_const_eval/src/interpret/eval_context.rs#L317-L319)):
///
/// ```text
/// match ty::Instance::try_resolve(self, typing_env, ct.def, ct.args) {
///     Ok(Some(instance)) => {
///         let cid = GlobalId { instance, promoted: ct.promoted };
///         self.const_eval_global_id(typing_env, cid, span)
///     }
/// ```
///
/// ```text
/// let body = if let Some(promoted) = promoted {
///     let def = instance.def_id();
///     &self.tcx.promoted_mir(def)[promoted]
/// ```
///
/// The capture instantiates the bodies of callees with the generic
/// arguments of a call site. For a trait's default method those can
/// resolve to an overriding implementation, whose promoted constants are
/// different ones, or none: the index is then wrong, and out of bounds it
/// aborts the compiler. Only a promoted constant whose resolved instance is
/// the body that names it, and whose index exists, is evaluated.
///
/// Not covered: what a captured run-time body does with caller locations
/// at run time. That is a question for the semantics the captured MIR is
/// given, not for this guard.
pub fn eval_mir_const_audited<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    constant: mir::Const<'tcx>,
    span: Span,
) -> Result<ConstValue, String> {
    let guarded = with_state(|s| {
        if !s.hooks_installed {
            s.unconditional.insert(CtfeViolation::new(
                CtfeViolationKind::GuardHooksNotInstalled,
                "hooks",
                "a constant of a captured body was about to be evaluated without the capture \
                 guard's query hooks",
            ));
        }
        s.hooks_installed
    })
    .unwrap_or(false);
    if !guarded {
        return Err("constant not evaluated: the capture guard is not active".to_owned());
    }
    match constant {
        mir::Const::Val(value, _) => check_serialized_const_value(tcx, "MIR constant", value),
        mir::Const::Unevaluated(uv, _) => {
            let resolved_def = ty::Instance::try_resolve(tcx, typing_env, uv.def, uv.args)
                .ok()
                .flatten()
                .map(|instance| instance.def_id());
            let promoted = uv.promoted.map(|p| p.as_u32());
            // See "A promoted constant named through another body" above.
            if let Some(promoted_idx) = uv.promoted
                && let Some(resolved) = resolved_def
                && (resolved != uv.def
                    || promoted_bodies(tcx, uv.def)
                        .is_none_or(|bodies| promoted_idx.as_usize() >= bodies.len()))
            {
                return Err(format!(
                    "promoted constant {} of `{}` cannot be evaluated under `{}`",
                    promoted_idx.as_u32(),
                    def_path(tcx, uv.def),
                    def_path(tcx, resolved),
                ));
            }
            // For non-`core` items, record the constant body before attempting
            // evaluation: an unmonomorphized generic `InlineConst` or promoted
            // inside a captured dependency function fails with `TooGeneric`
            // without running its body, yet still enters the captured MIR and
            // must be scanned. Unmonomorphized `core` items (such as
            // `core::any::type_name::<T>` called from a generic `Display` impl
            // in `zerocopy`) are recorded only if evaluation produces a value.
            if !is_trusted_core_crate(tcx, uv.def) {
                record_selected_const_root(BodyKey::new(uv.def, promoted));
            }
            if let Some(resolved) = resolved_def
                && resolved != uv.def
                && uv.promoted.is_none()
                && !is_trusted_core_crate(tcx, resolved)
            {
                record_selected_const_root(BodyKey::new(resolved, None));
            }
            let value = constant
                .eval(tcx, typing_env, span)
                .map_err(|err| format!("constant could not be evaluated: {err:?}"))?;
            record_selected_const_root(BodyKey::new(uv.def, promoted));
            if let Some(resolved) = resolved_def
                && resolved != uv.def
                && uv.promoted.is_none()
            {
                record_selected_const_root(BodyKey::new(resolved, None));
            }
            check_serialized_const_value(tcx, &def_path(tcx, uv.def), value)
        }
        mir::Const::Ty(_, ct) => {
            for arg in ct.walk() {
                if let Some(inner) = arg.as_const()
                    && let ty::ConstKind::Unevaluated(uv) = inner.kind()
                    && !is_trusted_core_crate(tcx, uv.def)
                {
                    record_selected_const_root(BodyKey::new(uv.def, None));
                }
            }
            if matches!(ct.kind(), ty::ConstKind::Value(_)) {
                let value = constant.eval(tcx, typing_env, span).map_err(|err| {
                    format!("type-level constant could not be evaluated: {err:?}")
                })?;
                check_serialized_const_value(tcx, "MIR constant", value)
            } else {
                Err(format!("type-level constant is not a value: {constant:?}"))
            }
        }
    }
}

// --- Ambient channels -----------------------------------------------------

/// The name under which `rustc` knows the built-in macro defined at
/// `macro_def_id`, if it is one.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) binds a macro
/// definition to a built-in implementation through the
/// `#[rustc_builtin_macro]` attribute, by the attribute's argument or else
/// by the item's name
/// ([`compiler/rustc_expand/src/base.rs` lines 940-951](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_expand/src/base.rs#L940-L951)):
///
/// ```text
/// let (builtin_name, helper_attrs) = match find_attr!(attrs, RustcBuiltinMacro { builtin_name, helper_attrs } => (builtin_name, helper_attrs))
/// {
///     // Override `helper_attrs` passed above if it's a built-in macro,
///     // marking `proc_macro_derive` macros as built-in is not a realistic use case.
///     Some((Some(name), helper_attrs)) => {
///         (Some(*name), helper_attrs.iter().copied().collect())
///     }
///     Some((None, _)) => (Some(name), Vec::new()),
///
///     // Not a built-in macro
///     None => (None, helper_attrs),
/// };
/// ```
///
/// The attribute, not the name the macro is invoked by, therefore decides
/// which implementation ran: `use core::file as here; here!()` is `file`,
/// and a user's `macro_rules! line` is not `line`.
fn builtin_macro_symbol(tcx: TyCtxt<'_>, macro_def_id: DefId) -> Option<Symbol> {
    rustc_hir::find_attr!(
        tcx,
        macro_def_id,
        RustcBuiltinMacro { builtin_name, .. } =>
            builtin_name.unwrap_or_else(|| tcx.item_name(macro_def_id))
    )
}

/// One macro expansion of the local crate, as far as the guard cares.
struct LocalExpansion {
    data: ExpnData,
    /// The built-in macro that ran, if any.
    builtin: Option<Symbol>,
    /// Whether the macro is a procedural macro.
    is_proc_macro: bool,
}

impl LocalExpansion {
    fn is_env_macro(&self) -> bool {
        matches!(self.builtin, Some(name) if name == sym::env || name == sym::option_env)
    }

    /// Whether this expansion is one that may surround a documentation-only
    /// `env!`: the built-in `concat!`, or a compiler-internal
    /// `diagnostic::*` attribute, which is not a macro at all and has no
    /// definition.
    fn is_benign_doc_context(&self) -> bool {
        match self.data.kind {
            ExpnKind::Macro(MacroKind::Bang, _) => self.builtin == Some(sym::concat),
            ExpnKind::Macro(MacroKind::Attr, name) => {
                self.data.macro_def_id.is_none() && name.as_str().starts_with("diagnostic::")
            }
            _ => false,
        }
    }

    fn is_macro(&self) -> bool {
        matches!(self.data.kind, ExpnKind::Macro(..))
    }
}

/// Reads every macro expansion of the local crate out of the compiler's
/// hygiene table.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) keeps the table
/// private, but it assigns local expansion ids densely in creation order
/// ([`compiler/rustc_span/src/hygiene.rs` lines 212-223](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_span/src/hygiene.rs#L212-L223)):
///
/// ```text
/// pub fn fresh(mut expn_data: ExpnData, hcx: impl StableHashCtxt) -> LocalExpnId {
///     debug_assert_eq!(expn_data.parent.krate, LOCAL_CRATE);
///     let expn_hash = update_disambiguator(&mut expn_data, hcx);
///     HygieneData::with(|data| {
///         let expn_id = data.local_expn_data.push(Some(expn_data));
///         let _eid = data.local_expn_hashes.push(expn_hash);
///         debug_assert_eq!(expn_id, _eid);
///         let _old_id = data.expn_hash_to_expn_id.insert(expn_hash, expn_id.to_expn_id());
///         debug_assert!(_old_id.is_none());
///         expn_id
///     })
/// }
/// ```
///
/// Allocating one more expansion (of kind `Root`, which nothing refers to)
/// therefore yields an id one past the last existing one, and ids
/// `1..sentinel` are all the crate's expansions. Macro expansion is over by
/// the time analysis has finished, so the table is complete for macros.
///
/// An id can be reserved before its data is known; such a slot has the
/// all-zero hash that otherwise only the root expansion has
/// ([`compiler/rustc_span/src/hygiene.rs` lines 152-154](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_span/src/hygiene.rs#L152-L154)):
///
/// ```text
/// pub fn is_root(self) -> bool {
///     self.0 == Fingerprint::ZERO
/// }
/// ```
///
/// and asking for its data would panic. An unfilled slot is reported
/// through `incomplete` and skipped.
///
/// Whether a macro is a procedural macro is asked of the crate store, the
/// way the compiler itself loads a macro of another crate
/// ([`compiler/rustc_metadata/src/rmeta/decoder/cstore_impl.rs` lines 596-599](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_metadata/src/rmeta/decoder/cstore_impl.rs#L596-L599)):
///
/// ```text
/// let cdata = self.get_crate_data(id.krate);
/// if cdata.root.is_proc_macro_crate() {
///     LoadedMacro::ProcMacro(cdata.load_proc_macro(tcx, id.index))
/// } else {
/// ```
///
/// A macro of the local crate cannot be a procedural macro (a
/// procedural-macro crate cannot use its own macros), and the crate store
/// has no entry for the local crate, so only macros of other crates are
/// asked about.
fn collect_local_expansions(
    tcx: TyCtxt<'_>,
    incomplete: &mut bool,
) -> BTreeMap<u32, LocalExpansion> {
    let sentinel = tcx.with_stable_hashing_context(|hcx| {
        LocalExpnId::fresh(
            ExpnData::default(ExpnKind::Root, DUMMY_SP, tcx.sess.edition(), None, None),
            hcx,
        )
    });
    let cstore = CStore::from_tcx(tcx);
    let mut proc_macro_cache: BTreeMap<(u32, u32), bool> = BTreeMap::new();
    let mut out = BTreeMap::new();
    for raw in 1..sentinel.as_u32() {
        let local_id = LocalExpnId::from_u32(raw);
        if local_id.to_expn_id().expn_hash().is_root() {
            *incomplete = true;
            continue;
        }
        let data = local_id.expn_data();
        let (builtin, is_proc_macro) = match (&data.kind, data.macro_def_id) {
            (ExpnKind::Macro(..), Some(def_id)) => {
                let builtin = builtin_macro_symbol(tcx, def_id);
                let is_proc_macro = !def_id.is_local()
                    && *proc_macro_cache
                        .entry((def_id.krate.as_u32(), def_id.index.as_u32()))
                        .or_insert_with(|| {
                            matches!(
                                cstore.load_macro_untracked(tcx, def_id),
                                LoadedMacro::ProcMacro(_)
                            )
                        });
                (builtin, is_proc_macro)
            }
            // A function-like macro without a definition is treated as the
            // built-in of that name.
            (ExpnKind::Macro(MacroKind::Bang, name), None) => (Some(*name), false),
            _ => (None, false),
        };
        out.insert(
            raw,
            LocalExpansion {
                data,
                builtin,
                is_proc_macro,
            },
        );
    }
    out
}

/// Procedural-macro crates loaded into `CStore` during this session.
///
/// `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) dynamically loads a
/// procedural-macro shared library as soon as the crate is registered in
/// `CStore` — even if the local crate only imports it (`extern crate pm;` or
/// `use pm::id;`) and never expands any of its macros
/// ([`compiler/rustc_metadata/src/creader.rs` lines 646-659](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_metadata/src/creader.rs#L646-L659)):
///
/// ```text
/// let raw_proc_macros = if crate_root.is_proc_macro_crate() {
///     let temp_root;
///     let (dlsym_source, dlsym_root) = match &host_lib {
///         Some(host_lib) => (&host_lib.source, {
///             temp_root = host_lib.metadata.get_root();
///             &temp_root
///         }),
///         None => (&source, &crate_root),
///     };
///     let dlsym_dylib = dlsym_source.dylib.as_ref().expect("no dylib for a proc-macro crate");
///     Some(self.dlsym_proc_macros(tcx.sess, dlsym_dylib, dlsym_root.stable_crate_id())?)
/// } else {
///     None
/// };
/// ```
///
/// Loading the shared library runs its native constructors (for example
/// `.init_array`) in the compiler process. `CStore::all_proc_macro_def_ids`
/// ([`compiler/rustc_metadata/src/creader.rs` lines 268-270](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_metadata/src/creader.rs#L268-L270))
/// lists every macro exported by loaded proc-macro crates:
///
/// ```text
/// pub fn all_proc_macro_def_ids(&self, tcx: TyCtxt<'_>) -> impl Iterator<Item = DefId> {
///     self.iter_crate_data().flat_map(move |(krate, data)| data.proc_macros_for_crate(tcx, krate))
/// }
/// ```
///
/// To catch even an empty `proc-macro` crate that exports zero macros, we also
/// check every loaded `CrateNum` in `tcx.crates(())` whose dependency kind is
/// `MacrosOnly`, whose loaded artifact is solely a dynamic library, and whose
/// crate root has no `module_children`. `rustc`
/// (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) yields only `proc_macro_data`
/// entries as a proc-macro crate's root children
/// ([`compiler/rustc_metadata/src/rmeta/decoder.rs` lines 1268-1275](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_metadata/src/rmeta/decoder.rs#L1268-L1275)):
///
/// ```text
/// if let Some(data) = &self.root.proc_macro_data {
///     // If we are loading as a proc macro, we want to return
///     // the view of this crate as a proc macro crate.
///     if id == CRATE_DEF_INDEX {
///         for child_index in data.macros.decode((self, tcx)) {
///             yield self.get_mod_child(tcx, child_index);
///         }
///     }
/// ```
///
/// so an empty proc-macro crate always has empty `module_children`, whereas a
/// regular `dylib` loaded via `#[macro_use] #[no_link]` for its declarative
/// `macro_rules!` exports exposes those macros as children and is not flagged.
/// An unused `--extern pm=...` flag that the crate never references is never
/// loaded into `CStore` and does not appear here.
fn loaded_proc_macro_crates(tcx: TyCtxt<'_>) -> BTreeSet<CrateNum> {
    let mut loaded: BTreeSet<CrateNum> = CStore::from_tcx(tcx)
        .all_proc_macro_def_ids(tcx)
        .map(|did| did.krate)
        .collect();
    for &cnum in tcx.crates(()) {
        if loaded.contains(&cnum) || !tcx.crate_dep_kind(cnum).macros_only() {
            continue;
        }
        let source = tcx.used_crate_source(cnum);
        if source.dylib.is_some()
            && source.rlib.is_none()
            && source.rmeta.is_none()
            && tcx.module_children(cnum.as_def_id()).is_empty()
        {
            loaded.insert(cnum);
        }
    }
    loaded
}

/// The spans of every documentation attribute in the local crate, with the
/// documentation text each one carries.
fn collect_doc_attr_spans(tcx: TyCtxt<'_>) -> Vec<(Span, Symbol)> {
    let mut out = Vec::new();
    for owner in tcx.hir_crate_items(()).owners() {
        for attrs in tcx.hir_attr_map(owner).map.values() {
            for attr in attrs.iter() {
                if let rustc_hir::Attribute::Parsed(rustc_hir::attrs::AttributeKind::DocComment {
                    span,
                    comment,
                    ..
                }) = attr
                {
                    out.push((*span, *comment));
                }
            }
        }
    }
    out
}

/// Whether `doc_str` carries an Anneal documentation marker that the capture
/// or downstream tooling interprets as specification metadata (including
/// `anneal::type_invariant=`, `anneal::unsafe_impl=`, `anneal::unsafe_trait=`,
/// and any other `anneal::*` marker prefix).
fn is_anneal_doc_marker(doc_str: &str) -> bool {
    if crate::rustc_2026_06_01::specs::parse_doc_spec_marker(doc_str).is_some() {
        return true;
    }
    doc_str.lines().any(|raw_line| {
        raw_line
            .trim()
            .trim_start_matches('\u{200b}')
            .trim()
            .starts_with("anneal::")
    })
}

/// Whether the `env!` / `option_env!` expansion `expn` only feeds
/// documentation.
///
/// `env!` in a documentation attribute, as in
/// `#[doc = concat!("https://docs.rs/x/", env!("CARGO_PKG_VERSION"))]`, puts
/// the variable's value into a doc string, which no compiled code reads.
/// Real crates do this (`zerocopy` does), so the guard admits it; but the
/// rule has to hold against macros that copy tokens. All of the following
/// are required:
///
/// 1. the invocation is written in the crate's source, not produced by a
///    macro: its call site has the root syntax context;
/// 2. a documentation attribute that is itself written in the source (root
///    context) encloses the invocation;
/// 3. the invocation's source text was expanded exactly once. A macro that
///    pastes its argument both into a `#[doc]` and into a `const` expands
///    the same text twice;
/// 4. every expansion the invocation is nested in is the built-in
///    `concat!` or a compiler-internal `diagnostic::*` attribute;
/// 5. no other macro invocation's call site encloses the documentation
///    attribute. A macro that receives the whole attribute as input can
///    re-emit it unchanged and still paste the `env!` elsewhere;
/// 6. the documentation text is not one of the markers the capture itself
///    reads from doc strings (`anneal::type_invariant=...` and friends):
///    there the value would reach the captured output.
///
/// Rule 6 is specific to this capture; the others are about `rustc`'s
/// expansion model and were established by experiment on the pinned
/// toolchain, not by a documented `rustc` guarantee. Rules 3 and 5 have not
/// been seen to decide a case on their own: every macro found so far that
/// duplicates or encloses the tokens also shows up in rule 4. They are kept
/// as independent checks because that observation is not a proof.
fn is_doc_only_env_expansion(
    expn: &LocalExpansion,
    expansions: &BTreeMap<u32, LocalExpansion>,
    doc_attrs: &[(Span, Symbol)],
) -> bool {
    let cs = expn.data.call_site;
    if !cs.ctxt().is_root() {
        return false;
    }
    let enclosing_docs: Vec<&(Span, Symbol)> = doc_attrs
        .iter()
        .filter(|(ds, _)| ds.ctxt().is_root() && ds.contains(cs))
        .collect();
    if enclosing_docs.is_empty() {
        return false;
    }
    let same_text = expansions
        .values()
        .filter(|other| {
            other.is_env_macro()
                && other.data.call_site.lo() == cs.lo()
                && other.data.call_site.hi() == cs.hi()
        })
        .count();
    if same_text != 1 {
        return false;
    }
    let mut parent = expn.data.parent;
    let mut steps = 0usize;
    while parent != ExpnId::root() {
        steps += 1;
        if steps > expansions.len() + 1 {
            return false;
        }
        let Some(ancestor) = parent
            .as_local()
            .and_then(|local| expansions.get(&local.as_u32()))
        else {
            return false;
        };
        if !ancestor.is_benign_doc_context() {
            return false;
        }
        parent = ancestor.data.parent;
    }
    for (ds, comment) in enclosing_docs {
        if is_anneal_doc_marker(comment.as_str()) {
            return false;
        }
        let enclosed_by_macro = expansions.values().any(|other| {
            other.is_macro()
                && !other.is_benign_doc_context()
                && !other.is_env_macro()
                && other.data.call_site.contains(*ds)
        });
        if enclosed_by_macro {
            return false;
        }
    }
    true
}

/// Checks the crate for uses of the build environment that do not go
/// through constant evaluation.
///
/// **The expansion walk** classifies every macro expansion of the crate
/// ([`collect_local_expansions`]):
///
/// - `file!`, `line!`, `column!`, `module_path!` are refused: their values
///   are source positions and build paths;
/// - `include!`, `include_str!`, `include_bytes!` are refused: they read
///   files that are not Rust modules of the crate;
/// - `env!` and `option_env!` are refused unless the invocation only feeds
///   documentation ([`is_doc_only_env_expansion`]) and its variable name
///   can be read back from its source text;
/// - every procedural macro is refused (under `reject_proc_macros`) and
///   always listed in the report.
///
/// **The compiler's dependency records** are a second, independent
/// detector. `rustc` (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) keeps
/// them for `--emit=dep-info`
/// ([`compiler/rustc_session/src/session.rs` lines 155-159](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_session/src/session.rs#L155-L159)):
///
/// ```text
/// /// Environment variables accessed during the build and their values when they exist.
/// pub env_depinfo: Lock<FxIndexSet<(Symbol, Option<Symbol>)>>,
///
/// /// File paths accessed during the build.
/// pub file_depinfo: Lock<FxIndexSet<Symbol>>,
/// ```
///
/// `env!`, `option_env!`, `include_str!`, `include_bytes!`, and the
/// `proc_macro::tracked` API all write to them
/// ([`compiler/rustc_builtin_macros/src/env.rs` line 55](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_builtin_macros/src/env.rs#L55),
/// [`compiler/rustc_builtin_macros/src/source_util.rs` lines 277-282](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_builtin_macros/src/source_util.rs#L277-L282),
/// [`compiler/rustc_expand/src/proc_macro_server.rs` lines 478-488](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_expand/src/proc_macro_server.rs#L478-L488)):
///
/// ```text
/// cx.sess.env_depinfo.borrow_mut().insert((var, value.as_ref().ok().copied()));
/// ```
///
/// ```text
/// match cx.source_map().load_binary_file(&resolved_path) {
///     Ok(data) => {
///         cx.sess
///             .file_depinfo
///             .borrow_mut()
///             .insert(Symbol::intern(&resolved_path.to_string_lossy()));
/// ```
///
/// ```text
/// fn track_env_var(&mut self, var: &str, value: Option<&str>) {
///     self.ecx
///         .sess
///         .env_depinfo
///         .borrow_mut()
///         .insert((Symbol::intern(var), value.map(Symbol::intern)));
/// }
///
/// fn track_path(&mut self, path: &str) {
///     self.ecx.sess.file_depinfo.borrow_mut().insert(Symbol::intern(path));
/// }
/// ```
///
/// Every recorded variable has
/// to be accounted for by an invocation the walk found, one variable at a
/// time, and every recorded file by a refused `include` macro
/// (`attribute_env_deps`, `attribute_file_deps` in the pure half of the
/// guard).
///
/// **The source files** of the crate must all lie in the directory of the
/// crate root ([`check_source_files`]); this is what catches
/// `#[path = "../x.rs"]`, which is not a macro.
///
/// **The session** must be one in which the hooks see everything: no
/// incremental compilation (cached query results do not call providers) and
/// a single compiler thread (the evaluation stack is per thread).
///
/// Not covered: a procedural macro that reads the environment without
/// declaring it, or that tampers with the compiler process. Nothing inside
/// the process can rule that out, which is why procedural macros are
/// refused rather than inspected. The record of variables is a set, so a
/// tracked read of the very variable that a documentation-only `env!`
/// names is indistinguishable from it; that too only arises with a
/// procedural macro. `cfg!` and `#[cfg]` are not treated as ambient: the
/// configuration is part of the compiler flags.
pub fn audit_ambient_channels(tcx: TyCtxt<'_>) {
    let Some(config) = with_state(|s| s.config) else {
        return;
    };
    let mut findings: Vec<CtfeViolation> = Vec::new();

    if tcx.sess.opts.incremental.is_some() {
        findings.push(CtfeViolation::new(
            CtfeViolationKind::GuardUnsupportedSession,
            "incremental",
            "incremental compilation is on; the compiler can answer queries from its cache \
             without calling the capture guard's hooks",
        ));
    }
    if !matches!(tcx.sess.threads(), None | Some(1)) {
        findings.push(CtfeViolation::new(
            CtfeViolationKind::GuardUnsupportedSession,
            "threads",
            "the compiler runs with more than one thread; the capture guard tracks constant \
             evaluation per thread",
        ));
    }

    let mut doc_only_vars: BTreeSet<String> = BTreeSet::new();
    let mut value_bearing_vars: BTreeSet<String> = BTreeSet::new();
    let mut opaque_value_bearing = false;
    let mut fs_macro_refused = false;
    let mut proc_macros: BTreeSet<String> = BTreeSet::new();
    let mut expanded_proc_macro_crates: BTreeSet<CrateNum> = BTreeSet::new();

    let env_deps: BTreeSet<String> = tcx
        .sess
        .env_depinfo
        .borrow()
        .iter()
        .map(|(var, _)| var.as_str().to_owned())
        .collect();
    let file_deps: BTreeSet<String> = tcx
        .sess
        .file_depinfo
        .borrow()
        .iter()
        .map(|path| path.as_str().to_owned())
        .collect();

    if config.scan_macro_expansions {
        let mut incomplete = false;
        let expansions = collect_local_expansions(tcx, &mut incomplete);
        if incomplete {
            findings.push(CtfeViolation::new(
                CtfeViolationKind::AmbientExpansionTableIncomplete,
                "hygiene",
                "the compiler's macro-expansion table has an entry without data",
            ));
        }
        let doc_attrs = collect_doc_attr_spans(tcx);
        let source_map = tcx.sess.source_map();
        for expn in expansions.values() {
            if expn.is_proc_macro
                && let Some(def_id) = expn.data.macro_def_id
            {
                let path = def_path(tcx, def_id);
                if config.reject_proc_macros {
                    findings.push(CtfeViolation::new(
                        CtfeViolationKind::AmbientProcMacro,
                        path.clone(),
                        format!(
                            "procedural macro `{path}` was expanded; a procedural macro is \
                             native code that can observe the build environment and cannot \
                             be audited from inside the compiler process"
                        ),
                    ));
                }
                expanded_proc_macro_crates.insert(def_id.krate);
                proc_macros.insert(path);
            }
            let Some(name) = expn.builtin else {
                continue;
            };
            let location = source_map.span_to_diagnostic_string(expn.data.call_site);
            if matches!(name, sym::file | sym::line | sym::column | sym::module_path) {
                findings.push(CtfeViolation::new(
                    CtfeViolationKind::AmbientSourceLocationMacro,
                    name.as_str(),
                    format!(
                        "built-in `{name}!` is expanded at {location}; its value depends on \
                         build paths and source layout"
                    ),
                ));
            } else if matches!(name, sym::include | sym::include_str | sym::include_bytes) {
                fs_macro_refused |= name != sym::include;
                findings.push(CtfeViolation::new(
                    CtfeViolationKind::AmbientFsMacro,
                    name.as_str(),
                    format!(
                        "built-in `{name}!` is expanded at {location}; it reads a file that \
                         is not a module of the crate"
                    ),
                ));
            } else if matches!(name, sym::env | sym::option_env) {
                let var = source_map
                    .span_to_snippet(expn.data.call_site)
                    .ok()
                    .filter(|_| expn.data.call_site.ctxt().is_root())
                    .and_then(|snippet| parse_env_macro_literal(&snippet));
                let doc_only = is_doc_only_env_expansion(expn, &expansions, &doc_attrs);
                match var {
                    Some(var) if doc_only && env_deps.contains(&var) => {
                        doc_only_vars.insert(var);
                    }
                    var => {
                        match &var {
                            Some(var) => {
                                value_bearing_vars.insert(var.clone());
                            }
                            None => opaque_value_bearing = true,
                        }
                        findings.push(CtfeViolation::new(
                            CtfeViolationKind::AmbientEnvMacro,
                            name.as_str(),
                            format!(
                                "built-in `{name}!` is expanded at {location}{}; the value \
                                 of an environment variable can reach code from here",
                                var.map(|v| format!(" for variable `{v}`"))
                                    .unwrap_or_default(),
                            ),
                        ));
                    }
                }
            }
        }
    }

    for cnum in loaded_proc_macro_crates(tcx) {
        if expanded_proc_macro_crates.contains(&cnum) {
            continue;
        }
        let crate_name = tcx.crate_name(cnum).as_str().to_owned();
        if config.reject_proc_macros {
            findings.push(CtfeViolation::new(
                CtfeViolationKind::AmbientProcMacro,
                crate_name.clone(),
                format!(
                    "procedural-macro crate `{crate_name}` was loaded into the compiler \
                     process; loading a procedural-macro shared library executes native \
                     code that cannot be audited from inside the compiler process"
                ),
            ));
        }
        proc_macros.insert(crate_name);
    }

    findings.extend(attribute_env_deps(
        &env_deps,
        &doc_only_vars,
        &value_bearing_vars,
        opaque_value_bearing,
    ));
    findings.extend(attribute_file_deps(&file_deps, fs_macro_refused));
    check_source_files(tcx, &mut findings);

    with_state(|s| {
        s.unconditional.extend(findings);
        s.env_deps = env_deps;
        s.doc_only_env_vars = doc_only_vars;
        s.file_deps = file_deps;
        s.proc_macros = proc_macros;
        s.ambient_audited = true;
    });
}

/// Checks that every source file of the local crate lies in the directory
/// of the crate root file.
///
/// The crate root is taken from the session's input, which `rustc`
/// (`14210df0e27ccd7d9e6a05b8085cbd438e4bbc65`) defines as
/// ([`compiler/rustc_session/src/config.rs` lines 991-1002](https://github.com/rust-lang/rust/blob/14210df0e27ccd7d9e6a05b8085cbd438e4bbc65/compiler/rustc_session/src/config.rs#L991-L1002)):
///
/// ```text
/// #[derive(Clone)]
/// pub enum Input {
///     /// Load source code from a file.
///     File(PathBuf),
///     /// Load source code from a string.
///     Str {
///         /// A string that is shown in place of a filename.
///         name: FileName,
///         /// An anonymous string containing the source code.
///         input: String,
///     },
/// }
/// ```
///
/// - `Input::File(path)`: the crate directory is the parent of `path`. For
///   a bare relative root such as `lib.rs` the parent is the empty path,
///   which names no directory and which every path "starts with"; it is
///   read as `.`. Both the root file and its directory are resolved with
///   `canonicalize`; if either fails, or if the root file is not among the
///   crate's loaded files, the crate is refused
///   (`AmbientFsCrateRootUnresolvable`). Every other real file of the
///   crate is canonicalized too, which resolves symbolic links, and must
///   lie under the canonical crate directory
///   (`AmbientFsSourceOutsideCrateDir`).
/// - `Input::Str` (source read from standard input): the crate is refused
///   (`AmbientFsCrateRootUnresolvable`). The capture records the crate's
///   source files by path and digest; text that arrived on standard input
///   is in none of them, so a unit captured from it would name no source
///   for its root. There is also no crate directory, so every real file
///   such a crate loads is reported as outside it.
///
/// The files are the session's source map entries that belong to the local
/// crate; besides modules this includes files read by `include!`,
/// `include_str!`, and `include_bytes!`.
///
/// "Outside" is a statement about location only. A package that keeps a
/// module next to `src/` instead of inside it is refused.
///
/// Not covered: paths are resolved when this function runs, after the
/// compiler read the files; a file system that changes in between is not
/// detected.
fn check_source_files(tcx: TyCtxt<'_>, findings: &mut Vec<CtfeViolation>) {
    let local_files: Vec<Option<PathBuf>> = tcx
        .sess
        .source_map()
        .files()
        .iter()
        .filter(|file| file.cnum == LOCAL_CRATE)
        .filter_map(|file| match &file.name {
            FileName::Real(real) => Some(real.local_path().map(Path::to_path_buf)),
            _ => None,
        })
        .collect();
    let outside = |path: &Path, why: &str| {
        CtfeViolation::new(
            CtfeViolationKind::AmbientFsSourceOutsideCrateDir,
            path.display().to_string(),
            format!("source file `{}` {why}", path.display()),
        )
    };
    let unnamed = || {
        CtfeViolation::new(
            CtfeViolationKind::AmbientFsSourceOutsideCrateDir,
            "<remapped>",
            "a source file of the crate has no local path, so its location cannot be checked",
        )
    };
    match &tcx.sess.io.input {
        Input::Str { .. } => {
            findings.push(CtfeViolation::new(
                CtfeViolationKind::AmbientFsCrateRootUnresolvable,
                "<stdin>",
                "the crate root was not read from a file, so no source file that the capture \
                 records holds the text of the program",
            ));
            for file in &local_files {
                findings.push(match file {
                    Some(path) => outside(
                        path,
                        "is loaded although the crate root was not read from a file",
                    ),
                    None => unnamed(),
                });
            }
        }
        Input::File(root) => {
            let unresolvable = |why: String| {
                CtfeViolation::new(
                    CtfeViolationKind::AmbientFsCrateRootUnresolvable,
                    root.display().to_string(),
                    format!("crate root `{}` {why}", root.display()),
                )
            };
            let root_dir = match root.parent() {
                Some(parent) if !parent.as_os_str().is_empty() => parent.to_path_buf(),
                _ => PathBuf::from("."),
            };
            let (canonical_root, canonical_dir) = match (
                std::fs::canonicalize(root),
                std::fs::canonicalize(&root_dir),
            ) {
                (Ok(file), Ok(dir)) => (file, dir),
                (Err(err), _) | (_, Err(err)) => {
                    findings.push(unresolvable(format!("cannot be resolved: {err}")));
                    return;
                }
            };
            let mut root_seen = false;
            for file in &local_files {
                let Some(path) = file else {
                    findings.push(unnamed());
                    continue;
                };
                match std::fs::canonicalize(path) {
                    Ok(canonical) => {
                        if canonical == canonical_root {
                            root_seen = true;
                        }
                        if !canonical.starts_with(&canonical_dir) {
                            findings.push(outside(
                                path,
                                "lies outside the directory of the crate root",
                            ));
                        }
                    }
                    Err(err) => {
                        findings.push(outside(path, &format!("cannot be resolved: {err}")));
                    }
                }
            }
            if !root_seen {
                findings.push(unresolvable(
                    "is not among the source files the compiler loaded".to_owned(),
                ));
            }
        }
    }
}

// --- Verdict ---------------------------------------------------------------

/// Collects the violations of every body reachable from `roots`.
///
/// `allow_static_ref` is set when the roots are `static` initializers. Even
/// then a reference to a static is tolerated only in a body that is itself
/// a `static` initializer (or one of its promoted constants); a function
/// called by the initializer gets no such permission.
///
/// A violation found in a body other than a root is reported with the chain
/// of bodies that leads to it, so that the reader can tell which constant
/// of the crate is responsible for a finding inside a dependency.
fn collect_bfs_violations(
    state: &CtfeAuditState,
    roots: impl IntoIterator<Item = BodyKey>,
    allow_static_ref: bool,
    out: &mut BTreeSet<CtfeViolation>,
) {
    let mut queue: VecDeque<BodyKey> = VecDeque::new();
    let mut parent: BTreeMap<BodyKey, Option<BodyKey>> = BTreeMap::new();
    for root in roots {
        if let std::collections::btree_map::Entry::Vacant(slot) = parent.entry(root) {
            slot.insert(None);
            queue.push_back(root);
        }
    }
    let describe = |key: BodyKey| -> String {
        let path = state
            .body_summaries
            .get(&key)
            .map(|summary| summary.path.as_str())
            .filter(|path| !path.is_empty())
            .unwrap_or("<body without compile-time MIR>");
        match key.promoted {
            Some(index) => format!("`{path}` (promoted constant {index})"),
            None => format!("`{path}`"),
        }
    };
    let reached = |parent: &BTreeMap<BodyKey, Option<BodyKey>>, key: BodyKey| -> String {
        let mut chain = vec![describe(key)];
        let mut cursor = key;
        while let Some(Some(up)) = parent.get(&cursor) {
            chain.push(describe(*up));
            cursor = *up;
        }
        if chain.len() == 1 {
            return String::new();
        }
        chain.reverse();
        format!(" (reached through {})", chain.join(" -> "))
    };
    while let Some(key) = queue.pop_front() {
        let note = reached(&parent, key);
        let with_note = |v: &CtfeViolation| CtfeViolation {
            message: format!("{}{note}", v.message),
            ..v.clone()
        };
        if let Some(findings) = state.pre_remap_findings.get(&key) {
            out.extend(findings.iter().map(with_note));
        }
        if let Some(summary) = state.body_summaries.get(&key) {
            let exempt_static_ref = allow_static_ref && summary.is_static_initializer;
            for v in &summary.violations {
                if v.kind == CtfeViolationKind::CtfeStaticRef && exempt_static_ref {
                    continue;
                }
                out.insert(with_note(v));
            }
            for &callee in &summary.callees {
                if let std::collections::btree_map::Entry::Vacant(slot) = parent.entry(callee) {
                    slot.insert(Some(key));
                    queue.push_back(callee);
                }
            }
        }
    }
}

/// The violations recorded so far in the current session.
///
/// Used by the driver between the audit and the capture, so that a refused
/// crate is not captured at all. [`SessionGuard::finalize`] repeats the
/// check after the compiler has returned.
pub fn current_violations() -> Vec<CtfeViolation> {
    with_state(|s| collect_violations(s).into_iter().collect()).unwrap_or_else(|| {
        vec![CtfeViolation::new(
            CtfeViolationKind::GuardAuditIncomplete,
            "session",
            "the capture guard has no state for this session",
        )]
    })
}

fn collect_violations(state: &CtfeAuditState) -> BTreeSet<CtfeViolation> {
    let mut found: BTreeSet<CtfeViolation> = state.unconditional.clone();
    if !state.hooks_installed {
        found.insert(CtfeViolation::new(
            CtfeViolationKind::GuardHooksNotInstalled,
            "hooks",
            format!(
                "the capture guard's query hooks were not installed{}",
                state
                    .install_error
                    .as_ref()
                    .map(|e| format!(": {e}"))
                    .unwrap_or_default(),
            ),
        ));
    }
    collect_bfs_violations(
        state,
        state
            .eval_roots
            .iter()
            .chain(state.local_const_roots.iter())
            .chain(state.selected_const_roots.iter())
            .copied(),
        false,
        &mut found,
    );
    collect_bfs_violations(state, state.static_roots.iter().copied(), true, &mut found);
    found
}

/// The bodies reachable from a root that the guard never tried to scan.
///
/// [`drain_worklist`] adds a body to `closed_bodies` when it visits it:
/// it then asks the compiler for the body's compile-time MIR, which runs
/// the hook that summarizes it, or finds that there is none. It can only
/// do so while the compiler is alive. A body that becomes reachable later
/// has no summary, and [`collect_bfs_violations`] cannot tell that from a
/// body without compile-time MIR: it would pass over it in silence.
///
/// [`build_report`] therefore refuses a session in which some reachable
/// body is not in `closed_bodies`. The verdict then does not depend on
/// every late evaluation being followed by another scan
/// ([`drain_post_analysis_if_idle`]); a scan that is missing costs a
/// refusal, not an unaudited manifest.
fn unscanned_reachable_bodies(state: &CtfeAuditState) -> Vec<BodyKey> {
    let mut seen: BTreeSet<BodyKey> = BTreeSet::new();
    let mut queue: VecDeque<BodyKey> = state
        .eval_roots
        .iter()
        .chain(state.local_const_roots.iter())
        .chain(state.static_roots.iter())
        .chain(state.selected_const_roots.iter())
        .copied()
        .collect();
    let mut unscanned = Vec::new();
    while let Some(key) = queue.pop_front() {
        if !seen.insert(key) {
            continue;
        }
        if !state.closed_bodies.contains(&key) {
            unscanned.push(key);
        }
        if let Some(summary) = state.body_summaries.get(&key) {
            queue.extend(summary.callees.iter().copied());
        }
    }
    unscanned
}

fn build_report(state: &CtfeAuditState, compiler_succeeded: bool) -> CtfeAuditReport {
    let mut violations = collect_violations(state);
    let audited =
        state.ambient_audited && state.after_analysis_started && state.after_analysis_completed;
    if !audited {
        violations.insert(CtfeViolation::new(
            CtfeViolationKind::GuardAuditIncomplete,
            "audit",
            "the capture guard's audit after analysis did not run to completion",
        ));
    } else {
        // Without a completed audit nothing was scanned, and the finding
        // above says so once.
        for key in unscanned_reachable_bodies(state) {
            let subject = state
                .body_summaries
                .get(&key)
                .map(|summary| summary.path.clone())
                .filter(|path| !path.is_empty())
                .unwrap_or_else(|| format!("definition {}:{}", key.krate, key.index));
            violations.insert(CtfeViolation::new(
                CtfeViolationKind::GuardAuditIncomplete,
                subject,
                "a compile-time body became reachable after the capture guard last looked for \
                 new bodies and was never scanned",
            ));
        }
    }
    CtfeAuditReport {
        config: state.config,
        completed: audited && state.hooks_installed && compiler_succeeded,
        violations: violations.into_iter().collect(),
        env_deps: state.env_deps.iter().cloned().collect(),
        doc_only_env_vars: state.doc_only_env_vars.iter().cloned().collect(),
        file_deps: state.file_deps.iter().cloned().collect(),
        proc_macros: state.proc_macros.iter().cloned().collect(),
        hook_hits: state.hook_hits,
    }
}
