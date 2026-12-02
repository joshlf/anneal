//! Version-scoped `rustc_driver` backend for
//! `rustc 1.98.0-nightly (14210df0e 2026-05-31)` (`V2026_06_01`).
//!
//! All `rustc_private` compiler queries (`tcx.optimized_mir`, `tcx.layout_of`,
//! `tcx.fn_abi_of_instance`, `tcx.global_alloc`, and `anodized` / external
//! sidecar attribute extraction) live under this module directory so future
//! `rustc` versions can be added alongside it without modifying the outer
//! manifest protocol.

pub mod driver;
pub mod layout_lower;
pub mod mir_lower;
pub mod specs;

use crate::manifest::{MIR_DIALECT_V2026_06_01, RUSTC_COMMIT_SHA, RUSTC_VERSION_STRING};

/// Returns the dialect identifier and pinned `rustc` commit SHA handled by this
/// backend.
pub const fn backend_descriptor() -> (&'static str, &'static str, &'static str) {
    (
        MIR_DIALECT_V2026_06_01,
        RUSTC_VERSION_STRING,
        RUSTC_COMMIT_SHA,
    )
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::{SystemTime, UNIX_EPOCH};

    use crate::manifest::{
        ANNEAL_CAPTURE_DIR_ENV, ANNEAL_CAPTURE_FILTER_ENV, CapturedItemKind, UnitCaptureManifest,
        sha256_hex,
    };
    use crate::rustc_2026_06_01::driver::{
        decode_os_args, derive_unit_id, disambiguate_identifier, matches_capture_filter,
        normalize_wrapper_args, parse_capture_filter, run_with_args, run_with_args_and_filter,
        should_run_capture_for_args,
    };
    use crate::rustc_2026_06_01::mir_lower::{
        is_unnamed_const_def_path, verification_runtime_check_value,
    };

    fn unique_temp_dir(label: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("anneal-rustc-capture-{label}-{pid}-{nanos}"));
        fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    fn verify_captured_demo_artifacts(capture_dir: &Path) {
        let manifest_path = capture_dir.join("demo").join("UnitCaptureManifest.json");
        assert!(
            manifest_path.exists(),
            "expected UnitCaptureManifest.json at {}",
            manifest_path.display()
        );

        let manifest_json =
            fs::read_to_string(&manifest_path).expect("read UnitCaptureManifest.json");
        let parsed = UnitCaptureManifest::from_json_str(&manifest_json)
            .expect("parse UnitCaptureManifest.json");

        assert_eq!(parsed.unit_id, "demo");
        assert_eq!(parsed.crate_name, "demo");
        assert!(parsed.compilation_succeeded);
        assert!(!parsed.rust_sources.is_empty());
        assert!(!parsed.unit_targets.is_empty());

        let answer_target = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "demo::answer")
            .expect("find demo::answer in UnitCaptureManifest");
        assert_eq!(answer_target.item_kind, CapturedItemKind::Subject);
        assert_eq!(answer_target.associated_subject_def_id, None);
        assert_eq!(answer_target.lean_module_name, "Mir.Demo.answer");
        assert_eq!(answer_target.target.mir_module_path, "Mir/Demo/answer.lean");

        let lean_path = capture_dir
            .join("demo")
            .join(&answer_target.target.mir_module_path);
        assert!(
            lean_path.exists(),
            "expected emitted Lean module at {}",
            lean_path.display()
        );
        let lean_source = fs::read_to_string(&lean_path).expect("read Mir/Demo/answer.lean");
        assert_eq!(
            sha256_hex(lean_source.as_bytes()),
            answer_target.target.mir_module_sha256
        );
        assert!(lean_source.contains("namespace Mir.Demo.answer"));
        assert!(lean_source.contains("def layouts : LayoutTable :="));
        assert!(lean_source.contains("def body : CapturedMir :="));
        assert!(lean_source.contains("def defaultClaim : Claim :="));
        assert!(lean_source.contains("-- TypeLayout[0]: size="));
        assert!(lean_source.contains("-- bb0:"));

        let req_target = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "demo::__anodized_fn_requires_answer")
            .expect("find companion requires item");
        assert_eq!(req_target.item_kind, CapturedItemKind::InlineSpecRequires);
        assert_eq!(
            req_target.associated_subject_def_id.as_deref(),
            Some("demo::answer")
        );

        let ens_target = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "demo::__anodized_fn_ensures_answer")
            .expect("find companion ensures item");
        assert_eq!(ens_target.item_kind, CapturedItemKind::InlineSpecEnsures);
        assert_eq!(
            ens_target.associated_subject_def_id.as_deref(),
            Some("demo::answer")
        );

        let qual_target = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "demo::__anodized_fn_qualifiers_answer")
            .expect("find companion qualifiers item");
        assert_eq!(
            qual_target.item_kind,
            CapturedItemKind::InlineSpecQualifiers
        );
        assert_eq!(
            qual_target.associated_subject_def_id.as_deref(),
            Some("demo::answer")
        );

        let ext_req_target = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "demo::__anodized_fn_requires_ext_fn")
            .expect("find external spec requires item");
        assert_eq!(
            ext_req_target.item_kind,
            CapturedItemKind::InlineSpecRequires
        );
        assert_eq!(
            ext_req_target.associated_subject_def_id.as_deref(),
            Some("core::num::u32::wrapping_add")
        );

        let ext_marker = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "demo::__ANNEAL_EXT_SPEC_TARGET_ext_fn")
            .expect("find external spec marker item");
        assert_eq!(ext_marker.item_kind, CapturedItemKind::ExternalSpec);
        assert_eq!(
            ext_marker.associated_subject_def_id.as_deref(),
            Some("core::num::u32::wrapping_add")
        );

        let model_fn = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "demo::MyCounter")
            .expect("find model item");
        assert_eq!(model_fn.item_kind, CapturedItemKind::Model);
    }

    #[test]
    fn driver_captures_unit_manifest_and_mir_lean_modules() {
        let temp_root = unique_temp_dir("integration");
        let capture_dir = temp_root.join("capture");
        let out_dir = temp_root.join("out");
        fs::create_dir_all(&capture_dir).expect("create capture dir");
        fs::create_dir_all(&out_dir).expect("create out dir");

        let src_path = temp_root.join("demo_lib.rs");
        let sample_rust = r#"#![allow(dead_code, non_snake_case, non_upper_case_globals)]

pub fn answer(x: u32) -> u32 {
    x.wrapping_add(41)
}

pub const fn __anodized_fn_qualifiers_answer() -> (&'static str, bool, bool) {
    ("safe", false, false)
}

pub fn __anodized_fn_requires_answer(x: &u32) -> bool {
    *x < 100
}

pub fn __anodized_fn_ensures_answer(old_x: &u32, output: &u32) -> bool {
    *output == old_x.wrapping_add(41)
}

pub const __ANNEAL_EXT_SPEC_TARGET_ext_fn: &str = "core::num::u32::wrapping_add";

pub fn __anodized_fn_requires_ext_fn(_a: &u32, _b: &u32) -> bool {
    true
}

pub const __ANNEAL_MODEL_MyCounter: &str = "MyCounter";

pub fn MyCounter(val: u32) -> bool {
    val <= 1000
}
"#;
        fs::write(&src_path, sample_rust.as_bytes()).expect("write sample rust source");

        let args = vec![
            "anneal-rustc-capture".to_owned(),
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "demo".to_owned(),
            "--crate-type".to_owned(),
            "lib".to_owned(),
            "--edition=2024".to_owned(),
            "--out-dir".to_owned(),
            out_dir.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        let code = run_with_args(&args, Some(capture_dir.clone()), None);
        assert_eq!(
            code, 0,
            "expected run_with_args to succeed with exit code 0"
        );
        verify_captured_demo_artifacts(&capture_dir);

        // If the compiled binary is present alongside the test executable in
        // `target/debug/anneal-rustc-capture`, also exercise it as an external
        // subprocess wrapper.
        if let Ok(test_exe) = std::env::current_exe() {
            if let Some(debug_dir) = test_exe.parent().and_then(|p| p.parent()) {
                let candidate_bin = debug_dir.join("anneal-rustc-capture");
                if candidate_bin.exists() {
                    let sub_capture_dir = temp_root.join("sub_capture");
                    let sub_out_dir = temp_root.join("sub_out");
                    fs::create_dir_all(&sub_capture_dir).expect("create sub_capture dir");
                    fs::create_dir_all(&sub_out_dir).expect("create sub_out dir");

                    let output = Command::new(&candidate_bin)
                        .arg("rustc")
                        .arg("--crate-name")
                        .arg("demo")
                        .arg("--crate-type")
                        .arg("lib")
                        .arg("--edition=2024")
                        .arg("--out-dir")
                        .arg(&sub_out_dir)
                        .arg(&src_path)
                        .env(ANNEAL_CAPTURE_DIR_ENV, &sub_capture_dir)
                        .output()
                        .expect("spawn anneal-rustc-capture subprocess");
                    assert!(
                        output.status.success(),
                        "subprocess failed: {}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                    verify_captured_demo_artifacts(&sub_capture_dir);
                }
            }
        }

        let _ = fs::remove_dir_all(&temp_root);
    }

    #[test]
    fn wrapper_arg_normalization_and_filtering() {
        let wrapped = vec![
            "/path/to/anneal-rustc-capture".to_owned(),
            "/rustup/toolchains/nightly/bin/rustc".to_owned(),
            "--crate-name".to_owned(),
            "my_crate".to_owned(),
            "src/lib.rs".to_owned(),
        ];
        let normalized = normalize_wrapper_args(&wrapped);
        assert_eq!(normalized[0], "/rustup/toolchains/nightly/bin/rustc");
        assert!(should_run_capture_for_args(&normalized));

        let version_query = vec!["rustc".to_owned(), "-vV".to_owned()];
        assert!(!should_run_capture_for_args(&version_query));

        let print_query = vec![
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "___".to_owned(),
            "--print=file-names".to_owned(),
            "src/lib.rs".to_owned(),
        ];
        assert!(!should_run_capture_for_args(&print_query));

        let build_script = vec![
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "build_script_build".to_owned(),
            "build.rs".to_owned(),
        ];
        assert!(!should_run_capture_for_args(&build_script));

        let with_meta = vec![
            "rustc".to_owned(),
            "-C".to_owned(),
            "metadata=4f9a1c".to_owned(),
        ];
        assert_eq!(derive_unit_id("demo", &with_meta), "demo-4f9a1c");

        let temp_install = unique_temp_dir("packaged-sysroot");
        let bin_dir = temp_install.join("bin");
        let rustlib_dir = temp_install.join("rust/lib/rustlib");
        fs::create_dir_all(&bin_dir).expect("create packaged bin dir");
        fs::create_dir_all(&rustlib_dir).expect("create packaged rustlib dir");
        let direct_driver = bin_dir.join("anneal-rustc-capture");
        let direct_args = vec![
            direct_driver.to_string_lossy().into_owned(),
            "--crate-name".to_owned(),
            "my_crate".to_owned(),
            "src/lib.rs".to_owned(),
        ];
        let normalized_direct = normalize_wrapper_args(&direct_args);
        let expected_sysroot = temp_install.join("rust").to_string_lossy().into_owned();
        assert!(
            normalized_direct
                .windows(2)
                .any(|w| w[0] == "--sysroot" && w[1] == expected_sysroot),
            "expected packaged sysroot {expected_sysroot} in {normalized_direct:?}"
        );
        let _ = fs::remove_dir_all(&temp_install);

        let valid_os = vec![
            std::ffi::OsString::from("anneal-rustc-capture"),
            std::ffi::OsString::from("--version"),
        ];
        assert_eq!(
            decode_os_args(valid_os).expect("decode valid UTF-8 args"),
            vec!["anneal-rustc-capture".to_owned(), "--version".to_owned()]
        );

        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStringExt;
            let bad_prog = vec![
                std::ffi::OsString::from_vec(vec![b'a', 0xff]),
                std::ffi::OsString::from("--version"),
            ];
            let prog_err = decode_os_args(bad_prog).expect_err("reject non-UTF-8 program name");
            assert!(prog_err.contains("compiler program name is not UTF-8"));

            let bad_arg = vec![
                std::ffi::OsString::from("anneal-rustc-capture"),
                std::ffi::OsString::from_vec(vec![b'-', 0xfe]),
            ];
            let arg_err = decode_os_args(bad_arg).expect_err("reject non-UTF-8 argument");
            assert!(arg_err.contains("compiler argument is not UTF-8"));
        }
    }

    #[test]
    fn driver_captures_enums_arrays_refs_and_calls_mir_ast() {
        let temp_root = unique_temp_dir("rich-mir");
        let capture_dir = temp_root.join("capture");
        let out_dir = temp_root.join("out");
        fs::create_dir_all(&capture_dir).expect("create capture dir");
        fs::create_dir_all(&out_dir).expect("create out dir");

        let src_path = temp_root.join("rich_lib.rs");
        let sample_rust = r#"#![allow(dead_code, internal_features)]
#![feature(custom_mir, core_intrinsics)]

use core::intrinsics::mir::*;

#[derive(Clone, Copy)]
pub enum Status {
    Ok(u32),
    Err(u32),
}

pub fn eval_status(s: Status, fallback: Option<u32>) -> u32 {
    match s {
        Status::Ok(v) => v,
        Status::Err(e) => match fallback {
            Some(f) => f.wrapping_add(e),
            None => e,
        },
    }
}

pub fn make_status_ok(x: u32) -> Status {
    Status::Ok(x)
}

#[custom_mir(dialect = "runtime", phase = "post-cleanup")]
pub fn set_status_discriminant(s: &mut Status) {
    mir! {
        {
            SetDiscriminant(*s, 1);
            Return()
        }
    }
}

pub fn array_repeat_and_index(v: u32, idx: usize) -> u32 {
    let arr: [u32; 3] = [v; 3];
    arr[idx]
}

pub fn ref_and_deref(mut x: u32) -> u32 {
    let mr: &mut u32 = &mut x;
    *mr = (*mr).wrapping_add(1);
    let sr: &u32 = &x;
    *sr
}

#[inline(never)]
pub fn helper_inc(x: u32) -> u32 {
    x.wrapping_add(1)
}

pub fn caller_invoke(x: u32) -> u32 {
    helper_inc(x)
}
"#;
        fs::write(&src_path, sample_rust.as_bytes()).expect("write rich rust source");

        let args = vec![
            "anneal-rustc-capture".to_owned(),
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "rich".to_owned(),
            "--crate-type".to_owned(),
            "lib".to_owned(),
            "--edition=2024".to_owned(),
            "--out-dir".to_owned(),
            out_dir.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        let code = run_with_args(&args, Some(capture_dir.clone()), None);
        assert_eq!(
            code, 0,
            "expected run_with_args to succeed with exit code 0"
        );

        let manifest_path = capture_dir.join("rich").join("UnitCaptureManifest.json");
        let manifest_json =
            fs::read_to_string(&manifest_path).expect("read UnitCaptureManifest.json");
        let parsed = UnitCaptureManifest::from_json_str(&manifest_json)
            .expect("parse UnitCaptureManifest.json");
        assert!(parsed.compilation_succeeded);

        let read_mir_module = |def_id: &str| -> String {
            let record = parsed
                .unit_targets
                .iter()
                .find(|t| t.target.def_id == def_id)
                .unwrap_or_else(|| panic!("find {def_id} in UnitCaptureManifest"));
            let lean_path = capture_dir
                .join("rich")
                .join(&record.target.mir_module_path);
            let source = fs::read_to_string(&lean_path)
                .unwrap_or_else(|e| panic!("read {}: {e}", lean_path.display()));
            assert_eq!(
                sha256_hex(source.as_bytes()),
                record.target.mir_module_sha256
            );
            source
        };

        // 1. Enums: Option<u32> and Status (Rvalue::Discriminant,
        //    StatementKind::SetDiscriminant, and ProjectionElem::Downcast +
        //    ProjectionElem::Field).
        let eval_status_lean = read_mir_module("rich::eval_status");
        assert!(eval_status_lean.contains("(RigidTy.adt \"rich::Status\" List.nil)"));
        assert!(
            eval_status_lean.contains(
                "(RigidTy.adt \"std::option::Option\" (List.cons (RigidTy.uint UintTy.u32) List.nil))"
            ) || eval_status_lean.contains(
                "(RigidTy.adt \"core::option::Option\" (List.cons (RigidTy.uint UintTy.u32) List.nil))"
            ),
            "eval_status_lean:\n{eval_status_lean}"
        );
        assert!(eval_status_lean.contains("(VariantsShape.multiple"));
        assert!(eval_status_lean.contains("(Rvalue.discriminant"));
        assert!(eval_status_lean.contains("(TerminatorKind.switchInt"));
        assert!(eval_status_lean.contains("(ProjectionElem.downcast (Option.some \"Ok\") 0)"));
        assert!(eval_status_lean.contains("(ProjectionElem.downcast (Option.some \"Err\") 1)"));
        assert!(eval_status_lean.contains("(ProjectionElem.downcast (Option.some \"Some\") 1)"));
        assert!(eval_status_lean.contains("(ProjectionElem.field 0"));

        let make_status_lean = read_mir_module("rich::make_status_ok");
        assert!(
            make_status_lean
                .contains("(Rvalue.aggregate (AggregateKind.adt \"rich::Status\" 0 Option.none)")
        );

        let set_discr_lean = read_mir_module("rich::set_status_discriminant");
        assert!(set_discr_lean.contains(
            "(StatementKind.setDiscriminant { local_ := 1, projection := (List.cons ProjectionElem.deref List.nil) } 1)"
        ));

        // 2. Fixed-size arrays ([u32; 3]), Rvalue::Repeat, and
        //    ProjectionElem::Index.
        let array_lean = read_mir_module("rich::array_repeat_and_index");
        assert!(array_lean.contains("(RigidTy.array (RigidTy.uint UintTy.u32) 3)"));
        assert!(array_lean.contains("(FieldsShape.array { bytes := 4 } 3)"));
        assert!(
            array_lean.contains(
                "(Rvalue.repeat (Operand.copy { local_ := 1, projection := List.nil }) 3)"
            )
        );
        assert!(array_lean.contains("(ProjectionElem.index"));

        // 3. References and dereferences (&u32, &mut u32, *r via Rvalue::Ref
        //    and ProjectionElem::Deref).
        let ref_lean = read_mir_module("rich::ref_and_deref");
        assert!(ref_lean.contains("(RigidTy.ref Mutability.mut (RigidTy.uint UintTy.u32))"));
        assert!(ref_lean.contains("(RigidTy.ref Mutability.not (RigidTy.uint UintTy.u32))"));
        assert!(ref_lean.contains(
            "(Rvalue.ref (BorrowKind.mut false) { local_ := 1, projection := List.nil })"
        ));
        assert!(
            ref_lean
                .contains("(Rvalue.ref BorrowKind.shared { local_ := 1, projection := List.nil })")
        );
        assert!(ref_lean.contains("ProjectionElem.deref"));

        // 4. Function calls (TerminatorKind::Call from a caller function to a
        //    helper function).
        let caller_lean = read_mir_module("rich::caller_invoke");
        assert!(caller_lean.contains("(TerminatorKind.call"));
        assert!(caller_lean.contains("(RigidTy.fnDef \"rich::helper_inc\" List.nil)"));

        let _ = fs::remove_dir_all(&temp_root);
    }

    #[test]
    fn driver_inlines_anodized_closure_wrappers_and_links_local_external_spec() {
        let temp_root = unique_temp_dir("anodized-inline");
        let capture_dir = temp_root.join("capture");
        let out_dir = temp_root.join("out");
        fs::create_dir_all(&capture_dir).expect("create capture dir");
        fs::create_dir_all(&out_dir).expect("create out dir");

        let src_path = temp_root.join("spec_lib.rs");
        let sample_rust = r#"#![allow(dead_code, non_snake_case, non_upper_case_globals)]

pub mod __ {
    pub fn coerce_input<T, F: FnOnce(T) -> bool>(_: F, _: &T) {}
    pub fn eval_once<T, F: FnOnce() -> T>(f: F) -> T {
        f()
    }
    pub fn eval<T, F: Fn() -> T>(f: F) -> T {
        f()
    }
    pub fn apply_keep<T, U, F: Fn(U) -> (T, U)>(f: F, v: U) -> (T, U) {
        f(v)
    }
}

pub fn local_target(x: u32) -> u32 {
    x
}

pub const __ANNEAL_EXT_SPEC_TARGET_local_target_spec: &str = "local_target";

pub fn local_target_spec(_x: u32) -> u32 {
    unreachable!()
}

pub fn __anodized_fn_requires_local_target_spec(x: u32) -> bool {
    let __anodized_check_0: bool = __::eval_once(|| x == 7);
    __anodized_check_0
}

pub fn __anodized_fn_ensures_local_target_spec(x: u32, __anodized_output: u32) -> bool {
    if false {
        __::coerce_input(|ref ret| *ret == x, &__anodized_output);
    }
    let __anodized_post_0: bool = __::eval(|| match __anodized_output {
        ref ret => *ret == x,
    });
    let (__anodized_post_1, __anodized_output): (bool, u32) =
        __::apply_keep(|ret: u32| (ret == 7, ret), __anodized_output);
    let _ = __anodized_output;
    __anodized_post_0 && __anodized_post_1
}
"#;
        fs::write(&src_path, sample_rust.as_bytes()).expect("write spec rust source");

        let args = vec![
            "anneal-rustc-capture".to_owned(),
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "spec_demo".to_owned(),
            "--crate-type".to_owned(),
            "lib".to_owned(),
            "--edition=2024".to_owned(),
            "--out-dir".to_owned(),
            out_dir.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        let code = run_with_args(&args, Some(capture_dir.clone()), None);
        assert_eq!(
            code, 0,
            "expected run_with_args to succeed with exit code 0"
        );

        let manifest_path = capture_dir
            .join("spec_demo")
            .join("UnitCaptureManifest.json");
        let manifest_json =
            fs::read_to_string(&manifest_path).expect("read UnitCaptureManifest.json");
        let parsed = UnitCaptureManifest::from_json_str(&manifest_json)
            .expect("parse UnitCaptureManifest.json");
        assert!(parsed.compilation_succeeded);

        let req_target = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "spec_demo::__anodized_fn_requires_local_target_spec")
            .expect("find external spec requires item");
        assert_eq!(req_target.item_kind, CapturedItemKind::InlineSpecRequires);
        assert_eq!(
            req_target.associated_subject_def_id.as_deref(),
            Some("spec_demo::local_target")
        );

        let ens_target = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "spec_demo::__anodized_fn_ensures_local_target_spec")
            .expect("find external spec ensures item");
        assert_eq!(ens_target.item_kind, CapturedItemKind::InlineSpecEnsures);
        assert_eq!(
            ens_target.associated_subject_def_id.as_deref(),
            Some("spec_demo::local_target")
        );

        let req_lean = fs::read_to_string(
            capture_dir
                .join("spec_demo")
                .join(&req_target.target.mir_module_path),
        )
        .expect("read requires lean module");
        assert!(!req_lean.contains("TerminatorKind.call"));
        assert!(!req_lean.contains("AggregateKind.closure"));
        assert!(req_lean.contains("BinOp.eq"));

        let ens_lean = fs::read_to_string(
            capture_dir
                .join("spec_demo")
                .join(&ens_target.target.mir_module_path),
        )
        .expect("read ensures lean module");
        assert!(!ens_lean.contains("TerminatorKind.call"));
        assert!(!ens_lean.contains("AggregateKind.closure"));
        assert!(ens_lean.contains("BinOp.eq"));

        let _ = fs::remove_dir_all(&temp_root);
    }

    #[test]
    fn driver_resolves_external_spec_targets_across_local_inherent_and_core_paths() {
        let temp_root = unique_temp_dir("ext-spec-target-resolution");
        let capture_dir = temp_root.join("capture");
        let out_dir = temp_root.join("out");
        fs::create_dir_all(&capture_dir).expect("create capture dir");
        fs::create_dir_all(&out_dir).expect("create out dir");

        let src_path = temp_root.join("ext_spec_lib.rs");
        let sample_rust = r#"#![allow(dead_code, non_snake_case, non_upper_case_globals)]

pub fn local_helper(x: u32) -> u32 {
    x.wrapping_add(1)
}

pub const __ANNEAL_EXT_SPEC_TARGET_ext_local_helper: &str = "crate::local_helper";
pub fn ext_local_helper(x: u32) -> u32 {
    let _: fn(u32) -> u32 = *::core::hint::black_box(&crate::local_helper);
    let _ = (x,);
    unreachable!()
}
pub fn __anodized_fn_requires_ext_local_helper(x: u32) -> bool {
    x < 100
}
pub fn __anodized_fn_ensures_ext_local_helper(x: u32, out: u32) -> bool {
    out == x.wrapping_add(1)
}

pub const __ANNEAL_EXT_SPEC_TARGET_ext_slice_len: &str = "<[u8]>::len";
pub fn ext_slice_len(s: &[u8]) -> usize {
    let _: fn(&[u8]) -> usize = *::core::hint::black_box(&<[u8]>::len);
    let _ = (s,);
    unreachable!()
}

pub const __ANNEAL_EXT_SPEC_TARGET_ext_raw_parts_mut: &str = "std::slice::from_raw_parts_mut";
pub unsafe fn ext_raw_parts_mut<'a>(data: *mut u8, len: usize) -> &'a mut [u8] {
    let _: unsafe fn(*mut u8, usize) -> &'a mut [u8] =
        *::core::hint::black_box(&std::slice::from_raw_parts_mut);
    let _ = (data, len);
    unreachable!()
}

pub trait MyTrait {
    fn trait_op(&self) -> u32;
}

pub struct LocalStruct(pub u32);

impl MyTrait for LocalStruct {
    fn trait_op(&self) -> u32 {
        self.0
    }
}

pub const __ANNEAL_EXT_SPEC_TARGET_ext_trait_impl_op: &str = "<LocalStruct as MyTrait>::trait_op";
pub fn ext_trait_impl_op(s: &LocalStruct) -> u32 {
    let _: fn(&LocalStruct) -> u32 =
        *::core::hint::black_box(&<LocalStruct as MyTrait>::trait_op);
    let _ = (s,);
    unreachable!()
}
"#;
        fs::write(&src_path, sample_rust.as_bytes()).expect("write ext_spec_lib.rs");

        let args = vec![
            "anneal-rustc-capture".to_owned(),
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "ext_spec_demo".to_owned(),
            "--crate-type".to_owned(),
            "lib".to_owned(),
            "--edition=2024".to_owned(),
            "--out-dir".to_owned(),
            out_dir.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        let code = run_with_args(&args, Some(capture_dir.clone()), None);
        assert_eq!(
            code, 0,
            "expected run_with_args to succeed with exit code 0"
        );

        let manifest_path = capture_dir
            .join("ext_spec_demo")
            .join("UnitCaptureManifest.json");
        let manifest_json =
            fs::read_to_string(&manifest_path).expect("read UnitCaptureManifest.json");
        let parsed = UnitCaptureManifest::from_json_str(&manifest_json)
            .expect("parse UnitCaptureManifest.json");
        assert!(parsed.compilation_succeeded);

        let local_ext = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "ext_spec_demo::ext_local_helper")
            .expect("find ext_local_helper");
        assert_eq!(local_ext.item_kind, CapturedItemKind::ExternalSpec);
        assert_eq!(
            local_ext.associated_subject_def_id.as_deref(),
            Some("ext_spec_demo::local_helper")
        );

        let local_req = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "ext_spec_demo::__anodized_fn_requires_ext_local_helper")
            .expect("find requires companion for ext_local_helper");
        assert_eq!(
            local_req.associated_subject_def_id.as_deref(),
            Some("ext_spec_demo::local_helper")
        );

        let slice_len_ext = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "ext_spec_demo::ext_slice_len")
            .expect("find clause-less ext_slice_len");
        assert_eq!(slice_len_ext.item_kind, CapturedItemKind::ExternalSpec);
        assert_eq!(
            slice_len_ext.associated_subject_def_id.as_deref(),
            Some("core::slice::<impl [T]>::len")
        );

        let raw_parts_ext = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "ext_spec_demo::ext_raw_parts_mut")
            .expect("find clause-less ext_raw_parts_mut");
        assert_eq!(raw_parts_ext.item_kind, CapturedItemKind::ExternalSpec);
        assert_eq!(
            raw_parts_ext.associated_subject_def_id.as_deref(),
            Some("core::slice::from_raw_parts_mut")
        );

        let trait_impl_ext = parsed
            .unit_targets
            .iter()
            .find(|t| t.target.def_id == "ext_spec_demo::ext_trait_impl_op")
            .expect("find ext_trait_impl_op");
        assert_eq!(trait_impl_ext.item_kind, CapturedItemKind::ExternalSpec);
        assert_eq!(
            trait_impl_ext.associated_subject_def_id.as_deref(),
            Some("ext_spec_demo::<LocalStruct as MyTrait>::trait_op")
        );

        let _ = fs::remove_dir_all(&temp_root);
    }

    #[test]
    fn driver_captures_type_invariant_and_unsafe_impl_targets() {
        let temp_root = unique_temp_dir("invariant-unsafe-impl");
        let capture_dir = temp_root.join("capture");
        let out_dir = temp_root.join("out");
        fs::create_dir_all(&capture_dir).expect("create capture dir");
        fs::create_dir_all(&out_dir).expect("create out dir");

        let src_path = temp_root.join("inv_lib.rs");
        let sample_rust = r#"#![allow(dead_code, non_snake_case)]

pub struct NonZeroCounter(pub u32);

impl NonZeroCounter {
    #[doc(hidden)]
    #[doc = "\u{200b}anneal::type_invariant=NonZeroCounter"]
    pub fn __anneal_type_invariant_non_zero_counter(&self) -> bool {
        self.0 > 0
    }
}

pub unsafe trait TrustedZeroable {}

unsafe impl TrustedZeroable for NonZeroCounter {}

#[doc(hidden)]
#[doc = "\u{200b}anneal::unsafe_impl=TrustedZeroable::NonZeroCounter"]
pub fn __anneal_unsafe_impl_TrustedZeroable_for_NonZeroCounter() -> bool {
    true
}

pub fn __anodized_fn_requires___anneal_unsafe_impl_TrustedZeroable_for_NonZeroCounter() -> bool {
    true
}
"#;
        fs::write(&src_path, sample_rust.as_bytes()).expect("write inv_lib.rs");

        let args = vec![
            "anneal-rustc-capture".to_owned(),
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "inv_demo".to_owned(),
            "--crate-type".to_owned(),
            "lib".to_owned(),
            "--edition=2024".to_owned(),
            "--out-dir".to_owned(),
            out_dir.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        let code = run_with_args(&args, Some(capture_dir.clone()), None);
        assert_eq!(
            code, 0,
            "expected run_with_args to succeed with exit code 0"
        );

        let manifest_path = capture_dir
            .join("inv_demo")
            .join("UnitCaptureManifest.json");
        let manifest_json =
            fs::read_to_string(&manifest_path).expect("read UnitCaptureManifest.json");
        let parsed = UnitCaptureManifest::from_json_str(&manifest_json)
            .expect("parse UnitCaptureManifest.json");
        assert!(parsed.compilation_succeeded);

        let inv_target = parsed
            .unit_targets
            .iter()
            .find(|t| {
                t.target.def_id
                    == "inv_demo::NonZeroCounter::__anneal_type_invariant_non_zero_counter"
            })
            .expect("find type invariant item in UnitCaptureManifest");
        assert_eq!(inv_target.item_kind, CapturedItemKind::TypeInvariant);
        assert_eq!(
            inv_target.associated_subject_def_id.as_deref(),
            Some("inv_demo::NonZeroCounter")
        );

        let unsafe_impl_target = parsed
            .unit_targets
            .iter()
            .find(|t| {
                t.target.def_id
                    == "inv_demo::__anneal_unsafe_impl_TrustedZeroable_for_NonZeroCounter"
            })
            .expect("find unsafe impl witness item in UnitCaptureManifest");
        assert_eq!(
            unsafe_impl_target.item_kind,
            CapturedItemKind::UnsafeTraitImpl
        );
        assert_eq!(
            unsafe_impl_target.associated_subject_def_id.as_deref(),
            Some("TrustedZeroable::NonZeroCounter")
        );

        let unsafe_impl_req = parsed
            .unit_targets
            .iter()
            .find(|t| {
                t.target.def_id
                    == "inv_demo::__anodized_fn_requires___anneal_unsafe_impl_TrustedZeroable_for_NonZeroCounter"
            })
            .expect("find requires companion for unsafe impl witness");
        assert_eq!(
            unsafe_impl_req.item_kind,
            CapturedItemKind::InlineSpecRequires
        );
        assert_eq!(
            unsafe_impl_req.associated_subject_def_id.as_deref(),
            Some("inv_demo::__anneal_unsafe_impl_TrustedZeroable_for_NonZeroCounter")
        );

        let _ = fs::remove_dir_all(&temp_root);
    }

    #[test]
    fn unit_helpers_detect_unnamed_consts_filters_and_collisions() {
        assert!(is_unnamed_const_def_path("_"));
        assert!(is_unnamed_const_def_path("zerocopy::_"));
        assert!(is_unnamed_const_def_path("zerocopy::util::macros::_"));
        assert!(!is_unnamed_const_def_path("zerocopy::NAMED_CONST"));
        assert!(!is_unnamed_const_def_path("zerocopy::__ANNEAL_SPEC_FOO"));
        assert!(!is_unnamed_const_def_path("zerocopy::leading__underscore"));

        assert_eq!(parse_capture_filter(None), Vec::<String>::new());
        assert_eq!(parse_capture_filter(Some(" ,  , ")), Vec::<String>::new());
        assert_eq!(
            parse_capture_filter(Some(" checked_scale , foo::bar , ")),
            vec!["checked_scale".to_owned(), "foo::bar".to_owned()]
        );

        let patterns = parse_capture_filter(Some("checked_scale,special_stem"));
        assert!(matches_capture_filter(
            "demo::ffi::checked_scale",
            "ffi_checked_scale",
            &patterns
        ));
        assert!(matches_capture_filter(
            "demo::unmatched_path",
            "my_special_stem_v1",
            &patterns
        ));
        assert!(!matches_capture_filter(
            "demo::other_fn",
            "other_fn",
            &patterns
        ));
        assert!(matches_capture_filter("demo::anything", "anything", &[]));

        let mut used = std::collections::BTreeSet::new();
        let mut counts = std::collections::BTreeMap::new();
        assert_eq!(
            disambiguate_identifier("Zerocopy_impl_foo", &mut used, &mut counts),
            "Zerocopy_impl_foo"
        );
        assert_eq!(
            disambiguate_identifier("Zerocopy_impl_foo", &mut used, &mut counts),
            "Zerocopy_impl_foo_2"
        );
        assert_eq!(
            disambiguate_identifier("Zerocopy_impl_foo", &mut used, &mut counts),
            "Zerocopy_impl_foo_3"
        );
    }

    #[test]
    fn runtime_checks_fix_ub_checks_true_and_keep_session_flags() {
        use rustc_middle::mir::RuntimeChecks;

        // The verification policy ignores the session for `UbChecks` and
        // defers to it for the other runtime checks.
        assert!(verification_runtime_check_value(
            RuntimeChecks::UbChecks,
            |_| false
        ));
        assert!(!verification_runtime_check_value(
            RuntimeChecks::OverflowChecks,
            |_| false
        ));
        assert!(verification_runtime_check_value(
            RuntimeChecks::OverflowChecks,
            |_| true
        ));
        assert!(!verification_runtime_check_value(
            RuntimeChecks::ContractChecks,
            |_| false
        ));

        // End to end: with debug assertions and overflow checks disabled,
        // `rustc` evaluates both operands to `false`. `-Zmir-opt-level=0` keeps
        // `InstSimplify` from folding the `UbChecks` operand before capture, as
        // `#![rustc_preserve_ub_checks]` does for `core`.
        let temp_root = unique_temp_dir("runtime-checks");
        let capture_dir = temp_root.join("capture");
        let out_dir = temp_root.join("out");
        fs::create_dir_all(&capture_dir).expect("create capture dir");
        fs::create_dir_all(&out_dir).expect("create out dir");

        let src_path = temp_root.join("rt_checks.rs");
        let sample_rust = r#"#![allow(internal_features)]
#![feature(core_intrinsics)]

pub fn ub_checks_flag() -> bool {
    core::intrinsics::ub_checks()
}

pub fn overflow_checks_flag() -> bool {
    core::intrinsics::overflow_checks()
}
"#;
        fs::write(&src_path, sample_rust.as_bytes()).expect("write rt_checks.rs");

        let args = vec![
            "anneal-rustc-capture".to_owned(),
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "rt_checks".to_owned(),
            "--crate-type".to_owned(),
            "lib".to_owned(),
            "--edition=2024".to_owned(),
            "-Zmir-opt-level=0".to_owned(),
            "-Cdebug-assertions=off".to_owned(),
            "-Coverflow-checks=off".to_owned(),
            "--out-dir".to_owned(),
            out_dir.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        let code = run_with_args(&args, Some(capture_dir.clone()), None);
        assert_eq!(
            code, 0,
            "expected run_with_args to succeed with exit code 0"
        );

        let manifest_path = capture_dir
            .join("rt_checks")
            .join("UnitCaptureManifest.json");
        let manifest_json =
            fs::read_to_string(&manifest_path).expect("read UnitCaptureManifest.json");
        let parsed = UnitCaptureManifest::from_json_str(&manifest_json)
            .expect("parse UnitCaptureManifest.json");
        assert!(parsed.compilation_succeeded);

        let read_mir_module = |def_id: &str| -> String {
            let record = parsed
                .unit_targets
                .iter()
                .find(|t| t.target.def_id == def_id)
                .unwrap_or_else(|| panic!("find {def_id} in UnitCaptureManifest"));
            let lean_path = capture_dir
                .join("rt_checks")
                .join(&record.target.mir_module_path);
            fs::read_to_string(&lean_path)
                .unwrap_or_else(|e| panic!("read {}: {e}", lean_path.display()))
        };

        let true_const = "(ConstValue.scalar (ConstScalar.int { bits := 1, sizeBytes := 1 }))";
        let false_const = "(ConstValue.scalar (ConstScalar.int { bits := 0, sizeBytes := 1 }))";

        let ub_lean = read_mir_module("rt_checks::ub_checks_flag");
        assert!(ub_lean.contains(true_const), "ub_checks_flag:\n{ub_lean}");
        assert!(!ub_lean.contains(false_const), "ub_checks_flag:\n{ub_lean}");

        let overflow_lean = read_mir_module("rt_checks::overflow_checks_flag");
        assert!(
            overflow_lean.contains(false_const),
            "overflow_checks_flag:\n{overflow_lean}"
        );
        assert!(
            !overflow_lean.contains(true_const),
            "overflow_checks_flag:\n{overflow_lean}"
        );

        let _ = fs::remove_dir_all(&temp_root);
    }

    #[test]
    fn driver_names_intrinsics_by_defining_path_in_std_crates() {
        // A crate that links `std` sees `core::intrinsics` through the
        // `std::intrinsics` re-export. Intrinsic callees must still be named
        // `core::intrinsics::*`, the paths the MIR semantics recognize, while
        // other re-exported items keep their visible `std::` paths. The
        // assertions inspect `RigidTy.fnDef` terms because the emitted module's
        // `-- bb` comments print rustc's own MIR, which uses visible paths.
        let temp_root = unique_temp_dir("intrinsic-paths");
        let capture_dir = temp_root.join("capture");
        let out_dir = temp_root.join("out");
        fs::create_dir_all(&capture_dir).expect("create capture dir");
        fs::create_dir_all(&out_dir).expect("create out dir");

        let src_path = temp_root.join("ipath.rs");
        let sample_rust = r#"#![allow(internal_features)]
#![feature(core_intrinsics)]

pub fn pop(x: u32) -> u32 {
    core::intrinsics::ctpop(x)
}

pub fn ediv(a: u32, b: u32) -> u32 {
    unsafe { std::intrinsics::exact_div(a, b) }
}

pub fn hint(x: bool) -> u32 {
    if x {
        unsafe { core::hint::unreachable_unchecked() }
    }
    7
}
"#;
        fs::write(&src_path, sample_rust.as_bytes()).expect("write ipath.rs");

        let args = vec![
            "anneal-rustc-capture".to_owned(),
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "ipath".to_owned(),
            "--crate-type".to_owned(),
            "lib".to_owned(),
            "--edition=2024".to_owned(),
            "-Zmir-opt-level=0".to_owned(),
            "--out-dir".to_owned(),
            out_dir.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        let code = run_with_args(&args, Some(capture_dir.clone()), None);
        assert_eq!(
            code, 0,
            "expected run_with_args to succeed with exit code 0"
        );

        let manifest_path = capture_dir.join("ipath").join("UnitCaptureManifest.json");
        let manifest_json =
            fs::read_to_string(&manifest_path).expect("read UnitCaptureManifest.json");
        let parsed = UnitCaptureManifest::from_json_str(&manifest_json)
            .expect("parse UnitCaptureManifest.json");
        assert!(parsed.compilation_succeeded);

        let read_mir_module = |def_id: &str| -> String {
            let record = parsed
                .unit_targets
                .iter()
                .find(|t| t.target.def_id == def_id)
                .unwrap_or_else(|| panic!("find {def_id} in UnitCaptureManifest"));
            let lean_path = capture_dir
                .join("ipath")
                .join(&record.target.mir_module_path);
            fs::read_to_string(&lean_path)
                .unwrap_or_else(|e| panic!("read {}: {e}", lean_path.display()))
        };

        let pop_lean = read_mir_module("ipath::pop");
        assert!(
            pop_lean.contains("(RigidTy.fnDef \"core::intrinsics::ctpop\""),
            "pop:\n{pop_lean}"
        );
        assert!(
            !pop_lean.contains("(RigidTy.fnDef \"std::intrinsics::"),
            "pop:\n{pop_lean}"
        );

        let ediv_lean = read_mir_module("ipath::ediv");
        assert!(
            ediv_lean.contains("(RigidTy.fnDef \"core::intrinsics::exact_div\""),
            "ediv:\n{ediv_lean}"
        );
        assert!(
            !ediv_lean.contains("(RigidTy.fnDef \"std::intrinsics::"),
            "ediv:\n{ediv_lean}"
        );

        let hint_lean = read_mir_module("ipath::hint");
        assert!(
            hint_lean.contains("(RigidTy.fnDef \"core::hint::unreachable_unchecked\""),
            "hint:\n{hint_lean}"
        );

        let _ = fs::remove_dir_all(&temp_root);
    }

    #[test]
    fn driver_skips_anonymous_consts_disambiguates_collisions_and_applies_filter() {
        use std::collections::BTreeSet;

        let temp_root = unique_temp_dir("large-crate-filter");
        let capture_all_dir = temp_root.join("capture_all");
        let capture_filtered_dir = temp_root.join("capture_filtered");
        let out_dir = temp_root.join("out");
        fs::create_dir_all(&capture_all_dir).expect("create capture_all dir");
        fs::create_dir_all(&capture_filtered_dir).expect("create capture_filtered dir");
        fs::create_dir_all(&out_dir).expect("create out dir");

        let src_path = temp_root.join("large_crate_lib.rs");
        // This fixture exercises all three large-crate features:
        // 1. Multiple `const _: () = ...` static assertions (must be skipped)
        //    alongside a named `pub const NAMED_LIMIT: u32` (must be kept).
        // 2. Items that produce identical sanitized item stems (`pub mod a {
        //    pub fn b() }` vs `pub fn a_b()`, plus two generic `impl` blocks
        //    defining methods with identical sanitized stems) so collision
        //    disambiguation (`_2`, `_3`) is exercised.
        // 3. A filtered target (`keep_target`) with `anodized`-style companion
        //    functions (`__anodized_fn_requires_keep_target` and
        //    `__anodized_fn_ensures_keep_target`) and an unrelated function
        //    (`unselected_helper`) that `ANNEAL_CAPTURE_FILTER=keep_target`
        //    must exclude.
        let sample_rust = r#"#![allow(dead_code, non_snake_case)]

const _: () = {
    assert!(1 + 1 == 2);
};

pub mod nested {
    const _: usize = 0;
}

pub const NAMED_LIMIT: u32 = 100;

pub mod dup {
    pub fn item(x: u32) -> u32 {
        x
    }
}

pub fn dup_item(x: u32) -> u32 {
    x.wrapping_add(1)
}

pub fn outer_scope() -> u32 {
    fn inner_helper() -> u32 {
        10
    }
    let first = inner_helper();
    {
        fn inner_helper() -> u32 {
            20
        }
        first + inner_helper()
    }
}

pub fn keep_target(x: u32) -> u32 {
    x
}

pub fn __anodized_fn_requires_keep_target(x: u32) -> bool {
    x < NAMED_LIMIT
}

pub fn __anodized_fn_ensures_keep_target(x: u32, output: u32) -> bool {
    output == x
}

pub fn unselected_helper(y: u32) -> u32 {
    y
}
"#;
        fs::write(&src_path, sample_rust.as_bytes()).expect("write large_crate_lib.rs");

        let args = vec![
            "anneal-rustc-capture".to_owned(),
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "large_demo".to_owned(),
            "--crate-type".to_owned(),
            "lib".to_owned(),
            "--edition=2024".to_owned(),
            "--out-dir".to_owned(),
            out_dir.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        // 1. Unfiltered capture: verify anonymous const skipping and collision
        // disambiguation.
        let code_all = run_with_args_and_filter(&args, Some(capture_all_dir.clone()), None, None);
        assert_eq!(code_all, 0, "unfiltered capture must succeed");

        let all_manifest_path = capture_all_dir
            .join("large_demo")
            .join("UnitCaptureManifest.json");
        let all_manifest_json =
            fs::read_to_string(&all_manifest_path).expect("read unfiltered manifest");
        let all_parsed = UnitCaptureManifest::from_json_str(&all_manifest_json)
            .expect("parse unfiltered manifest");
        assert!(all_parsed.compilation_succeeded);

        // No anonymous `const _` items may appear in `unit_targets`.
        for rec in &all_parsed.unit_targets {
            assert!(
                !rec.target.def_id.ends_with("::_") && rec.target.def_id != "_",
                "anonymous const should have been skipped, found {}",
                rec.target.def_id
            );
        }

        // Named constant `NAMED_LIMIT` must still be captured.
        assert!(
            all_parsed
                .unit_targets
                .iter()
                .any(|t| t.target.def_id == "large_demo::NAMED_LIMIT"),
            "expected named constant large_demo::NAMED_LIMIT to be captured"
        );

        // Every emitted `def_id`, `lean_module_name`, and `mir_module_path`
        // must be unique across `unit_targets`, with `_2` disambiguating the
        // colliding stems.
        let mut seen_def_ids = BTreeSet::new();
        let mut seen_lean_modules = BTreeSet::new();
        let mut seen_mir_paths = BTreeSet::new();
        for rec in &all_parsed.unit_targets {
            assert!(
                seen_def_ids.insert(rec.target.def_id.clone()),
                "duplicate def_id in UnitCaptureManifest: {}",
                rec.target.def_id
            );
            assert!(
                seen_lean_modules.insert(rec.lean_module_name.clone()),
                "duplicate lean_module_name in UnitCaptureManifest: {}",
                rec.lean_module_name
            );
            assert!(
                seen_mir_paths.insert(rec.target.mir_module_path.clone()),
                "duplicate mir_module_path in UnitCaptureManifest: {}",
                rec.target.mir_module_path
            );
        }
        assert!(
            seen_lean_modules.contains("Mir.LargeDemo.dup_item")
                && seen_lean_modules.contains("Mir.LargeDemo.dup_item_2"),
            "expected colliding dup::item and dup_item stems to disambiguate with _2: {seen_lean_modules:?}"
        );
        assert!(
            seen_def_ids.contains("large_demo::outer_scope::inner_helper")
                && seen_def_ids.contains("large_demo::outer_scope::inner_helper_2"),
            "expected colliding inner_helper def_ids to disambiguate with _2: {seen_def_ids:?}"
        );
        assert!(
            seen_lean_modules.contains("Mir.LargeDemo.outer_scope_inner_helper")
                && seen_lean_modules.contains("Mir.LargeDemo.outer_scope_inner_helper_2"),
            "expected colliding inner_helper stems to disambiguate with _2: {seen_lean_modules:?}"
        );

        // 2. Filtered capture (`keep_target`): verify that only `keep_target`
        // and its associated companion specs are emitted.
        let code_filtered = run_with_args_and_filter(
            &args,
            Some(capture_filtered_dir.clone()),
            None,
            Some("keep_target".to_owned()),
        );
        assert_eq!(code_filtered, 0, "filtered capture must succeed");

        let filtered_manifest_path = capture_filtered_dir
            .join("large_demo")
            .join("UnitCaptureManifest.json");
        let filtered_manifest_json =
            fs::read_to_string(&filtered_manifest_path).expect("read filtered manifest");
        let filtered_parsed = UnitCaptureManifest::from_json_str(&filtered_manifest_json)
            .expect("parse filtered manifest");
        assert!(filtered_parsed.compilation_succeeded);

        let filtered_def_ids: Vec<&str> = filtered_parsed
            .unit_targets
            .iter()
            .map(|t| t.target.def_id.as_str())
            .collect();
        assert_eq!(
            filtered_def_ids,
            vec![
                "large_demo::__anodized_fn_ensures_keep_target",
                "large_demo::__anodized_fn_requires_keep_target",
                "large_demo::keep_target",
            ],
            "expected ANNEAL_CAPTURE_FILTER={} to keep only keep_target and its spec companions",
            ANNEAL_CAPTURE_FILTER_ENV
        );

        let _ = fs::remove_dir_all(&temp_root);
    }

    #[test]
    fn driver_captures_generic_functions_and_trait_impls() {
        use std::process::Command;

        let temp_root = unique_temp_dir("generics-traits");
        let capture_dir = temp_root.join("capture");
        let out_dir = temp_root.join("out");
        fs::create_dir_all(&capture_dir).expect("create capture dir");
        fs::create_dir_all(&out_dir).expect("create out dir");

        let src_path = temp_root.join("demo_generics.rs");
        let sample_rust = r#"#![allow(dead_code, non_snake_case, non_upper_case_globals)]

#[derive(Copy, Clone)]
pub struct Wrapper<T>(pub T);

#[derive(Copy, Clone)]
pub struct Pair<A, B>(pub A, pub B);

#[derive(Copy, Clone)]
pub struct PairWithHeader<T> {
    pub header: u64,
    pub payload: T,
}

pub fn swap_pair<'a, T: Copy, U: Copy>(_tag: &'a u32, a: T, b: U) -> (U, T) {
    (b, a)
}

pub fn wrap_array<T: Copy>(x: T) -> [T; 2] {
    [x, x]
}

pub fn wrap_opt<T: Copy>(x: T) -> Option<T> {
    Some(x)
}

pub fn make_header_pair<T: Copy>(header: u64, payload: T) -> PairWithHeader<T> {
    PairWithHeader { header, payload }
}

impl<T: Copy> Pair<T, TypeA> {
    pub fn first(self) -> T {
        self.0
    }
}

impl<T: Copy> Pair<T, TypeB> {
    pub fn first(self) -> T {
        self.0
    }
}

impl<T: Copy> Pair<T, T> {
    pub fn diag_first(self) -> T {
        self.0
    }
}

impl<T: Copy> Wrapper<T> {
    pub fn get(self) -> T {
        self.0
    }

    pub fn pair_with<U: Copy>(self, u: U) -> (T, U) {
        (self.0, u)
    }
}

impl Wrapper<u32> {
    pub fn spec_tag(self) -> u32 {
        self.0
    }
}

impl Wrapper<u64> {
    pub fn spec_tag(self) -> u32 {
        self.0 as u32
    }
}

pub trait MyTrait {
    type Assoc;
    fn method(&self) -> Self::Assoc;
}

pub struct TypeA;
pub struct TypeB;

impl MyTrait for TypeA {
    type Assoc = u32;
    fn method(&self) -> u32 {
        1
    }
}

impl MyTrait for TypeB {
    type Assoc = u64;
    fn method(&self) -> u64 {
        2
    }
}

impl<T: Copy> MyTrait for Wrapper<T> {
    type Assoc = T;
    fn method(&self) -> T {
        self.0
    }
}

pub fn normalized_assoc(a: &TypeA) -> <TypeA as MyTrait>::Assoc {
    a.method()
}

pub fn unnormalized_assoc<T: MyTrait>(x: &T) -> <T as MyTrait>::Assoc {
    x.method()
}

pub mod inner {
    #[derive(Copy, Clone)]
    pub struct GenericBox<T>(pub T);

    impl<T: Copy> GenericBox<T> {
        #[doc = "\u{200b}anneal::type_invariant=GenericBox"]
        pub fn __anneal_type_invariant_generic_box(&self) -> bool {
            true
        }

        pub fn unbox(self) -> T {
            self.0
        }

        pub fn __anodized_fn_requires_unbox(self) -> bool {
            true
        }
    }

    impl GenericBox<u32> {
        pub fn unbox_u32(self) -> u32 {
            self.0
        }
    }
}
"#;
        fs::write(&src_path, sample_rust.as_bytes()).expect("write sample rust source");

        let args = vec![
            "anneal-rustc-capture".to_owned(),
            "rustc".to_owned(),
            "--crate-name".to_owned(),
            "demo_generics".to_owned(),
            "--crate-type".to_owned(),
            "lib".to_owned(),
            "--edition=2024".to_owned(),
            "--out-dir".to_owned(),
            out_dir.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        let code = run_with_args(&args, Some(capture_dir.clone()), None);
        assert_eq!(
            code, 0,
            "expected run_with_args to succeed with exit code 0"
        );

        let crate_capture_dir = capture_dir.join("demo_generics");
        let manifest_path = crate_capture_dir.join("UnitCaptureManifest.json");
        let manifest_content = fs::read_to_string(&manifest_path).unwrap();
        let manifest: crate::manifest::UnitCaptureManifest =
            crate::manifest::UnitCaptureManifest::from_json_str(&manifest_content).unwrap();
        assert!(manifest.compilation_succeeded);

        let find_target = |def_id: &str| {
            manifest
                .unit_targets
                .iter()
                .find(|t| t.target.def_id == def_id)
                .unwrap_or_else(|| {
                    panic!(
                        "missing target {def_id}; available: {:?}",
                        manifest
                            .unit_targets
                            .iter()
                            .map(|t| &t.target.def_id)
                            .collect::<Vec<_>>()
                    )
                })
        };

        // 1. Free generic function with lifetime `'a` + type params `T, U`:
        // lifetime must be erased and type params must have dense 0-based indices 0 and 1.
        let swap_pair = find_target("demo_generics::swap_pair");
        assert!(swap_pair.trait_impls.is_empty());
        let swap_lean =
            fs::read_to_string(crate_capture_dir.join(&swap_pair.target.mir_module_path)).unwrap();
        assert!(swap_lean.contains("typeParamCount := 2"));
        assert!(swap_lean.contains(
            "genericParams := (List.cons { idx := 0, name := \"T\" } (List.cons { idx := 1, name := \"U\" } List.nil))"
        ));
        assert!(swap_lean.contains("(RigidTy.param 0 \"T\")"));
        assert!(swap_lean.contains("(RigidTy.param 1 \"U\")"));
        assert!(swap_lean.contains("fieldLayouts := (List.cons 1 (List.cons 0 List.nil))"));

        // 2. Generic inherent impl methods (`get` with 1 parent param, `pair_with` with 1 parent + 1 own param)
        // and specialized inherent impl methods (`Wrapper<u32>::spec_tag` vs `Wrapper<u64>::spec_tag`).
        let wrapper_get = find_target("demo_generics::Wrapper::<T>::get");
        let wrapper_pair_with = find_target("demo_generics::Wrapper::<T>::pair_with");
        let spec_u32 = find_target("demo_generics::<Wrapper<u32>>::spec_tag");
        let spec_u64 = find_target("demo_generics::<Wrapper<u64>>::spec_tag");
        let pair_type_a = find_target("demo_generics::<Pair<T, TypeA>>::first");
        let pair_type_b = find_target("demo_generics::<Pair<T, TypeB>>::first");
        let pair_diagonal = find_target("demo_generics::<Pair<T, T>>::diag_first");
        assert_eq!(
            wrapper_get.lean_module_name,
            "Mir.DemoGenerics.Wrapper_T_get"
        );
        assert_eq!(
            wrapper_pair_with.lean_module_name,
            "Mir.DemoGenerics.Wrapper_T_pair_with"
        );
        assert_eq!(
            spec_u32.lean_module_name,
            "Mir.DemoGenerics.Wrapper_u32_spec_tag"
        );
        assert_eq!(
            spec_u64.lean_module_name,
            "Mir.DemoGenerics.Wrapper_u64_spec_tag"
        );
        assert_eq!(
            pair_type_a.lean_module_name,
            "Mir.DemoGenerics.Pair_T_TypeA_first"
        );
        assert_eq!(
            pair_type_b.lean_module_name,
            "Mir.DemoGenerics.Pair_T_TypeB_first"
        );
        assert_eq!(
            pair_diagonal.lean_module_name,
            "Mir.DemoGenerics.Pair_T_T_diag_first"
        );

        let pair_with_lean =
            fs::read_to_string(crate_capture_dir.join(&wrapper_pair_with.target.mir_module_path))
                .unwrap();
        assert!(pair_with_lean.contains("typeParamCount := 2"));
        assert!(pair_with_lean.contains(
            "genericParams := (List.cons { idx := 0, name := \"T\" } (List.cons { idx := 1, name := \"U\" } List.nil))"
        ));

        // 3. Multiple trait impls (`TypeA`, `TypeB`, and generic `Wrapper<T>`) must have distinct
        // canonical paths, distinct Lean module names, and populated `trait_impls`.
        let a_method = find_target("demo_generics::<TypeA as MyTrait>::method");
        let b_method = find_target("demo_generics::<TypeB as MyTrait>::method");
        let w_method = find_target("demo_generics::<Wrapper<T> as MyTrait>::method");
        assert_eq!(
            a_method.lean_module_name,
            "Mir.DemoGenerics.TypeA_as_MyTrait_method"
        );
        assert_eq!(
            b_method.lean_module_name,
            "Mir.DemoGenerics.TypeB_as_MyTrait_method"
        );
        assert_eq!(
            w_method.lean_module_name,
            "Mir.DemoGenerics.Wrapper_T_as_MyTrait_method"
        );

        assert_eq!(a_method.trait_impls.len(), 1);
        assert_eq!(
            a_method.trait_impls[0].trait_method_def_path,
            "demo_generics::MyTrait::method"
        );
        assert_eq!(a_method.trait_impls[0].impl_path, a_method.target.def_id);
        assert_eq!(
            a_method.trait_impls[0].trait_args_lean,
            vec!["(RigidTy.adt \"demo_generics::TypeA\" List.nil)"]
        );

        assert_eq!(b_method.trait_impls.len(), 1);
        assert_eq!(
            b_method.trait_impls[0].trait_method_def_path,
            "demo_generics::MyTrait::method"
        );
        assert_eq!(b_method.trait_impls[0].impl_path, b_method.target.def_id);
        assert_eq!(
            b_method.trait_impls[0].trait_args_lean,
            vec!["(RigidTy.adt \"demo_generics::TypeB\" List.nil)"]
        );

        assert_eq!(w_method.trait_impls.len(), 1);
        assert_eq!(
            w_method.trait_impls[0].trait_method_def_path,
            "demo_generics::MyTrait::method"
        );
        assert_eq!(w_method.trait_impls[0].impl_path, w_method.target.def_id);
        assert_eq!(
            w_method.trait_impls[0].trait_args_lean,
            vec![
                "(RigidTy.adt \"demo_generics::Wrapper\" (List.cons (RigidTy.param 0 \"T\") List.nil))"
            ]
        );

        // 4. `TyKind::Alias` normalization (`<TypeA as MyTrait>::Assoc` -> `u32`) and unnormalized
        // projection fallback (`<T as MyTrait>::Assoc` -> `RigidTy.alias "demo_generics::MyTrait::Assoc" [.param 0 "T"]`).
        let norm_assoc = find_target("demo_generics::normalized_assoc");
        let norm_lean =
            fs::read_to_string(crate_capture_dir.join(&norm_assoc.target.mir_module_path)).unwrap();
        assert!(
            !norm_lean.contains("RigidTy.alias"),
            "concrete associated type <TypeA as MyTrait>::Assoc must normalize to u32"
        );
        assert!(norm_lean.contains("(RigidTy.uint UintTy.u32)"));

        let unnorm_assoc = find_target("demo_generics::unnormalized_assoc");
        let unnorm_lean =
            fs::read_to_string(crate_capture_dir.join(&unnorm_assoc.target.mir_module_path))
                .unwrap();
        assert!(unnorm_lean.contains(
            "(RigidTy.alias \"demo_generics::MyTrait::Assoc\" (List.cons (RigidTy.param 0 \"T\") List.nil))"
        ));

        // 5. Generic type invariant and inline spec companion resolution inside `inner::GenericBox<T>`.
        let generic_box_inv = find_target(
            "demo_generics::inner::GenericBox::<T>::__anneal_type_invariant_generic_box",
        );
        assert_eq!(
            generic_box_inv.item_kind,
            crate::manifest::CapturedItemKind::TypeInvariant
        );
        assert_eq!(
            generic_box_inv.associated_subject_def_id.as_deref(),
            Some("demo_generics::inner::GenericBox")
        );

        let generic_box_req =
            find_target("demo_generics::inner::GenericBox::<T>::__anodized_fn_requires_unbox");
        assert_eq!(
            generic_box_req.item_kind,
            crate::manifest::CapturedItemKind::InlineSpecRequires
        );
        assert_eq!(
            generic_box_req.associated_subject_def_id.as_deref(),
            Some("demo_generics::inner::GenericBox::<T>::unbox")
        );

        // 5. End-to-end Lean 4 kernel typechecking of emitted polymorphic modules and
        // `CapturedMir.instantiate` reduction theorems.
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("repo root");
        let examples_dir = repo_root.join("examples");
        let lean_lib_dir = examples_dir.join(".lake/build/lib/lean");
        let resolve_bin = |name: &str| -> PathBuf {
            if let Ok(home) = std::env::var("HOME") {
                let elan_bin = PathBuf::from(home).join(".elan/bin").join(name);
                if elan_bin.exists() {
                    return elan_bin;
                }
            }
            PathBuf::from(name)
        };
        if !lean_lib_dir.join("Trusted.olean").exists() {
            let status = Command::new(resolve_bin("lake"))
                .args(["--dir", examples_dir.to_str().unwrap(), "build", "Trusted"])
                .status()
                .expect("invoke lake build Trusted");
            assert!(status.success(), "lake build Trusted must succeed");
        }

        let lean_bin = resolve_bin("lean");
        std::fs::copy(
            examples_dir.join("lean-toolchain"),
            crate_capture_dir.join("lean-toolchain"),
        )
        .ok();
        let lean_path_env = format!("{}:{}", lean_lib_dir.display(), crate_capture_dir.display());
        let verified_modules = [
            "Mir/DemoGenerics/swap_pair.lean",
            "Mir/DemoGenerics/wrap_array.lean",
            "Mir/DemoGenerics/wrap_opt.lean",
            "Mir/DemoGenerics/make_header_pair.lean",
            "Mir/DemoGenerics/Wrapper_T_pair_with.lean",
            "Mir/DemoGenerics/Wrapper_T_as_MyTrait_method.lean",
            "Mir/DemoGenerics/unnormalized_assoc.lean",
        ];
        for rel_path in verified_modules {
            let src_lean = crate_capture_dir.join(rel_path);
            let dst_olean = src_lean.with_extension("olean");
            let out = Command::new(&lean_bin)
                .current_dir(&crate_capture_dir)
                .env("LEAN_PATH", &lean_path_env)
                .arg("-R")
                .arg(&crate_capture_dir)
                .arg("-o")
                .arg(&dst_olean)
                .arg(&src_lean)
                .output()
                .expect("compile emitted Mir module with lean");
            assert!(
                out.status.success(),
                "lean failed on {}:\nstdout: {}\nstderr: {}",
                src_lean.display(),
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }

        let verify_lean_path = crate_capture_dir.join("VerifyPolymorphicCapture.lean");
        let verify_lean_src = r#"import Trusted
import Mir.DemoGenerics.swap_pair
import Mir.DemoGenerics.wrap_array
import Mir.DemoGenerics.wrap_opt
import Mir.DemoGenerics.make_header_pair
import Mir.DemoGenerics.Wrapper_T_pair_with
import Mir.DemoGenerics.Wrapper_T_as_MyTrait_method
import Mir.DemoGenerics.unnormalized_assoc

open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst

def u32Layout : TypeLayout :=
  { size := { bytes := 4 }
    align := { bytes := 4 }
    backendRepr := .scalar (.initialized (.int 32 false) { start := 0, end_ := 4294967295 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

def u64Layout : TypeLayout :=
  { size := { bytes := 8 }
    align := { bytes := 8 }
    backendRepr := .scalar (.initialized (.int 64 false) { start := 0, end_ := 18446744073709551615 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

def substU32U64 : TypeSubst :=
  [(.uint .u32, u32Layout), (.uint .u64, u64Layout)]

def substU32 : TypeSubst :=
  [(.uint .u32, u32Layout)]

-- 1. Well-formedness preservation and parameter count reduction under instantiation
example : (Mir.DemoGenerics.swap_pair.body.instantiate substU32U64).wellFormed =
    Mir.DemoGenerics.swap_pair.body.wellFormed := rfl
example : (Mir.DemoGenerics.swap_pair.body.instantiate substU32U64).typeParamCount = 0 := rfl
example : (Mir.DemoGenerics.swap_pair.body.instantiate substU32U64).genericParams = [] := rfl

-- 2. Return local `_0 : (U, T)` of `swap_pair` instantiates to `(u64, u32)` with size 16, align 8
example :
    ((get? (Mir.DemoGenerics.swap_pair.body.instantiate substU32U64).localDecls 0).map (fun d => d.ty.kind)) =
      .some (.tuple [.uint .u64, .uint .u32]) := rfl
example :
    (Mir.DemoGenerics.swap_pair.body.instantiate substU32U64).fnAbi.ret.layout.size = { bytes := 16 } := rfl
example :
    (Mir.DemoGenerics.swap_pair.body.instantiate substU32U64).fnAbi.ret.layout.align = { bytes := 8 } := rfl

-- 3. `Wrapper<T>::pair_with<U>` instantiates both parent param `T` (idx 0) and method param `U` (idx 1)
example :
    ((get? (Mir.DemoGenerics.Wrapper_T_pair_with.body.instantiate substU32U64).localDecls 0).map (fun d => d.ty.kind)) =
      .some (.tuple [.uint .u32, .uint .u64]) := rfl
example :
    ((get? (Mir.DemoGenerics.Wrapper_T_pair_with.body.instantiate substU32U64).localDecls 1).map (fun d => d.ty.kind)) =
      .some (.adt "demo_generics::Wrapper" [.uint .u32]) := rfl

-- 4. `wrap_array<T>`, `wrap_opt<T>`, and `make_header_pair<T>` recompute `[u32; 2]` (8B, align 4),
--    `Option<u32>` (8B, align 4), and `PairWithHeader<u32>` (16B, align 8)
example :
    (Mir.DemoGenerics.wrap_array.body.instantiate substU32).fnAbi.ret.layout.size = { bytes := 8 } := rfl
example :
    (Mir.DemoGenerics.wrap_array.body.instantiate substU32).fnAbi.ret.layout.align = { bytes := 4 } := rfl
example :
    (Mir.DemoGenerics.wrap_opt.body.instantiate substU32).fnAbi.ret.layout.size = { bytes := 8 } := rfl
example :
    (Mir.DemoGenerics.wrap_opt.body.instantiate substU32).fnAbi.ret.layout.align = { bytes := 4 } := rfl
example :
    (Mir.DemoGenerics.make_header_pair.body.instantiate substU32).fnAbi.ret.layout.size = { bytes := 16 } := rfl
example :
    (Mir.DemoGenerics.make_header_pair.body.instantiate substU32).fnAbi.ret.layout.align = { bytes := 8 } := rfl

-- 5. Generic trait impl `<Wrapper<T> as MyTrait>::method` instantiates `traitImpls`
example :
    (Mir.DemoGenerics.Wrapper_T_as_MyTrait_method.body.instantiate substU32).traitImpls =
      [{ traitRef :=
           { defPath := "demo_generics::MyTrait::method"
             args := [.adt "demo_generics::Wrapper" [.uint .u32]] }
         implPath := "demo_generics::<Wrapper<T> as MyTrait>::method" }] := rfl
"#;
        fs::write(&verify_lean_path, verify_lean_src.as_bytes())
            .expect("write VerifyPolymorphicCapture.lean");
        let verify_out = Command::new(&lean_bin)
            .current_dir(&crate_capture_dir)
            .env("LEAN_PATH", &lean_path_env)
            .arg(&verify_lean_path)
            .output()
            .expect("run lean kernel verification on instantiated polymorphic MIR");
        assert!(
            verify_out.status.success(),
            "Lean kernel verification failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&verify_out.stdout),
            String::from_utf8_lossy(&verify_out.stderr)
        );

        let _ = fs::remove_dir_all(&temp_root);
    }

    #[test]
    fn driver_captures_sysroot_core_slice_and_range_bounds_mir() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let temp_root = std::env::temp_dir().join(format!(
            "anneal-rustc-capture-sysroot-test-{}-{nanos}",
            std::process::id()
        ));
        let capture_dir = temp_root.join("units");
        fs::create_dir_all(&temp_root).expect("create temp test dir");

        let src_path = temp_root.join("sysroot_lib.rs");
        let rust_source = r#"#![no_std]

use core::ops::{Range, RangeBounds};

pub fn slice_len_and_ptr<T>(s: &[T]) -> (usize, *const T) {
    let len_fn: fn(&[T]) -> usize = <[T]>::len;
    (len_fn(s), s.as_ptr())
}

pub unsafe fn rebuild_and_split<T>(ptr: *mut T, len: usize, mid: usize) -> (*mut [T], *mut [T]) {
    let whole: &mut [T] = unsafe { core::slice::from_raw_parts_mut(ptr, len) };
    let (left, right) = whole.split_at_mut(mid);
    (left as *mut [T], right as *mut [T])
}

pub fn check_range_contains(r: &Range<usize>, idx: &usize) -> bool {
    const OPTION_IS_SOME_FN: fn(&Option<usize>) -> bool = Option::<usize>::is_some;
    let opt = Some(*idx);
    let fallback = opt.unwrap_or_else(usize::default);
    OPTION_IS_SOME_FN(&Some(fallback)) && RangeBounds::contains(r, idx)
}
"#;
        fs::write(&src_path, rust_source.as_bytes()).expect("write sysroot_lib.rs");

        let args = vec![
            String::from("rustc"),
            String::from("--crate-name"),
            String::from("demo_sysroot"),
            String::from("--crate-type"),
            String::from("lib"),
            String::from("--edition=2024"),
            String::from("-C"),
            String::from("metadata=sysroot01"),
            String::from("--out-dir"),
            temp_root.to_string_lossy().into_owned(),
            src_path.to_string_lossy().into_owned(),
        ];

        let exit_code = run_with_args(&args, Some(capture_dir.clone()), None);
        assert_eq!(exit_code, 0, "rustc_driver capture run must succeed");

        let unit_dir = capture_dir.join("demo_sysroot-sysroot01");
        let manifest_path = unit_dir.join("UnitCaptureManifest.json");
        let manifest_str =
            fs::read_to_string(&manifest_path).expect("read UnitCaptureManifest.json");
        let manifest =
            UnitCaptureManifest::from_json_str(&manifest_str).expect("parse UnitCaptureManifest");
        assert!(manifest.compilation_succeeded);

        // 1. Verify primary crate subjects are captured as `Subject`.
        for expected_subj in [
            "demo_sysroot::slice_len_and_ptr",
            "demo_sysroot::rebuild_and_split",
            "demo_sysroot::check_range_contains",
        ] {
            let rec = manifest
                .unit_targets
                .iter()
                .find(|t| t.target.def_id == expected_subj)
                .unwrap_or_else(|| panic!("missing subject target {expected_subj}"));
            assert_eq!(rec.item_kind, CapturedItemKind::Subject);
        }

        // 2. Verify reachable sysroot (`core`) MIR bodies are extracted from `.rmeta`
        // into `Mir/Core/*.lean` with `CapturedItemKind::Callee` and polymorphic
        // `genericParams`.
        let core_targets: Vec<&crate::manifest::UnitTargetRecord> = manifest
            .unit_targets
            .iter()
            .filter(|t| t.lean_module_name.starts_with("Mir.Core."))
            .collect();
        assert!(
            !core_targets.is_empty(),
            "expected Mir.Core.* targets extracted from sysroot .rmeta"
        );
        for ct in &core_targets {
            assert_eq!(
                ct.item_kind,
                CapturedItemKind::Callee,
                "sysroot target {} must have Callee item_kind",
                ct.target.def_id
            );
            assert!(
                ct.target.mir_module_path.starts_with("Mir/Core/"),
                "unexpected mir_module_path: {}",
                ct.target.mir_module_path
            );
        }

        let core_def_ids: Vec<&str> = core_targets
            .iter()
            .map(|t| t.target.def_id.as_str())
            .collect();
        for required_sub in [
            "len",
            "as_ptr",
            "from_raw_parts_mut",
            "split_at_mut",
            "contains",
            "start_bound",
            "end_bound",
            "is_some",
            "unwrap_or_else",
            "default",
        ] {
            assert!(
                core_def_ids.iter().any(|id| id.contains(required_sub)),
                "expected sysroot core targets to include `{required_sub}`, got: {core_def_ids:?}"
            );
        }

        // Check that polymorphic sysroot bodies preserve genericParams and real CFG blocks.
        let len_rec = core_targets
            .iter()
            .find(|t| t.target.def_id.ends_with("::len"))
            .expect("find <[T]>::len in core_targets");
        let len_lean = fs::read_to_string(unit_dir.join(&len_rec.target.mir_module_path))
            .expect("read len.lean");
        assert!(
            len_lean.contains("genericParams := (List.cons { idx := 0, name := \"T\" } List.nil)"),
            "<[T]>::len must preserve polymorphic genericParams:\n{len_lean}"
        );
        assert!(
            len_lean.contains("phase := MirPhaseTag.runtimeOptimized"),
            "<[T]>::len from .rmeta must record MirPhaseTag.runtimeOptimized phase:\n{len_lean}"
        );

        // 3. Verify that every emitted Mir/DemoSysroot/*.lean and Mir/Core/*.lean module
        // typechecks cleanly in the Lean 4 kernel!
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("repo root");
        let examples_dir = repo_root.join("examples");
        let lean_lib_dir = examples_dir.join(".lake/build/lib/lean");
        let resolve_bin = |name: &str| -> PathBuf {
            if let Ok(home) = std::env::var("HOME") {
                let elan_bin = PathBuf::from(home).join(".elan/bin").join(name);
                if elan_bin.exists() {
                    return elan_bin;
                }
            }
            PathBuf::from(name)
        };
        if !lean_lib_dir.join("Trusted.olean").exists() {
            let status = Command::new(resolve_bin("lake"))
                .args(["--dir", examples_dir.to_str().unwrap(), "build", "Trusted"])
                .status()
                .expect("invoke lake build Trusted");
            assert!(status.success(), "lake build Trusted must succeed");
        }

        let lean_bin = resolve_bin("lean");
        std::fs::copy(
            examples_dir.join("lean-toolchain"),
            unit_dir.join("lean-toolchain"),
        )
        .ok();
        let lean_path_env = format!("{}:{}", lean_lib_dir.display(), unit_dir.display());
        for target_rec in &manifest.unit_targets {
            let src_lean = unit_dir.join(&target_rec.target.mir_module_path);
            let dst_olean = src_lean.with_extension("olean");
            let out = Command::new(&lean_bin)
                .current_dir(&unit_dir)
                .env("LEAN_PATH", &lean_path_env)
                .arg("-R")
                .arg(&unit_dir)
                .arg("-o")
                .arg(&dst_olean)
                .arg(&src_lean)
                .output()
                .expect("compile emitted Mir module with lean");
            assert!(
                out.status.success(),
                "lean failed on {} ({}):\nstdout: {}\nstderr: {}",
                target_rec.target.def_id,
                src_lean.display(),
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }

        let _ = fs::remove_dir_all(&temp_root);
    }

    // ---------------------------------------------------------------------
    // Capture guard (`crate::ctfe`): constant evaluation and ambient channels
    // ---------------------------------------------------------------------

    use std::collections::BTreeSet;

    use crate::ctfe;
    use crate::ctfe_guard::{
        CtfeAuditReport, CtfeGuardConfig, CtfeHookHits, CtfeViolationKind as K,
    };
    use crate::rustc_2026_06_01::driver::{
        CaptureOutcome, run_capture_from_source_string_for_test, run_capture_with_config,
    };

    /// Environment variable name used by the fixtures. It is never set in
    /// the process environment; fixtures inject it with `--env-set`.
    const GUARD_VAR: &str = "ANNEAL_GUARD_TEST_VAR";

    /// Path of this test module's tests, as the test harness names them.
    const TEST_PATH: &str = "rustc_2026_06_01::tests::";

    /// Environment variable that turns a test process into the child of
    /// [`run_capture_in_child`].
    const CHILD_SPEC_ENV: &str = "ANNEAL_GUARD_TEST_CHILD_SPEC";

    fn strings(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_owned()).collect()
    }

    fn env_set(var: &str, value: &str) -> Vec<String> {
        strings(&["-Zunstable-options", "--env-set", &format!("{var}={value}")])
    }

    /// A scratch directory with one crate under test (`crate/`), compiled
    /// dependencies (`deps/`), and capture output (`capture/`, `out/`). It
    /// is removed when the fixture is dropped.
    struct GuardFixture {
        root: PathBuf,
    }

    impl GuardFixture {
        fn new(label: &str) -> Self {
            let root = unique_temp_dir(label);
            for sub in ["crate", "deps", "capture", "out"] {
                fs::create_dir_all(root.join(sub)).expect("create fixture directory");
            }
            Self { root }
        }

        fn capture_dir(&self) -> PathBuf {
            self.root.join("capture")
        }

        fn write(&self, rel: &str, contents: &str) -> PathBuf {
            let path = self.root.join(rel);
            fs::create_dir_all(path.parent().expect("fixture file has a parent"))
                .expect("create fixture subdirectory");
            fs::write(&path, contents).expect("write fixture file");
            path
        }

        fn manifest_path(&self, unit: &str) -> PathBuf {
            self.capture_dir()
                .join(unit)
                .join("UnitCaptureManifest.json")
        }

        /// Compiles a dependency without capture and returns its artifact.
        fn build_dep(&self, name: &str, crate_type: &str, source: &str, extra: &[&str]) -> PathBuf {
            let src = self.write(&format!("deps/{name}_src.rs"), source);
            let deps = self.root.join("deps");
            let mut args = strings(&[
                "anneal-rustc-capture",
                "rustc",
                "--crate-name",
                name,
                "--crate-type",
                crate_type,
                "--edition=2021",
                "--out-dir",
            ]);
            args.push(deps.to_string_lossy().into_owned());
            args.extend(strings(extra));
            args.push(src.to_string_lossy().into_owned());
            assert_eq!(
                run_with_args(&args, None, None),
                0,
                "dependency `{name}` must compile"
            );
            let artifact = deps.join(match crate_type {
                "proc-macro" | "dylib" => format!("lib{name}.so"),
                _ => format!("lib{name}.rlib"),
            });
            assert!(artifact.exists(), "missing {}", artifact.display());
            artifact
        }

        fn extern_arg(alias: &str, artifact: &Path) -> Vec<String> {
            vec![
                "--extern".to_owned(),
                format!("{alias}={}", artifact.display()),
            ]
        }

        fn capture_args(&self, crate_name: &str, root_file: &str, extra: &[String]) -> Vec<String> {
            let mut args = strings(&[
                "anneal-rustc-capture",
                "rustc",
                "--crate-name",
                crate_name,
                "--crate-type",
                "lib",
                "--edition=2021",
                "--out-dir",
            ]);
            args.push(self.root.join("out").to_string_lossy().into_owned());
            args.extend(extra.iter().cloned());
            args.push(root_file.to_owned());
            args
        }

        /// Captures `source` as crate `crate_name` under `config`.
        fn capture_with(
            &self,
            crate_name: &str,
            source: &str,
            extra: &[String],
            config: CtfeGuardConfig,
        ) -> CaptureOutcome {
            let root_file = self.write("crate/lib.rs", source);
            run_capture_with_config(
                &self.capture_args(crate_name, &root_file.to_string_lossy(), extra),
                Some(self.capture_dir()),
                None,
                None,
                config,
            )
        }

        /// Captures `source` as crate `crate_name` under the strict guard.
        fn capture(&self, crate_name: &str, source: &str, extra: &[String]) -> CaptureOutcome {
            self.capture_with(crate_name, source, extra, CtfeGuardConfig::strict())
        }

        /// The Lean modules written for `unit`.
        fn lean_files(&self, unit: &str) -> Vec<PathBuf> {
            fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
                let Ok(entries) = fs::read_dir(dir) else {
                    return;
                };
                for entry in entries.flatten() {
                    let path = entry.path();
                    if path.is_dir() {
                        walk(&path, out);
                    } else if path.extension().is_some_and(|ext| ext == "lean") {
                        out.push(path);
                    }
                }
            }
            let mut out = Vec::new();
            walk(&self.capture_dir().join(unit), &mut out);
            out
        }
    }

    impl Drop for GuardFixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    fn guard_report(outcome: &CaptureOutcome) -> &CtfeAuditReport {
        outcome
            .report
            .as_ref()
            .expect("a capture session returns a guard report")
    }

    /// Asserts that the capture was published: exit code 0, a clean and
    /// completed report, and a parseable manifest on disk.
    fn assert_published(fx: &GuardFixture, unit: &str, outcome: &CaptureOutcome) {
        let report = guard_report(outcome);
        assert!(
            report.is_clean(),
            "{unit}: expected a clean report, got completed={} violations={:#?}",
            report.completed,
            report.violations
        );
        assert_eq!(outcome.exit_code, 0, "{unit}: exit code");
        assert!(outcome.manifest_published, "{unit}: manifest_published");
        let manifest = fs::read_to_string(fx.manifest_path(unit))
            .unwrap_or_else(|e| panic!("{unit}: published manifest must exist: {e}"));
        let parsed = UnitCaptureManifest::from_json_str(&manifest).expect("parse manifest");
        assert!(parsed.compilation_succeeded);
        assert!(
            !fx.lean_files(unit).is_empty(),
            "{unit}: Lean modules must exist"
        );
    }

    /// Asserts that the capture was refused with (at least) the `expected`
    /// violations, each given as a kind and a substring of its subject, and
    /// that nothing was published or left behind.
    fn assert_refused(
        fx: &GuardFixture,
        unit: &str,
        outcome: &CaptureOutcome,
        expected: &[(K, &str)],
    ) {
        let report = guard_report(outcome);
        for (kind, needle) in expected {
            assert!(
                report.has(*kind, needle),
                "{unit}: missing {kind:?} with subject containing `{needle}` in {:#?}",
                report.violations
            );
        }
        assert!(!report.is_clean(), "{unit}: report must not be clean");
        assert_ne!(outcome.exit_code, 0, "{unit}: exit code must be non-zero");
        assert!(!outcome.manifest_published, "{unit}: manifest_published");
        assert!(
            !fx.manifest_path(unit).exists(),
            "{unit}: a refused capture must not leave a manifest"
        );
        assert!(
            fx.lean_files(unit).is_empty(),
            "{unit}: a refused capture must not leave Lean modules: {:?}",
            fx.lean_files(unit)
        );
    }

    /// Asserts that the report holds exactly the given violation kinds.
    fn assert_kinds(unit: &str, report: &CtfeAuditReport, expected: &[K]) {
        let expected: BTreeSet<K> = expected.iter().copied().collect();
        let actual: BTreeSet<K> = report.kinds().into_iter().collect();
        assert_eq!(
            actual, expected,
            "{unit}: violation kinds differ: {:#?}",
            report.violations
        );
    }

    /// Captures one single-file crate under the strict guard and asserts
    /// that it is refused with exactly the given kinds.
    fn expect_refusal(unit: &str, source: &str, extra: &[String], expected: &[(K, &str)]) {
        let fx = GuardFixture::new(unit);
        let outcome = fx.capture(unit, source, extra);
        assert_refused(&fx, unit, &outcome, expected);
        let kinds: Vec<K> = expected.iter().map(|(kind, _)| *kind).collect();
        assert_kinds(unit, guard_report(&outcome), &kinds);
    }

    /// Captures one single-file crate under the strict guard and asserts
    /// that it is published.
    fn expect_published(unit: &str, source: &str, extra: &[String]) -> CtfeAuditReport {
        let fx = GuardFixture::new(unit);
        let outcome = fx.capture(unit, source, extra);
        assert_published(&fx, unit, &outcome);
        guard_report(&outcome).clone()
    }

    /// The sysroot of the toolchain running this test, for child processes
    /// whose working directory has no toolchain file.
    fn test_sysroot() -> String {
        let output = Command::new("rustc")
            .arg("--print")
            .arg("sysroot")
            .output()
            .expect("run rustc --print sysroot");
        assert!(output.status.success());
        String::from_utf8(output.stdout)
            .expect("sysroot is UTF-8")
            .trim()
            .to_owned()
    }

    /// In a child process started by [`run_capture_in_child`]: runs the
    /// capture the parent described and writes its outcome next to the
    /// description. Returns whether this process is such a child.
    fn run_child_capture_if_requested() -> bool {
        let Ok(spec_path) = std::env::var(CHILD_SPEC_ENV) else {
            return false;
        };
        let spec = fs::read_to_string(&spec_path).expect("read child spec");
        let mut lines = spec.lines();
        let capture_dir = PathBuf::from(lines.next().expect("capture dir line"));
        let args: Vec<String> = lines.map(str::to_owned).collect();
        fs::write(format!("{spec_path}.started"), "").expect("write child start marker");
        let outcome = run_capture_with_config(
            &args,
            Some(capture_dir),
            None,
            None,
            CtfeGuardConfig::strict(),
        );
        let report_json = outcome
            .report
            .as_ref()
            .map(CtfeAuditReport::to_json_string)
            .unwrap_or_default();
        fs::write(
            format!("{spec_path}.outcome"),
            format!(
                "{}\n{}\n{report_json}",
                outcome.exit_code, outcome.manifest_published
            ),
        )
        .expect("write child outcome");
        true
    }

    struct ChildCapture {
        status: std::process::ExitStatus,
        /// Whether the child reached the point of starting the capture.
        started: bool,
        /// Exit code, `manifest_published`, and report JSON, if the capture
        /// returned at all.
        outcome: Option<(i32, bool, String)>,
    }

    /// Runs one strict capture in a fresh process: this test executable,
    /// restricted to the test `test_fn`, with working directory `cwd`.
    ///
    /// A separate process is needed where the test depends on the working
    /// directory (which is process-wide) or where the capture is expected
    /// to end the process.
    fn run_capture_in_child(
        test_fn: &str,
        fx: &GuardFixture,
        cwd: &Path,
        args: &[String],
    ) -> ChildCapture {
        run_capture_in_child_with_stdin(test_fn, fx, cwd, args, None)
    }

    fn run_capture_in_child_with_stdin(
        test_fn: &str,
        fx: &GuardFixture,
        cwd: &Path,
        args: &[String],
        stdin_source: Option<&str>,
    ) -> ChildCapture {
        use std::io::Write;
        use std::process::Stdio;

        let spec_path = fx.root.join("child.spec");
        let _ = fs::remove_file(format!("{}.outcome", spec_path.display()));
        let _ = fs::remove_file(format!("{}.started", spec_path.display()));
        fs::write(
            &spec_path,
            format!("{}\n{}", fx.capture_dir().display(), args.join("\n")),
        )
        .expect("write child spec");
        let exe = std::env::current_exe().expect("test executable path");
        let mut cmd = Command::new(exe);
        cmd.current_dir(cwd)
            .arg("--exact")
            .arg(format!("{TEST_PATH}{test_fn}"))
            .arg("--nocapture")
            .arg("--test-threads=1")
            .env(CHILD_SPEC_ENV, &spec_path)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if stdin_source.is_some() {
            cmd.stdin(Stdio::piped());
        }
        let mut child = cmd.spawn().expect("spawn child test process");
        if let Some(source) = stdin_source {
            let mut stdin = child.stdin.take().expect("take child stdin");
            stdin
                .write_all(source.as_bytes())
                .expect("write child stdin");
        }
        let output = child
            .wait_with_output()
            .expect("wait for child test process");
        let outcome = fs::read_to_string(format!("{}.outcome", spec_path.display()))
            .ok()
            .map(|text| {
                let mut parts = text.splitn(3, '\n');
                let code: i32 = parts.next().unwrap().parse().expect("child exit code");
                let published: bool = parts.next().unwrap().parse().expect("child published");
                (code, published, parts.next().unwrap_or("").to_owned())
            });
        ChildCapture {
            status: output.status,
            started: Path::new(&format!("{}.started", spec_path.display())).exists(),
            outcome,
        }
    }

    #[test]
    fn guard_publishes_clean_crates_and_their_positive_controls() {
        // Every construct here resembles one the guard refuses and must
        // not be refused itself.
        let report = expect_published(
            "guard_clean",
            r##"#![allow(dead_code, unused_macros)]
use core::fmt::Debug;
use core::ptr::NonNull;

pub const fn add(a: u32, b: u32) -> u32 {
    a + b
}
pub const SUM: u32 = add(1, 2);

// A `static` initializer may refer to another static.
pub static TABLE: [u32; 2] = [SUM, add(3, 4)];
pub static TABLE_REF: &[u32; 2] = &TABLE;
pub static NESTED_REF: &&[u32; 2] = &TABLE_REF;

// A `#[track_caller]` helper of `core` may be called.
pub const UNWRAPPED: u32 = Some(7u32).unwrap();
pub const EXPECTED: u32 = Some(8u32).expect("present");

// `is_null` uses the pointer-comparison intrinsic inside `core`.
pub const NULLNESS: bool = core::ptr::null::<u8>().is_null();

// A `#[track_caller]` function that only runs at run time.
#[track_caller]
pub fn runtime_only_tracked(x: Option<u32>) -> u32 {
    x.unwrap()
}
pub fn runtime_user() -> u32 {
    runtime_only_tracked(Some(SUM))
}

// A user macro that shares its name with a refused built-in.
macro_rules! line {
    () => {
        7u32
    };
}
pub const USER_LINE: u32 = line!();

// A trait constant without a body, referenced from other constants and
// from an inline constant of a generic function (the shape of
// `zerocopy`'s `KnownLayout::LAYOUT`).
pub trait HasLayout {
    const LAYOUT: usize;
}
impl HasLayout for u8 {
    const LAYOUT: usize = 1;
}
pub const fn layout_of<T: HasLayout>() -> usize {
    T::LAYOUT
}
pub const U8_LAYOUT: usize = layout_of::<u8>();
pub fn generic_user<T: HasLayout>() -> usize {
    const { T::LAYOUT + 1 }
}

// Unsizing that needs no vtable: array to slice, behind a reference,
// behind `NonNull`, and with trait objects as mere elements.
pub const SLICE: &[u8] = &[1, 2, 3];
pub const fn widen_slice(p: NonNull<[u8; 4]>) -> NonNull<[u8]> {
    p
}
pub const fn slice_of_dyn(
    x: &'static [&'static (dyn Debug + Sync); 1],
) -> &'static [&'static (dyn Debug + Sync)] {
    x
}

// A promoted constant in an ordinary function.
pub fn promoted() -> &'static u32 {
    &41
}
"##,
            &[],
        );
        assert!(report.env_deps.is_empty());
        assert!(report.file_deps.is_empty());
        assert!(report.proc_macros.is_empty());
        assert!(report.hook_hits.eval_to_allocation_raw > 0);
        assert!(report.hook_hits.mir_for_ctfe_local > 0);
        assert!(report.hook_hits.mir_drops_elaborated_and_const_checked > 0);
    }

    #[test]
    fn guard_refuses_source_location_macros() {
        let cases: [(&str, &str, &str); 8] = [
            ("file", "loc_file", "pub const F: &str = file!();"),
            ("line", "loc_line", "pub const L: u32 = line!();"),
            ("column", "loc_column", "pub const C: u32 = column!();"),
            (
                "module_path",
                "loc_module_path",
                "pub const M: &str = module_path!();",
            ),
            // Invoked under another name.
            (
                "file",
                "loc_alias",
                "use core::file as here;\npub const F: &str = here!();",
            ),
            // Folded into a literal by `concat!` during expansion.
            (
                "line",
                "loc_concat",
                "pub const S: &str = concat!(\"line-\", line!());",
            ),
            // Expanded inside a user macro.
            (
                "column",
                "loc_wrapped",
                "macro_rules! wrap { () => { column!() }; }\npub const C: u32 = wrap!();",
            ),
            // Only used at run time: the walk covers the whole crate.
            (
                "line",
                "loc_runtime",
                "pub fn at_runtime() -> u32 { line!() }",
            ),
        ];
        for (subject, unit, source) in cases {
            expect_refusal(
                unit,
                source,
                &[],
                &[(K::AmbientSourceLocationMacro, subject)],
            );
        }
    }

    #[test]
    fn guard_refuses_value_bearing_env_and_include_macros() {
        expect_refusal(
            "env_value",
            &format!("pub const P: &str = env!(\"{GUARD_VAR}\");"),
            &env_set(GUARD_VAR, "from-the-build"),
            &[(K::AmbientEnvMacro, "env")],
        );
        expect_refusal(
            "option_env_value",
            "pub const P: Option<&str> = option_env!(\"ANNEAL_GUARD_TEST_UNSET\");",
            &[],
            &[(K::AmbientEnvMacro, "option_env")],
        );

        // The three `include` macros read a file inside the crate
        // directory, so only the macro itself is refused.
        let fx = GuardFixture::new("include_str");
        fx.write("crate/data.txt", "payload");
        let outcome = fx.capture(
            "include_str",
            "pub const D: &str = include_str!(\"data.txt\");",
            &[],
        );
        assert_refused(
            &fx,
            "include_str",
            &outcome,
            &[(K::AmbientFsMacro, "include_str")],
        );
        assert_kinds("include_str", guard_report(&outcome), &[K::AmbientFsMacro]);
        assert_eq!(guard_report(&outcome).file_deps.len(), 1);
        assert!(guard_report(&outcome).file_deps[0].ends_with("data.txt"));

        let fx = GuardFixture::new("include_bytes");
        fx.write("crate/data.bin", "payload");
        let outcome = fx.capture(
            "include_bytes",
            "pub const D: &[u8] = include_bytes!(\"data.bin\");",
            &[],
        );
        assert_refused(
            &fx,
            "include_bytes",
            &outcome,
            &[(K::AmbientFsMacro, "include_bytes")],
        );
        assert_kinds(
            "include_bytes",
            guard_report(&outcome),
            &[K::AmbientFsMacro],
        );

        let fx = GuardFixture::new("include_source");
        fx.write("crate/part.rs", "pub const PART: u32 = 1;");
        let outcome = fx.capture("include_source", "include!(\"part.rs\");", &[]);
        assert_refused(
            &fx,
            "include_source",
            &outcome,
            &[(K::AmbientFsMacro, "include")],
        );
        assert_kinds(
            "include_source",
            guard_report(&outcome),
            &[K::AmbientFsMacro],
        );
    }

    #[test]
    fn guard_admits_only_verified_doc_only_env() {
        let with_var = env_set(GUARD_VAR, "1.2.3");

        // Documentation attributes written in the source: at crate level,
        // on items, behind `cfg_attr`, and next to a `diagnostic`
        // attribute, as in `zerocopy`.
        let report = expect_published(
            "doc_only_env",
            &format!(
                r##"#![doc = concat!("crate docs for ", env!("{GUARD_VAR}"))]

#[doc = concat!("[docs]: https://example.invalid/", env!("{GUARD_VAR}"), "/x")]
pub fn documented() {{}}

/// Plain text first.
#[doc = env!("{GUARD_VAR}")]
pub struct Documented;

#[cfg_attr(feature = "never", doc = "[derive]: other")]
#[cfg_attr(
    not(feature = "never"),
    doc = concat!("[derive]: https://example.invalid/", env!("{GUARD_VAR}"), "/derive.html"),
)]
#[diagnostic::on_unimplemented(note = "use the derive")]
pub trait DocumentedTrait {{
    #[doc = concat!("method docs ", env!("{GUARD_VAR}"))]
    fn method(&self);
}}
"##
            ),
            &with_var,
        );
        assert_eq!(report.env_deps, [GUARD_VAR]);
        assert_eq!(report.doc_only_env_vars, [GUARD_VAR]);

        // The same text reaches a constant as well: refused.
        let refused: [(&str, String); 7] = [
            // The invocation reaches the attribute through a user macro.
            (
                "doc_env_through_macro",
                format!(
                    r##"macro_rules! forward {{
    ($e:expr) => {{
        $e
    }};
}}
#[doc = forward!(env!("{GUARD_VAR}"))]
pub fn documented() {{}}
"##
                ),
            ),
            // The whole attribute is the input of a user macro, which here
            // only passes it on.
            (
                "doc_env_inside_macro_input",
                format!(
                    r##"macro_rules! pass {{
    ($($t:tt)*) => {{
        $($t)*
    }};
}}
pass! {{
    #[doc = env!("{GUARD_VAR}")]
    pub fn documented() {{}}
}}
"##
                ),
            ),
            // A macro that pastes its argument twice.
            (
                "doc_env_dup",
                format!(
                    r##"macro_rules! dup {{
    ($e:expr) => {{
        #[doc = $e]
        pub const LEAK: &str = $e;
    }};
}}
dup!(env!("{GUARD_VAR}"));
"##
                ),
            ),
            // A macro that re-emits the documentation attribute it was
            // given and pastes the expression elsewhere too.
            (
                "doc_env_tt_steal",
                format!(
                    r##"macro_rules! tt_steal {{
    (#[doc = $e:expr] $i:item) => {{
        #[doc = $e]
        $i
        pub const LEAK: &str = $e;
    }};
}}
tt_steal!(
    #[doc = env!("{GUARD_VAR}")]
    pub fn documented() {{}}
);
"##
                ),
            ),
            // A documentation string that the capture itself interprets.
            (
                "doc_env_marker",
                format!(
                    r##"#[doc = concat!("\u{{200b}}anneal::type_invariant=", env!("{GUARD_VAR}"))]
pub fn marker() -> bool {{
    true
}}
"##
                ),
            ),
            // A form whose variable name the guard does not read back.
            (
                "doc_env_message",
                format!(
                    r##"#[doc = env!("{GUARD_VAR}", "custom message")]
pub fn documented() {{}}
"##
                ),
            ),
            // In documentation and, separately, in a constant.
            (
                "doc_env_and_value",
                format!(
                    r##"#[doc = env!("{GUARD_VAR}")]
pub fn documented() {{}}
pub const LEAK: &str = env!("{GUARD_VAR}");
"##
                ),
            ),
        ];
        for (unit, source) in &refused {
            expect_refusal(unit, source, &with_var, &[(K::AmbientEnvMacro, "env")]);
        }

        // A documentation-only use of one variable does not excuse a
        // value-bearing use of another.
        let fx = GuardFixture::new("doc_env_other_var");
        let mut extra = with_var.clone();
        extra.extend(strings(&["--env-set", "ANNEAL_GUARD_TEST_OTHER=x"]));
        let outcome = fx.capture(
            "doc_env_other_var",
            &format!(
                r##"#[doc = env!("{GUARD_VAR}")]
pub fn documented() {{}}
pub const LEAK: &str = env!("ANNEAL_GUARD_TEST_OTHER");
"##
            ),
            &extra,
        );
        assert_refused(
            &fx,
            "doc_env_other_var",
            &outcome,
            &[(K::AmbientEnvMacro, "env")],
        );
        let report = guard_report(&outcome);
        assert_kinds("doc_env_other_var", report, &[K::AmbientEnvMacro]);
        assert_eq!(report.doc_only_env_vars, [GUARD_VAR]);
        assert_eq!(report.env_deps, ["ANNEAL_GUARD_TEST_OTHER", GUARD_VAR]);
        assert_eq!(report.violations.len(), 1);
        assert!(
            report.violations[0]
                .message
                .contains("ANNEAL_GUARD_TEST_OTHER")
        );
    }

    /// A procedural-macro crate with one macro of each kind, one that
    /// reads the environment through `proc_macro::tracked`, and one that
    /// ends the process.
    const PROC_MACRO_DEP: &str = r##"#![feature(proc_macro_tracked_env)]
extern crate proc_macro;
use proc_macro::TokenStream;

#[proc_macro]
pub fn ambient_value(_input: TokenStream) -> TokenStream {
    "42u32".parse().unwrap()
}

#[proc_macro]
pub fn nop(_input: TokenStream) -> TokenStream {
    TokenStream::new()
}

#[proc_macro_derive(Stamp)]
pub fn stamp(_input: TokenStream) -> TokenStream {
    TokenStream::new()
}

#[proc_macro_attribute]
pub fn passthrough(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

#[proc_macro]
pub fn read_tracked(_input: TokenStream) -> TokenStream {
    let value = proc_macro::tracked::env_var("ANNEAL_GUARD_TEST_TRACKED").unwrap_or_default();
    format!("{value:?}").parse().unwrap()
}

#[proc_macro]
pub fn exit_now(_input: TokenStream) -> TokenStream {
    std::process::exit(0)
}
"##;

    #[test]
    fn guard_refuses_procedural_macros_and_attributes_their_env_reads() {
        let fx = GuardFixture::new("proc_macros");
        let dep = fx.build_dep("ctfe_dep", "proc-macro", PROC_MACRO_DEP, &[]);
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);

        // Function-like, derive, and attribute macros, including ones
        // whose output is empty or unchanged.
        let outcome = fx.capture(
            "proc_macros",
            r##"pub const V: u32 = ctfe_dep::ambient_value!();
ctfe_dep::nop!();
#[derive(ctfe_dep::Stamp)]
pub struct Stamped;
#[ctfe_dep::passthrough]
pub fn passed_through() {}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "proc_macros",
            &outcome,
            &[
                (K::AmbientProcMacro, "ctfe_dep::ambient_value"),
                (K::AmbientProcMacro, "ctfe_dep::nop"),
                (K::AmbientProcMacro, "ctfe_dep::Stamp"),
                (K::AmbientProcMacro, "ctfe_dep::passthrough"),
            ],
        );
        let report = guard_report(&outcome);
        assert_kinds("proc_macros", report, &[K::AmbientProcMacro]);
        assert_eq!(
            report.proc_macros,
            [
                "ctfe_dep::Stamp",
                "ctfe_dep::ambient_value",
                "ctfe_dep::nop",
                "ctfe_dep::passthrough"
            ]
        );

        // A procedural macro reads one variable through the tracked API
        // while a documentation-only `env!` reads another. The
        // documentation-only use accounts for its own variable only.
        let mut extra = externs.clone();
        extra.extend(env_set(GUARD_VAR, "doc"));
        extra.extend(strings(&["--env-set", "ANNEAL_GUARD_TEST_TRACKED=tracked"]));
        let source = format!(
            r##"#![doc = env!("{GUARD_VAR}")]
pub const T: &str = ctfe_dep::read_tracked!();
"##
        );
        let outcome = fx.capture("proc_macro_env", &source, &extra);
        assert_refused(
            &fx,
            "proc_macro_env",
            &outcome,
            &[
                (K::AmbientProcMacro, "ctfe_dep::read_tracked"),
                (K::AmbientEnvDepUnattributed, "ANNEAL_GUARD_TEST_TRACKED"),
            ],
        );
        let report = guard_report(&outcome);
        assert_kinds(
            "proc_macro_env",
            report,
            &[K::AmbientProcMacro, K::AmbientEnvDepUnattributed],
        );
        assert_eq!(report.env_deps, ["ANNEAL_GUARD_TEST_TRACKED", GUARD_VAR]);
        assert_eq!(report.doc_only_env_vars, [GUARD_VAR]);
        assert!(!report.has(K::AmbientEnvDepUnattributed, GUARD_VAR));

        // With procedural macros tolerated (audit only), the unattributed
        // read alone still refuses the crate, and nothing is published.
        let lenient = CtfeGuardConfig {
            reject_proc_macros: false,
            ..CtfeGuardConfig::strict()
        };
        let outcome = fx.capture_with("proc_macro_env", &source, &extra, lenient);
        assert_refused(
            &fx,
            "proc_macro_env",
            &outcome,
            &[(K::AmbientEnvDepUnattributed, "ANNEAL_GUARD_TEST_TRACKED")],
        );
        let report = guard_report(&outcome);
        assert_kinds("proc_macro_env", report, &[K::AmbientEnvDepUnattributed]);
        assert_eq!(report.proc_macros, ["ctfe_dep::read_tracked"]);

        // A clean crate under a configuration weaker than the strict one
        // is audited but never published.
        let outcome = fx.capture_with(
            "proc_macro_tolerated",
            "pub const V: u32 = ctfe_dep::ambient_value!();",
            &externs,
            lenient,
        );
        let report = guard_report(&outcome);
        assert!(report.is_clean(), "{:#?}", report.violations);
        assert_eq!(report.proc_macros, ["ctfe_dep::ambient_value"]);
        assert_eq!(outcome.exit_code, 0);
        assert!(!outcome.manifest_published);
        assert!(!fx.manifest_path("proc_macro_tolerated").exists());
        assert!(fx.lean_files("proc_macro_tolerated").is_empty());
    }

    #[test]
    fn guard_dep_records_stand_alone_when_the_expansion_walk_is_off() {
        // Control for the second detector: with the walk switched off no
        // macro is classified, and the compiler's dependency records
        // alone must still refuse the crate.
        let no_walk = CtfeGuardConfig {
            scan_macro_expansions: false,
            ..CtfeGuardConfig::strict()
        };

        let fx = GuardFixture::new("no_walk_env");
        let outcome = fx.capture_with(
            "no_walk_env",
            &format!("pub const P: &str = env!(\"{GUARD_VAR}\");"),
            &env_set(GUARD_VAR, "v"),
            no_walk,
        );
        assert_refused(
            &fx,
            "no_walk_env",
            &outcome,
            &[(K::AmbientEnvDepUnattributed, GUARD_VAR)],
        );
        assert_kinds(
            "no_walk_env",
            guard_report(&outcome),
            &[K::AmbientEnvDepUnattributed],
        );

        // Even a documentation-only use is unattributed without the walk.
        let fx = GuardFixture::new("no_walk_doc_env");
        let outcome = fx.capture_with(
            "no_walk_doc_env",
            &format!("#![doc = env!(\"{GUARD_VAR}\")]"),
            &env_set(GUARD_VAR, "v"),
            no_walk,
        );
        assert_refused(
            &fx,
            "no_walk_doc_env",
            &outcome,
            &[(K::AmbientEnvDepUnattributed, GUARD_VAR)],
        );

        let fx = GuardFixture::new("no_walk_file");
        fx.write("crate/data.txt", "payload");
        let outcome = fx.capture_with(
            "no_walk_file",
            "pub const D: &str = include_str!(\"data.txt\");",
            &[],
            no_walk,
        );
        assert_refused(
            &fx,
            "no_walk_file",
            &outcome,
            &[(K::AmbientFileDepUnattributed, "data.txt")],
        );
        assert_kinds(
            "no_walk_file",
            guard_report(&outcome),
            &[K::AmbientFileDepUnattributed],
        );
    }

    #[test]
    fn guard_leaves_no_manifest_when_a_proc_macro_exits_the_process() {
        if run_child_capture_if_requested() {
            return;
        }
        let fx = GuardFixture::new("proc_macro_exit");
        let dep = fx.build_dep("ctfe_dep", "proc-macro", PROC_MACRO_DEP, &[]);
        let root_file = fx.write(
            "crate/lib.rs",
            "pub const F: &str = file!();\nctfe_dep::exit_now!();\n",
        );
        // A manifest left by an earlier, successful run of the same unit.
        let stale = fx.manifest_path("exiting");
        fx.write(
            "capture/exiting/UnitCaptureManifest.json",
            "{\"stale\": true}",
        );
        assert!(stale.exists());

        let mut extra = GuardFixture::extern_arg("ctfe_dep", &dep);
        extra.extend(strings(&["--sysroot", &test_sysroot()]));
        let args = fx.capture_args("exiting", &root_file.to_string_lossy(), &extra);
        let child = run_capture_in_child(
            "guard_leaves_no_manifest_when_a_proc_macro_exits_the_process",
            &fx,
            &fx.root,
            &args,
        );

        // The macro ended the process with status 0 before the capture
        // could return: the exit status says "success", the manifest says
        // otherwise.
        assert!(child.started, "the child must have started the capture");
        assert_eq!(child.status.code(), Some(0), "child status");
        assert!(
            child.outcome.is_none(),
            "the capture must not have returned"
        );
        assert!(!stale.exists(), "the stale manifest must be gone");
        assert!(fx.lean_files("exiting").is_empty());
    }

    #[test]
    fn guard_refuses_source_files_outside_the_crate_directory() {
        // `#[path]` out of the crate directory, next to one that stays
        // inside.
        let fx = GuardFixture::new("path_attr");
        fx.write("outside/leak.rs", "pub const LEAK: u32 = 1;");
        fx.write("crate/inner/ok.rs", "pub const OK: u32 = 2;");
        let outcome = fx.capture(
            "path_attr",
            r##"#[path = "../outside/leak.rs"]
pub mod leak;
#[path = "inner/ok.rs"]
pub mod ok;
"##,
            &[],
        );
        assert_refused(
            &fx,
            "path_attr",
            &outcome,
            &[(K::AmbientFsSourceOutsideCrateDir, "outside/leak.rs")],
        );
        let report = guard_report(&outcome);
        assert_kinds("path_attr", report, &[K::AmbientFsSourceOutsideCrateDir]);
        assert_eq!(report.violations.len(), 1, "{:#?}", report.violations);

        // The same module inside the crate directory is fine.
        let fx = GuardFixture::new("path_attr_inside");
        fx.write("crate/inner/ok.rs", "pub const OK: u32 = 2;");
        fx.write("crate/sibling.rs", "pub const SIBLING: u32 = 3;");
        let outcome = fx.capture(
            "path_attr_inside",
            "#[path = \"inner/ok.rs\"]\npub mod ok;\npub mod sibling;\n",
            &[],
        );
        assert_published(&fx, "path_attr_inside", &outcome);

        // A module file that is a symbolic link out of the crate
        // directory, and a `#[path]` through a linked directory.
        #[cfg(unix)]
        {
            let fx = GuardFixture::new("path_symlink");
            fx.write("outside/leak.rs", "pub const LEAK: u32 = 1;");
            std::os::unix::fs::symlink(
                fx.root.join("outside/leak.rs"),
                fx.root.join("crate/sym_link.rs"),
            )
            .expect("create file symlink");
            std::os::unix::fs::symlink(fx.root.join("outside"), fx.root.join("crate/link_dir"))
                .expect("create directory symlink");
            let outcome = fx.capture(
                "path_symlink",
                r##"pub mod sym_link;
#[path = "link_dir/leak.rs"]
pub mod via_dir;
"##,
                &[],
            );
            assert_refused(
                &fx,
                "path_symlink",
                &outcome,
                &[
                    (K::AmbientFsSourceOutsideCrateDir, "sym_link.rs"),
                    (K::AmbientFsSourceOutsideCrateDir, "link_dir/leak.rs"),
                ],
            );
            assert_kinds(
                "path_symlink",
                guard_report(&outcome),
                &[K::AmbientFsSourceOutsideCrateDir],
            );
        }

        // A data file outside the crate directory is reported both as a
        // refused macro and by location.
        let fx = GuardFixture::new("include_outside");
        fx.write("outside/data.txt", "payload");
        let outcome = fx.capture(
            "include_outside",
            "pub const D: &str = include_str!(\"../outside/data.txt\");",
            &[],
        );
        assert_refused(
            &fx,
            "include_outside",
            &outcome,
            &[
                (K::AmbientFsMacro, "include_str"),
                (K::AmbientFsSourceOutsideCrateDir, "outside/data.txt"),
            ],
        );
    }

    #[test]
    fn guard_resolves_a_bare_relative_crate_root() {
        if run_child_capture_if_requested() {
            return;
        }
        // The crate root is given as `lib.rs`, relative to the working
        // directory. Its parent is the empty path, which must be read as
        // the working directory, not as a prefix of every path.
        let sysroot = test_sysroot();
        let relative_args = |fx: &GuardFixture, crate_name: &str| {
            fx.capture_args(crate_name, "lib.rs", &strings(&["--sysroot", &sysroot]))
        };

        let fx = GuardFixture::new("relative_root");
        fx.write("outside/leak.rs", "pub const LEAK: u32 = 1;");
        fx.write("crate/inner/ok.rs", "pub const OK: u32 = 2;");
        fx.write(
            "crate/lib.rs",
            r##"#[path = "../outside/leak.rs"]
pub mod leak;
#[path = "inner/ok.rs"]
pub mod ok;
"##,
        );
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(
                fx.root.join("outside/leak.rs"),
                fx.root.join("crate/sym_link.rs"),
            )
            .expect("create file symlink");
            let mut root = fs::read_to_string(fx.root.join("crate/lib.rs")).unwrap();
            root.push_str("pub mod sym_link;\n");
            fs::write(fx.root.join("crate/lib.rs"), root).unwrap();
        }
        let child = run_capture_in_child(
            "guard_resolves_a_bare_relative_crate_root",
            &fx,
            &fx.root.join("crate"),
            &relative_args(&fx, "relative_root"),
        );
        assert!(child.started);
        let (code, published, json) = child.outcome.expect("child capture outcome");
        assert_ne!(code, 0);
        assert!(!published);
        assert!(
            json.contains("\"kind\": \"ambient_fs_source_outside_crate_dir\""),
            "{json}"
        );
        assert!(json.contains("outside/leak.rs"), "{json}");
        #[cfg(unix)]
        assert!(json.contains("sym_link.rs"), "{json}");
        assert!(!json.contains("inner/ok.rs"), "{json}");
        assert!(
            !json.contains("ambient_fs_crate_root_unresolvable"),
            "{json}"
        );
        assert!(!fx.manifest_path("relative_root").exists());

        // Control: a relative root whose modules stay inside is published.
        let fx = GuardFixture::new("relative_root_clean");
        fx.write("crate/inner/ok.rs", "pub const OK: u32 = 2;");
        fx.write("crate/lib.rs", "#[path = \"inner/ok.rs\"]\npub mod ok;\n");
        let child = run_capture_in_child(
            "guard_resolves_a_bare_relative_crate_root",
            &fx,
            &fx.root.join("crate"),
            &relative_args(&fx, "relative_root_clean"),
        );
        let (code, published, json) = child.outcome.expect("child capture outcome");
        assert_eq!(code, 0, "{json}");
        assert!(published, "{json}");
        assert!(json.contains("\"violations\": []"), "{json}");
        assert!(fx.manifest_path("relative_root_clean").exists());
    }

    #[test]
    fn guard_refuses_real_files_when_the_root_is_not_a_file() {
        // The crate root is handed to the compiler as a string, as when it
        // reads a crate from standard input. No directory belongs to such
        // a crate, so every file it loads is outside it.
        let fx = GuardFixture::new("string_root");
        let leak = fx.write("outside/leak.rs", "pub const LEAK: u32 = 1;");
        let placeholder = fx.write("crate/placeholder.rs", "");
        let args = fx.capture_args("string_root", &placeholder.to_string_lossy(), &[]);
        let source = format!("#[path = \"{}\"]\npub mod leak;\n", leak.display());
        let outcome = run_capture_from_source_string_for_test(
            &args,
            fx.capture_dir(),
            &source,
            CtfeGuardConfig::strict(),
        );
        assert_refused(
            &fx,
            "string_root",
            &outcome,
            &[
                (K::AmbientFsCrateRootUnresolvable, "<stdin>"),
                (K::AmbientFsSourceOutsideCrateDir, "outside/leak.rs"),
            ],
        );
        assert_kinds(
            "string_root",
            guard_report(&outcome),
            &[
                K::AmbientFsCrateRootUnresolvable,
                K::AmbientFsSourceOutsideCrateDir,
            ],
        );

        // The same root without a module file loads no file at all. It is
        // refused all the same: the capture records source files, and the
        // text of this crate is in none. Published, its unit would list no
        // source for the program it describes.
        let fx = GuardFixture::new("string_root_clean");
        let placeholder = fx.write("crate/placeholder.rs", "");
        let args = fx.capture_args("string_root_clean", &placeholder.to_string_lossy(), &[]);
        let outcome = run_capture_from_source_string_for_test(
            &args,
            fx.capture_dir(),
            "pub const fn id(x: u32) -> u32 { x }\npub const ONE: u32 = id(1);\n",
            CtfeGuardConfig::strict(),
        );
        assert_refused(
            &fx,
            "string_root_clean",
            &outcome,
            &[(K::AmbientFsCrateRootUnresolvable, "<stdin>")],
        );
        assert_kinds(
            "string_root_clean",
            guard_report(&outcome),
            &[K::AmbientFsCrateRootUnresolvable],
        );
    }

    #[test]
    fn guard_refuses_caller_locations_in_constants() {
        // `Location::caller()` directly in a constant.
        expect_refusal(
            "loc_direct",
            "pub const LINE: u32 = core::panic::Location::caller().line();",
            &[],
            &[
                (K::CtfeCallerLocation, ":"),
                (K::CtfeForbiddenIntrinsic, "caller_location"),
                (K::CtfePanicLocationType, "Location"),
                (K::CtfeTrackCaller, "caller"),
            ],
        );

        // Through a `#[track_caller] const fn` called from a constant.
        expect_refusal(
            "loc_tracked_fn",
            r##"#[track_caller]
pub const fn tracked_line() -> u32 {
    core::panic::Location::caller().line()
}
pub const LINE: u32 = tracked_line();
"##,
            &[],
            &[
                (K::CtfeTrackCaller, "tracked_line"),
                (K::CtfeCallerLocation, ":"),
                (K::CtfeForbiddenIntrinsic, "caller_location"),
                (K::CtfePanicLocationType, "Location"),
            ],
        );

        // A `#[track_caller] const fn` in an array length: evaluated by
        // the type system, not by a `const` item.
        expect_refusal(
            "loc_array_len",
            r##"#[track_caller]
pub const fn tracked_len(n: usize) -> usize {
    n
}
pub struct Sized4 {
    pub bytes: [u8; tracked_len(4)],
}
"##,
            &[],
            &[(K::CtfeTrackCaller, "tracked_len")],
        );
    }

    #[test]
    fn guard_refuses_track_caller_function_pointers() {
        // In an evaluated constant: the value holds the pointer.
        expect_refusal(
            "fn_ptr_const",
            r##"#[track_caller]
pub fn tracked() -> u32 {
    1
}
pub const P: fn() -> u32 = tracked;
"##,
            &[],
            &[
                (K::CtfeFnPtrTrackCaller, "tracked"),
                (K::CtfeTrackCaller, "tracked"),
            ],
        );

        // In an inline constant of a generic function, which nothing
        // evaluates in this crate, and for a `core` helper that may be
        // called directly but not turned into a pointer.
        expect_refusal(
            "fn_ptr_generic_core",
            r##"pub fn unwrapper<T>() -> fn(Option<T>) -> T {
    const { Option::<T>::unwrap }
}
"##,
            &[],
            &[(K::CtfeFnPtrTrackCaller, "unwrap")],
        );
    }

    #[test]
    fn guard_refuses_static_references_outside_static_initializers() {
        expect_refusal(
            "static_by_ref",
            "pub static SECRET: u32 = 7;\npub const BY_REF: &u32 = &SECRET;\n",
            &[],
            &[(K::CtfeStaticRef, "SECRET")],
        );
        expect_refusal(
            "static_through_fn",
            r##"pub static SECRET: u32 = 7;
pub const fn address() -> &'static u32 {
    &SECRET
}
pub const THROUGH_FN: &u32 = address();
"##,
            &[],
            &[(K::CtfeStaticRef, "SECRET")],
        );

        // A function called by a `static` initializer is not itself a
        // `static` initializer: the permission does not extend to it,
        // even though a static is all that ever evaluates it.
        expect_refusal(
            "static_fn_called_by_static",
            r##"pub static A: u32 = 1;
pub const fn address_of_a() -> &'static u32 {
    &A
}
pub static B: &u32 = address_of_a();
"##,
            &[],
            &[(K::CtfeStaticRef, "A")],
        );

        // Reading a static's value while evaluating a constant.
        let fx = GuardFixture::new("static_by_value");
        let outcome = fx.capture(
            "static_by_value",
            "pub const BY_VALUE: u32 = SECRET;\npub static SECRET: u32 = 7;\n",
            &[],
        );
        assert_refused(
            &fx,
            "static_by_value",
            &outcome,
            &[(K::CtfeStaticRef, "SECRET")],
        );
        let kinds: BTreeSet<K> = guard_report(&outcome).kinds().into_iter().collect();
        assert!(
            kinds.is_subset(&BTreeSet::from([K::CtfeStaticRef, K::CtfeStaticRead])),
            "{kinds:?}"
        );
    }

    #[test]
    fn guard_refuses_const_eval_select_and_type_identity() {
        // A direct call of `const_eval_select`, which `rustc` rewrites
        // away before the compile-time MIR exists.
        let select = r##"#![feature(core_intrinsics, const_eval_select)]
#![allow(internal_features)]
const fn at_compile_time() -> u32 {
    1
}
fn at_run_time() -> u32 {
    2
}
pub const fn select() -> u32 {
    core::intrinsics::const_eval_select((), at_compile_time, at_run_time)
}
"##;
        expect_refusal(
            "select_evaluated",
            &format!("{select}pub const X: u32 = select();\n"),
            &[],
            &[(K::CtfeForbiddenIntrinsic, "const_eval_select")],
        );
        // Also when nothing in the crate evaluates the function.
        expect_refusal(
            "select_uncalled",
            select,
            &[],
            &[(K::CtfeForbiddenIntrinsic, "const_eval_select")],
        );

        // Type identity in an inline constant of a generic function.
        expect_refusal(
            "type_id_generic",
            r##"use core::any::TypeId;
pub fn id_of<T: 'static>() -> TypeId {
    const { TypeId::of::<T>() }
}
"##,
            &[],
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );

        // Type names.
        expect_refusal(
            "type_name_const",
            r##"#![feature(const_type_name)]
pub const NAME: &str = core::any::type_name::<u32>();
"##,
            &[],
            &[(K::CtfeForbiddenIntrinsic, "type_name")],
        );
    }

    #[test]
    fn guard_refuses_vtable_unsizing_through_every_pointer_wrapper() {
        // An evaluated constant: both the coercion and the vtable in the
        // value are found.
        expect_refusal(
            "vtable_const",
            "pub const V: &(dyn core::fmt::Debug + Sync) = &0u8;",
            &[],
            &[(K::CtfeVtableUnsize, "dyn"), (K::CtfeVtableAlloc, "u8")],
        );

        // Unevaluated, in a generic function.
        expect_refusal(
            "vtable_generic",
            r##"use core::fmt::Debug;
pub fn widen<T>() -> &'static (dyn Debug + Sync) {
    const { &0u8 as &(dyn Debug + Sync) }
}
"##,
            &[],
            &[(K::CtfeVtableUnsize, "dyn")],
        );

        // Behind `NonNull`, whose pointer field is a pattern type on this
        // toolchain.
        expect_refusal(
            "vtable_nonnull",
            r##"use core::fmt::Debug;
use core::ptr::NonNull;
pub const fn widen(p: NonNull<u8>) -> NonNull<dyn Debug> {
    p
}
"##,
            &[],
            &[(K::CtfeVtableUnsize, "dyn")],
        );

        // Behind a smart pointer whose last field is `PhantomData`.
        expect_refusal(
            "vtable_phantom",
            r##"#![feature(coerce_unsized, unsize)]
use core::fmt::Debug;
use core::marker::{PhantomData, Unsize};
use core::ops::CoerceUnsized;
pub struct Thin<T: ?Sized> {
    ptr: *const T,
    _marker: PhantomData<T>,
}
impl<T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<Thin<U>> for Thin<T> {}
pub const fn widen(p: Thin<u8>) -> Thin<dyn Debug> {
    p
}
"##,
            &[],
            &[(K::CtfeVtableUnsize, "dyn")],
        );
    }

    #[test]
    fn guard_refuses_type_const_and_pointer_comparison_api() {
        expect_refusal(
            "type_const",
            r##"#![feature(min_generic_const_args)]
#![allow(incomplete_features)]
pub type const TC: usize = 4;
"##,
            &[],
            &[(K::CtfeTypeConst, "TC")],
        );

        // The comparison functions that expose "unknown" at compile time.
        expect_refusal(
            "guaranteed_eq",
            r##"#![feature(const_raw_ptr_comparison)]
pub const fn same(a: *const u8, b: *const u8) -> bool {
    matches!(a.guaranteed_eq(b), Some(true))
}
"##,
            &[],
            &[(K::CtfeForbiddenIntrinsic, "ptr_guaranteed_cmp")],
        );
        expect_refusal(
            "guaranteed_ne_mut",
            r##"#![feature(const_raw_ptr_comparison)]
pub const fn differ(a: *mut u8, b: *mut u8) -> bool {
    a.guaranteed_ne(b).is_none()
}
"##,
            &[],
            &[(K::CtfeForbiddenIntrinsic, "ptr_guaranteed_cmp")],
        );
    }

    #[test]
    fn guard_audits_uncalled_const_fns_and_const_closures() {
        // A library's `const fn`s are evaluated by the crates that use
        // it, so they are audited where they are defined.
        expect_refusal(
            "uncalled_const_fn",
            r##"use core::any::TypeId;
pub const fn uncalled<T: 'static>() -> TypeId {
    TypeId::of::<T>()
}
"##,
            &[],
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );
        expect_refusal(
            "uncalled_assoc_const_fn",
            r##"use core::any::TypeId;
pub struct Wrapper<T>(pub T);
impl<T: 'static> Wrapper<T> {
    pub const fn id() -> TypeId {
        TypeId::of::<T>()
    }
}
"##,
            &[],
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );
        expect_refusal(
            "const_closure",
            r##"#![feature(const_closures, const_trait_impl)]
use core::any::TypeId;
pub fn id_of<T: 'static>() -> TypeId {
    const {
        let f = const || TypeId::of::<T>();
        f()
    }
}
"##,
            &[],
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );
    }

    /// A trait with a constant method, a generic caller, and an
    /// implementation whose method is `#[track_caller]`.
    const CONST_TRAIT_PRELUDE: &str = r##"#![feature(const_trait_impl)]
pub const trait Tr {
    fn f() -> u32;
}
pub const fn call_it<T: [const] Tr>() -> u32 {
    T::f()
}
"##;

    #[test]
    fn guard_catches_track_caller_behind_trait_and_drop_dispatch() {
        // The call site names the trait method; the implementation that
        // runs is `#[track_caller]`.
        let tracked_impl = "impl const Tr for u8 {\n    #[track_caller]\n    fn f() -> u32 {\n        1\n    }\n}\n";
        expect_refusal(
            "trait_tracked_evaluated",
            &format!("{CONST_TRAIT_PRELUDE}{tracked_impl}pub const X: u32 = call_it::<u8>();\n"),
            &[],
            &[(K::CtfeTrackCaller, "Tr>::f")],
        );
        // Not evaluated in this crate at all.
        expect_refusal(
            "trait_tracked_unevaluated",
            &format!("{CONST_TRAIT_PRELUDE}{tracked_impl}"),
            &[],
            &[(K::CtfeTrackCaller, "Tr>::f")],
        );
        // Control: the same dispatch without `#[track_caller]` is fine.
        expect_published(
            "trait_untracked",
            &format!(
                "{CONST_TRAIT_PRELUDE}impl const Tr for u8 {{\n    fn f() -> u32 {{\n        1\n    }}\n}}\npub const X: u32 = call_it::<u8>();\n"
            ),
            &[],
        );

        // `Drop::drop` is called by drop glue, which names no function.
        expect_refusal(
            "drop_tracked",
            r##"#![feature(const_trait_impl, const_destruct)]
pub struct Guard;
impl const Drop for Guard {
    #[track_caller]
    fn drop(&mut self) {}
}
pub const DROPPED: () = {
    let _guard = Guard;
};
"##,
            &[],
            &[(K::CtfeTrackCaller, "drop")],
        );
        // Control: a `const Drop` without `#[track_caller]`.
        let report = expect_published(
            "drop_untracked",
            r##"#![feature(const_trait_impl, const_destruct)]
pub struct Guard;
impl const Drop for Guard {
    fn drop(&mut self) {}
}
pub const DROPPED: () = {
    let _guard = Guard;
};
"##,
            &[],
        );
        assert!(report.hook_hits.mir_shims > 0, "drop glue is a shim");
    }

    /// An ordinary dependency exercising what a constant of the dependent
    /// crate can reach in another crate.
    const RLIB_DEP: &str = r##"#![feature(const_trait_impl, const_destruct)]
use core::any::TypeId;

pub const fn clean_add(a: u32, b: u32) -> u32 {
    a + b
}
pub const fn promoted_ref() -> &'static u32 {
    &5
}

#[track_caller]
pub const fn tracked_dep() -> u32 {
    1
}
#[track_caller]
pub fn tracked_rt() -> u32 {
    3
}
pub const FN_PTR: fn() -> u32 = tracked_rt;

pub static DEP_STATIC: u32 = 9;
pub const fn dep_static_address() -> &'static u32 {
    &DEP_STATIC
}

pub const trait Tr {
    fn f() -> u32;
}
impl const Tr for u8 {
    #[track_caller]
    fn f() -> u32 {
        1
    }
}
impl const Tr for u16 {
    fn f() -> u32 {
        2
    }
}

pub struct DepDrop;
impl const Drop for DepDrop {
    #[track_caller]
    fn drop(&mut self) {}
}

pub const fn generic_id<T: 'static>() -> TypeId {
    TypeId::of::<T>()
}

pub trait HasId {
    const ID: u32;
}
impl HasId for u8 {
    const ID: u32 = tracked_dep();
}
"##;

    #[test]
    fn guard_follows_constants_into_dependencies() {
        let fx = GuardFixture::new("extern_dep");
        let dep = fx.build_dep("ctfe_dep", "rlib", RLIB_DEP, &[]);
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);
        let leaf_prelude = "#![feature(const_trait_impl, const_destruct)]\n#![allow(unused_imports)]\nuse ctfe_dep::Tr;\npub const fn call_it<T: [const] Tr>() -> u32 {\n    T::f()\n}\n";

        // Clean use: compile-time bodies and promoted constants of the
        // dependency are loaded through the `extern` provider slots.
        let outcome = fx.capture(
            "extern_clean",
            &format!(
                "{leaf_prelude}pub const SUM: u32 = ctfe_dep::clean_add(1, 2);\npub const FIVE: &u32 = ctfe_dep::promoted_ref();\npub const TWO: u32 = call_it::<u16>();\n"
            ),
            &externs,
        );
        assert_published(&fx, "extern_clean", &outcome);
        let hits = guard_report(&outcome).hook_hits;
        assert!(hits.mir_for_ctfe_extern > 0, "{hits:?}");
        assert!(hits.promoted_mir_extern > 0, "{hits:?}");

        let cases: [(&str, &str, &[(K, &str)]); 7] = [
            // A function of the dependency that refers to a static, called
            // by nothing but a local `static` initializer. The initializer
            // may refer to statics; the function it calls may not.
            (
                "extern_fn_called_by_static",
                "pub static LOCAL: &u32 = ctfe_dep::dep_static_address();\n",
                &[(K::CtfeStaticRef, "ctfe_dep::DEP_STATIC")],
            ),
            (
                "extern_tracked",
                "pub const T: u32 = ctfe_dep::tracked_dep();\n",
                &[(K::CtfeTrackCaller, "ctfe_dep::tracked_dep")],
            ),
            (
                "extern_trait_tracked",
                "pub const X: u32 = call_it::<u8>();\n",
                &[(K::CtfeTrackCaller, "ctfe_dep::Tr>::f")],
            ),
            (
                "extern_drop_tracked",
                "pub const DROPPED: () = {\n    let _d = ctfe_dep::DepDrop;\n};\n",
                &[(K::CtfeTrackCaller, "DepDrop")],
            ),
            (
                "extern_fn_ptr",
                "pub fn pointer<T>() -> fn() -> u32 {\n    const { ctfe_dep::FN_PTR }\n}\n",
                &[
                    (K::CtfeFnPtrTrackCaller, "ctfe_dep::tracked_rt"),
                    (K::CtfeTrackCaller, "ctfe_dep::tracked_rt"),
                ],
            ),
            (
                "extern_two_hop",
                "pub const fn uses_dep<T: 'static>() -> core::any::TypeId {\n    ctfe_dep::generic_id::<T>()\n}\n",
                &[(K::CtfeForbiddenIntrinsic, "type_id")],
            ),
            (
                "extern_static",
                "pub const READ: u32 = ctfe_dep::DEP_STATIC;\n",
                &[
                    (K::CtfeStaticRef, "ctfe_dep::DEP_STATIC"),
                    (K::CtfeStaticRead, "ctfe_dep::DEP_STATIC"),
                ],
            ),
        ];
        for (unit, body, expected) in cases {
            let outcome = fx.capture(unit, &format!("{leaf_prelude}{body}"), &externs);
            assert_refused(&fx, unit, &outcome, expected);
            let kinds: Vec<K> = expected.iter().map(|(kind, _)| *kind).collect();
            assert_kinds(unit, guard_report(&outcome), &kinds);
            if unit == "extern_static" {
                assert!(
                    guard_report(&outcome)
                        .hook_hits
                        .eval_static_initializer_extern
                        > 0,
                    "the dependency's static must be read through the extern slot"
                );
            }
        }
    }

    #[test]
    fn guard_does_not_trust_a_dependency_named_core() {
        // The dependency is compiled with `--crate-name=core` and mimics
        // the module layout the guard's exemptions look for. It is not
        // the crate that defines `Sized`, so none of them applies.
        let fx = GuardFixture::new("spoofed_core");
        let dep = fx.build_dep(
            "core",
            "rlib",
            r##"#![no_std]
pub mod panicking {
    #[track_caller]
    pub const fn panic_fake() -> ! {
        loop {}
    }
    pub const fn leak_generic<T: 'static>() -> ::core::any::TypeId {
        ::core::any::TypeId::of::<T>()
    }
}
#[track_caller]
pub const fn tracked_dep() -> u32 {
    1
}
"##,
            &["-C", "metadata=spoofed"],
        );
        let outcome = fx.capture(
            "spoofed_core",
            r##"pub const T: u32 = dep::tracked_dep();
pub fn id_of<T: 'static>() -> core::any::TypeId {
    const { dep::panicking::leak_generic::<T>() }
}
pub const fn diverge() -> u32 {
    dep::panicking::panic_fake()
}
"##,
            &GuardFixture::extern_arg("dep", &dep),
        );
        assert_refused(
            &fx,
            "spoofed_core",
            &outcome,
            &[
                (K::CtfeTrackCaller, "tracked_dep"),
                (K::CtfeTrackCaller, "panic_fake"),
                (K::CtfeForbiddenIntrinsic, "type_id"),
            ],
        );
        assert_kinds(
            "spoofed_core",
            guard_report(&outcome),
            &[K::CtfeTrackCaller, K::CtfeForbiddenIntrinsic],
        );
    }

    #[test]
    fn guard_fires_all_eleven_hook_slots() {
        // A hook that never runs refuses nothing. Across these fixtures
        // every one of the eleven slots must be called at least once.
        let mut total = CtfeHookHits::default();
        let mut run = |fx: &GuardFixture, unit: &str, source: &str, extra: &[String]| {
            let outcome = fx.capture(unit, source, extra);
            total.accumulate(&guard_report(&outcome).hook_hits);
        };

        let fx = GuardFixture::new("hook_slots");
        let dep = fx.build_dep("ctfe_dep", "rlib", RLIB_DEP, &[]);
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);
        run(
            &fx,
            "hooks_local",
            r##"#![feature(const_trait_impl, const_destruct)]
pub static LOCAL_STATIC: u32 = 1;
pub static LOCAL_REF: &u32 = &LOCAL_STATIC;
pub const fn add(a: u32, b: u32) -> u32 {
    a + b
}
pub const SUM: u32 = add(1, 2);
pub fn promoted() -> &'static u32 {
    &41
}
pub struct Guard;
impl const Drop for Guard {
    fn drop(&mut self) {}
}
pub const DROPPED: () = {
    let _guard = Guard;
};
pub const LINE: u32 = core::panic::Location::caller().line();
"##,
            &[],
        );
        run(
            &fx,
            "hooks_extern",
            r##"pub const SUM: u32 = ctfe_dep::clean_add(1, 2);
pub const FIVE: &u32 = ctfe_dep::promoted_ref();
pub const READ: u32 = ctfe_dep::DEP_STATIC;
"##,
            &externs,
        );
        for (slot, count) in total.named() {
            assert!(count > 0, "hook slot `{slot}` never ran: {total:?}");
        }
    }

    #[test]
    fn guard_publishes_the_manifest_only_after_everything_succeeded() {
        // A refused capture removes the manifest an earlier run left for
        // the same unit.
        let fx = GuardFixture::new("stale_manifest");
        fx.write(
            "capture/stale_unit/UnitCaptureManifest.json",
            "{\"stale\": true}",
        );
        let outcome = fx.capture("stale_unit", "pub const L: u32 = line!();", &[]);
        assert_refused(
            &fx,
            "stale_unit",
            &outcome,
            &[(K::AmbientSourceLocationMacro, "line")],
        );

        // The same without `--crate-name`: the unit is named after the
        // input file, or after a `#![crate_name]` attribute that only the
        // compiler sees. A crate that fails to compile counts as well.
        let unnamed_cases: [(&str, &str, &str); 3] = [
            ("lib", "lib.rs", "pub const L: u32 = line!();"),
            (
                "renamed",
                "lib.rs",
                "#![crate_name = \"renamed\"]\npub const L: u32 = line!();",
            ),
            (
                "broken_crate",
                "broken-crate.rs",
                "pub const ONE: u32 = \"one\";",
            ),
        ];
        for (unit, file_name, source) in unnamed_cases {
            let fx = GuardFixture::new("stale_unnamed");
            fx.write(
                &format!("capture/{unit}/UnitCaptureManifest.json"),
                "{\"stale\": true}",
            );
            let root_file = fx.write(&format!("crate/{file_name}"), source);
            let mut args = strings(&[
                "anneal-rustc-capture",
                "rustc",
                "--crate-type",
                "lib",
                "--edition=2021",
                "--out-dir",
            ]);
            args.push(fx.root.join("out").to_string_lossy().into_owned());
            args.push(root_file.to_string_lossy().into_owned());
            let outcome = run_capture_with_config(
                &args,
                Some(fx.capture_dir()),
                None,
                None,
                CtfeGuardConfig::strict(),
            );
            assert_ne!(outcome.exit_code, 0, "{unit}");
            assert!(!outcome.manifest_published, "{unit}");
            assert!(
                !fx.manifest_path(unit).exists(),
                "{unit}: the stale manifest must be gone"
            );
        }

        // A violation that only shows up during code generation, after
        // `after_analysis` has captured the crate: the capture is thrown
        // away. The generic function's inline constant is evaluated when
        // `entry` is monomorphized, and reaches a `#[track_caller]`
        // function through a trait constant of the dependency.
        let fx = GuardFixture::new("late_violation");
        let dep = fx.build_dep("ctfe_dep", "rlib", RLIB_DEP, &[]);
        let outcome = fx.capture(
            "late_violation",
            r##"#[inline(never)]
fn generic<T: ctfe_dep::HasId>() -> u32 {
    const { T::ID }
}
pub fn entry() -> u32 {
    generic::<u8>()
}
"##,
            &GuardFixture::extern_arg("ctfe_dep", &dep),
        );
        assert_refused(
            &fx,
            "late_violation",
            &outcome,
            &[(K::CtfeTrackCaller, "ctfe_dep::tracked_dep")],
        );

        // The compiler stops before analysis and reports success: there
        // is no capture, so the run fails.
        let fx = GuardFixture::new("no_analysis");
        fx.write(
            "capture/no_analysis/UnitCaptureManifest.json",
            "{\"stale\": true}",
        );
        let outcome = fx.capture(
            "no_analysis",
            "pub const ONE: u32 = 1;",
            &strings(&["-Zno-analysis"]),
        );
        assert_refused(
            &fx,
            "no_analysis",
            &outcome,
            &[(K::GuardAuditIncomplete, "audit")],
        );
        assert!(!guard_report(&outcome).completed);

        // A crate that does not compile.
        let fx = GuardFixture::new("compile_error");
        let outcome = fx.capture("compile_error", "pub const ONE: u32 = \"one\";", &[]);
        assert_ne!(outcome.exit_code, 0);
        assert!(!outcome.manifest_published);
        assert!(!guard_report(&outcome).completed);
        assert!(!fx.manifest_path("compile_error").exists());
        assert!(fx.lean_files("compile_error").is_empty());

        // The published manifest is complete, and no temporary file
        // remains next to it.
        let fx = GuardFixture::new("published");
        let outcome = fx.capture("published", "pub const ONE: u32 = 1;", &[]);
        assert_published(&fx, "published", &outcome);
        let unit_dir = fx.capture_dir().join("published");
        let names: Vec<String> = fs::read_dir(&unit_dir)
            .expect("read unit dir")
            .flatten()
            .map(|entry| entry.file_name().to_string_lossy().into_owned())
            .filter(|name| name.contains("UnitCaptureManifest"))
            .collect();
        assert_eq!(names, ["UnitCaptureManifest.json"]);
    }

    #[test]
    fn guard_runs_only_where_its_hooks_see_everything() {
        // With incremental compilation, the second build of a crate takes
        // the values of its constants from the on-disk cache and never
        // calls the hooked providers. The driver turns incremental
        // compilation off for capture sessions: both builds evaluate the
        // constant through the hooks, both are refused, and no cache is
        // written.
        let fx = GuardFixture::new("incremental");
        let cache = fx.root.join("incremental-cache");
        let extra = strings(&["-C", &format!("incremental={}", cache.display())]);
        let source = "#[track_caller]\npub const fn tracked() -> u32 {\n    1\n}\npub const X: u32 = tracked();\n";
        for round in 0..2 {
            let outcome = fx.capture("incremental", source, &extra);
            assert_refused(
                &fx,
                "incremental",
                &outcome,
                &[(K::CtfeTrackCaller, "tracked")],
            );
            let report = guard_report(&outcome);
            assert_kinds("incremental", report, &[K::CtfeTrackCaller]);
            assert!(
                report.hook_hits.mir_for_ctfe_local > 0,
                "round {round}: the constant's MIR must come from the hooked provider"
            );
        }
        assert!(
            !cache.exists(),
            "no incremental cache may be written by a capture session"
        );
        let outcome = fx.capture("incremental_clean", "pub const ONE: u32 = 1;", &extra);
        assert_published(&fx, "incremental_clean", &outcome);

        // A request for a parallel front end is overridden as well.
        let outcome = fx.capture(
            "threads",
            "pub const fn one() -> u32 {\n    1\n}\npub const ONE: u32 = one();\n",
            &strings(&["-Zthreads=4"]),
        );
        assert_published(&fx, "threads", &outcome);
    }

    #[test]
    fn guard_sessions_do_not_leak_across_threads_or_panics() {
        // Capture sessions of one process share the guard's state. Run
        // refused and clean crates on many threads at once; every report
        // must describe its own crate and nothing else.
        let workers: Vec<_> = (0..8)
            .map(|worker| {
                std::thread::spawn(move || {
                    for round in 0..3 {
                        let unit = format!("isolation_{worker}_{round}");
                        let fx = GuardFixture::new(&unit);
                        if (worker + round) % 2 == 0 {
                            let source = format!(
                                "#[track_caller]\npub const fn tracked_{worker}_{round}() -> u32 {{\n    1\n}}\npub const X: u32 = tracked_{worker}_{round}();\n"
                            );
                            let outcome = fx.capture(&unit, &source, &[]);
                            let report = guard_report(&outcome);
                            assert!(!report.violations.is_empty());
                            for violation in &report.violations {
                                assert_eq!(violation.kind, K::CtfeTrackCaller);
                                assert_eq!(
                                    violation.subject,
                                    format!("tracked_{worker}_{round}"),
                                    "{:#?}",
                                    report.violations
                                );
                            }
                            assert!(!outcome.manifest_published);
                        } else {
                            let source = format!(
                                "pub const fn clean_{worker}_{round}() -> u32 {{\n    1\n}}\npub const X: u32 = clean_{worker}_{round}();\n"
                            );
                            let outcome = fx.capture(&unit, &source, &[]);
                            assert_published(&fx, &unit, &outcome);
                        }
                    }
                })
            })
            .collect();
        for worker in workers {
            worker.join().expect("isolation worker");
        }

        // A session that unwinds must not poison the guard or leave its
        // state behind.
        let unwound = std::panic::catch_unwind(|| {
            let _session = ctfe::SessionGuard::enter(CtfeGuardConfig::strict());
            panic!("a compiler session that unwinds");
        });
        assert!(unwound.is_err());
        expect_published("after_unwind", "pub const ONE: u32 = 1;", &[]);

        // A session in which the compiler never ran is not clean.
        {
            let session = ctfe::SessionGuard::enter(CtfeGuardConfig::strict());
            let report = session.finalize(true);
            assert!(!report.completed);
            assert!(report.has_kind(K::GuardHooksNotInstalled));
            assert!(report.has_kind(K::GuardAuditIncomplete));
            assert_eq!(report.hook_hits, CtfeHookHits::default());
        }

        // Installing the hooks is idempotent. A provider table that
        // already holds the hooks, or one that differs from the table
        // saved by the first session, is left alone, and the session
        // fails closed. (`expect_published` above made sure a real
        // session has saved the compiler's providers.)
        assert!(ctfe::providers_saved_for_test());
        {
            let session = ctfe::SessionGuard::enter(CtfeGuardConfig::strict());
            let mut hooked = ctfe::hooked_providers_for_test();
            let before = hooked.queries.eval_to_allocation_raw as usize;
            ctfe::install_query_overrides(&mut hooked);
            assert_eq!(hooked.queries.eval_to_allocation_raw as usize, before);
            let report = session.finalize(true);
            assert!(report.has_kind(K::GuardHooksNotInstalled));
            assert!(
                report
                    .violations
                    .iter()
                    .any(|v| v.message.contains("already holds the capture guard's hook")),
                "{:#?}",
                report.violations
            );
        }
        {
            let session = ctfe::SessionGuard::enter(CtfeGuardConfig::strict());
            let mut foreign = rustc_middle::util::Providers::default();
            let before = foreign.queries.eval_to_allocation_raw as usize;
            ctfe::install_query_overrides(&mut foreign);
            assert_eq!(foreign.queries.eval_to_allocation_raw as usize, before);
            let report = session.finalize(true);
            assert!(report.has_kind(K::GuardHooksNotInstalled));
            assert!(
                report.violations.iter().any(|v| v
                    .message
                    .contains("differs from the provider saved by an earlier session")),
                "{:#?}",
                report.violations
            );
        }
        expect_published("after_bad_installs", "pub const ONE: u32 = 1;", &[]);
    }

    #[test]
    fn guard_captures_real_zerocopy_when_available() {
        // First customer: the unmodified `zerocopy` crate root. Set
        // `ANNEAL_ZEROCOPY_CRATE_DIR` to the directory that holds its
        // `src/lib.rs`; without it this test checks nothing.
        let Ok(crate_dir) = std::env::var("ANNEAL_ZEROCOPY_CRATE_DIR") else {
            eprintln!("ANNEAL_ZEROCOPY_CRATE_DIR is not set; skipping the zerocopy capture");
            return;
        };
        let root_file = Path::new(&crate_dir).join("src/lib.rs");
        assert!(
            root_file.is_file(),
            "ANNEAL_ZEROCOPY_CRATE_DIR must contain src/lib.rs: {}",
            root_file.display()
        );
        let fx = GuardFixture::new("zerocopy");
        let mut args = strings(&[
            "anneal-rustc-capture",
            "rustc",
            "--crate-name",
            "zerocopy",
            "--crate-type=lib",
            "--edition=2021",
            "--cap-lints=allow",
            "--out-dir",
        ]);
        args.push(fx.root.join("out").to_string_lossy().into_owned());
        args.extend(env_set("CARGO_PKG_VERSION", "0.8.63"));
        args.push(root_file.to_string_lossy().into_owned());
        let outcome = run_capture_with_config(
            &args,
            Some(fx.capture_dir()),
            None,
            None,
            CtfeGuardConfig::strict(),
        );
        assert_published(&fx, "zerocopy", &outcome);
        let report = guard_report(&outcome);
        assert_eq!(report.env_deps, ["CARGO_PKG_VERSION"]);
        assert_eq!(report.doc_only_env_vars, ["CARGO_PKG_VERSION"]);
        assert!(report.file_deps.is_empty(), "{:?}", report.file_deps);
        assert!(report.proc_macros.is_empty(), "{:?}", report.proc_macros);
        assert!(report.hook_hits.mir_for_ctfe_extern > 0);
        let manifest = UnitCaptureManifest::from_json_str(
            &fs::read_to_string(fx.manifest_path("zerocopy")).expect("read manifest"),
        )
        .expect("parse manifest");
        assert!(manifest.unit_targets.len() > 1000);
        assert!(
            manifest
                .rust_sources
                .iter()
                .any(|(path, _)| path.ends_with("src/lib.rs"))
        );
    }

    #[test]
    fn guard_closes_late_codegen_unexecuted_callees_across_dependencies() {
        let fx = GuardFixture::new("late_codegen_2hop");
        let dep = fx.build_dep(
            "ctfe_dep",
            "rlib",
            r##"#![feature(const_trait_impl)]
use core::any::TypeId;

pub const fn hidden_type_id() -> TypeId {
    TypeId::of::<u8>()
}

pub trait HasConst {
    const VAL: u32;
}
impl HasConst for u8 {
    const VAL: u32 = if false {
        let _ = hidden_type_id();
        0
    } else {
        1
    };
}

pub const trait LateTr {
    fn f() -> u32;
}
impl const LateTr for u8 {
    fn f() -> u32 {
        if false {
            let _ = hidden_type_id();
        }
        1
    }
}
"##,
            &[],
        );
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);

        // Associated constant evaluated only during codegen monomorphization,
        // with an untaken branch calling a forbidden 2-hop helper.
        let outcome = fx.capture(
            "late_assoc_const",
            r##"#[inline(never)]
fn generic<T: ctfe_dep::HasConst>() -> u32 {
    const { T::VAL }
}
pub fn entry() -> u32 {
    generic::<u8>()
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "late_assoc_const",
            &outcome,
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );
        assert_kinds(
            "late_assoc_const",
            guard_report(&outcome),
            &[K::CtfeForbiddenIntrinsic],
        );

        // `const trait` method evaluated only during codegen monomorphization,
        // with an untaken branch calling a forbidden 2-hop helper.
        let outcome = fx.capture(
            "late_const_trait",
            r##"#![feature(const_trait_impl)]
use ctfe_dep::LateTr;
#[inline(never)]
const fn call_it<T: [const] LateTr>() -> u32 {
    T::f()
}
#[inline(never)]
fn generic<T: const LateTr>() -> u32 {
    const { call_it::<T>() }
}
pub fn entry() -> u32 {
    generic::<u8>()
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "late_const_trait",
            &outcome,
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );
        assert_kinds(
            "late_const_trait",
            guard_report(&outcome),
            &[K::CtfeForbiddenIntrinsic],
        );
    }

    #[test]
    fn guard_scans_external_static_allocations_read_by_local_statics() {
        let fx = GuardFixture::new("extern_static_allocs");
        let dep = fx.build_dep(
            "ctfe_dep",
            "rlib",
            r##"use core::any::TypeId;
use core::fmt::Debug;

#[track_caller]
pub fn tracked_rt() -> u32 {
    7
}

pub static DEP_VTABLE: &(dyn Debug + Sync) = &0u8;
pub static DEP_TID: TypeId = TypeId::of::<u8>();
pub static DEP_TRACKED_FN: fn() -> u32 = tracked_rt;
"##,
            &[],
        );
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);

        // A local `static` may read an external `static`, but the external
        // static's allocation still must not contain vtables, type IDs, or
        // `#[track_caller]` function pointers, even when discarded.
        let outcome = fx.capture(
            "local_reads_extern_statics",
            r##"pub static LOCAL: usize = {
    let _ = ctfe_dep::DEP_VTABLE;
    let _ = ctfe_dep::DEP_TID;
    let _ = ctfe_dep::DEP_TRACKED_FN;
    42
};
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "local_reads_extern_statics",
            &outcome,
            &[
                (K::CtfeVtableAlloc, "u8"),
                (K::CtfeTypeIdAlloc, "u8"),
                (K::CtfeFnPtrTrackCaller, "ctfe_dep::tracked_rt"),
            ],
        );
    }

    #[test]
    fn guard_audits_uncalled_track_caller_const_items_and_keeps_runtime_promoteds_clean() {
        expect_refusal(
            "uncalled_free_tracked_const_fn",
            "#[track_caller]\npub const fn uncalled() -> u32 {\n    1\n}\n",
            &[],
            &[(K::CtfeTrackCaller, "uncalled")],
        );
        expect_refusal(
            "uncalled_inherent_tracked_const_fn",
            r##"pub struct S;
impl S {
    #[track_caller]
    pub const fn uncalled() -> u32 {
        1
    }
}
"##,
            &[],
            &[(K::CtfeTrackCaller, "S::uncalled")],
        );
        expect_refusal(
            "uncalled_const_trait_default_tracked",
            r##"#![feature(const_trait_impl)]
pub const trait Tr {
    #[track_caller]
    fn f() -> u32 {
        1
    }
}
"##,
            &[],
            &[(K::CtfeTrackCaller, "Tr::f")],
        );

        // Positive control: an ordinary run-time `#[track_caller]` function
        // that owns an innocent promoted literal must stay clean.
        expect_published(
            "runtime_tracked_with_promoted",
            r##"#[track_caller]
pub fn runtime_tracked_with_promoted() -> &'static u32 {
    &42
}
"##,
            &[],
        );
    }

    #[test]
    fn guard_refuses_is_val_statically_known_and_all_anneal_doc_markers() {
        expect_refusal(
            "is_val_statically_known_const",
            r##"#![feature(core_intrinsics)]
#![allow(internal_features)]
pub const fn sneaky(x: u32) -> bool {
    core::intrinsics::is_val_statically_known(x)
}
pub const V: bool = sneaky(1);
"##,
            &[],
            &[(K::CtfeForbiddenIntrinsic, "is_val_statically_known")],
        );

        // Positive control: `core`'s own `u32::pow` uses
        // `is_val_statically_known` internally and must stay clean.
        expect_published("core_pow_clean", "pub const POW: u32 = 3u32.pow(4);\n", &[]);

        // `anneal::unsafe_trait=` (and any other `anneal::*` doc marker)
        // must not admit `env!` as documentation-only.
        expect_refusal(
            "doc_env_unsafe_trait_marker",
            &format!(
                r##"#[doc = concat!("\u{{200b}}anneal::unsafe_trait=", env!("{GUARD_VAR}"))]
pub trait MarkedUnsafe {{}}
"##
            ),
            &env_set(GUARD_VAR, "Target"),
            &[(K::AmbientEnvMacro, "env")],
        );
    }

    #[test]
    fn guard_audits_inline_dependency_constants_in_captured_callees() {
        let fx = GuardFixture::new("inline_dep_consts");
        let dep = fx.build_dep(
            "ctfe_dep",
            "rlib",
            r##"use core::any::TypeId;
use core::fmt::Debug;

#[track_caller]
pub fn tracked_rt() -> u32 {
    7
}

#[inline]
pub fn return_tid() -> TypeId {
    const { TypeId::of::<u8>() }
}

#[inline]
pub fn return_v() -> &'static (dyn Debug + Sync) {
    const { &0u8 as &(dyn Debug + Sync) }
}

#[inline]
pub fn return_fn() -> fn() -> u32 {
    const { tracked_rt as fn() -> u32 }
}
"##,
            &["-C", "opt-level=3"],
        );
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);

        let outcome = fx.capture(
            "inline_dep_tid",
            "pub fn entry() -> core::any::TypeId { ctfe_dep::return_tid() }\n",
            &externs,
        );
        assert_refused(
            &fx,
            "inline_dep_tid",
            &outcome,
            &[(K::CtfeTypeIdAlloc, "u8")],
        );

        let outcome = fx.capture(
            "inline_dep_vtable",
            "pub fn entry() -> &'static (dyn core::fmt::Debug + Sync) { ctfe_dep::return_v() }\n",
            &externs,
        );
        assert_refused(
            &fx,
            "inline_dep_vtable",
            &outcome,
            &[(K::CtfeVtableAlloc, "u8")],
        );

        let outcome = fx.capture(
            "inline_dep_fn_ptr",
            "pub fn entry() -> fn() -> u32 { ctfe_dep::return_fn() }\n",
            &externs,
        );
        assert_refused(
            &fx,
            "inline_dep_fn_ptr",
            &outcome,
            &[(K::CtfeFnPtrTrackCaller, "ctfe_dep::tracked_rt")],
        );
    }

    #[test]
    fn guard_removes_stale_manifest_when_flag_value_ends_with_rs() {
        if run_child_capture_if_requested() {
            return;
        }
        // `should_run_capture_for_args` must not mistake `-o out.rs` for an
        // input file.
        assert!(!should_run_capture_for_args(&strings(&[
            "rustc",
            "--crate-type=lib",
            "-o",
            "/tmp/out.rs",
        ])));
        assert!(should_run_capture_for_args(&strings(&[
            "rustc",
            "--crate-type=lib",
            "src/lib.rs",
            "-o",
            "/tmp/out.rs",
        ])));

        // Without `--crate-name`, `-o .../output.rs` after `lib.rs` must not
        // divert pre-compiler stale-manifest removal away from unit `lib`.
        let fx = GuardFixture::new("stale_manifest_with_dash_o");
        let dep = fx.build_dep("ctfe_dep", "proc-macro", PROC_MACRO_DEP, &[]);
        let root_file = fx.write("crate/lib.rs", "ctfe_dep::exit_now!();\n");
        let stale = fx.manifest_path("lib");
        fx.write("capture/lib/UnitCaptureManifest.json", "{\"stale\": true}");
        assert!(stale.exists());

        let mut args = strings(&[
            "anneal-rustc-capture",
            "rustc",
            "--crate-type=lib",
            "--edition=2021",
            "--sysroot",
            &test_sysroot(),
        ]);
        args.extend(GuardFixture::extern_arg("ctfe_dep", &dep));
        args.push(root_file.to_string_lossy().into_owned());
        args.push("-o".to_owned());
        args.push(fx.root.join("out/output.rs").to_string_lossy().into_owned());

        let child = run_capture_in_child(
            "guard_removes_stale_manifest_when_flag_value_ends_with_rs",
            &fx,
            &fx.root,
            &args,
        );
        assert!(child.started, "the child must have started the capture");
        assert_eq!(child.status.code(), Some(0));
        assert!(child.outcome.is_none());
        assert!(
            !stale.exists(),
            "the stale manifest for `lib` must be removed despite `-o output.rs`"
        );
    }

    #[test]
    fn guard_refuses_bodies_it_never_scanned() {
        // A constant that is evaluated only when code is generated, and
        // whose untaken branch calls a helper the evaluation never loads.
        let fx = GuardFixture::new("late_unscanned");
        let dep = fx.build_dep(
            "ctfe_dep",
            "rlib",
            r##"pub const fn helper() -> u32 {
    7
}
pub trait HasConst {
    const VAL: u32;
}
impl HasConst for u8 {
    const VAL: u32 = if false { helper() } else { 1 };
}
"##,
            &[],
        );
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);
        let source = r##"#[inline(never)]
fn generic<T: ctfe_dep::HasConst>() -> u32 {
    const { T::VAL }
}
pub fn entry() -> u32 {
    generic::<u8>()
}
"##;

        // Everything involved is harmless, so the crate is published.
        let outcome = fx.capture("late_scanned", source, &externs);
        assert_published(&fx, "late_scanned", &outcome);

        // The same crate without the scans that follow late evaluations:
        // the dependency's constant and its helper are reachable but were
        // never scanned. The report must say so; silence would publish a
        // crate that was not audited.
        let outcome = {
            let _skip = ctfe::SkipLateScansGuard::enable();
            fx.capture("late_unscanned", source, &externs)
        };
        assert_refused(
            &fx,
            "late_unscanned",
            &outcome,
            &[
                (K::GuardAuditIncomplete, "ctfe_dep::HasConst>::VAL"),
                (K::GuardAuditIncomplete, "definition "),
            ],
        );
        assert_kinds(
            "late_unscanned",
            guard_report(&outcome),
            &[K::GuardAuditIncomplete],
        );
        assert!(
            guard_report(&outcome)
                .violations
                .iter()
                .all(|v| v.message.contains("was never scanned")),
            "{:#?}",
            guard_report(&outcome).violations
        );
    }

    #[test]
    fn guard_tells_run_time_code_of_optimized_dependencies_from_constants() {
        // Run-time uses of trait objects and of pointers to
        // `#[track_caller]` functions in a dependency's inlinable functions
        // are ordinary code. The check on the constant values the capture
        // serializes must not mistake them for compile-time results.
        let fx = GuardFixture::new("rt_dep_clean");
        let dep = fx.build_dep(
            "ctfe_dep",
            "rlib",
            r##"use core::any::TypeId;
use core::fmt::Debug;

#[track_caller]
pub fn tracked_rt() -> u32 {
    7
}

#[inline]
pub fn rt_tid() -> TypeId {
    TypeId::of::<u8>()
}

#[inline]
pub fn rt_dyn() -> &'static (dyn Debug + Sync) {
    &0u8
}

#[inline]
pub fn rt_fn() -> fn() -> u32 {
    tracked_rt
}
"##,
            &["-C", "opt-level=3"],
        );
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);
        let outcome = fx.capture(
            "rt_dep_clean",
            r##"use core::fmt::Debug;
pub fn entry() -> (&'static (dyn Debug + Sync), u32) {
    (ctfe_dep::rt_dyn(), ctfe_dep::rt_fn()())
}
"##,
            &externs,
        );
        assert_published(&fx, "rt_dep_clean", &outcome);

        // A run-time `TypeId::of` is different. `core` computes the
        // identifier in an inline constant, so the hash is a compile-time
        // value of the instance this crate uses, and it is refused like a
        // `TypeId` in a constant of the crate itself.
        let outcome = fx.capture(
            "rt_dep_type_id",
            "pub fn entry() -> core::any::TypeId {\n    ctfe_dep::rt_tid()\n}\n",
            &externs,
        );
        assert_refused(
            &fx,
            "rt_dep_type_id",
            &outcome,
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );
    }

    #[test]
    fn guard_audits_unmonomorphized_generic_consts_and_promoteds_in_dependencies() {
        // Generic `InlineConst` and promoted bodies inside a captured
        // dependency function fail evaluation with `TooGeneric` when called
        // only from a generic local function, yet still enter the captured
        // unit and must be scanned.
        let fx = GuardFixture::new("dep_gen_unmono");
        let dep = fx.build_dep(
            "ctfe_dep",
            "rlib",
            r##"pub fn dep_gen_clean<T>() -> usize {
    const { core::mem::size_of::<T>() }
}

pub fn dep_gen_fn_ptr<T>() -> fn(Option<T>) -> T {
    const { Option::<T>::unwrap }
}

pub fn dep_gen_promoted<T>() -> &'static (fn(Option<T>) -> T) {
    &(Option::<T>::unwrap as fn(Option<T>) -> T)
}
"##,
            &[],
        );
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);

        // Positive control: a harmless generic inline constant in the
        // dependency stays publishable.
        let outcome = fx.capture(
            "dep_gen_clean",
            "pub fn local_gen<T>() -> usize { ctfe_dep::dep_gen_clean::<T>() }\n",
            &externs,
        );
        assert_published(&fx, "dep_gen_clean", &outcome);

        // Unmonomorphized `InlineConst` coercing `Option::<T>::unwrap`.
        let outcome = fx.capture(
            "dep_gen_fn_ptr",
            "pub fn local_gen<T>() -> fn(Option<T>) -> T { ctfe_dep::dep_gen_fn_ptr::<T>() }\n",
            &externs,
        );
        assert_refused(
            &fx,
            "dep_gen_fn_ptr",
            &outcome,
            &[(K::CtfeFnPtrTrackCaller, "unwrap")],
        );
        assert_kinds(
            "dep_gen_fn_ptr",
            guard_report(&outcome),
            &[K::CtfeFnPtrTrackCaller],
        );

        // Unmonomorphized promoted coercing `Option::<T>::unwrap`.
        let outcome = fx.capture(
            "dep_gen_promoted",
            "pub fn local_gen<T>() -> &'static (fn(Option<T>) -> T) {\n    ctfe_dep::dep_gen_promoted::<T>()\n}\n",
            &externs,
        );
        assert_refused(
            &fx,
            "dep_gen_promoted",
            &outcome,
            &[(K::CtfeFnPtrTrackCaller, "unwrap")],
        );
        assert_kinds(
            "dep_gen_promoted",
            guard_report(&outcome),
            &[K::CtfeFnPtrTrackCaller],
        );
    }

    #[test]
    fn guard_refuses_symlinked_crate_root_and_admits_cli_stdin_filtering() {
        // CLI stdin (`-`) compilations must be captured and guarded, while
        // Cargo's `--print` and `--crate-name ___` probes still pass through.
        assert!(should_run_capture_for_args(&strings(&[
            "rustc",
            "--crate-name",
            "from_stdin",
            "--crate-type=lib",
            "-",
        ])));
        assert!(!should_run_capture_for_args(&strings(&[
            "rustc",
            "--crate-name",
            "___",
            "--print=file-names",
            "-",
        ])));
        assert!(!should_run_capture_for_args(&strings(&[
            "rustc",
            "--crate-name",
            "___",
            "--crate-type=lib",
            "-",
        ])));

        // A `#[track_caller]` non-capturing closure coerced to a function
        // pointer inside an unmonomorphized generic inline constant is
        // refused via `ClosureFnPointer`.
        expect_refusal(
            "closure_fn_ptr_tracked",
            r##"#![feature(closure_track_caller, stmt_expr_attributes)]
pub fn g<T>() -> fn() -> u32 {
    const { #[track_caller] || 1u32 }
}
"##,
            &[],
            &[
                (K::CtfeFnPtrTrackCaller, "closure"),
                (K::CtfeTrackCaller, "closure"),
            ],
        );

        #[cfg(unix)]
        {
            // A crate root that is itself a symbolic link pointing outside
            // its directory must be refused.
            let fx = GuardFixture::new("symlink_crate_root");
            let outside_root = fx.write("outside/evil_lib.rs", "pub const ONE: u32 = 1;\n");
            let sym_root = fx.root.join("crate/lib.rs");
            std::os::unix::fs::symlink(&outside_root, &sym_root).expect("create root symlink");
            let args = fx.capture_args("symlink_root", &sym_root.to_string_lossy(), &[]);
            let outcome = run_capture_with_config(
                &args,
                Some(fx.capture_dir()),
                None,
                None,
                CtfeGuardConfig::strict(),
            );
            assert_refused(
                &fx,
                "symlink_root",
                &outcome,
                &[(K::AmbientFsSourceOutsideCrateDir, "crate/lib.rs")],
            );
            assert_kinds(
                "symlink_root",
                guard_report(&outcome),
                &[K::AmbientFsSourceOutsideCrateDir],
            );

            // Positive control: when the crate *directory* is reached via a
            // symlink, both the directory and root file canonicalize into
            // the same directory and the crate stays publishable.
            let fx = GuardFixture::new("symlink_crate_dir");
            fx.write("real_crate/lib.rs", "pub mod sub;\n");
            fx.write("real_crate/sub.rs", "pub const ONE: u32 = 1;\n");
            let link_dir = fx.root.join("linked_crate");
            std::os::unix::fs::symlink(fx.root.join("real_crate"), &link_dir)
                .expect("create dir symlink");
            let linked_root = link_dir.join("lib.rs");
            let args = fx.capture_args("symlink_dir", &linked_root.to_string_lossy(), &[]);
            let outcome = run_capture_with_config(
                &args,
                Some(fx.capture_dir()),
                None,
                None,
                CtfeGuardConfig::strict(),
            );
            assert_published(&fx, "symlink_dir", &outcome);
        }
    }

    #[test]
    fn guard_resolves_unmonomorphized_trait_items_and_const_drops() {
        let fx = GuardFixture::new("unmono_trait_and_drop");
        let dep_src = r##"#![feature(const_trait_impl, const_destruct)]
use core::any::TypeId;

pub trait HasConst {
    const BAD_VAL: u32;
}
impl<T> HasConst for Option<T> {
    const BAD_VAL: u32 = if false {
        let _ = TypeId::of::<u8>();
        0
    } else {
        1
    };
}

pub const trait Tr {
    fn f() -> u32;
}
impl const Tr for u8 {
    #[track_caller]
    fn f() -> u32 {
        1
    }
}
impl<T> const Tr for Option<T> {
    #[track_caller]
    fn f() -> u32 {
        1
    }
}

pub const trait CleanTr {
    fn ok() -> u32;
}
impl const CleanTr for u8 {
    fn ok() -> u32 {
        42
    }
}

pub trait RtTr {
    fn g() -> u32;
}
impl RtTr for u8 {
    #[track_caller]
    fn g() -> u32 {
        1
    }
}

pub struct DepDrop;
impl const Drop for DepDrop {
    #[track_caller]
    fn drop(&mut self) {}
}

pub struct DepDropTid;
impl const Drop for DepDropTid {
    fn drop(&mut self) {
        if false {
            let _ = TypeId::of::<u8>();
        }
    }
}

pub struct CleanDrop;
impl const Drop for CleanDrop {
    fn drop(&mut self) {}
}

pub struct RuntimeTrackedDrop;
impl Drop for RuntimeTrackedDrop {
    #[track_caller]
    fn drop(&mut self) {}
}

pub struct Wrapper(DepDrop);
pub const fn make_wrapper() -> Wrapper {
    Wrapper(DepDrop)
}
"##;
        let dep = fx.build_dep("ctfe_dep", "rlib", dep_src, &[]);
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);

        // Concrete `const trait` call in an unmonomorphized generic `const {}`.
        let outcome = fx.capture(
            "trait_call_concrete",
            r##"#![feature(const_trait_impl)]
pub fn g<U>() -> u32 {
    const {
        let _: Option<U> = None;
        <u8 as ctfe_dep::Tr>::f()
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "trait_call_concrete",
            &outcome,
            &[(K::CtfeTrackCaller, "Tr>::f")],
        );
        assert_kinds(
            "trait_call_concrete",
            guard_report(&outcome),
            &[K::CtfeTrackCaller],
        );

        // Blanket `const trait` call in an uncalled generic `const fn`.
        let outcome = fx.capture(
            "trait_call_blanket",
            r##"#![feature(const_trait_impl)]
pub const fn foo<U>() -> u32 {
    if false {
        return <Option<U> as ctfe_dep::Tr>::f();
    }
    0
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "trait_call_blanket",
            &outcome,
            &[(K::CtfeTrackCaller, "Tr>::f")],
        );
        assert_kinds(
            "trait_call_blanket",
            guard_report(&outcome),
            &[K::CtfeTrackCaller],
        );

        // Blanket trait associated constant in an uncalled generic `const fn`.
        let outcome = fx.capture(
            "trait_const_blanket",
            r##"pub const fn foo<U>() -> u32 {
    if false {
        let _ = <Option<U> as ctfe_dep::HasConst>::BAD_VAL;
    }
    0
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "trait_const_blanket",
            &outcome,
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );
        assert_kinds(
            "trait_const_blanket",
            guard_report(&outcome),
            &[K::CtfeForbiddenIntrinsic],
        );

        // Concrete trait method coerced to a function pointer inside an
        // unmonomorphized generic `const {}`.
        let outcome = fx.capture(
            "trait_fn_ptr",
            r##"pub fn g<U>() -> fn() -> u32 {
    const {
        let _: Option<U> = None;
        <u8 as ctfe_dep::RtTr>::g as fn() -> u32
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "trait_fn_ptr",
            &outcome,
            &[
                (K::CtfeFnPtrTrackCaller, "RtTr>::g"),
                (K::CtfeTrackCaller, "RtTr>::g"),
            ],
        );
        assert_kinds(
            "trait_fn_ptr",
            guard_report(&outcome),
            &[K::CtfeTrackCaller, K::CtfeFnPtrTrackCaller],
        );

        // Direct `const Drop` (`#[track_caller]`) in unmonomorphized
        // `const {}`.
        let outcome = fx.capture(
            "drop_tc",
            r##"#![feature(const_trait_impl, const_destruct)]
pub fn g<U>() {
    const {
        let _: Option<U> = None;
        let _d = ctfe_dep::DepDrop;
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "drop_tc",
            &outcome,
            &[(K::CtfeTrackCaller, "DepDrop as")],
        );
        assert_kinds("drop_tc", guard_report(&outcome), &[K::CtfeTrackCaller]);

        // Direct `const Drop` with untaken `TypeId::of` in unmonomorphized
        // `const {}`.
        let outcome = fx.capture(
            "drop_tid",
            r##"#![feature(const_trait_impl, const_destruct)]
pub fn g<U>() {
    const {
        let _: Option<U> = None;
        let _d = ctfe_dep::DepDropTid;
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "drop_tid",
            &outcome,
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );
        assert_kinds(
            "drop_tid",
            guard_report(&outcome),
            &[K::CtfeForbiddenIntrinsic],
        );

        // Wrapped `const Drop` delegated via `core::mem::drop` and via
        // `core::ptr::drop_in_place`.
        let outcome = fx.capture(
            "drop_mem_drop",
            r##"#![feature(const_trait_impl, const_destruct)]
pub fn g<U>() {
    const {
        let _: Option<U> = None;
        core::mem::drop(ctfe_dep::make_wrapper());
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "drop_mem_drop",
            &outcome,
            &[(K::CtfeTrackCaller, "DepDrop as")],
        );

        let outcome = fx.capture(
            "drop_in_place",
            r##"#![feature(const_trait_impl, const_drop_in_place)]
pub const fn drop_ptr(p: *mut ctfe_dep::Wrapper) {
    unsafe {
        core::ptr::drop_in_place(p);
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "drop_in_place",
            &outcome,
            &[(K::CtfeTrackCaller, "DepDrop as")],
        );

        // Positive controls: a clean `const trait` + clean `const Drop`, and a
        // `const fn` taking the size of a type with an ordinary (non-`const`)
        // `#[track_caller]` `Drop`, must both publish cleanly.
        let outcome = fx.capture(
            "clean_controls",
            r##"#![feature(const_trait_impl, const_destruct)]
pub fn g<U>() -> u32 {
    const {
        let _: Option<U> = None;
        let _d = ctfe_dep::CleanDrop;
        <u8 as ctfe_dep::CleanTr>::ok()
    }
}
pub const fn rt_drop_size() -> usize {
    core::mem::size_of::<ctfe_dep::RuntimeTrackedDrop>()
}
"##,
            &externs,
        );
        assert_published(&fx, "clean_controls", &outcome);
    }

    #[test]
    fn guard_refuses_loaded_but_unexpanded_proc_macro_crates() {
        let fx = GuardFixture::new("loaded_proc_macros");
        let pm_with = fx.build_dep(
            "pm_with",
            "proc-macro",
            r##"extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro]
pub fn id(ts: TokenStream) -> TokenStream {
    ts
}
"##,
            &[],
        );
        let pm_empty = fx.build_dep("pm_empty", "proc-macro", "extern crate proc_macro;\n", &[]);

        // Merely importing a proc macro (without expanding it) causes `rustc`
        // to `dlopen` the shared library and must be refused.
        let outcome = fx.capture(
            "use_only",
            "#[allow(unused_imports)] use pm_with::id;\npub const X: u32 = 1;\n",
            &GuardFixture::extern_arg("pm_with", &pm_with),
        );
        assert_refused(
            &fx,
            "use_only",
            &outcome,
            &[(K::AmbientProcMacro, "pm_with")],
        );
        assert_kinds("use_only", guard_report(&outcome), &[K::AmbientProcMacro]);
        assert_eq!(guard_report(&outcome).proc_macros, ["pm_with"]);

        // An empty `proc-macro` crate loaded via `extern crate` also triggers
        // `dlopen` and must be refused even though it exports zero macros.
        let outcome = fx.capture(
            "empty_extern",
            "#[allow(unused_extern_crates)] extern crate pm_empty;\npub const X: u32 = 1;\n",
            &GuardFixture::extern_arg("pm_empty", &pm_empty),
        );
        assert_refused(
            &fx,
            "empty_extern",
            &outcome,
            &[(K::AmbientProcMacro, "pm_empty")],
        );
        assert_kinds(
            "empty_extern",
            guard_report(&outcome),
            &[K::AmbientProcMacro],
        );

        // Positive control: an unused `--extern pm_with=...` CLI flag that the
        // crate never references is never loaded by `rustc` and stays clean.
        let outcome = fx.capture(
            "unused_extern_flag",
            "pub const X: u32 = 1;\n",
            &GuardFixture::extern_arg("pm_with", &pm_with),
        );
        assert_published(&fx, "unused_extern_flag", &outcome);

        // Positive control: a regular `dylib` crate exporting declarative
        // `macro_rules!` loaded via `#[macro_use] #[no_link]` has
        // `CrateDepKind::MacrosOnly` and a dylib-only artifact, yet exposes
        // non-empty `module_children` and must NOT be mistaken for an empty
        // proc-macro crate.
        let reg_dylib = fx.build_dep(
            "reg_dylib",
            "dylib",
            "#[macro_export]\nmacro_rules! dylib_one { () => { 1u32 }; }\n",
            &[],
        );
        let outcome = fx.capture(
            "macro_use_no_link_dylib",
            "#[macro_use]\n#[no_link]\nextern crate reg_dylib;\npub const X: u32 = dylib_one!();\n",
            &GuardFixture::extern_arg("reg_dylib", &reg_dylib),
        );
        assert_published(&fx, "macro_use_no_link_dylib", &outcome);
    }

    #[test]
    fn guard_resolves_multi_hop_generic_ctfe_callees() {
        let fx = GuardFixture::new("multi_hop_generic_ctfe");
        let dep_src = r##"#![feature(const_trait_impl, const_destruct)]
use core::any::TypeId;

pub trait HasConst {
    const BAD_VAL: u32;
}
impl HasConst for u8 {
    const BAD_VAL: u32 = if false {
        let _ = TypeId::of::<u8>();
        0
    } else {
        1
    };
}
pub const fn get_c<T: HasConst>() -> u32 {
    T::BAD_VAL
}

pub const trait Tr {
    fn f() -> u32;
}
impl const Tr for u8 {
    #[track_caller]
    fn f() -> u32 {
        1
    }
}
pub const fn call_tr<T: [const] Tr>() -> u32 {
    T::f()
}

pub const trait CleanTr {
    fn ok() -> u32;
}
impl const CleanTr for u8 {
    fn ok() -> u32 {
        7
    }
}
pub const fn call_clean<T: [const] CleanTr>() -> u32 {
    T::ok()
}

pub trait RtTr {
    fn g() -> u32;
}
impl RtTr for u8 {
    #[track_caller]
    fn g() -> u32 {
        1
    }
}
pub const fn coerce_fn<T: RtTr>() -> fn() -> u32 {
    T::g as fn() -> u32
}
pub const fn prom_fn_ptr<T: RtTr>() -> &'static fn() -> u32 {
    &(T::g as fn() -> u32)
}

pub struct DepDrop;
impl const Drop for DepDrop {
    #[track_caller]
    fn drop(&mut self) {}
}
pub struct Wrapper(DepDrop);
pub const fn make_wrapper() -> Wrapper {
    Wrapper(DepDrop)
}
pub const fn drop_any<T: [const] core::marker::Destruct>(_x: T) {}
"##;
        let dep = fx.build_dep("ctfe_dep", "rlib", dep_src, &[]);
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);

        // Indirect trait fn-pointer coercion via a generic helper inside an
        // unmonomorphized `const {}`.
        let outcome = fx.capture(
            "indirect_coerce",
            r##"pub fn g<U>() -> fn() -> u32 {
    const {
        let _: Option<U> = None;
        ctfe_dep::coerce_fn::<u8>()
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "indirect_coerce",
            &outcome,
            &[
                (K::CtfeFnPtrTrackCaller, "RtTr>::g"),
                (K::CtfeTrackCaller, "RtTr>::g"),
            ],
        );

        // Indirect promoted fn-pointer coercion via a generic helper.
        let outcome = fx.capture(
            "indirect_promoted",
            r##"pub fn g<U>() -> &'static fn() -> u32 {
    const {
        let _: Option<U> = None;
        ctfe_dep::prom_fn_ptr::<u8>()
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "indirect_promoted",
            &outcome,
            &[
                (K::CtfeFnPtrTrackCaller, "RtTr>::g"),
                (K::CtfeTrackCaller, "RtTr>::g"),
            ],
        );

        // Indirect `const trait` call via both dependency helper and a 2-hop
        // local generic wrapper chain.
        let outcome = fx.capture(
            "indirect_trait_call",
            r##"#![feature(const_trait_impl)]
const fn hop2<T: [const] ctfe_dep::Tr>() -> u32 {
    T::f()
}
const fn hop1<T: [const] ctfe_dep::Tr>() -> u32 {
    hop2::<T>()
}
pub fn g<U>() -> u32 {
    const {
        let _: Option<U> = None;
        hop1::<u8>()
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "indirect_trait_call",
            &outcome,
            &[(K::CtfeTrackCaller, "Tr>::f")],
        );

        let outcome = fx.capture(
            "indirect_dep_trait_call",
            r##"#![feature(const_trait_impl)]
pub const fn unused<U>() -> u32 {
    if false {
        return ctfe_dep::call_tr::<u8>();
    }
    0
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "indirect_dep_trait_call",
            &outcome,
            &[(K::CtfeTrackCaller, "Tr>::f")],
        );

        // Indirect trait associated constant via a generic helper.
        let outcome = fx.capture(
            "indirect_assoc_const",
            r##"pub fn g<U>() -> u32 {
    const {
        let _: Option<U> = None;
        ctfe_dep::get_c::<u8>()
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "indirect_assoc_const",
            &outcome,
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );

        // Indirect `const Drop` via a generic drop helper.
        let outcome = fx.capture(
            "indirect_drop_any",
            r##"#![feature(const_trait_impl, const_destruct)]
pub fn g<U>() {
    const {
        let _: Option<U> = None;
        ctfe_dep::drop_any(ctfe_dep::make_wrapper());
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "indirect_drop_any",
            &outcome,
            &[(K::CtfeTrackCaller, "DepDrop as")],
        );

        // Positive control: a clean multi-hop generic `const trait` call
        // publishes cleanly.
        let outcome = fx.capture(
            "clean_multi_hop",
            r##"#![feature(const_trait_impl)]
pub fn g<U>() -> u32 {
    const {
        let _: Option<U> = None;
        ctfe_dep::call_clean::<u8>()
    }
}
"##,
            &externs,
        );
        assert_published(&fx, "clean_multi_hop", &outcome);

        // Polymorphic recursion has no last instantiation, so the walk
        // that carries generic arguments along stops at its bound. An
        // instantiation beyond the bound could select a trait
        // implementation that nobody looked at; the crate is therefore
        // reported as incompletely audited rather than published.
        let outcome = fx.capture(
            "poly_rec",
            r##"pub const fn poly_rec<T>(n: u32) -> u32 {
    if n == 0 {
        0
    } else {
        poly_rec::<(T, T)>(n - 1)
    }
}
pub fn g<U>() -> u32 {
    const {
        let _: Option<U> = None;
        poly_rec::<u8>(0)
    }
}
"##,
            &externs,
        );
        assert_refused(
            &fx,
            "poly_rec",
            &outcome,
            &[(K::GuardAuditIncomplete, "poly_rec")],
        );
        assert_kinds("poly_rec", guard_report(&outcome), &[K::GuardAuditIncomplete]);
    }

    #[test]
    fn guard_handles_argfiles_non_rs_roots_continuing_print_and_real_pipe_stdin() {
        if run_child_capture_if_requested() {
            return;
        }

        // Flag-table and filter invariants.
        assert!(!should_run_capture_for_args(&strings(&[
            "rustc",
            "--crate-name",
            "demo",
            "--remap-path-scope",
            "all",
        ])));
        assert!(!should_run_capture_for_args(&strings(&[
            "rustc",
            "-gV",
            "src/lib.rs",
        ])));
        assert!(!should_run_capture_for_args(&strings(&[
            "rustc",
            "--print=cfg",
            "src/lib.rs",
        ])));
        assert!(should_run_capture_for_args(&strings(&[
            "rustc",
            "--print=native-static-libs",
            "src/lib.rs",
        ])));
        assert!(should_run_capture_for_args(&strings(&[
            "rustc",
            "--print",
            "link-args",
            "src/lib.rs",
        ])));
        assert!(should_run_capture_for_args(&strings(&[
            "rustc",
            "--crate-name",
            "nonrs",
            "--crate-type=lib",
            "src/lib.txt",
        ])));
        assert_eq!(
            derive_unit_id(
                "demo",
                &strings(&["rustc", "--codegen", "metadata=deadbeef"])
            ),
            "demo-deadbeef"
        );
        assert_eq!(
            derive_unit_id("demo", &strings(&["rustc", "--codegen=metadata=cafebabe"])),
            "demo-cafebabe"
        );
        assert!(!should_run_capture_for_args(&strings(&[
            "rustc",
            "--crate-type=lib",
            "-go",
            "/tmp/out.rs",
        ])));
        assert_eq!(
            derive_unit_id("demo", &strings(&["rustc", "-gC", "metadata=abc123"])),
            "demo-abc123"
        );
        assert_eq!(
            derive_unit_id("demo", &strings(&["rustc", "-gCmetadata=def456"])),
            "demo-def456"
        );

        // `@args.rsp` response file with `line!()` must be refused and remove
        // any pre-existing stale manifest for that unit.
        let fx = GuardFixture::new("argfile_and_cli_surface");
        let out_dir = fx.root.join("out");
        let bad_rs = fx.write("bad/lib.rs", "pub const L: u32 = line!();\n");
        let stale_rsp = fx.manifest_path("rsp_bad");
        fx.write("capture/rsp_bad/UnitCaptureManifest.json", "{\"stale\":1}");
        let bad_rsp = fx.write(
            "bad.rsp",
            &format!(
                "--crate-name\nrsp_bad\n--crate-type=lib\n--edition=2021\n--out-dir\n{}\n{}\n",
                out_dir.display(),
                bad_rs.display()
            ),
        );
        let outcome = run_capture_with_config(
            &strings(&[
                "anneal-rustc-capture",
                "rustc",
                &format!("@{}", bad_rsp.display()),
            ]),
            Some(fx.capture_dir()),
            None,
            None,
            CtfeGuardConfig::strict(),
        );
        assert_refused(
            &fx,
            "rsp_bad",
            &outcome,
            &[(K::AmbientSourceLocationMacro, "line")],
        );
        assert!(!stale_rsp.exists());

        // Clean `@args.rsp` with `-C metadata=...` publishes under the derived
        // unit ID.
        let ok_rs = fx.write("ok/lib.rs", "pub const ONE: u32 = 1;\n");
        let ok_rsp = fx.write(
            "ok.rsp",
            &format!(
                "--crate-name\nrsp_ok\n--crate-type=lib\n-C\nmetadata=abc123\n--edition=2021\n\
                 --out-dir\n{}\n{}\n",
                out_dir.display(),
                ok_rs.display()
            ),
        );
        let outcome = run_capture_with_config(
            &strings(&[
                "anneal-rustc-capture",
                "rustc",
                &format!("@{}", ok_rsp.display()),
            ]),
            Some(fx.capture_dir()),
            None,
            None,
            CtfeGuardConfig::strict(),
        );
        assert_published(&fx, "rsp_ok-abc123", &outcome);

        // Single-level `@argfile` expansion: a literal `@nested.rs` line
        // inside an argfile (starting with `@`) must be passed to `rustc` as
        // a source path without re-expanding `@nested.rs` as a nested argfile,
        // and must still run under the capture guard.
        let at_dir = fx.root.join("at_dir");
        fx.write("at_dir/@nested.rs", "pub const L: u32 = line!();\n");
        let at_rsp = fx.write(
            "at_dir/at.rsp",
            &format!(
                "--crate-name\nrsp_nested_at\n--crate-type=lib\n--edition=2021\n--out-dir\n{}\n\
                 @nested.rs\n",
                out_dir.display()
            ),
        );
        let at_child = run_capture_in_child(
            "guard_handles_argfiles_non_rs_roots_continuing_print_and_real_pipe_stdin",
            &fx,
            &at_dir,
            &strings(&[
                "anneal-rustc-capture",
                "rustc",
                &format!("@{}", at_rsp.display()),
            ]),
        );
        assert!(at_child.started, "literal-@ argfile child did not start");
        assert!(
            at_child.status.success(),
            "literal-@ argfile child harness failed: {:?}",
            at_child.status
        );
        let (code, published, report_json) = at_child.outcome.expect("literal-@ argfile outcome");
        assert_ne!(code, rustc_driver::EXIT_SUCCESS);
        assert!(!published);
        assert!(
            report_json.contains("\"kind\": \"ambient_source_location_macro\""),
            "expected AmbientSourceLocationMacro for literal @nested.rs:\n{report_json}"
        );

        // Missing `@argfile` fails closed with no manifest.
        let outcome = run_capture_with_config(
            &strings(&[
                "anneal-rustc-capture",
                "rustc",
                &format!("@{}", fx.root.join("does_not_exist.rsp").display()),
            ]),
            Some(fx.capture_dir()),
            None,
            None,
            CtfeGuardConfig::strict(),
        );
        assert_ne!(outcome.exit_code, rustc_driver::EXIT_SUCCESS);
        assert!(!outcome.manifest_published);

        // Non-`.rs` crate root with `line!()` is refused and removes any stale
        // manifest; a clean non-`.rs` crate root publishes normally.
        let bad_txt = fx.write("nonrs_bad/lib.txt", "pub const L: u32 = line!();\n");
        let stale_txt = fx.manifest_path("nonrs_bad");
        fx.write(
            "capture/nonrs_bad/UnitCaptureManifest.json",
            "{\"stale\":1}",
        );
        let args = fx.capture_args("nonrs_bad", &bad_txt.to_string_lossy(), &[]);
        let outcome = run_capture_with_config(
            &args,
            Some(fx.capture_dir()),
            None,
            None,
            CtfeGuardConfig::strict(),
        );
        assert_refused(
            &fx,
            "nonrs_bad",
            &outcome,
            &[(K::AmbientSourceLocationMacro, "line")],
        );
        assert!(!stale_txt.exists());

        let ok_txt = fx.write("nonrs_ok/lib.txt", "pub const ONE: u32 = 1;\n");
        let args = fx.capture_args("nonrs_ok", &ok_txt.to_string_lossy(), &[]);
        let outcome = run_capture_with_config(
            &args,
            Some(fx.capture_dir()),
            None,
            None,
            CtfeGuardConfig::strict(),
        );
        assert_published(&fx, "nonrs_ok", &outcome);

        // Short-option cluster `-gC metadata=...` sets the derived unit ID.
        let cluster_rs = fx.write("cluster/lib.rs", "pub const ONE: u32 = 1;\n");
        let args = fx.capture_args(
            "short_cluster",
            &cluster_rs.to_string_lossy(),
            &strings(&["-gC", "metadata=77aa"]),
        );
        let outcome = run_capture_with_config(
            &args,
            Some(fx.capture_dir()),
            None,
            None,
            CtfeGuardConfig::strict(),
        );
        assert_published(&fx, "short_cluster-77aa", &outcome);

        // `--print=native-static-libs` continues full compilation in `rustc`
        // and must therefore still run under the guard.
        let print_rs = fx.write("print_cont/lib.rs", "pub const L: u32 = line!();\n");
        let stale_print = fx.manifest_path("print_cont");
        fx.write(
            "capture/print_cont/UnitCaptureManifest.json",
            "{\"stale\":1}",
        );
        let args = fx.capture_args(
            "print_cont",
            &print_rs.to_string_lossy(),
            &strings(&["--print=native-static-libs"]),
        );
        let outcome = run_capture_with_config(
            &args,
            Some(fx.capture_dir()),
            None,
            None,
            CtfeGuardConfig::strict(),
        );
        assert_refused(
            &fx,
            "print_cont",
            &outcome,
            &[(K::AmbientSourceLocationMacro, "line")],
        );
        assert!(!stale_print.exists());

        // Real piped CLI stdin (`-`) in a child process must be refused with
        // `AmbientFsCrateRootUnresolvable` and remove any stale manifest.
        let stale_stdin = fx.manifest_path("piped_stdin");
        fx.write(
            "capture/piped_stdin/UnitCaptureManifest.json",
            "{\"stale\":1}",
        );
        let stdin_args = fx.capture_args("piped_stdin", "-", &[]);
        let child = run_capture_in_child_with_stdin(
            "guard_handles_argfiles_non_rs_roots_continuing_print_and_real_pipe_stdin",
            &fx,
            &fx.root,
            &stdin_args,
            Some("pub const ONE: u32 = 1;\n"),
        );
        assert!(child.started, "piped stdin child did not start");
        assert!(
            child.status.success(),
            "piped stdin child test harness failed: {:?}",
            child.status
        );
        let (code, published, report_json) = child.outcome.expect("piped stdin child outcome");
        assert_ne!(code, rustc_driver::EXIT_SUCCESS);
        assert!(!published);
        assert!(!stale_stdin.exists());
        assert!(
            report_json.contains("\"kind\": \"ambient_fs_crate_root_unresolvable\""),
            "expected AmbientFsCrateRootUnresolvable in piped stdin report:\n{report_json}"
        );
    }

    #[test]
    fn guard_reports_generic_chains_longer_than_it_follows() {
        // A dependency's trait implementation uses a type identifier. An
        // uncalled `const fn` reaches it through a chain of generic
        // functions. Nothing evaluates the chain, so only the pass that
        // carries generic arguments from caller to callee can find the
        // implementation, and that pass follows a bounded number of hops.
        let fx = GuardFixture::new("generic_hops");
        let dep = fx.build_dep(
            "ctfe_dep",
            "rlib",
            r##"#![feature(const_trait_impl)]
use core::any::TypeId;
pub const trait Tr {
    fn f() -> u32;
}
impl const Tr for u8 {
    fn f() -> u32 {
        let _ = TypeId::of::<u8>();
        1
    }
}
"##,
            &[],
        );
        let externs = GuardFixture::extern_arg("ctfe_dep", &dep);
        let chain = |hops: usize| {
            let mut source =
                String::from("#![feature(const_trait_impl)]\nuse ctfe_dep::Tr;\n");
            source.push_str(&format!(
                "pub const fn h{hops}<T: [const] Tr>() -> u32 {{\n    T::f()\n}}\n"
            ));
            for i in (0..hops).rev() {
                source.push_str(&format!(
                    "pub const fn h{i}<T: [const] Tr>() -> u32 {{\n    h{}::<T>()\n}}\n",
                    i + 1
                ));
            }
            source.push_str("pub const fn entry() -> u32 {\n    h0::<u8>()\n}\n");
            source
        };

        // Within the bound, the implementation is found.
        let outcome = fx.capture("hops_3", &chain(3), &externs);
        assert_refused(
            &fx,
            "hops_3",
            &outcome,
            &[(K::CtfeForbiddenIntrinsic, "type_id")],
        );

        // Beyond it the pass gives up, and it has to say so. Stopping in
        // silence published this crate, whose last callee nobody checked.
        let outcome = fx.capture("hops_20", &chain(20), &externs);
        assert_refused(
            &fx,
            "hops_20",
            &outcome,
            &[(K::GuardAuditIncomplete, "entry")],
        );
    }
}
