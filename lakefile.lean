import Lake

open Lake DSL

package leanCodegen where
  version := v!"0.1.0"

/-- The library: every module under `LeanCodegen/`, checked by `lake build`. -/
@[default_target]
lean_lib LeanCodegen where
  globs := #[.andSubmodules `LeanCodegen]

/-- Regression tests, elaborated by `lake test` (or `lake build LeanCodegenTest`). -/
@[test_driver]
lean_lib LeanCodegenTest where
  srcDir := "tests"
  globs := #[.submodules `LeanCodegenTest]

/--
The modules of `lake exe certify` besides its root: the exporter of `--compcert`, the blockers
of `--blockers`, the bridge of `--bridge` and the theorem it applies, the certificate data of
`--emit-certificate`, the trust policy of the report and the compilation by Lean's compiler of
certify's binary.
-/
lean_lib LeanCodegenCertify where
  globs := #[.one `LeanCodegenCertify.Blockers, .one `LeanCodegenCertify.Builtin,
    .one `LeanCodegenCertify.Bridge, .one `LeanCodegenCertify.Certificate,
    .one `LeanCodegenCertify.CompCert,
    .one `LeanCodegenCertify.EntryRuns, .one `LeanCodegenCertify.Literals,
    .one `LeanCodegenCertify.CompilerData, .one `LeanCodegenCertify.Controlled,
    .one `LeanCodegenCertify.Residual, .one `LeanCodegenCertify.TrustPolicy]

/--
`lake exe certify [--json] [--strict] [--allow-axiom <name>]... <Module>`: elaborate
`<Module>` and report, for each of its functions, the kernel-checked theorem that certifies its
C code or the reason it is not certified, with the trusted base and its trust policy.
-/
lean_exe certify where
  root := `LeanCodegenCertify.Main
  supportInterpreter := true
