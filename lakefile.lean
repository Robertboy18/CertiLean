import Lake

/-! # Library, examples, regression tests and the certification command -/

open Lake DSL

package certiLean where
  version := v!"0.1.0"
  enableArtifactCache := true
  restoreAllArtifacts := true

/-- The library: every module under `CertiLean/`, checked by `lake build`. -/
@[default_target]
lean_lib CertiLean where
  globs := #[.andSubmodules `CertiLean]

/-- The examples: theorems about single functions, which use the library and which it does not use. -/
@[default_target]
lean_lib CertiLeanExamples where
  globs := #[.andSubmodules `CertiLeanExamples]

/-- Regression tests, elaborated by `lake test` (or `lake build CertiLeanTest`). -/
@[test_driver]
lean_lib CertiLeanTest where
  srcDir := "tests"
  globs := #[.submodules `CertiLeanTest]

/--
The importable modules of `lake exe certify`, including its root for the report tests:
the elaboration context, the blockers of
`--blockers`, the claims of certified functions as the report states them, what they assume about
the runs of closures, the header and extern checks, the trust policy of the report and the compilation by
Lean's compiler of certify's binary.
-/
lean_lib CertiLeanCertify where
  globs := #[.one `CertiLeanCertify.Allowance, .one `CertiLeanCertify.Blockers,
    .one `CertiLeanCertify.Builtin,
    .andSubmodules `CertiLeanCertify.Claim, .one `CertiLeanCertify.ClosureRuns,
    .one `CertiLeanCertify.ClosureSection,
    .one `CertiLeanCertify.Context, .one `CertiLeanCertify.Extern,
    .one `CertiLeanCertify.CompilerData, .one `CertiLeanCertify.Controlled,
    .one `CertiLeanCertify.Generate, .one `CertiLeanCertify.LinkedPass,
    .one `CertiLeanCertify.Preparation, .one `CertiLeanCertify.Main, .one `CertiLeanCertify.Report,
    .one `CertiLeanCertify.PublicationRetries, .one `CertiLeanCertify.Replay,
    .one `CertiLeanCertify.Residual,
    .one `CertiLeanCertify.Returns, .one `CertiLeanCertify.Selection,
    .one `CertiLeanCertify.Statement, .one `CertiLeanCertify.TableClaim, .one `CertiLeanCertify.Takes,
    .one `CertiLeanCertify.Template, .one `CertiLeanCertify.Trees, .one `CertiLeanCertify.TrustPolicy,
    .one `CertiLeanCertify.TrustedBase, .one `CertiLeanCertify.Work]

/--
`lake exe certify [--json] [--strict] [--allow-axiom <name>]... <Module>`: elaborate
`<Module>` and report, for each of its functions, the kernel-checked theorem that certifies its
C code or the reason it is not certified, with the trusted base and its trust policy.
-/
lean_exe certify where
  root := `Certify
  supportInterpreter := true
