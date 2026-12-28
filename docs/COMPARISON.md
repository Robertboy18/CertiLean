# How CertiLean compares

**CertiRocq proves a theorem about its compiler.** For programs that meet the theorem’s
conditions, a successful compilation preserves the specified behavior. The same theorem
applies when you give the compiler a new program.

**CertiLean verifies what Lean’s existing compiler produced.** Each compilation gets its
own proof when the checks succeed. One proof can cover every input to a function.
For example, our [bubble sort proof](../CertiLeanExamples/BubbleSort/Correctness.lean)
covers lists of any length. A different sorting function needs its own certificate.

The [coverage table](COVERAGE.md) counts functions whose generated C matches optimized
Lean under the stated conditions. It tracks proofs back to the original Lean definition
separately. Neither count measures assembly coverage.

## Rocq and Lean

![The Rocq and Lean compilation pipelines side by side](figures/rocq-vs-lean.png)

*Figure 1. The Rocq and Lean compilation pipelines. Solid green steps are proved correct once, for every input. The
dashed arrows are CertiLean's checks, made for each function Lean's compiler produces.*

[MetaRocq](https://github.com/MetaRocq/metarocq) formalizes Rocq’s type theory and
verifies type checking and erasure to an untyped language, λ□.
[CertiRocq](https://github.com/CertiRocq/certirocq) compiles λ□ to Clight and
WebAssembly. CompCert takes Clight to assembly.

[Lean4Lean](https://github.com/digama0/lean4lean) checks Lean’s kernel in Lean.
The compiler lowers expressions to LCNF, optimizes them and adds boxing and reference
counts. EmitC prints C from the final, impure LCNF. CertiLean checks that the C
matches that representation. For some functions it also proves that the C computes
the Lean definition.

For supported closed runs, [CompCert4Lean](https://arxiv.org/abs/2611.21084) by
Cong Wang, Zhiyang Chen, Fan Long and Martin Rinard takes the result to an x86-64
assembly model. Each [assembly witness](../README.md#lean-source--assembly) needs
the entry, translation and compilation checks.

[Meta’s Lean CompCert](https://github.com/facebookresearch/lean-compcert) is
an optional route. The [MetaAsm theorem](../packages/MetaAsm/CertiLeanMeta/Decision.lean)
requires a proof that the C entry agrees with the CertiLean call and a checked
compilation of that entry. The worked examples use CompCert4Lean.

## LeanExe

![LeanExe and CertiLean side by side](figures/leanexe-vs-certilean.png)

*Figure 2. LeanExe and CertiLean side by side. LeanExe proves its own compiler correct once, for every program in its
dialect; CertiLean leaves Lean's compiler alone and checks each function it produces.*

[LeanExe](https://github.com/exaspec/leanexe) is a lot closer to CertiRocq. It's a verified compiler for a
first-order subset of Lean. `verified_compile` reflects a Lean definition into a typed source language, and one
universal theorem says that the WebAssembly module the compiler produces computes the definition, for every program
it accepts. From that module they go to C (proved in their own Lean copy of CompCert's Clight, and then CompCert in
Rocq takes it to assembly), and straight to AArch64 and Cortex-M7 machine code with proofs in Lean machine models, so
that path has no C compiler at all. GPU kernels come from a separate kernel language. They also have quite a few
demos, e.g. GPT-2 inference, SHA-256 and Euler solvers.

LeanExe has its own compiler and runtime. CertiLean checks the C that Lean’s compiler emits
one function at a time. A proof about the Clight program leaves a separate question open.
Did the native binary we ran execute those steps?

The Clight semantics also differ. LeanExe uses big steps for the forms its translator
emits. Lean’s C uses `goto` for join points and `switch` for constructor tags. CertiLean
models both in its small-step semantics.
