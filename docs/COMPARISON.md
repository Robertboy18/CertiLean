# How CertiLean compares

There are two classic ways to trust compiled code. One is a *verified compiler*: you write a compiler and prove once
that it's correct for every program it accepts. CompCert does this for C, CertiRocq does it for Rocq's own functions,
and LeanExe does it for a first-order subset of Lean. The other is a *verified checker*: you keep the compiler you
have, and every time it produces code, a checker that is proved correct once accepts or rejects it. That's what
CertiLean does for Lean's own compiler. It only covers what the checker accepts, but it's about the code Lean really
runs.

## Rocq and Lean

![The Rocq and Lean compilation pipelines side by side](figures/rocq-vs-lean.png)

*Figure 1. The Rocq and Lean compilation pipelines. Solid green steps are proved correct once, for every input. The
dashed arrows are CertiLean's checks, made for each function Lean's compiler produces.*

On the Rocq side, [MetaRocq](https://github.com/MetaRocq/metarocq) formalizes Rocq's type theory, with a verified
type checker and a verified erasure to an untyped language, λ□. [CertiRocq](https://github.com/CertiRocq/certirocq)
compiles λ□ to Clight and to WebAssembly, and CompCert takes the Clight down to assembly. What most people actually
run is still the OCaml from Rocq's built-in extraction, which isn't verified.

On the Lean side, [Lean4Lean](https://github.com/digama0/lean4lean) checks Lean's kernel in Lean. Nothing comparable
exists yet for the compiler. Lean elaborates a definition into an `Expr`, the compiler lowers that into LCNF and runs
its optimizations there, the last stage (impure LCNF) adds boxing and reference counts, and EmitC prints C straight
from that. Then clang or gcc does the rest. CertiLean leaves all of this alone and proves, for each function, that the
C (as Clight) matches the impure LCNF, and for some functions also that the impure LCNF computes the definition. From
Clight down, [CompCert4Lean](https://arxiv.org/abs/2611.21084) (CompCert ported to Lean by Cong Wang, Zhiyang Chen,
Fan Long and Martin Rinard) takes it to x86-64 assembly inside Lean, and CompCert itself in Rocq is the other route.
The [README](../README.md#two-ways-down-to-assembly) says how far each route gets.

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

So the two answer different questions. LeanExe never runs Lean's compiler: it has its own compiler and its own
runtime, and programs are written in its dialect. CertiLean keeps Lean's compiler and Lean's runtime (boxed objects,
reference counts) and checks what the compiler actually emits, so it's about the code that `lake build` and
`native_decide` run, but only one function at a time and only what our checker accepts.

One fun detail: both projects have a Lean copy of CompCert's Clight, but theirs only has the big-step semantics of
what their translator prints, without `goto` or `switch`. Lean's C uses `goto` for every join point and `switch` on
constructor tags, so we couldn't just reuse it.

If there's other work we should be comparing against, please let me know :)
