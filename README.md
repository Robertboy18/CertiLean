# CertiLean

A theorem about a Lean definition says nothing about the program that runs unless the compiler is right, since what
actually runs is the C that Lean's compiler produces. [Lean4Lean](https://github.com/digama0/lean4lean) is doing the
kernel side of trust: is the proof really a proof? I think the compiler side matters just as much: is the program
really the definition?

CertiLean proves in Lean, one function at a time, that the C code Lean's compiler emits for a function does what the
compiler's own intermediate code for it does, and for some functions that it computes the Lean definition itself.
With CompCert4Lean, it takes these results down to x86-64 assembly, inside Lean.

<p align="center">
  <img src="https://robertboy18.github.io/CertiLean/assets/figures/pipeline.svg" alt="Lean's compiler stages, from a Lean definition through impure LCNF and the emitted C to Clight and x86-64 assembly, with CertiLean's results around them" width="900">
</p>

Along the middle are the stages of Lean's own compiler, which isn't verified. Around them are CertiLean's results:
the C, read as CompCert's Clight, matches the impure LCNF (level 1) and, for some functions, computes the Lean
definition (level 3), and CompCert4Lean's correctness theorem carries that to the assembly CompCert produces.

- **The library:** `import CertiLean`. The library uses Lean 4.37.0 and nothing else (no Mathlib).
- **The assembly package:** `Asm/`, `import CertiLeanAsm`, built on its own against CompCert4Lean.
- **The site:** [robertboy18.github.io/CertiLean](https://robertboy18.github.io/CertiLean/), with a progress page for
  every function of Init and Std.

## How it works

Lean's compiler turns a definition into impure LCNF (its last intermediate form) and then prints C. For a declaration
`f`, `certilean f`

- records that impure LCNF and prints its C with an emitter the kernel can evaluate,
- checks that this text is exactly what Lean's own emitter prints,
- lowers it to a Clight program (a Lean transcription of CompCert 3.18's Clight semantics),
- then either adds theorems about that program under `f.certified` or fails with the reason.

`lake exe certify <Module>` does this for every function of a module and prints one verdict per function.

## A small example

Here's one from our test suite (`tests/CertiLeanTest/Certify/Calls.lean`):

```lean
/-- `x + 1`, a call of `lean_uint32_add`, whose body the C file takes from `lean.h`. -/
def addOne (x : UInt32) : UInt32 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOne
```

Among the theorems `certilean` adds is `addOne.certified.total`, which the test file states as

```lean
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addOne.certified.program runtime addOne.certified.function)
      (clightCallInputs addOne.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs addOne.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => addOne a) :=
  addOne.certified.total runtime
```

i.e., every run of the call terminates, and its result is the word of `addOne a`. Nothing particularly exciting about
`x + 1`, of course. The nice part is that we're proving this about the C text Lean really emits, and for every runtime
interface, so it doesn't depend on what the external C functions do.

## Three claim levels

Every result is at one of three levels, and we count them separately (`CertiLean/Source/Claim.lean`):

1. **Operational refinement** (`f.certified.refines`). Every execution of the stored impure LCNF body is matched by
   Clight steps of the emitted function, ending in a related state. It doesn't mention the Lean definition.
2. **Partial correctness against a specification** (`Source.Claim.PartialCorrect`). Every run that ends gives a value
   that meets the specification. We prove it only at the source model.
3. **Total correctness against the Lean definition** (`f.certified.total`). Every run from a represented input
   terminates, and its result represents `f a`. certify states it mostly for functions whose parameters and result
   are scalars (`Bool`, `UInt8` to `USize`, `Char`, enumerations and one-field structures of these).

## How far does it get on Init and Std?

On Lean 4.35.0's Init and Std, about 16,000 functions:

- **Level 1:** about 1,650 functions.
- **Level 1 under a premise** about the entry state (e.g., that every once cell is already filled): about 2,900 more.
- **Level 3:** about 560, about 260 of them `@[extern]` functions whose `lean.h` body is proved to compute the Lean
  definition.
- **Not certified:** every one of the rest gets a reason in its report.

So, about a tenth of the functions at level 1 with no premise. Much work remains here, and the
[progress page](https://robertboy18.github.io/CertiLean/progress.html) shows what's left, module by module. If certify
breaks on a module of yours, please send it over :)

## Down to assembly

Cong Wang, Zhiyang Chen, Fan Long and Martin Rinard recently ported CompCert to Lean
([CompCert4Lean](https://arxiv.org/abs/2611.21084)). Very cool work, and I think it's the missing half of this
project: with it, the whole chain from a Lean definition to assembly becomes one Lean theorem, checked by one kernel.
The assembly package ([Asm/README.md](Asm/README.md)) does that:

- **`CertiLean.computes`**, stated at the Lean definition: for a function `f` that certify proves at level 3, with an
  integer result of at most 32 bits, and an argument `a`, if a few Boolean checks pass (the kernel evaluates them),
  the x86-64 assembly CompCert4Lean compiles from the call has exactly one behaviour: it terminates with the value of
  `f a`.
- **`CertiLean.computesEvery`** gives the same at every argument, and **`CertiLean.headline`** is the form at the
  entry check.
- **From the C text itself:** CertiLean's front end reads the C that Lean prints into CompCert C syntax, so the same
  theorems hold for that program compiled by CompCert's whole C compiler (`transf_c_program`).
- **The middle step**, that our Clight semantics and CompCert4Lean's agree on every checked program, is proved
  (`CertiLean.Lockstep.clightAgrees`).
- **Where it holds:** at 32 worked examples, at 247 functions and constants of Init and Std (all with scalar
  arguments or none), and at 80 functions sampled at random from our random test programs. At Lean 4.37,
  `markerOfExtendedDayPeriod` is out of that set for now: its `.night` path calls `lean_obj_once_cold`, which the
  package doesn't model yet.
- **Not covered yet:** object arguments and other object results, programs that call external functions (`malloc`
  included), and 64-bit results. [docs/ROADMAP.md](docs/ROADMAP.md) has what's next.

Below Clight we take CompCert's semantics of x86-64 assembly as what the program means. Neither covers the printing of
the assembly, the assembler or the linker, which CompCert doesn't verify either.

## What is trusted

The theorems are checked by Lean's kernel, and `audit/Axioms.lean` checks that they use only `propext`,
`Classical.choice` and `Quot.sound`. No proof checks these:

- our semantics of impure LCNF and of Lean's runtime;
- the hand transcription of CompCert 3.18 in `CertiLean/CompCert/V318`;
- our lowering of the C text to Clight, which stands in for CompCert's front end;
- Lean's compiler and emitter as they run;
- the contracts we assume of the external C functions.

[docs/TRUST.md](docs/TRUST.md) has the full list, with the reason for each item.

## How it compares

[docs/COMPARISON.md](docs/COMPARISON.md) puts CertiLean next to MetaRocq and CertiRocq on the Rocq side, and next to
[LeanExe](https://github.com/exaspec/leanexe), a verified compiler for a first-order subset of Lean, with a diagram of
each pipeline. Those are verified compilers, proved once for every program they accept. CertiLean is a verified
checker for the code Lean's own compiler emits.

## Building and checking

The toolchain is the one in `lean-toolchain` (Lean 4.37.0), which elan picks up.

```bash
lake build                       # the library
lake test                        # the regression tests (CertiLeanTest)
lake env lean audit/Axioms.lean  # the axiom audit: only propext, Classical.choice and Quot.sound
lake exe certify <Module>        # a verdict and the theorems for each function of <Module>
```

- `lake exe certify --json <Module>` prints the report as JSON.
- With `--strict` it exits with 1 when a function isn't certified or the trust policy names anything beyond the three
  axioms.
- `lake build` builds only the library, and the repository requires no other package. The assembly package builds on
  its own, against this library and a copy of CompCert4Lean ([Asm/README.md](Asm/README.md)).

Neither CompCert nor CompCert4Lean is part of this repository. To build the assembly package, get CompCert4Lean from
[its authors](https://github.com/fanlong/compcert4lean), and [Asm/PORTING.md](Asm/PORTING.md) says what to change for
Lean 4.37.

## Contributing

- [docs/ROADMAP.md](docs/ROADMAP.md): the open work in four tracks, most items with a check that says it's done, and a
  few good first tasks.
- [CONTRIBUTING.md](CONTRIBUTING.md): the rules.
- [AGENTS.md](AGENTS.md): the same rules for coding agents, which are very welcome here (with a skill for them in
  `.claude/skills/certilean`).

## AI usage

CertiLean was built with heavy use of LLM coding agents, directed by me. Every proof of the library and of the
assembly package is checked by Lean's kernel, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. A
few tests declare axioms or skip the kernel's check on purpose, to test that certify catches them. What the kernel
doesn't check is listed in [docs/TRUST.md](docs/TRUST.md).

## License

- **The library and the assembly package:** Apache-2.0 (`LICENSE`, `Asm/LICENSE`), copyright Robert Joseph George.
- **`CertiLean/CompCert/V318`:** the twelve files that transcribe CompCert's dual-licensed definitions are
  LGPL-3.0-or-later.
- **Two files of the assembly package** adapt CompCert4Lean code that is under CompCert's INRIA Non-Commercial License
  Agreement, so they are under that agreement too (`LICENSES/LicenseRef-INRIA-NC-CompCert.txt`, educational, research
  or evaluation use only):
  - `Asm/CertiLeanAsm/ClightAsm.lean`, a proof of `Driver/Compiler.lean`;
  - `Asm/CertiLeanAsm/Entry/Switch.lean`, the switch compilation of `Prototype/RuntimeHelpers.lean`.
- **CompCert4Lean** isn't part of this repository. Its LICENSE puts its authors' own work under MIT and keeps
  CompCert's non-commercial terms for its compiler passes (`Backend`, `Cfrontend`, `Driver`, `X86`, apart from the
  modules CompCert dual-licenses), `Allocator/` and the CompCert-derived parts of `Prototype/`. So building the
  assembly package is for educational, research or evaluation use only.
- **`NOTICE`** lists the files under each license and credits CompCert, CompCert4Lean and Lean, and `LICENSES/` has
  the texts.

This repository comes with no warranty, and I take no responsibility for how it's used. I'm just trying to verify the
compiler :)
