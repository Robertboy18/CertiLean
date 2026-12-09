# CertiLean

A theorem about a Lean definition says nothing about the program that runs unless the compiler is right, since what
actually runs is the C that Lean's compiler produces. [Lean4Lean](https://github.com/digama0/lean4lean) is doing the
kernel side of trust: is the proof really a proof? I think the compiler side matters just as much: is the program
really the definition? CertiLean proves in Lean, one function at a time, that the C code Lean's compiler emits for a
function does what the compiler's own intermediate code for it does, in a Lean transcription of CompCert 3.18's Clight
semantics. For some scalar functions it also proves that the C computes the function itself. Below Clight,
CompCert4Lean's correctness theorem takes these results down to x86-64 assembly inside Lean: for a certified function
with a result of at most 32 bits, one Lean theorem says that the assembly CompCert produces returns the value of the
Lean definition.

The Lean library itself is still called `LeanCodegen` (`import LeanCodegen`); the name will follow the project in a later release.

Lean's compiler turns a definition into impure LCNF (its last intermediate form) and then prints C. For a declaration
`f`, `certify_codegen f` records that impure LCNF and prints its C with an emitter the kernel can evaluate. It checks
that this text is exactly what Lean's own emitter prints, and lowers it to a Clight program. Then it either adds
theorems about that program under `f.codegen` or fails with the reason. `lake exe certify <Module>` does this for every
function of a module and prints one verdict per function. The library uses Lean 4.35.0 and nothing else (no Mathlib).

## A small example

Here's one from our test suite (`tests/LeanCodegenTest/Codegen/Calls.lean`):

```lean
/-- `x + 1`, a call of `lean_uint32_add`, whose body the C file takes from `lean.h`. -/
def addOne (x : UInt32) : UInt32 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addOne
```

The C that Lean emits for `addOne` calls `lean_uint32_add`, and our Clight program takes that function's body from
`lean.h`. Among the theorems `certify_codegen` adds is `addOne.codegen.computes`. For every runtime interface `runtime`
and every `a : UInt32` it states (`Tactic.Codegen.Calls.computesType` builds the statement)

```lean
Computes addOne.codegen.program runtime addOne.codegen.function
  (List.map scalarValue [.uint32 a]) (scalarValue (.uint32 (addOne a)))
```

Here `addOne.codegen.function` is the Clight function and `addOne.codegen.program` the Clight program around it.
`Computes` (`Runtime.Header.Inline.Computes`) says that from every memory, some finite run of the call on the word of
`a` returns the word of `addOne a`, in a memory that keeps every block that was there. That's an existential
statement. It says nothing about other runs. The stronger theorem is `addOne.codegen.total`, which the test file
states as

```lean
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addOne.codegen.program runtime addOne.codegen.function)
      (clightCallInputs addOne.codegen.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs addOne.codegen.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => addOne a) :=
  addOne.codegen.total runtime
```

i.e., every run of the call terminates, and its result is the word of `addOne a`. Nothing particularly exciting about
`x + 1`, of course. The nice part is that we're proving this about the C text Lean really emits, and for every runtime
interface, so it doesn't depend on what the external C functions do.

## Three claim levels

So what exactly do we prove about a function? Every result is at one of three levels, and we count them separately
(`LeanCodegen/Source/Claim.lean`):

1. **Operational refinement** (`EndToEnd.Refines`, the theorem `f.codegen.refines`). Every execution of the stored
   impure LCNF body is matched by Clight steps of the emitted function, ending in a related state. It doesn't mention
   the Lean definition, and it says nothing on inputs where the body has no execution.
2. **Partial correctness against a specification** (`Source.Claim.PartialCorrect`). Every run that ends gives a value
   that meets the specification. It says nothing about runs that don't end. certify states nothing at this level, and
   we prove it only at the source model.
3. **Total correctness against the Lean definition** (`Source.Claim.TotalCorrect`, the theorem `f.codegen.total`).
   Every run from a represented input terminates, and its result represents `f a`.

Level (3) implies level (2). certify states level (3) mostly for functions whose parameters and result are scalars
(`Bool`, `UInt8` to `USize`, `Char`, enumerations and one-field structures of these). Each report names the runtime
scope of its theorems.

## How far does it get on Init and Std?

We ran `lake exe certify` on every module of Lean 4.35.0's Init and Std, about 16,000 functions. About 1,600 of them
are certified at level (1). About 1,750 more are at level (1) under a premise about the entry state (e.g., that every
object's reference count is in the `m_rc` word of its block, or that every once cell is already filled). About 510 are
at level (3), about 260 of them `@[extern]` functions whose `lean.h` body is proved to compute the Lean definition. So, a bit under a tenth of the functions at level (1) with no premise. Much work remains here. Every
function that isn't certified gets a reason in its report, and if certify breaks on a module of yours, please send it
over :)

## What is proved, and what is trusted

The library's theorems are checked by Lean's kernel, and `audit/Axioms.lean` checks that they use only `propext`,
`Classical.choice` and `Quot.sound`. They stop at our Clight model. They rest on a few things no proof checks: our
semantics of impure LCNF and of Lean's runtime, and the hand transcription of CompCert 3.18 in
`LeanCodegen/CompCert/V318`. Also our lowering of the C text to Clight, which stands in for CompCert's front end,
Lean's compiler and emitter as they run, and the contracts we assume of the external C functions.
[docs/TRUST.md](docs/TRUST.md) has the full list, with the reason for each item.

## Down to assembly

CompCert proves that its compiler preserves the behaviour of a Clight program all the way down to x86-64 assembly, so
the natural thing is to compose that theorem with ours, and we do it inside Lean.

Cong Wang, Zhiyang Chen, Fan Long and Martin Rinard recently ported CompCert to Lean
([CompCert4Lean](https://arxiv.org/abs/2611.21084)). Very cool work, and I think it's the missing half of this
project: with it, the whole chain from a Lean definition to assembly can become one Lean theorem, checked by one
kernel. That's what the CertiLean package ([CertiLean/README.md](CertiLean/README.md)) does.

`CertiLean.computes` is stated at the Lean definition. Take a function `f` that certify proves at level (3), with an
integer result of at most 32 bits, and an argument `a`. If a few Boolean checks pass (the kernel evaluates them), the
Clight program of the call translates to CompCert4Lean's Clight, and CompCert4Lean compiles it to some x86-64 assembly, then that assembly has exactly one behaviour: it
terminates with the value of `f a`. `CertiLean.computesEvery` gives the same at every argument from the checks at one,
and `CertiLean.headline` is the form at the entry check. The compile equation is a premise, as in CompCert's own theorem,
and at each instance the kernel proves it by running CompCert4Lean's compiler. The package's build checks that these
theorems use only the three standard axioms.

The C text itself can be the starting point too. CertiLean's front end reads the C that Lean prints into CompCert
C syntax, and at every instance the kernel checks that CompCert4Lean's verified `SimplExpr` turns it into a program
that compiles as ours does. So `computes` and `headline` also hold for the C program compiled by CompCert's whole C
compiler (`transf_c_program`), and what's trusted there is the reader and the elaboration, as CompCert's own parser
and elaborator are, in place of our own lowering for the functions Lean prints. In the forms of `FrontEnd.Emitted`
the text is the one Lean's emitter prints for the function, the `lean.h` functions it calls are read from a verbatim
excerpt of `lean.h` where the excerpt has them (27 functions so far), and a check that the kernel evaluates says that
the reading defines exactly the functions of the printed unit and that every other function of the compiled program
is one the text doesn't define.
They hold at 394 programs: 17 of the 18 headline instances, `Computes.identity`, and the 376 corpus instances.

The step in the middle was the hard part: our Clight semantics and CompCert4Lean's have to agree on the programs we
check (H1, `ClightAgrees`). That's now proved for every checked program (`CertiLean.Lockstep.clightAgrees`): machine
words and every integer operation, casts and all the operators, the 25 floating-point operations at every bit
pattern, the composite environment, memory, expressions, statements, calls and the step simulation.

And, well: `computes` holds at 32 worked examples, at 248 of the 249 functions and constants of Lean 4.35's Init and
Std that certify proves at level (3) without a `lean.h` row (all with scalar arguments or none; their results are
scalars, small `Nat`s, which the assembly returns as the low 32 bits of the tagged word, or values of a type with one
value), and at 80 functions sampled at random from our random test programs. What's not covered yet: object
arguments and other object results, programs that call external functions (`malloc` included), and 64-bit results,
where the `int` that `main` returns keeps the low 32 bits.
[docs/ROADMAP.md](docs/ROADMAP.md) has what's next.

Below Clight, we take CompCert's semantics of x86-64 assembly as what the program means, and neither covers
the printing of the assembly, the assembler or the linker, which CompCert doesn't verify either.

Neither CompCert nor CompCert4Lean is part of this repository. If you want to build the Lean route, get CompCert4Lean
from [its authors](https://github.com/fanlong/compcert4lean), and [CertiLean/PORTING.md](CertiLean/PORTING.md) says
what to change for Lean 4.35. CompCert and its ports are for research use only, under CompCert's own license. This
repository comes with no warranty, and I take no responsibility for how it's used. I'm just trying to verify the
compiler :)

## How it compares

[docs/COMPARISON.md](docs/COMPARISON.md) puts CertiLean next to MetaRocq and CertiRocq on the Rocq side, and next to
[LeanExe](https://github.com/exaspec/leanexe), a verified compiler for a first-order subset of Lean, with a diagram of
each pipeline. Those are verified compilers, proved once for every program they accept. CertiLean is a verified
checker for the code Lean's own compiler emits.

## Building and checking

The toolchain is the one in `lean-toolchain` (Lean 4.35.0), which elan picks up.

```bash
lake build                       # the library
lake test                        # the regression tests (LeanCodegenTest)
lake env lean audit/Axioms.lean  # the axiom audit: only propext, Classical.choice and Quot.sound
lake exe certify <Module>        # a verdict and the theorems for each function of <Module>
```

`lake exe certify --json <Module>` prints the report as JSON. With `--strict` it exits with 1 when a function isn't
certified or the trust policy names anything beyond the three axioms. The CertiLean package builds on its own, against this library
and a copy of CompCert4Lean ([CertiLean/README.md](CertiLean/README.md)).

## Contributing

[docs/ROADMAP.md](docs/ROADMAP.md) lists the open work in four tracks, most items with a check that says it's done,
and a few good first tasks. [CONTRIBUTING.md](CONTRIBUTING.md) has the rules, and [AGENTS.md](AGENTS.md) the same
rules for coding agents, which are very welcome here.

## AI usage

CertiLean was built with heavy use of LLM coding agents, directed by me. Every proof of the library and of the
CertiLean package is checked by Lean's kernel, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
A few tests declare axioms or skip
the kernel's check on purpose, to test that certify catches them. What the kernel doesn't check is listed in
[docs/TRUST.md](docs/TRUST.md).

## License

The library and the CertiLean package are Apache-2.0 (`LICENSE`, `CertiLean/LICENSE`), copyright Robert Joseph
George. The twelve files under `LeanCodegen/CompCert/V318` that transcribe CompCert's dual-licensed definitions are
LGPL-3.0-or-later. Two files of the package adapt CompCert4Lean code that is under CompCert's INRIA Non-Commercial
License Agreement, so they are under that agreement too: `CertiLean/CertiLean/ClightAsm.lean` (a proof of
`Driver/Compiler.lean`) and `CertiLean/CertiLean/Entry/Switch.lean` (the switch compilation of
`Prototype/RuntimeHelpers.lean`). That agreement (`LICENSES/LicenseRef-INRIA-NC-CompCert.txt`) allows
educational, research or evaluation use only. Building the CertiLean package needs CompCert4Lean, which isn't part of
this repository. Its LICENSE puts its authors' own work under MIT and keeps CompCert's non-commercial terms for
its `Backend`, `Cfrontend`, `Driver` and `X86` parts (apart from the modules CompCert dual-licenses), for the
allocator adaptations in `Allocator/` and for the CompCert-derived parts of `Prototype/`. Those parts are the compiler
passes, so that build is also for educational, research or evaluation use only. `NOTICE` lists the files
under each license and credits CompCert, CompCert4Lean and Lean, and `LICENSES/` has the texts.
