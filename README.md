# CertiLean

A theorem about a Lean definition says nothing about the program that runs unless the compiler is right, since what
actually runs is the C that Lean's compiler produces. [Lean4Lean](https://github.com/digama0/lean4lean) is doing the
kernel side of trust: is the proof really a proof? I think the compiler side matters just as much: is the program
really the definition? CertiLean proves in Lean, one function at a time, that the C code Lean's compiler emits for a
function does what the compiler's own intermediate code for it does, in a Lean transcription of CompCert 3.18's Clight
semantics. For some scalar functions it also proves that the C computes the function itself. Below Clight,
CompCert4Lean's correctness theorem takes these results down to x86-64 assembly inside Lean: for a certified function
with an integer result, one Lean theorem says that the assembly CompCert produces returns the value of the Lean
definition.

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

We ran `lake exe certify` on every module of Lean 4.35.0's Init and Std, about 16,000 functions. About 1,500 of them
are certified at level (1). About 1,250 more are at level (1) under a premise about the entry state (e.g., that every
object's reference count is in the `m_rc` word of its block, or that every once cell is already filled). About 250 are
at level (3). So, a bit under a tenth of the functions at level (1) with no premise. Much work remains here. Every
function that isn't certified gets a reason in its report, and if certify breaks on a module of yours, please send it
over :)

## What is proved, and what is trusted

The library's theorems are checked by Lean's kernel, and `audit/Axioms.lean` checks that they use only `propext`,
`Classical.choice` and `Quot.sound`. They stop at our Clight model. They rest on a few things no proof checks: our
semantics of impure LCNF and of Lean's runtime, and the hand transcription of CompCert 3.18 in
`LeanCodegen/CompCert/V318`. Also our lowering of the C text to Clight, which stands in for CompCert's front end,
Lean's compiler and emitter as they run, and the contracts we assume of the external C functions.
[docs/TRUST.md](docs/TRUST.md) has the full list, with the reason for each item.

## Two ways down to assembly

CompCert proves that its compiler preserves the behaviour of a Clight program all the way down to x86-64 assembly, so
the natural thing is to compose that theorem with ours. There are two ways to do it here. The one in Lean works for
functions with integer arguments and results; the one in Rocq isn't finished.

### In Rocq, with CompCert itself

`audit/bridge` takes our Lean model of CompCert 3.18's Clight into Rocq. lean4export writes the Lean declarations out,
rocq-lean-import reads them into Rocq, and Rocq's kernel checks every imported definition and proof again (the parts
we export, not the whole library). Then we relate the imported model to CompCert's own, in Rocq. The 14
classification functions of `Cop` are equal to CompCert's on every input, the two syntaxes are related by bijections
and injections, and memory, expression evaluation and single steps correspond on stated fragments, under stated
hypotheses. (So it isn't a full equivalence of the two semantics.) On top of this sits one release theorem, which
holds for every program: from the Lean run statement, a few checks that evaluate to `true` and the compile equation,
the assembly terminates with the entry's result and does nothing else. The compiler in it is CompCert 3.18 with its
parameters set to values recorded from `ccomp`, and a script checks that its assembly is `ccomp`'s, byte for byte. We
instantiate the theorem at 15 example programs, where the checks and the compile equation are proved.

What isn't finished is the run statement. Rocq gets the statement but not its proof, which holds the kernel's
evaluation of our pipeline. Rocq's imported natural numbers are unary, so that evaluation is far slower there, and it
hasn't gone through yet. The run statement is still a premise at all 15, along with `Archi.win64 = false`, which
CompCert leaves as a parameter. [audit/bridge/README.md](audit/bridge/README.md) has the details.

### In Lean, with CompCert4Lean

Cong Wang, Zhiyang Chen, Fan Long and Martin Rinard recently ported CompCert to Lean
([CompCert4Lean](https://arxiv.org/abs/2611.21084)). Very cool work, and I think it's the missing half of this
project: with it, the whole chain from a Lean definition to assembly can become one Lean theorem, checked by one
kernel. That's what the CertiLean package ([CertiLean/README.md](CertiLean/README.md)) does.

`CertiLean.computes` is stated at the Lean definition. Take a function `f` that certify proves at level (3), with an
integer result of at most 32 bits, and an argument `a`. If a few Boolean checks pass (the kernel evaluates them), the
Clight program of the call translates to CompCert4Lean's Clight, and CompCert4Lean compiles it to some x86-64 assembly, then that assembly has exactly one behaviour: it
terminates with the value of `f a`. `CertiLean.computesEvery` gives the same at every argument from the checks at one,
and `CertiLean.headline` is the form at the entry check. The compile equation stays a premise for each program, as in
CompCert's own theorem, and `#print axioms` shows only the three standard ones.

The step in the middle was the hard part: our Clight semantics and CompCert4Lean's have to agree on the programs we
check (H1, `ClightAgrees`). That's now proved for every checked program (`CertiLean.Lockstep.clightAgrees`): machine
words and every integer operation, casts and all the operators, the 25 floating-point operations at every bit
pattern, the composite environment, memory, expressions, statements, calls and the step simulation.

And, well: `computes` holds at 25 worked examples, at all 72 functions and all 61 constants of Lean 4.35's Init and
Std with scalar arguments and a scalar result that certify proves at level (3), and at 80 functions sampled at random
from our random test programs. What's not covered yet: functions with object arguments or results, programs that call
external functions (`malloc` included), and 64-bit results, where the `int` that `main` returns keeps the low 32 bits.
[docs/ROADMAP.md](docs/ROADMAP.md) has what's next.

Below Clight, both routes take CompCert's semantics of x86-64 assembly as what the program means, and neither covers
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
certified or the trust policy names anything beyond the three axioms. The Rocq bridge has its own instructions in
[audit/bridge/README.md](audit/bridge/README.md). The CertiLean package builds on its own, against this library and a
copy of CompCert4Lean ([CertiLean/README.md](CertiLean/README.md)).

Two more checks need a CompCert 3.18 tree. `audit/compcert` holds Rocq lemmas about CompCert's own Clight: the
`lean.h` constants and object tags, the contracts of the runtime helpers, and a C model of the allocator linked with
`ccomp`'s output. Its scripts take the tree as `COMPCERT_TREE` ([audit/compcert/README.md](audit/compcert/README.md)).
`audit/fixtures` holds `clightgen` and `ccomp` output for slices of `lean.h`, and scripts that compare it with our
Lean models of those functions, of the ground statics and of the object layouts
([audit/fixtures/README.md](audit/fixtures/README.md)).

## Contributing

[docs/ROADMAP.md](docs/ROADMAP.md) lists the open work in four tracks, each item with a check that says it's done,
and a few good first tasks. [CONTRIBUTING.md](CONTRIBUTING.md) has the rules, and [AGENTS.md](AGENTS.md) the same
rules for coding agents, which are very welcome here.

## AI usage

CertiLean was built with heavy use of LLM coding agents, directed by me. Every proof of the library and of the
CertiLean package is checked by Lean's kernel, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`,
and every Rocq proof that the bridge's scripts compile is checked by Rocq's kernel. A few tests declare axioms or skip
the kernel's check on purpose, to test that certify catches them. What the kernels don't check is listed in
[docs/TRUST.md](docs/TRUST.md).

## License

The library and the CertiLean package are Apache-2.0 (`LICENSE`, `CertiLean/LICENSE`), copyright Robert Joseph
George. The twelve files under `LeanCodegen/CompCert/V318` that transcribe CompCert's dual-licensed definitions are
LGPL-3.0-or-later. The Rocq bridge (the Rocq files and scripts of `audit/bridge` and `audit/compcert`, and the `.v`
files of `audit/fixtures`) imports parts of CompCert that INRIA licenses for non-commercial use only, so it is under
CompCert's own INRIA Non-Commercial License Agreement (`LICENSES/LicenseRef-INRIA-NC-CompCert.txt`): educational,
research or evaluation use only. So is one file of the package, `CertiLean/CertiLean/ClightAsm.lean`, which adapts a
proof of CompCert4Lean's `Driver/Compiler.lean`, a file under those same terms. Our patches to rocq-lean-import are
LGPL-2.1, like rocq-lean-import. Running the bridge needs CompCert 3.18 under its own license: research use is free,
commercial use needs a license from AbsInt. Building the CertiLean package needs CompCert4Lean, which isn't part of
this repository either. Its LICENSE puts its authors' own work under MIT and keeps CompCert's non-commercial terms for
its `Backend`, `Cfrontend`, `Driver` and `X86` parts, apart from the modules CompCert dual-licenses. Those parts are
the compiler passes, so that build is also for educational, research or evaluation use only. `NOTICE` lists the files
under each license and credits CompCert, CompCert4Lean and Lean, and `LICENSES/` has the texts.
