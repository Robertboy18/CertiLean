# CertiLean — Verifying Lean’s compiler in Lean

[Website](https://robertboy18.github.io/CertiLean/) · [Check your code](#certify-a-lean-function) · [Browse certificates](https://robertboy18.github.io/CertiLean/names-A.html) · [Coverage](#how-far-does-it-get-on-init-and-std) · [Contribute](CONTRIBUTING.md)

**Our goal is to certify any Lean program, from the source you wrote down to the machine code that runs.**

Suppose you prove that a parser rejects malformed input. Does the compiled parser still reject it?

Lean’s kernel checks the proof about your definition. The compiler then turns that definition into
a program with machine integers, memory reads, reference counts and calls into the runtime.
An optimization can change all of that code without changing a line of your proof.

CertiLean checks the output of Lean’s own compiler, one function at a time. Write
`certilean f` after a definition. CertiLean reads the compiler’s intermediate code, checks
the emitted C and asks Lean’s kernel to check a theorem about the result. You can inspect
the theorem, its assumptions and the code it covers.

* **Check a program.** Run [`lake exe certify`](#building-and-checking) on a Lean module.
  See which functions have certificates, which still need hypotheses and what blocks the rest.
* **Prove a result for every input.** For supported functions, the theorem connects your Lean
  definition to the behavior of its compiled C on every represented input. Selected proofs
  continue to [x86-64 assembly](#lean-source--assembly).
* **Replace `native_decide`.** Try [`certified_decide`](#what-does-certified_decide-prove)
  for a closed proposition. In the [public benchmark](audit/decide/native/results.md#replacement-by-project)
  it proved every sampled goal at **284 of 344 uses** without trusting a native result.

![Share of sampled native_decide uses replaced in each project](audit/decide/native/replacement.svg)

## Certify a Lean function

The core library uses Lean 4.37.0 and has no Mathlib dependency.
With [elan](https://github.com/leanprover/elan) installed, run

```sh
git clone https://github.com/Robertboy18/CertiLean.git
cd CertiLean
lake build
```

Save this as `First.lean` in the repository root.

```lean
import CertiLean

def addOne (x : UInt32) : UInt32 := x + 1

example : addOne 4294967295 = 0 := by decide

certilean addOne
#check addOne.certified.total
#print axioms addOne.certified.total
```

Run `lake env lean First.lean`. The line with `by decide` checks one input in Lean.
The command `certilean addOne` asks for a proof about the compiled function.

If you [look at the C](https://robertboy18.github.io/CertiLean/#example), the addition
has become a call to `lean_uint32_add` in `lean.h`. The theorem `addOne.certified.total`
says that for **every** `UInt32`, the call in our C semantics terminates and returns
the word representing `addOne x`. So we get the wraparound case for free. :)

<details>
<summary>What does the theorem actually say?</summary>

Here’s the [statement from the test suite](tests/CertiLeanTest/Certify/Calls.lean).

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

The input and output maps connect Lean values to machine words. The theorem works
with any runtime interface because this example makes no external call.

</details>

## A little history

In 1998, Pnueli, Siegel and Singerman proposed
[translation validation](https://weizmann.esploro.exlibrisgroup.com/esploro/outputs/conferenceProceeding/Translation-validation/993262143603596).
Given a compiler and a particular input, check whether the output preserves the
meaning of that input. This is particularly useful when the compiler keeps changing.
A new optimization can ship, and we can ask the same question of the next build.

There’s also a beautiful alternative. Prove a theorem about the compiler itself.
In 2006, Xavier Leroy described the [verified compiler back end](https://xavierleroy.org/bibrefs/Leroy-compcert-06.html)
that formed part of CompCert. Today CertiLean uses both ideas. We validate
individual Lean compilations and use a compiler correctness theorem through
CompCert4Lean for supported assembly results.

The title of the [2021 Lean 4 paper](https://lean-lang.org/papers/lean4.pdf)
captures why this matters here. Lean is both a theorem prover **and a programming
language**. You can write the algorithm, state its specification and prove it
correct in the same language. You can also ship that algorithm as software.

In 2024, [AlphaProof](https://deepmind.google/blog/ai-solves-imo-problems-at-silver-medal-level/)
used Lean to solve problems from the International Mathematical Olympiad.
That same year, Mario Carneiro described [Lean4Lean](https://arxiv.org/abs/2403.14064),
an independent Lean typechecker written in Lean. Other checkers include [Nanoda](https://lean-lang.org/doc/reference/latest/External-Kernels/), written in Rust. These are two sides of what makes
AI-assisted mathematics interesting. A model can search for a proof, and someone
else can check the result without rerunning the search.

For ordinary kernel-checked proofs, a bug in a compiled tactic that generates a
bad proof term should simply lead to rejection. The situation changes when we
**trust the result of a native computation** or **deploy the program itself**.
Rechecking the proof about the source still leaves the compilation question open.

[LeanExe](https://github.com/exaspec/leanexe) already explores verified compilation
of a first-order subset of Lean to WebAssembly. The long-term goal here is to prove
that **Lean’s production compiler preserves program behavior** for every accepted
program in a precisely defined language. Today’s per-function certificates are
steps toward that goal. [Compare the compilation pipelines](docs/COMPARISON.md).

## What would this let us do?

- **Ship verified software written in Lean.** A parser might come with a proof
  that it rejects malformed input. If the compiled parser returns the same
  result on every input, the rejection guarantee carries over too.
- **Let agents optimize code and check the result.** Suppose an agent replaces
  a list traversal with a mutable array loop. Prove the new implementation meets
  the original specification, then validate the code the compiler emits for it.
  Whether it runs faster is still a benchmark question. :)
- **Carry numerical guarantees into applications.** A verified error bound for a
  floating-point routine is especially useful if it also holds for the compiled
  routine. That requires agreement on rounding, exceptional values and the
  runtime operations the proof uses.
- **Use computation inside proofs.** For a closed decision, prove that the
  compiled computation agrees with Lean and returns `true`. The
  [decision tactic](#what-does-certified_decide-prove) already replaces most of the uses of
  `native_decide` that we [measured](#how-often-can-certified_decide-replace-native_decide). None of
  those proofs needed the C, because the tactic found each one in Lean first.

The first three are applications we’re working toward. For code that starts or waits for a task,
the proof covers the calling thread under the [modeled interleavings](docs/TRUST.md#other-threads).
It leaves open what the task computes. External calls beyond the [144 runtime functions with
a contract](docs/TRUST.md#what-is-trusted) and the steps from assembly to a running binary still need work.


## How it works

By the time Lean prints C, the compiler has already erased proofs, optimized the
program and inserted reference counting operations. Its last intermediate form
is called **impure LCNF**. That gives us two useful places to start a proof.

```mermaid
flowchart TD
    F[Lean definition] --> I[Impure LCNF]
    I --> C[Lean’s C output]
    I --> R[CertiLean’s reconstruction]
    C --> M[Compare the two texts]
    R --> M
    M --> P[Lower to Clight]
    I -. IR refinement .-> P
    F -. Total correctness .-> P
    P --> E[Check the entry and compilation]
    E --> A[x86-64 assembly model]
```

`certilean f` records the compiler’s impure LCNF for `f` and reconstructs the C
with an emitter the kernel can evaluate. The tool compares the two texts exactly.
We then lower the supported C to **Clight**, the subset of C we use to reason about
execution. Lean checks the resulting theorems under `f.certified`. If a step fails,
the checker reports where it got stuck.

## Which part of the compiler did we check?

Suppose an optimizer accidentally changed `x + 1` into `x + 2` before Lean emitted C.
The C could match the optimized program perfectly and still give the wrong answer.
That’s why **where the proof starts** matters.

| Proof | What it establishes | What remains open |
| --- | --- | --- |
| **Compiler IR → C** (`refines`) | Clight can match each execution of Lean’s final intermediate representation, impure LCNF, and reach a related state. | Earlier passes, including the hypothetical optimizer bug, and whether the IR runs at all. |
| **Lean source → C** (`total`) | Every Clight execution from a represented input terminates and returns the value of the Lean definition. The `addOne` proof would rule out that bug. | Compiling that C and running it on a machine, with enough memory and stack. |
| **Lean source → assembly** ([`CertiLean.computes`](Asm/CertiLeanAsm/Computes.lean)) | For a supported call with a return proof, checked entry and successful compilation, the x86-64 model terminates with the encoded Lean result and an empty trace. | Printing, assembling, linking and running a binary. |

These are different theorems. A proof about one compilation can connect its endpoints
without proving each compiler pass correct for every program. Here **C** means the
Clight model of the emitted code. See [what we trust](#what-is-trusted) for the text
comparison, lowering and runtime assumptions.

[Partial correctness](CertiLean/Source/Claim.lean) is a separate property. It says
that a run which returns meets its specification. A proof of that property in
the source model alone says nothing about the generated C or termination.

## How far does it get on Init and Std?

**Last full census · [50dd543de2](https://github.com/Robertboy18/CertiLean/commit/50dd543de2cf340fd535b349b015c86b933276e5) · Lean 4.37.0**

The [census](docs/COVERAGE.md) counts **11,470 names**.
[Look up a function](https://robertboy18.github.io/CertiLean/progress.html) to see its verdict.
Another [247 names can never be proved](docs/COVERAGE.md#can-never-be-proved), because Lean 4.37
generates no code for them.

| Result | Functions | What it means |
| --- | ---: | --- |
| Green | 9,811 (85.54%) | 3,108 of these rely on correct runs of closures passed as arguments |
| Initializers | 45 | The proof requires the initializers of the function’s once cells to terminate |
| Assumed | 115 | One or more registered assumptions |
| Conditional | 526 | Other premises remain or the claim is unclassified |
| Red | 973 | No certificate |
| Missing | 0 | The name is missing from its module’s report |

The table is the census of commit 50dd543de2, a full census with 259 functions measured again and 48
rows corrected. These 48 functions counted as green there and are conditional. Their theorem without
premises starts from the memory right after the initializers, and doesn’t cover an array or a string
that the caller made. The code has changed since, and there has been no full census of it yet. [How we
found the 48, and what is unchecked](docs/COVERAGE.md#a-correction)

Of the 9,811 green functions, **842 have a Lean source → C proof** in this snapshot.
That distinction matters. A green result can tell us the C follows the compiler’s
last intermediate program while leaving open whether that program computes the
original definition. [5,006 green functions](docs/COVERAGE.md) also have memory
conditions, which can overlap with the callback conditions.

For many functions that use big numbers, arrays or strings, the first claim of the report is about a
model of the runtime in which every result that a contract allows can occur.
[TRUST.md](docs/TRUST.md#applying-a-claim-to-the-installed-runtime) says what this leaves open.

For a call like `xs.map f`, the proof about the loop can rely on `f` working correctly.
[`RefinesOverWorlds`](CertiLean/EndToEnd/Closing/Closure/Everywhere.lean) replaces that
by a condition on closures. Every closure that can be reached from the arguments, from
the closed terms of the functions involved, or from what other threads store, belongs to a
function of one set of certified functions. That set is closed under the closures its
functions build, all of it is in one
program, and each call stays inside what the certificate of its function covers. The closed
terms are already computed, and each closure gets exactly the arguments it still takes. Code
for every monad often passes fewer, and the claim doesn’t cover that.
[TRUST.md](docs/TRUST.md#premises) lists the premises that remain. A proof about assembly
needs the separate checks below.

## What does `certified_decide` prove?

**`certified_decide` replaces most uses of `native_decide` in our benchmark.** Change the name of
the tactic, and Lean’s kernel checks the proof. We tried it on 350 goals that `native_decide` proves
in the tests of Lean and Mathlib and in 31 other public projects. Two of them are false for their
Lean definitions, and 36 compute with partial or opaque operations, for which Lean states no
equation, so we know of no proof. `certified_decide` proves **290 of the other 312 (93%)**. 108 of
the 312 come from the tests of Lean and Mathlib. It also proves 116 of the 116 goals that count in
Lean’s own tests of `native_decide`, on which we developed it. No proof uses an axiom beyond Lean’s
standard three.

**None of these 372 proofs needed the C code.** 34 goals are in both groups and count once here. The
kernel evaluated 223 of the decisions directly, 133 took symbolic evaluation and 16 took rewriting.
The route through the C is for goals where evaluation in Lean finds nothing, and alone it proves 125
of the 312 public goals. [How this works](#what-does-certified_decide-prove).

The `addOne` certificate covers every input. If all you need is the wraparound case,
you can also prove it directly.

```lean
import CertiLean

example : (4294967295 : UInt32) + 1 = 0 := by
  certified_decide
```

Lean’s kernel can evaluate this goal, so its proof says nothing about the C.
`certified_decide` first looks for a proof in Lean, by kernel evaluation, symbolic
evaluation or rewriting. If it finds none, it certifies the compiled decision and
proves that it returns `true`. The `+fast` mode leaves out that second step.

Lean checks the proof when building the theorem. Checking every step of a loop
can take longer than running it. The compiler erases proof arguments, so calling
a function that uses the theorem later does not repeat that work.

**How does this differ from `native_decide`?** Lean 4.37’s
[`native_decide`](https://github.com/leanprover/lean4/blob/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/src/Lean/Meta/Native.lean#L37-L87)
accepts a successful compiled run by adding an axiom for the answer.
Both modes above stay within `propext`, `Classical.choice` and `Quot.sound`.

A sound replacement cannot accept every possible native result. For example,
[`implemented_by`](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/)
can give a definition returning `false` a compiled implementation that returns
`true`. Two goals of the benchmark below are false for such a reason. `native_decide` proves
them, and `certified_decide` [proves the negation](audit/decide/native/results.md#goals-that-do-not-count).
Even for true goals, the checker can run out of time or need equations Lean
does not expose, as with `Lean.Json.Parser.anyCore`.

[Inspect the compiler proof and tune the search](docs/COVERAGE.md#how-the-decision-proof-works)
or [follow a supported entry to assembly](#lean-source--assembly).

[Try the replacements in Comparator](audit/comparator/README.md). On Lean 4.37.0, all six checkers
accepted [all 122 proofs](audit/comparator/results.json) of the default mode, and all 122 of
`+fast`, for 116 Lean test goals and six goals from five public projects, against statements proved
independently. Try `tree` for balanced trees, `ack` for nested recursion or `11773-0` for array
folds.

### How often can `certified_decide` replace `native_decide`?

In our benchmark, most of the time. These are the goals that each tactic proves, without the ones that
are [false or have no known proof](audit/decide/native/results.md#goals-that-do-not-count).

| Goals | `decide +kernel` | `certified_decide` | `certified_decide +fast` | `certified_decide (share := 0)` |
| --- | ---: | ---: | ---: | ---: |
| Public goals | 216 / 312 | 290 / 312 | 290 / 312 | 125 / 312 |
| First 92 public goals | 61 / 88 | 82 / 88 | 82 / 88 | 41 / 88 |
| of these, outside Lean and Mathlib | 42 / 55 | 49 / 55 | 49 / 55 | 17 / 55 |
| The other 258 public goals | 155 / 224 | 208 / 224 | 208 / 224 | 84 / 224 |
| of these, 157 never used to develop the tactic | 96 / 136 | 124 / 136 | 124 / 136 | 33 / 136 |
| Lean’s own tests | 33 / 116 | 116 / 116 | 116 / 116 | 116 / 116 |

The 350 goals come from 344 uses of `native_decide`, and `certified_decide` proves every measured
goal of 284 of them. It proves every goal that `decide +kernel` proves, and 141 more: 74 public goals
and 67 others from Lean’s own tests. It looks for a proof in Lean first and then certifies the compiled C.
`+fast` leaves out the C. With `(share := 0)` every proof goes through the C, so the last column shows
what certified C proves alone.

[See every project and its timings](audit/decide/native/results.md#replacement-by-project).
The default tactic covered all 41 sampled uses in LNSym and all 16 in Cedar. In MathlibTest it
covered 5 of 13 uses. One use can involve several goals, and every sampled goal at that location
has to pass. On the 290 public goals all three tactics solved, median CPU time including kernel
checking was 13.3 ms with `native_decide` and 50.0 ms with either `certified_decide` or
`certified_decide +fast`. These medians exclude imports and unsuccessful attempts.

![Cumulative CPU times for the same 290 solved goals](audit/decide/native/timing.svg)

These runs and the Comparator runs above are from earlier versions of the tactic’s code. [The
results](audit/decide/native/results.md) name the code of each run.

On [17e17baa96](https://github.com/Robertboy18/CertiLean/commit/17e17baa96112d2e29db2e6f5432a1d71f77a5bb)
we timed [45 public goals from nine projects](audit/decide/native/paired.md) in fresh Lean processes.
All three tactics solved all 45. The medians include the tactic and final kernel check and exclude imports.

| Sample | `native_decide` | `certified_decide` | `certified_decide +fast` |
| --- | ---: | ---: | ---: |
| All 45 goals | 8.38 ms | 107.81 ms | 104.12 ms |
| 25 held-out goals from the same files | 8.38 ms | 109.02 ms | 105.83 ms |

The default tactic proved 29 goals by direct evaluation, 14 by symbolic evaluation and two by rewriting.
Both certified modes stopped on all eight separate JSON controls at partial definitions.

The [public goals](audit/decide/README.md#the-goals) stay in their files and keep the options there.
We developed the tactic on the first 92, on some of the next 60 and on Lean’s own tests. The goals in the
fifth row played no part in that. We listed them before the tactic ran on them, and we tuned nothing on them.

Half of the 290 proofs of public goals take at most 0.050 s of CPU time, nine in ten at most 3.9 s,
and all at most 431 s. [The result of every goal](audit/decide/native/results.md).

The Init and Std census above counts individual functions. The [decision procedure results](docs/COVERAGE.md#decision-procedures)
count whole goals separately.

<a id="down-to-assembly"></a>

## Lean source → assembly

Take [`identity 7`](Asm/CertiLeanAsm/Witness/Computes.lean). We already know what
`identity` does in Lean. What takes work is proving that the x86-64 program
CompCert4Lean produces for this call has exactly one behavior. It terminates,
produces no observable events and returns `7`.

<details>
<summary>How the assembly proofs work, including 64-bit results</summary>

The [assembly package](Asm/README.md) uses [CompCert4Lean](https://github.com/fanlong/compcert4lean).
CertiLean models CompCert 3.18’s Clight. CompCert4Lean and
[Meta’s Lean CompCert](https://github.com/facebookresearch/lean-compcert) both port CompCert 3.17.
For a successful translation in the closed model,
[`Lockstep.lockstep`](Asm/CertiLeanAsm/Lockstep.lean) proves that each Clight step has
a matching step in CompCert4Lean.
The proof ends at the behavior of the x86-64 assembly program. Printing, assembling and linking
that program are outside the proof. `certified_decide +native` trusts them for one run.

- [`CertiLean.computes`](Asm/CertiLeanAsm/Computes.lean) takes a proof of the function’s return value,
  checks on the entry and initial state, and successful translation and compilation. For a supported
  integer result up to 32 bits, the only assembly behavior is termination with the encoded value of
  `f a` and an empty trace. A [witness](Asm/CertiLeanAsm/Witness/Computes.lean) discharges these
  premises for a particular call. `computesEvery` still requires successful compilation at each argument.
- [`wide_witness`](Asm/CertiLeanAsm/Wide.lean) proves a full 64-bit result for a supported
  `UInt64`, `USize` or tagged `Nat` call. Two compiled entries make the same call. Each returns
  one half of the word. For [`addLong 2000000000`](Asm/CertiLeanAsm/Witness/ComputesCalls.lean),
  the two halves give `705032704 + 1 × 2^32 = 5000000000`.
- [`CertiLean.headline`](Asm/CertiLeanAsm/Headline.lean) starts from a checked run at fixed arguments.
  It proves the assembly returns the checked word. Relating that word to `f a` requires a separate proof.
- `CertiLean.Lockstep.clightAgrees` connects the two Clight semantics. The
  [emitted C path](Asm/CertiLeanAsm/FrontEnd/Emitted.lean) also checks reader coverage and agreement
  at RTL, and uses the full C compiler (`transf_c_program`).
- **Assembly examples.** The [assembly package](Asm/README.md) has 32 worked examples and an additional
  random sample of 80 functions. The Lean 4.37 source retains **246 distinct Init and Std witness targets**
  from the baseline corpus. Two rows dropped out, one missing declaration and one unsupported cold call.
  This inventory counts targets in source. They aren’t part of the progress census.
- [Open work](docs/ROADMAP.md) includes external calls such as `malloc`, general heap objects
  and returning a full 64-bit word in one assembly execution.

</details>

### Optional assembly packages

The ordinary build skips these packages. They answer different questions.

- **Can a verified compilation support a real run?** In `Asm/`, import
  [`CertiLeanAsm.Native`](Asm/README.md#certified_decide-native). The extension
  `certified_decide +native` checks the CompCert4Lean compilation, then runs
  the executable once. It adds one axiom for the observed exit status,
  `<root>.native.observed`. This also trusts the printer, assembler, linker,
  loader and processor. [The timing data](audit/decide/native/results.md#certified_decide-native)
  include the cost of checking compilation.
- **Can we use Meta’s Lean CompCert?** [`MetaAsm/`](MetaAsm/README.md) connects to it, given a matching
  C entry and a checked compilation. Generating that evidence is open.
- **What does a compiled float operation compute?** [`Float/`](Float/README.md) relates `Float` and `Float32`
  in our C model to the numbers of [FloatLib](https://github.com/lean-dojo/FloatLib), and to a model of the scalar SSE
  instructions with their default settings. That a processor follows this model is trusted there.

### WebAssembly

[LeanExe](https://github.com/exaspec/leanexe) already proves a Wasm result for a subset of Lean.
For a shared definition, a first bridge could prove both targets return the same encoded result
on the same input. That would still leave compilation from CertiLean’s Clight to Wasm open.

## What is trusted

Two questions matter when using a certificate.

**Which axioms does the proof use?** Lean’s kernel checks the proof. The standard
[audit](audit/Axioms.lean) checks for dependencies beyond `propext`,
`Classical.choice` and `Quot.sound`. The optional `+native` mode also trusts
one observed exit status.

**Does the theorem describe the program you’re running?** That depends on how
faithfully we model impure LCNF and the Lean runtime, our transcription of
CompCert 3.18’s Clight semantics, and the contracts for external C functions.
We also rely on recording the right compiler output, comparing the emitted text
and lowering it to Clight correctly. The [trust inventory](docs/TRUST.md)
explains each dependency and which theorems use it.

## How it compares

One way to approach this problem is to choose a source language and prove once
that compilation preserves behavior for every program the compiler accepts.
[LeanExe](https://github.com/exaspec/leanexe) does this for a first-order subset
of Lean. CertiLean works with the compiler that ships with Lean and checks each compilation separately. The [comparison](docs/COMPARISON.md)
lays out the proof boundaries for LeanExe, CertiLean, MetaRocq and CertiRocq.

## Building and checking

### Checking imports and choosing a theorem

For an imported function, `certilean f for_refinement` requests the proof that the C body
refines its impure LCNF, even when the default search finds a proof of the Lean result first.
For example, `certilean Nat.toUInt64 for_refinement` produces `Nat.toUInt64.certified.refines`
for the conversion of tagged naturals below `2^63`. Use separate files to check both forms
since they populate the same certificate namespace.

If you need a theorem about memory states the program can actually reach, you
can select it by name and make its argument assumption explicit.

```lean
import CertiLean

certilean String.instDecidableLtPos
certilean_assumed String.instDecidableLtPos.certified.refines_reached
#check String.instDecidableLtPos.certified.refines_reached_assumed
```

The command also accepts `f.certified.typed_reached`. It derives and audits the
`_assumed` theorem from the named claim using `ArgumentsRepresent`. The theorem
still covers only reached memories, and the reported verdict stays the same.

If a function calls an imported definition, try `certilean f with_imports`. For an imported
caller, CertiLean first checks its source against the imported build. It then recompiles
available callees into the caller’s C file and checks that file. For example,

```lean
import CertiLean.Tactic.Certify.Linked
import Std.Time.DateTime.Timestamp

certilean Std.Time.Timestamp.addDays with_imports
```

The command lists the imports it used. Separately compiled objects are outside the claim.

### Tests and module reports

The toolchain is the one in `lean-toolchain` (Lean 4.37.0), which elan picks up.

```bash
lake build                       # the library and CertiLeanExamples
lake test                        # the regression tests (CertiLeanTest)
lake env lean audit/Axioms.lean  # the axiom audit: only propext, Classical.choice and Quot.sound
lake exe certify <Module>        # a verdict and the theorems for each function of <Module>
```

<details>
<summary>JSON reports, function selection and parallel runs</summary>

- `lake exe certify --json <Module>` prints the report as JSON. The checker looks for source files in
  the working directory, `tests/`, then the pinned toolchain’s `src/lean/`. For example, run
  `lake exe certify --json --blockers Init.Data.Option.Basic` from the repository root.
- `--functions FILE` selects one name per line. Use the names from the plain report.
  You can also list a compiler-generated helper by its name from the defining module’s
  `--json --blockers` auxiliary list. It gets a function row with the usual checks and linked
  retries. An empty list, unknown name or ambiguous name is an error. Add `--members` when other
  functions pass the listed ones as callbacks: then a function that applies no closures also gets the
  theorem that it can be [one of the certified callbacks](docs/COVERAGE.md#reading-a-verdict).
- `python3 scripts/run_census.py DIR` certifies all modules of Init and Std side by side and writes
  `DIR/<Module>.json` for each. `--modules FILE` gives another list, one name per line. The longest modules
  start first, by the times in `scripts/census-times.tsv`, and run in shards. A part that needs too much time
  or memory is divided further, so a large function doesn’t cost the rest of its module. You can stop the run
  and start it again with the same build. The script refuses to go on, and a run stops, when certify, the
  source of a listed module or a compiled file of any module that they import has changed. `DIR/progress.log`
  has a line for every part, and `DIR/missing.tsv` names what has no report and why. `--help` explains the
  limits, which changes the script doesn’t see, and how a report can differ from that of a plain run.
- `--shard I/N` selects rows I, I+N, … in report order, starting at 1. Save the JSON reports
  as `DIR/<Module>.shard-1.json` through `DIR/<Module>.shard-N.json` and run
  `python3 scripts/join_shards.py DIR <Module>` to write `DIR/<Module>.json`.
  Use the same source, toolchain and options for every part. Every shard has the number and a digest
  of all functions of the module, and shards that differ in them do not join. Each shard gets its own
  `--publication-budget` (default 9,000,000), so a retry that a whole run skips can succeed.
  Compare runs with the same partition.
- Each selection keeps the module’s trust checks and, with `--blockers`, all remaining auxiliaries.
  With `--strict`, the exit code is 1 when a listed function isn’t certified or the trust policy
  names anything beyond the three axioms without a matching `--allow-axiom`.
- `lake build` builds the library and `CertiLeanExamples`, and the repository requires no other package. The assembly
  package builds on its own, against this library and a copy of CompCert4Lean ([Asm/README.md](Asm/README.md)).

</details>

Neither CompCert nor CompCert4Lean is part of this repository. To build the assembly package, get CompCert4Lean from
[its authors](https://github.com/fanlong/compcert4lean), and [Asm/PORTING.md](Asm/PORTING.md) says what to change for
Lean 4.37.

See [Layers of the library](docs/LAYERS.md) for the module layout and the import check.

## Contributing

If you try this on your own Lean code and it fails, I’d love to see the smallest
example you can come up with. Open an [issue](https://github.com/Robertboy18/CertiLean/issues)
with the definition and the checker output. A small example often points to a
missing proof that affects a whole family of functions.

The [roadmap](docs/ROADMAP.md) has open problems and a few places to start.
See [CONTRIBUTING.md](CONTRIBUTING.md) for the checks to run and
[AGENTS.md](AGENTS.md) if you’re using a coding agent.

## AI usage

I used coding agents extensively to build CertiLean. Lean’s kernel checks the
proofs, and the standard audit allows only `propext`, `Classical.choice` and
`Quot.sound`. A few tests deliberately break these rules to check that the tool
catches them. [What we trust](docs/TRUST.md) covers the models, external contracts
and the extra axiom in the optional `+native` mode.

## License

- **The library and the assembly package:** Apache-2.0 (`LICENSE`, `Asm/LICENSE`), copyright Robert Joseph George.
- **`CertiLean/CompCert/V318`:** the thirteen files that transcribe CompCert’s dual-licensed definitions are
  LGPL-3.0-or-later.
- **Two files of the assembly package** adapt CompCert4Lean code that is under CompCert’s INRIA Non-Commercial License
  Agreement, so they are under that agreement too (`LICENSES/LicenseRef-INRIA-NC-CompCert.txt`, educational, research
  or evaluation use only):
  - `Asm/CertiLeanAsm/ClightAsm.lean`, a proof of `Driver/Compiler.lean`;
  - `Asm/CertiLeanAsm/Entry/Switch.lean`, the switch compilation of `Prototype/RuntimeHelpers.lean`.
- **CompCert4Lean** isn’t part of this repository. Its LICENSE puts its authors’ own work under MIT and keeps
  CompCert’s non-commercial terms for its compiler passes (`Backend`, `Cfrontend`, `Driver`, `X86`, apart from the
  modules CompCert dual-licenses), `Allocator/` and the CompCert-derived parts of `Prototype/`. So building the
  assembly package is for educational, research or evaluation use only.
- **`NOTICE`** lists the files under each license and credits CompCert, CompCert4Lean and Lean, and `LICENSES/` has
  the texts.

This repository comes with no warranty, and I take no responsibility for how it’s used. I’m just trying to verify the
compiler :)
