# CertiLean

I can prove in Lean that adding one to the largest `UInt32` gives me zero.
Now suppose I compile that function and run it. How do I know I still get zero?

This is the question behind CertiLean. I wanted to keep using Lean’s own compiler,
including all the optimizations it already does, and check the C it actually emits.
We do this one function at a time. The approach is called **translation validation**.

For some functions we can prove that the generated code computes the original Lean
definition on **every input**. For others we can check the last stage of compilation.
For a smaller set of calls we can go all the way to [x86-64 assembly](#down-to-assembly).

[Website](https://robertboy18.github.io/CertiLean/) · [Try it](#a-small-example) · [Look up a function](https://robertboy18.github.io/CertiLean/names-A.html) · [Coverage](#how-far-does-it-get-on-init-and-std) · [Open problems](docs/ROADMAP.md)

## A small example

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

Run `lake env lean First.lean`. The line with `by decide` settles the question about
one input in Lean. The interesting line here is `certilean addOne`.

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
    I -. Level 1 .-> P
    F -. Level 3 .-> P
    P --> E[Check the entry and compilation]
    E --> A[x86-64 assembly model]
```

`certilean f` records the compiler’s impure LCNF for `f` and reconstructs the C
with an emitter the kernel can evaluate. The tool compares the two texts exactly.
We then lower the supported C to **Clight**, the subset of C we use to reason about
execution. Lean checks the resulting theorems under `f.certified`. If a step fails,
the checker reports where it got stuck.

## Three claim levels

The first thing I’d look at in a report is **which theorem did we get?**

| Claim | What you learn |
| --- | --- |
| 1 · Operational refinement (`refines`) | Whenever the stored impure LCNF body executes, Clight can match it and reach a related state. This leaves earlier compiler passes and termination open. |
| 2 · Partial correctness | Every source run that returns satisfies the specification. This is a statement about the source model alone. |
| 3 · Total correctness (`total`) | Every Clight run from a represented input terminates and returns the value of the Lean definition. `addOne` is an example. |

A function can have several [claims](CertiLean/Source/Claim.lean). Most level 3
proofs are for scalar inputs and outputs, including machine integers, `Bool`,
`Char`, enumerations and single-field structures over these types.

## How far does it get on Init and Std?

On Lean 4.37.0 the [census](docs/COVERAGE.md) counts **11,470 eligible names**.
[Look up a function](https://robertboy18.github.io/CertiLean/progress.html) to see its verdict.

| Result | Functions | What it means |
| --- | ---: | --- |
| Green | 9,841 (85.80%) | 3,120 of these rely on correct runs of closures passed as arguments |
| Initializers | 45 | The proof requires the initializers of the function’s once cells to terminate |
| Assumed | 115 | One or more registered assumptions |
| Conditional | 496 | Other premises remain or the claim is unclassified |
| Red | 973 | No certificate |
| Missing | 0 | The name is missing from its module’s report |

Of the 9,841 green functions, **842 have a level 3 proof** in this snapshot.
That distinction matters. A green result can tell us the C follows the compiler’s
last intermediate program while leaving open whether that program computes the
original definition. [4,992 green functions](docs/COVERAGE.md) also have memory
conditions, which can overlap with the callback conditions.

For a call like `xs.map f`, the proof about the loop can rely on `f` working correctly.
[`World.closuresRun`](CertiLean/EndToEnd/Closing/Closure/World.lean) proves this for
callbacks from a certified set. Showing that every callback a caller can supply belongs
to that set is still open. A proof about assembly needs the separate checks below.

## What does `certified_decide` prove?

Sometimes all I want to know is whether the elements of one array are distinct.
Here’s a case where you can try `certified_decide` in place of `native_decide`.

| Tactic | How it proves a closed goal |
| --- | --- |
| `certified_decide` | Tries kernel evaluation first. If needed, it can certify the C emitted for the decision and prove that the result is true. |
| `certified_decide +fast` | Stays in Lean. Uses reduction, symbolic evaluation and rewriting. |

```lean
import CertiLean

example : #[0, 1, 2].allDiff = true := by
  certified_decide
```

Now try a slightly different question. What do we know about the compiled
implementation of `Array.allDiff` itself?

```sh
lake exe certify --json --blockers Init.Data.Array.Basic
```

In the [published census](https://robertboy18.github.io/CertiLean/#census),
`Array.allDiff` is green. Its proof still has conditions on memory and on the
callbacks the loop invokes. Proving the example above required neither a general
proof about every array nor a proof about every possible equality test.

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
`true`. The kernel can prove the negation of the proposition the native run accepts.
Even for true goals, the checker can run out of time or need equations Lean
does not expose, as with `Lean.Json.Parser.anyCore`.

[Inspect the compiler proof and tune the search](docs/COVERAGE.md#how-the-decision-proof-works)
or [follow a supported entry to assembly](#down-to-assembly).

[Try the replacements in Comparator](audit/comparator/README.md). On Lean 4.37.0,
all six checkers accepted **122 proofs in each mode** against independently proved
statements. These cover 116 Lean test goals and six goals from five public projects.
The default mode produced 84 compiler certificates. Try `tree` for balanced trees,
`ack` for nested recursion or `11773-0` for array folds.

### How often can `certified_decide` replace `native_decide`?

Of the [92 public goals in the default run](audit/decide/native/results-symbolic.json), 88 are eligible.
The default tactic proves 76 of those 88 and `+fast` proves 78. Both prove 116 of
[124 Lean controls](audit/decide/results.md). Both use the original limits and a 10% decision share.

| Goals | Mode | Proved / eligible | Direct | Symbolic | Rewriting | C kernel | C run |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Public | Default | 76 / 88 | 61 | 5 | 0 | 10 | 0 |
| Public | `+fast` | 78 / 88 | 57 | 15 | 6 | 0 | 0 |
| Lean | Default | 116 / 116 | 33 | 0 | 0 | 83 | 0 |
| Lean | `+fast` | 116 / 116 | 30 | 56 | 30 | 0 | 0 |

`+fast` proves every goal the default run proves and two more in `grind_spoly.lean`.
It proves the proposition entirely in Lean. Only the last two columns count proofs
about compiled C. Every proof uses at most `propext`, `Classical.choice` and `Quot.sound`.

The eligible public count excludes one false goal and three that need equations Lean 4.37.0
does not provide. The eight excluded Lean controls depend on partial JSON parsing
or formatting functions.

The Init and Std census below counts individual functions. The [decision procedure results](docs/COVERAGE.md#decision-procedures)
count whole goals separately.

## Down to assembly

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

- [`CertiLean.computes`](Asm/CertiLeanAsm/Computes.lean) takes a proof of the function's return value,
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
  This inventory is separate from the progress census and counts targets in source, pending a fresh audit.
- [Open work](docs/ROADMAP.md) includes external calls such as `malloc`, general heap objects
  and returning a full 64-bit word in one assembly execution.

</details>

### Optional assembly packages

The ordinary build skips both packages. They answer different questions.

- **Can a verified compilation support a real run?** In `Asm/`, import
  [`CertiLeanAsm.Native`](Asm/README.md#certified_decide-native). The extension
  `certified_decide +native` checks the CompCert4Lean compilation, then runs
  the executable once. It adds one axiom for the observed exit status,
  `<root>.native.observed`. This also trusts the printer, assembler, linker,
  loader and processor. [The timing data](audit/decide/native) include the cost
  of checking compilation.
- **Can we use Meta’s Lean CompCert?** Yes, given a matching C entry and checked
  compilation. In [`MetaAsm/`](MetaAsm/README.md), import `CertiLeanMeta.Decision`.
  The extension `certified_decide +complete` requires the scalar return proof
  and a `MetaAsm.Entry` instance for that exact input. It proves the proposition
  and the assembly exit status. Generating that evidence is open. The repository
  has no such instance yet.

### WebAssembly

[LeanExe](https://github.com/exaspec/leanexe) already proves a Wasm result for a subset of Lean.
For a shared definition, a first bridge could prove both targets return the same encoded result
on the same input. That would still leave compilation from CertiLean's Clight to Wasm open.

## What is trusted

There are two questions I’d ask before relying on a certificate.

**Which axioms does the proof use?** Lean’s kernel checks the proof. The standard
[audit](audit/Axioms.lean) checks for dependencies beyond `propext`,
`Classical.choice` and `Quot.sound`. The optional `+native` mode also trusts
one observed exit status.

**Does the theorem describe the program I’m running?** That depends on how
faithfully we model impure LCNF and the Lean runtime, our transcription of
CompCert 3.18’s Clight semantics, and the contracts for external C functions.
We also rely on recording the right compiler output, comparing the emitted text
and lowering it to Clight correctly. The [trust inventory](docs/TRUST.md)
explains each dependency and which theorems use it.

## How it compares

One way to approach this problem is to choose a source language and prove once
that compilation preserves behavior for every program the compiler accepts.
[LeanExe](https://github.com/exaspec/leanexe) does this for a first-order subset
of Lean. I wanted to see how far we could get with the compiler that ships with
Lean, checking each compilation separately. The [comparison](docs/COMPARISON.md)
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
  the working directory, `tests/`, then the pinned toolchain's `src/lean/`. For example, run
  `lake exe certify --json --blockers Init.Data.Option.Basic` from the repository root.
- `--functions FILE` selects one name per line. Use the names from the plain report.
  You can also list a compiler-generated helper by its name from the defining module's
  `--json --blockers` auxiliary list. It gets a function row with the usual checks and linked
  retries. An empty list, unknown name or ambiguous name is an error.
- `--shard I/N` selects rows I, I+N, … in report order, starting at 1. Save the JSON reports
  as `DIR/<Module>.shard-1.json` through `DIR/<Module>.shard-N.json` and run
  `python3 scripts/join_shards.py DIR <Module>` to write `DIR/<Module>.json`.
  Use the same source, toolchain and options for every part. Each shard gets its own
  `--publication-budget` (default 9,000,000), so a retry that a whole run skips can succeed.
  Compare runs with the same partition.
- Each selection keeps the module's trust checks and, with `--blockers`, all remaining auxiliaries.
  With `--strict`, the exit code is 1 when a listed function isn't certified or the trust policy
  names anything beyond the three axioms without a matching `--allow-axiom`.
- `lake build` builds only the library, and the repository requires no other package. The assembly package builds on
  its own, against this library and a copy of CompCert4Lean ([Asm/README.md](Asm/README.md)).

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
