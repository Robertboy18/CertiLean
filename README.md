# CertiLean

If I prove my Lean function correct, what do I know about the code that runs?

CertiLean checks the C that **Lean’s own compiler emits**, one function at a time.
Lean’s kernel checks the proof. For supported calls, we can connect the Lean
definition all the way to **x86-64 assembly**. For instance, the
[proof for `identity 7`](Asm/CertiLeanAsm/Witness/Computes.lean) shows that the
assembly program terminates with an empty trace and returns `7`.

[Try it](#a-small-example) · [Look up a function](https://robertboy18.github.io/CertiLean/names-A.html) ·
[Coverage](#how-far-does-it-get-on-init-and-std) · [Open problems](docs/ROADMAP.md)

```mermaid
flowchart TB
    G["Closed goal p"] -->|Compile decide p| F["Lean definition"]
    G -->|Kernel evaluation or +fast| D["Proof of p"]
    F -->|Lean compiler| I["Impure LCNF"]
    I -->|Lean emitter| C["Emitted C"]
    I -->|CertiLean emitter| R["Reconstructed C"]
    C --> M["Compare text and lower to Clight"]
    R --> M
    M --> P["Checked Clight program"]
    I -. Level 1 · match execution .-> P
    F -. Level 3 · compute the definition .-> P
    P -->|For decide p| V["Prove it computes the decision and returns true"]
    V --> D
    P -->|Supported entry| E["Prove entry agreement"]
    E --> A["CompCert4Lean · translate Clight"]
    E -. Supplied witness .-> B["Optional · Meta’s Lean CompCert"]
    A -->|Checked compilation| X["x86-64 assembly behavior"]
    B -->|Checked compilation| X
    classDef result fill:#dcfce7,stroke:#15803d,color:#14532d
    class D,X result
```

- **Check a function.** `certilean f` generates theorems about the emitted program.
  [Level 1](#three-claim-levels) connects Clight to impure LCNF, Lean’s last
  intermediate form. Level 3 connects Clight to the Lean definition.
- **Prove a closed proposition.** [`certified_decide`](#what-does-certified_decide-prove)
  tries kernel evaluation first, then a proof about the compiled decision.
  `+fast` stays in Lean and adds symbolic evaluation and rewriting.
- **Follow a call to assembly.** [Asm](Asm/README.md) uses CompCert4Lean.
  [MetaAsm](MetaAsm/README.md) supports Meta’s Lean CompCert when supplied
  with a matching C entry and compilation certificate.

The core library uses Lean 4.37.0 with no Mathlib dependency. Both assembly
packages build separately. The [site](https://robertboy18.github.io/CertiLean/)
shows the claim, scope and remaining obligations for each function in the census.

## How it works

Lean's compiler turns a definition into impure LCNF (its last intermediate form) and then prints C. For a declaration
`f`, `certilean f`

- records that impure LCNF and prints its C with an emitter the kernel can evaluate,
- checks that this text is exactly what Lean's own emitter prints,
- lowers it to a Clight program (a Lean transcription of CompCert 3.18's Clight semantics),
- then either adds theorems about that program under `f.certified` or fails with the reason.

`lake exe certify <Module>` does this for every function of a module and prints one verdict per function.

For an imported function, `certilean f for_refinement` requests the proof that the C body
refines its impure LCNF, even when the default search finds a proof of the Lean result first.
For example, `certilean Nat.toUInt64 for_refinement` produces `Nat.toUInt64.certified.refines`
for the conversion of tagged naturals below `2^63`. Use separate files to check both forms
since they populate the same certificate namespace.

After certification, you can request a reached claim under its argument assumption
when the report selects a different claim. For example,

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

## A small example

Here is [a function from the test suite](tests/CertiLeanTest/Certify/Calls.lean).
Addition on `UInt32` wraps around. Does the generated C do the same at the largest input?

```lean
import CertiLean

def addOne (x : UInt32) : UInt32 := x + 1

certilean addOne
#print axioms addOne.certified.total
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

For every `UInt32` input, the call terminates and returns the word representing
`addOne a`. This includes wraparound to zero. The proof works for every runtime
interface because this call needs no external C function.

## Three claim levels

A function can have several [kinds of theorem](CertiLean/Source/Claim.lean).

1. **Operational refinement** (`f.certified.refines`). Every execution of the stored impure LCNF body is matched by
   Clight steps of the emitted function, ending in a related state.
2. **Partial correctness against a specification** (`Source.Claim.PartialCorrect`). Every run that ends gives a value
   that meets the specification. We prove it only at the source model.
3. **Total correctness against the Lean definition** (`f.certified.total`). Every run from a represented input
   terminates, and its result represents `f a`. `certify` states it mostly for functions whose parameters and result
   are scalars (`Bool`, `UInt8` to `USize`, `Char`, enumerations and one-field structures of these).

## What does `certified_decide` prove?

Both modes prove the proposition you wrote. Lean’s kernel checks the proof.
Start with the default.

| Tactic | How it proves a closed goal |
| --- | --- |
| `certified_decide` | Tries kernel evaluation first. If needed, it can certify the C emitted for the decision and prove that the result is true. |
| `certified_decide +fast` | Stays in Lean. Uses reduction, symbolic evaluation and rewriting. |

```lean
import CertiLean

example : #[0, 1, 2].allDiff = true := by
  certified_decide
```

Here the goal is about one array. To check the implementation for all inputs,
use [`certilean`](#a-small-example) on the function.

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

## How far does it get on Init and Std?

The Lean 4.37.0 [census](docs/COVERAGE.md) counts **11,470 eligible names**.
[Look up a function](https://robertboy18.github.io/CertiLean/progress.html) to see its verdict.

| Result | Functions | What it means |
| --- | ---: | --- |
| Green | 9,841 (85.80%) | 3,120 of these rely on correct runs of closures passed as arguments |
| Initializers | 45 | The proof requires the initializers of the function’s once cells to terminate |
| Assumed | 115 | One or more registered assumptions |
| Conditional | 496 | Other premises remain or the claim is unclassified |
| Red | 973 | No certificate |
| Missing | 0 | The name is missing from its module’s report |

For a call like `xs.map f`, the proof about the loop can rely on `f` working correctly.
[`World.closuresRun`](CertiLean/EndToEnd/Closing/Closure/World.lean) proves this for
callbacks from a certified set. Showing that every callback a caller can supply belongs
to that set is still open. A proof about assembly needs the separate checks below.

## Down to assembly

The [assembly package](Asm/README.md) uses [CompCert4Lean](https://github.com/fanlong/compcert4lean).
CertiLean models CompCert 3.18’s Clight. CompCert4Lean and
[Meta’s Lean CompCert](https://github.com/facebookresearch/lean-compcert) both port CompCert 3.17.
For a successful translation in the closed model,
[`Lockstep.lockstep`](Asm/CertiLeanAsm/Lockstep.lean) proves that each Clight step has
a matching step in CompCert4Lean.
The proof ends at the behavior of the x86-64 assembly program. Printing, assembling and linking
that program are outside the proof; `certified_decide +native` trusts them for one run.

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
lake build                       # the library and CertiLeanExamples
lake test                        # the regression tests (CertiLeanTest)
lake env lean audit/Axioms.lean  # the axiom audit: only propext, Classical.choice and Quot.sound
lake exe certify <Module>        # a verdict and the theorems for each function of <Module>
```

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

Neither CompCert nor CompCert4Lean is part of this repository. To build the assembly package, get CompCert4Lean from
[its authors](https://github.com/fanlong/compcert4lean), and [Asm/PORTING.md](Asm/PORTING.md) says what to change for
Lean 4.37.

See [Layers of the library](docs/LAYERS.md) for the module layout and the import check.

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
