# CertiLean — Verifying Lean’s toolchain in Lean

[Website](https://robertboy18.github.io/CertiLean/) · [Use it in your project](#use-certilean-in-your-project) · [Bubble sort](#what-does-certilean-add-to-bubble-sort) · [HTTP retry rule](https://robertboy18.github.io/CertiLean/start.html#retry) · [FloatLib](https://robertboy18.github.io/CertiLean/start.html#float) · [Lean API](https://robertboy18.github.io/CertiLean/api.html) · [Search](https://robertboy18.github.io/CertiLean/search.html) · [Call graph](https://robertboy18.github.io/CertiLean/graph.html) · [Contribute](CONTRIBUTING.md)

**Can you trust a compiled Lean program to do what you proved about its source?**
CertiLean checks the code Lean’s compiler actually produces, one function at a time.
Lean’s kernel checks the proofs. Our goal is verified compilation, build decisions
and machine code generation for any Lean project, including Lean itself.

- **Check optimized Lean against C.** [Explore the toolchain](docs/COVERAGE.md) from `Init` through Lean’s elaborator, tactics, compiler and Lake. A caller proof lists the contracts its imports must satisfy.
- **Check your own code.** Write `#certilean f` to see what Lean proved, the conditions on the result and the axioms used.
- **Carry proofs from source to C.** For example, our [compiled bubble sort](#what-does-certilean-add-to-bubble-sort) returns a sorted permutation for lists of any length in its modeled runtime. See how to check [constructors and nested fields](docs/GUIDE.md#what-does-a-source-proof-cover) in your own data types.
- **Verify Lean with Lean.** Check the [compiler, elaborator and tactics](docs/TOOLCHAIN.md#lean-itself). We proved how the compiler recognizes external declarations, carried that decision through to C and checked when removing unused bindings preserves observable results.
- **Trace the impact of an edit.** We proved [which modules can be affected](docs/TOOLCHAIN.md#which-modules-can-an-edit-affect) and when a stable interface lets a selective build agree with a clean one.
- **Check Lake’s build decisions.** We proved [how Lake decides to reuse build outputs](docs/TOOLCHAIN.md#lakes-decision-to-reuse-an-output), which files it checks and under which conditions a mix of cached and rebuilt targets agrees with a clean build.
- **Replace `native_decide` with checked proofs.** In our [benchmark](#how-often-can-certified_decide-replace-native_decide), `certified_decide` proved every sampled goal at 290 of 344 locations without trusting the native result.
- **Follow selected calls to [x86-64](https://robertboy18.github.io/CertiLean/assembly.html).** See the [functions checked through CompCert4Lean](docs/COVERAGE.md#level-3-coverage) and a [comparison proved for every pair of inputs](packages/Asm/CertiLeanAsm/Witness/Comparison.lean).
- **Choose your proof checker.** [Replay exported proofs](#check-compilation-with-a-verified-kernel) with any verified kernel that supports your Lean proof export.

## Check your own function

[Add CertiLean to your project](#use-certilean-in-your-project). Put `import CertiLean`
with your imports. After your definition, write one command with its name.

```lean
#certilean f
```

Put your cursor on the command. Infoview shows the theorem at each level, its
conditions and the axioms used. Expand a condition for details or hover over the
theorem to read its type. If certification fails, the error tells you where it stopped.

- **Level 1 · Optimized Lean → C** means the modeled C can match each terminating run of the optimized function.
- **Level 2 · Lean source → C** means the modeled C terminates and returns the Lean result on the inputs the theorem covers.
- **Level 3 · Lean source → assembly** says `not run` here. It needs a separate entry point and a compilation proof.
- **Axioms** lists the logical dependencies of the proofs. The theorem can still require conditions on memory, callbacks or the runtime.

**What if my function calls a `partial def` or an `opaque` declaration?**
Lean can run code whose body its logic cannot unfold. CertiLean can still check
optimized Lean against C at Level 1. If a Level 2 proof or `certified_decide` needs
to know what that call returns, it generally needs a [proved equation or specification](docs/GUIDE.md#partial-and-opaque-definitions).

A direct Level 2 proof can skip a separate Level 1 theorem. If the checker stops,
read the phase and reason first. For local compiler bodies, the command also lists
the operations the module checker could not handle. A failure before recording a
body can leave no operations to list.

`#eval` runs an example. `#certilean` checks the compilation without asking for sample inputs.
You can use the generated theorems directly in later proofs. [See a real Infoview report](docs/GUIDE.md#certify-a-lean-function). To check an existing file without editing it, import its
module and CertiLean in a new file and write `#certilean MyNamespace.f`.

**Using Claude Code or Codex?** Point it at the [CertiLean skill](.agents/skills/certilean/SKILL.md)
and ask “Certify my function in this project. Show me the checked theorems, their
conditions and the axioms used. Keep my implementation unchanged.”

**[Lean 4.37.0 toolchain coverage](https://robertboy18.github.io/CertiLean/progress.html)**

| Proof | What Lean checks | Where to look |
| --- | --- | --- |
| Level 1 · Optimized Lean → C | The C model can match each terminating optimized run. | The `refines` result or a theorem about a static value. |
| Level 2 · Lean source → C | Every execution on a represented input terminates and returns the Lean result. | [Source proofs](https://robertboy18.github.io/CertiLean/source.html) |
| Level 3 · Lean source → assembly | The assembly model returns the Lean result for the compiled entry. | [Selected calls](https://robertboy18.github.io/CertiLean/assembly.html) |

[![Coverage of optimized Lean bodies, Lean source proofs and external calls](https://robertboy18.github.io/CertiLean/assets/levels.svg)](https://robertboy18.github.io/CertiLean/progress.html)

The chart covers the installed toolchain. Some Level 1 proofs check a caller under
contracts for imported functions. A proof can also require particular inputs, memory,
callbacks or runtime behavior. [See the conditions by function](https://robertboy18.github.io/CertiLean/progress.html)
and [which external calls still need proofs](https://robertboy18.github.io/CertiLean/externals.html).

## Use CertiLean in your project

The core library uses **Lean 4.37.0** and has no Mathlib dependency. In a Lake project on
that toolchain, add this to `lakefile.toml`.

<!-- example lakefile.toml -->
```toml
[[require]]
name = "certiLean"
git = "https://github.com/Robertboy18/CertiLean.git"
rev = "main"
```

<details>
<summary>Using <code>lakefile.lean</code> instead?</summary>

Add this alongside your other `require` declarations.

<!-- example lakefile.lean -->
```lean
require certiLean from git
  "https://github.com/Robertboy18/CertiLean.git" @ "main"
```

</details>

Run `lake update certiLean` once, then `lake build @certiLean/CertiLean`. Keep
`lake-manifest.json` to pin the resolved revision. Open your file in Lean or run
`lake env lean YourFile.lean` at the project root.

### Try it on Lake itself

Your dependency can check the build tool that just compiled your project.
Ask for the function that compares a saved hash with the current dependency trace.

<!-- example lake-check.sh -->
```bash
printf '%s\n' Lake.BuildTrace.checkAgainstHash > targets.txt
lake exe certiLean/certify --json --functions targets.txt Lake.Build.Trace > lake-proof.json
```

In the report, `Lake.BuildTrace.checkAgainstHash.certified.refines` relates
optimized Lean to C under a condition on callbacks. The [source proof](audit/Toolchain.lean)
answers a different question. Even when the hashes match, Lake still checks
that the output exists. [Try the same command on the compiler, elaborator and tactics](docs/TOOLCHAIN.md#lean-itself).

### Check compilation with a verified kernel

For a second check, export the theorem that `#certilean` reports. Here’s an example
for a module named `Shop` in your Lake project.

<!-- example Shop.lean -->
```lean
import CertiLean

namespace Shop
def advance (x : UInt32) : UInt32 := x + 1
#certilean advance
end Shop
```

<!-- example kernel.sh -->
```bash
lake build Shop
lake env leanexport Shop -- Shop.advance.certified.total > .lake/advance.ndjson
lake env con-leche --verified .lake/advance.ndjson
```

CertiLean proves that the modeled C returns the Lean result for every `UInt32` input,
including wraparound. Then `con-leche` independently checks that theorem and its
dependencies in verified mode. The two checks cover this function through C.
Assembly and the executable need separate evidence.

For your own code, substitute your module and the exact theorem name from Infoview.
Use `.certified.total` for a source-to-C result when available. A `.certified.refines`
theorem starts at optimized Lean. Any Lean kernel that reads the `leanexport` NDJSON format
and supports the Lean features used by the proof can check it without running
CertiLean. [Comparator](audit/comparator/README.md) also checks the statement and allowed axioms.
Check each function you rely on and review its assumptions before describing a whole project as verified.

[con-leche](https://github.com/leanprover/con-leche) has a machine-checked consistency proof.
[con-ron](https://github.com/leanprover/con-ron) proves the corresponding result for a model
of its Rust checker. [Lean4Lean](https://lean-lang.org/doc/reference/4.37.0/External-Kernels/)
has proofs for substantial parts of its checker. You can also [use a checker verified down to x86 assembly](docs/GUIDE.md#can-i-check-the-proofs-independently).

<!-- example replay.sh -->
```bash
lake env lean4lean --import .lake/advance.ndjson
lake env con-ron --verified .lake/advance.ndjson
```

If an AI changes your code, keep the original specification in a separate
test and check the new proof against it. A kernel can accept a proof of a
weaker statement. [See how to check the statement and its assumptions](docs/PROOF_PLAN.md#a-workflow-for-ai-written-changes).

### Catch proof regressions in CI

Save the evidence for a module before editing it. After the edit, ask Lake
which guarantees changed, even if the number of certified functions stayed the same.

<!-- example compare.sh -->
```bash
lake exe certiLean/certify --statements Shop > before.json
# Edit Shop.lean, then compare with the saved report.
lake exe certiLean/certify --against before.json Shop
```

If `advance` loses its source proof or its recorded C changes, the command names
it and exits with code 1.
Review changed statements against your specification. [Comparison rules](docs/GUIDE.md#compare-reports)

## How the proofs fit together

```mermaid
flowchart TD
    U["Your code · bubble sort"] --> F["Lean definition"]
    L["Lean itself · IR.Decl.isExtern"] --> F
    K["Lake · checkAgainstHash"] --> B["Prove when reuse agrees with a clean build"]
    F --> I["Optimized Lean · impure LCNF"]
    I --> C["Lean’s C output"]
    I --> R["CertiLean’s reconstruction"]
    C --> M["Compare the two texts"]
    R --> M
    M --> P["Lower to Clight"]
    I -. Level 1 .-> P
    F -. Level 2 .-> P
    P --> E["Check entry and CompCert4Lean compilation"]
    E --> A["x86-64 model · selected calls"]
    F -. Level 3 .-> A
    A -. "Assemble and link · outside the proof" .-> D["Linux executable"]
    D --> N["Optional Rattle x86-run cross-check"]
    P --> T["Lean checks the proof"]
    A --> T
    B --> T
    T -->|Optional export| X["Independent proof checking"]
    X --> V["Any verified kernel"]
    classDef source fill:#e5f3ed,stroke:#32806a,color:#163f36
    classDef target fill:#e7effb,stroke:#406b99,color:#193c62
    classDef check fill:#f0edfc,stroke:#7868ad,color:#403579
    class U,L,K,F,B source
    class I,P,A target
    class T,X,V check
```

For example, the [compiler proof](audit/Compiler.lean) follows Lean’s external
declaration test through C. The [Lake proof](audit/Toolchain.lean) starts from
Lake’s own source and spells out when reusing a file is sound. An
[external kernel](#check-compilation-with-a-verified-kernel) can independently
check the exported theorem and its dependencies.

## Library coverage

The [toolchain report](docs/COVERAGE.md) covers every installed module. It separates
Lean bodies from [external calls](https://robertboy18.github.io/CertiLean/externals.html).
Each entry lists the proof and its conditions or the reason the checker stopped. You can
[search by function](https://robertboy18.github.io/CertiLean/search.html) or
[explore the call graph](https://robertboy18.github.io/CertiLean/graph.html).

| Library | What CertiLean checks |
| --- | --- |
| `Init` | Core definitions such as natural numbers, lists and arrays |
| `Std` | Library code including maps, time and HTTP |
| `Lean` | Functions in the [compiler, elaborator and tactics](docs/TOOLCHAIN.md#lean-itself) |
| `Lake` | [Compilation of the build tool](docs/TOOLCHAIN.md#lake-compilation-coverage) and [when build outputs can be reused](docs/TOOLCHAIN.md#lakes-decision-to-reuse-an-output) |
| Tools | Standalone programs such as the proof exporter and the Lean checker |

A Level 1 proof covers executions defined by the optimized semantics. For example,
a closure theorem that requires the exact number of arguments says nothing about
a call that supplies too few or too many. Look for a separate application theorem
when the caller uses partial application or applies a returned closure.

To check code in the compiler and build tool, start with one module from each.

```bash
lake exe certify --json --blockers Lean.Compiler.IR.Basic
lake exe certify --json --blockers Lake.Build.Trace
```

Each report lists the functions that received a certificate, the conditions on each proof
and the reasons for any failures. A certificate for a function in the compiler checks how
Lean compiled that function. Proving that the compiler translates every program correctly
would also require proving the compiler’s algorithms correct.

You can check a compiler function directly too. Run this in a plain Lean file.

```lean
import CertiLean
import Lean.Level

#certilean Lean.Level.Data.depth
```

The C model returns the depth stored in the input word, for every input.
[The compiler audit](audit/Compiler.lean) goes a step further. It proves that
the compiled external-declaration test returns `1` exactly for external declarations.
[The Lake audit](audit/Toolchain.lean) checks the conditions for reusing a saved output.

### How does this compare with CertiRocq?

| | [CertiRocq](https://github.com/CertiRocq/certirocq) | CertiLean |
| --- | --- | --- |
| Compiler | Its own compiler for Gallina | The compiler that ships with Lean |
| What gets proved? | A general theorem covers successful compilations under its hypotheses. | Lean checks a certificate for each compilation. One proof can cover every input to a function. |
| Where does the proof start? | A supported source program in Rocq | Optimized Lean at Level 1, the original Lean definition at Level 2 |
| How does it reach assembly? | CompCert carries the Clight result to assembly. | For supported calls we prove the entry point agrees with the function and check compilation with CompCert4Lean. |

[Compare the proof paths](https://robertboy18.github.io/CertiLean/compare.html).

## What does CertiLean add to bubble sort?

Suppose the compiler accidentally drops one of the two copies of `2`. The answer would
still be sorted. How do we know the program kept every element?

| | Before CertiLean | With CertiLean |
| --- | --- | --- |
| What we prove correct | The Lean definition of `bubbleSort` | The C that Lean emits for the same function |
| Example input | `[4, 2, 7, 2, 1]` | `[4, 2, 7, 2, 1]` |
| Output | `[1, 2, 2, 4, 7]` | `[1, 2, 2, 4, 7]` in the C memory model |
| For every list of `UInt32` values | The result is in order and contains every input value exactly as often. | For inputs built in the program’s initial memory, the modeled C terminates and returns the same sorted list. |

**There’s no length bound.** The [Lean proof](CertiLeanExamples/BubbleSort.lean) covers
empty lists, duplicates and lists of any length. CertiLean checks the compiler’s output
for both loops. We then prove that the optimized loops implement the Lean definition,
including when a list cell is shared and the code has to allocate a new one.
The C theorem uses the list runtime and initial memory specified in
[the entry proof](CertiLean/Tactic/Certify/Route/ListEntry.lean).

That gives us [`bubbleSortC`](CertiLeanExamples/BubbleSort/Correctness.lean), a Level 2
proof. Now the sorting guarantee follows in one line.

```lean
-- Transfer the Lean proof of sortedness and preservation of every occurrence to C.
#check bubbleSortC.ensures (post := fun xs ys => ys.Pairwise (· ≤ ·) ∧ ys.Perm xs) bubbleSort_correct
```

[`ensures`](CertiLean/Source/Claim/Transfer.lean) works for any input-output property
of a function with a total correctness certificate. [Run the example](#run-bubble-sort)
or see [the comparison all the way to x86-64](https://robertboy18.github.io/CertiLean/assembly.html).

### Run bubble sort

Save this as `RunSort.lean` at the root of your project. It imports the verified example.

<!-- example RunSort.lean -->
```lean
import CertiLeanExamples.BubbleSort.Correctness

open CertiLean.Examples.BubbleSort

-- Try any list. These commands evaluate the Lean definition.
#eval bubbleSort [4, 2, 7, 2, 1]
#eval bubbleSort []

-- The first theorem connects Lean to C. The second says what C guarantees.
#check bubbleSortC
#check sortedPermutationC
#print axioms sortedPermutationC
```

<!-- example build.sh -->
```sh
lake update certiLean
lake build @certiLean/CertiLeanExamples.BubbleSort.Correctness
lake env lean RunSort.lean
```

The two results are `[1, 2, 2, 4, 7]` and `[]`. The theorem `sortedPermutationC` covers
every list. The last line lists `propext`, `Classical.choice` and `Quot.sound`.

### Check your own implementation

Save this as `BubbleSort.lean`. It works on lists of any length.

<!-- example BubbleSort.lean -->
```lean
import CertiLean

-- Compare adjacent values. Equal values stay in their original order.
def outOfOrder (a b : UInt32) : Bool := a > b

-- Emit the smaller value and carry the larger one to the next comparison.
def bubblePass (a : UInt32) : List UInt32 → List UInt32
  | [] => [a]
  | b :: rest =>
    if outOfOrder a b then b :: bubblePass a rest
    else a :: bubblePass b rest

-- Run one pass per input element. Each pass settles another value on the right.
def bubbleSort (xs : List UInt32) : List UInt32 :=
  xs.foldl (fun ys _ =>
    match ys with
    | [] => []
    | a :: rest => bubblePass a rest) xs

#eval bubbleSort [4, 2, 7, 2, 1]
```

**Output** `[1, 2, 2, 4, 7]`. Now append these lines and run `lake env lean BubbleSort.lean`.

<!-- example check-sort.lean -->
```lean
-- Each command checks one definition and displays the result.
#certilean outOfOrder
#certilean bubblePass
#certilean bubbleSort
```

Look for **Optimized Lean → C** on the loops and **Lean source → C** on the comparison.
A Level 1 proof can already cover recursive calls, allocation, reuse and reference counts.
The Level 2 theorem for `outOfOrder` also rules out a mistake in an earlier optimization.
To get the same guarantee for the full sort, we also prove how the
[generated loops](CertiLeanExamples/BubbleSort/Body.lean) read, share and update cells.
The [general list lemmas](CertiLean/EndToEnd/Claim/TaggedList/Sweep.lean) then cover
the recursion for all input lengths. These proofs supply the part of Level 2 that `#certilean bubbleSort` leaves open.

Try `#certilean f` after a definition of your own. If the command stops, it tells you
where and why. [Reading a verdict](docs/COVERAGE.md#reading-a-verdict) explains the input
and runtime conditions.

### Use the certificate in another proof

When the left value is larger, the comparison should tell the loop to swap the pair.
Append this to `BubbleSort.lean` and run `lake env lean BubbleSort.lean` again.

<!-- example returns.lean -->
```lean
open CertiLean.EndToEnd

/-- Whenever the left value is larger, the compiled comparison returns 1 (true). -/
theorem swapWhenLarger (a b : UInt32) (h : a > b) :
    Returns outOfOrder.certified.program outOfOrder.certified.function
      [.uint32 a, .uint32 b] (.uint8 1) := by
  certified_run
  simp [outOfOrder, h]
  rfl
```

`certified_run` applies the generated theorem about the C return value. The remaining
goal is about the Lean comparison, so we can use the hypothesis `h`.

[`Returns`](CertiLean/EndToEnd/Returns.lean) gives a returning execution.
[`TotalCorrect`](CertiLean/Source/Claim.lean) covers every execution from a represented
input. The last line of the report lists the axioms used across the checked claims.

## How often can `certified_decide` replace `native_decide`?

`certified_decide` proved every sampled goal at **290 of 344 locations**.
Lean proved those goals directly without relying on a compiled C result.
Some locations have additional goals outside the sample. On the
296 individual goals all three tactics solved, median times were **8.70 ms** for
`native_decide`, **86.71 ms** for `certified_decide` and **86.35 ms** for
`certified_decide +fast`. The tradeoff is an independently checkable proof.

[Results by project and timings](audit/decide/native/results.md) · [Independent checks](audit/comparator/README.md) · [Proof paths and limitations](docs/GUIDE.md#what-does-certified_decide-prove)

<details>
<summary>Replacement rates by project</summary>

![Share of sampled native_decide uses replaced in each project](audit/decide/native/replacement.svg)

</details>

![Time to prove the same goals with native_decide and CertiLean](audit/decide/native/timing.svg)

## Explore CertiLean

- [Run bubble sort](https://robertboy18.github.io/CertiLean/start.html#sort), [verify an HTTP retry rule](https://robertboy18.github.io/CertiLean/start.html#retry) or [check a floating-point sum](https://robertboy18.github.io/CertiLean/start.html#float).
- [Follow a proof through the compiler](https://robertboy18.github.io/CertiLean/how.html) or [see what reaches assembly](https://robertboy18.github.io/CertiLean/assembly.html).
- [Read the full guide](docs/GUIDE.md) for example code, proof techniques, build commands and benchmarks.

## Contributing

If you try this on your own Lean code and it fails, I’d love to see the smallest
example you can come up with. Open an [issue](https://github.com/Robertboy18/CertiLean/issues)
with the definition and the checker output. A small example often points to a
missing proof that affects a whole family of functions.

See the [project verification plan](docs/PROOF_PLAN.md), [roadmap](docs/ROADMAP.md), [toolchain specifications](docs/TOOLCHAIN.md) and [issue log](docs/ISSUES.md).
See [CONTRIBUTING.md](CONTRIBUTING.md) for the checks to run.

## AI usage

I used AI tools extensively to build CertiLean. Lean’s kernel checks the
proofs, and the standard audit allows only `propext`, `Classical.choice` and
`Quot.sound`. A few tests deliberately break these rules to check that the tool
catches them. [What we trust](docs/TRUST.md) covers the models, external contracts
and the extra axiom in the optional `+native` mode.

## License

- **The library and the assembly package:** Apache-2.0 (`LICENSE`, `packages/Asm/LICENSE`), copyright Robert Joseph George.
- **`CertiLean/CompCert/V318`:** the thirteen files that transcribe CompCert’s dual-licensed definitions are
  LGPL-3.0-or-later.
- **Two files of the assembly package** adapt CompCert4Lean code that is under CompCert’s INRIA Non-Commercial License
  Agreement, so they are under that agreement too (`LICENSES/LicenseRef-INRIA-NC-CompCert.txt`, educational, research
  or evaluation use only):
  - `packages/Asm/CertiLeanAsm/ClightAsm.lean`, a proof of `Driver/Compiler.lean`;
  - `packages/Asm/CertiLeanAsm/Entry/Switch.lean`, the switch compilation of `Prototype/RuntimeHelpers.lean`.
- **CompCert4Lean** isn’t part of this repository. Its LICENSE puts its authors’ own work under MIT and keeps
  CompCert’s non-commercial terms for its compiler passes (`Backend`, `Cfrontend`, `Driver`, `X86`, apart from the
  modules CompCert dual-licenses), `Allocator/` and the CompCert-derived parts of `Prototype/`. So building the
  assembly package is for educational, research or evaluation use only.
- **`NOTICE`** lists the files under each license and credits CompCert, CompCert4Lean and Lean, and `LICENSES/` has
  the texts.

This repository comes with no warranty, and I take no responsibility for how it’s used. I’m just trying to verify the
compiler :)
