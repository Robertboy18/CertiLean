# CertiLean — Verifying Lean’s compiler in Lean

[Website](https://robertboy18.github.io/CertiLean/) · [Use it in your project](#use-certilean-in-your-project) · [Bubble sort](#what-does-certilean-add-to-bubble-sort) · [HTTP retry rule](#carry-a-retry-rule-from-lean-to-c) · [FloatLib](#a-floatlib-example) · [Lean API](https://robertboy18.github.io/CertiLean/api.html) · [Search](https://robertboy18.github.io/CertiLean/search.html) · [Call graph](https://robertboy18.github.io/CertiLean/graph.html) · [Contribute](CONTRIBUTING.md)

**Does the C that Lean generates still do what your Lean code says?**
CertiLean checks the compiler’s output one function at a time. Lean’s kernel checks
the proofs. Our goal is to cover any Lean program from source to machine code.

- **Verify the compiler’s output.** For every function in our [census of Lean’s core and standard libraries](https://robertboy18.github.io/CertiLean/progress.html), we proved that modeled C can match optimized Lean under each theorem’s conditions.
- **Check your code with `#certilean f`.** Get kernel-checked theorems, their scope and the axioms used in one Infoview message.
- **Replace most sampled uses of `native_decide`.** In our [public benchmark](#how-often-can-certified_decide-replace-native_decide), `certified_decide` proved every goal at 290 of 344 uses without trusting the native result.
- **Carry Lean proofs through compilation.** A [source-to-C proof](#what-does-certilean-add-to-bubble-sort) lets you transfer properties like sortedness to the compiled program.
- **Follow selected calls to [x86-64 assembly](#lean-source--assembly).** CompCert4Lean connects checked C programs to modeled assembly. Automating this for arbitrary programs is a goal.

## Check your own function

[Add CertiLean to your project](#use-certilean-in-your-project). Put `import CertiLean`
with your imports. After your definition, write one command with its name.

```lean
#certilean f
```

Put your cursor on the command in Lean’s Infoview. You’ll see the guarantees proved,
the theorem names and the axioms they use. Hover over a theorem to inspect its type and
conditions. If certification fails, the error tells you where it stopped.

- **Level 1 · Optimized Lean → C** means the modeled C can match each terminating run of the optimized function.
- **Level 2 · Lean source → C** means the modeled C terminates and returns the Lean result on the inputs the theorem covers.
- **Level 3 · Lean source → assembly** says `not run` here. It needs a separate entry point and a compilation proof.
- **Axioms** lists the logical dependencies of the proofs. The theorem can still require conditions on memory, callbacks or the runtime.

**What if my function calls a `partial def` or an `opaque` declaration?**
Lean can run code whose body its logic cannot unfold. CertiLean can still check
optimized Lean against C at Level 1. If a Level 2 proof or `certified_decide` needs
to know what that call returns, it generally needs a [proved equation or specification](#partial-and-opaque-definitions).

A direct Level 2 proof can skip a separate Level 1 theorem. If the checker stops,
read the phase and reason first. For local compiler bodies, the command also lists
the operations the module checker could not handle. A failure before recording a
body can leave no operations to list.

`#eval` runs an example. `#certilean` checks the compilation without asking for sample inputs.
You can use the generated theorems directly in later proofs. [See a real Infoview report](#certify-a-lean-function). To check an existing file without editing it, import its
module and CertiLean in a new file and write `#certilean MyNamespace.f`.

**Using Claude Code or Codex?** Point it at the [CertiLean skill](.claude/skills/certilean/SKILL.md)
and ask “Certify my function in this project. Show me the checked theorems, their
conditions and the axioms used. Keep my implementation unchanged.”

<!-- census -->

**Compiler verification · Lean 4.37.0 · Census at [ce8b9dcdd8](https://github.com/Robertboy18/CertiLean/commit/ce8b9dcdd8d95287170bbc5478918010c8941556)**

| Proof | What Lean checked | Coverage |
| --- | --- | --- |
| Level 1 · Optimized Lean → C | Each terminating run of optimized Lean has a matching run in the C model under the theorem’s conditions. | Every function in the census |
| Level 2 · Lean source → C | The C terminates and returns the result of the original Lean definition on every input the proof covers. | [A subset of the census](https://robertboy18.github.io/CertiLean/source.html) |
| Level 3 · Lean source → assembly | The compiled entry returns the expected result in the x86-64 model. | [Selected calls](https://robertboy18.github.io/CertiLean/assembly.html) |

<!-- /census -->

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

## Which parts of Lean did we check?

| Library or tool | What it contains | Coverage |
| --- | --- | --- |
| `Init` | Lean’s core library, including natural numbers, lists and arrays | Published census |
| `Std` | The standard library, including maps, time and HTTP | Published census |
| `Lean` | The elaborator, tactics and compiler implementation | Separate run with `--library Lean` |
| `Lake` | Lean’s build tool | Separate run with `--library Lake` |

The [published census](docs/COVERAGE.md) tracks a fixed set of functions in `Init` and `Std`. It excludes names without
a declaration or code of their own. Some proofs require particular memory states or
callbacks that behave correctly. [Look up a function](https://robertboy18.github.io/CertiLean/search.html)
to see its conditions.

To check code in the compiler and build tool, start with one module from each.

```bash
lake exe certify --json --blockers Lean.Compiler.IR.Basic
lake exe certify --json --blockers Lake.Build.Trace
```

Each report lists the functions that received a certificate, the conditions on each proof
and the reasons for any failures. A certificate for a function in the compiler checks how
Lean compiled that function. Proving that the compiler translates every program correctly
would also require proving the compiler’s algorithms correct.

### How does this compare with CertiRocq?

| | [CertiRocq](https://github.com/CertiRocq/certirocq) | CertiLean |
| --- | --- | --- |
| Compiler | Its own compiler for Gallina | The compiler that ships with Lean |
| What gets proved? | A general theorem covers successful compilations under its hypotheses. | Lean checks a certificate for each compilation. One proof can cover every input to a function. |
| Where does the proof start? | A supported source program in Rocq | Optimized Lean at Level 1, the original Lean definition at Level 2 |
| How does it reach assembly? | CompCert carries the Clight result to assembly. | For supported calls we prove the entry point agrees with the function and check compilation with CompCert4Lean. |

Checking the compilation of the compiler’s own functions would tell us how their C behaves.
Proving that the compiler preserves every input program’s meaning is a different theorem.
[Compare the proof paths](https://robertboy18.github.io/CertiLean/compare.html).

[Coverage plot](#how-far-does-it-get-on-init-and-std) · [Find a function](https://robertboy18.github.io/CertiLean/progress.html) · [Replace `native_decide`](#what-does-certified_decide-prove)

## What does CertiLean add to bubble sort?

Suppose the compiler accidentally drops one of the two copies of `2`. The answer would
still be sorted. How do we know the program kept every element?

| | Before CertiLean | With CertiLean |
| --- | --- | --- |
| What we prove correct | The Lean definition of `bubbleSort` | The C that Lean emits for the same function |
| Example input | `[4, 2, 7, 2, 1]` | `[4, 2, 7, 2, 1]` |
| Output | `[1, 2, 2, 4, 7]` | `[1, 2, 2, 4, 7]` in the C memory model |
| For every list of `UInt32` values | The result is in order and contains every input value exactly as often. | The modeled C terminates and returns that same list, even when the compiler reuses memory. |

**There’s no length bound.** The [Lean proof](CertiLeanExamples/BubbleSort.lean) covers
empty lists, duplicates and lists of any length. CertiLean checks the compiler’s output
for both loops. We then prove that the optimized loops implement the Lean definition,
including when a list cell is shared and the code has to allocate a new one.

That gives us [`bubbleSortC`](CertiLeanExamples/BubbleSort/Correctness.lean), a Level 2
proof. Now the sorting guarantee follows in one line.

```lean
-- Transfer the Lean proof of sortedness and preservation of every occurrence to C.
#check bubbleSortC.ensures (post := fun xs ys => ys.Pairwise (· ≤ ·) ∧ ys.Perm xs) bubbleSort_correct
```

[`ensures`](CertiLean/Source/Claim/Transfer.lean) works for any input-output property
of a function with a total correctness certificate. [Run the example](#run-bubble-sort)
or see [the comparison all the way to x86-64](#down-to-assembly).

## Run bubble sort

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

Keep `lake-manifest.json` to record the revision Lake resolved for `main`. You can
also put a full commit hash in place of `main`.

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

### Carry a retry rule from Lean to C

Suppose a client retries HTTP status `429` and all server errors. In `Retry.lean`,
prove the rule about the Lean function first.

<!-- example Retry.lean -->
```lean
import CertiLean

def retryable (status : UInt16) : Bool :=
  status == 429 || (500 ≤ status && status < 600)

theorem retryServerError (status : UInt16) (lo : 500 ≤ status) (hi : status < 600) :
    retryable status = true := by
  simp [retryable, lo, hi]
```

Now append a proof about the C call. Run `lake env lean Retry.lean`.

<!-- example retryC.lean -->
```lean
#certilean retryable

open CertiLean.EndToEnd

example (status : UInt16) (lo : 500 ≤ status) (hi : status < 600) :
    Returns retryable.certified.program retryable.certified.function
      [.uint16 status] (.uint8 1) := by
  certified_run
  rw [retryServerError status lo hi]
  rfl
```

`certified_run` applies the checked return theorem to this call. It leaves just the
result to prove, so we can reuse `retryServerError`. For the concrete status `429`,
`certified_run` closes the corresponding goal on its own.

The [full example](CertiLeanExamples/Retry.lean) also finds the first retry with
`List.find?` and counts retries with `List.foldl`. For the predicate we get a Lean
source → C theorem. For the two list traversals we get compiler IR → C proofs.
We can check a concrete batch with `certified_decide` while the general source → C
proofs for the traversals remain open.

### Prove a property of the compiled program

Toggling a set of bits twice restores the original word. Here the C result is specified
directly as `flags`. One proof covers all 2⁶⁴ choices of the two inputs. Save this as
`Flags.lean` and run `lake env lean Flags.lean`.

<!-- example Flags.lean -->
```lean
import CertiLean

open CertiLean.EndToEnd

/-- Toggle the selected flags twice. -/
def toggleTwice (flags mask : UInt32) : UInt32 :=
  (flags ^^^ mask) ^^^ mask

#certilean toggleTwice

/-- The C call restores every word for every choice of flags. -/
theorem toggleTwiceC (flags mask : UInt32) :
    Returns toggleTwice.certified.program toggleTwice.certified.function
      [.uint32 flags, .uint32 mask] (.uint32 flags) := by
  certified_run
  simp [toggleTwice, UInt32.xor_assoc]

#assert_axioms toggleTwice.certified.total toggleTwiceC
```

`certified_run` reduces the C claim to a question about Lean. The XOR identity finishes
the proof. Change the second XOR to an OR and that identity no longer holds.

<details>
<summary>How do I certify code that takes a function as an argument?</summary>

Consider a function that calls its argument twice. First certify both functions, then
put their certificates together. Try this in a separate `Callbacks.lean`.

<!-- example Callbacks.lean -->
```lean
import CertiLean

open CertiLean CertiLean.EndToEnd

def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

def succNat (x : Nat) : Nat := x + 1

certilean_everywhere twice
certilean_everywhere succNat

noncomputable abbrev files : List CallbackFile :=
  [.of twice.certified.input twice.certified.certified_in twice.certified.certifies_built,
   .of succNat.certified.input succNat.certified.certified_in succNat.certified.certifies_built]

theorem composed (gives : Source.Model.ForeignAnswers) : CallbackFile.Runs files gives :=
  CallbackFile.runGraphs _ gives (by kernel_rfl)

#assert_axioms composed
```

[`CallbackFile.runGraphs`](CertiLean/Tactic/Certify/Built/CallbackFiles.lean) checks
that each required callback has a certificate. It constructs a common C program and
proves the calls agree with terminating, well-typed compiler IR executions on every
supported argument graph using those callback names. This proof starts at the compiler
IR. It leaves the Lean source and termination questions open.

</details>

### A FloatLib example

Which bits should a floating-point sum return through Lean’s bit API? For **every pair
of binary64 values**, the [FloatLib bridge](packages/Float/README.md) proves agreement
between the modeled operation and FloatLib addition after canonicalizing NaNs.
The inputs and the result cross that boundary. This statement concerns the modeled bits.
It leaves hardware conformance and exception flags open. The package also proves results
for binary32 and [AArch64 floating-point instructions](packages/Float/README.md#aarch64).

<details>
<summary>Check the FloatLib theorem in Lean</summary>

The bridge is an optional package. In a [CertiLean checkout](#certify-a-lean-function),
save this as `packages/Float/CheckSum.lean`.

<!-- example CheckSum.lean -->
```lean
import CertiLean
import CertiLeanFloat

open CertiLean CertiLean.IEEE FloatLib.Floats
open CertiLean.CompCert.V318

/-- Addition through the C bit API agrees with FloatLib on all binary64 inputs. -/
theorem checkSum64 (x y : Binary64) :
    Concrete.FloatFormat.canonical
      (Concrete.FloatFormat.add (Binary64.canonical x) (Binary64.canonical y)) =
    Binary64.canonical (x + y) :=
  Binary64.export_binary Concrete.Binary64.model_add x y _ (Binary64.decode_add x y)

#assert_axioms checkSum64
```

<!-- example float.sh -->
```sh
cd packages/Float
lake build
lake env lean CheckSum.lean
```

The check reports one theorem within Lean’s three standard axioms. See
[`export_binary`](packages/Float/CertiLeanFloat/Export.lean) to reuse the argument for
another operation.

</details>

## Certify a Lean function

The short form `#certilean f` displays the evidence. The lower-level command `certilean f` creates the same declarations with a brief audit message. Use one form per function.

Want to try CertiLean without changing a project? With [elan](https://github.com/leanprover/elan) installed, run

```sh
git clone https://github.com/Robertboy18/CertiLean.git
cd CertiLean
lake build
```

Save this as `First.lean` in the repository root.

<!-- example First.lean -->
```lean
import CertiLean

def addOne (x : UInt32) : UInt32 := x + 1

example : addOne 4294967295 = 0 := by decide

#certilean addOne
```

Run `lake env lean First.lean`. The line with `by decide` checks one input in Lean.
The command `#certilean addOne` gives this report in Infoview.

<!-- example Infoview.txt -->
```text
addOne · under the conditions of each theorem
Level 1 · Optimized Lean → C   no separate refinement theorem
Level 2 · Lean source → C   proved by addOne.certified.total
Level 3 · Lean source → assembly   not run (requires a separate compilation proof)
C computation   addOne.certified.computes
Return   addOne.certified.returns
Axioms   propext, Classical.choice, Quot.sound
```

If you [look at the C](https://robertboy18.github.io/CertiLean/#example), the addition
has become a call to `lean_uint32_add` in `lean.h`. The theorem `addOne.certified.total`
says that for **every** `UInt32`, the call in our C semantics terminates and returns
the word representing `addOne x`. So we get the wraparound case for free. :)

<details>
<summary>What does the theorem actually say?</summary>

Add this [statement from the test suite](tests/CertiLeanTest/Certify/Calls.lean) to `First.lean`.

```lean
open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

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
    F -. Level 2 .-> P
    P --> E[Check the entry and compilation]
    E --> A[x86-64 assembly model]
    F -. Level 3 .-> A
```

`#certilean f` records the compiler’s impure LCNF for `f` and reconstructs the C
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
| **Level 1 · Optimized Lean → C** (`refines`) | Clight can match each execution of Lean’s final intermediate representation, impure LCNF, and reach a related state. | Earlier passes, including the hypothetical optimizer bug, and whether the IR runs at all. |
| **Level 2 · Lean source → C** (`total`) | Every Clight execution from a represented input terminates and returns the value of the Lean definition. The `addOne` proof would rule out that bug. | Compiling that C and running it on a machine, with enough memory and stack. |
| **Level 3 · Lean source → assembly** ([`CertiLean.computes`](packages/Asm/CertiLeanAsm/Computes.lean)) | For a supported call with a return proof, checked entry and successful compilation, the x86-64 model terminates with the encoded Lean result and an empty trace. | Printing, assembling, linking and running a binary. |

A proof about one compilation can connect its endpoints
without proving each compiler pass correct for every program. Here **C** means the
Clight model of the emitted code. See [what we trust](#what-is-trusted) for the text
comparison, lowering and runtime assumptions.

[Partial correctness](CertiLean/Source/Claim.lean) is a separate property. It says
that a run which returns meets its specification. A proof of that property in
the source model alone says nothing about the generated C or termination.

## How do I read a result?

Green means at least Level 1. The [coverage chart](https://robertboy18.github.io/CertiLean/progress.html#plot-coverage)
shows where the proof also covers the original Lean definition. Assembly proofs apply to
specific entry points and have separate compilation checks.

Compare [`Char.isDigit`](https://robertboy18.github.io/CertiLean/coverage/Init/Data/Char.html#Char.isDigit)
with [`Array.allDiff`](https://robertboy18.github.io/CertiLean/coverage/Init/Data/Array.html#Array.allDiff).
For the character test, look for the result about the Lean definition. For the array function,
check what the caller must guarantee about memory and callbacks.

[All verdicts and exclusions](docs/COVERAGE.md) · [Find a function](https://robertboy18.github.io/CertiLean/names/A.html) · [Download the census](https://robertboy18.github.io/CertiLean/census.tsv)

<details>
<summary>How do conditions affect the result?</summary>

For `xs.map f`, a proof about the loop can rely on `f` working correctly.
[`RefinesOverWorlds`](CertiLean/EndToEnd/Closing/Closure/Everywhere.lean) gives a second way
to use such a proof. The callbacks must come from a set of certified functions in the same
program, and the calls must meet their runtime, memory and argument conditions.
[The trust inventory](docs/TRUST.md#premises) lists the full requirements.

For many functions on big numbers, arrays or strings the model permits every result allowed
by a runtime contract. Applying that proof to an [installed runtime](docs/TRUST.md#applying-a-claim-to-the-installed-runtime)
requires checking that the runtime implements that contract.

</details>

## What does `certified_decide` prove?

Try replacing `native_decide` with `certified_decide`. Lean’s kernel checks the proof.
It proved every sampled goal at **290 of 344 uses** in
[the public benchmark](audit/decide/native/results.md#replacement-by-project).
Some uses have several goals. We tried it on 350 goals that `native_decide` proves
in the tests of Lean and Mathlib and in 31 other public projects. Two of them are false for their
Lean definitions, and 36 compute with partial or opaque operations, for which Lean states no
equation, so we know of no proof. `certified_decide` proves **296 of the other 312 (95%)**. 108 of
the 312 come from the tests of Lean and Mathlib. It also proves 116 of the 116 goals that count in
Lean’s own tests of `native_decide`, on which we developed it. No proof uses an axiom beyond Lean’s
standard three.

![Proofs of eligible goals by tactic and how the default tactic found its proofs](audit/decide/native/goals.svg)

We ran `native_decide`, `certified_decide` and `certified_decide +fast` on the same
processor for each goal at [`3c2cfc2aab`](audit/decide/native/results.md). We also forced
the compiler path with `(share := 0)` to measure it separately.

**None of these 378 proofs needed the C code.** 34 goals are in both groups and count once here.
The kernel evaluated 219 of the decisions directly, 71 took symbolic evaluation and 88 took rewriting.
We can also isolate the compiler check. Used alone it proves 128 of the 312 public goals.
[How the decision proof works](docs/COVERAGE.md#how-the-decision-proof-works).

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

### Partial and opaque definitions

Lean treats an ordinary `partial def` as opaque in proofs. An `opaque` declaration
also hides its implementation from the logic. Running the compiled code gives
an answer, but that alone cannot prove that the Lean definition returns it.

A theorem about the operation can supply the missing step. For example,
`certified_decide` uses proved equations to [evaluate supported loops](tests/CertiLeanTest/Decide/Symbolic.lean).
For your own code, you can also prove termination or use
[`partial_fixpoint`](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/)
where applicable to get equations for reasoning about recursion.

In our [public benchmark](audit/decide/native/results.md#goals-that-do-not-count),
25 uses needed facts about `partial def` and 11 about other opaque operations.
For example, Lean 4.37.0 provides no unfolding equation for the JSON parser loop
`Lean.Json.Parser.anyCore`. Closing that gap may require a change to Lean’s
standard library. Our [proposed JSON change](audit/decide/lean-4.37-json/README.md)
illustrates what the library could provide.

[Inspect the compiler proof and tune the search](docs/COVERAGE.md#how-the-decision-proof-works)
or [follow a supported entry to assembly](#lean-source--assembly).

[Try the replacements in Comparator](audit/comparator/README.md). On Lean 4.37.0, all six checkers
accepted [all 122 proofs](audit/comparator/results.json) of the default mode, and all 122 of
`+fast`, for 116 Lean test goals and six goals from five public projects, against statements proved
independently. Try `tree` for balanced trees, `ack` for nested recursion or `11773-0` for array
folds.

### How often can `certified_decide` replace `native_decide`?

**We replaced 290 of 344 sampled uses (84.3%).** Of the 54 remaining uses,
36 rely on partial or opaque operations with no known proof for these goals,
14 failed proof search and two hit the time limit. The last two propositions
are [false under their Lean definitions](audit/decide/native/results.md#goals-that-do-not-count).
A sound replacement must reject them.

Comparator checks the proofs we export. It does not measure how often the tactic finds one.

A use counts only when every sampled goal at the same location succeeds. We count
all sampled uses here, including those with a false goal or a partial definition.
The sample covers selected files. Results can vary even between uses in the same project.

![Share of sampled native_decide uses replaced in each project](audit/decide/native/replacement.svg)

<details>
<summary>Breakdown by goal, including the examples held out from development</summary>

The table leaves out [goals that are false or have no known proof](audit/decide/native/results.md#goals-that-do-not-count).

| Goals | `decide +kernel` | `certified_decide` | `certified_decide +fast` | `certified_decide (share := 0)` |
| --- | ---: | ---: | ---: | ---: |
| Public goals | 216 / 312 | 296 / 312 | 296 / 312 | 128 / 312 |
| First 92 public goals | 61 / 88 | 82 / 88 | 82 / 88 | 41 / 88 |
| of these, outside Lean and Mathlib | 42 / 55 | 49 / 55 | 49 / 55 | 17 / 55 |
| The other 258 public goals | 155 / 224 | 214 / 224 | 214 / 224 | 87 / 224 |
| of these, 157 never used to develop the tactic | 96 / 136 | 129 / 136 | 129 / 136 | 34 / 136 |
| Lean’s own tests | 33 / 116 | 116 / 116 | 116 / 116 | 116 / 116 |

The 350 goals come from 344 uses of `native_decide`, and `certified_decide` proves every measured
goal of 290 of them. It proves every goal that `decide +kernel` proves, and 147 more
across both samples, with 80 additional public goals and 67 others from Lean’s own tests.
It looks for a proof in Lean first and then tries to certify the compiled C.
`+fast` leaves out the C. With `(share := 0)` every proof goes through the C, so the last column shows
what certified C proves alone.

The [public goals](audit/decide/README.md#the-goals) keep their files’ options.
We developed the tactic on the first 92, some of the next 60 and Lean’s own tests.
Of the 157 never used in development, 136 are eligible. The default tactic proved 129
of them. Many share a source file with development examples.

</details>

### How much time does the proof take?

[See every project and its timings](audit/decide/native/results.md#replacement-by-project).
On the **296 public goals** all three tactics solved, median elapsed time was **8.70 ms**
with `native_decide`, **86.71 ms** with `certified_decide` and **86.35 ms** with `+fast`.
The median final kernel check took 0.34 ms for `certified_decide`. We measured the tactic
and final check together, excluding imports and unsuccessful attempts.

The default tactic was faster than `native_decide` on 3 of those 296 goals.
For example, it proved `countdown 100000000 = 0` by induction in **25 ms**.
The native evaluation took **14.10 s** on the same processor. An induction proof can
skip the loop entirely.

Median **CPU time** was 10.0 ms with `native_decide`, 89.3 ms with `certified_decide` and
90.0 ms with `+fast`. This includes CPU time spent in child processes.

![Cumulative CPU times for the same 296 solved goals](audit/decide/native/timing.svg)

Half of the 296 proofs of public goals take at most 0.089 s of CPU time, nine in ten at most 2.3 s,
and all at most 165 s. See [every run](audit/decide/native/results.md#every-goal), including
[the cost of failures](audit/decide/native/results.md#cost). The benchmark and Comparator
results refer to the revisions in their reports.

We also timed [45 public goals from nine projects](audit/decide/native/paired.md) in
fresh Lean processes. All three tactics solved all 45. The median **elapsed time** for
the tactic and final kernel check was **8.41 ms** with `native_decide`,
**75.87 ms** with `certified_decide` and **76.34 ms** with `+fast`.
We excluded imports. This sample includes 25 held-out goals from the same files.

![Elapsed time against native_decide on matched goals by proof route](audit/decide/native/paired.svg)

The default tactic proved 29 goals by direct evaluation, 14 by symbolic evaluation and two by rewriting.
Both certified modes stopped on all eight separate JSON controls at partial definitions.

The Init and Std census above counts individual functions. The [decision procedure results](docs/COVERAGE.md#decision-procedures)
count whole goals separately.

<a id="down-to-assembly"></a>

## Lean source → assembly

Should the sort swap two neighboring values? For **every** pair of `UInt32` values
`a` and `b`, the [compiled comparison](packages/Asm/CertiLeanAsm/Witness/Comparison.lean)
terminates without external events and returns `1` if `a > b` and `0` otherwise.
In particular, equal values stay in place.

Each pair determines an entry point with the two arguments embedded. One symbolic proof
checks that every entry compiles to x86-64 and has the behavior above. The
[proof for the entire sort](CertiLeanExamples/BubbleSort/Correctness.lean) reaches C.
The assembly proof covers the comparison. Assembling and linking a binary are separate steps.

<details>
<summary>How the assembly proofs work, including 64-bit results</summary>

The [assembly package](packages/Asm/README.md) uses [CompCert4Lean](https://github.com/fanlong/compcert4lean).
CertiLean models CompCert 3.18’s Clight. CompCert4Lean and
[Meta’s Lean CompCert](https://github.com/facebookresearch/lean-compcert) both port CompCert 3.17.
For a successful translation in the closed model,
[`Lockstep.lockstep`](packages/Asm/CertiLeanAsm/Lockstep.lean) proves that each Clight step has
a matching step in CompCert4Lean.
The proof ends at the behavior of the x86-64 assembly program. Printing, assembling and linking
that program are outside the proof. `certified_decide +native` trusts them for one run.

- [`CertiLean.computes`](packages/Asm/CertiLeanAsm/Computes.lean) takes a proof of the function’s return value,
  checks on the entry and initial state, and successful translation and compilation. For a supported
  integer result up to 32 bits, the only assembly behavior is termination with the encoded value of
  `f a` and an empty trace. A [witness](packages/Asm/CertiLeanAsm/Witness/Computes.lean) discharges these
  premises for a particular call. `computesEvery` still requires successful compilation at each argument.
- [`wide_witness`](packages/Asm/CertiLeanAsm/Wide.lean) proves a full 64-bit result for a supported
  `UInt64`, `USize` or tagged `Nat` call. Two compiled entries make the same call. Each returns
  one half of the word. For [`addLong 2000000000`](packages/Asm/CertiLeanAsm/Witness/ComputesCalls.lean),
  the two halves give `705032704 + 1 × 2^32 = 5000000000`.
- [`CertiLean.headline`](packages/Asm/CertiLeanAsm/Headline.lean) starts from a checked run at fixed arguments.
  It proves the assembly returns the checked word. Relating that word to `f a` requires a separate proof.
- `CertiLean.Lockstep.clightAgrees` connects the two Clight semantics. The
  [emitted C path](packages/Asm/CertiLeanAsm/FrontEnd/Emitted.lean) also checks reader coverage and agreement
  at RTL, and uses the full C compiler (`transf_c_program`).
- **Assembly examples.** The [assembly package](packages/Asm/README.md) includes proofs for individual
  calls and families of inputs. [Coverage](https://robertboy18.github.io/CertiLean/progress.html#assembly-coverage)
  distinguishes worked examples from the inventory of assembly targets.
- [Open work](docs/ROADMAP.md) includes external calls such as `malloc`, general heap objects
  and returning a full 64-bit word in one assembly execution.

</details>

### Optional assembly packages

The ordinary build skips these packages. They answer different questions.

- **Can a verified compilation support a real run?** In `packages/Asm/`, import
  [`CertiLeanAsm.Native`](packages/Asm/README.md#certified_decide-native). The extension
  `certified_decide +native` checks the CompCert4Lean compilation, then runs
  the executable once. It adds one axiom for the observed exit status,
  `<root>.native.observed`. This also trusts the printer, assembler, linker,
  loader and processor. [The timing data](audit/decide/native/results.md#certified_decide-native)
  include the cost of checking compilation.
- **Can we use Meta’s Lean CompCert?** [`packages/MetaAsm/`](packages/MetaAsm/README.md) connects to it, given a matching
  C entry and a checked compilation. Generating that evidence is open.
- **What does a compiled float operation compute?** [`packages/Float/`](packages/Float/README.md) relates `Float` and `Float32`
  in our C model to the numbers of [FloatLib](https://github.com/lean-dojo/FloatLib), and to models of scalar SSE
  and [AArch64](packages/Float/README.md#aarch64) instructions with their default settings. That a processor follows this model is trusted there.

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

## How it compares

One way to approach this problem is to choose a source language and prove once
that compilation preserves behavior for every program the compiler accepts.
[LeanExe](https://github.com/exaspec/leanexe) does this for a first-order subset
of Lean. CertiLean works with the compiler that ships with Lean and checks each compilation separately. The [comparison](docs/COMPARISON.md)
lays out the proof boundaries for LeanExe, CertiLean, MetaRocq and CertiRocq.

## What would this let us do?

Today a theorem like `notContinuation.certified.total` lets us carry a specification
for a byte test over to the modeled C call. To make the same promise about a parser we
ship, we need the guarantee for the whole program, from input to output. That includes
how the runtime manages memory and how assembly becomes a running binary.

For code that starts or waits for a task, a proof about the calling thread under the
[modeled interleavings](docs/TRUST.md#other-threads) leaves open what the task computes.
The [roadmap](docs/ROADMAP.md) describes the work on external calls, linked programs
and assembly.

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
  the working directory, `tests/`, the toolchain’s `src/lean/lake/` and `src/lean/`, then
  `LEAN_SRC_PATH`. This includes project source directories such as `src/`. For example, run
  `lake exe certify --json --blockers Init.Data.Option.Basic` from the repository root.
- `--functions FILE` selects one name per line. Use the names from the plain report.
  You can also list a compiler-generated helper by its name from the defining module’s
  `--json --blockers` auxiliary list. It gets a function row with the usual checks and linked
  retries. An empty list, unknown name or ambiguous name is an error. Add `--members` when other
  functions pass the listed ones as callbacks: then a function that applies no closures also gets the
  theorem that it can be [one of the certified callbacks](docs/COVERAGE.md#reading-a-verdict).
- `python3 scripts/run_census.py DIR` certifies all modules of Init and Std side by side and writes
  `DIR/<Module>.json` for each. Use `--library Lean` or `--library Lake` to measure one of those
  libraries in its own directory. Use `--modules FILE` for a custom list, one name per line. The longest modules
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
  package builds on its own, against this library and a copy of CompCert4Lean ([packages/Asm/README.md](packages/Asm/README.md)).

</details>

Neither CompCert nor CompCert4Lean is part of this repository. To build the assembly package, get CompCert4Lean from
[its authors](https://github.com/fanlong/compcert4lean), and [packages/Asm/PORTING.md](packages/Asm/PORTING.md) says what to change for
Lean 4.37.

See [Layers of the library](docs/LAYERS.md) for the module layout and the import check.

## Contributing

If you try this on your own Lean code and it fails, I’d love to see the smallest
example you can come up with. Open an [issue](https://github.com/Robertboy18/CertiLean/issues)
with the definition and the checker output. A small example often points to a
missing proof that affects a whole family of functions.

The [roadmap](docs/ROADMAP.md) has open problems and a few places to start.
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
