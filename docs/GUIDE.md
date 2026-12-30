# CertiLean guide

[Quick start](../README.md#use-certilean-in-your-project) · [Examples](https://robertboy18.github.io/CertiLean/start.html) · [API](https://robertboy18.github.io/CertiLean/api.html)

[Bubble sort from Lean to C](../README.md#what-does-certilean-add-to-bubble-sort)

## More examples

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

The [full example](../CertiLeanExamples/Retry.lean) also finds the first retry with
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

[`CallbackFile.runGraphs`](../CertiLean/Tactic/Certify/Built/CallbackFiles.lean) checks
that each required callback has a certificate. It constructs a common C program and
proves the calls agree with terminating, well-typed compiler IR executions on every
supported argument graph using those callback names. This proof starts at the compiler
IR. It leaves the Lean source and termination questions open.

</details>

### A FloatLib example

Which bits should a floating-point sum return through Lean’s bit API? For **every pair
of binary64 values**, the [FloatLib bridge](../packages/Float/README.md) proves agreement
between the modeled operation and FloatLib addition after canonicalizing NaNs.
The inputs and the result cross that boundary. This statement concerns the modeled bits.
It leaves hardware conformance and exception flags open. The package also proves results
for binary32 and [AArch64 floating-point instructions](../packages/Float/README.md#aarch64).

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
[`export_binary`](../packages/Float/CertiLeanFloat/Export.lean) to reuse the argument for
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

Add this [statement from the test suite](../tests/CertiLeanTest/Certify/Calls.lean) to `First.lean`.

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
| **Level 3 · Lean source → assembly** ([`CertiLean.computes`](../packages/Asm/CertiLeanAsm/Computes.lean)) | For a supported call with a return proof, checked entry and successful compilation, the x86-64 model terminates with the encoded Lean result and an empty trace. | Printing, assembling, linking and running a binary. |

A proof about one compilation can connect its endpoints
without proving each compiler pass correct for every program. Here **C** means the
Clight model of the emitted code. See [what we trust](#what-is-trusted) for the text
comparison, lowering and runtime assumptions.

[Partial correctness](../CertiLean/Source/Claim.lean) is a separate property. It says
that a run which returns meets its specification. A proof of that property in
the source model alone says nothing about the generated C or termination.

## How do I read a result?

Green means Lean checked the reported claim under its conditions. Look for
`refines` to confirm Level 1. A direct source proof can skip that step.
The [coverage chart](https://robertboy18.github.io/CertiLean/progress.html#plot-coverage)
shows where the proof also covers the original Lean definition. Assembly proofs apply to
specific entry points and have separate compilation checks.

Compare [`Char.isDigit`](https://robertboy18.github.io/CertiLean/coverage/Init/Data/Char.html#Char.isDigit)
with [`Array.allDiff`](https://robertboy18.github.io/CertiLean/coverage/Init/Data/Array.html#Array.allDiff).
For the character test, look for the result about the Lean definition. For the array function,
check what the caller must guarantee about memory and callbacks.

### What does a source proof cover?

Consider a function that builds a pair and another that reads a nested field.
The first must allocate an object with the right tag and fields. The second
must return the right value even when every other field changes.

```lean
import CertiLean

def store {α β : Type} (key : α) (value : β) := (key, value)
def current {α β γ : Type} (x : (α × β) × γ) := x.1.2

#certilean store
#certilean current
```

Open the `total` theorem in Infoview. For these proofs, each input is a
tree of objects or tagged values that fits in the modeled runtime. The theorem
covers every call with that representation. It proves termination and identifies
the Lean value represented by the result in final memory. The
[constructor proof](../CertiLean/Tactic/Certify/Route/Constructor.lean)
checks the order of the fields. The [projection proof](../CertiLean/Tactic/Certify/Project.lean)
follows the compiler's object slots and checks the corresponding Lean projections.
For a field shared by several constructors, CertiLean checks the field path
and the source equation for every possible constructor. For a dependent
projection such as `List.head`, the proof also shows why the precondition
rules out each remaining constructor.
When Lean puts the projection in a helper that omits type arguments, the
proof follows the actual call and checks which arguments reach that helper.

If a wrapper calls a named function, look for that function in the runtime
conditions. The wrapper proof checks how it prepares and passes arguments
and what it returns. To use the result, supply the callee's contract and any
required initialized globals or closure allocations. A getter can likewise
prove exactly which word it reads while leaving the meaning of the stored
word to the initializer.

For a structure with both object and scalar fields, the proof records the
full layout. The [source execution](../CertiLean/EndToEnd/Claim/Focus.lean)
of the projections works for arbitrary scalar contents. The C theorem here
uses fresh trees, whose scalar slots start at zero. If the compiler omits
the tag check on a reference count increment, the projected value must be
an allocated object. The theorem states that requirement explicitly.
For a dependent constructor, proof fields restrict which combinations of
stored values are valid. If the compiler drops the state token, the
constructor proof checks that the Lean result carries exactly the input
token. This covers `EST.pure` and `EST.throw`. An action that changes
the token needs a proof of that change.

The [numeric conversion rule](../CertiLean/EndToEnd/Evaluation/NarrowCall.lean)
checks the emitted call and the bit pattern of the result. For `UInt32.ofFin`,
the source type proves that every input fits the tagged representation.
For a general natural number the rule requires `n < 2 ^ 63`. For signed
inputs it requires `-2 ^ 31 ≤ i ∧ i < 2 ^ 31`. These bounds describe this
proof of the scalar path. Larger inputs need a big-number proof.

A function can return another function. For example, Lean can compile
`fun x => f x` as a closure with a new entry point. CertiLean checks
which function it stores and whether that entry passes each argument in
the original order. To prove a property of the answer, supply a proof
about the stored function. [This test](../tests/CertiLeanTest/Certify/ReturnedFunction.lean)
applies a binary operation one argument at a time.

For a cached result, the proof can replay the initializers, reconstruct
the data and prove the getter returns the Lean value once the cell is
filled. A [test on Lean's URI library](../tests/CertiLeanTest/Certify/Cached.lean)
checks every character of the reserved list. This works even when
direct assignments supply values to later initializers.

A constant can instead live directly in C's initial memory. In a JSON report,
`staticReadback` names a proof that reading the symbol and decoding its data
recovers exactly the Lean definition. We count these separately from `total`,
which concerns function calls. Reading a stored closure still leaves its
behavior on arguments to prove.

[All verdicts and exclusions](COVERAGE.md) · [Find a function](https://robertboy18.github.io/CertiLean/names/A.html) · [Download coverage data](https://robertboy18.github.io/CertiLean/census.tsv)

<details>
<summary>How do conditions affect the result?</summary>

For `xs.map f`, a proof about the loop can rely on `f` working correctly.
[`RefinesOverWorlds`](../CertiLean/EndToEnd/Closing/Closure/Everywhere.lean) gives a second way
to use such a proof. The callbacks must come from a set of certified functions in the same
program, and the calls must meet their runtime, memory and argument conditions.
[The trust inventory](TRUST.md#premises) lists the full requirements.

For many functions on big numbers, arrays or strings the model permits every result allowed
by a runtime contract. Applying that proof to an [installed runtime](TRUST.md#applying-a-claim-to-the-installed-runtime)
requires checking that the runtime implements that contract.

</details>

## What does `certified_decide` prove?

Try replacing `native_decide` with `certified_decide`. Lean’s kernel checks the proof.
It proved every sampled goal at **290 of 344 uses** in
[the public benchmark](../audit/decide/native/results.md#replacement-by-project).
Some uses have several goals. We tried it on 350 goals that `native_decide` proves
in the tests of Lean and Mathlib and in 31 other public projects. Two of them are false for their
Lean definitions, and 36 compute with partial or opaque operations, for which Lean states no
equation, so we know of no proof. `certified_decide` proves **296 of the other 312 (95%)**. 108 of
the 312 come from the tests of Lean and Mathlib. It also proves 116 of the 116 goals that count in
Lean’s own tests of `native_decide`, on which we developed it. No proof uses an axiom beyond Lean’s
standard three.

![Proofs of eligible goals by tactic and how the default tactic found its proofs](../audit/decide/native/goals.svg)

We ran `native_decide`, `certified_decide` and `certified_decide +fast` on the same
processor for each goal at [`3c2cfc2aab`](../audit/decide/native/results.md). We also forced
the compiler path with `(share := 0)` to measure it separately.

**None of these 378 proofs needed the C code.** 34 goals are in both groups and count once here.
The kernel evaluated 219 of the decisions directly, 71 took symbolic evaluation and 88 took rewriting.
We can also isolate the compiler check. Used alone it proves 128 of the 312 public goals.
[How the decision proof works](COVERAGE.md#how-the-decision-proof-works).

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
them, and `certified_decide` [proves the negation](../audit/decide/native/results.md#goals-that-do-not-count).

### Partial and opaque definitions

Lean treats an ordinary `partial def` as opaque in proofs. An `opaque` declaration
also hides its implementation from the logic. Running the compiled code gives
an answer, but that alone cannot prove that the Lean definition returns it.

A theorem about the operation can supply the missing step. For example,
`certified_decide` uses proved equations to [evaluate supported loops](../tests/CertiLeanTest/Decide/Symbolic.lean).
For your own code, you can also prove termination or use
[`partial_fixpoint`](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/)
where applicable to get equations for reasoning about recursion.

In our [public benchmark](../audit/decide/native/results.md#goals-that-do-not-count),
25 uses needed facts about `partial def` and 11 about other opaque operations.
For example, Lean 4.37.0 provides no unfolding equation for the JSON parser loop
`Lean.Json.Parser.anyCore`. Closing that gap may require a change to Lean’s
standard library. Our [proposed JSON change](../audit/decide/lean-4.37-json/README.md)
illustrates what the library could provide.

[Inspect the compiler proof and tune the search](COVERAGE.md#how-the-decision-proof-works)
or [follow a supported entry to assembly](#lean-source--assembly).

### Can I check the proofs independently?

Yes. [Comparator](../audit/comparator/README.md) can send exported proofs to several
independent kernels, including `con-leche` and Lean4Lean. The
[Lean reference](https://lean-lang.org/doc/reference/latest/External-Kernels/)
describes the soundness proof for `con-leche` and the parts of Lean4Lean that have
been formally verified. This optional step checks the proof after Lean produces it.
It does not change the time CertiLean spends finding the proof.

[Export a proof from your project](../README.md#check-compilation-with-a-verified-kernel) or follow
the [timed example](../audit/comparator/README.md#checking-a-compiler-theorem).

For a checker verified down to x86 assembly, we also replayed the README’s
`Shop.advance.certified.total` proof with [con-agua](https://github.com/leanprover/con-agua/tree/1ecf4ce9ff6fbab2cfca4af623abe3b150e7ca56).
After building it with `make`, run its checker on the same export.

```sh
/path/to/con-agua/checker .lake/advance.ndjson
```

The assembly proof covers the checker. The exported theorem still covers
`Shop.advance` through C. The checker relies on its input driver and the
[Kraken x86 semantics](https://github.com/AeneasVerif/kraken).

[Try the replacements in Comparator](../audit/comparator/README.md). On Lean 4.37.0, all six checkers
accepted [all 122 proofs](../audit/comparator/results.json) of the default mode, and all 122 of
`+fast`, for 116 Lean test goals and six goals from five public projects, against statements proved
independently. Try `tree` for balanced trees, `ack` for nested recursion or `11773-0` for array
folds.

### How often can `certified_decide` replace `native_decide`?

**Every sampled goal passed at 290 of 344 locations (84.3%).** Of the 54 remaining uses,
36 rely on partial or opaque operations with no known proof for these goals,
14 failed proof search and two hit the time limit. The last two propositions
are [false under their Lean definitions](../audit/decide/native/results.md#goals-that-do-not-count).
A sound replacement must reject them.

Comparator checks the proofs we export. It does not measure how often the tactic finds one.

A use counts only when every sampled goal at the same location succeeds. We count
all sampled uses here, including those with a false goal or a partial definition.
The sample covers selected files. Results can vary even between uses in the same project.

![Share of sampled native_decide uses replaced in each project](../audit/decide/native/replacement.svg)

<details>
<summary>Breakdown by goal, including the examples held out from development</summary>

The table leaves out [goals that are false or have no known proof](../audit/decide/native/results.md#goals-that-do-not-count).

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

The [public goals](../audit/decide/README.md#the-goals) keep their files’ options.
We developed the tactic on the first 92, some of the next 60 and Lean’s own tests.
Of the 157 never used in development, 136 are eligible. The default tactic proved 129
of them. Many share a source file with development examples.

</details>

### How much time does the proof take?

[See every project and its timings](../audit/decide/native/results.md#replacement-by-project).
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

![Cumulative CPU times for the same 296 solved goals](../audit/decide/native/timing.svg)

Half of the 296 proofs of public goals take at most 0.089 s of CPU time, nine in ten at most 2.3 s,
and all at most 165 s. See [every run](../audit/decide/native/results.md#every-goal), including
[the cost of failures](../audit/decide/native/results.md#cost). The benchmark and Comparator
results refer to the revisions in their reports.

We also timed [45 public goals from nine projects](../audit/decide/native/paired.md) in
fresh Lean processes. All three tactics solved all 45. The median **elapsed time** for
the tactic and final kernel check was **8.41 ms** with `native_decide`,
**75.87 ms** with `certified_decide` and **76.34 ms** with `+fast`.
We excluded imports. This sample includes 25 held-out goals from the same files.

![Elapsed time against native_decide on matched goals by proof route](../audit/decide/native/paired.svg)

The default tactic proved 29 goals by direct evaluation, 14 by symbolic evaluation and two by rewriting.
Both certified modes stopped on all eight separate JSON controls at partial definitions.

Library coverage counts individual functions. The [decision procedure results](COVERAGE.md#decision-procedures)
count whole goals separately.

<a id="down-to-assembly"></a>

## Lean source → assembly

Should the sort swap two neighboring values? For **every** pair of `UInt32` values
`a` and `b`, the [compiled comparison](../packages/Asm/CertiLeanAsm/Witness/Comparison.lean)
terminates without external events and returns `1` if `a > b` and `0` otherwise.
In particular, equal values stay in place.

Each pair determines an entry point with the two arguments embedded. One symbolic proof
checks that every entry compiles to x86-64 and has the behavior above. The
[proof for the entire sort](../CertiLeanExamples/BubbleSort/Correctness.lean) reaches C.
The assembly proof covers the comparison. Assembling and linking a binary are separate steps.

<details>
<summary>How the assembly proofs work, including 64-bit results</summary>

The [assembly package](../packages/Asm/README.md) uses [CompCert4Lean](https://github.com/fanlong/compcert4lean).
CertiLean models CompCert 3.18’s Clight. CompCert4Lean and
[Meta’s Lean CompCert](https://github.com/facebookresearch/lean-compcert) both port CompCert 3.17.
For a successful translation in the closed model,
[`Lockstep.lockstep`](../packages/Asm/CertiLeanAsm/Lockstep.lean) proves that each Clight step has
a matching step in CompCert4Lean.
The proof ends at the behavior of the x86-64 assembly program. Printing, assembling and linking
that program are outside the proof. `certified_decide +native` trusts them for one run.

- [`CertiLean.computes`](../packages/Asm/CertiLeanAsm/Computes.lean) takes a proof of the function’s return value,
  checks on the entry and initial state, and successful translation and compilation. For a supported
  integer result up to 32 bits, the only assembly behavior is termination with the encoded value of
  `f a` and an empty trace. A [witness](../packages/Asm/CertiLeanAsm/Witness/Computes.lean) discharges these
  premises for a particular call. `computesEvery` still requires successful compilation at each argument.
- [`wide_witness`](../packages/Asm/CertiLeanAsm/Wide.lean) proves a full 64-bit result for a supported
  `UInt64`, `USize` or tagged `Nat` call. Two compiled entries make the same call. Each returns
  one half of the word. For [`addLong 2000000000`](../packages/Asm/CertiLeanAsm/Witness/ComputesCalls.lean),
  the two halves give `705032704 + 1 × 2^32 = 5000000000`.
- [`CertiLean.headline`](../packages/Asm/CertiLeanAsm/Headline.lean) starts from a checked run at fixed arguments.
  It proves the assembly returns the checked word. Relating that word to `f a` requires a separate proof.
- `CertiLean.Lockstep.clightAgrees` connects the two Clight semantics. The
  [emitted C path](../packages/Asm/CertiLeanAsm/FrontEnd/Emitted.lean) also checks reader coverage and agreement
  at RTL, and uses the full C compiler (`transf_c_program`).
- **Assembly examples.** The [assembly package](../packages/Asm/README.md) includes proofs for individual
  calls and families of inputs. [Coverage](https://robertboy18.github.io/CertiLean/progress.html#assembly-coverage)
  distinguishes worked examples from the inventory of assembly targets.
- [Open work](ROADMAP.md) includes external calls such as `malloc`, general heap objects
  and returning a full 64-bit word in one assembly execution.

</details>

### Optional assembly packages

The ordinary build skips these packages. They answer different questions.

- **Can a verified compilation support a real run?** In `packages/Asm/`, import
  [`CertiLeanAsm.Native`](../packages/Asm/README.md#certified_decide-native). The extension
  `certified_decide +native` checks the CompCert4Lean compilation, then runs
  the executable once. It adds one axiom for the observed exit status,
  `<root>.native.observed`. This also trusts the printer, assembler, linker,
  loader and processor. [The timing data](../audit/decide/native/results.md#certified_decide-native)
  include the cost of checking compilation.
- **Can we use Meta’s Lean CompCert?** [`packages/MetaAsm/`](../packages/MetaAsm/README.md) connects to it, given a matching
  C entry and a checked compilation. Generating that evidence is open.
- **What does a compiled float operation compute?** [`packages/Float/`](../packages/Float/README.md) relates `Float` and `Float32`
  in our C model to the numbers of [FloatLib](https://github.com/lean-dojo/FloatLib), and to models of scalar SSE
  and [AArch64](../packages/Float/README.md#aarch64) instructions with their default settings. That a processor follows this model is trusted there.

### WebAssembly

[LeanExe](https://github.com/exaspec/leanexe) already proves a Wasm result for a subset of Lean.
For a shared definition, a first bridge could prove both targets return the same encoded result
on the same input. That would still leave compilation from CertiLean’s Clight to Wasm open.

## What is trusted

Two questions matter when using a certificate.

**Which axioms does the proof use?** Lean’s kernel checks the proof. The standard
[audit](../audit/Axioms.lean) checks for dependencies beyond `propext`,
`Classical.choice` and `Quot.sound`. The optional `+native` mode also trusts
one observed exit status.

**Does the theorem describe the program you’re running?** That depends on how
faithfully we model impure LCNF and the Lean runtime, our transcription of
CompCert 3.18’s Clight semantics, and the contracts for external C functions.
We also rely on recording the right compiler output, comparing the emitted text
and lowering it to Clight correctly. The [trust inventory](TRUST.md)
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
steps toward that goal. [Compare the compilation pipelines](COMPARISON.md).

## How it compares

One way to approach this problem is to choose a source language and prove once
that compilation preserves behavior for every program the compiler accepts.
[LeanExe](https://github.com/exaspec/leanexe) does this for a first-order subset
of Lean. CertiLean works with the compiler that ships with Lean and checks each compilation separately. The [comparison](COMPARISON.md)
lays out the proof boundaries for LeanExe, CertiLean, MetaRocq and CertiRocq.

## What would this let us do?

Today a theorem like `notContinuation.certified.total` lets us carry a specification
for a byte test over to the modeled C call. To make the same promise about a parser we
ship, we need the guarantee for the whole program, from input to output. That includes
how the runtime manages memory and how assembly becomes a running binary.

For code that starts or waits for a task, a proof about the calling thread under the
[modeled interleavings](TRUST.md#other-threads) leaves open what the task computes.
The [roadmap](ROADMAP.md) describes the work on external calls, linked programs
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
  theorem that it can be [one of the certified callbacks](COVERAGE.md#reading-a-verdict).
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
- To reuse imports and elaboration across parts, run
  `python3 scripts/run_census.py --batch-shards 3 DIR`. The driver groups waiting parts
  when there is enough work to keep other workers busy. A failed batch is retried
  as separate parts. Each part has its own proof budgets and certificate environment.
  Use the default of one for isolation or when single parts already approach the time limit.
- For a single module, `lake exe certify --shards 1/3,2/3,3/3 Lean.Data.LBool`
  writes one JSON report per line in the requested order. Use distinct indices with
  the same denominator. The module’s commands run once, so use this for reproducible inputs.

### Reuse a search order

Some callers reach a checked proof only after the checker tries several ways
to link the functions they call. Save the timing record to try the successful
choice first on the next run.

```sh
lake exe certiLean/certify --json --timings --statements Shop > before.json
lake exe certiLean/certify --plan before.json --against before.json Shop
```

`--plan` can start with the imports, exports or linked callees that gave a
single caller proof. It also recognizes a *closure section*. When a caller
only takes a function’s address, the section keeps its prototype and checks
the bodies the caller invokes directly. Any obligations on later calls stay
in the theorem. If a linked initializer supplied a second proof, CertiLean tries
the local section and then the initializer. A full body table stays whole.
When optional linking added no claim to a local reader or initialization
action, a new check of the local proof can suffice.

Lean reconstructs the proof from the current code and audits it. The shortcut
must recover the recorded theorem names and linked functions. A change in
the recorded C digest also cancels the shortcut. If a choice fails, the full
search resumes. An audit failure stops the attempt.

At the automatic budget ceiling, a linked proof that uses import contracts
can check the shared compiler equation separately. The next step reuses that
check only for the same recording and dependencies in the same run. Explicit
and shared limits still apply to the whole attempt.

Use `--against` to check actual statements and conditions. A search plan
alone cannot detect a change in the type of a theorem with the same name.
Omit `--plan` when looking for stronger proofs from a new search rule.

For the installed toolchain, give the driver a directory of module reports.
A missing report gives no hint. Keep the input directory separate and
unchanged throughout the run.

```sh
lake env python3 scripts/run_census.py --toolchain --plans reports check -- --timings
```

### Compare reports

- Save a complete module report with `lake exe certiLean/certify --statements Shop > before.json`.
  After editing, run `lake exe certiLean/certify --against before.json Shop` with the same options.
  The comparison matches structured function names and ignores timing and row order.
  It flags new rejections, missing certificates, lost source proofs, changed scopes,
  added premises or dependencies, and changed or missing recorded statements.
  If the baseline has a C recording digest, a changed or missing digest also triggers review.
  Recordings can include callees. A digest detects accidental edits and cannot establish
  program equivalence or authenticate a build.
  A `--json` baseline without `--statements` omits the statement comparison.
  A stronger statement can also trigger review. Keep independent checks of the intended specification.
- Differences go to standard error and set exit code 1. Add `--json` to write a fresh report to
  standard output. Use a different filename to preserve the baseline. Invalid input, a different
  module or a partial selection gives exit code 2. Existing rejections alone pass unless you add
  `--strict`.
- Each selection keeps the module’s trust checks and, with `--blockers`, all remaining auxiliaries.
  With `--strict`, the exit code is 1 when a listed function isn’t certified or the trust policy
  names anything beyond the three axioms without a matching `--allow-axiom`.
- `lake build` builds the library and `CertiLeanExamples`, and the repository requires no other package. The assembly
  package builds on its own, against this library and a copy of CompCert4Lean ([packages/Asm/README.md](../packages/Asm/README.md)).

</details>

Neither CompCert nor CompCert4Lean is part of this repository. To build the assembly package, get CompCert4Lean from
[its authors](https://github.com/fanlong/compcert4lean), and [packages/Asm/PORTING.md](../packages/Asm/PORTING.md) says what to change for
Lean 4.37.

See [Layers of the library](LAYERS.md) for the module layout and the import check.
