# Init and Std coverage

<!-- census -->

**Compiler verification · Lean 4.37.0 · Census at [ce8b9dcdd8](https://github.com/Robertboy18/CertiLean/commit/ce8b9dcdd8d95287170bbc5478918010c8941556)**

| Proof | What Lean checked | Coverage |
| --- | --- | --- |
| Level 1 · Optimized Lean → C | Each terminating run of optimized Lean has a matching run in the C model under the theorem’s conditions. | Every function in the census |
| Level 2 · Lean source → C | The C terminates and returns the result of the original Lean definition on every input the proof covers. | [1,753 functions](https://robertboy18.github.io/CertiLean/source.html) |
| Level 3 · Lean source → assembly | The compiled entry returns the expected result in the x86-64 model. | [Selected calls](https://robertboy18.github.io/CertiLean/assembly.html) |

The census excludes 247 names with no declaration or no code of their own.

| Result | Coverage or count | What it means |
| --- | ---: | --- |
| Green | All | Lean checked the claim under its stated conditions |
| Initializers | 0 | Initialization must terminate |
| Assumed | 0 | One or more registered assumptions |
| Conditional | 0 | Further premises or an unclassified claim |
| Red | 0 | No certificate |
| Missing | 0 | Name absent from a completed report |
| Unreported | 0 | No report for the module |

Among the green results, 8,499 have extra memory conditions and
3,871 require callbacks supplied by the caller to run correctly.
A function can have both conditions.

<!-- /census -->

The [assembly package](../packages/Asm/README.md) has 32 worked examples and an additional
random sample of 80 functions. The inventory of assembly targets counts names in the source
tree. It does not establish a Level 3 proof for every input to those functions.

![Green claims, with Lean source proofs shown separately within each area](figures/coverage.svg)

[Browse Lean source → C proofs](https://robertboy18.github.io/CertiLean/source.html) · [Look up any name](https://robertboy18.github.io/CertiLean/names-A.html) · [Recount the table](#recount-the-published-results)

A green verdict describes the principal claim under its stated conditions. A **compiler IR → C**
proof starts after optimization. A **Lean source → C** proof also relates the result to the Lean
definition. A **Lean source → assembly** proof needs separate checks and is outside this count.

Check the argument domain too. The claim for `Nat.lcm` covers numbers below 2^63. Some other
claims leave out values in which the caller has put an array or a string. The report records
these restrictions in [`argumentDomains`](TRUST.md#premises).

### How to count callback conditions

A function can have several theorems. For the principal claim, we count a callback
condition in its premises or a caller-supplied closure marked `reported` in
`closuresRun`. At `ce8b9dcdd8`, five green functions had such a condition only on
another theorem. Counting every theorem together would overstate what those five
principal claims require.

### A correction

For the [snapshot at `50dd543de2`](https://github.com/Robertboy18/CertiLean/commit/50dd543de2cf340fd535b349b015c86b933276e5)
we had reports for 693 modules with source files. Three more modules on the list had no
source in Lean 4.37.0. We rechecked 259 functions after the report began listing every
hypothesis of a claim. They covered every kind of claim in the table, and 18 moved from
conditional to green. We later corrected 48 rows in that snapshot.

The original tally had 9,859 green and 478 conditional functions. Moving 48 from green
to conditional gave 9,811 and 526. All 48 take an array or a string, directly or in a
field. Their code, or the code of a constant they read, can write bytes in place.
The theorem without premises starts just after initialization, before the caller
has made any such object. The theorem for every caller has premises. That report
did not distinguish the two theorems. The correction changed only the count.

We identified the argument types for 9,800 of the original 9,859 green functions.
Of these, 2,973 took an array, a string, a thunk, a reference or a task. For 408
the report showed no theorem for every memory. We rechecked 143 of those 408
with a later `certify`. We found the 48 conditional results above and 95 green.
The other 265 kept their original verdicts in this snapshot. Their call graphs
never reached such a write, in which case `certify` adds a theorem covering every
array and string of the caller. A random sample of 27 with that property was
among the 95 green results. We did not measure the remaining 265 again for this correction.

The reports for another 878 green functions taking objects such as lists also lacked
a theorem for every memory. We rechecked 40 at random. All 40 stayed green.
Some claims exclude values holding an array or a string of the caller. The report names
this domain ([`reachedValues`](TRUST.md#premises)). The rest of the 878 and the 59
functions whose argument types we could not identify kept their original green
verdicts without a recheck in that correction.

The snapshot at `50dd543de2` predates the checks for [conditions on closures](TRUST.md#conditions-on-closures).
An earlier census found 281 functions with a closure argument whose first claim had an unreported
condition. Of those, 127 appear in that snapshot as green with the callback condition. The current checker
names the conditions on shared values and branch inputs. The figures always refer to the measured revision.

## Can never be proved

A certificate is about the C that Lean generates for a function. Lean 4.37.0 generates none for 247
of the names, so there is nothing to prove.

- **103 have no code of their own.** Lean marks 71 of them `noncomputable` and compiles nothing for
  them. For 53 of the 71, compiled code calls another function instead, e.g. `List.mapTR` for
  `List.map`. 40 of these replacements are in the census under their own names, and all 40 are
  green. The other 32 names are 31 `brecOn.go` helpers that Lean adds only to its kernel, and one
  unification hint.
- **144 are not in Lean 4.37.** The list of names is older than this version. Three modules with
  40 of the names are gone, and the other 104 names were renamed or removed.

[names.tsv](../audit/never/names.tsv) has the reason for each name, the evidence and a command that
checks it. The site has the names and reasons [on one page](https://robertboy18.github.io/CertiLean/never.html).
This checks the whole list against the tables that Lean ships with its modules, in a few seconds:

```sh
python3 audit/never/check.py
```

It compares the two numbers above with the list. For every name it checks that Lean has no code or
no declaration, whether it is `noncomputable`, and which function compiled code calls instead. Give
it `--census` with the [published table](#recount-the-published-results), and it also checks that these
are the names we leave out of the percentages, and counts the replacements that are green.

You can also look for the C name in Lean’s libraries. This prints 0 for `List.map`, and 2 if you ask
for `l_List_mapTR` instead:

```sh
nm "$(lean --print-prefix)/lib/lean/libInit.a" | grep -cw l_List_map
```

A name that only lacks a proof is red, and it counts.

## Reading a verdict

[Look up a function](https://robertboy18.github.io/CertiLean/progress.html) or ask for its module.

```sh
lake exe certify --json --blockers Init.Data.Option.Basic
```

The principal theorem determines the verdict. The JSON field `reported` names it, and `premises`,
`assumptions` and `level1Scope` are about it. The JSON field `listedClaims` gives
other theorems and their own premises. For instance, a counted function may have
a second claim about a [held heap](TRUST.md#what-a-held-heap-guarantees).
A second theorem adds no row to the census. The role `unlinked` marks a claim about the C code
of the function without the bodies of the functions of other modules. It stays beside the claims
with these bodies when those need more of the caller.

- Check `level1Scope` for the runtime and `premises` for what the caller must supply.
  A theorem about a run from a reached heap can have a different scope from one
  about an arbitrary heap.
- For many functions that use big numbers, arrays or strings, the first claim of the report is about a model of the
  runtime in which every result that a contract allows can occur. TRUST says [what this leaves
  open](TRUST.md#applying-a-claim-to-the-installed-runtime).
- No claim says that the machine has [enough memory and stack](TRUST.md#what-is-not-proved) for a run.
- In the texts of `premises`, an object that *is not persistent* can have a stuck count, one so
  large that a release no longer changes it. `ReleasedObjects` leaves these objects out: it asks
  only about the object arrays, thunks, references and closures *whose count is a number*. In
  `PayloadHeaders`, a file or a lock has *the word of a plain class* when the class word at its
  block names one of the plain classes, which are the files and the four kinds of locks. It need
  not be the class of this object. `ReleasedTie` has both texts.
- `linkedCallees` lists the functions and constants of other modules whose bodies are in the
  C file of the certificate. The external C functions that these bodies call are in `externs`,
  and the limits of these calls in `domains`. A runtime function that the C file then defines
  is not in `externs`: it defines `lean_array_to_list` as a call of the linked
  `Array.toListImpl` ([TRUST](TRUST.md), "Array wrappers"). `unlinkedCallees` lists those that
  certify did not link, each with the reason. A function that keeps the certificate of its own
  module has neither.
- For a certified function `externs`, `otherModuleCalls` and `domains` are about the C file of
  the certificate. A function in `linkedCallees` has its body there, so it is not in
  `otherModuleCalls`. When the file leaves out the initializer of a closed term (`bridge` is
  `adapted` or `linked-adapted`), the lists omit calls made only by that initializer.
  With `closure-section` the C file keeps direct calls and the prototypes of callbacks whose
  addresses it takes. `linked-closure-section` applies this check after recompiling imports.
  The suffix `-adapted` indicates that the enclosing file omitted initializer chains.
  Only retained bodies count as `linkedCallees`. A callback in `otherModuleCalls` can
  come from the same module. `cDigest` identifies the exact section checked.
  Claims with the role `unlinked` are about a second file, without the linked bodies. Then the
  lists also have what the code of the module calls, with every initializer, which is never less
  than this file has. So a linked function is in `otherModuleCalls` too.
- `closuresRun` distinguishes closures passed by the caller from closures built
  in the module. A hypothesis about calls of the latter keeps a result conditional.
  When `localWorld` is present, its theorem covers callbacks from the listed
  [certified functions](../CertiLean/EndToEnd/Closing/Closure/World.lean).
- `worlds` is a [claim](../CertiLean/EndToEnd/Closing/Closure/Everywhere.lean) without that hypothesis: it assumes
  nothing about the runs of callbacks. Take one closed set of certified functions of the program, where *closed* means
  that the set has every function of which its functions build closures. The claim covers a terminating run of a caller
  under these conditions, which its `domains` say in words:
  - Every closure that the caller can reach is one of a function in the set. For a function with a boxed version it is
    the boxed version that has to be in the set. The caller reaches what its arguments hold, what the closed terms (the
    constants that the program computes once) of the function and of the set hold, and the values that [other
    threads](TRUST.md#other-threads) can store. A closure that the run never applies counts too, and so does a value
    that is stored at a call which this run does not make. So a certificate of every callback alone [is not
    enough](TRUST.md#premises).
  - All these closed terms are computed already. The first call that computes one is not covered.
  - Each closure is applied to exactly the arguments that it still takes, at most 16 with the captured ones. Code for
    every monad often applies the `bind` of `StateT`, `ReaderT` or `IO` to fewer, and such a run is not covered. Neither
    is one that applies a closure shared between threads with a single reference left.
  - The memory of the caller meets what the certificates of all functions in the set ask, and the callbacks stay in the
    domains of their own certificates.
  - The program contains the C files of all these certificates and has an initial memory.
- A `member` theorem in `worlds` means that `lean_apply_n` can call the C function, so that the function can be in such
  a set. `needs` names the functions that every set for this claim has and that this certificate does not certify. Each
  needs a certificate of its own. `stored` names the functions and constants from which the closures in the closed terms
  of the function can come. Lean puts a closure that captures nothing into a closed term, so the function of such a
  callback is in `stored` and not in `needs`, and the set has to have it too. A name in `stored` can also return
  closures of other functions, which [the list does not name](TRUST.md#premises). Two empty lists do not say that a set,
  a program and a caller for the claim exist.
- A program [contains](TRUST.md#premises) a C file when it has the definitions of the file, up to the names of local
  variables, with the same composite types and the same `main`, and no name twice. For a function or a variable that the
  file only declares it can have a definition from another file, but not for a function of the runtime. When a natural
  literal of the module calls `lean_uint64_to_nat`, the program also has this function of `lean.h`, and the scope names
  it. certify does not check that the C file of the whole module contains the C file of the certificate. The commands
  `certilean_module` and `certilean_in_module` [prove it](TRUST.md#what-is-not-proved) for a given certificate, for the
  C file that Lean writes for the elaborated source of the module.
- `callbacks` in `worlds` is `certified` when the certificate also certifies every function of which the module itself
  builds closures. It says nothing about the callbacks of a caller. The [second
  claim](../CertiLean/EndToEnd/Closing/Closure/EveryWorld.lean) then allows closures of these functions beside those of
  the set, and the set can be empty. All other conditions are the ones above. Otherwise the field names the functions
  that the set has to have, because this certificate does not certify them, and `callbacksNeeds` is the list of them.
  There is a set with them [in every program](TRUST.md#premises) that contains the C files of certificates for all of
  them, for the functions that these need, and so on to the end. Each certificate needs a `member` theorem and a claim
  of this form, and one runtime has to meet the premises of all of them. `python3 audit/corpus/callbacks.py DIR` follows
  the names through reports from one commit and Lean version. It compares name components, implementations and C digests when a function recurs, and rejects unknown callback conditions. It
  does not check that one program contains all their C files: two files can define one name in different ways. certify
  looks for these claims of a function that applies no closures only with `--members`. With `--next LISTS` the script
  writes the lists of the needed functions for such a run.
- `closedTerms` in `worlds` is `none` when the module of this certificate reads no closed terms. With `program` the
  [claim](../CertiLean/EndToEnd/Closing/Closure/ProgramStates.lean) has no condition on the closures in the closed terms
  of the function. It holds in every state that the program reaches after the initializers of these closed terms
  (`ClosedTerms.Reached`), where the model runs one initializer after another. That every call of a certified function
  leads from such a state to another one is proved. After code without a certificate the objects that these closed terms
  reach have to be the same as before. When a certified function calls such code, [no persistent object may
  change](TRUST.md#premises), and no other object may become persistent. certify checks neither. With `domain` the
  condition on the closures stays. `closedTermsText` is the condition on the other code, or the condition on the
  closures with the reason why it stays.
- When certify needs a [second certificate](TRUST.md#premises) for these claims, all fields of `worlds` are about that
  one.
- `initializersRun` names once cells whose source initializers must terminate.
  A filled-cell result describes the call after initialization. It says nothing
  about the lock used on first access.
- `locksKept` is there for a certified function whose code takes or gives back a lock. It is `true` when
  the certificate has a theorem on the [lock protocol](TRUST.md#other-threads): the lock calls of this module
  keep it in every run that returns. The theorem does not see the lock calls of a closure from outside, and it
  does not say that a run returns. The field is `false` when the protocol is a condition on the runs that the
  claim is about. `domains` says it in words.
- `assumptions` lists [registered hypotheses](TRUST.md#assumptions). Each has a
  checked example. Its general proof remains open. So a claim with no premise, no assumption and no restriction
  of the arguments gives the verdict before one that states an assumption. The bound of a `cases` with a default
  arm in `domains` (tags below 2^32) is no such restriction, since no Lean type has a constructor above it.
  Another theorem of the function can state an assumption that the principal theorem does not need. Then the
  field is in the element of `listedClaims` for that theorem, or in `otherAssumptions` when the report does not
  list it. The text report has the lines `<role> assumption:` and `assumption of <theorem>:` for these.
- `notAdded` lists the further steps that ran and added no theorem, each with its `step` and
  the `reason`, for instance a limit of heartbeats. A step that did not start, because too little of the
  limit was left, is in it too. A claim that another attempt has added is not
  in it. The verdict does not need these steps, but with one of them the report can give fewer or
  weaker claims than another run with a higher limit. It has every claim that a limit stopped.
  The text report has a line `not added:` for each. No field means that no such step was recorded.
- `dropped` lists every step that ended with an error and that certify went on without, each with
  its `step` and the `reason`: a route that does not take the function, a stronger form of a claim
  that the kernel rejects, an earlier decision on the function. Most of these errors are ordinary
  answers about the function, so only the JSON report has them. `added` says that the certificate
  has a theorem of this name in the end, from another attempt. A reason has at most 600 characters,
  and `⋯` stands for the deeper parts of its terms. A fault of certify that only costs a claim shows
  here, and [`scripts/dropped.py`](../scripts/dropped.py) finds it: it compares the reasons in a set
  of reports with a list of the known ones.
- A rejection gives the phase and reason. A function may have several blockers,
  so adding blocker counts can count the same function more than once.

### Check the generated proofs

At [`ce8b9dcdd8`](https://github.com/Robertboy18/CertiLean/commit/ce8b9dcdd8d95287170bbc5478918010c8941556)
we checked 693 modules. Three more on the original list have no source in Lean 4.37.0.
We split 40 modules into parallel runs. Before combining the reports, we checked the
revision and the module name. [The joiner](../scripts/join_shards.py) checks that
the pieces cover every function once and restores their order.

To link the standard error writer and the random number generator’s initializer, the
checker at that revision needs the toolchain sources on `LEAN_SRC_PATH`. We repeated
`Init.Util`, `Init.Data.Random`, `Std.Async.Select`, `Std.Sync.StreamMap` and part 1 of 7
of `Std.Http.Server.Connection` with that setting. The generated C digests matched in
each pair of runs. The checker now finds these sources from the installed library.

We raised the limits for two other parts. To reproduce the five source lookups and
the two runs with higher limits at that revision, use

```sh
lake build CertiLean CertiLeanCertify certify
export LEAN_SRC_PATH="$(lean --print-prefix)/src/lean"
for module in Init.Util Init.Data.Random Std.Async.Select Std.Sync.StreamMap
do
  lake exe certify --json --blockers "$module"
done
lake exe certify --json --blockers --shard 1/7 Std.Http.Server.Connection
for part in 1/2:Init.Data.UInt.Lemmas 1/3:Std.Tactic.BVDecide.Reflect
do
  lake exe certify --large-recordings --linked-heartbeats 9000000 \
    --kernel-heartbeats 600000 --json --blockers --shard "${part%:*}" "${part#*:}"
done
```

All other parts used the default limits. These options let the checker record longer
functions and spend more time constructing and checking their proofs. The
[driver](../scripts/run_census.py) can run a fresh census of the modules installed
with a toolchain. The published comparison keeps a fixed list so that new or removed
definitions do not change the denominator.

### Recount the published results

Download [census.tsv](https://robertboy18.github.io/CertiLean/census.tsv) and run
this from the repository root. The [column definitions](../scripts/site/README.md)
explain the closure flag and the class `never`.

```sh
python3 - <<'PYTHON'
import sys
sys.path.insert(0, "scripts/site")
from model import Census, read_rows

census = Census(read_rows("census.tsv"))
for key in ("names", "green", "green_source", "given", "initializers", "assumed", "conditional",
            "red", "unmeasured", "level3", "memory"):
    print(key, census.facts[key])
PYTHON
```

## Decision procedures

The [benchmark of `certified_decide`](../README.md#how-often-can-certified_decide-replace-native_decide)
counts propositions separately from functions. Direct reduction, symbolic evaluation and
rewriting prove a proposition in Lean. Only the compiled routes give evidence about C. The default
mode found all of its proofs there in Lean. The mode `(share := 0)` takes every proof from the C
([count for each route](../audit/decide/native/results.md#routes)). The separate runs of `+native` also
use compiled code, but they trust the exit status of the executable, by one more axiom.

The [Lean controls](../audit/decide/README.md#the-goals) of that benchmark include eight goals about
partial JSON parsing and formatting definitions with no kernel equations. The
[JSON examples](../audit/decide/lean-4.37-json/README.md) explain what equations would be needed. Of the
other 116 controls, 75 come from one file of range expressions, so they say little about other
projects. The public goals are uses of `native_decide` in other people's files.

### Which mode to use

| Write | When | What the proof says |
| --- | --- | --- |
| `certified_decide` | Any closed decidable goal. Start here. | The goal. A proof through C also says that the compiled C function computes the decision, in our model of C and of the runtime. |
| `certified_decide +fast` | You only need the goal. | The goal, proved in Lean. Nothing about C. |
| `certified_decide (share := 0)` | You want the certificate about the C. | The goal, and that the compiled C function computes the decision, in our model of C and of the runtime. |
| `certified_decide +native` | One run of a program should replace the evaluation in the kernel. It needs the [assembly package](../packages/Asm/README.md#certified_decide-native). | The goal, from the run of an executable whose assembly is proved to compute the decision. It adds one axiom for that run. |
| `native_decide` | You accept Lean's compiler, the C compiler and the runtime. | The goal, with an axiom for the answer. |

The first three modes use at most `propext`, `Classical.choice` and `Quot.sound`. The benchmark has the
[CPU time and memory](../audit/decide/native/results.md#cost) of each mode on the public goals.

### How the decision proof works

The tactic takes the first proof that it finds, and it looks in Lean first. The kernel evaluates
the decision, as `decide +kernel` does. Then Lean's symbolic evaluator `cbv` computes it by proved
equations, which also covers recursion that the kernel cannot unfold. Then rewriting changes the
goal. To avoid building containers, rewriting goes first for goals about the size or members of
a list or array, with `all` or `any`, or with a comparison `a == a`. It also goes first for four
kinds of equations. It checks a range's `toList` against a nonempty list literal up to the first
position past the end. For `ISize` and `USize` it also checks empty lists this way and replaces
the size of a full range by `2 ^ System.Platform.numBits`.
It compares the hashes of a string and a slice by proving the strings equal. For
conversions between `ISize` and a fixed-width signed integer, it checks both platform widths.
A disjunction of two word-size equations can likewise allow a different result at each width.
An attempt that shows that the goal is false ends the search. Rewriting shows this only
when the kernel has checked that the goal equals the false one, with the standard axioms.

If none of this gives a proof, the tactic certifies the compiled decision. `+fast` stops before
that step, and `(share := 0)` starts with it, for when you need the certificate about the C.
`+verbose` says which proof succeeded and why the attempts before it failed. The trace option is
`set_option trace.CertiLean.decide true`.

For a string and a slice, the tactic can prove that the hashes agree by proving the strings
equal. In a module where copying a slice does not reduce, the public equations for `drop`,
`take`, `dropEnd` and `takeEnd` let the kernel compare the character lists instead.

The proof through C has two routes. Both end at Clight, in [one fixed model of the
runtime](TRUST.md#closed-decision-procedures), where a big number is stored inside its own block. The goal does not
depend on this model, and what the proof says about the C does. The [assembly
packages](../README.md#optional-assembly-packages) need separate evidence.

- **The root route.** The tactic certifies the C function of `decide p`, the
  root of the C file. One certificate relates the result to `decide p`, another
  to the Boolean result. Uniqueness gives the proof.
- **The run route**, for a goal with fixed-width literals such as `(5 : UInt8)`.
  The tactic turns these literals into arguments of a decision function. It
  proves that the emitted function computes the Lean function on every input.
  The kernel then checks one run on the original literals from the entry memory.
  [`Replay.of_checkRounds`](../CertiLean/Contract/Replay.lean) gives the
  proposition when the result is true. The kernel never evaluates `decide p`
  here, so nothing in it can stop the kernel.

The tactic takes the root route first, and the other one if that gives no proof. With
`(share := 0)` the run route comes first. If the C code returns false, the kernel checks a proof
that the decision is false, and the tactic says that the goal is false.

A goal can have universe parameters. It is then proved in Lean only. C code has no universes, so
`(share := 0)` and `+native` refuse such a goal.

The two routes can reuse one recording. When both the root and a separate
callee allocate closures, the tactic tries replay first. Before compilation,
[checked simplification](../CertiLean/Tactic/Decide/Fusion.lean) may turn a
list length into a range size. For `List.range` and `Array.range`, `all` and `any`
can check one index at a time, stopping at the first counterexample or witness.
The proof respects the array's start and stop bounds. On a whole range it can
also apply a `map` as it visits each index.
Lean proves that the decisions agree. The C proof covers the simplified
program. The assembly entry keeps the original root.

The [tactic](../CertiLean/Tactic/Decide.lean) disables closed-term extraction for the Boolean root.
It can recompile imported bodies and constants from stored mono declarations. It checks signatures.
A recompiled declaration (a function, a constant, or a closed term of either) is a static value
in this file only when it is one in its own module's C. Lean makes a declaration static only when
the static values it reads were compiled before it in the same module, and no module records which
values are static. So before a linked function the linker compiles only constants of the
function's own module, and it refuses a link when one of its declarations would be static here
while reading a static value of another module. A refused link is a link failure. The converse
is not checked: a declaration that is static in its module can be a once cell here. The claim
concerns the recompiled bodies in this file, with no comparison to another module's binary.

- The [closure route](../CertiLean/Tactic/Certify/Closure/Route.lean) follows branches on a receiver's
  result and can derive a finite tree of self calls on concrete arguments. Its search bounds
  self-recursive nesting at 64 calls. A proof for every input still needs an argument such as induction.
- [Closed replay](../CertiLean/Contract/Replay.lean) starts from the linked
  program's initialized globals. It checks every step on the executed path, including nested calls.
  The proof works for any call continuation. The same checked execution equation supplies both
  total-correctness theorems. An unsupported step or an exhausted budget gives no certificate.
- [Heap operations](../CertiLean/Contract/ReplayHeap.lean) include constructor allocation, field writes,
  and reference-counted deletion. [Literal operations](../CertiLean/EndToEnd/ReplayLiteral.lean) cover
  UTF-8 string creation, reads, comparisons, exclusive append and decimal natural literals. The [number checks](../CertiLean/EndToEnd/ReplayNat.lean)
  also handle arithmetic on signed and unsigned integers beyond a machine word.
- [Array replay](../CertiLean/EndToEnd/ReplayArray.lean) checks allocation, replication, size,
  borrowed and owned reads, conversion from exclusive lists and pushes into spare capacity. See the [runtime assumptions](TRUST.md#closed-decision-procedures).
- [Closure replay](../CertiLean/EndToEnd/ReplayApply.lean) checks saturated calls with up to
  16 arguments including captures. It handles shared and exclusive closures, with up to eight
  nested runtime applications. The callee must be an internal function of the linked program.
- [Object initialization](../CertiLean/EndToEnd/ReplayApply.lean) checks calls nested up
  to eight layers deep. The checker can [mark](../CertiLean/EndToEnd/ReplayMark.lean)
  freshly allocated constructors, including shared fields, before publishing the result.

### Search limits

A checked run has 4,096 outer replay rounds by default. Each round checks one
transition together with up to three steps for returning to the caller and entering
the next statement. [The expansion proof](../CertiLean/Contract/Replay.lean)
bounds the underlying run by four transitions per round. Conversely,
`Replay.rounds_complete` proves that every successful run of the single-step
checker succeeds with the same number of rounds and the same result.
Nested runtime applications and worklists have a separate budget, also 4,096 by default.
Direct users of `Replay.check` count individual Clight transitions.

Each step has a budget of its own, whatever the steps before it used. In units of `maxHeartbeats`:

| Step | Counts | First try | Second try, if the first stopped at its limit |
| --- | --- | --- | --- |
| The kernel evaluates the decision | kernel steps | 0.1 | 1 |
| Symbolic evaluation | allocations | 0.1, or 1 where a constant blocks the kernel | 1 |
| Rewriting | allocations | 0.1 | 1 |
| C, by the root route | allocations | 1, and 1 more for the last passes of certify | none |
| C, by the run route | allocations | 1 | none |

The second tries come before C. If every step stops at its limit, a call takes about 5.3 times
`maxHeartbeats`, or 6.3 times if the goal has a fixed-width literal. With `+fast` it takes 3.3 times,
and with `(share := 0)` 2 times, or 3 times with such a literal. The kernel checks inside certify have
counts of their own. These limits count steps and allocations, so they bound neither time nor memory.

The 0.1 is `(share := 10)`, the default. `(share := n)` gives each first try `n` percent of
`maxHeartbeats`. A call counts its heartbeats apart from the rest of the proof, and `set_option
maxHeartbeats n in` before it sets its limit. Under `maxHeartbeats 0` each first try has Lean’s
default limit, and the second tries of symbolic evaluation and rewriting have ten times as much. C
then has no limit. The second try of the kernel comes last. It has no limit either, so it may not end.

`(share := 0)` skips the attempts in Lean, so that a proof is from certified C code.
`set_option certified.kernelShare n` changes the default. For a longer execution of the C code,
write `certified_decide (rounds := 8192)`, and `(runtime := n)` for the budget of the runtime
handlers. For a larger call graph, `(links := 128)` raises the default of 64 linked functions of other modules. `set_option certified.replayFuel`,
`certified.runtimeFuel` and `certified.linkLimit` change the defaults. Increasing a limit
still requires a proof of every executed step. With `+native`, `(timeout := n)` is the most seconds
that each program may run (`certified.timeout`, 600 by default).
When a body check leaves a hole, the tactic tries replay before certifying callees individually
for the error message.

The replay proof also checks the root against the proposed result by definitional equality. It does
not remove the cost of computing the Lean specification.
