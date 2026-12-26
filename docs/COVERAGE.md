# Init and Std coverage

The census starts with a fixed list of 11,717 names. On Lean 4.37.0, 247 of them
[can never be proved](#can-never-be-proved), and we leave those out of every percentage.
The other **11,470 names** are what we count.

| Result | Functions | What it means |
| --- | ---: | --- |
| Green | 9,811 (85.54%) | 3,108 of these rely on correct runs of closures passed as arguments |
| Initializers | 45 | The proof requires the initializers of the function’s once cells to terminate |
| Assumed | 115 | One or more registered assumptions |
| Conditional | 526 | Other premises remain or the claim is unclassified |
| Red | 973 | No certificate |
| Missing | 0 | The name is missing from its module’s report |

The census produced reports for all 693 modules with source files. Three more modules in the list
have no source file in Lean 4.37.0. The table is this full census with 259 functions measured
again after certify began to list every hypothesis of a claim. Together these have every kind of
claim in the table, and 18 of them moved from conditional to green. Of the green functions, 5,006 list additional memory conditions.
The **Lean source → C** count overlaps the table. In this snapshot, all 842 such proofs
are in the green group. Green alone does not identify the proof’s starting point. For
example, a **compiler IR → C** proof starts after optimization. **Lean source → assembly**
requires separate entry and compilation checks and is outside this count.

### A correction

The table is the census of the version before this one (commit 50dd543de2), except for 48 rows. This
version has not had a full census yet.

That census had 9,859 green and 478 conditional functions. 48 of its green functions are conditional.
Each of them takes an array or a string, itself or in a field, and its code, or the code of a constant
that it reads, calls an operation that writes bytes in place. The theorem without premises starts from
the memory right after the initializers, where the caller has made no such object yet. The theorem for
every caller has premises. The report of that version did not tell the two apart, and the report of this
version does. The theorems and their proofs are unchanged.

We asked for each green function what it takes, and got an answer for 9,800 of the 9,859. 2,973 of them
take an array, a string, a thunk, a reference or a task, and for 408 of these the census shows no
theorem from every memory. We ran an earlier build of this version’s certify, from before its last
changes to reports and to some claims, on 143 of the 408. These 48 are conditional and the other 95 are
green. We did not run the other 265. We expect them to stay green, because the call graph of their
compiled code never reaches such a write, and for such functions certify adds a theorem that covers
every array and string of the caller. That is an argument and not a measurement. It held for each of the
27 such functions that we picked at random and ran: they are among the 95.

Another 878 green functions take other objects, such as lists, and the reports that we read show no
theorem from every memory for them either. We picked 40 of them at random and ran the certify of this
version on them. All 40 are green. The others are unchecked. For some of them the claim leaves out
values that hold an array or a string of the caller, and the report names this domain
([`reachedValues`](TRUST.md)). The 59 functions without an answer are unchecked too, and count as green.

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

The principal theorem determines the verdict. The JSON field `listedClaims` gives
other theorems and their own premises. For instance, a counted function may have
a second claim about a [held heap](TRUST.md#what-a-held-heap-guarantees).
A second theorem adds no row to the census. The role `unlinked` marks a claim about the C code
of the function without the bodies of the functions of other modules. It stays beside the claims
with these bodies when those need more of the caller.

- Check `level1Scope` for the runtime and `premises` for what the caller must supply.
  A theorem about a run from a reached heap can have a different scope from one
  about an arbitrary heap.
- In the texts of `premises`, an object *is counted* or *has a count* when it is not
  persistent. So an object with a stuck count is counted too: a count so large that a
  release no longer changes it. `ReleasedObjects` is the exception and asks only about the
  object arrays, thunks, references and closures whose count is a number. In
  `PayloadHeaders`, a file or a lock has *its class* when the class word at its block names
  one of the plain classes, which are the files and the four kinds of locks. It need not be
  the class of this object. `ReleasedTie` has both texts, each with its own meaning.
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
  `adapted` or `linked-adapted`), what only this initializer calls is in none of these lists.
  Claims with the role `unlinked` are about a second file, without the linked bodies. Then the
  lists also have what the code of the module calls, with every initializer, which is never less
  than this file has. So a linked function is in `otherModuleCalls` too.
- `closuresRun` distinguishes closures passed by the caller from closures built
  in the module. A hypothesis about calls of the latter keeps a result conditional.
  When `localWorld` is present, its theorem covers callbacks from the listed
  [certified functions](../CertiLean/EndToEnd/Closing/Closure/World.lean).
- `worlds` is a claim without that hypothesis. It is about the terminating runs of
  callers where the arguments, the closed terms of the function and those of the
  functions in one closed set of [certified
  functions](../CertiLean/EndToEnd/Closing/Closure/Everywhere.lean) of the program reach
  only closures of functions in this set, whichever it is. A certificate of every
  callback alone [is not enough](TRUST.md#premises). Its `domains` say this in words. A
  `member` theorem means that `lean_apply_n` can call the C function, so that the
  function can be one of them. `needs` names the functions that every set of certified
  functions for this claim has and that this certificate does not certify. Each needs a
  certificate of its own. `stored` names the functions and constants from which the
  closures in the closed terms of the function can come. Lean puts a closure that
  captures nothing into a closed term, so the function of such a callback is in `stored`
  and not in `needs`, and the set has to have it too. A name in `stored` can also return
  closures of other functions, which [the list does not name](TRUST.md#premises). The
  programs of the claim are those that have an initial memory and contain the C file of
  the certificate: this file alone, or with other files that define none of its
  functions, or the same ones up to the names of local variables. When a natural literal
  of the module calls `lean_uint64_to_nat`, the program also has this function of
  `lean.h`, and the scope names it. For the names of local variables, one bijection of
  names renames all local names of a function, and it moves the name of no definition of
  the whole program. Lean gives other names to the local variables in the C file of the
  whole module. certify does not check that this file contains the C file of the
  certificate. The commands `certilean_module` and `certilean_in_module` [prove
  it](TRUST.md#what-is-not-proved) for a given certificate, for the C file that Lean
  writes for the elaborated source of the module. One program has to contain the C files
  of all certificates of a set. Two empty lists do not say that such a set, a program
  and a caller exist.
- `callbacks` in `worlds` is `certified` when the certificate also certifies every function
  of which the module builds closures. Then there is a [second
  claim](../CertiLean/EndToEnd/Closing/Closure/EveryWorld.lean). It is proved for the
  terminating runs of callers whose arguments and closed terms, and those of the functions
  in the set, reach only closures of one closed set of certified functions, or of the
  functions that this module itself builds closures of and certifies. The set can be empty.
  Otherwise the field gives the reason. `closedTerms` is `none` when the module of this
  certificate reads no closed terms. With `computed` the [claim](../CertiLean/EndToEnd/Closing/Closure/ClosedTerms.lean)
  has no condition on the closures in the closed terms of the function. In its place it has
  the premise that these closed terms contain what the program computes: the static objects of
  the C file and the results of the initializers. With `domain` the condition on them stays.
  `closedTermsText` is this premise, or this condition with the reason why it stays. When
  certify needs a [second certificate](TRUST.md#premises) for these claims, all fields of
  `worlds` are about that one.
- `initializersRun` names once cells whose source initializers must terminate.
  A filled-cell result describes the call after initialization. It says nothing
  about the lock used on first access.
- `assumptions` lists [registered hypotheses](TRUST.md#assumptions). Each has a
  checked example. Its general proof remains open.
- `notAdded` lists the further steps that ran and added no theorem, each with its `step` and
  the `reason`, for instance a limit of heartbeats. A claim that another attempt has added is not
  in it. The verdict does not need these steps, but with one of them the report can give fewer or
  weaker claims than another run with a higher limit. Some steps of the
  decision that stop for another reason are missing here. The trace `CertiLean.kernel` has them.
  The text report has a line `not added:` for each. No field means that no such step was recorded.
- A rejection gives the phase and reason. A function may have several blockers,
  so adding blocker counts can count the same function more than once.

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
for key in ("names", "green", "given", "initializers", "assumed", "conditional",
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
[JSON examples](../contrib/lean-4.37-json/README.md) explain what equations would be needed. Of the
other 116 controls, 75 come from one file of range expressions, so they say little about other
projects. The public goals are uses of `native_decide` in other people's files.

### Which mode to use

| Write | When | What the proof says |
| --- | --- | --- |
| `certified_decide` | Any closed decidable goal. Start here. | The goal. A proof through C also says that the compiled C function computes the decision. |
| `certified_decide +fast` | You only need the goal. | The goal, proved in Lean. Nothing about C. |
| `certified_decide (share := 0)` | You want the certificate about the C. | The goal, and that the compiled C function computes the decision. |
| `certified_decide +native` | One run of a program should replace the evaluation in the kernel. It needs the [assembly package](../Asm/README.md#certified_decide-native). | The goal, from the run of an executable whose assembly is proved to compute the decision. It adds one axiom for that run. |
| `native_decide` | You accept Lean's compiler, the C compiler and the runtime. | The goal, with an axiom for the answer. |

The first three modes use at most `propext`, `Classical.choice` and `Quot.sound`. The benchmark has the
[CPU time and memory](../audit/decide/native/results.md#cost) of each mode on the public goals.

### How the decision proof works

The tactic takes the first proof that it finds, and it looks in Lean first. The kernel evaluates
the decision, as `decide +kernel` does. Then Lean's symbolic evaluator `cbv` computes it by proved
equations, which also covers recursion that the kernel cannot unfold. Then rewriting changes the
goal. Four kinds of goals start with rewriting, since a rule can avoid building a container: those
about the size of a list or an array, about its members, with `all` or `any`, and with a comparison
`a == a`. An attempt that shows that the goal is false ends the search. Rewriting shows this only
when the kernel has checked that the goal equals the false one, with the standard axioms.

If none of this gives a proof, the tactic certifies the compiled decision. `+fast` stops before
that step, and `(share := 0)` starts with it, for when you need the certificate about the C.
`+verbose` says which proof succeeded and why the attempts before it failed. The trace option is
`set_option trace.CertiLean.decide true`.

The proof through C has two routes. Both end at Clight. The
[assembly packages](../README.md#optional-assembly-packages) need separate evidence.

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
list length into a range size. Lean proves that the decisions agree. The C
proof covers the simplified program. The assembly entry keeps the original root.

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
and with `(share := 0)` 2 times, or 3 times with such a literal. The kernel checks inside certify have counts of their own. These
limits count steps and allocations, so they bound neither time nor memory.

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
