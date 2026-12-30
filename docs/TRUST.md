# What is proved and what is trusted

The theorems of this repository hold for stated programs and under stated premises, and they rest on a few things that
no proof checks. Versions: Lean 4.37.0 (`lean-toolchain`), CompCert 3.18 (tag v3.18) for the transcribed Clight
semantics, and CompCert4Lean at commit 0aeaf3278af8, a Lean port of
CompCert 3.17, for the assembly package.

## Reading a certificate

- **Start with the theorem.** `#certilean f` reports the checked claims, input
  restrictions, runtime, premises and axioms. The axiom audit checks imported
  declarations under both `CertiLean` and `CertiLeanCertify`. The standard allowance
  is `propext`, `Classical.choice` and `Quot.sound`.
- **Level 1 starts after optimization.** For each terminating optimized run, the C
  model can match that run. Check the memory and callback conditions. An optimized
  replacement may differ from the Lean definition. A proof of a static value
  describes stored data and need not describe a function call.
  [Caller proofs](#proofs-of-callers) list the obligations on imported functions.
- **Level 2 starts at the definition.** Every execution on a represented input ends
  with the Lean result. The theorem names the representation, input domain and
  runtime. Read `total` and its scope in the module report.
- **Level 3 covers named assembly entries.** The theorem describes the behavior
  of the checked CompCert program. The assembler, linker, operating system and
  physical processor remain outside that proof.
- **Check the boundaries.** Lean checks the model proofs. Applying them to a build
  depends on the recorded inputs, C text comparison, translation to Clight,
  memory layout and external calls. An [any-runtime theorem](#applying-a-claim-to-the-installed-runtime)
  identifies the missing external outcome that would have to be ruled out to
  deduce a matching return.
- **Separate proof checking from measurement.** [The coverage exporter](../scripts/site/reports.py)
  checks the module inventory and summarizes the reports. Its classifications,
  [coverage chart](../scripts/site/snapshot.py) and [independent recount](../scripts/site/check.py)
  are ordinary programs. Each module report records compiler dependencies separately
  from the axioms of the generated proofs. [Coverage](COVERAGE.md) explains how
  to reproduce the table.
- **Decision proofs have their own trust boundary.** Inspect the axioms of the
  resulting theorem. The optional native execution mode trusts an observed exit
  status. Default and fast proofs require no such observation.

## The pipeline

```text
Lean definition
  -> impure LCNF                 Lean's compiler (not verified here)
  -> C text                      EmitC.Direct, which the kernel can evaluate, compared at build time
                                 with the text of Lean's own emitCForDecls
  -> Clight program              ToClight, with the parts of lean.h it needs (Runtime/Header)
  -> Clight execution            CompCert/V318 (Concrete.clightModel)
  -> CompCert assembly           in Lean (packages/Asm/), with CompCert's compile equation as a premise
```

Both **compiler IR → C** and **Lean source → C** end at the Clight function in
`Concrete.clightModel`. The first starts from `Exec`, our semantics of the stored impure LCNF body.
The second compares the Clight result directly with the Lean definition.

**Lean source → assembly** requires additional evidence. The [assembly package](../packages/Asm/README.md) has two routes to the x86-64 assembly model.
`CertiLean.computes` needs a closed Clight `Returns` proof for every encoded input, available for compatible
Lean source → C claims. `CertiLean.headline` uses the entry check's run of a `main` at fixed arguments
(`Declarations.runs`). Both use Clight agreement (H1, `ClightAgrees`) for closed runs of
checked programs and require successful translation and compilation.

## What is proved for every function that certify accepts

`certilean f`, and `lake exe certify <Module>` for every function of a module, records `f`'s impure LCNF, prints
its C with `Direct`, lowers it to Clight and tries its routes in turn. Each route rests on general theorems, proved once
for every program that meets the route's conditions. certify checks those conditions on `f` by kernel evaluation and
states `f`'s theorems as instances. The kernel checks each instance, and `#assert_axioms` checks that it uses only
`propext`, `Classical.choice` and `Quot.sound`. A theorem `f.certified.*` is about the one function `f`. Nothing is
claimed about a function that certify rejects, and its report gives the phase and the reason. Every name below
`f.certified` belongs to certify: a source that declares one of its own there, such as `f.certified.once_units`, can
make certify reject `f`.

The theorems, by proof scope (`CertiLean/Source/Claim.lean`):

- `f.certified.refines`, compiler IR → C, `EndToEnd.Refines` and its variants: every execution of the stored impure LCNF body
  is matched by Clight steps of the lowered function, ending in a related state. The theorem says that there is such a run of
  the C code and nothing about its other runs. It does not mention the Lean definition `f`, and it is vacuous on inputs where
  the body has no execution.
- `f.certified.computes`, on the call route instead of `refines`: from every memory, some finite run of the call on the
  words of the arguments returns the word of `f a`, in a memory that keeps every existing block
  (`Runtime.Header.Inline.Computes`). It is an existential statement, says nothing about the other runs, and is not
  counted as compiler IR → C refinement. If the report also lists `bodyRefinement`,
  that separate theorem supplies the Level 1 claim, with its own conditions.
- `f.certified.returns`, when every way through the body returns a scalar: from every memory and continuation of every
  runtime interface, some run of the call returns the scalar that the body computes (`EndToEnd.Returns`, also an
  existential statement).
- `f.certified.total`, Lean source → C, `Source.Claim.TotalCorrect`: every run from a represented input terminates, and its
  result represents `f a`. Total correctness implies partial correctness (`TotalCorrect.partialCorrect`). certify states it for
  functions whose parameters and result are scalars (`Bool`, `UInt8` to `USize`, `Char`, enumerations and one-field
  structures of these), for small `Nat` results (the scope `tagged Nat < 2^63`), and for a few other shapes, such as
  `lean_box(0)` of a type with one value or a constructor that the module route reads from the final memory.
  The [counted route](../CertiLean/Tactic/Certify/Counted/Total.lean) states it in three ways. For scalars and small
  `Nat` or `Int` arguments it proves a theorem for each C function that the call reaches. For a result that is another
  number, such as a `Fin n`, or the one value of its type it uses its own claim. For a function that returns an argument
  or a field of one, such as `id` and `Option.get`, the inputs are all argument trees that a caller can build. The first
  two hold at every runtime interface when no run of the call reaches an external function. Parameters that the
  compiler erases, types and proofs, are quantified in the statement, and their C arguments are `lean_box(0)`.
  [Constructor tests](../CertiLean/EndToEnd/Evaluation/ObjectTest.lean) cover all represented inputs.
  The last argument must carry the constructor tag of the Lean value, possibly inside a structure
  with a single data field. The proof checks the emitted branch, the calls that read the tag and
  the Boolean result on every constructor. It allows arbitrary values for ignored arguments.
  If Lean introduces a wrapper, the proof follows the call and return through both functions.
  At quotient types such as `Std.ExtTreeMap`, every source value has a representative and
  every representative must give the right answer.

  [Returning an argument](../CertiLean/EndToEnd/Evaluation/Retain.lean) can require a reference count
  increment. The proof checks that operation and shows that C returns the same word on every valid call.
  For any representation in which a word determines its value, the returned word represents the Lean result.
  For example, `Fin.cast` changes the bound in the type while preserving the number stored at runtime.

  [Numerical comparisons](../CertiLean/EndToEnd/Evaluation/Comparison.lean) cover tagged and heap-allocated
  `Nat` and `Int` operands. The proof checks the emitted call, its wrapper and the helper functions it reaches.
  The result byte must equal the Boolean or decision computed by Lean. For example, a comparison of string
  positions tests their byte offsets. The proof also shows that equal offsets determine equal positions in
  the same slice.

  A [global getter](../CertiLean/EndToEnd/Evaluation/NamedGlobal.lean) returns exactly the word
  in the named slot. Lean checks the symbol and the source equation. Interpreting that word
  as the named Lean value requires a representation that survives extension of the memory.
  The getter proof leaves initialization to the producer.

  A [wrapper](../CertiLean/EndToEnd/Evaluation/NamedCall.lean) can pass arguments, globals and fresh
  closures to another declaration. Lean checks the source equation, the callee at the actual
  address and the argument order. The caller must supply a represented input and any required
  initialized cells. The result depends on the callee's contract, support for the allocations
  and functional behavior of reachable external calls. The contract includes preservation of
  the wrapper's frame. The [argument proof](../CertiLean/EndToEnd/Evaluation/ArgumentSetup.lean)
  covers the entire sequence of loads and allocations.

  Direct calls check the callee, argument order and Clight wrapper. Numeric inputs may be tagged or live
  MPZ values and may alias. The proof requires readable reference counts, writable for nonzero counts.
  A right shift needs an exponent below 2^32 or a zero result. A constructor getter checks the selected
  object slot and retains the number it reads. The slot must be readable at byte offset `8 + 8 * index`
  with `index < 256`. String comparisons require complete UTF-8 strings whose byte sizes plus 33 fit in
  64 bits. A tagged byte or character count must be below 2^63.

  For a sequence of arithmetic calls the proof tracks which reference
  each operation owns. A big integer can share its block with a result.
  In particular, taking a remainder with divisor zero can return the numerator.
  [RetainedRelease](../CertiLean/EndToEnd/Evaluation/RetainedRelease.lean)
  checks the increment and the matching release before the next operation.
  The scope identifies the chosen big-number outcomes.

  [Returning a closure](../CertiLean/EndToEnd/Evaluation/Partial.lean)
  checks the entry and its fixed arguments. When the compiler creates a
  [forwarding entry](../CertiLean/EndToEnd/Evaluation/Forwarder.lean),
  the proof also checks the exact order of the application. For a
  [partial application](../CertiLean/EndToEnd/Evaluation/PartialPrefix.lean),
  the argument representations must survive release of the old closure.
  Calling the stored operation still requires its contract. The invocation
  theorem for a forwarded call requires a runtime with silent calls.

  [Cached results](../CertiLean/Tactic/Certify/Cached/Claim.lean)
  use a checked replay, an inhabited calling domain and an exact decoder.
  [With no static pointers](../CertiLean/Tactic/Certify/Cached/WithoutStatics.lean)
  the initial source heap is empty. Direct assignments and once cells
  use the same table of values. A proof of the warm getter covers calls
  after placement of the replayed graph. A claim about running C initializers
  requires the separate initialization theorem. A
  [tagged scalar](../CertiLean/EndToEnd/Evaluation/Cached/Tagged.lean)
  must encode back to the same payload. If no decoder exists for an element
  type, only the empty list or array can pass that element check.

`certify` does not emit a standalone proof of partial correctness against a specification (`Source.Claim.PartialCorrect`).

Each theorem holds in a runtime scope, which the report names (the JSON fields `level1Scope` and, for
`f.certified.total`, `level3Scope`). `Concrete.clightModel` fixes every C operation and leaves only the external calls
to a `Concrete.Runtime.Interface`. The widest scope is every runtime interface, so the theorem holds whatever the
external functions do. The claims over every base runtime ask for one that meets `RouteRuntime`. The counted route has
the runtime `EndToEnd.headerRouteBaseAt`, with or without contracts. Other scopes are the runtime
`IsScalarRuntimeLayer.extend base` for every `base`, the runtimes `GeneratedRuntime base`, the one runtime
`EndToEnd.dispatcher` of the program, alone or with the contracts of functions for big numbers, and the program's
initial memory only. [Applying a claim to the installed runtime](#applying-a-claim-to-the-installed-runtime) says what
the scopes with contracts ask for.

## Closed decision procedures

`certified_decide` first looks for a proof in Lean: the kernel's own decision, as in `decide +kernel`,
then symbolic evaluation, then rewriting by proved equations. A goal about the size or the members of
a list or an array, with `all` or `any`, or with a comparison `a == a` starts with rewriting. So do
[equations about ranges, string hashes and signed conversions](COVERAGE.md#decision-procedures).
The kernel checks such a proof and the tactic checks its axioms, so this adds no trusted item. It says
nothing about C code. The rest of this section is about the proofs from C code. The tactic tries them
when it finds no proof in Lean, and `certified_decide (share := 0)` tries only them.

For these the tactic records the decision and checks its compiler bridge once. When the root
and a separate callee both allocate closures, it tries replay first to avoid expanding the
same calls during symbolic search. Otherwise it starts with the ordinary certifier. The
[replay proof](../CertiLean/Contract/Replay.lean) checks a closed entry in the linked Clight
program. `Replay.check` looks up the entry and initializes the globals. `Replay.total` proves
that all executions from this memory, with the recorded arguments at any call continuation,
terminate and return the specified value. Each accepted step has a derivation and a unique
successor, including calls of external functions. Fuel limits proof search. It adds no
termination assumption to the theorem.

This is the root route. A goal with fixed-width integer literals (`UInt8` to `UInt64`, `Int8` to
`Int64`) has a second one, the [run route](../CertiLean/Tactic/Decide/Run.lean). The tactic takes it
when the root route gives no proof; with `(share := 0)` it comes first. The literals become
parameters of a decision function `g`, and `certify` proves Lean source → C correctness for `g` over
every input. Compiled code proposes a run of the C function of `g` on the literals; nothing
about that evaluation is trusted. The kernel checks the equation
`Replay.checkRounds … = some (f, out true)` under `Replay.heap`, the handler of the program's
dispatcher. [`Replay.of_checkRounds`](../CertiLean/Contract/Replay.lean) combines the claim
and the run. `g lits = decide p` holds by unfolding `g`, so the kernel does not evaluate
`decide p`. When the C code returns `false`, on either route, the kernel checks a proof of
`decide p = false` before the tactic says that `p` is false.

[Heap replay](../CertiLean/Contract/ReplayHeap.lean) uses the program's dispatcher.
[Literal replay](../CertiLean/EndToEnd/ReplayLiteral.lean) uses `Replay.literalRuntime`.
It checks string objects against their UTF-8 bytes and header fields. Comparisons use
unsigned lexicographic byte order. Slice comparisons check both tagged offsets and the
length against both byte arrays. Exclusive append grows the destination when needed,
copies the old bytes, frees the old allocation and uses `stringAppendMemory` for the suffix.
[Character push](../CertiLean/Contract/String/Push.lean) accepts a Unicode scalar
and a string with count one. It checks capacity, writes the scalar's UTF-8 bytes and
terminator and updates both lengths. `StringPush.result_rep` proves the resulting string
for in-place writes and growth. Shared push remains outside literal replay.
The counted route covers shared push under the string write contracts below.

For a persistent or single-threaded shared string, append follows
[Lean 4.37's copy path](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/object.cpp#L2196-L2254).
The checker requires an unmarked header. It copies the left string including its terminator
into a fresh allocation with twice the final byte size including NUL, checks the release
of the original reference, then validates both strings in the resulting memory.
The in-place append theorem on the fresh destination proves the result represents the
concatenation, even when the original arguments alias. Negative counts are unsupported.

For `lean_string_posof`, replay models the byte length of the prefix before the first
matching Unicode scalar, or the entire string when absent. It checks the string in
memory, the character, the tagged result bound and the release of one reference.
Agreement with the exported search implementation remains a runtime assumption.

[Name replay](../CertiLean/EndToEnd/ReplayName.lean) reads each prefix, component and
cached hash from the LP64 heap. It checks the hash and compares the decoded names
structurally. The checker proves its byte comparison agrees with that equality.
The body of `lean_uint64_mix_hash` in `lean.h` is proved to compute the hash model
([MixHash.lean](../CertiLean/Contract/MixHash.lean)). Agreement of the `lean_name_eq`
model with its runtime implementation remains an assumption, stated as a contract
([NameEq.lean](../CertiLean/Contract/NameEq.lean)): on two names whose cached
hash words come from one function of the name, whichever it is, the call answers whether the
names are equal and leaves the memory unchanged. The domain needs the hash words because on two
different pointers the C function (`object.cpp:2883-2913`) answers "different" as soon as they
differ. The counted route uses this contract for the calls of `Lean.Name.beq`. Its source step
exists only on such names (`NameAt`), and certify prints this as the domain of the claim: the
claim says nothing about a call on a name with another hash word. Compiled code builds no such
name, since the constructors of `Lean.Name` compute the word from the hash of the prefix and
that of the component. A test has a memory with two such objects of one name at different
addresses, under all conditions of the route
([NameObjects](../tests/CertiLeanTest/Certify/NameObjects.lean)).

String and slice hashes use the runtime's
64-bit hash on the selected UTF-8 bytes. Replay checks the canonical decimal representation of large
natural literals. The [numeric model](../CertiLean/EndToEnd/ReplayNat.lean) gives large signed
and unsigned results a fresh block with a reference count, an MPZ tag and a variable-length
little-endian payload. `mpzMemory_sound` proves freshness and readback. `buildNat_sound`,
`buildInt_sound` and `decimalCall` relate the checks to the runtime contracts. The payload
models the integer abstractly. GMP's physical layout remains outside the proof.
The signed LP64 wrappers interpret the input word as an Int64. For a nonnegative
heap integer, conversion to Nat checks the read, releases the input reference and
builds the result in the resulting memory. The platform width operation checks
the unit argument and returns the model's word size in bits without changing memory.

[Array replay](../CertiLean/EndToEnd/ReplayArray.lean) uses the array contracts for allocation,
replication, size, borrowed and owned reads, and pushes. It checks the header, sizes and
index before reading a slot. Push reuses an exclusive array with spare capacity, grows a
full array or copies a shared one. `pushArray_result` proves that a successful exclusive
push represents list append for any element representation whose canonical words remain
valid in the result memory. The proof covers both growth and reuse. Shared copies retain
references. Set, swap and pop require exclusive ownership.
[Conversion replay](../CertiLean/EndToEnd/ReplayArrayList.lean) uses the boxed-array contract
for tagged elements. If a slot contains a pointer, the checker traverses the array in reverse,
retains each element, builds the list cells and releases the array. It also models byte array
construction, size, validation and reads. The LP64 model boxes `UInt64` and `USize` with the
scalar allocation contract and checks the constructor header and payload before unboxing.
`unboxWord_of_boxWord` proves the round trip for every successful allocation of either kind.
Big integer conversions read the modeled integer and take the low bits of the requested
width, sign-extending narrow signed returns.
List conversion transfers the fields of an exclusive spine to an array, freeing each cell.
An owned read increments a pointer’s reference count. Tagged scalar reads leave memory unchanged.
The dispatcher handles releases in both modes (`releaseCall`). Its deletion worklist follows
constructor fields, closure captures, array elements, the value and the closure of a thunk and the
value of a reference. Strings, scalar arrays and MPZ objects have no object fields to follow. These
contracts describe the runtime effects. The C++ implementations remain outside the proof.

The rules for closure applications cover one case: the applied value is a closure object of total arity at most 16, and
the call passes exactly the arguments that it still needs. An application with fewer or more arguments has no step in
the source model, so no claim speaks about a run with one. Of the shared closures one kind is left out too: a
thread-shared closure with a single reference left (count word -1, `SharedClosureKept`, `sharedClosureKept_iff`). There
the C release frees the closure and releases its captured values before the call (`release_lastThreadShared`).

In the case that the rules cover, Lean 4.37's `lean_apply_1` to `lean_apply_16` (`src/runtime/apply.cpp`) release the
closure before the call. An exclusive closure block is freed, then its function runs on the captured values and the
arguments. A shared one has its captured values incremented and its count decremented, then its function runs. The
source rules ([exclusive](../CertiLean/Runtime/ClosureApplication.lean),
[shared](../CertiLean/Source/ClosureApplication/Shared.lean)) and the C rules (`ClosureApplicationRuntimeLayer.Call`)
take these steps in this order. We compared it with the text of `apply.cpp` at v4.37.0, which is no proof about that
file. Both C rules ask that the block has the tag of a closure (`ClosureTagRead`). With more arguments than the closure
needs, the C code works in another order: `apply_oversat` calls the function on the first ones while it still holds the
closure, and then applies the result to the others.

[Closure replay](../CertiLean/EndToEnd/ReplayApply.lean) layers the existing
`ClosureApplicationRuntimeLayer.Call` relation over literal replay. Each saturated application
uses the preceding layer for its callee. The checker proves the callee returns with a unique
result and memory, from the memory after the closure release. The depth limit is eight. Unsaturated
calls and calls requiring the array convention are outside this route.

For single-threaded object initialization, replay checks `OnceColdRuntimeLayer.Call`.
After locking, state zero requires the initializer call, slot store, persistence walk and
publication. State one skips initialization. Both paths unlock before reading the result.
An initializer may itself read an object cell, up to eight nested handler calls.
The [persistence walk](../CertiLean/EndToEnd/ReplayMark.lean) skips tagged values and
objects already marked persistent. For counted objects it requires a block beyond all
globals, a successful store of zero to the count and valid reads of the object fields that
the header's tag selects: the fields of a constructor, the fixed arguments of a closure or
the elements of an array. Scalar arrays, strings and big numbers have no object fields.
Other kinds of objects stop the walk.
The stored count prevents repeated visits from descending into the same object twice.

If ordinary replay fails, `localStart` can prepare a standalone call by executing direct
object initializers in section order, skipping the root itself. These direct stores still
require tagged or already persistent values. This includes linked dependencies placed after the root.
The resulting memory appears explicitly in both claims through `inputsAt` and `totalFrom`.
Full module startup, import guards and concurrent publication remain open.

The kernel checks the replay equation once and checks the proposed output against the Lean root.
For a program requiring the word-conversion header, `wordRun_linked` and `wordRun_execution`
recover successful linking and execution of that exact program from one checked equation.
For equality of two `USize.ofNat` values below 2³², `portableEq` relates the decision to natural
number equality on either supported word size. When conversion alone fails for a true
result, `transportRun` can use a separately checked equality to rewrite the output of
the checked execution. The checker still requires the execution proof and audits both
total correctness claims. For example, a signed cast can be proved by checking both
32-bit and 64-bit words.

The optional `certified_decide +fast` uses only direct kernel reduction, symbolic
evaluation and rewriting by proved equations. It produces a proof of the Lean proposition
and audits its transitive axioms. It makes no claim about the compiler, a native execution
or the runtime.

The separate assembly bridge needs its own entry,
compilation and runtime proofs.

The optional `certified_decide +native` ([`CertiLeanAsm.Native`](../packages/Asm/CertiLeanAsm/Native.lean), in the
assembly package) goes on from the decision function `g` of the run route and its Lean source → C claim.
`computes_witness` compiles the C entry that calls `g` on the literals of `p` with CompCert4Lean's
verified compiler: the kernel checks the compile equation `transf_clight_program … = .OK tp` and the
theorem `computes`, that at every external-call model the only behavior of the x86-64 program `tp`
is to terminate with the word of `decide p`. The tactic prints `tp` as GNU assembler text, assembles
and links it, and runs the executable once. The printed program exits with status `40` for the result
`0` and `41` for `1`, since a run that fails often ends with `1`. At status `41` the axiom
`<root>.native.observed : Native.Exits image tp 1` records the run: `tp` terminates with a result
whose low byte is `1`. `image` is the SHA-256 of the executable, and the docstring of the axiom
gives the SHA-256 of the text. [`Native.of_exits`](../packages/Asm/CertiLeanAsm/Native.lean), proved for
every program and proposition, gives `p` from `computes` and the axiom. At status `40` the tactic
reports that `p` is false, after the kernel has checked the theorem `<root>.native.refuted :
Native.Exits image tp 0 → ¬p` for this `p` and the instance that decides it, and the audit has found
no axiom in it but the three below. The run is its premise. Any other outcome is an error. Neither
adds an axiom. `native_decide` trusts, for each goal, the compiled code of `decide p` as Lean's
compiler, its C emitter, the C compiler and Lean's runtime make it, through an axiom that it adds for
the answer. `+native` trusts none of these for the
goal's code: the C function is proved to compute `g` at every input, its compilation to assembly is
checked by the kernel against CompCert4Lean's correctness proof, and no runtime is linked: every
external function of `tp` is printed as a trap. What it trusts is one statement per goal, the observed
exit status, and with it the fixed printer `Native.text` (run as compiled Lean code on the compiled
value of `tp`), GNU `as` and `ld`, the Linux loader, the processor, and the observer that collects the
exit status and compares it with `41`. The bytes that run are not checked against the printed text. A
`+native` proof depends on this one trusted statement per run beyond `propext`, `Classical.choice`
and `Quot.sound`. The other modes of this tactic use at most those three. Before it closes the goal, the
tactic reads the axioms of the finished proof (`Decide.closeGoal`). It allows these three, and with
`+native` the axiom of its own run too.

## Premises

A premise is part of a theorem's statement. Nothing discharges it for you, and certify lists it.
A hypothesis that the report has no words for is listed as `another hypothesis of the claim` with the name of its head.
This is about the hypotheses in front of a claim. Those inside of a definition that states a claim are listed form by form,
including [conditions on closures](#conditions-on-closures).
Left out are variables of types that have values, the arguments of the function in a claim on its result (a proof that the
function takes is one, when its proposition is about other arguments that the claim leaves free), and hypotheses that only
say what a variable ranges over, as "the code map gives each function the pointer of its symbol" or "these two
local names of the C function are different". Each such
hypothesis is compared with the exact statement that certify makes
([Binders.lean](../CertiLean/Tactic/Certify/Report/Claim/Binders.lean)), and a test has a case that meets it. For the values of the
constants and once cells this rests on the table that certify builds: one row for each name, with its declared type.

- **At the entry.** Some routes state a premise about the state at the call (the report's field `premises`):
  `CountsReady` on the counted route (every object's reference count is in the `m_rc` word of its block),
  `ArgumentsReady` for the roots a function may release, and `CountsFit` when
  [the read checker](../CertiLean/Contract/ReadRoom.lean) needs room for
  increments before a release. This bound applies to the entry heap.
  A counted claim with `byteWrites` covers byte array pushes and slice copies. The switch applies
  to the entire claim, including branches that skip the write. Alongside the count, size and live
  bytes, [ByteSpace](../CertiLean/Contract/Byte/Area.lean) requires
  every width-one array, including unrelated and persistent arrays, to have a readable unmarked
  scalar array header at offset 4, readable exact capacity `c` at 16 and `24 + c < 2^64`.
  For every width-one array that is not persistent, `ByteOwner` also requires the modeled malloc size word `24 + c`
  at offset −8, freeable storage on `[−8, 24 + c)` and writable storage on `[0, 24 + c)`.
  Persistent arrays require read access only.
  A copy can leave an old buffer at −1 after a push at −2, with or without `drops`.
  A body in which counts, closed reads, joins and `cases` appear together can take the
  [counted route](../CertiLean/Tactic/Certify/Route/Claim.lean). At an arbitrary memory its claim also states the parts
  of [`RouteTie`](../CertiLean/Tactic/Certify/Route/Tie.lean) that the body needs, and the report lists them: every big
  number is the one of the model of big numbers (always); for a release, every closure whose count is a number has fewer
  than 2^16 fixed arguments, each object array, thunk and reference whose count is a number has its header and the words
  of its children at its block, each string, scalar array, file and lock that is not persistent has the header of its
  kind, the block of each of these strings, scalar arrays and object arrays has a capacity that can be read and the size
  computed from it, and each of these files and locks has at byte 8 the word of a plain class, not necessarily of its
  own; for a release or a closure, every closure is related to its block at one map of the function pointers; for
  `cases` on an object, the block of every object that is no constructor object holds its tag; for a foreign call that
  takes a file, a lock or a handle of the event loop, every such object has its class and a pointer to some C++ object
  at its block (`ExternalHeld`); for a write of a reference, the word of the value of every reference that is not
  persistent can be written (`RefsWritable`); for a call that starts a task or makes, resolves or reads a promise, every
  task and promise that is not persistent has its header and the words that the runtime reads of it at its block, a task
  without a value and a thunk can be written there, and every array, thunk, reference and external object that is not
  persistent lies in a block of `malloc` (`TasksHeld`); for a read of a scalar or `size_t` field, these fields of every
  constructor object are at its block (`ScalarHeapReady`). At the memories of `f.certified.refines_reached` all of them
  are proved but the last one, which stays a premise there (`ScalarsFilled`) for a body with scalar reads:
  `lean_alloc_ctor` leaves a scalar area of 8 bytes or more undefined, and a memory of the program may have one that no
  setter has filled yet.
  Such a body has a second claim without this premise, `f.certified.refines_reached_complete`. That claim is from the
  memories where each constructor object is placed together with all its scalar fields, set by the setters of `lean.h`
  to any values ([`CompleteFrom`](../CertiLean/EndToEnd/Closing/CompleteReached.lean)). It says nothing about a call
  between an allocation and the setters after it.
  A small body has claims that need none of these parts
  ([`addAnyMemory`](../CertiLean/Tactic/Certify/Counted/AnyMemory.lean)). When neither the body nor the functions that it
  calls touch a count or read the tag of an object, as in `Bool.and` and `Option.some`, the claim
  `f.certified.refines_any_memory` has no premise at all. A body that reads the tag of its argument goes to the shape
  checker. `List.isEmpty` is an example. Its claim `f.certified.refines_any_memory` holds at every memory in which the
  arguments are objects with the tags and sizes in `f.certified.shapes`. When the body begins with a `cases` without a
  default arm, `f.certified.refines_selected` is the same claim without this premise, since every terminating run of the
  source takes an arm. For a body with a default arm, or one that adds a reference, `f.certified.refines_tag` asks only
  that the discriminant is a constructor object of any layout or a boxed word below `2 ^ 32`. A body that adds a
  reference keeps the premise `CountsReady` in both of its claims.
  Other premises include `OnceStatics.Warm` (every listed once cell is already filled), `ParametersShaped` and `HeapBelowNext` on the shaped
  route (the arguments have the shapes that `f.certified.shapes` claims, and the heap's addresses are below its
  allocation frontier), and `GroundStatics.Placed`. The README counts these functions apart from the compiler IR → C proofs
  with no premise.
- **Runs of initializers.** A function that reads once cells can have the claim `f.certified.refines_initial_cells` of
  the counted route. certify evaluates the body of each initializer in the source, one after another from the initial
  memory of the program. When each evaluation has a result, the claim is
  [`CountedEvaluatedCellRuns`](../CertiLean/EndToEnd/Closing/FilledCells.lean): the initializers run in the source, they
  run in C and fill the cells, and the function refines from every memory reached from there, with no premise on the
  memory or on the arguments. Otherwise it is `CountedFilledCellRuns`, which has the terminating source runs of the
  initializers as its hypothesis. certify then lists the cells in the report's field `initializersRun`, apart from
  `premises`, because it does not show that their initializers terminate. When the report states another claim of the
  function first, this one is in `listedClaims` with its cells in the same field. Both claims store each result as
  `lean_obj_once` does, but they do not run `lean_obj_once` or its lock, so they do not say that a call of
  `lean_obj_once` reaches that memory. When the function, a function of its module or an initializer reads a scalar
  field or compares names, the memories after the initializers are those where each constructor object is placed together
  with all its scalar fields, as in `f.certified.refines_reached_complete`, so the claim says nothing about a call between
  an allocation and the setters after it.
- **Returning a cached scalar.** For a reader such as `Int32.minValue`, the claim
  [`f.certified.total_warm`](../CertiLean/EndToEnd/Claim/OnceTotal.lean) proves two things.
  Starting in the program's initial memory, there is a run that executes the initializers and
  returns the value of the Lean definition. For every caller with a valid heap and the right
  value in the cell, the call terminates and can return only that value. The proof constructs
  such a memory and shows that the globals outside the cells and the allocation frontier are
  unchanged there. The first result gives one run. It makes no uniqueness claim about a call
  racing another thread to initialize the cell. The report gives the theorem in `warmTotal`
  and the domain in `warmScope`.
- **Static objects.** When a module reads closed terms but no once cell, the counted route can give
  `f.certified.refines_initial_statics`
  ([`StaticModuleRunsAt`](../CertiLean/EndToEnd/Closing/Static/Runs.lean)). Its initial memory already contains the
  static objects of the C file. The claim covers calls from there and from memories reached by placing closures
  and constructor objects with their scalar fields. It adds no premise on memory or arguments. It holds for every
  map that gives the functions of the program their pointers. Program startup is outside this claim.
- **Arguments that the memories of a claim do not hold.** The memories of `f.certified.refines_reached` are those that
  a caller makes from the initial one with closures and constructor objects
  ([`ReachedFrom`](../CertiLean/EndToEnd/Closing/Closure/StaticReached.lean)). No array, string, thunk, task or mutable
  reference of a caller is in any of them. Other claims are only from the start of the program: its initial memory, or
  the one after its initializers. No object of a caller is there at all. certify reports a claim without premises as one
  only when its memories can hold what the function takes. See the
  [conditions on closures](#conditions-on-closures). Otherwise it puts `f.certified.refines`, the
  claim at any memory, first, with the premises of that claim. `listedClaims` then has the others, each with its
  `scope`: the reached claim, and the claim from the start of the program in the role `start`. When the only claim is
  from the start of the program, its premise says that. certify looks for arrays and the like in the type of each
  argument and in the fields of its constructors, at any depth, and for other objects in the signature of the C
  function. When it cannot tell, it takes the argument for such an object: at an opaque type, at a type that depends on
  a value and does not reduce, after 256 types, and when a limit stops the search.
  A claim at these memories can cover some calls of a function and not others. The report states what it leaves out as a
  domain, and its field `argumentDomains` has the name of each one:
  - `reachedNumbers`, for a function that takes a `Nat` or an `Int`. The memories hold no big number of a caller, so the
    claim is for the numbers that `lean.h` keeps in a boxed scalar. The claim `f.certified.computes` of the call route
    holds at every memory, but it has this domain too: its statement passes only such numbers.
  - `reachedValues`, for a function that takes a value whose type does not say what it holds: a value of a type
    variable, a function value, or a value of a type that is a field of another value or of an index. A list at a type
    variable can be a list of arrays, a closure can have captured a string, and with `structure Box where carrier :
    Type` a value of a family `Boxed ⟨Task Unit⟩` can have a task in a field of the type `box.carrier`. The claim
    covers the calls where such a value holds no array, string, thunk, task, mutable reference or big number.
  - `imageValues`, for the same functions at a claim on constructor images
    ([`ImageRuns`](../CertiLean/Tactic/Certify/Route/Images.lean)). Such a claim holds at every memory, but it places the
    arguments in it itself, as constructor objects with boxed scalars and small numbers. So it covers no call with a closure either.
- **Runs of closures.** A claim about a body that applies closures assumes that every call of their functions is a run of
  a C function of the same file, which returns an object and keeps the caller's locals and the premises on its memory.
  certify reads this hypothesis off the statement of each claim into the report's field `closuresRun`. There `arguments`
  says that it covers closures that the module does not build, such as those from the arguments, and `built` names the
  functions that the module partially applies itself and whose runs the claim assumes. The counted route derives the runs
  of the functions that it certifies in the same module, at every nesting depth, and lists the hypothesis on the others
  as the premise `ArgumentClosuresRun`. It has this hypothesis once for each nesting depth
  ([`RouteForeignClosuresAt`](../CertiLean/Tactic/Certify/Route/Closures.lean)), and a call at one depth may apply
  closures whose calls are at the depth below. For the closures of any set of functions of one program that have such a
  claim it is a theorem, [`World.closuresRun`](../CertiLean/EndToEnd/Closing/Closure/World.lean), and
  [`certilean_world f`](../CertiLean/Tactic/Certify/Route/World.lean) states the claim of `f` over the closures of the
  functions of its own module, and of those that `with_members` adds to it, with no such hypothesis. A closure of a function
  with a borrowed, void or scalar parameter or a scalar result has the boxed version of the function, and the command adds
  this version for `f` and for the requested functions.
  When a claim of a function has the hypothesis, certify also looks for its claim over all worlds,
  [`RefinesOverWorlds`](../CertiLean/EndToEnd/Closing/Closure/Everywhere.lean), and reports it in the field `worlds`. It
  has no hypothesis on runs. Take any program that contains the C file of the function (and `lean_uint64_to_nat`, when a
  literal of its module calls it, see below), and any world of certified
  functions of this program that has every function which their modules partially apply. The function refines from every
  caller where the arguments, the closed terms of the function, the closed terms of all functions of the world and the
  values that other threads can store reach only closures of functions of the world, at any depth of fields and captured
  values. The last ones are the values of all interleavings that the claim is applied to ([Other
  threads](#other-threads)), also of those at a call that this run does not make (`ForeignAnswers.Stores`). The report has
  this condition on the callers as a domain of the claim. Every call keeps it
  ([`World.closures_kept`](../CertiLean/EndToEnd/Closing/Closure/WorldReached.lean)). So a caller that starts without
  closures and gets closures only from functions of the world always meets it, when these closed terms and the values of
  other threads do. The other claims stay in the report with their hypothesis. [`certilean_everywhere f`](../CertiLean/Tactic/Certify/Route/Everywhere.lean) adds the same
  claim after `certilean f`. When `lean_apply_n` can call the C function of `f`, it also proves that `f` can be a function
  of a world (`CertifiedIn`, the field `member` of the report). A function with a scalar or void parameter or a scalar
  result has no such C function, and its boxed version has to be certified in its place. The proof does not say which C
  function the compiler puts into a closure of `f`: with a borrowed parameter that is the boxed version too. The test
  [`Everywhere`](../tests/CertiLeanTest/Certify/Everywhere.lean) has a program of two C files, a closed world of functions
  of both, and a run in C in which each applies closures of the other.
  - A program *contains* a C file when it has the definitions of the file, up to the names of parameters, local variables,
    temporaries and labels ([`ContainsUpToLocals`](../CertiLean/EndToEnd/Contains.lean)). Lean numbers the local variables
    of a C file over all of its functions (`emitFns` in `src/lean/Lean/Compiler/LCNF/EmitC.lean`), so a function has other
    local names in the C file of the whole module than in the C file of a certificate. That this does not matter is a
    theorem about our Clight semantics: in the program with other local names every call returns the same value in the same
    memory with the same traces ([`renameLocals_returning`](../CertiLean/CompCert/V318/Concrete/RenameLocals.lean)). There
    are two restrictions. One bijection of names renames all parameters, local variables, temporaries and labels of a
    function together. It moves no name of a definition of the whole program, also of a definition from another file,
    because a body names a global in the same way as a local variable. So a program with `int a = 0;` and
    `int f(int b) { return b; }` does not contain a file with `int f(int a) { return a; }` in this sense, though its `f`
    does the same.
  - Besides these names two kinds of functions may differ. A function that the file only declares can have its
    definition from another file, unless it is a function of the Lean runtime. A function of the form
    `lean_object* f(uint8_t builtin)` can have another body. The function that initializes a Lean module
    (`initialize_M`) has this form: it runs the initializers of the constants of its C file, and two certificates of one
    module have different constants. The relation knows it by this form alone
    ([`isModuleInitializer`](../CertiLean/Program/ModuleInitializer.lean)), and not by its name or its body. So for a
    file with a function `lean_object* f(uint8_t builtin) { return lean_box(0); }` of another origin, a program whose
    `f` returns `lean_box(1)` contains the file too. This says nothing wrong about a certificate: the C function of a
    Lean declaration has parameters with other names (`isModuleInitializer_eq_false`), so the program has it as it is in
    the file, up to local names. The relation is derived from CompCert's `linkorder` and is neither uniformly stronger
    nor uniformly weaker ([`LinksInto`](../CertiLean/CompCert/V318/LinkOrder.lean) lists the differences). That the
    program has an initial memory is a premise of its own.
  - `Closing.Input.exists_program` gives a program for C files where, at each name that two of them have, both have the
    same definition, one only declares what the other defines, or both have an initializer of one module
    ([`Union`](../CertiLean/EndToEnd/Union.lean)). No program contains two files as they are when they define one function
    under different local names. `Closing.Input.exists_program_upToLocals` gives a program that contains such files up to
    these names, when they agree after the functions of one file get the local names of the other. The kernel checks this
    for given files. certify does not run this check, so the report does not say whether the certificates of a world have
    a common program. The test [`ModuleParts`](../tests/CertiLeanTest/Certify/ModuleParts.lean) has one module with a
    program for three certificates that share no function, a program for two that share their first function, and a program
    up to local names for two that share a function under different ones.
  - A claim does not say that the C file which Lean writes for a whole module contains the C file of the certificate.
    Two commands prove it for the C file that Lean writes for the elaborated source of a given module
    ([`WholeModule`](../CertiLean/Tactic/Certify/WholeModule.lean)). `certilean_module M` elaborates the source of the
    module `M` again and lowers its C file as certify lowers the file of a certificate, from the recording of all its
    compiled declarations. `certilean_in_module f` then proves that every program with this file contains the C file of
    the certificate of `f` up to local names. The kernel checks the lowering and the containment. It does not check that
    this file is the C file of the build of `M`: that is [trusted](#what-is-trusted), after comparisons outside the
    kernel. The theorem has one premise on the program (`Closing.Input.NoLocalNames`): no definition has a name that
    starts with `v_`, the form of a local variable. Lean's own names for functions and constants start with `l_` or `lp_`,
    so only a name given by `@[export]` or `@[extern]` can break it. certify does not run these commands, so a report does not
    say whether the C file of the module contains the one of the certificate.
  - Lean writes a natural literal n with 2^32 ≤ n < 2^64 as the call `lean_uint64_to_nat(n##ULL)`. This is a
    `static inline` function of `lean.h`, so every C file that includes the header has it. The lowered file has its body
    only when the file also declares the function, which Lean does not do for a literal. For a module with such a
    literal the counted route states its claim about the program of the C file and this function
    ([`Input.withWords`](../CertiLean/EndToEnd/Closing/Words.lean)). It adds the body from `lean.h` and the declaration
    of `lean_big_uint64_to_nat`, which the body calls only from 2^63 on. The route takes only the literals with
    2^32 ≤ n < 2^63, on LP64, so no literal reaches that call, and it rejects larger ones. The kernel checks that the C
    file has nothing else at the two names (`wordsCheck`). Every program that contains this program has the function too
    (`DefinesWords.within`). The report names the function in the scope of such a claim. A claim of a function without
    such a literal is about the C file alone. `Closing.Input.exists_program_whole` gives one program for certificates of
    both kinds ([`Whole`](../CertiLean/EndToEnd/Closing/Whole.lean)), under the conditions of
    `Closing.Input.exists_program_upToLocals` and this check. The test
    [`MixedWords`](../tests/CertiLeanTest/Certify/MixedWords.lean) has one for a function of each kind.
  - The global of a string literal has the name `__stringlit_` followed by the literal
    ([`stringSymbol`](../CertiLean/Runtime/Lowering/Basic.lean)). CompCert numbers the literals of a file, and these names
    are private to the file. With the literal in the name, two files never have different strings at one name. The names are
    not reserved: a function exported as `__stringlit_abc` has the name of the literal `abc`. A C file with both is
    rejected, and no program contains two files that differ there.
  - The field `needs` names the functions that the bodies of the module partially apply and that the certificate of the
    function does not certify. Every world of the claim has them, each with a certificate of its own.
  - The field `stored` names the functions and constants that this certificate does not certify and from which the closures
    in the closed terms of the module can come. Lean puts a closure that captures nothing into a closed term. The claim is
    about callers whose closed terms reach only closures of functions of the world, and what a closed term holds is not up
    to the caller. So when a closed term holds a closure of a function without a certificate, the claim says nothing about
    the calls in the program. certify computes the list from the definitions of the closed terms: the functions that these
    partially apply, and the functions and constants of other C files that they name. The list can have more than the
    closed terms hold, and it is no part of the theorem. It names where the closures come from, not the functions of the
    closures: a constant of another C file, or a function of the list that the definition calls through its closure, can
    return closures of functions with other names, and certify does not see these.
  - When both fields are empty the certificate asks for no other function. This does not say that a program, a world and a
    caller for the claim exist.
  - There is a second claim, [`RefinesOverEveryWorld`](../CertiLean/EndToEnd/Closing/Closure/EveryWorld.lean). It is proved
    for the terminating runs of callers whose arguments and closed terms, those of the functions of the world, and the
    values that other threads can store reach only closures of one closed world of certified functions, or of the functions
    that the module itself partially applies and certifies. The world has to have the functions `needs` of the theorem:
    those that the module partially applies and that its certificate does not certify. It can lack the others, and when
    there are no `needs`, the usual case, it can have no function at all. The proof adds the functions of the certificate
    to the world, which stays closed (`RefinesOverWorlds.beside`). All other premises and domains are those of the first
    claim. certify does not look for certificates of the functions in `needs`. When each has one, and each function that
    these need too, to the end, they are functions of one closed world (`World.exists_closed`), in every program that
    contains the C files of all of them and has an initial memory. The base runtime then meets the premise of all of them
    together, with the same answers of the foreign calls. Their names alone do not say that there is such a program: two C
    files can define one name in different ways.
    [`Callback.link`](../CertiLean/EndToEnd/Closing/Closure/Certificates.lean) constructs the
    program from compatible files, checks the dependencies as a group and uses exactly the
    memory switches requested by the certificates. A list of names in a report still needs
    the corresponding proofs. The test
    [`EveryWorld`](../tests/CertiLeanTest/Certify/EveryWorld.lean) has runs in C over a world that lacks the function of
    which the caller and the certified function build closures, and over the world without functions. It also has a claim
    with one function in `needs` and a world that has this function. In the test
    [`StoredClosure`](../tests/CertiLeanTest/Certify/StoredClosure.lean) a closed term is itself a closure, a static object
    of the C file: the condition holds for it, and a callback applies it in a run in C from the initial memory.
  - Both claims ask for more than a certificate of every callback. The condition is on every closure that these values
    reach, also on one that the run never applies, and the functions together have to be a closed world. In the test
    [`WorldsBeside`](../tests/CertiLeanTest/Certify/WorldsBeside.lean) the function `withUnknown` may be called by a
    closure, but every closed world with it has `callsUnknown`, which has no certificate. Certified is the function that a
    closure calls: the boxed version, for a function that has one.
  - The report has `callbacks: certified` when the second claim has no `needs`, and else a sentence with their names, which
    are also the list `callbacksNeeds`. The theorem, its callers and its scope are fields too. The field
    `closedTerms` says what this claim has about the closed terms of the function, and `closedTermsText` says it in words.
    Neither says anything about the closed terms of the functions of the world, which are in the domain of the claim.
    - `none`: the module of this certificate reads no closed terms, so there is no condition on those of the function
      (`RouteFunction.not_stored`).
    - `program`: the theorem is
      [`RefinesOverEveryState`](../CertiLean/EndToEnd/Closing/Closure/ProgramStates.lean). In place of the condition on the
      closures of these closed terms the caller is in a state that the program reaches (`ClosedTerms.Reached`). The program
      starts with the static objects as the C file lays them out. The initializer of each other closed term has an
      execution in the source model, after those of the closed terms that it reads, and `lean_mark_persistent` marks its
      value. A value that [another thread](#other-threads) stores while it runs is new, or these closed terms before it
      reach it. After anything else that happens the objects that these closed terms reach are the same as before
      (`State.SameObjects`). This compares two states and says nothing about the steps between them. No premise is about
      runs of callbacks.
      - Proved: in every such state the closed terms have the contents that the program computes
        (`ClosedTerms.Reached.computed`), so every closure that they reach, at any depth, is one of a function that the
        certificate certifies or that is in `needs` (`ClosedTerms.Computed.closuresOf`). The initializers, one after
        another from the initial heap, lead to such a state when no other thread stores a value while they run
        (`ClosedTerms.Reached.initialized`). From there every call of the function leads to such a state again, with the
        closures that it applies and beside other threads (`RefinesOverEveryState.next`), and so do every call of another
        certified function (`World.keepObjects`) and the mark of any other value (`ClosedTerms.ReachedBy.mark`). The
        setters and the deletions in all these modules act on counted objects, which every certificate checks
        (`SourceFunction.InPlace`, `CellUnit.InPlace`), and an object that a closed term reaches is persistent and has no
        count. The same holds for all functions of a closed world at once (`World.refines_program`, `World.Reached.call`).
      - A condition that certify does not check: after code without a certificate, as C code behind `@[extern]`, the objects
        that these closed terms reach are the same as before. When a certified function calls such code, more is asked of
        it: after it every persistent constructor object, closure, array, string, big number and finished task is the same
        as before, no other object is persistent, and a constructor object is still one (`State.KeepsObjects`). Code that
        Lean compiles writes to the contents of an object only when its count is one, and the runtime writes to no task
        that has its value. A program may change its persistent references, as `ST.Ref.set` does with one from an
        `initialize`: no closed term here reaches a reference, a thunk, a task without a value, a promise or an external
        object, for the model of `lean_mark_persistent` has no run on a value that does. So when the value of a closed
        term reaches one, there is no such state.
      - In these states one initializer runs after another. In C the first read of a closed term can be inside the run of
        another initializer.
      - certify gives the functions of the closures that the closed terms can hold to the certificate of the function when
        the claims of this certificate ask the same of a caller with them. The others are in the `needs` of the theorem,
        beside those that the module partially applies, so the world has to have them.
      - The claim comes from one with a premise on the contents of the closed terms in the heap of the caller
        ([`RefinesOverEveryCaller`](../CertiLean/EndToEnd/Closing/Closure/ClosedTerms.lean)), which certify adds too. It
        serves a caller that knows these contents in another way.
    - `domain`: the condition stays, `closedTermsText` has the reason, and `stored` says from which functions other
      closures could come. One reason is an initializer that applies a closure: the source model in which the initializers
      run has no such step, so when an initializer takes it there is no such state.

    The test [`ClosedTerms`](../tests/CertiLeanTest/Certify/ClosedTerms.lean) has functions with `program`, three of them
    with a function in `needs`, and one with `domain`. For one with initializers it proves that the
    program reaches such a state. The test `WorldsBeside` has functions with `none`. In the test `StoredClosure` the claim
    with `program` gives the same run in C as the one with the condition, in a state that is proved to be one of the
    program from the C file.
  - One map of code pointers serves the function and all functions of the world, and the closed terms of all of them are
    computed already and stored in the memory of the caller. So the claim says nothing about a first call that still has to
    compute one of them, for example a constant from 2^64 on in a callback.
    The claim keeps the hypotheses in front of the certificate, as the one on the types
    of the values of its closed terms. certify reads them off the statement of the claim, so the report names each of them.
  - The claim is silent on a run that applies a closure to fewer or to more arguments than it still needs, one of more
    than 16 arguments in all, or one shared between threads with a single reference left. A callback of two arguments
    that gets only the first is an example. Code for every monad has such steps: it calls the `bind` of `StateT` without the
    state, which this `bind` still takes. The report has this as a domain of the claim.
  - A callback runs in the source model of its own certificate. So the domains of that certificate apply to its runs too,
    as the bound on tags of the item on default arms below, also when the certificate of the function has no such bound.
    The report always has this as a domain of the claim, because the claim is about every world.

  A last pass takes some modules that this route rejects. It lists the runs of the functions that the module partially
  applies and that this pass cannot certify as `BuiltClosuresRun`. The routes for closures beside the counted one state
  the hypothesis for every closure (`CalleesRun`), and there it is in `closuresRun` only, not in `premises`. A claim
  whose runtime holds the big numbers of the entry memory states it in the runtime of every entry world and entry heap,
  and then `conditions` in that field says so. These two and the hypothesis of the last pass ask for the runs in the
  runtime without the rules of `lean_apply_n`, where a C function that applies a closure has no run, so they cover only
  calls that apply no closure themselves. For a function that has a claim of such a route, the claim over all worlds
  comes from a second certificate by the counted route, and `certilean_world f` in place of `certilean f` asks for that
  route alone.
- **Default arms on objects.** The C code of a `cases` reads the tag of an object with `lean_obj_tag`, whose result has
  32 bits, and a boxed scalar can hold a payload of 63 bits. At a payload of 2^32 or more the C code can take the arm of
  a constructor where the source takes the default arm. The test
  [`CountedDefaults`](../tests/CertiLeanTest/Certify/CountedDefaults.lean) shows both at `2 ^ 32 + 1` (`source_default`,
  `target_dark`). So the counted route claims a function with such an arm for a source model with a bound (the switch
  [`Primitives.smallTags`](../CertiLean/Runtime/Model.lean), `true` in the claim): a `cases` with a default arm is taken
  only on tags below 2^32; no inductive type has more constructors. The claim loses no value of a Lean type, because the
  tag of a value is the index of its constructor, and each constructor is a declaration of its own in the environment.
  This last step is an argument about Lean, not a theorem. The bound holds for every `cases` on an object of the
  function and of the functions in the same claim. certify lists it in the report's field `domains`, not in `premises`,
  with the fixed first words `cases default arm`, and its summary counts these functions in a line of its own. A
  function without such an arm keeps the model without the bound. When a claim of another route has [a stated
  assumption](#assumptions) in the place of the bound, the claim with the bound gives the verdict, and the other one
  stays in the report beside it.
- **The platform.** The width of `USize` is an opaque constant in Lean, and the C code here is for 64-bit targets. So
  the claims of the header functions on `USize` and `ISize`, and those on runs of initializers whose result depends on
  this width, have the premise `System.Platform.numBits = 64`. The report has it in `platformPremise` of a header row or
  among the premises.
- **Literals.** Some results take `literalRefinement` (every literal step of the source primitives is a step of the
  concrete literal relation), which `Runtime.withConcreteLiteral_refines` shows satisfiable, and
  `Runtime.Lean64ImmediateNatContract` (`Lean.maxSmallNat + 1 = 2 ^ 63`), which the kernel cannot derive from the
  opaque `lean_max_small_nat`.

### Conditions on closures

Consider the branch of `Option.bind` that releases the function when its argument is `none`.
A proof that assumes `SharedValues` requires the closure’s reference count to exceed the number
of arguments naming it, or to be saturated. Each object in a reached entry heap has count one.
As a result, the two conditions together exclude any such argument naming a heap object
(`ClosureEntryReached.sharedValues_noObject`).

The report lists `SharedValues` for selected arguments and `ObjectTagDiscriminant` for selected
branch inputs. The latter requires a constructor object or a boxed tag below `2 ^ 32`.
The checker can also try the counted route and report a proof that removes these premises.
Check the domains of both claims when comparing them.

### What a held heap guarantees

The counted route can also give `f.certified.refines_built`. This is a secondary claim.
The principal theorem still determines the verdict. [BuiltRuns](../CertiLean/Tactic/Certify/Route/Built.lean)
matches a terminating, typed source run with a Clight call on related, cast arguments.
The allocation can grow. Reserved blocks stay intact. Both memories satisfy `BuiltMemory`,
which requires a held heap and the stated condition on warm tables. The runtime contracts,
the model of big numbers, the code pointer map and any hypotheses on calls of argument
closures still apply. Where available, `refines_built_cells` gives the starting conditions
if the source initializers run.

[HeapHeld](../CertiLean/Tactic/Certify/Route/Object.lean) checks a well-formed source state,
matching allocation frontiers and valid reserved blocks outside the embedding. It checks
every object in the source heap, including unreachable ones. It requires no allocation
history or proof that counts equal the number of owners. Each object has a valid block
and a count word, writable unless persistent. Constructors have their headers and object
fields. Even a persistent big number needs freeable storage and the size word at −8.
This excludes compact read-only big numbers. The header check says nothing about GMP limbs.

The body selects further conditions through [RouteNeeds](../CertiLean/Contract/Route/All.lean).

- A release needs the headers and child words that the deletion loop reads. With
  `drops`, `HeapObject.Released` asks that the loop frees each counted object that a release of the
  source model can free: a closure has fewer than 2^16 fixed arguments and an array fewer than 2^64
  elements. It allows tasks, promises, external objects of every class and counts that threads share.
  In the runtime a negative count above the stop threshold moves one step toward zero atomically. An old
  count of −1 triggers deletion (Lean 4.37.0, `object.cpp` lines 472–487).
- Releases and closure calls require the closure’s function pointer, arity and fixed
  arguments. Tag and scalar reads require matching tags and constructor scalar fields.
- Array reads require sizes, capacities and elements. Where requested, strings have their
  bytes and forced thunks their values. These array and string layouts require
  `m_other = 0`, excluding the linear mark. Persistent arrays and closures can be read-only.
  Array writes need every array that is not persistent to be writable. With both drops and
  string writes, even persistent strings need matching capacities, and all others need
  writable space.
- Byte and float reads require matching byte and binary64 elements respectively. Other
  widths carry no general element guarantee. The byte writer requires the separate
  `ByteSpace` and `ByteOwner` conditions above. Its proof supplies no held-heap claim.

## Assumptions

An assumption is a hypothesis that stands in for a general proof we don't have yet. It is registered with
[`@[certilean_assumption]`](../CertiLean/Assumption.lean), which requires a docstring and a theorem that proves it
at some arguments, so it can be satisfied. It is never an axiom: the axiom audit is unchanged, and every theorem
that relies on one states it. certify lists the assumptions of each claim, also those inside the definitions that the
claim names, through any depth (the JSON field `assumptions`, the report line `assumption:`). When the claim that would
give the verdict has one, certify also asks the counted route for a claim without it. A claim with no assumption, no
new premise and no restriction of the arguments goes first, and the one with the assumption stays in the report beside
it. The bound on the tags at a default arm ([Premises](#premises)) is no such restriction. The two claims can be about
different memories: the `scope` of each says which. The census counts the functions whose verdict still rests on an
assumption apart, in the assumed class. Each assumption covers a whole class of constructs, so proving it removes it
from every claim at once. Fixpoint equations of `partial` definitions, the purity of pointer equality and
the determinism of concurrent code are never assumed.

When a call works for every argument predicate, `certify` proves that stronger statement and checks
its specialization at the original type. Choosing the predicate that is always true removes the
argument representation requirement. The heap and callback hypotheses stay in place. Some theorem
names still end in `_assumed` for compatibility. The report reads assumptions from their types.

The assumption on the arguments of a call, `ArgumentsRepresent` (the arguments represent Lean values of the parameter
types, [`EndToEnd/Closing/Arguments.lean`](../CertiLean/EndToEnd/Closing/Arguments.lean)), holds of compiled Lean 4.37
code because a type-correct caller can only pass values of the parameter types in the representation of `lean.h` (a
`Nat` boxed below 2^63 and a big number object above, an `Int` boxed in the 32-bit range and a big number object
outside it, an unboxed scalar, `lean_box(tag)` or a constructor object with the compiler's layout of its constructor,
whatever its reference count, persistent and multi-threaded objects included, and anything at an erased, irrelevant,
`Thunk` or `Task` parameter), at the argument types and type tables that certify computes from the compiler's
declaration and its layouts of all the constructors of the parameter types (for a wrapper that forwards its arguments
to a loop, at every parameter of a constructor type that the compiler passes as an object, so that the values it
forwards where the loop reads a spine are spine values; an enumeration such as `Bool`, passed as an unboxed
`uint8_t`, gets the type `any`, `EndToEnd/Closing/ForwardArguments.lean`); it does not cover a caller that makes a
value of another type pass as one of these with `unsafeCast` or other unsafe code, nor a table that asks more of a
type than its values give (a claim at such a table keeps its premise).

The claims of the array route (functions on arrays, strings and thunks) rest on a second assumption, on the objects in
memory: `ArgumentObjectsRepresented`
([`Tactic/Closing/ArrayArguments.lean`](../CertiLean/Tactic/Closing/ArrayArguments.lean)). It says that each object
which the arguments reach (through constructor fields, closure arguments, array elements, thunk values and closures, and
references) is the C object that `lean.h` lays out for it (`ObjectRepresented`): its `m_rc` holds its count, writable
unless the object is persistent; a string has its UTF-8 bytes, sizes and length; an array has its size, capacity and
related elements, writable unless it is persistent; and a forced thunk has the word of its value. The claim starts from
the reached objects alone, asks nothing of the others the caller holds, and says nothing of them after the call. No
thunk is assumed forced. The claim without the assumption stays beside it, from every heap whose arrays, strings and
forced thunks are tied to memory, where every array is writable (`ObjectReading`).

It is true of every program in which nothing calls `Array.markLinear`, `String.markLinear`, the `markLinear` of the
scalar array types or their propagating variants (`Array.propagateMark`, `String.propagateMark` and so on). There every
object that a Lean value reaches was made by an allocation function of `lean.h` or the runtime, which writes these
fields, or is read-only with count 0: a `static const` object that the compiler emits, or an object of a compacted
region (an `.olean` file). This read invariant excludes marked objects. `markLinear` sets a bit in the header. When the
environment variable `LEAN_ABORT_ON_NONLINEAR` is set, a later call that finds the marked array or string shared panics
instead of copying it, while the source program returns a value. The header field `m_cs_sz` may hold anything: it is 0
in a fresh or a static string and 1 in one of a compacted region, and the contracts of the functions that read a string
(`stringObjectRep`) take every value, since these C functions never read the field. The claim without the assumption
asks for 0. The registered instance is a string argument (`ArgumentObjectsRepresented.lean`); the tests prove it at a
counted array that holds a counted string and at a forced thunk
([ObjectRepresented.lean](../tests/CertiLeanTest/Header/ObjectRepresented.lean)).

## What holds for one example

- **Partial correctness** is stated only at the source model (`Source.Claim`, `Tactic.Readback.CertiLeanEq`), for a few recorded
  programs, never at Clight.
- **Hand-written Clight theorems.** A few functions of `EndToEnd.Examples` and of the tests have hand-written
  theorems at Clight besides certify's, for example `identity_totalCorrect` in
  `tests/CertiLeanTest/Readback/Claim.lean`.

## What is not proved

- That the assembly a C compiler makes from the emitted C behaves as the Lean definition says, for any program,
  without premises. The library's theorems stop at our Clight model. The assembly package's theorems reach the
  assembly for programs without external calls and with an integer result, with the compile equation as a premise.
- That `ToClight` always produces the same program as CompCert's front end on a whole C file. The
  [front-end proofs](../packages/Asm/CertiLeanAsm/FrontEnd) check compilation agreement for supported inputs.
  CompCert may use other bodies for inline `lean.h` functions or treat them as external.
  A call of a module function before its definition, as in a `mutual` block, is lowered
  with `cc_default`, while CompCert gives it `cc_unproto` and has no step for it.
- Anything about Lean's compiler passes up to impure LCNF, or about the binary that Lean's usual build makes with its
  own C compiler.
- That the C file which Lean writes for a whole module behaves like the C file of a certificate. The theorems are about
  the program of the certificate and, where they say so, about every program that contains its definitions up to local
  names, with the two restrictions under [Premises](#premises). Two commands prove for a given certificate that the C
  file of its module, elaborated again from its source, is such a program, but certify does not run them. That this is
  the C file of the build is [trusted](#what-is-trusted). The kernel checked the containment for `StateT.bind` in the C
  file of `Init.Control.State` ([`WholeModule`](../tests/CertiLeanTest/Certify/WholeModule.lean)).
- General correctness of cold initialization, closures, cross-module calls or arbitrary-precision
  `Nat` operations. Warm reads assume `OnceStatics.Warm`. The
  [publication chain](../CertiLean/Tactic/Closing/Pack/Chain.lean) runs, from initial memory, the initializers that
  a constant depends on, in an order of their dependency graph (each after what it reads), and then the constant.
  A once cell is published after its initializer returns. The global of an ordinary constant gets the result of its
  initializer by the store and the persistence walk that the module initializer performs
  ([assigned globals](../CertiLean/EndToEnd/Closing/Pack/Assign.lean)). The chain composes these runs. It is not a
  run of the emitted `initialize_` function: a constant of another module is compiled into the file and assigned
  there, which takes that module as initialized before this one. It does not establish correctness of whole modules or concurrent
  lock acquisition.
- That a program has enough memory. The semantics has no limit: every call gets its local variables and every allocation
  its block. A real program that runs out of stack or heap is stopped ("Stack overflow detected. Aborting." is what
  Lean's runtime prints for the stack), for example in a deep recursion. No claim says anything about such a run. This
  holds for `f.certified.total` and for the theorems about the assembly too: they say that the call returns in the
  model.
- Memory safety. The ownership lifts of `Source.Ownership` are conditional, and no Lean source → C claim or certify route
  rests on the ownership checker, so the checker is not trusted either.
- certify's size limit (`Tactic.Certify.Size.maxChain`, a chain of at most 700 `let`s on one path) is a measured
  resource heuristic, not a guarantee that a function under it certifies within a time or memory budget.
- `maxHeartbeats` in `certified_decide` bounds the elaboration's own allocations, and the steps of each kernel
  check separately, not their total: the kernel's synchronous checks have a heartbeat count of their own
  (`Base/Heartbeats.lean`), and the step budget of each check rests on Lean's `addDecl` starting each check from
  a step count of zero with `Elab.async` off too, which `tests/CertiLeanTest/Tactic/Heartbeats.lean` pins for Lean
  4.37.0. The kernel decision and rewriting each stop at `certified.kernelShare` percent of `maxHeartbeats` (10 by
  default), counted from their own start. Symbolic evaluation has all of `maxHeartbeats` at once, unless the kernel
  decision stopped at its limit. Then it has the same share. An attempt that stopped at its share runs once more, with
  all of `maxHeartbeats`, before the routes from C code, which have the limits they have without it
  ([the limits of each step](COVERAGE.md#search-limits)). Costs count the kernel's allocations too. Under
  certify's limits (`--linked-heartbeats` for each step of a linked retry, by default more for a large recording
  (`CertiLeanCertify/Allowance.lean`), and `--publication-budget` for the publication retries of a module) the checks
  have no count of their own and count toward the limit (`certified.checkHeartbeats`, `Base/Heartbeats/Basic.lean`). The kernel
  stops a check at its steps, not at its allocations, and allocates about two to 6.5 small objects a step
  on the checks measured, so a check of certify's does not start once the limit is spent, stops its steps at a sixth of
  what is left of it, but at no fewer than 1,000 (`kernelStepLimit`, `kernelHeartbeatsPerStep`), and never past the
  ceiling of one check, and is followed by a check of the limit. The ceiling is 200,000 thousand by default
  (`--kernel-heartbeats`): a larger value raises it and 0 removes it. It also holds for the constants of the module
  that certify checks again (`replayClosure`), and not for the reductions and comparisons that a route asks of the
  kernel while it builds a proof. A check that Lean runs inside an elaboration stops its steps at what was left when the
  action started, and Lean's realizations of constants (`realizeConst`) reset the count and are checked with no
  limit. So the work can pass a limit by no fixed bound. The steps of a publication retry share one count from
  its start, and the attempts they drop, `kernel_eval`'s split fallback included, count toward it
  (`certified.sharedHeartbeats`); in a step of another linked retry an attempt that ran out and was dropped is not
  charged to the one after it. An optional attempt of a decision (a closed claim, a static publication) has a
  share of what is left, counted from its start, and at least one heartbeat, since a limit of zero is no limit
  in Lean (`boundedHeartbeats`, `Tactic/Certify/BoundedHeartbeats.lean`).
  `tests/CertiLeanTest/Certify/PublicationBudget.lean` tests these. The limit is checked where the elaboration
  checks it and after each check of certify's, so a retry can pass it by the work after its last check, by a
  check that allocates more than six objects a step, and by a check that Lean runs. A certificate that such a retry
  finished is kept like any other, when it says more than the first one: the kernel checked it, and the budget counts
  all of its work (`allHeartbeats`). The comparison of the two certificates has the limit of the retry on its own. The
  module can spend more than its budget for two reasons. Once the budget is
  spent, a function that reads fewer declarations than every one whose retry failed still gets a retry, from a
  reserve of a third of the budget (`CertiLeanCertify/PublicationRetries.lean`): a budget of 300,000 thousand can
  give another 100,000 thousand. And the last retry can pass its allowance. So the module spends at most its budget,
  the reserve, and what the last retry and its comparison spent over its allowance. The claim from the filled once cells is added to a verdict by a step that has an account
  of its own (`withOwnAccount`, `Tactic/Certify/OwnAccount.lean`): no limit and no cost of the decision counts that
  step, so the verdict of the decision is the one without it. Certify compares the certificates that the module
  stores with the generated ones after the step, so a function whose module stores this claim is rejected when the
  step does not add it, as under a lower limit. The step has its own limit (`certified.cellsHeartbeats`,
  `--cells-heartbeats`, 4,000,000 thousand by default, never above the limit of the decision), past which it adds no
  claim, and `--timings` gives its cost apart, also before a rejection. The counted route also evaluates the source
  runs of the initializers on an account of their own (`onSourceAccount`, `Tactic/Certify/Counted/Route.lean`), with
  the limit of the step around them, counted from the start of these runs: past it the claim takes them as a
  hypothesis, which the report prints. Nor is any of these a bound on a run as a
  whole: certify's default for its other actions is no limit (`CertiLeanCertify/Context.lean`).
- The `native_decide` benchmark ([`audit/decide`](../audit/decide/README.md)) measures, it proves nothing.
  - It covers 350 goals, chosen by a seed from 609, and not every use of `native_decide`. The first 92 were measured
    while the tactic was developed. The other 258 were fixed before it ran on them.
  - The wrapper tactic takes the place of each use, so it meets the goal that `native_decide` met there.
  - Goals that are false for their Lean definitions, or for which we know of no proof, count nowhere. Two goals are
    false, and `certified_decide` proves their negations. The other 36 compute with partial or opaque operations.
    `goals.json` gives the reason for each of these, from reading the source, and no theorem states it.
  - CPU times come from a shared machine, so they vary between runs of the same goal.

## What is trusted

Each item is assumed, not proved, by the results above.

- **Lean's kernel and three axioms.** The kernel of Lean 4.37.0 checks every theorem of the library and of the assembly
  package, and the only axioms they use are `propext`, `Classical.choice` and `Quot.sound`
  (`Tactic.Axioms.defaultAllowed`, checked by `audit/Axioms.lean` for every constant under `CertiLean` in the library
  and in the tests it imports, and in the build of the package by `#assert_axioms` in
  [`CertiLeanAsm.Axioms`](../packages/Asm/CertiLeanAsm/Axioms.lean), for H1, the headline forms, the `computes` forms and
  `computesEvery`). The one exception is a declaration proved by `certified_decide +native`, which also uses the axiom
  of its run (below). A few other tests declare axioms or skip the kernel's check on purpose, to test that certify
  catches them. The [axiom audit](../CertiLean/Tactic/Axioms.lean) follows dependencies through
  imported types and bodies. It reads hidden proofs from the compiled modules and treats an
  unavailable declaration or body as an axiom. It resolves [cycles](../tests/CertiLeanTest/Tactic/AxiomCycles.lean)
  together so a constructor dependency cannot disappear from the result for its inductive type.
  Values that compiled code proposes (`kernel_eval`)
  enter only with an equation that the kernel checks. For the evaluation of a recording, certify gives the kernel a
  cheaper form of `evaluate`, `EndToEnd.evaluateInKernel`, or for a large recording such forms of its stages. They enter
  only through the theorems that each form is equal to its definition (`EndToEnd.evaluateInKernel_eq`), which
  `kernel_form` proves from an equation for each part that it replaces.
- **The source semantics.** `Exec` (`CertiLean/Impure/Semantics.lean`) and `Runtime.model`
  (`CertiLean/Runtime/Model.lean`) are our definition of what impure LCNF and Lean's runtime do. They are not
  checked against Lean's IR interpreter or its C runtime.
- **The CompCert 3.18 model.** `CertiLean/CompCert/V318` is written by hand after CompCert 3.18's Rocq sources, and each
  module names the file it follows (`NOTICE`). It is not imported from Rocq. A memory of CompCert comes with proofs of
  three properties: a permission is at most the maximum one, blocks that are not allocated yet have no permissions, and
  bytes that were never written are undefined. `Memory.State` has none of these fields. So a claim about all memories is
  about these too, and a theorem that some memory exists can name one that CompCert does not have. On the way to
  assembly it is no longer trusted for the programs the assembly package covers. H1 (`CertiLean.Lockstep.clightAgrees`)
  is about every checked program that has an initial state and that `Translate.program` maps to a program `q` of
  CompCert4Lean's Clight. When every initial state runs here to the same 32-bit result without a call of an external
  function, `q` terminates with this result and the empty trace, at every model of external calls. This is one
  direction, and only for such runs: H1 does not say that the two semantics agree on all programs. CompCert4Lean is a
  Lean port of CompCert 3.17. The library's own theorems still stop at our model.
- **The lowering to Clight.** `ToClight` stands in for CompCert's front end, and every theorem of the library is about
  its output, so the claim that this program is what the C text means is trusted there. The assembly package also has
  forms of `headline` and `computes` that start from the C text instead (`packages/Asm/CertiLeanAsm/FrontEnd`): their compile
  premise is CompCert's whole compiler from CompCert C, `transf_c_program`, on the program `p` that CertiLean's reader
  and elaboration give from the text, and at every instance the kernel checks that the reader reads the printed text
  back and that CompCert4Lean's `SimplExpr` makes from `p` a program that compiles as ours does. For those forms the
  trusted steps from the C text are the reader and the elaboration, as CompCert's own parser and elaborator are trusted;
  `ToClight` stays trusted for what the printed functions do not define: the `lean.h` helpers and their adapted bodies,
  the entry wrapper, external declarations, globals and types. In the forms of `FrontEnd.Emitted` the text is the one
  Lean's emitter prints for the recording, the bodies of the `lean.h` functions that a verbatim excerpt of `lean.h`
  defines are read from that excerpt instead of taken from `ToClight`, and a check that the kernel evaluates (`covered`)
  says that the unit defines at least one function, that the reading defines exactly the functions of the unit at
  distinct identifiers, each with a definition in the Clight program, and that the excerpt's bodies agree with that
  program; so every other internal function of the program is one the text does not define (`helper_of_covers`).
- **Lean's compiler and its emitter, as they run.** The impure LCNF that Lean's compiler stores is taken as it is.
  The theorems are about `Direct`'s text, and the build compares it with the real `emitCForDecls` (`bridgeCheck`,
  `CertiLean/Tactic/Certify/Bridge.lean`), so the comparison runs as compiled code, outside the kernel.
  For `bridge: closure-section`, the bridge first checks the larger recording, with the usual
  adjustment for omitted once cells where needed. [The section check](../CertiLeanCertify/ClosureSection.lean)
  follows every direct reference and initializer. It compares the retained C definitions byte for
  byte with that recording. A function used only to build a closure may keep just its prototype,
  which may lose `LEAN_EXPORT`. The kernel checks the proof for that section. An invocation of the
  callback needs its own justification.
  For `linked-closure-section` the linker follows direct calls and reads, retaining signatures
  at address-only uses. A later direct use always brings the body back into the search.
  The same checks apply to the constructed C file. `linked-closure-section-adapted` means
  that the enclosing file omits closed-term initializer chains. The theorem states any
  conditions on the values of those cells and on the behavior of callbacks.
- **The adapted parts of `lean.h`.** `lean_is_scalar` tests the low bit of a pointer, which has no value in CompCert's
  C, so it is an external function with the relation `IsScalarRuntimeLayer.Call`. CompCert 3.18 rejects the static
  objects with flexible array members that Lean prints for ground declarations, so they are lowered from an adapted
  form (`CertiLean/Runtime/Lowering/Ground.lean`).
- **The transcribed header bodies.** Bodies such as `OnceHeaderClight.onceFunction`, the Clight form of `lean_obj_once`
  from Lean 4.37.0's `lean.h` (lines 3821-3826), are transcribed by hand. So are the others in
  [Runtime/Header](../CertiLean/Runtime/Header) and the static inline bodies in `CertiLean/Contract/Rows/Inline`.
  Each has the corresponding C text from `lean.h` in a docstring. Among them are
  the reads of arrays, strings and scalar arrays ([ObjectBodies](../CertiLean/Contract/Rows/Inline/ObjectBodies.lean)),
  the writes into arrays and scalar arrays and the reads that add a reference
  ([UpdateBodies](../CertiLean/Contract/Rows/Inline/UpdateBodies.lean)), the mark of a linear object
  ([Marks](../CertiLean/Contract/Rows/Inline/Marks.lean)), the conversions of floats
  ([Floats](../CertiLean/Contract/Rows/Inline/Floats.lean)), `lean_isize_to_int`
  ([ToInt](../CertiLean/Contract/Rows/Inline/ToInt.lean)) and the constants of the build, with the values that
  `lean/version.h` and `lean/config.h` have in the release of Lean 4.37.0
  ([Constants](../CertiLean/Contract/Rows/Inline/Constants.lean)). The constants, `Float.toFloat32`, `Float32.toFloat`
  and `isExclusiveUnsafe` ([Exclusive](../CertiLean/Contract/Rows/Inline/Exclusive.lean)) are opaque in Lean, so their
  claims say what the C function returns and nothing about a Lean definition.

  The two trailing-zero rows extend the same check to hand-transcribed C++ bodies in Lean 4.37.0.
  [TrailingZeros](../CertiLean/Contract/Rows/Inline/TrailingZeros.lean) covers
  `lean_nat_trailing_zeros` (`runtime/object.cpp:1736–1739`) and
  `lean_int_trailing_zeros` (`runtime/object.cpp:1741–1745`).
  Both use the adapted tag test, scalar decoding and natural boxing on LP64
  (`lean.h:366–368,1708–1713,1969–1975`). The signed case converts to `size_t` before counting.
  [TrailingWord](../CertiLean/Contract/Rows/Inline/TrailingWord.lean) checks the zero branch of
  the helper (`runtime/object.cpp:1732–1734`) and the promotion of a nonzero word's count from
  `int` to `size_t`. The contracts of `std::countr_zero<size_t>` (`runtime/object.cpp:1733`)
  and the borrowed MPZ method (`runtime/mpz.h:301`, `runtime/mpz.cpp:259–262` or `918–923`)
  return a word index for nonzero inputs and leave memory unchanged. At index `k`, the input is
  divisible by `2^k` and indivisible by `2^(k+1)`. A count too large to tag uses the contract of
  `lean_big_usize_to_nat` (`lean.h:1706`, `runtime/object.cpp:1425–1431`). Each row assumes
  the MPZ tie and the existing number step, including a count below `2^64` and a natural literal
  evaluation. Neither row assumes its own external call. The proofs cover the transcriptions.
  Agreement with the C++ source and the behavior of those external operations remain trusted.

  The bodies are those of a release build: `NDEBUG` turns `assert` off, `LEAN_MIMALLOC` is defined, as in the `config.h`
  of the release, and there is no thread sanitizer. In three points they differ from the text that GCC or Clang compiles
  in such a build:
  - Where `lean.h` has a version for these two compilers and another one, the body is the other one. So
    `lean_usize_mul_checked` and `lean_usize_add_checked` find an overflow with a division and a comparison, and not
    with `__builtin_mul_overflow` and `__builtin_add_overflow`.
  - The casts from floats to signed integers test `a != a` for a NaN. `lean.h` calls `lean_float_isnan(a)` or
    `lean_float32_isnan(a)` there, two functions of the runtime library.
  - The state of a once cell and the value of a thunk are `_Atomic` fields. Clight has no atomic access, so the bodies
    read them with ordinary loads.

### Applying a claim to the installed runtime

The claims are about C code in a model of the runtime, where each C function of the runtime is an external call with a
specification. The runtime that Lean installs is in no theorem. Before a claim says something about a call in a compiled
program, three things matter: what it asks of a runtime, what is proved about that, and what has to be true of the
installed runtime besides.

**What the premise asks.** The refinement claims over worlds in the report and in
[`certilean_everywhere f`](../CertiLean/Tactic/Certify/Route/Everywhere.lean) take a family
of base runtimes satisfying
[`RouteRuntime`](../CertiLean/Tactic/Certify/Route/Claim.lean). Two further theorems,
`runs_in` and `runs_over_worlds`, apply to an arbitrary runtime. They give a return or
identify a reached call where a required outcome is missing
([Runs with a partial runtime](#runs-with-a-partial-runtime)).

- *Layers.* The runtime has the calls of the [layers](#calls-supplied-by-the-runtime) for constructor objects, boxed
  scalars, scalar fields and reference counts, and those that make a closure.
- *Contracts.* A contract is a rule that says which results and memories a call can leave. Wherever the rule admits a
  call, the runtime has one with a result and a memory that the rule admits (`ContractLayer.IncludesOf`). A rule that
  fixes both asks for this one outcome (`Contract.Entry.Exact`). The rule of a function that returns a new big number
  (`Contract.Allocates`) leaves the memory open: it says where the new block is, which number it stands for and that its
  count is 1, and nothing about the other bytes. There one of the memories is enough. Two kinds of contracts ask for
  more than one outcome of a call, because the source step has more than one: a foreign call for one with each of its
  answers, and a call beside other threads for one that follows each run of the source there ([Other
  threads](#other-threads)).
- *Which contracts.* They are chosen for the whole module and by family (`Closing.selectedContracts`). A module that
  uses one comparison, conversion or arithmetic operation on numbers from `lean.h` asks for the contracts of all
  comparisons and of `lean_unbox`. One that uses an operation of the `Nat` arithmetic asks for those of all its
  operations too, and the same goes for `Int`. So the claim of a function that only adds two natural numbers also
  assumes the contract of the division. A module that uses none of these functions asks for no contract about numbers.
- *Tables.* A module that calls a function from the tables of standard externs, for example on arrays, strings or files,
  asks for the contracts of all these tables.
- *Every memory.* The premise is about the calls from every memory, also from one that no program reaches.
- *No events.* The type of the traces of the runtime has one value (`RouteRuntime.silent`). So a claim does not say
  which output a program makes, or in which order.
- *One runtime for each reading.* The memory alone does not say which number a block stands for. A reading says it
  (`MpzGhost`, below), and the premise is about a family of runtimes with one for each reading. It asks the same of all
  of them. One runtime with one result per call is not enough for all readings: what `lean_nat_big_eq` has to return
  depends on the numbers that its two blocks stand for. A claim about several calls in a row, such as the initializers
  of a module and then a function, takes for each part the runtime of the reading at its start.
- *Closures.* The calls of `lean_apply_n` are no part of the premise. A claim runs the C code in the base runtime with
  the rule for these calls added, once for each level of nesting (`nestedRouteBase`). The rule runs the C function of
  the closure in the runtime of the level below.

**What is proved about the premise.**

- For every program and all of these contracts there is a family that meets it and in which each call has one result
  (`RouteRuntime.chosen`, `oneResult_chosenBase`). There the foreign calls have no answers, and no other thread makes a
  change.
- From a family that meets it where this thread is alone one gets a family for all interleavings
  (`RouteRuntime.beside`). It is another one: its calls are those of the first, each with changes of other threads
  before and after it. `RouteRuntime.chosen_beside` is the case of the family above.
- With answers of the foreign calls it is met by the runtime with every outcome of all contracts (`RouteRuntime.base`).
  That runtime has several results for one call.

**Claims at one program.** The main theorem in a report concerns one program. Its scope specifies
which runtimes it covers.

- *The counted route.* The theorem holds for every base runtime with the layers and contracts it
  requests (`EndToEnd.RouteRuntime`). A runtime supplies an outcome for each required part of a
  call. The run uses those outcomes. At a given table of digits, `RouteRuntime.single` lets us
  supply one interface for that table. The other members of the family do not affect calls at
  that table. For a module that applies closures, `EndToEnd.nestedRouteBase` adds the rules of
  `lean_apply_n` at each depth. See [runs with a partial runtime](#runs-with-a-partial-runtime)
  for what follows when a required outcome is missing.
- *Initializers.* Initializers may call `lean_cstr_to_nat` for a large decimal literal and
  `lean_intN_of_big_int` or `lean_big_uint64_to_nat` for conversions. The function and its
  initializers run in the same family of runtimes. The claim includes the contracts needed by
  the initializers. `EndToEnd.RouteRuntime.chosen` gives a runtime with one result per call
  for the contracts in `EndToEnd.Closing.askedContracts` when foreign calls have no answers.
- *Arithmetic on natural numbers and integers.* For plain arithmetic, `f.certified.refines_digits`
  ([`ArithDigits`](../CertiLean/Contract/Rows/ArithDigits.lean)) takes one runtime and the caller's table.
  The runtime supplies the data operations and an outcome for each applicable part of the common contracts
  and the whole `Nat` or `Int` arithmetic family. Given the entry tie (`MpzTied`), the claim gives a Clight run
  for each terminating source run. The result uses the same table.
- *Older claims for numbers.* The arithmetic claim `f.certified.refines` remains available. Its runtime includes
  every contract outcome. [`MpzGhost.withWord`](../CertiLean/Simulation/Contract/BigSizeToInt.lean) reads a new
  big number from the size of its block or the word at byte 8. Such a claim about a function that makes big
  numbers holds only in this model. This limitation also applies to exact division (`EndToEnd.ExactCallRefines`)
  and claims that use this reading with arrays, once cells or jumps.
- *Other claims on tables.* Those of the routes for arrays, for the exported `Nat` functions and for one table of
  runtime functions (`EndToEnd.ArrayCallRefines`, `EndToEnd.NatModuleCallRefines`, `EndToEnd.TableModuleRefines`) hold
  for every reading, in a runtime with every outcome of their contracts.
- *Closed decisions.* What `certified_decide` proves about its C code holds in the runtime of the
  [replay](#closed-decision-procedures) (`EndToEnd.dispatcher` or `Replay.applicationRuntime`), which stores a big number inside of its own block. The proof of the goal does
  not depend on this runtime.

**How the claims read a big number.** The claims over every base runtime and those of the counted route use the reading
[`MpzGhost.withMalloc`](../CertiLean/Contract/MallocGhost.lean). A number that a call makes has the layout that the
runtime gives it with GMP on a 64-bit platform: an `mpz_object`, a block of 24 bytes with the header, whose pointer to
the digits is at byte 16. The digits are no part of the memory of the model. The pointer stands for them, and a table
(`DigitTable`) says for which number. The entry world of a call has the table (`BlockAllocation.digits`). The only law
of a table is that every integer has a place in it.

- *Every table.* Each claim holds for every table. A claim for every entry world has every table in its entry worlds. A
  claim that takes its world from the program (the world of the initial memory, the one after the initializers, or one
  for each graph of arguments) says `∀ digits : DigitTable` itself. In `CallRunsIn` the final world keeps that table.
- *One table for all calls.* One table can serve for a whole execution: CompCert never uses a block twice, and the world
  after a call can have the table of the execution for the next call (`BlockAllocation.withDigits`,
  `CertiLeanTest/Runtime/DigitTables.lean`).
- *The digits.* The block that GMP allocates for the digits does not occur. Each big number occupies one
  object block in the model. The code that Lean's compiler makes from Lean definitions does
  not read the pointer or the digits: `lean.h` knows a big number only by its tag (`lean_is_mpz`), and its functions
  that read a field are for other kinds of objects. So this code gets at a number only through functions of the runtime
  with a contract. The release of a number is one of them: `lean_del_core` (`object.cpp:407`) frees the digits and the
  object. A program can bring C text of its own, as in `@[extern c inline "…"]`. certify rejects a function whose code
  uses such a text.
- *Numbers of the caller.* The same reading applies to incoming and new objects. For each mapped big number
  the caller must show that the pointer at byte 16 selects its source value in the entry table (`MpzGhost.Ties`).
  The reading uses the pointer and the table even for a block already present at entry.
  [The exact memory conditions](../CertiLean/Contract/MpzRead.lean) are object permissions, a pointer
  with zero offset and the matching table entry. The headed reader also checks the object header.
- *Abstract callers.* [`MpzGhost.abstractHeap`](../CertiLean/Tactic/Certify/Route/Claim.lean) reads
  incoming numbers from the source heap. A theorem about that reader can hold even if a digit
  pointer is missing. Applying it to a program requires a refinement for that reader.
  [`HeapHeldBy.concrete_iff`](../CertiLean/Tactic/Certify/Route/Built.lean) states exactly when
  a heap held by another reader also satisfies the concrete invariant.
- *One block for each number.* A reading with the frame law (`MpzGhost.Framed`) reads a number from the block of its
  object alone, so no such reading can take the digits from a second block.

**From the premise to one execution.** An allocator can place two different sums of the
same length at the same address in separate executions from the same memory. A single
table can store only one number at that address. To apply a claim to one execution, use
the table for that execution and the specified answers of foreign calls. The table must
agree with the digits of the caller's numbers and with those of the numbers allocated
along the execution.

[`RouteRuntime.completed`](../CertiLean/EndToEnd/Closing/Closure/Completed.lean) supplies
the required family for the proof by adding any missing outcomes. The generated
`runs_over_worlds` and `runs_in` theorems concern the original runtime. To conclude that
the C call returns as specified, one still has to rule out a missing outcome along
reachable prefixes of this call. This includes calls inside callbacks. If the nested
external calls are functional, [`RouteCallRuns.the_run`](../CertiLean/EndToEnd/Closing/Closure/Completed.lean)
then shows that every finite execution from that call extends to the same return. The
theorem does not establish that the installed runtime, its interleavings with other
threads, or its representation of digits meet those conditions.

**Where the installed runtime differs from a contract.**

- *Memory can run out.* The rules for allocations have an outcome from every memory, and the one of `lean_alloc_object`
  at every size below `2 ^ 64`. So a runtime that meets the premise always has memory left. Lean's runtime ends the
  program when there is none. A call with no permitted outcome can be the failure in
  `RouteCallRuns`. The theorem says nothing about the execution after that call. GMP counts
  the words of a number in an `int` and stops the program when it needs `2 ^ 31` of them, and the contracts have no such
  limit.
- *Logarithms.* At a number of at least `2 ^ (2 ^ 63)` the contract of `lean_nat_log2` asks for a big number, and the C
  function returns a tagged one. No machine holds such a number.
- *Assertions.* `lean.h` checks many arguments with `assert`. Every build type of Lake but `debug` turns this off
  (`NDEBUG`). The rules for the setters also admit calls that an assertion would stop: `lean_ctor_set` at an index that
  is not below the number of object fields, a scalar setter at an offset inside of these fields, and `lean_ctor_set_tag`
  with a tag above 243.

**What stays outside Lean.**

- *The C and C++ functions of the runtime meet their layers and contracts.* The entries below give the reason for each.
- *The digits of a big number stay with it.* The pointer at byte 16 of a number leads to a block with the digits of this
  number, and nothing writes there while the number is alive. The contracts of the functions that make and read big
  numbers say this of them, like the rest of what they do.
- *The memory is one of CompCert's.* A real memory is read as one of the model in this way:
  - Each object gets a block of its own, and a freed block is never used again. Lean's allocator does use an address
    again after a release. So one address can stand for several blocks, one after the other.
  - The word before a block of `malloc` has the size of the block, and `free` reads it. Lean's allocator keeps no such
    word, so it is only in the model.
  - The model omits the digit blocks, some temporary allocations within a call, unspecified bytes in fresh
    blocks, the data of the task manager and event loop, and printed output. For the three build texts and
    `lean_string_from_utf8_unchecked`, `Returned` requires a fresh string without fixing its block number.
    The temporary buffer in `PrintBuffer.run` gives one possible allocation sequence.
  - The deletion loop keeps its worklist in the first bytes of the blocks that it frees (`object.cpp:380-489`). The
    contract of `lean_dec_ref_cold` has no such writes. That they make no difference is proved for a model of the loop
    with these links: the memories at the end differ only in bytes of freed blocks
    ([`LinkedColdRelease.coldRelease`](../CertiLean/Simulation/Concrete/Layers/RefCountLinked.lean),
    [`ColdRelease.linked`](../CertiLean/Simulation/Concrete/Layers/RefCountLinkReady.lean)).
- *There is enough stack.* The model gives every call its local variables and has no limit. A deep recursion can end a
  real program, also where `f.certified.total` says that the call returns.
- *The memory of the caller meets the premises of the claim.* certify lists them ([Premises](#premises)).
- *Other threads* act only as in the section [Other threads](#other-threads), and foreign calls answer with values of
  the declared types.
- *The code that runs is the C code of the claim.* The compiler of Lean, the text that its emitter writes, the lowering
  to Clight, the C compiler, the linker and the start of the program are no part of the claims. The entries
  [above](#what-is-trusted) say what is checked about them.

### Proofs of callers

A function compiled separately can call an implementation absent from its C file.
A proof with `fragment = imports` checks the caller in that file. The
[interface](../CertiLean/Tactic/Certify/OpenCalls/Interface.lean) fixes each
operation’s Lean name, external symbol, calling convention, argument and result
types and erased arguments. The kernel checks lookup in the recorded program.
An import cannot stand in for a function defined at that address.

The [caller theorem](../CertiLean/Tactic/Certify/Report/Claim/OpenCalls.lean)
quantifies over implementations. For a checked header body the source step
is fixed. For each other operation, `Imports.Agreement` requires a provider
to justify its source steps, including their effects on reference counts,
constructors and local variables, the result type and the matching C call.
The theorem still needs the runtime and initial state in its statement.
Calls through closures can also require a callback proof.

[Assignment.agreement](../CertiLean/Tactic/Certify/OpenCalls/Provided.lean)
lets a client discharge these obligations individually. A proof for a callee
must cover the signature and state at this call. A caller proof by itself
gives no evidence that an installed implementation meets the contract or
that all the imports return.

`--plan` [chooses an order](../CertiLeanCertify/Plan.lean) for trying those
proofs or a closure section, including a separate initializer. A report supplies
the name and search order. The checker finds the callees again, checks the
recording, constructs fresh proofs and audits their axioms. A linked initializer
must also pass the same comparison with the local proof as in a full search.
[Provider links](../scripts/site/Providers.lean) identify exports and wrappers
to inspect. A matching link supplies no premise to the kernel.

### Calls supplied by the runtime

All inline functions in `lean.h` are modeled for release builds with `NDEBUG`.
For example, a debug build also checks `i < lean_ctor_num_objs(o)` in
`lean_ctor_set` and `new_tag <= LeanMaxCtorTag` (243) in `lean_ctor_set_tag`.
The setter rules require the memory accesses they describe but do not impose
both debug checks. Their domains therefore do not cover assertion behavior.

A runtime layer specifies which calls can return, the result and the memory they
leave behind. Each entry below gives the reason for the specification. A theorem
using a layer still depends on the runtime meeting that specification.

- [ConstructorRuntimeLayer](../CertiLean/Simulation/Concrete/Layers.lean) gives
  `lean_alloc_ctor` a fresh block with the header and trailing initialization from
  `lean.h`. The helper `lean_ctor_set` writes one pointer slot because the object
  fields form an array after the header.
- [ScalarSetRuntimeLayer](../CertiLean/Simulation/Concrete/Layers/ScalarSet.lean)
  follows the pointer arithmetic in `lean.h`. A scalar setter writes at byte
  `8 + offset`, `lean_ctor_set_usize` at `8 + 8 * i`, and `lean_ctor_set_tag` changes
  the high byte of the word at offset 4.
- [ScalarBoxingRuntimeLayer](../CertiLean/Simulation/Concrete/Layers.lean) returns
  a tagged word for `lean_box_uint32` because the value fits on LP64.
  `lean_box_uint64`, `lean_box_usize`, `lean_box_float` and `lean_box_float32` use the
  fresh scalar blocks prescribed by the boxing helpers.
- **Literals.** The generated bytes are checked. `lean_cstr_to_nat` parses decimal digits into a tagged natural or a
  fresh big number: a contract ([cstrToNatEntry](../CertiLean/Contract/CstrToNat.lean)), which says where the new block
  is, which number it stands for and that its count is 1. `lean_mk_string_unchecked` copies the UTF-8 bytes, appends
  zero and stores the supplied lengths:
  [StringRuntimeLayer](../CertiLean/Simulation/Concrete/Layers/StringAllocation.lean) specifies this allocation by its
  individual writes, with one result. [WordNatRuntimeLayer](../CertiLean/Simulation/Concrete/WordNat.lean) is about
  `lean_big_uint64_to_nat` at a word too large to tag. Its rule says only that the old blocks stay and that one block is
  new, and the theorems over it ask the runtime for every such outcome. No real runtime meets that. No claim that
  certify reports uses this layer.
- [ClosureRuntimeLayer](../CertiLean/Simulation/Concrete/Layers/Closure.lean) follows
  the closure layout in `lean.h`. `lean_alloc_closure` stores a function pointer and
  reserves fewer fixed arguments than the positive arity. `lean_closure_set` fills a
  slot within that bound. [ClosureApplicationRuntimeLayer](../CertiLean/Simulation/Concrete/Layers/ClosureApplication.lean)
  models saturated calls. The runtime passes saved arguments before the supplied
  arguments and increments saved references when sharing requires it.
- [RefCountRuntimeLayer](../CertiLean/Simulation/Concrete/Layers/RefCount.lean)
  follows the count tests in `lean.h`. `lean_inc` and `lean_inc_n` skip tagged words.
  On pointers they use the same count updates as `lean_inc_ref` and `lean_inc_ref_n`.
  `lean_dec` skips a tagged word, and on a pointer it follows `lean_dec_ref`.
  `DecRefRuntimeLayer.Release` distinguishes decrement, persistence and cold release.
  On an exclusive constructor `lean_dec_ref_known` drops the specified prefix of fields
  before freeing the block. Otherwise it delegates to the ordinary decrement.
  `lean_del_object` skips a tagged word or frees the specified constructor block.
- [ArrayToListRuntimeLayer](../CertiLean/Simulation/Claim/ArrayToList.lean) follows the right fold of
  `Array.toListImpl`. It releases the array and constructs a list from the last slot back to the first. The C code
  releases the array last. The cells of the list are new blocks, so the memory at the end is the same. The elements in
  this rule are tagged.
- [OnceColdRuntimeLayer](../CertiLean/Simulation/Concrete/Body/Once/Cold.lean) models
  the object and scalar cold helpers under their lock conditions. They check the cell
  again, so a warm cell can return its value directly. A cold object cell publishes
  the initializer result after marking it persistent.
- [ImportRuntimeLayer](../CertiLean/EndToEnd/Closing/Import.lean) uses a returning,
  event-free Clight execution of the mapped definition in the callee program. A
  caller relies on the external symbol resolving to that definition.
- [RunMainRuntimeLayer](../CertiLean/Simulation/Concrete/Main/RunMainLayer.lean)
  follows the callback interface of `lean_run_main`. It passes `argc` and `argv`
  to the internal callback and returns its result and final memory. The callback
  must run without events over the underlying runtime.
- [GeneratedMain](../CertiLean/Simulation/Concrete/Main/Ops.lean) has the calls that a generated `main` makes:
  `lean_setup_args`, `lean_initialize`, `lean_initialize_runtime_module`, the `initialize_` functions of imported
  modules, `lean_io_mark_end_initialization`, the start and the stop of the task manager, the functions on an
  `IO.Result`, `lean_unbox_uint32`, and `lean_mark_persistent` on a tagged word. Two of its rules cover one case only:
  an imported initializer succeeds and returns a new `IO.Result.ok`, and `lean_setup_args` gets no argument. Only the
  example [`ExitSeven`](../CertiLeanExamples/ExitSeven/Exit.lean) uses this layer.

### Runtime calls in counted functions

A [checked table](../CertiLean/Tactic/Certify/CheckedTable/Check.lean) connects the
called functions in the optimized Lean program to their C declarations and
contracts. The checker verifies each caller and its helpers. A contract describes
which results and effects the runtime can supply. The source and C executions
use the same answers.

**Output.** The [stream rules](../CertiLean/Tactic/Certify/Streams/Access.lean)
use the calling thread's standard streams. Lean 4.37 reads a slot and retains
the result (`io.cpp` lines 120–140, `thread.h` lines 206–219 and
`object_ref.h` line 44). The slots may alias. Their bindings must stay live and
fixed during the call. `IO.print` and its relatives still need the conversion
and stream methods to run. [A separate theorem](../CertiLean/Tactic/Certify/Streams/MethodGraphs.lean)
derives those calls from certified methods in one program when the code
addresses and static tables agree and all reachable closures belong to that
collection. A redirected stream may return an error.

**Directory reads.** [Reading a directory](../CertiLean/Tactic/Certify/Directory/Read.lean)
borrows the path and retains one reference per entry (`io.cpp` lines 1105–1128).
A nonempty listing contains fresh names in the order supplied by the system.
The [empty case](../CertiLean/Tactic/Certify/Directory/Empty.lean) shares the
persistent empty array (`object.cpp` lines 512–516, 2827–2877 and 2976–2977).
The reader constructs a memory with that slot after checking its initializers.
The recursive walker also requires the caller's callbacks to run.

**Sleep and stack traces.** [The runtime step](../CertiLean/Tactic/Certify/Debug/Action.lean)
records a request, leaves the modeled heap intact and invokes the callback on
boxed unit (`object.cpp` lines 2941–2945 and 2954–2957). The host request must
return. The contract specifies neither elapsed time nor printed bytes.
For `IO.sleep` the [callback proof](../CertiLean/Tactic/Certify/Debug/ThunkRun.lean)
checks the emitted forwarding function and its callee for every `UInt32`
duration. The [timer rule](../CertiLean/Tactic/Certify/Debug/HeaderFile.lean)
keeps these bodies in larger programs. A separately scheduled task still has
its own runtime contract.

**Floating point.** [Formatting](../CertiLean/Tactic/Certify/FloatText/Call.lean)
uses a fixed answer function for each precision during a run. The runtime
writes `NaN` for a NaN and uses `std::to_string` otherwise (`object.cpp` lines
1988–1995 and 2040–2047). The contract requires a fresh ASCII string whose
header, bytes and terminator fit the address space (lines 2118–2124 and
2187–2189). The C++ library, locale and rounding environment determine the
decimal conversion.

[Reading the data of a float array](../CertiLean/Tactic/Certify/FloatData/Call.lean)
boxes each binary64 word into a fresh element of an ordinary array and
consumes one input reference (`object.cpp` lines 2779–2790). The array
size must satisfy `24 + 8 * size < 2^64`. [Appending](../CertiLean/Contract/Scalar/Push.lean)
checks space, ownership, the store and the size update (lines 2792–2799).
For an initialized writer, [replay](../CertiLean/EndToEnd/Closing/Route/CheckedStartup.lean)
checks capacities on the resulting source heap. The [representation proof](../CertiLean/Tactic/Certify/Scalar/Realize.lean)
constructs suitable buffers while preserving the initialized globals and
their addresses. This gives an initial memory for the reader. An arbitrary
caller supplying its own memory must still establish the storage conditions.

**Imported references.** The [link proof](../CertiLean/Tactic/Certify/LiveRoot/Link.lean)
resolves an external pointer to an eight-byte slot. In a claim with a supplied root,
[local initializers](../CertiLean/Tactic/Certify/LiveRoot/Ordered.lean) run first and leave the
import block untouched. Filling the slot preserves the contents and permissions of every other
block. This claim starts with a live root. The supplier proof below also checks its origin.

[Direct access](../CertiLean/Source/Claim/PersistentRef.lean) covers `get` and `swap` on
full persistent references. The [scheduled claims](../CertiLean/Source/Claim/ReferenceSchedule.lean)
`refines_scheduled_graph` and `refines_supplied_scheduled_graph` retain every ordinary
operation and allow these two additional steps. Both branches use the original answer
relation and `Change.Step` before and after access. Other threads may interfere on shared
objects within these rules. A competing write to a zero-count reference is outside the model.

The memory proof preserves the layout and write permission for the word at byte 8 of
each full persistent reference. Its contents can change. The proof checks the file's own
closure entries at each finite nesting depth. For other entries the
[callback premise](../CertiLean/Tactic/Certify/PersistentRef/Graded.lean) requires
matching target calls in the same warm frame with the same writable slots. Source calls
must preserve the caller's local variables and return objects.

**Registered initializers.** The [entry theorem](../CertiLean/Tactic/Certify/Publication/Entry.lean)
starts with the registered initialization function, runs its dependencies, and proves the
Clight call for every modeled return. In particular, `IO.stdGenRef` uses the initializer
in `Init/Data/Random.lean` lines 124–126. Random bytes come from the contract of
`lean_io_get_random_bytes` (`io.cpp` line 885). No particular response is required.

The [supplier proof](../CertiLean/Tactic/Certify/Publication/Supplied.lean) checks the global
name and C symbol. For every permitted eight-byte reply with `8 ≤ capacity`,
`24 + capacity < 2^64` and decoded word below `2^63`, it constructs a run, checks the
store, persistent marks and release of the wrapper, and recovers the same two generator
fields in the reader's memory. The two memories have independent block maps. Every
permitted fitting IO error returns before publication. The bound comes from the scalar
conversion used by this replay. Module loader execution remains outside the claim.

**Process output.** For `IO.Process.output` and `IO.Process.run` the
[process contracts](../CertiLean/Tactic/Certify/Process/Contract.lean) cover spawn,
taking stdin and waiting. Spawn consumes its argument. The three mode bytes determine
which fields return fresh pipe handles. A NUL error retains the first offending string.
Other path errors can retain the command or working directory. Taking stdin consumes
the child and reuses its fields. Waiting borrows the fourth field. The caller supplies
the allowed answers. See `src/runtime/uv/process.cpp` lines 103–137, 188–215, 312–411
and 488–493, and `src/runtime/io.cpp` lines 393–395. The contracts describe Lean heap
effects. OS behavior, finalizers, scheduling decisions and worker progress remain external.

[Task publication](../CertiLean/Tactic/Certify/Process/Published.lean) checks the initializers
in dependency order, the final task and its result, reference counts, the slot, flag and
unlock stores (`object.cpp` lines 600–608, 635–637, 1201–1207, 1220–1222 and 3001–3010).
The [reader](../CertiLean/Tactic/Certify/Process/Installed.lean) starts from that heap
extended by an arbitrary finite argument graph. The `Task.get` rule supports counted
tasks and finished persistent tasks whose registered slot holds a tagged or persistent
result. A pending task must finish before the read. Other threads can take the allowed
steps on either path. The proof establishes a compatible initialization and covers
returning executions of the collector.

**Sharing.** ([Schedule](../CertiLean/Tactic/Certify/Sharing/Schedule.lean),
[operations](../CertiLean/Tactic/Certify/Sharing/Operations.lean),
[graph theorem](../CertiLean/Tactic/Certify/Sharing/Graphs.lean)).
We trust the specification of [`lean_state_sharecommon`](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/sharecommon.cpp#L48-L289)
on returning calls. It borrows the factory, consumes the state and input, calls the four map and set
methods, and returns a fresh pair containing the representative and the updated state. The kernel checks
the worklist, reads, reference counts, allocations and applications against this rule. The constructor copy
checks the parent after the child lookups, as in lines 219–245. The array copy uses the saved size and
children from lines 175–192. The ordinary claim covers constructors with a word-aligned byte area and no
separate `USize` fields. It needs a map hit for strings and non-byte scalar arrays. The additional
`refines_sharing_graph` claim also reads any constructor header, copies separate `USize` words followed
by a word-aligned byte area, and copies well-formed strings and LP64-fitting scalar arrays of widths
below 128. Its [`Sharing.Methods`](../CertiLean/Tactic/Certify/Sharing/Extended.lean) premise requires
checked, silent callback executions in the base runtime, with object results, preservation of caller locals
and the counted heap conditions, and exact string and scalar-array contents in the resulting heap.
Neither claim proves that arbitrary methods implement a correct interning table or that the external
computes the fallback pair `(a, s)` in [`Init.ShareCommon`](https://github.com/leanprover/lean4/blob/v4.37.0/src/Init/ShareCommon.lean#L86-L87).

**Debug output.** [The trace rule](../CertiLean/Tactic/Certify/Debug/PrintSource.lean)
follows `lean_dbg_trace` (`object.cpp` lines 2929–2939). It calls the linked
`lean_io_eprintln` with the owned string, checks for success, drops the IO
result and then calls the thunk. The proof includes the writer's heap
effects. A failed assertion falls outside this returning execution.

For a linked writer the [merge proof](../CertiLean/Tactic/Certify/Debug/PrintMerge.lean)
checks the writer's implementation and the compatibility of both definition maps. It
constructs a common code map for the merged program.

### Addresses on LP64

For a file that declares `lean_ptr_addr` as an external function, the
[calling rule](../CertiLean/Tactic/Certify/Address/Run.lean) requires a
borrowed object argument and a `size_t` result. The host must expose the
numeric address on the cast (`lean.h` line 3366) and leave memory unchanged.
The ordinary Clight cast preserves the block and offset. It cannot by
itself give that numeric address.

A [placement](../CertiLean/Tactic/Certify/Address/Placement.lean) gives
observed live blocks disjoint, nonzero, four-byte aligned ranges that fit
in a 64-bit word. Each range covers at least the eight-byte object header.
Offsets stay in range. Equality of placed addresses is then equality of
block and offset. Tagged immediates retain their odd integer value. No
ordering of allocated blocks is assumed.

Every observed heap address must belong to the original object graph.
Aliasing is allowed. Comparing a fresh result of a callback requires a
placement that this rule does not provide. The guarantee covers returning
executions of the optimized program with the indicated code pointers and
callback proofs.

### Reading initialized objects

The [cached getter](../CertiLean/Tactic/Certify/Cached/Claim.lean) replays
the initializer plan and decodes the object at its root. The decoded value
must equal the Lean definition. `total` constructs a caller from a valid
placement, sets the slot to its persistent root, sets the state to one and
clears the lock. `total_warm` applies to every caller already holding that
graph with its slot ready. In either case the getter terminates and the
result decodes to the definition in the final memory.

[`total_after_cells`](../CertiLean/Tactic/Certify/Cached/StorageRead.lean)
also constructs a run from the linked program's initial memory through the
ordered calls and stores. This holds for each runtime and answer relation
meeting the stated contracts. It establishes existence of such a run.
Concurrent initialization and lock acquisition on a cold `lean_obj_once`
remain outside this proof.

An [IO initializer](../CertiLean/EndToEnd/Closing/Route/IOPublication.lean)
uses an answer allowed by its foreign call. Only a successful result
reaches the global store. The witness for one answer leaves the other
possible replies and errors open.

### Converting a word to a natural number

The [wrapper proof](../CertiLean/EndToEnd/Evaluation/WidenCall.lean) reads
the result in the final memory. For a 64-bit word at least 2^63,
`lean_uint64_to_nat` (`lean.h` lines 1717–1722) calls `lean_big_uint64_to_nat`
(`object.cpp` lines 1433–1439). The runtime contract supplies the allocated
integer. The wrapper also covers results whose injective projection to
`Nat` is the input word's unsigned value.

The [word proofs](../CertiLean/Tactic/Certify/TargetWord/Header.lean) check the inline
operations on the LP64 target. For a cached value using these operations,
`refines_word_cells` checks the initializer order and `refines_word_graph` also constructs
the argument memory. The width is part of the target. These proofs make no prediction
about the same computation with a 32-bit `size_t`.

### Runs with a partial runtime

A real allocator can fail. A table of digits can also agree with one execution
while disagreeing with another request for the same storage. The full premise
`RouteRuntime` need not hold for either runtime. For example,
[`not_includesOf_bounded`](../CertiLean/EndToEnd/Runtime/Bounded.lean) rules out
the object allocation contract for a runtime with a sufficiently small bound.

For each function with a claim over worlds,
[`certilean_everywhere`](../CertiLean/Tactic/Certify/Route/Everywhere.lean) adds two theorems
in the namespace containing `refines_in` and `refines_over_worlds`. This is `f.certified`
or `f.certified.worlds` for a second certificate. The same rule applies to module members.

- `runs_in` applies [`RouteFunction.RefinesIn.runs`](../CertiLean/EndToEnd/Closing/Closure/Completed.lean)
  to `refines_in`. Its condition on calls of other functions' closures is over the completed runtime.
- `runs_over_worlds` applies [`RouteFunction.RefinesOverWorlds.runs`](../CertiLean/EndToEnd/Closing/Closure/Completed.lean)
  to `refines_over_worlds`. It uses a closed world of certified functions at the completed
  runtime, with the required functions and reachable closures.

Both retain the certificate's binders, including any values and types of closed terms.
The program must contain the C file up to local names and have an initial memory.
For a typed source execution that binds its arguments and returns, the conclusion is
`RouteCallRuns`. From every represented caller satisfying the memory, table, argument
and cast conditions, the C function has a silent run to the specified result and final
state, or the runtime reaches a call missing a required silent outcome (`ReachesStop`).
This is conditional on the source execution. It gives no termination proof for the
source. [`compose_any_runtime`](../tests/CertiLeanTest/Certify/AnyRuntime.lean) supplies the
program, caller and source run for callbacks across two C files.

The prefix to a missing outcome uses the runtime's own calls, including inside nested
applications. [`unmet_askedOutcomes_iff`](../CertiLean/EndToEnd/Runtime/Completed.lean)
specifies what can fail. A layer lacks its required outcome, or a contract has a part with
an allowed outcome and the runtime supplies none in that part at the chosen table.
A runtime can return a different answer, emit an event, or refuse the call. In
particular, it can supply a valid system answer while lacking another required answer.

The runtime may have any trace type. Only calls with the empty trace transfer.
The proof uses a one-trace runtime completed with missing outcomes, then
transfers the run up to the first such outcome. Where all the required parts
are met along reachable prefixes the failure alternative is excluded.
`RouteCallRuns.the_run` also shows that, if the external calls in the nested
runtime are functional and the failure alternative is excluded, every finite
run from that call extends to the stated return. No determinism is assumed of
other threads. The nested runtime adds the rules of `lean_apply_n` at each
depth. It equals the base when the base already implements those rules over
itself (`nestedRouteBase_eq_self`).

### Other threads

The threads of a Lean program share objects. A claim is about one call by one thread, and it holds for every
interleaving with the other threads in the sense of this section.

**The model.** [`Source.Model.Change`](../CertiLean/Source/Claim/Others.lean) lists what another thread can do to the
memory that this thread sees:

- the count of a shared object becomes another shared count, or the object is freed;
- new shared objects appear: a tree of data, a thunk, a reference or a finished task;
- a task gets its value, a reference gets another value or none for a moment, and a thunk gets its value.

[`Contract.Moves`](../CertiLean/Contract/Others.lean) has the stores, the frees and the allocations of C for the same
changes. Other threads act at the calls where threads meet (`CallFamily.concurrent`): `get`, `swap`, `take` and `put` of
a reference, the calls on a promise, those that wait for a task or read its state, and each call that starts a task,
returns a promise or ends work of the event loop. There a call is an *interleaving* (`Source.Model.Interleaving`): a
list of changes, the step of this thread, and a list of changes after it. The source step and the contract of the C
function have the same ones. For example, a `take` has a step at a reference that another thread has just emptied: a
change before it puts a value back, and the C code waits for that. In the same way `IO.wait` has a step at a task that
has no value: a change before it is another thread that gives the task its value. And a task can have its value as soon
as the call that started it returns.

**Which interleavings there are** is a parameter of a claim (`ForeignAnswers.others`), and the claim holds for every
choice. A choice can depend on the heap, on the arguments and on the answer. For example, `connect` of a TCP socket
returns a promise to which the event loop keeps a reference, but when it fails the loop has none
(`uv/tcp.cpp:101-133`). The choice also says where this thread can be alone:

- For most functions it has the interleavings without a change, those of this thread alone, and others besides. A choice
  that names pairs of lists only is of this kind
  ([ContractOutcomes](../tests/CertiLeanTest/Certify/ContractOutcomes.lean), `beside_pairs_iff` and `includesOf_pairs`).
- After a successful `connect` the promise has two references, and after a step of this thread alone it would have one.
  So a choice for such a function has no interleaving without a change, and the claim does not ask the runtime for a
  call of this thread alone. The test [LoopCalls](../tests/CertiLeanTest/Certify/LoopCalls.lean) has this for the
  fifteen functions that return a promise of the event loop. Its interleavings are those in which the loop keeps a
  reference to the promise. Each step of this thread is in one of them, a C function with this behavior meets the
  contract for them, and it has no successful call that the contract for this thread alone allows.
- A choice without any interleaving at a function is possible too. Then the contract of this function asks nothing of
  the runtime, the source has no step for its calls, and the claim says nothing about a run with one. So whoever reads a
  claim as one about real runs takes a choice that has the interleavings of these runs.

**What is proved.** `RouteTie.survives`: every list of changes on the heap is one on the memory, and the two are tied
after it as before. The tie is the invariant from which every step of a body starts. So a proof about one thread gives
the claim for all interleavings (`TableCallsRefineAt.beside`). It needs no assumption that the other threads respect
this one: a change may free an object that this thread still uses. No real program does this. In the model this thread
then has no next step, and a claim says nothing about such a run.

**What a claim asks of the runtime.** The contract of a call beside other threads (`Contract.Entry.beside`) has one part
for each interleaving of the choice at this call. The premise `ContractLayer.IncludesOf` asks for some call in each
part, and for each interleaving on its own (`includesOf_routeTableEntries_beside_iff`). So from each memory that
represents the heap before the interleaving, the runtime has a call that follows it (`Contract.Follows`):

- the other threads make the changes of the two lists, each at the block of the object that the change names;
- the call of this thread is one of the contract for this thread alone, and the memory after it represents the heap
  after the step;
- the new objects of the step lie in new blocks.

In which blocks new objects lie, and what their bytes are where the contract leaves them open, is the choice of the
runtime. `Contract.Moves` says what a change does to the memory. A shared object lies in a block of `malloc`: one with
the size word that `free` reads and with bytes that can all be freed. Its first word is a shared count. A task, a
reference or a thunk gets a value only at such a block with its header, when the count is not frozen. The value is
tagged, or a pointer to an object that is persistent or shared. And only a block with a shared count that is not frozen
is freed. So no change is about an object that only this thread has, and none is about a static or a local variable of a
C function.

The contract does not fix what it means that a memory represents a heap. It has a part for each such relation that the
changes of other threads keep (`Contract.Survives`) and at which each call of this thread refines its step. The tie of a
counted body is one of them (`RouteTie.survives`).

**Which runtime meets the premise.** [`Interface.beside`](../CertiLean/Contract/Others.lean) is a runtime with other
threads: its calls are those of a given runtime, each with any number of changes of `Contract.Moves` before and after
it. It meets the premise for all interleavings as soon as the given runtime has the calls of this thread alone
(`includesOf_routeTableEntries_all`). So we read a claim as one about the C functions of the runtime with any such
changes around their calls. These are more calls than one program has: nothing in a memory says what the other threads
do, and `Contract.Moves` takes each block of `malloc` whose first word is a shared count for one with an object. The
claim gives for each run of the source one run of the C code, and the memory at its end represents the heap at the end
of the source run.

A runtime with fewer calls meets the premise for fewer interleavings: those whose changes it allows around the calls of
this thread (`Contract.Interleaves`, `includesOf_routeTableEntries_beside`). It needs no call of this thread alone. For
each runtime there is a largest choice, `ownRuns`, and at this one it meets the premise about the foreign calls and the
other threads whatever it does (`includesOf_routeTableEntries_own`). The test
[ContractOutcomes](../tests/CertiLeanTest/Certify/ContractOutcomes.lean) has the proofs for single calls: the runtime
has a call that follows a given interleaving, a change is about the block of an object of the source, none is about an
object that only this thread has or about a block that `free` does not take, and each contract of a function on
references or promises, or of one that returns the value of a task, has one outcome for the calling thread alone.

**What we trust**, from reading the C sources of Lean 4.37.0:

- *Other threads write no other word that the code of a function reads.* Emitted code writes into an object only when it
  has the only reference and the count is that of one thread (`lean_is_exclusive`, `lean.h:783`). An object gets a
  shared count before another thread can reach it (`lean_mark_mt`). The runtime writes shared objects only as in the
  list above (`lean.h:714-747`, `object.cpp:472-488`, `548-571` and `948-957`, `io.cpp:1525-1606`). What it keeps for a
  lock, a task or a handle is not in the memory of the model.
- *A change at any other moment can be moved to one of these calls, or to the start or the end of the function.* Between
  two of them this thread reads two things that a change writes. One is the value of a thunk. It is written once, and
  `Thunk.get` has a step only when it finds it, so the value can be there from the earlier call on. The other is a
  count. From a shared count this thread learns whether it gave up the last reference, by the result of an atomic
  addition (`object.cpp:478`), and whether the count is frozen (`lean.h:655-680`). At the earlier call the count can get
  a number with the same outcomes, and at the later one the real number. This is Lipton's argument for actions that
  commute (*Reduction: a method of proving properties of parallel programs*, CACM 18(12), 1975). No theorem states it
  here, since the model has no program of several threads. A claim has no step for a change at the start or at the end
  of the function. It holds for every heap at the start, so a change that is moved there is in this heap: the claim is
  then about the heap with the change, not about the one that the caller saw. For example, when another thread still
  computes the value of a thunk, the claim is about the heap with this value.
- *A call that blocks and reads nothing that a change writes is no place where threads act.* These are the calls that
  take a lock, `Condvar.wait`, and the calls of the event loop that move no object, such as `UV.Loop.alive` and
  `Timer.reset`, which take the lock of the loop. Other threads run while they block, and this thread sees what they
  wrote at the next call of the list above.
- *A function on a reference or a promise acts at one moment.* On a shared reference `take` and `put` exchange the word
  in one atomic step, and `swap` replaces it in one. `get` takes the value out, raises its count and puts it back, and a
  thread that finds no value in between waits (`io.cpp:1527-1550`). `resolve` writes the value under the lock of the
  task manager. What these functions do before is to mark a value that only this thread has. A call that waits for a
  task acts when it reads the value. The value is written once, and the task keeps it alive until the call has its own
  reference. `IO.waitAny` reads the tasks of a list in turn, and a task that it has passed can get its value before it
  finds one. In the model this change comes after the step of the call. So it can come after the change that gave the
  found task its value, although it was first in the program. The two are about different tasks, so the heap at the end
  is the same, and the model admits the changes of other threads in every order.
- *A wait only waits.* The runtime reports a panic when a task with `sync := true` waits for a task without a value
  (`object.cpp:1054-1055`). The message goes to the standard error stream of Lean, and we assume that the program has
  not replaced it (`IO.setStderr`) by one that changes objects. The `lean` program itself measures the time of a wait
  with a hook (`object.cpp:1250`, `util/shell.cpp:344`), and other programs have none. `IO.waitAny` calls the task
  manager even when a task of the list has its value (`object.cpp:1328`), and its contract does not ask whether there is
  one. A program has one from the end of its initialization on.
- *The event loop is one more thread.* Its thread runs the callbacks, which give the promises their values, and it holds
  references to promises and handles (`uv/event_loop.h`). A call that starts or ends work of the loop takes or drops
  such references itself, under the lock of the loop, and some calls give a promise its value before they return
  (`uv/tcp.cpp:473-477`, `564-566` and `704-710`). For the model these are changes of the loop after the step of the
  call. In the same way a `send` that libuv rejects gives its data to the loop, which releases them at once.
- *The last release of a shared task, promise or handle of the event loop counts as one by another thread.* The model
  has no step for it, since it does more than free the object. The release of a task drops its value or its closure
  (`object.cpp:832-850`, `1081-1093`), that of a promise first gives the task of the promise the value `none`
  (`object.cpp:1374-1378`), and that of a handle runs the finalizer, which closes it (`uv/timer.cpp:15`,
  `uv/signal.cpp:14`). We read a run with such a release as a run of the model in which another thread, such as the one
  that computes the task or that of the loop, has one more reference to the object: from the last call before the
  release at which threads meet, or from the start of the function. There the release by this thread lowers the count
  and is not the last one, and the rest is what the other thread does when it drops its reference. The code of the
  function takes the same branches in both runs, because the C code of a release returns nothing, and it does not use
  the object again.
- *The runs of the program are interleavings of the steps of its threads.* The C code changes counts, references, thunks
  and tasks by atomic operations or under a lock, and it writes all other fields of an object before it shares it. It
  reads a count without an atomic operation to choose the branch (`lean.h:723`, `742`). ISO C++ calls this a data race.
  We trust that the compiler reads the count with one load of the word. On x86-64 this load returns one of the values
  that were stored.

**What a claim does not cover.** The model has no step for these, so a claim says nothing about a run with one of them:

- another thread gives this one a closure, for instance as the value of a task, or data with a `FloatArray`;
- another thread shares a new object that points to one whose count is frozen;
- another thread changes a persistent reference or forces a persistent thunk. For the calling thread only the
  persistent and scheduled reader claims below add reads and exchanges on full persistent references.
- a count is frozen, which takes 0x60000000 references, and another thread writes the value of this object, this thread
  waits for this task, or the count leaves the frozen range again. The last is possible while another thread is between
  its test of the count and its atomic addition;
- the function waits for a persistent task;
- another thread makes an object persistent that this one can reach, by a call of the unsafe `Runtime.markPersistent`;
- the closure of a task runs inside the call that should start it: with `sync := true` at a task that has its value, and
  without a task manager;
- a closure that was given to `Task.map` or `Task.bind` with `sync := true` runs inside `IO.Promise.resolve`, or inside
  the last release of a promise (`object.cpp:815-818`, `920-957`), and does more than change the heap. For its changes
  of the heap it counts as another thread. But it runs in this one, so its calls on locks are calls of this thread;
- the last release of a promise that this thread has not shared yet, such as one that `IO.Promise.new` has just made: no
  other thread can have a reference to it. `Task.get` and `IO.wait` have a step for the last release of a task;
- the last release of a handle of the event loop that the function has made itself, when no call at which threads meet
  comes in between;
- `next` of a timer or a signal returns the promise that the loop already has.

What a started task computes, and whether it ends, is in no claim about the function that starts it.

**Locks.** The locks of `Std.Sync` are C++ objects, and ISO C++ gives a call on one a meaning only when the calling
thread keeps the lock protocol: it takes no lock that it holds, except a recursive one, and it gives back a lock, or
waits with it, only while it holds it. The memory does not show which locks a thread holds, so the contracts of these
calls cannot ask for this, and it is a condition on the run.
[`LockAct.Step`](../CertiLean/Simulation/Concrete/Closure/Locks.lean) states it for each of the 13 calls. When a
function pairs its calls, its certificate has the theorem `locks`
([`KeepsLocks`](../CertiLean/Simulation/Concrete/Closure/Locks.lean), `KeepsLocksDeep`). It is about every run of the
function that returns, over the source model of its claim, with the calls of lock primitives that the code of the module
makes in this run (`LockEvent`). From a thread that holds none of the locks that these calls take, each of them keeps
the protocol (`LockProtocol`), and at the end of the run the thread holds what it held before. The theorem does not say
that a run returns: a function that takes a lock and then loops for ever has it too. It comes from a check of the bodies
by the kernel. It follows one lock at a time, so a function that holds two locks at once has no such theorem. For a
function without the theorem the report has the condition as a domain of the claim, and `locksKept` is `false` in the
JSON report. These conditions are left:

- the caller holds none of the locks that the run takes itself;
- a closure that the function gets from outside and applies keeps the protocol too: it takes no lock that the thread
  holds, gives back none that it does not hold, and leaves the locks of the thread as they are. The theorem does not see
  its lock calls. A function that applies closures and makes one of a function that takes locks has no such theorem;
- no closure of a task that runs in this thread, inside `IO.Promise.resolve` or the last release of a promise
  (`sync := true`), changes the locks of this thread;
- each object of a lock has a C++ lock of its own. `BaseMutex.new` and the like make a new one for each object
  (`mutex.cpp:26`), but C code of a program could make two objects for one lock;
- threads that wait with one condition variable at the same time use the same lock (`std::condition_variable::wait`). A
  thread cannot see this;
- no thread ends while it holds a lock, no lock is freed while a thread holds it (`std::mutex::~mutex`), and no
  condition variable is freed while a thread waits with it. A recursive lock is not taken more often than the C++
  library allows.

That the C functions do what the contracts say when the protocol is kept is trusted (`mutex.cpp`), as for the other
contracts.

### Runtime operations and their domains

The following proofs use explicit Clight bodies. Applying them to the installed
runtime requires the C and C++ transcriptions, target layout and build settings
to match. Check each entry’s domain even when the function name is familiar.

- [Tagged naturals](../CertiLean/Contract/Rows/Inline/NatWord) cover `Nat.log2`
  and `Lean.Literal.natHash` below `2^63`. The `Nat.shiftLeft` rule bounds
  the result, including the case of zero shifted by any count. The header
  proof of [UInt64.mulMod](../CertiLean/Contract/Rows/Inline/MulMod.lean)
  covers every triple of machine words.
- [Floating-point operations](../CertiLean/Contract/Rows/Inline/FloatExports.lean)
  cover binary32 and binary64. The bit casts model the bytes of the bound
  parameter. Classification uses the exponent and fraction. Mapping compiler
  builtins to those predicates and choosing the target's quiet NaN constants
  belong to the transcription. [Extrema](../CertiLean/Contract/Rows/Inline/FloatMinMax.lean)
  use the portable branch of `lean.h`. The model does not track exception flags.
- [String and byte-array comparisons](../CertiLean/Contract/Rows/Inline/ByteOrder)
  and [hashes](../CertiLean/Contract/Rows/Inline/ByteHash) use explicit byte
  loops. The hash step specifies the function on the live bytes. It gives
  no unfolding equation for an opaque Lean declaration. The [UTF-8 check](../CertiLean/Contract/Rows/Inline/Utf8Validate)
  reads the supplied buffer within its bounds.
- [Kernel metadata](../CertiLean/Contract/Rows/Inline/Kernel) has explicit
  range and representation checks. [Build queries](../CertiLean/Contract/Rows/Inline/BuildQuery.lean)
  describe the Linux build targeted by the header model. An opaque query’s
  specified result can depend on the build flags.

- **The runtime contracts.** Each external C function that a proved run calls enters as a named relation of a runtime
  layer (`IsScalarRuntimeLayer.Call`, `ConstructorRuntimeLayer.Call`, `RefCountRuntimeLayer.Call`,
  `OnceColdRuntimeLayer.Call`, `ImportRuntimeLayer.Call`, `Contract.layerRegistry` and others). Each is a specification
  of Lean's C runtime, not a proof about its code. A theorem at every runtime interface uses none. Most contracts of
  compiled C++ functions are recorded as contract rows (`contract_row`), each with a theorem about a model
  implementation. The attribute checks only that this theorem mentions the contract or its rule, so a row alone does not
  say on which calls the contract can be met. `lean_cstr_to_nat` has no row: its contract is the entry
  `Contract.cstrToNatEntry`. The rows of `lean_string_memcmp`, `lean_string_memcmp_lt` and `lean_string_memcmp_compare`
  ([StringMemcmp](../CertiLean/Contract/String/Memcmp.lean)) follow [Lean 4.37's
  code](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/object.cpp#L2609-L2634), which calls `memcmp` on
  the data bytes of two strings at the unboxed start positions for the unboxed length. Their result is a `uint8_t` code
  of the byte comparison: 1 if the slices are equal and 0 otherwise for `lean_string_memcmp`, 1 if the first is smaller
  and 0 otherwise for `_lt`, and 0, 1, 2 for smaller, equal, greater for `_compare`; memory is unchanged. They are
  stated only where both slices fit in their strings, as the proof arguments of the Lean functions require.
  `lean_string_lt` (`object.cpp:2264-2269`), which `lean_string_dec_lt` calls, has a contract for any two strings: its
  result is the order `<` of `String`, since it compares the bytes with `memcmp` on the shorter length and then the
  lengths, and it writes nothing. The slow paths of the fast UTF-8 reads
  ([StringCold](../CertiLean/Contract/String/Cold.lean)) have contracts for a first byte with the bit `0x80`:
  `lean_string_utf8_get_fast_cold` (`object.cpp:2384-2416`) returns the code point of the character that Lean decodes at
  the position, since it takes the same bits from the same two to four bytes, and `lean_string_utf8_next_fast_cold`
  (`object.cpp:2485-2491`) returns the position plus the size that the first byte gives, for every byte and every sum
  below 2^63. Neither writes. The two allocators that the inline constructors of arrays, scalar arrays and thunks call
  ([Allocate](../CertiLean/Contract/Allocate.lean)) have contracts for a call that returns: `lean_alloc_object`
  (`object.cpp`) for every size from the 8 bytes of a header on, below 2^64, and `lean_alloc_small_object_core`
  (`mimalloc.cpp`) for the multiples of 8 from 8 to 1024 return a new block of the size. Of its header they set only the
  field `m_cs_sz`, to 0 for the first and to the size for the second. The runtime can choose any initial values
  for `m_other` and `m_tag` at each call, including for `ByteArray.emptyWithCapacity` and
  `FloatArray.emptyWithCapacity`. The proofs use that `lean_set_st_header` writes both before any read.
  The allocators write no other block. Like every contract of an allocation they have a result at every memory, so a claim is about runs in
  which each allocation succeeds ([Applying a claim to the installed
  runtime](#applying-a-claim-to-the-installed-runtime)). `StringDataRuntimeLayer.Call` is about `lean_string_data`, a
  function that Lean 4.37 does not have. No claim uses it. The cold path of `OnceColdRuntimeLayer.Call` marks the
  initializer's value with the walk `MarkPersistentMemoryStep` (`CertiLean/Simulation/Concrete/Body/Once/Mark.lean`),
  transcribed from `lean_mark_persistent` in Lean 4.37's `object.cpp`: its rules cover tagged values, objects already
  marked, constructors, closures, arrays, scalar arrays, strings, big numbers and finished tasks, and none covers
  thunks, tasks without a value, promises, references, external objects or arrays of structures. At a task the C goes on
  with the result of `lean_task_get` (`object.cpp:635-637`), which returns the value of a finished task at once and
  waits for that of any other. The loop was [compared with the shipped library](../audit/runtime/README.md) on 20,000
  random graphs of objects with finished tasks among them. Some contracts are about a `static inline` function of
  `lean.h`. For these it is proved, not trusted, that the transcribed body returns the value that the contract gives and
  leaves every block of the memory as the contract says (`Meets`,
  [Contracted](../CertiLean/Contract/Rows/Inline/Contracted.lean)). They are the reads `lean_array_get_size`,
  `lean_array_size`, `lean_array_uget_borrowed`, `lean_array_fget_borrowed`, `lean_array_get_borrowed`,
  `lean_string_utf8_byte_size`, `lean_string_length`, `lean_string_get_byte_fast` and `lean_string_utf8_at_end`,
  `lean_string_dec_eq` over the contract of `lean_string_eq_cold`, `lean_string_utf8_get_fast` and
  `lean_string_utf8_next_fast` ([Utf8](../CertiLean/Contract/Rows/Inline/Utf8.lean)) over those of
  `lean_string_utf8_get_fast_cold` and `lean_string_utf8_next_fast_cold`, and the writes `lean_array_uset`,
  `lean_array_fset`, `lean_array_pop`, `lean_array_fswap` and `lean_array_swap`
  ([ArrayUpdates](../CertiLean/Contract/Rows/Inline/ArrayUpdates.lean)). The contracts of the writes, and so the claims,
  are about an array with one owner; the first three also ask that the element they release is a scalar object. Nothing
  is said of a shared array, which these functions copy first. The claim of a row holds from the memories in which its
  tie holds. certify reads the tie off the statement ([TieText](../CertiLean/Contract/Rows/Inline/TieText.lean)). The
  conditions on the counts of all objects, on the arrays, strings and thunks of the state and on the headers of marked
  objects are premises of this claim. The tie of the big numbers and the one of the elements of scalar arrays are part
  of the scope, as in the claims of modules. The row has a second claim when the construction of a caller graph proves
  its tie (`Refines.graph`, [Inline](../CertiLean/Tactic/Certify/Built/Inline.lean)). It is about the memories that the
  construction builds for the graphs of objects over the empty heap (`HeapGraph.Extended`), and it has none of these
  premises: certify reports it with this domain, and the claim at every memory that satisfies the tie stays in the
  certificate. What the tie asks of the big numbers is about the ghost of the contracts; the second claim holds at every
  ghost that meets it, and says that there is one. No array, scalar array or string of such a graph has the linear mark,
  the bit `0x80` of `m_other`. So for the four `propagateMark` functions the second claim covers only the calls that
  change nothing, and a call whose first argument has the mark is covered by the first claim alone. A restriction of the
  source step (one owner, an index in bounds, a thunk that has its value) is a domain of the claim. The report names the
  external functions that the body calls and whose contracts the theorem has as premises, `lean_inc` and
  `lean_is_scalar` among them, and the other functions that the body calls, such as `lean_copy_expand_array_nonlinear`,
  which no covered call reaches. Both lists are read off the body. A row is accepted only if its source step and the C
  types of its body are those of its extern, and each row proves that some call and some memory satisfy all premises
  together (`Refines.covered`, [Claim](../CertiLean/Contract/Rows/Inline/Claim.lean)). Where the direct claim supplies
  its own source step, certify prints its conditions as the domain. For example, the direct step for `ByteArray.get!`
  covers represented natural indices, including heap indices, on arrays of length below 2^63. The separate
  `ByteWriteOp.getBang` table step accepts only tagged indices. The direct claim proves that each call of its step is a
  call of the Lean function (`Step.of`, [Calls](../CertiLean/Contract/Rows/Inline/Calls.lean)): the arguments stand for
  Lean values, and the result stands for the value of the function on them. Trusted is which values of the source model
  stand for a Lean value, as an argument and as a result (`Represents`): a `Nat` result, for example, is a tagged number
  only below 2^63. A row can only use the instances of these classes that the library declares with them, and only the
  tables of source steps that `sourceTables` lists by name ([Row](../CertiLean/Contract/Rows/Inline/Row.lean)): those of
  `RuntimeTable`, `ArrayOp.table` and `ExactOp.table`. Trusted is also what the step does to the reference counts and to
  the other objects, as for the rules of the source model: the proof is about the arguments and the result. A
  polymorphic function is taken at the type of the values of the source model, since it does not look at the elements of
  an array. Nine externs are `opaque` in Lean, so there is no definition to compare the step with: the four version
  functions `getMajor`, `getMinor`, `getPatch` and `getIsRelease`, `Lean.Internal.isStage0`, `isExclusiveUnsafe`,
  `String.Internal.ugetUTF8Byte`, `Float.toFloat32` and `Float32.toFloat`. For these the claim gives the step
  (`Step.given`). That it is what the extern does is trusted, as for the rules of the source model, and the report of
  each says so. Other rows use no contract of their function. `lean_array_uget`, `lean_array_fget`, `lean_array_get` and
  `lean_thunk_get_own` ([Owned](../CertiLean/Contract/Rows/Inline/Owned.lean)) are proved from their bodies over the
  contract of `lean_inc` (`RefCountRuntimeLayer.Call`), for an index in bounds and a thunk that has its value.
  `lean_sarray_dec_eq`, `lean_string_dec_lt` and `lean_int_dec_nonneg`
  ([ColdTests](../CertiLean/Contract/Rows/Inline/ColdTests.lean)) are proved over the contracts of the tests of the
  runtime library that they call: `lean_sarray_eq_cold`, `lean_string_lt` and `lean_int_big_nonneg`
  ([contracts](../CertiLean/Contract/ColdTests.lean)). The writes `set`, `uset` and `set!` of `ByteArray` and
  `FloatArray` ([ScalarUpdates](../CertiLean/Contract/Rows/Inline/ScalarUpdates.lean)) rest on their bodies alone, for
  an array with one owner. So do `markLinear` and `propagateMark` of `Array`, `ByteArray`, `FloatArray` and `String`
  ([Marks](../CertiLean/Contract/Rows/Inline/Marks.lean)), which set a bit of the header of an object with one owner.
  The contract of `lean_dec_ref_cold` (`RefCountRuntimeLayer.ColdRelease`,
  [RefCount](../CertiLean/Simulation/Concrete/Layers/RefCount.lean)) is transcribed from [the deletion loop of Lean
  4.37](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/object.cpp#L339-L489), with one rule for each kind
  of object that the loop frees by itself: constructors, closures, arrays, thunks, references, big numbers, strings and
  scalar arrays. A rule drops the children in the order of the C, skips the null words of a thunk, and frees the block.
  A string, an array and a scalar array are freed by `mi_free_size` with a size that the C computes from the object:
  `32 + capacity` (`lean.h:1442`), `24 + 8 * capacity` (`lean.h:1042`), and `24 + size * capacity` with the size of a
  scalar in the header (`lean.h:1250-1257`). The rules of these three kinds ask that the capacity word at byte 16 can be
  read and that the block has exactly this size (`SizedBlock`), as every such object that the runtime makes. This is a
  condition on the objects and not a limit of the C code: in this release `mi_free_size` ignores the size and calls
  `mi_free` (`lean.h:596`). A block of another size has no step in the contract. The size of a closure comes from the
  number of its fixed arguments, which its rule reads. That rule does not ask that the block has this size. The other
  kinds are freed without a size.

  The final release of an external object calls the finalizer of its class. The rule covers the plain classes
  (`Runtime.PlainClass`), the files and the four kinds of locks, whose finalizers give back only what the class itself
  allocated: `io_handle_finalizer` calls `fclose` (`io.cpp:103`), and those of the locks call `delete` (`mutex.cpp:16`,
  `45`, `76`, `105`). They read no Lean object and write none, so the rule frees the block and changes nothing else. The
  number of a class is a name that the model chooses, an even one for the plain classes. The release of a file and of
  each kind of lock was [compared with the shipped library](../audit/runtime/README.md), alone and as a field of a
  constructor object, at the counts 1, 2, 3 and 0 and at a thread-shared one: the finalizer runs once, when the last
  reference goes.

  Three kinds have no rule, so no proved run releases them. A task: with a task manager, its release takes the lock of
  the manager, and a task that has not finished is freed later by the thread that runs it. Without one, as for a value
  of `Task.pure` in a program that starts no task manager, `deactivate_task` drops the value and frees the task without
  a lock (`object.cpp:1173-1180`); the contract leaves this case out too. A promise: its release lets the tasks that
  wait for it run. An external object of any other class: its finalizer may release Lean objects, as that of a timer
  does (`uv/timer.cpp:15`).

  The claims for bodies that may free an owned object ask of the caller's heap that these objects have at their blocks
  the words that their release reads (`ReleasedTie`): every closure, every array, thunk and reference whose count is a
  number, and every string, scalar array, file and lock that is not persistent. The last group includes the objects with
  a stuck count, one so large that a release no longer changes it, although the runtime never frees them. For a string,
  an array and a scalar array the words include the capacity and the size computed from it. For a file or a lock, the
  word at byte 8 has to name one of the plain classes, not necessarily the class of this object. The heap may also hold
  tasks, promises, external objects of every class and objects whose count threads share. One kind of run is left out:
  the source model has no step for the last release of a task, of a promise or of an external object of another class
  than the plain ones. A run with one is read as another run, in which another thread makes the last release, when the
  object is a shared task, promise or handle of the event loop ([Other threads](#other-threads)). A claim says nothing
  about the others. A decrement of a thread-shared count is one store in the contract, and the C does it in one atomic
  step (`object.cpp:478`). Other threads change such counts too.

  The contract of `lean_string_hash` (`Contract.StringHash`) states its result as
  `ToClight.stringHash`, MurmurHash64A of the UTF-8 bytes with seed 11, the hash that the ground values of `Name`
  literals store. It holds on every string object, whatever its count, its capacity and its `m_cs_sz`: the C function
  reads the size word and the bytes only (`object.cpp:2599-2603`). Trusted is that the runtime's C++ `hash_str`
  (`hash.cpp:15-59`) computes this model, which no proof covers and which `CertiLeanTest.Program.NameHash` checks
  against the compiled `String.hash` on strings of every byte length from 0 to 17, ASCII and not. The counted route
  uses the contract for the calls of `String.hash`. That function is opaque in Lean, so the source step returns the
  model, and no theorem relates the result to the Lean constant.
- **Cells.** The [cell contracts](../CertiLean/Contract/Ref.lean) assume that `lean_mk_thunk`, `lean_thunk_pure`,
  `lean_st_mk_ref` and `lean_task_pure` allocate a fresh single-threaded object of count one, moving the argument into
  the closure or value field. The unused field of a thunk and the implementation pointer of a finished task are null.
  `lean_st_ref_get` borrows a reference (tag 253) and applies the runtime's reference count increment to the returned
  value. Tagged scalars and persistent or sticky payloads stay unchanged. `lean_st_ref_swap`, `lean_st_ref_take` and
  `lean_st_ref_put` (io.cpp:1552–1609) write the word `m_value` (byte 8) of such a reference and nothing else. `swap`
  stores its argument and returns the old value, `take` returns the value and stores null, and `put` stores its argument
  where a `take` left null and returns `()`. The steps of [`RefOp`](../CertiLean/Source/Claim/RefCall.lean) say exactly
  this, also for a reference with several aliases: `ST.Ref.set` is a `swap` that drops the old value, and
  `ST.Ref.modify` is a `take`, the update and a `put`. A `put` on a reference that has a value, and a `swap` or `take`
  on one without, have no step: the C releases the old value, panics, or returns null, and Lean's own code makes no such
  call. At a reference that threads share the C reads and writes the word by an atomic exchange, waits while it is null,
  and gives a value that it stores thread-shared counts first (`mark_mt`, io.cpp:1525–1606). The step is about the
  moment when the call finds the word as it needs it: the value is there, or for a `put` it is not. What other threads
  do before and after this moment is in [Other threads](#other-threads).
  The ordinary `RefOp` steps exclude both persistent references and references with a frozen count. The
  [persistent steps](../CertiLean/Source/Claim/PersistentRef.lean) add `get` and `swap` on an uncounted reference
  that holds an object value. Both borrow the receiver. A read retains the old value by the usual increment rule.
  An exchange shares the incoming object by `ShareRun`, writes it at byte 8 and transfers the old value to the
  caller. A persistent receiver can thus hold a counted value. An empty slot admits no returning step in this
  model. The additional steps do not cover `take`, `put` or a receiver with a frozen count.
  `lean_void_mk` (`lean.h:3300-3303`) runs `lean_dec` on its argument and returns `lean_box(0)`.
  The three writes and `lean_st_ref_get` were [compared with the shipped library](../audit/runtime/README.md) on
  references of count 1, 2 and 3, where the old and the new value was a boxed number or an object of count 1, 2, 0 or
  thread-shared: the returned value, the stored word, the header of the reference and every count agree. The counted
  route accepts the allocation of a finished task in every body, also beside releases. A translation unit can still
  declare an incompatible extern if every checked body excludes calls to that entire runtime family. The kernel checks
  the excluded names at each full application (`ContractLine.checkValue`).
- **Fresh strings and byte arrays.** [Four contracts](../CertiLean/Contract/FreshBytes.lean)
  assume successful calls in Lean 4.37.0 `object.cpp`. `lean_string_of_usize` formats an
  unsigned decimal word. `lean_string_mk` encodes a finite list of boxed characters as UTF-8
  and drops the list before allocating the string. `lean_string_from_utf8_unchecked` copies
  valid UTF-8 and counts characters. String size and capacity include one trailing zero.
  `lean_string_to_utf8` makes a [scalar array](../CertiLean/Contract/FreshBytes.lean)
  of bytes with size and capacity equal to the byte length. Both conversions drop the
  input after copying. Results start with one reference. Encoding requires an unmarked
  string (`m_other = 0`). Decoding assumes a valid byte array. The read relation checks
  size and UTF-8 bytes, leaving the header and capacity unchecked.
- **Texts of the build.** `lean_system_platform_target`, `lean_version_get_special_desc` (`lean.h:3780–3786`) and
  `lean_get_githash` (platform.cpp:52) make a new string from a text that the build of Lean fixes. Their
  [contracts](../CertiLean/Contract/BuildText.lean) have the texts of the Lean that compiled this library
  (`BuildText.literal`). So they hold only for a runtime of the same build, and a claim about `Lean.githash` says
  nothing about a program that links another one.
  For the two header functions the [body proof](../CertiLean/Contract/Rows/Inline/BuildString.lean)
  derives the read of the C literal from global initialization. The runtime contract is for
  `lean_mk_string` (`object.cpp:2155–2157`). On NUL-free UTF-8 it takes the valid branch
  (`object.cpp:2142–2149`) and copies the bytes and terminator into a fresh Lean string
  (`object.cpp:2118–2124`).
- **String tests.** [Three contracts](../CertiLean/Contract/String/Tests.lean)
  assume one-byte results for `lean_string_is_valid_pos`, `lean_string_compare` and
  `lean_string_dec_lt` on unmarked strings (`m_other = 0`). A tagged position is valid
  at a UTF-8 boundary, including the end. Heap positions return false. Comparisons use
  lexicographic byte order. All three preserve memory.
- **Array allocation.** [`lean_mk_empty_array_with_capacity`](../CertiLean/Contract/Array/Empty.lean)
  calls the array allocator with size zero and the unboxed capacity, so the contract
  requires a tagged capacity and a fitting allocation. [`lean_mk_array`](../CertiLean/Contract/Array/Replicate.lean)
  fills a fresh array with the repeated value. The positive-length pointer case adds
  one reference for each extra copy.
- **Array reads that own the element.** [`lean_array_fget`, `lean_array_uget` and
  `lean_array_get`](../CertiLean/Contract/Array/Get.lean) (`lean.h:1099-1131`) return the element
  at an index below the size as an owned reference: `lean_inc` adds one to the count of a counted object and
  does nothing for an immediate or persistent value. `lean_array_get` takes a default value
  first and does not read it. An index out of bounds, at which `lean_array_get` prints a message,
  is outside the contract.
- **Big-number comparisons.** The [comparison rows](../CertiLean/Simulation/Contract.lean)
  cover `lean_nat_big_eq`, `lean_nat_big_lt`, `lean_nat_big_le`, `lean_int_big_eq`,
  `lean_int_big_lt` and `lean_int_big_le`. The runtime compares the integers represented
  by the operands and returns a Boolean byte without changing either operand.
  `MpzGhost` supplies the mathematical value of a big number. These rows trust the
  GMP comparison and the conversion between tagged words and integers.
- **Natural arithmetic.** [NatArith](../CertiLean/Contract/Nat/Arith.lean) gives the slow paths `lean_nat_big_add`,
  `lean_nat_big_sub`, `lean_nat_big_mul`, `lean_nat_big_div`, `lean_nat_big_mod`, `lean_nat_big_land`,
  `lean_nat_big_lor`, `lean_nat_big_xor` and `lean_nat_big_shiftr`. The runtime performs the corresponding integer or
  bit operation, with subtraction bounded below by zero. `lean_big_usize_to_nat` boxes an oversized word and
  `lean_nat_overflow_mul` multiplies the original operands at full precision. The result is a tagged number when it fits
  and a new big number otherwise, with one exception: at the divisor zero, `lean_nat_big_mod` returns its first argument
  itself, with one more reference (object.cpp:1522–1525, `Effect.remainder`). The contract of the right shift covers an
  exponent below 2^32, and a larger one when the result is zero (`NatArith.Guard`). For some other pairs the C function
  stops the program or returns zero (object.cpp:1613–1634).
  [The source theorem](../CertiLean/EndToEnd/Claim/Header.lean) uses
  `chosenBase` with `MpzGhost.ofExtent` in a standalone Clight program for each header.
  Every pair of naturals has a representation, including two heap objects.
  If the divisor is zero and the numerator is a heap object, the increment of its
  reference count preserves its value. [Signed arithmetic](../CertiLean/EndToEnd/Claim/IntegerHeader.lean)
  and [comparisons](../CertiLean/EndToEnd/Claim/ComparisonHeader.lean) share the
  [input proof](../CertiLean/Contract/Rows/Inline/Numbers.lean), which handles arbitrary
  lists of arguments. The big-number contracts remain trusted.
  [Conversions to words](../CertiLean/EndToEnd/Claim/Conversion.lean),
  [conversions from words](../CertiLean/EndToEnd/Claim/Widen.lean), `Nat.pred` and `Int.decNonneg`
  use the generated runtime with chosen outcomes for just the helper contracts
  listed by each header. A bounded conversion takes the bound from the Lean
  function. [Exact division](../CertiLean/EndToEnd/Claim/ExactQuotient.lean)
  takes its divisibility proof. It and [`Int.natAbs`](../CertiLean/EndToEnd/Claim/UnaryNumber.lean)
  use `chosenBase`. The latter proof follows both reference count changes
  when the input is a heap integer.
- **Reading bytes and doubles.** [The indexed reads](../CertiLean/EndToEnd/Claim/ScalarRead.lean)
  cover `get` and `uget` on byte and float arrays. The index must lie inside the array.
  The array has fewer than 2^63 bytes or fewer than (2^64 − 24) / 8 doubles.
  Every such array has a memory representation. Each read returns the exact byte or
  the [source encoding](../CertiLean/Source/Claim/ScalarPayload.lean) given by `Float.toBits`.
  The separate [raw-word theorem](../packages/Float/CertiLeanFloat/Array.lean) starts from
  the eight stored bytes and preserves all their bits, including signed zeros and NaN payloads.
- **Array and string lengths.** [The size proofs](../CertiLean/EndToEnd/Claim/ObjectLength.lean)
  check the header field access and the return value. The input is a live object whose
  stored count agrees with its contents. Array lengths count elements. The string
  length counts characters, and the UTF-8 size excludes the trailing NUL. A boxed
  count must be below 2^63. An unboxed count must fit the 64-bit target word.
  These accessors make no external calls.
- **Signed arithmetic.** [IntArith](../CertiLean/Contract/IntArith.lean) covers
  `lean_int_big_neg`, `lean_int_big_add`, `lean_int_big_sub`, `lean_int_big_mul`,
  `lean_int_big_div`, `lean_int_big_mod`, `lean_int_big_ediv` and `lean_int_big_emod`.
  The runtime uses signed integer arithmetic, with truncating division and remainder
  for the first pair and Euclidean division and remainder for the second.
  [`lean_big_int_to_nat`](../CertiLean/Contract/Nat/Abs.lean) consumes a nonnegative
  big integer and returns its value as a natural, since only the representation changes.
- **Tagged numbers.** `lean_unbox` removes the low tag bit by shifting the word right.
  [`lean_big_size_t_to_int`](../CertiLean/Contract/IntOfNat.lean) allocates a big integer
  for a natural in the range from 2^31 through 2^63 − 1 because the signed small
  representation ends at 2^31 − 1.
- **UTF-8 positions.** [`lean_string_utf8_get`](../CertiLean/Contract/String/Get.lean)
  decodes a character at its first byte. [`lean_string_utf8_next` and
  `lean_string_utf8_prev`](../CertiLean/Contract/String/Position.lean) follow the UTF-8
  boundaries and return tagged offsets. These read rules include the end and positions
  past it under the stated bounds. [`lean_string_utf8_extract_fast` and
  `lean_string_utf8_extract`](../CertiLean/Contract/String/Extract.lean) copy the bytes
  between two valid positions into a fresh, zero-terminated string. Reversed or equal
  endpoints give an empty string.
- **String writes.** The counted route assumes the contracts of
  [`lean_string_append`](../CertiLean/Contract/String/Append.lean),
  [`lean_string_push`](../CertiLean/Contract/String/Push.lean) and
  [`lean_string_utf8_set`](../CertiLean/Contract/String/Set.lean).
  [StringCopy](../CertiLean/Contract/String/Copy.lean) models copying and releasing an
  unmarked string (Lean 4.37.0 object.cpp 2102–2124, 2206–2252 and 2569–2597, lean.h 1471–1522).
  Sizes include the final zero. Exclusive append grows to the old capacity plus the new size
  when needed. Shared append copies at twice the new size. Push needs four spare bytes.
  Its cold path adds the old size plus five to the old capacity for growth or doubles the old
  size plus five for a shared copy. ASCII replacement keeps capacity. A Unicode replacement
  releases the input and allocates exactly the new size. Non-scalar, out-of-range and
  continuation positions return the input. A copy releases one reference even for persistent
  strings, whose count remains zero. Final frees require the allocation size word to equal
  32 plus capacity (object.cpp 404–405 and 2111). The counted route checks the capacity
  word modulo 2^64 and requires fitting, writable storage for every string that is not persistent.
  These contracts assume sequential access, ordinary unmarked headers and fitting sizes.
  The sequential release rules include the last thread-shared reference, and so does the counted
  caller invariant ReleasedObjects.
- **Counted address conversions.** The counted route uses `CountedIP.entry` (Lean 4.37.0,
  src/runtime/uv/net_addr.cpp). The parsers read the bytes of a borrowed string even with a compacted size
  in the header. The results and rendering rules agree with `Contract.IP`.
- **Foreign calls that only allocate their answer.** [`Contract.foreignEntry`](../CertiLean/Contract/Answer.lean) is the
  contract of the 157 runtime functions in [`Source.Model.foreignCalls`](../CertiLean/Source/Claim/ForeignCalls.lean):
  files and directories, the environment, clocks, process data, locks, the calls of libuv, and nine
  calls on tasks and promises, plus arithmetic and kernel data. The table gives the C source locations
  for Lean 4.37.0. The C names,
  the parameters and the shapes of the results are read from Lean's own `extern` declarations and constructor layouts.
  The contract says: on arguments of the declared types the function takes a reference to each string that its answer
  shares, releases its owned arguments, and returns a value of the declared result type. Such a value is an unboxed
  scalar (`tryLock`), an immediate object (the unit of `lock`, the `none` of `IO.getEnv`), or a tree of new objects, each
  in a new block of its own with one reference. A string in the tree may be one of the arguments instead, as the path in
  an error is, and a handle of the event loop has its reference in an atomic count. The function changes no other block
  that existed before. The changes of the counts are net. No answer has one new object at two places: such sharing is
  not modeled.

  **Arithmetic and kernel data.** `UInt64.mulMod` returns the product reduced at full width, with wraparound
  at modulus zero (lean.h:2376). `Lean.Expr.data` reads the first word after the object fields (lean.h:3724).
  The row generator reads the layout of the compiled constructor, including computed fields. The relation
  checks the tag, number of fields and size of the scalar area at the root. It admits finite trees. The
  remaining kernel operations use the same answer relation in Lean and C. This leaves their results,
  including expression equality and the choice of hash, to the runtime. The metadata constructors can
  panic for large indices (kernel/expr.cpp:96, kernel/level.cpp:42). These rows cover normal returns.

  **Seven calls start a task or make a promise:** `Task.spawn`, `Task.map`, `Task.bind`, `BaseIO.asTask`,
  `BaseIO.mapTask`, `BaseIO.bindTask` and `IO.Promise.new` (object.cpp:1190–1361, io.cpp:1613–1646, lean.h:1617–1636).
  Such a call takes over its closure and the task that it waits for. It gives a thread-shared count to every object of
  one thread that they reach (`lean_mark_mt`, object.cpp:680–742,
  [`Contract.MarkRun`](../CertiLean/Contract/Share.lean)). Then it returns a
  new task without a value. Its count is thread-shared, and the task manager holds a second reference when an action of
  `BaseIO` starts it. `IO.Promise.new` returns a new promise with such a task. The closure stays in the memory of the
  model with the reference that the caller gave away, and no object there holds this reference: the task has it.

  The [task wrappers](../CertiLean/Tactic/Certify/Task/Wrapper.lean) check priority conversion
  (`lean.h:1617–1622`) and the order of arguments to spawn, bind and map (`lean.h:1626,1631,1634`).
  Priorities at or above `UINT_MAX` become `UINT_MAX - 1`. The proof accounts for releasing the
  priority and sharing the closure and any predecessor with the manager. The core contract returns a
  fresh pending task with `keep_alive` set to false. A synchronous continuation requires an unfinished
  predecessor at the handoff.

  The contract does not say what the closure computes or when. The thread that runs it is one of the other threads
  of the program: it can change counts, release the objects of the closure and give the task its value at any time from
  this call on ([Other threads](#other-threads)). A call has no step, so a claim says nothing about a run with it, in
  two cases:

  - without a task manager the closure runs inside the call (object.cpp:1211, 1234, 1296), and `IO.Promise.new` ends the
    process (object.cpp:1332);
  - with `sync := true`, at a task that has its value, the closure runs inside the call too (object.cpp:1234, 1296).

  **Two calls borrow a task.** `IO.cancel` sets a flag in the data that the task manager keeps for a task without a
  value (io.cpp:1652, object.cpp:1095-1100), and nothing in the memory of the model changes. `IO.getTaskState` reads
  these data under the lock of the task manager (io.cpp:1657, object.cpp:1106-1118). It returns 2 when there are none,
  which is so when the task has its value, and otherwise 0 or 1. An answer can depend on whether the task has its value
  (`ForeignParam.task`), and which of 0 and 1 it is remains open.

  **Fifteen calls start work of the event loop:** `next` of a timer and of a signal, `connect`, `send`, `recv?`,
  `waitReadable`, `accept`, `waitAcceptable` and `shutdown` of a TCP socket, `send`, `recv` and `waitReadable` of a UDP
  socket, the two DNS lookups and `Std.Internal.UV.System.random` (uv/*.cpp; the table has the lines). Such a call
  returns an error, or a new promise with an atomic count and a new task (`mk_mt_promise`, uv/util.h:76). Eight calls
  end such work: `stop` and `cancel` of a timer and of a signal, `cancelRecv` of both sockets, and `cancelAccept` and
  `close` of a TCP socket. They return `()`. What the loop holds, a promise or a reference to a handle, belongs to
  another thread, and so do the values of the promises ([Other threads](#other-threads)).

  **`send` takes over an array of byte arrays** (uv/tcp.cpp:136, uv/udp.cpp:125). It releases an empty one. Another one
  it gives to the loop, like an object for a new task: with a thread-shared count at each object that it reaches
  (`mark_mt`, uv/tcp.cpp:156, uv/udp.cpp:148). The loop releases it when the bytes are sent, and the function itself
  does so when sending cannot start; both are changes of another thread. At a buffer of 4 GiB or more, or without memory
  for the request, the function releases the array and gives nothing away. The inputs of an answer say which of the two
  a call does (`ForeignParam.sent`), so a runtime has to give each answer only for its own kind of call.

  **We trust that no function of the table reads or changes a block of the model's memory except its arguments, what
  it allocates itself and what the event loop holds.** This comes from reading the C text of each row. The memory of the
  model has the Lean objects of the program. The functions also use state that is not in it, and the contract says
  nothing about that state:

  - the file system, and the open file behind a handle with its position and its buffer;
  - the environment, the current directory, the title, the priority and the other data of the process and of the
    machine, `errno`, the clocks and the random source;
  - the C++ object behind a lock, a condition variable, a timer, a signal or a socket. One of the event loop can hold
    promises, a buffer, and the socket of a pending accept. The functions read whether there is one, and whether a
    promise has its value;
  - the event loop, which all its handles share (uv/event_loop.h);
  - the count of heartbeats of the thread (alloc.cpp:33–47), which every small allocation raises and which
    `IO.getNumHeartbeats` reads and `IO.setNumHeartbeats` sets;
  - the flag that the initialization is over, for `IO.initializing` (io.cpp:86–92);
  - the task that runs, with its cancel flag, and the task manager, which can be shutting down, for `IO.checkCanceled`
    (io.cpp:1648, object.cpp:1305–1312);
  - the queues and locks of the task manager, and the data that it keeps for a task without a value. The word `m_imp` of
    such a task points to them. The model has this word, which is not null (lean.h:298–320), and not what it points to.

  A [script](../audit/runtime/README.md) lists for each row the variables of the runtime that its C text can reach, and
  compares the C types below.

  **We trust that the C types of the table fit those of the runtime.** The contract has the types with which the C code
  of a module declares a function (`Contract.foreignSpec`). For all 157 rows we compared them with the definitions in
  the sources of Lean 4.37.0. They are the same, except for the sign of one parameter in two rows: the priority of
  `Std.Internal.UV.System.osSetPriority` is `uint64_t` in the contract and `int64_t` in `lean_uv_os_setpriority`
  (uv/system.cpp:334), and the backlog of `Std.Internal.UV.TCP.Socket.listen` is `uint32_t` in the contract and `int32_t`
  in `lean_uv_tcp_listen` (uv/tcp.cpp:364). Lean's compiler passes an `Int32` or an `Int64` as the unsigned number of the
  same width. The calling convention of Linux x86-64 puts both in the same register with the same bits, so the function
  reads the number that Lean means. This is no fact of CompCert's semantics, where the two types of a function differ.

  The contract does not say in which order the function allocates the new objects, at which blocks they are, or what else
  it allocates for itself and frees: `lean_io_metadata` allocates a record before the times in it (io.cpp:1149–1169), and
  `lean_uv_tcp_try_accept` a socket that it may not return (uv/tcp.cpp:504–526). Of a new handle it says the class and
  not the C++ object: as long as one lock is alive, `lean_io_basemutex_new` cannot return another one with the same
  pointer (mutex.cpp:25–27), and nothing that a claim is about reads the pointer. The test
  [ForeignOrder](../tests/CertiLeanTest/Certify/ForeignOrder.lean) has runtimes with such calls that meet the contracts of
  all rows, also one where each new handle has a C++ object that no live object has. The emitted file declares a function
  without C parameters as `T f();`.
  That is no prototype, and CompCert gives its calls a calling convention of their own. The contract of such a
  function has the same one (`Contract.Entry.convention`); the C++ definition takes no argument, so the two
  declarations are compatible (C11 6.7.6.3, paragraph 15).

  [The address cast](../CertiLean/Contract/Rows/Inline/Address.lean) has its own header proof.
  For every represented object the Clight body of `lean_ptr_addr` (`lean.h:3366`) preserves the value
  and the memory. A tagged value stays a word. A heap address stays a block and offset, even after
  the cast to `size_t`. The source step observes that address as a token. It never assigns a numeric
  address to a block. `Address.wordComparison` proves that no unsigned word comparison returns
  a value when either argument is a pointer. `Address.heapEquality` specializes this to the cast
  and the equality in `ptrEq`, even for two copies of the same pointer ([ForeignCalls](../tests/CertiLeanTest/Certify/ForeignCalls.lean),
  `address_uncompared`).

  The answers of the calls are a parameter `gives`
  ([`Source.Model.ForeignAnswers`](../CertiLean/Source/Claim/ForeignCall.lean)): `gives.has` relates a call, what it reads
  and its answer, and `gives.others` has the interleavings with other threads at a call ([Other
  threads](#other-threads)). The source step
  (`Source.Model.ForeignCall.Step`) and the contract both have only the answers of `gives.has`, and every claim about a
  module with such calls holds for every `gives`. The functions of a world share the base runtime. Each has its claim
  over this runtime with a relation of its own, and a world does not ask that these relations are the same one
  (`EndToEnd.World`). `EndToEnd.World.ofFiles`, which makes a world from the certificates of several C files, asks that,
  and that the runtime meets the contracts at this relation. **What a claim covers are the runs in which every such call
  answers with a value of the declared type, as described above.** On a run where a call answers anything else, or does
  not return, the claim is silent. Which answers the system gives is not verified. A claim that names any other relation
  than the one it is quantified over is reported with a premise that says so (`Answers.fixed`), since at a relation
  without answers it would say nothing about these calls, and its scope says that it is about one relation.

  **What a claim asks of the runtime about these calls**: for each answer of `gives.has`, and from every memory where
  the model has a call with these inputs and this answer (`Contract.Called`), the C function has some call that returns
  this answer (`Contract.CanGive`). A runtime needs at least these calls and may have others.
  `Contract.includesOf_foreign_iff` proves that the contracts hold exactly when this is so, and
  `includesOf_routeTableEntries_iff` proves it for all contracts of a claim together, at the calls where no other thread
  acts. Where other threads act, the C function needs some call for each interleaving of `gives.others` that has one of
  these answers ([Other threads](#other-threads)). Both theorems are about a ghost with the frame law
  (`MpzGhost.Framed`): what it reads as the value of a big number changes only with the block of this number, and not
  with the reference count there. The ghost of a claim of the counted route has the law (`MpzGhost.withMalloc_framed`,
  `MpzGhost.Framed.headed`).

  The largest relation with this property is `Contract.ownAnswers`, and every runtime meets the contracts at it
  (`Contract.includesOf_ownAnswers`). It is no list of what the functions return. An answer is in it when no call of the
  model speaks against it, so where the model has no call with an answer, the answer is in it, also one that no function
  ever returns. An answer is left out exactly when the model has a call with it from which the function returns no such
  answer (`Contract.not_ownAnswers_iff`). For example, the C function returns no byte when it is asked for none
  (io.cpp:888). With this fact and a memory from which the model has a call with one byte as its answer, one byte is not
  in the relation. At a ghost that has no room for new numbers there is no such memory, and one byte is in it
  ([ForeignCalls](../tests/CertiLeanTest/Certify/ForeignCalls.lean), `random_not_own` and the examples beside it). To
  read a claim as one about the real runtime, take for `gives.has` the answers that its functions return. **We trust that
  the real runtime can give each of these answers in the sense above**: from every memory with the same inputs, for some
  state outside of the memory. That is the first of the two assumptions on the C text above, applied to the answer. It
  includes a new handle, since its answer is the class alone.

  An answer does not depend on the memory or on earlier calls. State that the runtime keeps outside of the memory of the
  model, such as a file or a lock, only decides which answers can occur. `Std.BaseMutex.tryLock` returns `true` for a free
  lock and `false` for a held one. Both are answers at each call, and a claim does not know that a lock taken before is
  held. In the same way both answers of `IO.checkCanceled` are possible at each call, and a claim does not know whether the
  code runs in a task that was canceled. If a runtime kept the lock in a block of this memory, `true` would not be an
  answer from every memory, and a claim would say nothing about the runs with it. The same goes for a call that writes a
  block from before the call. Of a handle that a call takes, an answer can only depend on the class. That the C++ object
  is alive and of the right kind is no part of the model: whoever reads a claim as one about the real runtime has to
  know it for the handles of the run.

  The rows describe the functions of the Linux x86-64 release. Four of them have narrower answers, from the POSIX part of
  their C text and the error numbers of Linux: `lean_io_getenv` (io.cpp:994–1009: an empty key and a key with NUL or an
  equals sign give none), `lean_get_current_time` (696–710), and `lean_io_metadata` and `lean_io_realpath` (264–395,
  1043–1096, 1149–1187: a path with NUL gives `invalidArgument` with code 22 and keeps the path, and an error number
  selects the constructor of the error). On Windows `lean_io_realpath` can return its argument (1061–1062), which is no
  answer of its row.
  Each function was [compared with the shipped library](../audit/runtime/README.md) on real calls, with arguments or,
  for tasks and promises, captured values of count 1, 2 and 0. The exceptions are `Std.Condvar.wait`, which blocks, TCP
  `bind` and `listen` and UDP `bind`, `connect`, `recv` and `waitReadable`, which open a port, and UDP `setMembership`,
  which joins a group. TCP `accept`, `waitAcceptable`, `recv?`, `waitReadable` and `shutdown` were compared at their
  errors alone. The error numbers are those that the calls of these tests give, not a list of all.
  `ForeignCalls.exists_run` proves for each row that some call and some memory meet all premises together, at a relation
  that has an answer of this row.
- **Promises.** [`Contract.PromiseCall`](../CertiLean/Contract/PromiseCall.lean) has the contracts of
  `IO.Promise.resolve` and `Promise.result?` (`lean_io_promise_resolve` and `lean_io_promise_result_opt`, Lean 4.37.0
  object.cpp:1354–1372). Both are exact: they name the promise, its task and the memory after the call. The first `resolve`
  allocates `some v`, gives thread-shared counts to the objects of one thread that it reaches, writes it into the word
  `m_value` of the task and null into `m_imp` (object.cpp:948–957). A later one allocates the same object and releases
  it. `result?` returns the task with one more reference. What the task manager does under its lock is outside the
  memory of the model. So the contract of `resolve` says that the function has such a call for some state of the task
  manager: one in which no task made with `sync := true` waits for the promise. When one waits, its closure runs inside
  `resolve`, after the task of the promise has its value. The closure reaches only objects that threads share, so what
  it does to them is a list of changes like those of another thread ([Other threads](#other-threads)). We
  trust these contracts because they follow the C text line by line, and a
  [program](../audit/runtime/README.md) compares them with the shipped library.
- **Waiting for a task.** [`Contract.WaitCall`](../CertiLean/Contract/WaitCall.lean) has the contracts of `Task.get`,
  `IO.wait`, `IO.waitAny` and `IO.Option.getOrBlock!`, which takes the value out of the option for `Promise.result!`
  (`lean_task_get_own`, `lean_io_wait`, `lean_io_wait_any` and `lean_option_get_or_block`, Lean 4.37.0 lean.h:1637,
  io.cpp:1661-1670 and 1858, object.cpp:977, 1070 and 1247). They are exact and about the moment when the value is
  there. `Task.get` and `IO.wait` return the word `m_value` of the task with one more reference and then release the
  task. If they had the only reference to it, this release gives up the reference of the task to its value and frees the
  block of the task (`deactivate_task`, object.cpp:1081-1088 and 1173-1180). `IO.waitAny` returns the value of the first
  task of the list that has one, and keeps the list. The last function returns the field of `some v` and releases the
  option. A wait that never ends is no execution of the C program that terminates, so a claim says nothing about it. At
  `none`, which a dropped promise gives, the last function reports a panic and then sleeps for ever or ends the process.
  The program above compares these contracts too, with tasks that have their value and with some that another thread
  finishes during the call.
  The [inline proof of `Task.get`](../CertiLean/Contract/Rows/Inline/TaskBody.lean) checks
  `lean_task_get_own` itself. It uses the contract of `lean_task_get` on a finished task
  (object.cpp:1247–1249), `lean_inc` and the task cases of `lean_dec` (lean.h:748,750).
  [The transfer proof](../CertiLean/Contract/TaskValue.lean) also applies to `IO.wait`. It accounts for the
  result's reference when the task is freed. Neither proof requires the scheduler to finish a task.
- **Panics.** The [contract of `lean_panic_fn_borrowed`](../CertiLean/Contract/Panic.lean) covers a
  process that continues after a panic, with `LEAN_ABORT_ON_PANIC` and exit on panic both disabled. It assumes
  the program has kept the default standard error stream. A replacement set via `IO.setStderr` can run code
  that changes the program's objects. The default gains a reference before the message loses one, even if
  they are the same object. The contract says nothing about the text printed when reporting is enabled.
- **Exported functions.** Lean can declare an `@[extern "s"]` function for callers and an `@[export s]` function
  for its implementation. The [linker](../CertiLean/Tactic/Decide/Linker.lean) requires a unique export among
  the modules it knows, equal types up to annotations and binder names, equal impure types and the same borrowed
  parameters. The extern must have no erased parameter, apart from the two cases below. Given
  [`Source.Implements`](../CertiLean/Simulation/Concrete/Layers/Forward.lean) and extern steps defined by
  their implementations, `Runtime.exec_exportCalls` carries terminating runs to the redirected program.
  The C file defines `s` with that body. We trust that the program links against this implementation.
- **Marking an array.** [`lean_array_mark_linear`](../CertiLean/Contract/Array/Linear.lean)
  (Lean 4.37.0 `lean.h` lines 812–818, 1070–1072 and 1153–1162) requires a valid array
  whose reference count is one. The checked inline body sets bit 7 of `m_other`
  and returns the same pointer. The proof preserves the tag, size and slots.
  It does not justify later mutation of a shared marked array.
- **Array writes with a bounds check.** [`lean_array_set`](../CertiLean/Contract/Array/SetBang.lean)
  (Lean 4.37.0 `lean.h` lines 1183–1190) uses the counted `lean_array_fset` contract.
  The index must be a tagged scalar below the original size, whether the write
  reuses the array or copies it. The contract excludes the panic branch.
- **Array mark propagation.** For [`lean_array_propagate_mark`](../CertiLean/Contract/Array/Mark.lean)
  (Lean 4.37.0 `lean.h` lines 1164–1167), the counted route assumes that the external
  returns the destination with memory unchanged. Both pointers must refer to valid
  array blocks satisfying `ArrayFields`, with `m_other = 0` on each. The pointers may
  alias. The inline Clight proof covers this branch. A marked source is outside the rule.
- **Array wrappers.** The checked C file defines two runtime functions by their calls (`runtimeForwards`).
  We trust that Lean's `src/runtime/object.cpp` implements `lean_array_to_list(a)` as
  `lean_array_to_list_impl(lean_box(0), a)` and `lean_array_mk(l)` as `lean_list_to_array(lean_box(0), l)`.
- **The contracts of the unboxes that read an object.** The box of a `UInt64`, a `USize`, a `Float` or a `Float32` is
  an object with the number at byte 8. The program declares `lean_unbox_uint64`, `lean_unbox_usize`,
  `lean_unbox_float` and `lean_unbox_float32` (`lean.h:3253-3285`) by their prototypes, so their calls are contracts
  (`Contract.ObjectUnbox`, [ScalarUnbox](../CertiLean/Contract/Scalar/Unbox.lean)): the call returns the number
  and leaves the memory unchanged. Trusted is the text of the four bodies, `return lean_ctor_get_<type>(o, 0);`.
  `AllocatingBoxedScalar.getterRuns` proves that this getter call returns the number of the contract. The counted
  route uses these contracts for unboxing heap scalars with the scalar heap relation.
- **The contracts of the writes of arrays, scalar arrays, number functions, IP addresses and floats.** The families
  below are trusted specifications of C code. The first has the contract of the initializers that push on published
  arrays and those of the claims with the calls of the tables beside reference counts; the others are contract rows too.
  The kernel does not relate them to the C code. The lines are those of Lean 4.37's
  [`lean.h`](https://github.com/leanprover/lean4/blob/v4.37.0/src/include/lean/lean.h),
  [`object.cpp`](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/object.cpp) and
  [`net_addr.cpp`](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/uv/net_addr.cpp). certify prints what a
  source step asks of the arguments as the domain of the claim: a run with a call outside it is not covered.
  - *Writes of arrays with any number of references* ([ArrayWrites](../CertiLean/Contract/Array/Writes.lean),
    [ArrayPushCopy](../CertiLean/Contract/Array/PushCopy.lean)): `lean_array_push` (`object.cpp:2862-2878`),
    `lean_array_uset` and `lean_array_fset` (`lean.h:1169-1179`), `lean_array_pop` (`lean.h:1192-1202`),
    `lean_array_fswap` and `lean_array_swap` (`lean.h:1204-1224`). On an array that has other references, and for a push
    also on a full one, each of them first runs `lean_copy_expand_array`
    (`object.cpp:2828-2851`, [ArrayCopy](../CertiLean/Contract/Array/Copy.lean)). Only `lean_array_swap` checks its
    indices: it returns the array as it is, without a copy, when one is out of bounds. Domain: an array that
    `markLinear` has not marked, whose header, size, capacity and elements are in memory, and a copy whose size in bytes
    fits in 64 bits. A call that gives up the last reference of an array shared between threads is not covered. Neither is
    `Array.swapIfInBounds` at an index of 2^63 or more: such a number is a heap object, for which the C code returns the
    array as it is, and the source model has no step there. Reason:
    the C code allocates the copy, moves the elements of an exclusive array and frees it, or copies each element of any
    other array with `lean_inc` and then runs `lean_dec` on the array: this changes its count by one, or leaves the count
    of a persistent array and a count that Lean has stopped. Then the copy is exclusive, and the write is done in place
    as on any such array: a push stores the value in a free slot, `uset` and `fset` run `lean_dec` on the old element
    and store the new one, a pop runs it on the last element, and a swap exchanges two. The capacity of the copy for a
    push is `(capacity + 1) * 2`; only an array with other references whose capacity is at least twice its size plus one
    keeps its capacity. The copy of the other functions keeps it. `CertiLeanTest.Runtime.ArrayPushCopy` pins the
    capacities that the runtime library gives in nine pushes in a row.
  - *Reads of byte and float arrays* ([ScalarArray](../CertiLean/Contract/Scalar/Array.lean),
    [ByteArray](../CertiLean/Contract/Byte/Array.lean)): `lean_byte_array_size`, `lean_byte_array_uget` and `lean_byte_array_fget`
    (`lean.h:1318-1336`), `lean_float_array_size`, `lean_float_array_uget` and `lean_float_array_fget` (`lean.h:1378-1392`),
    `lean_sarray_size` (`lean.h:1258`), which is `ByteArray.usize` and `FloatArray.usize` and has one contract for both,
    `lean_string_validate_utf8` (`object.cpp:2170`), `lean_sarray_dec_eq` (`lean.h:1299-1303`, `object.cpp:2259`) and
    `lean_byte_array_dec_lt` (`lean.h:1366`, `object.cpp:2271`). Domain: an array whose size word and elements are in
    memory as its heap object says; for the size functions a size below 2^63, so that the box is a tagged number, which
    `lean_sarray_size` does not need, since it returns the size word itself; for
    `_uget` and `_fget` an index inside the array, as the proof argument of the Lean functions requires. The direct
    claims for `ByteArray.get!` and `FloatArray.get!` use their transcribed bodies
    ([ScalarGet](../CertiLean/Contract/Rows/Inline/ScalarGet.lean)). The external contract for `lean_byte_array_get`
    (`lean.h:1325-1333`) requires a represented byte array and a tagged index. It returns the byte in bounds or zero
    otherwise and preserves memory and counts. This contract models release builds with `NDEBUG`. The representation
    omits the scalar array tag checked by `lean_to_sarray` with assertions enabled (`lean.h:775`). Reason: each
    function loads the size word at offset 8 or the element at offset 24 plus the index times the element size (1 or 8),
    or compares or scans the bytes, and writes nothing. A float is read as its 64 bits. `lean_sarray_eq_cold`
    (`object.cpp:2259-2262`), which `lean_sarray_dec_eq` calls on two arrays of the same size, compares with `memcmp` as
    many bytes as the size times the element size in the header of the first array. Its contract asks that this element
    size is 1, as it is in every byte array that Lean allocates. For the size functions, `_uget` and `_fget` this is
    proved of the transcribed bodies ([ScalarArrays](../CertiLean/Contract/Rows/Inline/ScalarArrays.lean)), so that only
    the transcription is trusted.
  - *Empty byte arrays* ([ByteCopy](../CertiLean/Contract/Byte/Copy.lean)). For a tagged capacity `c`,
    `lean_mk_empty_byte_array` (`lean.h:1313-1316`) calls `lean_alloc_sarray` (`lean.h:1241-1248`). Successful
    allocation gives a fresh block of `24 + c` bytes, count 1, tag 248, width 1, `m_cs_sz` zero, size zero and capacity
    `c`. The payload is uninitialized. Heap capacities and allocation failure are outside the contract.
    `lean_mk_empty_float_array` (`lean.h:1373-1376`, [Empty](../CertiLean/Contract/Scalar/Empty.lean)) has the same
    contract with width 8 and a block of `24 + 8 * c` bytes.
  - *Hash and comparison of bytes*: `lean_byte_array_hash` (`object.cpp:2762-2764`,
    [ByteArray](../CertiLean/Contract/Byte/Array.lean)) returns the hash of `lean_string_hash` on all bytes of the
    array, zeros included. `lean_byteslice_beq` (`byteslice.cpp:15`, [Slice](../CertiLean/Contract/Byte/Slice.lean))
    returns whether two slices have the same bytes. Both borrow their arguments and write nothing.
  - *Appending a double.* The contract of `lean_float_array_push` (`object.cpp:2792-2799`,
    [Push](../CertiLean/Contract/Scalar/Push.lean)) uses the capacity check and copy in
    `object.cpp:2672-2705` and the exclusivity check in `lean.h:1282-1285`. It covers unmarked
    arrays. A copy allocates a new block, copies the live bytes and decrements the old owner
    before storing the double and increasing the size. The C++ implementation is trusted to
    follow these operations. Lean proves the result of every such call and
    [sequence of calls](../CertiLean/Contract/Scalar/FloatPush.lean), including the exact
    bits of NaNs and signed zeros. These claims begin with the unboxed arguments. A caller
    that traverses a list must also justify the reads and releases of its list cells.
  - *Writes of byte arrays* ([ByteArrayGrow](../CertiLean/Contract/Byte/ArrayGrow.lean),
    [ByteArrayCopySlice](../CertiLean/Contract/Byte/ArrayCopySlice.lean)): `lean_byte_array_push`
    (`object.cpp:2733-2740`) and `lean_byte_array_copy_slice` (`object.cpp:2742-2760`), with
    `lean_sarray_ensure_capacity` and `lean_copy_sarray` (`object.cpp:2672-2705`). Domain: a destination that
    `markLinear` has not marked; offsets and a length that are tagged numbers; a new buffer whose size in bytes, header
    included, fits in 64 bits. An active slice that aliases the destination requires the borrowed source
    to survive the release of one reference because the copy reads it afterwards. A source offset strictly
    past the end skips the edit. The auxiliary write proof uses `ByteWrite.Tied`, whose layout condition
    concerns unmarked byte buffers. The counted route derives it from the entry conditions above,
    including `ByteSpace` and `ByteOwner`. With one reference and enough capacity the C code
    writes in place. With enough room a shared buffer is copied at
    its current capacity. Growth allocates twice the required size or exactly that size when `exact` is set.
    Copying releases one reference of the old buffer.
    The contract has these cases and no other. Trusted too is
    that the allocation succeeds: Lean's runtime stops the program when memory runs out.
  - *Target word size* ([Platform](../CertiLean/Contract/Platform.lean)).
    We trust that [`lean_system_platform_nbits`](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/platform.cpp#L12-L17)
    takes boxed unit, returns boxed 64 on LP64, and leaves memory unchanged.
    The operational proof fixes the target pointer width. Lean's opaque
    `System.Platform.getNumBits` remains platform dependent.
  - *Platform flags* ([Platform](../CertiLean/Contract/Platform.lean)).
    We trust that the [four platform queries](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/platform.cpp#L19-L48)
    take boxed unit and leave memory unchanged. The runtime and the corresponding opaque
    Lean queries must agree on the target. The proof covers both byte results for each flag.
  - *Numbers* ([Number](../CertiLean/Contract/Number.lean),
    [NatCall](../CertiLean/Contract/Nat/Call.lean)): `lean_nat_trailing_zeros` and `lean_int_trailing_zeros`
    (`object.cpp:1736-1745`), whose count must be below 2^64, the range of the `size_t` that they return through;
    `lean_int_neg_succ_of_nat` (`lean.h:1997-2002`), which releases its argument. With a digit table,
    `Int.negSucc n` allocates a temporary for `n + 1` from `n = 2^31 - 1` onwards. At that boundary the result
    is tagged. For `n ≥ 2^31` the result occupies the second new block. The remaining calls are
    `lean_uint8_of_big_nat` to
    `lean_usize_of_big_nat` (`object.cpp:1937-1955`) and `lean_int8_of_big_int` to `lean_isize_of_big_int`
    (`object.cpp:1960-1983`, [BigWord](../CertiLean/Contract/Big/Word.lean)), called by the conversions of
    `lean.h` from a number to a word of 8, 16, 32 or 64 bits, which return the low bits of a big number and write
    nothing (at `UInt64.ofNatLT` and `USize.ofNatLT` only on a number below 2^64, so that the remainder modulo 2^64 is
    the number; the conversions with a bound to a shorter word never call their helper: a number in range is tagged);
    `lean_big_uint64_to_nat` (`object.cpp:1433-1439`), called by `lean_uint64_to_nat` (`lean.h:1717-1722`) on a word of
    at least 2^63; `lean_int_big_nonneg` (`object.cpp:1930-1932`), called by `lean_int_dec_nonneg` (`lean.h:2228-2233`)
    on a big integer, which returns whether it is at least 0 and writes nothing; `lean_big_int64_to_int`
    (`object.cpp:1781-1787`), called by `lean_int64_to_int_sint` and `lean_isize_to_int` (`lean.h:2945-2948` and
    `3087-3090`; the shorter conversions `lean_int8_to_int` to `lean_int32_to_int` never reach it);
    `lean_nat_big_div_exact` (`object.cpp:1500`) and `lean_int_big_div_exact`
    (`object.cpp:1834`), called by `lean_nat_div_exact` (`lean.h:1781-1792`) and `lean_int_div_exact`
    (`lean.h:2052-2074`), only where the divisor divides the dividend, as the proof argument requires; and
    `lean_nat_shiftl` (`lean.h:1891-1908`), `lean_nat_pow` (`object.cpp:1636-1652`), `lean_nat_powmod`
    (`object.cpp:1654-1666`), `lean_nat_gcd` (`object.cpp:1668-1680`), `lean_nat_log2` (`object.cpp:1708-1720`) and
    `lean_nat_pred` (`lean.h:3792-3794`, which subtracts one with `lean_nat_sub`; its body is proved to return this
    number over the contracts of the big number functions,
    [NumberCalls](../CertiLean/Contract/Rows/Inline/NumberCalls.lean)), the
    shift and the power with an exponent below 2^32 or a base for which the C code does not use it, and `lean_nat_powmod`
    with a positive modulus and an exponent below 2^32. Reason: each function computes the number of its Lean
    definition in machine words or in GMP, and returns it as a tagged number when it is small and as a new big number
    otherwise; above these limits the shift and the power stop the program.
    The claim about `Nat.log2` is about abstract numbers: its contract has no bound on the argument, and it gives
    a tagged number for a small logarithm and a big number for one of 2^63 or more. The C function always boxes its
    result as a tagged number. The two differ only at a number of at least 2^(2^63), which no memory holds, so no
    call of the program reaches the difference; the contract does not say so.
  - *IP addresses* ([IP](../CertiLean/Contract/IP.lean)): `lean_uv_pton_v4`, `lean_uv_ntop_v4`,
    `lean_uv_pton_v6` and `lean_uv_ntop_v6` (`net_addr.cpp:165-210`). Domain: a string, or an array of four octets or
    eight segments, in memory as its heap object says; the printed text must fit in 64 bits. Proved about the model: the
    order of the octets and segments, the layout of the `Option` and of the array, and that a string with a NUL byte,
    or for IPv6 with a `%`, gives `none` without a call of the parser. The parser and the printer themselves are
    opaque: `Std.Net.IPv4Addr.ofString`, `Std.Net.IPv4Addr.toString` and the two of `Std.Net.IPv6Addr` are opaque
    constants in Lean, whose only code is this C code, and the contract gives the result of the C function as their
    value. That libuv's `uv_inet_pton` and `uv_inet_ntop` agree with them is trusted, and so is that they are functions
    of their argument. No theorem says which texts they accept or print, and none relates the parser to the printer.
    In a build of Lean without libuv (Emscripten) these functions stop the program, and the contract does not hold.
  - *Exported functions on floats* ([ScalarExport](../CertiLean/Contract/Scalar/Export.lean)):
    `lean_float_to_bits`, `lean_float_of_bits`, `lean_float_isnan`, `lean_float_isfinite`, `lean_float_isinf`
    (`object.cpp:2007-2035`) and `lean_float32_to_bits`, `lean_float32_of_bits`,
    `lean_float32_isnan`, `lean_float32_isfinite`, `lean_float32_isinf` (`object.cpp:2059-2087`). Domain: every bit pattern. The
    result is the Lean definition on the float that `Float.ofBits` reads from the bits, and memory is unchanged. Proved,
    not trusted: this is what the C++ text returns on the bits (`Call.text`). Trusted: that the compiled functions
    return what their text says. For a NaN, `lean_float_of_bits` returns `std::numeric_limits<double>::quiet_NaN()`,
    whose bits the C++ standard leaves to the implementation. The contract says `0x7ff8000000000000` (`0x7fc00000` for
    `float`). These are the constants in the machine code of `libleanrt.a` of Lean 4.37.0 on x86-64.
- **The hash functions.** It is trusted that the compiled `mixHash` and `mixHash32`, which are opaque in Lean, are the
  functions `lean_uint64_mix_hash` and `lean_uint32_mix_hash` of `lean.h` (lines 2415 and 2425). What these functions
  return is proved, not trusted ([MixHash](../CertiLean/Contract/MixHash.lean)): in every program and every
  runtime, their transcribed bodies compute `ToClight.mixHash64` and `ToClight.mixHash32` on every pair of words, and
  the contract admits exactly these results. It is trusted that a call is one step that leaves the memory unchanged: a
  run of the body keeps every block of the caller but allocates and frees its own locals. No theorem relates an opaque
  constant to these results, so a function that calls `mixHash` or `mixHash32` has a claim about its compiled code only,
  not about its Lean definition.
- **The certify tool.** The kernel checks every certificate, and certify replays in the kernel every declaration of the
  module that a certificate depends on (`replayClosure`). Computed outside the kernel and trusted: the impure LCNF of
  certify's own run of Lean's compiler (`compileControlled`), the argument types and type tables of the claims under
  the assumption on the arguments (from that declaration, its source types and the compiler's layouts), the bridge
  check, the list of reported functions, the comparison of the module's declarations with those of the same names in
  the environment that checks the certificates (`originDisagreement`; it also decides whether an `@[extern]` function
  of the module is the one that a header row is about), the statement comparison of the verdict, and the report's
  trusted-base lines, premise lines and proof labels.
  A function `f` with `@[implemented_by g]` and no `@[extern]` is reported with
  the compiler IR → C claims of `g` (the end of the chain) and without a Lean source → C proof (`replaceImplemented`). This trusts that the
  C that runs for `f` is `g`'s. In Lean 4.37 it is: the compiler emits no code for `f`
  (`Lean.Compiler.LCNF.shouldGenerateCode`) and replaces each call of `f` by a call of `g` on the same arguments
  (`Lean.Compiler.LCNF.Simp.applyImplementedBy?`). No theorem relates `g` to the definition of `f`.
- **The C file of a whole module.** `certilean_in_module` proves containment in the C file that `certilean_module M`
  builds from the source of `M`. Computed outside the kernel and trusted for the step from there to the C file of the
  build of `M`: the elaboration of the source with the options of Lean's command line (`Imported.elaborate`), the C
  text that Lean's emitter writes for it (`emitC`), and the comparisons of `recordModule`. The recording has to have
  this C text. The build of `M` has to have the same compiled declarations and no other ones, also among those that `M`
  does not export, with the same kernel declarations, the same compiled code and the same answers to the emitter as far as
  the compiled files of `M` store them. The C file of the build has to have the same text. This last comparison finds the
  C file of every build directory with Lake's layout (`builtFile?`), and `certilean_module M with_c "FILE"` names it for
  another layout. It covers what the compiled files do not store: the order of the definitions, which closed terms are
  static objects, what the stored code of the compiler leaves out, and the C of `main` and of the function that initializes
  the module. Without a C file none of this is compared, and the command and the docstring of `M.module.input` say so. The
  toolchain comes without the C files of `Init`, `Std` and `Lean`, so this is the case for their modules. The test
  [`WholeModuleBuild`](../tests/CertiLeanTest/Certify/WholeModuleBuild.lean) has a source with two functions in another
  order: it passes without the C file of the build and fails with it.
- **Untrusted modules.** The code of the module being certified runs in certify's process while it elaborates. certify
  imports the environment that checks the certificates before that code runs, so replacing .olean files does not
  change it. The module's code can still stop certify or print lines that look like report lines, and it is assumed to
  leave the memory of the process, certify's code included, as it is. The plain report states this on its second line
  (`threatModelLine`).
- **After Clight, for the assembly package.** CompCert4Lean at commit 0aeaf3278af8 with the changes of
  `packages/Asm/PORTING.md`: its Clight semantics and its x86-64 assembly semantics, taken as what the programs mean.
  Lean's kernel checks its proofs, with the three axioms. The compile equation is a premise of the theorems, as in
  CompCert's own. The printing of the assembly, the assembler and the linker are not verified.
- **One run, for `certified_decide +native`.** Each run with the answer `true` adds one axiom beyond the three, a
  declaration with a new name, `<root>.native.observed : Native.Exits image tp 1`, and the proof uses this one and no
  other: the x86-64 program `tp` terminates in CompCert4Lean's semantics with a result whose low byte is `1`, because
  the executable with SHA-256 `image` exited with status `41`. The digest is a name for the file and has no part in what
  the axiom says. The printed code that follows `tp` turns a result `0` into the status `40` and `1` into `41`
  (`Native.statusMask`). It is trusted that the executable runs `tp` as the semantics does. Between `tp` and the bytes
  that run sit the printer `Native.text` (`packages/Asm/CertiLeanAsm/Native/Print.lean`, which expands `Pallocframe`,
  `Pfreeframe`, `Pjmptbl` and `Pjcc2` as CompCert's `Asmexpand` does and prints a trap, `ud2`, for every instruction at
  which the semantics is stuck and for every external function), Lean's compiler for the printer and for the value of
  `tp` that it prints, GNU `as` and `ld -static`, the Linux loader and system call `exit`, and the processor. `as`, `ld`
  and `sha256sum` are the programs that `PATH` finds. After the run sits the observer, `Native.observe` and `Native.run`
  as compiled Lean code in the tactic's process: it starts the executable, collects its exit status (Lean's
  `External.runInterruptible`, its runtime and the system call `wait`) and compares the status with the expected value
  `41` before it adds the axiom. `observe` is the only function that adds the axiom, and it runs the executable itself.
  The chain does not check the bytes: the executable is not disassembled against the text. A trap, a signal, a failed
  start and the statuses `0` and `1` are no answer, so they add no axiom. Neither does a run that writes output, that
  takes longer than `certified.timeout` (600 s), or after which the executable has another SHA-256 than before.
- **The optional packages.** The library and certify use none of these.
  - [MetaAsm](../packages/MetaAsm/README.md) goes on to the assembly of another Lean port of CompCert. Its theorem takes a proof
    that a C program of that port behaves as the call of the certificate, and the package has no such proof for any
    function.
  - [Float](../packages/Float/README.md) relates the operations on floats to those of FloatLib. Its hardware part is about a
    model of the scalar SSE instructions with the default settings: rounding to nearest even, masked exceptions, gradual
    underflow and no flushing of inputs. That a processor does what the model says is trusted there.
