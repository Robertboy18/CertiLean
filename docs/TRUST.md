# What is proved and what is trusted

The theorems of this repository hold for stated programs and under stated premises, and they rest on a few things that
no proof checks. Versions: Lean 4.37.0 (`lean-toolchain`), CompCert 3.18 (tag v3.18) for the transcribed Clight
semantics, and CompCert4Lean at commit 0aeaf3278af8, a Lean port of
CompCert 3.17, for the assembly package.

## The pipeline

```text
Lean definition
  -> impure LCNF                 Lean's compiler (not verified here)
  -> C text                      EmitC.Direct, which the kernel can evaluate, compared at build time
                                 with the text of Lean's own emitCForDecls
  -> Clight program              ToClight, with the parts of lean.h it needs (Runtime/Header)
  -> Clight execution            CompCert/V318 (Concrete.clightModel)
  -> CompCert assembly           in Lean (Asm/), with CompCert's compile equation as a premise
```

Both **compiler IR → C** and **Lean source → C** end at the Clight function in
`Concrete.clightModel`. The first starts from `Exec`, our semantics of the stored impure LCNF body.
The second compares the Clight result directly with the Lean definition.

**Lean source → assembly** requires additional evidence. The [assembly package](../Asm/README.md) has two routes to the x86-64 assembly model.
`CertiLean.computes` needs a closed Clight `Returns` proof for every encoded input, available for compatible
Lean source → C claims. `CertiLean.headline` uses the entry check's run of a `main` at fixed arguments
(`EndToEnd.EntryCheck.check_sound`). Both use Clight agreement (H1, `ClightAgrees`) for closed runs of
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
  is matched by Clight steps of the lowered function, ending in a related state. It does not mention the Lean
  definition `f`, and it is vacuous on inputs where the body has no execution.
- `f.certified.computes`, on the call route instead of `refines`: from every memory, some finite run of the call on the
  words of the arguments returns the word of `f a`, in a memory that keeps every existing block
  (`Runtime.Header.Inline.Computes`). It is an existential statement, says nothing about the other runs, and is not
  counted as compiler IR → C refinement.
- `f.certified.returns`, when every way through the body returns a scalar: from every memory and continuation of every
  runtime interface, some run of the call returns the scalar that the body computes (`EndToEnd.Returns`, also an
  existential statement).
- `f.certified.total`, Lean source → C, `Source.Claim.TotalCorrect`: every run from a represented input terminates, and its
  result represents `f a`. Total correctness implies partial correctness (`TotalCorrect.partialCorrect`). certify states it for
  functions whose parameters and result are scalars (`Bool`, `UInt8` to `USize`, `Char`, enumerations and one-field
  structures of these), for small `Nat` results (the scope `tagged Nat < 2^63`), and for a few other shapes, such as
  `lean_box(0)` of a type with one value or a constructor that the module route reads from the final memory.

`certify` does not emit a standalone proof of partial correctness against a specification (`Source.Claim.PartialCorrect`).

Each theorem holds in a runtime scope, which the report names (the JSON fields `level1Scope` and, for
`f.certified.total`, `level3Scope`). `Concrete.clightModel` fixes every C operation and leaves only the external calls to
a `Concrete.Runtime.Interface`. The widest scope is every runtime interface, so the theorem holds whatever the external
functions do. Narrower scopes are the runtime `IsScalarRuntimeLayer.extend base` for every `base`, the runtimes
`GeneratedRuntime base`, the one runtime `EndToEnd.dispatcher` of the program, the program's initial memory only, or the
contracts assumed of the big-number functions.

## Closed decision procedures

`certified_decide` first looks for a proof in Lean: the kernel's own decision, as in `decide +kernel`,
then symbolic evaluation, then rewriting by proved equations. A goal about the size or the members of
a list or an array, with `all` or `any`, or with a comparison `a == a` starts with rewriting. The
kernel checks such a proof and the tactic checks its axioms, so this adds no trusted item. It says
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

A closure application releases the closure before the call, as Lean 4.37's `lean_apply_1` to `lean_apply_16`
(`src/runtime/apply.cpp`) do. An exclusive closure block is freed, then its function runs on the captured values and
the arguments. A shared one has its captured values incremented and its count decremented, then its function runs.
The source rules (`CertiLean/Runtime/ClosureApplication.lean` and `ClosureApplication/Shared.lean`) and the C rules
(`ClosureApplicationRuntimeLayer.Call`) take these steps in this order. We compared it with the text of `apply.cpp` at
v4.37.0, which is no proof about that file. The claims cover shared closures of every live count except one, named by
`SharedClosureKept` (`sharedClosureKept_iff`): a thread-shared closure with a single reference left (count word -1).
There the C release frees the closure and releases its captured values before the call (`release_lastThreadShared`),
and no claim speaks about such an application. The rules step only an application that passes all the remaining
arguments of a closure object of total arity at most 16.
The C rule for an exclusive closure (`ApplyExclusiveCall`) reads its count, function, arity and captured values, not
its tag, so by itself it also admits a block of another kind with these words, which the C would free otherwise. In a
claim the applied value is a closure object of a well-formed heap, related to its block, so no claim uses such a step.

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

The optional `certified_decide +native` ([`CertiLeanAsm.Native`](../Asm/CertiLeanAsm/Native.lean), in the
assembly package) goes on from the decision function `g` of the run route and its Lean source → C claim.
`computes_witness` compiles the C entry that calls `g` on the literals of `p` with CompCert4Lean's
verified compiler: the kernel checks the compile equation `transf_clight_program … = .OK tp` and the
theorem `computes`, that at every external-call model the only behavior of the x86-64 program `tp`
is to terminate with the word of `decide p`. The tactic prints `tp` as GNU assembler text, assembles
and links it, and runs the executable once. The printed program exits with status `40` for the result
`0` and `41` for `1`, since a run that fails often ends with `1`. At status `41` the axiom
`<root>.native.observed : Native.Exits image tp 1` records the run: `tp` terminates with a result
whose low byte is `1`. `image` is the SHA-256 of the executable, and the docstring of the axiom
gives the SHA-256 of the text. [`Native.of_exits`](../Asm/CertiLeanAsm/Native.lean), proved for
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
Left out are variables of types that have values, the arguments of the function in a claim on its result (a proof that the
function takes is one, when its proposition is about other arguments that the claim leaves free), and hypotheses that only
say what a variable ranges over, as "the code map gives each function the pointer of its symbol" or "these two
local names of the C function are different". Each such
hypothesis is compared with the exact statement that certify makes
([Binders.lean](../CertiLeanCertify/Claim/Binders.lean)), and a test has a case that meets it. For the values of the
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
  persistent can be written (`RefsWritable`); for a read of a scalar or `size_t` field, these fields of every
  constructor object are at its block (`ScalarHeapReady`). At the memories of `f.certified.refines_reached` all of them
  are proved but the last one, which stays a premise there (`ScalarsFilled`) for a body with scalar reads:
  `lean_alloc_ctor` leaves a scalar area of 8 bytes or more undefined, and a memory of the program may have one that no
  setter has filled yet.
  Such a body has a second claim without this premise, `f.certified.refines_reached_complete`. That claim is from the
  memories where each constructor object is placed together with all its scalar fields, set by the setters of `lean.h`
  to any values ([`CompleteFrom`](../CertiLean/EndToEnd/Closing/CompleteReached.lean)). It says nothing about a call
  between an allocation and the setters after it.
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
  only when its memories can hold what the function takes, on every route. Otherwise it puts `f.certified.refines`, the
  claim at any memory, first, with the premises of that claim. `listedClaims` then has the others, each with its
  `scope`: the reached claim, and the claim from the start of the program in the role `start`. When the only claim is
  from the start of the program, its premise says that. certify looks for arrays and the like in the type of each
  argument and in the fields of its constructors, at any depth, and for other objects in the signature of the C
  function. When it cannot tell, it takes the argument for such an object: at an opaque type, at a type that depends on
  a value and does not reduce, after 256 types, and when a limit stops the search.
  A claim at these memories can cover some calls of a function and not others. The report states what it leaves out as a
  domain, and its field `argumentDomains` has the name of each one:
  - `reachedNumbers`, for a function that takes a `Nat` or an `Int`. The memories hold no big number of a caller, so the
    claim is for the numbers that `lean.h` keeps in a boxed scalar.
  - `reachedValues`, for a function that takes a value whose type does not say what it holds: a value of a type
    variable, a function value, or a value of a type that is a field of another value or of an index. A list at a type
    variable can be a list of arrays, a closure can have captured a string, and with `structure Box where carrier :
    Type` a value of a family `Boxed ⟨Task Unit⟩` can have a task in a field of the type `box.carrier`. The claim
    covers the calls where such a value holds no array, string, thunk, task, mutable reference or big number.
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
  caller where the arguments, the closed terms of the function and the closed terms of all functions of the world reach
  only closures of functions of the world, at any depth of fields and captured values. The report has this condition on
  the callers as a domain of the claim. Every call keeps it
  ([`World.closures_kept`](../CertiLean/EndToEnd/Closing/Closure/WorldReached.lean)): a caller that starts without closures
  and gets closures only from functions of the world always meets it. The other claims stay in the report with their
  hypothesis. [`certilean_everywhere f`](../CertiLean/Tactic/Certify/Route/Everywhere.lean) adds the same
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
  - Other functions of the program may release objects. Beside releases there is no rule for `lean_task_pure`
    (`RouteConfig.dropless`). So a module that releases nothing and whose C file declares this function has no claim over
    all worlds.
  - When both fields are empty the certificate asks for no other function. This does not say that a program, a world and a
    caller for the claim exist.
  - When the certificate certifies every function that the module partially applies, there is a second claim,
    [`RefinesOverEveryWorld`](../CertiLean/EndToEnd/Closing/Closure/EveryWorld.lean). It is proved for the terminating runs of
    callers whose arguments and closed terms, and those of the functions of the world, reach only closures of one closed
    world of certified functions, or of the functions that the module itself partially applies and certifies. The world can
    lack these functions, and it can have no function at all. The proof adds them to the world, which stays closed
    (`World.Closed.union`). All other premises and domains are those of the first claim. The test
    [`EveryWorld`](../tests/CertiLeanTest/Certify/EveryWorld.lean) has runs in C over a world that lacks the function of
    which the caller and the certified function build closures, and over the world without functions. In the test
    [`StoredClosure`](../tests/CertiLeanTest/Certify/StoredClosure.lean) a closed term is itself a closure, a static object
    of the C file: the condition holds for it, and a callback applies it in a run in C from the initial memory.
  - Both claims ask for more than a certificate of every callback. The condition is on every closure that these values
    reach, also on one that the run never applies, and the functions together have to be a closed world. In the test
    [`WorldsBeside`](../tests/CertiLeanTest/Certify/WorldsBeside.lean) the function `withUnknown` may be called by a
    closure, but every closed world with it has `callsUnknown`, which has no certificate. Certified is the function that a
    closure calls: the boxed version, for a function that has one.
  - The report has `callbacks: certified` for the second claim, with the theorem, its callers and its scope, and else the
    reason: the functions that the module partially applies and that its certificate does not certify. The field
    `closedTerms` says what this claim has about the closed terms of the function, and `closedTermsText` says it in words.
    Neither says anything about the closed terms of the functions of the world, which are in the domain of the claim.
    - `none`: the module of this certificate reads no closed terms, so there is no condition on those of the function
      (`RouteFunction.not_stored`).
    - `computed`: the theorem is
      [`RefinesOverEveryCaller`](../CertiLean/EndToEnd/Closing/Closure/ClosedTerms.lean). In place of the condition on the
      closures of these closed terms it has a premise on what they contain (`ClosedTerms.Computed`). The static objects
      start as the C file lays them out. The initializer of each other closed term has an execution in the source model,
      after those of the closed terms that it reads, and returns its value. The premise compares the contents of the
      closed terms at the recorded states: each execution starts with those left by the start or by the execution before
      it, and the heap of the caller has the last ones. Counts and all other objects may differ. The premise says nothing
      about the steps between these states or about runs of callbacks. From this the proof derives that every closure
      which they reach, at any depth, is one of a function that the certificate certifies
      (`ClosedTerms.Computed.closuresOf`). The certificate has to have these functions. When it does not, certify makes a
      second one that has them. Then all claims in the field `worlds` come from the second one, and `needs` and `stored`
      are about it. The name of `claim` shows this: it has `certified.worlds` in place of `certified`. The premise holds in
      the initial heap of the program when no closed term needs an initializer (`ClosedTerms.computed_start`), and after
      the initializers ran one after another (`ClosedTerms.Computed.of_initializersRun`). There is no proof yet that every
      call in the program keeps the contents, so the premise stays in the report.
    - `domain`: the condition stays, `closedTermsText` has the reason, and `stored` says from which functions other
      closures could come. One reason is a closure of a function that cannot be certified. Another is an initializer that
      applies a closure: the source model in which the premise has the initializers run has no such step, so when an
      initializer takes it no caller meets the premise.

    The test [`ClosedTerms`](../tests/CertiLeanTest/Certify/ClosedTerms.lean) has functions with `computed`, one of them by
    a second certificate, and one for each of the two reasons of `domain`. The test `WorldsBeside` has functions with
    `none`. In the test `StoredClosure` the claim with the premise gives the same run in C as the one with the condition,
    and the premise is proved from the C file.
  - One map of code pointers serves the function and all functions of the world, and the closed terms of all of them are
    stored in the memory of the caller. The claim keeps the hypotheses in front of the certificate, as the one on the types
    of the values of its closed terms. certify reads them off the statement of the claim, so the report names each of them.
  - The claim is silent on a run that applies a closure to fewer or to more arguments than it still needs, one of more
    than 16 arguments in all, or one shared between threads with a single reference left. A callback of two arguments
    that gets only the first is an example. The report has this as a domain of the claim.
  - A callback runs in the source model of its own certificate. So the domains of that certificate apply to its runs too,
    as the bound on tags of the item on default arms below, also when the certificate of the function has no such bound.
    The report always has this as a domain of the claim, because the claim is about every world.

  A last pass takes some modules that this route rejects. It
  lists the runs of the functions that the module partially applies and that this pass cannot certify as
  `BuiltClosuresRun`. The older closure routes state the hypothesis for every closure (`CalleesRun`), and there it is in
  `closuresRun` only, not in `premises`. A claim whose runtime holds the big numbers of the entry memory states it in the
  runtime of every entry world and entry heap, and then `conditions` in that field says so. These two and the hypothesis of the last pass ask for the runs in the runtime
  without the rules of `lean_apply_n`, where a C function that applies a closure has no run, so they cover only calls that
  apply no closure themselves. For a function that has a claim of an older route, the claim over all worlds comes from a
  second certificate by the counted route, and `certilean_world f` in place of `certilean f` asks for that route alone.
- **Default arms on objects.** The C code of a `cases` reads the tag of an object with `lean_obj_tag`, whose result has 32
  bits, and a boxed scalar can hold a payload of 63 bits. At a payload of 2^32 or more the C code can take the arm of a
  constructor where the source takes the default arm. The test
  [`CountedDefaults`](../tests/CertiLeanTest/Certify/CountedDefaults.lean) shows both at `2 ^ 32 + 1` (`source_default`,
  `target_dark`). So the counted route claims a function with such an arm for a source model with a bound (the switch
  [`Primitives.smallTags`](../CertiLean/Runtime/Model.lean), `true` in the claim): a `cases` with a default arm is taken only
  on tags below 2^32; no inductive type has more constructors. The claim loses no value of a Lean type, because the tag
  of a value is the index of its constructor, and each constructor is a declaration of its own in the environment. This
  last step is an argument about Lean, not a theorem. The bound holds for every `cases` on an object of the function and
  of the functions in the same claim. certify lists it in the report's field `domains`, not in `premises`, with the fixed
  first words `cases default arm`, and its summary counts these functions in a line of its own. A function without such an
  arm keeps the model without the bound.
- **Literals.** Some results take `literalRefinement` (every literal step of the source primitives is a step of the
  concrete literal relation), which `Runtime.withConcreteLiteral_refines` shows satisfiable, and
  `Runtime.Lean64ImmediateNatContract` (`Lean.maxSmallNat + 1 = 2 ^ 63`), which the kernel cannot derive from the
  opaque `lean_max_small_nat`.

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
claim names, through any depth (the JSON field `assumptions`, the report line `assumption:`), and the census counts
those functions apart, in the assumed class. Each assumption covers a whole class of constructs, so proving it
removes it from every claim at once. Fixpoint equations of `partial` definitions, the purity of pointer equality and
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
region (an `.olean` file). Marked objects can't be covered: `markLinear` sets a bit in the header, and when the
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
  [front-end proofs](../Asm/CertiLeanAsm/FrontEnd) check compilation agreement for supported inputs.
  CompCert may use other bodies for inline `lean.h` functions or treat them as external.
  A call of a module function before its definition, as in a `mutual` block, is lowered
  with `cc_default`, while CompCert gives it `cc_unproto` and has no step for it.
- Anything about Lean's compiler passes up to impure LCNF, or about the binary that Lean's usual build makes with its
  own C compiler.
- That the C file which Lean writes for a whole module behaves like the C file of a certificate. The theorems are about the
  program of the certificate and, where they say so, about every program that contains its definitions up to local names,
  with the two restrictions under [Premises](#premises). Two commands prove for a given certificate that the C file of its
  module, elaborated again from its source, is such a program, but certify does not run them. That this is the C file of
  the build is [trusted](#what-is-trusted). The kernel checked the containment for `StateT.bind` in the C file of
  `Init.Control.State` ([`WholeModule`](../tests/CertiLeanTest/Certify/WholeModule.lean)). We made two larger comparisons
  once, and the repository has no record of them. The first ran the checks of these commands without a proof on the C files
  of all 898 compiled declarations of `Init.Control.State`, `Init.Data.Option.Basic` and `Std.Data.DTreeMap.Basic`, and each
  passed. The second compared the C texts of 24 library modules with those of 1,447 certificates: each of the 3,732
  functions has the same text in the C file of its module after an injective renaming of its local names. It says nothing
  about the constants, the declarations and the Clight program of the module. Neither says anything about other modules.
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
- Memory safety. The ownership lifts of `Source.Ownership` are conditional, and no Lean source → C claim or certify route
  rests on the ownership checker, so the checker is not trusted either.
- certify's size limit (`Tactic.Certify.Size.maxChain`, a chain of at most 300 `let`s on one path) is a measured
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
  - Goals that are false for their Lean definitions, or for which we know of no proof, count nowhere. `goals.json` gives the reasons. They come from reading the
    source, and no theorem states them.
  - CPU times come from a shared machine, so they vary between runs of the same goal.

## What is trusted

Each item is assumed, not proved, by the results above.

- **Lean's kernel and three axioms.** The kernel of Lean 4.37.0 checks every theorem of the library and of the
  assembly package, and the only axioms they use are `propext`, `Classical.choice` and `Quot.sound`
  (`Tactic.Axioms.defaultAllowed`, checked by `audit/Axioms.lean` for every constant under `CertiLean` in the
  library and in the tests it imports, and in the build of the package by `#assert_axioms` in `CertiLean.Axioms`,
  for H1, the headline forms, the `computes` forms and `computesEvery`). The one exception is a declaration
  proved by `certified_decide +native`, which also uses the axiom of its run (below). A few other tests declare axioms
  or skip the kernel's check on purpose, to test that certify catches them. Values that compiled code proposes
  (`kernel_eval`) enter only with an equation that the kernel checks.
- **The source semantics.** `Exec` (`CertiLean/Impure/Semantics.lean`) and `Runtime.model`
  (`CertiLean/Runtime/Model.lean`) are our definition of what impure LCNF and Lean's runtime do. They are not
  checked against Lean's IR interpreter or its C runtime.
- **The CompCert 3.18 model.** `CertiLean/CompCert/V318` is written by hand after CompCert 3.18's Rocq sources, and
  each module names the file it follows (`NOTICE`). It is not imported from Rocq. On the way to assembly it is no
  longer trusted for the programs the assembly package covers: H1 (`CertiLean.Lockstep.clightAgrees`) proves that,
  on every checked program, it runs as CompCert4Lean's Clight does. The library's own theorems still stop at it.
- **The lowering to Clight.** `ToClight` stands in for CompCert's front end, and every theorem of the library is
  about its output, so the claim that this program is what the C text means is trusted there. The assembly package
  also has forms of `headline` and `computes` that start from the C text instead (`Asm/CertiLeanAsm/FrontEnd`):
  their compile premise is CompCert's whole compiler from CompCert C, `transf_c_program`, on the program `p` that
  CertiLean's reader and elaboration give from the text, and at every instance the kernel checks that the reader reads
  the printed text back and that CompCert4Lean's `SimplExpr` makes from `p` a program that compiles as ours does. For
  those forms the trusted steps from the C text are the reader and the elaboration, as CompCert's own parser and
  elaborator are trusted; `ToClight` stays trusted for what the printed functions do not define: the `lean.h` helpers
  and their adapted bodies, the entry wrapper, external declarations, globals and types. In the forms of
  `FrontEnd.Emitted` the text is the one Lean's emitter prints for the recording, the bodies of the `lean.h`
  functions that a verbatim excerpt of `lean.h` defines (27 so far) are read from that excerpt instead of taken from
  `ToClight`, and a check that the kernel evaluates (`covered`) says that the unit defines at least one function,
  that the reading defines exactly the functions of the unit at distinct identifiers, each with a definition in the
  Clight program, and that the excerpt's bodies agree with that program; so every other internal function of the
  program is one the text does not define (`helper_of_covers`).
- **Lean's compiler and its emitter, as they run.** The impure LCNF that Lean's compiler stores is taken as it is.
  The theorems are about `Direct`'s text, and the build compares it with the real `emitCForDecls` (`bridgeCheck`,
  `CertiLean/Tactic/Certify/Bridge.lean`), so the comparison runs as compiled code, outside the kernel.
- **The adapted parts of `lean.h`.** `lean_is_scalar` tests the low bit of a pointer, which has no value in CompCert's
  C, so it is an external function with the relation `IsScalarRuntimeLayer.Call`. CompCert 3.18 rejects the static
  objects with flexible array members that Lean prints for ground declarations, so they are lowered from an adapted
  form (`CertiLean/Runtime/Lowering/Ground.lean`).
- **The transcribed header bodies.** Bodies such as `OnceHeaderClight.onceFunction`, the Clight form of `lean_obj_once`
  from Lean 4.37.0's `lean.h` (lines 3821-3826), are transcribed by hand. So are the bodies of the rows of
  `CertiLean/Contract/Rows/Inline`, the claims of externs whose C function is `static inline` in `lean.h`; each has its
  C text in a docstring. Among them are the reads of arrays, strings and scalar arrays
  ([ObjectBodies](../CertiLean/Contract/Rows/Inline/ObjectBodies.lean)), the writes into arrays and scalar arrays and
  the reads that add a reference
  ([UpdateBodies](../CertiLean/Contract/Rows/Inline/UpdateBodies.lean)), the mark of a linear object
  ([Marks](../CertiLean/Contract/Rows/Inline/Marks.lean)), the conversions of floats
  ([Floats](../CertiLean/Contract/Rows/Inline/Floats.lean)), `lean_isize_to_int`
  ([ToInt](../CertiLean/Contract/Rows/Inline/ToInt.lean)) and the constants of the build, with the values that
  `lean/version.h` and `lean/config.h` have in the release of Lean 4.37.0
  ([Constants](../CertiLean/Contract/Rows/Inline/Constants.lean)). The constants, `Float.toFloat32`, `Float32.toFloat`
  and `isExclusiveUnsafe` ([Exclusive](../CertiLean/Contract/Rows/Inline/Exclusive.lean)) are opaque in Lean, so their
  claims say what the C function returns and nothing about a Lean definition. The value of a thunk is an `_Atomic`
  field in `lean.h`. Clight has no atomic access, so the body of `lean_thunk_get` reads it with an ordinary load.

### Calls supplied by the runtime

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
- [LiteralRuntimeLayer](../CertiLean/Simulation/Concrete/Layers.lean) combines
  `CstrToNatRuntimeLayer` and `StringRuntimeLayer`. The generated bytes are checked.
  `lean_cstr_to_nat` parses decimal digits into a tagged natural or a fresh big number.
  `lean_mk_string_unchecked` copies the UTF-8 bytes, appends zero and stores the supplied
  lengths. [StringModelRuntimeLayer](../CertiLean/Simulation/Claim/Fresh.lean) specifies
  that allocation by its individual writes. [WordNatRuntimeLayer](../CertiLean/Simulation/Concrete/WordNat.lean)
  uses `lean_big_uint64_to_nat` for a word too large to tag.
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
- [ArrayToListRuntimeLayer](../CertiLean/Simulation/Claim/ArrayToList.lean) follows
  the right fold of `Array.toListImpl`. It constructs a list from the last slot back
  to the first, then releases the array. The elements in this rule are tagged.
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

### Runtime operations and their domains

- **The runtime contracts.** Each external C function that a proved run calls enters as a named relation of a runtime
  layer (`IsScalarRuntimeLayer.Call`, `ConstructorRuntimeLayer.Call`, `RefCountRuntimeLayer.Call`,
  `OnceColdRuntimeLayer.Call`, `ImportRuntimeLayer.Call`, `StringDataRuntimeLayer.Call`, `Contract.layerRegistry` and
  others). Each is a specification of Lean's C runtime, not a proof about its code. A theorem at every runtime
  interface uses none. The contracts of compiled C++ functions of the runtime are recorded as contract rows
  (`contract_row`), each with a model implementation that meets it. The rows of `lean_string_memcmp`,
  `lean_string_memcmp_lt` and `lean_string_memcmp_compare` ([StringMemcmp](../CertiLean/Contract/String/Memcmp.lean))
  follow [Lean 4.37's code](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/object.cpp#L2609-L2634),
  which calls `memcmp` on the data bytes of two strings at the unboxed start positions for the unboxed length.
  Their result is a `uint8_t` code of the byte comparison: 1 if the slices are equal and 0 otherwise
  for `lean_string_memcmp`, 1 if the first is smaller and 0 otherwise for `_lt`, and 0, 1, 2 for smaller, equal,
  greater for `_compare`; memory is unchanged. They are stated only where both slices fit in their strings, as the
  proof arguments of the Lean functions require. `lean_string_lt` (`object.cpp:2264-2269`), which `lean_string_dec_lt`
  calls, has a contract for any two strings: its result is the order `<` of `String`, since it compares the bytes with
  `memcmp` on the shorter length and then the lengths, and it writes nothing. The slow paths of the fast UTF-8 reads
  ([StringCold](../CertiLean/Contract/String/Cold.lean)) have contracts for a first byte with the bit `0x80`:
  `lean_string_utf8_get_fast_cold` (`object.cpp:2384-2416`) returns the code point of the character that Lean decodes at
  the position, since it takes the same bits from the same two to four bytes, and
  `lean_string_utf8_next_fast_cold` (`object.cpp:2485-2491`) returns the position plus the size that the first byte
  gives, for every byte and every sum below 2^63. Neither writes. The two allocators that the inline constructors of
  arrays, scalar arrays and thunks call ([Allocate](../CertiLean/Contract/Allocate.lean)) have contracts for a
  call that returns: `lean_alloc_object` (`object.cpp`) for every size from the 8 bytes of a header on, below 2^64, and
  `lean_alloc_small_object_core` (`mimalloc.cpp`) for the multiples of 8 from 8 to 1024 return a new block of the size.
  Of its header they set only the field `m_cs_sz`, to 0 for the first and to the size for the second. The bytes
  `m_other` and `m_tag` have any value: it is a parameter of the contract, and the theorems hold for all of them, since
  `lean_set_st_header` writes both. They write no other block. The runtime stops the program when memory runs out, and
  no contract covers such a run. The C function of
  `StringDataRuntimeLayer.Call`,
  `lean_string_data`, exists only in Lean 4.35 (`lean.h:1460` there); the `lean.h` and the runtime library of Lean
  4.37 have no such function, so the layer models the Lean 4.35 runtime only
  (`CertiLean/Simulation/Claim/StringData.lean`). The cold path of `OnceColdRuntimeLayer.Call` marks the initializer's
  value with the walk `MarkPersistentMemoryStep` (`CertiLean/Simulation/Concrete/Body/Once/Mark.lean`), transcribed from
  `lean_mark_persistent` in Lean 4.37's `object.cpp`: its rules cover tagged values, objects already marked,
  constructors, closures, arrays, scalar arrays, strings and big numbers, and none covers thunks, tasks, promises,
  references, external objects or arrays of structures.
  Some contracts are about a `static inline` function of `lean.h`. For these it is proved, not trusted, that the
  transcribed body returns the value that the contract gives and leaves every block of the memory as the contract
  says (`Meets`, [Contracted](../CertiLean/Contract/Rows/Inline/Contracted.lean)). They are the reads
  `lean_array_get_size`, `lean_array_size`, `lean_array_uget_borrowed`, `lean_array_fget_borrowed`,
  `lean_array_get_borrowed`, `lean_string_utf8_byte_size`, `lean_string_length`, `lean_string_get_byte_fast` and
  `lean_string_utf8_at_end`, `lean_string_dec_eq` over the contract of `lean_string_eq_cold`,
  `lean_string_utf8_get_fast` and `lean_string_utf8_next_fast` ([Utf8](../CertiLean/Contract/Rows/Inline/Utf8.lean))
  over those of `lean_string_utf8_get_fast_cold` and `lean_string_utf8_next_fast_cold`, and the writes
  `lean_array_uset`, `lean_array_fset`, `lean_array_pop`, `lean_array_fswap` and `lean_array_swap`
  ([ArrayUpdates](../CertiLean/Contract/Rows/Inline/ArrayUpdates.lean)). The contracts of the writes, and so the
  claims, are about an array with one owner; the first three also ask that the element they release is a scalar
  object. Nothing is said of a shared array, which these functions copy first.
  The claim of a row holds from the memories in which its tie holds. certify reads the tie off the statement
  ([TieText](../CertiLean/Contract/Rows/Inline/TieText.lean)). The conditions on the counts of all objects, on the
  arrays, strings and thunks of the state and on the headers of marked objects are premises of this claim. The tie of
  the big numbers and the one of the elements of scalar arrays are part of the scope, as in the claims of modules. The
  row has a second claim when the construction of a caller graph proves its tie (`Refines.graph`,
  [Inline](../CertiLean/Tactic/Certify/Built/Inline.lean)). It is about the memories that the construction builds for
  the graphs of objects over the empty heap (`HeapGraph.Extended`), and it has none of these premises: certify reports
  it with this domain, and the claim at every memory that satisfies the tie stays in the certificate. What the tie asks
  of the big numbers is about the ghost of the contracts; the second claim holds at every ghost that meets it, and says
  that there is one. No array, scalar array or string of such a graph has the linear mark, the bit `0x80` of
  `m_other`. So for the four `propagateMark` functions the second claim covers only the calls that change nothing, and
  a call whose first argument has the mark is covered by the first claim alone. A restriction of the source step (one
  owner, an index in bounds, a thunk that has its value) is a domain of the claim. The report names the external
  functions that the body calls and whose contracts the theorem has as premises, `lean_inc` and `lean_is_scalar` among
  them, and the other functions that the body calls, such as `lean_copy_expand_array_nonlinear`, which no covered call
  reaches. Both lists are read off the body. A row is
  accepted only if its source step and the C types of its body are those of its extern, and each row proves that some
  call and some memory satisfy all premises together (`Refines.covered`,
  [Claim](../CertiLean/Contract/Rows/Inline/Claim.lean)). Where the direct claim supplies its own source step, certify
  prints its conditions as the domain. For example, the direct step for `ByteArray.get!` covers represented natural
  indices, including heap indices, on arrays of length below 2^63. The separate `ByteWriteOp.getBang` table step
  accepts only tagged indices. The direct claim proves that each call of its step is a call of the Lean function
  (`Step.of`, [Calls](../CertiLean/Contract/Rows/Inline/Calls.lean)): the arguments stand for Lean values, and the
  result stands for the value of the function on them. Trusted is which values of the source model stand for a Lean
  value, as an argument and as a result (`Represents`): a `Nat` result, for example, is a tagged number only below
  2^63. A row can only use the instances of these classes that the library declares with them, and only the tables of
  source steps that `sourceTables` lists by name ([Row](../CertiLean/Contract/Rows/Inline/Row.lean)): those of
  `RuntimeTable`, `ArrayOp.table` and `ExactOp.table`. Trusted is also what the step does to the reference counts and
  to the other objects, as for the rules of the source model: the proof is about the arguments and the result. A
  polymorphic function is taken at the type of the values of the source model, since it does not look at the elements
  of an array. Nine externs are `opaque` in Lean, so there is no definition to compare the step with: the four version
  functions `getMajor`, `getMinor`, `getPatch` and `getIsRelease`, `Lean.Internal.isStage0`, `isExclusiveUnsafe`,
  `String.Internal.ugetUTF8Byte`, `Float.toFloat32` and `Float32.toFloat`. For these the claim gives the step
  (`Step.given`). That it is what the extern does is trusted, as for the rules of the source model, and the report of
  each says so.
  Other rows use no contract of their function. `lean_array_uget`, `lean_array_fget`, `lean_array_get` and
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
  [RefCount](../CertiLean/Simulation/Concrete/Layers/RefCount.lean)) is transcribed from
  [the deletion loop of Lean 4.37](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/object.cpp#L339-L489),
  with one rule for each kind of object that the loop frees by itself: constructors, closures, arrays, thunks,
  references, big numbers, strings and scalar arrays. A rule drops the children in the order of the C, skips the null
  words of a thunk, and frees the block. A string, an array and a scalar array are freed by `mi_free_size` with a size
  that the C computes from the object: `32 + capacity` (`lean.h:1442`), `24 + 8 * capacity` (`lean.h:1042`), and
  `24 + size * capacity` with the size of a scalar in the header (`lean.h:1250-1257`). So the rules of these three
  kinds ask that the capacity word at byte 16 can be read and that the block has exactly this size (`SizedBlock`); on
  a shorter block the C reads out of bounds, and the contract has no step. The size of a closure comes from the number
  of its fixed arguments, which its rule reads. That rule does not ask that the block has this size: in this release
  `mi_free_size` ignores the size and calls `mi_free` (`lean.h:596`). The other kinds are freed without a size.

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
  tasks, promises, external objects of every class and objects whose count threads share. Two kinds of runs are left out.
  The source model has no step for the last release of a task, of a promise or of an external object of another class
  than the plain ones, so a claim says nothing about a run that makes one. A decrement of a thread-shared count is one
  store in the contract, and the C does it in one atomic step (`object.cpp:478`), so a claim describes the runs in which
  no other thread changes the counts that this one changes.

  The contract of `lean_string_hash` (`Contract.StringHash`) states its result as
  `ToClight.stringHash`, MurmurHash64A of the UTF-8 bytes with seed 11, the hash that the ground values of `Name`
  literals store. It holds on every string object, whatever its count, its capacity and its `m_cs_sz`: the C function
  reads the size word and the bytes only (`object.cpp:2599-2603`). Trusted is that the runtime's C++ `hash_str`
  (`hash.cpp:15-59`) computes this model, which no proof covers and which `CertiLeanTest.Program.NameHash` checks
  against the compiled `String.hash` on strings of every byte length from 0 to 17, ASCII and not. The counted route
  uses the contract for the calls of `String.hash`. That function is opaque in Lean, so the source step returns the
  model, and no theorem relates the result to the Lean constant.
- **Cells.** The [cell contracts](../CertiLean/Contract/Ref.lean) assume that
  `lean_mk_thunk`, `lean_thunk_pure`, `lean_st_mk_ref` and `lean_task_pure` allocate a fresh
  single-threaded object of count one, moving the argument into the closure or value field.
  The unused field of a thunk and the implementation pointer of a finished task are null.
  `lean_st_ref_get` borrows a positive-count reference (tag 253) and applies the runtime's
  reference count increment to the returned value. Tagged scalars and persistent or sticky
  payloads stay unchanged.
  `lean_st_ref_swap`, `lean_st_ref_take` and `lean_st_ref_put` (io.cpp:1552–1609) write the word `m_value`
  (byte 8) of such a reference and nothing else. `swap` stores its argument and returns the old value, `take`
  returns the value and stores null, and `put` stores its argument where a `take` left null and returns `()`.
  The steps of [`RefOp`](../CertiLean/Source/Claim/RefCall.lean) say exactly this, also for a reference with
  several aliases: `ST.Ref.set` is a `swap` that drops the old value, and `ST.Ref.modify` is a `take`, the
  update and a `put`. A `put` on a reference that has a value, and a `swap` or `take` on one without, have no
  step: the C releases the old value, panics, or returns null, and Lean's own code makes no such call.
  No step covers a persistent or multi-threaded reference. There the C exchanges the word atomically and marks
  the new value as shared between threads, so a claim says nothing about a run that writes or reads one.
  The three writes and `lean_st_ref_get` were [compared with the shipped library](../audit/runtime/README.md) on
  references of count 1, 2 and 3, where the old and the new value was a boxed number or an object of count 1, 2, 0 or
  thread-shared: the returned value, the stored word, the header of the reference and every count agree.
  The counted route accepts finished task allocation only when no release is required. A translation unit can still declare
  an incompatible extern if every checked body excludes calls to that entire runtime family.
  The kernel checks the excluded names at each full application (`ContractLine.checkValue`).
- **Fresh strings and byte arrays.** [Four contracts](../CertiLean/Contract/FreshBytes.lean)
  assume successful calls in Lean 4.37.0 `object.cpp`. `lean_string_of_usize` formats an
  unsigned decimal word. `lean_string_mk` encodes a finite list of boxed characters as UTF-8
  and drops the list before allocating the string. `lean_string_from_utf8_unchecked` copies
  valid UTF-8 and counts characters. String size and capacity include one trailing zero.
  `lean_string_to_utf8` makes a [scalar array](../CertiLean/Contract/FreshArray.lean)
  of bytes with size and capacity equal to the byte length. Both conversions drop the
  input after copying. Results start with one reference. Encoding requires an unmarked
  string (`m_other = 0`). Decoding assumes a valid byte array. The read relation checks
  size and UTF-8 bytes, leaving the header and capacity unchecked.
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
- **Natural arithmetic.** [NatArith](../CertiLean/Contract/Nat/Arith.lean) gives the
  slow paths `lean_nat_big_add`, `lean_nat_big_sub`, `lean_nat_big_mul`, `lean_nat_big_div`,
  `lean_nat_big_mod`, `lean_nat_big_land`, `lean_nat_big_lor`, `lean_nat_big_xor` and
  `lean_nat_big_shiftr`. The runtime performs the corresponding integer or bit operation,
  with subtraction bounded below by zero. `lean_big_usize_to_nat` boxes an oversized
  word and `lean_nat_overflow_mul` multiplies the original operands at full precision.
  The contract expects a tagged result when it fits and a fresh big number otherwise.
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
  contract of the 109 runtime functions in [`Source.Model.foreignCalls`](../CertiLean/Source/Claim/ForeignCalls.lean):
  files and directories, the environment, clocks, process data, locks, and the calls of libuv that return data (Lean
  4.37.0, src/runtime/io.cpp, process.cpp, mutex.cpp and uv/*.cpp; the table has the line of each function). The C names,
  the parameters and the shapes of the results are read from Lean's own `extern` declarations and constructor layouts.
  The contract says: on arguments of the declared types the function takes a reference to each string that its answer
  shares, releases its owned arguments, and returns a value of the declared result type. Such a value is an unboxed
  scalar (`tryLock`), an immediate object (the unit of `lock`, the `none` of `IO.getEnv`), or a tree of new objects, each
  in a new block of its own with one reference. A string in the tree may be one of the arguments instead, as the path in
  an error is, and a handle of the event loop has its reference in an atomic count. The function changes no other block
  that existed before. The changes of the counts are net. No answer has one new object at two places: such sharing is
  not modeled.

  **We trust that no function of the table reads or changes a block of the model's memory except its arguments and what
  it allocates itself.** This comes from reading the C text of each row. The memory of the model has the Lean objects of
  the program. The functions also use state that is not in it, and the contract says nothing about that state:

  - the file system, and the open file behind a handle with its position and its buffer;
  - the environment, the current directory, the title, the priority and the other data of the process and of the
    machine, `errno`, the clocks and the random source;
  - the C++ object behind a lock, a condition variable or a socket. One of a TCP socket can hold the promise and the
    socket of a pending accept. `tryAccept` reads whether there is one and not what it is;
  - the event loop, which all sockets share (uv/event_loop.h). Its thread calls the callback of `listen` after the call;
  - the count of heartbeats of the thread (alloc.cpp:33–47), which every small allocation raises and which
    `IO.getNumHeartbeats` reads and `IO.setNumHeartbeats` sets;
  - the flag that the initialization is over, for `IO.initializing` (io.cpp:86–92);
  - the task that runs, with its cancel flag, and the task manager, which can be shutting down, for `IO.checkCanceled`
    (io.cpp:1648, object.cpp:1305–1312). It is the one row whose call reads a task. The model has no name for the
    private part of a task that is not finished, so this part is not in its memory either.

  A [script](../audit/runtime/README.md) lists for each row the variables of the runtime that its C text can reach, and
  compares the C types below.

  **We trust that the C types of the table fit those of the runtime.** The contract has the types with which the C code
  of a module declares a function (`Contract.foreignSpec`). For all 109 rows we compared them with the definitions in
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

  `lean_ptr_addr`, which reads the address of an object, is not in the table. In CompCert's semantics an address cast
  to `size_t` stays a pointer, and a comparison at this type has a result only for two numbers. So the C code of `ptrEq`
  has no result at heap objects, and a claim about it needs `lean_ptr_addr` as an external function
  ([ForeignCalls](../tests/CertiLeanTest/Certify/ForeignCalls.lean), `address_uncompared`).

  The answers of the calls are a parameter `gives`
  ([`Source.Model.ForeignAnswers`](../CertiLean/Source/Claim/ForeignCall.lean)): `gives.has` relates a call, what it reads
  and its answer, and `gives.runs` are the calls of the C functions that return them. The source step
  (`Source.Model.ForeignCall.Step`) and the contract both have only the answers of `gives.has`, and every claim about a
  module with such calls holds for every `gives`. The functions of a world share the base runtime. Each has its claim
  over this runtime with a relation of its own, and a world does not ask that these relations are the same one
  (`EndToEnd.World`). `EndToEnd.World.ofFiles`, which makes a world from the certificates of several C files, asks that,
  and that the runtime meets the contracts at this relation. **What a claim covers are the runs in which every such call
  answers with a value of the declared type, as described above.** On a run where a call answers anything else, or does
  not return, the claim is silent. Which answers the system gives is not verified. A claim that names any other relation
  than the one it is quantified over is reported with a premise that says so (`Answers.fixed`), since at a relation
  without answers it would say nothing about these calls, and its scope says that it is about one relation.

  **What a claim asks of the runtime about these calls**: for each answer of `gives.has`, and from every memory where the
  model has a call with these inputs and this answer (`Contract.Called`), the C function has some call that returns this
  answer (`Contract.CanGive`). A runtime needs at least these calls and may have others.
  `Contract.includesOf_foreign_iff` proves that the contracts hold for some `gives.runs` exactly when this is so, and
  `includesOf_routeTableEntries_iff` proves it for all contracts of a claim together. Both are about a ghost with the
  frame law (`MpzGhost.Framed`): what it reads as the value of a big number depends on the block of this number alone,
  and not on the reference count there. The ghost of a claim of the counted route has the law
  (`MpzGhost.withMalloc_framed`, `MpzGhost.Framed.headed`). The choice "`gives.runs` are the calls of the runtime" is
  one that meets the contracts.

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
  Each function was [compared with the shipped library](../audit/runtime/README.md) on real calls, with arguments of
  count 1, 2 and 0, except `Std.Condvar.wait`, which blocks, and TCP `bind` and `listen` and UDP `bind`, `connect` and
  `setMembership`, which open a port. The error numbers are those that the calls of these tests give, not a list of all.
  `ForeignCalls.exists_run` proves for each row that some call and some memory meet all premises together, at a
  relation that has an answer of this row.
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
  arrays and those of the claims with the calls of the tables beside reference counts; the other five are contract rows
  too, each with a model that meets it. The kernel does not relate them to the C code.
  The lines are those of Lean 4.37's
  [`lean.h`](https://github.com/leanprover/lean4/blob/v4.37.0/src/include/lean/lean.h),
  [`object.cpp`](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/object.cpp) and
  [`net_addr.cpp`](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/uv/net_addr.cpp).
  certify prints what a source step asks of the arguments as the domain of the claim: a run with a call outside it is
  not covered.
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
    allocation gives a fresh block of `24 + c` bytes, count 1, tag 248, width 1, `m_cs_sz` zero, size zero and
    capacity `c`. The payload is uninitialized. Heap capacities and allocation failure are outside the contract.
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
    `lean_int_neg_succ_of_nat` (`lean.h:1997-2002`), which releases its argument; `lean_uint8_of_big_nat` to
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
  `Asm/PORTING.md`: its Clight semantics and its x86-64 assembly semantics, taken as what the programs mean.
  Lean's kernel checks its proofs, with the three axioms. The compile equation is a premise of the theorems, as in
  CompCert's own. The printing of the assembly, the assembler and the linker are not verified.
- **One run, for `certified_decide +native`.** Each proof by `certified_decide +native` uses one axiom beyond the
  three, `<root>.native.observed : Native.Exits image tp 1`, declared by the tactic only in that proof's
  declaration: the x86-64 program `tp` terminates in CompCert4Lean's semantics with a result whose low byte is `1`,
  because the executable with SHA-256 `image` exited with status `41`. The printed code that follows `tp` turns a
  result `0` into the status `40` and `1` into `41` (`Native.statusMask`). It is trusted that the executable runs `tp`
  as the semantics does. Between `tp` and the bytes that run sit the printer `Native.text`
  (`Asm/CertiLeanAsm/Native/Print.lean`, which expands `Pallocframe`, `Pfreeframe`, `Pjmptbl` and `Pjcc2` as
  CompCert's `Asmexpand` does and prints a trap, `ud2`, for every instruction at which the semantics is stuck and for
  every external function), Lean's compiler for the printer and for the value of `tp` that it prints, GNU `as` and
  `ld -static`, the Linux loader and system call `exit`, and the processor. `as`, `ld` and `sha256sum` are the
  programs that `PATH` finds. After the run sits the observer,
  `Native.observe` and `Native.run` as compiled Lean code in the tactic's process: it starts the executable,
  collects its exit status (Lean's `External.runInterruptible`, its runtime and the system call `wait`) and compares
  the status with the expected value `41` before it adds the axiom. `observe` is the only function that adds the axiom,
  and it runs the executable itself. The chain does not check the bytes: the executable is not disassembled
  against the text. A trap, a signal, a failed start and the statuses `0` and `1` are no answer, so they add no
  axiom. Neither does a run that writes output, changes its executable or takes longer than `certified.timeout`
  (600 s).
