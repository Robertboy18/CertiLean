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

`certified_decide` first tries Lean's own kernel decision, the proof of `decide +kernel`. That proof
is checked by the kernel and uses only the standard axioms, so this adds no trusted item. It says
nothing about C code. The rest of this section is about the proofs from C code. The tactic tries
them when the kernel decision gives no proof, and `certified_decide (share := 0)` tries only them.

For these the tactic records the decision and checks its compiler bridge once. When the root
and a separate callee both allocate closures, it tries replay first to avoid expanding the
same calls during symbolic search. Otherwise it starts with the ordinary certifier. The
[replay proof](../CertiLean/Contract/Replay.lean) checks a closed entry in the linked Clight
program. `Replay.check` looks up the entry and initializes the globals. `Replay.total` proves
that all executions from this memory, with the recorded arguments at any call continuation,
terminate and return the specified value. Each accepted step has a derivation and a unique
successor, including calls of external functions. Fuel limits proof search. It adds no
termination assumption to the theorem.

When the goal has fixed-width integer literals (`UInt8` to `UInt64`, `Int8` to `Int64`), the
first of them is the [run route](../CertiLean/Tactic/Decide/Run.lean). The
literals become parameters of a decision function `g`, and `certify` proves Lean source → C correctness for `g` over
every input. Compiled code proposes a run of the C function of `g` on the literals; nothing
about that evaluation is trusted. The kernel checks the equation
`Replay.checkRounds … = some (f, out true)` under `Replay.heap`, the handler of the program's
dispatcher. [`Replay.of_checkRounds`](../CertiLean/Contract/Replay.lean) combines the claim
and the run. `g lits = decide p` holds by unfolding `g`, so the kernel does not evaluate
`decide p`. Otherwise the tactic takes the kernel route described above.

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
(`ClosureApplicationRuntimeLayer.Call`) take these steps in this order. A script compared the 272 branches of
`apply.cpp` at v4.37.0 that pass all the remaining arguments (every arity 1 to 16, both cases) with this order: all
agree. The comparison is of text, not a proof about the C++ file. The claims cover shared closures of every live
count except one, named by `SharedClosureKept` (`sharedClosureKept_iff`): a thread-shared closure with a single
reference left (count word -1). There the C release frees the closure and releases its captured values before the call
(`release_lastThreadShared`), and no claim speaks about such an application. The rules step
only an application that passes all the remaining arguments of a closure object of total arity at most 16.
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
evaluation and checked source rewrites (`proveFast`). It produces a proof
of the Lean proposition and audits its transitive axioms. It makes no claim about the
compiler, a native execution or the runtime.

The separate assembly bridge needs its own entry,
compilation and runtime proofs.

The optional `certified_decide +native` ([`CertiLeanAsm.Native`](../Asm/CertiLeanAsm/Native.lean), in the
assembly package) goes on from the decision function `g` of the run route and its Lean source → C claim.
`computes_witness` compiles the C entry that calls `g` on the literals of `p` with CompCert4Lean's
verified compiler: the kernel checks the compile equation `transf_clight_program … = .OK tp` and the
theorem `computes`, that at every external-call model the only behavior of the x86-64 program `tp`
is to terminate with the word of `decide p`. The tactic prints `tp` as GNU assembler text, assembles
and links it, and runs the executable once. When it exits with status `1`, the axiom
`<root>.native.observed : Native.Exits image tp 1` records the run: `tp` terminates with a result
whose low byte is `1`. `image` is the SHA-256 of the executable, and the docstring of the axiom
gives the SHA-256 of the text. [`Native.of_exits`](../Asm/CertiLeanAsm/Native.lean), proved for
every program and proposition, gives `p` from `computes` and the axiom. An exit status `0` refutes
`p`, and any other outcome is an error; neither adds an axiom. `native_decide` trusts, for each
goal, the compiled code of `decide p` as Lean's compiler, its C emitter, the C compiler and Lean's
runtime make it, through the axiom of `Lean.ofReduceBool`. `+native` trusts none of these for the
goal's code: the C function is proved to compute `g` at every input, its compilation to assembly is
checked by the kernel against CompCert4Lean's correctness proof, and no runtime is linked: every
external function of `tp` is printed as a trap. What it trusts is one statement per goal, the observed
exit status, and with it the fixed printer `Native.text` (run as compiled Lean code on the compiled
value of `tp`), GNU `as` and `ld`, the Linux loader, the processor, and the observer that collects the
exit status and compares it with `1`. The bytes that run are not checked against the printed text. A
`+native` proof depends on this one trusted statement per run beyond `propext`, `Classical.choice`
and `Quot.sound`; the plain mode and the library keep exactly those three (`audit/Axioms.lean` shows
it).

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
  For every counted width-one array, `ByteOwner` also requires the modeled malloc size word `24 + c`
  at offset −8, freeable storage on `[−8, 24 + c)` and writable storage on `[0, 24 + c)`.
  Persistent arrays require read access only.
  With `drops` enabled, `Released` excludes multi-threaded counts. Without it a copy can leave
  an old buffer at −1 after a push at −2.
  A body in which counts, closed reads, joins and `cases` appear together can take the
  [counted route](../CertiLean/Tactic/Certify/Route/Claim.lean). At an arbitrary memory its claim also states the parts of
  [`RouteTie`](../CertiLean/Tactic/Certify/Route/Tie.lean) that the body needs, and the report lists them:
  every big number is the one of the model of big numbers (always); for a release, every object has a persistent or
  stuck count, or is a constructor object, closure, big number, string, scalar array, object array, thunk or reference
  with a single-threaded count, each counted string, scalar array and object array has the header of its kind, a
  capacity that can be read and a block of the size computed from it, and each counted object array, thunk and reference
  has its header and the words of its children at its block; for a release or a closure, every closure is related
  to its block at one map of the function pointers; for `cases` on an object, the block of every object that is no
  constructor object holds its tag; for a read of a scalar or `size_t` field, these fields of every constructor object
  are at its block (`ScalarHeapReady`). At the memories of `f.certified.refines_reached` all of them are proved but the
  last one, which stays a premise there (`ScalarsFilled`) for a body with scalar reads: `lean_alloc_ctor` leaves a
  scalar area of 8 bytes or more undefined, and a memory of the program may have one that no setter has filled yet.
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
  - `reachedValues`, for a function that takes a value of a type variable or a function value. Its type does not say
    what it holds: a list at a type variable can be a list of arrays, and a closure can have captured a string. The
    claim covers the calls where that value holds no array, string, thunk, task, mutable reference or big number.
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
  this version for `f` and for the requested functions. The hypothesis stays open for a closure whose function has no such
  claim in the same C file. A last pass takes some modules that this route rejects. It
  lists the runs of the functions that the module partially applies and that this pass cannot certify as
  `BuiltClosuresRun`. The older closure routes state the hypothesis for every closure (`CalleesRun`), and there it is in
  `closuresRun` only, not in `premises`. A claim whose runtime holds the big numbers of the entry memory states it in the
  runtime of every entry world and entry heap, and then `conditions` in that field says so. These two and the hypothesis of the last pass ask for the runs in the runtime
  without the rules of `lean_apply_n`, where a C function that applies a closure has no run, so they cover only calls that
  apply no closure themselves. For a function that has a claim of an older route, `certilean_world f` in place of
  `certilean f` asks for the claim of the counted route.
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
  `drops`, `HeapObject.Released` excludes exact shared counts and single-threaded tasks,
  promises and external objects. Persistent and drop-stopped counts impose no such
  restriction on the payload. In the runtime a negative count above the stop threshold
  moves one step toward zero atomically. An old count of −1 triggers deletion
  (Lean 4.37.0, `object.cpp` lines 472–487).
- Releases and closure calls require the closure’s function pointer, arity and fixed
  arguments. Tag and scalar reads require matching tags and constructor scalar fields.
- Array reads require sizes, capacities and elements. Where requested, strings have their
  bytes and forced thunks their values. These array and string layouts require
  `m_other = 0`, excluding the linear mark. Persistent arrays and closures can be read-only.
  Array writes need writable counted arrays. With both drops and string writes, even
  persistent strings need matching capacities, and counted strings need writable space.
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
  4.37.0. The first kernel decision stops at `certified.kernelShare` percent of `maxHeartbeats` (10 by default), the
  routes from C code then have the limits they have without it, and a kernel decision that stopped at its share runs
  once more, with the whole limit, when they give no proof. Costs count the kernel's allocations too. Under
  certify's limits (`--linked-heartbeats` for each step of a linked retry, `--publication-budget` for the publication retries of a module) the checks have no count of
  their own and count toward the limit (`certified.checkHeartbeats`, `Base/Heartbeats/Basic.lean`). The kernel
  stops a check at its steps, not at its allocations, and allocates three to five small objects a step on the
  checks measured, so a check of certify's does not start once the limit is spent, stops its steps at a sixth of
  what is left of it, but at no fewer than 1,000 (`kernelStepLimit`, `kernelHeartbeatsPerStep`), and is followed by
  a check of the limit; a check that Lean runs inside an elaboration stops its steps at what was left when the
  action started, and Lean's realizations of constants (`realizeConst`) reset the count and are checked with no
  limit. So the work can pass a limit by no fixed bound. The steps of a publication retry share one count from
  its start, and the attempts they drop, `kernel_eval`'s split fallback included, count toward it
  (`certified.sharedHeartbeats`); in a step of another linked retry an attempt that ran out and was dropped is not
  charged to the one after it. An optional attempt of a decision (a closed claim, a static publication) has a
  share of what is left, counted from its start, and at least one heartbeat, since a limit of zero is no limit
  in Lean (`boundedHeartbeats`, `Tactic/Certify/BoundedHeartbeats.lean`).
  `tests/CertiLeanTest/Certify/PublicationBudget.lean` tests these. The limit is checked where the elaboration
  checks it and after each check of certify's, so a retry can pass it by the work after its last check, by a
  check that allocates more than six objects a step, and by a check that Lean runs; certify then drops the result of a publication
  retry that has spent more than its allowance (`allHeartbeats`) and keeps the first verdict, so no verdict
  comes from more than the allowance, and the module's spend passes its budget by at most what its last retry
  spent over its allowance. The claim from the filled once cells is added to a verdict by a step that has an account
  of its own (`withOwnAccount`, `Tactic/Certify/OwnAccount.lean`): no limit and no cost of the decision counts that
  step, so the verdict of the decision is the one without it. Certify compares the certificates that the module
  stores with the generated ones after the step, so a function whose module stores this claim is rejected when the
  step does not add it, as under a lower limit. The step has its own limit (`certified.cellsHeartbeats`,
  `--cells-heartbeats`, 4,000,000 thousand by default, never above the limit of the decision), past which it adds no
  claim, and `--timings` gives its cost apart, also before a rejection. Nor is any of these a bound on a run as a
  whole: certify's default for its other actions is no limit (`CertiLeanCertify/Context.lean`).
- The `native_decide` benchmark (`audit/decide/native`) measures, it proves nothing. Its numbers assume:
  - that the wrapper tactic, which replaces each use in place, meets the goal that `native_decide` met there;
  - CPU times on a shared machine, which vary up to 2.6 times between runs of the same goal;
  - failure classes taken from the messages by patterns (`report.py`), not from proofs that a goal is out of
    reach;
  - the runs of `certified_decide +native`, measured in a separate run of the same benchmark.
  It covers the goals measured: the first goals of a seeded order over the goals chosen from a corpus that
  grew while the measurement ran, not a sample fixed in advance, and not every use of `native_decide`.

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
  arrays, strings and thunks of the state and on the headers of marked objects are premises of the claim, so the
  verdict is conditional. The tie of the big numbers and the one of the elements of scalar arrays are part of the
  scope, as in the claims of modules. A restriction of the source step (one owner, an index in bounds, a thunk that has
  its value) is a domain of the claim. The report names the external functions that the body calls and whose contracts
  the theorem has as premises, `lean_inc` and `lean_is_scalar` among them, and the other functions that the body calls,
  such as `lean_copy_expand_array_nonlinear`, which no covered call reaches. Both lists are read off the body. A row is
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

  Three kinds have no rule, so no proved run releases them. A task: with a task manager, its release takes the lock of
  the manager, and a task that has not finished is freed later by the thread that runs it. Without one, as for a value
  of `Task.pure` in a program that starts no task manager, `deactivate_task` drops the value and frees the task without
  a lock (`object.cpp:1173-1180`); the contract leaves this case out too. A promise: its release lets the tasks that
  wait for it run. An external object: its finalizer is a foreign C function.

  A decrement of a thread-shared count is one store in the contract, which holds only while no other thread changes
  that count. So the claims for bodies that may free an owned object ask of the caller's heap that no count is
  thread-shared, that no task, promise or external object has a count that a release changes, and that every closure
  and every counted string, array, scalar array, thunk and reference has at its block the words that its release
  reads (`ReleasedTie`): for a string, an array and a scalar array also the capacity word and the size computed from it.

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
  The step excludes persistent and multi-threaded references. The counted route accepts finished
  task allocation only when no release is required. A translation unit can still declare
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
  size and UTF-8 bytes, leaving the header and capacity unchecked. Counted release
  excludes thread-shared objects.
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
  word modulo 2^64 and requires counted strings to have fitting, writable storage.
  These contracts assume sequential access, ordinary unmarked headers and fitting sizes.
  The sequential release rules include the last thread-shared reference. The counted
  caller invariant ReleasedObjects excludes ordinary thread-shared objects.
- **Counted address conversions.** The counted route uses `CountedIP.entry` (Lean 4.37.0,
  src/runtime/uv/net_addr.cpp). The parsers read the bytes of a borrowed string even with a compacted size
  in the header. The results and rendering rules agree with `Contract.IP`.
- **System calls.** The source relation `Source.Model.AnswerOp.Step` and `Contract.answerEntry` share
  `AnswerOp.Allowed` for `lean_io_getenv`, `lean_get_current_time`, `lean_io_metadata` and
  `lean_io_realpath` (Lean 4.37.0 release, Linux x86-64 LP64, src/runtime/io.cpp:264–395, 696–710,
  994–1096 and 1149–1187). Under the contracts and memory premises each terminating source run has a
  matching modeled Clight run with the same permitted answers. The OS answers are unverified. Empty keys
  and keys containing NUL or equals give tagged none. NUL paths force invalidArgument with code 22 and a
  retained path. On stat failure the negated libuv return selects the tag and filename ownership. Metadata
  borrows its argument. Realpath consumes it and retains it on errors. Fresh constructors, strings and
  large integers have count one. The model uses canonical block order and net reference counts on old
  blocks. Other program memory is unchanged. The clock rule requires a matching calling convention.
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
    `lean_string_validate_utf8` (`object.cpp:2170`), `lean_sarray_dec_eq` (`lean.h:1299-1303`, `object.cpp:2259`) and
    `lean_byte_array_dec_lt` (`lean.h:1366`, `object.cpp:2271`). Domain: an array whose size word and elements are in
    memory as its heap object says; for the size functions a size below 2^63, so that the box is a tagged number; for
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
    (`object.cpp:1654-1666`), `lean_nat_gcd` (`object.cpp:1668-1680`) and `lean_nat_log2` (`object.cpp:1708-1720`), the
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
  because the executable with SHA-256 `image` exited with status `1`. It is trusted that the executable runs `tp`
  as the semantics does. Between `tp` and the bytes that run sit the printer `Native.text`
  (`Asm/CertiLeanAsm/Native/Print.lean`, which expands `Pallocframe`, `Pfreeframe`, `Pjmptbl` and `Pjcc2` as
  CompCert's `Asmexpand` does and prints a trap, `ud2`, for every instruction at which the semantics is stuck and for
  every external function), Lean's compiler for the printer and for the value of `tp` that it prints, GNU `as` and
  `ld -static`, the Linux loader and system call `exit`, and the processor. After the run sits the observer,
  `Native.observe` and `Native.run` as compiled Lean code in the tactic's process: it starts the executable,
  collects its exit status (`IO.Process.output`, Lean's runtime and the system call `wait`) and compares the
  status with the expected value `1` before it adds the axiom. `observe` is the only function that adds the axiom,
  and it runs the executable itself. The chain does not check the bytes: the executable is not disassembled
  against the text. A trap, a signal or a crash gives no exit status `1`, so it adds no axiom.
