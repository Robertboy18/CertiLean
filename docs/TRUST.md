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

The library's theorems end at the Clight execution. At level (1) their source side is our semantics `Exec` of the
impure LCNF body that Lean's compiler stored, at level (3) it is the Lean definition itself, and their target side is
the Clight function in `Concrete.clightModel`. The [assembly package](../Asm/README.md) has two routes to the x86-64 assembly model.
`CertiLean.computes` needs a closed Clight `Returns` proof for every encoded input, available for compatible
level-(3) claims. `CertiLean.headline` uses the entry check's run of a `main` at fixed arguments
(`EndToEnd.EntryCheck.check_sound`). Both use Clight agreement (H1, `ClightAgrees`) for closed runs of
checked programs and require successful translation and compilation.

## What is proved for every function that certify accepts

`certilean f`, and `lake exe certify <Module>` for every function of a module, records `f`'s impure LCNF, prints
its C with `Direct`, lowers it to Clight and tries its routes in turn. Each route rests on general theorems, proved once
for every program that meets the route's conditions. certify checks those conditions on `f` by kernel evaluation and
states `f`'s theorems as instances. The kernel checks each instance, and `#assert_axioms` checks that it uses only
`propext`, `Classical.choice` and `Quot.sound`. A theorem `f.certified.*` is about the one function `f`. Nothing is
claimed about a function that certify rejects, and its report gives the phase and the reason.

The theorems, by claim level (`CertiLean/Source/Claim.lean`):

- `f.certified.refines`, level (1), `EndToEnd.Refines` and its variants: every execution of the stored impure LCNF body
  is matched by Clight steps of the lowered function, ending in a related state. It does not mention the Lean
  definition `f`, and it is vacuous on inputs where the body has no execution.
- `f.certified.computes`, on the call route instead of `refines`: from every memory, some finite run of the call on the
  words of the arguments returns the word of `f a`, in a memory that keeps every existing block
  (`Runtime.Header.Inline.Computes`). It is an existential statement, says nothing about the other runs, and is not
  counted at level (1).
- `f.certified.returns`, when every way through the body returns a scalar: from every memory and continuation of every
  runtime interface, some run of the call returns the scalar that the body computes (`EndToEnd.Returns`, also an
  existential statement).
- `f.certified.total`, level (3), `Source.Claim.TotalCorrect`: every run from a represented input terminates, and its
  result represents `f a`. Level (3) implies level (2) (`TotalCorrect.partialCorrect`). certify states it for
  functions whose parameters and result are scalars (`Bool`, `UInt8` to `USize`, `Char`, enumerations and one-field
  structures of these), for small `Nat` results (the scope `tagged Nat < 2^63`), and for a few other shapes, such as
  `lean_box(0)` of a type with one value or a constructor that the module route reads from the final memory.

certify states nothing at level (2), partial correctness against a specification (`Source.Claim.PartialCorrect`).

Each theorem holds in a runtime scope, which the report names (the JSON fields `level1Scope` and, for
`f.certified.total`, `level3Scope`). `Concrete.clightModel` fixes every C operation and leaves only the external calls to
a `Concrete.Runtime.Interface`. The widest scope is every runtime interface, so the theorem holds whatever the external
functions do. Narrower scopes are the runtime `IsScalarRuntimeLayer.extend base` for every `base`, the runtimes
`GeneratedRuntime base`, the one runtime `EndToEnd.dispatcher` of the program, the program's initial memory only, or the
contracts assumed of the big-number functions.

## Closed decision procedures

`certified_decide` records the decision and checks its compiler bridge once. When the root
and a separate callee both allocate closures, it tries replay first to avoid expanding the
same calls during symbolic search. Otherwise it starts with the ordinary certifier. The
[replay proof](../CertiLean/EndToEnd/Replay.lean) checks a closed entry in the linked Clight
program. `Replay.check` looks up the entry and initializes the globals. `Replay.total` proves
that all executions from this memory, with the recorded arguments at any call continuation,
terminate and return the specified value. Each accepted step has a derivation and a unique
successor, including calls of external functions. Fuel limits proof search. It adds no
termination assumption to the theorem.

When the goal has fixed-width integer literals (`UInt8` to `UInt64`, `Int8` to `Int64`),
`certified_decide` first tries the [run route](../CertiLean/Tactic/Decide/Run.lean). The
literals become parameters of a decision function `g`, and `certify` proves level 3 for `g` over
every input. Compiled code proposes a run of the C function of `g` on the literals; nothing
about that evaluation is trusted. The kernel checks the equation
`Replay.checkRounds … = some (f, out true)` under `Replay.heap`, the handler of the program's
dispatcher. [`Replay.of_checkRounds`](../CertiLean/EndToEnd/Replay.lean) combines the claim
and the run. `g lits = decide p` holds by unfolding `g`, so the kernel does not evaluate
`decide p`. Otherwise the tactic takes the kernel route described above.

[Heap replay](../CertiLean/EndToEnd/ReplayHeap.lean) uses the program's dispatcher.
[Literal replay](../CertiLean/EndToEnd/ReplayLiteral.lean) uses `Replay.literalRuntime`.
It checks string objects against their UTF-8 bytes and header fields. Comparisons use
unsigned lexicographic byte order. Slice comparisons check both tagged offsets and the
length against both byte arrays. Exclusive append grows the destination when needed,
copies the old bytes, frees the old allocation and uses `stringAppendMemory` for the suffix.
[Character push](../CertiLean/Runtime/Contract/StringPush.lean) accepts a Unicode scalar
and a string with count one. It checks capacity, writes the scalar's UTF-8 bytes and
terminator and updates both lengths. `StringPush.result_rep` proves the resulting string
for in-place writes and growth. Shared push remains outside the model.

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
Agreement of the `lean_name_eq` and `lean_uint64_mix_hash` models with their runtime
implementations remains an assumption.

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
constructor fields, closure captures and array elements. Strings, scalar arrays and MPZ objects
have no object fields to follow. These contracts describe the runtime effects. The C++
implementations remain outside the proof.

[Closure replay](../CertiLean/EndToEnd/ReplayApply.lean) layers the existing
`ClosureApplicationRuntimeLayer.Call` relation over literal replay. Each saturated application
uses the preceding layer for its callee. The checker proves the callee returns with a unique
result and memory, then checks the closure release. The depth limit is eight. Unsaturated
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

The optional `certified_decide +fast` calls `sourceProof` directly. It produces a proof
of the Lean proposition and audits its transitive axioms. It makes no claim about the
compiler, a native execution or the runtime.

The separate assembly bridge needs its own entry,
compilation and runtime proofs.

## Premises

A premise is part of a theorem's statement. Nothing discharges it for you, and certify lists it.

- **At the entry.** Some routes state a premise about the state at the call (the report's field `premises`):
  `CountsReady` on the counted route (every object's reference count is in the `m_rc` word of its block),
  `ArgumentsReady` for the roots a function may release, and `CountsFit` when
  [the read checker](../CertiLean/Runtime/Contract/ReadRoom.lean) needs room for
  increments before a release. This bound applies to the entry heap.
  Other premises include `OnceStatics.Warm` (every listed once cell is already filled), `ParametersShaped` and `HeapBelowNext` on the shaped
  route (the arguments have the shapes that `f.certified.shapes` claims, and the heap's addresses are below its
  allocation frontier), and `GroundStatics.Placed`. The README counts these functions apart from the ones at level (1)
  with no premise.
- **Literals.** Some results take `literalRefinement` (every literal step of the source primitives is a step of the
  concrete literal relation), which `Runtime.withConcreteLiteral_refines` shows satisfiable, and
  `Runtime.Lean64ImmediateNatContract` (`Lean.maxSmallNat + 1 = 2 ^ 63`), which the kernel cannot derive from the
  opaque `lean_max_small_nat`.

## Assumptions

An assumption is a hypothesis that stands in for a general proof we don't have yet. It is registered with
[`@[certilean_assumption]`](../CertiLean/Assumption.lean), which requires a docstring and a theorem that proves it
at some arguments, so it can be satisfied. It is never an axiom: the axiom audit is unchanged, and every theorem
that relies on one states it. certify lists the assumptions of each claim, also those inside the definitions that the
claim names, through any depth (the JSON field `assumptions`, the report line `assumption:`), and the census counts
those functions apart, as green under assumptions. Each assumption covers a whole class of constructs, so proving it
removes it from every claim at once. Fixpoint equations of `partial` definitions, the purity of pointer equality and
the determinism of concurrent code are never assumed.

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

## What holds for one example

- **Level (2)** is stated only at the source model (`Source.Claim`, `Tactic.Readback.CertiLeanEq`), for a few recorded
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
  [publication chain](../CertiLean/EndToEnd/Closing/Pack/Chain.lean) runs, from initial memory, the initializers that
  the cell of a getter depends on, in an order of their dependency graph (each after the cells it reads), and then
  the getter. It does not establish correctness of whole modules or concurrent lock acquisition.
- Memory safety. The ownership lifts of `Source.Ownership` are conditional, and no level-(3) claim or certify route
  rests on the ownership checker, so the checker is not trusted either.
- certify's size limit (`Tactic.Certify.Size.maxChain`, a chain of at most 300 `let`s on one path) is a measured
  resource heuristic, not a guarantee that a function under it certifies within a time or memory budget.

## What is trusted

Each item is assumed, not proved, by the results above.

- **Lean's kernel and three axioms.** The kernel of Lean 4.37.0 checks every theorem of the library and of the
  assembly package, and the only axioms they use are `propext`, `Classical.choice` and `Quot.sound`
  (`Tactic.Axioms.defaultAllowed`, checked by `audit/Axioms.lean` for every constant under `CertiLean` in the
  library and in the tests it imports, and in the build of the package by `#assert_axioms` in `CertiLean.Axioms`,
  for H1, the headline forms, the `computes` forms and `computesEvery`). A few other tests declare axioms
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
  form (`CertiLean/ToClight/Ground.lean`).
- **The transcribed header bodies.** Bodies such as `OnceHeaderClight.onceFunction`, the Clight form of `lean_obj_once`
  from Lean 4.37.0's `lean.h` (lines 3821-3826), are transcribed by hand.
- **The runtime contracts.** Each external C function that a proved run calls enters as a named relation of a runtime
  layer (`IsScalarRuntimeLayer.Call`, `ConstructorRuntimeLayer.Call`, `RefCountRuntimeLayer.Call`,
  `OnceColdRuntimeLayer.Call`, `ImportRuntimeLayer.Call`, `StringDataRuntimeLayer.Call`, `Contract.layerRegistry` and
  others). Each is a specification of Lean's C runtime, not a proof about its code. A theorem at every runtime
  interface uses none. The contracts of compiled C++ functions of the runtime are recorded as contract rows
  (`contract_row`), each with a model implementation that meets it. The rows of `lean_string_memcmp`,
  `lean_string_memcmp_lt` and `lean_string_memcmp_compare` ([StringMemcmp](../CertiLean/Runtime/Contract/StringMemcmp.lean))
  follow [Lean 4.37's code](https://github.com/leanprover/lean4/blob/v4.37.0/src/runtime/object.cpp#L2609-L2634),
  which calls `memcmp` on the data bytes of two strings at the unboxed start positions for the unboxed length.
  Their result is a `uint8_t` code of the byte comparison: 1 if the slices are equal and 0 otherwise
  for `lean_string_memcmp`, 1 if the first is smaller and 0 otherwise for `_lt`, and 0, 1, 2 for smaller, equal,
  greater for `_compare`; memory is unchanged. They are stated only where both slices fit in their strings, as the
  proof arguments of the Lean functions require. The C function of `StringDataRuntimeLayer.Call`,
  `lean_string_data`, exists only in Lean 4.35 (`lean.h:1460` there); the `lean.h` and the runtime library of Lean
  4.37 have no such function, so the layer models the Lean 4.35 runtime only
  (`CertiLean/Source/Claim/StringData.lean`). The cold path of `OnceColdRuntimeLayer.Call` marks the initializer's
  value with the walk `MarkPersistentMemoryStep` (`CertiLean/Simulation/Concrete/Body/OnceMark.lean`), transcribed from
  `lean_mark_persistent` in Lean 4.37's `object.cpp`: its rules cover tagged values, objects already marked,
  constructors, closures, arrays, scalar arrays, strings and big numbers, and none covers thunks, tasks, promises,
  references, external objects or arrays of structures.
  The contract of `lean_string_hash` (`Contract.StringHash`) states its result as
  `ToClight.stringHash`, MurmurHash64A of the UTF-8 bytes with seed 11, the hash that the ground values of `Name`
  literals store; trusted is that the runtime's C++ `hash_str` computes this model, which no proof covers and which
  `CertiLeanTest.Program.NameHash` checks against the compiled `String.hash` on strings of every byte length from 0
  to 17, ASCII and not.
- **The certify tool.** The kernel checks every certificate, and certify replays in the kernel every declaration of the
  module that a certificate depends on (`replayClosure`). Computed outside the kernel and trusted: the impure LCNF of
  certify's own run of Lean's compiler (`compileControlled`), the argument types and type tables of the claims under
  the assumption on the arguments (from that declaration, its source types and the compiler's layouts), the bridge
  check, the list of reported functions, the statement comparison of the verdict, and the report's trusted-base
  lines, premise lines and level labels. A function `f` with `@[implemented_by g]` and no `@[extern]` is reported with
  the level-(1) claims of `g` (the end of the chain) and without level (3) (`replaceImplemented`). This trusts that the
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
