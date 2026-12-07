# What is proved and what is trusted

The theorems of this repository hold for stated programs and under stated premises, and they rest on a few things that
no proof checks. Versions: Lean 4.35.0 (`lean-toolchain`), CompCert 3.18 (tag v3.18) for the transcribed Clight
semantics, Rocq 9.2.0 for the bridge in `audit/bridge`, and CompCert4Lean at commit 0aeaf3278af8, a Lean port of
CompCert 3.17, for the CertiLean package.

## The pipeline

```text
Lean definition
  -> impure LCNF                 Lean's compiler (not verified here)
  -> C text                      EmitC.Direct, which the kernel can evaluate, compared at build time
                                 with the text of Lean's own emitCForDecls
  -> Clight program              ToClight, with the parts of lean.h it needs (Runtime/Header)
  -> Clight execution            CompCert/V318 (Concrete.clightModel)
  -> CompCert assembly           in Rocq (audit/bridge) and in Lean (CertiLean/), under premises
```

The library's theorems end at the Clight execution. At level (1) their source side is our semantics `Exec` of the
impure LCNF body that Lean's compiler stored, at level (3) it is the Lean definition itself, and their target side is
the Clight function in `Concrete.clightModel`. The CertiLean package carries them on to the x86-64 assembly that
CompCert4Lean compiles: `CertiLean.computes` from a function's level-(3) theorem, and `CertiLean.headline` from the
entry check's run of a `main` that calls one function at fixed arguments (`EndToEnd.EntryCheck.check_sound`). The
agreement of our Clight semantics with CompCert4Lean's that both use (H1, `ClightAgrees`) is proved for every checked
program (`CertiLean/README.md`).

## What is proved for every function that certify accepts

`certify_codegen f`, and `lake exe certify <Module>` for every function of a module, records `f`'s impure LCNF, prints
its C with `Direct`, lowers it to Clight and tries its routes in turn. Each route rests on general theorems, proved once
for every program that meets the route's conditions. certify checks those conditions on `f` by kernel evaluation and
states `f`'s theorems as instances. The kernel checks each instance, and `#assert_axioms` checks that it uses only
`propext`, `Classical.choice` and `Quot.sound`. A theorem `f.codegen.*` is about the one function `f`. Nothing is
claimed about a function that certify rejects, and its report gives the phase and the reason.

The theorems, by claim level (`LeanCodegen/Source/Claim.lean`):

- `f.codegen.refines`, level (1), `EndToEnd.Refines` and its variants: every execution of the stored impure LCNF body
  is matched by Clight steps of the lowered function, ending in a related state. It does not mention the Lean
  definition `f`, and it is vacuous on inputs where the body has no execution.
- `f.codegen.computes`, on the call route instead of `refines`: from every memory, some finite run of the call on the
  words of the arguments returns the word of `f a`, in a memory that keeps every existing block
  (`Runtime.Header.Inline.Computes`). It is an existential statement, says nothing about the other runs, and is not
  counted at level (1).
- `f.codegen.returns`, when every way through the body returns a scalar: from every memory and continuation of every
  runtime interface, some run of the call returns the scalar that the body computes (`EndToEnd.Returns`, also an
  existential statement).
- `f.codegen.total`, level (3), `Source.Claim.TotalCorrect`: every run from a represented input terminates, and its
  result represents `f a`. Level (3) implies level (2) (`TotalCorrect.partialCorrect`). certify states it for
  functions whose parameters and result are scalars (`Bool`, `UInt8` to `USize`, `Char`, enumerations and one-field
  structures of these), and for a few other shapes, such as `lean_box(0)` of a type with one value or a constructor
  that the module route reads from the final memory.

certify states nothing at level (2), partial correctness against a specification (`Source.Claim.PartialCorrect`).

Each theorem holds in a runtime scope, which the report names (the JSON fields `level1Scope` and, for
`f.codegen.total`, `level3Scope`). `Concrete.clightModel` fixes every C operation and leaves only the external calls to
a `Concrete.Runtime.Interface`. The widest scope is every runtime interface, so the theorem holds whatever the external
functions do. Narrower scopes are the runtime `IsScalarRuntimeLayer.extend base` for every `base`, the runtimes
`GeneratedRuntime base`, the one runtime `EndToEnd.dispatcher` of the program, the program's initial memory only, or the
contracts assumed of the big-number functions.

## Premises

A premise is part of a theorem's statement. Nothing discharges it for you, and certify lists it.

- **At the entry.** Some routes state a premise about the state at the call (the report's field `premises`):
  `CountsReady` on the counted route (every object's reference count is in the `m_rc` word of its block),
  `OnceStatics.Warm` (every listed once cell is already filled), `ParametersShaped` and `HeapBelowNext` on the shaped
  route (the arguments have the shapes that `f.codegen.shapes` claims, and the heap's addresses are below its
  allocation frontier), and `GroundStatics.Placed`. The README counts these functions apart from the ones at level (1)
  with no premise.
- **Literals.** Some results take `literalRefinement` (every literal step of the source primitives is a step of the
  concrete literal relation), which `Runtime.withConcreteLiteral_refines` shows satisfiable, and
  `Runtime.Lean64ImmediateNatContract` (`Lean.maxSmallNat + 1 = 2 ^ 63`), which the kernel cannot derive from the
  opaque `lean_max_small_nat`.
- **In Rocq.** The runtime contracts of the Rocq theorems (`LeanRuntimeContracts`, `ModuleInitializerContracts`) are
  premises, and a script fails the bridge's check if one of them appears as an axiom.

## What holds for one example

- **Level (2)** is stated only at the source model (`Source.Claim`, `Tactic.Readback.CodegenEq`), for a few recorded
  programs, never at Clight.
- **Hand-written Clight theorems.** A few functions of `EndToEnd.Examples` and of the tests have hand-written
  theorems at Clight besides certify's, for example `identity_totalCorrect` in
  `tests/LeanCodegenTest/Readback/Claim.lean`.
- **Assembly, in Rocq.** `ReleaseMake.ReleaseAt(P, AB).release_at` (`audit/bridge/certify/params/release/ReleaseMake.v`)
  is one theorem over every program. From `Box` of the Lean run statement, a few checks that evaluate to `true` and
  the equation of the compiler `Make(P)`, it concludes that the assembly terminates with the entry's word and has no
  other behaviour. `Make(P)` is CompCert 3.18's compiler with its Parameters set to values recorded from `ccomp`, and
  a checked script (`audit/bridge/certify/artifact.sh`) compares its assembly with `ccomp`'s byte for byte. The
  theorem is instantiated at 15 example programs (`ReleaseRow_<M>.v` in the same directory, one program each), and
  each instance keeps only `Box` and `Archi.win64 = false` as premises. Rocq gets the Lean run statement but not its
  proof. Discharging `Box` needs the Rocq import of that proof's closure (`ReleaseBox_<M>.v`), which has not passed,
  so `Box` is open at all 15. `audit/bridge/README.md` has the details.

## What is not proved

- That the assembly a C compiler makes from the emitted C behaves as the Lean definition says, for any program,
  without premises. The library's theorems stop at our Clight model. The CertiLean package's theorems reach the
  assembly for programs without external calls and with an integer result, with the compile equation as a premise,
  and the Rocq theorems above keep `Box` open.
- That our Clight program is the one CompCert's front end builds from the C file. `ToClight` is our own lowering, no
  theorem relates the two, and they differ: CompCert's program has other bodies for some inline `lean.h` functions,
  or treats them as external. A call of a module function before its definition, as in a `mutual` block, is lowered
  with `cc_default`, while CompCert gives it `cc_unproto` and has no step for it.
- Anything about Lean's compiler passes up to impure LCNF, or about the binary that Lean's usual build makes with its
  own C compiler.
- The cold path of once cells (the results take `OnceStatics.Warm`), the ground statics at the final memory,
  closures, calls into another module, `Nat` values from `2 ^ 63` on, and whole modules with their initialization.
- Memory safety. The ownership lifts of `Source.Ownership` are conditional, and no level-(3) claim or certify route
  rests on the ownership checker, so the checker is not trusted either.
- certify's size limit (`Tactic.Codegen.Size.maxChain`, a chain of at most 300 `let`s on one path) is a measured
  resource heuristic, not a guarantee that a function under it certifies within a time or memory budget.

## What is trusted

Each item is assumed, not proved, by the results above.

- **Lean's kernel and three axioms.** The kernel of Lean 4.35.0 checks every theorem of the library and of the
  CertiLean package, and the only axioms they use are `propext`, `Classical.choice` and `Quot.sound`
  (`Tactic.Axioms.defaultAllowed`, checked by `audit/Axioms.lean` for every constant under `LeanCodegen` in the
  library and in the tests it imports, and by `#print axioms CertiLean.headline`). A few other tests declare axioms
  or skip the kernel's check on purpose, to test that certify catches them. Values that compiled code proposes
  (`kernel_eval`) enter only with an equation that the kernel checks.
- **The source semantics.** `Exec` (`LeanCodegen/Impure/Semantics.lean`) and `Runtime.model`
  (`LeanCodegen/Runtime/Model.lean`) are our definition of what impure LCNF and Lean's runtime do. They are not
  checked against Lean's IR interpreter or its C runtime.
- **The CompCert 3.18 model.** `LeanCodegen/CompCert/V318` is written by hand after CompCert 3.18's Rocq sources, and
  each module names the file it follows (`NOTICE`). It is not imported from Rocq. The bridge re-checks its
  declarations in Rocq's kernel and proves parts of them equal or corresponding to CompCert's
  (`audit/bridge/README.md`).
- **The lowering to Clight.** `ToClight` stands in for CompCert's front end, and every Lean theorem is about its
  output, so the claim that this program is what the C text means is trusted.
- **Lean's compiler and its emitter, as they run.** The impure LCNF that Lean's compiler stores is taken as it is.
  The theorems are about `Direct`'s text, and the build compares it with the real `emitCForDecls` (`bridgeCheck`,
  `LeanCodegen/Tactic/Codegen/Bridge.lean`), so the comparison runs as compiled code, outside the kernel.
- **The adapted parts of `lean.h`.** `lean_is_scalar` tests the low bit of a pointer, which has no value in CompCert's
  C, so it is an external function with the relation `IsScalarRuntimeLayer.Call`. CompCert 3.18 rejects the static
  objects with flexible array members that Lean prints for ground declarations, so they are lowered from an adapted
  form (`LeanCodegen/ToClight/Ground.lean`).
- **The transcribed header bodies.** Bodies such as `OnceHeaderClight.onceFunction`, the Clight form of `lean_obj_once`
  from Lean 4.35.0's `lean.h`, are transcribed by hand.
- **The runtime contracts.** Each external C function that a proved run calls enters as a named relation of a runtime
  layer (`IsScalarRuntimeLayer.Call`, `ConstructorRuntimeLayer.Call`, `RefCountRuntimeLayer.Call`,
  `OnceColdRuntimeLayer.Call`, `ImportRuntimeLayer.Call`, `StringDataRuntimeLayer.Call`, `Contract.layerRegistry` and
  others). Each is a specification of Lean's C runtime, not a proof about its code. A theorem at every runtime
  interface uses none.
- **The certify tool.** The kernel checks every certificate, and certify replays in the kernel every declaration of the
  module that a certificate depends on (`replayClosure`). Computed outside the kernel and trusted: the impure LCNF of
  certify's own run of Lean's compiler (`compileControlled`), the bridge check, the list of reported functions, the
  statement comparison of the verdict, and the report's trusted-base lines, premise lines and level labels.
- **Untrusted modules.** The code of the module being certified runs in certify's process while it elaborates. certify
  imports the environment that checks the certificates before that code runs, so replacing .olean files does not
  change it. The module's code can still stop certify or print lines that look like report lines, and it is assumed to
  leave the memory of the process, certify's code included, as it is. The plain report states this on its second line
  (`threatModelLine`).
- **After Clight, for the Rocq theorems.** CompCert 3.18's Rocq development with its Parameters
  `external_functions_sem` and `inline_assembly_sem`, and, for a theorem that applies CompCert's correctness proof,
  the compiler's own Parameters and the axioms of that proof (`audit/bridge/frontend/compiler-statement.txt`).
  `Archi.win64 = false`: CompCert declares `win64` as a Parameter with no equation, and its value is fixed by building
  `ccomp` for x86_64 Linux. The printing of the assembly, the
  assembler and the linker, which CompCert does not verify either, and the artifact check that ties the assembly to
  `ccomp`'s output. When the C file itself goes through `ccomp`, CompCert's front end before Clight (preprocessor,
  parser, elaborator and C2C), which CompCert does not verify.
- **After Clight, for `CertiLean.headline`.** CompCert4Lean at commit 0aeaf3278af8 with the changes of
  `CertiLean/PORTING.md`: its Clight semantics and its x86-64 assembly semantics, taken as what the programs mean.
  Lean's kernel checks its proofs, with the three axioms. The compile equation is a premise of the theorems, as in
  CompCert's own. The printing of the assembly, the assembler and the linker are not verified.
- **The Rocq bridge.** lean4export, which writes the Lean declarations, and rocq-lean-import with its patches
  (`audit/bridge/patches`), whose translation of Lean's primitives is trusted. Rocq 9.2.0's kernel with definitional
  UIP and an unsafe universe hierarchy for eleven imported Lean `Prop` inductives, which Rocq would otherwise squash.
  Lean's three axioms as imported, and Rocq's real-number axioms with `classic` and `functional_extensionality_dep`,
  which CompCert's floats use. The exact list, one line and one reason per item, is
  `audit/bridge/compose/trusted-assumptions.txt`. No Lean theorem rests on the bridge.
- **The CompCert-side checks.** `audit/compcert` proves facts in Rocq about CompCert 3.18's Clight: the `lean.h`
  constants and object tags, the runtime-helper contracts and the allocator model. `audit/fixtures` compares our Lean
  models of `lean.h` functions, ground statics and object layouts with `clightgen` and `ccomp` output. Both trust the
  same CompCert tree and Rocq kernel as the bridge, and the fixtures also trust `clightgen`. No Lean theorem rests on
  them.
