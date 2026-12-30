/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Base.Dropped
public meta import CertiLean.EndToEnd.Closing.Ground.Functions
public meta import CertiLean.EndToEnd.Evaluation
public meta import CertiLean.Program.Ground.Name
public meta import CertiLean.Program.Ground.Represents
public meta import CertiLean.Program.Ground.Shapes
public meta import CertiLean.Simulation.Ground.SourceCalls
public meta import CertiLean.ToClight.Identifier

public import CertiLean.Base.Dropped
public import CertiLean.Contract.FilteredInput
public import CertiLean.EndToEnd.Closing.Ground.Functions
public import CertiLean.EndToEnd.EntryCheck.Render
public import CertiLean.EndToEnd.Evaluation
public import CertiLean.Program.Ground.Layout
public import CertiLean.Program.Ground.Shapes
public import CertiLean.Simulation.Ground.Refines
public import CertiLean.Tactic.Certify.EntryTarget
public import CertiLean.Tactic.Certify.GroundReader
public import CertiLean.Tactic.Certify.Record
public import CertiLean.Tactic.Certify.Reuse
public import CertiLean.ToClight.Identifier

/-!
# The ground route

A simple ground declaration `x` of Lean 4.37 has no C function: Lean's `emitGroundDecl` prints
static objects and a pointer global `l_x` to one of them. `certify_ground x y ...` records
`x y ...` together (`x.certified.record`), runs `certify`'s bridge check on the recording
(`bridgeCheck`, phase B of `certify`: the recorded compiler output, preparation run and
environment answers against the real ones, and the C text of the recording against Lean 4.37's
`EmitC` output for the module) and fails with its reason when they differ, evaluates the pipeline
on the recording under `Config.lp64InlineClosure` with the kernel, and adds, for each of
`x y ...`:

* `x.certified.groundRead`: the reader `ToClight.pointerGroundValue?` reads the value `V` (a
  `ToClight.GroundValue` literal, computed by the interpreter and checked by the kernel) from the
  pointer global of `x` among the items of the certified translation unit at the indices of the
  global definitions that the reader reaches from it (`groundIndices`), or among all its items
  when that read fails; with two such targets or more, at the union `U` of their indices, from
  `ToClight.pointerGroundValue?_eq_shapeValue?` and the shared theorems below, so the kernel
  decodes each static object of `U` once for all the targets;
* `x.certified.groundSource`, when `ToClight.groundOf?` reads `V` from the impure body of `x` with
  the calls answered by the declarations before it (`ToClight.groundTable` of the declarations of
  the recording) and `ToClight.groundNamesCheck` holds on them (the shared theorem
  `groundNames`): `∀ globals, ToClight.GroundSource globals P x V F`, where `P` is the list of the
  declarations of the recording and `F` the map of the functions of the closures of the values
  read (`groundFunctionEntries`; `fun _ => none` when there is none), from
  `ToClight.groundSource_of_check`, checked by the kernel: when `globals` gives every function of
  `F` its arity (`ToClight.FunctionsAgree`), every run of the body of `x` in the closed source
  semantics of `P` returns a value that is `V` in its final heap (see below);
* `x.certified.groundRefines`, with `x.certified.groundSource`: `∀ globals, ToClight.GroundRefines
  (Certificate.program c) l_x globals P x F`, where `c` is `x.certified.groundCertificate` and `l_x`
  the pointer global of `x`: the block of `l_x` in the initial memory of the program holds a word
  that represents a value that every run of the body of `x` returns, from
  `ToClight.GroundRefines.of_source` (the read of `x.certified.ground` and `x.certified.groundSource`);
* `x.certified.groundLayout`, when the type of `x` has a `ToClight.GroundLayout` instance:
  `GroundLayout.layout x = V`, by `rfl`, checked by the kernel (see below);
* `x.certified.ground`: `initialMemory P = some memory`, where `P` is the program of the
  complete-program certificate `x.certified.groundCertificate` (`Program.assembled` of the prelude
  and the lowering of the evaluation, under `Config.lp64InlineClosure`), and in `memory` the
  block of the pointer global of `x` holds at offset 0 a word that represents
  `GroundLayout.layout x` when `x.certified.groundLayout` exists, and `V` otherwise
  (`Global.GroundRepresents`), from `Certificate.pointerGroundValue?_represents`.

The shared declarations are `x.certified.groundEvaluation` (with `groundEvaluation_eq`),
`groundValid`, `groundChecks`, `groundCertificate`, when some `x.certified.groundSource` needs
it, `groundNames`, and, when two targets or more have one, `groundTable`
(`ToClight.groundTable P F = T` for the literal table `T`, which the kernel then computes once
rather than once for each target), and, when two targets or more are read at their indices,
`groundShapes` (`(ToClight.shapeTable U, List.map (ToClight.pointerPosition? U) names) =
(S, positions)` for the literal list `S` of the decoded static objects and the position in `U` of
the static object of the pointer global of each target), for the first name `x`. When `F`
is not `fun _ => none` and `Closing.groundFunctionsCheck` accepts its entries on the function table
of the evaluation, the route also adds `groundFunctions`:
`∀ input : Closing.Input, input.recording = r → ToClight.FunctionsAgree F (bodyGlobals input.code
(Closing.lineArity input.directContext))`, where `r` is the recording, from
`Closing.Input.groundFunctionsAgree_of_valid`, checked by the kernel. So the premise of
`x.certified.groundSource` holds for the globals of the end-to-end claims of every input of the
recording. It adds `groundFunctions` with `verdict` too, and with `verdict` it fails, before the
kernel's work, when `F` is not `fun _ => none` and the check fails, so no claim that the route
gives a closure leaves that premise unproved at those globals. With `groundFunctions`, each
`x.certified.groundRefines` comes with `x.certified.groundClaim`:
`Closing.GroundClaim (Certificate.program c) l_x r P x F`: the refinement at every `globals` (so
its initial-memory fact needs no input of `r`), and the agreement of the globals of the end-to-end
claims of every input of `r` with `F`, so that at those globals the refinement has that premise
proved (`Closing.GroundClaim.at_input`), from `Closing.GroundClaim.of_refines`.

When some targets have values with closures and others do not, a target whose value has none
keeps the map `F = fun _ => none` that it has alone: its `x.certified.groundSource` and
`x.certified.groundRefines` hold at every `globals`, with no `x.certified.groundClaim`, so certifying
it beside other targets gives the same claim as certifying it alone. The shared declarations over
that map are `groundPlainNames` and `groundPlainTable` (as `groundNames` and `groundTable`, at
`fun _ => none`); the targets with closures use `F` as above.

## Claim level

`x.certified.ground` is a claim about the initial memory of the RECONSTRUCTED program, not about a
run: there is no Clight function to run. The kernel checks four things: the reader reads `V` from
the C of the recording, the text that the transparent emitter prints from it
(`x.certified.groundRead`); in the initial memory of the program assembled from that C, the static
object graph of `l_x` represents `V` (`x.certified.ground`); every run of the impure body of `x` in
the closed source semantics of the recording returns `V` (`x.certified.groundSource`, and with
`x.certified.ground` the refinement `x.certified.groundRefines`); and, for a type with a
`GroundLayout` instance, `V` is the layout of the value of `x` (`x.certified.groundLayout`, see "The
value of `x`").

What connects this C to the C that Lean emits is the bridge check, which the interpreter runs
before the route adds anything (by `certify_ground`, and by phase B of `certify` before phase S
runs the route): it compares the recorded C text with the output of Lean 4.37's
`emitCForDecls` for the module. No theorem depends on it.

`V` is an input: Lean's compiler computes it. Its closed-term analysis (`detectSimpleGround`,
Lean 4.37 `Compiler/LCNF/SimpleGroundExpr.lean`, with `ctorLayoutExt` for the layout and the
boxing of small scalars) stores a `SimpleGroundExpr` for `x` in the environment; the recording
holds that answer (`environment.simpleGroundExpr?`, which the bridge check compares with
`getSimpleGroundExpr`), and the transparent emitter prints it as the static objects that the
reader reads.

### The value of `x`

`x.certified.groundSource` relates `V` to the source semantics of `x` for every type, with no
`GroundLayout` instance: every run of the impure LCNF body of `x` in the closed source semantics
of the declarations `P` of the recording over the modeled externs, the source steps of the
`Array` externs, the modeled calls that build a `Name` and the source step of `ByteArray.mk`
(`Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.closeCallsAt globals P`, for
every `globals`),
from a state whose heap lies below its next address, returns a value that is `V` in
its final heap (`ToClight.GroundSource`). The theorem behind it, `ToClight.groundSource_of_check`,
holds for every program; the route checks its premises on `P` in the kernel: that `groundOf?`
reads `V` from the body (`groundTable P` gives `V` to `x`) and `groundNamesCheck P`. This is the
source level that the refinements of the other routes are stated against. The route adds no
`x.certified.groundSource` when `groundOf?` reads no value from the body or a different one, or
`groundNamesCheck P` fails.

When the type `α` of `x` has a `GroundLayout α` instance (`Program.Ground.Layout`), the route
checks, before it adds any declaration, that `GroundLayout.layout x = V` holds by `rfl` in the
kernel (`groundLayoutEquation?`: `Kernel.isDefEq`, which unfolds the definition `x`, the instance
and the literal `V`; no `decide`), fails when it does not, and adds the equation as
`x.certified.groundLayout`. `x.certified.ground` then states that the static object graph represents
`GroundLayout.layout x`: the value of the Lean definition `x`, in the layout the instances
specify. The instances are the trusted specification of Lean 4.37's object layout and are not
proved against `ctorLayoutExt`. Since `V` is read from the C that the bridge check compares with
Lean's `EmitC` output, an instance that disagrees with the compiler on `x` makes the check fail;
what stays trusted is that the instance is the encoding of the value (see `Program.Ground.Layout`,
"The trust point"). The instances of the library cover `Nat`, `String`, `Bool`, `Unit`, `UInt8`,
`UInt16`, `UInt64` and `Fin n` (in object positions), `Prod`, `Option`, `List` and `Array`, and
`GroundScalar` gives the scalar fields `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Bool` and `Char`
of a structure, whose instance a user writes with `ToClight.scalarArea`
(`CertiLeanTest.Program.GroundLayout` has structures of scalars, an enumeration and the
instances of the library). No simple ground declaration of Lean 4.37 has a `Char`, a `UInt32` or
an `Int` in an object position, so these have no `GroundLayout` instance.

When the type has no instance (a user structure without one, ...) or `x` has universe parameters,
there is no `x.certified.groundLayout`: that `V` is the layout of the value of the Lean term `x` is
not stated, and `x.certified.groundSource` is the claim on the value. Ground results are reported in
their own column and are not counted with total correctness.

A constant that has an `[init]` attribute has no ground claim: the reader reads no value for it,
and `certify_ground` fails with that reason. A byte array constant (`lean_sarray_object`) has
`x.certified.ground` (`GroundRepresents.byteArray`); its body pushes the boxed bytes on an empty
array and calls `ByteArray.mk` on it, which `groundOf?` reads (`ToClight.groundPushes?`), and the
source model's step of `ByteArray.mk` (`Source.Model.ByteArrayMkStep`) allocates the byte array
object, so it has `x.certified.groundSource` and `x.certified.groundRefines`. A closure constant
(`lean_closure_object`) has `x.certified.ground`; its body is a partial application of a function `f`
to ground locals, which `groundOf?` reads as the closure of the C name and arity of `f` in the
function table of the evaluation (`groundFunctionEntries`, the `m_fun` and `m_arity` that its C
writes), so it has `x.certified.groundSource` and `x.certified.groundRefines` at that map. An array
constant (`lean_array_object`) has `x.certified.ground` and, with the library's
`GroundLayout (Array α)`, `x.certified.groundLayout`; its body builds the array with `Array.mkEmpty`
and one `Array.push` per element, which `groundOf?` reads (`ToClight.groundPushes?`), so it has
`x.certified.groundSource` and `x.certified.groundRefines` as well.

`certifyRecorded` runs this route on a simple ground declaration first (`groundVerdict?`,
`Tactic.Certify.GroundVerdict`), and certifies it with `x.certified.groundRefines` when the route adds
it, or with `x.certified.groundClaim` (`Closing.GroundClaim`) when the route adds that one as well,
for a value with closures, together with `groundFunctions`. There the route runs with
`verdict` (`certifyGround`): it adds no `x.certified.ground` (`x.certified.groundRefines` proves that
memory fact itself). When the Lean layout equation is available, it also publishes the
source value in initial memory as `x.certified.groundValue`. When the static decoder recovers the
Lean definition, `x.certified.groundDecoded` gives its unique readback from the represented graph.
It stops before the kernel's work when it could not add
`x.certified.groundSource` (`groundSourceAgrees` or `ToClight.groundNamesCheck` fails, or `F` is not
`fun _ => none` and `Closing.groundFunctionsCheck` fails on it), so a declaration that it does not
certify costs no kernel check. Otherwise phase S rejects it; with the option
`certified.ground` (false by default), phase S runs the route again (`groundRejection`), and its
rejection names `x.certified.ground` or says why the route fails; `certilean` discards the
declarations of a rejected declaration, these included. `certify_ground` keeps them.

## Cost

All names in a single `certify_ground` command share the proof `groundEvaluation_eq`.
It uses the same kernel evaluation as function bodies, with separate phase equations
for large recordings. The remaining kernel time goes to `groundChecks`
(the rendering of the sections, and `Evaluation.globalsCheck`, which compares the numbers of the
identifiers on the evaluation with its identifiers given by their digits); and to each
`x.certified.groundRead`. Lean 4.37's `List.utf8Encode` already builds the byte array directly from
the encoded characters. A read decides, in the kernel, the equalities of `findGlobalDefinition?`,
which compares the UTF-8 bytes of the name it looks for with those of the names of the global
definitions before it, from the last byte (the statics of a module share the prefix of their
names), for the pointer global and for every static the read follows, and it decodes the
initializers. It reads from the items at the indices `groundIndices` computes at
elaboration time (the statics reachable from the pointer global), so the comparisons do not grow
with the number of globals of the module; only when that read fails does it read from all items.
Reading from a literal of the items of the unit is not cheaper. A reader whose steps take the
index of the static and whose name equalities are hypotheses closed by `rfl` (equal literals,
no decision) would decide none of them; it needs a new reader and a new proof of
`Certificate.groundValue?_represents`.

## Sharing the evaluation with `certilean`

Phase S rejects a simple ground declaration `x` from the compiled evaluation, before K, so that
the rejection costs no kernel evaluation: when the route runs there, `x.certified.evaluation`,
`evaluation_eq`, `valid` and `checks` do not exist yet, and the route adds its own
`groundEvaluation`, `groundValid` and `groundChecks`. Sharing would need the
ground branch of `selectBody` to run after K and the checks of `certifyRecordedCostingWithMembers` under
`Config.lp64InlineClosure` (its `object` branch), and the route to build `groundCertificate` from
`x.certified.valid` and `x.certified.checks` with `Config.lp64InlineClosureFacts` (the literal of
`evaluation_eq` passes through `Quote.quoteSourceIdentifiers`; the reads are about that literal).
`certilean x` records `x` alone (`recordingFor #[x]`), so for one declaration this moves
the evaluation from the route to K and saves none; an evaluation is saved only when one
recording holds several declarations, as in `certify_ground x y ...`.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Command Term Meta
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLean.EmitC.ToClight (GroundLayout GroundValue pointerGroundValue?)

open CertiLean.CompCert.V318.Concrete.Global (GroundRepresents initialMemory ofProgram)

deriving instance ToExpr for CertiLean.EmitC.ToClight.ShapeWord
deriving instance ToExpr for CertiLean.EmitC.ToClight.StaticShape

register_option certified.ground : Bool := {
  defValue := false
  descr := "say in the reason of phase S what the ground route (`certify_ground`) proves of a \
    simple ground declaration that it does not certify"
}

/-- The term of the literal `value`. -/
partial def groundValueSyntax : GroundValue → TermElabM Term
  | .boxed value => `(CertiLean.EmitC.ToClight.GroundValue.boxed $(quote value))
  | .string data => `(CertiLean.EmitC.ToClight.GroundValue.string $(quote data))
  | .constructor tag objects scalarWords => do
      let objects ← objects.toArray.mapM groundValueSyntax
      let scalarWords : Array Term := scalarWords.toArray.map fun word => quote word
      `(CertiLean.EmitC.ToClight.GroundValue.constructor $(quote tag) [$objects,*]
          [$scalarWords,*])
  | .array elements => do
      let elements ← elements.toArray.mapM groundValueSyntax
      `(CertiLean.EmitC.ToClight.GroundValue.array [$elements,*])
  | .closure function arity fixed => do
      let fixed ← fixed.toArray.mapM groundValueSyntax
      `(CertiLean.EmitC.ToClight.GroundValue.closure $(quote function) $(quote arity)
          [$fixed,*])
  | .byteArray bytes => do
      let bytes : Array Term := bytes.toArray.map fun byte => quote byte
      `(CertiLean.EmitC.ToClight.GroundValue.byteArray [$bytes,*])

/-- Elaborate `type` and `proof` and add the theorem `name`, checked synchronously. -/
def addGroundTheorem (name : Name) (type proof : Term) (doc : String) : TermElabM Unit := do
  let type ← withoutErrToSorry do
    let type ← elabType type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars type
  let value ← withDeclName name <| withOptions (Elab.async.set · false) <| withoutErrToSorry do
    let value ← elabTermEnsuringType proof type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value
  addDeclSync <| .thmDecl { name, levelParams := [], type, value }
  addDocStringCore name doc

/-- The C name of the pointer global of `x` in `evaluation`, or why `x` has no ground claim. -/
def groundCName (evaluation : Evaluation) (x : Name) : Except String String :=
  match evaluation.functions.lookup x with
  | some info =>
      if info.hasInitAttribute then
        .error s!"{x} has an [init] attribute: the module initializer sets its global \
          {info.declarationCName}, which has no static object"
      else if info.declarationMode == .simpleGround then .ok info.cName
      else .error s!"{x} is not a simple ground declaration"
  | none => .error s!"{x} is not in the function table of the evaluation"

/--
The names whose addresses the global definition `definition` holds, as the reader reads them:
the address of the initializer of a pointer global (`ToClight.constantWord`), and the addresses
among the words of a `lean_ctor_object`, `lean_array_object` or `lean_closure_object`
(`ToClight.GroundObject.ofInitializer?`).
-/
def groundAddresses (definition : Surface.GlobalDefinition) : List String :=
  let sizeOf := ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier
  let words : List ToClight.GroundWord := match definition.type, definition.initializer with
    | .pointer _, some (.expression value) => (ToClight.constantWord sizeOf value).toList
    | .named type, some initializer =>
        match ToClight.GroundObject.ofInitializer? sizeOf type initializer with
        | some (.constructor _ objects) => objects
        | some (.array _ _ _ elements) => elements
        | some (.closure _ _ _ _ objects) => objects
        | _ => []
    | _, _ => []
  words.filterMap fun
    | .address name => some name
    | .number _ => none

/--
The indices, in increasing order, of the global definitions among `items` that the reader can
reach from the pointer global `cName`: `cName` and, again and again, the global definitions named
by `groundAddresses` of one found. A read from the items at these indices searches them, not the
whole unit; Lean 4.37 names a static after the first declaration that uses it, so the statics of a
value need not be named after `cName`.
-/
def groundIndices (items : List Surface.ExternalItem) (cName : String) : List Nat :=
  let definitions := items.zipIdx.filterMap fun
    | (.globalDefinition definition, index) => some (definition, index)
    | _ => none
  let rec visit : Nat → List String → List Nat → List Nat
    | 0, _, found => found
    | _, [], found => found
    | fuel + 1, name :: pending, found =>
        match definitions.find? (·.1.name == name) with
        | some (definition, index) =>
            if found.contains index then visit fuel pending found
            else visit fuel (pending ++ groundAddresses definition) (index :: found)
        | none => visit fuel pending found
  let fuel := (definitions.map fun entry => (groundAddresses entry.1).length + 1).sum + 1
  (visit fuel [cName] []).mergeSort (· ≤ ·)

/-- The fuel of the reader on `evaluation`: one more than the number of items of its unit. -/
def groundFuel (evaluation : Evaluation) : Nat :=
  (evaluation.fileUnit Config.lp64InlineClosure).items.length + 1

/--
The value the reader reads from the pointer global `cName` of `evaluation`, or why it reads none.
-/
def groundValue (evaluation : Evaluation) (x : Name) (cName : String) :
    Except String GroundValue :=
  match pointerGroundValue? (evaluation.fileUnit Config.lp64InlineClosure).items
      (groundFuel evaluation) cName with
  | some value => .ok value
  | none => .error s!"the reader reads no ground value from {cName}, the global of {x}: its \
      static object graph has an object other than a ground string, constructor, array, closure or \
      byte array, or a field that is neither boxed nor an address"

/-- The `GroundValue` term of the literal `value`, elaborated. -/
def groundValueExpr (value : GroundValue) : TermElabM Expr := withoutErrToSorry do
  let value ← elabTerm (← groundValueSyntax value) (some (Lean.mkConst ``GroundValue))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/--
The equation `GroundLayout.layout x = V`, where `V` is the literal `value`, after the kernel has
checked it (`Kernel.isDefEq`, which unfolds `x`, the instance and `V`; no `decide`), or `none`
when `x` has universe parameters or its type has no `GroundLayout` instance. Fails when the kernel
does not check it: the value read from the C of the recording differs from the layout of the
value of `x`, or the kernel does not reduce the two to the same term.
-/
def groundLayoutEquation? (x : Name) (value : GroundValue) : TermElabM (Option Expr) := do
  let info ← getConstInfo x
  unless info.levelParams.isEmpty do return none
  let some layoutInstance ← synthInstance? (mkApp (Lean.mkConst ``GroundLayout) info.type)
    | return none
  let layout := mkApp3 (Lean.mkConst ``GroundLayout.layout) info.type
    (← instantiateMVars layoutInstance) (Lean.mkConst x)
  let valueE ← groundValueExpr value
  match Kernel.isDefEq (← getEnv) {} layout valueE with
  | .ok true => return some (← mkEq layout valueE)
  | .ok false => throwError "certify_ground: the value {repr value} that the reader reads from \
      the C of the recording for {x} is not GroundLayout.layout {x}, the layout of the value of \
      the definition: the kernel does not check their equation by rfl"
  | .error error => throwError "certify_ground: the kernel fails on \
      `GroundLayout.layout {x} = {repr value}`: {error.toMessageData {}}"

/--
Whether the ground table `table` gives `x` the value `value` (compared by `repr`). At
`table = ToClight.groundTable declarations functions`, which `certifyGround` computes once for all
its targets, this is the premise of `ToClight.groundSource_of_check` that the kernel checks for
`x.certified.groundSource`.
-/
def groundSourceAgrees (table : List (Name × GroundValue)) (x : Name) (value : GroundValue) :
    Bool :=
  match table.lookup x with
  | some found => reprStr found == reprStr value
  | none => false

/--
Why `ToClight.groundNamesCheck declarations functions` fails, or `none` when it holds: the names of
the declarations with a body named after an `Array` extern of the source steps or after a function
that builds a `Name` with a body that `ToClight.nameBodyCheck` rejects, and when there is none,
that two names of the declarations repeat or a name of their ground table is a modeled extern.
-/
def namesRejection? (declarations : List (Lean.Compiler.LCNF.Decl .impure))
    (functions : Name → Option (String × Nat)) : Option String :=
  if ToClight.groundNamesCheck declarations functions then none else
  let bodies := declarations.filterMap fun declaration =>
    match declaration.value with
    | .code body =>
        if ToClight.groundArrayNames.contains declaration.name ||
            (ToClight.nameOpNames.contains declaration.name &&
              !ToClight.nameBodyCheck declarations declaration body) then
          some declaration.name
        else none
    | .extern _ => none
  some <| if bodies.isEmpty then "two names of the recording repeat or a name of its ground \
      table is a modeled extern (ToClight.groundNamesCheck)"
    else s!"the bodies of {bodies} fail ToClight.groundNamesCheck: each is named after an \
      Array extern of the source steps, or after a function that builds a Name and is neither \
      stuck in the source steps nor builds the name of its strings (ToClight.nameBodyCheck)"

/-- The C functions of the closures of `value`, at every depth. -/
partial def groundClosureFunctions : GroundValue → List String
  | .boxed _ | .string _ => []
  | .constructor _ objects _ => objects.flatMap groundClosureFunctions
  | .array elements => elements.flatMap groundClosureFunctions
  | .closure function _ fixed => function :: fixed.flatMap groundClosureFunctions
  | .byteArray _ => []

/--
The entries `(f, cName, arity)` of the function table of `evaluation` whose C name is the C
function of a closure of `values`: `cName` is the C name of `f` and `arity` the number of its
parameters, which the C of a partial application of `f` writes in `m_fun` and `m_arity`. The
source reader gives a partial application of `f` the closure value at that C name and arity.
-/
def groundFunctionEntries (evaluation : Evaluation) (values : List GroundValue) :
    List (Name × String × Nat) :=
  let cNames := values.flatMap groundClosureFunctions
  evaluation.functions.entries.filterMap fun info =>
    if cNames.contains info.cName then
      some (info.signature.name, info.cName, info.signature.params.size)
    else none

/--
The map of `entries` (`fun name => entries.lookup name`), elaborated, or `fun _ => none` when
`entries` is empty: the `functions` argument of `ToClight.groundTable`, `ToClight.GroundSource` and
`ToClight.GroundRefines`.
-/
def groundFunctionsExpr (entries : List (Name × String × Nat)) : TermElabM Expr := do
  if entries.isEmpty then
    let prod := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``String)
      (Lean.mkConst ``Nat)
    return .lam `x (Lean.mkConst ``Name) (mkApp (Lean.mkConst ``Option.none [Level.zero]) prod)
      .default
  withoutErrToSorry do
    let entriesT ← exprToSyntax (toExpr entries)
    let functions ← elabTerm (← `(fun name : Lean.Name =>
      List.lookup name ($entriesT : List (Lean.Name × String × Nat)))) none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars functions

/--
Add the theorem `name : type := value` with the kernel check synchronous; `false`, with the
environment restored (`addDecl` keeps a rejected theorem as an axiom of its statement), when the
kernel rejects it.
-/
def addGroundTheoremIfChecked (name : Name) (type value : Expr) : TermElabM Bool := do
  attemptOr (limits := false) (do
    addDeclSync <| .thmDecl
      { name, levelParams := [], type, value }
    return true)
    fun error => do
      stepFails name error
      return false

/--
The ground route on the recording `recordName` (whose value is `recording`) for its declarations
`targets`: add the shared declarations and `x.certified.groundRead` and `x.certified.ground` for each
`x` of `targets` (see the module docstring), `x.certified.groundSource` when `groundSourceAgrees`
and `ToClight.groundNamesCheck` hold and the kernel checks it, and, when the type of `x` has a
`GroundLayout` instance, `x.certified.groundLayout`; return the names of the `x.certified.ground`.
Fails, before it adds a declaration, when a target has no ground claim or the kernel does not
check `GroundLayout.layout x = V` (`groundLayoutEquation?`).

With `verdict` (`groundVerdict?`, the route as a certificate), it also fails before it adds a
declaration when `x.certified.groundSource` cannot be added for some target (`groundSourceAgrees`
or `ToClight.groundNamesCheck` fails: the route would add no `x.certified.groundRefines`, and the
kernel's work would be lost; it checks this right after it reads the value of the target, before
the kernel checks `GroundLayout.layout x = V`), it adds no `x.certified.ground`
(`x.certified.groundRefines` proves the same memory fact itself), and it returns the names of the
`x.certified.groundRefines` it adds. It also fails before it adds a declaration when the values read
have closures and `Closing.groundFunctionsCheck` fails on their functions, so that no closure
claim lacks `groundFunctions`. A target whose value has no closures, beside targets whose
values have some, is read at the map `fun _ => none` (`groundPlainNames`, `groundPlainTable`), as
it is alone.
-/
def certifyGround (recordName : Name) (recording : Recording) (targets : Array Name)
    (verdict : Bool := false) : TermElabM (Array Name) := do
  let evaluation ← match evaluate Config.lp64InlineClosure recording with
    | .ok evaluation => pure evaluation
    | .error error => throwError "certify_ground: the evaluation fails: {repr error}"
  -- Whether the lowered definitions define a declaration of the header: the program is then assembled
  -- against the header without those declarations (`Evaluation.DefinedChecks`, `Evaluation.Valid.definedCertificate`).
  let defined := match Config.lp64InlineClosure.header with
    | .ok header => header.definitions.any
        (Program.definesDeclaration evaluation.lowered.definitions)
    | .error _ => false
  let fuel := groundFuel evaluation
  let items := (evaluation.fileUnit Config.lp64InlineClosure).items
  let declarations := recording.localDeclarations.toList
  let values ← targets.mapM fun x => do
    let cName ← match groundCName evaluation x with
      | .ok cName => pure cName
      | .error reason => throwError "certify_ground: {reason}"
    let value ← match groundValue evaluation x cName with
      | .ok value => pure value
      | .error reason => throwError "certify_ground: {reason}"
    let indices := groundIndices items cName
    let indexed := pointerGroundValue? (indices.filterMap (items[·]?)) fuel cName
    pure (x, cName, indexed.getD value, indices, indexed.isSome)
  let entries := groundFunctionEntries evaluation (values.toList.map (·.2.2.1))
  let functions : Name → Option (String × Nat) := fun name => entries.lookup name
  let functionsChecked := !entries.isEmpty &&
    CertiLean.EndToEnd.Closing.groundFunctionsCheck evaluation.functions entries
  if verdict && !entries.isEmpty && !functionsChecked then
    throwError "certify_ground: Closing.groundFunctionsCheck fails on the functions of the \
      closures of the values read: the route adds no groundFunctions, so the closure premise of \
      groundRefines would stay open"
  -- Beside targets whose values have closures, a target whose own value has none (`plain`) keeps
  -- the map `fun _ => none` it has alone, so its `groundRefines` holds at every `globals`: the
  -- shared theorems over that map are then `groundPlainNames` and `groundPlainTable`.
  let closing := values.toList.filterMap fun (x, _, value, _) =>
    if (groundFunctionEntries evaluation [value]).isEmpty then none else some x
  let mixed := !closing.isEmpty && closing.length < values.size
  let plain (x : Name) := mixed && !closing.contains x
  let noFunctions : Name → Option (String × Nat) := fun _ => none
  let namesRejection := if verdict then namesRejection? declarations functions else none
  let plainRejection := if verdict && mixed then namesRejection? declarations noFunctions else none
  -- The ground tables of the declarations, computed once: every target looks itself up in one.
  let sourceTable := ToClight.groundTable declarations functions
  let plainTable := if mixed then ToClight.groundTable declarations noFunctions else []
  let reads ← values.mapM fun (x, cName, value, indices, indexed) => do
    if let some reason := if plain x then plainRejection else namesRejection then
      throwError "certify_ground: {reason}: the route adds no {x}.certified.groundSource"
    if verdict && !groundSourceAgrees (if plain x then plainTable else sourceTable) x value then
      throwError "certify_ground: ToClight.groundOf? reads from the body of {x} no value that \
        ToClight.groundTable gives it and agrees with the value read from the C: the route adds \
        no {x}.certified.groundSource"
    -- The verdict also applies to a recording whose source constant could
    -- not be copied (for example an unsafe declaration). Such a proof
    -- compares the optimized body with the static graph only. If the source
    -- is present, a failed layout equation must still reject the claim.
    let layout ← if !verdict || (← getEnv).contains x then groundLayoutEquation? x value
      else pure none
    pure (x, cName, value, indices, indexed, layout)
  let ns := recordName.modifyBase Name.getPrefix
  let evaluationName := ns ++ `groundEvaluation
  let config := Lean.mkConst ``Config.lp64InlineClosure
  -- The pipeline was already evaluated for the reader. Quote that result and
  -- have the kernel check the same phases as for a function with a body.
  let equation := evaluationName.appendAfter "_eq"
  let checked := equation ++ `_proof_1
  let recordE := Lean.mkConst recordName
  let evaluationE := Lean.mkConst evaluationName
  discard <| checkOnceUsing (fun _ => return .ok (toExpr evaluation))
    evaluationName checked (Lean.mkConst ``Evaluation)
    (mkApp2 (Lean.mkConst ``evaluateInKernel) config recordE)
    s!"The evaluation of the pipeline under `Config.lp64InlineClosure` on \
      `{recordName}`, checked by the kernel in `{equation}`." (reported := equation)
  let proof := mkApp4 (Lean.mkConst ``evaluate_of_inKernel) config recordE evaluationE
    (Lean.mkConst checked)
  addDeclSync <| .thmDecl {
    name := equation, levelParams := [], type := ← inferType proof, value := proof }
  let validName := ns ++ `groundValid
  addDeclSync <| .thmDecl {
    name := validName, levelParams := []
    type := mkApp3 (Lean.mkConst ``Evaluation.Valid) config recordE evaluationE
    value := mkApp4 (Lean.mkConst ``evaluate_valid) config recordE evaluationE
      (Lean.mkConst (evaluationName.appendAfter "_eq")) }
  addDocStringCore validName s!"The stage facts of `{evaluationName}`."
  let checksName := ns ++ `groundChecks
  let validI := mkCIdent validName
  let evaluationI := mkCIdent evaluationName
  let recordI := mkCIdent recordName
  -- `own`, `disjoint` and `resolved` from `Evaluation.globalsCheck`, which compares the numbers
  -- of the identifiers, run by the kernel on the evaluation with its identifiers given by
  -- their digits.
  let (evaluationBits, evaluationBits_eq) ←
    Quote.unquoteSourceIdentifiers (← getConstInfo evaluationName).value!
  let renderEq ← withDeclName checksName <| withOptions (Elab.async.set · false) <|
      withoutErrToSorry do
    let type ← elabType (← `(($evaluationI).sections.render = ($recordI).initializationText))
    let value ← elabTermEnsuringType (← `(
      CertiLean.EndToEnd.EntryCheck.Render.render_eq_of_valid $validI)) type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value
  let trueRefl := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool)
    (Lean.mkConst ``Bool.true)
  let (checksType, checksValue) ← if defined then do
      let both := mkAppN (Lean.mkConst ``Evaluation.definedChecks_of_definedGlobalsTest_of_eq)
        #[config, Lean.mkConst ``Config.lp64InlineClosureFacts, recordE, evaluationE,
          evaluationBits, renderEq, evaluationBits_eq, trueRefl]
      let some (definedChecks, definesOnly) := (← inferType both).and?
        | throwError "certify_ground: the defined checks are not a conjunction"
      pure (definedChecks, mkApp3 (Lean.mkConst ``And.left) definedChecks definesOnly both)
    else
      pure (mkApp4 (Lean.mkConst ``Evaluation.Checks) config
          (Lean.mkConst ``Config.lp64InlineClosureFacts) recordE evaluationE,
        mkAppN (Lean.mkConst ``Evaluation.checks_of_globalsCheck_of_eq)
          #[config, Lean.mkConst ``Config.lp64InlineClosureFacts,
            Lean.mkConst ``lp64InlineClosureReservedNumbers, recordE, evaluationE, evaluationBits,
            Lean.mkConst ``lp64InlineClosureFacts_reservedNumbers, renderEq, evaluationBits_eq,
            trueRefl])
  addDeclSync <| .thmDecl {
    name := checksName, levelParams := [], type := checksType, value := checksValue }
  if defined then
    addDocStringCore checksName s!"The checks of `{evaluationName}` that `evaluate` does not \
      compute, against the header of `Config.lp64InlineClosure` without the declarations that \
      its lowered definitions define (`Evaluation.DefinedChecks`): its sections render to the \
      initialization text of `{recordName}`, and, from `Evaluation.definedGlobalsTest`, the \
      names of its lowered globals are distinct, the CompCert helpers and the filtered header \
      define none of them, and every direct call to a function whose prototype the lowering \
      drops names one of the assembled definitions."
  else addDocStringCore checksName s!"The checks of `{evaluationName}` that `evaluate` does not \
    compute: its sections render to the initialization text of `{recordName}`, and, from \
    `Evaluation.globalsCheck`, the names of its lowered globals are distinct, the CompCert \
    helpers and the header of `Config.lp64InlineClosure` define none of them, and every direct \
    call to a function whose prototype the lowering drops names one of the assembled \
    definitions."
  let certificateName := ns ++ `groundCertificate
  let certificate ← withoutErrToSorry do
    let certificate ← elabTerm (← if defined then
        `(CertiLean.EndToEnd.Evaluation.Valid.definedCertificate $validI
          CertiLean.EndToEnd.Config.lp64InlineClosureFacts $(mkCIdent checksName) rfl)
      else `(CertiLean.EndToEnd.Evaluation.Valid.programCertificate
        $validI CertiLean.EndToEnd.Config.lp64InlineClosureFacts $(mkCIdent checksName))) none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars certificate
  addDeclSync <| .defnDecl {
    name := certificateName, levelParams := [], type := ← inferType certificate
    value := certificate, hints := .regular 0, safety := .safe }
  modifyEnv (addNoncomputable · certificateName)
  addDocStringCore certificateName (if defined then
    s!"The complete-program certificate of `{evaluationName}` under \
      `Config.lp64InlineClosure`, assembled against its header without the declarations that the \
      lowered definitions define."
  else s!"The complete-program certificate of `{evaluationName}` under \
    `Config.lp64InlineClosure`.")
  let certificateI := mkCIdent certificateName
  let initialMemoryI := mkCIdent (if defined then
      ``CertiLean.EmitC.Program.Certificate.lp64_initialMemory_exists_withoutDefined
    else ``CertiLean.EmitC.Program.Certificate.lp64_initialMemory_exists)
  let declarationsE ← withoutErrToSorry do
    let declarations ← elabTerm (← `(($recordI).localDeclarations.toList)) none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars declarations
  -- The shared theorems over the map `functions` for the targets `members`, which look themselves
  -- up in `table`: `namesName`, and `tableName` when two of them or more have a source.
  let sharedOver (functions : Name → Option (String × Nat)) (functionsE : Expr)
      (table : List (Name × GroundValue)) (members : Name → Bool) (namesName tableName : Name) :
      TermElabM (Bool × Option Expr) := do
    let namesChecked ←
      if ToClight.groundNamesCheck declarations functions &&
          reads.any fun (x, _, value, _) => members x && groundSourceAgrees table x value then do
        let checked ← addGroundTheoremIfChecked namesName
          (mkApp3 (Lean.mkConst ``Eq [Level.one]) (Lean.mkConst ``Bool)
            (mkApp2 (Lean.mkConst ``ToClight.groundNamesCheck) declarationsE functionsE)
            (Lean.mkConst ``Bool.true))
          (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool)
            (Lean.mkConst ``Bool.true))
        if checked then
          addDocStringCore namesName s!"The names of the declarations of `{recordName}` are \
            distinct, no name of their ground table is a modeled extern, no declaration with a \
            body is named after an `Array` extern of the source steps, and every body named \
            after a function that builds a `Name` is stuck in the source steps or builds the name \
            of its strings (`ToClight.groundNamesCheck`), checked by the kernel."
        pure checked
      else pure false
    -- With two targets or more, the kernel computes `ToClight.groundTable` once, in the shared
    -- theorem `tableName`, and each `x.certified.groundSource` looks `x` up in its literal value.
    let sourcedCount := reads.foldl (init := 0) fun count (x, _, value, _) =>
      if members x && groundSourceAgrees table x value then count + 1 else count
    let table? ← if namesChecked && 2 ≤ sourcedCount then do
        let pairT := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``Name)
          (Lean.mkConst ``GroundValue)
        let literal ← table.foldrM
          (init := mkApp (Lean.mkConst ``List.nil [Level.zero]) pairT) fun (name, value) tail => do
            pure (mkApp3 (Lean.mkConst ``List.cons [Level.zero]) pairT
              (mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) (Lean.mkConst ``Name)
                (Lean.mkConst ``GroundValue) (toExpr name) (← groundValueExpr value)) tail)
        let tableE := mkApp2 (Lean.mkConst ``ToClight.groundTable) declarationsE functionsE
        if ← addGroundTheoremIfChecked tableName (← mkEq tableE literal) (← mkEqRefl tableE) then
          addDocStringCore tableName s!"The ground table of the declarations of `{recordName}` \
            (`ToClight.groundTable`), computed by the kernel once for the \
            `x.certified.groundSource` of the targets."
          pure (some literal)
        else pure none
      else pure none
    pure (namesChecked, table?)
  let functionsE ← groundFunctionsExpr entries
  let namesName := ns ++ `groundNames
  let tableName := ns ++ `groundTable
  let (namesChecked, table?) ← sharedOver functions functionsE sourceTable (!plain ·) namesName
    tableName
  let plainE ← groundFunctionsExpr []
  let plainNamesName := ns ++ `groundPlainNames
  let plainTableName := ns ++ `groundPlainTable
  let (plainChecked, plainTable?) ← if mixed then
      sharedOver noFunctions plainE plainTable plain plainNamesName plainTableName
    else pure (false, none)
  let functionsName := ns ++ `groundFunctions
  if functionsChecked then do
    let functionsT ← exprToSyntax functionsE
    addGroundTheorem functionsName
      (← `(∀ input : CertiLean.EndToEnd.Closing.Input, input.recording = $recordI →
        CertiLean.EmitC.ToClight.FunctionsAgree $functionsT
          (CertiLean.EndToEnd.bodyGlobals input.code
            (CertiLean.EndToEnd.Closing.lineArity input.directContext))))
      (← `(fun input same =>
        CertiLean.EndToEnd.Closing.Input.groundFunctionsAgree_of_valid input same $validI
          (by decide +kernel)))
      s!"The globals of the body of every input of `{recordName}`, at the arities of its emitter \
        context (`lineArity`, the globals of the end-to-end claims), give each closure function \
        of the values read the arity of the map of `groundSource` and `groundRefines` \
        (`ToClight.FunctionsAgree`): `Closing.groundFunctionsCheck` on the function table of \
        `{evaluationName}`, checked by the kernel, and \
        `Closing.Input.groundFunctionsAgree_of_valid` with `{validName}`."
  -- With two indexed reads or more, the kernel decodes the statics of all of them once, in the
  -- shared theorem `groundShapes` (`ToClight.shapeTable` and `ToClight.pointerPosition?` of the
  -- targets, in one theorem so that the kernel encodes each static name once), and each
  -- `x.certified.groundRead` walks the literal table.
  let shapesName := ns ++ `groundShapes
  let indexedReads := reads.filter fun (_, _, _, _, indexed, _) => indexed
  let unionIndices := indexedReads.foldl (init := ([] : List Nat)) fun union (_, _, _, indices, _) =>
    union ++ indices.filter (· ∉ union)
  let unionItems := unionIndices.filterMap (items[·]?)
  let positions := indexedReads.toList.map fun (_, cName, _) =>
    (cName, ToClight.pointerPosition? unionItems cName)
  let shapes? : Option (Term × Expr × Expr × List String) ←
    if 2 ≤ indexedReads.size && positions.all (·.2.isSome) then do
      let indicesT : Array Term := unionIndices.toArray.map fun index => quote index
      let unionT ← `(([$indicesT,*] : List Nat).filterMap fun index =>
          (CertiLean.EmitC.Program.Certificate.surfaceUnit $certificateI).items[index]?)
      let itemsT := mkApp (Lean.mkConst ``List [Level.zero])
        (Lean.mkConst ``CertiLean.EmitC.Surface.ExternalItem)
      let unionE ← withoutErrToSorry do
        let union ← elabTerm unionT (some itemsT)
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars union
      let tableE := mkApp (Lean.mkConst ``ToClight.shapeTable) unionE
      let literal := toExpr (ToClight.shapeTable unionItems)
      let natOptionT := mkApp (Lean.mkConst ``Option [Level.zero]) (Lean.mkConst ``Nat)
      let cNames := positions.map (·.1)
      let targetsE := mkApp3 (Lean.mkConst ``List.map [Level.zero, Level.zero])
        (Lean.mkConst ``String) natOptionT
        (mkApp (Lean.mkConst ``ToClight.pointerPosition?) unionE)
      let targetsE := mkApp targetsE (toExpr cNames)
      let positionsE := toExpr (positions.map (·.2))
      let shapesT := mkApp (Lean.mkConst ``List [Level.zero])
        (mkApp (Lean.mkConst ``Option [Level.zero]) (Lean.mkConst ``ToClight.StaticShape))
      let pairOf (table targets : Expr) := mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero])
        shapesT (mkApp (Lean.mkConst ``List [Level.zero]) natOptionT) table targets
      let pairE := pairOf tableE targetsE
      if ← addGroundTheoremIfChecked shapesName (← mkEq pairE (pairOf literal positionsE))
          (← mkEqRefl pairE) then
        addDocStringCore shapesName s!"The statics that the pointer globals of the ground \
          targets of `{recordName}` reach, decoded one level (`ToClight.shapeTable`), and the \
          positions among them of the statics that those pointer globals point to \
          (`ToClight.pointerPosition?`), computed by the kernel once for the \
          `x.certified.groundRead` of the targets."
        pure (some (unionT, unionE, literal, cNames))
      else pure none
    else pure none
  reads.filterMapM fun (x, cName, value, indices, indexed, equation?) => do
    let (functionsE, namesChecked, namesName, table?, tableName, sourceTable, entries,
        functionsChecked) :=
      if plain x then (plainE, plainChecked, plainNamesName, plainTable?, plainTableName,
        plainTable, [], false)
      else (functionsE, namesChecked, namesName, table?, tableName, sourceTable, entries,
        functionsChecked)
    let shaped := if indexed then shapes?.bind fun (unionT, unionE, literal, cNames) =>
        (cNames.idxOf? cName).map fun position => (unionT, unionE, literal, position) else none
    let (itemsT, subsetT, itemsDoc) ← if let some (unionT, _) := shaped then
        pure (unionT,
          ← `(fun _ member => CertiLean.EmitC.ToClight.mem_of_mem_filterMap_getElem? member),
          s!"the items at the indices {unionIndices} of")
      else if indexed then do
        let indicesT : Array Term := indices.toArray.map fun index => quote index
        pure (← `(([$indicesT,*] : List Nat).filterMap fun index =>
            (CertiLean.EmitC.Program.Certificate.surfaceUnit $certificateI).items[index]?),
          ← `(fun _ member => CertiLean.EmitC.ToClight.mem_of_mem_filterMap_getElem? member),
          s!"the items at the indices {indices} of")
      else pure (← `((CertiLean.EmitC.Program.Certificate.surfaceUnit $certificateI).items),
          ← `(fun _ member => member), "the items of")
    let valueT ← groundValueSyntax value
    let readName := x ++ `certified ++ `groundRead
    let readType ← withoutErrToSorry do
      let type ← elabType (← `(CertiLean.EmitC.ToClight.pointerGroundValue? $itemsT
        $(quote fuel) $(quote cName) = some $valueT))
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    let some (_, lhs, rhs) := readType.eq? | throwError "certify_ground: not an equation"
    -- From `groundShapes` when it exists: the read is
    -- `(pointerPosition? U c).bind (shapeValue? (shapeTable U) fuel)`
    -- (`pointerGroundValue?_eq_shapeValue?`), `pointerPosition? U c = some p` is entry `i` of
    -- the targets part of `groundShapes`, `shapeTable U` is its literal table, then `rfl` on the
    -- walk.
    let readProof ← match shaped with
      | some (_, unionE, literal, index) => do
          let natT := Lean.mkConst ``Nat
          let natOptionT := mkApp (Lean.mkConst ``Option [Level.zero]) natT
          let groundOptionT := mkApp (Lean.mkConst ``Option [Level.zero])
            (Lean.mkConst ``GroundValue)
          let cNameE := mkStrLit cName
          let some position := ToClight.pointerPosition? unionItems cName
            | throwError "certify_ground: no position"
          let positionE := mkNatLit position
          let targetE := mkApp2 (Lean.mkConst ``ToClight.pointerPosition?) unionE cNameE
          let fuelE := mkNatLit fuel
          let tableE := mkApp (Lean.mkConst ``ToClight.shapeTable) unionE
          let walkOf (table : Expr) := mkApp2 (Lean.mkConst ``ToClight.shapeValue?) table fuelE
          let bindOf (target table : Expr) :=
            mkApp4 (Lean.mkConst ``Option.bind [Level.zero, Level.zero]) natT
              (Lean.mkConst ``GroundValue) target (walkOf table)
          let step := mkApp3 (Lean.mkConst ``ToClight.pointerGroundValue?_eq_shapeValue?) unionE
            fuelE cNameE
          let shapesEq ← mkAppM ``Prod.mk.inj #[Lean.mkConst shapesName]
          let tableEq ← mkAppM ``And.left #[shapesEq]
          let targetsEq ← mkAppM ``And.right #[shapesEq]
          let some (_, targetsLhs, targetsRhs) := (← instantiateMVars (← inferType targetsEq)).eq?
            | throwError "certify_ground: groundShapes is not a pair of equations"
          let listT := mkApp (Lean.mkConst ``List [Level.zero]) natOptionT
          let entry := Lean.mkLambda `targets .default listT
            (mkApp2 (Lean.mkConst ``List.head? [Level.zero]) natOptionT
              (mkApp3 (Lean.mkConst ``List.drop [Level.zero]) natOptionT (mkNatLit index)
                (.bvar 0)))
          let positionSome := mkApp2 (Lean.mkConst ``Option.some [Level.zero]) natT positionE
          let entryEq := mkAppN (Lean.mkConst ``congrArg [Level.one, Level.one])
            #[listT, mkApp (Lean.mkConst ``Option [Level.zero]) natOptionT, targetsLhs,
              targetsRhs, entry, targetsEq]
          let targetEq := mkAppN (Lean.mkConst ``Option.some.inj [Level.zero])
            #[natOptionT, targetE, positionSome, entryEq]
          let listShapesT := mkApp (Lean.mkConst ``List [Level.zero])
            (mkApp (Lean.mkConst ``Option [Level.zero])
              (Lean.mkConst ``ToClight.StaticShape))
          -- `(target).bind (walk table) = (some p).bind (walk literal)` by `congr`.
          let targetStep := mkAppN (Lean.mkConst ``congrArg [Level.one, Level.one])
            #[natOptionT, groundOptionT, targetE, positionSome,
              Lean.mkLambda `target .default natOptionT (bindOf (.bvar 0) tableE), targetEq]
          let tableStep := mkAppN (Lean.mkConst ``congrArg [Level.one, Level.one])
            #[listShapesT, groundOptionT, tableE, literal,
              Lean.mkLambda `table .default listShapesT (bindOf positionSome (.bvar 0)),
              tableEq]
          let walked := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) groundOptionT rhs
          let trans (a b c : Expr) (ab bc : Expr) :=
            mkAppN (Lean.mkConst ``Eq.trans [Level.one]) #[groundOptionT, a, b, c, ab, bc]
          let middle := bindOf targetE tableE
          let afterTarget := bindOf positionSome tableE
          let afterTable := bindOf positionSome literal
          pure (trans lhs middle rhs step
            (trans middle afterTarget rhs targetStep
              (trans afterTarget afterTable rhs tableStep walked)))
      | none => mkEqRefl lhs
    addDeclSync <| .thmDecl {
      name := readName, levelParams := [], type := readType, value := readProof }
    addDocStringCore readName s!"The reader reads `{repr value}` from the pointer global \
      `{cName}` of `{x}` in {itemsDoc} the translation unit of `{certificateName}`, checked by \
      the kernel."
    let sourceName := x ++ `certified ++ `groundSource
    -- The globals at which `groundSource` and `groundRefines` hold: every `globals` without
    -- closure functions, else those that agree with their arities (`ToClight.FunctionsAgree`).
    let agreeDoc := if entries.isEmpty then "for every `globals`" else "for every `globals` \
      that gives each function of the map of the closure values read (`groundFunctionEntries`) \
      its arity, `ToClight.FunctionsAgree`; at other globals it says nothing"
    let sourced ← if namesChecked && groundSourceAgrees sourceTable x value then do
        let valueE ← groundValueExpr value
        let groundT := Lean.mkConst ``GroundValue
        let globalsT := Lean.mkConst ``CertiLean.GlobalInfo
        let optionT := mkApp (Lean.mkConst ``Option [Level.zero]) groundT
        let someE := mkApp2 (Lean.mkConst ``Option.some [Level.zero]) groundT valueE
        let refl := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) optionT someE
        -- From `groundTable` when it exists: `lookup x (groundTable P F) = lookup x T` by
        -- `congrArg`, then `lookup x T = some V` by `rfl` on the literal table `T`.
        let found ← match table? with
          | some literal => do
              let premise := mkAppN (Lean.mkConst ``ToClight.groundSource_of_check)
                #[functionsE, declarationsE, toExpr x, valueE, Lean.mkConst namesName]
              match (← instantiateMVars (← inferType premise)) with
              | .forallE _ foundType _ _ =>
                  match foundType.eq? with
                  | some (_, lhs, _) =>
                      let lookupE := lhs.appFn!
                      pure (mkAppN (Lean.mkConst ``Eq.trans [Level.one])
                        #[optionT, lhs, mkApp lookupE literal, someE,
                          ← mkCongrArg lookupE (Lean.mkConst tableName), refl])
                  | none => pure refl
              | _ => pure refl
          | none => pure refl
        let checked ← addGroundTheoremIfChecked sourceName
          (.forallE `globals globalsT
            (mkApp5 (Lean.mkConst ``ToClight.GroundSource) (.bvar 0) declarationsE (toExpr x)
              valueE functionsE) .default)
          (.lam `globals globalsT
            (mkAppN (Lean.mkConst ``ToClight.groundSource_of_check)
              #[functionsE, declarationsE, toExpr x, valueE, Lean.mkConst namesName, found,
                .bvar 0])
            .default)
        if checked then
          addDocStringCore sourceName s!"Every run of the impure body of `{x}` in the closed \
            source semantics of the declarations of `{recordName}` over the modeled externs, \
            the `Array` calls and the calls that build a `Name`, from a state whose heap lies \
            below its next address, returns a value that is `{repr value}` in its final heap, \
            the value `{readName}` reads from the C of the recording (`ToClight.GroundSource`, \
            {agreeDoc}): `ToClight.groundSource_of_check` with `{namesName}`, checked by the \
            kernel."
        pure checked
      else pure false
    let sourceDoc := if sourced then s!", which every run of the body of `{x}` in the closed \
      source semantics of the recording returns (`{sourceName}`)" else ""
    let layoutName := x ++ `certified ++ `groundLayout
    let (representedT, rewriteT, valueDoc) ← match equation? with
      | some equation => do
          addDeclSync <| .thmDecl {
            name := layoutName, levelParams := [], type := equation
            value := ← mkEqRefl equation.appFn!.appArg! }
          addDocStringCore layoutName s!"The layout of the value of `{x}` (`GroundLayout.layout`, \
            whose instances specify the object layout) is `{repr value}`, the value \
            `{readName}` reads from the C of the recording: `rfl`, checked by the kernel, which \
            unfolds `{x}`."
          pure (← `(CertiLean.EmitC.ToClight.GroundLayout.layout $(mkCIdent x)),
            ← `(tactic| rw [$(mkCIdent layoutName):ident]),
            s!"`GroundLayout.layout {x}`, the object layout of the value of the Lean definition \
              `{x}`, which is `{repr value}`, the value `{readName}` reads from the C of the \
              recording (`{layoutName}`, by `rfl`){sourceDoc}. That the instances of \
              `GroundLayout` and `GroundScalar` are the layout of Lean's compiler is not proved: \
              they are the specification (`Program.Ground.Layout`)")
      | none => pure (valueT, ← `(tactic| skip),
          if sourced then s!"`{repr value}`, the value `{readName}` reads from the C of the \
            recording{sourceDoc}"
          else s!"`{repr value}`, the value `{readName}` reads from the C of the recording. Not \
            proved: that `{repr value}` is the value of the Lean definition `{x}`, whose type has \
            no `GroundLayout` instance. It is an input, the closed term Lean's compiler stored \
            for `{x}` (`detectSimpleGround`), which the recording holds; see \
            `Tactic.Certify.Ground`")
    let groundName := x ++ `certified ++ (if verdict then `groundValue else `ground)
    let addValue : TermElabM Unit := do
      addGroundTheorem groundName
        (← `(∃ memory,
          initialMemory (CertiLean.EmitC.Program.Certificate.program $certificateI) =
              some memory ∧
            ∃ block word,
              (ofProgram (CertiLean.EmitC.Program.Certificate.program $certificateI)).findSymbol
                  (CertiLean.EmitC.LP64ClightContext.sourceIdentifier $(quote cName)) =
                some block ∧
              memory.load .int64 block 0 = some word ∧
              GroundRepresents memory
                (ofProgram (CertiLean.EmitC.Program.Certificate.program $certificateI)) word
                $representedT))
        (← `(by
          $rewriteT:tactic
          obtain ⟨memory, initialized⟩ :=
            $initialMemoryI $certificateI []
              CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
          exact ⟨memory, initialized,
            CertiLean.EmitC.Program.Certificate.pointerGroundValue?_represents $certificateI
              initialized $subsetT $(mkCIdent readName)⟩))
        s!"The initial memory of the reconstructed program of `{certificateName}` \
          (`Program.assembled` of the prelude and the lowering of `{evaluationName}`, the \
          evaluation of the recording under `Config.lp64InlineClosure`) exists, and in it the \
          block of the pointer global `{cName}` of `{x}` holds at offset 0 a word that \
          represents {valueDoc} (`GroundRepresents`). The bridge check, run by the interpreter \
          before this theorem was added, compared that C with Lean's `EmitC` output; no \
          theorem depends on it."
    if !verdict || equation?.isSome then addValue
    -- Decoding is optional. A deep graph may exhaust recursion during
    -- elaboration even when its refinement has a short proof. Roll back
    -- only this extra work, including an auxiliary representation theorem.
    if verdict && (← getEnv).contains x then
      let decoded := x ++ `certified.groundDecoded
      attemptOr (do
        if let .closure symbol arity [] := value then
          let [(target, _, size)] := groundFunctionEntries evaluation [value] | return ()
          unless size == arity && (← getEnv).contains target do return ()
          if equation?.isNone then addValue
          let cert := Lean.mkConst certificateName
          let program ← mkAppM ``CertiLean.EmitC.Program.Certificate.program #[cert]
          let read := mkApp2 (Lean.mkConst ``Cached.StaticHolds) program (mkStrLit cName)
          let proof ← entryTarget cert read (Lean.mkConst groundName) target symbol arity 0
            (← mkConstWithFreshMVarLevels target) (Lean.mkConst x)
          if ← addGroundTheoremIfChecked decoded (← inferType proof) proof then
            addDocStringCore decoded s!"The initial word at `{cName}` represents the function \
              `{target}` stored by `{x}`. Calling the function needs a separate proof."
          return ()
        let some decode ← groundDecoder? x rhs.appArg! | return ()
        if equation?.isNone then addValue
        let answer ← mkAppM ``Option.some #[Lean.mkConst x]
        -- Supply the graph and program explicitly. Inferring them by
        -- unification would decode the whole graph again in the elaborator.
        let ty ← inferType (Lean.mkConst x)
        let program ← mkAppM ``CertiLean.EmitC.Program.Certificate.program
          #[Lean.mkConst certificateName]
        let symbol := mkStrLit cName
        let result := mkAppN (Lean.mkConst ``Cached.StaticResult)
          #[ty, program, symbol, decode, Lean.mkConst x]
        let proof := mkAppN (Lean.mkConst ``Cached.StaticResult.of_graph)
          #[ty, program, symbol, rhs.appArg!, Lean.mkConst groundName, decode,
            Lean.mkConst x, ← mkEqRefl answer]
        if ← addGroundTheoremIfChecked decoded result proof then
          addDocStringCore decoded s!"The initial memory at `{cName}` represents a graph whose \
            complete readback is precisely `{x}`.")
        (fun error => do stepFails decoded error)
    if sourced then
      let refinesName := x ++ `certified ++ `groundRefines
      let functionsT ← exprToSyntax functionsE
      addGroundTheorem refinesName
        (← `(∀ globals : CertiLean.GlobalInfo,
          CertiLean.EmitC.ToClight.GroundRefines
            (CertiLean.EmitC.Program.Certificate.program $certificateI) $(quote cName) globals
            ($recordI).localDeclarations.toList $(quote x) $functionsT))
        (← `(fun globals => CertiLean.EmitC.ToClight.GroundRefines.of_source
          (by
            obtain ⟨memory, initialized⟩ :=
              $initialMemoryI $certificateI []
                CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
            exact ⟨memory, initialized,
              CertiLean.EmitC.Program.Certificate.pointerGroundValue?_represents $certificateI
                initialized $subsetT $(mkCIdent readName)⟩)
          ($(mkCIdent sourceName) globals)))
        s!"The pointer global `{cName}` of `{x}` refines the impure body of `{x}` \
          (`ToClight.GroundRefines`, {agreeDoc}): in the initial memory of the \
          reconstructed program of `{certificateName}` its block holds at offset 0 a word that \
          represents `{repr value}`, which every run of the body of `{x}` in the closed source \
          semantics of the declarations of `{recordName}` returns (`{readName}`, \
          `{sourceName}`, `ToClight.GroundRefines.of_source`)."
      if functionsChecked then
        let claimName := x ++ `certified ++ `groundClaim
        addGroundTheorem claimName
          (← `(CertiLean.EndToEnd.Closing.GroundClaim
            (CertiLean.EmitC.Program.Certificate.program $certificateI) $(quote cName) $recordI
            ($recordI).localDeclarations.toList $(quote x) $functionsT))
          (← `(CertiLean.EndToEnd.Closing.GroundClaim.of_refines $(mkCIdent refinesName)
            $(mkCIdent functionsName)))
          s!"`{refinesName}` at every `globals` (the initial-memory fact, with or without an \
            input of `{recordName}`), and, by `{functionsName}`, the globals of the end-to-end \
            claims of every input of `{recordName}` give the functions of its closures their \
            arities, so there it has no open premise (`Closing.GroundClaim.of_refines`)."
      if verdict then return some refinesName
    pure (if verdict then none else some groundName)

/--
The value the interpreter computes for the `Recording` constant `recordName` (as `certify`'s
`addRecorded` does), after `bridgeCheck` on it: fails with the bridge's reason when the recorded
compiler output, preparation run, environment answers or C text differ from what the real
compiler, environment and Lean 4.37's `EmitC` compute in the current module.
-/
def bridgedRecording (recordName : Name) : CoreM Recording := do
  let recording ← evalRecording recordName
  match ← bridgeCheck recording with
  | .ok () => pure recording
  | .error message => throwError "certify_ground: check_bridge {recordName}: {message}"

/--
The ground route of `certify_ground` on the `Recording` constant `recordName` for its
declarations `targets`: `bridgedRecording recordName`, then `certifyGround` on the recording.
Through `certify_ground` the constant is the recording `recordingFor` computes in the current
module, so the bridge check rejects it only when the transparent emitter's C text differs from
`EmitC`'s; `CertiLeanTest.Program.GroundBridge` checks the rejection on a tampered recording.
-/
def certifyGroundRecorded (recordName : Name) (targets : Array Name) :
    TermElabM (Array Name) := do
  certifyGround recordName (← bridgedRecording recordName) targets

/--
`certify_ground x y ...` records `x y ...` together as `x.certified.record`, runs the bridge check
of `certify` on the recording (`bridgedRecording`), and adds `x.certified.ground`,
`y.certified.ground`, ...: in the initial memory of the program reconstructed from the recording,
the pointer global of each points to a static object graph that represents the value the reader
reads from the C of the recording. When `ToClight.groundOf?` reads that value from the impure body
of `x` and the names of the recording pass `ToClight.groundNamesCheck`, the kernel checks that
every run of that body in the closed source semantics of the recording returns it
(`x.certified.groundSource`). When the type of `x` has a `GroundLayout` instance, the kernel checks
that this value is `GroundLayout.layout x` (`x.certified.groundLayout`), and `x.certified.ground`
states it for `GroundLayout.layout x`; otherwise, that the value is the layout of the value of the
Lean term `x` is not stated (see the module docstring of `Tactic.Certify.Ground`).
-/
syntax (name := certifyGroundCommand) "certify_ground " ident+ : command

/-- Elaborates `certify_ground x y ...`: resolves each name to one constant, adds their recording (`recordingFor`) as
the constant `x.certified.record` (`addRecordingConstant`), and runs `certifyGroundRecorded` on it for the resolved
names. -/
@[command_elab certifyGroundCommand] def elabCertifyGround : CommandElab := fun stx => do
  match stx with
  | `(certify_ground $ids*) =>
      liftTermElabM do
        let targets ← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
        let recordName ← addRecordingConstant (← recordingFor targets)
        discard <| certifyGroundRecorded recordName targets
  | _ => throwUnsupportedSyntax

/--
The reason of phase S for the simple ground declaration `x`, recorded in `recordName` (whose value
is `recording`, which phase B has checked with `bridgeCheck`): with the option `certified.ground`,
the ground route runs on the recording (`certifyGround`, unless `x.certified.ground` exists) and the
reason names `x.certified.ground`, which the kernel has checked, and says whether
`x.certified.groundLayout` and `x.certified.groundSource` exist, or says why the route fails; without
it, `reason`.
-/
def groundRejection (x recordName : Name) (recording : Recording) (reason : String) :
    TermElabM String := do
  unless certified.ground.get (← getOptions) do return reason
  let groundName := x ++ `certified ++ `ground
  let sourceName := x ++ `certified ++ `groundSource
  let claim (layout source : Bool) : String :=
    let sourceClaim := if source then s!"; every run of the body of {x} in the closed source \
      semantics of the recording returns the value read from the C ({sourceName})" else ""
    if layout then s!"in the initial memory of the program reconstructed from the recording, \
      the global points to a static object graph that represents GroundLayout.layout {x}, the \
      layout of the value of the Lean definition, which the kernel checked is the value read \
      from the C of the recording, which phase B compared with EmitC's (that the GroundLayout \
      instances are Lean's layout is not proved){sourceClaim}"
    else if source then s!"in the initial memory of the program reconstructed from the \
      recording, the global points to a static object graph that represents the value read from \
      the C of the recording, which phase B compared with EmitC's{sourceClaim}"
    else s!"in the initial memory of the program reconstructed from the recording, the global \
      points to a static object graph that represents the value read from the C of the \
      recording, which phase B compared with EmitC's (that this value is the value of the Lean \
      definition is not proved: its type has no GroundLayout instance)"
  let layoutName := x ++ `certified ++ `groundLayout
  let claimNow : TermElabM String := do
    let env ← getEnv
    pure (claim (env.contains layoutName) (env.contains sourceName))
  if (← getEnv).contains groundName then
    return s!"{reason}; {groundName} exists: {← claimNow}"
  try
    let names ← certifyGround recordName recording #[x]
    return s!"{reason}; the ground route checks {names.toList} with the kernel: \
      {← claimNow} (the rejection discards the declarations; certify_ground keeps them)"
  catch error =>
    return s!"{reason}; the ground route fails: {← error.toMessageData.toString}"

end CertiLean.Tactic.Certify
