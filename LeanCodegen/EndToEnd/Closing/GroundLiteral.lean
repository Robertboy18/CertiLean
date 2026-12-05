/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.Closing.GroundArguments

/-!
# The claim at the initial memory with the constructor literals of the statics, and the run

`GroundConstructorInitialRefines` states that the object at the address of each constructor static
is some uncounted constructor object with boxed object fields. For a static whose recorded
declaration binds literals and returns a constructor of them (the LCNF of a closed constructor term
`_closed_N`), this module names the tag and the payloads of that constructor and identifies the
object with them, and adds the run of a body that selects an arm by the tag of a parameter and
returns a static:

* `constructorLiteral?`: the tag and the payloads of the constructor that a declaration without
  parameter returns, when its body binds literals and returns a constructor of them;
* `Closing.Input.constructorLiteralCheck` and `Closing.Input.of_constructorLiteralCheck`: the
  kernel's check that the source object that `ToClight.flatConstructor?` reads from the global the
  pointer global of each static points to is the uncounted constructor object of the tag and the
  boxed payloads of `constructorLiteral?` of the recorded declaration of the static;
* `EmbeddedConstructorBlockRelation.of_preservesReadOnlyBlocks`: a memory that preserves the
  read-only blocks of a memory represents each constructor block without writable byte that the
  first represents;
* `RepresentsConstructor`, `RunsKeepConstructor`: a memory represents a constructor object at a
  block in every block embedding, and so does the final memory of every Clight run from a memory
  over a runtime whose external calls preserve the read-only blocks;
  `runsKeepConstructor_of_flatConstructor?`: the block of every flat constructor static in the
  initial memory, a `const` global (`Program.Certificate.flatConstructor?_notWritable`), is kept
  so; `RunsKeepConstructor.generatedRuntime`: at every generated runtime over a base whose
  external calls preserve the read-only blocks;
* `GroundConstructorInitialRuns`: `GroundConstructorInitialRefines` with the object of each static
  identified with the constructor literal of its declaration and kept by every run
  (`RunsKeepConstructor`), and the call of a body of `casesReturn?` on immediate arguments, which
  returns the pointer to the block of the address of the static of the selected arm
  (`GroundCallRefinesFrom.casesImmediates`) in a final memory that represents its object there;
* `GroundConstructorInitialRuns.groundConstructorInitialRefines`: it gives
  `GroundConstructorInitialRefines`;
* `Closing.Input.CalleeEntryReady.groundConstructorInitialRuns`: that claim for the tables of
  `Closing.Input.CalleeEntryReady.groundConstructorInitialRefines` whose statics pass
  `constructorLiteralCheck`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- **A constructor block without writable byte keeps its representation in every memory that
preserves the read-only blocks** (`Memory.State.PreservesReadOnlyBlocks`): the two memories agree
at the block, so they have the same tag, object fields and header words at it, and the block stays
below the frontier, which does not decrease. -/
theorem EmbeddedConstructorBlockRelation.of_preservesReadOnlyBlocks
    {sourceNext : SourceAddress} {targetNext : Block} {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext} {header : LeanCodegen.Runtime.Header}
    {objectFields : List SourceValue} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {earlier later : Memory.State} {block : Block}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields usizeFields scalarBytes
        earlier block)
    (notWritable : ∀ offset, earlier.hasPermission .current block offset .writable = false)
    (preservation : earlier.PreservesReadOnlyBlocks later) :
    EmbeddedConstructorBlockRelation ids embedding header objectFields usizeFields scalarBytes
      later block := by
  have agreement := preservation.agrees block relation.layout.validBlock notWritable
  exact {
    layout := {
      validBlock := by
        have valid := relation.layout.validBlock
        change block.toNat < earlier.nextBlock.toNat at valid
        change block.toNat < later.nextBlock.toNat
        exact Nat.lt_of_lt_of_le valid preservation.frontierMonotone
      tagFits := relation.layout.tagFits
      tagRead := by
        have tagRead := relation.layout.tagRead
        unfold Memory.dereference at tagRead ⊢
        rw [← agreement.dereferenceLocation]
        exact tagRead
      objectFieldRead := by
        intro index sourceValue field
        rcases relation.objectField field with ⟨targetValue, represented, read⟩
        refine ⟨targetValue, represented.representation, ?_⟩
        unfold Memory.dereference at read ⊢
        rw [← agreement.dereferenceLocation]
        exact read }
    objectFieldsAllocated := relation.objectFieldsAllocated
    headerRead := relation.headerRead.ofAgreesAt agreement }

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.EmitC.Program

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Global
open LeanCodegen.EmitC

/-- **The block of a flat constructor static has no writable byte in the initial memory**:
`ToClight.flatConstructor?` reads only a `const` `lean_ctor_object`
(`ToClight.persistentConstructor?_eq_some`), whose block has none
(`Certificate.hasPermission_writable_of_const`). -/
theorem Certificate.flatConstructor?_notWritable
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime LP64ClightContext.context
        header main)
    {memory : Memory.State} (initialized : initialMemory certificate.program = some memory)
    {name : String} {object : LeanCodegen.Runtime.HeapObject}
    (read : ToClight.flatConstructor? certificate.surfaceUnit.items name = some object)
    {block : Block}
    (symbol :
      (ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block) :
    ∀ offset, memory.hasPermission .current block offset .writable = false := by
  unfold ToClight.flatConstructor? at read
  cases persistent : ToClight.persistentConstructor? certificate.surfaceUnit.items name with
  | none => simp [persistent] at read
  | some pair =>
      obtain ⟨definition, _, member, name_eq, -, const_eq, -⟩ :=
        ToClight.persistentConstructor?_eq_some persistent
      obtain ⟨identifier, constBlock, identifier_eq, constSymbol, -, notWritable⟩ :=
        certificate.hasPermission_writable_of_const initialized member const_eq
      have sameIdentifier : identifier = LP64ClightContext.sourceIdentifier name := by
        rw [← name_eq]
        exact (Option.some.inj identifier_eq).symm
      rw [sameIdentifier, symbol] at constSymbol
      cases constSymbol
      exact notWritable

end LeanCodegen.EmitC.Program

namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.Source.Claim (Immediate)

/-- The tag and the payloads of the constructor that the impure declaration `declaration` returns
when it has no parameter and its body binds literals and returns a constructor of them, the LCNF
of a closed constructor term `_closed_N`: its bindings are natural number literals
(`let x := 3`, payload `3`), `UInt8`, `UInt16` and `UInt32` literals, the boxing of such a
literal (`let y := box x`, `lean_box` of the value, payload the value) and constructors without
field (`let x := ctor_1[Bool.true]`, payload the constructor index), then it binds a constructor
whose fields are object fields of these bindings and returns it (`let x := ctor_0[Prod.mk] y z;
return x`): the constructor index and the payloads of its fields. -/
def constructorLiteral? (declaration : Decl .impure) : Option (Nat × List Nat) :=
  if declaration.params.isEmpty then
    match declaration.value with
    | .code code => go [] code
    | _ => none
  else
    none
where
  /-- The constructor literal of the code `code` after bindings of the payloads `literals`. -/
  go (literals : List (Name × Nat)) : Code .impure → Option (Nat × List Nat)
    | .let binding next =>
        match binding.value, next with
        | .ctor info args _, .return result =>
            if binding.fvarId.name = result.name ∧ info.size = args.size ∧ info.usize = 0 ∧
                info.ssize = 0 then
              (args.toList.mapM fun (arg : Arg .impure) =>
                match arg with
                | .fvar fvarId => literals.lookup fvarId.name
                | _ => none).map fun payloads => (info.cidx, payloads)
            else
              none
        | .lit (.nat value), _ => go ((binding.fvarId.name, value) :: literals) next
        | .lit (.uint8 value), _ => go ((binding.fvarId.name, value.toNat) :: literals) next
        | .lit (.uint16 value), _ => go ((binding.fvarId.name, value.toNat) :: literals) next
        | .lit (.uint32 value), _ => go ((binding.fvarId.name, value.toNat) :: literals) next
        | .box (.const type []) fvarId _, _ =>
            if [``UInt8, ``UInt16, ``UInt32].contains type then
              match literals.lookup fvarId.name with
              | some value => go ((binding.fvarId.name, value) :: literals) next
              | none => none
            else
              none
        | .ctor info args _, _ =>
            if args.isEmpty ∧ info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 then
              go ((binding.fvarId.name, info.cidx) :: literals) next
            else
              none
        | _, _ => none
    | _ => none

/-- The source object of a constructor literal of the tag `tag` and the payloads `payloads`: an
uncounted constructor object with that tag, as many object fields as payloads (`m_other`), the
boxed payloads (`Value.tagged`) as object fields, and no `size_t` field and no scalar byte. -/
def constructorLiteralObject (tag : Nat) (payloads : List Nat) :
    LeanCodegen.Runtime.HeapObject where
  header := { references := .uncounted, tag := tag, other := payloads.length }
  payload := .constructor (payloads.map LeanCodegen.Runtime.Value.tagged) [] []

/-- Whether the source object `object` is `constructorLiteralObject tag payloads`. -/
def isConstructorLiteralObject (object : LeanCodegen.Runtime.HeapObject) (tag : Nat)
    (payloads : List Nat) : Bool :=
  match object with
  | ⟨⟨.uncounted, objectTag, other⟩, .constructor fields [] []⟩ =>
      decide (objectTag = tag) && decide (other = payloads.length) &&
        decide (fields = payloads.map LeanCodegen.Runtime.Value.tagged)
  | _ => false

/-- If `isConstructorLiteralObject object tag payloads` holds, then `object` is
`constructorLiteralObject tag payloads`. -/
theorem eq_of_isConstructorLiteralObject {object : LeanCodegen.Runtime.HeapObject} {tag : Nat}
    {payloads : List Nat} (checked : isConstructorLiteralObject object tag payloads = true) :
    object = constructorLiteralObject tag payloads := by
  unfold isConstructorLiteralObject at checked
  split at checked
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := checked
    rfl
  · cases checked

namespace Closing.Input

variable {input : Input}

/-- The kernel's check of the constructor literals of the ground statics `names` (each name with
the C name of its pointer global) of `input`: for each name, the pointer global points to a global
(`pointerTarget?`, among the items of the translation unit of `input.programCertificate`) that
`flatConstructor?` reads as a source object, and some recorded declaration of the name has a
constructor literal (`constructorLiteral?`) whose object (`constructorLiteralObject`) is that
source object. -/
noncomputable def constructorLiteralCheck (input : Input) (names : List (Name × String)) : Bool :=
  names.all fun entry =>
    match (ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2).bind
        (ToClight.flatConstructor? input.programCertificate.surfaceUnit.items) with
    | some object =>
        input.recording.internalized.declarations.toList.any fun static =>
          decide (static.name = entry.1) &&
            match constructorLiteral? static with
            | some (tag, payloads) => isConstructorLiteralObject object tag payloads
            | none => false
    | none => false

/-- `constructorLiteralCheck` is sound: the source object that `flatConstructor?` reads from the
global the pointer global of each name points to is the object of the constructor literal of some
recorded declaration of the name. -/
theorem of_constructorLiteralCheck {names : List (Name × String)}
    (checked : input.constructorLiteralCheck names = true) :
    ∀ entry ∈ names, ∀ {target object},
      ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 = some target →
      ToClight.flatConstructor? input.programCertificate.surfaceUnit.items target = some object →
      ∃ static ∈ input.recording.internalized.declarations.toList, static.name = entry.1 ∧
        ∃ tag payloads, constructorLiteral? static = some (tag, payloads) ∧
          object = constructorLiteralObject tag payloads := by
  intro entry member target object pointer read
  simp only [constructorLiteralCheck, List.all_eq_true] at checked
  have entryChecked := checked entry member
  rw [pointer, Option.bind_some, read] at entryChecked
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at entryChecked
  obtain ⟨static, staticMember, staticName, literal⟩ := entryChecked
  refine ⟨static, staticMember, staticName, ?_⟩
  split at literal
  · rename_i tag payloads found
    exact ⟨tag, payloads, found, eq_of_isConstructorLiteralObject literal⟩
  · cases literal

end Closing.Input

/-- The memory `memory` represents at the block `block` the constructor object `object`, in every
block embedding and with every projection-helper identifiers (`EmbeddedConstructorBlockRelation`
of the header and the fields of the object). -/
def RepresentsConstructor (memory : Memory.State) (block : Block)
    (object : LeanCodegen.Runtime.HeapObject) : Prop :=
  ∀ objectFields usizeFields scalarBytes,
    object.payload = .constructor objectFields usizeFields scalarBytes →
    ∀ (ids : ProjectionHeaderClight.Identifiers) {sourceNext : SourceAddress} {targetNext : Block}
      (embedding : BlockEmbedding sourceNext targetNext),
      EmbeddedConstructorBlockRelation ids embedding object.header objectFields usizeFields
        scalarBytes memory block

/-- Every Clight run of `program` from a state with memory `memory`, over a runtime whose external
calls preserve the read-only blocks (`Runtime.Interface.PreservesReadOnlyBlocks`), ends in a state
whose memory represents at the block `block` the constructor object `object`
(`RepresentsConstructor`). -/
def RunsKeepConstructor (program : CheckedProgram) (memory : Memory.State) (block : Block)
    (object : LeanCodegen.Runtime.HeapObject) : Prop :=
  ∀ runtime : Runtime.Interface, runtime.PreservesReadOnlyBlocks →
    ∀ (source target : ClightSemantics.State (clightModel program runtime))
      (traces : List (clightModel program runtime).Trace),
      source.memory = memory →
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        source traces target →
      RepresentsConstructor target.memory block object

/-- **Every run keeps the object of a flat constructor static.** In the initial memory of an LP64
complete-program certificate, the block of a constructor static that `ToClight.flatConstructor?`
reads as the source object `object` represents it
(`Program.Certificate.flatConstructor?_blockRelation`) and has no writable byte
(`Program.Certificate.flatConstructor?_notWritable`), so every Clight run of every program from
that memory over a runtime whose external calls preserve the read-only blocks ends in a memory
that represents it there (`EmbeddedConstructorBlockRelation.of_preservesReadOnlyBlocks`,
`ClightSemantics.Steps.preservesReadOnlyBlocks`). -/
theorem runsKeepConstructor_of_flatConstructor?
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output resolved runtime
        LP64ClightContext.context header main)
    {memory : Memory.State} (initialized : Global.initialMemory certificate.program = some memory)
    {name : String} {object : LeanCodegen.Runtime.HeapObject}
    (read : ToClight.flatConstructor? certificate.surfaceUnit.items name = some object)
    {block : Block}
    (symbol :
      (Global.ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (program : CheckedProgram) :
    RunsKeepConstructor program memory block object := by
  intro clightRuntime preserves source target traces memory_eq steps objectFields usizeFields
    scalarBytes payload ids _ _ embedding
  obtain ⟨objectBlock, objectSymbol, -, -, -, relation⟩ :=
    certificate.flatConstructor?_blockRelation initialized read
  rw [symbol] at objectSymbol
  cases objectSymbol
  have preservation := steps.preservesReadOnlyBlocks preserves
  rw [memory_eq] at preservation
  exact (relation objectFields usizeFields scalarBytes payload ids embedding
    ).of_preservesReadOnlyBlocks (certificate.flatConstructor?_notWritable initialized read symbol)
    preservation

/-- **The object that `RunsKeepConstructor` keeps is kept by every run over a generated runtime
whose base preserves the read-only blocks**: every Clight run of `program` from a state with
memory `memory` over `GeneratedRuntime base runtimeProgram ids`, for a base whose external calls
preserve the read-only blocks, ends in a memory that represents the object `object` at the block
`block` (`GeneratedRuntime.preservesReadOnlyBlocks`). -/
theorem RunsKeepConstructor.generatedRuntime {program : CheckedProgram} {memory : Memory.State}
    {block : Block} {object : LeanCodegen.Runtime.HeapObject}
    (keep : RunsKeepConstructor program memory block object) {base : Runtime.Interface}
    (preserves : base.PreservesReadOnlyBlocks) (runtimeProgram : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers)
    {source target :
      ClightSemantics.State (clightModel program (GeneratedRuntime base runtimeProgram ids))}
    {traces : List (clightModel program (GeneratedRuntime base runtimeProgram ids)).Trace}
    (memory_eq : source.memory = memory)
    (steps :
      ClightSemantics.Steps (clightModel program (GeneratedRuntime base runtimeProgram ids))
        (Clight1FunctionEntry program (GeneratedRuntime base runtimeProgram ids)) source traces
        target) :
    RepresentsConstructor target.memory block object :=
  keep _ (GeneratedRuntime.preservesReadOnlyBlocks preserves runtimeProgram ids) source target
    traces memory_eq steps

/--
The claim of a body that reads the constructor statics `pointers`, at the initial memory of the
program, with the constructor literal of every static and the run of a body that selects an arm by
the tag of a parameter and returns a static: `program` has an initial memory `memory`, and for some
source address of each name of `pointers`, some world `allocation` and some object at each source
address, with the pointer blocks of the table as the reserved set, the table is placed in `memory`
(`GroundStatics.Placed`), the pointer blocks are valid blocks of `memory`, the world avoids them
and its frontier is that of `memory`, the source state `GroundStatics.initialSourceOf` of these
objects at the source frontier of the world is in `AllocationStateRelation` with the world and
`memory` (so the block of the address of each constructor object represents it,
`EmbeddedConstructorBlockRelation`), the object at the address of each name of `pointers` is the
object (`constructorLiteralObject`) of the constructor literal (`constructorLiteral?`) of a
declaration of that name among `declarations`, every Clight run from `memory` over a runtime whose
external calls preserve the read-only blocks ends in a memory that represents that object at the
block of that address (`RunsKeepConstructor`), the Clight function `function` refines the body
`code` of `declaration` over the table from that world (`GroundCallRefinesFrom`), and when `code`
selects by the tag `tag` of the parameter at position `index` the arm that returns the static
`name` of `pointers` (`casesReturn?`), the call of `function` from `memory` on immediate arguments
of the parameter types that fit, whose argument at position `index` has the tag `tag` in every
state, returns to the caller the pointer to the block of the address of `name`, in a final memory
that represents the object at that address there (`RepresentsConstructor`).
-/
def GroundConstructorInitialRuns (program : CheckedProgram) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → LeanCodegen.Runtime.HeapObject),
      (GroundStatics.mk pointers address).Placed program.input
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory ∧
        (∀ block, (GroundStatics.mk pointers address).PointerBlock program.input block →
          memory.validBlock block) ∧
        allocation.embedding.Avoids
          ((GroundStatics.mk pointers address).PointerBlock program.input) ∧
        allocation.targetNext = memory.nextBlock ∧
        AllocationStateRelation dispatcherIds
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation
          (GroundStatics.initialSourceOf allocation.sourceNext objects) memory ∧
        (∀ entry ∈ pointers, ∃ static ∈ declarations, static.name = entry.1 ∧
          ∃ tag payloads, constructorLiteral? static = some (tag, payloads) ∧
            objects (address entry.1) = constructorLiteralObject tag payloads) ∧
        (∀ entry ∈ pointers, RunsKeepConstructor program memory
          (allocation.embedding.toBlock (address entry.1)) (objects (address entry.1))) ∧
        GroundCallRefinesFrom program ⟨pointers, address⟩
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
          function declaration code ∧
        ∀ {tag index : Nat} {name : Name},
          casesReturn? declaration.params.toList tag code = some (index, name) →
          ∀ {identifier : Clight.Ident}, (name, identifier) ∈ pointers →
          ∀ {arguments : List Immediate}, (∀ argument ∈ arguments, argument.Fits) →
          ParametersTyped declaration.params.toList (arguments.map Immediate.source) →
          ∀ {discriminant : Immediate}, arguments[index]? = some discriminant →
          (∀ state, discriminant.source.caseTag? state = some tag) →
          ∀ (caller : Clight.Function)
            (callerLocals :
              ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
            (callerTemps :
              ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
            (continuation :
              ClightSemantics.Continuation (clightModel program (dispatcher program)))
            (temporary : Clight.Ident),
            ∃ finalMemory traces,
              ClightSemantics.Steps (clightModel program (dispatcher program))
                (Clight1FunctionEntry program (dispatcher program))
                (.calling (.internal function) (arguments.map Immediate.clight)
                  (.call (some temporary) caller callerLocals callerTemps continuation) memory)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary
                    (.pointer (allocation.embedding.toBlock (address name)) Offset.zero))
                  finalMemory) ∧
              RepresentsConstructor finalMemory (allocation.embedding.toBlock (address name))
                (objects (address name))

/-- `GroundConstructorInitialRuns` gives `GroundConstructorInitialRefines`: the object of the
constructor literal of each static is an uncounted constructor object with boxed object fields and
no `size_t` field and no scalar byte. -/
theorem GroundConstructorInitialRuns.groundConstructorInitialRefines {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (runs : GroundConstructorInitialRuns program declarations pointers function declaration code) :
    GroundConstructorInitialRefines program pointers function declaration code := by
  obtain ⟨memory, initialized, address, allocation, objects, placed, valid, avoids, frontier,
    related, values, -, from_, -⟩ := runs
  refine ⟨memory, initialized, address, allocation, objects, placed, valid, avoids, frontier,
    related, fun entry member => ?_, from_⟩
  obtain ⟨-, -, -, tag, payloads, -, object_eq⟩ := values entry member
  rw [object_eq]
  exact ⟨rfl, payloads, rfl⟩

namespace Closing.Input

variable {input : Input}

/--
**The body of a declaration that reads constructor statics refines under its closed calls at
the initial memory of its program, from the source state that holds the constructor literals of
the statics, and its call returns the static of the arm its argument selects (claim level 1).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body, a table `pointers` of
ground statics that passes `groundTableCheck` and is the table of the names `names` with the LP64
identifiers of their C names, whose pointer globals pass `groundReadCheck` and point to constructor
statics that pass `ToClight.flatConstructorStatics` and `constructorLiteralCheck`, and the
certificate `bodyReady` of `groundCallRefines`, `GroundConstructorInitialRuns` holds at the
recorded declarations: the world, source addresses and objects are those of
`groundConstructorObjects`, so each object is the object of the constructor literal of the
recorded declaration of its static (`of_constructorLiteralCheck`); the block of the address of
each static is the block of the global its pointer global points to (`findSymbol_pointerTarget`),
so every run keeps its object (`runsKeepConstructor_of_flatConstructor?`); and the call runs by
`GroundCallRefinesFrom.casesImmediates` for the parameters of the declaration, which pass the
entry check of the callee route (`CalleeEntryReady.parametersReady`), over `dispatcher program`,
whose external calls preserve the read-only blocks (`dispatcher_preservesReadOnlyBlocks`), so its
final memory represents the object of the returned static.
-/
theorem CalleeEntryReady.groundConstructorInitialRuns (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table :
      pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true)
    (constructorRead :
      ToClight.flatConstructorStatics input.programCertificate.surfaceUnit.items names = true)
    (literals : input.constructorLiteralCheck names = true) :
    GroundConstructorInitialRuns input.program input.recording.internalized.declarations.toList
      pointers input.function input.declaration input.code := by
  obtain ⟨memory, initialized, address, allocation, objects, placed, valid, avoids, frontier,
    related, values, from_⟩ :=
    ready.groundConstructorObjects body checked bodyReady table read constructorRead
  have identified : ∀ entry ∈ pointers,
      ∃ static ∈ input.recording.internalized.declarations.toList, static.name = entry.1 ∧
        ∃ tag payloads, constructorLiteral? static = some (tag, payloads) ∧
          objects (address entry.1) = constructorLiteralObject tag payloads := by
    intro entry member
    subst table
    obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, pointer, object_eq⟩ := values source sourceMember
    exact of_constructorLiteralCheck literals source sourceMember pointer object_eq
  have keeps : ∀ entry ∈ pointers, RunsKeepConstructor input.program memory
      (allocation.embedding.toBlock (address entry.1)) (objects (address entry.1)) := by
    intro entry member
    obtain ⟨-, reads⟩ := of_groundReadCheck read
    subst table
    obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨cTarget, pointer, symbol⟩ :=
      findSymbol_pointerTarget initialized placed reads source sourceMember
    obtain ⟨target, targetPointer, object_eq⟩ := values source sourceMember
    rw [pointer, Option.some.injEq] at targetPointer
    subst targetPointer
    exact runsKeepConstructor_of_flatConstructor? input.programCertificate initialized object_eq
      symbol input.program
  obtain ⟨locals, parametersReady⟩ := ready.parametersReady
  refine ⟨memory, initialized, address, allocation, objects, placed, valid, avoids, frontier,
    related, identified, keeps, from_, ?_⟩
  intro tag index name returns identifier member arguments fits typed discriminant argument
    tagged caller callerLocals callerTemps continuation temporary
  obtain ⟨-, -, -, objectTag, payloads, -, object_eq⟩ := identified (name, identifier) member
  have uncounted : (objects (address name)).header.references = .uncounted := by
    rw [object_eq]
    rfl
  obtain ⟨finalMemory, traces, steps⟩ :=
    GroundCallRefinesFrom.casesImmediates placed related from_ parametersReady fits typed
      returns member uncounted argument tagged caller callerLocals callerTemps continuation
      temporary
  exact ⟨finalMemory, traces, steps,
    keeps (name, identifier) member _ (dispatcher_preservesReadOnlyBlocks input.program) _ _
      traces rfl steps⟩

end Closing.Input

end LeanCodegen.EndToEnd
