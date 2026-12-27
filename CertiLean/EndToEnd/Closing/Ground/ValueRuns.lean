/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Ground.ValueWorld

/-!
# Runs keep the objects of nested constructor statics

A constructor static whose fields are boxed scalars is represented by its block in every block
embedding (`RepresentsConstructor`). A field that is the address of another static is encoded only
in the embeddings that map the source address of that static to its block
(`ToClight.GroundWord.Encodes`), so the representation of a nested constructor static is stated at
one embedding and one set of projection-helper identifiers:

* `RepresentsConstructorIn ids embedding memory block object`: the memory represents at the block
  the constructor object in the embedding `embedding` with the identifiers `ids`.
* `RunsKeepConstructorIn program ids embedding memory block object`: every Clight run of the
  program from that memory, over a runtime whose external calls preserve the read-only blocks,
  ends in a memory that represents the object there.
* `RepresentsConstructorIn.runsKeep`: a block with no writable byte that represents the object
  keeps it in every such run.
* `GroundValueInitialWorld.represents`: in the world of the initial memory with string and
  constructor statics, the block of the address of each static represents its object in the world.
* `GroundValueConstructorInitialRuns`: the claim of a body that reads string and constructor
  statics, nested ones included, at the initial memory of its program, with the run of a body that
  selects an arm by the tag of a parameter and returns a static. It is a claim about one call, in
  a world of the statics alone, with no once cell.
* `Closing.Input.CalleeEntryReady.groundValueConstructorInitialRuns`: the claim holds for every
  body of the callee route whose table passes `groundReadCheck` and `groundValueCheck`.
* `GroundValueReadInitialRuns`: that claim with the run of a body that reads a static of the
  table and returns it (`readReturn?`) proved, which
  `GroundValueConstructorInitialRuns.groundValueReadInitialRuns` gives from the claim when the
  table lists that static.

## Scope

Every program, every table of statics, every block embedding and every set of identifiers.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.Source.Claim (Immediate)

/-- The memory `memory` represents at the block `block` the constructor object `object` in the
block embedding `embedding` with the projection-helper identifiers `ids`
(`EmbeddedConstructorBlockRelation` of the header and the fields of the object). An object with
no constructor payload is represented by every block. -/
def RepresentsConstructorIn (ids : ProjectionHeaderClight.Identifiers)
    {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext) (memory : Memory.State) (block : Block)
    (object : CertiLean.Runtime.HeapObject) : Prop :=
  ∀ objectFields usizeFields scalarBytes,
    object.payload = .constructor objectFields usizeFields scalarBytes →
    EmbeddedConstructorBlockRelation ids embedding object.header objectFields usizeFields
      scalarBytes memory block

/-- Every Clight run of `program` from a state with memory `memory`, over a runtime whose external
calls preserve the read-only blocks (`Runtime.Interface.PreservesReadOnlyBlocks`), ends in a state
whose memory represents at the block `block` the constructor object `object` in the block
embedding `embedding` with the identifiers `ids` (`RepresentsConstructorIn`). -/
def RunsKeepConstructorIn (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
    {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext) (memory : Memory.State) (block : Block)
    (object : CertiLean.Runtime.HeapObject) : Prop :=
  ∀ runtime : Runtime.Interface, runtime.PreservesReadOnlyBlocks →
    ∀ (source target : ClightSemantics.State (clightModel program runtime))
      (traces : List (clightModel program runtime).Trace),
      source.memory = memory →
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        source traces target →
      RepresentsConstructorIn ids embedding target.memory block object

/-- **A read-only block that represents a constructor object keeps it in every run.** When the
memory `memory` represents at the block `block` the object `object` in the embedding `embedding`
with the identifiers `ids` and the block has no writable byte in `memory`, every Clight run of
every program from `memory` over a runtime whose external calls preserve the read-only blocks ends
in a memory that represents it there (`EmbeddedConstructorBlockRelation.of_preservesReadOnlyBlocks`,
`ClightSemantics.Steps.preservesReadOnlyBlocks`). -/
theorem RepresentsConstructorIn.runsKeep {ids : ProjectionHeaderClight.Identifiers}
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {memory : Memory.State} {block : Block}
    {object : CertiLean.Runtime.HeapObject}
    (represents : RepresentsConstructorIn ids embedding memory block object)
    (notWritable : ∀ offset, memory.hasPermission .current block offset .writable = false)
    (program : CheckedProgram) :
    RunsKeepConstructorIn program ids embedding memory block object := by
  intro runtime preserves source target traces memory_eq steps objectFields usizeFields
    scalarBytes payload
  have preservation := steps.preservesReadOnlyBlocks preserves
  rw [memory_eq] at preservation
  exact (represents objectFields usizeFields scalarBytes payload).of_preservesReadOnlyBlocks
    notWritable preservation

/-- **In the world of the initial memory with string and constructor statics, the block of each
static represents its object.** In the world `GroundValueInitialWorld`, the memory represents at
the block of the address of every name of the table `pointers` the object at that address in the
embedding of the world with the identifiers `dispatcherIds`: the address is below the frontier of
the world (`GroundStatics.Placed`), where the source state `GroundStatics.initialSourceOf` holds the
object, and `AllocationStateRelation` relates every constructor object of that state to its
block. -/
theorem GroundValueInitialWorld.represents {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) :
    ∀ entry ∈ pointers, RepresentsConstructorIn dispatcherIds allocation.embedding memory
      (allocation.embedding.toBlock (address entry.1)) (objects (address entry.1)) := by
  intro entry member objectFields usizeFields scalarBytes payload
  obtain ⟨-, -, -, below, -⟩ := world.1 entry member
  exact world.2.2.2.2.1.constructors (address entry.1) (objects (address entry.1)) objectFields
    usizeFields scalarBytes (GroundStatics.initialSourceOf_heap below) payload

/--
The claim of a body that reads the string and constructor statics `pointers`, nested constructor
statics included, at the initial memory of the program, with the run of a body that selects an arm
by the tag of a parameter and returns a static: `program` has an initial memory `memory`, and for
some source addresses `address`, world `allocation` and objects `objects` of the world of string
and constructor statics (`GroundValueInitialWorld`, with the strings `strings` and the declarations
`declarations`), every Clight run from `memory` over a runtime whose external calls preserve the
read-only blocks ends in a memory that represents the object of each static at the block of its
address in the embedding of the world with the identifiers `dispatcherIds`
(`RunsKeepConstructorIn`), the Clight function `function` refines the body `code` of
`declaration` over the table from that world (`GroundCallRefinesFrom`), and when `code` selects by
the tag `tag` of the parameter at position `index` the arm that returns the static `name` of
`pointers` (`casesReturn?`), the call of `function` from `memory` on immediate arguments of the
parameter types that fit, whose argument at position `index` has the tag `tag` in every state,
returns to the caller the pointer to the block of the address of `name`, in a final memory that
represents the object at that address there (`RepresentsConstructorIn`).

The world is that of the statics alone, with no once cell. So this is a claim about one call of a
body that reads statics, at the initial memory, and not about the start of the module. A body that
also reads once cells is stated with the cells warm in the caller world by premise
(`TaggedStaticsCountedRefines`).
-/
def GroundValueConstructorInitialRuns (program : CheckedProgram)
    (declarations : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects ∧
        (∀ entry ∈ pointers, RunsKeepConstructorIn program dispatcherIds allocation.embedding
          memory (allocation.embedding.toBlock (address entry.1)) (objects (address entry.1))) ∧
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
              RepresentsConstructorIn dispatcherIds allocation.embedding finalMemory
                (allocation.embedding.toBlock (address name)) (objects (address name))

/--
The claim of a body that reads the string and constructor statics `pointers`, nested constructor
statics included, and returns one of them (`readReturn?`), at the initial memory of the program:
`program` has an initial memory `memory`, and for some source addresses `address`, world
`allocation` and objects `objects` of the world of string and constructor statics
(`GroundValueInitialWorld`), every Clight run from `memory` over a runtime whose external calls
preserve the read-only blocks ends in a memory that represents the object of each static at the
block of its address (`RunsKeepConstructorIn`), and for the static `entry` of `pointers` that the
body reads and returns, from the source state `GroundStatics.initialSourceOf` of the objects, the
call of `function` from `memory`, for every argument values of the parameter types of
`declaration` and every Clight argument values related to them and cast to the parameter types,
returns a value related to the address of `entry` and leaves that source state related to the
final memory (`GroundReadReturnFrom`).
-/
def GroundValueReadInitialRuns (program : CheckedProgram)
    (declarations : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects ∧
        (∀ entry ∈ pointers, RunsKeepConstructorIn program dispatcherIds allocation.embedding
          memory (allocation.embedding.toBlock (address entry.1)) (objects (address entry.1))) ∧
        ∃ entry ∈ pointers, readReturn? code = some entry.1 ∧
          GroundReadReturnFrom program
            ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
            (GroundStatics.initialSourceOf allocation.sourceNext objects) function declaration
            (.heap (address entry.1))

/-- `GroundValueConstructorInitialRuns` of a body that reads a static of the table and returns it
(`readReturn?`), when the table lists that static, gives `GroundValueReadInitialRuns`: the object
at the address of that static in the source state of the world is uncounted (a ground string
object or a constructor object of a static), so `GroundCallRefinesFrom.groundReadReturnFrom` gives
the run. -/
theorem GroundValueConstructorInitialRuns.groundValueReadInitialRuns {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (runs : GroundValueConstructorInitialRuns program declarations pointers strings function
      declaration code)
    {name : Name} (returns : readReturn? code = some name)
    (listed : pointers.any (fun entry => decide (entry.1 = name)) = true) :
    GroundValueReadInitialRuns program declarations pointers strings function declaration code := by
  obtain ⟨⟨entryName, identifier⟩, member, same⟩ := List.any_eq_true.mp listed
  have same : entryName = name := of_decide_eq_true same
  subst entryName
  obtain ⟨memory, initialized, address, allocation, objects, world, keeps, from_, -⟩ := runs
  obtain ⟨-, -, -, below, -⟩ := world.1 (name, identifier) member
  have uncounted : (objects (address name)).header.references = .uncounted := by
    rcases world.2.2.2.2.2.1 (name, identifier) member with
      ⟨string, -, -, heap, -⟩ | ⟨static, -, -, objectTag, fields, -, heap⟩
    · rw [heap]
      rfl
    · rw [heap]
      rfl
  exact ⟨memory, initialized, address, allocation, objects, world, keeps, (name, identifier),
    member, returns, from_.groundReadReturnFrom (statics := ⟨pointers, address⟩) returns member
      (GroundStatics.initialSourceOf_heap below) uncounted world.2.2.2.2.1⟩

namespace Closing.Input

variable {input : Input}

/--
**The body of a declaration that reads string and constructor statics, nested ones included,
refines under its closed calls at the initial memory of its program, from the source state that
holds the objects of the statics, and its call returns the static of the arm its argument
selects.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body, a table `pointers` of
ground statics that passes `groundTableCheck` and is the table of the names `names` with the LP64
identifiers of their C names, whose pointer globals pass `groundReadCheck` and whose statics pass
`groundValueCheck` with the strings `strings`, and the certificate `bodyReady` of
`groundCallRefines`, `GroundValueConstructorInitialRuns` holds at the recorded declarations: the
world is that of `groundValueInitialWorld`; the block of the address of each static is the block
of the global its pointer global points to (`findSymbol_pointerTarget`), a `const` global (the
string check, `Certificate.const_notWritable`) or a persistent constructor object (the constructor
check, `Certificate.persistentConstructor?_notWritable`), so it has no writable byte and every run
keeps the object it represents in the world (`GroundValueInitialWorld.represents`,
`RepresentsConstructorIn.runsKeep`); the call refines by `groundCallRefines` at that world; and the
call runs by `GroundCallRefinesFrom.casesImmediates` for the parameters of the declaration
(`CalleeEntryReady.parametersReady`, with no parameter of the void type by
`nonvoid_of_groundTableCheck`), over `dispatcher program`, whose external calls preserve the
read-only blocks (`dispatcher_preservesReadOnlyBlocks`), so its final memory represents the object
of the returned static. Like its claim, this is about one call at the initial memory with the
statics alone, not about the start of the module.
-/
theorem CalleeEntryReady.groundValueConstructorInitialRuns (ready : input.CalleeEntryReady)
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
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (values : input.groundValueCheck names strings = true) :
    GroundValueConstructorInitialRuns input.program
      input.recording.internalized.declarations.toList pointers strings input.function
      input.declaration input.code := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ :=
    groundValueInitialWorld table read values
  have from_ :=
    (ready.groundCallRefines body checked bodyReady address).from_placed world.2.1 world.1
  have keeps : ∀ entry ∈ pointers, RunsKeepConstructorIn input.program dispatcherIds
      allocation.embedding memory (allocation.embedding.toBlock (address entry.1))
      (objects (address entry.1)) := by
    intro entry member
    have represents := world.represents entry member
    obtain ⟨-, reads⟩ := of_groundReadCheck read
    subst table
    obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨cTarget, pointer, symbol⟩ :=
      findSymbol_pointerTarget initialized world.1 reads source sourceMember
    refine represents.runsKeep ?_ input.program
    rcases of_groundValueCheck values source sourceMember with string | ⟨-, constructor⟩
    · obtain ⟨-, -, -, -, target, definition, targetPointer, found, const_eq⟩ :=
        of_groundStringCheck string source (List.mem_singleton_self source)
      rw [pointer, Option.some.injEq] at targetPointer
      subst targetPointer
      obtain ⟨itemMember, name_eq⟩ := ToClight.findGlobalDefinition?_eq_some found
      exact input.programCertificate.const_notWritable initialized itemMember const_eq name_eq
        symbol
    · obtain ⟨target, objectHeader, words, targetPointer, persistent, -⟩ :=
        of_constructorStaticCheck constructor
      rw [pointer, Option.some.injEq] at targetPointer
      subst targetPointer
      exact input.programCertificate.persistentConstructor?_notWritable initialized persistent
        symbol
  obtain ⟨locals, parametersReady⟩ := ready.parametersReady (nonvoid_of_groundTableCheck checked)
  refine ⟨memory, initialized, address, allocation, objects, world, keeps, from_, ?_⟩
  intro tag index name returns identifier member arguments fits typed discriminant argument
    tagged caller callerLocals callerTemps continuation temporary
  have uncounted : (objects (address name)).header.references = .uncounted := by
    rcases world.2.2.2.2.2.1 (name, identifier) member with
      ⟨string, -, -, heap, -⟩ | ⟨static, -, -, objectTag, fields, -, heap⟩
    · rw [heap]
      rfl
    · rw [heap]
      rfl
  obtain ⟨finalMemory, traces, steps⟩ :=
    GroundCallRefinesFrom.casesImmediates world.1 world.2.2.2.2.1 from_ parametersReady fits
      typed returns member uncounted argument tagged caller callerLocals callerTemps continuation
      temporary
  exact ⟨finalMemory, traces, steps,
    keeps (name, identifier) member _ (dispatcher_preservesReadOnlyBlocks input.program) _ _
      traces rfl steps⟩

end Closing.Input

end CertiLean.EndToEnd
