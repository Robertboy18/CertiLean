/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Ground.Run
public import CertiLean.Simulation.Concrete.Body.GroundFrame

/-!
# The claim at the initial memory with the values of string statics

`GroundInitialRefines` relates the initial memory of a program to a source state through
`AllocationStateRelation`, which ties only constructor objects to memory: the state
`GroundStatics.initialSource` it uses holds the empty string at every address. This module states
the claim with the value of every static:

* `stringLiteral?`: the string a declaration denotes, for an impure declaration with no parameter
  whose body binds a string literal and returns it (the LCNF of a `_closed_N` string constant);
* `GroundStringInitialRefines`: `GroundInitialRefines` at the source state
  `GroundStatics.initialSource` whose text at the address of each static is the string of the
  table `strings`, which is the string of the recorded declaration of the static
  (`stringLiteral?`) and the data of the `lean_string_object` whose bytes (`StringObject.bytes`)
  the block of that address holds in the initial memory and at the end of every Clight run from it
  over a runtime whose external calls preserve the read-only blocks (`RunsKeepBytes`);
* `GeneratedRuntime.preservesReadOnlyBlocks`: the generated runtime over a base whose external
  calls preserve the read-only blocks is such a runtime, so every run over it keeps the bytes
  (`RunsKeepBytes.generatedRuntime`, whose only premise is that of the base);
  `preservesReadOnlyBlocks_empty`: the empty interface is such a base, so the runtime
  `dispatcher program`, the generated runtime over it, is such a runtime
  (`dispatcher_preservesReadOnlyBlocks`);
* `GroundStringInitialWorld`: the facts of the world of that claim without the call, and
  `Closing.Input.groundStringInitialWorld`: they hold at the initial memory for a table whose
  pointer globals pass `Closing.Input.groundReadCheck` and whose strings pass the kernel's check
  `Closing.Input.groundStringCheck`, which also checks that the global each pointer global points
  to is `const`, so that its block has no writable byte;
* `Closing.Input.CalleeEntryReady.groundStringInitialRefines`: that claim for such a table, at that
  world;
* `GroundStringInitialRefines.groundInitialRefines`: it gives `GroundInitialRefines`;
* `GroundStringInitialRuns`: for a body that reads a static and returns it (`readReturn?`), the
  claim with the run of the body proved instead of taken as a premise: from the source state with
  the values of the statics, the call returns the address of the static whose object is the ground
  string object of its string, for every argument values of the parameter types
  (`GroundReadReturnFrom`); `GroundStringInitialRefines.groundStringInitialRuns` and
  `Closing.Input.CalleeEntryReady.groundStringInitialRuns` prove it.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

/-- The value `pointerGroundValue?` reads for the pointer global `name` is the value
`groundValue?` reads for its target `pointerTarget?`. -/
theorem pointerGroundValue?_eq_bind (items : List Surface.ExternalItem) (fuel : Nat)
    (name : String) :
    pointerGroundValue? items fuel name = (pointerTarget? items name).bind (groundValue? items fuel) := by
  unfold pointerGroundValue? pointerTarget?
  cases findGlobalDefinition? items name with
  | none => rfl
  | some definition =>
      dsimp only
      split
      · rename_i type_eq initializer_eq
        rw [type_eq, initializer_eq]
        dsimp only
        split <;> rename_i word_eq <;> simp only [word_eq, Option.bind_some, Option.bind_none]
      · rename_i different
        split
        · rename_i type_eq initializer_eq
          exact (different _ _ type_eq initializer_eq).elim
        · rfl

end CertiLean.EmitC.ToClight

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- **The generated runtime over a base whose external calls preserve the read-only blocks
preserves them**: so does the closure layer over the base
(`ClosureRuntimeLayer.preservesReadOnlyBlocks_extend`) and the five data layers over that
(`preservesReadOnlyBlocks_dataRuntime`). -/
theorem GeneratedRuntime.preservesReadOnlyBlocks {base : Interface}
    (preserves : base.PreservesReadOnlyBlocks) (program : CheckedProgram)
    (ids : EmitC.ProjectionHeaderClight.Identifiers) :
    (GeneratedRuntime base program ids).PreservesReadOnlyBlocks :=
  preservesReadOnlyBlocks_dataRuntime (ClosureRuntimeLayer.preservesReadOnlyBlocks_extend preserves)
    program ids

end CertiLean.CompCert.V318.Concrete.Runtime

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

/-- The string the impure declaration `declaration` denotes when it has no parameter and its body
binds a string literal and returns it (`let x := "text"; return x`, the LCNF of a closed string
term `_closed_N`): the text of the literal. -/
def stringLiteral? (declaration : Decl .impure) : Option String :=
  if declaration.params.isEmpty then
    match declaration.value with
    | .code (.let binding (.return result)) =>
        match binding.value with
        | .lit (.str text) => if binding.fvarId.name = result.name then some text else none
        | _ => none
    | _ => none
  else
    none

/-- Every Clight run of `program` from a state with memory `memory`, over a runtime whose external
calls preserve the read-only blocks (`Runtime.Interface.PreservesReadOnlyBlocks`), ends in a state
whose memory holds at the block `block`, readable from offset 0, the bytes `bytes`
(`Global.BytesReadback`). -/
def RunsKeepBytes (program : CheckedProgram) (memory : Memory.State) (block : Block)
    (bytes : List UInt8) : Prop :=
  ∀ runtime : Runtime.Interface, runtime.PreservesReadOnlyBlocks →
    ∀ (source target : ClightSemantics.State (clightModel program runtime))
      (traces : List (clightModel program runtime).Trace),
      source.memory = memory →
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        source traces target →
      Global.BytesReadback target.memory block bytes

/-- The external calls of the interface `Runtime.Interface.empty` preserve the read-only blocks:
it has no call. -/
theorem preservesReadOnlyBlocks_empty : Runtime.Interface.empty.PreservesReadOnlyBlocks := by
  intro _ _ _ _ _ _ call
  exact False.elim call

/-- The external calls of the runtime `dispatcher program` preserve the read-only blocks: it is the
generated runtime over `Runtime.Interface.empty` (`dispatcher_eq_generatedRuntime`), whose calls
preserve them (`preservesReadOnlyBlocks_empty`, `GeneratedRuntime.preservesReadOnlyBlocks`). -/
theorem dispatcher_preservesReadOnlyBlocks (program : CheckedProgram) :
    (dispatcher program).PreservesReadOnlyBlocks :=
  GeneratedRuntime.preservesReadOnlyBlocks preservesReadOnlyBlocks_empty program dispatcherIds

/-- **The bytes that `RunsKeepBytes` keeps are kept by every run over a generated runtime whose
base preserves the read-only blocks**: every Clight run of `program` from a state with memory
`memory` over `GeneratedRuntime base runtimeProgram ids`, for a base whose external calls preserve
the read-only blocks, ends in a state whose memory holds the bytes `bytes` at the block `block`
(`GeneratedRuntime.preservesReadOnlyBlocks`). -/
theorem RunsKeepBytes.generatedRuntime {program : CheckedProgram} {memory : Memory.State}
    {block : Block} {bytes : List UInt8} (keep : RunsKeepBytes program memory block bytes)
    {base : Runtime.Interface} (preserves : base.PreservesReadOnlyBlocks)
    (runtimeProgram : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
    {source target :
      ClightSemantics.State (clightModel program (GeneratedRuntime base runtimeProgram ids))}
    {traces : List (clightModel program (GeneratedRuntime base runtimeProgram ids)).Trace}
    (memory_eq : source.memory = memory)
    (steps :
      ClightSemantics.Steps (clightModel program (GeneratedRuntime base runtimeProgram ids))
        (Clight1FunctionEntry program (GeneratedRuntime base runtimeProgram ids)) source traces
        target) :
    Global.BytesReadback target.memory block bytes :=
  keep _ (GeneratedRuntime.preservesReadOnlyBlocks preserves runtimeProgram ids) source target
    traces memory_eq steps

/--
The facts of the world of the claims at the initial memory `memory` with the values of the string
statics, without the call: at the source addresses `address`, the world `allocation` and the text
`text` of the statics, the table `pointers` is placed in `memory` with its pointer blocks as the
reserved set (`GroundStatics.Placed`), the pointer blocks are valid blocks of `memory`, the world
avoids them and its frontier is that of `memory`, the source state `GroundStatics.initialSource`
with the text `text` is in `AllocationStateRelation` with the world and `memory`, and every name of
`pointers` has a string of `strings` that its declaration among `declarations` denotes
(`stringLiteral?`), whose ground string object the source state holds at the address of the name and
whose bytes the block of that address holds in `memory` and at the end of every Clight run from
`memory` over a runtime whose external calls preserve the read-only blocks (`RunsKeepBytes`), and
every source address below the frontier of the world is the address of a name of `pointers`.
-/
def GroundStringInitialWorld (program : CheckedProgram) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (memory : Memory.State) (address : Name → SourceAddress) (allocation : BlockAllocation)
    (text : SourceAddress → String) : Prop :=
  (GroundStatics.mk pointers address).Placed program.input
      ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory ∧
    (∀ block, (GroundStatics.mk pointers address).PointerBlock program.input block →
      memory.validBlock block) ∧
    allocation.embedding.Avoids ((GroundStatics.mk pointers address).PointerBlock program.input) ∧
    allocation.targetNext = memory.nextBlock ∧
    AllocationStateRelation dispatcherIds
      ((GroundStatics.mk pointers address).PointerBlock program.input) allocation
      (GroundStatics.initialSource allocation.sourceNext text) memory ∧
    (∀ entry ∈ pointers, ∃ string, (entry.1, string) ∈ strings ∧
      (∃ static ∈ declarations, static.name = entry.1 ∧ stringLiteral? static = some string) ∧
      (GroundStatics.initialSource allocation.sourceNext text).heap (address entry.1) =
        some (CertiLean.Runtime.HeapObject.groundString string) ∧
      ∃ object : ToClight.StringObject, object.isGround = true ∧ object.data = string ∧
        memory.validBlock (allocation.embedding.toBlock (address entry.1)) ∧
        Global.BytesReadback memory (allocation.embedding.toBlock (address entry.1))
          object.bytes ∧
        RunsKeepBytes program memory (allocation.embedding.toBlock (address entry.1))
          object.bytes) ∧
    ∀ source, source < allocation.sourceNext → ∃ entry ∈ pointers, address entry.1 = source

/--
The claim of a body that reads the ground string statics `pointers`, at the initial memory of the
program, with the value of every static: `program` has an initial memory `memory`, and for some
source address of each name of `pointers`, some world `allocation` and some text at each source
address, the facts `GroundStringInitialWorld` hold: the table is placed in `memory` with its
pointer blocks as the reserved set, the source state `GroundStatics.initialSource` of these texts
is in `AllocationStateRelation` with the world and `memory`, and for each entry of `pointers` the
declaration of its name among `declarations` denotes its string of `strings` (`stringLiteral?`),
the source state holds at the address of the name the ground string object of that string
(`HeapObject.groundString`, the object that marking the literal persistent gives), and the block
the world maps that address to holds the bytes `StringObject.bytes` of a ground string object with
that data, in `memory` and at the end of every Clight run from it over a runtime whose external
calls preserve the read-only blocks (`RunsKeepBytes`); and the Clight function `function` refines
the body `code` of `declaration` over the table from that world (`GroundCallRefinesFrom`).
-/
def GroundStringInitialRefines (program : CheckedProgram) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (text : SourceAddress → String),
      GroundStringInitialWorld program declarations pointers strings memory address allocation
          text ∧
        GroundCallRefinesFrom program ⟨pointers, address⟩
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
          function declaration code

/-- `GroundStringInitialRefines` gives `GroundInitialRefines`: its source state holds the uncounted
ground string object of its string at the address of every static. -/
theorem GroundStringInitialRefines.groundInitialRefines {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : GroundStringInitialRefines program declarations pointers strings function
      declaration code) :
    GroundInitialRefines program pointers function declaration code := by
  obtain ⟨memory, initialized, address, allocation, text, ⟨placed, valid, avoids, frontier,
    related, values, -⟩, from_⟩ := refines
  refine ⟨memory, initialized, address, allocation, placed, valid, avoids, frontier,
    ⟨_, related, fun entry member => ?_⟩, from_⟩
  obtain ⟨_, _, _, heap, _⟩ := values entry member
  exact ⟨_, heap, rfl⟩

/--
The claim of a body that reads the ground string static of the entry `entry` of `pointers` and
returns it (`readReturn?`), at the initial memory of the program, with the value of every static
and with the run of the body proved: the conjuncts of `GroundStringInitialRefines` up to the
values of the statics, and from the source state `GroundStatics.initialSource` with those values
the call of `function`, for every argument values of the parameter types of `declaration` and
every Clight argument values related to them and cast to the parameter types, returns a value
related to the address of the static, whose object in that state is the ground string object of
the string of the static, and leaves that state related to the final memory
(`GroundReadReturnFrom`).
-/
def GroundStringInitialRuns (program : CheckedProgram) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (text : SourceAddress → String),
      GroundStringInitialWorld program declarations pointers strings memory address allocation
          text ∧
        ∃ entry ∈ pointers, readReturn? code = some entry.1 ∧
          GroundReadReturnFrom program
            ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
            (GroundStatics.initialSource allocation.sourceNext text) function declaration
            (.heap (address entry.1))

/-- `GroundStringInitialRefines` of a read-and-return body of a static of the table gives
`GroundStringInitialRuns`: its source state holds the uncounted ground string object of the static
at its address, so `GroundCallRefinesFrom.groundReadReturnFrom` discharges the run. -/
theorem GroundStringInitialRefines.groundStringInitialRuns {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : GroundStringInitialRefines program declarations pointers strings function
      declaration code)
    {name : Name} (returns : readReturn? code = some name) {identifier : Clight.Ident}
    (member : (name, identifier) ∈ pointers) :
    GroundStringInitialRuns program declarations pointers strings function declaration code := by
  obtain ⟨memory, initialized, address, allocation, text, world, from_⟩ := refines
  obtain ⟨string, -, -, heap, -⟩ := world.2.2.2.2.2.1 _ member
  exact ⟨memory, initialized, address, allocation, text, world, (name, identifier), member, returns,
    from_.groundReadReturnFrom (statics := ⟨pointers, address⟩) returns member heap
      (CertiLean.Runtime.HeapObject.groundString_references string) world.2.2.2.2.1⟩

namespace Closing.Input

variable {input : Input}

/-- The kernel's check of the strings `strings` of the ground statics `names` (each name with the
C name of its pointer global) of `input`: for each name, some entry of `strings` with that name
has a string that the value of the pointer global (`pointerGroundValue?` with fuel 1, among the
items of the translation unit of `input.programCertificate`) is, and that the recorded
declaration of the name denotes (`stringLiteral?`), and the global definition that the pointer
global points to (`pointerTarget?`, `findGlobalDefinition?`) is `const`. -/
noncomputable def groundStringCheck (input : Input) (names : List (Name × String))
    (strings : List (Name × String)) : Bool :=
  names.all fun entry =>
    (strings.any fun string =>
      decide (string.1 = entry.1) &&
        (match ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1
            entry.2 with
          | some (.string data) => decide (data = string.2)
          | _ => false) &&
        input.recording.internalized.declarations.toList.any fun static =>
          decide (static.name = entry.1) && decide (stringLiteral? static = some string.2)) &&
      match ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 with
      | some target =>
          match ToClight.findGlobalDefinition? input.programCertificate.surfaceUnit.items target with
          | some definition => definition.const
          | none => false
      | none => false

/-- `groundStringCheck` is sound: for each name there is a string of that name in `strings` that
the pointer global's value is and that the recorded declaration of the name denotes, and the
pointer global points to a `const` global definition of the translation unit. -/
theorem of_groundStringCheck {names strings : List (Name × String)}
    (checked : input.groundStringCheck names strings = true) :
    ∀ entry ∈ names, ∃ string, (entry.1, string) ∈ strings ∧
      ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1 entry.2 =
        some (.string string) ∧
      (∃ static ∈ input.recording.internalized.declarations.toList, static.name = entry.1 ∧
        stringLiteral? static = some string) ∧
      ∃ target definition,
        ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 = some target ∧
        ToClight.findGlobalDefinition? input.programCertificate.surfaceUnit.items target =
          some definition ∧
        definition.const = true := by
  intro entry member
  simp only [groundStringCheck, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at checked
  obtain ⟨⟨string, stringMember, ⟨name_eq, value⟩, static, staticMember, staticName, literal⟩,
    constant⟩ := checked entry member
  refine ⟨string.2, by rw [← name_eq]; exact stringMember, ?_, ⟨static, staticMember, staticName,
    literal⟩, ?_⟩
  · split at value
    · rename_i data read
      rw [read, of_decide_eq_true value]
    · cases value
  · split at constant
    · rename_i target pointer
      split at constant
      · rename_i definition found
        exact ⟨target, definition, pointer, found, constant⟩
      · cases constant
    · cases constant

/--
**The world of the initial memory with the values of string statics.** For a table `pointers` of
ground statics that is the table of the names `names` with the LP64 identifiers of their C names,
whose pointer globals pass `groundReadCheck` and whose strings `strings` pass `groundStringCheck`,
the program of `input` has an initial memory, and `GroundStringInitialWorld` holds there at the
recorded declarations: the world and source addresses are those of
`GroundStatics.placed_avoids_initialMemory`; the text at the address of a static is the data of
the string object its pointer global points to, which is one text per address because two statics
at one address have pointer globals that point to one block, the block of one C name
(`Global.ofProgram_symbolsDistinct`); the bytes are those of `pointerGroundValue?_represents`, and
every run keeps them because the block is that of a `const` global, without writable byte
(`Program.Certificate.hasPermission_writable_of_const`, `Global.BytesReadback.of_steps`).
-/
theorem groundStringInitialWorld {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (stringRead : input.groundStringCheck names strings = true) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ address allocation text, GroundStringInitialWorld input.program
        input.recording.internalized.declarations.toList pointers strings memory address
        allocation text := by
  obtain ⟨distinct, reads⟩ := of_groundReadCheck read
  have values := of_groundStringCheck stringRead
  subst table
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  obtain ⟨address, allocation, placed, valid, avoids, frontier, onto⟩ :=
    GroundStatics.placed_avoids_initialMemory input.programCertificate initialized distinct
      reads
  have target := findSymbol_pointerTarget initialized placed reads
  -- Two names at one address have pointer globals with one value.
  have same : ∀ entry ∈ names, ∀ other ∈ names, address entry.1 = address other.1 →
      ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1 entry.2 =
        ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1 other.2 := by
    intro entry member other otherMember sameAddress
    obtain ⟨cTarget, pointer, symbol⟩ := target entry member
    obtain ⟨otherTarget, otherPointer, otherSymbol⟩ := target other otherMember
    rw [sameAddress] at symbol
    cases LP64ClightContext.sourceIdentifier_injective
      ((Global.ofProgram_symbolsDistinct _).injective _ _ _ symbol otherSymbol)
    rw [ToClight.pointerGroundValue?_eq_bind, ToClight.pointerGroundValue?_eq_bind, pointer,
      otherPointer]
  obtain ⟨text, text_eq⟩ : ∃ text : SourceAddress → String, ∀ entry ∈ names, ∀ string,
      ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1 entry.2 =
        some (.string string) → text (address entry.1) = string := by
    classical
    refine ⟨fun location =>
      if exists_ : ∃ entry ∈ names, address entry.1 = location then
        match ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1
            (Classical.choose exists_).2 with
        | some (.string data) => data
        | _ => ""
      else "", fun entry member string value => ?_⟩
    have exists_ : ∃ other ∈ names, address other.1 = address entry.1 := ⟨entry, member, rfl⟩
    obtain ⟨chosenMember, chosenAddress⟩ := Classical.choose_spec exists_
    dsimp only
    rw [dite_eq_left exists_, same _ chosenMember _ member chosenAddress, value]
  refine ⟨memory, initialized, address, allocation, text, placed, valid, avoids, frontier,
    AllocationStateRelation.ofInitialSource avoids frontier text, fun entry member => ?_, onto⟩
  obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨string, stringMember, value, ⟨static, staticMember, staticName, literal⟩, constTarget,
    definition, constPointer, found, const_eq⟩ := values source sourceMember
  obtain ⟨placedBlock, placedSymbol, -, below, placedLoad⟩ := placed _ member
  obtain ⟨block, word, symbol, load, represents⟩ :=
    input.programCertificate.pointerGroundValue?_represents initialized (fun _ item => item)
      value
  cases symbol.symm.trans placedSymbol
  cases load.symm.trans placedLoad
  dsimp only at below represents ⊢
  refine ⟨string, stringMember, ⟨static, staticMember, staticName, literal⟩, ?_, ?_⟩
  · rw [GroundStatics.initialSource_heap below, text_eq source sourceMember string value]
  · cases represents with
    | string _ object valid ground bytes =>
        obtain ⟨cTarget, pointer, targetSymbol⟩ := target source sourceMember
        obtain ⟨itemMember, name_eq⟩ := ToClight.findGlobalDefinition?_eq_some found
        obtain ⟨identifier, constBlock, identifier_eq, constSymbol, -, notWritable⟩ :=
          input.programCertificate.hasPermission_writable_of_const initialized itemMember const_eq
        have sameTarget : constTarget = cTarget := Option.some.inj (constPointer.symm.trans pointer)
        have sameIdentifier : identifier = LP64ClightContext.sourceIdentifier cTarget := by
          rw [← sameTarget, ← name_eq]
          exact (Option.some.inj identifier_eq).symm
        rw [sameIdentifier, targetSymbol] at constSymbol
        rw [← Option.some.inj constSymbol] at notWritable
        refine ⟨object, ground, rfl, valid, bytes,
          fun runtime preserves initialState finalState traces memory_eq steps => ?_⟩
        refine Global.BytesReadback.of_steps preserves steps ?_ ?_ ?_
        · rw [memory_eq]
          exact bytes
        · rw [memory_eq]
          exact valid
        · rw [memory_eq]
          exact notWritable

/--
**The body of a declaration that reads ground string statics refines under its closed calls at
the initial memory of its program, with the value of every static (compiler IR → C refinement).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body, a table `pointers` of
ground statics that passes `groundTableCheck` and is the table of the names `names` with the LP64
identifiers of their C names, whose pointer globals pass `groundReadCheck` and whose strings
`strings` pass `groundStringCheck`, and the certificate `bodyReady` of `groundCallRefines`,
`GroundStringInitialRefines` holds at the recorded declarations: the world is that of
`groundStringInitialWorld`, and the call refines by `groundCallRefines` at that world.
-/
theorem CalleeEntryReady.groundStringInitialRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (stringRead : input.groundStringCheck names strings = true) :
    GroundStringInitialRefines input.program input.recording.internalized.declarations.toList
      pointers strings input.function input.declaration input.code := by
  obtain ⟨memory, initialized, address, allocation, text, world⟩ :=
    groundStringInitialWorld table read stringRead
  exact ⟨memory, initialized, address, allocation, text, world,
    (ready.groundCallRefines body checked bodyReady address).from_placed world.2.1 world.1⟩

/-- `GroundStringInitialRuns` of a body that reads and returns (`readReturn?`) a static `name`
listed in the table, for a table whose pointer globals pass `groundReadCheck` and whose strings
pass `groundStringCheck`: `groundStringInitialRefines` with
`GroundStringInitialRefines.groundStringInitialRuns`. -/
theorem CalleeEntryReady.groundStringInitialRuns (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (stringRead : input.groundStringCheck names strings = true) {name : Name}
    (returns : readReturn? input.code = some name)
    (listed : pointers.any (fun entry => decide (entry.1 = name)) = true) :
    GroundStringInitialRuns input.program input.recording.internalized.declarations.toList
      pointers strings input.function input.declaration input.code := by
  obtain ⟨entry, member, same⟩ := List.any_eq_true.mp listed
  obtain ⟨entryName, identifier⟩ := entry
  cases of_decide_eq_true same
  exact (ready.groundStringInitialRefines body checked bodyReady table read stringRead
    ).groundStringInitialRuns returns member

end Closing.Input

end CertiLean.EndToEnd
