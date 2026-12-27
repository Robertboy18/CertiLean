/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Link

/-!
# The import runtime of a caller module

In the C file of a caller module, a function `g` of another module is an `EF_external`
declaration, so a call of `g` is an external call of the runtime. `ImportRuntimeLayer.Call callee
base importsOf` is the specification of those calls: an external call at an external function
`external` to which `importsOf` assigns the internal function `definition` runs `definition` in
the Clight model of the checked program `callee` over the runtime `base`, from the caller's memory
with the empty continuation to a return, with no event, and returns its result in the memory of
that return. `ImportRuntimeLayer.extend callee base importsOf` adds these calls to `base`
(`externalUnion`); over `base := dispatcher callee` it is a runtime of the concrete model.

* `ImportRuntimeLayer.call_of_clightCallRun`: the import calls follow the callee's certificate.
  When `definition` has a `ClightCallRun` in `callee` over `base` (as the certificate of `g` in
  its own program gives, `ModuleCallRefines`) and every trace of `base` is the empty trace (the
  dispatcher's trace type is `Unit`), the import call at `external` from every related memory has
  a transition, and its result and final memory are related as that certificate states.
* `Clight.Fundef.importOf importsOf`: the imports of a link as a map of functions. An
  `EF_external` declaration of `external` is imported as the function that `importsOf` assigns
  `external` when that function has the declaration's type (`Source.Claim.typeBeq`), so
  `Clight.Fundef.importOf_typed` gives the premise `typed` of `linkResolution`.
* `ImportRuntimeLayer.linkResolution`: the resolution of the caller's concrete model over the
  import runtime of its link into that link (`Runtime.linkResolution`), for imports that run
  their functions in the checked program of the link. Its premise `realizes` is proved here, the
  trace clause included: an import call is a run of the assigned function in the link
  (`Steps.ofRuntimeExtension`) whose traces are empty (`ClightSemantics.Model.EventsEq.of_silent`).
  It asks that `base` has no call at an imported external function (`excludes`).
* `Clight.exportedImports exports definitions`: the imports of a link at its exported
  identifiers, the internal functions that `definitions` has at the source identifier of an
  `EF_external` function's name. `Clight.ProgramInput.importCheck` is a test of the premise
  `imported` of `linkResolution` for these imports, decided by the kernel on two concrete
  programs (`Clight.ProgramInput.linkEntry_eq_resolveImport_of_importCheck`): unlike
  `Clight.ProgramInput.keepCheck`, it allows a declaration of the first program to be linked to an
  exported definition of the second.
* `not_externalCall_dispatcher_of_exportedImports`: the dispatcher calls only functions whose C
  names start with `lean_` (`dispatcherName_of_externalCall`), so it has no call at an exported
  import whose name does not, the premise `excludes` of `linkResolution`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight

/-- The imports of a link at the internal functions `importsOf`: an external function of kind
`kind` with the argument types `arguments`, the result type `result` and the calling convention
`callingConvention` is imported as the function that `importsOf` assigns `kind` when that
function has the type `.function arguments result callingConvention` (`Source.Claim.typeBeq`),
and no internal function is imported. -/
def Fundef.importOf (importsOf : ExternalFunction → Option Function) : Fundef → Option Function
  | .internal _ => none
  | .external kind arguments result callingConvention =>
      (importsOf kind).filter fun definition =>
        Source.Claim.typeBeq (ClightSemantics.fundefType (.internal definition))
          (.function arguments result callingConvention)

/-- The imports of the internal functions `functions` at their C names: an external function of
kind `EF_external` named `name` is assigned the function that `functions` lists at `name`
(`List.lookup`), and no other external function is assigned one. -/
def namedImports (functions : List (String × Function)) : ExternalFunction → Option Function
  | .external name _ => functions.lookup name
  | _ => none

/-- An imported function has the type of the function that it imports. -/
theorem Fundef.importOf_typed {importsOf : ExternalFunction → Option Function} :
    ∀ {function : Fundef} {definition : Function}, function.importOf importsOf = some definition →
      ClightSemantics.fundefType (.internal definition) = ClightSemantics.fundefType function
  | .internal _, _, assigned => by simp [importOf] at assigned
  | .external _ _ _ _, _, assigned => by
      simp only [importOf] at assigned
      exact Source.Claim.eq_of_typeBeq (Option.filter_eq_some_iff.mp assigned).2

/-- The function imported at an external function of kind `external` is the one that `importsOf`
assigns `external`. -/
theorem Fundef.importOf_external {importsOf : ExternalFunction → Option Function}
    {external : ExternalFunction} {arguments : List CType} {result : CType}
    {callingConvention : CallingConvention} {definition : Function}
    (assigned :
      (Fundef.external external arguments result callingConvention).importOf importsOf =
        some definition) :
    importsOf external = some definition := by
  simp only [Fundef.importOf] at assigned
  exact (Option.filter_eq_some_iff.mp assigned).1

/-- The imports at the exported functions `exports` of a program of definitions `definitions`: an
external function of kind `EF_external` whose name has its source identifier
(`EmitC.LP64ClightContext.sourceIdentifier`) in `exports` is assigned the internal function that
the definition map of `definitions` (`definitionMap`, CompCert's `prog_defmap`) has at that
identifier, and no other external function is assigned one. -/
def exportedImports (exports : List Ident) (definitions : List (Ident × GlobDef)) :
    ExternalFunction → Option Function
  | .external name _ =>
      if EmitC.LP64ClightContext.sourceIdentifier name ∈ exports then
        match definitionMap definitions (EmitC.LP64ClightContext.sourceIdentifier name) with
        | some (.function (.internal definition)) => some definition
        | _ => none
      else none
  | _ => none

/-- An external function to which `exportedImports exports definitions` assigns a function is of
kind `EF_external`, and the source identifier of its name is in `exports`. -/
theorem exportedImports_eq_some {exports : List Ident} {definitions : List (Ident × GlobDef)}
    {external : ExternalFunction} {definition : Function}
    (assigned : exportedImports exports definitions external = some definition) :
    ∃ name signature, external = .external name signature ∧
      EmitC.LP64ClightContext.sourceIdentifier name ∈ exports := by
  cases external with
  | external name signature =>
      refine ⟨name, signature, rfl, Classical.byContradiction fun absent => ?_⟩
      simp [exportedImports, absent] at assigned
  | _ => simp [exportedImports] at assigned

/-- Tests whether a single declaration survives the link, without requiring other imports to
remain unresolved. The lookup agrees with `definitionMap` when the right unit has unique names. -/
def ProgramInput.keepEntryCheck (second : ProgramInput) (entry : Ident × GlobDef) : Bool :=
  match second.definitions.lookup entry.1 with
  | some other => entry.2.keepCheck other
  | none => true

/-- A checked declaration of the left unit remains in the merge, even if another declaration
is replaced by an internal function. -/
theorem ProgramInput.mem_merge_of_keepEntryCheck {first second : ProgramInput} {entry : Ident × GlobDef}
    (unique : (second.definitions.map Prod.fst).Nodup) (member : entry ∈ first.definitions)
    (kept : second.keepEntryCheck entry = true) : entry ∈ (first.merge second).definitions := by
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨entry, member, ?_⟩
  unfold linkEntry
  rw [definitionMap_eq_lookup unique]
  unfold keepEntryCheck at kept
  cases found : second.definitions.lookup entry.1 with
  | none => rfl
  | some other =>
      rw [found] at kept
      change (entry.1, (entry.2.link? other).getD entry.2) = entry
      rw [GlobDef.link?_getD_of_keepCheck kept]

/-- A test that the in-place link of `first`, its identifiers renamed by `names`, with the
definitions `second` (`linkEntry`) resolves each `EF_external` declaration of `first` to its import
at `exportedImports exports second` (`Fundef.resolveImport` of `Fundef.importOf`). Where the
definition map of `second` has an internal function at the renamed identifier of a declaration,
the declaration is of kind `EF_external`, the source identifier of its name is the renamed
identifier and is in `exports`, and the function has the type of the declaration
(`Source.Claim.typeBeq`); at every other declaration, `exportedImports exports second` imports no
function. When the test holds, the premise `imported` of `ImportRuntimeLayer.linkResolution`
holds (`ProgramInput.linkEntry_eq_resolveImport_of_importCheck`). -/
def ProgramInput.importCheck (names : Ident → Ident) (exports : List Ident) (first : ProgramInput)
    (second : List (Ident × GlobDef)) : Bool :=
  let right := numberedDefinitions second
  first.definitions.all fun
    | (identifier, .function (.external kind arguments result callingConvention)) =>
        match right.lookup (names identifier).toNat with
        | some (.function (.internal definition)) =>
            (match kind with
              | .external name _ =>
                  decide (EmitC.LP64ClightContext.sourceIdentifier name = names identifier) &&
                    decide (names identifier ∈ exports)
              | _ => false) &&
              Source.Claim.typeBeq (ClightSemantics.fundefType (.internal definition))
                (.function arguments result callingConvention)
        | _ =>
            ((Fundef.external kind arguments result callingConvention).importOf
              (exportedImports exports second)).isNone
    | _ => true

/-- **When `importCheck` accepts a program, its link resolves each external declaration to its
import**: the link entry with the definitions `second` of each `EF_external` declaration of
`first`, under its identifier renamed by `names`, is the definition of its resolution at the
imports `exportedImports exports second`, the premise `imported` of
`ImportRuntimeLayer.linkResolution`. -/
theorem ProgramInput.linkEntry_eq_resolveImport_of_importCheck {names : Ident → Ident}
    {exports : List Ident} {first : ProgramInput} {second : List (Ident × GlobDef)}
    (check : first.importCheck names exports second = true) :
    ∀ identifier external arguments result callingConvention,
      (identifier, .function (.external external arguments result callingConvention)) ∈
          first.definitions →
        (linkEntry second (names identifier,
            .function (.external external arguments result callingConvention))).2 =
          .function ((Fundef.external external arguments result callingConvention).resolveImport
            (Fundef.importOf (exportedImports exports second))) := by
  intro identifier external arguments result callingConvention member
  simp only [importCheck, lookup_numberedDefinitions] at check
  have accepted := List.all_eq_true.mp check _ member
  simp only at accepted
  split at accepted
  next definition found =>
      cases external with
      | external name signature =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
          obtain ⟨⟨named, exported⟩, typed⟩ := accepted
          rw [linkEntry_of_isExternalDeclaration rfl found]
          have assigned :
              exportedImports exports second (.external name signature) = some definition := by
            simp only [exportedImports, named, exported, ite_true, found]
          simp only [Fundef.resolveImport, Fundef.importOf, assigned, Option.filter_some, typed,
            ite_true]
      | _ => simp at accepted
  next other =>
      have none := Option.isNone_iff_eq_none.mp accepted
      have kept :
          ((definitionMap second (names identifier)).bind
              (GlobDef.function (.external external arguments result callingConvention)).link?).getD
            (.function (.external external arguments result callingConvention)) =
            .function (.external external arguments result callingConvention) := by
        cases found : definitionMap second (names identifier) with
        | none => rfl
        | some definition =>
            apply GlobDef.link?_getD_of_keepCheck
            match definition, found with
            | .function (.internal _), found => exact absurd found (other _)
            | .function (.external _ _ _ _), _ | .variable _, _ =>
                simp [GlobDef.keepCheck, GlobDef.isInternal]
      show ((definitionMap second (names identifier)).bind _).getD _ = _
      rw [kept]
      simp only [Fundef.resolveImport, none]

end CertiLean.CompCert.V318.Clight

namespace CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/--
An external call at the external function `external` to which `importsOf` assigns the internal
function `definition` returns `result` with memory `finalMemory` when the Clight call of
`definition` with the arguments `arguments` in the checked program `callee` over `base` runs from
`memory`, with the empty continuation, to a return of `result` in `finalMemory` and records no
event.
-/
inductive Call (callee : CheckedProgram) (base : Runtime.Interface)
    (importsOf : Clight.ExternalFunction → Option Clight.Function) :
    Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop
  | run {external : Clight.ExternalFunction} {definition : Clight.Function}
      {arguments : List Value} {result : Value} {memory finalMemory : Memory.State}
      {traces : List base.Trace}
      (assigned : importsOf external = some definition)
      (steps :
        ClightSemantics.Steps (clightModel callee base) (Laws.Clight1FunctionEntry callee base)
          (.calling (.internal definition) arguments .stop memory) traces
          (.returning result .stop finalMemory))
      (silent : ∀ trace ∈ traces, trace = base.emptyTrace) :
      Call callee base importsOf external arguments memory base.emptyTrace result finalMemory

/-- The calls of `base` and the import calls `Call callee base importsOf`. -/
def extend (callee : CheckedProgram) (base : Runtime.Interface)
    (importsOf : Clight.ExternalFunction → Option Clight.Function) : Runtime.Interface :=
  externalUnion base (Call callee base importsOf)

/--
**The import calls follow the callee's certificate.** When `importsOf` assigns the external
function `external` the internal function `definition`, every trace of `base` is its empty trace,
and `definition` has a `ClightCallRun` in `callee` over `base` from the source state `state` with
the arguments `arguments` to `result` in `finalState`, then for every set `reserved` of caller
blocks, world `allocation` and memory `memory` related to `state`, with every `reserved` block
valid, argument values related to `arguments` and fixed by the casts to the parameter types of
`definition`, the import call at `external` with those argument values from `memory` returns a
value related to `result` in a memory related to `finalState`, in a world extending `allocation`
that avoids `reserved`, keeping the `reserved` blocks, and `result` satisfies `resultTyped`.
-/
theorem call_of_clightCallRun {callee : CheckedProgram} {base : Runtime.Interface}
    {importsOf : Clight.ExternalFunction → Option Clight.Function}
    {external : Clight.ExternalFunction} {definition : Clight.Function}
    (assigned : importsOf external = some definition)
    (silent : ∀ trace : base.Trace, trace = base.emptyTrace)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (run :
      ClightCallRun callee base projectionIds definition resultTyped arguments state finalState
        result)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (related : AllocationStateRelation projectionIds reserved allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted callee base memory (definition.parameters.map Prod.snd) argumentValues) :
    ∃ resultValue finalMemory finalAllocation,
      Call callee base importsOf external argumentValues memory base.emptyTrace resultValue
          finalMemory ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        resultTyped result := by
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩ :=
    run reserved allocation memory argumentValues definition
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one related valid
      argumentsRelated casted
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨resultValue, finalMemory, finalAllocation,
    .run assigned returned fun trace _ => silent trace, rest⟩

/--
**The resolution of a caller into its link over the import runtime, its traces proved.** The
concrete model of `program` over `extend (program.withInput linked compositeTypes) base
importsOf`, whose import calls run the assigned functions in the checked program of the link,
resolves into the global environment of `linked`, the in-place link of `program.input.rename
names` with `second`, over the calls of that runtime (`Runtime.linkResolution` with the imports
`Clight.Fundef.importOf importsOf`). It holds for an injective `names` that fixes the parameters
and local variables of each internal function of the program, when the link entry of each
external declaration of the program is the definition of its import (`imported`) and `base` has
no call at an external function to which `importsOf` assigns a function (`excludes`). The
premises `typed` and `realizes` of `Runtime.linkResolution` are proved: an imported function has
the declaration's type (`Clight.Fundef.importOf_typed`), and an import call is a run of the
assigned function in the link over the runtime (`Steps.ofRuntimeExtension`) whose traces, like
the trace of the call, are empty (`ClightSemantics.Model.EventsEq.of_silent`).
-/
def linkResolution (program : CheckedProgram) (base : Interface)
    {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    (fixes : ∀ identifier function,
      (identifier, .function (.internal function)) ∈ program.input.definitions →
        function.FixesLocals names)
    {second linked : Clight.ProgramInput}
    (link : (program.input.rename names).linkInPlace? second = some linked)
    (compositeTypes : linked.compositeTypes = program.input.compositeTypes)
    (importsOf : Clight.ExternalFunction → Option Clight.Function)
    (imported : ∀ identifier external arguments result callingConvention,
      (identifier, .function (.external external arguments result callingConvention)) ∈
          program.input.definitions →
        (Clight.linkEntry second.definitions (names identifier,
            .function (.external external arguments result callingConvention))).2 =
          .function ((Clight.Fundef.external external arguments result
            callingConvention).resolveImport (Clight.Fundef.importOf importsOf)))
    (excludes : ∀ {external definition arguments memory trace result memory'},
      importsOf external = some definition →
        ¬ base.externalCall external arguments memory trace result memory') :
    (clightModel program
        (extend (program.withInput linked compositeTypes) base importsOf)).Resolution
      (clightGlobals program (extend (program.withInput linked compositeTypes) base importsOf)
        linked (extend (program.withInput linked compositeTypes) base importsOf).externalCall)
      (Laws.Clight1FunctionEntry program
        (extend (program.withInput linked compositeTypes) base importsOf))
      (Laws.Clight1FunctionEntry (program.withInput linked compositeTypes)
        ((extend (program.withInput linked compositeTypes) base importsOf).withExternalCall
          (extend (program.withInput linked compositeTypes) base importsOf).externalCall)) :=
  Runtime.linkResolution program (extend (program.withInput linked compositeTypes) base importsOf)
    injective fixes link compositeTypes (fun call => call) (Clight.Fundef.importOf importsOf)
    imported Clight.Fundef.importOf_typed fun assigned call =>
      match call with
      | .inl call => (excludes (Clight.Fundef.importOf_external assigned) call).elim
      | .inr (.run assigned' steps silent) => by
          obtain rfl := Option.some.inj
            ((Clight.Fundef.importOf_external assigned).symm.trans assigned')
          exact ⟨_, Steps.ofRuntimeExtension (fun call => Or.inl call) steps,
            ClightSemantics.Model.EventsEq.of_silent
              (fun _ member => List.mem_singleton.mp member) silent⟩

end CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **The dispatcher calls no exported import**: when no exported identifier is the source
identifier of a name starting with `lean_`, the dispatcher has no call at an external function to
which `Clight.exportedImports exports definitions` assigns a function, the premise `excludes` of
`ImportRuntimeLayer.linkResolution` over `base := dispatcher program`. -/
theorem not_externalCall_dispatcher_of_exportedImports {program : CheckedProgram}
    {exports : List Clight.Ident} {definitions : List (Clight.Ident × Clight.GlobDef)}
    (fresh : ∀ name, LP64ClightContext.sourceIdentifier name ∈ exports →
      name.startsWith "lean_" = false)
    {external : Clight.ExternalFunction} {definition : Clight.Function}
    (assigned : Clight.exportedImports exports definitions external = some definition)
    {arguments : List Value} {memory finalMemory : Memory.State} {trace : Unit}
    {result : Value} :
    ¬ (dispatcher program).externalCall external arguments memory trace result
      finalMemory := by
  obtain ⟨name, signature, rfl, exported⟩ := Clight.exportedImports_eq_some assigned
  exact not_externalCall_dispatcher_of_startsWith (fresh name exported)

end CertiLean.EndToEnd
