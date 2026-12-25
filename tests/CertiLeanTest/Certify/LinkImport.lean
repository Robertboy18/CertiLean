/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.LinkCaller
import CertiLean.EndToEnd.Closing.Import

/-!
# Links through the import runtime

`importingProgram` is the C file `void f(void);`, a declaration of `f` at `duplicateIdentifier`
(LinkCaller's toy identifier), and `duplicateSecond` defines `f` there as `returnFunction`.
`importResolution` resolves the concrete model of `importingProgram` over its import runtime
(`ImportRuntimeLayer.extend`, over the interface without external calls) into their in-place
link (`ImportRuntimeLayer.linkResolution`). Every premise is closed here, and its trace clause
(`Model.Resolution.realizes`, `Model.EventsEq`) is proved in `ImportRuntimeLayer.linkResolution`,
not assumed. `importResolution_resolve`: it resolves the declaration of `f` to `returnFunction`.

`tagImportRuntime` is the import runtime of the caller's C file of LinkCaller: its call of the
external function named like the C function of `tagByte` runs that function in the callee's
program at its dispatcher. `tagByte_importCall`: that call follows the certificate of `tagByte`
(`tagByte.certified.refines`, `ImportRuntimeLayer.call_of_clightCallRun`).

`callerFirstResolution` resolves the caller's C file into its in-place link with the callee's,
caller first, with the caller's private names renamed apart (`callerNames`), over the import
runtime `callerImportRuntime`: it imports the C function of `tagByte` at its C name
(`callerImports`, `Clight.exportedImports`), and its call runs that function in the checked
program of the link (`callerFirstProgram`) at the caller's dispatcher. Every premise of
`ImportRuntimeLayer.linkResolution` is closed: the link succeeds (`callerFirst_link`), adds no
composite type (`callerFirst_compositeTypes`), links each external declaration of the caller to
its import (`callerFirst_imported`, `Clight.ProgramInput.importCheck` decided by the kernel), and
the dispatcher has no call at the import (`callerImports_excludes`). `callTag_linked`: every run
of `callTag` in the caller's program over `callerImportRuntime` is a run of `callTag`, renamed, in
the program of the link (`ClightCallRun.ofResolution`). No such run is proved here: the body
validator has no node for the import call, and a run of `tagByte` in the link, where its blocks
follow the caller's, does not follow from its certificate in its own program without a relocation
of its runs.
-/

namespace CertiLeanTest.Certify.LinkImport

open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLeanTest.Certify.LinkCallee CertiLeanTest.Certify.LinkCaller

/-- The external function of the declaration `void f(void);`. -/
def returnExternal : Clight.ExternalFunction :=
  .external "f" { arguments := [], result := .void }

/-- The C file `void f(void);`: the `EF_external` declaration of `returnExternal` at
`duplicateIdentifier`, public. -/
def importingInput : Clight.ProgramInput where
  compositeTypes := []
  definitions := [(duplicateIdentifier, .function (.external returnExternal [] .void {}))]
  publicNames := [duplicateIdentifier]
  main := .one

/-- `importingInput` with its empty composite environment. -/
def importingProgram : CheckedProgram where
  input := importingInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The imports of the link: `f` is `returnFunction`. -/
def returnImports : Clight.ExternalFunction → Option Clight.Function :=
  Clight.namedImports [("f", returnFunction)]

/-- `importingProgram` links in place with `duplicateSecond`
(`Clight.ProgramInput.linkableCheck`). -/
theorem importing_link :
    (importingProgram.input.rename id).linkInPlace? duplicateSecond =
      some ((importingProgram.input.rename id).merge duplicateSecond) :=
  Clight.ProgramInput.linkInPlace?_eq_some_of_linkableCheck (by decide +kernel)

example : ((duplicateSecond.merge importingInput).definitions.map Prod.fst).Nodup :=
  Clight.ProgramInput.merge_names_nodup (by decide +kernel) (by decide +kernel)

example : (duplicateIdentifier, .function (.internal returnFunction)) ∈
    (duplicateSecond.merge importingInput).definitions :=
  Clight.ProgramInput.internal_mem_merge (List.mem_singleton_self _) rfl

example : (duplicateIdentifier, .function (.external returnExternal [] .void {})) ∈
    (importingInput.merge importingInput).definitions :=
  Clight.ProgramInput.mem_merge_of_keepEntryCheck (by decide +kernel) (List.mem_singleton_self _)
    (by decide +kernel)

example : duplicateSecond.keepEntryCheck
    (duplicateIdentifier, .function (.external returnExternal [] .void {})) = false := by decide +kernel

#print axioms Clight.ProgramInput.mem_merge_of_keepEntryCheck

/-- The link adds no composite type. -/
theorem importing_compositeTypes :
    ((importingProgram.input.rename id).merge duplicateSecond).compositeTypes =
      importingProgram.input.compositeTypes := by
  kernel_rfl

/-- The link entry of the declaration of `f` is its import, `returnFunction`. -/
theorem importing_imported : ∀ identifier external arguments result callingConvention,
    (identifier, .function (.external external arguments result callingConvention)) ∈
        importingProgram.input.definitions →
      (Clight.linkEntry duplicateSecond.definitions (id identifier,
          .function (.external external arguments result callingConvention))).2 =
        .function ((Clight.Fundef.external external arguments result
          callingConvention).resolveImport (Clight.Fundef.importOf returnImports)) := by
  intro identifier external arguments result callingConvention member
  simp only [importingProgram, importingInput, List.mem_singleton, Prod.mk.injEq,
    Clight.GlobDef.function.injEq, Clight.Fundef.external.injEq] at member
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := member
  kernel_rfl

/-- **A resolution with an import, its trace clause proved**: the concrete model of
`importingProgram` over its import runtime at `returnImports` (the call of `f` runs
`returnFunction` in the program of the link, over the interface without external calls) resolves
into the in-place link of `importingProgram` with `duplicateSecond`
(`ImportRuntimeLayer.linkResolution`, every premise closed). -/
noncomputable def importResolution :=
  ImportRuntimeLayer.linkResolution importingProgram Interface.empty (names := id)
    (fun same => same) (fun _ _ member => by simp [importingProgram, importingInput] at member)
    importing_link importing_compositeTypes returnImports importing_imported fun _ call => call

/-- `importResolution` resolves the declaration of `f` to `returnFunction`. -/
theorem importResolution_resolve :
    importResolution.resolve (.external returnExternal [] .void {}) = .internal returnFunction := by
  kernel_rfl

/-- The C name of `tagByte` (its symbol stem, with the package of the callee's module). -/
abbrev tagName : String := "lp_certiLean_CertiLeanTest_Certify_LinkCallee_tagByte"

/-- The imports of the caller's C file: the C function of `tagByte` at its C name. -/
noncomputable def tagImports : Clight.ExternalFunction → Option Clight.Function :=
  Clight.namedImports [(tagName, tagByte.certified.function)]

/-- The import runtime of the caller's C file: the calls of the dispatcher of the callee's
program and the import call of `tagByte`, which runs the C function of `tagByte` in the callee's
program at its dispatcher (`ImportRuntimeLayer.extend`). -/
noncomputable def tagImportRuntime : Interface :=
  ImportRuntimeLayer.extend tagByte.certified.program (dispatcher tagByte.certified.program) tagImports

/-- **The import call of `tagByte` follows its certificate (compiler IR → C refinement)**: for every
terminating source run of the body of `tagByte` (with its calls closed, `ModuleCallRefines`) and
every memory related to its source state, the call of `tagImportRuntime` at the external function
named `tagName`, with every signature, from argument values related to the source arguments and
fixed by the casts to the parameter types, returns a value related to the source result in a
memory related to the source state after the call, as the certificate of `tagByte`
(`tagByte.certified.refines`) states for the C function
(`ImportRuntimeLayer.call_of_clightCallRun`). -/
theorem tagByte_importCall (signature : Clight.Signature)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped tagByte.certified.declaration.params.toList arguments)
    (bound :
      bindParams
          (CertiLean.Runtime.model (Source.Model.prims.closeCalls [tagByte.certified.declaration]))
          tagByte.certified.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState)
    (ran :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [tagByte.certified.declaration]))
        .empty entryState tagByte.certified.code (.returned result bodyState))
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (related : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted tagByte.certified.program (dispatcher tagByte.certified.program) memory
        (tagByte.certified.function.parameters.map Prod.snd) argumentValues) :
    ∃ resultValue finalMemory finalAllocation,
      tagImportRuntime.externalCall (.external tagName signature) argumentValues memory ()
          resultValue finalMemory ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result tagByte.certified.declaration.type := by
  obtain ⟨resultValue, finalMemory, finalAllocation, call, rest⟩ :=
    ImportRuntimeLayer.call_of_clightCallRun (importsOf := tagImports)
      (external := .external tagName signature)
      (by simp [tagImports, Clight.namedImports, List.lookup]) (fun _ => rfl)
      (tagByte.certified.refines.allArguments rfl arguments state entryState result bodyState typed
        bound ran)
      related valid argumentsRelated casted
  exact ⟨resultValue, finalMemory, finalAllocation, Or.inr call, rest⟩

/-! ### The caller-first link of the two C files through the import runtime -/

/-- The imports of the caller's C file from the callee's: at an external function whose name has
the source identifier `tagIdentifier`, the function that the callee's program defines there, the C
function of `tagByte` (`Clight.exportedImports`). -/
noncomputable def callerImports : Clight.ExternalFunction → Option Clight.Function :=
  Clight.exportedImports [tagIdentifier] tagByte.certified.program.input.definitions

/-- The renamed caller links in place with the callee, caller first
(`Clight.ProgramInput.linkableCheck`). -/
theorem callerFirst_link :
    (callerProgram.input.rename callerNames).linkInPlace? tagByte.certified.program.input =
      some (renamedCallerInput.merge tagByte.certified.program.input) :=
  Clight.ProgramInput.linkInPlace?_eq_some_of_linkableCheck (by decide +kernel)

/-- The caller-first link has the composite types of the caller's program: the caller names every
composite type of the callee. -/
theorem callerFirst_compositeTypes :
    (renamedCallerInput.merge tagByte.certified.program.input).compositeTypes =
      callerProgram.input.compositeTypes := by
  have named : (tagByte.certified.program.input.compositeTypes.filter fun composite =>
      composite.name ∉
        renamedCallerInput.compositeTypes.map Clight.CompositeDefinition.name).isEmpty =
      true := by
    decide +kernel
  show _ ++ _ = _
  rw [List.isEmpty_iff.mp named, List.append_nil]
  rfl

/-- The checked program of the caller-first link (`checkProgram_withInput`). -/
noncomputable def callerFirstProgram : CheckedProgram :=
  callerProgram.withInput (renamedCallerInput.merge tagByte.certified.program.input)
    callerFirst_compositeTypes

/-- The import runtime of the caller's C file in the caller-first link: the calls of the
caller's dispatcher and the import call of `tagByte`, which runs the C function of `tagByte` in
`callerFirstProgram` at that dispatcher (`ImportRuntimeLayer.extend`). -/
noncomputable def callerImportRuntime : Interface :=
  ImportRuntimeLayer.extend callerFirstProgram (dispatcher callerProgram) callerImports

/-- The link entry of each external declaration of the caller's program, renamed by
`callerNames`, with the callee's definitions is its import at `callerImports`: the declaration of
`tagByte` becomes its C function, every other declaration is kept
(`Clight.ProgramInput.importCheck`, decided by the kernel). -/
theorem callerFirst_imported : ∀ identifier external arguments result callingConvention,
    (identifier, .function (.external external arguments result callingConvention)) ∈
        callerProgram.input.definitions →
      (Clight.linkEntry tagByte.certified.program.input.definitions (callerNames identifier,
          .function (.external external arguments result callingConvention))).2 =
        .function ((Clight.Fundef.external external arguments result
          callingConvention).resolveImport (Clight.Fundef.importOf callerImports)) :=
  Clight.ProgramInput.linkEntry_eq_resolveImport_of_importCheck (by decide +kernel)

/-- The caller's dispatcher has no call at an external function that `callerImports` imports:
the only exported name, the C name of `tagByte`, does not start with `lean_`
(`not_externalCall_dispatcher_of_exportedImports`). -/
theorem callerImports_excludes {external : Clight.ExternalFunction}
    {definition : Clight.Function} {arguments : List Value} {memory finalMemory : Memory.State}
    {trace : Unit} {result : Value} (assigned : callerImports external = some definition) :
    ¬ (dispatcher callerProgram).externalCall external arguments memory trace result
      finalMemory :=
  not_externalCall_dispatcher_of_exportedImports (fun _ member => by
    obtain rfl := EmitC.LP64ClightContext.sourceIdentifier_injective (List.mem_singleton.mp member)
    simp) assigned

/-- **The resolution of the caller into the caller-first link (every premise closed)**: the
concrete model of the caller's program over `callerImportRuntime` resolves into the global
environment of the in-place link of the renamed caller with the callee
(`ImportRuntimeLayer.linkResolution`): `callerNames` is injective and fixes the caller's locals,
the link succeeds (`callerFirst_link`) and adds no composite type, each external declaration is
linked to its import (`callerFirst_imported`), and the dispatcher calls no import
(`callerImports_excludes`). -/
noncomputable def callerFirstResolution :=
  ImportRuntimeLayer.linkResolution callerProgram (dispatcher callerProgram)
    (Clight.Ident.swapAll_injective callerCopies) callerNames_fixesLocals callerFirst_link
    callerFirst_compositeTypes callerImports callerFirst_imported callerImports_excludes

/-- `callerFirstResolution` resolves the caller's declaration of `tagByte` (`tagDeclaration`)
to its C function. -/
theorem callerFirstResolution_resolve {declaration : Clight.Fundef}
    (declared : tagDeclaration = .function declaration) :
    callerFirstResolution.resolve declaration = .internal tagByte.certified.function := by
  unfold tagDeclaration at declared
  injection declared with declared
  subst declared
  kernel_rfl

/-- **A run of `callTag` in the caller-first link**: every run of the C function of `callTag`
(`callTagInput.function`) in the caller's program over `callerImportRuntime`, whose call of
`tagByte` runs its C function in the link, is a run of that function renamed by `callerNames` in
the checked program of the caller-first link, where the call of `tagByte` is the internal call of
its C function (`ClightCallRun.ofResolution` of `callerFirstResolution`). The run in the caller's
program is the hypothesis: no `ClightCallRun` of `callTag` over `callerImportRuntime` is proved,
since the body validator has no node for the import call. -/
theorem callTag_linked {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run : ClightCallRun callerProgram callerImportRuntime dispatcherIds callTagInput.function
      resultTyped arguments state finalState result) :
    ClightCallRun callerFirstProgram
      (callerImportRuntime.withExternalCall callerImportRuntime.externalCall) dispatcherIds
      (callTagInput.function.rename callerNames) resultTyped arguments state finalState result :=
  ClightCallRun.ofResolution callerFirstResolution
    (callerNames_fixesLocals _ _ (callTagInput.function_mem callTagInput_lookup)) run

/-- info: #assert_axioms: checked 18, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms importingProgram importing_link importing_compositeTypes importing_imported
  importResolution importResolution_resolve tagImportRuntime tagByte_importCall callerImports
  callerFirst_link callerFirst_compositeTypes callerFirstProgram callerImportRuntime
  callerFirst_imported callerImports_excludes callerFirstResolution callerFirstResolution_resolve
  callTag_linked

end CertiLeanTest.Certify.LinkImport
