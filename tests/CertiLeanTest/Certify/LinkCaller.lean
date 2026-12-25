/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.LinkCallee
import CertiLean.Tactic.Certify.Linked
import CertiLean.CompCert.V318.Concrete.Link
import CertiLean.EndToEnd.Closing.Link
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.Base.Kernel

/-!
# The caller module of the linking tests

`callTag` calls `LinkCallee.tagByte`, a function of another module. Lean keeps no impure LCNF of
`tagByte` here: the recording of `callTag` keeps its declaration and the signature of `tagByte`
(`Recording.otherModuleDeclarations`). The premises of the contract of the call
(`callsRefine_importModule`) hold for the two modules:

* `namesDisjoint`: no declaration of the caller is named like the callee's (`NamesDisjoint`);
* `signaturesAgree`: the caller's signature of `tagByte` has the parameter and result types of the
  callee's declaration (`SignaturesAgree`), so the typed import keeps every call that the caller
  makes with a byte argument (`importModule_call`);
* `callsRefine`: the certificate `tagByte.certified.refines` of the callee module is the contract of
  the calls of `tagByte` that the caller's declarations type (compiler IR → C refinement), in the checked
  program of the callee; the runtime of both is `dispatcher`.

CompCert does not link the C files of the two modules (`not_linkable`): both define the
variable `_G_initialized` of Lean's module initializer, which neither makes public, and CompCert's
`link_prog` rejects two programs that define a name that is not public in both. The caller's
program (`callerProgram`, from the evaluation of the pipeline on `callerRecording`) declares
`tagByte` as an `EF_external` function (`tagDeclaration_mem`) with the types of the callee's C
function (`declaresFunction`), and the callee's program defines that function (`calleeLookup`,
and at its definition map, CompCert's `prog_defmap`, `calleeDefinitionMap`). Two lookups follow:

* `merge_resolves_tagIdentifier`: the global environment of `Clight.ProgramInput.merge` of the two
  programs, the in-place link that they would have if CompCert linked them, holds the C function
  of `tagByte` at its identifier;
* `declarationProgram_linkInPlace_resolves`: the program `declarationProgram` of the caller's
  declaration of `tagByte` alone is linkable with the callee's program
  (`declarationProgram_linkable`, an instance of `Clight.ProgramInput.Linkable`, so CompCert links
  the two), and the global environment of their in-place link
  (`Clight.ProgramInput.linkInPlace?`, whose blocks are not numbered as in CompCert's link) holds
  the C function of `tagByte` at its identifier.

`duplicateFirst_linkable` is a counterexample to a link that reads the first
definition of a name: CompCert's definition map keeps the last one.

`certilean callTag` rejects the caller: the body validator has no case for the call of a
function of another module, and leaves a hole at it. The call nodes of the body validator
(`CallTarget`, `CallLetTarget`) ask for an internal function of the program at the callee's
identifier, and the caller's program has none at the identifier of `tagByte`
(`tagIdentifier_not_internal`): its definition there is the `EF_external` declaration, and
`dispatcher` steps an external call only by a rule of the runtime layers it stacks
(`externalCall_dispatcher_iff`), which do not include the callee's contract. CompCert does not
link the two C files as they are (`not_linkable`). With the caller's private names renamed apart
(`callerNames`, an injective renaming that fixes the caller's locals, so that every run of the
caller's program is a run of the renamed one, `callerRenaming`) the two link, callee first
(`twoBody_linkable`), the program of the link holds, at the identifier of `callTag`, the function
that the pipeline lowers from `callTag`, renamed (`twoBody_callTag`, with `callTagInput_name` and
`callTagInput_lookup`), and the contract `callsRefine` holds there (`twoBody_callsRefine`). No
theorem here moves a run of the caller's body into that program: the link places the caller's
blocks after the callee's, and the caller's program runs the call of `tagByte` as an external call.
The library moves the runs of a program into a global environment that keeps its blocks and
defines a function that the program declares external (`ClightSemantics.Steps.resolve`,
`ClightCallRun.ofResolution`, `linkResolution` for a link), when each external call of that
function is a run of the definition there (`ClightSemantics.Model.Resolution.realizes`); these
tests build no such resolution for the link of the caller. CertiLeanTest.Certify.LinkImport builds
one for a toy link (`LinkImport.importResolution`) and the import runtime of the caller's C file,
whose call of `tagByte` runs it in the callee's program and follows its certificate there
(`LinkImport.tagByte_importCall`); no certificate of `callTag` over that runtime is proved.
CertiLeanTest.Certify.LinkImportCall states the contract of the caller's calls of `tagByte` as
external calls of the generated runtime of the caller's program over the import interface of the
callee's program (`LinkImportCall.tagByte_importCallsRefine`, from `callsRefine`, every premise
closed); no node of the body validator uses it yet, so `certilean callTag` still rejects
the caller. The separate `with_imports` command checks the caller together with the recompiled
body of `tagByte` and leaves the imported code out of the module afterwards.
-/

namespace CertiLeanTest.Certify.LinkCaller

open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLeanTest.Certify.LinkCallee

/-- A call of `tagByte`, a function of the callee module. -/
def callTag (x : UInt8) : Option (UInt8 × UInt8) := tagByte x

/-- The recording of `callTag`: its impure declaration and the signature of `tagByte`. -/
def callerRecording : Recording := recording_of% callTag

/-- No declaration of the caller is named like the declaration of `tagByte`. -/
theorem namesDisjoint :
    NamesDisjoint [tagByte.certified.declaration] callerRecording.localDeclarations.toList := by
  unfold NamesDisjoint
  decide +kernel

/-- The caller's signature of `tagByte` has the parameter and result types of its declaration. -/
theorem signaturesAgree :
    SignaturesAgree callerRecording.otherModuleDeclarations.toList
      [tagByte.certified.declaration] := by
  intro signature mem d member _
  rw [List.mem_singleton] at member
  subst member
  obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp mem
  have single : callerRecording.otherModuleDeclarations.toList.length = 1 := by decide +kernel
  obtain rfl : index = 0 := by omega
  exact ⟨rfl, rfl⟩

/-- A closed call of `tagByte` on a byte is a call of the primitives of its caller. -/
theorem importModule_call {primitives : Runtime.Primitives} {argument : Runtime.Value}
    (typed : GeneratedValueType argument (.const ``UInt8 []))
    {state finalState : Runtime.State} {result : Runtime.Value}
    (call :
      (primitives.closeCalls [tagByte.certified.declaration]).call ``tagByte [argument] state
        finalState result) :
    (primitives.importModule [tagByte.certified.declaration]).call ``tagByte [argument] state
      finalState result :=
  signaturesAgree.importModule_call
    (signature := callerRecording.otherModuleDeclarations.toList[0]'(by decide +kernel))
    (List.getElem_mem _) (.cons typed .nil) call

/-- The certificate of `tagByte` is the contract of the calls of `tagByte` that the declarations
of the caller type, in the checked program of `tagByte`. -/
theorem callsRefine :
    CallsRefine tagByte.certified.program (dispatcher tagByte.certified.program) dispatcherIds
      callerRecording.localDeclarations.toList tagByte.certified.input.functions
      (Source.Model.prims.importModule [tagByte.certified.declaration]).call :=
  tagByte.certified.ready.toCalleeEntryReady.callsRefine_importModule tagByte.certified.refines rfl
    namesDisjoint.resultTypesAgree

noncomputable section

kernel_eval callerEvaluation : Evaluation := evaluate Config.lp64 callerRecording

/-- The facts of every stage of `callerEvaluation`. -/
theorem callerValid : callerEvaluation.Valid Config.lp64 callerRecording :=
  evaluate_valid callerEvaluation_eq

kernel_eval callerSections : Clight.GeneratedSections :=
  Clight.build callerRecording.moduleName callerRecording.emitEnvironment
    callerRecording.localDeclarations

/-- The checks of `callerEvaluation` that `evaluate` does not compute: the rendering of its typed
sections, and the freshness of its lowered names for the LP64 prelude. -/
theorem callerChecks : callerEvaluation.Checks Config.lp64Facts callerRecording where
  render_eq := callerValid.render_eq_of_build callerSections_eq <| by
    simp only [callerSections, Clight.GeneratedSections.render,
      InitializationClight.Program.render, InitializationClight.Section.render,
      InitializationClight.importedDeclarationText,
      InitializationClight.renderStatements, InitializationClight.Statement.render,
      Surface.Expr.render, Surface.IntegerSuffix.render, List.map_cons, List.map_nil]
    decide +kernel
  own := by decide +kernel
  disjoint := by decide +kernel

/-- The checked Clight program of the caller's C file. -/
def callerProgram : CheckedProgram := callerValid.program Config.lp64Facts callerChecks

/-- The CompCert identifier of the C function of `tagByte`. -/
abbrev tagIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lp_certiLean_CertiLeanTest_Certify_LinkCallee_tagByte"

/-- The C function of `tagByte` has the identifier `tagIdentifier`. -/
theorem identifier_eq : tagByte.certified.input.identifier = tagIdentifier := by kernel_rfl

kernel_eval tagDeclaration : Clight.GlobDef :=
  (match evaluate Config.lp64 callerRecording with
    | .ok evaluation => evaluation.lowered.definitions.lookup tagIdentifier
    | .error _ => none : Option Clight.GlobDef)

/-- The caller's lowered file has the definition `tagDeclaration` at `tagIdentifier`. -/
theorem tagDeclaration_lookup :
    callerEvaluation.lowered.definitions.lookup tagIdentifier = some tagDeclaration := by
  kernel_rfl

/-- The emitted function of `callTag`, the first definition of `callerEvaluation`, as an input of
the closing route (`callTagInput_name`). -/
def callTagInput : Closing.Input where
  recording := callerRecording
  evaluation := callerEvaluation
  inlineClosure := false
  valid := callerValid
  checks := callerChecks.defined
  filtered := false
  kept _ := callerChecks.withoutDefined_eq
  clight1 := Bool.noConfusion
  definable := callerChecks.definesOnly _ _
  index := 0
  index_lt := by decide +kernel

/-- `callTagInput` is the function that the pipeline emits from the declaration of `callTag`. -/
theorem callTagInput_name : callTagInput.declaration.name = ``callTag := by
  kernel_rfl

/-- The caller's lowered file defines the identifier of the C function of `callTag`
(`Closing.Input.identifier`, the CompCert identifier of the C name that the emitter gives
`callTag`) as the Clight function that the pipeline lowers from it (`Closing.Input.function`).

The C name is the symbol stem of `callTag` in the recording (`Recording.symbolStem`), which Lean
computes from the package of the module (`Lean.getSymbolStem`): `lake build` gives the module its
package, `certiLean`, so the stem is `lp_certiLean_CertiLeanTest_Certify_LinkCaller_callTag`,
and `lake env lean` checks the file outside its package, so the stem is
`l_CertiLeanTest_Certify_LinkCaller_callTag`. A lookup at a written C name holds in one of the
two only; the identifier of `callTagInput` holds in both. The imported `tagByte` has the package
that its olean records under both, so `tagIdentifier` is written out. -/
theorem callTagInput_lookup :
    callerEvaluation.lowered.definitions.lookup callTagInput.identifier =
      some (.function (.internal callTagInput.function)) := by
  kernel_rfl

/-- The caller's program has the definition `tagDeclaration` at `tagIdentifier`. -/
theorem tagDeclaration_mem : (tagIdentifier, tagDeclaration) ∈ callerProgram.input.definitions :=
  callerValid.mem_program Config.lp64Facts callerChecks (mem_of_lookup tagDeclaration_lookup)

/-- The caller's definition at `tagIdentifier` declares the C function of `tagByte`: an external
function with its parameter types, return type and calling convention. -/
theorem declaresFunction : tagDeclaration.DeclaresFunction tagByte.certified.input.function := by
  unfold tagDeclaration Clight.GlobDef.DeclaresFunction
  exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- The callee's program defines the C function of `tagByte` at `tagIdentifier`. -/
theorem calleeLookup : tagByte.certified.program.input.definitions.lookup tagIdentifier =
    some (.function (.internal tagByte.certified.input.function)) := by
  kernel_rfl

/-- The callee's definition map (`Clight.definitionMap`, CompCert's `prog_defmap`) has the C
function of `tagByte` at `tagIdentifier`: the names of the callee's program are distinct, so its
definition map is its lookup (`Clight.definitionMap_eq_lookup`). -/
theorem calleeDefinitionMap :
    Clight.definitionMap tagByte.certified.program.input.definitions tagIdentifier =
      some (.function (.internal tagByte.certified.input.function)) :=
  (Clight.definitionMap_eq_lookup tagByte.certified.input.programCertificate.definitionNamesNodup
    _).trans calleeLookup

/-- The global environment of the merge of the caller's program with the callee's
(`Clight.ProgramInput.merge`, their in-place link if CompCert linked them) has a block at the
identifier of `tagByte` that holds the C function of `tagByte`
(`Global.ofProgram_merge_resolved`). -/
theorem merge_resolves_tagIdentifier : ∃ block,
    (Global.ofProgram (callerProgram.input.merge tagByte.certified.program.input)).findSymbol
        tagIdentifier = some block ∧
      (Global.ofProgram (callerProgram.input.merge tagByte.certified.program.input)).findDefinition
        block = some (.function (.internal tagByte.certified.input.function)) :=
  Global.ofProgram_merge_resolved
    (callerValid.programCertificate Config.lp64Facts callerChecks).definitionNamesNodup
    tagDeclaration_mem declaresFunction.isExternalDeclaration calleeDefinitionMap

/-- **The caller's program has no internal function at the identifier of `tagByte`**: its
definition there is `tagDeclaration` (`tagDeclaration_mem`), an `EF_external` declaration
(`declaresFunction`), and the names of its definitions are distinct. -/
theorem tagIdentifier_not_internal (function : Clight.Function) :
    (tagIdentifier, .function (.internal function)) ∉ callerProgram.input.definitions := by
  intro member
  have nodup := (callerValid.programCertificate Config.lp64Facts callerChecks).definitionNamesNodup
  obtain ⟨block, symbol, found⟩ := Global.ofDefinitions_member_resolution
    callerProgram.input.publicNames _ nodup _ _ member
  obtain ⟨block', symbol', found'⟩ := Global.ofDefinitions_member_resolution
    callerProgram.input.publicNames _ nodup _ _ tagDeclaration_mem
  obtain rfl : block = block' := Option.some.inj (symbol.symm.trans symbol')
  have same : tagDeclaration = .function (.internal function) :=
    Option.some.inj (found'.symm.trans found)
  have external := declaresFunction.isExternalDeclaration
  rw [same] at external
  exact Bool.false_ne_true external

/-- The CompCert identifier of `_G_initialized`, the `static` variable of Lean's module
initializer (`emitLegacyInitFn`). -/
abbrev initializedIdentifier : Clight.Ident := LP64ClightContext.sourceIdentifier "_G_initialized"

/-- **CompCert does not link the C files of the caller and the callee**: both define
`_G_initialized`, which the caller's does not make public
(`Clight.ProgramInput.not_linkable_of_private`). -/
theorem not_linkable : ¬ callerProgram.input.Linkable tagByte.certified.program.input :=
  Clight.ProgramInput.not_linkable_of_private (identifier := initializedIdentifier)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The program of the caller's declaration of `tagByte` alone, public, with the `main` of the
callee's program and no composite types. -/
def declarationProgram : Clight.ProgramInput where
  compositeTypes := []
  definitions := [(tagIdentifier, tagDeclaration)]
  publicNames := [tagIdentifier]
  main := tagByte.certified.program.input.main

/-- The program of the caller's declaration of `tagByte` and the callee's program are linkable:
the one name they both define is the identifier of `tagByte`, public in both, where an
`EF_external` declaration and an internal function link; `Clight.ProgramInput.linkableCheck`
accepts them (`Clight.ProgramInput.linkable_of_linkableCheck`). -/
theorem declarationProgram_linkable :
    declarationProgram.Linkable tagByte.certified.program.input :=
  Clight.ProgramInput.linkable_of_linkableCheck (by decide +kernel)

/-- **The caller's declaration of `tagByte` links with the callee's C file**: the in-place link
of `declarationProgram` with the callee's program succeeds (as CompCert's link does,
`declarationProgram_linkable`), and its global environment has a block at the identifier of
`tagByte` that holds the C function of `tagByte` (`Global.ofProgram_linkInPlace_resolved`). -/
theorem declarationProgram_linkInPlace_resolves : ∃ linked,
    declarationProgram.linkInPlace? tagByte.certified.program.input = some linked ∧ ∃ block,
      (Global.ofProgram linked).findSymbol tagIdentifier = some block ∧
        (Global.ofProgram linked).findDefinition block =
          some (.function (.internal tagByte.certified.input.function)) := by
  have link :=
    Clight.ProgramInput.linkInPlace?_eq_some_iff.mpr ⟨declarationProgram_linkable, rfl⟩
  exact ⟨_, link, Global.ofProgram_linkInPlace_resolved link
    (List.nodup_cons.mpr ⟨by simp, .nil⟩) (List.mem_singleton_self _)
    declaresFunction.isExternalDeclaration calleeDefinitionMap⟩

/-- The callee's program and the program of the caller's declaration of `tagByte` are linkable
in this order too: `Clight.ProgramInput.linkableCheck` accepts them
(`Clight.ProgramInput.linkable_of_linkableCheck`). -/
theorem calleeFirst_linkable : tagByte.certified.program.input.Linkable declarationProgram :=
  Clight.ProgramInput.linkable_of_linkableCheck (by decide +kernel)

/-- The link with `declarationProgram` changes no definition of the callee's program
(`Clight.linkEntry`): `Clight.ProgramInput.keepCheck` accepts the two programs
(`Clight.ProgramInput.linkEntry_eq_of_keepCheck`). -/
theorem calleeEntries_unchanged :
    ∀ entry ∈ tagByte.certified.program.input.definitions,
      Clight.linkEntry declarationProgram.definitions entry = entry :=
  Clight.ProgramInput.linkEntry_eq_of_keepCheck (by decide +kernel)

/-- The merge of the callee's program with `declarationProgram` has the composite types of the
callee's program: `declarationProgram` has none. -/
theorem calleeFirst_compositeTypes :
    (tagByte.certified.program.input.merge declarationProgram).compositeTypes =
      tagByte.certified.program.input.compositeTypes := by
  simp [Clight.ProgramInput.merge, declarationProgram]

/-- The checked program of the in-place link of the callee's program with `declarationProgram`
(`checkProgram_withInput`). -/
noncomputable def calleeFirstProgram : CheckedProgram :=
  tagByte.certified.program.withInput (tagByte.certified.program.input.merge declarationProgram)
    calleeFirst_compositeTypes

/-- `calleeFirstProgram` is the checked program of the in-place link of the callee's program with
`declarationProgram`. -/
theorem calleeFirst_link :
    tagByte.certified.program.input.linkInPlace? declarationProgram =
        some calleeFirstProgram.input ∧
      checkProgram calleeFirstProgram.input = .ok calleeFirstProgram :=
  ⟨Clight.ProgramInput.linkInPlace?_eq_some_iff.mpr ⟨calleeFirst_linkable, rfl⟩,
    checkProgram_withInput _ _ _⟩

/-- **The certificate of `tagByte` is the contract of the calls of `tagByte` that the caller's
declarations type in the program of the link (compiler IR → C refinement)**: `callsRefine` in
`calleeFirstProgram`, the checked program of the in-place link of the callee's program with
`declarationProgram`, at its dispatcher. The certificate moves into the link
(`ModuleCertified.ofLinkInPlace`) since the link changes no definition of the callee's program
(`calleeEntries_unchanged`) and adds no composite type (`calleeFirst_compositeTypes`). -/
theorem calleeFirst_callsRefine :
    CallsRefine calleeFirstProgram (dispatcher calleeFirstProgram) dispatcherIds
      callerRecording.localDeclarations.toList tagByte.certified.input.functions
      (Source.Model.prims.importModule [tagByte.certified.declaration]).call :=
  callsRefine_importModule
    ((tagByte.certified.ready.toCalleeEntryReady.moduleCertified
      tagByte.certified.refines).ofLinkInPlace calleeFirst_link.1 calleeEntries_unchanged
        calleeFirst_compositeTypes)
    (List.forall_mem_singleton.2 rfl)
    (fun name _ _ _ _ primitive =>
      ite_eq_right fun same : name = tagByte.certified.input.declaration.name =>
        tagByte.certified.ready.toCalleeEntryReady.notExtern
          (same ▸ Source.Model.Prim.mem_primNames primitive))
    namesDisjoint.resultTypesAgree

/-- The identifier that `duplicateFirst` defines twice. -/
abbrev duplicateIdentifier : Clight.Ident := .bit0 .one

/-- The C function `void f(void) {}`. -/
def skipFunction : Clight.Function where
  returnType := .void
  callingConvention := {}
  parameters := []
  variables := []
  temporaries := []
  body := .skip

/-- The C function `void f(void) { return; }`. -/
def returnFunction : Clight.Function where
  returnType := .void
  callingConvention := {}
  parameters := []
  variables := []
  temporaries := []
  body := .return none

/-- The first program of the counterexample: at `duplicateIdentifier` the internal
function `skipFunction`, then an `EF_external` declaration, the name public. -/
def duplicateFirst : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(duplicateIdentifier, .function (.internal skipFunction)),
      (duplicateIdentifier,
        .function (.external (.external "f" { arguments := [], result := .void }) [] .void {}))]
  publicNames := [duplicateIdentifier]
  main := .one

/-- The second program of the counterexample: the internal function `returnFunction` at
`duplicateIdentifier`, public. -/
def duplicateSecond : Clight.ProgramInput where
  compositeTypes := []
  definitions := [(duplicateIdentifier, .function (.internal returnFunction))]
  publicNames := [duplicateIdentifier]
  main := .one

/-- **The counterexample links, as under CompCert.** CompCert's definition map of
`duplicateFirst` (`Clight.definitionMap`, `prog_defmap`) keeps its last definition of
`duplicateIdentifier`, the `EF_external` declaration, which links with the internal function of
`duplicateSecond`, so the two programs are `Linkable`. A check of the first definitions, two
internal functions, which never link, would reject them. -/
theorem duplicateFirst_linkable : duplicateFirst.Linkable duplicateSecond where
  main_eq := rfl
  definitions identifier definition definition' found found' := by
    by_cases same : identifier = duplicateIdentifier
    · subst same
      simp only [duplicateFirst, duplicateSecond, Clight.definitionMap_cons,
        Clight.definitionMap_nil, ite_true, Option.none_or, Option.some_or,
        Option.some.injEq] at found found'
      subst found found'
      exact ⟨List.mem_singleton_self _, List.mem_singleton_self _, rfl⟩
    · simp [duplicateFirst, Clight.definitionMap_cons, same] at found
  compositeTypes _ member := by simp [duplicateFirst] at member

example : duplicateFirst.linkableCheck duplicateSecond = true := by decide +kernel

example : ({ duplicateFirst with definitions := duplicateFirst.definitions.reverse } :
    Clight.ProgramInput).linkableCheck duplicateSecond = false := by decide +kernel

example : duplicateFirst.linkableCheck { duplicateSecond with publicNames := [] } = false := by
  decide +kernel

example : duplicateFirst.linkableCheck { duplicateSecond with main := .bit0 .one } = false := by
  decide +kernel

example : ({ duplicateFirst with compositeTypes := [⟨.one, .struct, [], {}⟩] } :
    Clight.ProgramInput).linkableCheck
    { duplicateSecond with compositeTypes := [⟨.one, .union, [], {}⟩] } = false := by
  decide +kernel

/-- The in-place link of the counterexample has CompCert's definition at
`duplicateIdentifier` (`Clight.ProgramInput.definitionMap_merge`): the internal function of
`duplicateSecond`. -/
theorem duplicateFirst_definitionMap_merge :
    Clight.definitionMap (duplicateFirst.merge duplicateSecond).definitions duplicateIdentifier =
      some (.function (.internal returnFunction)) :=
  (Clight.ProgramInput.definitionMap_merge duplicateFirst_linkable _).trans rfl

/-! ### The link of the two C files with the caller's private names renamed apart

Each C file has its own `static` names: the C files of the caller and the callee both define
`_G_initialized` and the `static inline` functions `lean_box`, `lean_io_result_mk_ok`,
`lean_usize_to_nat` and `lean_unsigned_to_nat` of `lean.h`, none of them public (`not_linkable`).
`callerNames` exchanges each of these identifiers with a fresh one (`Clight.Ident.swapAll`, an
injective renaming); it fixes the parameters and local variables of the caller's functions
(`callerNames_fixesLocals`), so every run of the caller's program is a run of its renamed program
(`callerRenaming`, `Concrete.Steps.ofRenaming`). The renamed caller links with the callee
(`twoBody_linkable`), and the program of their in-place link, callee first (`twoBodyProgram`),
holds both bodies: the C function of `tagByte` and the renamed C function of `callTag`
(`twoBody_callTag`). The certificate of `tagByte` is the contract of the caller's calls there
(`twoBody_callsRefine`). -/

/-- The identifier `name` and the fresh identifier `name ++ "_LinkCaller"`. -/
abbrev callerCopy (name : String) : Clight.Ident × Clight.Ident :=
  (LP64ClightContext.sourceIdentifier name,
    LP64ClightContext.sourceIdentifier (name ++ "_LinkCaller"))

/-- The private names that the C files of the caller and the callee both define, each with the
fresh name of the caller's copy. -/
def callerCopies : List (Clight.Ident × Clight.Ident) :=
  ["_G_initialized", "lean_box", "lean_io_result_mk_ok", "lean_usize_to_nat",
    "lean_unsigned_to_nat"].map callerCopy

/-- The renaming of the caller's private names apart from the callee's: the exchange of each
pair of `callerCopies` (`Clight.Ident.swapAll`). -/
abbrev callerNames : Clight.Ident → Clight.Ident := Clight.Ident.swapAll callerCopies

/-- `callerNames` fixes the parameters and local variables of every internal function of the
caller's program: `Clight.ProgramInput.localsFixed` accepts it
(`Clight.ProgramInput.fixesLocals_of_localsFixed`). -/
theorem callerNames_fixesLocals : ∀ identifier function,
    (identifier, .function (.internal function)) ∈ callerProgram.input.definitions →
      function.FixesLocals callerNames :=
  fun _ _ => Clight.ProgramInput.fixesLocals_of_localsFixed (by decide +kernel)

/-- The renaming of the concrete model of the caller's program at its dispatcher to the global
environment of its renamed program (`Concrete.clightRenaming` for `callerNames`): an instance of
`ClightSemantics.Model.Renaming`. -/
noncomputable def callerRenaming :=
  clightRenaming callerProgram (dispatcher callerProgram)
    (Clight.Ident.swapAll_injective callerCopies) callerNames_fixesLocals

/-- The caller's program with its private names renamed apart from the callee's
(`callerNames`). -/
noncomputable def renamedCallerInput : Clight.ProgramInput :=
  callerProgram.input.rename callerNames

/-- **The renamed caller links with the callee**, callee first: `Clight.ProgramInput.linkableCheck`
accepts them (`Clight.ProgramInput.linkable_of_linkableCheck`). -/
theorem twoBody_linkable : tagByte.certified.program.input.Linkable renamedCallerInput :=
  Clight.ProgramInput.linkable_of_linkableCheck (by decide +kernel)

/-- The link with the renamed caller changes no definition of the callee's program
(`Clight.linkEntry`): `Clight.ProgramInput.keepCheck` accepts the two programs
(`Clight.ProgramInput.linkEntry_eq_of_keepCheck`). -/
theorem twoBody_unchanged :
    ∀ entry ∈ tagByte.certified.program.input.definitions,
      Clight.linkEntry renamedCallerInput.definitions entry = entry :=
  Clight.ProgramInput.linkEntry_eq_of_keepCheck (by decide +kernel)

/-- The merge of the callee's program with the renamed caller has the composite types of the
callee's program: the callee names every composite type of the caller. -/
theorem twoBody_compositeTypes :
    (tagByte.certified.program.input.merge renamedCallerInput).compositeTypes =
      tagByte.certified.program.input.compositeTypes := by
  have named : (renamedCallerInput.compositeTypes.filter fun composite =>
      composite.name ∉
        tagByte.certified.program.input.compositeTypes.map Clight.CompositeDefinition.name).isEmpty =
      true := by
    decide +kernel
  show _ ++ _ = _
  rw [List.isEmpty_iff.mp named, List.append_nil]

/-- The checked program of the in-place link of the callee's program with the renamed caller
(`checkProgram_withInput`). -/
noncomputable def twoBodyProgram : CheckedProgram :=
  tagByte.certified.program.withInput (tagByte.certified.program.input.merge renamedCallerInput)
    twoBody_compositeTypes

/-- `twoBodyProgram` is the checked program of the in-place link of the callee's program with the
renamed caller. -/
theorem twoBody_link :
    tagByte.certified.program.input.linkInPlace? renamedCallerInput = some twoBodyProgram.input ∧
      checkProgram twoBodyProgram.input = .ok twoBodyProgram :=
  ⟨Clight.ProgramInput.linkInPlace?_eq_some_iff.mpr ⟨twoBody_linkable, rfl⟩,
    checkProgram_withInput _ _ _⟩

/-- **The program of the link holds the caller's body**: the global environment of
`twoBodyProgram` has a block at the identifier of the C function of `callTag`
(`callTagInput.identifier`) that holds the Clight function that the pipeline lowers from `callTag`
(`callTagInput.function`, `callTagInput_name`) renamed by `callerNames`
(`Global.ofProgram_linkInPlace_member`), which the callee's program does not define. -/
theorem twoBody_callTag : ∃ block,
    (Global.ofProgram twoBodyProgram.input).findSymbol callTagInput.identifier = some block ∧
      (Global.ofProgram twoBodyProgram.input).findDefinition block =
        some (.function (.internal (callTagInput.function.rename callerNames))) := by
  have member : (callTagInput.identifier,
      Clight.GlobDef.function (.internal (callTagInput.function.rename callerNames))) ∈
      renamedCallerInput.definitions := by
    have mapped := List.mem_map_of_mem
      (f := fun entry : Clight.Ident × Clight.GlobDef =>
        (callerNames entry.1, entry.2.rename callerNames))
      (callTagInput.function_mem callTagInput_lookup)
    rwa [show callerNames callTagInput.identifier = callTagInput.identifier by
      decide +kernel] at mapped
  have nodup : (renamedCallerInput.definitions.map Prod.fst).Nodup := by
    have nodup :=
      (callerValid.programCertificate Config.lp64Facts callerChecks).definitionNamesNodup
    simp only [renamedCallerInput, Clight.ProgramInput.rename, List.map_map, Function.comp_def]
    rw [show (fun entry : Clight.Ident × Clight.GlobDef => callerNames entry.1) =
      callerNames ∘ Prod.fst from rfl, ← List.map_map]
    exact nodup.map callerNames fun _ _ different same =>
      different (Clight.Ident.swapAll_injective callerCopies same)
  exact Global.ofProgram_linkInPlace_member twoBody_link.1 nodup member (by decide +kernel)

/-- **The certificate of `tagByte` is the contract of the caller's calls of `tagByte` in the
program of the two C files (compiler IR → C refinement)**: `callsRefine` in `twoBodyProgram`, which holds the
caller's body (`twoBody_callTag`), at its dispatcher. The certificate moves into the link
(`ModuleCertified.ofLinkInPlace`) since the link changes no definition of the callee's program
(`twoBody_unchanged`) and adds no composite type (`twoBody_compositeTypes`). -/
theorem twoBody_callsRefine :
    CallsRefine twoBodyProgram (dispatcher twoBodyProgram) dispatcherIds
      callerRecording.localDeclarations.toList tagByte.certified.input.functions
      (Source.Model.prims.importModule [tagByte.certified.declaration]).call :=
  callsRefine_importModule
    ((tagByte.certified.ready.toCalleeEntryReady.moduleCertified
      tagByte.certified.refines).ofLinkInPlace twoBody_link.1 twoBody_unchanged
        twoBody_compositeTypes)
    (List.forall_mem_singleton.2 rfl)
    (fun name _ _ _ _ primitive =>
      ite_eq_right fun same : name = tagByte.certified.input.declaration.name =>
        tagByte.certified.ready.toCalleeEntryReady.notExtern
          (same ▸ Source.Model.Prim.mem_primNames primitive))
    namesDisjoint.resultTypesAgree

end

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Certify.LinkCaller.callTag (witness hole, without node checks): let _x.2 :=
CertiLeanTest.Certify.LinkCallee.tagByte x.1; the search has no case for this node, and the
search with node checks leaves a hole at it or above it, so certify stops before the kernel
evaluation
-/
#guard_msgs (whitespace := lax) in
certilean callTag

/--
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
---
info: certilean: checked the C file with recompiled imports [CertiLeanTest.Certify.LinkCallee.tagByte]
-/
#guard_msgs (drop warning, all) in
certilean callTag with_imports

run_cmd do
  unless (← Lean.Elab.Command.liftCoreM <| CertiLean.Tactic.Decide.otherModuleCallees #[``callTag]).contains ``tagByte do
    throwError "the linked body escaped into the caller's module"

/-- info: #assert_axioms: checked 29, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms namesDisjoint signaturesAgree importModule_call callsRefine callerValid callerChecks
  identifier_eq tagDeclaration_lookup tagDeclaration_mem declaresFunction calleeLookup
  calleeDefinitionMap merge_resolves_tagIdentifier tagIdentifier_not_internal not_linkable
  declarationProgram_linkable declarationProgram_linkInPlace_resolves duplicateFirst_linkable
  duplicateFirst_definitionMap_merge callTagInput_name callTagInput_lookup
  callerNames_fixesLocals callerRenaming
  twoBody_linkable twoBody_unchanged twoBody_compositeTypes twoBody_link twoBody_callTag
  twoBody_callsRefine

end CertiLeanTest.Certify.LinkCaller
