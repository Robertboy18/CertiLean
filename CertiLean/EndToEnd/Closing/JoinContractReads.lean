/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinContract
import CertiLean.EndToEnd.Closing.JoinShapedReads
import CertiLean.Simulation.Concrete.Jump.MemberLet

/-!
# The contract route of bodies with join points, object `cases`, calls and field reads

`Closing.Input.CalleeEntryReady.joinContractReadsDataRefines_linked` extends the contract route of
join bodies (`Closing.Input.CalleeEntryReady.joinContractDataRefines_linked`) by the scalar and
`usize` field reads of `ScalarPrefix.readCheck` (`sproj`, `uproj`): a body that compares fields of
its structure parameters by the comparisons of the contract registry and also reads their scalar
fields. A field read needs the scalar areas of the constructor objects of the source heap in the
target memory, so the entry premise is the counts and the tie of the contract route together with
`ScalarHeapReady` (`HeaderContractScalarShapedCallRefines`):

* `JoinLaws.withCountsAnd`: the laws of the join route at the counts and a premise, joined with a
  second premise that has them;
* `Closing.Input.CalleeEntryReady.joinCallsReadsRefinesOver`: `JoinedCallee.shapedRefinesAt` with
  those reads as its third kind of `let`, at every runtime family with an object-tag layer and
  every function map whose closed calls refine;
* `Closing.Input.CalleeEntryReady.joinContractReadsStepsRefines_linked` and
  `Closing.Input.CalleeEntryReady.joinContractReadsDataRefines_linked`: it over the contracts, the
  second at the `let` check `joinStepCheck` of `BodyProfile.headerContractOver` or
  `ScalarPrefix.readCheck`, which the kernel evaluates.

Claim level (1) under the contract scope, for every input, shape context, list of links, selection,
call table and body that the premises accept.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- **The laws of the join route at the counts, a premise and a second premise.** When
`WithCounts headroom good` has the laws of the join route (`laws`) and so has `extra`
(`extraLaws`), so has `WithCounts headroom` of both premises at once: each law of the first gives
the counts and `good`, the same law of the second `extra`. -/
theorem JoinLaws.withCountsAnd {projectionIds : ProjectionHeaderClight.Identifiers}
    {headroom : Nat} {good extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (laws : JoinLaws projectionIds (WithCounts headroom good))
    (extraLaws : JoinLaws projectionIds extra) :
    JoinLaws projectionIds (WithCounts headroom fun allocation state memory =>
      good allocation state memory ∧ extra allocation state memory) where
  target := fun relation extension preservation held =>
    have kept := laws.target relation extension preservation ⟨held.1, held.2.1⟩
    ⟨kept.1, kept.2, extraLaws.target relation extension preservation held.2.2⟩
  jump := fun relation heap_eq extension agrees held =>
    have kept := laws.jump relation heap_eq extension agrees ⟨held.1, held.2.1⟩
    ⟨kept.1, kept.2, extraLaws.jump relation heap_eq extension agrees held.2.2⟩
  letAssign := fun relation laterRelation heap_eq extension preservation lookup assignment held =>
    have kept := laws.letAssign relation laterRelation heap_eq extension preservation lookup
      assignment ⟨held.1, held.2.1⟩
    ⟨kept.1, kept.2, extraLaws.letAssign relation laterRelation heap_eq extension preservation
      lookup assignment held.2.2⟩
  heap := fun held same =>
    have kept := laws.heap ⟨held.1, held.2.1⟩ same
    ⟨kept.1, kept.2, extraLaws.heap held.2.2 same⟩
  store := fun outcome held =>
    have kept := laws.store outcome ⟨held.1, held.2.1⟩
    ⟨kept.1, kept.2, extraLaws.store outcome held.2.2⟩
  release := fun relation released held =>
    have kept := laws.release relation released ⟨held.1, held.2.1⟩
    ⟨kept.1, kept.2, extraLaws.release relation released held.2.2⟩

/-- The tie of a framed ghost with the counts and `ScalarHeapReady` has the laws of the join
route, at every projection identifiers, entry world and headroom: `JoinLaws.withCountsAnd` at
`MpzGhost.Framed.joinLaws` and `ScalarHeapReady.joinLaws`. -/
theorem MpzGhost.Framed.scalarJoinLaws {ghost : MpzGhost} (framed : ghost.Framed)
    (projectionIds : ProjectionHeaderClight.Identifiers) (entry : BlockAllocation)
    (headroom : Nat) :
    JoinLaws projectionIds (WithCounts headroom fun allocation state memory =>
      MpzTied ghost entry allocation state memory ∧ ScalarHeapReady allocation state memory) :=
  (framed.joinLaws projectionIds entry headroom).withCountsAnd ScalarHeapReady.joinLaws

/- A concrete instance: the ghost of the word-sized results at an entry world and heap
(`MpzGhost.withWord_framed`), at headroom `0`. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    JoinLaws projectionIds (WithCounts 0 fun allocation state memory =>
      MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
        ScalarHeapReady allocation state memory) :=
  (MpzGhost.withWord_framed entry entryHeap).scalarJoinLaws projectionIds entry 0

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- **The contract claim of a join body with field reads.** At every entry world and entry heap,
the Clight function `function` refines the impure body `code` of `declaration`
(`ShapedCallRefinesAt`) over `headerContractRuntime`, under the counts at headroom `0`, the tie
`MpzTied` of the ghost `MpzGhost.withWord` of the entry world and heap, and `ScalarHeapReady` (the
target memory relates the scalar and `size_t` areas of the constructor objects of the source
heap): `HeaderContractShapedCallRefines` with `ScalarHeapReady` in its entry premise. -/
def HeaderContractScalarShapedCallRefines (program : CheckedProgram) (shapes : ShapeContext)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ShapedCallRefinesAt (WithCounts 0 fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
          ScalarHeapReady allocation state memory) program
      (headerContractRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes function
      declaration code

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

/--
**A body with join points, object `cases`, calls and field reads refines under the counts, the
tie and `ScalarHeapReady` of every entry world and entry heap, at every runtime family (claim
level 1).** For an input evaluated with the inline-closure header (`inline`) with the entry facts
`CalleeEntryReady`, a runtime `runtime entry entryHeap` with an object-tag layer (`layer`) at
every entry world and entry heap, and a function map `functions` over which the closed calls of
the declaration refine under that entry premise (`refined`), let the body have the facts
`JoinShapedCallsBody shapes` at a `let` check `letCheck` (`body`), every `let` of which is a call
`let` of the declaration's module over `functions` (`JoinCallStep`), a projection or unbox `let`
(`JoinDataStep`) or a scalar or `usize` field read of `ScalarPrefix.readCheck` (`letSound`). Then
at every entry world and entry heap the Clight function of the input refines its body
(`ShapedCallRefinesAt`): `JoinedCallee.shapedRefinesAt` at
`CalleeEntryReady.joinShapedCallsCallee`, the laws `MpzGhost.Framed.scalarJoinLaws` of the tie of
`MpzGhost.withWord_framed` at headroom `0` and the field reads as the third kind of `let`
(`ScalarPrefix.premisedReadStepOf`, at the generated-main definitions, composite environment and
scalar getters of the program of the inline-closure header). For every such input, runtime
family, function map, `let` check and body.
-/
theorem CalleeEntryReady.joinCallsReadsRefinesOver (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true)
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    (layer : ∀ entry entryHeap, ObjectTagLayer input.program (runtime entry entryHeap))
    {functions : Name → Option Clight.Function}
    (refined : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CallsRefineAt (WithCounts 0 fun allocation state memory =>
          MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
            ScalarHeapReady allocation state memory)
        input.program (runtime entry entryHeap)
        Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration] functions
        (Source.Model.prims.closeCalls [input.declaration]).call)
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep input.program
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function functions [input.declaration] declaration ∨
        JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
            declaration ∨
          ScalarPrefix.readCheck declaration = true)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    ShapedCallRefinesAt (WithCounts 0 fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
          ScalarHeapReady allocation state memory)
      input.program (runtime entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
  have : SameInput input.program input.program := ⟨rfl⟩
  let callee := ready.joinShapedCallsCallee body
    (fun _ checked => (letSound _ checked).imp JoinCallStep.fap fun rest =>
      rest.elim (fun data => data.shape.imp_right Or.inl) fun read =>
        .inr (.inr (ScalarPrefix.readCheck_value read)))
    input.program (runtime entry entryHeap)
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel input.program (runtime entry entryHeap))
        (clightContext := LP64ClightContext.context) callee.directContext
        callee.lowered.function := {
    code := callee.code
    lowered := callee.lowered
    continuation := .stop
    placement := callee.placement
    function_eq := rfl
    baseContext := callee.baseContext
    declaration := callee.declaration
    info := callee.info
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    requireFunction := callee.functionInfo
    active := callee.active
    value_eq := callee.value
    emission := callee.functionEmission }
  let member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement :=
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
  have compatibility := programNatLiteralTargetCompatibilityAtDeclaration
    (declaration := input.declaration) input.programCertificate rfl rfl
  have laws := (MpzGhost.withWord_framed entry entryHeap).scalarJoinLaws
    Program.GeneratedMainInlineHeader.identifiers.projection entry 0
  intro arguments state entryState bodyState result typed shaped bound execution
  refine ClightCallRunAt.of_heapBelowNext fun below => ?_
  exact callee.shapedRefinesAt (primitives := Source.Model.prims)
    (certified := input.programCertificate)
    (functionDeclaration := input.declaration) (signature := ⟨fun _ => shapes, fun _ => none⟩)
    ⟨rfl, rfl, functionNames⟩ (Classical.choice input.headerCertificates.1)
    (Classical.choice input.headerCertificates.2)
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member
      (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid)
    compatibility ⟨rfl⟩ (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (layer entry entryHeap) functionNames laws
    (other := fun declaration => ScalarPrefix.readCheck declaration = true)
    (fun read => ScalarPrefix.premisedReadStepOf
      (input.program_eq_headerProgram inline ▸
        GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
          input.programCertificate [] (input.inlineHeader_build_eq inline))
      ((congrArg CheckedProgram.composites (input.program_eq_headerProgram inline)).trans rfl)
      (input.program_eq_headerProgram inline ▸
        GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline))
      functionNames compatibility rfl laws.letAssign (fun _ _ _ held => held.2.2) read)
    letSound (refined entry entryHeap)
    (CallsShaped.prim fun _ _ => rfl) body.selfFree body.shapedBody arguments state entryState
    bodyState result typed shaped below bound execution

/--
**The contract claim of a body with join points, object `cases`, calls and field reads (claim
level 1 under the contract scope).** As `CalleeEntryReady.joinContractStepsRefines_linked`, for
a body whose `let`s may also be scalar or `usize` field reads of `ScalarPrefix.readCheck`
(`letSound`): the Clight function of the input refines its body with the calls of the declaration
closed under the contracts, from every caller memory that also has `ScalarHeapReady`
(`HeaderContractScalarShapedCallRefines`): `CalleeEntryReady.joinCallsReadsRefinesOver` over
`headerContractRuntime`, the object-tag layer `headerContractObjectTagLayer` and the closed calls
of `closedCallsRefineAt_contractCellFunctions` over `CalleeEntryReady.countedPrimitivesRefineAt_of`
at the tie and `ScalarHeapReady` (a contract call keeps every existing block,
`ScalarHeapReady.keepsPreserveTarget`). For every such input, shape context, list of links,
selection, `let` check and body.
-/
theorem CalleeEntryReady.joinContractReadsStepsRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep input.program
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function
          (input.contractCellFunctions links selection false intIds (fun _ => none) [])
          [input.declaration] declaration ∨
        JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
            declaration ∨
          ScalarPrefix.readCheck declaration = true) :
    HeaderContractScalarShapedCallRefines input.program shapes input.function input.declaration
      input.code :=
  ready.joinCallsReadsRefinesOver inline (input.headerContractObjectTagLayer inline)
    (fun entry entryHeap =>
      closedCallsRefineAt_contractCellFunctions
        (ready.countedPrimitivesRefineAt_of links linked
          (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
            Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
          sliced (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
          (intIds := intIds) (ghost := MpzGhost.withWord entry entryHeap)
          (good := fun allocation state memory =>
            MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
              ScalarHeapReady allocation state memory)
          (fun _ _ _ _ _ relation both preserved =>
            (MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed entry entryHeap)
              relation both.1 (BlockAllocation.Extends.refl _) preserved).2)
          (fun _ _ _ _ _ _ both relation extension preserved =>
            ⟨((MpzGhost.withWord_framed entry entryHeap).keeps _ entry).preserve both.1 relation
                extension preserved,
              ScalarHeapReady.keepsPreserveTarget relation extension preserved both.2⟩))
        _ fun _ _ _ _ _ call => call)
    body letSound

/-- The contract claim of a body with join points, object `cases`, calls and field reads at the
`let` check of the tactic: `CalleeEntryReady.joinContractReadsStepsRefines_linked` at the `let`
check that takes a `let` of `joinStepCheck` at the contract profile
`BodyProfile.headerContractOver` and a call table `table` over the function map of the contracts
(`joinStepCheck_sound`) or a field read of `ScalarPrefix.readCheck`. For every such input, shape
context, list of links, selection, call table and body. -/
theorem CalleeEntryReady.joinContractReadsDataRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    (table : BodyModule input.program
      (input.contractCellFunctions links selection false intIds (fun _ => none) []))
    (body : input.JoinShapedCallsBody shapes fun declaration =>
      joinStepCheck
          (BodyProfile.headerContractOver input inline (GlobalInfo.ofDecls [input.declaration])
            (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
              Program.GeneratedMainInlineHeader.identifiers.projection))
          table [input.declaration] input.directContext input.function declaration ||
        ScalarPrefix.readCheck declaration) :
    HeaderContractScalarShapedCallRefines input.program shapes input.function input.declaration
      input.code :=
  ready.joinContractReadsStepsRefines_linked inline links linked sliced body fun _ checked =>
    ((Bool.or_eq_true _ _).mp checked).elim
      (fun step => (joinStepCheck_sound step).imp id Or.inl) fun read => .inr (.inr read)

end Input

end Closing

end CertiLean.EndToEnd
