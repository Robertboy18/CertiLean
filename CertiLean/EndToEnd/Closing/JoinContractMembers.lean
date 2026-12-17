/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinContractReads
import CertiLean.Runtime.Contract.Module

/-!
# The contract route of bodies with join points that call members of their module

`Closing.Input.CalleeEntryReady.joinContractMembersRefines_linked` extends the contract route of
join bodies with field reads (`Closing.Input.CalleeEntryReady.joinContractReadsStepsRefines_linked`)
to a module `P`: a body may also call a member of `P` whose own contract claim is given at the
same entry premise (`HeaderContractMemberCallRefines`), and its claim is again of that form, so the
members of a module compose:

* `HeaderContractMemberCallRefines`: at every entry world and entry heap, the Clight function
  refines the body from and to the counts at headroom `0`, the tie `MpzTied` of
  `MpzGhost.withWord` and `ScalarHeapReady` (`MemberCallRefinesWith`), over
  `headerContractRuntime`, in the model of the closed calls of `P`;
* `Closing.Input.CalleeEntryReady.closedCallsRefineAt_contractCellModule`: the closed calls of `P`
  refine at the function map of the contract route when that map maps no declaration of `P` and
  no declaration of `P` is an extern of the source model;
* `Closing.Input.CalleeEntryReady.joinContractMembersRefines_linked`: the claim, by
  `JoinedCallee.memberRefinesAt` at the laws `MpzGhost.Framed.scalarJoinLaws`.

Claim level (1) under the contract scope, for every input, module, shape context, list of links,
selection, call table, member claims and body that the premises accept.
-/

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

/-- **The contract claim of a member of a module.** At every entry world and entry heap, the
Clight function `function` refines the impure body `code` of `declaration` from the parameter
shapes `shapes` and the parameter claims `claims`, in the model of the closed calls of the module
`P` over `headerContractRuntime`, from and to the counts at headroom `0`, the tie `MpzTied` of the
ghost `MpzGhost.withWord` of the entry world and heap, and `ScalarHeapReady`
(`MemberCallRefinesWith`, the form of the member claims of `JoinMemberCall`). -/
def HeaderContractMemberCallRefines (program : CheckedProgram) (shapes : ShapeContext)
    (claims : ClaimContext) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    MemberCallRefinesWith
      (WithCounts 0 fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
          ScalarHeapReady allocation state memory)
      (WithCounts 0 fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
          ScalarHeapReady allocation state memory)
      program (headerContractRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims P
      function declaration code

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

/-- **The closed calls of a module refine at the function map of the contract route.** For an
input with `CalleeEntryReady` (`ready`), a module `P` none of whose declarations is an extern of
the source model (`notExtern`) and none of whose names the map
`input.contractCellFunctions links selection false intIds (fun _ => none) []` maps (`unmapped`),
the calls of every call relation `R` in the closed calls of `P` (`closed`) refine at that map under
every predicate `good` under which the primitive calls refine at
`input.contractFunctionsTied links selection false intIds` (`primitives`): a call of a declaration
of `P` is at a name that the map does not map, and a primitive call is at a modeled extern
(`Source.Model.Prim.mem_primNames`), so its refinement at `[input.declaration]` holds at `P`
(`CallsRefineAt.of_unnamed`). For every such input, module, predicate and call relation. -/
theorem CalleeEntryReady.closedCallsRefineAt_contractCellModule (ready : input.CalleeEntryReady)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {links : List (Name × Clight.Function)} {selection : ContractSelection}
    {intIds : NatToIntClight.Identifiers} {P : List (Decl .impure)}
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (unmapped : ∀ d ∈ P,
      input.contractCellFunctions links selection false intIds (fun _ => none) [] d.name = none)
    (primitives :
      CallsRefineAt good input.program runtime projectionIds [input.declaration]
        (input.contractFunctionsTied links selection false intIds) Source.Model.prims.call)
    (R : Source.CallRel
      (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
          P Source.Model.prims.call Source.Model.enter Source.Model.leave name arguments state
          finalState result) :
    CallsRefineAt good input.program runtime projectionIds P
      (input.contractCellFunctions links selection false intIds (fun _ => none) []) R := by
  intro name arguments state finalState result call function mapped
  rcases Source.closedCall_cases (closed _ _ _ _ _ call.2) with
    primitive | ⟨d, member, named, -⟩
  · have moved :
        CallsRefineAt good input.program runtime projectionIds P
          (input.contractCellFunctions links selection false intIds (fun _ => none) [])
          Source.Model.prims.call :=
      CallsRefineAt.of_unnamed
        (fun _ _ _ _ _ call => by
          have primName := Source.Model.Prim.mem_primNames call
          refine ⟨fun d member named => ?_, fun d member named => ?_⟩
          · rw [List.mem_singleton] at member
            subst member
            exact ready.notExtern (by rw [named]; exact primName)
          · exact notExtern d member (by rw [named]; exact primName))
        (fun _ _ _ _ _ _ _ mapped => by
          unfold contractCellFunctions at mapped
          split at mapped
          · cases mapped
          · simpa only [Option.or_none] using mapped)
        primitives
    exact moved name arguments state finalState result ⟨call.1, primitive⟩ function mapped
  · rw [← named, unmapped d member] at mapped
    cases mapped

/- A concrete instance: the module of the declaration of `input` alone, which the map does not map
(`contractCellFunctions_declaration`) and which is no extern (`CalleeEntryReady.notExtern`). -/
example (ready : input.CalleeEntryReady)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {links : List (Name × Clight.Function)} {selection : ContractSelection}
    {intIds : NatToIntClight.Identifiers}
    (primitives :
      CallsRefineAt good input.program runtime projectionIds [input.declaration]
        (input.contractFunctionsTied links selection false intIds) Source.Model.prims.call) :
    CallsRefineAt good input.program runtime projectionIds [input.declaration]
      (input.contractCellFunctions links selection false intIds (fun _ => none) [])
      (Source.Model.prims.closeCalls [input.declaration]).call :=
  ready.closedCallsRefineAt_contractCellModule
    (fun _ member => by rw [List.mem_singleton.mp member]; exact ready.notExtern)
    (fun _ member => by rw [List.mem_singleton.mp member]; exact contractCellFunctions_declaration)
    primitives _ fun _ _ _ _ _ call => call

/--
**The contract claim of a body with join points, object `cases`, calls of links, field reads and
calls of members of its module (claim level 1 under the contract scope).** For an input evaluated
with the inline-closure header (`inline`) with the entry facts `CalleeEntryReady`, the links,
selection and slices of `CalleeEntryReady.joinContractReadsStepsRefines_linked`, and a module `P`
none of whose declarations is an extern of the source model (`notExtern`) or a name of the
contract map `input.contractCellFunctions links selection false intIds (fun _ => none) []`
(`unmapped`), let the closed calls of `P` be shaped under a shape signature `signature`
(`callsShaped`), let no primitive call answer a name of a call table `table` (`notPrimitive`), and
let every declaration of `P` with a name that `table` maps to a function have a body with the
contract claim `HeaderContractMemberCallRefines` of that function from the parameter shapes
`signature.locals` and parameter claims `memberClaims` of its name (`memberRefines`). Let the body
have the facts `JoinShapedCallsBody shapes` at a `let` check `letCheck` (`body`) and pass
`JoinBodyReady.checkWith` at the heap-shape tests of `shapes` under `signature` (`shapedBody`), and
let every `let` that `letCheck` accepts be a call `let` of `P` over the contract map
(`JoinCallStep`), a projection or unbox `let` (`JoinDataStep`), a field read of
`ScalarPrefix.readCheck` or a call `let` of a member over `table` (`JoinMemberCall`, `letSound`).
Then the Clight function of the input has the contract claim `HeaderContractMemberCallRefines` at
`P` and every claim context `claims`, so it is itself a member claim:
`JoinedCallee.memberRefinesAt` at `CalleeEntryReady.joinShapedCallsCallee`, the laws
`MpzGhost.Framed.scalarJoinLaws` of `MpzGhost.withWord_framed` at headroom `0`, the object-tag
layer `headerContractObjectTagLayer` and the closed calls of
`CalleeEntryReady.closedCallsRefineAt_contractCellModule` over
`CalleeEntryReady.countedPrimitivesRefineAt_of`. The declaration of `input` need not be one of `P`.
For every such input, module, shape signature, call table, member claims, shape context, claim
context, list of links, selection, `let` check and body.
-/
theorem CalleeEntryReady.joinContractMembersRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {P : List (Decl .impure)} (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (unmapped : ∀ d ∈ P,
      input.contractCellFunctions links selection false intIds (fun _ => none) [] d.name = none)
    {signature : ShapeSignature}
    (callsShaped :
      CallsShaped P signature
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
          Source.Model.leave))
    {table : Name → Option Clight.Function} {memberClaims : Name → ClaimContext}
    (notPrimitive :
      ∀ name function, table name = some function →
        ∀ values state finalState result,
          ¬ Source.Model.prims.call name values state finalState result)
    (memberRefines :
      ∀ name function, table name = some function → ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body ∧
          HeaderContractMemberCallRefines input.program (signature.locals name)
            (memberClaims name) P function d body)
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (shapedBody :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
          letCheck [] input.code =
        true)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep input.program (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
          input.directContext input.function
          (input.contractCellFunctions links selection false intIds (fun _ => none) []) P
          declaration ∨
        JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
            declaration ∨
          ScalarPrefix.readCheck declaration = true ∨
            JoinMemberCall input.program input.directContext input.function P table signature
              shapes memberClaims declaration)
    (claims : ClaimContext) :
    HeaderContractMemberCallRefines input.program shapes claims P input.function
      input.declaration input.code := by
  intro entry entryHeap
  have : SameInput input.program input.program := ⟨rfl⟩
  let callee := ready.joinShapedCallsCallee body
    (fun _ checked => (letSound _ checked).elim (fun call => .inl call.fap) fun rest =>
      rest.elim (fun data => .inr (data.shape.imp_right Or.inl)) fun rest => rest.elim
        (fun read => .inr (.inr (.inr (ScalarPrefix.readCheck_value read))))
        fun member => .inl member.fap)
    input.program (headerContractRuntime input.program entry entryHeap)
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel input.program (headerContractRuntime input.program entry entryHeap))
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
  have framed := MpzGhost.withWord_framed entry entryHeap
  exact callee.memberRefinesAt (certified := input.programCertificate)
    (functionDeclaration := input.declaration)
    ⟨rfl, rfl, functionNames⟩ (Classical.choice input.headerCertificates.1)
    (Classical.choice input.headerCertificates.2)
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member
      (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid)
    (programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl)
    ⟨rfl⟩ (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (input.headerContractObjectTagLayer inline entry entryHeap)
    (input.program_eq_headerProgram inline ▸
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
        input.programCertificate [] (input.inlineHeader_build_eq inline))
    ((congrArg CheckedProgram.composites (input.program_eq_headerProgram inline)).trans rfl)
    (input.program_eq_headerProgram inline ▸
      GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline))
    functionNames rfl
    (framed.scalarJoinLaws Program.GeneratedMainInlineHeader.identifiers.projection entry 0)
    (fun _ _ _ held => held.2.2) rfl callsShaped notPrimitive
    (fun name function mapped d member named =>
      (memberRefines name function mapped d member named).imp fun _ claim =>
        ⟨claim.1, claim.2 entry entryHeap⟩)
    letSound
    (ready.closedCallsRefineAt_contractCellModule notExtern unmapped
      (ready.countedPrimitivesRefineAt_of links linked
        (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
        sliced (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
        (intIds := intIds) (ghost := MpzGhost.withWord entry entryHeap)
        (good := fun allocation state memory =>
          MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
            ScalarHeapReady allocation state memory)
        (fun _ _ _ _ _ relation both preserved =>
          (MpzTied.of_preservesExistingBlocks framed relation both.1
            (BlockAllocation.Extends.refl _) preserved).2)
        (fun _ _ _ _ _ _ both relation extension preserved =>
          ⟨(framed.keeps _ entry).preserve both.1 relation extension preserved,
            ScalarHeapReady.keepsPreserveTarget relation extension preserved both.2⟩))
      _ fun _ _ _ _ _ call => call)
    shapedBody claims

/- A concrete instance of the module premises: the empty module, whose closed calls are the
modeled externs (`closedCall_callsShaped` at `CallsShaped.prim`, with no result shape), with the
empty call table and no member claims, at the shape signature that gives every name the shape
context `shapes`. The body then calls only the contract map, reads fields and moves data. -/
example (ready : input.CalleeEntryReady) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (shapedBody :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith [] ⟨fun _ => shapes, fun _ => none⟩ shapes true declaration.fvarId
              declaration.value)
          (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
          letCheck [] input.code =
        true)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep input.program (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls []))
          input.directContext input.function
          (input.contractCellFunctions links selection false intIds (fun _ => none) []) []
          declaration ∨
        JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
            declaration ∨
          ScalarPrefix.readCheck declaration = true)
    (claims : ClaimContext) :
    HeaderContractMemberCallRefines input.program shapes claims [] input.function
      input.declaration input.code :=
  ready.joinContractMembersRefines_linked inline links linked sliced (intIds := intIds)
    (fun _ member => absurd member List.not_mem_nil)
    (fun _ member => absurd member List.not_mem_nil)
    (closedCall_callsShaped (prims_withPartialApply_literalRefinement _)
      (prims_withPartialApply_boxingRefinement _) (CallsShaped.prim fun _ _ => rfl)
      fun _ member => absurd member List.not_mem_nil)
    (table := fun _ => none) (memberClaims := fun _ _ => []) (fun _ _ found => nomatch found)
    (fun _ _ found => nomatch found) body shapedBody
    (fun declaration checked => (letSound declaration checked).imp id fun rest =>
      rest.imp id Or.inl)
    claims

end Input

end Closing

end CertiLean.EndToEnd
