/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinContractMembers
import CertiLean.Simulation.Concrete.Jump.ReadPrefixCall

/-!
# The contract route of bodies that read fields before join points and calls of members

`Closing.Input.CalleeEntryReady.joinContractMembersRefines_linked` asks every member claim to keep
the scalar areas of the heap related to the memory (`ScalarHeapReady`), since the field reads of
the body may follow a member call. A body that reads its fields first, before any call, needs that
relation only at its entry. `Closing.Input.CalleeEntryReady.joinContractReadPrefixRefines_linked`
runs such a body: a prefix of field reads, projections and unboxes (`StepPrefix` at `ReadOrData`)
before a rest with join points, object `cases`, calls of the contract map and calls of members whose
claims are at the counts and the tie alone. Its claim `HeaderContractReadPrefixCallRefines` is from
the counts, the tie and `ScalarHeapReady` to the counts and the tie
(`JoinedCallee.memberRefinesAt` with a prefix). Claim level (1) under the contract scope, for
every input, module, shape signature, call table, member claims, shape context, claim context,
list of links, selection, `let` check and body that the premises accept.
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

/-- **The contract claim of a body with a read prefix.** At every entry world and entry heap, the
Clight function `function` refines the impure body `code` of `declaration` from the parameter
shapes `shapes` and the parameter claims `claims`, in the model of the closed calls of the module
`P` over `headerContractRuntime`, from the counts at headroom `0`, the tie `MpzTied` of the ghost
`MpzGhost.withWord` of the entry world and heap and `ScalarHeapReady` to the counts and the tie
(`MemberCallRefinesWith`). -/
def HeaderContractReadPrefixCallRefines (program : CheckedProgram) (shapes : ShapeContext)
    (claims : ClaimContext) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    MemberCallRefinesWith
      (fun allocation state memory =>
        WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry) allocation state
            memory ∧
          ScalarHeapReady allocation state memory)
      (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      program (headerContractRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims P
      function declaration code

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

/--
**The contract claim of a body with field reads before join points, object `cases`, calls of
links and calls of members of its module (claim level 1 under the contract scope).** Let `inline`,
`links`, `linked`, `sliced`, `notExtern`, `unmapped`, `callsShaped` and `notPrimitive` be as in
`CalleeEntryReady.joinContractMembersRefines_linked`, and let every declaration of `P` with a name
that `table` maps to a function have a body whose function refines it from and to the counts at
headroom `0` and the tie at every entry world and entry heap, from the parameter shapes
`signature.locals` and parameter claims `memberClaims` of its name (`memberRefines`; the claim need
not keep `ScalarHeapReady`). Let the body have the facts `JoinShapedCallsBody shapes` at the `let`
check `letCheck` or `ScalarPrefix.readCheck` (`body`), and be `rest` after a prefix of scalar and
`size_t` field reads, projections and unboxes (`ReadOrData`) that keep `HeapInvariant shapes`
(`spine`), where `JoinBodyReady.checkWith` accepts `rest` at the heap-shape tests of `shapes` under
`signature` (`shapedBody`) and every `let` that `letCheck` accepts is a call `let` of `P` over the
contract map (`JoinCallStep`), a projection or unbox `let` (`JoinDataStep`) or a call `let` of a
member over `table` (`JoinMemberCall`, `letSound`). Then the Clight function of the input has the
claim `HeaderContractReadPrefixCallRefines` at `P` and every claim context `claims`:
`JoinedCallee.memberRefinesAt` at `CalleeEntryReady.joinShapedCallsCallee`, the prefix steps
`ScalarPrefix.premisedReadStep` and `JoinDataStep.premisedStep` under the entry premises `[good,
ScalarHeapReady]` (`extra := [ScalarHeapReady]`, given at the entry by
`ScalarHeapReady.of_bindParams`), the laws `MpzGhost.Framed.joinLaws` of `MpzGhost.withWord_framed`
at headroom `0`, the object-tag layer
`headerContractObjectTagLayer` and the closed calls of
`CalleeEntryReady.closedCallsRefineAt_contractCellModule` over
`CalleeEntryReady.countedPrimitivesRefineAt`. The declaration of `input` need not be one of `P`.
For every such input, module, shape signature, call table, member claims, shape context, claim
context, list of links, selection, `let` check, prefix and body.
-/
theorem CalleeEntryReady.joinContractReadPrefixRefines_linked (ready : input.CalleeEntryReady)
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
          ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
            MemberCallRefinesWith
              (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
              (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
              input.program (headerContractRuntime input.program entry entryHeap)
              Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
              (signature.locals name) (memberClaims name) P function d body)
    {letCheck : LetDecl .impure → Bool}
    (body :
      input.JoinShapedCallsBody shapes fun declaration =>
        letCheck declaration || ScalarPrefix.readCheck declaration)
    {rest : Code .impure}
    (spine :
      StepPrefix (HeapInvariant shapes)
        { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
          call := (Source.Model.prims.closeCalls P).call }
        (ReadOrData input.program) input.code rest)
    (shapedBody :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
          letCheck [] rest =
        true)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep input.program (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
          input.directContext input.function
          (input.contractCellFunctions links selection false intIds (fun _ => none) []) P
          declaration ∨
        JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
            declaration ∨
          JoinMemberCall input.program input.directContext input.function P table signature
            shapes memberClaims declaration)
    (claims : ClaimContext) :
    HeaderContractReadPrefixCallRefines input.program shapes claims P input.function
      input.declaration input.code := by
  intro entry entryHeap
  have : SameInput input.program input.program := ⟨rfl⟩
  let callee := ready.joinShapedCallsCallee body
    (fun _ checked => ((Bool.or_eq_true _ _).mp checked).elim
      (fun accepted => (letSound _ accepted).elim (fun call => .inl call.fap) fun other =>
        other.elim (fun data => .inr (data.shape.imp_right Or.inl)) fun member =>
          .inl member.fap)
      fun read => .inr (.inr (.inr (ScalarPrefix.readCheck_value read))))
    input.program (headerContractRuntime input.program entry entryHeap)
  let functionNames := callee.functionNames
  let member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement :=
    callee.sectionMember input.declaration_mem rfl
  have framed := MpzGhost.withWord_framed entry entryHeap
  have certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate input.program :=
    input.program_eq_headerProgram inline ▸
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
        input.programCertificate [] (input.inlineHeader_build_eq inline)
  have composites_eq :
      input.program.composites = GeneratedMain.Clight1Execution.Layout.composites :=
    (congrArg CheckedProgram.composites (input.program_eq_headerProgram inline)).trans rfl
  have getters : GetterMembers input.program :=
    input.program_eq_headerProgram inline ▸
      GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline)
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility callee.directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl
  have laws := framed.joinLaws Program.GeneratedMainInlineHeader.identifiers.projection entry 0
  have both : ∀ premise ∈ [WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry),
      ScalarHeapReady], KeepsLetAssign premise := by
    intro premise member
    rcases List.mem_cons.mp member with rfl | member
    · exact laws.letAssign
    · rcases List.mem_singleton.mp member with rfl
      exact ScalarHeapReady.keepsLetAssign
  exact callee.memberRefinesAt (certified := input.programCertificate)
    (functionDeclaration := input.declaration)
    ⟨rfl, rfl, functionNames⟩ (Classical.choice input.headerCertificates.1)
    (Classical.choice input.headerCertificates.2)
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member
      (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid)
    compatibility ⟨rfl⟩ (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (input.headerContractObjectTagLayer inline entry entryHeap) certificate composites_eq getters
    functionNames rfl laws rfl callsShaped notPrimitive
    (fun name function mapped d inModule named =>
      (memberRefines name function mapped d inModule named).imp fun _ claim =>
        ⟨claim.1, claim.2 entry entryHeap⟩)
    (fun declaration checked => (letSound declaration checked).imp_right (Or.imp_right Or.inr))
    (ready.closedCallsRefineAt_contractCellModule notExtern unmapped
      (ready.countedPrimitivesRefineAt links linked
        (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
        sliced (intIds := intIds) framed)
      _ fun _ _ _ _ _ call => call)
    shapedBody claims (extra := [ScalarHeapReady])
    (fun accepted => accepted.elim
      (fun read => ScalarPrefix.premisedReadStep certificate composites_eq getters functionNames
        compatibility rfl (List.mem_cons_of_mem _ (List.mem_singleton_self _)) both read)
      fun data => JoinDataStep.premisedStep functionNames compatibility
        ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
        (List.cons_ne_nil _ _) both data)
    spine (fun _ _ _ held => held.1)
    fun premise member _ _ _ bound _ _ _ _ _ relation holds extension preservation => by
      rcases List.mem_singleton.mp member with rfl
      exact holds.2.of_bindParams relation bound extension preservation

/- A concrete instance of the module premises: the empty module, whose closed calls are the
modeled externs, with the empty call table and no member claims, at the shape signature that gives
every name the shape context `shapes`, and the empty prefix, so that `rest` is the body. The body
then calls only the contract map and moves data after its field reads. -/
example (ready : input.CalleeEntryReady) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {letCheck : LetDecl .impure → Bool}
    (body :
      input.JoinShapedCallsBody shapes fun declaration =>
        letCheck declaration || ScalarPrefix.readCheck declaration)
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
            declaration)
    (claims : ClaimContext) :
    HeaderContractReadPrefixCallRefines input.program shapes claims [] input.function
      input.declaration input.code :=
  ready.joinContractReadPrefixRefines_linked inline links linked sliced (intIds := intIds)
    (fun _ member => absurd member List.not_mem_nil)
    (fun _ member => absurd member List.not_mem_nil)
    (closedCall_callsShaped (prims_withPartialApply_literalRefinement _)
      (prims_withPartialApply_boxingRefinement _) (CallsShaped.prim fun _ _ => rfl)
      fun _ member => absurd member List.not_mem_nil)
    (table := fun _ => none) (memberClaims := fun _ _ => []) (fun _ _ found => nomatch found)
    (fun _ _ found => nomatch found) body .done shapedBody
    (fun declaration checked => (letSound declaration checked).imp_right Or.inl)
    claims

/- The premise `spine` from its Boolean check: at a profile with the projection identifiers of
the generated-main inline header, every body is `StepPrefix.split (ReadOrData.check profile
shapes)` of itself after a prefix `StepPrefix` at `ReadOrData` that keeps `HeapInvariant shapes`
at the primitive set of `joinContractReadPrefixRefines_linked` (`StepPrefix.of_split` at
`ReadOrData.check_sound`). -/
example {runtime : Runtime.Interface} {runtimeHeader : Program.HeaderBoundary}
    {primitives : Runtime.Primitives} {P : List (Decl .impure)}
    (profile :
      BodyProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
        runtimeHeader primitives) :
    StepPrefix (HeapInvariant shapes)
      { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
        call := (Source.Model.prims.closeCalls P).call }
      (ReadOrData input.program) input.code
      (StepPrefix.split (ReadOrData.check profile shapes) input.code) :=
  StepPrefix.of_split
    (fun _ checked => ReadOrData.check_sound (fun _ _ _ _ evaluation => evaluation)
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩ checked)
    input.code

end Input

end Closing

end CertiLean.EndToEnd
