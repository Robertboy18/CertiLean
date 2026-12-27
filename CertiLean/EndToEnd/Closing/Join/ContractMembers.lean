/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Module
public import CertiLean.EndToEnd.Closing.Join.ContractReads
public import CertiLean.Simulation.Concrete.Body.MemberKnot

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
* `Closing.Input.CalleeEntryReady.joinContractMembersRuns_linked`: the body runs between those
  premises under every call relation in the closed calls of `P` whose member calls run, by
  `JoinedCallee.memberRunsAt` at the laws `MpzGhost.Framed.scalarJoinLaws`;
* `Closing.Input.CalleeEntryReady.joinContractMembersRefines_linked`: the claim, its corollary at
  the closed calls;
* `HeaderContractMemberCallRefines.ofKnot`: the claims of all the members of `P` at once from those
  runs of each member, by the call knot (`MemberCallsRunWith.closedCall`), so members may call
  themselves and each other.

Compiler IR → C refinement under the contract scope, for every input, module, shape context, list of links,
selection, call table, member claims and body that the premises accept.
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

/--
**The contract claims of the members of a module from the call knot (compiler IR → C refinement under the
contract scope).** Let the declarations of `P` have distinct names (`distinct`), let no primitive
call answer a name that the call table `table` maps (`notPrimitive`), let every declaration of `P`
whose name `table` maps have a body (`coded`), and let, at every entry world and entry heap, each
mapped body run its function from and to the counts at headroom `0`, the tie `MpzTied` of
`MpzGhost.withWord` and `ScalarHeapReady` under every call relation `R` in the closed calls of `P`
whose member calls run between the same premises (`bodies`, the conclusion of
`CalleeEntryReady.joinContractMembersRuns_linked` at the input of each member). Then every
declaration of `P` whose name `table` maps to `function` has a body with the contract claim
`HeaderContractMemberCallRefines` of `function` from the parameter shapes `signature.locals` and
the parameter claims `memberClaims` of its name: the premise `memberRefines` of
`CalleeEntryReady.joinContractMembersRefines_linked`, now for members that call themselves and
each other (`MemberCallRefinesWith.ofKnot` at each entry world and entry heap). For every
program, module, call table, shape signature and member claims.
-/
theorem HeaderContractMemberCallRefines.ofKnot {program : CheckedProgram}
    {P : List (Decl .impure)} {table : Name → Option Clight.Function}
    {signature : ShapeSignature} {memberClaims : Name → ClaimContext}
    (distinct : ∀ d ∈ P, ∀ d' ∈ P, d.name = d'.name → d = d')
    (notPrimitive :
      ∀ name function, table name = some function →
        ∀ values state finalState result,
          ¬ Source.Model.prims.call name values state finalState result)
    (coded :
      ∀ name function, table name = some function → ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body)
    (bodies :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        MemberCallsRunWith
          (WithCounts 0 fun allocation state memory =>
            MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
              ScalarHeapReady allocation state memory)
          (WithCounts 0 fun allocation state memory =>
            MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
              ScalarHeapReady allocation state memory)
          program (headerContractRuntime program entry entryHeap)
          Program.GeneratedMainInlineHeader.identifiers.projection P table signature memberClaims
          R →
        ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, table d.name = some function →
          ∀ arguments state entryState bodyState result,
            ParametersTyped d.params.toList arguments →
            ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
            ParametersClaimed (memberClaims d.name) state.heap d.params.toList arguments →
            state.HeapBelowNext →
            bindParams
                (CertiLean.Runtime.model
                  { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with call := R })
                d.params.toList arguments (Source.Model.enter state) = some entryState →
            Exec
                (CertiLean.Runtime.model
                  { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with call := R })
              .empty entryState body (.returned result bodyState) →
            FundefCallRunWith
              (WithCounts 0 fun allocation state memory =>
                MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
                  ScalarHeapReady allocation state memory)
              (WithCounts 0 fun allocation state memory =>
                MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
                  ScalarHeapReady allocation state memory)
              program (headerContractRuntime program entry entryHeap)
              Program.GeneratedMainInlineHeader.identifiers.projection (.internal function)
              (function.parameters.map Prod.snd) (GeneratedValueType · d.type) arguments state
              (Source.Model.leave state bodyState) result) :
    ∀ name function, table name = some function → ∀ d ∈ P, d.name = name →
      ∃ body, d.value = .code body ∧
        HeaderContractMemberCallRefines program (signature.locals name) (memberClaims name) P
          function d body := by
  intro name function mapped d member named
  obtain ⟨body, value⟩ := coded name function mapped d member named
  refine ⟨body, value, fun entry entryHeap => ?_⟩
  obtain ⟨_, value', claim⟩ := MemberCallRefinesWith.ofKnot distinct notPrimitive coded
    (bodies entry entryHeap) name function mapped d member named
  rw [value] at value'
  cases value'
  exact claim

/- A concrete instance: the empty call table, which maps no name, for every program and module. -/
example {program : CheckedProgram} {P : List (Decl .impure)} {signature : ShapeSignature}
    (distinct : ∀ d ∈ P, ∀ d' ∈ P, d.name = d'.name → d = d') :
    ∀ name function, (fun _ => none : Name → Option Clight.Function) name = some function →
      ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body ∧
          HeaderContractMemberCallRefines program (signature.locals name)
            ((fun _ _ => []) name) P function d body :=
  HeaderContractMemberCallRefines.ofKnot distinct (fun _ _ mapped => nomatch mapped)
    (fun _ _ mapped => nomatch mapped) fun _ _ _ _ _ _ _ _ _ _ mapped => nomatch mapped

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
**A body with join points, object `cases`, calls of links, field reads and calls of members of its
module runs under every call relation whose member calls run (compiler IR → C refinement under the contract
scope).** For an input, links, selection, slices, module `P` (`notExtern`, `unmapped`), call table
(`notPrimitive`), `let` check, body (`body`, `shapedBody`, `letSound`) and claim context as in
`CalleeEntryReady.joinContractMembersRefines_linked`, let `R` be a call relation in the closed calls
of `P` (`closed`) whose calls are shaped under `signature` (`callsShaped`). Then at every entry
world and entry heap, when every typed call in `R` of a name that `table` maps runs its function
from and to the counts at headroom `0`, the tie `MpzTied` of `MpzGhost.withWord` and
`ScalarHeapReady` (`MemberCallsRunWith`), every run under the calls `R` of the body of the input, on
arguments with its parameter types, shapes and claims, from a heap below its allocation frontier,
runs the Clight function of the input between the same premises: `JoinedCallee.memberRunsAt` at
`CalleeEntryReady.joinShapedCallsCallee`, with the calls of `R` refining by
`CalleeEntryReady.closedCallsRefineAt_contractCellModule`. These are the runs that the call knot
`MemberCallsRunWith.closedCall` (`MemberCallRefinesWith.ofKnot`) takes from each member, so members
may call themselves and each other. For every such input, module, call relation, shape signature,
call table, member claims, shape context, claim context, list of links, selection, `let` check and
body.
-/
theorem CalleeEntryReady.joinContractMembersRuns_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {P : List (Decl .impure)} (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (unmapped : ∀ d ∈ P,
      input.contractCellFunctions links selection false intIds (fun _ => none) [] d.name = none)
    {signature : ShapeSignature}
    {R : Source.CallRel
      (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
          P Source.Model.prims.call Source.Model.enter Source.Model.leave name arguments state
          finalState result)
    (callsShaped : CallsShaped P signature R)
    {table : Name → Option Clight.Function} {memberClaims : Name → ClaimContext}
    (notPrimitive :
      ∀ name function, table name = some function →
        ∀ values state finalState result,
          ¬ Source.Model.prims.call name values state finalState result)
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
    ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      MemberCallsRunWith
          (WithCounts 0 fun allocation state memory =>
            MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
              ScalarHeapReady allocation state memory)
          (WithCounts 0 fun allocation state memory =>
            MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
              ScalarHeapReady allocation state memory)
          input.program (headerContractRuntime input.program entry entryHeap)
          Program.GeneratedMainInlineHeader.identifiers.projection P table signature memberClaims
          R →
      ∀ (arguments : List CertiLean.Runtime.Value)
        (state entryState bodyState : CertiLean.Runtime.State)
        (result : CertiLean.Runtime.Value),
        ParametersTyped input.declaration.params.toList arguments →
        ParametersShaped shapes state.heap input.declaration.params.toList arguments →
        ParametersClaimed claims state.heap input.declaration.params.toList arguments →
        state.HeapBelowNext →
        bindParams
            (CertiLean.Runtime.model
              { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with call := R })
            input.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        Exec
            (CertiLean.Runtime.model
              { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with call := R })
            JoinEnv.empty entryState input.code (.returned result bodyState) →
        FundefCallRunWith
          (WithCounts 0 fun allocation state memory =>
            MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
              ScalarHeapReady allocation state memory)
          (WithCounts 0 fun allocation state memory =>
            MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
              ScalarHeapReady allocation state memory)
          input.program (headerContractRuntime input.program entry entryHeap)
          Program.GeneratedMainInlineHeader.identifiers.projection (.internal input.function)
          (input.function.parameters.map Prod.snd)
          (GeneratedValueType · input.declaration.type) arguments state
          (Source.Model.leave state bodyState) result := by
  intro entry entryHeap runs
  have : SameInput input.program input.program := ⟨rfl⟩
  let callee := ready.joinShapedCallsCallee body
    (fun _ checked => (letSound _ checked).elim (fun call => .inl call.fap) fun rest =>
      rest.elim (fun data => .inr (data.shape.imp_right Or.inl)) fun rest => rest.elim
        (fun read => .inr (.inr (.inr (ScalarPrefix.readCheck_value read))))
        fun member => .inl member.fap)
    input.program (headerContractRuntime input.program entry entryHeap)
  let functionNames := callee.functionNames
  let member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement :=
    callee.sectionMember input.declaration_mem rfl
  have framed := MpzGhost.withWord_framed entry entryHeap
  exact callee.memberRunsAt (certified := input.programCertificate)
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
    rfl closed callsShaped notPrimitive runs
    (fun declaration checked => (letSound declaration checked).imp_right
      (Or.imp_right (Or.imp_left fun read => ⟨read, fun _ _ _ held => held.2.2⟩)))
    (ready.closedCallsRefineAt_contractCellModule notExtern unmapped
      (ready.countedPrimitivesRefineAt_of links linked
        ((DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection).isScalar.lift _)
        (ContractLayer.includes_extend _ _) sliced
        (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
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
      R closed)
    shapedBody claims (step := fun _ => False) (extra := [])
    (fun impossible => False.elim impossible) .done (fun _ _ _ held => held)
    (fun _ member => absurd member List.not_mem_nil)

/--
**The contract claim of a body with join points, object `cases`, calls of links, field reads and
calls of members of its module (compiler IR → C refinement under the contract scope).** For an input evaluated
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
`CalleeEntryReady.joinContractMembersRuns_linked` at the closed calls of `P`, whose member calls run
by `MemberCallRunsWith.ofClaims` (as `JoinedCallee.memberRefinesAt` at
`CalleeEntryReady.joinShapedCallsCallee`, the laws
`MpzGhost.Framed.scalarJoinLaws` of `MpzGhost.withWord_framed` at headroom `0`, the object-tag
layer `headerContractObjectTagLayer` and the closed calls of
`CalleeEntryReady.closedCallsRefineAt_contractCellModule` over
`CalleeEntryReady.countedPrimitivesRefineAt_of`). The declaration of `input` need not be one of `P`.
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
  exact ready.joinContractMembersRuns_linked inline links linked sliced notExtern unmapped
    (R := (Source.Model.prims.closeCalls P).call) (fun _ _ _ _ _ call => call) callsShaped
    notPrimitive body shapedBody letSound claims entry entryHeap
    fun name function mapped =>
      MemberCallRunsWith.ofClaims (notPrimitive name function mapped)
        fun d member named =>
          (memberRefines name function mapped d member named).imp fun _ claim =>
            ⟨claim.1, claim.2 entry entryHeap⟩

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
