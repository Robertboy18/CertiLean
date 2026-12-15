/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CoveredJoinsEntry
import CertiLean.Runtime.Contract.CountedClosing
import CertiLean.Simulation.Concrete.Heap.CoveredCalleeJoinsCall

/-!
# The line route with join points at the covered fact

* `Closing.Input.coveredCalleeJoinsModuleRefines`: a callee of the line route with join points
  (`JoinLineCalleeReady.joinedCallee`) of a covered module, whose body
  `CoveredCalleeJoinsReady.check` accepts at the room `cost`, returns at the top level on placed
  arguments: `CoveredModule.calleeJoinsReturning_of_check` at the header facts of the input
  (`BodyProfile.facts_of_covered`) and the structure of its jumps (`jumpStructural`).
* `Closing.Input.coveredCalleeJoinsEntryRefines`: the claim `CoveredJoinsEntryRefines` of the
  join route for such a body in the module of its declaration, with no call and no contract call.

Both hold for every program, input, map of owned locals, map of rooms and cost.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

namespace Closing.Input

/--
**A body with join points that `CoveredCalleeJoinsReady.check` accepts has the covered claim at the
certify input header.** For an input evaluated with the inline-closure header (`inline`), a covered
module `P` with distinct names, a joined callee in `P` with the base context of the input, a member
of the function section with a non-boxed entry and non-void parameters, whose body the check
accepts at the room `cost` and final headroom 0 from its owned parameters, and whose name no
modeled extern takes: the conclusion of `CoveredModule.calleeJoinsReturning_of_check` at the
generated-main projection identifiers, with every header fact from `BodyProfile.facts_of_covered`.
-/
theorem coveredCalleeJoinsModuleRefines (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    (nonvoid : ∀ parameter ∈ callee.declaration.params.toList, parameter.type.isVoid = false)
    {callCheck : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {contract : LetDecl .impure → Code .impure → Bool} {functions : Name → Option Clight.Function}
    (callsChecked :
      CoveredCallsChecked callee.directContext callee.lowered.function signatures callCheck)
    (calls : ∀ (frame : List CertiLean.Runtime.Value) room owned,
      CallsRefineAt (WithCounts room fun _ state _ => CoveredFact frame owned state)
        (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection P functions
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
          Source.Model.enter Source.Model.leave))
    (contractLet : ∀ declaration next, contract declaration next = true →
      Nonempty
        (ContractLet (input.headerProgram inline) callee.directContext callee.lowered.function
          functions P
          { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
            call :=
              Source.closedCall
                (rt := CertiLean.Runtime.model
                  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
                (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
                Source.Model.enter Source.Model.leave }
          declaration next))
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat} {cost : Nat}
    (checked :
      CoveredCalleeJoinsReady.check callee.directContext callCheck contract ownedAt roomAt 0 cost
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId)))
        callee.code = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (typed : ParametersTyped callee.declaration.params.toList inputs.sources)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted (input.headerProgram inline) (input.headerRuntime inline)
        (inputs.image.target initialMemory).1
        (callee.lowered.function.parameters.map Prod.snd) (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
          (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall
              (rt := CertiLean.Runtime.model
                (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
              Source.Model.enter Source.Model.leave callee.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation
              (clightModel (input.headerProgram inline) (input.headerRuntime inline))},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps
                  (clightModel (input.headerProgram inline) (input.headerRuntime inline))
                  (Clight1FunctionEntry (input.headerProgram inline) (input.headerRuntime inline))
                  (.calling (.internal callee.lowered.function)
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue := by
  obtain ⟨includes, decrementRefinement, incrementHeader, ⟨decrementHeader⟩, lets, literals,
      -⟩ :=
    BodyProfile.facts_of_covered
      (BodyProfile.header_covered input.programCertificate [] (input.inlineHeader_build_eq inline)
        (GlobalInfo.ofDecls P))
  obtain ⟨-, -, -, -, ⟨boxHeader⟩⟩ := lets
  have directContext_eq :
      callee.directContext = {
        input.resolved.context input.runtime with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params } := by
    rw [callee.context_eq, baseContext_eq]
  exact module.calleeJoinsReturning_of_check callee inputs initialMemory baseContext_eq
    (fun _ inP named => Source.eq_of_mem_of_name_eq nodup inP mem named)
    (fun _ _ _ _ primitive => notExtern (Source.Model.Prim.mem_primNames primitive))
    ⟨module.input_eq, directContext_eq, callee.functionNames⟩ boxHeader includes
    decrementRefinement literals.1 decrementHeader
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member notBoxed
      nonvoid)
    incrementHeader callsChecked calls contractLet checked room typed unshared casted

/--
**A call-free body with join points that `CoveredCalleeJoinsReady.check` accepts has the claim of
the join route, for all programs.** For an input evaluated with the inline-closure header
(`inline`) whose body is of the line route with join points (`ready`), whose entry takes its
arguments unboxed (`unboxed`), whose parameters are not void (`nonvoid`), whose body the check
accepts with the call check that accepts no call and no contract call, at its owned parameters, at
the room `cost` and final headroom 0 (`checked`), and whose name no modeled extern takes
(`notExtern`): the declaration of the input has the claim `CoveredJoinsEntryRefines` at its
function, the cost `cost` and no parameter shapes, in the module of that one declaration.
`coveredCalleeJoinsModuleRefines` at the joined callee `JoinLineCalleeReady.joinedCallee`, the
module of that one declaration with no signatures, the call check `CoveredCallsChecked.none` and
the calls of no Clight function (`CallsRefineAt.of_eq_none`).
-/
theorem coveredCalleeJoinsEntryRefines (input : Input) (inline : input.inlineClosure = true)
    (ready : input.JoinLineCalleeReady) (unboxed : input.unboxedCheck = true)
    (nonvoid : input.nonvoidCheck = true) {ownedAt : FVarId → List FVarId}
    {roomAt : FVarId → Nat} {cost : Nat}
    (checked :
      CoveredCalleeJoinsReady.check input.directContext (fun _ _ => none) (fun _ _ => false)
        ownedAt roomAt 0 cost
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) input.code = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function cost fun _ => none := by
  haveI := input.sameInput_headerProgram inline
  let callee := ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  have module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))
        [callee.declaration]
        (fun _ => none : Name → Option (CountedSignature input.programCertificate
          (input.headerProgram inline) (input.headerRuntime inline))) :=
    { input_eq := Program.Certificate.lp64_headerCheckedProgram_input input.programCertificate []
        (input.inlineHeader_build_eq inline)
      declaration_eq := fun _ _ none_eq => by cases none_eq
      primitive := fun _ _ _ _ _ _ => rfl
      distinct := fun _ _ none_eq => by cases none_eq
      ready := fun _ _ none_eq => by cases none_eq }
  intro inputs initialMemory headroom room typed _ _ _ _ unshared casted
  exact input.coveredCalleeJoinsModuleRefines inline module (by simp) callee rfl
    (List.mem_singleton_self _)
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true unboxed) boxed.1)
    (nonvoid_of_nonvoidCheck nonvoid) CoveredCallsChecked.none (functions := fun _ => none)
    (fun _ _ _ => CallsRefineAt.of_eq_none fun _ _ _ _ _ _ => rfl)
    (fun _ _ contracted => by cases contracted) checked notExtern inputs initialMemory room typed
    unshared casted

end Closing.Input

end CertiLean.EndToEnd
