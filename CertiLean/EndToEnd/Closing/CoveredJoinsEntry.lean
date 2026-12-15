/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ClosureHeader
import CertiLean.EndToEnd.Closing.CoveredJoins
import CertiLean.EndToEnd.Closing.JoinLine

/-!
# The covered claim of a call-free body whose object `cases` arms may declare reset blocks

* `CoveredJoinsEntryRefines`: the claim of the covered route for a declaration whose body may
  declare reset blocks in its object `cases` arms (claim level 1): the claim
  `CoveredCasesEntryRefines`, for arguments that have, besides, the shapes `layoutsOf` gives their
  parameters and the field shapes `fieldLayoutsOf` gives them (none unless given).
* `Closing.Input.coveredJoinsEntryRefines`: for an input evaluated with the inline-closure header,
  whose body is of the line route with join points (`Closing.Input.JoinLineCalleeReady`), whose
  entry takes its arguments unboxed and whose parameters are not void, and whose body passes
  `checkCoveredJoinsOn` with no calls at its owned parameters with no selected arm, within a
  budget, the declaration of the input has the claim in the module of that one declaration, at
  the budget, for all programs. It is `Closing.Input.coveredJoinsModuleRefines` at the joined
  callee `JoinLineCalleeReady.joinedCallee` of the input, the module of its declaration with no
  signatures and the call check `CoveredCallsChecked.none`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

/-- **The claim of the covered route for a body whose object `cases` arms may declare reset
blocks (claim level 1).** For the declaration `declaration` of the module `P` over `primitives`,
the generated function `function` of `program` and `runtime`, the cost `cost`, the shapes
`layoutsOf` and the field layouts `fieldLayoutsOf` of the parameters (none unless given): for
arguments placed by a heap image (`ImageArguments`) of the parameter types, whose boxed scalars are
below `2 ^ 32`, as are those among the object fields of the image, whose argument at each parameter
`x` with `layoutsOf x = some layouts` is a constructor cell of one of `layouts`
(`ObjectShape.Holds`), and at each parameter `x` with `fieldLayoutsOf x = some positions` a value
whose object field at each position of `positions` is a constructor cell of one of the layouts there
(the shape `fields positions`), whose owned arguments share no object with each other or with the
object fields of the image (`ImageUnshared`), cast to the parameter types of `function` in the
memory built from `initialMemory`, and every headroom with `1 + (headroom + cost) < 2 ^ 31`, some
world carries the `HeapBoundary` of the source state of the image in the placed memory, and every
closed call of `P` of the name of `declaration` on the source arguments from that state is matched,
at every call continuation, by the call of `function`: it steps to a state that returns a value
related to the source result in a world extending the first. -/
def CoveredJoinsEntryRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure)) (declaration : Decl .impure) (function : Clight.Function)
    (cost : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout)) := fun _ => none) :
    Prop :=
  ∀ (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat},
    1 + (headroom + cost) < 2 ^ 31 →
    ParametersTyped declaration.params.toList inputs.sources →
    (∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size) →
    (∀ object ∈ inputs.image, ∀ payload,
      ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size) →
    (∀ parameter argument, (parameter, argument) ∈ declaration.params.toList.zip inputs.sources →
      ∀ layouts, layoutsOf parameter.fvarId = some layouts →
        ObjectShape.Holds inputs.image.source.heap (.constructor layouts) argument) →
    (∀ parameter argument, (parameter, argument) ∈ declaration.params.toList.zip inputs.sources →
      ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
        ObjectShape.Holds inputs.image.source.heap (.fields positions) argument) →
    ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
          inputs.values) →
    ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (function.parameters.map Prod.snd) (inputs.targets initialMemory) →
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal function) (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace Closing.Input

/--
**A call-free body whose object `cases` arms may declare reset blocks has the covered claim, for
all programs.** For an input evaluated with the inline-closure header (`inline`) whose body is of
the line route with join points (`ready`), whose entry takes its arguments unboxed (`unboxed`),
whose parameters are not void (`nonvoid`), whose body passes `checkCoveredJoinsOn` with the call
check that accepts no call, `resetCalls = true`, `whole = true`, the layouts `layoutsOf` and the
field layouts `fieldLayoutsOf`, at its owned parameters with no selected arm, within `budget`
(`checked`), and whose name no modeled extern takes (`notExtern`): the declaration
of the input has the claim `CoveredJoinsEntryRefines` at its function, cost `budget`, the
shapes `layoutsOf` and the field layouts `fieldLayoutsOf`, in the module of that one declaration.
`coveredJoinsModuleRefines` at the
joined callee `JoinLineCalleeReady.joinedCallee` of the input, the module of that one declaration
with no signatures, which is covered, and the call check `CoveredCallsChecked.none`.
-/
theorem coveredJoinsEntryRefines (input : Input) (inline : input.inlineClosure = true)
    (ready : input.JoinLineCalleeReady) (unboxed : input.unboxedCheck = true)
    (nonvoid : input.nonvoidCheck = true) {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkCoveredJoinsOn input.directContext (fun _ _ => none) true true budget shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget layoutsOf fieldLayoutsOf := by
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
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes argumentFields
    unshared casted
  exact input.coveredJoinsModuleRefines inline module (by simp) callee rfl
    (List.mem_singleton_self _)
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true unboxed) boxed.1)
    (nonvoid_of_nonvoidCheck nonvoid) CoveredCallsChecked.none checked notExtern inputs
    initialMemory room typed fits fieldsFit argumentShapes argumentFields unshared casted

end Closing.Input

end CertiLean.EndToEnd
