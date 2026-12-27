/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Counted.ScalarShapedCall
public import CertiLean.Simulation.Concrete.Heap.ReleaseShapeCheck

/-!
# Counted bodies with object `cases` and scalar field reads over a module

A body certified by `CountedScalarShapedReady` (`Body/Counted/ScalarShapedCall.lean`: object
`cases`, object projections, scalar and `size_t` field reads and the counted bodies of
`CalleeBodyReadyWith`, among them the calls of the declarations of its module `P`) runs under the
entry premises `CountsReady 0` and `ScalarHeapReady`. When the bodies of `P` pass `codeShapeOk` and
the body passes the checker through releases (`releaseShapeOk`, which also takes `dec` and `del`),
a run of the body under the closed calls of `P` is a run under their calls on shaped arguments
(`HeapInvariant.exec_releaseShapedCalls`), and the counted simulation of the body
(`CountedScalarShapedReadyAt.countedRecursive`) takes those calls when they are counted runs:

* `CountedScalarShapedModuleCallRefines … shapes P function declaration code`: the claim (claim
  compiler IR → C refinement) of `CountedScalarShapedCallRefines` in the model of the closed calls of the module `P`;
* `CountedScalarShapedReady.moduleCallRefines_of_calls`: the claim of a certified body whose calls
  on shaped arguments are counted runs at headroom `0`, from all the arguments and from the
  arguments that the C functions take (the call knot on shaped arguments,
  `callsRefineShapedWith_closeCalls`, gives such calls from the bodies of `P`).

It holds for every program, module, signature, shape context and body; the declaration of the
body need not be one of `P`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (HeapInvariant ObjectShape ShapeContext ShapeSignature ParametersShaped CallsShaped ModuleShaped
    releaseShapeOk shapedCalls closedCall_callsShaped)

/--
`CountedScalarShapedModuleCallRefines program runtime projectionIds primitives shapes P function
declaration code`: `CountedScalarShapedCallRefines` in the model of the closed calls of the module
`P` over `primitives`. For every list of arguments `arguments` with the generated types of the
parameters of `declaration` and the parameter shapes `shapes` claims, in the heap of a source state
`state`, every binding `entryState` of the parameters to `arguments`
in the frame `Source.Model.enter state` and every run of `code` from `entryState` to `result` in
`bodyState`, both in the model of the closed calls of `P`, give a `CountedClightCallReturnAt` of
`function` at headroom `0` from `state` to `Source.Model.leave state bodyState` with `result`,
which has the generated type of `declaration.type`: from every caller memory with `CountsReady 0`
and `ScalarHeapReady` at `state`, to a memory with `CountsReady 0`. As for
`CountedScalarShapedCallRefines`, the heap below the allocation frontier comes from the world
relation of the caller memory, not from a premise.
-/
def CountedScalarShapedModuleCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallReturnAt (fun _ allocation memory => ScalarHeapReady allocation state memory)
      program runtime projectionIds function (GeneratedValueType · declaration.type) 0 0 arguments
      state (Source.Model.leave state bodyState) result

namespace CountedScalarShapedReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {signature : ShapeSignature} {shapes : ShapeContext}

/--
**A counted body with object `cases` and scalar field reads whose calls on shaped arguments are
counted runs refines under the closed calls of its module (compiler IR → C refinement).** Let the bodies of the
module `P` pass `codeShapeOk` under `signature` (`module`), with the concrete literal, boxing,
decrement and deletion relations of `primitives` with the partial applications at the arities of
`P`, shaped primitive calls (`primitiveCalls`) and steps that keep counted objects counted
(`keeps`), and let the closed calls of `P` on shaped arguments (`shapedCalls P signature`) be
counted runs at headroom `0` over `functions`, from all the arguments (`refined`) and from the
arguments that the C functions take (`entries`). When the body of the generated function `callee` is
certified by `CountedScalarShapedReady` over the same module (`ready`) and passes `releaseShapeOk`
at its shape context (`checked`), `callee.lowered.function`
refines the body in the model of the closed calls of `P` from every caller memory with
`CountsReady 0` and `ScalarHeapReady` (`CountedScalarShapedModuleCallRefines`): its run under the
closed calls is a run under their calls on shaped arguments
(`HeapInvariant.exec_releaseShapedCalls`), and `CountedScalarShapedReadyAt.countedRecursive` at
those calls, from the entry premises that the caller's counts and scalar heap relation give at the
callee's entry, gives the call (`GeneratedCallee.returning_of_bodyRecursiveAt`).
-/
theorem moduleCallRefines_of_calls
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (literal :
      Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P))
        RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (releases : Runtime.DecrementRefinement primitives)
    (primitiveCalls : CallsShaped P signature primitives.call)
    (keeps : primitives.KeepsCounted)
    (module : ModuleShaped P signature)
    (refined :
      CountedCallsRefine program runtime projectionIds P functions 0
        (shapedCalls P signature (primitives.closeCalls P).call))
    (entries :
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (shapedCalls P signature (primitives.closeCalls P).call))
    {resultShape : Option ObjectShape}
    (checked : releaseShapeOk P signature shapes resultShape callee.code = true)
    (ready :
      CountedScalarShapedReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes
        callee.code) :
    CountedScalarShapedModuleCallRefines program runtime projectionIds primitives shapes P
      callee.lowered.function callee.declaration callee.code := by
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine CountedClightCallReturnAt.allArguments (bindParams_length_eq_of_some bound)
    callee.parameters_length ?_
  intro reserved allocation memory _ relation counts reservedValid scalarHeap related casted
  have below := relation.sourceWellFormed.heapBelowNext
  have restricted :=
    HeapInvariant.exec_releaseShapedCalls (primitives := primitives.closeCalls P) literal
      ⟨boxing.box, boxing.unbox⟩ ⟨releases.decrement, releases.delete⟩
      (closedCall_callsShaped literal boxing primitiveCalls module)
      execution checked (HeapInvariant.bindParams_enter shaped below bound)
  exact
    callee.returning_of_bodyRecursiveAt
      (primitives :=
        { primitives.withPartialApply (GlobalInfo.ofDecls P) with
          call := shapedCalls P signature (primitives.closeCalls P).call })
      (ready := fun entryAllocation entryState entryMemory =>
        CountsReady 0 entryAllocation entryState entryMemory ∧
          ScalarHeapReady entryAllocation entryState entryMemory)
      (fact := HeapInvariant shapes)
      (final := fun finalAllocation finalMemory =>
        CountsReady 0 finalAllocation (Source.Model.leave state bodyState) finalMemory)
      (fun _ allocated _ _ valid avoids frontier unreserved _ _ _ _ _ located entryReady holds
          typed extension preserved run =>
        withEntryPremises_iff.mp
          (ready.countedRecursive checkedProgramInput baseContext_eq
            (statics := ⟨[], fun _ => .tagged 0⟩)
            (R := shapedCalls P signature (primitives.closeCalls P).call) refined entries
            (fun _ _ _ _ _ call => call.1)
            ((keeps.withPartialApply _).closedCall fun _ _ _ _ _ call => call.1)
            (fun _ leaf => leaf)
            callee.returnTypesReady allocated (value := fun _ => .tagged 0)
            (fun _ member => nomatch member) (fun member => nomatch member)
            (fun _ member => nomatch member) (fun _ member => nomatch member)
            (fun _ member => nomatch member) (fun allowed => absurd allowed Bool.false_ne_true)
            valid avoids frontier unreserved located)
          (fun premise member => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact entryReady.1
            · exact entryReady.2)
          typed holds extension preserved run)
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨rfl, finalAllocation, extension, finalRelation, finalCounts, valueRelated⟩ :=
              resultRelated
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation,
                fun address object lookup => finalCounts address object lookup, valueRelated⟩
        | _ => cases resultRelated)
      ((Source.bindParams_withCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          (shapedCalls P signature (primitives.closeCalls P).call) _ _ _).trans
        ((Source.bindParams_withCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          (primitives.closeCalls P).call _ _ _).symm.trans bound))
      (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (HeapInvariant.bindParams_enter shaped below bound) restricted relation
      (fun _ _ extension preservation =>
        ⟨counts.of_bindParams relation bound extension preservation,
          ScalarHeapReady.of_bindParams scalarHeap relation bound extension preservation⟩)
      reservedValid related casted

end CountedScalarShapedReady

end CertiLean.CompCert.V318.Concrete.Runtime
