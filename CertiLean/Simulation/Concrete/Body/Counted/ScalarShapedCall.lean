/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Counted.ScalarShaped
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall
public import CertiLean.Simulation.Concrete.Heap.StaticsCall

/-!
# Calls of counted bodies with object `cases` and scalar field reads

A body certified by `CountedScalarShapedReadyAt` (`Body/Counted/ScalarShaped.lean`) runs under the
entry premises `CountsReady 0` and `ScalarHeapReady`. Its call is a counted call from the callers
whose memory relates the scalar and `size_t` areas of every constructor object of the source heap:

* `CountedScalarShapedReady … shapes code`: `CountedScalarShapedReadyAt` with no ground static, no
  once cell, the constructor claims, no self tail call and the leaves that pass the setter check.
* `CountedScalarShapedCallRefines … shapes function declaration code`: the claim (compiler IR → C refinement):
  every terminating run of `code` in the closed calls of `[declaration]` from typed and shaped
  arguments is a `CountedClightCallReturnAt` of `function` from `CountsReady 0` to `CountsReady 0`,
  from every caller memory with `ScalarHeapReady` at the caller's source state.
* `CountedScalarShapedReady.countedScalarShapedCallRefines`: the claim of every certified body, by
  `GeneratedCallee.returning_of_bodyRecursiveAt` at the entry premise `CountsReady 0` and
  `ScalarHeapReady`, which the caller's counts and scalar heap relation give at the callee's entry
  (`CountsReady.of_bindParams`, `ScalarHeapReady.of_bindParams`), and the fact `HeapInvariant
  shapes` (`HeapInvariant.bindParams_enter`).
* `BodyModule.validateCountedScalarShaped`: `BodyModule.validateCountedScalarShapedAtWith` with no
  ground static, no once cell, the object check `checkObjectCases`, no self tail call and the leaf
  check `setsGuarded true [] []`; `BodyModule.validateCountedScalarShaped_sound` gives
  `CountedScalarShapedReady`.

It holds for every program, generated callee, shape context and body.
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
  (HeapInvariant ObjectShape ShapeContext ParametersShaped)

/--
`CountedScalarShapedReady certified program runtime projectionIds P primitives functions callee
shapes code` is `CountedScalarShapedReadyAt … callee [] [] claims shapes false
(fun c => setsGuarded true [] [] c = true) code` at the constructor claims: the counted bodies with
object `cases` and scalar field reads, with no ground static, no once cell and no self tail call,
whose leaves pass the setter check.
-/
abbrev CountedScalarShapedReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (shapes : ShapeContext) :
    Code .impure → Prop :=
  CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions callee
    [] [] (fun claimed => ∃ layouts, claimed = .constructor layouts) shapes false
    (fun c => Runtime.setsGuarded true [] [] c = true)

/--
`CountedScalarShapedCallRefines program runtime projectionIds primitives shapes function
declaration code`: for every list of arguments `arguments` with the generated types of the
parameters of `declaration` and the parameter shapes `shapes` claims, in the heap of a source state
`state`, every binding `entryState` of the parameters to `arguments`
in the frame `Source.Model.enter state` and every run of `code` from `entryState` to `result` in
`bodyState`, both in the model of the closed calls of `[declaration]` over `primitives`, give a
`CountedClightCallReturnAt` of `function` at headroom `0` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`: from every caller memory with `CountsReady 0` and `ScalarHeapReady` at `state`,
to a memory with `CountsReady 0`. The heap of `state` lies below its allocation frontier at every
such caller memory (`sourceWellFormed.heapBelowNext` of its world relation), so the claim has no
premise on it.
-/
def CountedScalarShapedCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls [declaration])) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls [declaration])) JoinEnv.empty entryState code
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
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : Runtime.Primitives} {shapes : ShapeContext}

/--
**The claim of a call-free counted body with object `cases` and scalar field reads (claim level
1).** A body of the generated function `callee` certified by `CountedScalarShapedReady` for the
module `[callee.declaration]` over `primitives` with the partial applications at its arity and the
empty call table (`ready`), whose primitives keep counted objects counted (`keeps`), refines in
the model of its closed calls from every caller memory with the counts and the scalar heap
relation: `CountedScalarShapedCallRefines` of
`callee.lowered.function`. The simulation is `CountedScalarShapedReadyAt.countedRecursive` at the
call relation of the closed-call model, whose typed calls are counted runs because no name maps to
a Clight function (`CountedCallsRefine.of_none`), with no static and no once cell; the entry
premises hold at the callee's entry (`CountsReady.of_bindParams`, `ScalarHeapReady.of_bindParams`),
the invariant `HeapInvariant shapes` holds at the entry (`HeapInvariant.bindParams_enter`), and
`GeneratedCallee.returning_of_bodyRecursiveAt` gives the call from the non-void entries of the
arguments, which is the call from all of them (`CountedClightCallReturnAt.allArguments`).
-/
theorem countedScalarShapedCallRefines
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      CountedScalarShapedReady certified program runtime projectionIds [callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) (fun _ => none)
        callee shapes callee.code)
    (keeps : (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])).KeepsCounted) :
    CountedScalarShapedCallRefines program runtime projectionIds primitives shapes
      callee.lowered.function callee.declaration callee.code := by
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine CountedClightCallReturnAt.allArguments (bindParams_length_eq_of_some bound)
    callee.parameters_length ?_
  intro reserved allocation memory _ relation counts reservedValid scalarHeap related casted
  have below := relation.sourceWellFormed.heapBelowNext
  exact
    callee.returning_of_bodyRecursiveAt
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
            (R := (primitives.closeCalls [callee.declaration]).call) CountedCallsRefine.of_none
            (fun _ _ _ _ _ _ _ mapped => nomatch mapped) (fun _ _ _ _ _ call => call)
            (keeps.closedCall fun _ _ _ _ _ call => call) (fun _ guarded => guarded)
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
      bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (HeapInvariant.bindParams_enter shaped below bound) execution relation
      (fun _ _ extension preservation =>
        ⟨counts.of_bindParams relation bound extension preservation,
          ScalarHeapReady.of_bindParams scalarHeap relation bound extension preservation⟩)
      reservedValid related casted

end CountedScalarShapedReady

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {shapes : ShapeContext}

/-- A certified body stays certified under a weaker leaf predicate: `leaf'` holds of every body
of which `leaf` holds (`implies`). -/
theorem CountedScalarShapedReadyAt.imp
    {callee : GeneratedCallee program runtime} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {claims : ObjectShape → Prop}
    {tails : Bool} {leaf leaf' : Code .impure → Prop} (implies : ∀ code, leaf code → leaf' code)
    {code : Code .impure}
    (ready :
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee pointers cells claims shapes tails leaf code) :
    CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
      callee pointers cells claims shapes tails leaf' code := by
  induction ready with
  | counted ready => exact .counted (ready.imp implies)
  | objectTag layer discriminantLookup objectType claim shape _ armsReady =>
      exact .objectTag layer discriminantLookup objectType claim shape fun alternative member =>
        armsReady alternative member implies
  | scalarProjection projectionIds_eq certificate composites_eq getters littleEndian valueShape
      typed aligned fit unclaimed _ nextReady =>
      exact .scalarProjection projectionIds_eq certificate composites_eq getters littleEndian
        valueShape typed aligned fit unclaimed (nextReady implies)
  | usizeProjection projectionIds_eq certificate composites_eq getters valueShape typed bound
      unclaimed _ nextReady =>
      exact .usizeProjection projectionIds_eq certificate composites_eq getters valueShape typed
        bound unclaimed (nextReady implies)
  | fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape _
      nextReady =>
      exact .fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape
        (nextReady implies)

/-- `module.validateCountedScalarShaped profile layer getters shapes P callee witness code`:
`BodyModule.validateCountedScalarShapedAtWith` over `module` without its ground statics and once
cells, at the object check `checkObjectCases`, with no self tail call and the leaf check
`setsGuarded true [] []`. -/
def BodyModule.validateCountedScalarShaped
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (getters : Option (PLift (GetterMembers program))) (shapes : ShapeContext)
    (P : List (Decl .impure)) (callee : GeneratedCallee program runtime) :
    ShapedWitness → Code .impure → Bool :=
  BodyModule.validateCountedScalarShapedAtWith checkObjectCases false
    (fun c => Runtime.setsGuarded true [] [] c) profile { module with statics := [], onces := [] }
    layer
    getters shapes P callee

/-- **The soundness of the validator of counted bodies with object `cases` and scalar field
reads.** For every profile, call table, object-tag layer, scalar getters, shape context, module
`P`, generated callee `callee` and body `code`, a witness that passes
`BodyModule.validateCountedScalarShaped` certifies `code` (`CountedScalarShapedReady`):
`BodyModule.validateCountedScalarShapedAtWith_sound` at `checkObjectCases`
(`checkObjectCases_sound_claims`) over the module without its ground statics and once cells,
at the leaf check `setsGuarded true [] []`. -/
theorem BodyModule.validateCountedScalarShaped_sound {callee : GeneratedCallee program runtime}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {getters : Option (PLift (GetterMembers program))} :
    ∀ (witness : ShapedWitness) (code : Code .impure),
      module.validateCountedScalarShaped profile layer getters shapes P callee witness code =
          true →
      CountedScalarShapedReady certified program runtime projectionIds P primitives functions
        callee shapes code := fun witness code checked =>
  BodyModule.validateCountedScalarShapedAtWith_sound
    (module := { module with statics := [], onces := [] }) checkObjectCases_sound_claims witness
    code checked

end

end CertiLean.CompCert.V318.Concrete.Runtime
