/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CoveredJoinsEntry
import CertiLean.EndToEnd.Closing.CoveredScalarJoins

/-!
# The covered claim of a call-free body with scalar field reads before its join points

* `CoveredScalarJoinsEntryRefines`: the claim `CoveredJoinsEntryRefines` of a declaration, whose
  call is matched when the world of the boundary relates the scalar fields of the source heap
  (`ScalarHeapReady`).
* `Closing.Input.noneCoveredModule`: every module is covered at the certify input header with no
  signatures.
* `Closing.Input.coveredScalarJoinsEntryRefines`: for an input evaluated with the inline-closure
  header, whose body is of the line route with join points, whose entry takes its arguments
  unboxed and whose parameters are not void, and whose body passes `checkScalarJoins` with no
  calls at its owned parameters with no selected arm, within a budget, the declaration of the
  input has the claim in the module of that one declaration, for all programs. It is
  `Closing.Input.coveredScalarJoinsModuleRefines` at the joined callee
  `JoinLineCalleeReady.joinedCallee` of the input.
* `Closing.Input.coveredScalarJoinsEntryRefinesWith`: the same for a body that passes
  `checkScalarJoinsWith … resetCalls`, whose reset blocks may hold boxed scalar `let`s (such as
  nullary constructors) and releases when `resetCalls = true`; `coveredScalarJoinsEntryRefines` is
  its case `resetCalls = false`.
* `ScalarHeapReady.of_image`: the source heap of every heap image has no `size_t` or scalar
  fields (`HeapImage.sourceFrom_noScalars`), so its scalar areas are related in every world.
* `Closing.Input.coveredJoinsEntryRefines_of_scalarJoins`: the claim `CoveredJoinsEntryRefines`
  itself for the bodies of `coveredScalarJoinsEntryRefines`, with `ScalarHeapReady.of_image`.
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

/-- **The claim of the covered route for a body with scalar field reads before its join points.**
The claim `CoveredJoinsEntryRefines` of `declaration` in `P` at `function`, the cost `cost` and the
shapes `layoutsOf`, where the closed calls are matched once the world of the boundary relates the
scalar fields of the source state of the image to the placed memory (`ScalarHeapReady`). -/
def CoveredScalarJoinsEntryRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure)) (declaration : Decl .impure) (function : Clight.Function)
    (cost : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout)) : Prop :=
  ∀ (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat},
    1 + (headroom + cost) < 2 ^ 31 →
    ParametersTyped declaration.params.toList inputs.sources →
    (∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size) →
    (∀ object ∈ inputs.image, ∀ payload,
      ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size) →
    (∀ parameter argument, (parameter, argument) ∈ declaration.params.toList.zip inputs.sources →
      ∀ layouts, layoutsOf parameter.fvarId = some layouts →
        ObjectShape.Holds inputs.image.source.heap (.constructor layouts) argument) →
    ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
          inputs.values) →
    ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (function.parameters.map Prod.snd) (inputs.targets initialMemory) →
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        (ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 →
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
                finalAllocation.ValueRelation result resultValue)

/-- Every object of the source state of `image` from a state whose objects have no `size_t` or
scalar fields has none either. -/
theorem HeapImage.sourceFrom_noScalars :
    ∀ (image : HeapImage) (state : CertiLean.Runtime.State),
      (∀ address object objectFields usizeFields scalarBytes,
        state.heap address = some object →
          object.payload = .constructor objectFields usizeFields scalarBytes →
            usizeFields = [] ∧ scalarBytes = []) →
      ∀ address object objectFields usizeFields scalarBytes,
        (HeapImage.sourceFrom state image).heap address = some object →
          object.payload = .constructor objectFields usizeFields scalarBytes →
            usizeFields = [] ∧ scalarBytes = []
  | [], _, clean => clean
  | object :: rest, state, clean => by
      refine HeapImage.sourceFrom_noScalars rest _ ?_
      intro address candidate objectFields usizeFields scalarBytes lookup payload
      by_cases fresh : address = state.next
      · subst address
        have same : CertiLean.Runtime.HeapObject.initialConstructor object.info
            (object.objectFields.map ImageValue.source) = candidate :=
          Option.some.inj (by simpa [CertiLean.Runtime.State.allocateConstructor] using lookup)
        subst same
        simp [CertiLean.Runtime.HeapObject.initialConstructor, ConstructorImage.info] at payload
        exact ⟨payload.2.1, payload.2.2⟩
      · exact clean address candidate objectFields usizeFields scalarBytes
          (by simpa [CertiLean.Runtime.State.allocateConstructor,
            CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ fresh] using lookup) payload

/-- The source heap of every heap image has its `size_t` and scalar areas related in every world
and memory, since its objects have none. -/
theorem ScalarHeapReady.of_image (image : HeapImage) (allocation : BlockAllocation)
    (memory : Memory.State) : ScalarHeapReady allocation image.source memory := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  obtain ⟨rfl, rfl⟩ := HeapImage.sourceFrom_noScalars image _
    (fun _ _ _ _ _ lookup => by cases lookup) address object objectFields usizeFields
    scalarBytes lookup payload
  exact ⟨fun _ _ field => (by simp at field), fun _ _ field => (by simp at field)⟩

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

/-- **Every module is covered with no signatures at the certify input header.** For an input
evaluated with the inline-closure header (`inline`) and every module `P`: no signature names a
declaration, a primitive or a body, and the program of the header is the input's. -/
theorem noneCoveredModule (input : Input) (inline : input.inlineClosure = true)
    (P : List (Decl .impure)) :
    CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P
      (fun _ => none : Name → Option (CountedSignature input.programCertificate
        (input.headerProgram inline) (input.headerRuntime inline))) where
  input_eq := Program.Certificate.lp64_headerCheckedProgram_input input.programCertificate []
    (input.inlineHeader_build_eq inline)
  declaration_eq := fun _ _ none_eq => nomatch none_eq
  primitive := fun _ _ _ _ _ _ => rfl
  distinct := fun _ _ none_eq => nomatch none_eq
  ready := fun _ _ none_eq => nomatch none_eq

/--
**A call-free body with scalar field reads before its join points, whose reset blocks may hold
nullary constructors and releases, has the covered claim, for all programs.** As
`coveredScalarJoinsEntryRefines`, for a body that passes `checkScalarJoinsWith … resetCalls` with
the call check that accepts no call (`checked`): the declaration of the input has the claim
`CoveredScalarJoinsEntryRefines` at its function, cost `budget` and the shapes `layoutsOf`, in the
module of that one declaration. `coveredScalarJoinsModuleRefinesWith` at the joined callee
`JoinLineCalleeReady.joinedCallee` of the input and the module of that one declaration with no
signatures (`noneCoveredModule`).
-/
theorem coveredScalarJoinsEntryRefinesWith (input : Input) (inline : input.inlineClosure = true)
    (ready : input.JoinLineCalleeReady) (unboxed : input.unboxedCheck = true)
    (nonvoid : input.nonvoidCheck = true) {resetCalls : Bool} {fuel budget : Nat}
    {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    (checked :
      checkScalarJoinsWith input.directContext (fun _ _ => none) resetCalls budget shaped
        layoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredScalarJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget layoutsOf := by
  haveI := input.sameInput_headerProgram inline
  let callee := ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes unshared casted
  exact input.coveredScalarJoinsModuleRefinesWith inline (input.noneCoveredModule inline _)
    (by simp) callee rfl (List.mem_singleton_self _)
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true unboxed) boxed.1)
    (nonvoid_of_nonvoidCheck nonvoid) CoveredCallsChecked.none checked notExtern inputs
    initialMemory room typed fits fieldsFit argumentShapes unshared casted

/--
**A call-free body with scalar field reads before its join points has the covered claim, for all
programs.** For an input evaluated with the inline-closure header (`inline`) whose body is of the
line route with join points (`ready`), whose entry takes its arguments unboxed (`unboxed`), whose
parameters are not void (`nonvoid`), whose body passes `checkScalarJoins` with the call check that
accepts no call, the layouts `layoutsOf`, at its owned parameters with no selected arm, within
`budget` (`checked`), and whose name no modeled extern takes (`notExtern`): the declaration of the
input has the claim `CoveredScalarJoinsEntryRefines` at its function, cost `budget` and the shapes
`layoutsOf`, in the module of that one declaration. `coveredScalarJoinsModuleRefines` at the joined
callee `JoinLineCalleeReady.joinedCallee` of the input and the module of that one declaration
with no signatures (`noneCoveredModule`).
-/
theorem coveredScalarJoinsEntryRefines (input : Input) (inline : input.inlineClosure = true)
    (ready : input.JoinLineCalleeReady) (unboxed : input.unboxedCheck = true)
    (nonvoid : input.nonvoidCheck = true) {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    (checked :
      checkScalarJoins input.directContext (fun _ _ => none) budget shaped layoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredScalarJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget layoutsOf :=
  input.coveredScalarJoinsEntryRefinesWith inline ready unboxed nonvoid (resetCalls := false)
    checked notExtern

/--
**A call-free body with scalar field reads before its join points has the covered claim of the
joins route, for all programs.** `coveredScalarJoinsEntryRefines` with its premise
`ScalarHeapReady` discharged at the image's world (`ScalarHeapReady.of_image`): the claim
`CoveredJoinsEntryRefines` itself, at the premises of `coveredScalarJoinsEntryRefines`.
-/
theorem coveredJoinsEntryRefines_of_scalarJoins (input : Input)
    (inline : input.inlineClosure = true) (ready : input.JoinLineCalleeReady)
    (unboxed : input.unboxedCheck = true)
    (nonvoid : input.nonvoidCheck = true) {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    (checked :
      checkScalarJoins input.directContext (fun _ _ => none) budget shaped layoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget layoutsOf := by
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes _ unshared casted
  obtain ⟨allocation, boundary, run⟩ :=
    input.coveredScalarJoinsEntryRefines inline ready unboxed nonvoid checked notExtern inputs
      initialMemory room typed fits fieldsFit argumentShapes unshared casted
  exact ⟨allocation, boundary, run (ScalarHeapReady.of_image _ _ _)⟩

end Closing.Input

end CertiLean.EndToEnd
