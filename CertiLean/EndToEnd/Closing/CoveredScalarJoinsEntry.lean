/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CoveredJoinsEntry
import CertiLean.EndToEnd.Closing.CoveredScalarJoins

/-!
# The covered claim of a call-free body with scalar field reads before its join points

* `CoveredScalarJoinsEntryRefinesAt`: the claim `CoveredJoinsEntryRefinesAt` of a declaration at a
  list `parameters`, whose world of the boundary also relates the `size_t` fields and scalar bytes
  of the source heap to the placed memory (`ScalarHeapReady`). `CoveredScalarJoinsEntryRefines` is
  the claim at no parameters, from all the arguments; `CoveredScalarJoinsPresentEntryRefines` the
  claim at the parameters of the declaration, from the arguments that its C function takes.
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
  `checkScalarCasesWith … resetCalls`, whose reset blocks may hold boxed scalar `let`s (such as
  nullary constructors) and releases, and whose byte `cases` may read scalar fields in their arms,
  when `resetCalls = true`; `coveredScalarJoinsEntryRefines` is its case `resetCalls = false`.
  It is the instance at `boxes = false` of `Closing.Input.coveredScalarJoinsEntryRefinesWithAt`,
  whose reset blocks may also hold tagged box lets.
* `Closing.Input.coveredScalarJoinsPresentEntryRefinesWithAt`: the claim
  `CoveredScalarJoinsPresentEntryRefines` at the arguments of the parameters that are not void, for
  a body that passes `checkScalarCasesOnAt boxes … resetCalls`, for all programs, void parameters
  included; `coveredScalarJoinsEntryRefinesWithAt` (with `nonvoid`) is its corollary when the
  parameters are not void.
* `Closing.Input.coveredJoinsEntryRefines_of_scalarJoins`: the claim `CoveredJoinsEntryRefines`
  itself for the bodies of `coveredScalarJoinsEntryRefines`.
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

/-- **The claim of the covered route for a body with scalar field reads before its join points, from
the arguments at the parameters of a list that are not void.** The claim
`CoveredJoinsEntryRefinesAt` of `declaration` in `P` at `function`, the cost `cost`, the list
`parameters`, the shapes `layoutsOf` and the field layouts `fieldLayoutsOf` (none by default),
whose world of the boundary also relates the `size_t` fields and scalar bytes of the source state
of the image to the placed memory (`ScalarHeapReady`). -/
def CoveredScalarJoinsEntryRefinesAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure)) (declaration : Decl .impure) (function : Clight.Function)
    (cost : Nat) (parameters : List (Param .impure))
    (layoutsOf : FVarId → Option (List ConstructorLayout))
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
        (function.parameters.map Prod.snd)
        (nonvoidEntries parameters (inputs.targets initialMemory)) →
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal function)
                    (nonvoidEntries parameters (inputs.targets initialMemory)) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue

/-- **The claim of the covered route for a body with scalar field reads before its join points.**
The claim `CoveredJoinsEntryRefines` of `declaration` in `P` at `function`, the cost `cost`, the
shapes `layoutsOf` and the field layouts `fieldLayoutsOf` (none by default), whose world of the
boundary also relates the `size_t` fields and scalar bytes of the source state of the image to the
placed memory (`ScalarHeapReady`): `CoveredScalarJoinsEntryRefinesAt` at no parameters, where
`nonvoidEntries` keeps every argument. -/
def CoveredScalarJoinsEntryRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure)) (declaration : Decl .impure) (function : Clight.Function)
    (cost : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout)) := fun _ => none) :
    Prop :=
  CoveredScalarJoinsEntryRefinesAt program runtime projectionIds primitives P declaration function
    cost [] layoutsOf fieldLayoutsOf

/-- **The claim of the covered route for a body with scalar field reads before its join points,
from the arguments that its C function takes.** `CoveredScalarJoinsEntryRefinesAt` at the
parameters of `declaration`: the C arguments are those at the parameters that are not void, as the
C definition of a declaration has no parameter at a void one (`emitDefinitionParameters`). -/
def CoveredScalarJoinsPresentEntryRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure)) (declaration : Decl .impure) (function : Clight.Function)
    (cost : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout)) := fun _ => none) :
    Prop :=
  CoveredScalarJoinsEntryRefinesAt program runtime projectionIds primitives P declaration function
    cost declaration.params.toList layoutsOf fieldLayoutsOf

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
nullary constructors, tagged box lets and releases, has the covered claim from the arguments its C
function takes, for all programs.** As `coveredScalarJoinsEntryRefines` without `nonvoid`, for a
body that passes `checkScalarCasesOnAt boxes … resetCalls` with the call check that accepts no call
(`checked`; its reset blocks may hold tagged box lets when `boxes = true`): the declaration of the
input has the claim `CoveredScalarJoinsPresentEntryRefines` at its function, cost `budget` and the
shapes `layoutsOf`, in the module of that one declaration: the C function is called on the
arguments at the parameters that are not void. `coveredScalarJoinsModuleRefinesWithAt` at the
joined callee `JoinLineCalleeReady.joinedCallee` of the input and the module of that one
declaration with no signatures (`noneCoveredModule`).
-/
theorem coveredScalarJoinsPresentEntryRefinesWithAt (input : Input)
    (inline : input.inlineClosure = true) (ready : input.JoinLineCalleeReady)
    (unboxed : input.unboxedCheck = true) {boxes resetCalls arms : Bool} {fuel budget : Nat}
    {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkScalarCasesOnAt boxes input.directContext (fun _ _ => none) resetCalls budget shaped
        layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code arms = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredScalarJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget layoutsOf fieldLayoutsOf := by
  haveI := input.sameInput_headerProgram inline
  let callee := ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes argumentFields
    unshared casted
  exact input.coveredScalarJoinsModuleRefinesWithAt inline (input.noneCoveredModule inline _)
    (by simp) callee rfl (List.mem_singleton_self _)
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true unboxed) boxed.1)
    CoveredCallsChecked.none checked notExtern inputs
    initialMemory room typed fits fieldsFit argumentShapes argumentFields unshared casted

/--
**A call-free body with scalar field reads before its join points, whose reset blocks may hold
nullary constructors, tagged box lets and releases, has the covered claim, for all programs.** As
`coveredScalarJoinsEntryRefines`, for a body that passes `checkScalarCasesOnAt boxes … resetCalls`
with the call check that accepts no call (`checked`; its reset blocks may hold tagged box lets when
`boxes = true`): the declaration of the input has the claim `CoveredScalarJoinsEntryRefines` at its
function, cost `budget` and the shapes `layoutsOf`, in the module of that one declaration.
`coveredScalarJoinsPresentEntryRefinesWithAt`: without a void parameter (`nonvoid`), the C function
takes all the arguments (`nonvoidEntries_of_nonvoid`).
-/
theorem coveredScalarJoinsEntryRefinesWithAt (input : Input) (inline : input.inlineClosure = true)
    (ready : input.JoinLineCalleeReady) (unboxed : input.unboxedCheck = true)
    (nonvoid : input.nonvoidCheck = true) {boxes resetCalls arms : Bool} {fuel budget : Nat}
    {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkScalarCasesOnAt boxes input.directContext (fun _ _ => none) resetCalls budget shaped
        layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code arms = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredScalarJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget layoutsOf fieldLayoutsOf := by
  have claim := input.coveredScalarJoinsPresentEntryRefinesWithAt inline ready unboxed checked
    notExtern
  have keep : ∀ {α : Type}, (nonvoidEntries input.declaration.params.toList : List α → List α) =
      nonvoidEntries [] :=
    funext fun _ => nonvoidEntries_of_nonvoid (nonvoid_of_nonvoidCheck nonvoid)
  rw [CoveredScalarJoinsPresentEntryRefines, CoveredScalarJoinsEntryRefinesAt, keep (α := Value),
    keep (α := (clightModel (input.headerProgram inline) (input.headerRuntime inline)).Value)]
    at claim
  exact claim

/-- `coveredScalarJoinsEntryRefinesWithAt` at `boxes = false`: a call-free body with scalar field
reads before its join points, whose reset blocks may hold nullary constructors and releases, has
the covered claim, for all programs. -/
theorem coveredScalarJoinsEntryRefinesWith (input : Input) (inline : input.inlineClosure = true)
    (ready : input.JoinLineCalleeReady) (unboxed : input.unboxedCheck = true)
    (nonvoid : input.nonvoidCheck = true) {resetCalls arms : Bool} {fuel budget : Nat}
    {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkScalarCasesOn input.directContext (fun _ _ => none) resetCalls budget shaped
        layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code arms = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredScalarJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget layoutsOf fieldLayoutsOf :=
  coveredScalarJoinsEntryRefinesWithAt input inline ready unboxed nonvoid (boxes := false) checked
    notExtern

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
    (arms := false)
    (checkScalarCasesWith_of_scalarJoins checked) notExtern

/--
**A call-free body with scalar field reads before its join points has the covered claim of the
joins route, for all programs.** `coveredScalarJoinsEntryRefines` without its conclusion
`ScalarHeapReady`: the claim `CoveredJoinsEntryRefines` itself, at the premises of
`coveredScalarJoinsEntryRefines`.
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
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes argumentFields
    unshared casted
  obtain ⟨allocation, boundary, -, run⟩ :=
    input.coveredScalarJoinsEntryRefines inline ready unboxed nonvoid checked notExtern inputs
      initialMemory room typed fits fieldsFit argumentShapes argumentFields unshared casted
  exact ⟨allocation, boundary, run⟩

end Closing.Input

end CertiLean.EndToEnd
