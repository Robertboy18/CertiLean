/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.Result
import CertiLean.EndToEnd.Closing.Closure.ReachedPaths
import CertiLean.Contract.Concrete.Closure.Restart
import CertiLean.Simulation.Concrete.Closure.ReturnLoop

/-! # Wrappers around an accumulator loop

`returnLoop_call` proves by induction on closed source calls that every closed call of the
declaration of a `ReturnLoop` satisfies `ReturnLoop.Call`, given the loop effects, a
`ReturnLoop.Path` through its body and self tail calls that restart with `HeapCountsFit` at the
entry room. `CaseWrapperRefines.accumulator` uses it to discharge the return condition of
`CaseWrapperRefines` for a wrapper with one scalar constructor before the call, which gives
`AccumulatorWrapperRefines`: its premises are on the arguments, the forwarded values, the caller's
state (`ArgumentsReady`, `CountsFit`, `ParametersSpines`) and a source run of the wrapper, and none
is on the results of the forwarded call.
`AccumulatorWrapperRefines.roots` moves that claim to reached heaps (`ClosureRootsRun`) when
`1 + entry < 2 ^ 31`, and `Closing.SelfTailCallsFrom.dropBudget` lowers the restart room of a
self tail call fact.
-/

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Induct over terminating source calls. Each iteration binds the owned
arguments in a new frame, while retaining the caller's values separately.
For every closure application relation that meets the loop effects, at every
count. -/
theorem returnLoop_call {loop : ReturnLoop} {body : Code .impure}
    {globals : GlobalInfo}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (effects : ReturnLoop.Effects
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
    (defined : loop.decl.value = .code body)
    (localName : loop.decl.name ∉ Source.primNames)
    (distinct : (loop.decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (path : loop.Path (loop.decl.params.toList.map Param.fvarId) [] loop.acc body)
    {vs s t v}
    (call : ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
      [loop.decl]).call loop.decl.name vs s t v) :
    loop.Call loop.decl.name vs s t v := by
  let prim := (Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals
  refine Source.closedCall_induction (rt := CertiLean.Runtime.model prim)
    (P := [loop.decl]) (prim := prim.call) (enter := Source.Model.enter) (leave := Source.Model.leave)
    (T := loop.Call) ?_ ?_ call
  · rintro name values initial final result step rfl
    exact absurd (Source.Model.Prim.mem_primNames step) localName
  intro R closed ih d member code hd args state entry result final binding run
  cases List.mem_singleton.mp member
  cases defined.symm.trans hd
  intro _ frame ready spined
  obtain ⟨values, heap, cursor, _⟩ := keptArguments_of_bindParams (primitives := prim)
    (fun _ => true) distinct binding
  erw [keptArguments_true, List.filter_eq_self.mpr (fun _ _ => rfl)] at values
  have locals : ReturnFrame frame (loop.decl.params.toList.map Param.fvarId) []
      loop.acc entry := by
    have owned : CertiLean.Runtime.ArgumentsReady (show List CertiLean.Runtime.Value from args) state true :=
      ⟨ready.1.sub (List.sublist_append_left (show List CertiLean.Runtime.Value from args) frame).count_le, ready.2⟩
    refine ⟨.of_arguments ?_, ?_, ?_⟩
    · erw [values]
      exact owned.of_heap_eq heap cursor
    · erw [values]
      exact ready.1.of_heap_eq heap cursor
    · intro mem
      exact LiveSpines.of_enter (primitives := prim) (borrowed := []) distinct spined binding
        loop.acc [] (List.mem_singleton_self _) (.inl mem)
  obtain ⟨returned, tag⟩ := path prim R effects ih frame entry final result locals run
  exact ⟨returned.of_heap_eq rfl rfl, tag.of_heap_eq (by rfl)⟩

/-- An accumulator wrapper only needs input conditions. The combined list
contains the forwarded values and one reference per retained caller local.
The counts have the room `room` of the loop's entry claim. -/
def AccumulatorWrapperRefines (init : ForwardScalars) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (frame : List FVarId) (input member : Closing.Input)
    (args : Array (Arg .impure)) (code : Name → Value) (spines : List (FVarId × List Nat))
    (room : Nat)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entryState result bodyState (forwarded : List CertiLean.Runtime.Value),
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState →
    Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState) args.toList =
      some forwarded →
    CertiLean.Runtime.ArgumentsReady
      (forwarded ++ frame.filterMap (init.frame entryState).read) state true →
    CountsFit room state →
    ParametersSpines spines state member.declaration.params.toList forwarded →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime ids input.function (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- A mask that selects nothing leaves no extra values when the arity matches. -/
private theorem keptNone {ps : List (Param .impure)} {vs : List CertiLean.Runtime.Value}
    (len : ps.length = vs.length) : keptArguments (fun _ => false) ps vs = [] := by
  induction ps generalizing vs with
  | nil => cases vs <;> simp_all [keptArguments]
  | cons p ps ih => cases vs <;> simp_all [keptArguments]

/-- A branch on an accumulator result, with a choice of path invariant. -/
def AccumulatorPaths (wide : Bool) (init : ForwardScalars) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (frame : List FVarId) (input member : Closing.Input)
    (args : Array (Arg .impure)) (code : Name → Value) (spines : List (FVarId × List Nat))
    (room : Nat)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entryState result bodyState (forwarded : List CertiLean.Runtime.Value),
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState →
    Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState) args.toList =
      some forwarded →
    CertiLean.Runtime.ArgumentsReady
      (forwarded ++ frame.filterMap (init.frame entryState).read) state true →
    CountsFit room state →
    ParameterPaths wide spines state member.declaration.params.toList forwarded →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime ids input.function (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- The return invariant uses the scalar initialized by the caller.
The loop's simulation uses the selected invariant on its inputs. -/
theorem CasePathWrapper.accumulator {wide : Bool}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {code : Name → Value}
    {frame : List FVarId} {input member : Closing.Input}
    {args : Array (Arg .impure)} {keep : Param .impure → Bool}
    {spines : List (FVarId × List Nat)} {room : Nat}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {d : LetDecl .impure} {info : CtorInfo} {fields : Array (Arg .impure)}
    {value : d.value = .ctor info fields} {scalar : info.isScalar = true}
    (wrapper : CasePathWrapper wide (.step d info fields value scalar .done) program runtime ids
      globals frame input member args code keep (fun _ => false) (fun _ => false) spines
      room true applyClosure)
    (ready : member.LineCalleeReady)
    (applications : CountedApplicationsRefine runtime ids code applyClosure 0)
    (keeps : CertiLean.Runtime.ApplicationsKeepReady applyClosure)
    (shapes : ApplicationsKeepFrameShapes applyClosure)
    (acc : FVarId)
    (arity : member.declaration.params.toList.length = args.toList.length)
    (fit : info.cidx < UInt32.size)
    (passed : spinesPassed [(acc, [])] [(d.fvarId, [])] [d.fvarId]
      member.declaration.params.toList args.toList = true)
    (path : ReturnLoop.Path ⟨member.declaration, acc⟩
      (member.declaration.params.toList.map Param.fvarId) [] acc member.code) :
    AccumulatorPaths wide (.step d info fields value scalar .done) program runtime ids globals
      frame input member args code spines room applyClosure := by
  intro arguments state entry result final vs typed bound order joint fits spined exec
  let initial := entry.write d.fvarId (.tagged info.cidx)
  let prim := (Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals
  let loop : ReturnLoop := ⟨member.declaration, acc⟩
  have noneKept := keptNone (arity.trans (Source.Readback.evalArgs?_sound order).length_eq.symm)
  have pre : PathPre wide member.declaration.params.toList keep (fun _ => false)
      (fun _ => false) spines room true vs state := by
    refine ⟨⟨joint.1.sub ?_, joint.2⟩, fits, ?_, ?_, spined⟩
    · intro val
      exact Nat.le_trans ((keptArguments_sublist keep _ vs).count_le val)
        ((List.sublist_append_left vs (frame.filterMap initial.read)).count_le val)
    · simp [noneKept]
    · simp [CertiLean.Runtime.SharedValues, noneKept]
  refine wrapper arguments state entry result final vs typed bound order pre ?_ exec
  intro t v call
  have effects : ReturnLoop.Effects prim :=
    ⟨keeps, shapes, (fun {_ _ _ _ _} step => (applications _ _ _ _ _ step).1),
      (fun step => step), fun _ => ⟨fun _ _ _ _ _ step => step, fun _ _ _ _ _ step => step⟩⟩
  have ih := returnLoop_call (loop := loop) effects ready.value ready.notExtern
    ready.parametersNodup path call
  have live : LiveSpines [(d.fvarId, [])] [d.fvarId] [] initial := by
    intro x is mem _ val read
    cases List.mem_singleton.mp mem
    cases Option.some.inj (read.symm.trans (CertiLean.Runtime.State.read_write_self _ _ _))
    exact .tagged _ fit
  have tag : ParametersSpines [(acc, [])] initial member.declaration.params.toList vs :=
    .of_spinesPassed live (Source.Readback.evalArgs?_sound order) passed
  have heap : entry.heap = state.heap ∧ entry.next = state.next :=
    CertiLean.Runtime.State.heap_next_of_bindParams (state := Source.Model.enter state) bound
  obtain ⟨owned, root⟩ := ih rfl (frame.filterMap initial.read)
    (joint.of_heap_eq heap.1 heap.2) tag
  have reads : t.read = initial.read := by
    rcases Source.closedCall_cases (rt := CertiLean.Runtime.model prim) (P := [member.declaration])
      (prim := prim.call) (enter := Source.Model.enter) (leave := Source.Model.leave) call with
      primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact absurd (Source.Model.Prim.mem_primNames primitive) ready.notExtern
    · rfl
  exact ⟨by rw [reads]; exact owned, root.objectTag⟩

/-- Discharge the wrapper's source return condition using an accumulator
path. The scalar initializer supplies the first constructor tag, so no
assumption on the result of the loop appears in the final claim. For every
closure application relation that keeps readiness and frame shapes, with no
condition on the counts of the applications or of the loop's calls. -/
theorem CaseWrapperRefines.accumulator
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {code : Name → Value}
    {frame : List FVarId} {input member : Closing.Input}
    {args : Array (Arg .impure)} {keep : Param .impure → Bool}
    {spines : List (FVarId × List Nat)} {room : Nat}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {d : LetDecl .impure} {info : CtorInfo} {fields : Array (Arg .impure)}
    {value : d.value = .ctor info fields} {scalar : info.isScalar = true}
    (wrapper : CaseWrapperRefines (.step d info fields value scalar .done) program runtime ids
      globals frame input member args code keep (fun _ => false) (fun _ => false) spines
      room true applyClosure)
    (ready : member.LineCalleeReady)
    (applications : CountedApplicationsRefine runtime ids code applyClosure 0)
    (keeps : CertiLean.Runtime.ApplicationsKeepReady applyClosure)
    (shapes : ApplicationsKeepFrameShapes applyClosure)
    (acc : FVarId)
    (arity : member.declaration.params.toList.length = args.toList.length)
    (fit : info.cidx < UInt32.size)
    (passed : spinesPassed [(acc, [])] [(d.fvarId, [])] [d.fvarId]
      member.declaration.params.toList args.toList = true)
    (path : ReturnLoop.Path ⟨member.declaration, acc⟩
      (member.declaration.params.toList.map Param.fvarId) [] acc member.code) :
    AccumulatorWrapperRefines (.step d info fields value scalar .done) program runtime ids globals
      frame input member args code spines room applyClosure :=
  CasePathWrapper.accumulator (wide := false) wrapper ready applications keeps shapes
    acc arity fit passed path

/-- On a reached heap the roots include the caller's frame, under the premise `pre` on the
caller's state, the arguments and the forwarded values. -/
def AccumulatorWrapperRootsUnder (init : ForwardScalars) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (frame : List FVarId) (input member : Closing.Input)
    (args : Array (Arg .impure)) (code : Name → Value)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (pre : CertiLean.Runtime.State → List CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      Prop) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entryState result bodyState (forwarded : List CertiLean.Runtime.Value),
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState →
    Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState) args.toList =
      some forwarded →
    pre state arguments forwarded →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClosureRootsRun program runtime ids code true input.function
      (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments)
      (forwarded ++ frame.filterMap (init.frame entryState).read) state
      (Source.Model.leave state bodyState) result

/-- On a reached heap the roots include the caller's frame. The caller
still proves the spines used by the recursive descent. -/
def AccumulatorWrapperRootsRefines (init : ForwardScalars) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (frame : List FVarId) (input member : Closing.Input)
    (args : Array (Arg .impure)) (code : Name → Value) (spines : List (FVarId × List Nat))
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  AccumulatorWrapperRootsUnder init program runtime ids globals frame input member args code
    applyClosure fun state _ forwarded =>
      ParametersSpines spines state member.declaration.params.toList forwarded

/-- Allocation histories account for the caller's retained roots as well
as the forwarded values. A reached heap has the counts' room `room`. -/
theorem AccumulatorWrapperRefines.roots
    {init : ForwardScalars} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {frame : List FVarId}
    {input member : Closing.Input} {args : Array (Arg .impure)} {code : Name → Value}
    {spines : List (FVarId × List Nat)} {room : Nat}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : AccumulatorWrapperRefines init program runtime ids globals frame input member
      args code spines room applyClosure)
    (fits : 1 + room < 2 ^ 31) :
    AccumulatorWrapperRootsRefines init program runtime ids globals frame input member
      args code spines applyClosure := by
  intro arguments state boundState result body vs typed bound evaluated spined exec
  apply ClosureRootsRun.of_ready
  intro ready allocation memory params reached
  exact ClosureReachedRun.of_callRun
    (refines arguments state boundState result body vs typed bound evaluated
      ready (reached.countsFit fits) spined exec)
    allocation memory params reached

/-- The reached roots supply the field paths of all forwarded arguments.
The caller's retained roots remain part of the same heap. -/
def AccumulatorRuns (init : ForwardScalars) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (frame : List FVarId) (input member : Closing.Input)
    (args : Array (Arg .impure)) (code : Name → Value)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  AccumulatorWrapperRootsUnder init program runtime ids globals frame input member args code
    applyClosure (fun _ _ _ => True)

/-- Every forwarded value in an accumulator call is a reached root.
The return-loop proof checks the initial accumulator separately. -/
theorem AccumulatorPaths.roots
    {init : ForwardScalars} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {frame : List FVarId}
    {input member : Closing.Input} {args : Array (Arg .impure)} {code : Name → Value}
    {spines : List (FVarId × List Nat)} {room : Nat}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : AccumulatorPaths true init program runtime ids globals frame input member
      args code spines room applyClosure)
    (fits : 1 + room < 2 ^ 31) :
    AccumulatorRuns init program runtime ids globals frame input member
      args code applyClosure := by
  intro arguments state start result body vs typed bound order _ exec _ _ roots
  have paths : ParameterPaths true spines state member.declaration.params.toList vs := by
    intro p v z is _
    exact roots.blocks (List.mem_append_left _ (List.of_mem_zip z).2)
  intro allocation memory params reached
  exact ClosureReachedRun.of_callRun
    (refines arguments state start result body vs typed bound order
      roots.argumentsReady (reached.countsFit fits) paths exec)
    allocation memory params reached

end CertiLean.EndToEnd
