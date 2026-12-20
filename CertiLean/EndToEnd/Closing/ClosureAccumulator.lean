/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureResult
import CertiLean.EndToEnd.Closing.ClosureRootsReached
import CertiLean.EndToEnd.Closing.ClosureTailsHeader
import CertiLean.Simulation.Concrete.Closure.ReturnLoop

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Induct over terminating source calls. Each iteration binds the owned
arguments in a new frame, while retaining the caller's values separately.
The restart condition supplies entry room at each recursive call. -/
theorem returnLoop_call {loop : ReturnLoop} {body : Code .impure}
    {globals : GlobalInfo}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (effects : ReturnLoop.Effects
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
    (defined : loop.decl.value = .code body)
    (localName : loop.decl.name ∉ Source.primNames)
    (distinct : (loop.decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (path : loop.Path (loop.decl.params.toList.map Param.fvarId) [] loop.acc loop.entry body)
    (restrict : Closing.SelfTailCallsFrom applyClosure globals loop.decl body
      (Closing.HeapCountsFit loop.entry))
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
  intro _ frame ready spined fits
  have restricted := restrict R closed args state entry result final
    (fun _ _ _ => Simulation.Concrete.Heap.ParametersShaped.unclaimed _ _ _ fun _ _ => rfl)
    ready.2.1 binding run
  obtain ⟨values, heap, cursor, _⟩ := keptArguments_of_bindParams (primitives := prim)
    (fun _ => true) distinct binding
  erw [keptArguments_true, List.filter_eq_self.mpr (fun _ _ => rfl)] at values
  have locals : ReturnFrame frame (loop.decl.params.toList.map Param.fvarId) []
      loop.acc loop.entry entry := by
    have owned : CertiLean.Runtime.ArgumentsReady (show List CertiLean.Runtime.Value from args) state true :=
      ⟨ready.1.sub (List.sublist_append_left (show List CertiLean.Runtime.Value from args) frame).count_le, ready.2⟩
    refine ⟨.of_arguments ?_, ?_, fits.of_heap_eq heap, ?_⟩
    · erw [values]
      exact owned.of_heap_eq heap cursor
    · erw [values]
      exact ready.1.of_heap_eq heap cursor
    · intro mem
      exact LiveSpines.of_enter (primitives := prim) (borrowed := []) distinct spined binding
        loop.acc [] (List.mem_singleton_self _) (.inl mem)
  obtain ⟨returned, count, tag⟩ := path prim
    (fun n as s u r => R n as s u r ∧ Closing.HeapCountsFit loop.entry s.heap)
    effects (fun _ _ _ _ _ h => ⟨ih _ _ _ _ _ h.1, h.2⟩) frame entry final result locals restricted
  exact ⟨returned.of_heap_eq rfl rfl, count.of_heap_eq rfl, tag.of_heap_eq (by rfl)⟩

/-- An accumulator wrapper only needs input conditions. The combined list
contains the forwarded values and one reference per retained caller local.
The entry room covers a full iteration and the branch after the call. -/
def AccumulatorWrapperRefines (init : ForwardScalars) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (frame : List FVarId) (input member : Closing.Input)
    (args : Array (Arg .impure)) (code : Name → Value) (spines : List (FVarId × List Nat))
    (entry : Nat)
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
    CountsFit entry state →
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

/-- Discharge the wrapper's source return condition using an accumulator
path. The scalar initializer supplies the first constructor tag, so no
assumption on the result of the loop appears in the final claim. The path
and the self tail calls start at any room `start` that covers the wrapper's
room and the budget of its branch. -/
theorem CaseWrapperRefines.accumulator
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {code : Name → Value}
    {frame : List FVarId} {budget : Nat} {input member : Closing.Input}
    {args : Array (Arg .impure)} {keep : Param .impure → Bool}
    {spines : List (FVarId × List Nat)} {room start : Nat}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {d : LetDecl .impure} {info : CtorInfo} {fields : Array (Arg .impure)}
    {value : d.value = .ctor info fields} {scalar : info.isScalar = true}
    (wrapper : CaseWrapperRefines (.step d info fields value scalar .done) program runtime ids
      globals frame budget input member args code keep (fun _ => false) (fun _ => false) spines
      room true applyClosure)
    (ready : member.LineCalleeReady)
    (applications : CountedApplicationsRefine runtime ids code applyClosure 0)
    (keeps : CertiLean.Runtime.ApplicationsKeepReady applyClosure)
    (shapes : ApplicationsKeepFrameShapes applyClosure)
    (counts : ApplicationsKeepCounts applyClosure)
    (restrict : Closing.SelfTailCallsFrom applyClosure globals member.declaration member.code
      (Closing.HeapCountsFit start))
    (acc : FVarId) (enough : room + budget ≤ start)
    (arity : member.declaration.params.toList.length = args.toList.length)
    (fit : info.cidx < UInt32.size)
    (passed : spinesPassed [(acc, [])] [(d.fvarId, [])] [d.fvarId]
      member.declaration.params.toList args.toList = true)
    (path : ReturnLoop.Path ⟨member.declaration, acc, start, budget⟩
      (member.declaration.params.toList.map Param.fvarId) [] acc start member.code) :
    AccumulatorWrapperRefines (.step d info fields value scalar .done) program runtime ids globals
      frame input member args code spines start applyClosure := by
  intro arguments state entry result final vs typed bound order joint fits spined exec
  let initial := entry.write d.fvarId (.tagged info.cidx)
  let prim := (Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals
  let loop : ReturnLoop := ⟨member.declaration, acc, start, budget⟩
  have noneKept := keptNone (arity.trans (Source.Readback.evalArgs?_sound order).length_eq.symm)
  have pre : ClosureEntryPre member.declaration.params.toList keep (fun _ => false)
      (fun _ => false) spines room true vs state := by
    refine ⟨⟨joint.1.sub ?_, joint.2⟩, fits.mono (Nat.le_trans (Nat.le_add_right _ _) enough), ?_, ?_,
      spined⟩
    · intro val
      exact Nat.le_trans ((keptArguments_sublist keep _ vs).count_le val)
        ((List.sublist_append_left vs (frame.filterMap initial.read)).count_le val)
    · simp [noneKept]
    · simp [CertiLean.Runtime.SharedValues, noneKept]
  refine wrapper arguments state entry result final vs typed bound order pre ?_ exec
  intro t v call
  have effects : ReturnLoop.Effects prim :=
    ⟨keeps, shapes, counts, (fun {_ _ _ _ _} step => (applications _ _ _ _ _ step).1),
      (fun step => step), fun _ => ⟨fun _ _ _ _ _ step => step, fun _ _ _ _ _ step => step⟩⟩
  have ih := returnLoop_call (loop := loop) effects ready.value ready.notExtern
    ready.parametersNodup path restrict call
  have live : LiveSpines [(d.fvarId, [])] [d.fvarId] [] initial := by
    intro x is mem _ val read
    cases List.mem_singleton.mp mem
    cases Option.some.inj (read.symm.trans (CertiLean.Runtime.State.read_write_self _ _ _))
    exact .tagged _ fit
  have tag : ParametersSpines [(acc, [])] initial member.declaration.params.toList vs :=
    .of_spinesPassed live (Source.Readback.evalArgs?_sound order) passed
  have heap : entry.heap = state.heap ∧ entry.next = state.next :=
    CertiLean.Runtime.State.heap_next_of_bindParams (state := Source.Model.enter state) bound
  obtain ⟨owned, count, root⟩ := ih rfl (frame.filterMap initial.read)
    (joint.of_heap_eq heap.1 heap.2) tag (fits.of_heap_eq heap.1)
  have reads : t.read = initial.read := by
    rcases Source.closedCall_cases (rt := CertiLean.Runtime.model prim) (P := [member.declaration])
      (prim := prim.call) (enter := Source.Model.enter) (leave := Source.Model.leave) call with
      primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact absurd (Source.Model.Prim.mem_primNames primitive) ready.notExtern
    · rfl
  exact ⟨by rw [reads]; exact owned, count, root.objectTag⟩

/-- A restart that reserves room for both the body and its caller also
meets the smaller restart budget of the existing body certificate. -/
theorem Closing.SelfTailCallsFrom.dropBudget
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {globals : GlobalInfo} {decl : Decl .impure} {body : Code .impure} {room extra : Nat}
    (more : Closing.SelfTailCallsFrom applyClosure globals decl body (Closing.HeapCountsFit (room + extra))) :
    Closing.SelfTailCallsFrom applyClosure globals decl body (Closing.HeapCountsFit room) := by
  intro R closed args state entry result final shape below bound exec
  let rt := CertiLean.Runtime.model
    ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
  exact Source.exec_mono
    (rt := Source.withCall rt fun n vs s t v => R n vs s t v ∧ Closing.HeapCountsFit (room + extra) s.heap)
    (c := fun n vs s t v => R n vs s t v ∧ Closing.HeapCountsFit room s.heap)
    (fun _ _ s _ _ h => ⟨h.1, CountsFit.mono (source := s) h.2 (Nat.le_add_right room extra)⟩)
    (more R closed args state entry result final shape below bound exec)

/-- On a reached heap the roots include the caller's frame. The caller
still proves the spines used by the recursive descent. -/
def AccumulatorWrapperRootsRefines (init : ForwardScalars) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (frame : List FVarId) (input member : Closing.Input)
    (args : Array (Arg .impure)) (code : Name → Value) (spines : List (FVarId × List Nat))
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
    ParametersSpines spines state member.declaration.params.toList forwarded →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClosureRootsRun program runtime ids code true input.function
      (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments)
      (forwarded ++ frame.filterMap (init.frame entryState).read) state
      (Source.Model.leave state bodyState) result

/-- Allocation histories account for the caller's retained roots as well
as the forwarded values. The count bound covers both the recursive body
and the operations on its result. -/
theorem AccumulatorWrapperRefines.roots
    {init : ForwardScalars} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {frame : List FVarId}
    {input member : Closing.Input} {args : Array (Arg .impure)} {code : Name → Value}
    {spines : List (FVarId × List Nat)} {entry : Nat}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : AccumulatorWrapperRefines init program runtime ids globals frame input member
      args code spines entry applyClosure)
    (fits : 1 + entry < 2 ^ 31) :
    AccumulatorWrapperRootsRefines init program runtime ids globals frame input member
      args code spines applyClosure := by
  intro arguments state boundState result body vs typed bound evaluated spined exec
  apply ClosureRootsRun.of_ready
  intro ready allocation memory params reached
  exact ClosureReachedRun.of_callRun
    (refines arguments state boundState result body vs typed bound evaluated
      ready (reached.countsFit fits) spined exec)
    allocation memory params reached

end CertiLean.EndToEnd
