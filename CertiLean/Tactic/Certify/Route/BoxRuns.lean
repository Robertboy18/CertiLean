/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.LayoutReads
public import CertiLean.Tactic.Certify.Route.Images
import all CertiLean.Tactic.Certify.Route.FieldSwitch
import all CertiLean.Tactic.Certify.Route.ScalarPath

/-! # Projected tag tests at a direct or forwarded entry point

A wrapper can forward its last parameter to a unary worker. Prove
that the real worker belongs to the closed module, bind the argument
in its fresh frame and execute its code. Any other parameter can vary
freely at its declared generated type.
-/

@[expose] public section
namespace CertiLean.EndToEnd.ProjectTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Runtime (Scalar State Heap)
open CertiLean.Simulation.Concrete.Heap
open Closing Closing.Input

/-- The wrapper calls a unary worker with exactly the selected object
and returns the local bound by the worker call. -/
def forwards (worker : Name) (x : FVarId) : Code .impure → Prop
  | .let l (.return y) => l.value = .fap worker #[.fvar x] ∧ y = l.fvarId
  | _ => False

inductive Entry (P : List (Decl .impure)) (path : Path) (scalar : Scalar) (x : FVarId)
    (code : Code .impure) : Prop where
  | direct (read : check scalar path x code)
  | forward (worker : Decl .impure) (param : Param .impure) (body : Code .impure)
      (member : worker ∈ P) (params : worker.params.toList = [param])
      (definition : worker.value = .code body) (link : forwards worker.name x code)
      (read : check scalar path param.fvarId body)

private theorem Entry.run {P path scalar x code s v}
    (entry : Entry P path scalar x code)
    (found : State.read s x = some v) (read : reads s.heap path v = true)
    (bounded : TagImage.bounded path.layout = true) (small : Bool) :
    ∃ t, Exec (Runtime.model ((Source.Model.primsAt small).closeCalls P)) .empty s code
      (.returned (.scalar scalar) t) := by
  let p := Source.Model.primsAt small
  cases entry with
  | direct ok => exact ProjectTest.run found read bounded ok (p.closeCalls P) rfl rfl
  | forward worker param body member params definition link ok =>
    unfold forwards at link
    split at link <;> try contradiction
    rename_i l y
    obtain ⟨rhs, rfl⟩ := link
    let first := (Source.Model.enter s).write param.fvarId v
    have arg : first.read param.fvarId = some v := Source.Model.read_write_same ..
    obtain ⟨t, done⟩ := ProjectTest.run arg read bounded ok (p.closeCalls P) rfl rfl
    have call : (p.closeCalls P).call worker.name [v] s
        (Source.Model.leave s t) (.scalar scalar) := by
      refine Source.closedCall_body (rt := Runtime.model (p.withPartialApply
        (GlobalInfo.ofDecls P))) member definition (s₀ := first) ?_ done
      rw [params]
      rfl
    have evaluated : EvalLet (Runtime.model (p.closeCalls P)) s l.type l.value
        (Source.Model.leave s t) (.scalar scalar) := by
      rw [rhs]
      exact .fullApply (.cons (.fvar found) .nil) call
    exact ⟨_, .letStep evaluated (.return (Source.Model.read_write_same ..))⟩

/-- The signature is checked even for parameters not read by the body. -/
structure Frame (i : Input) (ps : List (Param .impure)) (last : Param .impure)
    (slots : Mixed.Slots) : Prop where
  params : i.declaration.params.toList = ps ++ [last]
  arity : slots.length = ps.length
  sig : Mixed.signature i (slots ++ [none])

private theorem bindLast (ps : List (Param .impure)) (last : Param .impure)
    {front : List SourceValue} (len : front.length = ps.length) (v : SourceValue)
    (p : Runtime.Primitives) (s : State) :
    ∃ first, bindParams (Runtime.model p) (ps ++ [last]) (front ++ [v]) s = some first ∧
      first.heap = s.heap ∧ first.read last.fvarId = some v := by
  induction ps generalizing s front with
  | nil =>
    cases front <;> try contradiction
    exact ⟨_, rfl, rfl, Source.Model.read_write_same ..⟩
  | cons param ps ih =>
    cases front with
    | nil => contradiction
    | cons y ys => exact ih (Nat.succ.inj len) (s.write param.fvarId y)

/-- The execution guarantee observes exactly the fields used by the test. -/
def Rep (i : Input) (need : RouteNeeds) (path : Path) (ps : List (Param .impure))
    (x : ClightCall i.program i.treeRuntime) : Prop :=
  ∃ (s : State) (front : List SourceValue), ∃ v reserved a,
    front.length = ps.length ∧ reads s.heap path v = true ∧
    ParametersTyped i.declaration.params.toList (front ++ [v]) ∧
    BuiltMemory need (fun _ => .undefined) i.program (fun _ _ _ => True)
      reserved a s x.memory ∧
    a.ArgumentsRelation (nonvoidEntries i.declaration.params.toList (front ++ [v])) x.arguments ∧
    ArgumentsCasted i.program i.treeRuntime x.memory (i.function.parameters.map Prod.snd) x.arguments

private theorem fromImage (i : Input) (need : RouteNeeds) (path : Path)
    {ps last slots} (frame : Frame i ps last slots)
    (initial : Memory.State) {image : HeapImage} {root : ImageValue}
    (complete : image.WellFormed) (rootOk : root.WellFormed image.length)
    (read : reads image.source.heap path root.source = true) :
    ∃ args, Rep i need path ps ⟨args, (image.target initial).1, .stop⟩ := by
  let input : ImageArguments := ⟨image, [root], complete,
    fun w mem => by cases List.mem_singleton.mp mem; exact rootOk⟩
  let m := (image.target initial).1
  obtain ⟨a, boundary, scalar, values, _⟩ :=
    CertiLean.Simulation.Concrete.Heap.HeapBoundary.of_heapImage Field.ids image complete
      initial (headroom := 0) (by decide)
  obtain ⟨typed, args, related, cast⟩ := frame.sig.arguments (program := i.program)
    (runtime := i.treeRuntime) (memory := m) (allocation := a)
    (args := List.replicate slots.length (.tagged 0) ++ [root.source])
    (by simp [frame.params, frame.arity]) (by
      intro x h
      rcases List.mem_append.mp h with zeroes | singleton
      · cases (List.mem_replicate.mp zeroes).2
        exact Field.zero _
      · cases List.mem_singleton.mp singleton
        exact ⟨by cases root <;> trivial, _, values root rootOk⟩)
  obtain ⟨front, size, eq⟩ := Field.injected slots root.source
  rw [eq] at typed related
  exact ⟨args, image.source, front, root.source, _, a, size.trans frame.arity,
    read, typed, ⟨HeapBoundary.imageHeld (inputs := input) (initial := initial)
      boundary scalar need _ _, trivial⟩, related, cast⟩

/-- A complete caller image witnesses coverage. At an actual call
only the used fields and the ordinary memory contract are required. -/
noncomputable def inputs (i : Input) (need : RouteNeeds) (path : Path) (ok : valid path = true)
    {ps last slots} (frame : Frame i ps last slots) :
    Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ := Rep i need path ps
  covers _ := by
    obtain ⟨complete, rootOk, read⟩ := witness ok
    obtain ⟨_, rep⟩ := fromImage i need path frame Memory.empty complete rootOk read
    exact ⟨_, rep⟩

/-- Supply any complete constructor image for the last argument, with
ordinary typed representatives for the unused leading arguments. -/
theorem inputs_of_complete (i : Input) (need : RouteNeeds) (path : Path) (ok : valid path = true)
    {ps last slots} (frame : Frame i ps last slots)
    (initial : Memory.State) {image : HeapImage} {root : ImageValue}
    (complete : image.WellFormed) (rootOk : root.WellFormed image.length)
    (source : Complete image.source.heap path root.source) :
    ∃ args, (inputs i need path ok frame).Rep () ⟨args, (image.target initial).1, .stop⟩ :=
  fromImage i need path frame initial complete rootOk source.reads

/-- Every typed call obeying the projected observations terminates.
Use the existing counted refinement with the actual small-tag mode. -/
theorem total (i : Input) (graph : Mixed.Closed i)
    (need : RouteNeeds) (P : List (Decl .impure)) (small : Bool)
    (claim : HeaderRouteModuleCallRefines need i.program P i.function i.declaration i.code
      .none small [])
    (ps : List (Param .impure)) (last : Param .impure) (slots : Mixed.Slots)
    (frame : Frame i ps last slots) {B : Type} (enc : B → Scalar)
    (inj : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b')
    (result : B) (path : Path) (ok : valid path = true)
    (entry : Entry P path (enc result) last.fvarId i.code) :
    TotalCorrect (clightSystem i.program i.treeRuntime i.function)
      ((inputs i need path ok frame).atCalls fun _ _ h => h)
      (clightOutputs i.program i.treeRuntime (fun b => scalarValue (enc b)) inj)
      (fun _ => result) := by
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightSystem_deterministic_of_externalCallsClosed closed
      (graph.functional Field.ids) member hx.2) ?_
  rintro _ x ⟨⟨s, front, v, reserved, a, len, read, typed, memory, related, cast⟩, hk⟩
  let p := (Source.Model.primsAt small).closeCalls P
  obtain ⟨first, bound, heap, found⟩ :=
    bindLast ps last len v p (Source.Model.enter s)
  change first.heap = s.heap at heap
  rw [← heap] at read
  rw [← frame.params] at bound
  have fits : TagImage.bounded path.layout = true := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨t, run⟩ := entry.run found read fits small
  have runs := RouteModuleCallRefinesOver.builtRuns (claim _ (Field.runtime i.program))
    (fun _ => .undefined)
  obtain ⟨value, finalMemory, _, traces, steps, _, _, _, _, valueRel, _⟩ :=
    runs (front ++ [v]) s first _ t typed bound run reserved a x.memory x.arguments
      memory related cast i.function (ClightSemantics.emptyLocalEnvironment _)
      (fun _ => none) .stop .one
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨value, clightSystem_ends_of_externalCallsSteps closed hk
    (.internal (.calling (continuation := .stop) member
      (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    valueRel.eq_scalarValue⟩

end CertiLean.EndToEnd.ProjectTest
