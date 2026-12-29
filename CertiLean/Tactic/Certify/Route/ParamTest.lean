/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.ShapedTest
import all CertiLean.Tactic.Certify.Route.ShapedTest
import all CertiLean.Tactic.Certify.Route.FieldSwitch

/-! # Constructor tests with a scalar argument

The object and scalar may be supplied in either order. A byte parameter
can first select an arm. Inside a test of the object the parameter itself
can be returned, provided no intermediate projection has overwritten it.
The source and C executions use the same two input values.
-/

@[expose] public section
namespace CertiLean.EndToEnd.ProjectTest.Parameter
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Runtime (Scalar State Heap)
open CertiLean.Simulation.Concrete.Heap
open Closing Closing.Input

/-- The same permutation is applied to the formal parameters, the
generated signature and the source values. -/
def pair {α : Type} (first : Bool) (obj scalar : α) : List α :=
  if first then [scalar, obj] else [obj, scalar]

structure Frame (i : Input) (ctx : ShapeContext) (fields : ClaimContext)
    (x y : Param .impure) (first : Bool) : Prop where
  params : i.declaration.params.toList = pair first x y
  different : (x.fvarId.name == y.fvarId.name) = false
  obj : x.type.isVoid = false
  scalar : y.type.isVoid = false
  shape : ctx y.fvarId = none
  empty : fields y.fvarId = []

variable {i : Input} {ctx : ShapeContext} {fields : ClaimContext}
  {x y : Param .impure} {first : Bool}

/-- Keep the specified scalar through all the bindings at entry. -/
private theorem Frame.prepare (frame : Frame i ctx fields x y first)
    {s : State} {v : SourceValue} (shape : Shaped s.heap (ctx x.fvarId) v)
    (claims : Claimed s.heap (fields x.fvarId) v) (source : Scalar) (p : Runtime.Primitives) :
    ∃ entry, bindParams (Runtime.model p) i.declaration.params.toList
        (pair first v (.scalar source)) (Source.Model.enter s) = some entry ∧
      entry.read x.fvarId = some v ∧ entry.read y.fvarId = some (.scalar source) ∧
      entry.heap = s.heap ∧
      ParametersShaped ctx s.heap i.declaration.params.toList (pair first v (.scalar source)) ∧
      ParametersClaimed fields s.heap i.declaration.params.toList (pair first v (.scalar source)) := by
  have distinct : x.fvarId.name ≠ y.fvarId.name := by simpa using frame.different
  have unshaped : Shaped s.heap (ctx y.fvarId) (.scalar source) := by
    rw [frame.shape]
    exact .none _ _
  have unclaimed : Claimed s.heap (fields y.fvarId) (.scalar source) := by
    rw [frame.empty]
    exact fun _ _ m => nomatch m
  rw [frame.params]
  let start := Source.Model.enter s
  cases first
  · refine ⟨(start.write x.fvarId v).write y.fvarId (.scalar source), rfl, ?_,
      Source.Model.read_write_same .., rfl, ⟨shape, unshaped, trivial⟩, claims, unclaimed, trivial⟩
    simp [State.read_write, distinct]
  · refine ⟨(start.write y.fvarId (.scalar source)).write x.fvarId v, rfl,
      Source.Model.read_write_same .., ?_, rfl, ⟨unshaped, shape, trivial⟩, unclaimed, claims, trivial⟩
    simp [State.read_write, Ne.symm distinct]

def Rep (i : Input) (ctx : ShapeContext) (fields : ClaimContext) (x : Param .impure)
    (first : Bool) (path : Path) (source : Scalar) (call : ClightCall i.program i.treeRuntime) : Prop :=
  ∃ s : State, ∃ v reserved a, reads s.heap path v = true ∧
    Shaped s.heap (ctx x.fvarId) v ∧ Claimed s.heap (fields x.fvarId) v ∧
    ParametersTyped i.declaration.params.toList (pair first v (.scalar source)) ∧
    AllocationStateRelation Field.ids reserved a s call.memory ∧ ScalarHeapReady a s call.memory ∧
    (∀ block, reserved block → call.memory.validBlock block) ∧
    a.ArgumentsRelation (pair first v (.scalar source)) call.arguments ∧
    ArgumentsCasted i.program i.treeRuntime call.memory (i.function.parameters.map Prod.snd)
      call.arguments

/-- Any matching caller image can be paired with the specified scalar.
In particular the coverage witness needs no assumptions about the heap. -/
theorem Frame.of_image (frame : Frame i ctx fields x y first)
    {path : Path} {source : Scalar} (sig : Mixed.signature i (pair first none (some source)))
    (initial : Memory.State) {image : HeapImage} {root : ImageValue}
    (complete : image.WellFormed) (rootOk : root.WellFormed image.length)
    (read : reads image.source.heap path root.source = true)
    (shape : Shaped image.source.heap (ctx x.fvarId) root.source)
    (claimed : Claimed image.source.heap (fields x.fvarId) root.source) :
    ∃ args, Rep i ctx fields x first path source ⟨args, (image.target initial).1, .stop⟩ := by
  let m := (image.target initial).1
  obtain ⟨a, boundary, scalar, values, _⟩ :=
    HeapBoundary.of_heapImage Field.ids image complete initial (headroom := 0) (by decide)
  obtain ⟨typed, args, related, cast⟩ := sig.arguments (program := i.program)
    (runtime := i.treeRuntime) (memory := m) (allocation := a)
    (args := pair first root.source (.tagged 0))
    (by rw [frame.params]; cases first <;> rfl) (by
      intro z member
      have either : z = root.source ∨ z = .tagged 0 := by
        cases first <;> simp [pair, or_comm] at member ⊢ <;> exact member
      rcases either with rfl | rfl
      · exact ⟨by cases root <;> trivial, _, values root rootOk⟩
      · exact Field.zero _)
  have eq : Mixed.inject (pair first none (some source)) (pair first root.source (.tagged 0)) =
      pair first root.source (.scalar source) := by cases first <;> rfl
  rw [eq] at typed related
  rw [nonvoidEntries_of_nonvoid (by
    rw [frame.params]
    cases first <;> simp [pair, frame.obj, frame.scalar])] at related
  exact ⟨args, image.source, root.source, _, a, read, shape, claimed, typed, boundary.relation,
    scalar, by rintro _ ⟨_, _, h⟩; contradiction, related, cast⟩

noncomputable def inputs (i : Input) (path : Path) (source : Scalar)
    (frame : Frame i ctx fields x y first) (sig : Mixed.signature i (pair first none (some source)))
    (ok : ready ctx fields x.fvarId path = true) :
    Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ := Rep i ctx fields x first path source
  covers _ := by
    obtain ⟨valid, shape, claimed⟩ := ready_sound ok
    obtain ⟨complete, rootOk, read⟩ := witness valid
    obtain ⟨_, rep⟩ := frame.of_image sig Memory.empty complete rootOk read shape claimed
    exact ⟨_, rep⟩

/-- A scalar switch can end immediately or proceed to the object test. -/
def terminal : Code .impure → Bool
  | .return _ => true
  | .let l _ => (l.value matches .lit _)
  | _ => false

def branch (saved : Saved) (result : Scalar) (path : Path) (x : FVarId)
    (body : Code .impure) : Prop :=
  if terminal body then leaf saved result body else checkWith saved result path x body

def check (tested : Bool) (x y : FVarId) (source result : Scalar) (path : Path)
    (code : Code .impure) : Prop :=
  let saved := update (fun _ => none) y (some source)
  if tested then
    match source with
    | .uint8 b =>
      match Field.selected? y b.toNat code with
      | some body => branch saved result path x body
      | none => False
    | _ => False
  else branch saved result path x code

private theorem run {tested x y source result path code} {s : State} {v : SourceValue}
    (ok : check tested x y source result path code)
    (found : s.read x = some v) (flag : s.read y = some (.scalar source))
    (read : reads s.heap path v = true) (fits : TagImage.bounded path.layout = true)
    (members : List (Decl .impure)) :
    ∃ t, Exec (Runtime.model (Source.Model.prims.closeCalls members)) .empty s code
      (.returned (.scalar result) t) := by
  let p := Source.Model.prims.closeCalls members
  let saved := update (fun _ => none) y (some source)
  have live : Live saved s := by
    intro z val h
    unfold saved update at h
    split at h <;> try contradiction
    rename_i name
    have eq : z = y := congrArg FVarId.mk name
    rw [eq, ← Option.some.inj h]
    exact flag
  have step {body} (arm : branch saved result path x body) :
      ∃ t, Exec (Runtime.model p) .empty s body (.returned (.scalar result) t) := by
    unfold branch at arm
    split at arm
    · exact leafRun rfl live arm
    · exact runWith live found read fits arm p rfl rfl
  cases tested
  · exact step ok
  · simp only [check, ↓reduceIte] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i b body selected
    obtain ⟨t, ran⟩ := step ok
    exact ⟨t, selectByte flag selected ran⟩

/-- Apply the checked shaped call to a source execution using both
arguments of the signature, with the actual object and scalar values. -/
theorem total (i : Input) (graph : Mixed.Closed i)
    (ctx : ShapeContext) (fields : ClaimContext) (inline : i.inlineClosure = true)
    (members : List (Decl .impure))
    (runs : ScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) Field.ids
      Source.Model.prims ctx fields members i.function i.declaration i.code)
    (x y : Param .impure) (first : Bool) (frame : Frame i ctx fields x y first)
    (source : Scalar) (sig : Mixed.signature i (pair first none (some source)))
    {B : Type} (enc : B → Scalar)
    (inj : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b')
    (result : B) (path : Path) (ok : ready ctx fields x.fvarId path = true)
    (tested : Bool) (entry : check tested x.fvarId y.fvarId source (enc result) path i.code) :
    TotalCorrect (clightSystem i.program i.treeRuntime i.function)
      ((inputs i path source frame sig ok).atCalls fun _ _ h => h)
      (clightOutputs i.program i.treeRuntime (fun b => scalarValue (enc b)) inj)
      (fun _ => result) := by
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightSystem_deterministic_of_externalCallsClosed closed
      (graph.functional Field.ids) member hx.2) ?_
  rintro _ call ⟨⟨s, v, reserved, a, read, shape, claimed, typed, relation, scalar,
    valid, args, casts⟩, hk⟩
  have loaded : ScalarShapedCallRefines i.program i.treeRuntime Field.ids Source.Model.prims ctx
      fields members i.function i.declaration i.code := by
    unfold Closing.Input.treeRuntime
    rw [i.program_eq_headerProgram inline]
    exact runs
  obtain ⟨start, bound, found, flag, heap, shapes, fieldsOk⟩ :=
    frame.prepare shape claimed source (Source.Model.prims.closeCalls members)
  rw [← heap] at read
  have fits : TagImage.bounded path.layout = true :=
    (Bool.and_eq_true_iff.mp (ready_sound ok).1).2
  obtain ⟨t, ran⟩ := run entry found flag read fits members
  obtain ⟨value, _, _, _, steps, _, _, _, valueRel, _⟩ :=
    loaded (pair first v (.scalar source)) s start t _ typed shapes fieldsOk bound ran
      reserved a call.memory call.arguments i.function (ClightSemantics.emptyLocalEnvironment _)
      (fun _ => none) .stop .one relation scalar valid args casts
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨value, clightSystem_ends_of_externalCallsSteps closed hk
    (.internal (.calling (continuation := .stop) member
      (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    valueRel.eq_scalarValue⟩

end CertiLean.EndToEnd.ProjectTest.Parameter
