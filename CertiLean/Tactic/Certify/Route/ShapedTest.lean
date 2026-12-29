/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.Shaped.Module
public import CertiLean.Tactic.Certify.Route.BoxRuns
public import CertiLean.Tactic.Certify.Route.FieldSwitch
import all CertiLean.Tactic.Certify.Route.BoxRuns
import all CertiLean.Tactic.Certify.Route.FieldSwitch
import all CertiLean.Tactic.Certify.Route.ScalarPath

/-! # Projected tests with constructor shapes and field claims

The source branch fixes the observations made by the test. The
represented caller must also satisfy the constructor layouts and
field claims of the selected refinement. Check them all against one
actual image to prove that every branch has a caller.
-/

@[expose] public section
namespace CertiLean.EndToEnd.ProjectTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Runtime (Scalar State Heap)
open CertiLean.Simulation.Concrete.Heap
open Closing Closing.Input

/-- Check a constructor layout against the tag and payload in a heap. -/
def shaped (heap : Heap) (v : SourceValue) : ObjectShape → Bool
  | .constructor layouts => match v with
    | .tagged n => decide (n < UInt32.size)
    | .heap a => (heap a).any fun obj => match obj.payload with
      | .constructor fields words bytes =>
        decide (⟨obj.header.tag, fields.length, words.length, bytes.length⟩ ∈ layouts)
      | _ => false
    | _ => false
  | _ => false

private theorem holds {heap v shape} (ok : shaped heap v shape = true) :
    ObjectShape.Holds heap shape v := by
  cases shape <;> try contradiction
  simp only [shaped] at ok
  cases v <;> try contradiction
  · exact .constructorTagged _ _ (of_decide_eq_true ok)
  · simp only [Option.any_eq_true] at ok
    obtain ⟨obj, get, has⟩ := ok
    split at has <;> try contradiction
    rename_i fields words bytes payload
    exact .constructorHeap _ _ _ get _ (of_decide_eq_true has)
      ⟨rfl, _, _, _, payload, rfl, rfl, rfl⟩

/-- Reach the object whose layout must hold for a field claim. -/
def follows (heap : Heap) (shape : ObjectShape) : List Nat → SourceValue → Bool
  | [], v => shaped heap v shape
  | slot :: rest, v => (TagImage.field? heap slot v).any (follows heap shape rest)

private theorem claims {heap shape slots v} (ok : follows heap shape slots v = true) :
    PathShaped heap shape slots v := by
  induction slots generalizing v with
  | nil => exact holds ok
  | cons slot rest ih =>
    simp only [follows, Option.any_eq_true] at ok
    obtain ⟨w, observed, ok⟩ := ok
    unfold TagImage.field? at observed
    split at observed <;> try contradiction
    obtain ⟨obj, get, payload⟩ := Option.bind_eq_some_iff.mp observed
    split at payload <;> try contradiction
    rename_i fields words bytes body
    exact PathShaped.field get body payload (ih ok)

/-- Every requirement on the final argument must hold simultaneously. -/
def ready (ctx : ShapeContext) (fields : ClaimContext) (x : FVarId) (path : Path) : Bool :=
  let (image, v) := sample path
  valid path && (ctx x).all (shaped image.source.heap v.source) &&
    (fields x).all fun pair => follows image.source.heap pair.2 pair.1 v.source

private theorem ready_sound {ctx fields x path} (ok : ready ctx fields x path = true) :
    valid path = true ∧
      Shaped (sample path).1.source.heap (ctx x) (sample path).2.source ∧
      Claimed (sample path).1.source.heap (fields x) (sample path).2.source := by
  simp only [ready, Bool.and_eq_true, Option.all_eq_true, List.all_eq_true] at ok
  exact ⟨ok.1.1, fun _ eq => holds (ok.1.2 _ eq), fun _ _ h => claims (ok.2 _ h)⟩

/-- The shape and field context describe the last argument only. -/
def ShapedRep (i : Input) (path : Path) (ctx : ShapeContext) (fields : ClaimContext)
    (ps : List (Param .impure)) (last : Param .impure)
    (x : ClightCall i.program i.treeRuntime) : Prop :=
  ∃ (s : State) (front : List SourceValue), ∃ v reserved a,
    front.length = ps.length ∧ reads s.heap path v = true ∧
    Shaped s.heap (ctx last.fvarId) v ∧ Claimed s.heap (fields last.fvarId) v ∧
    ParametersTyped i.declaration.params.toList (front ++ [v]) ∧
    AllocationStateRelation Field.ids reserved a s x.memory ∧ ScalarHeapReady a s x.memory ∧
    (∀ block, reserved block → x.memory.validBlock block) ∧
    a.ArgumentsRelation (front ++ [v]) x.arguments ∧
    ArgumentsCasted i.program i.treeRuntime x.memory (i.function.parameters.map Prod.snd) x.arguments

private theorem shapedImage (i : Input) (path : Path)
    {ctx fields ps last slots} (frame : Field.Frame i ctx fields ps last slots)
    (initial : Memory.State) {image : HeapImage} {root : ImageValue}
    (complete : image.WellFormed) (rootOk : root.WellFormed image.length)
    (read : reads image.source.heap path root.source = true)
    (shape : Shaped image.source.heap (ctx last.fvarId) root.source)
    (claimed : Claimed image.source.heap (fields last.fvarId) root.source) :
    ∃ args, ShapedRep i path ctx fields ps last ⟨args, (image.target initial).1, .stop⟩ := by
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
  have live : ∀ q ∈ ps, q.type.isVoid = false := by
    have idle := frame.ignored
    clear frame size
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨ok, _, _, rest⟩ := idle
      exact List.forall_mem_cons.mpr ⟨ok, ih rest⟩
  rw [nonvoidEntries_of_nonvoid (by
    intro p mem
    rw [frame.params, List.mem_append, List.mem_singleton] at mem
    rcases mem with h | rfl
    · exact live _ h
    · exact frame.live)] at related
  exact ⟨args, image.source, front, root.source, _, a, size.trans frame.arity,
    read, shape, claimed, typed, boundary.relation, scalar,
    by rintro _ ⟨_, _, h⟩; contradiction, related, cast⟩

/-- Represent the tested bytes and tags under the checked entry layouts.
The remaining arguments range over their ordinary generated types. -/
noncomputable def shapedInputs (i : Input) (path : Path)
    {ctx fields ps last slots} (frame : Field.Frame i ctx fields ps last slots)
    (ok : ready ctx fields last.fvarId path = true) :
    Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ := ShapedRep i path ctx fields ps last
  covers _ := by
    obtain ⟨valid, shape, claimed⟩ := ready_sound ok
    obtain ⟨complete, rootOk, read⟩ := witness valid
    obtain ⟨_, rep⟩ := shapedImage i path frame Memory.empty complete rootOk read shape claimed
    exact ⟨_, rep⟩

/-- Every complete image with the checked layouts and field claims can
supply the last argument, over any initial caller memory. -/
theorem shapedInputs_of_complete (i : Input) (path : Path)
    {ctx fields ps last slots} (frame : Field.Frame i ctx fields ps last slots)
    (ok : ready ctx fields last.fvarId path = true)
    (initial : Memory.State) {image : HeapImage} {root : ImageValue}
    (complete : image.WellFormed) (rootOk : root.WellFormed image.length)
    (source : Complete image.source.heap path root.source)
    (shape : Shaped image.source.heap (ctx last.fvarId) root.source)
    (claimed : Claimed image.source.heap (fields last.fvarId) root.source) :
    ∃ args, (shapedInputs i path frame ok).Rep () ⟨args, (image.target initial).1, .stop⟩ :=
  shapedImage i path frame initial complete rootOk source.reads shape claimed

/-- Preserve the whole module when the refinement has no field claims. -/
theorem withModule (i : Input) (ctx : ShapeContext) (inline : i.inlineClosure = true)
    (members : List (Decl .impure))
    (runs : ShapedModuleCallRefines (i.headerProgram inline) (i.headerRuntime inline) Field.ids
      Source.Model.prims ctx members i.function i.declaration i.code) :
    ScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) Field.ids
      Source.Model.prims ctx (fun _ => []) members i.function i.declaration i.code := by
  intro args s e t r typed shape _ bound exec reserved a memory values f env te k trace
    rel _ valid arguments casts
  exact runs args s e t r typed shape bound exec reserved a memory values f env te k trace
    rel valid arguments casts

/-- Preserve all field claims when the original refinement has no scalar reads. -/
theorem withFields (i : Input) (ctx : ShapeContext) (fields : ClaimContext)
    (inline : i.inlineClosure = true)
    (runs : FieldShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) Field.ids
      Source.Model.prims ctx fields i.function i.declaration i.code) :
    ScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) Field.ids
      Source.Model.prims ctx fields [i.declaration] i.function i.declaration i.code := by
  intro args s e t r typed shape claimed bound exec reserved a memory values f env te k trace
    rel _ valid arguments casts
  exact runs args s e t r typed shape claimed bound exec reserved a memory values f env te k trace
    rel valid arguments casts

/-- Direct or forwarded tests with the scalar refinement and its actual
callee list. All input shape and field obligations are discharged. -/
theorem shapedTotal (i : Input) (graph : Mixed.Closed i)
    (ctx : ShapeContext) (fields : ClaimContext) (inline : i.inlineClosure = true)
    (members : List (Decl .impure))
    (runs : ScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) Field.ids
      Source.Model.prims ctx fields members i.function i.declaration i.code)
    (ps : List (Param .impure)) (last : Param .impure) (slots : Mixed.Slots)
    (frame : Field.Frame i ctx fields ps last slots) {B : Type} (enc : B → Scalar)
    (inj : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b')
    (result : B) (path : Path) (ok : ready ctx fields last.fvarId path = true)
    (entry : Entry members path (enc result) last.fvarId i.code) :
    TotalCorrect (clightSystem i.program i.treeRuntime i.function)
      ((shapedInputs i path frame ok).atCalls fun _ _ h => h)
      (clightOutputs i.program i.treeRuntime (fun b => scalarValue (enc b)) inj)
      (fun _ => result) := by
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightSystem_deterministic_of_externalCallsClosed closed
      (graph.functional Field.ids) member hx.2) ?_
  rintro _ x ⟨⟨s, front, v, reserved, a, len, read, shape, claimed, typed, relation, scalar,
    valid, args, casts⟩, hk⟩
  have loaded : ScalarShapedCallRefines i.program i.treeRuntime Field.ids Source.Model.prims ctx
      fields members i.function i.declaration i.code := by
    unfold Closing.Input.treeRuntime
    rw [i.program_eq_headerProgram inline]
    exact runs
  obtain ⟨first, bound, found, heap, shapes, fieldsOk⟩ := Field.prepare frame.ignored len
    (Source.Model.prims.closeCalls members) (Source.Model.enter s) last v
  change first.heap = s.heap at heap
  rw [← heap] at read
  rw [← frame.params] at bound shapes fieldsOk
  have fits : TagImage.bounded path.layout = true :=
    (Bool.and_eq_true_iff.mp (ready_sound ok).1).2
  obtain ⟨t, run⟩ := entry.run found read fits false
  obtain ⟨value, _, _, _, steps, _, _, _, valueRel, _⟩ :=
    loaded (front ++ [v]) s first t _ typed (shapes shape) (fieldsOk claimed) bound run
      reserved a x.memory x.arguments i.function (ClightSemantics.emptyLocalEnvironment _)
      (fun _ => none) .stop .one relation scalar valid args casts
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨value, clightSystem_ends_of_externalCallsSteps closed hk
    (.internal (.calling (continuation := .stop) member
      (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    valueRel.eq_scalarValue⟩

end CertiLean.EndToEnd.ProjectTest
