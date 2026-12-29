/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.ScalarPath
import all CertiLean.Tactic.Certify.Route.ScalarPath
import all CertiLean.EndToEnd.Closing.InitialLayoutReached

/-! # Tag tests after projections

The selected field may itself contain a constructor. A checked path
transports the shape of its final tag back to the parameter's field claim.
Earlier parameters may have any values of their generated types.
-/
@[expose] public section
namespace CertiLean.EndToEnd.Field
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open Closing Closing.Input
open CertiLean.Runtime (Scalar State Heap HeapObject)

open CertiLean.Simulation.Concrete.Heap

/-- Membership and tag bounds in a constructor table. -/
def hasLayout (shape : ObjectShape) (layout : ConstructorLayout) : Bool :=
  match shape with
  | .constructor ls => decide (layout ∈ ls) && decide (layout.tag < UInt32.size)
  | _ => false

private theorem holds {shape layout v heap bytes}
    (ok : hasLayout shape layout = true)
    (read : Reads heap bytes (.tag layout) v) : shape.Holds heap v := by
  cases shape <;> try contradiction
  obtain ⟨mem, small⟩ := Bool.and_eq_true_iff.mp ok
  cases read with
  | immediate => exact .constructorTagged _ _ (of_decide_eq_true small)
  | allocated get matched =>
    exact .constructorHeap _ _ _ get layout (of_decide_eq_true mem) matched

/-- The object indices in a path are also the claim that the shaped
refinement makes about this argument. -/
def Path.slots : Path → List Nat
  | .step _ slot path => slot :: path.slots
  | _ => []

/-- Follow the projections and check the branch of the final discriminant. -/
def Probe (shape : ObjectShape) (scalar : Scalar) :
    Path → FVarId → Code .impure → Prop
  | .tag layout, x, code =>
    hasLayout shape layout = true ∧ (selected? x layout.tag code).bind literal? = some scalar
  | .step _ slot child, x, .let l tail =>
    l.value = .oproj slot x ∧ Probe shape scalar child l.fvarId tail
  | _, _, _ => False

private theorem probeRun {s : State} {v x code scalar path bytes shape}
    (probe : Probe shape scalar path x code) (read : s.read x = some v)
    (view : Reads s.heap bytes path v) (d : Decl .impure) :
    PathShaped s.heap shape path.slots v ∧
      ∃ t, Exec (Runtime.model (Source.Model.prims.closeCalls [d])) .empty s code
        (.returned (.scalar scalar) t) := by
  induction path generalizing s v x code with
  | branch | load => exact False.elim probe
  | tag layout =>
    obtain ⟨ready, ok⟩ := probe
    obtain ⟨body, selected, literal⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨holds ready view, (testRun read view selected (.literal literal) d).2⟩
  | step info slot child ih =>
    cases code <;> try exact False.elim probe
    rename_i l tail
    obtain ⟨rhs, rest⟩ := probe
    cases view with
    | @step _ _ _ _ _ _ _ _ arg get payload field below =>
      obtain ⟨claim, t, execution⟩ := ih rest (Source.Model.read_write_same s l.fvarId arg) below
      refine ⟨PathShaped.field get payload field claim, t,
        Exec.letStep (rt := Runtime.model (Source.Model.prims.closeCalls [d])) (state' := s) (value := arg) ?_ execution⟩
      rw [rhs]
      exact .objectProjection read (Runtime.ObjectProjection.constructor get payload field)

/-- An ignored parameter contributes no shape, path or void position. -/
def Ignored (ctx : ShapeContext) (claims : ClaimContext) : List (Param .impure) → Prop
  | [] => True
  | p :: ps => p.type.isVoid = false ∧ ctx p.fvarId = none ∧ claims p.fvarId = [] ∧
      Ignored ctx claims ps

/-- At the root the shape comes from the parameter. Otherwise it must be the
unique field claim of the parameter, at precisely the path being followed. -/
def Required (ctx : ShapeContext) (claims : ClaimContext) (x : FVarId) (shape : ObjectShape) :
    Path → Prop
  | .tag _ => ctx x = some shape ∧ claims x = []
  | .step _ slot child => ctx x = none ∧ claims x = [(slot :: child.slots, shape)]
  | _ => False

private theorem requirements {ctx claims x shape path heap v}
    (required : Required ctx claims x shape path)
    (actual : PathShaped heap shape path.slots v) :
    Shaped heap (ctx x) v ∧ Claimed heap (claims x) v := by
  cases path <;> try contradiction
  · obtain ⟨value, empty⟩ := required
    rw [value, empty]
    exact ⟨.of_holds actual, fun _ _ h => nomatch h⟩
  · obtain ⟨empty, value⟩ := required
    rw [value, empty]
    refine ⟨.none _ _, ?_⟩
    intro slots expected mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact actual

/-- Bind every leading argument. The value at the last parameter and
the heap needed for its projections are unchanged by this prefix. -/
private theorem prepare {ctx claims ps front}
    (ignore : Ignored ctx claims ps) (size : List.length front = ps.length)
    (p : Runtime.Primitives) (s : State) (last : Param .impure) (v : SourceValue) :
    ∃ entry,
      bindParams (Runtime.model p) (ps ++ [last]) (front ++ [v]) s = some entry ∧
      entry.read last.fvarId = some v ∧ entry.heap = s.heap ∧
      (Shaped s.heap (ctx last.fvarId) v →
        ParametersShaped ctx s.heap (ps ++ [last]) (front ++ [v])) ∧
      (Claimed s.heap (claims last.fvarId) v →
        ParametersClaimed claims s.heap (ps ++ [last]) (front ++ [v])) := by
  induction ps generalizing front s with
  | nil =>
    cases front <;> try contradiction
    exact ⟨s.write last.fvarId v, rfl, Source.Model.read_write_same .., rfl,
      fun h => ⟨h, trivial⟩, fun h => ⟨h, trivial⟩⟩
  | cons a ps ih =>
    cases front with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨_, noShape, noClaims, more⟩ := ignore
      obtain ⟨entry, bound, found, heap, shapes, fields⟩ :=
        ih more (Nat.succ.inj size) (s.write a.fvarId y)
      refine ⟨entry, bound, found, heap, fun h => ⟨?_, shapes h⟩, fun h => ⟨?_, fields h⟩⟩
      · rw [noShape]
        exact .none _ _
      · rw [noClaims]
        exact fun _ _ mem => nomatch mem

private theorem injected (slots : Mixed.Slots) (v : SourceValue) :
    ∃ front : List SourceValue, front.length = slots.length ∧
      Mixed.inject (slots ++ [none]) (List.replicate slots.length (.tagged 0) ++ [v]) =
        front ++ [v] := by
  induction slots with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons slot slots ih =>
    obtain ⟨front, size, eq⟩ := ih
    cases slot with
    | none =>
      refine ⟨.tagged 0 :: front, congrArg Nat.succ size, ?_⟩
      simp only [List.length_cons, List.replicate_succ, List.cons_append, Mixed.inject, eq]
    | some x =>
      refine ⟨.scalar x :: front, congrArg Nat.succ size, ?_⟩
      simp only [List.length_cons, List.replicate_succ, List.cons_append, Mixed.inject, eq]

/-- Check the full signature even though the switch reads only its final
argument. The prefix is arbitrary at every represented call. -/
structure Frame (i : Input) (ctx : ShapeContext) (claims : ClaimContext)
    (ps : List (Param .impure)) (last : Param .impure) (slots : Mixed.Slots) : Prop where
  params : i.declaration.params.toList = ps ++ [last]
  arity : slots.length = ps.length
  live : last.type.isVoid = false
  sig : Mixed.signature i (slots ++ [none])
  ignored : Ignored ctx claims ps

/-- Place one real constructor path, filling the other argument slots
with admissible representatives just for the coverage witness. -/
noncomputable def switchInputs (i : Input) (path : Path) (fits : Fits 0 path)
    {ctx claims ps last slots} (frame : Frame i ctx claims ps last slots) :
    Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ x := ∃ state front arg reserved allocation,
    List.length front = ps.length ∧ Reads state.heap [] path arg ∧
    ParametersTyped i.declaration.params.toList (front ++ [arg]) ∧
    AllocationStateRelation ids reserved allocation state x.memory ∧
    (∀ block, reserved block → x.memory.validBlock block) ∧
    allocation.ArgumentsRelation (front ++ [arg]) x.arguments ∧
    ArgumentsCasted i.program i.treeRuntime x.memory (i.function.parameters.map Prod.snd) x.arguments
  covers _ := by
    obtain ⟨initial, init, address, start, objects, world⟩ := i.emptyInitialWorld
    let source := GroundStatics.initialSourceOf start.sourceNext objects
    have base : StaticStart i.program (fun _ => False) start source initial :=
      ⟨_, _, _, _, _, init, world, fun _ h => h.elim, rfl⟩
    have below : source.FieldsBelowNext :=
      (ClosureEntryReached.initial (code := fun _ => .undefined) init world).fieldsBelowNext
    obtain ⟨a, s, m, v, full, object, target, read, _⟩ :=
      place (p := i.program) (bytes := []) (.start base base.scalarHeapReady) below fits
    have ⟨ready, valid⟩ := (full.reachedFrom (StaticStart.ready ids)).ready (StaticStart.ready ids)
    obtain ⟨typed, args, rel, cast⟩ := frame.sig.arguments (program := i.program)
      (runtime := i.treeRuntime) (memory := m) (allocation := a)
      (args := List.replicate slots.length (.tagged 0) ++ [v])
      (by simp [frame.params, frame.arity]) (by
        intro x h
        rcases List.mem_append.mp h with zeroes | singleton
        · cases (List.mem_replicate.mp zeroes).2
          exact zero _
        · cases List.mem_singleton.mp singleton
          exact ⟨object, target⟩)
    obtain ⟨front, size, eq⟩ := injected slots v
    rw [eq] at typed rel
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
      · exact frame.live)] at rel
    exact ⟨⟨args, m, .stop⟩, s, front, v, _, a, size.trans frame.arity, read, typed,
      ready.1, valid, rel, cast⟩

/-- A switch on the root has an empty claim context. -/
theorem withoutClaims (i : Input) (ctx : ShapeContext) (inline : i.inlineClosure = true)
    (runs : ShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) ids
      Source.Model.prims ctx i.function i.declaration i.code) :
    FieldShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) ids
      Source.Model.prims ctx (fun _ => []) i.function i.declaration i.code := by
  intro args s e t r typed shape _ bound exec
  exact runs args s e t r typed shape bound exec

/-- Source-to-Clight correctness of a constructor test after a checked
sequence of projections. Only the tag and the path to it are fixed. -/
theorem switchTotal (i : Input) (graph : Mixed.Closed i)
    (ctx : ShapeContext) (claims : ClaimContext) (inline : i.inlineClosure = true)
    (runs : FieldShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) ids
      Source.Model.prims ctx claims i.function i.declaration i.code)
    (ps : List (Param .impure)) (last : Param .impure) (slots : Mixed.Slots)
    (frame : Frame i ctx claims ps last slots)
    {B : Type} (enc : B → Scalar)
    (inj : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b')
    (result : B) (path : Path) (fits : Fits 0 path) (shape : ObjectShape)
    (required : Required ctx claims last.fvarId shape path)
    (probe : Probe shape (enc result) path last.fvarId i.code) :
    TotalCorrect (clightMemorySystem i.program i.treeRuntime i.function)
      ((switchInputs i path fits frame).atCalls fun _ _ h => h)
      ((MemRep.scalar enc inj).outputs i.program i.treeRuntime) (fun _ => result) := by
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed
      (graph.functional ids) member hx.2) ?_
  rintro _ x ⟨⟨s, front, v, reserved, a, size, read, typed, rel, valid, args, casts⟩, hk⟩
  have check : FieldShapedCallRefines i.program i.treeRuntime ids Source.Model.prims ctx
      claims i.function i.declaration i.code := by
    unfold Closing.Input.treeRuntime
    rw [i.program_eq_headerProgram inline]
    exact runs
  obtain ⟨entry, bound, found, heap, shaped, claimed⟩ := prepare frame.ignored size
    (Source.Model.prims.closeCalls [i.declaration]) (Source.Model.enter s) last v
  change entry.heap = s.heap at heap
  rw [← heap] at read
  obtain ⟨actual, t, exec⟩ := probeRun probe found read i.declaration
  rw [heap] at actual
  obtain ⟨shapeOk, claimOk⟩ := requirements required actual
  rw [← frame.params] at bound shaped claimed
  obtain ⟨target, final, extended, traces, steps, _, _, relation, value, _⟩ :=
    check (front ++ [v]) s entry t _ typed (shaped shapeOk) (claimed claimOk) bound exec
      reserved a x.memory x.arguments i.function (ClightSemantics.emptyLocalEnvironment _)
      (fun _ => none) .stop .one rel valid args casts
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨(target, final),
    clightMemorySystem_ends_of_externalCallsSteps closed hk
      (.internal (.calling (continuation := .stop) member
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    scalar_transports ids enc inj _ _ _ _ _ _ _ rfl relation value⟩

end CertiLean.EndToEnd.Field
