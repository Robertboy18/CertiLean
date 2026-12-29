/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.CompleteReached
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall
public import CertiLean.Tactic.Certify.Route.MixedTrees
public import CertiLean.Simulation.Concrete.Body.ShapedClosed
public import CertiLean.Tactic.Certify.Route.Claim
public import CertiLean.Runtime.RefCount.ReleaseRun
public import CertiLean.EndToEnd.Closing.Closure.ReachedScalars
import all CertiLean.EndToEnd.Closing.InitialLayoutReached

/-! # Scalar fields through nested objects

A path records the layouts visited by the compiled accessor. It selects
either the constructor tag or some scalar bytes. Every admissible path
has a concrete caller, built using tagged values or fresh constructors.
-/
@[expose] public section
namespace CertiLean.EndToEnd.Field
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open Closing Closing.Input
open CertiLean.Runtime (Scalar State Heap HeapObject)

open CertiLean.Simulation.Concrete.Heap

/-- The physical layout of an inductive constructor, including compiler
metadata such as the scalar hash cached in an expression node. -/
def layoutInfo (layout : ConstructorLayout) : CtorInfo :=
  ⟨.anonymous, layout.tag, layout.objectFields, layout.usizeFields, layout.scalarBytes⟩

/-- Object slots from the root to a tag or a scalar offset. -/
inductive Path where
  | tag (layout : ConstructorLayout)
  | load (info : CtorInfo) (offset : Nat)
  | step (info : CtorInfo) (slot : Nat) (child : Path)

/-- Every layout fits LP64. The selected field is in bounds at each step. -/
inductive Fits (width : Nat) : Path → Prop where
  | tag {layout} (ready : CtorReady RuntimeLimits.lean64 (layoutInfo layout)) :
      Fits width (.tag layout)
  | load {info offset} (ready : CtorReady RuntimeLimits.lean64 info)
      (bound : offset + width ≤ info.ssize) : Fits width (.load info offset)
  | step {info slot child} (ready : CtorReady RuntimeLimits.lean64 info)
      (bound : slot < info.size) (below : Fits width child) :
      Fits width (.step info slot child)

/-- All bytes outside the field and all unrelated objects are arbitrary.
The only information used above the last object is where to find its child. -/
inductive Reads (heap : Heap) (bytes : List UInt8) : Path → SourceValue → Prop where
  | immediate {layout : ConstructorLayout}
      (empty : layout.objectFields + layout.usizeFields + layout.scalarBytes = 0) :
      Reads heap bytes (.tag layout) (.tagged layout.tag)
  | allocated {layout : ConstructorLayout} {a object} (get : heap a = some object)
      (matched : layout.Matches object) : Reads heap bytes (.tag layout) (.heap a)
  | load {a object fields words data info offset}
      (get : heap a = some object) (payload : object.payload = .constructor fields words data)
      (index : info.size + info.usize = fields.length + words.length)
      (bound : offset + bytes.length ≤ data.length)
      (slice : (data.drop offset).take bytes.length = bytes) :
      Reads heap bytes (.load info offset) (.heap a)
  | step {a object fields words data info slot child v}
      (get : heap a = some object) (payload : object.payload = .constructor fields words data)
      (field : fields[slot]? = some v) (below : Reads heap bytes child v) :
      Reads heap bytes (.step info slot child) (.heap a)

private theorem Reads.keep {heap later : Heap} {bytes : List UInt8} {path v}
    (read : Reads heap bytes path v)
    (keep : ∀ a o, heap a = some o → later a = some o) : Reads later bytes path v := by
  induction read with
  | immediate empty => exact .immediate empty
  | allocated get matched => exact .allocated (keep _ _ get) matched
  | load get payload index bound slice => exact .load (keep _ _ get) payload index bound slice
  | step get payload field _ ih => exact .step (keep _ _ get) payload field ih

private abbrev Placed (p : CheckedProgram) (reserved : Block → Prop) :=
  CompleteFrom p.composites (StaticStart p reserved) (fun _ => .undefined) reserved

private theorem put {p : CheckedProgram} {reserved allocation state memory}
    (placed : Placed p reserved allocation state memory)
    {info : CtorInfo} (ready : CtorReady RuntimeLimits.lean64 info)
    {fields : List SourceValue} (length : fields.length = info.size)
    (values : ∀ v ∈ fields, v.IsObject ∧ ∃ target, allocation.ValueRelation v target)
    {data : List UInt8} (size : data.length = info.ssize) :
    let object := constructorWith info fields (List.replicate info.usize 0) data
    ∃ m, Placed p reserved allocation.extend (state.allocate object).1 m := by
  obtain ⟨targets, lengths, related⟩ :=
    exists_relatedTargets (values := fields) fun v mem => (values v mem).2
  exact placed.exists_construct ready length lengths related (fun v mem => (values v mem).1)
    (List.length_replicate ..) size

private theorem fresh {p : CheckedProgram} {reserved allocation state memory}
    (placed : Placed p reserved allocation state memory) :
    ∃ v, allocation.extend.ValueRelation (.heap state.next) v := by
  have rel := ((placed.reachedFrom (StaticStart.ready dispatcherIds)).ready
    (StaticStart.ready dispatcherIds)).1.1
  rw [rel.sourceNext_eq]
  exact ⟨_, EmbeddedValueRelation.heap_iff.mpr ⟨Nat.lt_succ_self _, rfl⟩⟩

private theorem zero (allocation : BlockAllocation) :
    (Runtime.Value.tagged 0).IsObject ∧ ∃ v, allocation.ValueRelation (.tagged 0) v :=
  ⟨trivial, _, ⟨.tagged 0 (Nat.zero_lt_succ _), trivial⟩⟩

/-- A witness for a represented input owns the new constructor. All
unobserved slots may be tagged, so the release has no children to free. -/
private theorem freshRelease {s : State} {words : List UInt64} {bytes : List UInt8}
    {info : CtorInfo} (below : s.FieldsBelowNext) :
    let object := constructorWith info (List.replicate info.size (.tagged 0)) words bytes
    Runtime.ReleaseReady (s.allocate object).1 [.heap s.next] true := by
  intro obj address hit
  have eq : address = s.next := by
    induction hit with
    | root h => simpa using h
    | field _ entry _ payload member ih =>
      rw [ih, State.allocate_lookup] at entry
      cases entry
      simp only [obj, constructorWith, Runtime.Payload.constructor.injEq] at payload
      obtain ⟨rfl, _, _⟩ := payload
      simp at member
    | closureField _ entry _ payload _ ih =>
      rw [ih, State.allocate_lookup] at entry
      cases entry
      cases payload
    | element _ entry _ payload _ ih =>
      rw [ih, State.allocate_lookup] at entry
      cases entry
      cases payload
  subst address
  refine ⟨_, State.allocate_lookup .., .inr (.inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩, ?_⟩)⟩
  rw [State.heapRefs_allocate, State.heapRefs_next below]
  simp [obj, constructorWith, Runtime.Payload.refsTo]
  rw [List.count_eq_zero.mpr (by simp), Nat.add_zero]
  exact Nat.le_refl _


/-- A direct load takes place in the object at the root of the path. -/
def DirectLoad : Path → Prop
  | .load .. => True
  | .tag .. | .step .. => False

/-- A path with space for these bytes always has an input. Construct it
from the innermost object outwards using actual memory transitions. -/
private theorem place {p : CheckedProgram} {reserved allocation state memory}
    (placed : Placed p reserved allocation state memory) (below : state.FieldsBelowNext)
    {bytes : List UInt8} {path}
    (ok : Fits bytes.length path) :
    ∃ a s m v, Placed p reserved a s m ∧ v.IsObject ∧
      (∃ target, a.ValueRelation v target) ∧ Reads s.heap bytes path v ∧
      (DirectLoad path → Runtime.ReleaseReady s [v] true) := by
  induction ok with
  | @tag layout ready =>
    by_cases empty : layout.objectFields + layout.usizeFields + layout.scalarBytes = 0
    · have small : layout.tag < Runtime.smallNatBound RuntimeLimits.lean64 :=
        Nat.lt_of_le_of_lt ready.1 (by decide)
      exact ⟨_, _, _, .tagged layout.tag, placed, trivial, ⟨_, ⟨.tagged _ small, trivial⟩⟩,
        .immediate empty, fun h => False.elim h⟩
    · let fields := List.replicate layout.objectFields (Runtime.Value.tagged 0)
      obtain ⟨_, done⟩ := put placed ready (fields := fields) (List.length_replicate ..)
        (fun v mem => by cases (List.mem_replicate.mp mem).2; exact zero _)
        (data := List.replicate layout.scalarBytes 0) (List.length_replicate ..)
      exact ⟨_, _, _, .heap state.next, done, trivial, fresh placed,
        .allocated (State.allocate_lookup ..) ⟨rfl, _, _, _, rfl, List.length_replicate ..,
          List.length_replicate .., List.length_replicate ..⟩, fun h => False.elim h⟩
  | @load info offset ready bound =>
    let fields := List.replicate info.size (Runtime.Value.tagged 0)
    let data := List.replicate info.ssize (0 : UInt8)
    have enough : offset + bytes.length ≤ data.length := by simpa [data]
    have size := Runtime.List.length_replaceRange data bytes offset enough
    obtain ⟨m, done⟩ := put placed ready (fields := fields) (List.length_replicate ..)
      (fun v mem => by cases (List.mem_replicate.mp mem).2; exact zero _)
      (size.trans (List.length_replicate ..))
    exact ⟨_, _, _, .heap state.next, done, trivial, fresh placed, .load (State.allocate_lookup ..) rfl
      (by simp [fields]) (size.symm ▸ enough) (Runtime.List.read_replaceRange data bytes offset enough),
      fun _ => freshRelease below⟩
  | @step info slot child ready bound _ ih =>
    obtain ⟨a, s, m, v, before, obj, related, read, _⟩ := ih
    let fields := (List.replicate info.size (Runtime.Value.tagged 0)).set slot v
    have values : ∀ w ∈ fields, w.IsObject ∧ ∃ target, a.ValueRelation w target := by
      intro w mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · cases (List.mem_replicate.mp old).2; exact zero _
      · exact ⟨obj, related⟩
    obtain ⟨_, done⟩ := put before ready (by simp [fields]) values
      (data := List.replicate info.ssize 0) (List.length_replicate ..)
    have rel := ((before.reachedFrom (StaticStart.ready dispatcherIds)).ready
      (StaticStart.ready dispatcherIds)).1.1
    refine ⟨_, _, _, .heap s.next, done, trivial, fresh before, .step (State.allocate_lookup ..) rfl
      (v := v) (by simp [fields, bound]) (read.keep ?_), fun h => False.elim h⟩
    intro address o hit
    rw [State.allocate_preserves_lookup _ _ _ (Nat.ne_of_lt (rel.sourceWellFormed.heapBelowNext _ _ hit))]
    exact hit

/-- The exact path in the impure declaration, including the returned local
and the result type that controls the width of the last load. -/
def Access (scalar : Scalar) : Path → FVarId → Code .impure → Prop
  | .load info offset, x, .let l (.return y) =>
    l.value = .sproj (info.size + info.usize) offset x ∧
    scalar.impureType = l.type ∧ y = l.fvarId
  | .step _ slot child, x, .let l tail =>
    l.value = .oproj slot x ∧ Access scalar child l.fvarId tail
  | _, _, _ => False

private theorem follow {p : Runtime.Primitives} {s : State} {v x code scalar path bytes}
    (data : Scalar.storedBytes? p.byteOrder scalar = some bytes)
    (access : Access scalar path x code)
    (read : s.read x = some v) (view : Reads s.heap bytes path v) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  induction path generalizing s v x code with
  | tag => cases code <;> cases access
  | load info offset =>
    cases code <;> try exact False.elim access
    rename_i l tail
    cases tail <;> try exact False.elim access
    obtain ⟨rhs, type, rfl⟩ := access
    cases view with
    | load get payload index bound slice =>
      refine ⟨_, Exec.letStep (rt := Runtime.model p) (state' := s) (value := Runtime.Value.scalar scalar) ?_
        (.return (Source.Model.read_write_same s l.fvarId _))⟩
      rw [rhs]
      exact .scalarProjection read
        (Runtime.ScalarProjection.constructor get payload index type data bound slice)
  | step info slot child ih =>
    cases code <;> try exact False.elim access
    rename_i l tail
    obtain ⟨rhs, rest⟩ := access
    cases view with
    | @step _ _ _ _ _ _ _ _ arg get payload field below =>
      obtain ⟨t, execution⟩ := ih rest (Source.Model.read_write_same s l.fvarId arg) below
      refine ⟨t, Exec.letStep (rt := Runtime.model p) (state' := s) (value := arg) ?_ execution⟩
      rw [rhs]
      exact .objectProjection read (Runtime.ObjectProjection.constructor get payload field)

/-- Check the exact trailing release. The loaded scalar lives in a local
distinct from the one that owns the input constructor. -/
def Drops (scalar : Scalar) (info : CtorInfo) (offset : Nat) (x : FVarId) :
    Code .impure → Prop
  | .let l (.dec y 1 _ false none (.return z)) =>
    l.value = .sproj (info.size + info.usize) offset x ∧
    scalar.impureType = l.type ∧ y = x ∧ z = l.fvarId ∧
    (l.fvarId.name == x.name) = false
  | _ => False

private theorem followedByRelease {p : Runtime.Primitives} {s : State} {v x code scalar info offset bytes}
    (data : Scalar.storedBytes? p.byteOrder scalar = some bytes)
    (decrements : p.decrement = Runtime.ReferenceDecrement)
    (access : Drops scalar info offset x code)
    (read : s.read x = some v) (view : Reads s.heap bytes (.load info offset) v)
    (well : s.WellFormed RuntimeLimits.lean64) (owns : Runtime.ReleaseReady s [v] true) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  unfold Drops at access
  split at access <;> try contradiction
  rename_i l y check z
  obtain ⟨rhs, type, rfl, rfl, diff⟩ := access
  cases view with
  | @load address object fields words region _ _ get payload index bound slice =>
    let after := s.write l.fvarId (.scalar scalar)
    have unchanged : after.read y = some (.heap address) := by
      simp only [after, Runtime.State.read_write]
      split
      · next eq => exact absurd (beq_iff_eq.mpr eq.symm) (by simp [diff])
      · exact read
    obtain ⟨final, release, _⟩ := Runtime.ReleaseReady.exists_referenceDecrement
      (state := after) (check := check) (limits := RuntimeLimits.lean64) (well.write _ _)
      (owns.of_heap_eq rfl rfl)
    refine ⟨final, Exec.letStep (rt := Runtime.model p) (state' := s)
      (value := Runtime.Value.scalar scalar) ?_ (Exec.decrement (rt := Runtime.model p) (state' := final) unchanged ?_ (.return ?_))⟩
    · rw [rhs]
      exact .scalarProjection read
        (Runtime.ScalarProjection.constructor get payload index type data bound slice)
    · change p.decrement _ _ _ _ _ _ _
      rw [decrements]
      exact release
    · exact (release.preserves_read l.fvarId).trans (Source.Model.read_write_same ..)

noncomputable abbrev ids := Concrete.Program.GeneratedMainInlineHeader.identifiers.projection

/-- The argument represents the selected constructor tag or field bytes.
The scalar areas are initialized. A consuming getter additionally needs
the reached memory and ownership conditions for the trailing release. -/
noncomputable def inputs (i : Input) (path : Path) (bytes : List UInt8)
    (fits : Fits bytes.length path) (parameter : Param .impure)
    (params : i.declaration.params.toList = [parameter]) (live : parameter.type.isVoid = false)
    (sig : Mixed.signature i [none]) (owned : Bool := false)
    (direct : owned = true → DirectLoad path := by intro h; cases h) :
    Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ x := ∃ state arg reserved allocation,
    Reads state.heap bytes path arg ∧
    ParametersTyped i.declaration.params.toList [arg] ∧
    AllocationStateRelation ids reserved allocation state x.memory ∧
    ScalarHeapReady allocation state x.memory ∧
    (∀ block, reserved block → x.memory.validBlock block) ∧
    (owned = true → ClosureStaticReached i.program (fun _ => .undefined) reserved allocation
      state x.memory ∧ Runtime.ReleaseReady state [arg] true) ∧
    allocation.ArgumentsRelation [arg] x.arguments ∧
    ArgumentsCasted i.program i.treeRuntime x.memory (i.function.parameters.map Prod.snd) x.arguments
  covers _ := by
    obtain ⟨initial, init, address, start, objects, world⟩ := i.emptyInitialWorld
    let source := GroundStatics.initialSourceOf start.sourceNext objects
    have base : StaticStart i.program (fun _ => False) start source initial :=
      ⟨_, _, _, _, _, init, world, fun _ h => h.elim, rfl⟩
    have below : source.FieldsBelowNext := (ClosureEntryReached.initial (code := fun _ => .undefined) init world).fieldsBelowNext
    obtain ⟨a, s, m, v, full, object, target, read, release⟩ :=
      place (p := i.program) (.start base base.scalarHeapReady) below fits
    have ⟨ready, valid⟩ := (full.reachedFrom (StaticStart.ready ids)).ready (StaticStart.ready ids)
    have scalar := full.scalarHeapReady (StaticStart.ready ids)
    obtain ⟨typed, args, rel, cast⟩ := sig.arguments (program := i.program) (runtime := i.treeRuntime)
      (memory := m) (allocation := a) (args := [v]) (by rw [params]; rfl)
      (fun w mem => by cases List.mem_singleton.mp mem; exact ⟨object, target⟩)
    change a.ArgumentsRelation (nonvoidEntries i.declaration.params.toList [v]) args at rel
    rw [nonvoidEntries_of_nonvoid (by simp [params, live])] at rel
    exact ⟨⟨args, m, .stop⟩, s, v, _, a, read, typed, ready.1, scalar, valid,
      fun h => ⟨full.reachedFrom (StaticStart.ready ids), release (direct h)⟩, rel, cast⟩

/-- The generated runtime over the empty base meets the requirements
of a module that asks for no external contracts. -/
theorem runtime (program : CheckedProgram) :
    RouteRuntime program (fun _ => GeneratedRuntime Concrete.Runtime.Interface.empty program ids)
      .none [] where
  layers _ := ⟨DataRuntimeIncludes.dataRuntime _ _ _,
    ClosureRuntimeLayer.includes_generatedRuntime _ _ _, by intro h; cases h⟩
  contracts _ := ⟨fun h => nomatch h⟩
  arrays := by intro h; cases h
  tables := by intro h; cases h
  silent _ _ := rfl



/-- Select by the *source* constructor ordinal in the actual layout table
recorded by the shaped refinement. The caller must check membership too. -/
def shapeAt (ctx : ShapeContext) (x : FVarId) (tag : Nat) : ConstructorLayout :=
  let layouts := match ctx x with
    | some (.constructor ls) => ls
    | _ => []
  (layouts.find? (·.tag == tag)).getD ⟨tag, 0, 0, 0⟩

/-- The recorded layout includes the source tag. -/
def supported (ctx : ShapeContext) (x : FVarId) (layout : ConstructorLayout) : Bool :=
  match ctx x with
  | some (.constructor ls) => decide (layout ∈ ls) && decide (layout.tag < UInt32.size)
  | _ => false

private theorem isShaped {ctx : ShapeContext} {x layout v heap bytes}
    (ok : supported ctx x layout = true)
    (read : Reads heap bytes (.tag layout) v) : Shaped heap (ctx x) v := by
  unfold supported at ok
  split at ok <;> try contradiction
  rename_i ls same
  rw [same]
  obtain ⟨mem, small⟩ := Bool.and_eq_true_iff.mp ok
  cases read with
  | immediate => exact .of_holds (.constructorTagged _ _ (of_decide_eq_true small))
  | allocated get matched =>
    exact .of_holds (.constructorHeap _ _ _ get layout (of_decide_eq_true mem) matched)

/-- Check the branch selected by the runtime, including defaults, and the
local that it returns. A literal is compared with the source result itself. -/
def test? (x : FVarId) (tag : Nat) : Code .impure → Option Scalar
  | .cases c => do
    guard (c.discr.name = x.name)
    let .let l (.return y) ← selectAlt? tag c.alts.toList | none
    guard (y.name = l.fvarId.name)
    let .lit (.uint8 b) := l.value | none
    return .uint8 b
  | _ => none

private theorem testRun {s : State} {v layout bytes x code scalar}
    (read : s.read x = some v) (view : Reads s.heap bytes (.tag layout) v)
    (ok : test? x layout.tag code = some scalar) (d : Decl .impure) :
    ∃ t, Exec (Runtime.model (Source.Model.prims.closeCalls [d])) .empty s code
      (.returned (.scalar scalar) t) := by
  have tag : v.caseTag? s = some layout.tag := by
    cases view with
    | immediate => rfl
    | allocated get matched =>
      simp only [Runtime.Value.caseTag?, get, Option.map_some, matched.1]
  unfold test? at ok
  split at ok <;> try contradiction
  rename_i c
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, same, alt, selected, rest⟩ := ok
  split at rest <;> try contradiction
  rename_i l y
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨_, sameId, last⟩ := rest
  split at last <;> try contradiction
  rename_i b lit
  cases last
  unfold guard at same sameId
  split at same <;> try contradiction
  split at sameId <;> try contradiction
  rename_i arg eq
  have discr : c.discr = x := congrArg FVarId.mk arg
  have result : y = l.fvarId := congrArg FVarId.mk eq
  subst x y
  have evaluated : EvalLet (Runtime.model (Source.Model.prims.closeCalls [d])) s
      l.type l.value s (.scalar (.uint8 b)) := by
    rw [lit]
    exact .literal Runtime.LiteralEvaluation.uint8
  exact ⟨_, .cases read tag selected (.letStep evaluated (.return (Source.Model.read_write_same ..)))⟩

/-- A scalar path may be borrowed. A by-value getter also drops its input,
which requires ownership and the reached-memory refinement. -/
inductive Getter (i : Input) (parameter : Param .impure) (scalar : Scalar)
    (bytes : List UInt8) : Path → Bool → Prop where
  | test {layout : ConstructorLayout} (ctx : ShapeContext)
      (inline : i.inlineClosure = true)
      (runs : ShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) ids
        Source.Model.prims ctx i.function i.declaration i.code)
      (ok : supported ctx parameter.fvarId layout = true)
      (selected : test? parameter.fvarId layout.tag i.code = some scalar) :
      Getter i parameter scalar bytes (.tag layout) false
  | borrow {p : Runtime.Primitives} {members : List (Decl .impure)} {path : Path}
      (runs : ScalarShapedCallRefines i.program i.treeRuntime ids p (fun _ => none) (fun _ => [])
        members i.function i.declaration i.code)
      (stored : scalar.storedBytes? (p.closeCalls members).byteOrder = some bytes)
      (access : Access scalar path parameter.fvarId i.code) :
      Getter i parameter scalar bytes path false
  | take {p : Runtime.Primitives} {info offset}
      (runs : CountedStaticReachedRunsAt (fun _ => .undefined) i.program (fun _ _ => i.treeRuntime)
        ids p (nonvoidEntries i.declaration.params.toList) (ScalarsFilled fun _ _ _ => True)
        i.function i.declaration i.code)
      (stored : scalar.storedBytes? p.byteOrder = some bytes)
      (decrements : p.decrement = Runtime.ReferenceDecrement)
      (drops : Drops scalar info offset parameter.fvarId i.code) :
      Getter i parameter scalar bytes (.load info offset) true

/-- The owned route has a direct scalar load. -/
theorem Getter.direct {i parameter scalar bytes path owned}
    (get : Getter i parameter scalar bytes path owned) (drop : owned = true) :
    DirectLoad path := by
  cases get with
  | borrow | test => contradiction
  | take => trivial

private theorem run {i : Input} {parameter scalar bytes path owned}
    (get : Getter i parameter scalar bytes path owned)
    (params : i.declaration.params.toList = [parameter]) (live : parameter.type.isVoid = false)
    {s : State} {v reserved a memory args}
    (read : Reads s.heap bytes path v) (typed : ParametersTyped i.declaration.params.toList [v])
    (rel : AllocationStateRelation ids reserved a s memory) (ready : ScalarHeapReady a s memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (owns : owned = true → ClosureStaticReached i.program (fun _ => .undefined) reserved a
      s memory ∧ Runtime.ReleaseReady s [v] true)
    (arguments : a.ArgumentsRelation [v] args)
    (casts : ArgumentsCasted i.program i.treeRuntime memory (i.function.parameters.map Prod.snd) args) :
    ∃ t, ClightCallReturns i.program i.treeRuntime ids reserved reserved i.function args
      i.function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one memory a
      (GeneratedValueType · i.declaration.type) (Source.Model.leave s t) (.scalar scalar) := by
  let entry := (Source.Model.enter s).write parameter.fvarId v
  have bound (p : Runtime.Primitives) : bindParams (Runtime.model p)
      i.declaration.params.toList [v] (Source.Model.enter s) = some entry := by
    rw [params]
    rfl
  have found : entry.read parameter.fvarId = some v := Source.Model.read_write_same ..
  cases get with
  | @test layout ctx inline runs ok selected =>
    have check : ShapedCallRefines i.program i.treeRuntime ids Source.Model.prims ctx
        i.function i.declaration i.code := by
      unfold Closing.Input.treeRuntime
      rw [i.program_eq_headerProgram inline]
      exact runs
    obtain ⟨t, exec⟩ := testRun found read selected i.declaration
    have shape : ParametersShaped ctx s.heap i.declaration.params.toList [v] := by
      rw [params]
      exact ⟨isShaped ok read, trivial⟩
    exact ⟨t, check [v] s entry t _ typed shape (bound _) exec reserved a memory args
      i.function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
      rel valid arguments casts⟩
  | @borrow p members path runs stored access =>
    obtain ⟨t, exec⟩ := follow (p := p.closeCalls members) stored access found read
    have shape : ParametersShaped (fun _ => none) s.heap i.declaration.params.toList [v] := by
      rw [params]
      exact ⟨.none _ _, trivial⟩
    exact ⟨t, runs [v] s entry t _ typed shape (.empty ..) (bound _) exec reserved a memory args
      i.function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
      rel ready valid arguments casts⟩
  | @take p info offset runs stored decrements drops =>
    obtain ⟨reached, release⟩ := owns rfl
    have well : entry.WellFormed RuntimeLimits.lean64 :=
      ⟨rel.sourceWellFormed.heapBelowNext, rel.sourceWellFormed.validObjects⟩
    obtain ⟨t, exec⟩ := followedByRelease (p := p) stored decrements drops found read well
      (release.of_heap_eq rfl rfl)
    have reachedRun := runs [v] s entry _ t typed (bound _) exec
    rw [nonvoidEntries_of_nonvoid (by simp [params, live])] at reachedRun
    exact ⟨t, reachedRun reserved a memory args reached ⟨trivial, ready⟩ arguments casts
      i.function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one⟩

/-- Use the shaped refinement under the identical inline header. -/
theorem header (i : Input) (inline : i.inlineClosure = true)
    {p : Runtime.Primitives} {members : List (Decl .impure)}
    (runs : ScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline)
      ids p (fun _ => none) (fun _ => []) members i.function i.declaration i.code) :
    ScalarShapedCallRefines i.program i.treeRuntime ids p (fun _ => none) (fun _ => [])
      members i.function i.declaration i.code := by
  unfold Closing.Input.treeRuntime
  rw [i.program_eq_headerProgram inline]
  exact runs

/-- A single total-correctness proof for borrowed and owned scalar paths.
The source constructor determines the required tag or field bytes. -/
theorem getterTotal (i : Input) (graph : Mixed.Closed i)
    (parameter : Param .impure) (params : i.declaration.params.toList = [parameter])
    (live : parameter.type.isVoid = false) (sig : Mixed.signature i [none])
    {B : Type} (enc : B → Scalar)
    (inj : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b')
    (field result : B) (agree : field = result)
    (path : Path) (bytes : List UInt8)
    (fits : Fits bytes.length path)
    {owned : Bool} (get : Getter i parameter (enc field) bytes path owned) :
    TotalCorrect (clightMemorySystem i.program i.treeRuntime i.function)
      ((inputs i path bytes fits parameter params live sig owned get.direct).atCalls fun _ _ h => h)
      ((MemRep.scalar enc inj).outputs i.program i.treeRuntime) (fun _ => result) := by
  subst result
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed
      (graph.functional ids) member hx.2) ?_
  rintro _ x ⟨⟨s, v, reserved, a, read, typed, rel, ready, valid, own, args, casts⟩, hk⟩
  obtain ⟨t, target, final, extended, traces, steps, _, _, relation, value, _⟩ :=
    run get params live read typed rel ready valid own args casts
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨(target, final),
    clightMemorySystem_ends_of_externalCallsSteps closed hk
      (.internal (.calling (continuation := .stop) member
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    scalar_transports ids enc inj _ _ _ _ _ _ _ rfl relation value⟩

/-- Every call on the field representation terminates, and all its Clight
results decode uniquely to the Lean result. The bytes come from the
selected source field, with the source equation checked separately. -/
theorem total (i : Input) (graph : Mixed.Closed i)
    {p : Runtime.Primitives} {members : List (Decl .impure)}
    (runs : ScalarShapedCallRefines i.program i.treeRuntime ids p (fun _ => none) (fun _ => [])
      members i.function i.declaration i.code)
    (parameter : Param .impure) (params : i.declaration.params.toList = [parameter])
    (live : parameter.type.isVoid = false) (sig : Mixed.signature i [none])
    {B : Type} (enc : B → Scalar)
    (inj : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b')
    (field result : B) (agree : field = result)
    (path : Path) (bytes : List UInt8)
    (stored : (enc field).storedBytes? (p.closeCalls members).byteOrder = some bytes)
    (fits : Fits bytes.length path)
    (access : Access (enc field) path parameter.fvarId i.code) :
    TotalCorrect (clightMemorySystem i.program i.treeRuntime i.function)
      ((inputs i path bytes fits parameter params live sig).atCalls fun _ _ h => h)
      ((MemRep.scalar enc inj).outputs i.program i.treeRuntime) (fun _ => result) := by
  exact getterTotal i graph parameter params live sig enc inj field result agree path bytes fits
    (.borrow runs stored access)

end CertiLean.EndToEnd.Field
