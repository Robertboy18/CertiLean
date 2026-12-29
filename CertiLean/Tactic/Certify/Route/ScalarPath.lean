/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.CompleteReached
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall
public import CertiLean.Tactic.Certify.Route.MixedTrees
public import CertiLean.Simulation.Concrete.Body.ShapedClosed
public import CertiLean.Tactic.Certify.Route.Claim
public import CertiLean.Tactic.Certify.Route.ReleaseFields
public import CertiLean.EndToEnd.Closing.Closure.ReachedScalars
import all CertiLean.EndToEnd.Closing.InitialLayoutReached

/-! # Scalar fields through nested objects

A path records the layouts visited by the compiled accessor. It selects
the constructor tag, some scalar bytes or both. Every admissible path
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
  | branch (layout : ConstructorLayout) (offset : Nat)
  | load (info : CtorInfo) (offset : Nat)
  | step (info : CtorInfo) (slot : Nat) (child : Path)

/-- Every layout fits LP64. The selected field is in bounds at each step. -/
inductive Fits (width : Nat) : Path → Prop where
  | tag {layout} (ready : CtorReady RuntimeLimits.lean64 (layoutInfo layout)) :
      Fits width (.tag layout)
  | branch {layout offset} (ready : CtorReady RuntimeLimits.lean64 (layoutInfo layout))
      (bound : offset + width ≤ layout.scalarBytes) : Fits width (.branch layout offset)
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
  | branch {layout offset v}
      (tag : Reads heap bytes (.tag layout) v)
      (field : Reads heap bytes (.load (layoutInfo layout) offset) v) :
      Reads heap bytes (.branch layout offset) v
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
  | branch _ _ tag field => exact .branch tag field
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

/-- Only root observations can consume the argument. A projection
through an object field needs a separate ownership argument. -/
def AtRoot : Path → Prop
  | .load .. | .tag .. | .branch .. => True
  | .step .. => False

private theorem taggedRelease (s : State) (n : Nat) :
    Runtime.ReleaseReady s [.tagged n] true := by
  intro a hit
  have impossible : False := by
    induction hit with
    | root h => simp at h
    | field | closureField | element => assumption
  exact impossible.elim

/-- A fresh scalar load witnesses both the field and its constructor tag.
An accessor without a switch need not constrain the tag of other callers. -/
private theorem placeLoad {p : CheckedProgram} {reserved allocation state memory}
    (placed : Placed p reserved allocation state memory) (below : state.FieldsBelowNext)
    {bytes : List UInt8} {info : CtorInfo} {offset}
    (ready : CtorReady RuntimeLimits.lean64 info) (bound : offset + bytes.length ≤ info.ssize) :
    ∃ a s m v, Placed p reserved a s m ∧ v.IsObject ∧
      (∃ target, a.ValueRelation v target) ∧
      Reads s.heap bytes (.tag ⟨info.cidx, info.size, info.usize, info.ssize⟩) v ∧
      Reads s.heap bytes (.load info offset) v ∧ Runtime.ReleaseReady s [v] true := by
  let fields := List.replicate info.size (Runtime.Value.tagged 0)
  let data := List.replicate info.ssize (0 : UInt8)
  have enough : offset + bytes.length ≤ data.length := by simpa [data]
  have size := Runtime.List.length_replaceRange data bytes offset enough
  obtain ⟨m, done⟩ := put placed ready (fields := fields) (List.length_replicate ..)
    (fun v mem => by cases (List.mem_replicate.mp mem).2; exact zero _)
    (size.trans (List.length_replicate ..))
  exact ⟨_, _, _, .heap state.next, done, trivial, fresh placed,
    .allocated (State.allocate_lookup ..) ⟨rfl, _, _, _, rfl, List.length_replicate ..,
      List.length_replicate .., size.trans (List.length_replicate ..)⟩,
    .load (State.allocate_lookup ..) rfl
    (by simp [fields]) (size.symm ▸ enough) (Runtime.List.read_replaceRange data bytes offset enough),
    freshRelease below⟩

/-- A path with space for these bytes always has an input. Construct it
from the innermost object outwards using actual memory transitions. -/
private theorem place {p : CheckedProgram} {reserved allocation state memory}
    (placed : Placed p reserved allocation state memory) (below : state.FieldsBelowNext)
    {bytes : List UInt8} {path}
    (ok : Fits bytes.length path) :
    ∃ a s m v, Placed p reserved a s m ∧ v.IsObject ∧
      (∃ target, a.ValueRelation v target) ∧ Reads s.heap bytes path v ∧
      (AtRoot path → Runtime.ReleaseReady s [v] true) := by
  induction ok with
  | @tag layout ready =>
    by_cases empty : layout.objectFields + layout.usizeFields + layout.scalarBytes = 0
    · have small : layout.tag < Runtime.smallNatBound RuntimeLimits.lean64 :=
        Nat.lt_of_le_of_lt ready.1 (by decide)
      exact ⟨_, _, _, .tagged layout.tag, placed, trivial, ⟨_, ⟨.tagged _ small, trivial⟩⟩,
        .immediate empty, fun _ => taggedRelease _ _⟩
    · let fields := List.replicate layout.objectFields (Runtime.Value.tagged 0)
      obtain ⟨_, done⟩ := put placed ready (fields := fields) (List.length_replicate ..)
        (fun v mem => by cases (List.mem_replicate.mp mem).2; exact zero _)
        (data := List.replicate layout.scalarBytes 0) (List.length_replicate ..)
      exact ⟨_, _, _, .heap state.next, done, trivial, fresh placed,
        .allocated (State.allocate_lookup ..) ⟨rfl, _, _, _, rfl, List.length_replicate ..,
          List.length_replicate .., List.length_replicate ..⟩, fun _ => freshRelease below⟩
  | @load info offset ready bound =>
    obtain ⟨_, _, _, _, done, obj, rel, _, read, release⟩ := placeLoad placed below ready bound
    exact ⟨_, _, _, _, done, obj, rel, read, fun _ => release⟩
  | @branch layout offset ready bound =>
    obtain ⟨_, _, _, _, done, obj, rel, tag, read, release⟩ := placeLoad placed below ready bound
    exact ⟨_, _, _, _, done, obj, rel, .branch tag read, fun _ => release⟩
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
  | branch | tag => cases code <;> cases access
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
def CheckedDrop (allowKnown : Bool) (scalar : Scalar) (info : CtorInfo) (offset : Nat) (x : FVarId) :
    Code .impure → Prop
  | .let l (.dec y 1 _ false known (.return z)) =>
    l.value = .sproj (info.size + info.usize) offset x ∧
    scalar.impureType = l.type ∧ y = x ∧ z = l.fvarId ∧
    (l.fvarId.name == x.name) = false ∧
    (known.isNone || (allowKnown && known == some info.size)) = true
  | _ => False

/-- A direct load has no evidence for a known field count. -/
abbrev Drops := CheckedDrop false

private theorem followedByRelease {p : Runtime.Primitives} {s : State} {v x code scalar info offset bytes}
    (data : Scalar.storedBytes? p.byteOrder scalar = some bytes)
    (decrements : p.decrement = Runtime.ReferenceDecrement)
    {allowKnown : Bool} (access : CheckedDrop allowKnown scalar info offset x code)
    (read : s.read x = some v) (view : Reads s.heap bytes (.load info offset) v)
    (layout : allowKnown = true →
      Reads s.heap bytes (.tag ⟨info.cidx, info.size, info.usize, info.ssize⟩) v)
    (well : s.WellFormed RuntimeLimits.lean64) (owns : Runtime.ReleaseReady s [v] true) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  unfold CheckedDrop at access
  split at access <;> try contradiction
  rename_i l y check known z
  obtain ⟨rhs, type, rfl, rfl, diff, count⟩ := access
  cases view with
  | @load address object fields words region _ _ get payload index bound slice =>
    let after := s.write l.fvarId (.scalar scalar)
    have unchanged : after.read y = some (.heap address) := by
      simp only [after, Runtime.State.read_write]
      split
      · next eq => exact absurd (beq_iff_eq.mpr eq.symm) (by simp [diff])
      · exact read
    have afterReady : Runtime.ReleaseReady after [.heap address] true := owns.of_heap_eq rfl rfl
    obtain ⟨final, release⟩ : ∃ final,
        Runtime.ReferenceDecrement (.heap address) 1 check false known after final := by
      cases known with
      | none =>
        obtain ⟨final, run, _⟩ := afterReady.exists_referenceDecrement (check := check)
          (limits := RuntimeLimits.lean64) (well.write _ _)
        exact ⟨final, run⟩
      | some n =>
        have allowed : allowKnown = true ∧ n = info.size := by simpa using count
        have size : n = fields.length := by
          cases layout allowed.1 with
          | allocated same matched =>
            cases Option.some.inj (same.symm.trans get)
            obtain ⟨_, _, _, _, body, length, _⟩ := matched
            rw [payload] at body
            cases body
            exact allowed.2.trans length.symm
        rw [size]
        exact afterReady.knownConstructor (limits := RuntimeLimits.lean64)
          (well.write _ _) get payload check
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
    (direct : owned = true → AtRoot path := by intro h; cases h) :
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

/-- Recover the exact selected body, including a default arm, using the
parameter and the tag from the source constructor. -/
def selected? (x : FVarId) (tag : Nat) : Code .impure → Option (Code .impure)
  | .cases c => do
    guard (c.discr.name = x.name)
    selectAlt? tag c.alts.toList
  | _ => none

/-- Numeric literals whose evaluation needs no object allocation. -/
def constant? : LitValue → Option Scalar
  | .uint8 b => some (.uint8 b)
  | .uint16 w => some (.uint16 w)
  | .uint32 w => some (.uint32 w)
  | .uint64 w => some (.uint64 w)
  | .usize w => some (.usize w)
  | _ => none

private theorem constantExec {k scalar} (ok : constant? k = some scalar) (s : State) :
    Runtime.LiteralEvaluation RuntimeLimits.lean64 k s s (.scalar scalar) := by
  cases k <;> cases ok <;> constructor

/-- A literal case must return the local bound by that literal. -/
def literal? : Code .impure → Option Scalar
  | .let l (.return y) => do
    guard (y.name = l.fvarId.name)
    let .lit k := l.value | none
    constant? k
  | _ => none

/-- A switch arm either returns a literal or projects a scalar at its
own layout-dependent offset. In either form the result is checked. -/
inductive Arm (x : FVarId) (layout : ConstructorLayout) (scalar : Scalar)
    (bytes : List UInt8) (body : Code .impure) : Path → Prop where
  | literal (ok : literal? body = some scalar) : Arm x layout scalar bytes body (.tag layout)
  | load {offset}
      (data : scalar.storedBytes? Source.Model.prims.byteOrder = some bytes)
      (access : Access scalar (.load (layoutInfo layout) offset) x body) :
      Arm x layout scalar bytes body (.branch layout offset)

private theorem literalAt (p : Runtime.Primitives)
    (literals : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (s : State) {body scalar}
    (ok : literal? body = some scalar) :
    ∃ t, Exec (Runtime.model p) .empty s body
      (.returned (.scalar scalar) t) := by
  unfold literal? at ok
  split at ok <;> try contradiction
  rename_i l y
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, sameId, last⟩ := ok
  split at last <;> try contradiction
  rename_i k lit
  unfold guard at sameId
  split at sameId <;> try contradiction
  rename_i eq
  have result : y = l.fvarId := congrArg FVarId.mk eq
  subst y
  have evaluated : EvalLet (Runtime.model p) s
      l.type l.value s (.scalar scalar) := by
    rw [lit]
    apply EvalLet.literal
    change p.literal _ _ _ _
    rw [literals]
    exact constantExec last s
  exact ⟨_, .letStep evaluated (.return (Source.Model.read_write_same ..))⟩

/-- A switch over an unboxed enumeration field. The loaded byte comes from
the source field, independently of the literal returned by the switch. -/
def classify (x : FVarId) (info : CtorInfo) (offset : Nat)
    (byte : UInt8) (scalar : Scalar) : Code .impure → Prop
  | .let l (.cases c) =>
    l.value = .sproj (info.size + info.usize) offset x ∧
    (Scalar.uint8 byte).impureType = l.type ∧ c.discr = l.fvarId ∧
    (selectAlt? byte.toNat c.alts.toList).bind literal? = some scalar
  | _ => False

/-- The path may directly return its field or compute a tag test from a byte.
Both branches must establish the same memory and result claims. -/
inductive Observe (p : Runtime.Primitives) (scalar : Scalar) (bytes : List UInt8)
    (x : FVarId) (code : Code .impure) : Path → Prop where
  | direct {path} (stored : scalar.storedBytes? p.byteOrder = some bytes)
      (access : Access scalar path x code) : Observe p scalar bytes x code path
  | test {info offset} (d : Decl .impure) (model : p = Source.Model.prims.closeCalls [d])
      (byte : UInt8)
      (stored : (Scalar.uint8 byte).storedBytes? p.byteOrder = some bytes)
      (check : classify x info offset byte scalar code) :
      Observe p scalar bytes x code (.load info offset)

private theorem Observe.run {s : State} {v p x code scalar path bytes}
    (access : Observe p scalar bytes x code path)
    (read : s.read x = some v) (view : Reads s.heap bytes path v) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  cases access with
  | direct data get => exact follow data get read view
  | test d model byte stored check =>
    subst p
    cases code <;> try exact False.elim check
    rename_i l tail
    cases tail <;> try exact False.elim check
    rename_i c
    obtain ⟨rhs, type, discr, ok⟩ := check
    obtain ⟨body, selected, literal⟩ := Option.bind_eq_some_iff.mp ok
    cases view with
    | load get payload index bound slice =>
      have evaluated : EvalLet (Runtime.model (Source.Model.prims.closeCalls [d])) s
          l.type l.value s (.scalar (.uint8 byte)) := by
        rw [rhs]
        exact .scalarProjection read
          (Runtime.ScalarProjection.constructor get payload index type stored bound slice)
      let entry := s.write l.fvarId (.scalar (.uint8 byte))
      have found : entry.read c.discr = some (.scalar (.uint8 byte)) := by
        rw [discr]
        exact Source.Model.read_write_same ..
      obtain ⟨_, run⟩ := literalAt (Source.Model.prims.closeCalls [d]) rfl entry literal
      exact ⟨_, .letStep evaluated (.cases found rfl selected run)⟩

private theorem Arm.run {s : State} {v layout bytes x body scalar path}
    (arm : Arm x layout scalar bytes body path) (read : s.read x = some v)
    (view : Reads s.heap bytes path v) (d : Decl .impure) :
    Reads s.heap bytes (.tag layout) v ∧
      ∃ t, Exec (Runtime.model (Source.Model.prims.closeCalls [d])) .empty s body
        (.returned (.scalar scalar) t) := by
  cases arm with
  | load data access =>
    cases view with
    | branch tag field =>
      exact ⟨tag, follow (p := Source.Model.prims.closeCalls [d]) data access read field⟩
  | literal ok =>
    refine ⟨view, ?_⟩
    exact literalAt (Source.Model.prims.closeCalls [d]) rfl _ ok

private theorem testRun {s : State} {v layout bytes x code scalar path body}
    (read : s.read x = some v) (view : Reads s.heap bytes path v)
    (ok : selected? x layout.tag code = some body)
    (arm : Arm x layout scalar bytes body path) (d : Decl .impure) :
    Reads s.heap bytes (.tag layout) v ∧
      ∃ t, Exec (Runtime.model (Source.Model.prims.closeCalls [d])) .empty s code
        (.returned (.scalar scalar) t) := by
  obtain ⟨tagged, t, execution⟩ := arm.run read view d
  refine ⟨tagged, t, ?_⟩
  have tag : v.caseTag? s = some layout.tag := by
    cases tagged with
    | immediate => rfl
    | allocated get matched =>
      simp only [Runtime.Value.caseTag?, get, Option.map_some, matched.1]
  unfold selected? at ok
  split at ok <;> try contradiction
  rename_i c
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, same, selected⟩ := ok
  unfold guard at same
  split at same <;> try contradiction
  rename_i arg
  have discr : c.discr = x := congrArg FVarId.mk arg
  subst x
  exact .cases read tag selected execution

/-- A shaped certificate that needs no scalar bytes also suffices in the
presence of initialized scalar areas. Its input shapes stay unchanged. -/
theorem withScalars (i : Input) (ctx : ShapeContext) (inline : i.inlineClosure = true)
    (runs : ShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) ids
      Source.Model.prims ctx i.function i.declaration i.code) :
    ScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) ids
      Source.Model.prims ctx (fun _ => []) [i.declaration] i.function i.declaration i.code := by
  intro args s e t r typed shape _ bound exec reserved a memory values f env te k trace
    rel _ valid arguments casts
  exact runs args s e t r typed shape bound exec reserved a memory values f env te k trace
    rel valid arguments casts

/-- A default may return a literal directly or after a decrement of the
scrutinee. Immediate constructors require the checked decrement. -/
def ownedLiteral? (x : FVarId) (layout : ConstructorLayout) : Code .impure → Option Scalar
  | .dec y 1 check false none tail => do
    guard (y.name = x.name ∧
      (check = true ∨ layout.objectFields + layout.usizeFields + layout.scalarBytes ≠ 0))
    literal? tail
  | body => literal? body

/-- A consuming switch either returns a literal or loads a scalar and
releases the object in that order. -/
inductive OwnedArm (x : FVarId) (layout : ConstructorLayout) (scalar : Scalar)
    (bytes : List UInt8) (body : Code .impure) : Path → Prop where
  | literal (ok : ownedLiteral? x layout body = some scalar) :
      OwnedArm x layout scalar bytes body (.tag layout)
  | load {offset}
      (data : scalar.storedBytes? .little = some bytes)
      (access : CheckedDrop true scalar (layoutInfo layout) offset x body) :
      OwnedArm x layout scalar bytes body (.branch layout offset)

private theorem OwnedArm.run {s : State} {v layout bytes x body scalar path}
    {p : Runtime.Primitives}
    (literals : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (decrements : p.decrement = Runtime.ReferenceDecrement) (order : p.byteOrder = .little)
    (read : s.read x = some v) (view : Reads s.heap bytes path v)
    (well : s.WellFormed RuntimeLimits.lean64) (owns : Runtime.ReleaseReady s [v] true)
    (arm : OwnedArm x layout scalar bytes body path) :
    Reads s.heap bytes (.tag layout) v ∧
      ∃ t, Exec (Runtime.model p) .empty s body (.returned (.scalar scalar) t) := by
  cases arm with
  | load data access =>
    cases view with
    | branch tag field =>
      exact ⟨tag, followedByRelease (order ▸ data) decrements access read field (fun _ => tag) well owns⟩
  | literal ok =>
    refine ⟨view, ?_⟩
    unfold ownedLiteral? at ok
    split at ok
    · rename_i y check tail
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨_, guardOk, result⟩ := ok
      unfold guard at guardOk
      split at guardOk <;> try contradiction
      rename_i eq
      have same : y = x := congrArg FVarId.mk eq.1
      subst y
      obtain ⟨after, released⟩ : ∃ after,
          Runtime.ReferenceDecrement v 1 check false none s after := by
        cases view with
        | immediate empty =>
          have checked := eq.2.resolve_right (fun h => h empty)
          subst check
          exact ⟨s, .taggedChecked _ _ rfl _⟩
        | allocated =>
          obtain ⟨after, released, _⟩ := Runtime.ReleaseReady.exists_referenceDecrement
            (check := check) well owns
          exact ⟨after, released⟩
      obtain ⟨final, run⟩ := literalAt p literals after result
      refine ⟨final, Exec.decrement (rt := Runtime.model p) (state' := after) read ?_ run⟩
      change p.decrement _ _ _ _ _ _ _
      rw [decrements]
      exact released
    · exact literalAt p literals s ok

private theorem ownedRun {s : State} {v layout bytes x code scalar path body}
    {p : Runtime.Primitives}
    (literals : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (decrements : p.decrement = Runtime.ReferenceDecrement) (order : p.byteOrder = .little)
    (read : s.read x = some v) (view : Reads s.heap bytes path v)
    (well : s.WellFormed RuntimeLimits.lean64) (owns : Runtime.ReleaseReady s [v] true)
    (small : layout.tag < 2 ^ 32)
    (ok : selected? x layout.tag code = some body)
    (arm : OwnedArm x layout scalar bytes body path) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  obtain ⟨tagged, t, execution⟩ := arm.run literals decrements order read view well owns
  have tag : v.caseTag? s = some layout.tag := by
    cases tagged with
    | immediate => rfl
    | allocated get matched =>
      simp only [Runtime.Value.caseTag?, get, Option.map_some, matched.1]
  unfold selected? at ok
  split at ok <;> try contradiction
  rename_i c
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, same, selected⟩ := ok
  unfold guard at same
  split at same <;> try contradiction
  rename_i arg
  have discr : c.discr = x := congrArg FVarId.mk arg
  subst x
  exact ⟨t, .cases read (Runtime.Value.readTag?_of_caseTag? tag (fun _ => small)) selected execution⟩

/-- A scalar path may be borrowed. A by-value getter also drops its input,
which requires ownership and the reached-memory refinement. -/
inductive Getter (i : Input) (parameter : Param .impure) (scalar : Scalar)
    (bytes : List UInt8) : Path → Bool → Prop where
  | test {layout : ConstructorLayout} {path body} (ctx : ShapeContext)
      (inline : i.inlineClosure = true)
      (runs : ScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline) ids
        Source.Model.prims ctx (fun _ => []) [i.declaration] i.function i.declaration i.code)
      (ok : supported ctx parameter.fvarId layout = true)
      (selected : selected? parameter.fvarId layout.tag i.code = some body)
      (arm : Arm parameter.fvarId layout scalar bytes body path) :
      Getter i parameter scalar bytes path false
  | borrow {p : Runtime.Primitives} {members : List (Decl .impure)} {path : Path}
      (runs : ScalarShapedCallRefines i.program i.treeRuntime ids p (fun _ => none) (fun _ => [])
        members i.function i.declaration i.code)
      (access : Observe (p.closeCalls members) scalar bytes parameter.fvarId i.code path) :
      Getter i parameter scalar bytes path false
  | take {p : Runtime.Primitives} {info offset}
      (runs : CountedStaticReachedRunsAt (fun _ => .undefined) i.program (fun _ _ => i.treeRuntime)
        ids p (nonvoidEntries i.declaration.params.toList) (ScalarsFilled fun _ _ _ => True)
        i.function i.declaration i.code)
      (stored : scalar.storedBytes? p.byteOrder = some bytes)
      (decrements : p.decrement = Runtime.ReferenceDecrement)
      (drops : Drops scalar info offset parameter.fvarId i.code) :
      Getter i parameter scalar bytes (.load info offset) true
  | consume {p : Runtime.Primitives} {layout : ConstructorLayout} {path body}
      (runs : CountedStaticReachedRunsAt (fun _ => .undefined) i.program (fun _ _ => i.treeRuntime)
        ids p (nonvoidEntries i.declaration.params.toList) (ScalarsFilled fun _ _ _ => True)
        i.function i.declaration i.code)
      (literals : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
      (decrements : p.decrement = Runtime.ReferenceDecrement) (order : p.byteOrder = .little)
      (small : layout.tag < 2 ^ 32)
      (selected : selected? parameter.fvarId layout.tag i.code = some body)
      (arm : OwnedArm parameter.fvarId layout scalar bytes body path) :
      Getter i parameter scalar bytes path true

/-- An owned observation is at the root of the argument. -/
theorem Getter.direct {i parameter scalar bytes path owned}
    (get : Getter i parameter scalar bytes path owned) (drop : owned = true) :
    AtRoot path := by
  cases get with
  | borrow | test => contradiction
  | take => trivial
  | consume _ _ _ _ _ _ arm => cases arm <;> trivial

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
  | @test layout path body ctx inline runs ok selected arm =>
    have check : ScalarShapedCallRefines i.program i.treeRuntime ids Source.Model.prims ctx
        (fun _ => []) [i.declaration]
        i.function i.declaration i.code := by
      unfold Closing.Input.treeRuntime
      rw [i.program_eq_headerProgram inline]
      exact runs
    obtain ⟨tagged, t, exec⟩ := testRun found read selected arm i.declaration
    have shape : ParametersShaped ctx s.heap i.declaration.params.toList [v] := by
      rw [params]
      exact ⟨isShaped ok tagged, trivial⟩
    exact ⟨t, check [v] s entry t _ typed shape (.empty ..) (bound _) exec reserved a memory args
      i.function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
      rel ready valid arguments casts⟩
  | @borrow p members path runs access =>
    obtain ⟨t, exec⟩ := access.run found read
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
    obtain ⟨t, exec⟩ := followedByRelease (p := p) stored decrements drops found read (by simp) well
      (release.of_heap_eq rfl rfl)
    have reachedRun := runs [v] s entry _ t typed (bound _) exec
    rw [nonvoidEntries_of_nonvoid (by simp [params, live])] at reachedRun
    exact ⟨t, reachedRun reserved a memory args reached ⟨trivial, ready⟩ arguments casts
      i.function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one⟩
  | @consume p layout path body runs literals decrements order small selected arm =>
    obtain ⟨reached, release⟩ := owns rfl
    have well : entry.WellFormed RuntimeLimits.lean64 :=
      ⟨rel.sourceWellFormed.heapBelowNext, rel.sourceWellFormed.validObjects⟩
    obtain ⟨t, exec⟩ := ownedRun literals decrements order found read well
      (release.of_heap_eq rfl rfl) small selected arm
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
    (.borrow runs (.direct stored access))

end CertiLean.EndToEnd.Field
