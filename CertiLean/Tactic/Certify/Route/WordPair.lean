/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.PatternCalls
import all CertiLean.Tactic.Certify.Route.ScalarPath
import all CertiLean.Tactic.Certify.Route.TagImage
import all CertiLean.Tactic.Certify.Route.TagRun

/-! # Numeric comparisons on unboxed fields selected by two object tags

The shaped refinement covers the entire Clight entry and both loads.
At the source, match the actual constructor layouts and storage widths,
then evaluate the recorded primitive in its actual operand order.
-/

@[expose] public section
namespace CertiLean.EndToEnd.WordPair
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Runtime (Scalar State Heap)
open CertiLean.Simulation.Concrete.Heap
open Closing Closing.Input

structure Slot where
  layout : ConstructorLayout
  offset : Nat
  value : Scalar
  bytes : List UInt8

structure Slot.Ready (s : Slot) : Prop where
  ctor : CtorReady RuntimeLimits.lean64 (Field.layoutInfo s.layout)
  stored : s.value.storedBytes? Source.Model.prims.byteOrder = some s.bytes
  bound : s.offset + s.bytes.length ≤ s.layout.scalarBytes

def Slot.object (s : Slot) : ConstructorImage :=
  ⟨s.layout.tag, List.replicate s.layout.objectFields (.tagged 0),
    List.replicate s.layout.usizeFields 0,
    Runtime.replaceRange (List.replicate s.layout.scalarBytes 0) s.offset s.bytes⟩

abbrev Slot.Holds (s : Slot) (heap : Heap) (v : SourceValue) : Prop :=
  Field.Reads heap s.bytes (.branch s.layout s.offset) v

variable {i : Input} {x y : Param .impure} {a b : Slot} {ctx : ShapeContext}

structure Frame (i : Input) (ctx : ShapeContext) (x y : Param .impure) (a b : Slot) : Prop where
  params : i.declaration.params.toList = [x, y]
  first : x.type.isVoid = false
  second : y.type.isVoid = false
  apart : x.fvarId.name ≠ y.fvarId.name
  left : Field.supported ctx x.fvarId a.layout = true
  right : Field.supported ctx y.fvarId b.layout = true
  aReady : a.Ready
  bReady : b.Ready
  image : TagImage.validImage 0 [a.object, b.object] = true

private theorem Slot.Ready.seen {heap : Heap} {addr : Nat} (ok : a.Ready)
    (get : heap addr = some (a.object.sourceObject (a.object.objectFields.map ImageValue.source))) :
    a.Holds heap (.heap addr) := by
  let data := List.replicate a.layout.scalarBytes (0 : UInt8)
  have enough : a.offset + a.bytes.length ≤ data.length := by
    simpa only [data, List.length_replicate] using ok.bound
  have size := Runtime.List.length_replaceRange data a.bytes a.offset enough
  refine .branch (.allocated get ⟨rfl, _, _, _, rfl, ?_, ?_, ?_⟩)
    (.load get rfl ?_ ?_ ?_)
  · simp [Slot.object]
  · exact List.length_replicate ..
  · exact size.trans (List.length_replicate ..)
  · simp [Field.layoutInfo, Slot.object]
  · exact size.symm ▸ enough
  · exact Runtime.List.read_replaceRange data a.bytes a.offset enough

/-- Values for this comparison may share blocks. Both views must hold in
the same entry heap and both argument casts use that heap's memory. -/
def Rep (i : Input) (a b : Slot) (call : ClightCall i.program i.treeRuntime) : Prop :=
  ∃ (s : State) (v w : SourceValue), ∃ reserved allocation,
    a.Holds s.heap v ∧ b.Holds s.heap w ∧ ParametersTyped i.declaration.params.toList [v, w] ∧
    AllocationStateRelation Field.ids reserved allocation s call.memory ∧
    ScalarHeapReady allocation s call.memory ∧
    (∀ block, reserved block → call.memory.validBlock block) ∧
    allocation.ArgumentsRelation [v, w] call.arguments ∧
    ArgumentsCasted i.program i.treeRuntime call.memory (i.function.parameters.map Prod.snd)
      call.arguments

/-- Cover the full source telescope by laying out both specified values. -/
theorem Frame.cover (frame : Frame i ctx x y a b) (sig : Mixed.signature i [none, none]) :
    ∃ call, Rep i a b call := by
  let image : HeapImage := [a.object, b.object]
  let roots : List ImageValue := [.ref 0, .ref 1]
  let memory := (image.target Memory.empty).1
  obtain ⟨well, _⟩ := TagImage.imageOk frame.image
  obtain ⟨alloc, boundary, scalar, values, _⟩ :=
    HeapBoundary.of_heapImage Field.ids image well Memory.empty (headroom := 0) (by decide)
  obtain ⟨typed, args, related, cast⟩ := sig.arguments (program := i.program)
    (runtime := i.treeRuntime) (memory := memory) (allocation := alloc)
    (args := roots.map ImageValue.source) (by rw [frame.params]; rfl) (by
      intro v h
      obtain ⟨w, mem, rfl⟩ := List.mem_map.mp h
      refine ⟨by cases w <;> trivial, _, values w ?_⟩
      simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [ImageValue.WellFormed, image])
  rw [frame.params, nonvoidEntries_of_nonvoid (by
    intro p mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact frame.first
    · obtain rfl := List.mem_singleton.mp h
      exact frame.second)] at related
  exact ⟨⟨args, memory, .stop⟩, image.source, .heap 0, .heap 1, LocalBlock HeapImage.noLocals,
    alloc, frame.aReady.seen rfl, frame.bReady.seen rfl, typed, boundary.relation, scalar,
    by rintro _ ⟨_, _, h⟩; contradiction, related, cast⟩

noncomputable def inputs (frame : Frame i ctx x y a b) (sig : Mixed.signature i [none, none]) :
    Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ := Rep i a b
  covers _ := frame.cover sig

/-- Before calling the primitive, recover both scalar operands from
the checked source projections. Only these locals may be passed. -/
def access (x y : FVarId) (a b : Slot) (name : Name) (swap : Bool) :
    Code .impure → Prop
  | .let l (.let r (.let call (.return z))) =>
    l.value = .sproj (a.layout.objectFields + a.layout.usizeFields) a.offset x ∧
    a.value.impureType = l.type ∧
    r.value = .sproj (b.layout.objectFields + b.layout.usizeFields) b.offset y ∧
    b.value.impureType = r.type ∧
    y.name ≠ l.fvarId.name ∧ l.fvarId.name ≠ r.fvarId.name ∧
    call.value = .fap name (if swap then #[.fvar r.fvarId, .fvar l.fvarId]
      else #[.fvar l.fvarId, .fvar r.fvarId]) ∧ z = call.fvarId
  | _ => False

def arguments (a b : Slot) (swap : Bool) : List SourceValue :=
  if swap then [.scalar b.value, .scalar a.value] else [.scalar a.value, .scalar b.value]

def branch? (x y : FVarId) (a b : Slot) (code : Code .impure) : Option (Code .impure) := do
  let first ← Field.selected? x a.layout.tag code
  Field.selected? y b.layout.tag first

variable {s : State} {v w : SourceValue} {d : Decl .impure} {name : Name}
    {swap : Bool} {result : Scalar} {body : Code .impure}

private theorem tag (seen : a.Holds s.heap v) :
    TagImage.tag? s.heap v = some a.layout.tag := by
  cases seen with
  | branch tagged _ =>
    cases tagged with
    | immediate => rfl
    | allocated cell matched => simp [TagImage.tag?, cell, matched.1]

private theorem load {id : FVarId} {l : LetDecl .impure} (ok : a.Ready)
    (source : s.read id = some v) (seen : a.Holds s.heap v)
    (step : l.value = .sproj (a.layout.objectFields + a.layout.usizeFields) a.offset id)
    (ty : a.value.impureType = l.type) :
    EvalLet (Runtime.model (Source.Model.prims.closeCalls [d])) s l.type l.value s
      (.scalar a.value) := by
  cases seen with
  | branch _ field =>
    cases field with
    | load found payload index bound slice =>
      rw [step]
      exact .scalarProjection source
        (Runtime.ScalarProjection.constructor found payload index ty ok.stored bound slice)

private theorem compute {first second : FVarId}
    (left : a.Ready) (right : b.Ready)
    (readX : s.read first = some v) (readY : s.read second = some w)
    (seenX : a.Holds s.heap v) (seenY : b.Holds s.heap w)
    (ok : access first second a b name swap body)
    (row : Source.Model.rowCall? name (arguments a b swap) = some (.scalar result)) :
    ∃ t, Exec (Runtime.model (Source.Model.prims.closeCalls [d])) .empty s body
      (.returned (.scalar result) t) := by
  unfold access at ok
  split at ok <;> try contradiction
  rename_i l r call z
  obtain ⟨firstLoad, firstType, secondLoad, secondType, fresh, apart, applyEq, rfl⟩ := ok
  let p := Source.Model.prims.closeCalls [d]
  let m := s.write l.fvarId (.scalar a.value)
  let n := m.write r.fvarId (.scalar b.value)
  have after : m.read second = some w := by simpa [m, State.read_write, fresh] using readY
  have one : n.read l.fvarId = some (.scalar a.value) := by
    simp [m, n, State.read_write, apart]
  have two : n.read r.fvarId = some (.scalar b.value) := Source.Model.read_write_same ..
  have step : EvalLet (Runtime.model p) n call.type call.value n (.scalar result) := by
    rw [applyEq]
    apply EvalLet.fullApply (values := arguments a b swap)
    · cases swap
      · exact .cons (.fvar one) (.cons (.fvar two) .nil)
      · exact .cons (.fvar two) (.cons (.fvar one) .nil)
    · exact Source.closedCall_prim (rt := Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [d])))
        (prim := Source.Model.prims.call) (enter := Source.Model.enter)
        (leave := Source.Model.leave) (Source.Model.Prim.row row)
  exact ⟨_, .letStep (load left readX seenX firstLoad firstType)
    (.letStep (load right after seenY secondLoad secondType)
      (.letStep step (.return (Source.Model.read_write_same ..))))⟩

private theorem run {code : Code .impure} (frame : Frame i ctx x y a b)
    (readX : s.read x.fvarId = some v) (readY : s.read y.fvarId = some w)
    (seenX : a.Holds s.heap v) (seenY : b.Holds s.heap w)
    (choose : branch? x.fvarId y.fvarId a b code = some body)
    (ok : access x.fvarId y.fvarId a b name swap body)
    (row : Source.Model.rowCall? name (arguments a b swap) = some (.scalar result)) :
    ∃ t, Exec (Runtime.model (Source.Model.prims.closeCalls [d])) .empty s code
      (.returned (.scalar result) t) := by
  obtain ⟨first, outer, inner⟩ := Option.bind_eq_some_iff.mp choose
  obtain ⟨t, exec⟩ := compute (d := d) frame.aReady frame.bReady readX readY seenX seenY ok row
  exact ⟨t, TagImage.select readX (tag seenX) (Nat.lt_of_le_of_lt frame.aReady.ctor.1 (by decide))
    outer (TagImage.select readY (tag seenY) (Nat.lt_of_le_of_lt frame.bReady.ctor.1 (by decide))
      inner exec)⟩


private theorem tagged {heap : Heap} (seen : a.Holds heap v) :
    Field.Reads heap a.bytes (.tag a.layout) v := by
  cases seen with
  | branch valid _ => exact valid

/-- A derived equality test may transport its proof along an equality
of fields. Only the truth value survives erasure. -/
theorem agree (p q : Prop) [left : Decidable p] [right : Decidable q] (h : p ↔ q) :
    Scalar.uint8 (decide p).toUInt8 = Scalar.uint8 (decide q).toUInt8 := by
  have he : decide p = decide q := Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h)
  rw [he]

/-- Use the shaped refinement on every pair of callers matching the
two observations. Agreement with the source result is checked by the
primitive row equation, including the order of the two field reads. -/
theorem total (i : Input) (graph : Mixed.Closed i) (ctx : ShapeContext)
    (inline : i.inlineClosure = true)
    (runs : ScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline)
      Field.ids Source.Model.prims ctx (fun _ => []) [i.declaration]
      i.function i.declaration i.code)
    (x y : Param .impure) (a b : Slot) (frame : Frame i ctx x y a b)
    (sig : Mixed.signature i [none, none])
    {B : Type} (enc : B → Scalar)
    (inj : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b')
    (result : B) (output : Scalar) (eq : output = enc result)
    (name : Name) (swap : Bool) (body : Code .impure)
    (selected : branch? x.fvarId y.fvarId a b i.code = some body)
    (ok : access x.fvarId y.fvarId a b name swap body)
    (row : Source.Model.rowCall? name (arguments a b swap) = some (.scalar output)) :
    TotalCorrect (clightSystem i.program i.treeRuntime i.function)
      ((inputs frame sig).atCalls fun _ _ h => h)
      (clightOutputs i.program i.treeRuntime (fun b => scalarValue (enc b)) inj)
      (fun _ => result) := by
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightSystem_deterministic_of_externalCallsClosed closed
      (graph.functional Field.ids) member hx.2) ?_
  rintro _ call ⟨⟨s, v, w, reserved, alloc, obsX, obsY, typed, rel, scalar, valid, args, casts⟩, hk⟩
  have loaded : ScalarShapedCallRefines i.program i.treeRuntime Field.ids Source.Model.prims ctx
      (fun _ => []) [i.declaration] i.function i.declaration i.code := by
    unfold Closing.Input.treeRuntime
    rw [i.program_eq_headerProgram inline]
    exact runs
  have shaped : ParametersShaped ctx s.heap i.declaration.params.toList [v, w] := by
    rw [frame.params]
    exact ⟨Field.isShaped frame.left (tagged obsX), Field.isShaped frame.right (tagged obsY),
      trivial⟩
  let start := ((Source.Model.enter s).write x.fvarId v).write y.fvarId w
  have bound : bindParams (Runtime.model (Source.Model.prims.closeCalls [i.declaration]))
      i.declaration.params.toList [v, w] (Source.Model.enter s) = some start := by
    rw [frame.params]
    rfl
  have readX : start.read x.fvarId = some v := by simp [start, State.read_write, frame.apart]
  have readY : start.read y.fvarId = some w := Source.Model.read_write_same ..
  obtain ⟨t, exec⟩ := run (d := i.declaration) frame readX readY obsX obsY selected ok row
  obtain ⟨value, _, _, _, steps, _, _, _, valueRel, _⟩ :=
    loaded [v, w] s start t _ typed shaped (.empty ..) bound exec reserved alloc call.memory
      call.arguments i.function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none)
      .stop .one rel scalar valid args casts
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨value, clightSystem_ends_of_externalCallsSteps closed hk
    (.internal (.calling (continuation := .stop) member
      (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    valueRel.eq_scalarValue.trans (congrArg scalarValue eq)⟩
end CertiLean.EndToEnd.WordPair
