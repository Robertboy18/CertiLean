/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.FieldExecution
public import CertiLean.Tactic.Certify.Route.ScalarPath
public import CertiLean.Simulation.Concrete.Body.Counted.ScalarShapedCall
import all CertiLean.Tactic.Certify.Route.ScalarPath
import all CertiLean.EndToEnd.Claim.Retained.Layout

/-! # Inputs for an object result selected by a scalar field

Lay out each represented child as a complete object tree. Then place
the parent with its actual field counts and the tested byte initialized.
Every such layout has a caller. The representation used for execution
allows other values at the unobserved scalar positions.
-/

@[expose] public section
namespace CertiLean.EndToEnd.RecordTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Runtime (State Heap ArgumentTree)
open CertiLean.Simulation.Concrete.Heap
open Closing Closing.Input

/-- An input constructor, its object fields and the optional byte tested. -/
structure Root where
  info : CtorInfo
  children : List RootImage
  byte : Option (Nat × UInt8)
  ready : CtorReady RuntimeLimits.lean64 info
  size : (rootImages children).length = info.size
  bound : byte.all (fun b => decide (b.1 < info.ssize)) = true

def Root.empty (r : Root) : Bool :=
  r.info.size + r.info.usize + r.info.ssize == 0

/-- All fields observed by the chosen computation have these images.
The stored words and other bytes need only have the right lengths. -/
inductive Seen (r : Root) (s : State) : SourceValue → Prop where
  | immediate (empty : r.empty = true) : Seen r s (.tagged r.info.cidx)
  | allocated {a obj fields words bytes} (cell : s.heap a = some obj)
      (tag : obj.header.tag = r.info.cidx)
      (payload : obj.payload = .constructor fields words bytes)
      (objects : fields.length = r.info.size) (sizes : words.length = r.info.usize)
      (storage : bytes.length = r.info.ssize) (data : ∀ off b, r.byte = some (off, b) →
        bytes[off]? = some b)
      (children : ∀ (j : Nat) i, (rootImages r.children)[j]? = some i →
        ∃ w n, fields[j]? = some w ∧ Traversal.Ready true n s w i) :
      Seen r s (.heap a)

theorem Seen.locals {r : Root} {s t : State} {v} (seen : Seen r s v)
    (heap : t.heap = s.heap) (front : t.next = s.next) : Seen r t v := by
  cases seen with
  | immediate empty => exact .immediate empty
  | allocated cell tag payload objects sizes storage data children =>
    refine .allocated (heap.symm ▸ cell) tag payload objects sizes storage data ?_
    intro j i slot
    obtain ⟨w, n, hit, read⟩ := children j i slot
    exact ⟨w, n, hit, read.locals heap front⟩

/-- A static start followed by complete constructor placements. -/
private def Built (p : CheckedProgram) (s : State) (vs : List SourceValue) : Prop :=
  ∃ a m, Field.Placed p (fun _ => False) a s m ∧
    ∀ v ∈ vs, v.IsObject ∧ ∃ target, a.ValueRelation v target

variable {p : CheckedProgram}

private theorem Built.allocate {s : State} {vs : List SourceValue} {c : CtorInfo}
    {fields : List SourceValue} {data : List UInt8}
    (prior : Built p s (fields ++ vs)) (ready : CtorReady RuntimeLimits.lean64 c)
    (size : fields.length = c.size) (bytes : data.length = c.ssize) :
    Built p (s.allocate (constructorWith c fields (List.replicate c.usize 0) data)).1
      (.heap s.next :: vs) := by
  obtain ⟨a, m, full, values⟩ := prior
  obtain ⟨m', placed⟩ := Field.put full ready size
    (fun v mem => values v (List.mem_append_left _ mem)) bytes
  refine ⟨_, m', placed, ?_⟩
  intro v mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨trivial, Field.fresh full⟩
  obtain ⟨obj, target, held⟩ := values v (List.mem_append_right _ mem)
  exact ⟨obj, target, held.transport a.extend_extends⟩

private theorem buildAll (images : List Image)
    (each : ∀ i ∈ images, ∀ s vs, Built p s vs →
      Built p (i.tree.layout s).1 ((i.tree.layout s).2 :: vs))
    (s : State) (vs : List SourceValue) (prior : Built p s vs) :
    let out := ArgumentTree.layoutAll s (images.map Image.tree)
    Built p out.1 (out.2 ++ vs) := by
  induction images generalizing s vs with
  | nil => exact prior
  | cons i is ih =>
    obtain ⟨a, m, placed, values⟩ := ih (fun j mem => each j (List.mem_cons_of_mem i mem)) _ _
      (each i List.mem_cons_self s vs prior)
    simp only [List.map_cons, ArgumentTree.layoutAll, List.cons_append]
    exact ⟨a, m, placed, fun v mem => values v (List.perm_middle.mem_iff.mpr mem)⟩

private theorem build {n : Nat} {i : Image} (fit : i.Buildable n)
    (s : State) (vs : List SourceValue) (prior : Built p s vs) :
    Built p (i.tree.layout s).1 ((i.tree.layout s).2 :: vs) := by
  induction n generalizing i s vs with
  | zero => cases fit
  | succ n ih =>
    cases i with
    | tagged k =>
      obtain ⟨a, m, placed, values⟩ := prior
      simp only [Image.tree, ArgumentTree.layout]
      refine ⟨a, m, placed, ?_⟩
      intro v mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨trivial, _, ⟨.tagged k fit, trivial⟩⟩
      · exact values v mem
    | ctor tag fields =>
      obtain ⟨ready, each⟩ := fit
      have laid := buildAll fields (fun i h => ih (each i h)) s vs prior
      simp only [Image.tree, ArgumentTree.layout]
      exact Built.allocate (data := []) laid ready
        ((ArgumentTree.layoutAll_length ..).trans (List.length_map ..)) rfl

private def Root.bytes (r : Root) : List UInt8 :=
  let blank := List.replicate r.info.ssize (0 : UInt8)
  match r.byte with
  | none => blank
  | some (off, b) => blank.set off b

private theorem Root.data (r : Root) (off : Nat) (b : UInt8) (h : r.byte = some (off, b)) :
    r.bytes[off]? = some b := by
  have fits := r.bound
  simp [h] at fits
  simp only [bytes, h]
  exact List.getElem?_set_self (by simpa using fits)

def Root.view (r : Root) : FieldLayout.View :=
  if r.empty then .full (.tagged r.info.cidx)
  else .record r.info (rootImages r.children)

/-- Every represented child can be laid out before the parent. The final
allocation includes the scalar area and leaves the child images stable. -/
private theorem Built.root {s : State} (prior : Built p s []) (r : Root)
    {req : Option ObjectShape} (ok : FieldLayout.accepts req r.view = true) :
    ∃ t v, Built p t [v] ∧ Seen r t v ∧ Shaped t.heap req v := by
  unfold Root.view at ok
  split at ok
  · rename_i empty
    obtain ⟨a, m, placed, _⟩ := prior
    have small : r.info.cidx < Runtime.smallNatBound RuntimeLimits.lean64 :=
      Nat.lt_of_le_of_lt r.ready.1 (by decide)
    refine ⟨s, .tagged r.info.cidx, ⟨a, m, placed, ?_⟩, .immediate empty, ?_⟩
    · intro v mem
      cases List.mem_singleton.mp mem
      exact ⟨trivial, _, ⟨.tagged _ small, trivial⟩⟩
    · cases req with
      | none => exact .none _ _
      | some shape => exact Dispatch.shaped (n := 1) (i := .tagged r.info.cidx) ok rfl
  · obtain ⟨n, fit⟩ := Image.fits_all (rootImages_fit r.children)
    let out := ArgumentTree.layoutAll s ((rootImages r.children).map Image.tree)
    let obj := constructorWith r.info out.2 (List.replicate r.info.usize 0) r.bytes
    let t := (out.1.allocate obj).1
    have arity : out.2.length = r.info.size :=
      (ArgumentTree.layoutAll_length ..).trans ((List.length_map ..).trans r.size)
    have bytes : r.bytes.length = r.info.ssize := by
      unfold Root.bytes
      split <;> simp
    have before := buildAll (rootImages r.children) (fun i mem => build (fit i mem)) s [] prior
    refine ⟨t, .heap out.1.next, Built.allocate before r.ready arity bytes, ?_, ?_⟩
    · refine .allocated (State.allocate_lookup ..) rfl rfl arity
        (List.length_replicate ..) bytes r.data ?_
      obtain ⟨_, read⟩ := fields_laidOut n (rootImages r.children)
        (fun i mem => image_laidOut (fit i mem)) s
      have keep := keeps_allocate out.1 obj
      intro j i slot
      obtain ⟨w, hit, _⟩ := Image.readAll_getElem? (read t keep) j i slot
      refine ⟨w, n, hit, ?_⟩
      intro u le kept
      obtain ⟨z, seen, stable⟩ := Image.readAll_getElem?
        (read u (keep.trans ⟨le, kept⟩)) j i slot
      cases seen.symm.trans hit
      exact stable
    · cases req with
      | none => exact .none _ _
      | some shape =>
        cases shape <;> try contradiction
        exact .of_holds (.constructorHeap _ _ _ (State.allocate_lookup ..)
          ⟨r.info.cidx, r.info.size, r.info.usize, r.info.ssize⟩ (of_decide_eq_true ok)
          ⟨rfl, _, _, _, rfl, arity, List.length_replicate .., bytes⟩)

/-- The selector consumes the first object argument and may switch on
subsequent enum parameters, all of which must be present in the ABI. -/
structure Frame (i : Input) (ctx : ShapeContext) (r : Root) (xs : List UInt8)
    (x : Param .impure) (ps : List (Param .impure)) : Prop where
  params : i.declaration.params.toList = x :: ps
  arity : xs.length = ps.length
  present : (x :: ps).all (fun p => !p.type.isVoid) = true
  distinct : ((x :: ps).map (·.fvarId.name)).Nodup
  shape : FieldLayout.accepts (ctx x.fvarId) r.view = true
  rest : ps.all (fun p => (ctx p.fvarId).isNone) = true

def scalars (xs : List UInt8) : List SourceValue := xs.map fun b => .scalar (.uint8 b)

def slots (xs : List UInt8) : Mixed.Slots := none :: xs.map fun b => some (.uint8 b)

variable {i : Input} {ctx : ShapeContext} {r : Root} {xs : List UInt8}
  {x : Param .impure} {ps : List (Param .impure)}

theorem Frame.shaped (frame : Frame i ctx r xs x ps)
    {s : State} {v} (first : Shaped s.heap (ctx x.fvarId) v) :
    ParametersShaped ctx s.heap i.declaration.params.toList (v :: scalars xs) := by
  rw [frame.params]
  refine ⟨first, ?_⟩
  have rest := frame.rest
  have len := frame.arity
  clear frame first
  induction ps generalizing xs with
  | nil => cases xs <;> first | trivial | contradiction
  | cons p ps ih =>
    cases xs with
    | nil => contradiction
    | cons b bs =>
      simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at rest
      refine ⟨?_, ih rest.2 (Nat.succ.inj len)⟩
      rw [rest.1]
      exact .none _ _

def Rep (i : Input) (ctx : ShapeContext) (r : Root) (xs : List UInt8) (x : Param .impure)
    (call : ClightCall i.program i.treeRuntime) : Prop :=
  ∃ s : State, ∃ v reserved a, Seen r s v ∧ Shaped s.heap (ctx x.fvarId) v ∧
    ParametersTyped i.declaration.params.toList (v :: scalars xs) ∧
    AllocationStateRelation Field.ids reserved a s call.memory ∧
    CountsReady 0 a s call.memory ∧ ScalarHeapReady a s call.memory ∧
    (∀ block, reserved block → call.memory.validBlock block) ∧
    a.ArgumentsRelation (v :: scalars xs) call.arguments ∧
    ArgumentsCasted i.program i.treeRuntime call.memory (i.function.parameters.map Prod.snd)
      call.arguments

private theorem inject (v : SourceValue) (xs : List UInt8) :
    Mixed.inject (slots xs) (v :: List.replicate xs.length (.tagged 0)) = v :: scalars xs := by
  simp only [slots, Mixed.inject, List.cons.injEq, true_and]
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, Mixed.inject, scalars] at *
    exact congrArg (List.cons _) ih

/-- One concrete caller exists for every checked frame. -/
theorem witness (frame : Frame i ctx r xs x ps) (sig : Mixed.signature i (slots xs)) :
    ∃ call, Rep i ctx r xs x call := by
  obtain ⟨initial, init, address, start, objects, world⟩ := i.emptyInitialWorld
  let source := GroundStatics.initialSourceOf start.sourceNext objects
  have base : StaticStart i.program (fun _ => False) start source initial :=
    ⟨_, _, _, _, _, init, world, fun _ h => h.elim, rfl⟩
  have first : Built i.program source [] :=
    ⟨_, _, .start base base.scalarHeapReady, by simp⟩
  obtain ⟨s, v, ⟨a, m, placed, values⟩, read, shape⟩ := first.root r frame.shape
  obtain ⟨ready, valid⟩ := (placed.reachedFrom (StaticStart.ready Field.ids)).ready
    (StaticStart.ready Field.ids)
  have scalar := placed.scalarHeapReady (StaticStart.ready Field.ids)
  obtain ⟨typed, args, rel, cast⟩ := sig.arguments (program := i.program) (runtime := i.treeRuntime)
    (memory := m) (allocation := a) (args := v :: List.replicate xs.length (.tagged 0))
    (by simp [frame.params, frame.arity]) (by
      intro w mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact values _ List.mem_cons_self
      cases (List.mem_replicate.mp mem).2
      exact Field.zero a)
  rw [inject] at typed rel
  rw [nonvoidEntries_of_nonvoid (by
    rw [frame.params]
    intro p mem
    simpa using List.all_eq_true.mp frame.present p mem)] at rel
  exact ⟨⟨args, m, .stop⟩, s, v, _, a, read, shape, typed, ready.1, ready.2.1, scalar, valid,
    rel, cast⟩

noncomputable def inputs (i : Input) (ctx : ShapeContext) (r : Root) (xs : List UInt8)
    (x : Param .impure) (ps : List (Param .impure)) (frame : Frame i ctx r xs x ps)
    (sig : Mixed.signature i (slots xs)) :
    Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ := Rep i ctx r xs x
  covers _ := witness frame sig

end CertiLean.EndToEnd.RecordTest
