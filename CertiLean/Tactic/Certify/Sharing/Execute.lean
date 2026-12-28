/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Operations
public import CertiLean.Tactic.Certify.Calls.Promise

/-!
# Concrete execution of the interning operations

The simulation uses the same memory rules for fields, allocation,
counting and factory calls as the surrounding checked program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model (Answer intObject)
open CertiLean.Tactic.Certify.ArrayCall (ArrayTieAt)
open CertiLean.Tactic.Certify.ByteArrayCall (ByteArrayHeld PayloadTie)

variable {ids : ProjectionHeaderClight.Identifiers} {base : BlockAllocation}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {ghost : MpzGhost} {rt : Runtime.Interface}
  {apply : CheckedTable.Application} {codes : Name → Value}

/-- A performed increment changes the concrete count by the same amount,
including the three references acquired by a fresh representative. -/
private theorem raised {w : BlockAllocation} {v : SourceValue} {word : Value}
    {n : USize} {m out : Memory.State} {s t : CertiLean.Runtime.State}
    (related : w.ValueRelation v word)
    (step : CertiLean.Runtime.Increment v n.toNat true false s t)
    (effect : IncrementTarget w v n m out) : Retained n m word out := by
  cases step with
  | taggedChecked payload =>
    obtain rfl := related.representation.eq_long_of_tagged
    exact .inl ⟨taggedWord_mod_two payload, effect⟩
  | heap =>
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    exact .inr ⟨_, rfl, effect⟩

/-- Both special-tag paths read the tag from the mapped heap block. -/
private theorem readSpecial {reserved : Block → Prop} {w : BlockAllocation}
    {s : CertiLean.Runtime.State} {m : Memory.State} {addr obj}
    (rel : AllocationStateRelation ids reserved w s m)
    (otherHeaders : OtherHeaders w.embedding s.heap m)
    (below : addr < w.sourceNext) (lookup : s.heap addr = some obj)
    (other : ¬ ∃ fields words area, obj.payload = .constructor fields words area) :
    HeaderTagRelation m (w.embedding addr) obj.header.tag := by
  apply otherHeaders _ _ lookup other
  unfold Memory.State.validBlock
  rw [rel.targetNext_eq]
  exact w.embedding.maps_below below

/-- Each permitted operation has an actual memory execution. Closure
results come from the caller's ordinary fixed-arity application rule. -/
theorem simulates [route : ghost.Route base]
    (law : ForeignCalls.Laws ghost base fresh good)
    (releases : ReleasesObjects (WithCounts 0 good))
    (applications : CountedApplicationsRefineWith rt ids codes apply 0 [good])
    (others : ∀ a s m, good a s m → OtherHeaders a.embedding s.heap m)
    (scalars : ∀ a s m, good a s m → ScalarHeapReady a s m)
    (arrays : ∀ a s m, good a s m → @ArrayTieAt .constant (fun _ => .uncounted) a s m)
    (bytes : ∀ a s m, good a s m → PayloadTie ByteArrayHeld a s m)
    (space : ∀ a s m, good a s m → PayloadPart (BytePart ByteSpace) false a s m)
    (closures : ∀ a s m, good a s m → EmbeddedClosureHeapRelation a.embedding codes s.heap m) :
    Simulates ids (WithCounts 0 good) (SourceOp apply) (TargetOp ids ghost rt) := by
  intro op args s t v step reserved w m words rel held live related
  cases step with
  | @skip s addr obj kind lookup other allowed tag =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      have read := readSpecial rel (others _ _ _ held.2) below lookup other
      rw [tag] at read
      exact ⟨_, _, _, .skip allowed read, .refl rel held, head⟩
  | @visit s addr obj kind lookup other allowed tag =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      have read := readSpecial rel (others _ _ _ held.2) below lookup other
      rw [tag] at read
      exact ⟨_, _, _, .visit allowed read, .refl rel held, head⟩
  | array lookup shape =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      obtain ⟨_, block, _⟩ := arrays _ _ _ held.2 _ _ _ _ _ lookup shape
      exact ⟨_, _, _, .array block.1, .refl rel held, head⟩
  | @element s addr obj n c xs i x lookup shape inside get =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      obtain ⟨values, block, fields⟩ := arrays _ _ _ held.2 _ _ _ _ _ lookup shape
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
      have hv : i < values.length := by rw [block.2.1]; exact inside
      exact ⟨_, _, _, .element (block.2.2.1 i hv), .refl rel held, fields i hi hv⟩
  | bytes lookup shape =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      have hdr := space _ _ _ held.2 _ _ lookup (fun h => nomatch h) _ _ _ shape
      have read := bytes _ _ _ held.2 _ _ lookup _ _ _ shape
      exact ⟨_, _, _, .bytes hdr read, .refl rel held, head⟩
  | @number s addr obj i lookup shape =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      have read := (law.table.tie held.2).2 below lookup shape
      obtain ⟨_, _, made⟩ := ForeignCalls.roomy law rel held.2 m (Nat.le_refl _) i
      obtain ⟨rfl, allocated, reading, stable, count, writable⟩ := made
      obtain ⟨step, result⟩ := StepsTo.allocate
        ((CountsReady.keepsAllocation 0).and (law.insert.keepsAllocation law.table.jump))
        rel held live (Tactic.Header.IntArithRun.intObject_valid i)
        (fun _ _ _ => nofun) allocated ⟨.one rfl count writable, law.number reading⟩
      exact ⟨_, _, _, .number read ⟨rfl, allocated, reading, stable, count, writable⟩, step, result⟩
  | @node s addr obj fields area lookup shape tag arity aligned =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      have read := (rel.constructors _ _ _ _ _ lookup shape).headerRead
      have data := (scalars _ _ _ held.2 _ _ _ _ _ lookup shape).scalarRead
      exact ⟨_, _, _, .node tag (refs := obj.header.references) (by
        have header : obj.header = ⟨obj.header.references, obj.header.tag, fields.length⟩ := by
          rw [← arity]
        exact header ▸ read) aligned data,
        .refl rel held, head⟩
  | @field s addr obj fields us bytes i value lookup shape get =>
    cases related with
    | cons object tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp object
      have heap := rel.constructors _ _ _ _ _ lookup shape
      obtain ⟨_, valueRel, read⟩ := heap.layout.objectFieldRead _ _ get
      exact ⟨_, _, _, .field read, .refl rel held, ⟨valueRel, heap.objectFieldsAllocated _ _ get⟩⟩
  | retain small inc =>
    cases related with
    | cons object tail =>
      cases tail
      obtain ⟨_, more, effect⟩ := StepsTo.exists_incrementTarget law.table.increment
        small rel held inc
      exact ⟨_, _, _, .retain (raised object inc effect), more, ⟨.tagged 0 (by decide), trivial⟩⟩
  | release obj dec =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, step, more⟩ := releases.exists_decrementWord rel held head obj dec
      exact ⟨_, _, _, .release step, more, ⟨.tagged 0 (by decide), trivial⟩⟩
  | applyFn len applied =>
    cases related with
    | @cons _ fn _ targets head tail =>
      obtain ⟨_, _, _, invoked, ext, frame, last, counts, _, kept, value⟩ :=
        (applications _ _ _ _ _ applied).2 _ len reserved w m fn targets rel held.1
          (closures _ _ _ held.2) (fun _ member => (List.mem_singleton.mp member).symm ▸ held.2)
          live (.cons head tail)
      exact ⟨_, _, _, .applyFn invoked,
        ⟨ext, frame, last, counts, kept _ List.mem_cons_self⟩, value⟩
  | @allocate s x args fits objects =>
    have shares : ForeignCalls.Shares w args words x.kept := fun i inside =>
      ⟨objects i inside, ForeignCalls.argumentAt related i⟩
    obtain ⟨_, _, _, built, _⟩ := Contract.exists_builds (args := words)
      (fun _ => 0) route.framed x (ForeignCalls.roomy law rel held.2) fits
      fun i inside => Tactic.Certify.PromiseCall.isWord (objects i inside)
        (ForeignCalls.argumentAt related i)
    obtain ⟨_, more, value⟩ := ForeignCalls.returns law rel held live shares fits built
    exact ⟨_, _, _, .allocate built, more, value⟩
  | immediate =>
    cases related with
    | cons head tail =>
      cases tail
      obtain rfl := head.representation.eq_long_of_tagged
      exact ⟨_, _, _, .immediate, .refl rel held, head⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
