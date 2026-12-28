/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Execute
public import CertiLean.Tactic.Certify.CheckedTable.BlockFacts

/-!
# Reading constructor scalars and scalar arrays

The routine in runtime/sharecommon.cpp:194–201 copies size × width
bytes, even if the original array had spare capacity. Width one already
has a complete read rule. For other widths the callback invariant keeps
the header, the size, and each occupied byte. For constructors at
lines 219–245 the existing scalar-field invariant covers the USize
words as well as the byte area.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

open CertiLean.Runtime (HeapObject State)

/-- The extra loads for arrays outside the existing byte-array rule. -/
def Wide (_ : BlockAllocation) (o : HeapObject) (m : Memory.State) (b : Block) : Prop :=
  ∀ width n cap data, o.payload = .scalarArray width n cap data → width ≠ 1 →
    ScalarContents o.payload m b

/-- Reference-count updates and changes on other blocks preserve all
of the occupied bytes. -/
theorem wide_fact : BlockFact Wide where
  transport := fun _ _ _ _ _ _ _ same before _ _ _ _ eq other =>
    scalarContents_supply.reads.agrees (before _ _ _ _ eq other) same
  storeCount := fun store before _ _ _ _ eq other =>
    scalarContents_supply.reads.count (before _ _ _ _ eq other) store
  references := fun _ before => before

/-- Carry canonical string bytes unconditionally. The wrapper has no
ordinary string primitive whose presence would imply that invariant. -/
def Exact (need : RouteConfig) (code : Name → Value) (ghost : MpzGhost)
    (initial : BlockAllocation) :=
  AtBlocks.Along Wide (RouteTie need code True ghost initial)

variable {ids : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
  {code : Name → Value} {ghost : MpzGhost} {initial : BlockAllocation}
  {rt : Runtime.Interface} {apply : CheckedTable.Application}

/-- The exact byte image identifies the text, including internal zeros. -/
private theorem sameText {s t : String}
    (same : CertiLean.Runtime.stringRuntimeBytes s = CertiLean.Runtime.stringRuntimeBytes t) :
    s = t := by
  have equal : s.toByteArray = t.toByteArray :=
    ByteArray.ext (Array.toList_inj.mp (List.append_cancel_right same))
  cases s
  cases t
  cases equal
  rfl

/-- The old scalar span is read at the point of copying, after any
factory calls for the children. The fresh block gets the same USize
words and bytes, but its object fields are the representatives. -/
private theorem copy_record (framed : ghost.Framed)
    (scalars : need.scalars = true) (closures : need.closures = true)
    {reserved : Block → Prop} {w : BlockAllocation} {s : State} {m : Memory.State}
    {addr obj old words area} {fields : List SourceValue} {targets : List Value}
    (lookup : s.heap addr = some obj) (shape : obj.payload = .constructor old words area)
    (arity : obj.header.other = fields.length) (length : old.length = fields.length)
    (aligned : area.length % 8 = 0)
    (ready : CtorReady RuntimeLimits.lean64 (layout obj.header.tag fields.length words area))
    (objects : CertiLean.Runtime.allObjectValues fields)
    (rel : AllocationStateRelation ids reserved w s m)
    (held : WithCounts 0 (Exact need code ghost initial) w s m)
    (live : ∀ b, reserved b → m.validBlock b) (related : w.ArgumentsRelation fields targets) :
    ∃ u memory word, TargetOp ids ghost rt (.construct obj.header.tag words area)
        (.pointer (w.embedding.toBlock addr) .zero :: targets) m memory word ∧
      StepsTo (WithCounts 0 (Exact need code ghost initial)) ids reserved w m u
        (s.allocate (recordObject obj.header.tag fields words area)).1 memory ∧
      u.ValueRelation (.heap s.next) word := by
  let start := fun (a : BlockAllocation) (t : State) (mem : Memory.State) =>
    a = w ∧ t = s ∧ mem = m
  have entered : ∀ {a t mem}, start a t mem →
      ClosureCallerReady ids code a t mem reserved ∧ (∀ b, reserved b → mem.validBlock b) := by
    rintro a t mem ⟨rfl, rfl, rfl⟩
    exact ⟨⟨rel, held.1, held.2.1.closureHeap (by rw [closures]; exact Bool.or_true _)⟩, live⟩
  have first : CompleteFrom CompositeEnvironment.empty start code reserved w s m :=
    .start ⟨rfl, rfl, rfl⟩ (held.2.1.scalarHeap scalars)
  obtain ⟨allocated, alloc⟩ := ConstructorAllocationMemory.exists_transition m obj.header.tag
    fields.length words.length area.length
  obtain ⟨finalWords, finalBytes, out, setters, wordsSet, bytesSet⟩ := exists_setters
    (composites := CompositeEnvironment.empty) (words := words) (bytes := area)
    targets ready alloc rfl rfl
  have complete := first.construct ready rfl related.length_eq.symm related.entries
    objects alloc rfl rfl setters wordsSet bytesSet
  have final := ((complete.reachedFrom entered).ready entered).1
  have filled := complete.scalarHeapReady entered
  have fresh : ¬m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  have kept := setters.preservesExistingBlocks fresh
    (preservesExistingBlocks_storeObjectFields fresh 0 targets _ alloc.preservesExistingBlocks)
  refine ⟨w.extend, out, .pointer m.nextBlock .zero, ?_,
    ⟨w.extend_extends, kept.preservesReservedBlocks live, final.1, final.2.1, ?_⟩, ?_⟩
  · have read := (rel.constructors _ _ _ _ _ lookup shape).headerRead
    have data := held.2.1.scalarHeap scalars _ _ _ _ _ lookup shape
    have wordRead := data.usizeRead
    have byteRead := data.scalarRead
    have header : obj.header = ⟨obj.header.references, obj.header.tag, fields.length⟩ := by
      rw [← arity]
    rw [length] at read wordRead byteRead
    refine .construct (refs := obj.header.references) (allocated := allocated)
      (finalWords := finalWords) (finalBytes := finalBytes)
      ?_ aligned ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← related.length_eq]
    · exact header ▸ read
    · exact wordRead
    · exact byteRead
    · exact ready
    · exact alloc
    · exact setters
    · exact wordsSet
    · exact bytesSet
  · refine AtBlocks.alongAllocate wide_fact (RouteTie.keepsAllocation framed)
      rel rfl w.extend_extends kept.frontierMonotone
      (fun _ _ found => kept.agrees _ (rel.heapBlockValid found)) ⟨?_, ?_⟩ held.2
    · exact { released := fun _ => .of_cascades (.inl ⟨_, _, _, rfl⟩)
              scalarHeap := fun _ _ _ _ shape =>
                filled _ _ _ _ _ (CertiLean.Runtime.Heap.insert_self ..) shape }
    · intro _ _ _ _ eq
      cases eq
  · apply EmbeddedValueRelation.heap_iff.mpr
    rw [rel.sourceNext_eq, BlockAllocation.extend_new, rel.targetNext_eq]
    exact ⟨Nat.lt_succ_self _, rfl⟩

/-- Every extended operation has a concrete execution. The fresh block
stores precisely the old elements with capacity equal to the size. -/
theorem exact_simulates (framed : ghost.Framed) (arrays : need.arrays = true)
    (scalars : need.scalars = true) (closures : need.closures = true)
    (basic : Simulates ids (WithCounts 0 (Exact need code ghost initial))
      (SourceOp apply) (TargetOp ids ghost rt)) :
    Simulates ids (WithCounts 0 (Exact need code ghost initial))
      (ExtendedOp apply) (TargetOp ids ghost rt) := by
  intro op args s t v step reserved w m words rel held live related
  cases step with
  | basic hit => exact basic hit rel held live related
  | @record s addr obj fields words area lookup shape tag arity =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      have read := (rel.constructors _ _ _ _ _ lookup shape).headerRead
      have header : obj.header = ⟨obj.header.references, obj.header.tag, fields.length⟩ := by
        rw [← arity]
      exact ⟨_, _, _, .record tag (refs := obj.header.references)
        (words := words.length) (area := area.length) (header ▸ read), .refl rel held, head⟩
  | construct lookup shape arity length aligned ready objects =>
    cases related with
    | cons head tail =>
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      exact copy_record framed scalars closures lookup shape arity length aligned ready objects
        rel held live tail
  | text lookup shape =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      obtain ⟨_, bytes, read⟩ :=
        ((held.2.1.reads arrays).2 trivial).1 _ _ _ _ _ _ lookup shape
      obtain rfl := sameText bytes
      exact ⟨_, _, _, .text read, .refl rel held, head⟩
  | @scalarArray s addr obj width size cap data lookup shape other small bound length fits =>
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      have image := held.2.2 _ _ lookup _ _ _ _ shape other
      rw [shape] at image
      obtain ⟨out, block, alloc, count, write, tag, sizeLoad, loads⟩ :=
        exists_scalarArrayStorage m (size := size) small (Nat.le_of_eq length) fits
      have copy : ScalarContents (.scalarArray width size size data) out m.nextBlock := by
        intro _ _ _ _ eq
        cases eq
        exact ⟨block, sizeLoad, loads⟩
      have valid : (scalarObject width size data).Valid RuntimeLimits.lean64 :=
        ⟨Nat.one_pos, rfl, .inl rfl, small, Nat.le_refl _, length⟩
      have fresh := @RouteTie.Fresh.scalarStorage need code True ghost w.extend out m.nextBlock
        width size size data length (Nat.le_refl _) fits block tag sizeLoad loads
      obtain ⟨step, result⟩ := StepsTo.allocate
        ((CountsReady.keepsAllocation 0).and
          (AtBlocks.alongAllocate wide_fact (RouteTie.keepsAllocation framed)))
        rel held live valid (fun _ _ _ => nofun) alloc
        ⟨.one rfl count write, fresh, fun _ _ _ _ _ _ => copy⟩
      exact ⟨_, _, _, .scalarArray small bound length fits image alloc count write copy, step, result⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
