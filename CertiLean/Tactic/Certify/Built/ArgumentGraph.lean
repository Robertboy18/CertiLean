/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.HeapImage
public import CertiLean.Tactic.Certify.Built.Objects
public import CertiLean.Tactic.Certify.Built.ScalarArrays
public import CertiLean.Tactic.Certify.Route.StringWrites
public import CertiLean.Tactic.Closing.ArrayArguments

/-! # Placing argument graphs in an arbitrary caller memory

The graph describes only the source objects, in allocation order. Edges
point to earlier objects and may share children. Placement allocates the
blocks and proves the representation of every reachable object.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (CapacityFits arrayObject intObject stringObject stringObject_valid)

namespace ArgumentGraph

/-- Object fields can hold boxed values and references to earlier nodes. -/
def Fields (s : CertiLean.Runtime.State) (vs : List CertiLean.Runtime.Value) : Prop :=
  ∀ v ∈ vs, match v with
    | .tagged n => n < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64
    | .heap a => a < s.next
    | .scalar _ => False

variable {s : CertiLean.Runtime.State} {vs : List CertiLean.Runtime.Value}
  {a : BlockAllocation}

/-- Every field is an object value. -/
theorem Fields.objects (ok : Fields s vs) : CertiLean.Runtime.allObjectValues vs := by
  intro v mem
  have h := ok v mem
  cases v <;> first | trivial | contradiction

/-- Read the edge in the embedding constructed so far. -/
theorem Fields.word (ok : Fields s vs) (eq : s.next = a.sourceNext)
    (v) (mem : v ∈ vs) : ∃ w, a.ValueRelation v w := by
  have h := ok v mem
  cases v with
  | heap i => exact ⟨_, .mk (.heap _) (eq ▸ (show i < s.next from h))⟩
  | tagged n => exact ⟨_, .mk (.tagged n h) trivial⟩
  | scalar => contradiction

/-- Translate the fields together, preserving their order. -/
theorem Fields.words (ok : Fields s vs) (eq : s.next = a.sourceNext) :
    ∃ ws, a.ArgumentsRelation vs ws := by
  induction vs with
  | nil => exact ⟨[], .nil⟩
  | cons v vs ih =>
    obtain ⟨w, word⟩ := ok.word eq v List.mem_cons_self
    obtain ⟨ws, words⟩ := ih fun x mem => ok x (List.mem_cons_of_mem v mem)
    exact ⟨w :: ws, .cons word words⟩

end ArgumentGraph

/-- Source states built from finite argument graphs. Each allocation checks
the size and fields of its input. A count store can record sharing or mark
an object persistent. No C memory, block relation or call proof is an input. -/
inductive ArgumentGraph (pointers : Name → Value) : CertiLean.Runtime.State → Prop
  | empty : ArgumentGraph pointers .empty
  | array {s cap vs} (prev : ArgumentGraph pointers s) (fit : CapacityFits cap)
      (room : vs.length ≤ cap) (ok : ArgumentGraph.Fields s vs) :
      ArgumentGraph pointers (s.allocate (arrayObject cap vs)).1
  | string {s} (prev : ArgumentGraph pointers s) (text : String)
      (fit : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
      ArgumentGraph pointers (s.allocate (.initialString text)).1
  | ctor {s info vs words bytes} (prev : ArgumentGraph pointers s)
      (ready : CtorReady RuntimeLimits.lean64 info) (ok : ArgumentGraph.Fields s vs)
      (arity : vs.length = info.size) (nw : words.length = info.usize)
      (nb : bytes.length = info.ssize) :
      ArgumentGraph pointers (s.allocate (constructorWith info vs words bytes)).1
  | closure {s f n vs b off} (prev : ArgumentGraph pointers s) (fit : n < 2 ^ 16)
      (ok : ArgumentGraph.Fields s vs) (few : vs.length < n)
      (pointer : pointers f = .pointer b off) :
      ArgumentGraph pointers (s.allocateClosure f n vs).1
  | cell {s} {o : CertiLean.Runtime.HeapObject} {vs}
      (prev : ArgumentGraph pointers s) (valid : o.Valid RuntimeLimits.lean64)
      (single : o.header.references = .singleThreaded 1)
      (contents : o.payload.elements? false true = some vs) (ok : ArgumentGraph.Fields s vs) :
      ArgumentGraph pointers (s.allocate o).1
  | big {s} (prev : ArgumentGraph pointers s) (n : Int) :
      ArgumentGraph pointers (s.allocate (intObject n)).1
  | count {s i o before} (prev : ArgumentGraph pointers s) (found : s.heap i = some o)
      (single : o.header.references = .singleThreaded before) (n : Nat) (fit : n < 2 ^ 31) :
      ArgumentGraph pointers (s.replaceObject i (o.withReferences
        (if n = 0 then .uncounted else .singleThreaded n)))

/-- A closed class of source graphs. Arguments can use the ordinary objects.
A replay can also leave freed slots, reserve space in strings and allocate packed arrays. -/
structure GraphBuilder (extended : Bool) (P : CertiLean.Runtime.State → Prop) : Prop where
  empty : P .empty
  skip (enabled : extended = true) {s} (prev : P s) : P { s with next := s.next + 1 }
  array {s cap vs} (prev : P s) (fit : CapacityFits cap)
      (room : vs.length ≤ cap) (ok : ArgumentGraph.Fields s vs) :
      P (s.allocate (arrayObject cap vs)).1
  scalarArray (enabled : extended = true) {s width size cap data} (prev : P s)
      (small : width < 128) (length : List.length data = width * size)
      (room : size ≤ cap) (fits : 24 + width * cap < 2 ^ 64) :
      P (s.allocate ⟨⟨.singleThreaded 1, 248, width⟩,
        .scalarArray width size cap data⟩).1
  string {s} (prev : P s) (text : String) (cap : Nat)
      (room : text.utf8ByteSize + 1 ≤ cap) (fit : 32 + cap < UInt64.size)
      (literal : extended = false → cap = text.utf8ByteSize + 1) :
      P (s.allocate (stringObject text cap)).1
  ctor {s info vs words bytes} (prev : P s)
      (ready : CtorReady RuntimeLimits.lean64 info) (ok : ArgumentGraph.Fields s vs)
      (arity : vs.length = info.size) (nw : words.length = info.usize)
      (nb : bytes.length = info.ssize) :
      P (s.allocate (constructorWith info vs words bytes)).1
  count {s i o before} (prev : P s) (found : s.heap i = some o)
      (single : o.header.references = .singleThreaded before) (n : Nat) (fit : n < 2 ^ 31) :
      P (s.replaceObject i (o.withReferences
        (if n = 0 then .uncounted else .singleThreaded n)))

/-- Placement starts in the caller's actual memory and preserves its blocks. -/
def PlacedGraph (pointers : Name → Value) (digits : DigitTable) (initial : Memory.State)
    (s : CertiLean.Runtime.State) : Prop :=
  ∃ a m, a.digits = digits ∧ initial.PreservesExistingBlocks m ∧
    HeapHeld .all pointers True initial.validBlock a s m

/-- The same allocation proofs realize both kinds of graphs. Packed arrays
use the exact width, size, capacity and stored bytes of their source image. -/
theorem PlacedGraph.builder (pointers : Name → Value) (digits : DigitTable)
    (initial : Memory.State) (extended : Bool) :
    GraphBuilder extended (PlacedGraph pointers digits initial) where
  empty := by
    exact ⟨BlockAllocation.entry initial.nextBlock digits, initial, rfl, .refl _,
      rfl, rfl, ⟨nofun, nofun⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => h, nofun⟩
  skip := by
    -- A freed slot has no source object. Reserve its address in the
    -- embedding using a fresh block, without adding an object to the heap.
    intro _ s ih
    obtain ⟨a, m, same, kept, held⟩ := ih
    obtain ⟨out, step, later⟩ := held.exists_array (capacity := 0) (elements := [])
      (by unfold CapacityFits; decide) (Nat.le_refl _) (by intro v h; cases h) .nil
    refine ⟨a.extend, out, same, kept.trans step, later.sourceNext_eq, later.targetNext_eq,
      ⟨?_, held.wellFormed.validObjects⟩, later.avoidsReserved, later.reservedValid, ?_⟩
    · intro i o found
      exact Nat.lt_succ_of_lt (held.wellFormed.heapBelowNext i o found)
    · intro i o found
      have lt := held.wellFormed.heapBelowNext i o found
      exact later.objects i o (by
        simp only [CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert,
          ite_eq_right (Nat.ne_of_lt lt)]
        exact found)
  array := by
    intro s cap vs ih fit room ok
    obtain ⟨a, m, same, kept, held⟩ := ih
    obtain ⟨ws, rel⟩ := ok.words held.sourceNext_eq
    obtain ⟨_, step, good⟩ := held.exists_array fit room ok.objects rel
    exact ⟨a.extend, _, same, kept.trans step, good⟩
  scalarArray := by
    intro _ s width size cap data ih small length room fits
    obtain ⟨a, m, same, kept, held⟩ := ih
    obtain ⟨_, step, good⟩ := held.exists_scalarArray small length room fits
    exact ⟨a.extend, _, same, kept.trans step, good⟩
  string := by
    intro s ih text cap room fit _
    obtain ⟨a, m, same, kept, held⟩ := ih
    obtain ⟨out, storage, made⟩ := Contract.StringStorage.exists m text.length
      (cells := Memory.injectBytes (CertiLean.Runtime.stringRuntimeBytes text))
      (by simpa [Memory.injectBytes] using room) fit
    have block := StringBlock.of_storage storage room fit
    exact ⟨a.extend, out, same, kept.trans made.1,
      (held.place (stringObject_valid room) (fun _ _ _ => nofun) made
        (.one rfl block.one (block.validAccess (by decide)
          (by simp [Memory.chunkSize]; omega) (by decide)))
        (.writtenString block)).2⟩
  ctor := by
    intro s info vs words bytes ih ready ok arity nw nb
    obtain ⟨a, m, same, kept, held⟩ := ih
    obtain ⟨ws, rel⟩ := ok.words held.sourceNext_eq
    obtain ⟨_, step, good⟩ := held.exists_constructor ready arity rel ok.objects nw nb
    exact ⟨a.extend, _, same, kept.trans step, good⟩
  count := by
    intro s i o before ih found single n fit
    obtain ⟨a, m, same, kept, held⟩ := ih
    obtain ⟨m', store⟩ := m.store_exists_of_validAccess .int32 (a.embedding i) 0
      (.int (Int32.ofNat n).toUInt32)
      ((held.objects i o found).counts.2.2 (by rw [single]; exact nofun))
    have fresh := held.avoidsReserved i (held.sourceNext_eq ▸ held.wellFormed.heapBelowNext i o found)
    refine ⟨a, m', same, kept.store fresh store, held.recount found ?_ ?_ ?_ store⟩
    · split
      · exact .inl rfl
      · exact .inr ⟨before, by rw [single]; rfl⟩
    · split
      · subst n; rfl
      · exact ⟨by omega, Int32.toInt_ofNat_of_lt (by omega)⟩
    · split
      · trivial
      · exact (show n + 0 < 2 ^ 31 from fit)

/-- Allocate each object with the existing runtime placement proofs. Keep
every older block of the initial memory, even across count stores. This works for each table of
digits, so a held heap can have big numbers whatever the table of the runtime is. -/
theorem ArgumentGraph.place {s pointers} (graph : ArgumentGraph pointers s) (digits : DigitTable)
    (initial : Memory.State) :
    ∃ a m, a.digits = digits ∧ initial.PreservesExistingBlocks m ∧
      HeapHeld .all pointers True initial.validBlock a s m := by
  have b := PlacedGraph.builder pointers digits initial false
  induction graph with
  | empty => exact b.empty
  | array _ fit room ok ih => exact b.array ih fit room ok
  | string _ text fit ih => exact b.string ih text _ (Nat.le_refl _) fit (fun _ => rfl)
  | ctor _ ready ok arity nw nb ih => exact b.ctor ih ready ok arity nw nb
  | closure _ fit ok few pointer ih =>
    obtain ⟨a, m, same, kept, held⟩ := ih
    obtain ⟨ws, rel⟩ := ok.words held.sourceNext_eq
    obtain ⟨_, step, good⟩ := held.exists_closure fit few pointer rel ok.objects
    exact ⟨a.extend, _, same, kept.trans step, good⟩
  | cell _ valid single contents ok ih =>
    obtain ⟨a, m, same, kept, held⟩ := ih
    obtain ⟨_, step, good⟩ :=
      held.exists_cell valid single contents ok.objects (ok.word held.sourceNext_eq)
    exact ⟨a.extend, _, same, kept.trans step, good⟩
  | big _ n ih =>
    obtain ⟨a, m, same, kept, held⟩ := ih
    obtain ⟨_, step, good⟩ := held.exists_bigNumber n
    exact ⟨a.extend, _, same, kept.trans step, good⟩
  | count _ found single n fit ih => exact b.count ih found single n fit

/-- All the objects of the allocated graph have their representation,
including the recorded count and the data of each array, string or forced thunk. -/
theorem ArgumentGraph.represented {pointers a state m reserved}
    (held : HeapHeld .all pointers True reserved a state m)
    (args : List CertiLean.Runtime.Value) : ArgumentObjectsRepresented a m state args := by
  intro i o _ found
  have obj := held.objects i o found
  have read := obj.reads rfl
  refine ⟨⟨obj.counts.1, obj.counts.2.2⟩, ?_⟩
  cases h : o.payload with
  | array size cap elements =>
    obtain ⟨ws, array, rel⟩ := read.1 _ _ _ h
    refine ⟨ws, ⟨array.1, array.2.1, array.2.2.1,
      fun counted => obj.writes rfl (counted trivial) _ _ _ h, ?_⟩, rel⟩
    intro one
    obtain ⟨rc, load, code⟩ := obj.counts.1
    rw [one] at code
    obtain rfl : rc = 1 := Int32.toInt_inj.mp (code.2.trans (by decide))
    exact load
  | string => exact (read.2 trivial).1 _ _ _ _ h
  | thunk v closure =>
    cases v with
    | none => trivial
    | some => exact (read.2 trivial).2 _ _ h
  | _ => trivial

end CertiLean.EndToEnd
