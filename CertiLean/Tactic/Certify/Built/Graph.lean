/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Built.Bytes
public import CertiLean.Tactic.Certify.Built.Opaque

/-!
# Constructing the target heap of a source graph

The caller describes source objects, their sizes, references to earlier objects
and counts. The construction chooses the blocks, contents and target words.
No memory or target layout is an input to the graph.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (CapacityFits arrayObject intObject)
open CertiLean.Runtime (HeapObject allObjectValues)

/-- A boxed immediate or a pointer to an object already in the source heap. -/
inductive GraphValue (s : CertiLean.Runtime.State) : SourceValue → Prop
  | small {n : Nat} (fits : n < 2 ^ 63) : GraphValue s (.tagged n)
  | pointer {a obj} (found : s.heap a = some obj) : GraphValue s (.heap a)

/-- A finite graph in construction order. Children may have multiple parents
and the caller can set any positive single-threaded count below saturation. -/
inductive HeapGraph (codes : Name → Value) (start : CertiLean.Runtime.State) :
    CertiLean.Runtime.State → Prop
  | empty : HeapGraph codes start start
  | array {s cap xs} (prior : HeapGraph codes start s)
      (fits : CapacityFits cap) (room : List.length xs ≤ cap)
      (values : ∀ v ∈ xs, GraphValue s v) :
      HeapGraph codes start (s.allocate (arrayObject cap xs)).1
  | ctor {s info fields words bytes} (prior : HeapGraph codes start s)
      (ready : CtorReady RuntimeLimits.lean64 info) (arity : List.length fields = info.size)
      (values : ∀ v ∈ fields, GraphValue s v)
      (sizes : List.length words = info.usize) (length : List.length bytes = info.ssize) :
      HeapGraph codes start (s.allocate (constructorWith info fields words bytes)).1
  | closure {s fn arity args block offset} (prior : HeapGraph codes start s)
      (fits : arity < 2 ^ 16) (partialArgs : List.length args < arity)
      (pointer : codes fn = .pointer block offset) (values : ∀ v ∈ args, GraphValue s v) :
      HeapGraph codes start (s.allocateClosure fn arity args).1
  | string {s} (prior : HeapGraph codes start s) (text : String)
      (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
      HeapGraph codes start (s.allocate (HeapObject.initialString text)).1
  | number {s} (prior : HeapGraph codes start s) (n : Int) :
      HeapGraph codes start (s.allocate (intObject n)).1
  | scalarArray {s width size cap bytes} (prior : HeapGraph codes start s)
      (small : width < 128) (length : List.length bytes = width * size) (room : size ≤ cap)
      (fits : 24 + width * cap < 2 ^ 64) :
      HeapGraph codes start (s.allocate ⟨⟨.singleThreaded 1, 248, width⟩,
        .scalarArray width size cap bytes⟩).1
  | cell {s children} (prior : HeapGraph codes start s) (obj : HeapObject)
      (valid : obj.Valid RuntimeLimits.lean64) (single : obj.header.references = .singleThreaded 1)
      (payload : obj.payload.elements? false true = some children)
      (values : ∀ v ∈ children, GraphValue s v) :
      HeapGraph codes start (s.allocate obj).1
  | share {s a obj before count} (prior : HeapGraph codes start s)
      (found : s.heap a = some obj) (single : obj.header.references = .singleThreaded before)
      (positive : 0 < count) (bound : count < 2 ^ 31) :
      HeapGraph codes start (s.replaceObject a (obj.withReferences (.singleThreaded count)))

variable {codes : Name → Value} {start s : CertiLean.Runtime.State} {w : BlockAllocation}
  {m : Memory.State} {reserved : Block → Prop} {layout : RouteNeeds} {strings : Prop}

/-- Every graph value has a target word in a realization of its source heap. -/
theorem GraphValue.word {v : SourceValue} (value : GraphValue s v)
    (held : HeapHeld layout codes strings reserved w s m) :
    v.IsObject ∧ ∃ target, w.ValueRelation v target := by
  cases value with
  | small fits => exact ⟨trivial, _, .mk (.tagged _ fits) trivial⟩
  | pointer found => exact ⟨trivial, _, held.pointer found⟩

/-- Realize the children of a new object in order, including repeated pointers. -/
theorem GraphValue.words {vs : List SourceValue} (values : ∀ v ∈ vs, GraphValue s v)
    (held : HeapHeld layout codes strings reserved w s m) :
    allObjectValues vs ∧ ∃ targets, w.ArgumentsRelation vs targets := by
  induction vs with
  | nil => exact ⟨by simp [allObjectValues], [], .nil⟩
  | cons v vs ih =>
    obtain ⟨_, _, word⟩ := (values v List.mem_cons_self).word held
    obtain ⟨_, _, words⟩ := ih fun x hx => values x (List.mem_cons_of_mem _ hx)
    exact ⟨fun x hx => ((values x hx).word held).1, _, .cons word words⟩

/-- The original persistent objects keep their payloads and their complete target blocks,
including any write permissions. Shared children can be reached from newly allocated objects. -/
structure PreservesPersistent (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State)
    (t : CertiLean.Runtime.State) (later : Memory.State) : Prop where
  lookup : ∀ {a obj}, s.heap a = some obj → obj.header.references = .uncounted →
    t.heap a = some obj
  stable : ∀ {a obj}, s.heap a = some obj → obj.header.references = .uncounted →
    m.AgreesAt later (w.embedding a)

namespace PreservesPersistent

/-- The empty graph preserves all objects. -/
theorem refl : PreservesPersistent w s m s m :=
  ⟨fun found _ => found, fun _ _ => .refl _ _⟩

/-- Composing graph segments does not move the blocks of the initial objects. -/
theorem trans {a : BlockAllocation} {t : CertiLean.Runtime.State} {mem later : Memory.State}
    (first : PreservesPersistent w start m s mem)
    (held : HeapHeld layout codes strings reserved w start m) (ext : w.Extends a)
    (second : PreservesPersistent a s mem t later) :
    PreservesPersistent w start m t later := by
  refine ⟨fun found rc => second.lookup (first.lookup found rc) rc, ?_⟩
  intro address obj found rc
  refine (first.stable found rc).trans ?_
  have kept := second.stable (first.lookup found rc) rc
  rw [ext.toBlock_eq ((held.relation dispatcherIds).heapAddressBelow found)] at kept
  exact kept

/-- Fresh allocation preserves every old object and block. -/
theorem allocate {obj : HeapObject} {later : Memory.State}
    (held : HeapHeld layout codes strings reserved w s m) (keep : m.PreservesExistingBlocks later) :
    PreservesPersistent w s m (s.allocate obj).1 later :=
  ⟨fun found _ => CertiLean.Runtime.State.allocate_lookup_of_below
    held.wellFormed.heapBelowNext obj found,
    fun found _ => keep.agrees _ (held.objects _ _ found).valid⟩

/-- A count store to a single-threaded object misses every persistent block. -/
theorem share {address before replacement value} {obj : HeapObject} {later : Memory.State}
    (held : HeapHeld layout codes strings reserved w s m)
    (found : s.heap address = some obj) (single : obj.header.references = .singleThreaded before)
    (store : m.store .int32 (w.embedding address) 0 value = some later) :
    PreservesPersistent w s m (s.replaceObject address replacement) later := by
  have different {a o} (lookup : s.heap a = some o) (rc : o.header.references = .uncounted) :
      a ≠ address := by
    rintro rfl
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    rw [rc] at single
    cases single
  have rel := held.relation dispatcherIds
  exact ⟨fun lookup rc =>
    (CertiLean.Runtime.Heap.insert_other _ _ _ _ (different lookup rc)).trans lookup,
    fun lookup rc => Memory.State.store_agreesAt_of_ne (fun eq => different lookup rc
      (w.embedding.injective_below (rel.heapAddressBelow lookup)
        (rel.heapAddressBelow found) eq)) store⟩

end PreservesPersistent

/-- Construct the target heap for a graph, preserving the initial allocation, its table of digits and
the blocks reserved for globals. Every fact that the storage of a scalar array gives
(`ScalarSupply`), such as the permissions that a writer needs, is carried through every
allocation and reference-count store. -/
theorem HeapGraph.realizeSupplying (graph : HeapGraph codes start s)
    (held : HeapHeld layout codes strings reserved w start m) :
    ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld layout codes strings reserved later s memory ∧
      PreservesPersistent w start m s memory ∧
      ∀ {held counted}, ScalarSupply held → PayloadPart held counted w start m →
        PayloadPart held counted later s memory := by
  induction graph with
  | empty => exact ⟨_, _, .refl _, rfl, .refl _ _, held, .refl, fun _ => id⟩
  | array _ fits room values ih =>
    obtain ⟨_, _, extends_, same, kept, h, stable, carried⟩ := ih
    obtain ⟨objects, _, words⟩ := GraphValue.words values h
    obtain ⟨_, keep, after⟩ := h.exists_array fits room objects words
    exact ⟨_, _, extends_.trans (BlockAllocation.extend_extends _), same,
      kept.trans (keep.preservesReservedBlocks h.reservedValid), after,
      stable.trans held extends_ (.allocate h keep), fun fact part =>
        fact.allocate (carried fact part) h (BlockAllocation.extend_extends _) keep
          (fact.allocated fun _ _ _ _ => nofun)⟩
  | ctor _ ready arity values sizes length ih =>
    obtain ⟨_, _, extends_, same, kept, h, stable, carried⟩ := ih
    obtain ⟨objects, _, words⟩ := GraphValue.words values h
    obtain ⟨_, keep, after⟩ := h.exists_constructor ready arity words objects sizes length
    exact ⟨_, _, extends_.trans (BlockAllocation.extend_extends _), same,
      kept.trans (keep.preservesReservedBlocks h.reservedValid), after,
      stable.trans held extends_ (.allocate h keep), fun fact part =>
        fact.allocate (carried fact part) h (BlockAllocation.extend_extends _) keep
          (fact.allocated fun _ _ _ _ => nofun)⟩
  | closure _ fits partialArgs pointer values ih =>
    obtain ⟨_, _, extends_, same, kept, h, stable, carried⟩ := ih
    obtain ⟨objects, _, words⟩ := GraphValue.words values h
    obtain ⟨_, keep, after⟩ := h.exists_closure fits partialArgs pointer words objects
    exact ⟨_, _, extends_.trans (BlockAllocation.extend_extends _), same,
      kept.trans (keep.preservesReservedBlocks h.reservedValid), after,
      stable.trans held extends_ (.allocate h keep), fun fact part =>
        fact.allocate (carried fact part) h (BlockAllocation.extend_extends _) keep
          (fact.allocated fun _ _ _ _ => nofun)⟩
  | string _ text fits ih =>
    obtain ⟨_, _, extends_, same, kept, h, stable, carried⟩ := ih
    obtain ⟨_, _, ext, digits, keep, after⟩ := h.exists_string text fits
    exact ⟨_, _, extends_.trans ext, digits.trans same,
      kept.trans (keep.preservesReservedBlocks h.reservedValid), after,
      stable.trans held extends_ (.allocate h keep),
      fun fact part => fact.allocate (carried fact part) h ext keep
        (fact.allocated fun _ _ _ _ => nofun)⟩
  | number _ n ih =>
    obtain ⟨_, _, extends_, same, kept, h, stable, carried⟩ := ih
    obtain ⟨_, keep, after⟩ := h.exists_bigNumber n
    exact ⟨_, _, extends_.trans (BlockAllocation.extend_extends _), same,
      kept.trans (keep.preservesReservedBlocks h.reservedValid), after,
      stable.trans held extends_ (.allocate h keep), fun fact part =>
        fact.allocate (carried fact part) h (BlockAllocation.extend_extends _) keep
          (fact.allocated fun _ _ _ _ => nofun)⟩
  | scalarArray _ small length room fits ih =>
    obtain ⟨_, _, extends_, same, kept, h, stable, carried⟩ := ih
    obtain ⟨_, storage, keep, after, sized, read⟩ := h.exists_scalarArrayStorage small length room fits
    refine ⟨_, _, extends_.trans (BlockAllocation.extend_extends _), same,
      kept.trans (keep.preservesReservedBlocks h.reservedValid), after,
      stable.trans held extends_ (.allocate h keep), fun fact part =>
        fact.allocate (carried fact part) h (BlockAllocation.extend_extends _) keep
          (fact.allocated ?_)⟩
    intro width n cap xs eq
    cases eq
    rw [h.sourceNext_eq, BlockAllocation.extend_new, ← h.targetNext_eq]
    exact ⟨storage, sized, read⟩
  | cell _ obj valid single payload values ih =>
    obtain ⟨_, _, extends_, same, kept, h, stable, carried⟩ := ih
    obtain ⟨_, keep, after⟩ := h.exists_cell valid single payload (GraphValue.words values h).1
      fun v hv => ((values v hv).word h).2
    refine ⟨_, _, extends_.trans (BlockAllocation.extend_extends _), same,
      kept.trans (keep.preservesReservedBlocks h.reservedValid), after,
      stable.trans held extends_ (.allocate h keep), fun fact part =>
        fact.allocate (carried fact part) h (BlockAllocation.extend_extends _) keep
          (fact.allocated ?_)⟩
    intro width n cap xs eq
    rw [eq] at payload
    cases payload
  | share _ found single positive bound ih =>
    obtain ⟨_, _, extends_, same, kept, h, stable, carried⟩ := ih
    obtain ⟨_, store, after⟩ := h.exists_countStore found single positive bound
    have rel := h.relation dispatcherIds
    refine ⟨_, _, extends_, same, kept.trans ⟨?_, ?_⟩, after,
      stable.trans held extends_ (.share h found single store), fun fact part =>
      PayloadPart.recount fact.reads (carried fact part) rel found store
        fun _ => by rw [single]; exact nofun⟩
    · rw [h.targetNext_eq, after.targetNext_eq]
      exact Nat.le_refl _
    · intro b inside
      refine Memory.State.store_agreesAt_of_ne ?_ store
      intro eq
      exact h.avoidsReserved _ (h.sourceNext_eq ▸ h.wellFormed.heapBelowNext _ _ found)
        (eq ▸ inside)

/-- Forget the size and data loads while retaining all storage guarantees. -/
theorem HeapGraph.realizeKeeping (graph : HeapGraph codes start s)
    (held : HeapHeld layout codes strings reserved w start m) :
    ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld layout codes strings reserved later s memory ∧
      PreservesPersistent w start m s memory ∧
      ∀ {held counted}, ScalarFact held → PayloadPart held counted w start m →
        PayloadPart held counted later s memory := by
  obtain ⟨_, _, ext, same, kept, h, stable, supply⟩ := graph.realizeSupplying held
  exact ⟨_, _, ext, same, kept, h, stable, fun fact => supply fact.supply⟩

/-- Realization with the original scalar storage guarantee. -/
theorem HeapGraph.realize (graph : HeapGraph codes start s)
    (held : HeapHeld layout codes strings reserved w start m) :
    ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld layout codes strings reserved later s memory ∧
      ∀ {held counted}, ScalarFact held → PayloadPart held counted w start m →
        PayloadPart held counted later s memory := by
  obtain ⟨_, _, ext, same, kept, h, _, carried⟩ := graph.realizeKeeping held
  exact ⟨_, _, ext, same, kept, h, carried⟩

/-- A caller may interleave ordinary graph construction with opaque object
placements. Each promise refers to a task already in the heap.
The opaque objects have any count that a count word holds (`CountHeld`), shared by threads or not.
Ordinary nodes can refer back to any of the new objects. -/
inductive HeapGraph.Extended (codes : Name → Value) (start : CertiLean.Runtime.State) :
    CertiLean.Runtime.State → Prop
  | empty : Extended codes start start
  | ordinary {s t} (prior : Extended codes start s) (more : HeapGraph codes s t) :
      Extended codes start t
  | finished {s rc v} (prior : Extended codes start s) (value : GraphValue s v)
      (counts : CountHeld rc) :
      Extended codes start (s.allocate (opaqueObject rc .task (.task (.finished v)))).1
  | pending {s rc} (t : CertiLean.Runtime.TaskState) (prior : Extended codes start s)
      (valid : t.Valid) (unfinished : ∀ v, t ≠ .finished v)
      (closure : ∀ v, taskClosure t = some v → GraphValue s v)
      (dependency : ∀ a v, t = .waiting a v → ∃ h d, s.heap a = some ⟨h, .task d⟩)
      (deleted : t = .deactivated → rc = .uncounted) (counts : CountHeld rc) :
      Extended codes start (s.allocate (opaqueObject rc .task (.task t))).1
  | promise {s rc a header t} (prior : Extended codes start s)
      (found : s.heap a = some ⟨header, .task t⟩) (counts : CountHeld rc) :
      Extended codes start (s.allocate (opaqueObject rc .promise (.promise a))).1
  | external {s rc} (prior : Extended codes start s) (cls data : Nat) (counts : CountHeld rc) :
      Extended codes start (s.allocate (opaqueObject rc .external (.external cls data))).1

/-- The enlarged caller domain includes every previous graph unchanged. -/
theorem HeapGraph.extended (graph : HeapGraph codes start s) :
    HeapGraph.Extended codes start s := .ordinary .empty graph

/-- Place the ordinary chunks and opaque blocks in order. A later chunk
can use all earlier edges. Allocations preserve the reserved globals and
the facts about the storage of scalar arrays (`ScalarSupply`). -/
theorem HeapGraph.Extended.realizeSupplying (graph : HeapGraph.Extended codes start s)
    (held : HeapHeld layout codes strings reserved w start m) :
    ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld layout codes strings reserved later s memory ∧
      PreservesPersistent w start m s memory ∧
      ∀ {held counted}, ScalarSupply held → PayloadPart held counted w start m →
        PayloadPart held counted later s memory := by
  have step {a st mem p kind words rc} (ext : w.Extends a) (same : a.digits = w.digits)
      (kept : Memory.State.PreservesReservedBlocks reserved m mem)
      (h : HeapHeld layout codes strings reserved a st mem)
      (stable : PreservesPersistent w start m st mem)
      (carried : ∀ {held counted}, ScalarSupply held → PayloadPart held counted w start m →
        PayloadPart held counted a st mem)
      (fields : OpaqueFields a p kind words) (counts : CountHeld rc) :
      ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
        Memory.State.PreservesReservedBlocks reserved m memory ∧
        HeapHeld layout codes strings reserved later
          (st.allocate (opaqueObject rc kind p)).1 memory ∧
        PreservesPersistent w start m (st.allocate (opaqueObject rc kind p)).1 memory ∧
        ∀ {held counted}, ScalarSupply held → PayloadPart held counted w start m →
          PayloadPart held counted later (st.allocate (opaqueObject rc kind p)).1 memory := by
    obtain ⟨_, keep, after, _⟩ := h.exists_opaque fields counts
    refine ⟨_, _, ext.trans a.extend_extends, same,
      kept.trans (keep.preservesReservedBlocks h.reservedValid), after,
      stable.trans held ext (.allocate h keep), fun fact part =>
        fact.allocate (carried fact part) h a.extend_extends keep (fact.allocated ?_)⟩
    cases fields <;> exact fun _ _ _ _ => nofun
  induction graph with
  | empty => exact ⟨_, _, .refl _, rfl, .refl _ _, held, .refl, fun _ => id⟩
  | ordinary _ more ih =>
    obtain ⟨_, _, ext, same, kept, h, stable, carried⟩ := ih
    obtain ⟨_, _, ext', same', kept', h', stable', carried'⟩ := more.realizeSupplying h
    exact ⟨_, _, ext.trans ext', same'.trans same, kept.trans kept', h',
      stable.trans held ext stable', fun fact part =>
      carried' fact (carried fact part)⟩
  | finished _ value counts ih =>
    obtain ⟨_, _, ext, same, kept, h, stable, carried⟩ := ih
    obtain ⟨obj, _, related⟩ := value.word h
    exact step ext same kept h stable carried (.finished obj related) counts
  | pending t _ valid unfinished closure _ _ counts ih =>
    obtain ⟨a, mem, ext, same, kept, h, stable, carried⟩ := ih
    obtain ⟨word, canonical, _⟩ : ∃ word,
        Memory.decode .int64 (Memory.encode .int64 word) = word ∧
        match taskClosure t with
        | none => word = .long 0
        | some v => a.ValueRelation v word := by
      cases eq : taskClosure t with
      | none => exact ⟨.long 0, rfl, rfl⟩
      | some v =>
        obtain ⟨obj, _, related⟩ := (closure v eq).word h
        exact ⟨_, OnceStatics.decode_encode_int64_of_object related.representation obj, related⟩
    obtain ⟨withImp, keep, _, _⟩ := exists_taskImp mem word canonical
      (match t with | .deactivated => true | _ => false)
    obtain ⟨bound, placed⟩ := h.other keep.frontierMonotone fun address obj found =>
      keep.agrees _ (h.objects address obj found).valid
    obtain ⟨_, keep', after, _⟩ := placed.exists_opaque
      (.pending valid unfinished mem.nextBlock) counts
    have extension := (a.weakenTarget_extends _ bound).trans (BlockAllocation.extend_extends _)
    have preserve := keep.trans keep'
    exact ⟨_, _, ext.trans extension, same, kept.trans (preserve.preservesReservedBlocks h.reservedValid),
      after, stable.trans held ext (.allocate h preserve),
      fun fact part => fact.allocate (carried fact part) h extension preserve
        (fact.allocated fun _ _ _ _ => nofun)⟩
  | promise _ found counts ih =>
    obtain ⟨_, _, ext, same, kept, h, stable, carried⟩ := ih
    exact step ext same kept h stable carried (.promise (h.pointer found)) counts
  | external _ cls data counts ih =>
    obtain ⟨_, _, ext, same, kept, h, stable, carried⟩ := ih
    exact step ext same kept h stable carried (.external cls data) counts

/-- Forget the size and data loads while retaining all storage guarantees. -/
theorem HeapGraph.Extended.realizeKeeping (graph : HeapGraph.Extended codes start s)
    (held : HeapHeld layout codes strings reserved w start m) :
    ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld layout codes strings reserved later s memory ∧
      PreservesPersistent w start m s memory ∧
      ∀ {held counted}, ScalarFact held → PayloadPart held counted w start m →
        PayloadPart held counted later s memory := by
  obtain ⟨_, _, ext, same, kept, h, stable, supply⟩ := graph.realizeSupplying held
  exact ⟨_, _, ext, same, kept, h, stable, fun fact => supply fact.supply⟩

/-- Realization with the original scalar storage guarantee. -/
theorem HeapGraph.Extended.realize (graph : HeapGraph.Extended codes start s)
    (held : HeapHeld layout codes strings reserved w start m) :
    ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld layout codes strings reserved later s memory ∧
      ∀ {held counted}, ScalarFact held → PayloadPart held counted w start m →
        PayloadPart held counted later s memory := by
  obtain ⟨_, _, ext, same, kept, h, _, carried⟩ := graph.realizeKeeping held
  exact ⟨_, _, ext, same, kept, h, carried⟩

/-- For each graph over a given source state, construct a target heap in a world with the table of digits
`digits` and prove that every typed, terminating call in that heap returns to its caller, keeping the
reserved blocks. A big number of the given state is at a block that this table can read, so the statement
is for the table of the world that holds the state. -/
def GraphCalls (layout : RouteNeeds) (strings : Prop) (codes : Name → Value)
    (reserved : Block → Prop) (digits : DigitTable)
    (start : CertiLean.Runtime.State) (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (prims : CertiLean.Runtime.Primitives) (fn : Clight.Function) (decl : Decl .impure)
    (body : Code .impure) : Prop :=
  ∀ state, HeapGraph.Extended codes start state →
    ∃ allocation memory, allocation.digits = digits ∧
    HeapHeld layout codes strings reserved allocation state memory ∧
    ∀ args entry result final,
      ParametersTyped decl.params.toList args →
      bindParams (CertiLean.Runtime.model prims) decl.params.toList args
        (Source.Model.enter state) = some entry →
      Exec (CertiLean.Runtime.model prims) .empty entry body (.returned result final) →
      ∀ targets, allocation.ArgumentsRelation (nonvoidEntries decl.params.toList args) targets →
        ArgumentsCasted program (runtime allocation state.heap) memory
          (fn.parameters.map Prod.snd) targets →
        ∀ caller locals temps continuation temporary,
          ClightCallReturns program (runtime allocation state.heap) dispatcherIds
            reserved reserved fn targets caller locals temps continuation
            temporary memory allocation (GeneratedValueType · decl.type)
            (Source.Model.leave state final) result

/-- Realize the graph once for all arguments. The only extra values needed by
a reader of closed terms are those preserved in the reserved blocks. -/
theorem BuiltRuns.onGraphs {need : RouteNeeds} {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {prims : CertiLean.Runtime.Primitives} {fn : Clight.Function} {decl : Decl .impure}
    {body : Code .impure}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (runs : BuiltRuns need codes warm program runtime prims fn decl body)
    (held : HeapHeld layout codes strings reserved w start m)
    (sufficient : ∀ {a s m}, HeapHeld layout codes strings reserved a s m →
      HeapHeld need codes (RouteStrings program) reserved a s m)
    (later : ∀ a mem, w.Extends a → Memory.State.PreservesReservedBlocks reserved m mem →
      warm reserved a mem) :
    GraphCalls layout strings codes reserved w.digits start program runtime prims fn decl body := by
  intro state graph
  obtain ⟨allocation, memory, ext, same, kept, h, _⟩ := graph.realize held
  refine ⟨allocation, memory, same, h, ?_⟩
  intro args entry result final typed bound exec targets related casts caller locals temps k tmp
  obtain ⟨v, m', w', traces, steps, ext, -, frame, after, value, resultType⟩ :=
    runs args state entry result final typed bound exec _ _ _ _ ⟨sufficient h, later _ _ ext kept⟩
      related casts caller locals temps k tmp
  exact ⟨v, m', w', traces, steps, ext, frame, after.1.relation _, value, resultType⟩

/-- Every source graph over the initial state has a target layout from which
all terminating typed calls run, at each table of digits. No target memory or heap invariant is supplied
by the caller. A graph may share subobjects and contain closures, arrays,
thunks, references, scalar arrays, big numbers and strings. -/
def GraphRuns (codes : Name → Value) (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (prims : CertiLean.Runtime.Primitives) (fn : Clight.Function) (decl : Decl .impure)
    (body : Code .impure) : Prop :=
  ∃ initial address first objects,
    Global.initialMemory program.input = some initial ∧
    GroundValueInitialWorld program [] [] [] initial address first objects ∧
    ∀ digits : DigitTable, GraphCalls .all True codes (fun _ => False) digits
      (GroundStatics.initialSourceOf first.sourceNext objects) program runtime prims fn decl body

/-- Instantiate a held-heap claim on the graph constructed from the empty
initial world. The construction supplies every part of the active tie. -/
theorem BuiltRuns.graphRuns {need : RouteNeeds} {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {prims : CertiLean.Runtime.Primitives} {fn : Clight.Function} {decl : Decl .impure}
    {body : Code .impure}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (runs : BuiltRuns need codes warm program runtime prims fn decl body)
    (empty : ∀ a m, warm (fun _ => False) a m)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects) :
    GraphRuns codes program runtime prims fn decl body := by
  obtain ⟨initial, init, address, first, objects, world⟩ := found
  have started : StaticStart program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, init, world, fun _ => False.elim, rfl⟩
  exact ⟨initial, address, first, objects, init, world, fun digits =>
    runs.onGraphs (started.withDigits digits).heapHeld HeapHeld.of_all (fun _ _ _ _ => empty _ _)⟩

/-- A closure module with no table reads requires no warm objects. -/
theorem Closing.emptyTables (members : List Closing.Input) (input : Clight.ProgramInput)
    (value : Name → SourceValue) (a : BlockAllocation) (m : Memory.State) :
    Closing.TablesWarm members input [] [] value (fun _ => False) a m :=
  ⟨fun _ _ => StaticValues.placed_nil _ _ _ _ _, OnceStatics.warm_nil _ _ _ _ _⟩

end CertiLean.EndToEnd
