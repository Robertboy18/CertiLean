/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent
public import CertiLean.Simulation.Concrete.Heap.SetTag

/-!
# Simulating the walk of `lean_mark_persistent` on mixed heaps

`MarkState` relates a source state to a Clight memory for the walk of `lean_mark_persistent`: the
allocation relation (`AllocationStateRelation`), count words ready for increments (`CountsReady`),
and for each counted object one branch of `Traversable`: a constructor, an array with its
`ArrayBlock` and related elements, or an object without children whose header tag is an `AtomTag`.
`MarkState.stepOffGlobals` simulates one step of the source walk (`Runtime.MarkPersistentStep`) by
one step of the memory walk (`MarkPersistentMemoryStep`) on related worklists, keeping `MarkState`
and the reserved blocks, when no counted object sits at the block of a global (`OffGlobals`);
`MarkState.runOffGlobals` extends it to finite runs. `MarkState.step` and `MarkState.run` are the
forms where every global block is reserved (`MarkState.offGlobals`). `MarkState.of_constructors`
and `MarkState.of_arrays` build the state for heaps whose counted objects are constructors, or
constructors and arrays tied by `ArrayTie`.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean (RuntimeLimits)

variable {input : Clight.ProgramInput} {ids : ProjectionHeaderClight.Identifiers}
  {reserved : Block → Prop} {allocation : BlockAllocation} {room : Nat}
  {state later : CertiLean.Runtime.State} {memory marked : Memory.State}
  {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}

/-- A zero count needs no increment budget or write permission. Every other
address retains the same count word and permissions by allocation injectivity. -/
theorem countsAfterMark
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (counts : CountsReady room allocation state memory)
    (lookup : state.heap address = some object)
    (store : memory.store .int32 (allocation.embedding address) 0 (.int 0) = some marked) :
    CountsReady room allocation
      (state.replaceObject address (object.withReferences .uncounted)) marked := by
  intro a o found
  by_cases same : a = address
  · subst a
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, ↓reduceIte,
      Option.some.injEq] at found
    subst o
    exact ⟨⟨0, DecRef.CountAt.of_store (offset := Offset.zero) store, rfl⟩,
      True.intro, fun h => (h rfl).elim⟩
  · simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
      ↓reduceIte] at found
    have ne := BlockEmbedding.ne_of_heapBelow (embedding := allocation.embedding) (fun _ _ h => relation.heapAddressBelow h)
      lookup found same
    obtain ⟨⟨rc, read, encodes⟩, fits, writable⟩ := counts a o found
    rw [Memory.State.validAccess_store store]
    exact ⟨⟨rc, read.of_store_ne ne store, encodes⟩, fits, writable⟩

/-- A counted object needs exactly the observations used in its branch.
In particular a shared, already persistent array needs no element reads. -/
def Traversable (allocation : BlockAllocation) (o : CertiLean.Runtime.HeapObject)
    (m : Memory.State) (block : Block) : Prop :=
  (∃ fields us bytes, o.payload = .constructor fields us bytes) ∨
  (∃ size cap elements values, o.payload = .array size cap elements ∧
    ArrayBlock m block o.header.references size cap values ∧
    ∀ i (he : i < elements.length) (hv : i < values.length),
      allocation.ValueRelation elements[i] values[i]) ∨
  (o.payload.persistentChildren? = some [] ∧
    ∃ word, m.load .int32 block 4 = some (.int word) ∧ AtomTag word)

/-- A store outside the block preserves the tag and all occupied slots. -/
theorem Traversable.ofAgreesAt {o : CertiLean.Runtime.HeapObject} {m n : Memory.State}
    {b : Block} (h : Traversable allocation o m b) (same : m.AgreesAt n b) :
    Traversable allocation o n b := by
  rcases h with ctor | ⟨size, cap, vals, vs, eq, array, slots⟩ | ⟨empty, word, load, tag⟩
  · exact .inl ctor
  · exact .inr (.inl ⟨_, _, _, _, eq, array.ofAgreesAt same, slots⟩)
  · exact .inr (.inr ⟨empty, word, (same.load _ _).symm.trans load, tag⟩)

/-- The walk can encounter counted arrays, atomic objects and constructors in any order.
Other objects may be present when their count is already zero. -/
structure MarkState (ids : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (allocation : BlockAllocation) (room : Nat) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop where
  relation : AllocationStateRelation ids reserved allocation s m
  counts : CountsReady room allocation s m
  kinds : ∀ a o, s.heap a = some o → o.header.references ≠ .uncounted →
    Traversable allocation o m (allocation.embedding a)

/-- Constructor roots may share already marked children of arbitrary kind. -/
theorem MarkState.of_constructors
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (counts : CountsReady room allocation state memory)
    (kinds : ∀ a o, state.heap a = some o → o.header.references ≠ .uncounted →
      ∃ fields us bytes, o.payload = .constructor fields us bytes) :
    MarkState ids reserved allocation room state memory :=
  ⟨relation, counts, fun a o found nz => .inl (kinds a o found nz)⟩

/-- Use a full array representation when one is available. The walk only
retains the slot obligations of arrays that may still need marking. -/
theorem MarkState.of_arrays
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (counts : CountsReady room allocation state memory)
    (arrays : ArrayTie allocation state memory)
    (kinds : ∀ a o, state.heap a = some o → o.header.references ≠ .uncounted →
      (∃ fields us bytes, o.payload = .constructor fields us bytes) ∨
      (∃ size cap elements, o.payload = .array size cap elements)) :
    MarkState ids reserved allocation room state memory := by
  refine ⟨relation, counts, ?_⟩
  intro a o found nz
  rcases kinds a o found nz with ctor | ⟨size, cap, vals, payload⟩
  · exact .inl ctor
  · obtain ⟨vs, array, slots⟩ := arrays a o size cap vals found payload
    exact .inr (.inl ⟨_, _, _, _, payload, array, slots⟩)

/-- The only store touches the count word. It preserves all pending slots, the
constructor relation, the allocation frontier and the previous headroom. -/
theorem MarkState.clear (h : MarkState ids reserved allocation room state memory)
    (lookup : state.heap address = some object)
    (wf : (state.replaceObject address (object.withReferences .uncounted)).WellFormed
      RuntimeLimits.lean64)
    (store : memory.store .int32 (allocation.embedding address) 0 (.int 0) = some marked) :
    MarkState ids reserved allocation room
      (state.replaceObject address (object.withReferences .uncounted)) marked := by
  refine ⟨h.relation.replaceObject_store wf lookup store ?_,
    countsAfterMark h.relation h.counts lookup store, ?_⟩
  · intro fields us bytes payload
    change object.payload = .constructor fields us bytes at payload
    exact (h.relation.constructors address object fields us bytes lookup payload).storeCount
      (objectFields_length_lt_of_wellFormed h.relation.sourceWellFormed
        address object fields us bytes lookup payload) (rc := 0) store
      (references := .uncounted) rfl
  · intro a o found counted
    by_cases same : a = address
    · subst a
      simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, ↓reduceIte,
        Option.some.injEq] at found
      subst o
      exact (counted rfl).elim
    · simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
        ↓reduceIte] at found
      apply (h.kinds a o found counted).ofAgreesAt
      exact (Memory.State.store_agreesAt_of_ne
        (fun eq => same (allocation.embedding.injective_below
          (h.relation.heapAddressBelow found) (h.relation.heapAddressBelow lookup) eq)) store)

variable {xs ys : List SourceValue} {targets : List Value}

/-- Persistent globals may be mapped into the heap. Only a counted object
can be written by the traversal, so only those blocks must avoid symbols. -/
def OffGlobals (input : Clight.ProgramInput) (allocation : BlockAllocation)
    (s : CertiLean.Runtime.State) : Prop :=
  ∀ a o, s.heap a = some o → o.header.references ≠ .uncounted →
    ∀ id, (Global.ofProgram input).findSymbol id ≠ some (allocation.embedding a)

/-- A traversal step can only remove addresses from the counted set. -/
theorem OffGlobals.step (fresh : OffGlobals input allocation state)
    (step : CertiLean.Runtime.MarkPersistentStep xs state ys later) :
    OffGlobals input allocation later := by
  cases step with
  | tagged | persistent => exact fresh
  | @mark a rest children _ object lookup counted pushed =>
    intro b o found nz
    by_cases same : b = a
    · subst b
      simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
        ↓reduceIte, Option.some.injEq] at found
      subst o
      exact (nz rfl).elim
    · simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
        ↓reduceIte] at found
      exact fresh _ _ found nz

/-- Reserving all globals is sufficient when no static objects are mapped. -/
theorem MarkState.offGlobals (h : MarkState ids reserved allocation room state memory)
    (globals : ∀ identifier block, (Global.ofProgram input).findSymbol identifier = some block →
      reserved block) : OffGlobals input allocation state :=
  fun a _ found _ id eq => h.relation.avoidsReserved a (h.relation.heapAddressBelow found)
    (globals id _ eq)

/-- Simulate a single source iteration. For every payload the
children have exactly the order of the stack after the target's loads.
A repeated reference takes the zero-count branch on every later visit. -/
theorem MarkState.stepOffGlobals (h : MarkState ids reserved allocation room state memory)
    (fresh : OffGlobals input allocation state)
    (step : CertiLean.Runtime.MarkPersistentStep xs state ys later)
    (related : ObjectWorklistRelation allocation.embedding.toBlock xs targets) :
    ∃ next marked, MarkPersistentMemoryStep input targets memory next marked ∧
      ObjectWorklistRelation allocation.embedding.toBlock ys next ∧
      MarkState ids reserved allocation room later marked ∧
      (∀ block, reserved block → memory.AgreesAt marked block) := by
  have wf := step.preserves_wellFormed h.relation.sourceWellFormed
  cases step with
  | tagged =>
    cases related with
    | cons head tail =>
      cases head with
      | tagged _ fits =>
        refine ⟨_, memory, .scalar ?_, tail, h, fun _ _ => .refl _ _⟩
        unfold taggedWord
        simp only [UInt64.toNat_ofNat']
        omega
  | persistent lookup uncounted =>
    cases related with
    | cons head tail =>
      cases head with
      | heap =>
        obtain ⟨⟨rc, read, encodes⟩, _⟩ := h.counts _ _ lookup
        rw [uncounted] at encodes
        change rc = 0 at encodes
        subst rc
        exact ⟨_, memory, .persistent read, tail, h, fun _ _ => .refl _ _⟩
  | @mark address rest children _ object lookup counted pushed =>
    cases related with
    | @cons _ _ _ stack head tail =>
      cases head with
      | heap =>
        obtain ⟨⟨rc, read, encodes⟩, _, writable⟩ := h.counts _ _ lookup
        have nonzero := encodes.toUInt32_ne_zero counted
        have outside := h.relation.avoidsReserved address (h.relation.heapAddressBelow lookup)
        have heap : ∀ id, (Global.ofProgram input).findSymbol id ≠
            some (allocation.embedding address) := fresh address object lookup counted
        have kept : ∀ {m}, memory.store .int32 (allocation.embedding address) 0 (.int 0) = some m →
            ∀ b, reserved b → memory.AgreesAt m b :=
          fun {_} st b rb => Memory.State.store_agreesAt_of_ne
            (fun (eq : b = allocation.embedding address) => outside (eq ▸ rb)) st
        have valid := h.relation.sourceWellFormed.validObjects address object lookup
        unfold CertiLean.Runtime.HeapObject.Valid at valid
        rcases h.kinds _ _ lookup counted with ⟨fields, us, bytes, payload⟩ |
            ⟨size, cap, elements, values, payload, array, slots⟩ | ⟨empty, word, header, tag⟩
        · rw [payload] at valid pushed
          simp only [CertiLean.Runtime.Payload.persistentChildren?, Option.some.injEq] at pushed
          subst children
          obtain ⟨_, tagBound, otherEq, _, _, _⟩ := valid
          have limit : RuntimeLimits.lean64.maxCtorTag = 243 := rfl
          have otherSmall : object.header.other < 256 := by
            rw [otherEq]
            exact objectFields_length_lt_of_wellFormed h.relation.sourceWellFormed
              address object fields us bytes lookup payload
          have block := h.relation.constructors address object fields us bytes lookup payload
          obtain ⟨stored, store⟩ := memory.store_exists_of_validAccess _ _ _ (.int 0)
            (writable counted)
          obtain ⟨words, rel, loads⟩ := ObjectWorklistRelation.exists_of_getElem?
            (blocks := allocation.embedding.toBlock)
            (reads := fun i child => memory.loadPointer .int64 (allocation.embedding address)
              (Layout.constructorObjectFieldOffset i) = some child)
            fields (fun i v found => by
              obtain ⟨word, rep, load⟩ := block.layout.objectFieldRead i v found
              exact ⟨word, rep, load⟩)
          refine ⟨_, stored, .mark read nonzero heap block.headerRead.headerWordRead
            ?_ ?_ loads store, rel.reverse.append tail, h.clear lookup wf store, kept store⟩
          · rw [extractBitfield_packedConstructorHeader _ _ _ (by omega)]
            simp only [UInt32.toNat_ofNat']
            omega
          · rw [extractBitfield_otherByte_packedConstructorHeader _ _ _ otherSmall,
              rel.length_eq, ← otherEq]
            simp only [UInt32.toNat_ofNat']
            omega
        · rw [payload] at valid pushed
          simp only [CertiLean.Runtime.Payload.persistentChildren?, Option.some.injEq] at pushed
          subst children
          obtain ⟨_, _, _, _, len, _⟩ := valid
          obtain ⟨stored, store, _, keptArray⟩ := array.clearCount (writable counted)
          have pushed := keptArray.pushChildren stack
          have rel := (worklistOfSlots (len.trans array.2.1.symm)
            fun i he hv => (slots i he hv).representation).reverse.append tail
          obtain ⟨carrier, header⟩ := array.1.1
          refine ⟨_, stored, .array read nonzero heap header ?_ store pushed,
            rel, h.clear lookup wf store, kept store⟩
          rw [extractBitfield_setHeaderTagOther _ _ _ (by decide)] <;> rfl
        · have eq := Option.some.inj (pushed.symm.trans empty)
          subst children
          obtain ⟨stored, store⟩ := memory.store_exists_of_validAccess _ _ _ (.int 0)
            (writable counted)
          exact ⟨_, stored, .atom read nonzero heap header tag store, tail,
            h.clear lookup wf store, kept store⟩

/-- Every finite source walk has a matching target walk. The same allocation,
array representations and increment budget remain available after the walk. -/
theorem MarkState.runOffGlobals
    (fresh : OffGlobals input allocation state)
    (run : CertiLean.Runtime.MarkPersistentRun xs state ys later) :
    ∀ {memory targets}, MarkState ids reserved allocation room state memory →
      ObjectWorklistRelation allocation.embedding.toBlock xs targets →
      ∃ next marked, MarkPersistentMemoryRun input targets memory next marked ∧
        ObjectWorklistRelation allocation.embedding.toBlock ys next ∧
        MarkState ids reserved allocation room later marked ∧
        (∀ block, reserved block → memory.AgreesAt marked block) := by
  induction run with
  | refl =>
    intro m ts h rel
    exact ⟨ts, m, .refl _ _, rel, h, fun _ _ => .refl _ _⟩
  | tail one _ ih =>
    intro m ts h rel
    obtain ⟨_, _, step, pushed, after, keeps⟩ := h.stepOffGlobals fresh one rel
    obtain ⟨next, marked, walk, final, result, kept⟩ := ih (fresh.step one) after pushed
    exact ⟨next, marked, .tail step walk, final, result,
      fun b rb => (keeps b rb).trans (kept b rb)⟩

/-- When all globals are reserved, the allocation relation discharges separation. -/
theorem MarkState.step (h : MarkState ids reserved allocation room state memory)
    (globals : ∀ identifier block, (Global.ofProgram input).findSymbol identifier = some block →
      reserved block)
    (step : CertiLean.Runtime.MarkPersistentStep xs state ys later)
    (related : ObjectWorklistRelation allocation.embedding.toBlock xs targets) :
    ∃ next marked, MarkPersistentMemoryStep input targets memory next marked ∧
      ObjectWorklistRelation allocation.embedding.toBlock ys next ∧
      MarkState ids reserved allocation room later marked ∧
      (∀ block, reserved block → memory.AgreesAt marked block) :=
  h.stepOffGlobals (h.offGlobals globals) step related

/-- A complete walk for a caller reserving all globals. -/
theorem MarkState.run
    (globals : ∀ identifier block, (Global.ofProgram input).findSymbol identifier = some block →
      reserved block)
    (run : CertiLean.Runtime.MarkPersistentRun xs state ys later) :
    ∀ {memory targets}, MarkState ids reserved allocation room state memory →
      ObjectWorklistRelation allocation.embedding.toBlock xs targets →
      ∃ next marked, MarkPersistentMemoryRun input targets memory next marked ∧
        ObjectWorklistRelation allocation.embedding.toBlock ys next ∧
        MarkState ids reserved allocation room later marked ∧
        (∀ block, reserved block → memory.AgreesAt marked block) := by
  intro m ts h rel
  exact MarkState.runOffGlobals (h.offGlobals globals) run h rel

end CertiLean.Tactic.Certify.ArrayCall
