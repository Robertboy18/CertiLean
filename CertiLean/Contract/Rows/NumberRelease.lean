/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Route.Parts
public import CertiLean.Contract.Rows.NumberTie

/-!
# A runtime call that consumes a big number

The runtime drops one reference to the argument (`Contract.Releases`) and the source takes the same
decrement. A big number has no children, so either its count goes down by one in both models or its
last reference is gone: the source erases one object, and the runtime frees one block.

* `Consumed`: what the call needs of a tie of the world, the source state and the memory: the count
  words of the big numbers (`counts`), and the laws of a decrement, an erasure and a jump. The laws
  at the last reference are those two: the object is erased at the same memory, and the memory
  jumps to one that agrees at the block of every other object.
* `Consumed.released`: **the tie and the relation of the states survive the call**, and the memory
  keeps every reserved block.
* `Tied.consumed`: the tie of the number table has these laws when the program has a consuming call.

All results hold for every program, world, memory and ghost.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- A count that a decrement leaves at the same word is the same count: it is uncounted or stuck. -/
theorem RefCount.Encodes.decrementNonfinal_self {references next : RefCount} {word : Int32}
    (encodes : references.Encodes word) (encoded : next.Encodes word)
    (step : references.decrementNonfinal = some next) : next = references := by
  match references, step with
  | .uncounted, step | .stuck, step => exact (Option.some.inj step).symm
  | .singleThreaded (n + 2), step =>
    cases step
    have := encodes.2.symm.trans encoded.2
    omega
  | .multiThreaded (n + 2), step =>
    cases step
    have := encodes.2.2.symm.trans encoded.2.2
    omega

end CertiLean.Runtime

namespace CertiLean.Tactic.Header.NumberExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime (HeapObject RefCount ReferenceDecrement)

/-- Matching source and target counts suffice for the runtime's release rule. -/
theorem Count.ready {refs : RefCount} {memory : Memory.State} {block : Block}
    (count : Count refs memory block) :
    Contract.CountReady memory (.pointer block Offset.zero) :=
  let ⟨rc, read, _, writable⟩ := count
  ⟨_, rc, rfl, read, writable⟩

/-- **What a runtime call that consumes a big number needs of a tie**: the count word of every big
number encodes its count and can be written when it is not 0 (`counts`), and the tie survives a
decrement that is not the last, the erasure of an object and a jump. -/
structure Consumed (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    Prop where
  counts :
    ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
      good allocation state memory → ∀ ⦃address object i⦄, state.heap address = some object →
        object.payload = .mpz i →
          Count object.header.references memory (allocation.embedding address)
  decrement : KeepsDecrement good
  erase : KeepsErase good
  jump : KeepsJumpUp good

variable {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {reserved : Block → Prop}
  {a : BlockAllocation} {s kept : CertiLean.Runtime.State} {m m' : Memory.State}
  {addr : CertiLean.Runtime.Address} {object : HeapObject} {i : Int}

/-- The decrement of the source and the release of the runtime keep the relation of the states and
every reserved block. -/
private theorem related (relation : AllocationStateRelation ids reserved a s m)
    (lookup : s.heap addr = some object) (mpz : object.payload = .mpz i)
    (drop : ReferenceDecrement (.heap addr) 1 true false none s kept)
    (released : Contract.Releases ghost m (.pointer (a.embedding addr) Offset.zero) m') :
    AllocationStateRelation ids reserved a kept m' ∧ m.PreservesReservedBlocks reserved m' := by
  refine ⟨⟨?_, released.nextBlock_eq.trans relation.targetNext_eq, ?_, relation.avoidsReserved,
    ?_⟩, by rw [released.nextBlock_eq]; exact Nat.le_refl _, fun block reservedBlock =>
      released.agreesAt fun eq => relation.heapBlock_not_reserved lookup (eq ▸ reservedBlock)⟩
  · cases drop with
    | genericHeap _ release => exact release.preserves_next.trans relation.sourceNext_eq
  · cases drop with
    | genericHeap _ release =>
      exact release.preserves_wellFormed _ _ _ _ relation.sourceWellFormed
  · intro candidate later fields words bytes live ctor
    have ne : candidate ≠ addr := by
      intro eq
      subst candidate
      obtain ⟨before, old, same⟩ := drop.payloads live
      obtain rfl := Option.some.inj (lookup.symm.trans old)
      cases mpz.symm.trans (same.trans ctor)
    have old : s.heap candidate = some later := by
      rwa [← drop.leaf_other lookup (by rw [mpz]; rfl) ne]
    exact (relation.constructors candidate later fields words bytes old ctor).ofAgreesAt
      released.nextBlock_eq (released.agreesAt fun eq =>
        ne (a.embedding.injective_below (relation.heapAddressBelow old)
          (relation.heapAddressBelow lookup) eq))

/-- **A runtime call that consumes a big number keeps the tie and the relation of the states.** Let
the source decrement a big number and let the runtime release the object at its block. Then the
relation of the states and every tie with the laws `Consumed` hold of the state after the decrement
and the memory after the release, which keeps every reserved block. -/
theorem Consumed.released
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : Consumed good) (relation : AllocationStateRelation ids reserved a s m)
    (holds : good a s m) (lookup : s.heap addr = some object) (mpz : object.payload = .mpz i)
    (drop : ReferenceDecrement (.heap addr) 1 true false none s kept)
    (released : Contract.Releases ghost m (.pointer (a.embedding addr) Offset.zero) m') :
    AllocationStateRelation ids reserved a kept m' ∧ good a kept m' ∧
      m.PreservesReservedBlocks reserved m' := by
  have leaf : object.payload.synchronousChildren? = some [] := by rw [mpz]; rfl
  obtain ⟨later, preserved⟩ := related relation lookup mpz drop released
  refine ⟨later, ?_, preserved⟩
  obtain ⟨word, read, encodes, -⟩ := laws.counts holds lookup mpz
  obtain ⟨_, _, same, read', outcome⟩ := released
  cases same
  obtain rfl := read.unique read'
  have state := drop.leaf_state lookup leaf
  rcases encodes.decRef with ⟨gone, last⟩ | ⟨next, word', dropped, step, encoded⟩
  · rw [last.decrementNonfinal_eq_none] at state
    change kept = s.eraseObject addr at state
    rw [gone] at outcome
    subst state
    refine laws.jump (relation.eraseObject addr) rfl (.refl a)
      (Nat.le_of_eq (by rw [outcome.1.nextBlock])) (fun other found live => ?_)
      (laws.erase relation lookup holds)
    obtain ⟨ne, old⟩ := CertiLean.Runtime.State.eraseObject_heap_some live
    exact outcome.1.agreesAt fun eq => ne (a.embedding.injective_below
      (relation.heapAddressBelow old) (relation.heapAddressBelow lookup) eq)
  · rw [step] at state
    change kept = s.replaceObject addr (object.withReferences next) at state
    rw [dropped] at outcome
    subst state
    rcases outcome.1 with ⟨rfl, rfl⟩ | ⟨-, stored⟩
    · obtain rfl := encodes.decrementNonfinal_self encoded step
      rw [CertiLean.Runtime.State.replaceObject_withReferences_self lookup]
      exact holds
    · exact laws.decrement relation (.heap (check := true) (knownObjects := none) lookup step)
        ⟨word, word', read, dropped, stored⟩ holds

/-! ## The tie of the number table -/

variable {consumes : Prop} {entry : BlockAllocation}

/-- The counts of the big numbers survive a decrement with its count write. -/
theorem Counts.keepsDecrement : KeepsDecrement (Counts consumes) := by
  intro _ _ allocation source _ memory _ address _ _ relation step effect counts use other found i
    live payload
  cases step with
  | heap lookup lowered =>
    obtain ⟨word, word', read, dropped, stored⟩ := effect
    by_cases here : other = address
    · subst here
      simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, ite_true,
        Option.some.injEq] at live
      subst live
      obtain ⟨_, read', encodes, writable⟩ := counts use lookup payload
      obtain rfl := read.unique read'
      obtain ⟨next, again, encoded⟩ := encodes.decrementNonfinal_of_decRef dropped
      obtain rfl := Option.some.inj (lowered.symm.trans again)
      refine ⟨word', .of_store stored, encoded, fun nonzero => ?_⟩
      rw [Memory.State.validAccess_store stored]
      refine writable fun zero => nonzero ?_
      rw [zero, CertiLean.Runtime.RcModel.decRef_zero] at dropped
      exact (Option.some.inj dropped).symm
    · have old : source.heap other = some found := by
        simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, here]
          using live
      exact (counts use old payload).agrees (Memory.State.store_agreesAt_of_ne
        (fun eq => here (allocation.embedding.injective_below (relation.heapAddressBelow old)
          (relation.heapAddressBelow lookup) eq)) stored)

/-- **The tie of the number table has the laws of a consuming call** in a program that has one. -/
theorem Tied.consumed (framed : ghost.Framed) (consume : consumes) :
    Consumed (Tied consumes ghost entry) where
  counts _ _ _ tied _ _ _ lookup payload := tied.2 consume lookup payload
  decrement relation step effect tied :=
    ⟨framed.keepsDecrement entry relation step effect tied.1,
      Counts.keepsDecrement relation step effect tied.2⟩
  erase relation lookup tied :=
    ⟨ghost.keepsErase entry relation lookup tied.1, fun use _ _ _ live payload =>
      tied.2 use (CertiLean.Runtime.State.eraseObject_heap_some live).2 payload⟩
  jump relation heap_eq extension frontier agrees tied :=
    ⟨KeepsJump.up (framed.keepsJump entry) relation heap_eq extension frontier agrees tied.1,
      fun use _ _ _ found payload => by
        rw [heap_eq] at found
        rw [extension.toBlock_eq (relation.heapAddressBelow found)]
        exact (tied.2 use found payload).agrees (agrees _ _ found)⟩

end CertiLean.Tactic.Header.NumberExternal
