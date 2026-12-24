/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Contract.BigSizeToInt
import CertiLean.Simulation.Concrete.Layers.RefCount

/-!
# The families of contracts of the runtime functions that return one number

The contracts of the runtime functions that return a `Nat` or `Int` object (`Contract.NatArith`,
`Contract.IntArith`) are premises; this module states them as families with one rule and gives
their satisfiability at every ghost at which their outcomes exist, among them the model ghost
`MpzGhost.ofExtent` and the ghost of the contract route `MpzGhost.withWord`
(Simulation/Contract/BigSizeToInt.lean):

* `MpzGhost.taggedWord_shiftRight_toNat`: `lean_unbox` of the tagged word of `a < 2 ^ 63` is `a`.
* `Contract.Effect`, `Contract.Retains`, `Contract.Releases`: a runtime function builds its result
  (a tagged word or a fresh MPZ object), or it returns one of its arguments with one more reference
  (`lean_inc(a1); return a1;`, the remainder by a tagged zero of `lean_nat_big_mod`,
  `lean_int_big_mod` and `lean_int_big_emod`; `Effect.remainder`): the result is that argument,
  the memory changed only by the increment of its reference count
  (`RefCountRuntimeLayer.IncrementMemory`, `lean_inc_ref`), and the ghost reads every block as
  before (`Retains`, `Retains.natOf_eq`, `Retains.intOf_eq`), or it consumes one of its arguments
  (a `lean_obj_arg`, as `lean_big_int_to_nat`) and builds its result from the memory that the
  `lean_dec` of that argument leaves (`Effect.consumed`, `Releases`: the count dropped by
  `RcModel.decRef`, or at its last reference the deallocation of its block, `Deallocates`: no
  offset of the block keeps a permission, the outcome of CompCert's `free` of an interval that
  covers its permissions, `free_deallocates`, as `extcall_free_sem` frees a block of `malloc`,
  `mallocFree_deallocates`; `Releases.nextBlock_eq`, `Releases.agreesAt`: the
  frontier and every other block kept). `Effect.Ready`: a retained or consumed argument has a
  count word that is 0 or writable (`CountReady`), on which `retains_exists` and
  `releases_exists` give the outcomes at every framed ghost; a consumed argument needs no
  freeable permission of its block.
* `Contract.Satisfiable ghost memory`: from `memory` every integer has an outcome of `Allocates`,
  every object with a ready count one of `Retains` and one of `Releases` from whose memory
  every integer has an outcome of `Allocates` (`Satisfiable.outcome_exists`: then every ready
  effect has an outcome for every build from fresh MPZ objects); `ofExtent_satisfiable` from every
  memory, `withWord_satisfiable` from every memory in which the blocks of the entry world are
  valid.
* `Contract.Family`: a family of runtime functions that each return one number, with one rule
  for all of them (`Family.Rule`, `Family.entry`, `Family.entries`): on the domain on which
  `lean.h` calls the function it returns the number of the domain, with the effect that the
  function and its arguments fix (`Family.effect`). `Family.admits_of_satisfiable`: a satisfiable
  ghost admits every call of every domain whose effect is ready. `Family.ofExtent_admits`,
  `Family.withWord_admits` and `Family.includes_ofExtent`: **non-vacuity**, at `ofExtent` from
  every memory, and at the route ghost `withWord` from every memory in which the blocks of the
  entry world are valid, every such call has an admitted outcome, and the extension of every
  runtime by the contracts at `ofExtent` includes them.
  `Family.call_returns`: at a runtime that includes the contracts at a ghost that admits them,
  every call of a domain returns its number.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace MpzGhost

/-- The unboxed word of the tagged word of `a < 2 ^ 63` is `a`. -/
theorem taggedWord_shiftRight_toNat {a : Nat} (fits : a < Source.Model.bound) :
    (taggedWord a >>> 1).toNat = a := by
  rw [UInt64.toNat_shiftRight, taggedWord_toNat fits, Nat.shiftRight_eq_div_pow]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.pow_one]
  omega

end MpzGhost

namespace Contract

/--
What a runtime function does to give its result: it builds it (`built`: a tagged word, or a fresh
MPZ object), it returns its argument `v` with one more reference (`retained v`:
`lean_inc(a1); return a1;`), or it consumes its argument `v` (a `lean_obj_arg`) and builds its
result (`consumed v`: the `lean_dec(v)` of `Releases`, then a tagged word or a fresh MPZ object).
-/
inductive Effect
  | built
  | retained (v : Value)
  | consumed (v : Value)

/--
The effect of a remainder of the runtime (`lean_nat_big_mod`, `lean_int_big_mod`,
`lean_int_big_emod`, object.cpp of Lean 4.37.0) on the arguments `x` and `y`: on a pointer `x`
and the tagged zero it executes `lean_inc(a1); return a1;` (`retained x`), otherwise it builds
its result.
-/
def Effect.remainder (x y : Value) : Effect :=
  match x, y with
  | .pointer block offset, .long w =>
      if w = taggedWord 0 then .retained (.pointer block offset) else .built
  | _, _ => .built

/-- A remainder retains its first argument only, on the tagged zero. -/
theorem Effect.remainder_retained {x y v : Value} (retained : Effect.remainder x y = .retained v) :
    v = x ∧ y = .long (taggedWord 0) := by
  unfold Effect.remainder at retained
  split at retained
  · split at retained
    · cases retained
      exact ⟨rfl, by simp_all⟩
    · cases retained
  · cases retained

/-- The object `v` has a reference count, the `int32` at offset 0 of its block, which a store can
write whenever the word is not 0: `lean_inc` and `lean_dec` leave a zero word (a persistent
object) as it is (`RcModel.incRefN_zero`, `RcModel.decRef_zero`), so on such an object they have
an outcome (`retains_exists`, `releases_exists`) even where the word is read-only. -/
def CountReady (memory : Memory.State) (v : Value) : Prop :=
  ∃ block rc, v = .pointer block Offset.zero ∧ DecRef.CountAt memory block Offset.zero rc ∧
    (rc ≠ 0 → memory.validAccess .int32 block 0 .writable = true)

/-- The effect is ready from `memory`: a built result always, a retained or consumed argument
when its count word is 0 or writable (`CountReady`). -/
def Effect.Ready (memory : Memory.State) : Effect → Prop
  | .built => True
  | .retained v => CountReady memory v
  | .consumed v => CountReady memory v

/--
The outcome `result`, `finalMemory` of `lean_inc(v); return v;` from `memory` on an object `v`:
the result is `v`, the memory changed only by the increment of its count by one, the `int32` at
offset 0 of its block (`RefCountRuntimeLayer.IncrementMemory`, `lean_inc_ref`,
lean.h:714-736: a store of the incremented count, or no change when the count stays, as for a
persistent object), and the ghost reads every block as before.
-/
def Retains (ghost : MpzGhost) (memory : Memory.State) (v result : Value)
    (finalMemory : Memory.State) : Prop :=
  result = v ∧
    (∃ block, v = .pointer block Offset.zero ∧
      RefCountRuntimeLayer.IncrementMemory memory block 1 finalMemory) ∧
    ∀ block, ghost.mpzOf finalMemory block = ghost.mpzOf memory block

/-- At every framed ghost, `lean_inc(v); return v;` on an object with a count word that is 0 or
writable has an outcome: no change at the word 0 (`RcModel.incRefN_zero`), else the store of the
incremented count, which keeps the reading of its block (`Framed.count`) and of every other block
(`Framed.agrees`). -/
theorem retains_exists {ghost : MpzGhost} (framed : ghost.Framed) {memory : Memory.State}
    {v : Value} (ready : CountReady memory v) :
    ∃ finalMemory, Retains ghost memory v v finalMemory := by
  obtain ⟨block, rc, rfl, count, writable⟩ := ready
  obtain ⟨finalMemory, increment⟩ :
      ∃ finalMemory, RefCountRuntimeLayer.IncrementMemory memory block 1 finalMemory := by
    by_cases zero : rc = 0
    · subst zero
      exact ⟨memory, 0, count, .inr ⟨CertiLean.Runtime.RcModel.incRefN_zero 1, rfl⟩⟩
    · exact RefCountRuntimeLayer.exists_incrementMemory (n := 1) count (writable zero)
  refine ⟨finalMemory, rfl, ⟨block, rfl, increment⟩, fun other => ?_⟩
  obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := increment
  · by_cases same : other = block
    · subst same
      exact framed.count stored
    · exact framed.agrees (Memory.State.store_agreesAt_of_ne same stored)
  · rfl

/-- The ghost reads the result of `Retains` as the natural number it read in `v`. -/
theorem Retains.natOf_eq {ghost : MpzGhost} {memory finalMemory : Memory.State} {v result : Value}
    (retains : Retains ghost memory v result finalMemory) :
    ghost.natOf finalMemory result = ghost.natOf memory v := by
  obtain ⟨rfl, -, same⟩ := retains
  cases result <;> simp only [MpzGhost.natOf, same]

/-- The ghost reads the result of `Retains` as the integer it read in `v`. -/
theorem Retains.intOf_eq {ghost : MpzGhost} {memory finalMemory : Memory.State} {v result : Value}
    (retains : Retains ghost memory v result finalMemory) :
    ghost.intOf finalMemory result = ghost.intOf memory v := by
  obtain ⟨rfl, -, same⟩ := retains
  cases result <;> simp only [MpzGhost.intOf, same]

/--
The deallocation of the block `block` of `memory`, with the outcome `middle`: no offset of
`block` keeps a current or a maximal permission, the frontier stays, and every other block keeps
its contents and its permissions. The contents of `block` are not constrained, since no load or
store reaches them. CompCert's `free` (`Memory.State.free`, `Mem.free`) of an interval of `block`
outside which `block` has no permission has this outcome (`free_deallocates`).
-/
structure Deallocates (memory : Memory.State) (block : Block) (middle : Memory.State) : Prop where
  nextBlock : middle.nextBlock = memory.nextBlock
  currentPermission : ∀ offset, middle.currentPermission block offset = none
  maximumPermission : ∀ offset, middle.maximumPermission block offset = none
  agreesAt : ∀ ⦃other : Block⦄, other ≠ block → memory.AgreesAt middle other

/-- CompCert's `free` of the interval `[low, high)` of `block`, outside which `block` has no
current and no maximal permission, deallocates `block`. -/
theorem free_deallocates {memory middle : Memory.State} {block : Block} {low high : Int}
    (outside : ∀ offset, offset < low ∨ high ≤ offset →
      memory.currentPermission block offset = none ∧ memory.maximumPermission block offset = none)
    (freed : memory.free block low high = some middle) : Deallocates memory block middle := by
  have inside : ∀ offset, ¬ (low ≤ offset ∧ offset < high) → offset < low ∨ high ≤ offset :=
    fun offset range => by omega
  refine ⟨Memory.State.nextBlock_free freed, fun offset => ?_, fun offset => ?_,
    fun other ne => Memory.State.free_agreesAt_of_ne ne freed⟩ <;>
  · unfold Memory.State.free at freed
    split at freed
    · cases freed
      by_cases range : low ≤ offset ∧ offset < high
      · simp [Memory.clearRange, range]
      · simp only [Memory.clearRange, range, and_false, ite_false]
        first
          | exact (outside offset (inside offset range)).1
          | exact (outside offset (inside offset range)).2
    · cases freed

/-- CompCert's `free` of a block of `malloc` (`Memory.State.mallocFree`, `extcall_free_sem`, of
the block of `Memory.State.malloc memory size`, `extcall_malloc_sem`), for `0 ≤ size < 2 ^ 64`,
succeeds and deallocates the block. -/
theorem mallocFree_deallocates {memory allocated : Memory.State} {size : Int}
    (mallocEquation : memory.malloc size = some allocated) (nonnegative : 0 ≤ size)
    (fits : size < 2 ^ 64) :
    ∃ freed, allocated.mallocFree memory.nextBlock = some freed ∧
      Deallocates allocated memory.nextBlock freed := by
  have freeing := Memory.State.mallocFree_malloc mallocEquation nonnegative fits
  refine ⟨_, freeing, free_deallocates (low := -8) (high := size) (fun offset outside => ?_) ?_⟩
  · have maximum :
        allocated.maximumPermission = (memory.allocate (-8) size).1.maximumPermission := by
      unfold Memory.State.malloc Memory.State.store at mallocEquation
      split at mallocEquation
      · cases mallocEquation
        rfl
      · cases mallocEquation
    have outsideRange : ¬ (-8 ≤ offset ∧ offset < size) := by omega
    rw [Memory.State.currentPermission_malloc mallocEquation, maximum]
    simp [Memory.State.allocate, Memory.updateBlock, outsideRange]
  · rwa [← Memory.State.mallocFree_of_load (Memory.State.load_malloc mallocEquation) nonnegative
      fits]

/--
The outcome `middle` of the `lean_dec(v)` (`lean_dec_ref`, lean.h:741-747) by which a runtime
function consumes its argument `v`: `v` points to the start of an object whose count `rc` is the
`int32` at offset 0 of its block. While the object stays alive (`RcModel.decRef rc = some rc'`)
the memory is unchanged when the count stays (`rc' = rc`: a persistent object, or a count that
`lean_dec_ref_cold` keeps) and otherwise changed only by the store of `rc'` (`rc - 1` above 1, the
incremented thread-shared count), and the ghost reads every block as before. At the last
reference (`RcModel.decRef rc = none`) the block of the object is deallocated (`Deallocates`: no
permission of it is left, the frontier stays, and every other block keeps its contents and its
permissions), and the ghost reads every other block as before. The relation asks no freeable
permission of the block before the release: it states the outcome of a release that succeeds.
-/
def Releases (ghost : MpzGhost) (memory : Memory.State) (v : Value) (middle : Memory.State) :
    Prop :=
  ∃ block rc, v = .pointer block Offset.zero ∧ DecRef.CountAt memory block Offset.zero rc ∧
    match CertiLean.Runtime.RcModel.decRef rc with
    | some rc' =>
        ((rc' = rc ∧ middle = memory) ∨
          (rc' ≠ rc ∧ memory.store .int32 block 0 (.int rc'.toUInt32) = some middle)) ∧
        ∀ other, ghost.mpzOf middle other = ghost.mpzOf memory other
    | none =>
        Deallocates memory block middle ∧
        ∀ other, other ≠ block → ghost.mpzOf middle other = ghost.mpzOf memory other

/-- A release keeps the frontier. -/
theorem Releases.nextBlock_eq {ghost : MpzGhost} {memory middle : Memory.State} {v : Value}
    (releases : Releases ghost memory v middle) : middle.nextBlock = memory.nextBlock := by
  obtain ⟨block, rc, -, -, outcome⟩ := releases
  split at outcome
  · rcases outcome.1 with ⟨-, rfl⟩ | ⟨-, stored⟩
    · rfl
    · exact Memory.State.nextBlock_store stored
  · exact outcome.1.nextBlock

/-- A release of the object at `block` changes no other block. -/
theorem Releases.agreesAt {ghost : MpzGhost} {memory middle : Memory.State} {block other : Block}
    (releases : Releases ghost memory (.pointer block Offset.zero) middle) (ne : other ≠ block) :
    memory.AgreesAt middle other := by
  obtain ⟨_, rc, same, -, outcome⟩ := releases
  cases same
  split at outcome
  · rcases outcome.1 with ⟨-, rfl⟩ | ⟨-, stored⟩
    · exact Memory.State.AgreesAt.refl _ _
    · exact Memory.State.store_agreesAt_of_ne ne stored
  · exact outcome.1.agreesAt ne

/-- At every framed ghost, the release of an object with a count word that is 0 or writable has an
outcome: no change where the dropped count is the same word (the word 0 among them,
`RcModel.decRef_zero`), the store of the dropped count while the object stays alive
(`Framed.count`, `Framed.agrees`), and at the last reference the memory with every permission of
the block removed, which deallocates the block and changes no other block (`Framed.agrees`). -/
theorem releases_exists {ghost : MpzGhost} (framed : ghost.Framed) {memory : Memory.State}
    {v : Value} (ready : CountReady memory v) : ∃ middle, Releases ghost memory v middle := by
  obtain ⟨block, rc, rfl, count, writable⟩ := ready
  cases dropped : CertiLean.Runtime.RcModel.decRef rc with
  | some rc' =>
      by_cases same : rc' = rc
      · refine ⟨memory, block, rc, rfl, count, ?_⟩
        rw [dropped]
        exact ⟨.inl ⟨same, rfl⟩, fun _ => rfl⟩
      · have nonzero : rc ≠ 0 := by
          rintro rfl
          rw [CertiLean.Runtime.RcModel.decRef_zero] at dropped
          exact same (Option.some.inj dropped).symm
        obtain ⟨middle, stored⟩ := DecRef.store_some (.int rc'.toUInt32) (writable nonzero)
        refine ⟨middle, block, rc, rfl, count, ?_⟩
        rw [dropped]
        refine ⟨.inr ⟨same, stored⟩, fun other => ?_⟩
        by_cases here : other = block
        · subst here
          exact framed.count stored
        · exact framed.agrees (Memory.State.store_agreesAt_of_ne here stored)
  | none =>
      let cleared := fun (map : Block → Int → Option Memory.Permission) (query : Block)
          (offset : Int) => if query = block then none else map query offset
      let middle : Memory.State := { memory with
        currentPermission := cleared memory.currentPermission
        maximumPermission := cleared memory.maximumPermission }
      have agrees : ∀ other, other ≠ block → memory.AgreesAt middle other :=
        fun other ne => ⟨rfl, funext fun _ => by simp [middle, cleared, ne],
          funext fun _ => by simp [middle, cleared, ne]⟩
      refine ⟨middle, block, rc, rfl, count, ?_⟩
      rw [dropped]
      exact ⟨⟨rfl, fun _ => by simp [middle, cleared], fun _ => by simp [middle, cleared], agrees⟩,
        fun other ne => framed.agrees (agrees other ne)⟩

/--
A ghost at which, from `memory`, the outcomes of the contracts exist: every integer has a fresh
MPZ object (`Allocates`), every object with a ready count (`CountReady`) can be retained
(`Retains`), and every such object can be released (`Releases`) to a memory from which every
integer has a fresh MPZ object.
-/
structure Satisfiable (ghost : MpzGhost) (memory : Memory.State) : Prop where
  allocates : ∀ i : Int, ∃ result finalMemory, Allocates ghost memory i result finalMemory
  retains : ∀ ⦃v : Value⦄, CountReady memory v → ∃ finalMemory, Retains ghost memory v v finalMemory
  releases : ∀ ⦃v : Value⦄, CountReady memory v → ∃ middle, Releases ghost memory v middle ∧
    ∀ i : Int, ∃ result finalMemory, Allocates ghost middle i result finalMemory

/-- At a satisfiable ghost every ready effect has an outcome, for every `build` that has an
outcome from each memory with fresh MPZ objects: a build from `memory` (`built`), the retained
argument with its count incremented (`retained`), or the release of the consumed argument
followed by a build (`consumed`). -/
theorem Satisfiable.outcome_exists {ghost : MpzGhost} {memory : Memory.State}
    (satisfiable : Satisfiable ghost memory) {effect : Effect} (ready : effect.Ready memory)
    {Build : Memory.State → Value → Memory.State → Prop}
    (build : ∀ {middle : Memory.State},
      (∀ i : Int, ∃ result finalMemory, Allocates ghost middle i result finalMemory) →
        ∃ result finalMemory, Build middle result finalMemory)
    {Outcome : Effect → Value → Memory.State → Prop}
    (built : ∀ {result finalMemory}, Build memory result finalMemory →
      Outcome .built result finalMemory)
    (retained : ∀ {v finalMemory}, effect = .retained v → Retains ghost memory v v finalMemory →
      Outcome (.retained v) v finalMemory)
    (consumed : ∀ {v middle result finalMemory}, Releases ghost memory v middle →
      Build middle result finalMemory → Outcome (.consumed v) result finalMemory) :
    ∃ result finalMemory, Outcome effect result finalMemory := by
  cases effect with
  | built =>
      obtain ⟨result, finalMemory, builds⟩ := build satisfiable.allocates
      exact ⟨result, finalMemory, built builds⟩
  | retained v =>
      obtain ⟨finalMemory, retains⟩ := satisfiable.retains ready
      exact ⟨v, finalMemory, retained rfl retains⟩
  | consumed v =>
      obtain ⟨middle, releases, allocates⟩ := satisfiable.releases ready
      obtain ⟨result, finalMemory, builds⟩ := build allocates
      exact ⟨result, finalMemory, consumed releases builds⟩

/-- `MpzGhost.ofExtent` is satisfiable from every memory. -/
theorem ofExtent_satisfiable (memory : Memory.State) : Satisfiable MpzGhost.ofExtent memory :=
  ⟨allocates_exists memory, fun _ ready => retains_exists MpzGhost.ofExtent_framed ready,
    fun _ ready =>
      let ⟨middle, releases⟩ := releases_exists MpzGhost.ofExtent_framed ready
      ⟨middle, releases, allocates_exists middle⟩⟩

/-- The ghost of the contract route, `MpzGhost.withWord entry entryHeap`, is satisfiable from
every memory in which the blocks of the entry world are valid. -/
theorem withWord_satisfiable {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {memory : Memory.State}
    (valid : ∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
      memory.validBlock (entry.embedding address)) :
    Satisfiable (MpzGhost.withWord entry entryHeap) memory :=
  ⟨withWord_allocates valid,
    fun _ ready => retains_exists (MpzGhost.withWord_framed entry entryHeap) ready,
    fun _ ready =>
      let ⟨middle, releases⟩ := releases_exists (MpzGhost.withWord_framed entry entryHeap) ready
      ⟨middle, releases, withWord_allocates fun _ below => by
        have kept := valid below
        unfold Memory.State.validBlock at kept ⊢
        rw [releases.nextBlock_eq]
        exact kept⟩⟩

/--
A family of runtime functions `S` that each return one value of `K` (a natural number or an
integer), one contract rule for all of them: the runtime functions (`all`), the C symbol and
signature of each (`spec`), the domain on which `lean.h` calls it with the value it must return
and on which the runtime returns (`Domain`, which the arguments fix), the effect of a call, which
the function and its arguments fix (`effect`), and the outcomes that return a value with an effect
(`Returns`, which fix the result value and of which every satisfiable ghost has one on every
call of a domain whose effect is ready).
-/
structure Family (S K : Type) where
  /-- The runtime functions of the family. -/
  all : List S
  mem_all : ∀ s, s ∈ all
  /-- The C symbol and signature of a runtime function. -/
  spec : S → RuntimeHeaderClight.ExternalSpec
  /-- The calls of a runtime function that `lean.h` makes and on which it returns, with the value
  it must return. -/
  Domain : S → MpzGhost → Memory.State → List Value → K → Prop
  /-- The effect of a call of a runtime function on its arguments. -/
  effect : S → List Value → Effect
  /-- The outcomes that return a value with an effect. -/
  Returns : MpzGhost → Memory.State → Effect → K → Value → Memory.State → Prop
  domain_unique : ∀ {s ghost memory arguments k k'}, Domain s ghost memory arguments k →
    Domain s ghost memory arguments k' → k = k'
  result_eq : ∀ {ghost memory effect k result finalMemory result' finalMemory'},
    Returns ghost memory effect k result finalMemory →
      Returns ghost memory effect k result' finalMemory' → result = result'
  returns_exists : ∀ {ghost s memory arguments k}, Satisfiable ghost memory →
    Domain s ghost memory arguments k → (effect s arguments).Ready memory →
      ∃ result finalMemory, Returns ghost memory (effect s arguments) k result finalMemory

namespace Family

variable {S K : Type} (family : Family S K)

/-- The rule of a runtime function of the family: on its domain it returns the value of the
domain, with the effect of the call. -/
def Rule (s : S) (ghost : MpzGhost) (arguments : List Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ k, family.Domain s ghost memory arguments k ∧
    family.Returns ghost memory (family.effect s arguments) k result finalMemory

/-- The contract of a runtime function of the family. -/
def entry (s : S) : Entry where
  spec := family.spec s
  rule := family.Rule s

/-- The contracts of the family. -/
def entries : List Entry :=
  family.all.map family.entry

/-- The contract of every runtime function of the family is among the contracts of the family. -/
theorem entry_mem_entries (s : S) : family.entry s ∈ family.entries :=
  List.mem_map_of_mem (family.mem_all s)

/-- The rule of a runtime function fixes its result value. -/
theorem rule_result_eq {s : S} {ghost : MpzGhost} {arguments : List Value}
    {memory finalMemory finalMemory' : Memory.State} {result result' : Value}
    (call : family.Rule s ghost arguments memory result finalMemory)
    (call' : family.Rule s ghost arguments memory result' finalMemory') : result = result' := by
  obtain ⟨k, domain, returns⟩ := call
  obtain ⟨k', domain', returns'⟩ := call'
  rw [family.domain_unique domain domain'] at returns
  exact family.result_eq returns returns'

/-- `ghost` admits every call of the domains of the family from `memory` whose effect is ready
(`Effect.Ready`). -/
def Admits (ghost : MpzGhost) (memory : Memory.State) : Prop :=
  ∀ {s arguments k}, family.Domain s ghost memory arguments k →
    (family.effect s arguments).Ready memory →
      ∃ result finalMemory, family.Rule s ghost arguments memory result finalMemory

/-- A ghost that is satisfiable from `memory` admits every call of the domains of the family from
`memory` whose effect is ready. -/
theorem admits_of_satisfiable {ghost : MpzGhost} {memory : Memory.State}
    (satisfiable : Satisfiable ghost memory) : family.Admits ghost memory := by
  intro s arguments k domain ready
  obtain ⟨result, finalMemory, returns⟩ := family.returns_exists satisfiable domain ready
  exact ⟨result, finalMemory, k, domain, returns⟩

/-- **Satisfiability of the contracts.** `MpzGhost.ofExtent` admits every call of the domains of
the family whose effect is ready from every memory. -/
theorem ofExtent_admits (memory : Memory.State) : family.Admits MpzGhost.ofExtent memory :=
  family.admits_of_satisfiable (ofExtent_satisfiable memory)

/-- **Satisfiability of the contracts on the contract route.** The ghost of the route,
`MpzGhost.withWord entry entryHeap`, admits every call of the domains of the family whose effect
is ready from every memory in which the blocks of the entry world are valid. -/
theorem withWord_admits {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {memory : Memory.State}
    (valid : ∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
      memory.validBlock (entry.embedding address)) :
    family.Admits (MpzGhost.withWord entry entryHeap) memory :=
  family.admits_of_satisfiable (withWord_satisfiable valid)

/-- The extension of every runtime by the contracts of the family at `MpzGhost.ofExtent`
includes them. -/
theorem includes_ofExtent (base : Runtime.Interface) :
    ContractLayer.IncludesOf family.entries
      (externalUnion base (ContractLayer.Call family.entries MpzGhost.ofExtent base))
      MpzGhost.ofExtent :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩

/-- At a runtime that includes the contracts of the family at a ghost that admits them, every call
of the domain of a runtime function whose effect is ready has an outcome, with the empty trace,
that returns the value of the domain with the effect of the call. -/
theorem call_returns {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf family.entries runtime ghost) {memory : Memory.State}
    (admits : family.Admits ghost memory) {s : S} {arguments : List Value} {k : K}
    (domain : family.Domain s ghost memory arguments k)
    (ready : (family.effect s arguments).Ready memory) :
    ∃ result finalMemory,
      runtime.externalCall (family.entry s).external arguments memory runtime.emptyTrace result
        finalMemory ∧
          family.Returns ghost memory (family.effect s arguments) k result finalMemory := by
  obtain ⟨result, finalMemory, k', domain', returns⟩ := admits domain ready
  rw [← family.domain_unique domain domain'] at returns
  exact ⟨result, finalMemory,
    includes.call (.entry (family.entry_mem_entries s) rfl rfl ⟨_, domain', by
      rwa [← family.domain_unique domain domain']⟩), returns⟩

end Family

end Contract

end CertiLean.CompCert.V318.Concrete.Runtime
