/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Contract.BigSizeToInt
import LeanCodegen.Simulation.Concrete.Layers.RefCount

/-!
# The families of contracts of the runtime functions that return one number

The contracts of the runtime functions that return a `Nat` or `Int` object (`Contract.NatArith`,
`Contract.IntArith`) are premises; this module states them as families with one rule and gives
their satisfiability at every ghost at which their outcomes exist, among them the model ghost
`MpzGhost.ofExtent` and the ghost of the contract route `MpzGhost.withWord`
(Runtime/Contract/BigSizeToInt.lean):

* `MpzGhost.taggedWord_shiftRight_toNat`: `lean_unbox` of the tagged word of `a < 2 ^ 63` is `a`.
* `Contract.Effect`, `Contract.Retains`: a runtime function builds its result (a tagged word or
  a fresh MPZ object), or it returns one of its arguments with one more reference
  (`lean_inc(a1); return a1;`, the remainder by a tagged zero of `lean_nat_big_mod`,
  `lean_int_big_mod` and `lean_int_big_emod`; `Effect.remainder`): the result is that argument,
  the memory changed only by the increment of its reference count
  (`RefCountRuntimeLayer.IncrementMemory`, `lean_inc_ref`), and the ghost reads every block as
  before (`Retains`, `Retains.natOf_eq`, `Retains.intOf_eq`). `Effect.Ready`: a retained argument
  has a writable count (`CountReady`), on which `retains_exists` gives the outcome at every framed
  ghost.
* `Contract.Satisfiable ghost memory`: from `memory` every integer has an outcome of `Allocates`
  and every object with a writable count one of `Retains`; `ofExtent_satisfiable` from every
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

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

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
MPZ object), or it returns its argument `v` with one more reference (`retained v`:
`lean_inc(a1); return a1;`).
-/
inductive Effect
  | built
  | retained (v : Value)

/--
The effect of a remainder of the runtime (`lean_nat_big_mod`, `lean_int_big_mod`,
`lean_int_big_emod`, object.cpp of Lean 4.35.0) on the arguments `x` and `y`: on a pointer `x`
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
write: `lean_inc` on it has an outcome (`retains_exists`). -/
def CountReady (memory : Memory.State) (v : Value) : Prop :=
  ∃ block rc, v = .pointer block Offset.zero ∧ DecRef.CountAt memory block Offset.zero rc ∧
    memory.validAccess .int32 block 0 .writable = true

/-- The effect is ready from `memory`: a built result always, a retained argument when it has a
writable count (`CountReady`). -/
def Effect.Ready (memory : Memory.State) : Effect → Prop
  | .built => True
  | .retained v => CountReady memory v

/--
The outcome `result`, `finalMemory` of `lean_inc(v); return v;` from `memory` on an object `v`:
the result is `v`, the memory changed only by the increment of its count by one, the `int32` at
offset 0 of its block (`RefCountRuntimeLayer.IncrementMemory`, `lean_inc_ref`,
lean.h:694-716: a store of the incremented count, or no change when the count stays, as for a
persistent object), and the ghost reads every block as before.
-/
def Retains (ghost : MpzGhost) (memory : Memory.State) (v result : Value)
    (finalMemory : Memory.State) : Prop :=
  result = v ∧
    (∃ block, v = .pointer block Offset.zero ∧
      RefCountRuntimeLayer.IncrementMemory memory block 1 finalMemory) ∧
    ∀ block, ghost.mpzOf finalMemory block = ghost.mpzOf memory block

/-- At every framed ghost, `lean_inc(v); return v;` on an object with a writable count has an
outcome: the store of the incremented count keeps the reading of its block (`Framed.count`) and
of every other block (`Framed.agrees`). -/
theorem retains_exists {ghost : MpzGhost} (framed : ghost.Framed) {memory : Memory.State}
    {v : Value} (ready : CountReady memory v) :
    ∃ finalMemory, Retains ghost memory v v finalMemory := by
  obtain ⟨block, rc, rfl, count, writable⟩ := ready
  obtain ⟨finalMemory, increment⟩ :=
    RefCountRuntimeLayer.exists_incrementMemory (n := 1) count writable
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
A ghost at which, from `memory`, the outcomes of the contracts exist: every integer has a fresh
MPZ object (`Allocates`) and every object with a writable count can be retained (`Retains`).
-/
structure Satisfiable (ghost : MpzGhost) (memory : Memory.State) : Prop where
  allocates : ∀ i : Int, ∃ result finalMemory, Allocates ghost memory i result finalMemory
  retains : ∀ ⦃v : Value⦄, CountReady memory v → ∃ finalMemory, Retains ghost memory v v finalMemory

/-- `MpzGhost.ofExtent` is satisfiable from every memory. -/
theorem ofExtent_satisfiable (memory : Memory.State) : Satisfiable MpzGhost.ofExtent memory :=
  ⟨allocates_exists memory, fun _ ready => retains_exists MpzGhost.ofExtent_framed ready⟩

/-- The ghost of the contract route, `MpzGhost.withWord entry entryHeap`, is satisfiable from
every memory in which the blocks of the entry world are valid. -/
theorem withWord_satisfiable {entry : BlockAllocation} {entryHeap : LeanCodegen.Runtime.Heap}
    {memory : Memory.State}
    (valid : ∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
      memory.validBlock (entry.embedding address)) :
    Satisfiable (MpzGhost.withWord entry entryHeap) memory :=
  ⟨withWord_allocates valid,
    fun _ ready => retains_exists (MpzGhost.withWord_framed entry entryHeap) ready⟩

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
theorem withWord_admits {entry : BlockAllocation} {entryHeap : LeanCodegen.Runtime.Heap}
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

end LeanCodegen.CompCert.V318.Concrete.Runtime
