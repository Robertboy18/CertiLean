/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Layers.Union
public import CertiLean.Simulation.Concrete.State
public import CertiLean.Simulation.Contract.Row
public import CertiLean.Source.Model

import all CertiLean.Source.Extern
import all Init.Meta.Defs

/-!
# Contracts for C runtime functions

Some runtime functions that the emitted C calls are compiled C++ (`runtime/object.cpp`), not
`static inline` functions of `lean.h`, so no Clight body of theirs exists to run. This module
states what such a function does as a *contract*, an operational rule of the external-call
interface, in the style of the other runtime layers (`ScalarBoxingRuntimeLayer`,
Simulation/Concrete/Layers.lean):

* `MpzGhost`: the ghost reading `mpzOf` of the runtime's private MPZ objects (the concrete state
  relation leaves their memory unconstrained), and `MpzGhost.Ties`, which ties that reading to the
  source `.mpz` payloads of `Source.Model.NatRep`. The concrete ghost
  `MpzGhost.ofHeap` ties every heap (`MpzGhost.ofHeap_ties`). The model reading `MpzGhost.ofWord`,
  the unsigned 64-bit word at byte offset 8 of a block, keeps the reading of every block that a
  memory change preserves (`MpzGhost.ofWord_preserved`). `MpzGhost.Framed` is the frame law of a
  ghost: its reading of a block survives a memory change that keeps the block and a store of the
  reference count at offset 0 of the block.
* `MpzTied`: the memory-reading invariant of the contract route, in the shape of an entry premise
  of `LocatedRecursiveWith`: the world extends the entry world and the ghost ties the heap of the
  state in the memory. The concrete state relation `AllocationStateRelation`
  (Simulation/Concrete/State.lean, unchanged) leaves the memory of MPZ objects unconstrained;
  `MpzTied` adds the tie.
* `Contract.Entry`, `Contract.registry`: the contracts, each a C symbol, its `ExternalSpec` and a
  rule over the ghost. Each contract is a contract row (`@[contract_row]`, `@[contract_family]`,
  Simulation/Contract/Row.lean) with a theorem that its rule is satisfiable, and the registry is
  generated from the rows of the comparisons (`contract_rows% [Nat.decEq, …, Int.decLe]`, in the
  order of the entry names). It holds `lean_nat_big_eq`, `lean_nat_big_lt`,
  `lean_nat_big_le` (lean.h:1698-1700) and `lean_int_big_eq`, `lean_int_big_le`,
  `lean_int_big_lt` (lean.h:1935-1937), the slow paths of `lean_nat_dec_eq`, `lean_nat_dec_lt`,
  `lean_nat_dec_le` (lean.h:1807-1851), `lean_int_dec_eq`, `lean_int_dec_le` and
  `lean_int_dec_lt` (lean.h:2222-2226): one family row, `NatComparison.entry` over
  `NatComparison.all`, called by the six comparisons. Each rule is stated on the domain lean.h
  calls it on (arguments not both tagged words), is deterministic (`NatComparison.rule_det`),
  leaves the memory unchanged and admits a call at a ghost reading `2^63`
  (`NatComparison.rule_exists`). The registry also holds `lean_unbox` (`unboxEntry`), which the
  fast path of the `Int` orders calls through `lean_scalar_to_int`: a `static inline` function of
  lean.h:368 that the lp64 header declares as an external (`RuntimeHeaderClight.externalSpecs`), with
  its lean.h body `(size_t)o >> 1` on a word as its rule (`unbox_rule`). These are the contracts
  the comparison and `ofNat` routes call. The membership theorems
  (`NatComparison.entry_mem_registry`, `unboxEntry_mem_registry`) do not depend on the order of the
  list.
* `Contract.layerRegistry`: the contracts of the layer, generated from the rows of the comparisons
  and `Int.ofNat`: the registry and `lean_big_size_t_to_int` (`bigSizeToIntEntry`, lean.h:1942),
  the big branch of `lean_nat_to_int` (lean.h:1977-1987): on a word in `[2^31, 2^63)` its rule
  `BigSizeToInt` allocates one fresh block, which the ghost reads as the word, and keeps the ghost
  reading of every existing block (its satisfiability is `Contract.bigSizeToInt_exists`, at the
  ghost `MpzGhost.ofWord` that reads the word at offset 8 of a block). The `Int.ofNat` route
  calls it through the `lean_nat_to_int` body of the certified program
  (`Contract.IntOfNat.Slice`, Contract/IntOfNat.lean). `mem_layerRegistry_of_mem_registry`
  and `bigSizeToIntEntry_mem_layerRegistry` do not depend on the order either.
* `ContractLayer`: the layer. `ContractLayer.extend base ghost` adds the rules of
  `layerRegistry` at `ghost`. `ContractLayer.IncludesOf entries runtime ghost` is the premise of the
  claims about the runtime: wherever the rule of an entry admits a call, `runtime` has one with an
  outcome of the rule. A rule may leave open what the C function decides (the digits of a new big
  number, the bytes that the allocator leaves), and a runtime with one result for each call meets the
  premise. `Contract.Entry.parts` says for which outcomes the premise asks one by one, and
  `Contract.Entry.Exact` is the class of the contracts for which it gives every call of the rule
  (`IncludesOf.exact`). `ContractLayer.Includes runtime ghost`, the premise of the comparison and
  `ofNat` routes, is `IncludesOf registry`; `includesOf_extend` and `includes_extend` are their
  instances at every base runtime, with `includesOf_union`, `IncludesOf.mono` and `IncludesOf.lift`.
* `Contract.NatComparison.inline_of_prim`: the link to the source. At every runtime that includes
  the layer at a ghost tying the source MPZ objects, a source `Nat.decEq`, `Nat.decLt`,
  `Nat.decLe`, `Int.decEq`, `Int.decLt` or `Int.decLe` step (`Source.Model.Prim`) on two related
  arguments is answered by the meaning of the inline `lean.h` function, `NatComparison.Inline`:
  the word comparison when both arguments are tagged, otherwise a call of the contract; the
  result represents the source `Bool`.

The C++ source of the six slow paths is not part of the pinned toolchain (only `lean.h` is), so
the rules are contracts, not transcriptions. Each states the comparison of the represented
numbers on normalized arguments: an MPZ object of a `Nat` holds a value of at least `2^63`, the
bound `natOf` checks, as `Source.Readback.natOf?` does.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-! ## The ghost reading of MPZ objects -/

/--
The ghost reading of the runtime's private MPZ objects: `mpzOf memory block = some value` says
that the MPZ object at offset zero of `block` holds the integer `value` in `memory`.

The digits of an MPZ object stay in the runtime's own layout, which the concrete state relation
(`AllocationStateRelation`, Simulation/Concrete/State.lean) does not constrain. Contracts on MPZ
arguments are stated over this reading, and `MpzGhost.Ties` relates it to the source heap.
-/
structure MpzGhost where
  /-- The integer held by the MPZ object at offset zero of a block in a memory, `none` if the
  block holds no MPZ object. -/
  mpzOf : Memory.State → Block → Option Int

namespace MpzGhost

/--
The natural number a target value represents under `ghost` at `memory`: a tagged word
`2 n + 1` (`lean_box n`) represents `n`, and a pointer at offset zero to an MPZ object holding a
value `n ≥ 2^63` represents `n`, as in the source representation `Source.Model.NatRep`.
-/
def natOf (ghost : MpzGhost) (memory : Memory.State) : Value → Option Nat
  | .long word => if word % 2 = 1 then some (word.toNat / 2) else none
  | .pointer block offset =>
      if offset = Offset.zero then
        match ghost.mpzOf memory block with
        | some (.ofNat n) => if Source.Model.bound ≤ n then some n else none
        | _ => none
      else none
  | _ => none

/--
`ghost` reads every MPZ object of the source heap `heap` that `allocation` maps: the block of an
allocated address whose object has the payload `.mpz value` reads `value` in `memory`.
-/
def Ties (ghost : MpzGhost) (allocation : BlockAllocation) (heap : CertiLean.Runtime.Heap)
    (memory : Memory.State) : Prop :=
  ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄ ⦃value : Int⦄,
    address < allocation.sourceNext → heap address = some object →
      object.payload = .mpz value →
        ghost.mpzOf memory (allocation.embedding address) = some value

/--
The frame law of a ghost: its reading of a block depends on that block only. A memory change
that keeps the contents and permissions of the block (`Memory.State.AgreesAt`) keeps the reading,
and so does a store of the reference-count word at offset 0 of the block (the `int32` store of
`lean_inc` and `lean_dec`). `MpzGhost.withWord_framed` (Simulation/Contract/BigSizeToInt.lean) is an
instance.
-/
structure Framed (ghost : MpzGhost) : Prop where
  /-- A change that keeps the block keeps its reading. -/
  agrees : ∀ ⦃memory later : Memory.State⦄ ⦃block : Block⦄, memory.AgreesAt later block →
    ghost.mpzOf later block = ghost.mpzOf memory block
  /-- A store of the reference-count word at offset 0 of the block keeps its reading. -/
  count : ∀ ⦃memory later : Memory.State⦄ ⦃block : Block⦄ ⦃word : Value⦄,
    memory.store .int32 block 0 word = some later →
      ghost.mpzOf later block = ghost.mpzOf memory block

/-- The LP64 word of `lean_box n` for `n < 2^63` is `2 n + 1`. -/
theorem taggedWord_toNat {n : Nat} (fits : n < Source.Model.bound) :
    (taggedWord n).toNat = 2 * n + 1 := by
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  simp only [taggedWord, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- The word of `lean_box n` for `n < 2^63` has its low bit set. -/
theorem taggedWord_odd {n : Nat} (fits : n < Source.Model.bound) :
    taggedWord n % 2 = 1 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, taggedWord_toNat fits]
  simp only [UInt64.reduceToNat]
  omega

/-- The ghost reading of a tagged word. -/
theorem natOf_taggedWord (ghost : MpzGhost) (memory : Memory.State) {n : Nat}
    (fits : n < Source.Model.bound) :
    ghost.natOf memory (.long (taggedWord n)) = some n := by
  simp only [natOf, taggedWord_odd fits, ite_true, taggedWord_toNat fits]
  congr 1
  omega

/--
Under a ghost that ties the source heap, a target value related to a source value that
represents `n` reads `n`.
-/
theorem natOf_of_natRep {ghost : MpzGhost} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State} {n : Nat}
    {source : SourceValue} {target : Value}
    (ties : ghost.Ties allocation state.heap memory)
    (rep : Source.Model.NatRep state n source)
    (related : allocation.ValueRelation source target) :
    ghost.natOf memory target = some n := by
  rcases rep with ⟨small, rfl⟩ | ⟨large, address, object, rfl, found, payload⟩
  · cases related.representation with
    | tagged _ _ => exact natOf_taggedWord ghost memory small
  · obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    simp only [natOf, ite_true, ties below found payload, large]

/--
The integer a target value represents under `ghost` at `memory`: a tagged word `2 n + 1` with
`n < 2^32` (`lean_box((unsigned)i)`, lean.h:1945-1959) represents `Source.Model.intOfPayload n`
(`lean_scalar_to_int`, lean.h:1969-1975), and a pointer at offset zero to an MPZ object holding
an integer outside `[-2^31, 2^31)` represents it, as in the source representation
`Source.Model.IntRep`.
-/
def intOf (ghost : MpzGhost) (memory : Memory.State) : Value → Option Int
  | .long word =>
      if word % 2 = 1 ∧ word.toNat / 2 < 2 ^ 32 then
        some (Source.Model.intOfPayload (word.toNat / 2))
      else none
  | .pointer block offset =>
      if offset = Offset.zero then
        match ghost.mpzOf memory block with
        | some i => if Source.Model.IntSmall i then none else some i
        | none => none
      else none
  | _ => none

/--
Under a ghost that ties the source heap, a target value related to a source value that
represents the integer `i` reads `i`.
-/
theorem intOf_of_intRep {ghost : MpzGhost} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State} {i : Int}
    {source : SourceValue} {target : Value}
    (ties : ghost.Ties allocation state.heap memory)
    (rep : Source.Model.IntRep state i source)
    (related : allocation.ValueRelation source target) :
    ghost.intOf memory target = some i := by
  rcases rep with ⟨small, rfl⟩ | ⟨large, address, object, rfl, found, payload⟩
  · cases related.representation with
    | tagged _ _ =>
        have fits := Source.Model.intPayload_lt i
        have bound : Source.Model.bound = 2 ^ 63 := rfl
        have below : Source.Model.intPayload i < Source.Model.bound := by omega
        have half : (taggedWord (Source.Model.intPayload i)).toNat / 2 =
            Source.Model.intPayload i := by
          rw [taggedWord_toNat below]
          omega
        simp only [intOf]
        rw [half, ite_eq_left ⟨taggedWord_odd below, fits⟩,
          Source.Model.intOfPayload_intPayload small]
  · obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    simp only [intOf, ite_true, ties below found payload, large, ite_false]

/--
The ghost reading of the MPZ payloads of a source heap through an allocation: the block of an
allocated address reads the payload of its MPZ object, every other block reads `none`. It does
not depend on the memory.
-/
noncomputable def ofHeap (allocation : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    MpzGhost where
  mpzOf _ block :=
    open Classical in
    if found : ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block
    then
      match heap (Classical.choose found) with
      | some ⟨_, .mpz value⟩ => some value
      | _ => none
    else none

/-- `ofHeap allocation heap` ties `heap` at every memory: `Ties` has an instance. -/
theorem ofHeap_ties (allocation : BlockAllocation) (heap : CertiLean.Runtime.Heap)
    (memory : Memory.State) : (ofHeap allocation heap).Ties allocation heap memory := by
  intro address object value below found payload
  have mapped :
      ∃ other, other < allocation.sourceNext ∧
        allocation.embedding other = allocation.embedding address :=
    ⟨address, below, rfl⟩
  have chosen := Classical.choose_spec mapped
  have same : Classical.choose mapped = address :=
    allocation.embedding.injective_below chosen.1 below chosen.2
  obtain ⟨header, payload'⟩ := object
  cases payload
  simp only [ofHeap, mapped, ↓reduceDIte, same, found]

/--
A concrete memory reading of MPZ objects: the block holds the integer of the unsigned 64-bit
word at byte offset 8, past the 8-byte object header, whose reference count at offset 0 the
generated code writes.
-/
def ofWord : MpzGhost where
  mpzOf memory block :=
    match memory.load .int64 block 8 with
    | some (.long w) => some (w.toNat : Int)
    | _ => none

/-- `ofWord` reads every block that a memory change preserves as before. -/
theorem ofWord_preserved {memory later : Memory.State}
    (preservation : memory.PreservesExistingBlocks later) {block : Block}
    (valid : memory.validBlock block) :
    ofWord.mpzOf later block = ofWord.mpzOf memory block := by
  simp only [ofWord, preservation.load valid .int64 8]

end MpzGhost

/-! ## The invariant of the contract route -/

/--
The memory-reading invariant of the contract route at the ghost `ghost` from the entry world
`entry`: the world `allocation` extends `entry`, and `ghost` reads in `memory` every MPZ object of
the heap of `state` that `allocation` maps (`MpzGhost.Ties`), the objects allocated since the
entry included. It has the shape of an entry premise of `LocatedRecursiveWith` (a world, a source
state and a memory). It holds at the entry at the ghost `MpzGhost.withWord entry state.heap`
(`MpzGhost.withWord_mpzTied`, Simulation/Contract/BigSizeToInt.lean), and
`MpzGhost.Ties.of_mpzGrown` (Simulation/Contract/Call.lean) carries its tie across a source step
that grows the MPZ objects.
-/
def MpzTied (ghost : MpzGhost) (entry allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  entry.Extends allocation ∧ ghost.Ties allocation state.heap memory

/-! ## The registry -/

namespace Contract

/--
A target value is a tagged word: a `long` with its low bit set, the values on which
`lean_is_scalar` (lean.h:366) answers `1`.
-/
def IsTaggedWord : Value → Prop
  | .long word => word % 2 = 1
  | _ => False

/-- A tagged word is a `long` with its low bit set. -/
theorem IsTaggedWord.exists_long {v : Value} (tagged : IsTaggedWord v) :
    ∃ word, v = .long word ∧ word % 2 = 1 := by
  cases v with
  | long word => exact ⟨word, rfl, tagged⟩
  | _ => exact tagged.elim

/-- The number domains of the comparisons: natural numbers and integers. -/
inductive NumberDomain
  | nat
  | int

namespace NumberDomain

/-- A source value represents an integer of the domain: a natural number by
`Source.Model.NatRep`, an integer by `Source.Model.IntRep`. -/
def Rep : NumberDomain → CertiLean.Runtime.State → Int → SourceValue → Prop
  | .nat, state, a, v => ∃ n : Nat, a = n ∧ Source.Model.NatRep state n v
  | .int, state, a, v => Source.Model.IntRep state a v

/-- The ghost reading of the domain, as an integer: `MpzGhost.natOf` or `MpzGhost.intOf`. -/
def read : NumberDomain → MpzGhost → Memory.State → Value → Option Int
  | .nat, ghost, memory, v => (ghost.natOf memory v).map fun n : Nat => (n : Int)
  | .int, ghost, memory, v => ghost.intOf memory v

/-- Under a ghost that ties the source heap, a target value related to a source value that
represents `a` in the domain reads `a`. -/
theorem read_of_rep (d : NumberDomain) {ghost : MpzGhost} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State} {a : Int}
    {source : SourceValue} {target : Value}
    (ties : ghost.Ties allocation state.heap memory) (rep : d.Rep state a source)
    (related : allocation.ValueRelation source target) :
    d.read ghost memory target = some a := by
  cases d with
  | nat =>
      obtain ⟨n, rfl, rep⟩ := rep
      simp only [read, MpzGhost.natOf_of_natRep ties rep related, Option.map_some]
  | int => exact MpzGhost.intOf_of_intRep ties rep related

end NumberDomain

/-- A set of outcomes of calls: at a ghost, the values and the memories that a call with the arguments
can leave in a memory. -/
abbrev Outcomes := MpzGhost → List Value → Memory.State → Value → Memory.State → Prop

/-- All outcomes. -/
def Outcomes.all : Outcomes := fun _ _ _ _ _ => True

/-- One set for each value and memory after a call. -/
def Outcomes.Each (part : Outcomes) : Prop :=
  ∃ result finalMemory, part = fun _ _ _ value memory => value = result ∧ memory = finalMemory

/--
One contract: the C symbol, argument types and result type of a runtime function (`spec`), the
calls it admits (`rule ghost arguments memory result finalMemory`), read through the ghost
reading of MPZ objects, the calling convention of its declaration, and what it asks of a runtime
(`parts`).
-/
structure Entry where
  /-- The C symbol and signature, as `RuntimeHeaderClight.externalSpecs` states its entries. -/
  spec : RuntimeHeaderClight.ExternalSpec
  /-- The calls the contract admits: arguments, memory, result and final memory. -/
  rule : MpzGhost → List Value → Memory.State → Value → Memory.State → Prop
  /-- The convention of a prototype, or of a declaration `T f();`. -/
  convention : Clight.CallingConvention := Clight.defaultCallingConvention
  /-- **What a runtime must have of the rule.** For each part, wherever the rule has an outcome in the
  part, the runtime has a call with an outcome of the rule in this part (`ContractLayer.IncludesOf`).
  By default all outcomes are one part, so one of them is enough for each call. A contract has more
  parts when the source step says more about the outcome: which answer a foreign call has, or which
  changes other threads make around a call. -/
  parts : Outcomes → Prop := (· = .all)

/-- The Clight external of an entry. With a prototype it is that of
`RuntimeHeaderClight.externalFundef`. -/
def Entry.external (entry : Entry) : Clight.ExternalFunction :=
  ToClight.externalFunction LP64ClightContext.context entry.spec.name
    (ToClight.externalSignature entry.spec.arguments entry.spec.result entry.convention)

/-- The definition of an entry in a program that declares it. -/
def Entry.fundef (entry : Entry) : Clight.Fundef :=
  .external entry.external entry.spec.arguments entry.spec.result entry.convention

/-- **Each outcome of the rule is the only one in some part.** Then a runtime that meets the contract
has every call of the rule (`ContractLayer.IncludesOf.exact`). The instances are the contracts whose
arguments and memory fix the value and the memory after the call (`of_one`), and those with a part
for each outcome (`of_each`). The contracts that allocate a big number have none: there the claims
take the outcome that the runtime has (`ContractLayer.IncludesOf.outcome`). -/
class Entry.Exact (entry : Entry) : Prop where
  only : ∀ {ghost : MpzGhost} {arguments : List Value} {memory finalMemory : Memory.State}
    {result : Value}, entry.rule ghost arguments memory result finalMemory →
      ∃ part, entry.parts part ∧ part ghost arguments memory result finalMemory ∧
        ∀ {value : Value} {later : Memory.State}, entry.rule ghost arguments memory value later →
          part ghost arguments memory value later → value = result ∧ later = finalMemory

/-- A contract with one outcome for each call. -/
theorem Entry.Exact.of_one {entry : Entry}
    (one : ∀ {ghost : MpzGhost} {arguments : List Value} {memory finalMemory later : Memory.State}
      {result value : Value}, entry.rule ghost arguments memory result finalMemory →
        entry.rule ghost arguments memory value later → result = value ∧ finalMemory = later)
    (whole : entry.parts .all := by exact rfl) : entry.Exact :=
  ⟨fun rule => ⟨.all, whole, trivial, fun other _ => one other rule⟩⟩

/-- A contract with a part for each outcome. -/
theorem Entry.Exact.of_each {entry : Entry} (each : entry.parts = Outcomes.Each := by rfl) :
    entry.Exact :=
  ⟨fun {_ _ _ finalMemory result} _ =>
    ⟨fun _ _ _ value memory => value = result ∧ memory = finalMemory,
      by rw [each]; exact ⟨result, finalMemory, rfl⟩, ⟨rfl, rfl⟩, fun _ same => same⟩⟩

/--
The comparisons whose slow paths call the runtime, one family over the number domain
(`domain`) and the relation: `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt` and
`Int.decLe`.
-/
inductive NatComparison
  | eq
  | lt
  | le
  | intEq
  | intLt
  | intLe
  deriving Repr

namespace NatComparison

/-- The members of the family, in the order of their constructors. -/
def all : List NatComparison := [.eq, .lt, .le, .intEq, .intLt, .intLe]

/-- The number domain of the comparison. -/
def domain : NatComparison → NumberDomain
  | .eq | .lt | .le => .nat
  | .intEq | .intLt | .intLe => .int

/-- The source extern of the comparison (`Source.Model.Prim`). -/
def source : NatComparison → Lean.Name
  | .eq => ``Nat.decEq
  | .lt => ``Nat.decLt
  | .le => ``Nat.decLe
  | .intEq => ``Int.decEq
  | .intLt => ``Int.decLt
  | .intLe => ``Int.decLe

/-- The C symbol of the slow path (lean.h:1698-1700, :1935-1937). -/
def symbol : NatComparison → String
  | .eq => "lean_nat_big_eq"
  | .lt => "lean_nat_big_lt"
  | .le => "lean_nat_big_le"
  | .intEq => "lean_int_big_eq"
  | .intLt => "lean_int_big_lt"
  | .intLe => "lean_int_big_le"

/-- The relation of the comparison, on the integers of its domain. -/
def test : NatComparison → Int → Int → Bool
  | .eq, a, b | .intEq, a, b => decide (a = b)
  | .lt, a, b | .intLt, a, b => decide (a < b)
  | .le, a, b | .intLe, a, b => decide (a ≤ b)

/-- The fast path on two tagged words: `a1 == a2`, `a1 < a2`, `a1 <= a2` (lean.h:1811, :1843,
:1829, :2177), and for the `Int` orders the signed 32-bit comparison of the payloads
`(int)(unsigned)lean_unbox(a)` of `lean_scalar_to_int` (lean.h:1969-1975, :2189, :2197). -/
def wordTest : NatComparison → UInt64 → UInt64 → Bool
  | .eq, x, y | .intEq, x, y => decide (x = y)
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .intLt, x, y => ((x >>> 1).toBitVec.truncate 32).slt ((y >>> 1).toBitVec.truncate 32)
  | .intLe, x, y => ((x >>> 1).toBitVec.truncate 32).sle ((y >>> 1).toBitVec.truncate 32)

/--
The rule of the slow path `c.symbol`, on the domain lean.h calls it on: two arguments that are
not both tagged words (the `else` branches of `lean_nat_eq`, `lean_nat_le`, `lean_nat_lt`,
`lean_int_eq`, `lean_int_le` and `lean_int_lt`, lean.h:1812-1814, :1830-1832, :1844-1846,
:2179-2180, :2190-2191, :2198-2199), each representing an integer of the domain of `c` under the
ghost (`NumberDomain.read`). The result is the C `bool` of the comparison and the memory is
unchanged.
-/
def Rule (c : NatComparison) (ghost : MpzGhost) (arguments : List Value)
    (memory : Memory.State) (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ x y a b, arguments = [x, y] ∧ ¬ (IsTaggedWord x ∧ IsTaggedWord y) ∧
    c.domain.read ghost memory x = some a ∧ c.domain.read ghost memory y = some b ∧
    result = .int (if c.test a b then 1 else 0) ∧ finalMemory = memory

/-- The registry entry of the comparison: `bool c.symbol(lean_object *, lean_object *)`. -/
def entry (c : NatComparison) : Entry where
  spec :=
    ⟨c.symbol,
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      ScalarClight.boolType⟩
  rule := c.Rule

/-- The rule of a comparison is deterministic: the arguments and the memory fix the result and
the final memory. -/
theorem rule_det {c : NatComparison} {ghost : MpzGhost} {arguments : List Value}
    {memory : Memory.State} {result result' : Value} {finalMemory finalMemory' : Memory.State}
    (call : c.Rule ghost arguments memory result finalMemory)
    (call' : c.Rule ghost arguments memory result' finalMemory') :
    result = result' ∧ finalMemory = finalMemory' := by
  obtain ⟨x, y, a, b, rfl, -, hx, hy, rfl, rfl⟩ := call
  obtain ⟨x', y', a', b', same, -, hx', hy', rfl, rfl⟩ := call'
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
  obtain rfl : a = a' := Option.some.inj (hx.symm.trans hx')
  obtain rfl : b = b' := Option.some.inj (hy.symm.trans hy')
  exact ⟨rfl, rfl⟩

instance {c : NatComparison} : c.entry.Exact :=
  .of_one rule_det

/-- The members of the family. -/
theorem mem_all (c : NatComparison) : c ∈ all := by
  cases c <;> simp [all]

/-- **Satisfiability of the comparison contracts.** At the ghost that reads `Source.Model.bound`
(`2 ^ 63`) at every block, in every memory, the rule of every comparison admits a call on two
pointers at offset zero of one block, with the memory unchanged. -/
theorem rule_exists (c : NatComparison) (memory : Memory.State) (block : Block) :
    ∃ result, c.Rule ⟨fun _ _ => some (.ofNat Source.Model.bound)⟩
      [.pointer block Offset.zero, .pointer block Offset.zero] memory result memory := by
  have read : c.domain.read ⟨fun _ _ => some (.ofNat Source.Model.bound)⟩ memory
      (.pointer block Offset.zero) = some (Source.Model.bound : Int) := by
    cases c <;> simp [domain, NumberDomain.read, MpzGhost.natOf, MpzGhost.intOf,
      Source.Model.IntSmall] <;> decide
  exact ⟨_, _, _, _, _, rfl, fun tagged => tagged.1, read, read, rfl, rfl⟩

end NatComparison

attribute [contract_family NatComparison.all NatComparison.rule_exists called_by
  NatComparison.source] NatComparison.entry

/-- `size_t lean_unbox(lean_object *)` (lean.h:368), declared as an external by the lp64 header
(`RuntimeHeaderClight.externalSpecs`): on a word `w` it returns `w >>> 1`, its lean.h body
`(size_t)o >> 1`, and leaves the memory unchanged. -/
def unboxEntry : Entry where
  spec :=
    ⟨"lean_unbox", [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      InitializationHeaderClight.sizeType LP64ClightContext.context⟩
  rule _ arguments memory result finalMemory :=
    ∃ w : UInt64, arguments = [.long w] ∧ result = .long (w >>> 1) ∧ finalMemory = memory

/-- The rule of `lean_unbox` admits its lean.h result `w >>> 1` on every word `w`, at every ghost
and in every memory. -/
theorem unbox_rule (ghost : MpzGhost) (memory : Memory.State) (w : UInt64) :
    unboxEntry.rule ghost [.long w] memory (.long (w >>> 1)) memory :=
  ⟨w, rfl, rfl, rfl⟩

attribute [contract_row "lean_unbox" unbox_rule called_by Int.decLt Int.decLe] unboxEntry

instance : unboxEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨w, rfl, rfl, rfl⟩ := first
    obtain ⟨w', same, rfl, rfl⟩ := second
    obtain rfl := Value.long.inj (List.cons.inj same).1
    exact ⟨rfl, rfl⟩

/--
The calls of `lean_object * lean_big_size_t_to_int(size_t v)` (lean.h:1942) that the contract
admits at the ghost `ghost`, on the domain on which `lean_nat_to_int` (lean.h:1977-1987) calls it:
a word `v` above `LEAN_MAX_SMALL_INT` (`INT_MAX` on LP64, lean.h:1923) and below `2^63` (the
payload of a tagged natural). The result is the pointer at offset zero of the fresh block
`memory.nextBlock`; the final memory allocates that one block and preserves every existing block
(`ObjectAllocationMemory`); `ghost` reads the integer `v` at the fresh block and reads every
existing block as before; the `m_rc` field at byte 0 of the fresh block is a writable 32-bit
location holding the count 1 of a fresh single-threaded object (the header that `lean_alloc_mpz`
writes). Unlike the other rules of the registry, this one allocates.
-/
def BigSizeToInt (ghost : MpzGhost) (arguments : List Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ w : UInt64, arguments = [.long w] ∧ 2 ^ 31 ≤ w.toNat ∧ w.toNat < 2 ^ 63 ∧
    result = .pointer memory.nextBlock Offset.zero ∧
    ObjectAllocationMemory memory finalMemory ∧
    ghost.mpzOf finalMemory memory.nextBlock = some (w.toNat : Int) ∧
    (∀ ⦃block : Block⦄, memory.validBlock block →
      ghost.mpzOf finalMemory block = ghost.mpzOf memory block) ∧
    finalMemory.load .int32 memory.nextBlock 0 = some (.int (1 : Int32).toUInt32) ∧
    finalMemory.validAccess .int32 memory.nextBlock 0 .writable = true

/-- The registry entry of `lean_object * lean_big_size_t_to_int(size_t)` (lean.h:1942), the
big branch of `lean_nat_to_int` (lean.h:1977-1987), with the rule `BigSizeToInt`. -/
def bigSizeToIntEntry : Entry where
  spec :=
    ⟨"lean_big_size_t_to_int", [InitializationHeaderClight.sizeType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule := BigSizeToInt

/--
Satisfiability of the contract of `lean_big_size_t_to_int`: at the concrete ghost
`MpzGhost.ofWord`, every memory and every word of the contract's domain have an admitted call
(the fresh block of `[0, 16)` with the word stored at offset 8 and the count 1 at offset 0).
-/
theorem bigSizeToInt_exists (memory : Memory.State) {w : UInt64}
    (above : 2 ^ 31 ≤ w.toNat) (below : w.toNat < 2 ^ 63) :
    ∃ result finalMemory, BigSizeToInt MpzGhost.ofWord [.long w] memory result finalMemory := by
  obtain ⟨stored, storedEquation⟩ :=
    (memory.allocate 0 16).1.store_exists_of_validAccess .int64 memory.nextBlock 8 (.long w)
      (memory.allocate_validAccess 0 16 .int64 8 .writable (by decide)
        (by simp [Memory.chunkSize]) (by decide))
  have writable : stored.validAccess .int32 memory.nextBlock 0 .writable = true := by
    rw [Memory.State.validAccess_store storedEquation]
    exact memory.allocate_validAccess 0 16 .int32 0 .writable (by decide)
      (by simp [Memory.chunkSize]) (by decide)
  obtain ⟨counted, countedEquation⟩ :=
    stored.store_exists_of_validAccess .int32 memory.nextBlock 0 (.int (1 : Int32).toUInt32)
      writable
  have preservation : memory.PreservesExistingBlocks counted :=
    (((Memory.State.PreservesExistingBlocks.refl memory).allocate 0 16).store
      (by simp [Memory.State.validBlock]) storedEquation).store
      (by simp [Memory.State.validBlock]) countedEquation
  have next : counted.nextBlock = (memory.allocate 0 16).1.nextBlock := by
    rw [Memory.State.nextBlock_store countedEquation, Memory.State.nextBlock_store storedEquation]
  refine ⟨.pointer memory.nextBlock Offset.zero, counted, w, rfl, above, below, rfl,
    ⟨preservation, ?_, ?_⟩, ?_, fun _ valid => MpzGhost.ofWord_preserved preservation valid, ?_,
    ?_⟩
  · unfold Memory.State.validBlock
    rw [next]
    exact memory.allocate_validBlock_new 0 16
  · rw [next]
    rfl
  · simp only [MpzGhost.ofWord,
      Memory.State.load_store_other_same_block (readChunk := .int64) (readOffset := 8)
        countedEquation (.inl (by simp [Memory.chunkSize])),
      Memory.State.load_store_same storedEquation,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long w) (by rfl) trivial]
  · rw [Memory.State.load_store_same countedEquation,
      Memory.decode_encode_of_canonical (type := .int .i32 .signed Clight.noAttr) (chunk := .int32)
        (value := .int (1 : Int32).toUInt32) rfl rfl]
  · rw [Memory.State.validAccess_store countedEquation]
    exact writable

attribute [contract_row "lean_big_size_t_to_int" bigSizeToInt_exists called_by Int.ofNat]
  bigSizeToIntEntry

/-- The registry of contracts: the contracts of the rows of the comparisons `Nat.decEq`, …,
`Int.decLe` (`contract_rows%`), the slow paths of the comparisons (`NatComparison.entry`) and
`lean_unbox` (`unboxEntry`), which the fast path of the `Int` orders calls. These are the contracts
the comparison and `ofNat` routes call (`ContractLayer.Includes`). -/
def registry : List Entry :=
  contract_rows% [Nat.decEq, Nat.decLt, Nat.decLe, Int.decEq, Int.decLt, Int.decLe]

/-- The entry of every comparison is in the registry. -/
theorem NatComparison.entry_mem_registry (c : NatComparison) : c.entry ∈ registry := by
  simp [registry, NatComparison.mem_all]

/-- The entry of `lean_unbox` is in the registry. -/
theorem unboxEntry_mem_registry : unboxEntry ∈ registry := by
  simp [registry]

/-- The contracts of the contract layer (`ContractLayer.extend`): the contracts of the rows of the
comparisons and of `Int.ofNat` (`contract_rows%`), the registry and `lean_big_size_t_to_int`
(`bigSizeToIntEntry`), which `lean_nat_to_int`, the C function of `Int.ofNat`, calls. -/
def layerRegistry : List Entry :=
  contract_rows% [Nat.decEq, Nat.decLt, Nat.decLe, Int.decEq, Int.decLt, Int.decLe, Int.ofNat]

/-- The entry of `lean_big_size_t_to_int` is in the contracts of the layer. -/
theorem bigSizeToIntEntry_mem_layerRegistry : bigSizeToIntEntry ∈ layerRegistry := by
  simp [layerRegistry]

/-- Every contract of the registry is a contract of the layer. -/
theorem mem_layerRegistry_of_mem_registry ⦃entry : Entry⦄ (member : entry ∈ registry) :
    entry ∈ layerRegistry := by
  simp only [registry, layerRegistry, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at member ⊢
  grind

end Contract

/-! ## The contract layer -/

namespace ContractLayer

open Contract

/-- The calls of the contracts `entries` at `ghost`: a call of the external of an entry of
`entries`, with the empty trace, by the entry's rule. -/
inductive Call (entries : List Entry) (ghost : MpzGhost) (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  | entry
      {entry : Entry}
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      (member : entry ∈ entries)
      (external_eq : external = entry.external)
      (trace_eq : trace = base.emptyTrace)
      (rule : entry.rule ghost arguments memory result finalMemory) :
      Call entries ghost base external arguments memory trace result finalMemory

/-- Extend a runtime interface with the contracts of the layer (`layerRegistry`) at `ghost`. -/
def extend (base : Runtime.Interface) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion base (Call layerRegistry ghost base)

/-- **The runtime meets the contracts `entries` at `ghost`.** For each part of a contract, wherever its
rule has an outcome in the part, the runtime has a call, with the empty trace, that leaves an outcome
of the rule in this part. The rule may admit other outcomes that the runtime does not have. -/
structure IncludesOf (entries : List Entry) (runtime : Runtime.Interface) (ghost : MpzGhost) :
    Prop where
  call :
    ∀ {entry : Entry}, entry ∈ entries → ∀ {part : Outcomes}, entry.parts part →
      ∀ {arguments : List Value} {memory finalMemory : Memory.State} {result : Value},
        entry.rule ghost arguments memory result finalMemory →
          part ghost arguments memory result finalMemory →
            ∃ value later, entry.rule ghost arguments memory value later ∧
              part ghost arguments memory value later ∧
                runtime.externalCall entry.external arguments memory runtime.emptyTrace value later

/--
`runtime` meets the contracts of the registry (`lean_unbox` and the slow paths of the comparisons) at
`ghost`: the contracts the comparison and `ofNat` routes call.
-/
abbrev Includes (runtime : Runtime.Interface) (ghost : MpzGhost) : Prop :=
  IncludesOf registry runtime ghost

section Premise

variable {entries smaller : List Entry} {runtime : Runtime.Interface} {ghost : MpzGhost}
  {entry : Entry} {arguments : List Value} {memory finalMemory : Memory.State} {result : Value}

/-- A runtime that has every call of the rules meets the contracts. -/
theorem IncludesOf.of_calls
    (calls : ∀ {entry : Entry}, entry ∈ entries →
      ∀ {arguments : List Value} {memory finalMemory : Memory.State} {result : Value},
        entry.rule ghost arguments memory result finalMemory →
          runtime.externalCall entry.external arguments memory runtime.emptyTrace result
            finalMemory) : IncludesOf entries runtime ghost :=
  ⟨fun member _ _ _ _ _ _ rule inside => ⟨_, _, rule, inside, calls member rule⟩⟩

/-- **The premise gives the calls of an exact contract**: every call that its rule admits is an
external call of the runtime. -/
theorem IncludesOf.exact (includes : IncludesOf entries runtime ghost) [exact : entry.Exact]
    (member : entry ∈ entries) (rule : entry.rule ghost arguments memory result finalMemory) :
    runtime.externalCall entry.external arguments memory runtime.emptyTrace result finalMemory := by
  obtain ⟨_, is, inside, only⟩ := exact.only rule
  obtain ⟨value, later, other, found, call⟩ := includes.call member is rule inside
  obtain ⟨rfl, rfl⟩ := only other found
  exact call

/-- **The outcome that the runtime has**, where the rule of a contract with the default parts admits a
call. -/
theorem IncludesOf.outcome (includes : IncludesOf entries runtime ghost) (member : entry ∈ entries)
    (rule : entry.rule ghost arguments memory result finalMemory)
    (whole : entry.parts .all := by exact rfl) :
    ∃ value later, entry.rule ghost arguments memory value later ∧
      runtime.externalCall entry.external arguments memory runtime.emptyTrace value later :=
  let ⟨value, later, other, _, call⟩ := includes.call member whole rule trivial
  ⟨value, later, other, call⟩

/-- A runtime that meets the contracts of `entries` meets those of every list whose entries are entries
of `entries`. -/
theorem IncludesOf.mono (includes : IncludesOf entries runtime ghost)
    (sub : ∀ ⦃entry : Entry⦄, entry ∈ smaller → entry ∈ entries) :
    IncludesOf smaller runtime ghost :=
  ⟨fun member => includes.call (sub member)⟩

/-- Adding further rules to a runtime keeps the contracts. -/
theorem IncludesOf.lift (includes : IncludesOf entries runtime ghost)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop) :
    IncludesOf entries (externalUnion runtime added) ghost :=
  ⟨fun member _ is _ _ _ _ rule inside =>
    let ⟨value, later, other, found, call⟩ := includes.call member is rule inside
    ⟨value, later, other, found, .inl call⟩⟩

/-- Every runtime extended by the calls of the contracts `entries` at `ghost` (`ContractLayer.Call`)
meets them, for every list of entries and every base runtime. -/
theorem includesOf_union (entries : List Entry) (base : Runtime.Interface) (ghost : MpzGhost) :
    IncludesOf entries (externalUnion base (Call entries ghost base)) ghost :=
  .of_calls fun member _ _ _ _ rule => .inr (.entry member rfl rfl rule)

/-- The extended interface includes the contracts of the layer. -/
theorem includesOf_extend (base : Runtime.Interface) (ghost : MpzGhost) :
    IncludesOf layerRegistry (extend base ghost) ghost :=
  includesOf_union _ _ _

/-- The extended interface includes the contracts of the registry. -/
theorem includes_extend (base : Runtime.Interface) (ghost : MpzGhost) :
    Includes (extend base ghost) ghost :=
  (includesOf_extend base ghost).mono mem_layerRegistry_of_mem_registry

end Premise

end ContractLayer

/-! ## The link to the source comparisons -/

namespace Contract.NatComparison

/-- A source comparison step: two arguments representing integers of the domain, the state
kept, the `Bool` of the comparison. -/
theorem prim_inv {c : NatComparison} {va vb result : SourceValue}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim c.source [va, vb] state finalState result) :
    ∃ a b, c.domain.Rep state a va ∧ c.domain.Rep state b vb ∧
      finalState = state ∧ result = Source.Model.boolVal (c.test a b) := by
  generalize named : c.source = name at step
  cases step with
  | natDecEq ha hb | natDecLt ha hb | natDecLe ha hb =>
      cases c <;> first
        | exact absurd named (by decide)
        | exact ⟨_, _, ⟨_, rfl, ha⟩, ⟨_, rfl, hb⟩, rfl, by simp [test, Int.ofNat_inj]⟩
  | intDecEq ha hb | intDecLt ha hb | intDecLe ha hb =>
      cases c <;> first
        | exact absurd named (by decide)
        | exact ⟨_, _, ha, hb, rfl, rfl⟩
  | natAdd _ _ _ | natSub _ _ _ | natMul _ _ _ | objTagNat _ =>
      cases c <;> exact absurd named (by decide)
  | intArith =>
      cases c <;> exact absurd named (Source.Model.IntOp.name_ne (by decide +kernel))
  | row call =>
      subst named
      cases c <;> exact absurd (Source.Model.rowCall?_mem call) (by decide +kernel)
  | cAlias canonical ne _ =>
      subst named canonical
      cases c <;> exact absurd (by decide +kernel) ne
  | natDiv _ _ _ | natLand _ _ _ | natLor _ _ _ | natXor _ _ _ | natShiftRight _ _ _ _ =>
      cases c <;> exact absurd named (by decide)
  | natMod _ _ _ =>
      cases c <;> exact absurd named (by decide)

/-- The fast path decides the comparison: on two words that the domain reads as `a` and `b`,
the word comparison is the comparison of the integers. -/
theorem wordTest_of_read (c : NatComparison) {ghost : MpzGhost} {memory : Memory.State}
    {wx wy : UInt64} {a b : Int} (readX : c.domain.read ghost memory (.long wx) = some a)
    (readY : c.domain.read ghost memory (.long wy) = some b) :
    c.wordTest wx wy = c.test a b := by
  have odd : ∀ {w : UInt64}, w % 2 = 1 → w.toNat % 2 = 1 := fun odd => by
    simpa [UInt64.toNat_mod] using congrArg UInt64.toNat odd
  have word_eq : ∀ {x y : UInt64}, x % 2 = 1 → y % 2 = 1 → x.toNat / 2 = y.toNat / 2 → x = y :=
    fun oddX oddY half => UInt64.toNat_inj.mp (by have := odd oddX; have := odd oddY; omega)
  have payload : ∀ {w : UInt64}, w.toNat / 2 < 2 ^ 32 →
      ((w >>> 1).toBitVec.truncate 32).toNat = w.toNat / 2 := fun bound => by
    simp [BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    omega
  cases c <;>
    simp only [domain, NumberDomain.read, MpzGhost.natOf, MpzGhost.intOf] at readX readY <;>
    split at readX <;> split at readY <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at readX readY <;>
    rename_i oddX oddY <;> subst readX readY <;> simp only [wordTest, test]
  · exact decide_eq_decide.mpr ⟨fun same => by rw [same], fun same => word_eq oddX oddY (by omega)⟩
  · have := odd oddX
    have := odd oddY
    simp only [UInt64.lt_iff_toNat_lt]
    exact decide_eq_decide.mpr (by omega)
  · have := odd oddX
    have := odd oddY
    simp only [UInt64.le_iff_toNat_le]
    exact decide_eq_decide.mpr (by omega)
  · refine decide_eq_decide.mpr ⟨fun same => by rw [same], fun same => word_eq oddX.1 oddY.1 ?_⟩
    have := congrArg Source.Model.intPayload same
    rwa [(Source.Model.intPayload_intOfPayload oddX.2).2,
      (Source.Model.intPayload_intOfPayload oddY.2).2] at this
  · simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, payload oddX.2, payload oddY.2,
      Source.Model.intOfPayload]
    exact decide_eq_decide.mpr (by split <;> split <;> split <;> split <;> omega)
  · simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond, payload oddX.2, payload oddY.2,
      Source.Model.intOfPayload]
    exact decide_eq_decide.mpr (by split <;> split <;> split <;> split <;> omega)

/--
The meaning of the inline `lean_nat_dec_eq`, `lean_nat_dec_lt`, `lean_nat_dec_le` and
`lean_int_dec_eq` (lean.h:1807-1851, :2175-2181, :2222) on the arguments `x`, `y` at `runtime`
from `memory`: on two tagged words the C `bool` of the word comparison (the `then` branch),
otherwise a call of the slow path `c.symbol` with the empty trace and the memory unchanged (the
`else` branch). It is stated at every `c`, so at `.intLt` and `.intLe` it is the meaning of
`lean_int_dec_lt` and `lean_int_dec_le`, whose word comparison is the signed comparison of
`wordTest`.
-/
def Inline (runtime : Runtime.Interface) (c : NatComparison) (x y : Value)
    (memory : Memory.State) (result : Value) : Prop :=
  (∃ wx wy, x = .long wx ∧ y = .long wy ∧ wx % 2 = 1 ∧ wy % 2 = 1 ∧
      result = .int (if c.wordTest wx wy then 1 else 0)) ∨
    (¬ (IsTaggedWord x ∧ IsTaggedWord y) ∧
      runtime.externalCall c.entry.external [x, y] memory runtime.emptyTrace result memory)

/-- The C `bool` of a test represents the source `Bool` of the same test. -/
theorem boolResult_related (allocation : BlockAllocation) (test : Bool) :
    allocation.ValueRelation (Source.Model.boolVal test) (.int (if test then 1 else 0)) := by
  cases test
  · exact ⟨.uint8 0, trivial⟩
  · exact ⟨.uint8 1, trivial⟩

/--
**The contract link of the comparisons.** Let `runtime` be any runtime that includes the
contracts of the registry at `ghost` (`ContractLayer.Includes`), and let `ghost` tie the source
MPZ objects of `state` in `memory` through `allocation`. A source step of `Nat.decEq`,
`Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt` or `Int.decLe` (`c.source`) on two arguments
related to `x` and `y` keeps the state, and the inline `lean.h` function on `x`, `y` at
`runtime` returns a result that represents the source result: by the word comparison when both
are tagged, by a call of the contract `c.symbol` otherwise.
-/
theorem inline_of_prim {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.Includes runtime ghost) (c : NatComparison)
    {allocation : BlockAllocation} {state finalState : CertiLean.Runtime.State}
    {memory : Memory.State} {va vb result : SourceValue} {x y : Value}
    (ties : ghost.Ties allocation state.heap memory)
    (step : Source.Model.Prim c.source [va, vb] state finalState result)
    (relatedX : allocation.ValueRelation va x) (relatedY : allocation.ValueRelation vb y) :
    finalState = state ∧
      ∃ target, c.Inline runtime x y memory target ∧ allocation.ValueRelation result target := by
  obtain ⟨a, b, ha, hb, rfl, rfl⟩ := prim_inv step
  have readX := c.domain.read_of_rep ties ha relatedX
  have readY := c.domain.read_of_rep ties hb relatedY
  refine ⟨rfl, .int (if c.test a b then 1 else 0), ?_, boolResult_related allocation _⟩
  by_cases fast : IsTaggedWord x ∧ IsTaggedWord y
  · obtain ⟨wx, rfl, oddX⟩ := fast.1.exists_long
    obtain ⟨wy, rfl, oddY⟩ := fast.2.exists_long
    exact Or.inl ⟨wx, wy, rfl, rfl, oddX, oddY, by rw [wordTest_of_read c readX readY]⟩
  · exact Or.inr ⟨fast, includes.exact c.entry_mem_registry
      ⟨x, y, a, b, rfl, fast, readX, readY, rfl, rfl⟩⟩

end Contract.NatComparison

end CertiLean.CompCert.V318.Concrete.Runtime
