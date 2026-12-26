/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Calls.Name
import CertiLean.Tactic.Certify.Route.Ready

/-!
# Two objects of one name in a memory

The contract of `lean_name_eq` and the source step of `Lean.Name.beq` speak of two values that are
names under one function `hashOf` for the hash words (`Contract.NameHolds`, `NameAt`). These are closed
instances for every such function, so neither is empty outside `Lean.Name.anonymous`:

* `exists_objects`: the tie of a counted body (`RouteTie`) holds with every switch on at a heap with
  two objects of one name at different addresses. The name has a part with a string and a part with a
  big number, and the two objects share no string, no number and no prefix.
* `exists_calls`: the words of the two objects are different pointers that hold the name in memory.
  The step and the contract answer 1 on them, and 0 on one of them and the object of its prefix.
-/

namespace CertiLeanTest.Certify.NameObjects

open Lean (Name)
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcherIds)
open CertiLean.Source.Model (NameAt NameOp intObject)

/-- A name whose only part is a string. -/
def package : Name := .str .anonymous "Lean"

/-- The name `package` with one more part, a number above the boxed ones. -/
def full : Name := .num package (2 ^ 64)

/-- The scalar bytes of an object with one field of 8 bytes. -/
theorem exists_bytes (hash : UInt64) :
    ∃ bytes, (CertiLean.Runtime.Scalar.uint64 hash).storedBytes? .little = some bytes ∧
      bytes.length = 8 :=
  ⟨_, rfl, rfl⟩

/-- From every memory with the full tie, a later one has one more object with the layout of one part
of a name: two object fields and 8 scalar bytes. -/
theorem exists_part {code : Name → Value} {ghost : MpzGhost} (framed : ghost.Framed)
    {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (ready : TieReady dispatcherIds
      (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
      state memory)
    (tag : Nat) (small : tag ≤ 2) (pre component : ImageValue)
    (fields : pre.WellFormed state.next ∧ component.WellFormed state.next) {bytes : List UInt8}
    (length : bytes.length = 8) :
    ∃ (later : BlockAllocation) (laterMemory : Memory.State),
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry) later
        (state.allocate (ConstructorImage.sourceObject ⟨tag, [pre, component], [], bytes⟩
          [pre.source, component.source])).1 laterMemory := by
  obtain ⟨later, laterMemory, -, -, laterReady⟩ :=
    ready.exists_constructor (RouteTie.keepsAllocation framed.headed)
      ⟨tag, [pre, component], [], bytes⟩
      ⟨Nat.le_trans small (by decide), show 2 < _ by decide,
        List.forall_mem_cons.mpr ⟨fields.1, List.forall_mem_singleton.mpr fields.2⟩,
        show 8 * 0 + bytes.length < _ by rw [length]; decide⟩
      fun _ _ _ => .constructor
  exact ⟨later, laterMemory, laterReady⟩

variable {hashOf : Name → UInt64} {state : CertiLean.Runtime.State} {bytes : List UInt8}

/-- The object of `package` at the address `a`, with its string at `b`. -/
theorem package_at {a b : CertiLean.Runtime.Address}
    (string : state.heap b = some (.initialString "Lean"))
    (found : state.heap a = some (ConstructorImage.sourceObject ⟨1, [.tagged 0, .ref b], [], bytes⟩
      [.tagged 0, .heap b]))
    (stored : (CertiLean.Runtime.Scalar.uint64 (hashOf package)).storedBytes? .little =
      some bytes) : NameAt hashOf state package (.heap a) :=
  ⟨.tagged 0, .heap b, ⟨a, _, bytes, rfl, found, rfl, rfl, stored⟩, rfl,
    ⟨b, _, _, _, _, rfl, string, rfl⟩⟩

/-- The object of `full` at the address `a`, with its prefix at `b` and its number at `c`. -/
theorem full_at {a b c : CertiLean.Runtime.Address} (first : NameAt hashOf state package (.heap b))
    (number : state.heap c = some (intObject (2 ^ 64)))
    (found : state.heap a = some (ConstructorImage.sourceObject ⟨2, [.ref b, .ref c], [], bytes⟩
      [.heap b, .heap c]))
    (stored : (CertiLean.Runtime.Scalar.uint64 (hashOf full)).storedBytes? .little = some bytes) :
    NameAt hashOf state full (.heap a) :=
  ⟨.heap b, .heap c, ⟨a, _, bytes, rfl, found, rfl, rfl, stored⟩, first,
    .inr ⟨by decide, c, _, rfl, number, rfl⟩⟩

/-- **Two objects of one name at a memory with the full tie**, for every function `hashOf` for the hash
words: a world, a state and a memory with the state relation, the counts and the tie with every switch
on, whose heap has the name `full` at the addresses 6 and 7 and its prefix `package` at 2. The first
copy of the name has the string 0, the prefix 2 and the number 4, the second one 1, 3 and 5. -/
theorem exists_objects (hashOf : Name → UInt64) :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        state memory ∧
      NameAt hashOf state full (.heap 6) ∧ NameAt hashOf state full (.heap 7) ∧
      NameAt hashOf state package (.heap 2) := by
  obtain ⟨start, literal, -⟩ :=
    CertiLean.Source.Claim.exists_literalStringArgumentMemory Memory.empty "Lean"
  have framed := MpzGhost.withMalloc_framed (BlockAllocation.entry start.nextBlock)
    CertiLean.Runtime.Heap.empty
  obtain ⟨bytes, stored, length⟩ := exists_bytes (hashOf package)
  obtain ⟨bytes', stored', length'⟩ := exists_bytes (hashOf full)
  have zero : 0 < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 := by decide
  -- the two strings
  obtain ⟨_, _, -, kept, first⟩ := RouteTie.exists_string (projectionIds := dispatcherIds)
    framed.headed
    (RouteTie.ready_empty (digits := .witness) (need := (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds))
      (code := fun _ => .pointer .one Offset.zero) (strings := True) start) literal (by decide)
  obtain ⟨block, same, valid, read⟩ := literal
  obtain ⟨_, _, -, -, second⟩ := RouteTie.exists_string (text := "Lean") framed.headed first
    ⟨block, same, kept.validBlock valid, read.ofPreservesExistingBlocks valid kept⟩ (by decide)
  -- the two objects of the prefix
  obtain ⟨_, _, third⟩ := exists_part framed second 1 (by decide) (.tagged 0) (.ref 0)
    ⟨zero, show 0 < 2 by decide⟩ length
  obtain ⟨_, _, fourth⟩ := exists_part framed third 1 (by decide) (.tagged 0) (.ref 1)
    ⟨zero, show 1 < 3 by decide⟩ length
  -- the two numbers
  obtain ⟨_, _, -, -, fifth⟩ := RouteTie.exists_bigNumber framed fourth (2 ^ 64)
  obtain ⟨_, _, -, -, sixth⟩ := RouteTie.exists_bigNumber framed fifth (2 ^ 64)
  -- the two objects of the name
  obtain ⟨_, _, seventh⟩ := exists_part framed sixth 2 (by decide) (.ref 2) (.ref 4)
    ⟨show 2 < 6 by decide, show 4 < 6 by decide⟩ length'
  obtain ⟨_, _, eighth⟩ := exists_part framed seventh 2 (by decide) (.ref 3) (.ref 5)
    ⟨show 3 < 7 by decide, show 5 < 7 by decide⟩ length'
  exact ⟨_, _, _, _, _, _, framed, inferInstance, eighth,
    full_at (package_at (b := 0) rfl rfl stored) (c := 4) rfl rfl stored',
    full_at (package_at (b := 1) rfl rfl stored) (c := 5) rfl rfl stored',
    package_at (b := 0) rfl rfl stored⟩

/-- **The comparison has calls with both answers on objects at different addresses**, at a memory with
the full tie and for every function `hashOf`, also one that gives all names one word. The values `v`
and `v'` are the two objects of the name `full`, whose words `x` and `y` are different pointers that
hold the name in memory, and `w` is the object of its prefix. The source step of `Lean.Name.beq` and
the contract of `lean_name_eq` answer 1 on the first two and 0 on `v` and `w`. -/
theorem exists_calls (hashOf : Name → UInt64) :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State)
      (v v' w : CertiLean.Runtime.Value) (x y z : Value),
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        state memory ∧
      allocation.ArgumentsRelation [v, v', w] [x, y, z] ∧ x ≠ y ∧
      Contract.NameHolds hashOf ghost.headed memory full x ∧
      Contract.NameHolds hashOf ghost.headed memory full y ∧
      NameOp.beq.Step [v, v'] state state (.scalar (.uint8 1)) ∧
      Contract.NameEq ghost.headed [x, y] memory (.int 1) memory ∧
      NameOp.beq.Step [v, w] state state (.scalar (.uint8 0)) ∧
      Contract.NameEq ghost.headed [x, z] memory (.int 0) memory := by
  obtain ⟨code, ghost, entry, allocation, state, memory, -, -, ready, one, two, first⟩ :=
    exists_objects hashOf
  have relation := ready.1
  have tied := ready.2.2
  have below : ∀ {name : Name} {address : CertiLean.Runtime.Address}, name ≠ .anonymous →
      NameAt hashOf state name (.heap address) → address < allocation.sourceNext := by
    intro name address named at_
    cases name with
    | anonymous => exact absurd rfl named
    | str | num =>
      obtain ⟨_, _, ⟨_, _, _, same, found, -⟩, -⟩ := at_
      cases same
      exact relation.heapAddressBelow found
  have related : ∀ {name : Name} {address : CertiLean.Runtime.Address}, name ≠ .anonymous →
      NameAt hashOf state name (.heap address) →
        allocation.ValueRelation (.heap address)
          (.pointer (allocation.embedding address) Offset.zero) :=
    fun named at_ => EmbeddedValueRelation.heap_iff.mpr ⟨below named at_, rfl⟩
  letI : ObjectReading := .constant
  have holds : ∀ {name : Name} {address : CertiLean.Runtime.Address}, name ≠ .anonymous →
      NameAt hashOf state name (.heap address) →
        Contract.NameHolds hashOf ghost.headed memory name
          (.pointer (allocation.embedding address) Offset.zero) :=
    fun named at_ => at_.holds relation (tied.scalarHeap rfl) ((tied.reads rfl).2 trivial).1
      tied.mpz.2 (related named at_)
  have long : full ≠ .anonymous := nofun
  have short : package ≠ .anonymous := nofun
  refine ⟨code, ghost, entry, allocation, state, memory, _, _, _, _, _, _, ready,
    .cons (related long one) (.cons (related long two) (.cons (related short first) .nil)),
    fun same => ?_, holds long one, holds long two, ⟨hashOf, _, _, _, _, rfl, one, two, rfl, rfl⟩,
    ?_, ⟨hashOf, _, _, _, _, rfl, one, first, rfl, rfl⟩, ?_⟩
  · injection same with blocks
    exact absurd (allocation.embedding.injective_below (below long one) (below long two) blocks)
      (by decide)
  · exact Contract.NameEq.of_holds (holds long one) (holds long two)
  · exact Contract.NameEq.of_holds (holds long one) (holds short first)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exists_objects exists_calls

end CertiLeanTest.Certify.NameObjects
