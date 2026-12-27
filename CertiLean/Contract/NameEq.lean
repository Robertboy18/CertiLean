/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.String.DecEq

/-!
# The contract of `lean_name_eq`

`Lean.Name.beq` is the extern `lean_name_eq` of the Lean runtime (`runtime/object.cpp`): it compares
two names by pointer, then by their cached hash words, then link by link, and borrows both. Neither
runtime header of a certify program defines it, so the C call is an `EF_external` call, and this
module states what the call does as a contract, in the style of `Contract.Entry`.

A name is `lean_box(0)` when it is anonymous, and otherwise a constructor object of 32 bytes: the
prefix at offset 8, the component (a string object, or a natural number) at 16 and the hash of the
name, which `Lean.Name` keeps as a computed field, at 24. On two different pointers the C function
answers 0 as soon as the two hash words differ, and it reads no other hash word. So it decides
equality of the names when both words come from one function of the name, whichever it is. The domain
of the contract is such names. `Lean.Name.hash` is opaque in Lean, and the names that compiled code
builds have the words of the function that this code computes (`ToClight.nameHash`).

* `NameHolds hashOf ghost memory name value`: `value` is the object of `name` in `memory`, with the
  hash word `hashOf` of `name` and of each of its prefixes;
* `NameEq`: on two such objects with one function `hashOf`, `lean_name_eq` returns the C `uint8_t` of
  the equality of their names and leaves the memory unchanged (`NameEq.of_holds`);
* `nameEqEntry`: the entry `uint8_t lean_name_eq(lean_object *, lean_object *)` with that rule;
* `nameEqModel`, `nameEq_model`: an implementation that meets the rule. It compares hash words,
  constructors, components and prefixes. The C function also answers 1 for two equal pointers, before
  it reads them, which is the same answer: an object is the object of one name (`NameHolds.unique`).
  The attribute `contract_row` records the entry as the row of `Lean.Name.beq`.

That the machine code of the runtime meets this contract is an assumption, as for every entry.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)

/-- The object of a name in memory. The anonymous name is `lean_box(0)`. The name `.str p s` is a
constructor object of tag 1 and `.num p n` one of tag 2, each with two object fields and 32 bytes:
the object of `p` at offset 8, the string object `s` (`stringObjectRep`) or the natural number `n`
(`MpzGhost.natOf`) at offset 16, and the word `hashOf` of the name at offset 24. -/
def NameHolds (hashOf : Lean.Name → UInt64) (ghost : MpzGhost) (memory : Memory.State) :
    Lean.Name → Value → Prop
  | .anonymous, value => value = .long 1
  | .str p s, value => ∃ block pre component, value = .pointer block Offset.zero ∧
      memory.load .int32 block 4 = some (.int (packedConstructorHeader 1 2 32)) ∧
      memory.load .int64 block 8 = some pre ∧ NameHolds hashOf ghost memory p pre ∧
      memory.load .int64 block 16 = some component ∧ stringObjectRep.holds memory s component ∧
      memory.load .int64 block 24 = some (.long (hashOf (.str p s)))
  | .num p n, value => ∃ block pre component, value = .pointer block Offset.zero ∧
      memory.load .int32 block 4 = some (.int (packedConstructorHeader 2 2 32)) ∧
      memory.load .int64 block 8 = some pre ∧ NameHolds hashOf ghost memory p pre ∧
      memory.load .int64 block 16 = some component ∧ ghost.natOf memory component = some n ∧
      memory.load .int64 block 24 = some (.long (hashOf (.num p n)))

/-- The headers of the two constructors of a name differ. -/
theorem nameHeaders_ne : packedConstructorHeader 1 2 32 ≠ packedConstructorHeader 2 2 32 := by
  decide

/-- A value is the object of at most one name, also under two functions for the hash words. -/
theorem NameHolds.unique {hashOf hashOf' : Lean.Name → UInt64} {ghost : MpzGhost}
    {memory : Memory.State} {name name' : Lean.Name} {value : Value}
    (holds : NameHolds hashOf ghost memory name value)
    (holds' : NameHolds hashOf' ghost memory name' value) : name = name' := by
  induction name generalizing name' value with
  | anonymous =>
    cases name' with
    | anonymous => rfl
    | str | num =>
      obtain ⟨_, _, _, same, -⟩ := holds'
      exact nomatch holds.symm.trans same
  | str p s ih =>
    obtain ⟨block, pre, component, rfl, header, first, rest, second, text, -⟩ := holds
    cases name' with
    | anonymous => exact nomatch holds'
    | str p' s' =>
      obtain ⟨_, _, _, same, -, first', rest', second', text', -⟩ := holds'
      cases same
      cases first.symm.trans first'
      cases second.symm.trans second'
      rw [ih rest rest', stringObjectRep.functional memory _ _ _ text text']
    | num p' n' =>
      obtain ⟨_, _, _, same, header', -⟩ := holds'
      cases same
      exact absurd (Value.int.inj (Option.some.inj (header.symm.trans header'))) nameHeaders_ne
  | num p n ih =>
    obtain ⟨block, pre, component, rfl, header, first, rest, second, number, -⟩ := holds
    cases name' with
    | anonymous => exact nomatch holds'
    | str p' s' =>
      obtain ⟨_, _, _, same, header', -⟩ := holds'
      cases same
      exact absurd (Value.int.inj (Option.some.inj (header'.symm.trans header))) nameHeaders_ne
    | num p' n' =>
      obtain ⟨_, _, _, same, -, first', rest', second', number', -⟩ := holds'
      cases same
      cases first.symm.trans first'
      cases second.symm.trans second'
      cases number.symm.trans number'
      rw [ih rest rest']

/--
The calls of `uint8_t lean_name_eq(b_lean_obj_arg n1, b_lean_obj_arg n2)` that the contract admits:
two arguments that are the objects of `name` and `name'` with the hash words of one function `hashOf`
(`NameHolds`). The result is the C `uint8_t` 1 when the two names are equal and 0 otherwise, and the
memory is unchanged.
-/
def NameEq (ghost : MpzGhost) (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ (hashOf : Lean.Name → UInt64) (x y : Value) (name name' : Lean.Name), arguments = [x, y] ∧
    NameHolds hashOf ghost memory name x ∧ NameHolds hashOf ghost memory name' y ∧
    result = .int (if name = name' then 1 else 0) ∧ finalMemory = memory

/-- The call that the contract admits on the objects of two names. At `hashOf := Lean.Name.hash` these
are the calls of the contract for names with the hash words of `Lean.Name.hash`. -/
theorem NameEq.of_holds {hashOf : Lean.Name → UInt64} {ghost : MpzGhost} {memory : Memory.State}
    {x y : Value} {name name' : Lean.Name} (holds : NameHolds hashOf ghost memory name x)
    (holds' : NameHolds hashOf ghost memory name' y) :
    NameEq ghost [x, y] memory (.int (if name = name' then 1 else 0)) memory :=
  ⟨hashOf, x, y, name, name', rfl, holds, holds', rfl, rfl⟩

/-- The registry entry of `uint8_t lean_name_eq(lean_object *, lean_object *)`, with the rule
`NameEq`. -/
def nameEqEntry : Entry where
  spec :=
    ⟨"lean_name_eq",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      ScalarClight.uint8Type⟩
  rule := NameEq

/-- A model implementation of `lean_name_eq` on names of fewer than `fuel` links. Two scalars are
equal and a scalar is not an object. Two objects differ when their hash words or their headers do;
otherwise their components are compared, as strings (`stringDecEqModel`) or as natural numbers, and
then their prefixes. -/
def nameEqModel (ghost : MpzGhost) (memory : Memory.State) : Nat → Value → Value → Option Bool
  | 0, _, _ => none
  | _ + 1, .long _, .long _ => some true
  | fuel + 1, .pointer block _, .pointer block' _ => do
      if (← memory.load .int64 block 24) ≠ (← memory.load .int64 block' 24) then return false
      let header ← memory.load .int32 block 4
      if header ≠ (← memory.load .int32 block' 4) then return false
      let component ← memory.load .int64 block 16
      let component' ← memory.load .int64 block' 16
      let same ← if header = .int (packedConstructorHeader 1 2 32) then
          (stringDecEqModel memory [component, component']).map (· == .int 1)
        else (ghost.natOf memory component).bind fun n =>
          (ghost.natOf memory component').map (n == ·)
      if same then
        nameEqModel ghost memory fuel (← memory.load .int64 block 8) (← memory.load .int64 block' 8)
      else return false
  | _ + 1, _, _ => some false

/-- On the string objects of two components, the comparison of the model decides their equality. -/
private theorem component_model {memory : Memory.State} {x y : Value} {text text' : String}
    (holds : stringObjectRep.holds memory text x) (holds' : stringObjectRep.holds memory text' y) :
    (stringDecEqModel memory [x, y]).map (· == .int 1) = some (decide (text = text')) := by
  obtain ⟨result, model, _, _, _, _, same, read, read', rfl, -⟩ := stringDecEq_model holds holds'
  cases same
  rw [model, stringObjectRep.functional memory _ _ _ holds read,
    stringObjectRep.functional memory _ _ _ holds' read']
  split <;> simp_all

/-- On the objects of two names, `nameEqModel` decides their equality at some bound on the
links. -/
theorem nameEqModel_eq {hashOf : Lean.Name → UInt64} {ghost : MpzGhost} {memory : Memory.State}
    {name name' : Lean.Name} {x y : Value} (holds : NameHolds hashOf ghost memory name x)
    (holds' : NameHolds hashOf ghost memory name' y) :
    ∃ fuel, nameEqModel ghost memory fuel x y = some (decide (name = name')) := by
  induction name generalizing name' x y with
  | anonymous =>
    cases holds
    cases name' with
    | anonymous => cases holds'; exact ⟨1, by simp [nameEqModel]⟩
    | str | num => obtain ⟨_, _, _, rfl, -⟩ := holds'; exact ⟨1, by simp [nameEqModel]⟩
  | str p s ih =>
    obtain ⟨block, pre, component, rfl, header, first, rest, second, text, hash⟩ := holds
    cases name' with
    | anonymous => cases holds'; exact ⟨1, by simp [nameEqModel]⟩
    | str p' s' =>
      obtain ⟨block', pre', component', rfl, header', first', rest', second', text', hash'⟩ :=
        holds'
      obtain ⟨fuel, prefixes⟩ := ih rest rest'
      refine ⟨fuel + 1, ?_⟩
      by_cases words : hashOf (.str p s) = hashOf (.str p' s')
      · simp only [nameEqModel, header, header', first, first', second, second', hash, hash', words]
        by_cases texts : s = s' <;> simp only [ite_true, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, ne_eq, not_true_eq_false, ite_false, component_model text text',
          prefixes, texts, decide_true, decide_false, Lean.Name.str.injEq, and_true, and_false,
          Bool.false_eq_true]
      · have different : Lean.Name.str p s ≠ Lean.Name.str p' s' := fun same => words (same ▸ rfl)
        simp [nameEqModel, hash, hash', words, different]
    | num p' n' =>
      obtain ⟨block', pre', component', rfl, header', -, -, -, -, hash'⟩ := holds'
      refine ⟨1, ?_⟩
      by_cases words : hashOf (.str p s) = hashOf (.num p' n')
      · simp [nameEqModel, header, header', hash, hash', words, nameHeaders_ne]
      · simp [nameEqModel, hash, hash', words]
  | num p n ih =>
    obtain ⟨block, pre, component, rfl, header, first, rest, second, number, hash⟩ := holds
    cases name' with
    | anonymous => cases holds'; exact ⟨1, by simp [nameEqModel]⟩
    | str p' s' =>
      obtain ⟨block', pre', component', rfl, header', -, -, -, -, hash'⟩ := holds'
      refine ⟨1, ?_⟩
      by_cases words : hashOf (.num p n) = hashOf (.str p' s')
      · simp [nameEqModel, header, header', hash, hash', words, nameHeaders_ne.symm]
      · simp [nameEqModel, hash, hash', words]
    | num p' n' =>
      obtain ⟨block', pre', component', rfl, header', first', rest', second', number', hash'⟩ :=
        holds'
      obtain ⟨fuel, prefixes⟩ := ih rest rest'
      refine ⟨fuel + 1, ?_⟩
      by_cases words : hashOf (.num p n) = hashOf (.num p' n')
      · simp only [nameEqModel, header, header', first, first', second, second', hash, hash', words]
        by_cases numbers : n = n' <;>
          simp [number, number', prefixes, numbers, nameHeaders_ne.symm]
      · have different : Lean.Name.num p n ≠ Lean.Name.num p' n' := fun same => words (same ▸ rfl)
        simp [nameEqModel, hash, hash', words, different]

/-- **The model implementation meets `NameEq`.** On the objects of every two names, `nameEqModel`
returns the answer of the rule, with the memory unchanged. So the rule has a call wherever its
premise holds. The two objects are assumed (`holds`, `holds'`): the theorem does not say that a
memory has them. The word `lean_box(0)` is the anonymous name in every memory, and the test
`CertiLeanTest.Certify.NameObjects` has a memory with two objects of one other name. -/
theorem nameEq_model {hashOf : Lean.Name → UInt64} {ghost : MpzGhost} {memory : Memory.State}
    {x y : Value} {name name' : Lean.Name} (holds : NameHolds hashOf ghost memory name x)
    (holds' : NameHolds hashOf ghost memory name' y) :
    ∃ fuel answer, nameEqModel ghost memory fuel x y = some answer ∧
      NameEq ghost [x, y] memory (.int (if answer then 1 else 0)) memory :=
  let ⟨fuel, model⟩ := nameEqModel_eq holds holds'
  ⟨fuel, _, model, hashOf, x, y, name, name', rfl, holds, holds', by simp, rfl⟩

/-! The contract row of `lean_name_eq`: the entry `nameEqEntry`, met by `nameEqModel`
(`nameEq_model`), for `Lean.Name.beq`. -/
attribute [contract_row "lean_name_eq" nameEq_model Lean.Name.beq] nameEqEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
