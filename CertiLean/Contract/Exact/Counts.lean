/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Written
public import CertiLean.Contract.RunsBeside
public import CertiLean.Simulation.Concrete.Layers.RefCountFunctional

/-!
# Rules with one outcome: counts and indices

A C function has one result for each argument list and memory. `Det rule` says the same of the rule of a contract. The
modules of this directory prove it for the contracts of the runtime, and give the instance `Contract.Entry.Exact` of
each. Then a runtime that meets such a contract has every call of its rule (`ContractLayer.IncludesOf.exact`).

* `IncrementWord.functional`, `DecrementWord.functional`, `KeptDrop.functional`: a change of a count leaves one memory.
* `countAt_one`: an object whose count word is one has one reference.
* `injective_taggedWord`, `injective_ofNat`: the two words of an index tell the index, below the bound of the small
  numbers. `index_lt`: the index of an element of an array is below it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields taggedWord_injective)

/-- A rule without a ghost has one outcome: the arguments and the memory fix the value and the memory after the
call. -/
def Det (rule : List Value → Memory.State → Value → Memory.State → Prop) : Prop :=
  ∀ ⦃args : List Value⦄ ⦃m : Memory.State⦄ ⦃v v' : Value⦄ ⦃out out' : Memory.State⦄,
    rule args m v out → rule args m v' out' → v = v' ∧ out = out'

variable {args : List Value} {m out out' : Memory.State} {v v' : Value} {block : Block}

/-! ## Counts -/

theorem IncrementWord.functional {word : Value} (first : IncrementWord m word out)
    (second : IncrementWord m word out') : out = out' := by
  rcases first with ⟨w, rfl, -, rfl⟩ | ⟨b, rfl, step⟩
  · rcases second with ⟨_, -, -, rfl⟩ | ⟨_, same, -⟩
    · rfl
    · cases same
  · rcases second with ⟨_, same, -, -⟩ | ⟨_, same, step'⟩
    · cases same
    · cases same
      exact RefCountRuntimeLayer.IncrementMemory.functional step step'

theorem DecrementWord.functional {word : Value} (first : DecrementWord m word out)
    (second : DecrementWord m word out') : out = out' := by
  rcases first with ⟨w, rfl, -, rfl⟩ | ⟨b, rfl, step⟩
  · rcases second with ⟨_, -, -, rfl⟩ | ⟨_, same, -⟩
    · rfl
    · cases same
  · rcases second with ⟨_, same, -, -⟩ | ⟨_, same, step'⟩
    · cases same
    · cases same
      exact DecRefRuntimeLayer.Release.functional step step'

theorem KeptDrop.functional (first : KeptDrop m block out) (second : KeptDrop m block out') : out = out' :=
  DecRefRuntimeLayer.Release.functional first.release second.release

theorem countAt_one (one : m.load .int32 block 0 = some (.int Word32.one)) :
    DecRef.CountAt m block Offset.zero 1 := by
  have zero : Int.ofNat Offset.zero.toNat = 0 := by decide
  unfold DecRef.CountAt
  rw [zero]
  exact one.trans (congrArg (fun word => some (Value.int word)) (by decide))

/-! ## Indices -/

/-- The index of an element is below the bound of the scalar naturals. -/
theorem index_lt {size capacity index : Nat} (fields : ArrayFields m block size capacity) (below : index < size) :
    index < Source.Model.bound := by
  obtain ⟨-, -, -, le, fits⟩ := fields
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  have words : UInt64.size = 2 ^ 64 := rfl
  unfold arrayDataOffset at fits
  omega

/-- The words of two small indices differ when the indices do. -/
def Injective (word : Nat → UInt64) : Prop :=
  ∀ ⦃i j : Nat⦄, i < Source.Model.bound → j < Source.Model.bound → word i = word j → i = j

theorem injective_taggedWord : Injective taggedWord :=
  fun _ _ below below' same => taggedWord_injective below below' same

theorem injective_ofNat : Injective UInt64.ofNat := by
  intro i j below below' same
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  have size : UInt64.size = 2 ^ 64 := rfl
  have words := congrArg UInt64.toNat same
  rwa [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at words

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
