/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Runtime.Contract.TablesCellInitial

/-!
# The contract module route with once reads, from the initial memory with the cells stored

`ofBitVec`, the text of the corpus row `Float.Model.UnpackedFloat.Sign.ofBitVec`, compares its
`BitVec 1` argument with a closed term, `ofBitVec._closed_0`, an object read from its once cell.
`certilean` takes it on the contract module route with once reads: its claim
`ofBitVec.certified.refines` is `EndToEnd.ContractOnceModuleCallRefines` at the once cells
`ofBitVec.certified.cells` and every typed value of the cells, from every caller where the cells are
warm (`OnceStatics.Warm caller`).

`EndToEnd.ContractOnceModuleCallRefinesOver.cellInitialRuns` turns that claim into the run from the
initial memory of the program: the program has an initial memory and a world of it with no
statics; the stores of the value into the slot of the cell and of the state 1 into the cell make
the cell warm and keep every other block; from the memory after them every terminating source run
of the body from typed arguments gives a Clight run of the call
(`EndToEnd.ContractWarmCellInitialRunsOver` at the base runtime `fun _ => dispatcher program`).
The premises on the cells are decided by the kernel or follow from the stored value: here the
boxed scalar `0`, a tagged payload below the bound of a small `Nat`, of the object type of the cell.

The theorem holds for every module of the contract or Int arithmetic once route, at every base
runtime and every program; `ofBitVec` and the stored value are one example. Which value the
initializer of the cell stores is not part of this claim.
-/

namespace CertiLeanTest.Certify.ContractCellInitial

open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The sign of a float, with the text of `Float.Model.UnpackedFloat.Sign`. -/
inductive Sign where
  | positive
  | negative

/-- The sign of a bit, with the text of `Float.Model.UnpackedFloat.Sign.ofBitVec`. -/
def ofBitVec (b : BitVec 1) : Sign :=
  if b = 0#1 then .positive else .negative

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofBitVec

-- The claim of `ofBitVec`: the contract once route at its once cells, for every typed value.
example := (ofBitVec.certified.refines : ∀ value, (∀ entry ∈ ofBitVec.certified.cells,
    GeneratedValueType (value entry.1) entry.2.1) →
  ContractOnceModuleCallRefines ofBitVec.certified.program
    { cells := ofBitVec.certified.cells.map fun entry => (entry.1, entry.2.2), value := value }
    [ofBitVec.certified.input.declaration] ofBitVec.certified.function ofBitVec.certified.declaration
    ofBitVec.certified.code)

-- The run of `ofBitVec` from the initial memory with the boxed scalar `0` stored in its cell.
example : ContractWarmCellInitialRunsOver (fun _ => dispatcher ofBitVec.certified.input.program)
    ofBitVec.certified.input.program
    ofBitVec.certified.input.recording.internalized.declarations.toList [] [] ofBitVec.certified.cells
    (fun _ => .tagged 0) [ofBitVec.certified.input.declaration] ofBitVec.certified.function
    ofBitVec.certified.declaration ofBitVec.certified.code :=
  ContractOnceModuleCallRefinesOver.cellInitialRuns (cells := ofBitVec.certified.cells)
    (cellValue := fun _ => .tagged 0) (chunk := fun _ => OnceStatics.slotChunk (.tagged 0))
    (by exact fun _ _ => Nat.le_refl _) (by decide +kernel) (by decide)
    (Closing.cellTargets_of_words (cellValue := fun _ => .tagged 0) fun _ _ =>
      Or.inr ⟨0, rfl, by decide⟩)
    (by
      unfold ofBitVec.certified.cells
      simp only [List.mem_singleton, forall_eq]
      exact GeneratedValueType.tagged _ _ rfl)
    ofBitVec.certified.refines

end CertiLeanTest.Certify.ContractCellInitial
