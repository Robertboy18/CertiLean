/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.EndToEnd.Contract.TablesCellInitial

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
initializer of the cell stores is not part of that theorem.

`certilean` states the principal claim `f.certified.refines_initial_closed` of a module of
this route when the call route certifies the initializer of every cell it reads:
`EndToEnd.ContractOnceClosedCellRuns`, that run at the value that the call route certifies the
initializer of the cell to return, paired with that run of the initializer
(`Closing.CellsInitialized`: the program defines the initializer at the identifier of the cell,
and from every source state it returns the stored value, `OnceInitRefines`), with no premise. The
initializer of the cell of `ofBitVec` returns a `BitVec 1`, which the call route does not take
(its results are Bool, unsigned integers and enumerations), so `ofBitVec` keeps `refines` as its
principal claim. `zeroAndBump` compares its `Nat` argument with `0` (a big-number contract) and
its byte argument with the closed term `bump 0`, a byte read from its once cell: it gets
`zeroAndBump.certified.refines_initial_closed`.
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

/- The initializer of the cell of `ofBitVec` returns a `BitVec 1`: no claim from the initial
memory with the cell stored. -/
run_meta do
  let closed := `CertiLeanTest.Certify.ContractCellInitial.ofBitVec.certified.refines_initial_closed
  if (← Lean.getEnv).contains closed then
    throwError "a refines_initial_closed claim at the BitVec once cell of ofBitVec"

/-- One more than a byte. Not inlined. -/
@[noinline] def bump (x : UInt8) : UInt8 := x + 1

/-- Whether `n` is `0` and `y` is `bump 0`: the body compares `n` by the big-number contract and
reads the closed term `bump 0`, a byte, through its once cell. -/
def zeroAndBump (n : Nat) (y : UInt8) : Bool := n == 0 && y == bump 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zeroAndBump

-- The principal claim of `zeroAndBump`: the run from the initial memory with the value that the
-- initializer of its cell returns stored in the cell, paired with the run of the initializer.
example := (zeroAndBump.certified.refines_initial_closed :
  ContractOnceClosedCellRuns (fun _ => dispatcher zeroAndBump.certified.program)
    zeroAndBump.certified.program
    zeroAndBump.certified.input.recording.internalized.declarations.toList _ _ _
    [zeroAndBump.certified.input.declaration] zeroAndBump.certified.function
    zeroAndBump.certified.declaration zeroAndBump.certified.code)

end CertiLeanTest.Certify.ContractCellInitial
