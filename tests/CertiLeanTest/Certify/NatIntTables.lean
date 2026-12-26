/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CellStaticReached
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Modules with the Nat and the `Int` arithmetic of `lean.h` at both tables

`sbn`, `sbm` and `sbk` compare a `Nat.sub` or a `Nat.add` and return `Int` sums, differences and
products; `mixA` multiplies by the `Int` of a `Nat` sum and `mixB` negates at the parity of a `Nat`;
`cmpSub` compares a `Nat` product by `Nat.decEq` and subtracts in `Int`. Each body calls both the
Nat arithmetic of `lean.h` and its `Int` arithmetic. The contract module route takes each module
with checked drops and count steps at both tables (empty here), at the claim
`EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsNatIntArithTablesModuleCallRefines_linked`. These are
examples: the route takes every module with drops, count steps, the Nat arithmetic and the `Int`
arithmetic of `lean.h`, without the inline-closure header, `Int.natAbs`, structure fields, the
`Array` table, the exported `Nat` runtime functions and self tail calls, whose reads pass
`warmBigLetsModule`.

`eqN` compares by `Nat.decEq` and adds in `Int` but calls no Nat arithmetic: the route takes it
alone, at the same claim with the empty selection of the Nat arithmetic, as it takes every module
with count steps, a closed term read through a once cell, the `Int` arithmetic of `lean.h` and a
comparison of the contract registry under the same conditions.

`subNN` branches on the result of `Nat.sub`. The counted route takes the subtraction
and the following cases together.

`ltI` compares by `Int.decLt` and subtracts in `Int` in both arms, without count steps or once
reads: the search leaves the arms of the comparison unsearched, and the contract route of one body
takes it with the `Int` arithmetic that the body calls, at `EndToEnd.IntArithCallRefines`, as it
takes every body whose holes are calls of the comparisons of the contract registry and whose arms
call that arithmetic.
-/

namespace CertiLean.Tactic.NatIntTablesTests

/-- `x`, or `x + 1` when `b < a`. -/
def sbn (a b : Nat) (x : Int) : Int := if a - b = 0 then x else x + 1

/-- `x`, or `x + y` when `b < a`. -/
def sbm (a b : Nat) (x y : Int) : Int := if a - b = 0 then x else x + y

/-- `x * y` when `a + b = 7`, else `x - y`. -/
def sbk (a b : Nat) (x y : Int) : Int := if a + b = 7 then x * y else x - y

/-- `x` times the `Int` of `a + b`. -/
def mixA (a b : Nat) (x : Int) : Int := x * ((a + b : Nat) : Int)

/-- `-x` when `a` is even, else `x`. -/
def mixB (a : Nat) (x : Int) : Int := if a % 2 = 0 then -x else x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sbn

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sbm

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sbk

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mixA

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mixB

/-- The `Int` of `x`, or `x - n` when `2 * x` is not `n`. -/
def cmpSub (n x : Nat) : Int := if 2 * x = n then (x : Int) else (x : Int) - (n : Int)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean cmpSub

/-- The claim of `sbn`: at every value of the closed terms read that have the IR types of their
cells, its Clight function refines its body under the counts, the contracts, the Nat and the `Int`
arithmetic, from a caller world whose once cells are warm. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ sbn.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines sbn.certified.program
      [sbn.certified.input] sbn.certified.module_statics sbn.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [sbn.certified.input])
      sbn.certified.function sbn.certified.declaration sbn.certified.code :=
  sbn.certified.refines value typed

/-- `refines_reached` of `sbn`: at every value of the closed terms read that have the IR types of
their cells, the run from every memory reached from an initial world with statics by emitted closure
placements, constructor objects and stores into the reserved blocks, at those blocks, from the
arguments of its parameters that are not void, under the caller premise of its claim (the statics
placed and the once cells warm, `Closing.TablesWarm`), with no premise on the arguments, since the
body drops and passes to a call of its module no parameter (`bigArgumentsTyped` at no source type,
`CountedStaticReachedRuns.of_repsNil`), and no premise on the counts or the tie of the memory
(`CountedStaticReachedRuns.of_dropsAt`). -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ sbn.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    ∃ runtime projectionIds primitives,
      EndToEnd.CountedStaticReachedRuns sbn.certified.program runtime projectionIds primitives
        (CompCert.V318.Concrete.Runtime.nonvoidEntries sbn.certified.declaration.params.toList)
        (EndToEnd.Closing.TablesWarm [sbn.certified.input] sbn.certified.program.input
          sbn.certified.module_statics sbn.certified.cells value)
        sbn.certified.function sbn.certified.declaration sbn.certified.code fun _ _ => True :=
  ⟨_, _, _, sbn.certified.refines_reached value typed⟩

/-- The caller premise of `refines_reached` of `sbn` holds at a reached memory: at the stored value
`lean_box(1)` of its once cells, the kernel passes the checks of `Closing.Input.cellStaticReached`
at the empty table of statics of its module, and there is a memory reached from the initial world
with statics by the stores of the cells, at every code map, where the tables are warm. -/
theorem sbn_cellStaticReached :
    ∃ address allocation objects memory,
      (∀ entry ∈ sbn.certified.cells,
        EndToEnd.Closing.groundCellValue sbn.certified.module_statics address
          (fun _ => .tagged 1) entry.1 = .tagged 1) ∧
        (∀ code, EndToEnd.ClosureStaticReached sbn.certified.input.program code
          (EndToEnd.Closing.groundCellReserved sbn.certified.input.program.input
            sbn.certified.module_statics address sbn.certified.cells) allocation
          (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf allocation.sourceNext
            objects) memory) ∧
        EndToEnd.Closing.TablesWarm [sbn.certified.input] sbn.certified.input.program.input
          sbn.certified.module_statics sbn.certified.cells
          (EndToEnd.Closing.groundCellValue sbn.certified.module_statics address fun _ => .tagged 1)
          (EndToEnd.Closing.groundCellReserved sbn.certified.input.program.input
            sbn.certified.module_statics address sbn.certified.cells) allocation memory :=
  EndToEnd.Closing.Input.cellStaticReached (input := sbn.certified.input) (names := [])
    (strings := []) (cellValue := fun _ => .tagged 1) (chunk := fun _ => .int64) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (fun _ _ => by
      rw [CompCert.V318.Concrete.Runtime.OnceStatics.slotChunk_of_isObject (value := .tagged 1)
        trivial]
      exact Nat.le_refl _)
    (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
    (EndToEnd.Closing.cellTargets_of_words (cellValue := fun _ => .tagged 1) fun _ _ =>
      .inr ⟨1, rfl, by decide⟩)

/-- The table of once cells of `sbn`'s module is not empty. -/
example : sbn.certified.cells ≠ [] := by
  rw [← List.length_pos_iff]
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sbn_cellStaticReached

/-- `refines_initial_cells` of `sbn`, certify's discharge of the caller premise of its
`refines_reached`: the run at a memory reached from an initial world with statics by the stores of
its once cells, where the tables are warm with each cell holding the value its initializer returns
(`EndToEnd.CountedClosedCellRuns`), with no premise on the arguments. -/
example : ∃ runtime projectionIds primitives inits cellValue,
    EndToEnd.CountedClosedCellRuns sbn.certified.program runtime projectionIds primitives
      (CompCert.V318.Concrete.Runtime.nonvoidEntries sbn.certified.declaration.params.toList)
      [sbn.certified.input] sbn.certified.module_statics sbn.certified.cells inits cellValue
      sbn.certified.function sbn.certified.declaration sbn.certified.code fun _ _ => True :=
  ⟨_, _, _, _, _, sbn.certified.refines_initial_cells⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sbn.certified.refines_initial_cells

/-- Caller placements after the stores preserve the table and the call refinement. -/
example : ∃ runtime projectionIds primitives inits cellValue,
    EndToEnd.AfterStores sbn.certified.program runtime projectionIds primitives
      (CompCert.V318.Concrete.Runtime.nonvoidEntries sbn.certified.declaration.params.toList)
      [sbn.certified.input] sbn.certified.module_statics sbn.certified.cells inits cellValue
      sbn.certified.function sbn.certified.declaration sbn.certified.code fun _ _ => True :=
  ⟨_, _, _, _, _, sbn.certified.refines_initial_cells_reached⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sbn.certified.refines_initial_cells_reached

/-- The `Int` of `m - n`. -/
def subNN (m n : Nat) : Int := match (n - m : Nat) with
  | 0 => Int.ofNat (m - n)
  | k + 1 => Int.negSucc k

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.NatIntTablesTests.subNN (witness hole, without node checks): let _x.3 := Nat.sub n.2 m.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes subNN

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subNN
example := (subNN.certified.refines :
  ∀ gives, EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ (.tables gives) false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries))

/-- `x + 1` when `a = b`, else `x`. -/
def eqN (a b : Nat) (x : Int) : Int := if a = b then x + 1 else x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eqN

/-- The claim of `eqN`, at the same claim as `sbn`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ eqN.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines eqN.certified.program
      [eqN.certified.input] eqN.certified.module_statics eqN.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [eqN.certified.input])
      eqN.certified.function eqN.certified.declaration eqN.certified.code :=
  eqN.certified.refines value typed

/-- `y - x` when `x < y`, else `x - y`. -/
def ltI (x y : Int) : Int := if x < y then y - x else x - y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ltI

/-- The claim of `ltI`: the contract route of one body with the `Int` arithmetic. -/
example : EndToEnd.IntArithCallRefines ltI.certified.program ltI.certified.function
    ltI.certified.declaration ltI.certified.code :=
  ltI.certified.refines

end CertiLean.Tactic.NatIntTablesTests
