/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.WarmCellInitial
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Kernel
import CertiLeanTest.Certify.ConstantRead

/-!
# The warm module route with once cells, from the initial memory with the cells stored

An instance of every premise of `Closing.WarmModuleCallRefinesAt.cellInitialRuns` at a certified
module: `indentTwo` (module `CertiLeanTest.Certify.ConstantRead`) and its callee `nestTwo` read
no ground static and one once cell, the closed term `Int.ofNat twoWide`, and `certilean`
claims the warm module route under `Closing.TablesWarm` (`indentTwo.certified.refines`). The
kernel passes the checks of the empty table of statics (`Closing.Input.groundReadCheck`,
`Closing.Input.groundValueCheck`, `Closing.Input.tableObjectsCheck`), the check that the lowered
file defines the slot and the cell (`OnceStatics.cellsDefinedCheck`, at the 64-bit slot chunk of
an object), the distinct slot and cell identifiers and `Closing.Input.cellsApartCheck`. At the
stored value `lean_box(2)` (the tagged scalar `2`, of the object type of the cell), the claim
holds from the initial memory of the program with that value stored in the cell, with no premise
about the caller world (`Closing.WarmModuleCellInitialRuns`). A second instance has a nonempty
table of statics: `labelNest` and its callee `nestWide` (both here) read the ground static of the
string `"label"` and one once cell; there the claim holds with that string placed and the same
value stored. These two stored values are values of the types of the cells; no theorem here
relates them to a run of the initializers of the closed terms.

A third module has a scalar once cell: `addBumpSucc` and its callee `addBump` read the closed term
`bump 0`, a byte. There `certilean` itself applies the theorem: the call route certifies the
initializer of `bump 0` to compute the byte `1`, the scalar of its Lean meaning, and
`addBumpSucc.certified.refines` is the run from the initial memory with that byte stored, at the
8-bit chunk of the slot, paired with the run of the initializer that returns that byte
(`OnceInitRefines`, in `Closing.WarmModuleClosedCellRuns`), with no premise.
At `addByteOfSomeSucc` the initializer of the byte cell calls a function with an `Option UInt32`
parameter, which the call route does not take, so the claim stays the one under
`Closing.TablesWarm`.

These are three examples: the theorem is the library theorem for every module of the route, and
certify's claim at scalar once cells is the same construction for every such module.
-/

namespace CertiLeanTest.Certify.WarmCellInitial

open Lean
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLean.Tactic.ConstantReadTests

/-- The once cell of `indentTwo`'s module has an object type. -/
theorem indentTwo_cells_object :
    indentTwo.certified.tables_cells.all (fun entry => EmitC.Direct.isObjectType entry.2.1) =
      true := by
  kernel_rfl

/-- The warm module claim of `indentTwo` from the initial memory of its program with the tagged
scalar `2` stored in its once cell. -/
theorem indentTwo_cellInitialRuns :
    Closing.WarmModuleCellInitialRuns indentTwo.certified.program
      (dispatcher indentTwo.certified.program)
      indentTwo.certified.input.recording.internalized.declarations.toList
      indentTwo.certified.tables_statics [] indentTwo.certified.tables_cells (fun _ => .tagged 2)
      (List.map Closing.Input.declaration
        [indentTwo.certified.input,
          indentTwo.certified.callee.CertiLean.Tactic.ConstantReadTests.nestTwo.input])
      indentTwo.certified.function indentTwo.certified.declaration indentTwo.certified.code :=
  Closing.WarmModuleCallRefinesAt.cellInitialRuns (input := indentTwo.certified.input)
    (names := []) (cellValue := fun _ => .tagged 2) (chunk := fun _ => .int64) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (fun _ _ => by
      rw [OnceStatics.slotChunk_of_isObject (value := .tagged 2) trivial]
      exact Nat.le_refl _)
    (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
    (Closing.cellTargets_of_words (cellValue := fun _ => .tagged 2) fun _ _ =>
      .inr ⟨2, rfl, by decide⟩)
    (fun entry member => .tagged 2 _ (EmitC.Direct.ofImpureType_of_isObjectType _
      (List.all_eq_true.mp indentTwo_cells_object entry member)))
    indentTwo.certified.refines

/-- `f` nested by `twoWide`, as `nestTwo`: the body reads the closed term `Int.ofNat twoWide`
through its once cell. Not inlined. -/
@[noinline] def nestWide (f : Std.Format) : Std.Format := Std.Format.nest twoWide f

/-- The text `"label"` beside `f` nested by `twoWide`: the body reads the string static of the
text and calls `nestWide`, whose body reads a once cell. -/
def labelNest (f : Std.Format) : String × Std.Format := ("label", nestWide f)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean labelNest

/-- The module of `labelNest` reads one ground static, the string `"label"`, and one once cell. -/
example : labelNest.certified.tables_statics.map (·.1) =
      [`CertiLeanTest.Certify.WarmCellInitial.labelNest._closed_0] ∧
    labelNest.certified.tables_cells.length = 1 :=
  ⟨rfl, rfl⟩

/-- The once cell of `labelNest`'s module has an object type. -/
theorem labelNest_cells_object :
    labelNest.certified.tables_cells.all (fun entry => EmitC.Direct.isObjectType entry.2.1) =
      true := by
  kernel_rfl

/-- The warm module claim of `labelNest` from the initial memory of its program, with its string
static placed and the tagged scalar `2` stored in its once cell. -/
theorem labelNest_cellInitialRuns :
    Closing.WarmModuleCellInitialRuns labelNest.certified.program
      (dispatcher labelNest.certified.program)
      labelNest.certified.input.recording.internalized.declarations.toList
      labelNest.certified.tables_statics
      [(`CertiLeanTest.Certify.WarmCellInitial.labelNest._closed_0, "label")]
      labelNest.certified.tables_cells (fun _ => .tagged 2)
      (List.map Closing.Input.declaration
        [labelNest.certified.input,
          labelNest.certified.callee.CertiLeanTest.Certify.WarmCellInitial.nestWide.input])
      labelNest.certified.function labelNest.certified.declaration labelNest.certified.code :=
  Closing.WarmModuleCallRefinesAt.cellInitialRuns (input := labelNest.certified.input)
    (names := [(`CertiLeanTest.Certify.WarmCellInitial.labelNest._closed_0,
      "lp_certiLean_CertiLeanTest_Certify_WarmCellInitial_labelNest___closed__0")])
    (cellValue := fun _ => .tagged 2) (chunk := fun _ => .int64) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (fun _ _ => by
      rw [OnceStatics.slotChunk_of_isObject (value := .tagged 2) trivial]
      exact Nat.le_refl _)
    (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
    (Closing.cellTargets_of_words (cellValue := fun _ => .tagged 2) fun _ _ =>
      .inr ⟨2, rfl, by decide⟩)
    (fun entry member => .tagged 2 _ (EmitC.Direct.ofImpureType_of_isObjectType _
      (List.all_eq_true.mp labelNest_cells_object entry member)))
    labelNest.certified.refines

/-- One more than a byte. Not inlined. -/
@[noinline] def bump (x : UInt8) : UInt8 := x + 1

/-- `y` plus `bump 0`: the body reads the closed term `bump 0`, a byte, through its once cell. Not
inlined. -/
@[noinline] def addBump (y : UInt8) : UInt8 := y + bump 0

/-- One more than `addBump y`: a call of a function of the unit whose body reads a scalar once
cell. -/
def addBumpSucc (y : UInt8) : UInt8 := addBump y + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean addBumpSucc

/-- The module of `addBumpSucc` reads no ground static and one once cell, a byte. -/
example : addBumpSucc.certified.tables_statics = [] ∧
    addBumpSucc.certified.tables_cells.map (·.2.1) = [.const ``UInt8 []] :=
  ⟨rfl, rfl⟩

/-- The claim of `addBumpSucc` is the run from the initial memory of its program with the byte
`1`, the value of `bump 0`, stored in its once cell, with the initializer of the cell returning that
byte (`Closing.WarmModuleClosedCellRuns`), with no premise. -/
theorem addBumpSucc_closedCellRuns : ∃ inits,
    Closing.WarmModuleClosedCellRuns addBumpSucc.certified.program
      (dispatcher addBumpSucc.certified.program)
      addBumpSucc.certified.input.recording.internalized.declarations.toList
      addBumpSucc.certified.tables_statics [] addBumpSucc.certified.tables_cells inits
      (fun _ => .scalar (.uint8 1))
      (List.map Closing.Input.declaration
        [addBumpSucc.certified.input,
          addBumpSucc.certified.callee.CertiLeanTest.Certify.WarmCellInitial.addBump.input])
      addBumpSucc.certified.function addBumpSucc.certified.declaration addBumpSucc.certified.code :=
  ⟨_, addBumpSucc.certified.refines⟩

/-- The byte `2` at `some _` and `1` at `none`. Not inlined. -/
@[noinline] def byteOfSome (x : Option UInt32) : UInt8 :=
  match x with
  | some _ => 2
  | none => 1

/-- `y` plus `byteOfSome none`: the body reads the closed term `byteOfSome none`, a byte, through
its once cell. Not inlined. -/
@[noinline] def addByteOfSome (y : UInt8) : UInt8 := y + byteOfSome none

/-- One more than `addByteOfSome y`, as `addBumpSucc`, but the initializer of the once cell calls
a function with an `Option UInt32` parameter, which the call route does not take. -/
def addByteOfSomeSucc (y : UInt8) : UInt8 := addByteOfSome y + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean addByteOfSomeSucc

/-- The module of `addByteOfSomeSucc` reads no ground static and one once cell, a byte. -/
example : addByteOfSomeSucc.certified.tables_statics = [] ∧
    addByteOfSomeSucc.certified.tables_cells.map (·.2.1) = [.const ``UInt8 []] :=
  ⟨rfl, rfl⟩

/-- The claim of `addByteOfSomeSucc` stays the warm module claim under `Closing.TablesWarm`:
certify has no run of the initializer of its once cell. -/
example := (addByteOfSomeSucc.certified.refines : ∀ value _typed,
    Closing.WarmModuleCallRefinesAt
      (Closing.TablesWarm _ _ addByteOfSomeSucc.certified.tables_statics
        addByteOfSomeSucc.certified.tables_cells value) _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms indentTwo_cells_object indentTwo_cellInitialRuns labelNest_cells_object
  labelNest_cellInitialRuns addBumpSucc_closedCellRuns

end CertiLeanTest.Certify.WarmCellInitial
