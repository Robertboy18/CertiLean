/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.Supplied

/-! # A supplied external reader

The original universal graph claim remains available. In addition, the
same reader runs on the fields obtained by executing its registered
supplier, with the same key and symbol at both ends.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication.Supplier

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The stronger source replay equation also discharges the ordinary
ordered initializer theorem. A positive frontier excludes failure. -/
theorem fromFrontier {fuel : Nat} {plan : StaticPlan} {items : List EmitC.Surface.ExternalItem}
    {names : List (Name × String)} {units : List CellUnit} {start : Nat}
    (positive : 0 < start) (checked : frontier fuel plan items names units = start) :
    CellReplay.fromPlan plan items names fuel units = true := by
  unfold frontier at checked
  unfold CellReplay.fromPlan
  split at checked
  · exact False.elim (Nat.ne_of_lt positive checked)
  · rename_i _ _ ran
    rw [ran]
    rfl

/-- A reader at an actual fresh persistent reference produced by a
supplier. Neither file assumes the existence of the other's memory. -/
def Runs (file : Supplier) (codes : Name → Value) (reader : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (access : Bool) (after : AfterCells) : Prop :=
  LiveRoot.Runs codes reader plan names key members pointers access after ∧
  file.Supplies key (Prepared codes reader plan names key after)

/-- Install exactly the successful reply's fields in the linked reader,
preserving its original operation and callback requirements. -/
theorem Checked.reader {file : Supplier} {codes : Name → Value} {reader : Closing.Input}
    {plan : StaticPlan} {names : List (Name × String)} {key : Name × String}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {access : Bool} {after : AfterCells}
    (ok : file.Checked key)
    (read : LiveRoot.Runs codes reader plan names key members pointers access after) :
    file.Runs codes reader plan names key members pointers access after := by
  refine ⟨read, ok.supplies ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ installed shape
  exact (installed.reader ok.known shape read).2

end CertiLean.EndToEnd.IOPublication.Supplier
