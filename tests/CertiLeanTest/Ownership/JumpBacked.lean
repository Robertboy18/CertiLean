/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.JumpBacked
import CertiLeanTest.Ownership.Backed

/-!
# Instances of the backed entry state of a join point

* `oneJoin_entryBackers`: `entryBackers` for `oneJoin`, whose entry records are owned.
* `oneCell_backed_jump_entry`: `Backed.jump_entry` for `jmp k p` in check mode to `k := oneJoin`
  from `ownedP` on `oneCell`, binding the parameter `q` of `oneJoin` to the value `.heap 0` of
  `p`.
* `borrowJoin_entryBackers` and `oneCell_backed_jump_borrow`: the same for the join point
  `borrowJoin`, whose parameter `b` is borrowed from `p`; the value `.heap 0` of `b` descends
  from the value of its backer `p`.
-/

namespace CertiLeanTest.Ownership.JumpBacked

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Backed

/-- The entry records of `oneJoin` are owned, so `entryBackers` holds. -/
theorem oneJoin_entryBackers : entryBackers oneJoin = true := by decide

/-- `Backed.jump_entry` for `jmp k p` in check mode to `k := oneJoin` on `oneCell_tracks` and
`ownedP_backed`, for every two primitive sets: the entry state of `oneJoin` is `Backed` after the
parameter `q` is bound to `.heap 0` in both states. -/
theorem oneCell_backed_jump_entry (ctx : Ctx) (primitives primitives' : Runtime.Primitives) :
    Backed oneJoin.entry [] (oneCell.write (uniqFVarId 5) (.heap 0))
      (oneCell.write (uniqFVarId 5) (.heap 0)) :=
  Backed.jump_entry (byteOrder := .little) (primitives := primitives) (primitives' := primitives')
    (fuel := 0) (ctx := jumpCtx ctx) (target := uniqFVarId 6) (args := #[.fvar (uniqFVarId 1)])
    (out := {}) (join := oneJoin) oneCell_tracks (ownedP_backed [] oneCell oneCell) rfl rfl rfl rfl
    (.cons (.fvar (show oneCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [oneCell, Runtime.State.read])) .nil)
    (by simp [ownedP, oneJoin, joinParam, uniqFVarId])
    (by simp [oneJoin]) rfl rfl
    (by simp [oneJoin, uniqFVarId])
    (by simp [oneJoin, joinParam])
    (by simp [oneJoin])
    (by simp [oneJoin, ownedP]) oneJoin_entryBackers

/-- A borrowed object parameter `b`. -/
def borrowParam : Param .impure := { ownedParam with fvarId := uniqFVarId 7, borrow := true }

/-- A join point `k (b)` with the domain `p`, whose entry state borrows `b` from `p` and gives
`p` the kind `owned 1`. -/
def borrowJoin : Join where
  params := [borrowParam]
  domain := [uniqFVarId 1]
  entry := [(uniqFVarId 7, { kind := .borrowed [uniqFVarId 1] 0 }),
    (uniqFVarId 1, { kind := .owned 1 })]

/-- The backer `p` of `b` is in the domain of `borrowJoin`. -/
theorem borrowJoin_entryBackers : entryBackers borrowJoin = true := by decide

/-- `Backed.jump_entry` for `jmp k p` in check mode to `k := borrowJoin` from `ownedP` on
`oneCell`, for every two primitive sets: the entry state of `borrowJoin` is `Backed` after `b` is
bound to `.heap 0` in both states. -/
theorem oneCell_backed_jump_borrow (ctx : Ctx) (primitives primitives' : Runtime.Primitives) :
    Backed borrowJoin.entry [] (oneCell.write (uniqFVarId 7) (.heap 0))
      (oneCell.write (uniqFVarId 7) (.heap 0)) :=
  Backed.jump_entry (byteOrder := .little) (primitives := primitives) (primitives' := primitives')
    (fuel := 0) (ctx := { ctx with joins := [(uniqFVarId 6, borrowJoin)], search := false })
    (target := uniqFVarId 6) (args := #[.fvar (uniqFVarId 1)]) (out := {}) (join := borrowJoin)
    oneCell_tracks (ownedP_backed [] oneCell oneCell) rfl rfl rfl rfl
    (.cons (.fvar (show oneCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [oneCell, Runtime.State.read])) .nil)
    (by simp [ownedP, borrowJoin, borrowParam, uniqFVarId])
    (by simp [borrowJoin]) rfl rfl
    (by simp [borrowJoin, uniqFVarId])
    (by simp [borrowJoin, borrowParam])
    (by simp [borrowJoin])
    (by simp [borrowJoin, ownedP]) borrowJoin_entryBackers

end CertiLeanTest.Ownership.JumpBacked
