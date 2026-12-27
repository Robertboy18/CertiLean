/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.RefCount.ReleaseReady
public import CertiLean.Simulation.Concrete.Body.Ready

import all Lean.Compiler.LCNF.Basic

/-! # Reference budgets for mutually exclusive branches -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF

namespace DropBudget

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- Match each occurrence on the left with at most one occurrence on
the right. Two arms may share a reference, two sequential drops cannot. -/
def merge : List FVarId → List FVarId → List FVarId
  | [], right => right
  | x :: xs, right => x :: merge xs (right.erase x)

/-- The left arm has its references in their original order. -/
theorem left (xs ys : List FVarId) : xs.Sublist (merge xs ys) := by
  induction xs generalizing ys with
  | nil => exact List.nil_sublist _
  | cons x xs ih => exact (ih _).cons_cons x

/-- After reordering, the right arm owns exactly its requested prefix.
A match removes one occurrence, preserving the multiplicity of aliases. -/
theorem right (xs ys : List FVarId) : ∃ rest, (merge xs ys).Perm (ys ++ rest) := by
  induction xs generalizing ys with
  | nil => exact ⟨[], by simp [merge]⟩
  | cons x xs ih =>
    rw [merge, CertiLean.EmitC.Utf8.FVarId.bytesBEq_eq]
    by_cases mem : x ∈ ys
    · obtain ⟨rest, perm⟩ := ih (ys.erase x)
      exact ⟨rest, (perm.cons x).trans ((List.perm_cons_erase mem).symm.append_right rest)⟩
    · rw [List.erase_of_not_mem mem]
      obtain ⟨rest, perm⟩ := ih ys
      exact ⟨x :: rest, (perm.cons x).trans List.perm_middle.symm⟩

/-- A merged budget never requires anything beyond the concatenated
budgets used by the conservative analysis. -/
theorem sublist (xs ys : List FVarId) : (merge xs ys).Sublist (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    rw [merge, CertiLean.EmitC.Utf8.FVarId.bytesBEq_eq]
    exact ((ih _).trans ((List.Sublist.refl _).append List.erase_sublist)).cons_cons x

end DropBudget

mutual

/-- Preserve repeated releases on one path. Only branch alternatives
may use the same ownership token. Join points are outside this check. -/
def branchDrops : Code .impure → List FVarId
  | .dec id _ _ persistent _ next _ =>
      (if persistent then [] else [id]) ++ branchDrops next
  | .let _ next | .inc _ _ _ _ next _ | .sset _ _ _ _ _ next _ | .uset _ _ _ next _ =>
      branchDrops next
  | .cases (.mk _ _ _ ⟨alts⟩) => branchDropArms alts
  | _ => []

/-- Combine the requirements of every possible successor. -/
def branchDropArms : List (Alt .impure) → List FVarId
  | [] => []
  | .alt _ _ code _ :: tail | .ctorAlt _ code _ :: tail | .default code :: tail =>
      DropBudget.merge (branchDrops code) (branchDropArms tail)

end

mutual

/-- In particular, every root that needs protection from a local write
is already covered by the freshness check on `countedDecIds`. -/
theorem branchDrops_sublist : ∀ c : Code .impure, (branchDrops c).Sublist (countedDecIds c)
  | .dec _ _ _ _ _ next _ => (List.Sublist.refl _).append (branchDrops_sublist next)
  | .let _ next | .inc _ _ _ _ next _ | .sset _ _ _ _ _ next _ | .uset _ _ _ next _ =>
      branchDrops_sublist next
  | .cases (.mk _ _ _ ⟨alts⟩) => branchDropArms_sublist alts
  | .jmp .. | .return .. | .unreach .. | .oset .. | .setTag .. | .del .. | .jp .. | .fun .. =>
      List.nil_sublist _

/-- Each alternative contributes at most its original list of drops. -/
theorem branchDropArms_sublist : ∀ alts : List (Alt .impure),
    (branchDropArms alts).Sublist (countedDecIdsList alts)
  | [] => List.Sublist.refl _
  | .alt _ _ code _ :: tail | .ctorAlt _ code _ :: tail | .default code :: tail =>
      (DropBudget.sublist _ _).trans
        ((branchDrops_sublist code).append (branchDropArms_sublist tail))

end

/-- Restrict ownership to a subsequence of the pending releases. -/
theorem readySublist {xs ys : List FVarId} {s : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady xs [] s false false true)
    (sub : ys.Sublist xs) :
    CertiLean.Runtime.OwnedLocalsReady ys [] s false false true :=
  ⟨ready.1.sublist sub, ready.2.1, ready.2.2.1, ready.2.2.2.1, fun _ mem => nomatch mem⟩

/-- At a branch, the merged ownership budget suffices for whichever
arm executes. The permutation accounts for different release orders. -/
theorem branchDropArms_ready {s : CertiLean.Runtime.State} :
    ∀ {alts : List (Alt .impure)} {alt : Alt .impure}, alt ∈ alts →
      CertiLean.Runtime.OwnedLocalsReady (branchDropArms alts) [] s false false true →
      CertiLean.Runtime.OwnedLocalsReady (branchDrops alt.getCode) [] s false false true
  | [], _, mem, _ => nomatch mem
  | head :: tail, alt, mem, ready => by
    have eq : branchDropArms (head :: tail) =
        DropBudget.merge (branchDrops head.getCode) (branchDropArms tail) := by cases head <;> rfl
    rw [eq] at ready
    rcases List.mem_cons.mp mem with rfl | rest
    · exact readySublist ready (DropBudget.left _ _)
    · obtain ⟨unused, perm⟩ := DropBudget.right (branchDrops head.getCode) (branchDropArms tail)
      exact branchDropArms_ready rest (readySublist (ready.perm perm) (List.sublist_append_left _ _))

end CertiLean.CompCert.V318.Concrete.Runtime
