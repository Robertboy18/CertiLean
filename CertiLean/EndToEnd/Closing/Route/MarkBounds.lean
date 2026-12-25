import CertiLean.EndToEnd.Closing.Route.CellBuilder

/-! # Checking the closure widths encountered by a publication walk -/

namespace CertiLean.EndToEnd.CellBuilder

open CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime (RouteConfig MarkReach)

/-- Inspect the objects reachable from a result before publishing it. The walk
checks all children, even below uncounted objects, as required by `MarkReach`. -/
def widths (heap : Heap) : Nat → Value → Bool
  | 0, _ => false
  | n + 1, .heap a =>
    (heap a).all fun o =>
      (match o.payload with
       | .closure _ _ fixed => decide (fixed.length < 2 ^ 16)
       | _ => true) &&
      (o.payload.persistentChildren?.getD []).all (widths heap n)
  | _ + 1, _ => true

/-- A checked path from the root includes the width check for each object on that path. -/
private theorem checkedAt {heap : Heap} {v : Value} {fuel a : Nat}
    (ok : widths heap fuel v = true) (reach : MarkReach heap [v] a) :
    ∃ n, widths heap (n+1) (.heap a) = true := by
  induction reach with
  | root h =>
    obtain rfl := List.mem_singleton.mp h
    cases fuel with
    | zero => contradiction
    | succ n => exact ⟨n, ok⟩
  | child _ lookup pushed member ih =>
    obtain ⟨n, checked⟩ := ih
    simp only [widths, lookup, Option.all_some, pushed, Option.getD_some] at checked
    have next := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ member
    cases n with
    | zero => contradiction
    | succ n => exact ⟨n, next⟩

/-- Old objects remain persistent, and the publication walk can mark each
counted object it might visit. It does not inspect unrelated heap objects. -/
theorem marksOfWidths {need : RouteConfig} {s : State} {start fuel : Nat} {v : Value}
    (all : need.MarksAll) (ok : widths s.heap fuel v = true)
    (kept : ∀ a, a < start → s.Persistent (.heap a)) : need.MarksFrom start [v] s := by
  intro a o reach found counted
  refine ⟨Nat.not_lt.mp fun h => ?_, ?_⟩
  · obtain ⟨_, lookup, frozen⟩ := kept a h a rfl
    cases found.symm.trans lookup
    exact counted frozen
  · cases payload : o.payload with
    | closure =>
      obtain ⟨n, checked⟩ := checkedAt ok reach
      simp only [widths, found, Option.all_some, payload] at checked
      exact ⟨all.2.2, of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1⟩
    | array => exact all.1
    | scalarArray | string => exact all.2.1
    | _ => trivial

end CertiLean.EndToEnd.CellBuilder
