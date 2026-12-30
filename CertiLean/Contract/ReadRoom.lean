/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Body.Ready
public import CertiLean.Simulation.Concrete.Heap.Covered.Run

import all Lean.Compiler.LCNF.Basic

/-! # Headroom for increments before pending releases -/

@[expose] public section

namespace CertiLean.Runtime

/-- Increasing any single-threaded count preserves the original release budget: the count
grows or saturates. The extra references are deliberately left unspent. -/
theorem ReleaseReady.keepIncrement {s : State} {xs : List Value} {a : Address}
    {o : HeapObject} {r n : Nat} {closures bigs scalars : Bool}
    (ready : ReleaseReady s xs closures bigs scalars) (lookup : s.heap a = some o)
    (single : o.header.references = .singleThreaded r) :
    ReleaseReady (s.replaceObject a (o.withReferences (o.header.references.increment n)))
      xs closures bigs scalars := by
  intro target reached
  -- Restoring the old count leaves the payload and hence reachability unchanged.
  have back := reached.replaceObject (address := a)
    (replacement := o.withReferences o.header.references)
    (object := o.withReferences (o.header.references.increment n)) (by simp [State.replaceObject])
    rfl (fun _ => .inr ⟨r, single⟩)
  rw [State.replaceObject_replaceObject, State.replaceObject_withReferences_self lookup] at back
  obtain ⟨old, found, info⟩ := ready _ back
  have same := State.heapRefs_replaceObject (arrays := false) (thunks := false) (address := target)
    (replacement := o.withReferences (o.header.references.increment n)) lookup rfl
  rw [same]
  by_cases eq : target = a
  · subst target
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    refine ⟨_, Heap.insert_self .., ?_⟩
    rw [single] at info ⊢
    simp only [reduceCtorEq, false_or, RefCount.singleThreaded.injEq] at info
    obtain ⟨_, rfl, cascades, bound⟩ := info
    by_cases room : r + n < 2^31
    · rw [RefCount.increment_singleThreaded_of_lt room]
      exact .inr (.inr ⟨r+n, rfl, cascades, Nat.le_trans bound (Nat.le_add_right _ _)⟩)
    · exact .inr (.inl (ite_eq_right room))
  · exact ⟨old, by simpa [State.replaceObject, Heap.insert, eq] using found, info⟩

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete

/-- An increment need not name one of the pending roots. Its count may
belong to a projected field, an alias, or an unrelated live object. -/
theorem keepReadRoots {s t : CertiLean.Runtime.State} {v : CertiLean.Runtime.Value}
    {n : Nat} {check : Bool} {roots : List FVarId}
    (ready : CertiLean.Runtime.OwnedLocalsReady roots [] s false false true)
    (step : CertiLean.Runtime.Increment v n check false s t) :
    CertiLean.Runtime.OwnedLocalsReady roots [] t false false true := by
  refine ⟨?_, ?_, step.singleOrStuckHeap ready.2.2.1, step.fieldsBelowNext ready.2.2.2.1,
    fun _ mem => nomatch mem⟩
  · cases step with
    | taggedChecked => exact ready.1
    | heap lookup =>
      rcases ready.2.2.1 _ _ lookup with stuck | ⟨r, single⟩
      · rw [stuck, show CertiLean.Runtime.RefCount.stuck.increment n = .stuck from rfl, ← stuck,
          CertiLean.Runtime.State.replaceObject_withReferences_self lookup]
        exact ready.1
      · exact CertiLean.Runtime.ReleaseReady.keepIncrement ready.1 lookup single
  · cases step with
    | taggedChecked => exact ready.2.1
    | heap lookup => exact CertiLean.Runtime.State.replaceObject_heapBelowNext _ _ _ _ ready.2.1 lookup

mutual

/-- Charge only increments preceding an outstanding release. Sequential
costs add, and mutually exclusive alternatives share a maximum. -/
def readDropRoom : Code .impure → Nat
  | .inc _ n _ false next _ =>
    if (countedDecIds next).isEmpty then 0 else readDropRoom next + n
  | .let _ next | .inc _ _ _ true next _ | .dec _ _ _ _ _ next _ => readDropRoom next
  | .cases (.mk _ _ _ ⟨alts⟩) => readArmRoom alts
  | _ => 0

/-- The largest increment budget on any outgoing path. -/
def readArmRoom : List (Alt .impure) → Nat
  | [] => 0
  | .alt _ _ code _ :: tail | .ctorAlt _ code _ :: tail | .default code :: tail =>
    max (readDropRoom code) (readArmRoom tail)

end

/-- The incoming bound pays for whichever alternative is selected. -/
theorem readArmRoom_le : ∀ {alts : List (Alt .impure)} {a}, a ∈ alts →
    readDropRoom a.getCode ≤ readArmRoom alts
  | [], _, mem => nomatch mem
  | head :: tail, a, mem => by
    have eq : readArmRoom (head :: tail) = max (readDropRoom head.getCode) (readArmRoom tail) :=
      by cases head <;> rfl
    rw [eq]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (readArmRoom_le rest) (Nat.le_max_right _ _)

end CertiLean.CompCert.V318.Concrete.Runtime
