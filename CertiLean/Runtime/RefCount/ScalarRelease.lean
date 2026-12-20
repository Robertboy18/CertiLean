/- Released under Apache 2.0 license as described in the file LICENSE. -/
import CertiLean.Runtime.RefCount.ReleaseReady

/-! # Owned roots and final release of strings and scalar arrays -/

namespace CertiLean.Runtime

/-- A list of scalar roots has no children to enqueue. Count occurrences
rather than distinct addresses so that aliased arguments consume one
reference each. Tagged arguments need no heap reference. -/
theorem ReleaseReady.of_scalarRoots {s : State} {args : List Value}
    (roots : ∀ a, Value.heap a ∈ args →
      ∃ o k n, s.heap a = some o ∧ o.payload.ScalarOf k ∧
        o.header.references = .singleThreaded n ∧
        args.count (.heap a) + s.heapRefs a ≤ n) :
    ReleaseReady s args false false true := by
  intro b reached
  have root : Value.heap b ∈ args := by
    induction reached with
    | root mem => exact mem
    | field _ lookup _ payload _ ih | closureField _ lookup _ payload _ ih =>
      obtain ⟨_, _, _, found, scalar, _, _⟩ := roots _ ih
      rw [found] at lookup
      cases Option.some.inj lookup
      rcases scalar with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
        rw [h] at payload <;> contradiction
    | arrayElement impossible => contradiction
  obtain ⟨o, k, n, found, scalar, count, bound⟩ := roots b root
  exact ⟨o, found, .inr ⟨n, count, .inr (.inr (.inr (.inl ⟨rfl, k, scalar⟩))), bound⟩⟩

/-- A string or scalar array contains no references to follow. With no
incoming references counted by `heapRefs`, its final owner can release it. -/
theorem ReleaseReady.scalarLast {s : State} {a : Address} {o : HeapObject} {k : SpecialTag}
    (found : s.heap a = some o) (single : o.header.references = .singleThreaded 1)
    (scalar : o.payload.ScalarOf k) (alone : s.heapRefs a = 0) :
    ReleaseReady s [.heap a] false false true := by
  apply ReleaseReady.of_scalarRoots
  intro b member
  obtain rfl : b = a := by simpa using member
  exact ⟨o, k, 1, found, scalar, single, by simp [alone]⟩

/-- The source deletion of a final scalar object erases just its own address. -/
theorem SynchronousRelease.scalarLast {s : State} {a : Address} {o : HeapObject} {k : SpecialTag}
    (found : s.heap a = some o) (single : o.header.references = .singleThreaded 1)
    (scalar : o.payload.ScalarOf k) :
    SynchronousRelease [.heap a] s [] (s.eraseObject a) := by
  have leaf : o.payload.synchronousChildren? = some [] := by
    rcases scalar with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rw [h] <;> rfl
  exact .tail (.final found (by rw [single]; exact .singleThreaded) leaf) (.refl _ _)

/-- Each owned root contributes a reference in addition to those from
constructor fields and captured arguments. This bound works for every
payload allowed by the ownership invariant. -/
theorem OwnedLocalsReady.rootBudget {closures bigs scalars : Bool}
    {owned borrowed : List Lean.FVarId} {s : State} {id : Lean.FVarId} {a : Address}
    (ready : OwnedLocalsReady owned borrowed s closures bigs scalars)
    (member : id ∈ owned) (read : s.read id = some (.heap a)) :
    ∃ o n, s.heap a = some o ∧ o.header.references = .singleThreaded (n + 1) ∧
      s.heapRefs a ≤ n := by
  obtain ⟨o, count, found, refs⟩ := ready.single member read
  obtain ⟨obj, lookup, budget⟩ :=
    ready.1.releaseReady member read a (.root (.head _))
  rw [found] at lookup
  cases Option.some.inj lookup
  rcases budget with persistent | ⟨m, single, _, bound⟩
  · rw [refs] at persistent
    contradiction
  rw [refs] at single
  cases single
  rw [List.count_singleton_self] at bound
  cases count with
  | zero => omega
  | succ n => exact ⟨o, n, found, refs, by omega⟩

end CertiLean.Runtime
