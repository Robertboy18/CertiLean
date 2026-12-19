/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ObjTag

/-!
# A caller's roots across an accumulator loop

The loop owns its own locals. A separate list of values remains in the caller.
The combined worklist accounts for aliasing without making those values usable
by local instructions. Track the tag of the accumulator only while it is owned.
-/
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

/-- Ownership and remaining count room, with one tracked constructor root. -/
structure ReturnFrame (frame : List Runtime.Value) (owned borrowed : List FVarId)
    (tag : FVarId) (room : Nat) (state : Runtime.State) : Prop where
  locals : OwnedLocalsReady owned borrowed state true
  combined : ReleaseReady state (owned.filterMap state.read ++ frame) true
  counts : CountsFit room state
  shape : tag ∈ owned → ∀ v, state.read tag = some v → SpineConstructors [] state v

namespace ReturnFrame
variable {frame : List Runtime.Value} {owned borrowed : List FVarId}
  {tag x y : FVarId} {room : Nat} {s t : Runtime.State} {v w : Runtime.Value}

/-- A fresh binding cannot overwrite an owned local or a live accumulator.
The caller's roots are values, independent of the local assignment. -/
theorem write {nextBorrowed : List FVarId}
    (h : ReturnFrame frame owned borrowed tag room s)
    (fresh : ∀ a ∈ owned, a.name ≠ y.name)
    (next : OwnedLocalsReady owned nextBorrowed (s.write y v) true) :
    ReturnFrame frame owned nextBorrowed tag room (s.write y v) := by
  refine ⟨next, ?_, h.counts.write _ _, ?_⟩
  · rw [Runtime.State.filterMap_read_write fresh]
    exact h.combined.of_heap_eq rfl rfl
  · intro mem a read
    rw [Runtime.State.read_write_of_name_ne _ _ _ _ (fresh tag mem)] at read
    exact (h.shape mem a read).of_heap_eq (by rfl)

/-- An increment spends room and gives the loop the extra references. The
caller retains exactly its original multiplicities. -/
theorem increment {n : Nat} {c : Bool}
    (h : ReturnFrame frame owned borrowed tag (room + n) s)
    (source : x ∈ owned ∨ x ∈ borrowed) (other : x ≠ tag)
    (read : s.read x = some v) (step : Increment v n c false s t) :
    ReturnFrame frame (List.replicate n x ++ owned) borrowed tag room t := by
  have fit : ∀ a o r, v = .heap a → s.heap a = some o →
      o.header.references = .singleThreaded r → r + n < 2 ^ 31 := by
    intro a o r _ lookup single
    have ok := h.counts.mono (Nat.le_add_left n room) a o lookup
    rw [single] at ok
    exact ok
  have reads := funext (Increment.preserves_read _ _ _ _ _ _ step)
  refine ⟨h.locals.increment source read fit step, ?_, h.counts.increment step, ?_⟩
  · rw [reads, List.filterMap_append, List.filterMap_replicate_of_some read, List.append_assoc]
    cases step with
    | taggedChecked =>
      exact h.combined.append_unnamed fun _ mem => by
        cases (List.mem_replicate.mp mem).2
    | heap lookup =>
      exact h.combined.increment
        ((h.locals.reached source read).mono fun _ m => List.mem_append_left _ m)
        lookup fun _ single => fit _ _ _ rfl lookup single
  · intro mem a lookup
    rw [reads] at lookup
    have live := (List.mem_append.mp mem).resolve_left fun m =>
      other (List.mem_replicate.mp m).2.symm
    exact (h.shape live _ lookup).increment step

/-- Append the caller's worklist to the synchronous release. The release may
traverse fields but leaves every surviving root backed by a reference. -/
theorem release {rest : List Runtime.Value}
    (h : ReturnFrame frame owned borrowed tag room s)
    (mem : x ∈ owned) (read : s.read x = some v)
    (step : SynchronousRelease [v] s rest t) :
    ReturnFrame frame (owned.erase x) [] tag room t := by
  have perm := List.perm_cons_erase mem
  refine ⟨(h.locals.perm perm).release read step, ?_, h.counts.release step, ?_⟩
  · have combined := h.combined.perm ((perm.filterMap s.read).append_right frame)
    rw [List.filterMap_cons_some read, List.cons_append] at combined
    rw [show t.read = s.read from funext step.preserves_read]
    exact (combined.release h.locals.2.1 (step.append _)).sub fun item =>
      (List.sublist_append_right rest _).count_le item
  · intro live a later
    have before := (step.preserves_read _).symm.trans later
    exact SpineConstructors.release h.locals mem read step live before
      (h.shape (List.mem_of_mem_erase live) _ before)

/-- Move the consumed references into a freshly allocated constructor. The new
root has a constructor payload and can replace the previous accumulator. -/
theorem constructorStep {fields rest : List FVarId} {values : List Runtime.Value}
    {info : CtorInfo}
    (h : ReturnFrame frame owned borrowed tag room s)
    (perm : owned.Perm (fields ++ rest))
    (read : fields.filterMap s.read = values)
    (fresh : ∀ a ∈ rest, a.name ≠ y.name) (fits : 1 + room < 2 ^ 31) :
    let t := (s.allocateConstructor info values).1
    ReturnFrame frame (y :: rest) borrowed y room (t.write y (.heap s.next)) := by
  refine ⟨(h.locals.perm perm).allocateConstructor (info := info) read fresh, ?_,
    (h.counts.allocateConstructor fits info values).write _ _, ?_⟩
  · have combined := h.combined.perm ((perm.filterMap s.read).append_right frame)
    rw [List.filterMap_append, read, List.append_assoc] at combined
    rw [List.filterMap_cons_some (Runtime.State.read_write_self _ _ _),
      Runtime.State.filterMap_read_write fresh, funext (Runtime.State.read_allocateConstructor s info values)]
    exact (combined.allocateConstructor (info := info) h.locals.2.1 h.locals.2.2.2.1).of_heap_eq rfl rfl
  · intro _ a read
    cases Option.some.inj (read.symm.trans (Runtime.State.read_write_self _ _ _))
    exact .heap _ (HeapObject.initialConstructor info values) (Heap.insert_self _ _ _)
      _ _ _ rfl (fun _ m => nomatch m)

/-- Give the closure only its consumed arguments. The application contract
protects both the remaining locals and the caller's roots, even under aliasing. -/
theorem application {consumed rest : List FVarId} {values : List Runtime.Value}
    {applyClosure : Runtime.Value → List Runtime.Value → Runtime.State → Runtime.State →
      Runtime.Value → Prop}
    (h : ReturnFrame frame owned borrowed tag room s)
    (keeps : ApplicationsKeepReady applyClosure) (shapes : ApplicationsKeepFrameShapes applyClosure)
    (perm : owned.Perm (x :: consumed ++ rest)) (read : s.read x = some v)
    (args : consumed.filterMap s.read = values) (step : applyClosure v values s t w)
    (reads : ∀ a, t.read a = s.read a)
    (fresh : ∀ a ∈ rest, a.name ≠ y.name) (other : y ≠ tag) (fit : CountsFit room t) :
    ReturnFrame frame (y :: rest) [] tag room (t.write y w) := by
  have combined := h.combined.perm ((perm.filterMap s.read).append_right frame)
  rw [List.cons_append, List.filterMap_cons_some read, List.filterMap_append, args, List.cons_append,
    List.append_assoc] at combined
  have ready : ArgumentsReady (v :: values ++ (rest.filterMap s.read ++ frame)) s true :=
    ⟨combined, h.locals.2.1, h.locals.2.2.1, h.locals.2.2.2.1⟩
  refine ⟨h.locals.applyClosure keeps perm read args step reads fresh, ?_, fit.write _ _, ?_⟩
  · rw [List.filterMap_cons_some (Runtime.State.read_write_self _ _ _),
      Runtime.State.filterMap_read_write fresh, show t.read = s.read from funext reads]
    exact (keeps step _ ready).1.of_heap_eq rfl rfl
  · intro live a lookup
    have mem := (List.mem_cons.mp live).resolve_left (Ne.symm other)
    rw [Runtime.State.read_write_of_name_ne _ _ _ _ (fresh _ mem), reads] at lookup
    exact (SpineConstructors.applyClosure shapes step ready
      (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, mem, lookup⟩))
      (h.shape (perm.mem_iff.mpr (by simp [mem])) _ lookup)).of_heap_eq (by rfl)

end ReturnFrame
end CertiLean.CompCert.V318.Concrete.Runtime
