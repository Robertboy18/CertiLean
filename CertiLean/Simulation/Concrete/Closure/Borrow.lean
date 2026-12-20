/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.SpineLive
import CertiLean.Simulation.Concrete.Closure.OwnedSteps
import CertiLean.Runtime.RefCount.ReleaseFootprint

/-!
# Borrowing across releases and closure applications

A pair records a borrowed local and a root that must survive. Tracking the root separately
lets the caller discard other owned locals without invalidating every borrowed projection.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean (FVarId)
open CertiLean.Runtime

/-- Every borrowed heap value is reachable from its recorded root alone. -/
def BorrowedFrom (links : List (FVarId × FVarId)) (s : State) : Prop :=
  ∀ p ∈ links, ∀ a, s.read p.1 = some (.heap a) → Reaches s ([p.2].filterMap s.read) a

namespace BorrowedFrom

variable {links next : List (FVarId × FVarId)} {s t : State}
  {owned borrowed rest : List FVarId} {spines : List (FVarId × List Nat)} {closures : Bool}

/-- A projection may start a new borrow or keep earlier links whose locals it did not write. -/
theorem projection {idx : Nat} {obj result : CertiLean.Runtime.Value} {parent child : FVarId}
    (before : BorrowedFrom links s) (single : s.SingleThreadedHeap)
    (read : s.read parent = some obj) (step : ObjectProjection idx obj s s result)
    (track : ∀ p ∈ next, p.2.name ≠ child.name ∧
      (p = (child, parent) ∨ p ∈ links ∧ p.1.name ≠ child.name)) :
    BorrowedFrom next (s.write child result) := by
  intro p member a found
  obtain ⟨fresh, added | ⟨old, other⟩⟩ := track p member
  · subst p
    rw [State.read_write_self] at found
    cases step with
    | constructor lookup payload field =>
      obtain ⟨_, counted⟩ := single _ _ lookup
      cases Option.some.inj found
      refine ReachesWith.of_heap_eq (state' := s) rfl ?_
      refine .field (.root ?_) lookup counted payload (List.mem_of_getElem? field)
      exact List.mem_filterMap.mpr ⟨parent, by simp,
        (State.read_write_of_name_ne _ _ _ _ fresh).trans read⟩
  · rw [State.read_write_of_name_ne _ _ _ _ other] at found
    rw [State.filterMap_read_write (by simpa using fresh : ∀ x ∈ [p.2], x.name ≠ child.name)]
    exact ReachesWith.of_heap_eq (state' := s) rfl (before p old a found)

/-- A nonpersistent increment changes no links. A single-threaded result excludes overflow. -/
theorem increment {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    (before : BorrowedFrom links s) (step : Increment value count check false s t)
    (single : t.SingleThreadedHeap) : BorrowedFrom links t := by
  intro p member a found
  rw [funext (Increment.preserves_read _ _ _ _ _ _ step)] at found ⊢
  refine ReachesWith.of_payloads single ?_ (before p member a found)
  intro target obj _ lookup
  cases step with
  | taggedChecked => exact ⟨obj, lookup, rfl⟩
  | @heap object address _ _ _ original =>
    by_cases same : target = address
    · subst same
      rw [original] at lookup
      cases lookup
      exact ⟨_, Heap.insert_self _ _ _, rfl⟩
    · exact ⟨obj, by simpa [State.replaceObject, Heap.insert, same] using lookup, rfl⟩

/-- A path rooted at a local is also rooted in any list containing that local. -/
private theorem includeRoot {x : FVarId} {a : Address} (member : x ∈ rest)
    (path : Reaches s ([x].filterMap s.read) a) : Reaches s (rest.filterMap s.read) a := by
  refine path.mono fun _ entry => ?_
  obtain ⟨y, hy, read⟩ := List.mem_filterMap.mp entry
  obtain rfl := List.mem_singleton.mp hy
  exact List.mem_filterMap.mpr ⟨_, member, read⟩

/-- A retained root certifies ownership reachability for every linked borrower. -/
theorem restore (before : BorrowedFrom links s) (roots : ∀ p ∈ links, p.2 ∈ owned)
    (ready : OwnedLocalsReady owned [] s closures) :
    OwnedLocalsReady owned (links.map Prod.fst) s closures := by
  refine ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2.1, fun x hx a read => ?_⟩
  obtain ⟨p, member, rfl⟩ := List.mem_map.mp hx
  exact includeRoot (roots p member) (before p member a read)

/-- Paths survive if every object on every old path keeps its payload. -/
private theorem path_kept {roots : List CertiLean.Runtime.Value} {a : Address}
    (single : t.SingleThreadedHeap)
    (same : ∀ b obj, Reaches s roots b → s.heap b = some obj →
      ∃ obj', t.heap b = some obj' ∧ obj'.payload = obj.payload)
    (path : Reaches s roots a) : Reaches t roots a := by
  induction path with
  | root member => exact .root member
  | field old lookup _ payload member ih =>
    obtain ⟨_, later, eq⟩ := same _ _ old lookup
    obtain ⟨_, counted⟩ := single _ _ later
    exact .field ih later counted (eq.trans payload) member
  | closureField old lookup _ payload member ih =>
    obtain ⟨_, later, eq⟩ := same _ _ old lookup
    obtain ⟨_, counted⟩ := single _ _ later
    exact .closureField ih later counted (eq.trans payload) member
  | arrayElement flag => cases flag

/-- Framing preserves both the loan and the recursive constructor shape of each borrower. -/
private theorem frame {laterOwned : List FVarId}
    (before : BorrowedFrom links s) (live : LiveSpines spines owned borrowed s)
    (initial : s.SingleThreadedHeap) (atRest : LiveSpines spines laterOwned [] t)
    (single : t.SingleThreadedHeap)
    (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ rest)
    (reads : ∀ p ∈ links, t.read p.1 = s.read p.1 ∧ t.read p.2 = s.read p.2)
    (keeps : ∀ a obj, Reaches s (rest.filterMap s.read) a → s.heap a = some obj →
      ∃ obj', t.heap a = some obj' ∧ obj'.payload = obj.payload) :
    BorrowedFrom links t ∧ LiveSpines spines laterOwned (links.map Prod.fst) t := by
  constructor
  · intro p member a read
    rw [(reads p member).1] at read
    rw [List.filterMap_cons, (reads p member).2, List.filterMap_nil]
    exact path_kept single (fun _ _ path => keeps _ _ (includeRoot (valid p member).2 path))
      (before p member a read)
  · intro x indices inSpines hx value read
    rcases hx with other | loan
    · exact atRest _ _ inSpines (.inl other) _ read
    obtain ⟨p, member, rfl⟩ := List.mem_map.mp loan
    rw [(reads p member).1] at read
    have spine := live _ _ inSpines (.inr (valid p member).1) _ read
    refine spine.of_reached initial keeps ?_
    · intro a eq
      exact includeRoot (valid p member).2 (before p member a (eq ▸ read))

/-- Releasing another owned value preserves loans rooted in the surviving frame. -/
theorem release {x : FVarId} {v : CertiLean.Runtime.Value} {remaining : List CertiLean.Runtime.Value}
    (before : BorrowedFrom links s) (ready : OwnedLocalsReady owned borrowed s closures)
    (live : LiveSpines spines owned borrowed s)
    (member : x ∈ owned) (read : s.read x = some v)
    (release : SynchronousRelease [v] s remaining t)
    (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ owned.erase x) :
    OwnedLocalsReady (owned.erase x) (links.map Prod.fst) t closures ∧
    LiveSpines spines (owned.erase x) (links.map Prod.fst) t ∧ BorrowedFrom links t := by
  have head := ready.perm (List.perm_cons_erase member)
  have after := head.release read release
  have whole : ReleaseReady s ([v] ++ (owned.erase x).filterMap s.read) closures := by
    simpa [LocalsReady, read] using head.1
  obtain ⟨loans, shapes⟩ := frame before live ready.2.2.1
    (live.release ready member read release) after.2.2.1 valid
    (fun _ _ => ⟨release.preserves_read _, release.preserves_read _⟩)
    (by
      intro a obj path lookup
      obtain ⟨⟨later, found⟩, _⟩ := (whole.release_rest ready.2.1 release).2 a path
      obtain ⟨_, earlier, payload, _⟩ := release.shapesOf a later found
      cases Option.some.inj (earlier.symm.trans lookup)
      exact ⟨later, found, payload⟩)
  exact ⟨loans.restore (fun p h => (valid p h).2) after, shapes, loans⟩

/-- An application may consume the closure and its argument locals, but not the caller's
remaining roots. Their payloads justify using the borrowed fields after binding the result. -/
theorem applyClosure_erased
    {apply : CertiLean.Runtime.Value → List CertiLean.Runtime.Value → State → State →
      CertiLean.Runtime.Value → Prop}
    {consumed : List FVarId} {closure resultId : FVarId}
    {fn result : CertiLean.Runtime.Value} {values extra : List CertiLean.Runtime.Value}
    (before : BorrowedFrom links s) (ready : OwnedLocalsReady owned borrowed s true)
    (live : LiveSpines spines owned borrowed s)
    (keeps : ApplicationsKeepReady apply) (shapes : spines ≠ [] ∨ links ≠ [] → ApplicationsKeepFrameShapes apply)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : s.read closure = some fn) (reads : values.Perm (consumed.filterMap s.read ++ extra))
    (erased : ∀ value ∈ extra, value = .erased)
    (call : apply fn values s t result) (kept : ∀ x, t.read x = s.read x)
    (fresh : ∀ x ∈ rest, x.name ≠ resultId.name)
    (outside : ∀ p ∈ spines, p.1.name ≠ resultId.name)
    (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ rest ∧ p.1.name ≠ resultId.name) :
    OwnedLocalsReady (resultId :: rest) (links.map Prod.fst) (t.write resultId result) true ∧
    LiveSpines spines (resultId :: rest) (links.map Prod.fst) (t.write resultId result) := by
  have after := OwnedLocalsReady.applyClosure_erased keeps ready perm read reads erased
    call kept fresh
  by_cases need : spines ≠ [] ∨ links ≠ []
  case neg =>
    have none : spines = [] := Classical.byContradiction fun h => need (.inl h)
    have empty : links = [] := Classical.byContradiction fun h => need (.inr h)
    subst none empty
    exact ⟨after, fun _ _ member => nomatch member⟩
  have shapes := shapes need
  have args : ArgumentsReady (fn :: values ++ rest.filterMap s.read) s true := by
    refine ⟨?_, ready.2.1, ready.2.2.1, ready.2.2.2.1⟩
    -- Erased arguments are boxed scalars. Insert them without any heap ownership,
    -- then permute the arguments back to their actual call order.
    have unnamed : ∀ address, CertiLean.Runtime.Value.heap address ∉ extra :=
      fun _ member => nomatch erased _ member
    apply ReleaseReady.perm (ready.1.append_unnamed unnamed)
    have front := perm.filterMap s.read
    rw [List.filterMap_append, List.filterMap_cons_some read, List.cons_append] at front
    rw [List.cons_append]
    refine (front.append_left extra).trans (List.perm_middle.trans (List.Perm.cons _ ?_))
    rw [← List.append_assoc]
    exact (List.perm_append_comm.trans reads.symm).append_right _
  have still : ∀ x, x.name ≠ resultId.name → (t.write resultId result).read x = s.read x :=
    fun x ne => (State.read_write_of_name_ne _ _ _ _ ne).trans (kept x)
  obtain ⟨loans, survivors⟩ := frame before live ready.2.2.1
    (live.applyClosure_erased shapes ready perm read reads erased
      call kept (fun _ _ h => outside _ h)) after.2.2.1
    (fun p h => ⟨(valid p h).1, (valid p h).2.1⟩)
    (fun p h => ⟨still _ (valid p h).2.2, still _ (fresh _ (valid p h).2.1)⟩)
    (fun a obj path lookup => shapes call _ args a obj path lookup)
  exact ⟨loans.restore (fun p h => List.mem_cons_of_mem _ (valid p h).2.1) after, survivors⟩

/-- An application with only local arguments is the empty-erasure case. -/
theorem applyClosure
    {apply : CertiLean.Runtime.Value → List CertiLean.Runtime.Value → State → State →
      CertiLean.Runtime.Value → Prop}
    {consumed : List FVarId} {closure resultId : FVarId}
    {fn result : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
    (before : BorrowedFrom links s) (ready : OwnedLocalsReady owned borrowed s true)
    (live : LiveSpines spines owned borrowed s)
    (keeps : ApplicationsKeepReady apply) (shapes : spines ≠ [] ∨ links ≠ [] → ApplicationsKeepFrameShapes apply)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : s.read closure = some fn) (reads : consumed.filterMap s.read = values)
    (call : apply fn values s t result) (kept : ∀ x, t.read x = s.read x)
    (fresh : ∀ x ∈ rest, x.name ≠ resultId.name)
    (outside : ∀ p ∈ spines, p.1.name ≠ resultId.name)
    (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ rest ∧ p.1.name ≠ resultId.name) :
    OwnedLocalsReady (resultId :: rest) (links.map Prod.fst) (t.write resultId result) true ∧
    LiveSpines spines (resultId :: rest) (links.map Prod.fst) (t.write resultId result) :=
  before.applyClosure_erased (extra := []) ready live keeps shapes perm read
    (by simp [reads]) nofun call kept fresh outside valid

end BorrowedFrom
end CertiLean.CompCert.V318.Concrete.Runtime
