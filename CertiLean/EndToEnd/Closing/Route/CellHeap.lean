/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NameBytes
public import CertiLean.Source.Model

/-! # Representations of the source state for the replay of initializers

The heap and the locals of a source state are functions, so that a lookup in the kernel walks through
every update since the start. A replay therefore runs on a representation of the state (`Stored`): the
state itself, or a state that keeps its changed objects in a search tree (`Cached`). Each step is a step of
the source state. The representation takes over its result at the addresses that the step can change
(`Local`).
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime
open CertiLean.Source (Model.enter Model.leave)

/-- A step from `s` to `t` that keeps the locals and changes no old object except at the addresses
`changed`. It may allocate the addresses between the two frontiers. -/
structure Local (changed : List Address) (s t : State) : Prop where
  locals : t.locals = s.locals
  grows : s.next ≤ t.next
  same : ∀ a, a ∉ changed → a < s.next ∨ t.next ≤ a → t.heap a = s.heap a

namespace Local

variable {changed more : List Address} {s t u : State} {a : Address}

/-- A step that keeps the state is local. -/
theorem refl (changed : List Address) (s : State) : Local changed s s :=
  ⟨rfl, Nat.le_refl _, fun _ _ _ => rfl⟩

/-- The list of changed addresses is an upper bound. -/
theorem mono (h : Local changed s t) (sub : changed ⊆ more) : Local more s t :=
  ⟨h.locals, h.grows, fun a out => h.same a fun mem => out (sub mem)⟩

/-- Two steps in sequence are local at the addresses of both. -/
theorem trans (h : Local changed s t) (g : Local changed t u) : Local changed s u :=
  ⟨g.locals.trans h.locals, Nat.le_trans h.grows g.grows, fun a out range =>
    (g.same a out (range.imp_left fun lt => Nat.lt_of_lt_of_le lt h.grows)).trans
      (h.same a out (range.imp_right fun le => Nat.le_trans g.grows le))⟩

/-- A step that gives another object to one address, either a changed one or one allocated on the way. -/
theorem replaceObject (h : Local changed s t) (at_ : a ∈ changed ∨ s.next ≤ a ∧ a < t.next)
    (o : HeapObject) : Local changed s (t.replaceObject a o) :=
  ⟨h.locals, h.grows, fun b out range => by
    have ne : b ≠ a := by
      rintro rfl
      rcases at_ with mem | ⟨old, new⟩
      · exact out mem
      · rcases range with lt | le
        · exact Nat.not_lt.mpr old lt
        · exact Nat.not_lt.mpr le new
    exact (Heap.insert_other _ _ _ _ ne).trans (h.same b out range)⟩

/-- A step that frees a changed address. -/
theorem eraseObject (h : Local changed s t) (mem : a ∈ changed) : Local changed s (t.eraseObject a) :=
  ⟨h.locals, h.grows, fun b out range => by
    have ne : b ≠ a := by rintro rfl; exact out mem
    refine Eq.trans ?_ (h.same b out range)
    simp [State.eraseObject, Heap.erase, ne]⟩

/-- A step that allocates at the frontier. -/
theorem allocate (h : Local changed s t) (o : HeapObject) : Local changed s (t.allocate o).1 :=
  ⟨h.locals, Nat.le_succ_of_le h.grows, fun b out range => by
    have ne : b ≠ t.next := by
      rintro rfl
      rcases range with lt | le
      · exact Nat.not_lt.mpr h.grows lt
      · exact Nat.not_succ_le_self _ le
    exact (Heap.insert_other _ _ _ _ ne).trans
      (h.same b out (range.imp_right fun le => Nat.le_of_succ_le le))⟩

end Local

/-- A representation of the source state on which a replay runs. -/
class Stored (σ : Type) where
  /-- The represented source state. -/
  view : σ → State
  /-- Take over the result of a local step at the addresses that it can change. -/
  adopt : σ → List Address → State → σ
  /-- Bind a local. -/
  write : σ → FVarId → Value → σ
  /-- Start a frame without locals. -/
  enter : σ → σ
  /-- Return to the locals of the first state with the heap of the second one. -/
  leave : σ → σ → σ
  /-- Evaluate the state once before it is used. -/
  force {α : Type} : σ → (σ → α) → α
  view_adopt : ∀ {s changed t}, Local changed (view s) t → view (adopt s changed t) = t
  view_write : ∀ s x v, view (write s x v) = (view s).write x v
  view_enter : ∀ s, view (enter s) = Model.enter (view s)
  view_leave : ∀ s t, view (leave s t) = Model.leave (view s) (view t)
  force_eq : ∀ {α : Type} s (k : σ → α), force s k = k s

/-- The source state represents itself. -/
instance : Stored State where
  view s := s
  adopt _ _ t := t
  write := State.write
  enter := Model.enter
  leave := Model.leave
  force s k := k s
  view_adopt _ := rfl
  view_write _ _ _ := rfl
  view_enter _ := rfl
  view_leave _ _ := rfl
  force_eq _ _ := rfl

/-- The source state is the state that it represents. -/
@[simp]
theorem view_state (s : State) : Stored.view s = s := rfl

/-- Evaluate the address or the number of a value once before the value is used. -/
def settle {α : Type} (v : Value) (k : Value → α) : α :=
  match v with
  | .heap 0 => k (.heap 0)
  | .heap (a + 1) => k (.heap a.succ)
  | .tagged 0 => k (.tagged 0)
  | .tagged (n + 1) => k (.tagged n.succ)
  | .scalar c => k (.scalar c)

/-- Settling a value changes the evaluation only. -/
theorem settle_eq {α : Type} (v : Value) (k : Value → α) : settle v k = k v := by
  unfold settle
  split <;> rfl

/-- A search tree over the natural numbers: `0` at the root, the odd numbers on the left and the other
even ones on the right. The functions on it use the recursor, which the kernel evaluates in one step
for each level. -/
inductive Tree (α : Type) where
  | leaf
  | node (entry : Option α) (odd even : Tree α)

namespace Tree

variable {α β : Type}

/-- The entry at a number. -/
noncomputable def find (t : Tree α) : Nat → Option α :=
  t.rec (fun _ => none) fun entry _ _ odd even a =>
    Bool.rec (Bool.rec (even (Nat.sub (Nat.div a 2) 1)) (odd (Nat.div a 2)) (Nat.beq (Nat.mod a 2) 1))
      entry (Nat.beq a 0)

/-- The tree with one entry. The first number bounds the depth. -/
noncomputable def path (x : α) (depth : Nat) : Nat → Tree α :=
  depth.rec (fun _ => .leaf) fun _ deeper a =>
    Bool.rec
      (Bool.rec (.node none .leaf (deeper (Nat.sub (Nat.div a 2) 1)))
        (.node none (deeper (Nat.div a 2)) .leaf) (Nat.beq (Nat.mod a 2) 1))
      (.node (some x) .leaf .leaf) (Nat.beq a 0)

/-- Set the entry at a number. -/
noncomputable def set (t : Tree α) (x : α) : Nat → Tree α :=
  t.rec (fun a => path x (Nat.succ a) a) fun entry l r odd even a =>
    Bool.rec
      (Bool.rec (.node entry l (even (Nat.sub (Nat.div a 2) 1))) (.node entry (odd (Nat.div a 2)) r)
        (Nat.beq (Nat.mod a 2) 1))
      (.node (some x) l r) (Nat.beq a 0)

/-- Continue with the evaluated root. -/
noncomputable def force (t : Tree α) (k : Tree α → β) : β :=
  t.rec (k .leaf) fun entry l r _ _ => k (.node entry l r)

/-- Forcing changes the evaluation only. -/
theorem force_eq (t : Tree α) (k : Tree α → β) : t.force k = k t := by
  cases t <;> rfl

/-- Every number is at the root, on the left or on the right. -/
private theorem position (a : Nat) : a = 0 ∨ (∃ i, a = 2 * i + 1) ∨ ∃ i, a = 2 * i + 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with even | odd
  · cases a with
    | zero => exact .inl rfl
    | succ a => exact .inr (.inr ⟨a / 2, by omega⟩)
  · exact .inr (.inl ⟨a / 2, by omega⟩)

/-- The three tests of a number on the left. -/
private theorem oddTests (i : Nat) :
    Nat.beq (2 * i + 1) 0 = false ∧ Nat.beq (Nat.mod (2 * i + 1) 2) 1 = true ∧
      Nat.div (2 * i + 1) 2 = i := by
  refine ⟨rfl, ?_, ?_⟩
  · have odd : Nat.mod (2 * i + 1) 2 = 1 := by show (2 * i + 1) % 2 = 1; omega
    rw [odd]
    rfl
  · show (2 * i + 1) / 2 = i
    omega

/-- The three tests of a number on the right. -/
private theorem evenTests (i : Nat) :
    Nat.beq (2 * i + 2) 0 = false ∧ Nat.beq (Nat.mod (2 * i + 2) 2) 1 = false ∧
      Nat.sub (Nat.div (2 * i + 2) 2) 1 = i := by
  refine ⟨rfl, ?_, ?_⟩
  · have even : Nat.mod (2 * i + 2) 2 = 0 := by show (2 * i + 2) % 2 = 0; omega
    rw [even]
    rfl
  · show (2 * i + 2) / 2 - 1 = i
    omega

variable {entry : Option α} {l r : Tree α} {x : α} {i depth : Nat}

private theorem find_zero : (node entry l r).find 0 = entry := rfl

private theorem find_odd : (node entry l r).find (2 * i + 1) = l.find i := by
  obtain ⟨zero, odd, half⟩ := oddTests i
  simp only [find, zero, odd, half]

private theorem find_even : (node entry l r).find (2 * i + 2) = r.find i := by
  obtain ⟨zero, odd, half⟩ := evenTests i
  simp only [find, zero, odd, half]

private theorem set_zero : (node entry l r).set x 0 = node (some x) l r := rfl

private theorem set_odd : (node entry l r).set x (2 * i + 1) = node entry (l.set x i) r := by
  obtain ⟨zero, odd, half⟩ := oddTests i
  simp only [set, zero, odd, half]

private theorem set_even : (node entry l r).set x (2 * i + 2) = node entry l (r.set x i) := by
  obtain ⟨zero, odd, half⟩ := evenTests i
  simp only [set, zero, odd, half]

private theorem path_zero : path x (depth + 1) 0 = node (some x) .leaf .leaf := rfl

private theorem path_odd : path x (depth + 1) (2 * i + 1) = node none (path x depth i) .leaf := by
  obtain ⟨zero, odd, half⟩ := oddTests i
  simp only [path, zero, odd, half]

private theorem path_even : path x (depth + 1) (2 * i + 2) = node none .leaf (path x depth i) := by
  obtain ⟨zero, odd, half⟩ := evenTests i
  simp only [path, zero, odd, half]

/-- A sufficiently deep path has exactly one entry. -/
private theorem find_path {a : Nat} (deep : a < depth) (b : Nat) :
    (path x depth a).find b = if b = a then some x else none := by
  induction depth generalizing a b with
  | zero => exact absurd deep (Nat.not_lt_zero _)
  | succ depth ih =>
    rcases position a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases position b with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [path_zero, path_odd, path_even, find_zero, find_odd, find_even]
    all_goals first
      | (rw [ih (by omega)]; congr 1; simp only [eq_iff_iff]; omega)
      | (rw [ite_eq_right (by omega)]; rfl)
      | rfl

/-- Test the entries below a bound. A key in the left subtree represents an
odd address, and a key on the right a positive even address. Missing entries
are left for the base heap. -/
def allBelow (test : α → Bool) : Tree α → Nat → Bool
  | .leaf, _ => true
  | .node _ _ _, 0 => true
  | .node entry l r, n + 1 =>
    entry.all test && allBelow test l ((n + 1) / 2) && allBelow test r (n / 2)

/-- The two subtree bounds cover precisely the keys less than the given bound. -/
theorem allBelow_iff (test : α → Bool) (t : Tree α) (n : Nat) :
    t.allBelow test n = true ↔ ∀ a, a < n → (t.find a).all test = true := by
  induction t generalizing n with
  | leaf => exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  | node entry l r hl hr =>
    cases n with
    | zero => exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ => rfl⟩
    | succ n =>
      rw [allBelow, Bool.and_eq_true, Bool.and_eq_true, hl, hr]
      constructor
      · rintro ⟨⟨root, left⟩, right⟩ a lt
        rcases position a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact root
        · rw [find_odd]
          exact left i (by omega)
        · rw [find_even]
          exact right i (by omega)
      · intro checked
        refine ⟨⟨checked 0 (Nat.zero_lt_succ _), fun i lt => ?_⟩, fun i lt => ?_⟩
        · rw [← find_odd (entry := entry) (r := r)]
          exact checked _ (by omega)
        · rw [← find_even (entry := entry) (l := l)]
          exact checked _ (by omega)

/-- A read after a write. -/
theorem find_set (t : Tree α) (x : α) (a b : Nat) :
    (t.set x a).find b = if b = a then some x else t.find b := by
  induction t generalizing a b with
  | leaf => exact find_path (Nat.lt_succ_self a) b
  | node entry l r left right =>
    rcases position a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases position b with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [set_zero, set_odd, set_even, find_zero, find_odd, find_even]
    all_goals first
      | (rw [left]; congr 1; simp only [eq_iff_iff]; omega)
      | (rw [right]; congr 1; simp only [eq_iff_iff]; omega)
      | rw [ite_eq_right (by omega)]
      | rfl

/-- Set the entries at a list of numbers to the values of a function. Each value is evaluated once. -/
noncomputable def setAll (f : Nat → Option β) (as : List Nat) : Tree (Option β) → Tree (Option β) :=
  as.rec (fun t => t) fun a _ rest t =>
    (f a).rec (rest (t.set none a)) fun x => rest (t.set (some x) a)

/-- A read after setting a list of entries. -/
theorem find_setAll (f : Nat → Option β) (as : List Nat) (t : Tree (Option β)) (b : Nat) :
    (t.setAll f as).find b = if b ∈ as then some (f b) else t.find b := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih =>
    have step : t.setAll f (a :: as) = (t.set (f a) a).setAll f as := by
      show Option.rec (motive := fun _ => Tree (Option β)) ((t.set none a).setAll f as)
        (fun x => (t.set (some x) a).setAll f as) (f a) = _
      cases f a <;> rfl
    rw [step, ih, find_set]
    by_cases mem : b ∈ as
    · simp [mem]
    · by_cases same : b = a
      · subst same
        simp [mem]
      · simp [mem, same]

end Tree

/-- A source state with the objects changed since `base` in a search tree. -/
structure Cached where
  locals : FVarId → Option Value
  base : Heap
  tree : Tree (Option HeapObject)
  next : Address

namespace Cached

/-- The object at an address, from the tree when it has an entry. -/
noncomputable def look (s : Cached) (a : Address) : Option HeapObject :=
  (s.tree.find a).rec (s.base a) fun o => o

/-- The represented source state. -/
noncomputable def view (s : Cached) : State := ⟨s.locals, s.look, s.next⟩

/-- Every source state is represented without any entry in the tree. -/
def ofState (s : State) : Cached := ⟨s.locals, s.heap, .leaf, s.next⟩

/-- The representation of a state gives the state. -/
@[simp]
theorem view_ofState (s : State) : (ofState s).view = s := rfl

/-- Enter changed and fresh objects. Destructuring the state keeps `base` shared
across steps instead of projecting it from every intermediate state. -/
noncomputable def adopt (s : Cached) (changed : List Address) (t : State) : Cached :=
  s.rec fun locals base tree next =>
    ⟨locals, base, (tree.setAll t.heap changed).setAll t.heap
      (List.range' next (Nat.sub t.next next)), t.next⟩

/-- The representation of the unchanged fields is shared across updates. -/
private theorem adopt_eq (s : Cached) (changed : List Address) (t : State) :
    s.adopt changed t = ⟨s.locals, s.base, (s.tree.setAll t.heap changed).setAll t.heap
      (List.range' s.next (Nat.sub t.next s.next)), t.next⟩ := by
  cases s
  rfl

/-- The entries of a local step give its whole heap. -/
theorem view_adopt {s : Cached} {changed : List Address} {t : State}
    (step : Local changed s.view t) : (s.adopt changed t).view = t := by
  rw [adopt_eq]
  obtain ⟨locals, heap, next⟩ := t
  have kept : locals = s.locals := step.locals
  subst kept
  refine congrArg (fun h => State.mk s.locals h next) (funext fun a => ?_)
  show Option.rec (motive := fun _ => Option HeapObject) (s.base a) (fun o => o)
    ((Tree.setAll _ _ _).find a) = _
  rw [Tree.find_setAll, Tree.find_setAll]
  by_cases new : a ∈ List.range' s.next (Nat.sub next s.next)
  · rw [ite_eq_left new]
  rw [ite_eq_right new]
  by_cases mem : a ∈ changed
  · rw [ite_eq_left mem]
  rw [ite_eq_right mem]
  refine (step.same a mem ?_).symm
  refine (Nat.lt_or_ge a s.next).imp_right fun old => Nat.le_of_not_lt fun lt => new ?_
  refine List.mem_range'_1.mpr ⟨old, ?_⟩
  have sum : s.next + (next - s.next) = next := Nat.add_sub_cancel' step.grows
  exact Nat.lt_of_lt_of_eq lt sum.symm

/-- Bind a local. The kernel caches each comparison of two names. -/
noncomputable def write (s : Cached) (x : FVarId) (v : Value) : Cached :=
  s.rec fun locals base tree next =>
    ⟨fun y => Bool.rec (locals y) (some v) (EmitC.Utf8.Name.bytesEq y.name x.name),
      base, tree, next⟩

/-- Only the binding changes. -/
private theorem write_eq (s : Cached) (x : FVarId) (v : Value) :
    s.write x v = ⟨fun y => Bool.rec (s.locals y) (some v)
      (EmitC.Utf8.Name.bytesEq y.name x.name), s.base, s.tree, s.next⟩ := by
  cases s
  rfl

/-- The write of the representation is the write of the source state. -/
theorem view_write (s : Cached) (x : FVarId) (v : Value) : (s.write x v).view = s.view.write x v := by
  rw [write_eq]
  refine congrArg (fun l => State.mk l s.look s.next) (funext fun y => ?_)
  refine Eq.trans ?_ (State.read_write s.view x y v).symm
  show Bool.rec (motive := fun _ => Option Value) (s.locals y) (some v) _ = _
  cases same : EmitC.Utf8.Name.bytesEq y.name x.name with
  | true => exact (ite_eq_left (EmitC.Utf8.Name.bytesEq_iff.mp same)).symm
  | false =>
    refine (ite_eq_right fun eq => ?_).symm
    rw [EmitC.Utf8.Name.bytesEq_iff.mpr eq] at same
    contradiction

/-- Evaluate the root of the tree and the frontier before the state is used. -/
noncomputable def force {α : Type} (s : Cached) (k : Cached → α) : α :=
  s.rec fun locals base tree next =>
    tree.force fun tree => next.rec (k ⟨locals, base, tree, 0⟩) fun n _ => k ⟨locals, base, tree, n.succ⟩

/-- Forcing changes the evaluation only. -/
theorem force_eq {α : Type} (s : Cached) (k : Cached → α) : s.force k = k s := by
  obtain ⟨locals, base, tree, next⟩ := s
  show tree.force (fun tree => Nat.rec (motive := fun _ => α) (k ⟨locals, base, tree, 0⟩)
    (fun n _ => k ⟨locals, base, tree, n.succ⟩) next) = _
  rw [Tree.force_eq]
  cases next <;> rfl

end Cached

/-- Replay on the search tree. -/
noncomputable instance : Stored Cached where
  view := Cached.view
  adopt := Cached.adopt
  write := Cached.write
  enter s := s.rec fun _ base tree next => ⟨fun _ => none, base, tree, next⟩
  leave s t := t.rec fun _ base tree next => ⟨s.locals, base, tree, next⟩
  force := Cached.force
  view_adopt := Cached.view_adopt
  view_write := Cached.view_write
  view_enter s := by
    cases s
    rfl
  view_leave _ t := by
    cases t
    rfl
  force_eq := Cached.force_eq

end CertiLean.EndToEnd.CellReplay
