/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.TaggedList.Cells

/-!
# Reusing a list during a stateful pass

A pass takes a carry and a list. Each step emits one element and advances
the carry. On reaching the end it emits the last carry. The element and
carry may be any type represented by a tagged value. The step need not be a
comparison and need not preserve the elements.

The proofs below isolate the heap argument from the instruction sequence.
An owned pass can reuse cells. A pass over a shared input copies its spine
and leaves the caller's list intact. An outer fold may therefore borrow
the original list to drive successive passes over the same accumulator.
-/

@[expose] public section

namespace CertiLean.Source.Claim.TaggedList

open CertiLean.Runtime

/-- The execution relation of a pass, including the addresses of its input
and output spines. -/
abbrev Traverses (α : Type) :=
  State → α → List Address → State → List Address → Prop

/-- A loop consumes an accumulator and borrows a list to control iteration. -/
abbrev Iterates := State → List Address → List Address → State → List Address → Prop

/-- An entry consumes one list and returns one list. -/
abbrev Transforms := State → List Address → State → List Address → Prop

variable {α : Type} {index : α → Nat} {pass : α → List α → List α}
  {step : α → α → α × α} {run : Traverses α} {loop : Iterates} {entry : Transforms}

/-- Local proof rules for one recursive pass. The pure equations describe
its result. The remaining rules connect the two ownership paths to the
actual execution relation for the compiled body. -/
structure Sweep (index : α → Nat) (step : α → α → α × α)
    (pass : α → List α → List α) (run : Traverses α) : Prop where
  empty : ∀ a, pass a [] = [a]
  cons : ∀ a b xs, pass a (b :: xs) = (step a b).1 :: pass (step a b).2 xs
  start : ∀ s a, run s a [] (push s (index a) []) [s.next]
  reuse : ∀ {s t : State} {a b addr locs out},
    s.heap addr = some (cell 1 (index b) locs) →
    run s (step a b).2 locs t out →
    t.heap addr = some (cell 1 (index b) locs) →
    run s a (addr :: locs) (t.replaceObject addr (cell 1 (index (step a b).1) out)) (addr :: out)
  copy : ∀ {s u t : State} {a b addr locs out},
    s.heap addr = some (cell 2 (index b) locs) →
    Increment (root locs) 1 true false s (setRoot s 2 locs) →
    SynchronousRelease [.heap addr] (setRoot s 2 locs) [] u →
    run u (step a b).2 locs t out →
    run s a (addr :: locs) (push t (index (step a b).1) out) (t.next :: out)

/-- Local proof rules for the outer fold. Each iteration runs a pass on
the nonempty accumulator. The entry holds the original list until the end. -/
structure Repeat (index : α → Nat) (run : Traverses α)
    (loop : Iterates) (entry : Transforms) : Prop where
  stop : ∀ s locs, loop s locs [] s locs
  empty : ∀ {s t : State} {curr n head rest out},
    s.heap curr = some (cell n head rest) →
    loop s [] rest t out → loop s [] (curr :: rest) t out
  cons : ∀ {s u v t : State} {curr n head rest addr refs a locs mid out},
    s.heap curr = some (cell n head rest) →
    s.heap addr = some (cell refs (index a) locs) →
    Increment (root locs) 1 true false s (setRoot s 2 locs) →
    ReferenceDecrement (.heap addr) 1 false false (some 2) (setRoot s 2 locs) u →
    run u a locs v mid → loop v mid rest t out →
    loop s (addr :: locs) (curr :: rest) t out
  call : ∀ {s t u locs out},
    Increment (root locs) 1 true false s (setRoot s 2 locs) →
    loop (setRoot s 2 locs) locs locs t out →
    ReferenceDecrement (root locs) 1 true false none t u →
    entry s locs u out

/-- Apply the pass once, using the first element as its initial carry. -/
def round (pass : α → List α → List α) (ys : List α) (_ : α) : List α :=
  match ys with
  | [] => []
  | a :: rest => pass a rest

variable {s t : State} {locs out : List Address} {xs : List α}

/-- Pushing a fresh cell preserves every old address outside the original list. -/
private theorem after_push (frame : Frame s t locs) (head : Nat) (tail : List Address) :
    Frame s (push t head tail) locs := by
  refine ⟨Nat.le_succ_of_le frame.grows, ?_⟩
  intro a below away
  exact (Heap.insert_other _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le below frame.grows))).trans
    (frame.same a below away)

/-- A pass on an owned spine reuses each original cell and allocates the final
singleton. No earlier addresses outside the list are touched. -/
theorem Sweep.owned (rules : Sweep index step pass run) (cells : Cells index s 1 xs locs) (a : α) :
    ∃ t out, run s a locs t out ∧ Cells index t 1 (pass a xs) out ∧
      Within s locs out ∧ Frame s t locs := by
  induction xs generalizing s locs a with
  | nil =>
    cases cells
    rw [rules.empty]
    refine ⟨_, _, rules.start s a, Cells.push .nil a, ?_,
      after_push ⟨Nat.le_refl _, fun _ _ _ => rfl⟩ _ _⟩
    simp [Within]
  | cons b xs ih =>
    cases cells with
    | @cons _ _ rest addr _ found below apart tail =>
      let first := (step a b).1
      let carry := (step a b).2
      obtain ⟨t, out, run, result, confined, frame⟩ := ih tail carry
      have available : addr ∉ out := fun mem =>
        (confined addr mem).elim apart (Nat.not_le_of_lt below)
      have saved := (frame.same addr below apart).trans found
      rw [rules.cons]
      refine ⟨_, _, ?_, result.reuse first (Nat.lt_of_lt_of_le below frame.grows) available,
        ?_, frame.grows, ?_⟩
      · exact rules.reuse found run saved
      · intro p mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact .inl List.mem_cons_self
        · exact (confined p h).imp (List.mem_cons_of_mem _) id
      · intro p lt away
        simp only [List.mem_cons, not_or] at away
        exact (Heap.insert_other _ _ _ _ away.1).trans (frame.same p lt away.2)

/-- One reference belongs to the caller and the second to the pass. The
compiler copies the spine, preserving the caller's list even through nested
tail increments. Every result cell is newly allocated. -/
theorem Sweep.shared (rules : Sweep index step pass run) (cells : Cells index s 2 xs locs) (a : α) :
    ∃ t out, run s a locs t out ∧ Cells index t 1 (pass a xs) out ∧
      (∀ p ∈ out, s.next ≤ p) ∧ Cells index t 1 xs locs ∧ Frame s t locs := by
  induction xs generalizing s locs a with
  | nil =>
    cases cells
    rw [rules.empty]
    refine ⟨_, _, rules.start s a, Cells.push .nil a, ?_, .nil,
      after_push ⟨Nat.le_refl _, fun _ _ _ => rfl⟩ _ _⟩
    simp
  | cons b xs ih =>
    cases cells with
    | @cons _ _ rest addr _ found below apart tail =>
      let first := (step a b).1
      let carry := (step a b).2
      obtain ⟨u, release, saved, shared, next, frame⟩ := tail.shared found apart
      obtain ⟨t, out, run, result, fresh, old, kept⟩ := ih shared carry
      have before : addr < u.next := next.symm ▸ below
      have cons : Cells index t 1 (b :: xs) (addr :: rest) :=
        .cons ((kept.same addr before apart).trans saved)
          (Nat.lt_of_lt_of_le before kept.grows) apart old
      have whole := frame.trans (fun _ h => .inl (List.mem_cons_of_mem _ h)) kept
      rw [rules.cons]
      refine ⟨_, _, ?_, result.push first, ?_, ?_, after_push whole _ _⟩
      · exact rules.copy found tail.inc release run
      · intro p mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact whole.grows
        · exact Nat.le_trans frame.grows (fresh p h)
      · exact cons.move (Nat.le_succ _) (fun _ h =>
          Heap.insert_other _ _ _ _ (Nat.ne_of_lt (cons.validAddress _ h)))

variable {fuel : List α} {ticks next : List Address}

/-- Composing a second transformation adds only fresh addresses. -/
private theorem compose (first : Within s locs out) (grows : s.next ≤ t.next)
    (second : Within t out next) : Within s locs next := by
  intro a m
  exact (second a m).elim (first a) (fun fresh => .inr (Nat.le_trans grows fresh))

/-- A list disjoint from an operation's input survives updates to the input
and allocations above the frontier. -/
private theorem preserve (cells : Cells index s 1 fuel ticks) (apart : ∀ a ∈ ticks, a ∉ locs)
    (frame : Frame s t locs) (confined : Within s locs out) :
    Cells index t 1 fuel ticks ∧ ∀ a ∈ ticks, a ∉ out := by
  refine ⟨cells.move frame.grows (fun a m =>
    frame.same a (cells.validAddress _ m) (apart a m)), ?_⟩
  intro a m inOut
  exact (confined a inOut).elim (apart a m) (Nat.not_le_of_lt (cells.validAddress _ m))

/-- With a separate borrowed list as fuel, the emitted fold performs all
remaining passes, preserving every old address outside the accumulator. -/
theorem Repeat.owned (fold : Repeat index run loop entry) (rules : Sweep index step pass run)
    (current : Cells index s 1 xs locs) (borrow : Cells index s 1 fuel ticks)
    (apart : ∀ a ∈ ticks, a ∉ locs) :
    ∃ t out, loop s locs ticks t out ∧ Cells index t 1 (fuel.foldl (round pass) xs) out ∧
      Frame s t locs ∧ Within s locs out := by
  induction fuel generalizing xs s locs ticks with
  | nil =>
    cases borrow
    exact ⟨s, locs, fold.stop s locs, current,
      ⟨Nat.le_refl _, fun _ _ _ => rfl⟩, fun _ h => .inl h⟩
  | cons w fuel ih =>
    cases borrow with
    | @cons _ _ rest _ _ step _ _ borrowed =>
      cases current with
      | nil =>
        obtain ⟨t, out, run, result, frame, confined⟩ :=
          ih .nil borrowed (fun a mem => apart a (List.mem_cons_of_mem _ mem))
        exact ⟨t, out, fold.empty step run, result, frame, confined⟩
      | @cons _ a tail addr ys found _ free cells =>
        obtain ⟨u, dec, ready, _, dropped⟩ := cells.exclusive found free
        obtain ⟨v, mid, sweep, result, confined, swept⟩ := rules.owned ready a
        have subset : Within s (addr :: tail) tail := fun _ m => .inl (List.mem_cons_of_mem _ m)
        have frame := dropped.trans subset swept
        have footprint := compose subset dropped.grows confined
        obtain ⟨remaining, disjoint⟩ := preserve borrowed
          (fun i m => apart i (List.mem_cons_of_mem _ m)) frame footprint
        obtain ⟨t, out, loop, final, kept, restricted⟩ := ih result remaining disjoint
        exact ⟨t, out, fold.cons step found cells.inc dec sweep loop, final,
          frame.trans footprint kept, compose footprint frame.grows restricted⟩

/-- The first iteration starts with an alias. Keeping the input for fuel
forces the shared path. The recursive call can then use the disjoint loop. -/
theorem Repeat.shared (fold : Repeat index run loop entry) (rules : Sweep index step pass run)
    (cells : Cells index s 2 xs locs) :
    ∃ t out, loop s locs locs t out ∧ Cells index t 1 (xs.foldl (round pass) xs) out ∧
      Cells index t 1 xs locs ∧ ∀ a ∈ locs, a ∉ out := by
  cases cells with
  | nil => exact ⟨_, _, fold.stop _ _, .nil, .nil, by simp⟩
  | @cons _ a tail addr ys found below apart rest =>
    obtain ⟨u, released, saved, ready, next, _⟩ := rest.shared found apart
    have still := (setRoot_other s 2 apart).trans found
    have dec : ReferenceDecrement (.heap addr) 1 false false (some 2)
        (setRoot s 2 tail) u := .knownShared rfl still rfl released
    obtain ⟨v, mid, sweep, result, fresh, fuel, frame⟩ := rules.shared ready a
    have before : addr < u.next := next.symm ▸ below
    have original : Cells index v 1 (a :: ys) (addr :: tail) :=
      .cons ((frame.same addr before apart).trans saved)
        (Nat.lt_of_lt_of_le before frame.grows) apart fuel
    have separate : ∀ i ∈ addr :: tail, i ∉ mid := by
      intro i old new
      have small : i < u.next := by
        rcases List.mem_cons.mp old with rfl | m
        · exact before
        · exact ready.validAddress _ m
      exact Nat.not_le_of_lt small (fresh i new)
    obtain ⟨t, out, loop, sorted, kept, confined⟩ :=
      fold.owned rules result fuel (fun i m => separate i (List.mem_cons_of_mem _ m))
    obtain ⟨old, disjoint⟩ := preserve original separate kept confined
    exact ⟨t, out, fold.cons found found rest.inc dec sweep loop, sorted, old, disjoint⟩

/-- The actual compiled entry implements the repeated pass with all
its reference operations, including release of the borrowed input spine. -/
theorem Repeat.exec (fold : Repeat index run loop entry) (rules : Sweep index step pass run)
    (cells : Cells index s 1 xs locs) :
    ∃ t out, entry s locs t out ∧
      Cells index t 1 (xs.foldl (round pass) xs) out := by
  obtain ⟨t, out, loop, sorted, original, disjoint⟩ := fold.shared rules (cells.setRoot 2)
  cases locs with
  | nil => exact ⟨t, out, fold.call cells.inc loop (.taggedChecked _ _ rfl _), sorted⟩
  | cons addr tail =>
    obtain ⟨u, release, frame⟩ := original.release
    refine ⟨u, out, fold.call cells.inc loop (.genericHeap rfl release), ?_⟩
    exact sorted.move frame.grows fun a mem =>
      frame.same a (sorted.validAddress _ mem) (fun old => disjoint a old mem)

end CertiLean.Source.Claim.TaggedList
