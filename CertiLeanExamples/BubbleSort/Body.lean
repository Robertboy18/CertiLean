/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLeanExamples.BubbleSort
public import CertiLean.Tactic.Certify.Route.ListEntry
import all CertiLeanExamples.BubbleSort

/-!
# The instructions emitted for the two recursive loops

These local proofs connect the actual bodies to the reusable rules for a
stateful pass and a fold. Each comparison has two outcomes. An exclusive
cell is reusable and a shared cell must be copied.
-/

@[expose] public section

namespace CertiLean.Examples.BubbleSort.Execution

open Lean Lean.Compiler.LCNF CertiLean.Runtime EndToEnd Source.Claim.TaggedList
open bubbleSort.certified.callee

/-- The actual recursive pass recorded as part of the sorting program. -/
noncomputable abbrev pass :=
  bubbleSort.certified.callee.CertiLean.Examples.BubbleSort.bubblePass.input

/-- The specialized fold emitted by the compiler. -/
noncomputable abbrev fold :=
  bubbleSort.certified.callee.List.foldl._at_.CertiLean.Examples.BubbleSort.bubbleSort.spec_0.input

/-- The declarations visible to recursive calls. -/
noncomputable abbrev program :=
  [bubbleSort.certified.input, fold, pass].map Closing.Input.declaration

/-- Source semantics of the counted certificate, including calls back into this program. -/
noncomputable abbrev prims := Source.Model.prims.closeCalls program

/-- Enter the pass with the scalar carry followed by the list. -/
abbrev Pass (s : State) (carry : UInt32) (locs : List Address) (t : State) (out : List Address) :=
  pass.BodyRun prims s [.scalar (.uint32 carry), root locs] t (root out)

/-- The generated `List.cons` allocates precisely the cell used by `Cells`. -/
theorem allocate_cons (s : State) (x : Nat) (locs : List Address) :
    ConstructorAllocation { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
      [.tagged x, root locs] s (push s x locs) (.heap s.next) := by
  exact Eq.refl (push s x locs, Value.heap s.next)

/-- The pass always constructs a singleton when called on nil. -/
theorem pass_nil (s : State) (carry : UInt32) :
    Pass s carry [] (push s carry.toNat []) [s.next] := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨rfl, ?_, ?_, ?_⟩
  · refine .cases rfl rfl rfl ?_
    refine .letStep (.box rfl .uint32) ?_
    refine .letStep (.constructor (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (allocate_cons _ carry.toNat [])) ?_
    exact .return rfl
  · rfl
  · rfl

/-- Recover the exact unboxed UInt32 head without changing memory. -/
private theorem unbox (s : State) (x : UInt32) :
    UnboxEvaluation .little ImpureType.uint32 (.tagged x.toNat) s s (.scalar (.uint32 x)) := by
  simpa using (UnboxEvaluation.uint32 (byteOrder := .little) (state := s) (payload := x.toNat))

/-- A comparison invokes the standard UInt32 primitive on the actual two words. -/
private theorem compare (s : State) (a b : UInt32) :
    prims.call ``UInt32.decLt [.scalar (.uint32 b), .scalar (.uint32 a)] s s
      (Source.Model.boolVal (decide (b < a))) :=
  Source.closedCall_prim (Source.Model.Prim.row rfl)

/-- The pass declaration belongs to the certified environment. -/
theorem pass_mem : pass.declaration ∈ program := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The compiler's saved body is exactly the one evaluated here. -/
theorem pass_body : pass.declaration.value = .code pass.code := by kernel_rfl

variable {s t : State} {a b : UInt32} {addr : Address} {locs out : List Address}

/-- Output the smaller element and carry the larger one into the next comparison. -/
def exchange (a b : UInt32) := if b < a then (b, a) else (a, b)

/-- Reuse the cell for the smaller value. The compiler saves a write when
the cell already holds that value. -/
theorem pass_reuse (found : s.heap addr = some (cell 1 b.toNat locs))
    (rec : Pass s (exchange a b).2 locs t out) (saved : t.heap addr = some (cell 1 b.toNat locs)) :
    Pass s a (addr :: locs) (t.replaceObject addr (cell 1 (exchange a b).1.toNat out)) (addr :: out) := by
  have lt (st : State) := compare st a b
  by_cases h : b < a
  all_goals
    simp [exchange, h] at rec ⊢
    simp [h] at lt
    apply Exists.intro
    apply Exists.intro
    refine ⟨rfl, ?_, ?_, ?_⟩
    refine .cases rfl (congrArg (Option.map _) found) rfl ?_
    refine .letStep (.objectProjection rfl (.constructor found rfl rfl)) ?_
    refine .letStep (.objectProjection rfl (.constructor found rfl rfl)) ?_
    refine .joinPoint ?_
    refine .letStep (.isShared rfl (.heap found)) ?_
    refine .cases rfl rfl rfl ?_
    refine .jump rfl (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl ?_
    refine .letStep (.unbox rfl (unbox _ b)) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) (lt _)) ?_
    refine .cases rfl rfl rfl ?_
  · refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (rec.call pass_mem pass_body _ rfl rfl)) ?_
    refine .joinPoint ?_
    refine .cases rfl rfl rfl ?_
    refine .objectSet rfl (.fvar rfl) (.constructor saved rfl (Nat.lt_succ_self 1) (root_object out)) ?_
    refine .jump rfl (.cons (.fvar rfl) .nil) rfl ?_
    exact .return rfl
  · rfl
  · rfl
  · refine .letStep (.unbox rfl (unbox _ b)) ?_
    refine .decrement rfl (.taggedChecked _ _ rfl _) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (rec.call pass_mem pass_body _ rfl rfl)) ?_
    refine .letStep (.box rfl .uint32) ?_
    refine .joinPoint ?_
    refine .cases rfl rfl rfl ?_
    refine .objectSet rfl (.fvar rfl) (.constructor saved rfl (Nat.lt_succ_self 1) (root_object out)) ?_
    have stored : (t.replaceObject addr (cell 1 b.toNat out)).heap addr =
        some (cell 1 b.toNat out) := Heap.insert_self ..
    refine .objectSet rfl (.fvar rfl) (.constructor stored rfl (Nat.zero_lt_succ 1) trivial) ?_
    refine .jump rfl (.cons (.fvar rfl) .nil) rfl ?_
    exact .return rfl
  · have effect := congrArg State.heap (State.replaceObject_replaceObject t addr
      (cell 1 b.toNat out) (cell 1 a.toNat out))
    exact effect
  · rfl

/-- A shared input remains available to the caller. Store the smaller value
in a fresh cell and pass the larger one into the recursive call. -/
theorem pass_copy {u : State} (found : s.heap addr = some (cell 2 b.toNat locs))
    (inc : Increment (root locs) 1 true false s (setRoot s 2 locs))
    (release : SynchronousRelease [.heap addr] (setRoot s 2 locs) [] u)
    (rec : Pass u (exchange a b).2 locs t out) :
    Pass s a (addr :: locs) (push t (exchange a b).1.toNat out) (t.next :: out) := by
  have dec : ReferenceDecrement (.heap addr) 1 true false none (setRoot s 2 locs) u :=
    .genericHeap rfl release
  have lt (st : State) := compare st a b
  by_cases h : b < a
  all_goals
    simp [exchange, h] at rec ⊢
    simp [h] at lt
    apply Exists.intro
    apply Exists.intro
    refine ⟨rfl, ?_, ?_, ?_⟩
    refine .cases rfl (congrArg (Option.map _) found) rfl ?_
    refine .letStep (.objectProjection rfl (.constructor found rfl rfl)) ?_
    refine .letStep (.objectProjection rfl (.constructor found rfl rfl)) ?_
    refine .joinPoint ?_
    refine .letStep (.isShared rfl (.heap found)) ?_
    refine .cases rfl rfl rfl ?_
    refine .increment rfl (inc.inFrame _ rfl rfl) ?_
    refine .increment rfl (.taggedChecked ..) ?_
    refine .decrement rfl (dec.inFrame _ rfl rfl) ?_
    refine .jump rfl (.cons .erased (.cons (.fvar rfl) .nil)) rfl ?_
    refine .letStep (.unbox rfl (unbox _ b)) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) (lt _)) ?_
    refine .cases rfl rfl rfl ?_
  · refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (rec.call pass_mem pass_body _ rfl rfl)) ?_
    refine .joinPoint ?_
    refine .cases rfl rfl rfl ?_
    refine .letStep (.constructor (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (allocate_cons _ b.toNat out)) ?_
    refine .jump rfl (.cons (.fvar rfl) .nil) rfl ?_
    exact .return rfl
  · rfl
  · rfl
  · refine .letStep (.unbox rfl (unbox _ b)) ?_
    refine .decrement rfl (.taggedChecked _ _ rfl _) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (rec.call pass_mem pass_body _ rfl rfl)) ?_
    refine .letStep (.box rfl .uint32) ?_
    refine .joinPoint ?_
    refine .cases rfl rfl rfl ?_
    refine .letStep (.constructor (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (allocate_cons _ a.toNat out)) ?_
    refine .jump rfl (.cons (.fvar rfl) .nil) rfl ?_
    exact .return rfl
  · rfl
  · rfl

/-- The fold consumes its first list and borrows the second to count the passes. -/
abbrev Fold (s : State) (acc fuel : List Address) (t : State) (out : List Address) :=
  fold.BodyRun prims s [root acc, root fuel] t (root out)

/-- The specialized loop appears in the program used by all three bodies. -/
private theorem fold_mem : fold.declaration ∈ program :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- The recorded loop body is the implementation of the specialized fold. -/
private theorem fold_body : fold.declaration.value = .code fold.code := by kernel_rfl

/-- Without remaining passes the loop returns its accumulator unchanged. -/
theorem fold_nil (s : State) (acc : List Address) : Fold s acc [] s acc := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact .cases rfl rfl rfl (.return rfl)
  · rfl
  · rfl

variable {s u v t : State} {addr curr refs n head : Nat}
    {locs rest mid out : List Address} {a : UInt32}

/-- The empty accumulator path skips the head and calls the loop on the tail. -/
theorem fold_empty (step : s.heap curr = some (cell n head rest)) (rec : Fold s [] rest t out) :
    Fold s [] (curr :: rest) t out := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨rfl, ?_, ?_, ?_⟩
  · refine .cases rfl (congrArg (Option.map _) step) rfl ?_
    refine .cases rfl rfl rfl ?_
    refine .letStep (.objectProjection rfl (.constructor step rfl rfl)) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (rec.call fold_mem fold_body _ rfl rfl)) ?_
    exact .return rfl
  · rfl
  · rfl

/-- The fold takes an owned tail, drops the accumulator cell using its known
arity, calls the pass on the unboxed carry and iterates on the borrowed tail. -/
theorem fold_cons (step : s.heap curr = some (cell n head rest))
    (found : s.heap addr = some (cell refs a.toNat locs))
    (inc : Increment (root locs) 1 true false s (setRoot s 2 locs))
    (dec : ReferenceDecrement (.heap addr) 1 false false (some 2) (setRoot s 2 locs) u)
    (sweep : Pass u a locs v mid) (rec : Fold v mid rest t out) :
    Fold s (addr :: locs) (curr :: rest) t out := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨rfl, ?_, ?_, ?_⟩
  · refine .cases rfl (congrArg (Option.map _) step) rfl ?_
    refine .cases rfl (congrArg (Option.map _) found) rfl ?_
    refine .letStep (.objectProjection rfl (.constructor step rfl rfl)) ?_
    refine .letStep (.objectProjection rfl (.constructor found rfl rfl)) ?_
    refine .increment rfl (.taggedChecked ..) ?_
    refine .letStep (.objectProjection rfl (.constructor found rfl rfl)) ?_
    refine .increment rfl (inc.inFrame _ rfl rfl) ?_
    refine .decrement rfl (dec.inFrame _ rfl rfl) ?_
    refine .letStep (.unbox rfl (unbox _ a)) ?_
    refine .decrement rfl (.taggedChecked _ _ rfl _) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (sweep.call pass_mem pass_body _ rfl rfl)) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (rec.call fold_mem fold_body _ rfl rfl)) ?_
    exact .return rfl
  · rfl
  · rfl

/-- The entry gives the fold an extra reference to its input and releases
the borrowed copy after the recursive loop returns. -/
theorem sort_entry (inc : Increment (root locs) 1 true false s (setRoot s 2 locs))
    (loop : Fold (setRoot s 2 locs) locs locs t out)
    (dec : ReferenceDecrement (root locs) 1 true false none t u) :
    bubbleSort.certified.input.listRun prims s locs u out := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨rfl, ?_, ?_, ?_⟩
  · refine .increment rfl (inc.inFrame _ rfl rfl) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (loop.call fold_mem fold_body _ rfl rfl)) ?_
    refine .decrement rfl (dec.inFrame _ rfl rfl) ?_
    exact .return rfl
  · rfl
  · rfl

#assert_axioms pass_nil pass_reuse pass_copy fold_nil fold_empty fold_cons sort_entry

end CertiLean.Examples.BubbleSort.Execution
