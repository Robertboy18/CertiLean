/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EmitC.KeyTrie
public import CertiLean.EndToEnd.Closing.Static.Runs
public import CertiLean.EndToEnd.Closing.Static.World

/-! # Sharing static table reads during initializer replay

Replay follows many source pointers into a single translation unit.
Selecting the same list suffix once per group of positions avoids a
full prefix scan for every read. The source state is unchanged.
-/

@[expose] public section

namespace CertiLean.EndToEnd.StaticPlan

open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.Runtime CertiLean.EmitC

/-- The suffix at block `k` is shared by every read in the block. -/
private def chunk {α : Type} (xs : List α) : Nat → List α
  | 0 => xs
  | k + 1 => (chunk xs k).drop 16

/-- Locate a block and then advance to the entry within it. -/
private def atIndex {α : Type} (xs : List α) (i : Nat) :=
  (chunk xs (i / 16))[i % 16]?

/-- Quotient and remainder recover the original index, even beyond the end. -/
private theorem atIndex_eq {α : Type} (xs : List α) (i : Nat) : atIndex xs i = xs[i]? := by
  have exactChunk (k : Nat) : chunk xs k = xs.drop (16 * k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [chunk, ih, List.drop_drop, Nat.mul_succ]
  rw [atIndex, exactChunk, List.getElem?_drop, Nat.div_add_mod]

/-- Decode pointers by their first position in the static table. -/
private def addressAt (ps : List Nat) : Nat → Nat :=
  let index := KeyTrie.ofList id (KeyTrie.depthFor ps.length) ps.zipIdx
  fun p => ((index.bucket p).lookup p).getD ps.length

/-- Missing positions still select the original out-of-range address.
Repeated positions keep the address of the first occurrence. -/
private theorem addressAt_eq (plan : StaticPlan) : addressAt plan.positions = plan.address := by
  funext p
  have first (xs : List Nat) (i : Nat) :
      ((xs.zipIdx i).lookup p).getD (i + xs.length) = i + xs.idxOf p := by
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih =>
      have symm : (p == x) = (x == p) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
      rw [List.zipIdx_cons, List.lookup_cons, List.idxOf_cons, List.length_cons, symm]
      cases x == p
      · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, Nat.add_comm 1] using ih (i + 1)
      · rfl
  refine (congrArg (fun v : Option Nat => v.getD plan.positions.length)
    (KeyTrie.lookup_bucket_ofList id (KeyTrie.depthFor plan.positions.length)
      plan.positions.zipIdx p)).trans ?_
  simpa only [Nat.zero_add, address] using first plan.positions 0

/-- Read the position and shape from their shared suffixes. -/
private def objectAt (plan : StaticPlan) (source : Nat) : HeapObject :=
  match (atIndex plan.positions source).bind fun position =>
      (atIndex plan.table position).join.map
        (·.object (addressAt plan.positions) plan.function (plan.split position)) with
  | some object => object
  | none => .groundString ""

/-- Start the replay at the decoded objects in source address order. -/
@[no_expose] def replayState (plan : StaticPlan) : State :=
  GroundStatics.initialSourceOf plan.positions.length (objectAt plan)

/-- The indexed heap has exactly the original locals, objects and allocation frontier. -/
theorem replayState_eq (plan : StaticPlan) : plan.replayState = plan.state := by
  unfold replayState state
  congr 1
  funext a
  simp only [objectAt, atIndex_eq, addressAt_eq]
  rfl

open Lean CertiLean.EmitC.ToClight

/-- Use the same address index as the heap, and share the table of source
names between reads of static values. A missing pointer still gives zero. -/
@[no_expose] def replayValue (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) : Name → Value :=
  let table := NameTable.ofList (NameTable.depthFor names.length) names
  fun name => .heap (((table.find name).bind (pointerPosition? items)).elim 0
    (addressAt plan.positions))

/-- Both indices return the first matching entry, preserving repeated names
and overlapping pointer positions even before the plan is checked. -/
theorem replayValue_eq (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) : plan.replayValue items names = plan.value items names := by
  funext n
  unfold replayValue value statics
  dsimp only
  rw [Utf8.Name.bytesBEq_eq, NameTable.find_ofList, addressAt_eq]

end CertiLean.EndToEnd.StaticPlan
