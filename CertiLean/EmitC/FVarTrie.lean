/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import Lean.Expr

/-!
# Association lists of free variables split by index

The emitter looks the locals of a function section up in association lists. A kernel check
evaluates every such lookup step by step, so a scan of a list with one entry for every local of
the section, made once for every local, is quadratic in the size of the section.

`FVarTrie α` splits an association list keyed by free variables into buckets: the entry of a
free variable named `_.k` goes into the bucket of the low bits of the number `k`
(`FVarId.index`). The buckets are the leaves of a binary tree that `FVarTrie.ofList` builds in one
pass over the list; `FVarTrie.bucket` walks down to a bucket by the bits of a number.

* `FVarTrie.lookup_bucket_ofList`: for every lawful boolean equality of free variables, every
  depth and every list, `List.lookup` of a free variable in its bucket is `List.lookup` in the
  whole list. The entries of a bucket keep their order in the list, so the first match is the
  same.
-/

namespace CertiLean.EmitC

open Lean

/-- The number `k` of a free variable named `_.k`, and `0` for a free variable of any other name. Lean's
compiler names its free variables `_uniq.k`, so this number tells them apart. -/
def FVarId.index (fvarId : FVarId) : Nat :=
  match fvarId.name with
  | .num _ k => k
  | _ => 0

/-- A binary tree whose leaves are association lists keyed by free variables. -/
inductive FVarTrie (α : Type) where
  | leaf (entries : List (FVarId × α))
  | node (even odd : FVarTrie α)

namespace FVarTrie

variable {α : Type}

/-- The tree of the given depth with empty leaves. -/
def empty : Nat → FVarTrie α
  | 0 => .leaf []
  | depth + 1 => .node (empty depth) (empty depth)

/-- Put an entry in front of the leaf reached by the bits of `key`, lowest first (`0` goes to the even
subtree). -/
def insert (key : Nat) (entry : FVarId × α) : FVarTrie α → FVarTrie α
  | .leaf entries => .leaf (entry :: entries)
  | .node even odd =>
    if key % 2 = 0 then .node (insert (key / 2) entry even) odd
    else .node even (insert (key / 2) entry odd)

/-- The leaf reached by the bits of `key`, lowest first. -/
def bucket (key : Nat) : FVarTrie α → List (FVarId × α)
  | .leaf entries => entries
  | .node even odd => if key % 2 = 0 then bucket (key / 2) even else bucket (key / 2) odd

/-- The entries of a list in the leaves of the tree of the given depth, each at the leaf of the
`FVarId.index` of its free variable, in the order of the list. -/
def ofList (depth : Nat) (entries : List (FVarId × α)) : FVarTrie α :=
  entries.foldr (fun entry trie => trie.insert (FVarId.index entry.1) entry) (empty depth)

/-- Every leaf of an empty tree is empty. -/
theorem bucket_empty (depth key : Nat) : (empty depth : FVarTrie α).bucket key = [] := by
  induction depth generalizing key with
  | zero => rfl
  | succ depth ih =>
    unfold empty bucket
    split <;> exact ih _

variable [BEq FVarId] [LawfulBEq FVarId]

/-- A lookup in a leaf after an insertion finds the new entry first, when the entry is inserted at
the leaf of the looked-up key whenever its free variable is the one looked up. -/
theorem lookup_bucket_insert (fvarId : FVarId) (entry : FVarId × α) :
    ∀ (trie : FVarTrie α) (key position : Nat), (fvarId == entry.1 → position = key) →
      ((trie.insert position entry).bucket key).lookup fvarId =
        if fvarId == entry.1 then some entry.2 else (trie.bucket key).lookup fvarId
  | .leaf entries, key, position, _ => by
    obtain ⟨first, value⟩ := entry
    simp only [insert, bucket, List.lookup]
    cases fvarId == first <;> rfl
  | .node even odd, key, position, sameKey => by
    have halves : (fvarId == entry.1) = true → position / 2 = key / 2 := fun same => by
      rw [sameKey same]
    have sameParity : (fvarId == entry.1) = true → (position % 2 = 0 ↔ key % 2 = 0) := fun same => by
      rw [sameKey same]
    by_cases positionEven : position % 2 = 0 <;> by_cases keyEven : key % 2 = 0 <;>
      simp only [insert, bucket, positionEven, keyEven, ↓reduceIte]
    · exact lookup_bucket_insert fvarId entry even (key / 2) (position / 2) halves
    · cases same : fvarId == entry.1
      · rfl
      · exact absurd ((sameParity same).mp positionEven) keyEven
    · cases same : fvarId == entry.1
      · rfl
      · exact absurd ((sameParity same).mpr keyEven) positionEven
    · exact lookup_bucket_insert fvarId entry odd (key / 2) (position / 2) halves

/-- The lookup of a free variable in its leaf of `ofList depth entries` is its lookup in `entries`. -/
theorem lookup_bucket_ofList (depth : Nat) (entries : List (FVarId × α)) (fvarId : FVarId) :
    ((ofList depth entries).bucket (FVarId.index fvarId)).lookup fvarId = entries.lookup fvarId := by
  induction entries with
  | nil => simp [ofList, bucket_empty]
  | cons entry entries ih =>
    obtain ⟨first, value⟩ := entry
    have step := lookup_bucket_insert fvarId (first, value) (ofList depth entries)
      (FVarId.index fvarId) (FVarId.index first) (fun same => by rw [eq_of_beq same])
    simp only [ofList, List.foldr] at step ih ⊢
    rw [step, ih, List.lookup]
    cases fvarId == first <;> rfl

end FVarTrie

end CertiLean.EmitC
