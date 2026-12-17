/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import Lean.Expr
import CertiLean.EmitC.Utf8

/-!
# Association lists split by an index of their keys

The emitter looks the locals of a function section and the recorded environment answers up in
association lists. A kernel check evaluates every such lookup step by step, so a scan of a list
with one entry for every local or every declaration, made once for every one of them, is
quadratic in their number.

`KeyTrie κ α` splits an association list keyed by `κ` into buckets: the entry of a key goes into
the bucket of the low bits of a number computed from the key (an index function `κ → Nat`). The
buckets are the leaves of a binary tree that `KeyTrie.ofList` builds in one pass over the list;
`KeyTrie.bucket` walks down to a bucket by the bits of a number; `KeyTrie.depthFor` is the depth
for a given number of entries. The index functions:

* `FVarId.index`, the number `k` of a free variable named `_.k`;
* `Name.index`, the UTF-8 bytes of the string components and the numeric components of a name
  folded into one number.

* `KeyTrie.lookup_bucket_ofList`: for every key type with a lawful boolean equality, every index
  function, every depth and every list, `List.lookup` of a key in its bucket is `List.lookup` in
  the whole list. The entries of a bucket keep their order in the list, so the first match is the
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

/-- The components of a name folded into one number from the root: a string component by its UTF-8
bytes, `31 * n + b` for each byte `b`, a numeric component `k` as `31 * n + k`. -/
def Name.index : Name → Nat
  | .anonymous => 0
  | .str parent s => (Utf8.bytes s).foldl (fun n b => 31 * n + b.toNat) (Name.index parent)
  | .num parent k => 31 * Name.index parent + k

/-- A binary tree whose leaves are association lists keyed by `κ`. -/
inductive KeyTrie (κ α : Type) where
  | leaf (entries : List (κ × α))
  | node (even odd : KeyTrie κ α)

namespace KeyTrie

variable {κ α : Type}

/-- The tree of the given depth with empty leaves. -/
def empty : Nat → KeyTrie κ α
  | 0 => .leaf []
  | depth + 1 => .node (empty depth) (empty depth)

/-- The depth of a tree for `count` entries: one level per binary digit of `count` beyond the
third (`Nat.log2`, which the kernel computes on literals), and one leaf below eight entries. When
the indices of the keys spread evenly over their low bits, a leaf holds four to eight entries on
average at every count from four on; below four the one leaf holds them all, and keys whose
indices agree in their low bits share a leaf at every depth. The depth is an empirical heuristic: one
more level cost about as much in the kernel as a scan of about eight entries of a leaf. The lookup
theorems hold at every depth. -/
def depthFor (count : Nat) : Nat :=
  count.log2 - 2

/-- Put an entry in front of the leaf reached by the bits of `key`, lowest first (`0` goes to the even
subtree). -/
def insert (key : Nat) (entry : κ × α) : KeyTrie κ α → KeyTrie κ α
  | .leaf entries => .leaf (entry :: entries)
  | .node even odd =>
    if key % 2 = 0 then .node (insert (key / 2) entry even) odd
    else .node even (insert (key / 2) entry odd)

/-- The leaf reached by the bits of `key`, lowest first. -/
def bucket (key : Nat) : KeyTrie κ α → List (κ × α)
  | .leaf entries => entries
  | .node even odd => if key % 2 = 0 then bucket (key / 2) even else bucket (key / 2) odd

/-- The entries of a list in the leaves of the tree of the given depth, each at the leaf of the
`index` of its key, in the order of the list. -/
def ofList (index : κ → Nat) (depth : Nat) (entries : List (κ × α)) : KeyTrie κ α :=
  entries.foldr (fun entry trie => trie.insert (index entry.1) entry) (empty depth)

/-- Every leaf of an empty tree is empty. -/
theorem bucket_empty (depth key : Nat) : (empty depth : KeyTrie κ α).bucket key = [] := by
  induction depth generalizing key with
  | zero => rfl
  | succ depth ih =>
    unfold empty bucket
    split <;> exact ih _

variable [BEq κ]

/-- A lookup in a leaf after an insertion finds the new entry first, when the entry is inserted at
the leaf of the looked-up key whenever its key is the one looked up. -/
theorem lookup_bucket_insert (k : κ) (entry : κ × α) :
    ∀ (trie : KeyTrie κ α) (key position : Nat), (k == entry.1 → position = key) →
      ((trie.insert position entry).bucket key).lookup k =
        if k == entry.1 then some entry.2 else (trie.bucket key).lookup k
  | .leaf entries, key, position, _ => by
    obtain ⟨first, value⟩ := entry
    simp only [insert, bucket, List.lookup]
    cases k == first <;> rfl
  | .node even odd, key, position, sameKey => by
    have halves : (k == entry.1) = true → position / 2 = key / 2 := fun same => by
      rw [sameKey same]
    have sameParity : (k == entry.1) = true → (position % 2 = 0 ↔ key % 2 = 0) := fun same => by
      rw [sameKey same]
    by_cases positionEven : position % 2 = 0 <;> by_cases keyEven : key % 2 = 0 <;>
      simp only [insert, bucket, positionEven, keyEven, ↓reduceIte]
    · exact lookup_bucket_insert k entry even (key / 2) (position / 2) halves
    · cases same : k == entry.1
      · rfl
      · exact absurd ((sameParity same).mp positionEven) keyEven
    · cases same : k == entry.1
      · rfl
      · exact absurd ((sameParity same).mpr keyEven) positionEven
    · exact lookup_bucket_insert k entry odd (key / 2) (position / 2) halves

/-- The lookup of a key in its leaf of `ofList index depth entries` is its lookup in `entries`. -/
theorem lookup_bucket_ofList [LawfulBEq κ] (index : κ → Nat) (depth : Nat) (entries : List (κ × α)) (k : κ) :
    ((ofList index depth entries).bucket (index k)).lookup k = entries.lookup k := by
  induction entries with
  | nil => simp [ofList, bucket_empty]
  | cons entry entries ih =>
    obtain ⟨first, value⟩ := entry
    have step := lookup_bucket_insert k (first, value) (ofList index depth entries)
      (index k) (index first) (fun same => by rw [eq_of_beq same])
    simp only [ofList, List.foldr] at step ih ⊢
    rw [step, ih, List.lookup]
    cases k == first <;> rfl

end KeyTrie

end CertiLean.EmitC
