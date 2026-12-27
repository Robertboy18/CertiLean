/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Utf8
public import Lean.Expr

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

The tree operations and `Name.index` are written with recursors, for a kernel evaluation, and compiled code runs the
structural forms to which `insert_eq`, `bucket_eq` and `Name.index_eq` prove them equal.

* `KeyTrie.lookup_bucket_ofList`: for every key type with a lawful boolean equality, every index
  function, every depth and every list, `List.lookup` of a key in its bucket is `List.lookup` in
  the whole list. The entries of a bucket keep their order in the list, so the first match is the
  same.
-/

@[expose] public section

namespace CertiLean.EmitC

open Lean

/-- The number `k` of a free variable named `_.k`, and `0` for a free variable of any other name. Lean's
compiler names its free variables `_uniq.k`, so this number tells them apart. -/
def FVarId.index (fvarId : FVarId) : Nat :=
  match fvarId.name with
  | .num _ k => k
  | _ => 0

/-- The components of a name folded into one number from the root: a string component by its UTF-8 bytes, from the last to
the first, `31 * n + b` for each byte `b`, a numeric component `k` as `31 * n + k`. It is written with recursors and with
`Nat.add` and `Nat.mul`, which the kernel computes on literals: an evaluation takes one recursor step for each component
and each byte. -/
noncomputable def Name.index : Name → Nat :=
  Name.rec (motive := fun _ => Nat) 0
    (fun _ s parent => List.rec (motive := fun _ => Nat) parent (fun b _ n => Nat.add (Nat.mul 31 n) b.toNat) (Utf8.bytes s))
    (fun _ k parent => Nat.add (Nat.mul 31 parent) k)

/-- `Name.index` by structural recursion: the form that compiled code runs (`Name.index_eq`). -/
def Name.indexCompiled : Name → Nat
  | .anonymous => 0
  | .str parent s => (Utf8.bytes s).foldr (fun b n => 31 * n + b.toNat) (Name.indexCompiled parent)
  | .num parent k => 31 * Name.indexCompiled parent + k

/-- Compiled code computes `Name.index` by `Name.indexCompiled`. -/
@[csimp]
theorem Name.index_eq : Name.index = Name.indexCompiled := by
  funext name
  induction name with
  | anonymous => rfl
  | str parent s same =>
      rw [Name.indexCompiled, ← same]
      show List.rec (motive := fun _ => Nat) (Name.index parent) (fun b _ n => Nat.add (Nat.mul 31 n) b.toNat) (Utf8.bytes s) = _
      induction Utf8.bytes s with
      | nil => rfl
      | cons b rest inner => exact congrArg (fun n => 31 * n + b.toNat) inner
  | num parent k same => exact congrArg (fun n => 31 * n + k) same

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

/-- The depth of a tree for `count` entries: one level per binary digit of `count` beyond the first (`Nat.log2`; the
kernel has no case of its own for it and takes a few recursor steps for each binary digit). When the indices of the keys spread evenly over their low bits, a leaf holds one to two
entries on average; keys whose indices agree in their low bits share a leaf at every depth. The depth is an empirical
heuristic: in a kernel evaluation one more level costs a few steps, much less than one more entry of a leaf, and among
the depths near this one it was the cheapest for lists of 12 to 640 names or free variables that are inserted and looked
up once each. The lookup theorems hold at every depth. -/
def depthFor (count : Nat) : Nat :=
  count.log2

/-- Put an entry in front of the leaf reached by the bits of `key`, lowest first (`0` goes to the even subtree). It is
written with recursors, `Nat.beq`, `Nat.mod` and `Nat.div`, which the kernel computes on literals: a kernel evaluation
takes two recursor steps for each level. -/
noncomputable def insert (key : Nat) (entry : κ × α) (trie : KeyTrie κ α) : KeyTrie κ α :=
  KeyTrie.rec (motive := fun _ => Nat → KeyTrie κ α)
    (fun entries _ => .leaf (entry :: entries))
    (fun even odd insertEven insertOdd key => Bool.rec (motive := fun _ => KeyTrie κ α)
      (.node even (insertOdd (Nat.div key 2))) (.node (insertEven (Nat.div key 2)) odd) (Nat.beq (Nat.mod key 2) 0))
    trie key

/-- The leaf reached by the bits of `key`, lowest first, written as `insert` is. -/
noncomputable def bucket (key : Nat) (trie : KeyTrie κ α) : List (κ × α) :=
  KeyTrie.rec (motive := fun _ => Nat → List (κ × α))
    (fun entries _ => entries)
    (fun _ _ bucketEven bucketOdd key => Bool.rec (motive := fun _ => List (κ × α))
      (bucketOdd (Nat.div key 2)) (bucketEven (Nat.div key 2)) (Nat.beq (Nat.mod key 2) 0))
    trie key

/-- An insertion into a leaf puts the entry in front of its entries. -/
theorem insert_leaf (key : Nat) (entry : κ × α) (entries : List (κ × α)) :
    (leaf entries).insert key entry = .leaf (entry :: entries) :=
  rfl

/-- An insertion into a node goes on in the subtree of the lowest bit of the key. -/
theorem insert_node (key : Nat) (entry : κ × α) (even odd : KeyTrie κ α) :
    (node even odd).insert key entry =
      if key % 2 = 0 then .node (even.insert (key / 2) entry) odd else .node even (odd.insert (key / 2) entry) := by
  show Bool.rec (motive := fun _ => KeyTrie κ α) (.node even (odd.insert (key / 2) entry))
    (.node (even.insert (key / 2) entry) odd) (Nat.beq (key % 2) 0) = _
  rw [Utf8.natBeq_eq]
  split
  · next parity => rw [parity]; rfl
  · next parity => rw [beq_false_of_ne parity]

/-- The leaf of a key in a leaf holds its entries. -/
theorem bucket_leaf (key : Nat) (entries : List (κ × α)) : (leaf entries).bucket key = entries :=
  rfl

/-- The leaf of a key in a node is its leaf in the subtree of the lowest bit of the key. -/
theorem bucket_node (key : Nat) (even odd : KeyTrie κ α) :
    (node even odd).bucket key = if key % 2 = 0 then even.bucket (key / 2) else odd.bucket (key / 2) := by
  show Bool.rec (motive := fun _ => List (κ × α)) (odd.bucket (key / 2)) (even.bucket (key / 2))
    (Nat.beq (key % 2) 0) = _
  rw [Utf8.natBeq_eq]
  split
  · next parity => rw [parity]; rfl
  · next parity => rw [beq_false_of_ne parity]

/-- `insert` by structural recursion: the form that compiled code runs (`insert_eq`). -/
def insertCompiled (key : Nat) (entry : κ × α) : KeyTrie κ α → KeyTrie κ α
  | .leaf entries => .leaf (entry :: entries)
  | .node even odd =>
    if key % 2 = 0 then .node (insertCompiled (key / 2) entry even) odd
    else .node even (insertCompiled (key / 2) entry odd)

/-- Compiled code inserts by `insertCompiled`. -/
@[csimp]
theorem insert_eq : @insert = @insertCompiled := by
  funext κ α key entry trie
  induction trie generalizing key with
  | leaf entries => rfl
  | node even odd inEven inOdd => rw [insert_node, insertCompiled, inEven, inOdd]

/-- `bucket` by structural recursion: the form that compiled code runs (`bucket_eq`). -/
def bucketCompiled (key : Nat) : KeyTrie κ α → List (κ × α)
  | .leaf entries => entries
  | .node even odd => if key % 2 = 0 then bucketCompiled (key / 2) even else bucketCompiled (key / 2) odd

/-- Compiled code looks a leaf up by `bucketCompiled`. -/
@[csimp]
theorem bucket_eq : @bucket = @bucketCompiled := by
  funext κ α key trie
  induction trie generalizing key with
  | leaf entries => rfl
  | node even odd inEven inOdd => rw [bucket_node, bucketCompiled, inEven, inOdd]

/-- The entries of a list in the leaves of the tree of the given depth, each at the leaf of the
`index` of its key, in the order of the list. -/
def ofList (index : κ → Nat) (depth : Nat) (entries : List (κ × α)) : KeyTrie κ α :=
  entries.foldr (fun entry trie => trie.insert (index entry.1) entry) (empty depth)

/-- Every leaf of an empty tree is empty. -/
theorem bucket_empty (depth key : Nat) : (empty depth : KeyTrie κ α).bucket key = [] := by
  induction depth generalizing key with
  | zero => rfl
  | succ depth ih =>
    rw [empty, bucket_node]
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
    simp only [insert_leaf, bucket_leaf, List.lookup]
    cases k == first <;> rfl
  | .node even odd, key, position, sameKey => by
    have halves : (k == entry.1) = true → position / 2 = key / 2 := fun same => by
      rw [sameKey same]
    have sameParity : (k == entry.1) = true → (position % 2 = 0 ↔ key % 2 = 0) := fun same => by
      rw [sameKey same]
    by_cases positionEven : position % 2 = 0 <;> by_cases keyEven : key % 2 = 0 <;>
      simp only [insert_node, bucket_node, positionEven, keyEven, ↓reduceIte]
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
