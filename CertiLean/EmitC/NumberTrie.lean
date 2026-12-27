/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.KeyTrie
public import Lean.Elab.Deriving.ToExpr
public import Lean.ToExpr

/-!
# Sets of numbers in a `KeyTrie`

A kernel check that decides that a list of numbers has no repeated member, or that no member of
one list is a member of another, by comparing every two members takes time quadratic in the
lengths. Here a list of numbers is a `KeyTrie Nat Unit` of the depth `KeyTrie.depthFor` of its
length, whose leaves hold the numbers by their remainder modulo the prime 65521. The depth is an
empirical heuristic, not a bound: numbers with one remainder share a leaf, which is scanned in full.

* `KeyTrie.ofNumbers` builds it in one pass and `KeyTrie.hasNumber` looks a number up in one
  leaf; `KeyTrie.hasNumber_ofNumbers`: the lookup is `List.contains`, for every list and number.
* `KeyTrie.decideMember`: the decision of `n ∈ numbers` through this index.
* `KeyTrie.nodupCheck` decides `List.Nodup` in one pass from the last member, each member looked
  up in the tree of the members after it; `KeyTrie.nodupStep_distinct`: such a pass from an empty
  tree of any depth is `decide numbers.Nodup`, for every list of numbers, so
  `KeyTrie.nodupCheck_eq_decide`. `KeyTrie.hasNumber_ofList`: the lookup at any depth.

The index of a closed list can be a literal, which the interpreter computes once (`Lean.ToExpr`). The kernel then does
not build it.
-/

@[expose] public section

deriving instance Lean.ToExpr for CertiLean.EmitC.KeyTrie

namespace CertiLean.EmitC.KeyTrie

/-- The numbers of `numbers` as the entries `(n, ())` of the tree of depth `depthFor` of their
count, each in the leaf of its remainder modulo the prime 65521, so that numbers that agree in their
low bits (the numbers of the identifiers of source names do) still spread over the leaves. -/
def ofNumbers (numbers : List Nat) : KeyTrie Nat Unit :=
  .ofList (· % 65521) (depthFor numbers.length) (numbers.map (·, ()))

/-- Whether `n` is an entry of the leaf of its remainder modulo 65521. -/
def hasNumber (trie : KeyTrie Nat Unit) (n : Nat) : Bool :=
  ((trie.bucket (n % 65521)).lookup n).isSome

/-- The entries `(n, ())` of a list of numbers find exactly its members. -/
theorem isSome_lookup_unitEntries (numbers : List Nat) (n : Nat) :
    ((numbers.map (·, ())).lookup n).isSome = numbers.contains n := by
  induction numbers with
  | nil => rfl
  | cons m rest ih =>
    rw [List.map_cons, List.lookup_cons, List.contains_cons, ← ih]
    cases n == m <;> rfl

/-- A number is in the tree of the entries `(n, ())` of a list of numbers, at any depth, exactly
when it is a member of the list. -/
theorem hasNumber_ofList (depth : Nat) (numbers : List Nat) (n : Nat) :
    (ofList (· % 65521) depth (numbers.map (·, ()))).hasNumber n = numbers.contains n :=
  (congrArg Option.isSome (lookup_bucket_ofList (· % 65521) depth (numbers.map (·, ())) n)).trans
    (isSome_lookup_unitEntries numbers n)

/-- A number is in `ofNumbers numbers` exactly when it is a member of `numbers`. -/
theorem hasNumber_ofNumbers (numbers : List Nat) (n : Nat) :
    (ofNumbers numbers).hasNumber n = numbers.contains n :=
  hasNumber_ofList _ numbers n

/-- Membership in a list of numbers, decided through `ofNumbers`: as a local instance it lets a check look many numbers
up in one list without a scan of the list for each. -/
@[instance_reducible]
def decideMember (numbers : List Nat) : DecidablePred (· ∈ numbers) := fun n =>
  decidable_of_iff ((ofNumbers numbers).hasNumber n = true)
    (by rw [hasNumber_ofNumbers]; exact List.contains_iff_mem)

/-- One step of `nodupCheck` from the last number: insert `n` into the tree of the numbers after
it and record whether it was not among them. -/
def nodupStep (n : Nat) : KeyTrie Nat Unit × Bool → KeyTrie Nat Unit × Bool
  | (trie, distinct) => (trie.insert (n % 65521) (n, ()), distinct && !trie.hasNumber n)

/-- Whether the members of `numbers` are distinct, by one pass from the last member that looks
each member up in the tree of the members after it and inserts it there. Each step walks down
`depthFor` levels, which grow as `Nat.log2` of the length, and scans one leaf, an association list.
This is cheaper than a comparison of every two members only when the remainders modulo 65521
spread the members over the leaves: members with one remainder (`0`, `65521`, `2 * 65521`, ...)
share a leaf, whose scans are then quadratic. The depth is an empirical heuristic; the result is
`decide numbers.Nodup` at every depth (`nodupStep_distinct`, `nodupCheck_eq_decide`). -/
def nodupCheck (numbers : List Nat) : Bool :=
  (numbers.foldr nodupStep (.empty (depthFor numbers.length), true)).2

/-- The tree of a pass of `nodupStep` from the empty tree of any depth holds the numbers seen. -/
theorem nodupStep_trie (depth : Nat) (numbers : List Nat) :
    (numbers.foldr nodupStep (.empty depth, true)).1 =
      .ofList (· % 65521) depth (numbers.map (·, ())) := by
  induction numbers with
  | nil => rfl
  | cons n rest ih =>
    rw [List.foldr_cons]
    generalize rest.foldr nodupStep (empty depth, true) = state at ih
    obtain ⟨trie, distinct⟩ := state
    simp only at ih
    subst ih
    rfl

/-- **A pass of `nodupStep` from the empty tree of any depth decides `List.Nodup`** (every list of
numbers). -/
theorem nodupStep_distinct (depth : Nat) (numbers : List Nat) :
    (numbers.foldr nodupStep (.empty depth, true)).2 = decide numbers.Nodup := by
  induction numbers with
  | nil => simp
  | cons n rest ih =>
    have trie := nodupStep_trie depth rest
    rw [List.foldr_cons]
    generalize rest.foldr nodupStep (empty depth, true) = state at trie ih
    obtain ⟨trie, distinct⟩ := state
    simp only at trie ih
    subst trie ih
    simp only [nodupStep, hasNumber_ofList]
    simp [List.nodup_cons, and_comm]

/-- **`nodupCheck` decides `List.Nodup` (every list of numbers).** -/
theorem nodupCheck_eq_decide (numbers : List Nat) : nodupCheck numbers = decide numbers.Nodup :=
  nodupStep_distinct _ numbers

/-- `nodupCheck` of a list with a first member `n`. -/
theorem nodupCheck_cons (n : Nat) (rest : List Nat) :
    nodupCheck (n :: rest) = (nodupCheck rest && !rest.contains n) := by
  simp [nodupCheck_eq_decide, List.nodup_cons, and_comm]

end CertiLean.EmitC.KeyTrie
