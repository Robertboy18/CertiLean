/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EmitC.KeyTrie

/-!
# All entries of a key

Module calls and closure targets can have more than one matching entry.
A lookup preserves repeated keys and their order as well as the first hit.
-/

@[expose] public section

namespace CertiLean.EmitC.KeyTrie

variable {κ α : Type} [BEq κ]

/-- An insertion can change the matches for a key only in its own bucket.
Keys that compare equal must use the same path through the tree. -/
private theorem filter_insert (key : κ) (entry : κ × α) (trie : KeyTrie κ α)
    (position query : Nat) (same : entry.1 == key → position = query) :
    ((trie.insert position entry).bucket query).filter (fun x => x.1 == key) =
      (entry :: trie.bucket query).filter (fun x => x.1 == key) := by
  induction trie generalizing position query with
  | leaf entries => rfl
  | node even odd left right =>
    have halves : entry.1 == key → position / 2 = query / 2 := fun eq => by rw [same eq]
    by_cases a : position % 2 = 0 <;> by_cases b : query % 2 = 0 <;>
      simp only [insert_node, a, b, ite_true, ite_false, bucket_node]
    · exact left _ _ halves
    · have different : ¬ (entry.1 == key) := fun eq => b ((same eq) ▸ a)
      simp [different]
    · have different : ¬ (entry.1 == key) := fun eq => a ((same eq).symm ▸ b)
      simp [different]
    · exact right _ _ halves

/-- Filtering the bucket gives the same list as filtering the entire input,
for any indexing function, even a constant one. -/
theorem filter_bucket_ofList [LawfulBEq κ] (index : κ → Nat) (depth : Nat)
    (entries : List (κ × α)) (key : κ) :
    ((ofList index depth entries).bucket (index key)).filter (fun x => x.1 == key) =
      entries.filter (fun x => x.1 == key) := by
  induction entries with
  | nil => simp [ofList, bucket_empty]
  | cons entry tail ih =>
    have step := filter_insert key entry (ofList index depth tail)
      (index entry.1) (index key) (fun eq => by rw [eq_of_beq eq])
    simp only [ofList, List.foldr] at step ih ⊢
    rw [step]
    simp only [List.filter_cons, ih]

/-- Collect every value with a given key. The lookup function closes over
one index of the ordered inputs. -/
def grouped (key : α → κ) (index : κ → Nat) (values : List α) : κ → List α :=
  let entries := values.map fun value => (key value, value)
  let table := ofList index (depthFor values.length) entries
  fun k => ((table.bucket (index k)).filter (fun entry => entry.1 == k)).map Prod.snd

/-- Grouping preserves the order and multiplicity of all matching values. -/
theorem grouped_eq [LawfulBEq κ] (key : α → κ) (index : κ → Nat)
    (values : List α) (k : κ) :
    grouped key index values k = values.filter (fun value => key value == k) := by
  simp only [grouped, filter_bucket_ofList]
  induction values with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.filter_cons]
    split <;> simp only [List.map_cons, ih]

end CertiLean.EmitC.KeyTrie
