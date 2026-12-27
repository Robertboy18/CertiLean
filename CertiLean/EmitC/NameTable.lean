/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.KeyTrie
public import CertiLean.EmitC.NameBytes

/-!
# Values by name in an index that grows

`NameTable α` holds values by `Lean.Name` in a `KeyTrie` at the last component of the name: the names of the closed
terms of a declaration differ only there, and a scan of a list compares everything they share. A step that adds one
value (`NameTable.add`) extends the index and does not build it again.

* `NameTable.find_ofList`: in the table of a list, a name has its first value of the list.
* `NameTable.find_add`: a value that is added hides the older values of its name and no other value.

Both hold for every list, every depth of the index and names with equal last components.
-/

@[expose] public section

namespace CertiLean.EmitC

open Lean

/-- Values by name, each in the leaf of an index at the last component of its name. -/
abbrev NameTable (α : Type) := KeyTrie Name α

namespace NameTable

variable {α : Type}

/-- The number of the last component of a name. Names with equal last components share a leaf, where a lookup compares
the whole names. -/
private def key : Name → Nat
  | .anonymous => 0
  | .num _ k => k
  | .str _ s => Name.index (.str .anonymous s)

attribute [local instance high] Utf8.Name.bytesBEq in
/-- The newest value of a name. -/
@[no_expose] def find (table : NameTable α) (n : Name) : Option α := (table.bucket (key n)).lookup n

/-- Put a value in front of the older values of its name. -/
@[no_expose] def add (table : NameTable α) (n : Name) (a : α) : NameTable α := table.insert (key n) (n, a)

/-- The depth of an index for `count` values. Fewer than eight values stay in one leaf, where a lookup compares the
names themselves: the number of a name costs more than these comparisons. -/
def depthFor (count : Nat) : Nat := if count < 8 then 0 else KeyTrie.depthFor count

/-- The table of a list, with an index of the given depth. A leaf keeps the order of the list. -/
@[no_expose] def ofList (depth : Nat) (entries : List (Name × α)) : NameTable α := KeyTrie.ofList key depth entries

/-- A value that is added hides the older values of its name and no other value. -/
theorem find_add (table : NameTable α) (n m : Name) (a : α) :
    (table.add n a).find m = if m = n then some a else table.find m := by
  unfold find add
  rw [Utf8.Name.bytesBEq_eq, KeyTrie.lookup_bucket_insert m (n, a) table (key m) (key n)
    fun same => by rw [eq_of_beq same]]
  simp only [beq_iff_eq]

/-- The table of a list gives the first value of every name, even when two names share their last component. -/
theorem find_ofList (depth : Nat) (entries : List (Name × α)) (n : Name) :
    (ofList depth entries).find n = entries.lookup n := by
  unfold find ofList
  rw [Utf8.Name.bytesBEq_eq]
  exact KeyTrie.lookup_bucket_ofList _ _ _ _

end NameTable

end CertiLean.EmitC
