/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.PushCopy
public import CertiLean.Contract.Array.SwapIfInBounds
public import CertiLean.Contract.Array.Written

/-!
# The contracts of the functions that write an array with any number of references

The code of Lean 4.37 (lean.h:1153-1225, object.cpp:2862), without its assertions:

    static inline lean_object * lean_ensure_exclusive_array(lean_obj_arg a) {
        if (lean_is_exclusive(a)) return a;
        return lean_copy_expand_array_nonlinear(a, false);
    }
    static inline lean_object * lean_array_uset(lean_obj_arg a, size_t i, lean_obj_arg v) {
        lean_object * r   = lean_ensure_exclusive_array(a);
        lean_object ** it = lean_array_cptr(r) + i;
        lean_dec(*it);
        *it = v;
        return r;
    }
    static inline lean_object * lean_array_pop(lean_obj_arg a) {
        lean_object * r  = lean_ensure_exclusive_array(a);
        size_t sz = lean_to_array(r)->m_size;
        lean_object ** last;
        if (sz == 0) return r;
        sz--;
        last = lean_array_cptr(r) + sz;
        lean_to_array(r)->m_size = sz;
        lean_dec(*last);
        return r;
    }

* `Entry.counted`: the entry of a function that writes an array, with all its calls: those that copy
  nothing, and those that copy the array and then write the copy in place (`AfterCopy`).
* `arrayPushCountedEntry`, `arraySetCountedEntry`, `arrayUsetCountedEntry`, `arrayPopCountedEntry`,
  `arraySwapCountedEntry`, `arraySwapIfInBoundsCountedEntry`: the six entries.
  `arrayWriteEntries`: the list of them.

`lean_array_swap` reads the size first and returns the array if an index is not below it, so it
copies only for a swap in bounds.

An array that `markLinear` has marked is outside these contracts, and so is an array shared between
threads whose last reference is given up.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- **The entry of a C function that writes an array, with all its calls**, from an entry with the
same C function. `direct` has the calls that copy nothing. The other calls copy the array by the rule
`rule` and then run the write `inPlace` on the copy (`AfterCopy`). -/
def Entry.counted (entry : Entry) (rule : CopyRule)
    (direct inPlace : List Value → Memory.State → Value → Memory.State → Prop) : Entry where
  spec := entry.spec
  rule _ arguments memory result finalMemory :=
    direct arguments memory result finalMemory ∨
      AfterCopy rule inPlace arguments memory result finalMemory

/-- `lean_array_push`, on an array with any number of references. -/
def arrayPushCountedEntry : Entry :=
  arrayPushEntry.counted .push ArrayPushInPlace ArrayPushInPlace

/-- `lean_array_fset`, on an array with any number of references and any old element. -/
def arraySetCountedEntry : Entry :=
  arraySetEntry.counted .write (ArraySetReleases taggedWord) (ArraySetReleases taggedWord)

/-- `lean_array_uset`, on an array with any number of references and any old element. -/
def arrayUsetCountedEntry : Entry :=
  arrayUsetEntry.counted .write (ArraySetReleases UInt64.ofNat) (ArraySetReleases UInt64.ofNat)

/-- `lean_array_pop`, on an array with any number of references and any last element. -/
def arrayPopCountedEntry : Entry :=
  arrayPopEntry.counted .write ArrayPopReleases ArrayPopReleases

/-- `lean_array_fswap`, on an array with any number of references. -/
def arraySwapCountedEntry : Entry :=
  arraySwapEntry.counted .write ArraySwapInPlace ArraySwapInPlace

/-- `lean_array_swap`, on an array with any number of references. With an index at or above the size
it returns the array and copies nothing. -/
def arraySwapIfInBoundsCountedEntry : Entry :=
  arraySwapIfInBoundsEntry.counted .write ArraySwapIfInBounds ArraySwapInPlace

/-- The contracts of the six functions that write an array, on arrays with any number of
references. -/
def arrayWriteEntries : List Entry :=
  [arrayPushCountedEntry, arraySetCountedEntry, arrayUsetCountedEntry, arrayPopCountedEntry,
    arraySwapCountedEntry, arraySwapIfInBoundsCountedEntry]

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
