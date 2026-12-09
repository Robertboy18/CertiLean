/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.ReleaseOrder
import LeanCodegen.Tactic.Axioms

/-!
# The deletion worklist in any order on a two-object heap

The heap holds a constructor of count 1 at address 0 whose one object field names a constructor
without fields at address 1. With the child at count 2 and the worklist `[.heap 0, .heap 1]`,
`anyOrder` decrements the child first, as `lean_del_core` does while it reads the fields of the
object it frees, then frees the parent and the child; `depthFirst` is the run of
`SynchronousRelease`, which frees the parent first. `SynchronousRelease.final_unique` and
`SynchronousReleaseAny.synchronousRelease` show that the two runs end in the same state. With the
child at count 1 and the worklist `[.tagged 7, .heap 0]`, `anyOrderTagged` frees the parent and
its child before the tagged item, and `SynchronousReleaseAny.synchronousRelease` gives the
depth-first run to the same state. These are single examples; the theorems hold for every
worklist and state.
-/

open LeanCodegen.Runtime

namespace LeanCodegenTest.Runtime.ReleaseOrder

/-- A constructor of count `count` with the object fields `fields`. -/
def object (count : Nat) (fields : List Value) : HeapObject where
  header := { references := .singleThreaded count, tag := 0, other := fields.length }
  payload := .constructor fields [] []

/-- The parent at address 0, of count 1, names the child at address 1, of count `count`. -/
def start (count : Nat) : State where
  locals := fun _ => none
  heap := (Heap.empty.insert 0 (object 1 [.heap 1])).insert 1 (object count [])
  next := 2

/-- The parent freed first, then the child decremented and freed. -/
theorem depthFirst :
    SynchronousRelease [.heap 0, .heap 1] (start 2) []
      ((((start 2).eraseObject 0).replaceObject 1 (object 1 [])).eraseObject 1) :=
  .tail (.final rfl .singleThreaded rfl) <|
    .tail (.nonfinal rfl rfl) <|
      .tail (.final rfl .singleThreaded rfl) (.refl _ _)

/-- The child decremented first, then the parent and the child freed. -/
theorem anyOrder :
    SynchronousReleaseAny [.heap 0, .heap 1] (start 2) []
      ((((start 2).replaceObject 1 (object 1 [])).eraseObject 0).eraseObject 1) :=
  .tail (.step (.swap _ _ _) (.nonfinal rfl rfl)) <|
    .tail (.step (.refl _) (.final rfl .singleThreaded rfl)) <|
      .tail (.step (.refl _) (.final rfl .singleThreaded rfl)) (.refl _ _)

/-- Both orders end in the same state. -/
example :
    (((start 2).eraseObject 0).replaceObject 1 (object 1 [])).eraseObject 1 =
      (((start 2).replaceObject 1 (object 1 [])).eraseObject 0).eraseObject 1 :=
  depthFirst.final_unique anyOrder.synchronousRelease

/-- The parent and its child freed before the tagged item that precedes them. -/
theorem anyOrderTagged :
    SynchronousReleaseAny [.tagged 7, .heap 0] (start 1) []
      (((start 1).eraseObject 0).eraseObject 1) :=
  .tail (.step (.swap _ _ _) (.final rfl .singleThreaded rfl)) <|
    .tail (.step (.refl _) (.final rfl .singleThreaded rfl)) <|
      .tail (.step (.refl _) (.tagged _ _ _)) (.refl _ _)

/-- The depth-first run to the same state exists. -/
example :
    SynchronousRelease [.tagged 7, .heap 0] (start 1) []
      (((start 1).eraseObject 0).eraseObject 1) :=
  anyOrderTagged.synchronousRelease

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms SynchronousReleaseAny.synchronousRelease SynchronousRelease.synchronousReleaseAny
  SynchronousReleaseAny.final_unique SynchronousRelease.final_unique SynchronousReleaseAny.perm
  SynchronousReleaseAnyStep.diamond

end LeanCodegenTest.Runtime.ReleaseOrder
