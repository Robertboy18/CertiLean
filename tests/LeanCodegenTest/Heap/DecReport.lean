/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# `certify_codegen` on a final `dec` of an object that is not a constructor

The Clight runtime frees only constructors (`ConstructorFree`, `ConstructorRelease` in
`LeanCodegen/Simulation/Concrete/Layers/RefCount.lean`), and the counted final decrement steps
`countedDecReleaseRecursive` and `countedCheckedDecReleaseRecursive` ask for a constructor at
every state of their fact (`not_cascade_of_closureCell` in `Heap/CountedRelease.lean` of these
tests). Each function below takes an owned object of another kind (the `export` attribute turns
off borrow inference, so Lean 4.35 emits `lean_dec(x)` before the return) and returns a scalar.
`certify_codegen` reports each one as not certified, with the body validator's hole at the
nonpersistent `dec` (phase G): a closure, a string, an array, a `Nat` (an MPZ object above
`2^63`), a thunk and a reference. The run-check route (`Tactic.Codegen.RunCheck`) does not take
them either: it takes a body only when every object it releases is a constructor
(`RunCheck.candidate`), and the `Nat` is released by `lean_dec`, which the run check has no node
for.
-/

namespace LeanCodegenTest.Heap.DecReport

/-- Drops an owned closure. -/
@[export lean_codegen_test_drop_closure]
def dropClosure (_f : UInt32 → UInt32) (x : UInt32) : UInt32 := x

/-- certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Heap.DecReport.dropClosure (witness hole): dec _f.1; -/
#guard_msgs (drop warning, error, substring := true) in
certify_codegen dropClosure

/-- Drops an owned string. -/
@[export lean_codegen_test_drop_string]
def dropString (_s : String) (x : UInt32) : UInt32 := x

/-- certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Heap.DecReport.dropString (witness hole): dec _s.1; -/
#guard_msgs (drop warning, error, substring := true) in
certify_codegen dropString

/-- Drops an owned array. -/
@[export lean_codegen_test_drop_array]
def dropArray (_a : Array UInt32) (x : UInt32) : UInt32 := x

/-- certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Heap.DecReport.dropArray (witness hole): dec _a.1; -/
#guard_msgs (drop warning, error, substring := true) in
certify_codegen dropArray

/-- Drops an owned natural number, an MPZ object when it is at least `2^63`. -/
@[export lean_codegen_test_drop_nat]
def dropNat (_n : Nat) (x : UInt32) : UInt32 := x

/-- certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Heap.DecReport.dropNat (witness hole): dec _n.1; -/
#guard_msgs (drop warning, error, substring := true) in
certify_codegen dropNat

/-- Drops an owned thunk. -/
@[export lean_codegen_test_drop_thunk]
def dropThunk (_t : Thunk UInt32) (x : UInt32) : UInt32 := x

/-- certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Heap.DecReport.dropThunk (witness hole): dec _t.1; -/
#guard_msgs (drop warning, error, substring := true) in
certify_codegen dropThunk

/-- Drops an owned reference. -/
@[export lean_codegen_test_drop_ref]
def dropRef (_r : IO.Ref UInt32) (x : UInt32) : UInt32 := x

/-- certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Heap.DecReport.dropRef (witness hole): dec _r.1; -/
#guard_msgs (drop warning, error, substring := true) in
certify_codegen dropRef

end LeanCodegenTest.Heap.DecReport
