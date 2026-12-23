/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Linked

/-!
# A function of Lean's runtime that only calls a Lean function

`Array.toList` is `@[extern "lean_array_to_list"]`. This C++ function of Lean's runtime makes one
call, of `lean_array_to_list_impl`, which is the C name of the exported Lean function
`Array.toListImpl`. The linker defines it as the declaration `Array.toList._forward` with that call
(`Decide.runtimeForwards`).

`Vector.toList` calls `Array.toList` and nothing else. `certilean Vector.toList with_imports`
certifies the C file that defines the runtime function, its implementation and the loop of the
implementation. The claim, `EndToEnd.CountedContractArrayModuleCallRefines`, covers every run of the
body that returns, from every memory where the counts are ready and the arrays can be read
(`ArrayCall.ReadTie`). It has no premise about `lean_array_to_list`. It is about this one function.
-/

namespace CertiLean.Tactic.LinkedForwardTests

open CertiLean.EndToEnd

/--
info: certilean: checking the C file with recompiled imports [Array.toListImpl,
 _private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold._at_.Array.toListImpl.spec_0._redArg,
 Array.toListImpl._redArg]
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Vector.toList with_imports

/-- The certified program holds the bodies of `Vector.toList`, of the runtime function and of its
implementation, and the two functions that the implementation calls. -/
example := (Vector.toList.certified.refines : CountedContractArrayModuleCallRefines _
  Vector.toList.certified.program
  ([Vector.toList.certified.input,
    Vector.toList.certified.callee.Array.toList._forward.input,
    Vector.toList.certified.callee.Array.toListImpl.input, _, _].map Closing.Input.declaration)
  Vector.toList.certified.function Vector.toList.certified.declaration Vector.toList.certified.code)

end CertiLean.Tactic.LinkedForwardTests
