/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A wrapper of a shaped body, through the wrapper route

The module imports only `Init`. For the parameterized inductive `Box`, the Lean 4.35 compiler
emits `Box.ctorIdx` as the wrapper `let _x.1 := Box.ctorIdx._redArg x; return _x.1`, whose
callee `Box.ctorIdx._redArg` (the argument reduction that drops the erased type parameter) is
an object `cases` on its parameter. The wrapper route (`Tactic.Codegen.Wrapper`) certifies the
body of `Box.ctorIdx._redArg` on the shaped route over the program of the inline-closure header,
and states `Box.ctorIdx.codegen.refines` as `ShapedModuleCallRefines` over the declaration of
`Box.ctorIdx._redArg` (`Closing.Input.wrapperCallRefines`, claim level 1, with the premises
`ParametersShaped` and `HeapBelowNext` at the entry).
-/

namespace LeanCodegenTest.Codegen.ModuleWrapper

/-- An empty box, or a box holding a value and a count. -/
inductive Box (α : Type) where
  | empty
  | full (a : α) (n : Nat)

end LeanCodegenTest.Codegen.ModuleWrapper
