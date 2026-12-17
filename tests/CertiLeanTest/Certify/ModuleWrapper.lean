/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# The constructor index of a parameterized inductive

Lean 4.35 compiled `Box.ctorIdx` as a wrapper around `Box.ctorIdx._redArg`, which selected
the index by casing on the object. Lean 4.37 redirects the same source name to
`Box.ctorIdx._impl`, which calls `lean_obj_tag_nat`. The checker reports
`Box.ctorIdx.certified.refines` for that implementation, with no extra entry premise.
-/

namespace CertiLeanTest.Certify.ModuleWrapper

/-- An empty box, or a box holding a value and a count. -/
inductive Box (α : Type) where
  | empty
  | full (a : α) (n : Nat)

end CertiLeanTest.Certify.ModuleWrapper
