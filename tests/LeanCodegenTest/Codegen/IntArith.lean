/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Certify on the `Int` arithmetic calls

The source model steps the `Int` arithmetic externs of `Source.Model.IntOp` (`Int.add`, `Int.neg`,
…; `Prim.intArith`), but no certify route calls their contracts yet. `addOf` (`x + y`, a call of
`Int.add`) and `negOf` (`-x`, a call of `Int.neg`) are rejected with the same residual verdict as
`powOf` (`x ^ n`, a call of `Int.pow`, which is outside the table): the body search has no case for
the call node.
-/

namespace LeanCodegenTest.Codegen.IntArith

/-- The sum of two integers: its compiled body is the call of `Int.add`. -/
def addOf (x y : Int) : Int := x + y

/-- The negation of an integer: its compiled body is the call of `Int.neg`. -/
def negOf (x : Int) : Int := -x

/-- A power of an integer: its compiled body is the call of `Int.pow`. -/
def powOf (x : Int) (n : Nat) : Int := x ^ n

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Codegen.IntArith.addOf (witness hole, without node checks): let _x.3 := Int.add x.1
y.2; the search has no case for this node, and the search with node checks leaves a hole at it or
above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen addOf

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Codegen.IntArith.negOf (witness hole, without node checks): let _x.2 := Int.neg x.1;
the search has no case for this node, and the search with node checks leaves a hole at it or above
it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen negOf

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Codegen.IntArith.powOf (witness hole, without node checks): let _x.3 := Int.pow x.1
n.2; the search has no case for this node, and the search with node checks leaves a hole at it or
above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen powOf

end LeanCodegenTest.Codegen.IntArith
