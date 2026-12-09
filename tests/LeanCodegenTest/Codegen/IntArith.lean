/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Certify on the `Int` arithmetic calls

The C of a function that calls `Int.add`, `Int.sub` or `Int.mul` calls `lean_int_add`,
`lean_int_sub` or `lean_int_mul` (lean.h): on two tagged integers it computes the `int64_t` result
inline and boxes it through `lean_int64_to_int`, otherwise it calls the runtime function
`lean_int_big_add`, `lean_int_big_sub` or `lean_int_big_mul`. The lowering defines their Clight1
bodies and declares the big functions (`ToClight.intArithDefinitions`), and `certify_codegen`
certifies `addOf` (`x + y`), `subOf` (`x - y`) and `mulOf` (`x * y`) on the contract route: the
generated theorem `f.codegen.refines` is `EndToEnd.IntArithCallRefines` over the generated
program, function, declaration and body, claim level 1 under the contract scope extended by the
contracts of `Contract.IntArith.family`, at every entry world and entry heap whose ghost
`MpzGhost.withWord entry entryHeap` ties the source heap.

The slice of the arithmetic in the assembled program is `IntArithRun.Slice.ofInput` at the
generated input, so these claims are instances of every premise of that theorem; `addOf` is
assembled with the LP64 header, whose `lean_unbox` is external.

`width` (`s.stop - s.start`) projects the fields of a structure before the call: it is decided at
the inline-closure header, whose `lean_unbox` has a Clight1 body, and its claim is
`EndToEnd.HeaderIntArithCallRefines`.

`negOf` (`-x`, a call of `Int.neg`), `divOf` (`x / y`, a call of `Int.ediv`) and `powOf` (`x ^ n`,
a call of `Int.pow`, which is outside the table) are rejected: the body search has no case for the
call node.
-/

namespace LeanCodegenTest.Codegen.IntArith

/-- The sum of two integers: its compiled body is the call of `Int.add`. -/
def addOf (x y : Int) : Int := x + y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addOf

/-- The claim of `addOf`: its Clight function refines its body under the contracts of the
big-number functions and of the `Int` arithmetic, and the memory-reading invariant. -/
theorem addOf_intArithCallRefines :
    LeanCodegen.EndToEnd.IntArithCallRefines addOf.codegen.program addOf.codegen.function
      addOf.codegen.declaration addOf.codegen.code :=
  addOf.codegen.refines

/-- The program of `addOf` is assembled with the LP64 header. -/
example : addOf.codegen.input.inlineClosure = false := rfl

/-- The difference of two integers: its compiled body is the call of `Int.sub`. -/
def subOf (x y : Int) : Int := x - y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen subOf

/-- The claim of `subOf`, as for `addOf`. -/
theorem subOf_intArithCallRefines :
    LeanCodegen.EndToEnd.IntArithCallRefines subOf.codegen.program subOf.codegen.function
      subOf.codegen.declaration subOf.codegen.code :=
  subOf.codegen.refines

/-- The product of two integers: its compiled body is the call of `Int.mul`. -/
def mulOf (x y : Int) : Int := x * y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen mulOf

/-- The claim of `mulOf`, as for `addOf`. -/
theorem mulOf_intArithCallRefines :
    LeanCodegen.EndToEnd.IntArithCallRefines mulOf.codegen.program mulOf.codegen.function
      mulOf.codegen.declaration mulOf.codegen.code :=
  mulOf.codegen.refines

/-- Two integers as the fields of a structure. -/
structure Span where
  start : Int
  stop : Int

/-- The width of a span: its compiled body projects both fields of the borrowed object before the
call of `Int.sub`, so it is decided at the inline-closure header, whose profile has the projection
facts. -/
def width (s : Span) : Int := s.stop - s.start

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen width

/-- The claim of `width`: its Clight function refines its body at the inline-closure header under
the contracts of the big-number functions and of the `Int` arithmetic. -/
theorem width_headerIntArithCallRefines :
    LeanCodegen.EndToEnd.HeaderIntArithCallRefines width.codegen.program width.codegen.function
      width.codegen.declaration width.codegen.code :=
  width.codegen.refines

/-- The program of `width` is assembled with the inline-closure header. -/
example : width.codegen.input.inlineClosure = true := rfl

/-- The negation of an integer: its compiled body is the call of `Int.neg`. -/
def negOf (x : Int) : Int := -x

/-- The Euclidean quotient of two integers: its compiled body is the call of `Int.ediv`. -/
def divOf (x y : Int) : Int := x / y

/-- A power of an integer: its compiled body is the call of `Int.pow`. -/
def powOf (x : Int) (n : Nat) : Int := x ^ n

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
LeanCodegenTest.Codegen.IntArith.divOf (witness hole, without node checks): let _x.3 := Int.ediv x.1
y.2; the search has no case for this node, and the search with node checks leaves a hole at it or
above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen divOf

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Codegen.IntArith.powOf (witness hole, without node checks): let _x.3 := Int.pow x.1
n.2; the search has no case for this node, and the search with node checks leaves a hole at it or
above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen powOf

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    for f in [`negOf, `divOf, `powOf] do
      if (← Lean.getEnv).contains (`LeanCodegenTest.Codegen.IntArith ++ f ++ `codegen.refines)
      then throwError "{f}.codegen.refines was added"
  trivial

end LeanCodegenTest.Codegen.IntArith
