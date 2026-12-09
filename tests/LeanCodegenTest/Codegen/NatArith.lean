/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the contract route at calls of `Nat.add` and `Nat.sub`

The C of a function that calls `Nat.add` or `Nat.sub` calls `lean_nat_add` or `lean_nat_sub`
(lean.h): on two tagged naturals whose result is tagged it computes it inline, otherwise it calls
the runtime function `lean_nat_big_add` or `lean_nat_big_sub`, or boxes the result through
`lean_usize_to_nat`. The lowering defines their Clight1 bodies and declares the big functions
(`ToClight.natArithDefinitions`), and `certify_codegen` certifies `addOf` (`x + y`) and `subOf`
(`x - y`) on the contract route (the fragment `contract`): the generated theorem
`f.codegen.refines` is `EndToEnd.NatArithCallRefines` over the generated program, function,
declaration and body, claim level 1 under the contract scope extended by the contracts of
`Contract.NatArith.family`, at every entry world and entry heap whose ghost
`MpzGhost.withWord entry entryHeap` ties the source heap.

The slice of the arithmetic in the assembled program is `NatArithRun.Slice.ofInput` at the
generated input, so these claims are instances of every premise of that theorem.

`width` (`s.stop - s.start`) and `total` (`s.start + s.stop`) project the fields of a structure
before the call: they are decided at the inline-closure header, and their claims are
`EndToEnd.HeaderNatArithCallRefines`, whose slice takes the Clight1 `lean_unbox` of that header.

`mulOf` (`x * y`) calls `Nat.mul`, whose `lean_nat_mul` the lowering does not define, and stays
rejected.
-/

namespace LeanCodegenTest.Codegen.NatArith

/-- The sum of two naturals: its compiled body is the call of `Nat.add`. -/
def addOf (x y : Nat) : Nat := x + y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addOf

/-- The claim of `addOf`: its Clight function refines its body under the contracts of the
big-number functions and of the Nat arithmetic, and the memory-reading invariant. -/
theorem addOf_natArithCallRefines :
    LeanCodegen.EndToEnd.NatArithCallRefines addOf.codegen.program addOf.codegen.function
      addOf.codegen.declaration addOf.codegen.code :=
  addOf.codegen.refines

/-- The program of `addOf` is assembled with the LP64 header. -/
example : addOf.codegen.input.inlineClosure = false := rfl

/-- The truncated difference of two naturals: its compiled body is the call of `Nat.sub`. -/
def subOf (x y : Nat) : Nat := x - y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen subOf

/-- The claim of `subOf`, as for `addOf`. -/
theorem subOf_natArithCallRefines :
    LeanCodegen.EndToEnd.NatArithCallRefines subOf.codegen.program subOf.codegen.function
      subOf.codegen.declaration subOf.codegen.code :=
  subOf.codegen.refines

/-- Two naturals as the fields of a structure. -/
structure Span where
  start : Nat
  stop : Nat

/-- The width of a span: its compiled body projects both fields of the borrowed object before the
call of `Nat.sub`, so it is decided at the inline-closure header, whose profile has the
projection facts. -/
def width (s : Span) : Nat := s.stop - s.start

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen width

/-- The claim of `width`: its Clight function refines its body at the inline-closure header under
the contracts of the big-number functions and of the Nat arithmetic. -/
theorem width_headerNatArithCallRefines :
    LeanCodegen.EndToEnd.HeaderNatArithCallRefines width.codegen.program width.codegen.function
      width.codegen.declaration width.codegen.code :=
  width.codegen.refines

/-- The program of `width` is assembled with the inline-closure header. -/
example : width.codegen.input.inlineClosure = true := rfl

/-- The sum of the fields of a span, as `width` with `Nat.add`. -/
def total (s : Span) : Nat := s.start + s.stop

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen total

/-- The claim of `total`, as for `width`. -/
theorem total_headerNatArithCallRefines :
    LeanCodegen.EndToEnd.HeaderNatArithCallRefines total.codegen.program total.codegen.function
      total.codegen.declaration total.codegen.code :=
  total.codegen.refines

/-- The product of two naturals: its compiled body is the call of `Nat.mul`. -/
def mulOf (x y : Nat) : Nat := x * y

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegenTest.Codegen.NatArith.mulOf (witness hole, without node checks): let _x.3 := Nat.mul x.1
y.2; the search has no case for this node, and the search with node checks leaves a hole at it or
above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen mulOf

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains (`LeanCodegenTest.Codegen.NatArith.mulOf ++ `codegen.refines)
    then throwError "mulOf.codegen.refines was added"
  trivial

end LeanCodegenTest.Codegen.NatArith
