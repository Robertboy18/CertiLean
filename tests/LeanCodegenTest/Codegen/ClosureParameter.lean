/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify
import LeanCodegen.Passes.Boxing.Calls

/-!
# Applications of a closure the body receives

A body that applies a closure value it did not allocate, `let x := f a₁ … aₙ` with `f` a
parameter (`LetValue.fvar`), has no node on the line route (`Closing.lineValueCheck` is `false`
at `.fvar`) or in the body validator, so `certify_codegen` rejects it in the phase S.

* `applyParam` (`f a`, `lean_apply_1`) and `applyTwo` (`f a b`, `lean_apply_2`) are rejected:
  the shapes of most of the Init/Std functions whose only blocker is a closure application.
* `applyMany` applies a closure to 17 arguments, above `closureMaxArgs`, where the emitter calls
  `lean_apply_m` on an argument array: it stays outside any route of `lean_apply_n`.
* `lineCheck_fvar`: the line check rejects a closure application.
* `entryCountedRefines_of_closureApplication`: for every checked program, Clight function,
  declaration, headroom and arity table, a body that starts with a closure application meets
  `EndToEnd.EntryCountedRefines`, because its source model (`Source.Model.prims`, whose
  `applyClosure` is empty) has no run through the application. This covers all programs. A route
  for these bodies therefore has to state the claim at closure applications that have runs,
  `EntryCountedRefinesWith … globals (Runtime.saturatingApplyClosure call)`
  (`DecideTests.SharedApplication.applyLet_runs` runs such a body there), under a premise on
  `lean_apply_n`; a claim at `EntryCountedRefines` would hold of every C function.
-/

namespace LeanCodegen.Tactic.ClosureParameterTests

/-- A closure parameter applied to one argument. -/
def applyParam (f : Nat → Nat) (a : Nat) : Nat := f a

/--
error: certify_codegen: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let _x.3 := f.1 a.2 is not an erased value, a small natural literal or a scalar literal
  line: let _x.3 := f.1 a.2: a closure application, a scalar projection, a partial application, a reset or a reuse, which the line route does not take
-/
#guard_msgs (drop warning, all) in
certify_codegen applyParam

/-- A closure parameter applied to two arguments. -/
def applyTwo (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b

/--
error: certify_codegen: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let _x.4 := f.1 a.2 b.3 is not an erased value, a small natural literal or a scalar literal
  line: let _x.4 := f.1 a.2 b.3: a closure application, a scalar projection, a partial application, a reset or a reuse, which the line route does not take
-/
#guard_msgs (drop warning, all) in
certify_codegen applyTwo

/-- A closure parameter applied to 17 arguments, past `closureMaxArgs`. -/
def applyMany (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat) (a : Nat) : Nat :=
  f a a a a a a a a a a a a a a a a a

/--
error: certify_codegen: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let _x.3 := f.1 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 is not an erased value, a small natural literal or a scalar literal
  line: let _x.3 := f.1 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2: a closure application, a scalar projection, a partial application, a reset or a reuse, which the line route does not take
-/
#guard_msgs (drop warning, all) in
certify_codegen applyMany

open Lean Lean.Compiler.LCNF in
/-- The line check rejects `let y := f a; return y`. -/
example : LeanCodegen.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) `g [⟨`f⟩, ⟨`a⟩]
    (.let ⟨⟨`y⟩, `y, .const ``Nat [], .fvar ⟨`f⟩ #[.fvar ⟨`a⟩]⟩ (.return ⟨`y⟩)) = false := rfl

open Lean Lean.Compiler.LCNF LeanCodegen.CompCert.V318.Concrete in
/-- A body that starts with a closure application meets `EntryCountedRefines` at every checked
program and Clight function: the source model has no run through the application. -/
theorem entryCountedRefines_of_closureApplication (program : CheckedProgram)
    (function : LeanCodegen.CompCert.V318.Clight.Function) (declaration : Decl .impure)
    (headroom : Nat) (globals : GlobalInfo) {decl : LetDecl .impure} {next : Code .impure}
    {closure : FVarId} {arguments : Array (Arg .impure)}
    (value_eq : decl.value = .fvar closure arguments) :
    LeanCodegen.EndToEnd.EntryCountedRefines program function declaration (.let decl next)
      headroom globals := by
  intro _ _ _ _ _ _ _ execution
  obtain ⟨_, _, step, _⟩ := (LeanCodegen.Exec.let_iff _ _ _ _ _ _).mp execution
  rw [value_eq] at step
  obtain ⟨_, _, _, _, apply⟩ := LeanCodegen.Runtime.evalLet_closureApply_data step
  exact apply.elim

/--
info: 'LeanCodegen.Tactic.ClosureParameterTests.entryCountedRefines_of_closureApplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (drop warning, all) in
#print axioms entryCountedRefines_of_closureApplication

end LeanCodegen.Tactic.ClosureParameterTests
