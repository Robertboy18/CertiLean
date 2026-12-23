/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Closure.AppliedPass

/-!
# Closure applications between the other nodes of a body

The node `apply` of the body validator (`checkApply`, `BodyModule.checkBody`) and the module route
that uses it (`Counted.certifyApplied`), which `certilean_applied` runs alone:

* `applyAfterCall` applies its parameter to the result of a member that applies it too, and calls
  the member again after the application;
* `applyInArm` applies its parameter in one arm of a `cases` block;
* `applyErasedCall` calls a member that applies closures at an erased argument, as `IO.lazyPure`
  does;
* `rejects_empty` and `rejects_seventeen`: the check rejects the application of a variable to no
  argument and to more than `closureMaxArgs` arguments, in every emitter context;
* `rejects_checkAtWith`: the validator without closure applications rejects the node, at every
  profile, module and body.
-/

namespace CertiLeanTest.Closure.ApplyAnywhere

open Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime

/-- A member that applies its closure parameter. -/
@[noinline] def once (f : @& (Nat → Nat)) (a : Nat) : Nat := f a

/-- An application between two calls of a member that applies closures. -/
def applyAfterCall (f : @& (Nat → Nat)) (a : Nat) : Nat := once f (f (once f a))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_applied applyAfterCall

/-- An application in one arm of a `cases` block. -/
def applyInArm (f : @& (Nat → Nat)) (b : Bool) (a : Nat) : Nat := if b then once f (f a) else a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_applied applyInArm

/-- A member with a type parameter that the caller passes erased. -/
@[noinline] def onceErased (α : Type) (f : @& (Unit → α)) : α := f ()

/-- A call of a member that applies closures at an erased argument. -/
def applyErasedCall (α : Type) (f : @& (Unit → α)) : α := onceErased α f

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_applied applyErasedCall

/-- The check rejects an application to no argument. -/
theorem rejects_empty (boxed : Bool) (directContext : Direct.Context)
    (declaration : LetDecl .impure) (closure : Lean.FVarId)
    (value : declaration.value = .fvar closure #[]) :
    checkApply boxed directContext declaration = false := by
  simp [checkApply, value]

/-- The check rejects an application to more than `closureMaxArgs` arguments. -/
theorem rejects_seventeen (boxed : Bool) (directContext : Direct.Context)
    (declaration : LetDecl .impure) (closure : Lean.FVarId) (arguments : Array (Arg .impure))
    (value : declaration.value = .fvar closure arguments)
    (large : RuntimeHeaderClight.closureMaxArgs < arguments.size) :
    checkApply boxed directContext declaration = false := by
  simp [checkApply, value, Nat.not_le.mpr large]

/-- The validator without closure applications rejects the node `apply`. -/
theorem rejects_checkAtWith {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives} {functions : Lean.Name → Option Clight.Function}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (counted drops : Bool) (next : BodyWitness)
    (code : Code .impure) :
    module.checkAtWith profile P callee counted drops (.apply next) code = false := by
  cases code <;> simp [BodyModule.checkAtWith, BodyModule.checkBody]

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms rejects_empty rejects_seventeen rejects_checkAtWith

end CertiLeanTest.Closure.ApplyAnywhere
