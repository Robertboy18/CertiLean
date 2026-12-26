/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Passes.Boxing.Calls
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls
import CertiLeanTest.Certify.EarlierDecision

/-!
# Closure applications to erased arguments in an owned head

A body that holds an owned object parameter until a closure application, whose other arguments
are erased (a proof that the parameter has the matched shape, or the state token of `EST` and
`EIO`), applies the closure in its owned head, before the last release. Such an application is
`ClosureOwnedBodyReady.apply`: it consumes the closure and its variable arguments, which the owned
locals hold, and passes each erased argument as the `lean_box(0)` of the inline-closure header.

* `pfilterCopy` is `Option.pfilter`, declared as in its library module: a `cases` block on the
  owned `Option` parameter whose `some` arm applies the closure to the field and the proof, then
  branches on the result: certified.
* `tryCatchCopy` is `EST.tryCatch` and `catchCopy` is `EIO.catchExceptions`, declared as in their
  library modules: the action applied to the state token heads the body, then a `cases` block on
  its result whose `error` arm applies the handler to the exception and the state token. An
  application that heads the body before a `cases` block on its result is
  `ClosureCasesReadyWith.applyCases`, which passes erased arguments the same way: certified.
* `applyProofCases` applies its closure parameter to a parameter and a proof, an erased argument,
  then branches on the result: the same `applyCases` step, certified.
* `findProof` applies its closure parameter to a proof in a body that calls itself in tail
  position: such a body is outside the counted closure route, so the validator still leaves a hole
  at the application.
-/

namespace CertiLean.Tactic.ErasedApplyTests

universe u

/-- `Option.pfilter`, declared as in its library module. -/
@[inline] def pfilterCopy {α : Type u} (o : Option α) (p : (a : α) → o = some a → Bool) :
    Option α :=
  match o with
  | none => none
  | some a => bif p a rfl then o else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pfilterCopy

/-- `EST.tryCatch`, declared as in its library module. -/
@[always_inline, inline]
def tryCatchCopy {ε σ α : Type} (x : EST ε σ α) (handle : ε → EST ε σ α) : EST ε σ α :=
  fun s => match x s with
  | .ok a s => .ok a s
  | .error e s => handle e s

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tryCatchCopy

/-- `EIO.catchExceptions`, declared as in its library module. -/
@[always_inline, inline]
def catchCopy {ε α : Type} (act : EIO ε α) (h : ε → BaseIO α) : BaseIO α :=
  fun s => match act s with
  | .ok a s     => .mk a s
  | .error ex s => h ex s

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean catchCopy

/-- A `cases` block on the result of a closure application to an erased argument, at the head of
the body. -/
def applyProofCases (f : (n : Nat) → n = n → Option Nat) (n : Nat) : Nat :=
  match f n rfl with
  | none => 0
  | some k => k

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyProofCases

/-- A closure application to an erased argument in a body with a self tail call. -/
def findProof (f : (n : Nat) → n = n → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => if f x rfl then x else findProof f xs

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLean.Tactic.ErasedApplyTests.findProof
-/
#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean_before_passes findProof

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean findProof
example := (findProof.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

/-- Keep a separate ordinary call before the application of the closure. -/
@[noinline] def applyAt {α : Sort u} (f : α → Nat) (a : α) := f a

/-- The proof is erased at the call site, but the generic callee takes an object.
The caller has to run `lean_box(0)` before calling `applyAt._redArg`. -/
def atProof (f : True → Nat) := applyAt f True.intro

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atProof

example := (atProof.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := false, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

open Lean.Compiler.LCNF CompCert.V318.Concrete.Runtime in
/-- An external call cannot use the ordinary call setup rule, with the header of `lean_box` or
without it. -/
example {program runtime projectionIds runtimeHeader primitives functions}
    (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (index : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) {name : Lean.Name} {arguments : Array (Arg .impure)}
    {info : EmitC.Direct.FunctionInfo} (value : declaration.value = .fap name arguments)
    (found : EmitC.Direct.requireFunction callee.directContext name = .ok info)
    (external : info.callMode ≠ .ordinary) :
    RouteWitness.memberCheck profile module P callee (.call index .leaf) declaration next =
      false := by
  refine Bool.eq_false_iff.mpr fun checked => ?_
  unfold RouteWitness.memberCheck BodyModule.checkPresentCallUsing at checked
  simp only [value, found] at checked
  repeat' split at checked
  all_goals simp_all

end CertiLean.Tactic.ErasedApplyTests
