/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.ResetCallsCheck
import CertiLean.Simulation.Concrete.Body.ResetHeldCheck
import CertiLean.Simulation.Concrete.Heap.Reset.HeldStepsWith

/-!
# The check of the releases before the reuse switch of a reset block, on examples

`resetHeldSteps` takes the release `dec m` of an owned local `m` out of the owned locals, puts the
local of a boxed scalar `let` in front of them, and stops at the first code that is neither a
call `let` it accepts, nor such a `let`, nor such a release. The examples
below evaluate it by definitional unfolding on closed code with the call check that accepts no
call, in every direct context, and
`resetHeldSteps_sound` turns the first one into a `ResetHeldReady` fact for every certificate,
checked program, runtime, primitives, direct context, generated function and signatures: the premise
`steps` of `LocatedEntryRelation.countedResetHeldCountedRecursive` holds there.

`resetHeldSteps_of_resetBodyLets` compares it with `resetBodyLets` for every program: when
`resetBodyLets` reaches a reuse join point through `let`s that bind none of the token, the flag
and the masked locals, `resetHeldSteps` reaches the same join point with the same owned locals and
cost.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Heap.ResetHeldCheck

private def checkIncrementDelete (context : Direct.Context) (victim : FVarId) (budget : Nat) : Bool :=
  let object : FVarId := ⟨`object⟩
  checkResetDecision false context (fun _ _ => none) ⟨`token⟩ ⟨`flag⟩ [] (fun _ _ _ => false)
    (fun live room _ => live.length == 2 && room == 0) 1 [] [object] budget
    (.inc object 1 true false (.del victim (.return object)))

example (context : Direct.Context) : checkIncrementDelete context ⟨`token⟩ 1 = true := rfl
example (context : Direct.Context) : checkIncrementDelete context ⟨`another⟩ 1 = false := rfl
example (context : Direct.Context) : checkIncrementDelete context ⟨`token⟩ 0 = false := rfl

/-- The release of the owned local `m` before `return m`: `m` leaves the owned locals, at no
cost, and the steps stop at the `return`, in every direct context. -/
theorem release_steps {context : Direct.Context} :
    resetHeldSteps context (fun _ _ => none) { name := `t } { name := `f } [] [] [{ name := `m }]
        (.dec { name := `m } 1 true false none (.return { name := `m })) =
      ([], 0, .return { name := `m }) := by
  rfl

/-- A release of a local that is not owned ends the steps before it: the owned locals, the cost
and the code are unchanged, in every direct context. -/
theorem release_not_owned {context : Direct.Context} :
    resetHeldSteps context (fun _ _ => none) { name := `t } { name := `f } [] [] [{ name := `m }]
        (.dec { name := `n } 1 true false none (.return { name := `m })) =
      ([{ name := `m }], 0, .dec { name := `n } 1 true false none (.return { name := `m })) := by
  rfl

/-- A boxed scalar `let b := ◾` and the release of `m` before `return b`: `b` is owned in place of
`m`, at no cost, in every direct context. -/
theorem boxed_release_steps {context : Direct.Context} :
    resetHeldSteps context (fun _ _ => none) { name := `t } { name := `f } [] [] [{ name := `m }]
        (.let ⟨{ name := `b }, `b, ImpureType.object, .erased⟩
          (.dec { name := `m } 1 true false none (.return { name := `b }))) =
      ([{ name := `b }], 0, .return { name := `b }) := by
  rfl

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context}

/-- The release of `m` meets `ResetHeldReady` before `return m`, from the owned locals `[m]` to
none, at cost `0`, for every certificate, checked program, runtime, primitives, direct context,
generated function and signatures. -/
theorem release_ready {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)} :
    ResetHeldReady certified program runtime primitives directContext caller signatures
      { name := `t } { name := `f } [] (.return { name := `m }) [] [{ name := `m }]
      (.dec { name := `m } 1 true false none (.return { name := `m })) [] 0 :=
  resetHeldSteps_sound CoveredCallsChecked.none release_steps

/-- The boxed scalar `let` and the release meet `ResetHeldReady` before `return b`, from `[m]` to
`[b]`, at cost `0`, for every certificate, checked program, runtime, primitives, direct context,
generated function and signatures. -/
theorem boxed_release_ready {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)} :
    ResetHeldReady certified program runtime primitives directContext caller signatures
      { name := `t } { name := `f } [] (.return { name := `b }) [] [{ name := `m }]
      (.let ⟨{ name := `b }, `b, ImpureType.object, .erased⟩
        (.dec { name := `m } 1 true false none (.return { name := `b }))) [{ name := `b }] 0 :=
  resetHeldSteps_sound CoveredCallsChecked.none boxed_release_steps

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- When `resetBodyLets` reaches a join point whose body is a `cases`, from the owned locals
`held`, through `let`s that bind none of `token`, `flag` and `masked`, `resetHeldSteps` from
`held` reaches the same join point with the same owned locals and cost: the steps it accepts there
include those of `resetBodyLets`, for every direct context, call check, token, flag, list of masked
locals, join point, `cases`, list of counted locals, list of owned locals and code. -/
theorem resetHeldSteps_of_resetBodyLets {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {token flag : FVarId} {masked : List FVarId} {reuseJoin : FunDecl .impure}
    {cases : Cases .impure} :
    ∀ {known held : List FVarId} {code : Code .impure} {lets : List (LetDecl .impure)}
      {held' : List FVarId} {cost : Nat},
      resetBodyLets call held code = (lets, held', cost, .jp reuseJoin (.cases cases)) →
      lets.all (fun declaration => token != declaration.fvarId &&
        flag != declaration.fvarId && masked.all (· != declaration.fvarId)) = true →
      resetHeldSteps context call token flag masked known held code =
        (held', cost, .jp reuseJoin (.cases cases))
  | _, held, .let declaration next, lets, held', cost, found, fresh => by
      unfold resetBodyLets at found
      split at found
      · rename_i checks
        simp only [Bool.and_eq_true] at checks
        obtain ⟨scalar, notHeld⟩ := checks
        generalize tailEq : resetBodyLets call (declaration.fvarId :: held) next = tail at found
        obtain ⟨tailLets, tailHeld, tailCost, tailRest⟩ := tail
        simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl, rfl⟩ := found
        rw [List.all_cons, Bool.and_eq_true] at fresh
        obtain ⟨headFresh, tailFresh⟩ := fresh
        unfold resetHeldSteps resetHeldStepsWith resetHeldStepsAt
        rw [ite_eq_left (by simpa only [scalar, notHeld, Bool.true_and] using headFresh)]
        exact resetHeldSteps_of_resetBodyLets tailEq tailFresh
      · rename_i notBoxed
        split at found
        · rename_i kept callCost stepped
          generalize tailEq : resetBodyLets call (declaration.fvarId :: kept) next = tail at found
          obtain ⟨tailLets, tailHeld, tailCost, tailRest⟩ := tail
          simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl⟩ := found
          rw [List.all_cons, Bool.and_eq_true] at fresh
          obtain ⟨headFresh, tailFresh⟩ := fresh
          unfold resetCallStep at stepped
          split at stepped
          · rename_i flags ids stepCost accepted
            split at stepped
            · rename_i checks
              split at stepped
              · rename_i remaining consumed
                simp only [Option.some.injEq, Prod.mk.injEq] at stepped
                obtain ⟨rfl, rfl⟩ := stepped
                have tail := resetHeldSteps_of_resetBodyLets (context := context) (known := [])
                  tailEq tailFresh
                unfold resetHeldSteps resetHeldStepsWith at tail
                unfold resetHeldSteps resetHeldStepsWith resetHeldStepsAt
                rw [ite_eq_right (fun boxed => notBoxed (by
                  simp only [Bool.and_eq_true] at boxed ⊢
                  exact boxed.1.1.1))]
                simp only [accepted]
                rw [ite_eq_left (by simpa only [checks, Bool.true_and] using headFresh), consumed]
                simp only [tail]
              · cases stepped
            · cases stepped
          · cases stepped
        · simp only [Prod.mk.injEq] at found
          cases found.2.2.2
  | _, held, .jp decl body, lets, held', cost, found, _ => by
      simp only [resetBodyLets, Prod.mk.injEq, Code.jp.injEq] at found
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := found
      simp only [resetHeldSteps, resetHeldStepsWith, resetHeldStepsAt]
  | _, _, .fun .., _, _, _, found, _
  | _, _, .jmp .., _, _, _, found, _
  | _, _, .cases .., _, _, _, found, _
  | _, _, .return .., _, _, _, found, _
  | _, _, .unreach .., _, _, _, found, _
  | _, _, .oset .., _, _, _, found, _
  | _, _, .uset .., _, _, _, found, _
  | _, _, .sset .., _, _, _, found, _
  | _, _, .setTag .., _, _, _, found, _
  | _, _, .inc .., _, _, _, found, _
  | _, _, .dec .., _, _, _, found, _
  | _, _, .del .., _, _, _, found, _ => by
      simp [resetBodyLets] at found

/-- The premises of `resetHeldSteps_of_resetBodyLets` hold with no `let`s, for every direct context,
call check, token, flag, list of masked locals, join point, `cases`, list of counted locals and list
of owned locals. -/
theorem resetHeldSteps_of_resetBodyLets_nil {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {token flag : FVarId} {masked : List FVarId} {reuseJoin : FunDecl .impure}
    {cases : Cases .impure} {known held : List FVarId} :
    resetHeldSteps context call token flag masked known held (.jp reuseJoin (.cases cases)) =
      (held, 0, .jp reuseJoin (.cases cases)) :=
  resetHeldSteps_of_resetBodyLets (lets := []) (by simp only [resetBodyLets]) rfl

end ByteComparisons

end CertiLeanTest.Heap.ResetHeldCheck

/-- info: 'CertiLeanTest.Heap.ResetHeldCheck.release_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiLeanTest.Heap.ResetHeldCheck.release_ready

/-- info: 'CertiLean.CompCert.V318.Concrete.Runtime.checkResetDecision_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.checkResetDecision_sound

/-- info: 'CertiLean.CompCert.V318.Concrete.Runtime.ResetDecisionReady.countedRecursive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.ResetDecisionReady.countedRecursive
