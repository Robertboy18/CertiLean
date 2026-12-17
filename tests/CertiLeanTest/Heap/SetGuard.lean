/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.SetGuard

/-!
# Instances of the guarded setters

* `setsGuarded_resetReuse`: the shape of Lean's expansion of reset and reuse,
  `jp j y d := let z := f; cases d | 0 => setTag y 1; return y | 1 => return z;
  let c := isShared x; cases c | 0 => goto j x c | 1 => dec x; goto j ◾ c`, passes the check with
  no fact at its start: the contract of `j` is the `flag` of `d` at `y`, which both jumps
  establish, and the call `f` between the start of the body and its `cases` keeps it.
* `setsGuarded_resetShared`: the same with `goto j x c` in the arm of the byte `1` passes too (the
  byte `1` selects the arm of the body without the setter).
* `setsGuarded_constructor`: `let x := ctor; sset x[0, 0] : UInt8 := y; return x` passes with or
  without calls: the setter acts on the fresh object.
* `setsGuarded_stepsResetReuse`: the expansion of reset and reuse does not pass at
  `calls = false`: the call `f` in the body of `j` drops the `flag` fact.
* `setsGuarded_bare`, `setsGuarded_sharedArm` and `setsGuarded_unchecked`: a setter on a
  parameter, the setter in the arm of the byte `1`, and a jump to the join point with no `isShared`
  check do not pass.
* `reuseState_all` and `reuseState_select`: at a state where `x` reads a counted object of count
  `1` and `c` the byte `0`, the fact `flag c x` holds and the byte `0` selects the setter arm, at
  whose facts `x` is counted (`SetGuard.All.select`, `SetGuard.All.counted`).
* `reuseState_afterLet` and `reuseState_afterStep`: a `let` under primitives whose steps keep the
  state keeps that fact, by `Primitives.KeepsCounted` for every value and by
  `Primitives.KeepsCountedSteps` for a value that is neither a call nor a closure application.
* `reuseState_arm` and `reuseState_jumped`: the setter arm and the body of `j` after the jump are
  `GuardedAt` points.
-/

namespace CertiLeanTest.Heap.SetGuard

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

/-- The arms `| 0 => zero | 1 => one` of a `cases` on a byte. -/
def flagAlternatives (zero one : Code .impure) : List (Alt .impure) :=
  [.ctorAlt { name := `Bool, cidx := 0, size := 0, usize := 0, ssize := 0 } zero,
    .ctorAlt { name := `Bool, cidx := 1, size := 0, usize := 0, ssize := 0 } one]

/-- `cases c of | 0 => zero | 1 => one`, for the byte `c` of index `check`. -/
def byteCases (check : Nat) (zero one : Code .impure) : Code .impure :=
  .cases (.mk ``Bool (.const `obj []) (uniqFVarId check) (flagAlternatives zero one).toArray)

/-- `let c := isShared x; cases c of | 0 => zero | 1 => one`. -/
def flagSwitch (zero one : Code .impure) : Code .impure :=
  .let (.mk (uniqFVarId 2) `c (.const `UInt8 []) (.isShared (uniqFVarId 1))) (byteCases 2 zero one)

/-- `setTag x 1; return x`. -/
def tagged : Code .impure := .setTag (uniqFVarId 1) 1 (.return (uniqFVarId 1))

/-- A parameter of index `index`. -/
def param (index : Nat) : Param .impure :=
  { fvarId := uniqFVarId index, binderName := `p, type := .const `obj [], borrow := false }

/-- `jp j y d := let z := f; cases d | 0 => setTag y 1; return y | 1 => return z`. -/
def resetJoin : FunDecl .impure :=
  .mk (uniqFVarId 3) `j #[param 4, param 5] (.const `obj [])
    (.let (.mk (uniqFVarId 6) `z (.const `obj []) (.fap `f #[]))
      (byteCases 5 (.setTag (uniqFVarId 4) 1 (.return (uniqFVarId 4))) (.return (uniqFVarId 6))))

/-- `goto j object c`. -/
def jump (object : Arg .impure) : Code .impure := .jmp (uniqFVarId 3) #[object, .fvar (uniqFVarId 2)]

/-- `resetJoin`, then `let c := isShared x; cases c | 0 => goto j x c | 1 => dec x; goto j shared c`. -/
def resetReuse (shared : Arg .impure) : Code .impure :=
  .jp resetJoin
    (flagSwitch (jump (.fvar (uniqFVarId 1))) (.dec (uniqFVarId 1) 1 true false none (jump shared)))

theorem setsGuarded_resetReuse : setsGuarded true [] [] (resetReuse .erased) = true := by decide

theorem setsGuarded_resetShared :
    setsGuarded true [] [] (resetReuse (.fvar (uniqFVarId 1))) = true := by decide

theorem setsGuarded_stepsResetReuse : setsGuarded false [] [] (resetReuse .erased) = false := by
  decide

theorem setsGuarded_unchecked :
    setsGuarded true [] [] (.jp resetJoin (jump (.fvar (uniqFVarId 1)))) = false := by decide

theorem setsGuarded_constructor (calls : Bool) :
    setsGuarded calls [] []
      (.let (.mk (uniqFVarId 3) `x (.const `obj [])
          (.ctor { name := `B, cidx := 0, size := 0, usize := 0, ssize := 1 } #[]))
        (.sset (uniqFVarId 3) 0 0 (uniqFVarId 4) (.const `UInt8 []) (.return (uniqFVarId 3)))) =
      true := by cases calls <;> decide

theorem setsGuarded_bare : setsGuarded true [] [] tagged = false := by decide

theorem setsGuarded_sharedArm :
    setsGuarded true [] [] (flagSwitch (.return (uniqFVarId 1)) tagged) = false := by decide

/-- A counted constructor object of count `1` with no field. -/
def exclusive : HeapObject :=
  { header := { references := .singleThreaded 1, tag := 0, other := 0 },
    payload := .constructor [] [] [] }

/-- `x` reads the address `0` of `exclusive`, and `c` reads the byte `0`. -/
def reuseState : State :=
  { locals := fun fvarId =>
      match fvarId.name with
      | .num _ 1 => some (.heap 0)
      | .num _ 2 => some (.scalar (.uint8 0))
      | _ => none,
    heap := fun address => if address = 0 then some exclusive else none,
    next := 1 }

theorem reuseState_all : SetGuard.All [.flag (uniqFVarId 2) (uniqFVarId 1)] reuseState := by
  intro guard member
  simp only [List.mem_singleton] at member
  subst member
  refine ⟨0, rfl, fun _ address read found lookup => ?_⟩
  change some (Value.heap 0) = some (.heap address) at read
  cases read
  simp only [reuseState, ite_true, Option.some.injEq] at lookup
  subst lookup
  simp [exclusive]

theorem reuseState_select : reuseState.CountedAt (uniqFVarId 1) := by
  obtain ⟨alternative, member, code, arm⟩ :=
    SetGuard.All.select (discriminant := uniqFVarId 2)
      (alternatives := flagAlternatives tagged (.return (uniqFVarId 1)))
      reuseState_all rfl rfl rfl
  have checked :
      setsGuardedAltList true [] [.flag (uniqFVarId 2) (uniqFVarId 1)] (uniqFVarId 2)
        (flagAlternatives tagged (.return (uniqFVarId 1))) = true := by decide
  have passes := setsGuardedAltList_mem checked member
  simp only [flagAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact arm.counted (Bool.and_eq_true_iff.mp passes).1
  · simp [Alt.getCode, tagged] at code

/-- Primitives whose every step keeps the state. -/
def frozen : Primitives where
  byteOrder := .little
  literal := fun _ state later _ => later = state
  call := fun _ _ state later _ => later = state
  partialApply := fun _ _ state later _ => later = state
  applyClosure := fun _ _ state later _ => later = state
  reset := fun _ _ state later _ => later = state
  reuse := fun _ _ _ _ state later _ => later = state
  box := fun _ _ state later _ => later = state
  unbox := fun _ _ state later _ => later = state
  decrement := fun _ _ _ _ _ state later => later = state
  delete := fun _ state later => later = state

theorem frozen_keepsCounted : frozen.KeepsCounted where
  literal := by rintro _ _ _ _ rfl; exact State.KeepsCounted.refl _
  call := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  partialApply := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  applyClosure := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  reset := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  reuse := by rintro _ _ _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  box := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  unbox := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  decrement := by rintro _ _ _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  delete := by rintro _ _ _ rfl; exact State.KeepsCounted.refl _

/-- Every `let` of a fresh variable under `frozen` keeps the flag of `reuseState`. -/
theorem reuseState_afterLet {type : Expr} {value : LetValue .impure} {evaluated : State}
    {result : Value} (evaluation : EvalLet (model frozen) reuseState type value evaluated result) :
    SetGuard.All (SetGuard.afterLet [.flag (uniqFVarId 2) (uniqFVarId 1)] (uniqFVarId 7))
      (evaluated.write (uniqFVarId 7) result) :=
  reuseState_all.afterLet (EvalLet.keepsCounted frozen_keepsCounted evaluation)

/-- Every `let` of a fresh variable under `frozen` whose value is neither a call nor a closure
application keeps the flag of `reuseState` by the steps alone (`calls = false`). -/
theorem reuseState_afterStep {type : Expr} {value : LetValue .impure} {evaluated : State}
    {result : Value} (plain : SetGuard.isCall value = false)
    (evaluation : EvalLet (model frozen) reuseState type value evaluated result) :
    SetGuard.All (SetGuard.afterLet [.flag (uniqFVarId 2) (uniqFVarId 1)] (uniqFVarId 7))
      (evaluated.write (uniqFVarId 7) result) :=
  reuseState_all.afterLet
    (EvalLet.keepsCountedAt (calls := false) frozen_keepsCounted.toKeepsCountedSteps (.inr plain)
      evaluation)

/-- The jump `jmp j x c` from `reuseState` binds `y` and `d` of `resetJoin` where `flag d y`, the
fact of its contract, holds. -/
theorem reuseState_jump :
    SetGuard.All (JoinContract.of [] resetJoin).entry
      ((reuseState.write (uniqFVarId 4) (.heap 0)).write (uniqFVarId 5) (.scalar (.uint8 0))) :=
  SetGuard.All.jump (primitives := frozen)
    (arguments := [.fvar (uniqFVarId 1), .fvar (uniqFVarId 2)])
    reuseState_all (by decide) (by decide) (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl

/-- The arm `0` of `cases c` at `reuseState` is a `GuardedAt` point, with or without calls. -/
theorem reuseState_arm (calls : Bool) : GuardedAt calls JoinEnv.empty reuseState tagged :=
  GuardedAt.cases (body := tagged)
    (guarded := ⟨[], [.flag (uniqFVarId 2) (uniqFVarId 1)], trivial, by cases calls <;> decide,
      reuseState_all⟩)
    (cases := .mk ``Bool (.const `obj []) (uniqFVarId 2)
      (flagAlternatives tagged (.return (uniqFVarId 1))).toArray)
    rfl rfl rfl

/-- The jump `goto j x c` from `reuseState` starts the body of `resetJoin` at a `GuardedAt`
point. -/
theorem reuseState_jumped :
    GuardedAt true (JoinEnv.empty.insert resetJoin)
      ((reuseState.write (uniqFVarId 4) (.heap 0)).write (uniqFVarId 5) (.scalar (.uint8 0)))
      resetJoin.value :=
  GuardedAt.jump (primitives := frozen) (target := uniqFVarId 3) (declaration := resetJoin)
    (arguments := #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 2)])
    ⟨[JoinContract.of [] resetJoin], [.flag (uniqFVarId 2) (uniqFVarId 1)],
      ⟨⟨resetJoin, [], rfl, rfl, by decide⟩, trivial⟩, by decide, reuseState_all⟩
    rfl (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl

end CertiLeanTest.Heap.SetGuard
