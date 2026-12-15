/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CalleeJoinsCheck
import CertiLean.EndToEnd.Closing.Joins
import CertiLean.EndToEnd.Closing.Object
import CertiLean.EndToEnd.Closing.CalleeJoins
import CertiLean.EndToEnd.EntryCheck
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLeanTest.Heap.CoveredJoinsCheck

/-!
# `CalleeJoinsReady.check` on bodies with join points

Lean compiles `twoFlags` to a join point whose body is an `if` on a `Bool` with a scalar literal
before one `return`, after an `if` on another `Bool` whose arms bind scalar literals and jump to it;
`threeWay` has one more `if` in a jumping arm. `pickArr` declares no join point: its arms increment
a borrowed parameter before returning it. `joinInc` declares a join point and increments borrowed
parameters. `addFlags` jumps after a call of `UInt8.add`, and its join
point calls `UInt8.shiftLeft`.

The first nine examples are each one kernel evaluation (`decide +kernel`) of
`CalleeJoinsReady.check` on the recorded impure body (`recording_of%`) in the emitter context of
the declaration, with the `let` check that accepts no `let`:
* `twoFlags` and `threeWay` pass it at both values of `counted`, so `CalleeJoinsReady.of_check`
  gives `CalleeJoinsReady` for their bodies, for every program, primitive set and function map;
* `pickArr` and `joinInc` pass it at `counted = true` only (their increments);
* `addFlags` does not pass it: its call `let`s need a `let` check, such as `JoinCallStep.check`.

`twoFlags` and `pickArr` also pass `Closing.joinLexicalCheck` from their parameters over the
arities of the emitter context (`lexical`), `pickArr` at its increments. `CalleeJoinsReady.check`
(at the `let` check `JoinCallStep.check` of a profile) and `joinLexicalCheck` are the body checks
of `Closing.Input.calleeJoinsBodyWith`, from which
`Closing.Input.CalleeEntryReady.joinsCountedRefines_profile` gives the counted refinement.

`bodyCheck` is `calleeJoinsBodyWith` at the input of the first definition of a recording
(`EntryCheck.inputOf`), at the profile `BodyProfile.dispatcher` over the globals of the declaration
and the call table `BodyModule.ofTargets []`; it is `some true` at `twoFlags`, `pickArr` and
`joinInc`, and `some false` at `addFlags` (a body with call `let`s). The last example is the
counted refinement of `joinInc` at that input: `Closing.Input.of_calleeEntryChecks` with six kernel
evaluations gives `CalleeEntryReady`, and `joinsCountedRefines_profile` at no extern links and the
same profile and call table gives `EntryCountedRefines` with one more.

These are examples; `CalleeJoinsReady.of_check` and `joinsCountedRefines_profile` hold for every
program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.CalleeJoinsCheck

/-- `3` or `5` by `a`, then that value or `7` by `b`. -/
def twoFlags (a b : Bool) : UInt8 :=
  let y : UInt8 := if a then 3 else 5
  if b then y else 7

/-- `1`, `2` or `3` by `a` and `b`, then that value or `9` by `c`. -/
def threeWay (a b c : Bool) : UInt8 :=
  let y : UInt8 := if a then (if b then 1 else 2) else 3
  if c then y else 9

/-- `x` or `y` by `a`, then that array or `x` by `b`. -/
def pickArr (x y : @& Array Nat) (a b : Bool) : Array Nat :=
  let z := if a then x else y
  if b then z else x

/-- `x` or `y` by `a`, then that array or `y` by `c` if `b`, else `x` or that array by `c`. -/
def joinInc (x y : @& Array Nat) (a b c : Bool) : Array Nat :=
  let z := if a then x else y
  if b then (if c then z else y) else (if c then x else z)

/-- `x + 1` or `x` by `a`, then twice that value or that value by `b`. -/
def addFlags (a b : Bool) (x : UInt8) : UInt8 :=
  let y := if a then x + 1 else x
  if b then y * 2 else y

/-- The verdict of `CalleeJoinsReady.check` on the first body of the recording `r`, in its emitter
context, with the `let` check that accepts no `let`, at `counted`. -/
def verdict (r : Recording) (counted : Bool) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, CoveredJoinsCheck.contextOf r d with
      | .code code, some context => CalleeJoinsReady.check (fun _ => false) context counted code
      | _, _ => false

example : verdict (recording_of% twoFlags) false = true := by decide +kernel

example : verdict (recording_of% twoFlags) true = true := by decide +kernel

example : verdict (recording_of% threeWay) false = true := by decide +kernel

example : verdict (recording_of% threeWay) true = true := by decide +kernel

example : verdict (recording_of% pickArr) true = true := by decide +kernel

example : verdict (recording_of% pickArr) false = false := by decide +kernel

example : verdict (recording_of% joinInc) true = true := by decide +kernel

example : verdict (recording_of% joinInc) false = false := by decide +kernel

example : verdict (recording_of% addFlags) true = false := by decide +kernel

/-- `Closing.joinLexicalCheck` on the first body of the recording `r` from its parameters, over
the arities of its emitter context (`Closing.lineArity`), with the tags of the body. -/
def lexical (r : Recording) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, CoveredJoinsCheck.contextOf r d with
      | .code code, some context =>
          Closing.joinLexicalCheck (Closing.joinTagRoot code) (Closing.lineArity context)
            (d.params.toList.map (·.fvarId)) (d.params.toList.map (·.fvarId)) [] code
      | _, _ => false

example : lexical (recording_of% twoFlags) = true := by decide +kernel

example : lexical (recording_of% pickArr) = true := by decide +kernel

/-- `Closing.Input.calleeJoinsBodyWith` at the input of the first definition of the recording `r`
without `inlineClosure`, unfiltered (`EntryCheck.inputOf`), at the profile `BodyProfile.dispatcher`
over the globals of the declaration and the call table with no targets; `none` without an input. -/
noncomputable def bodyCheck (r : Recording) : Option Bool :=
  (EntryCheck.inputOf r 0 false false).map fun input =>
    input.calleeJoinsBodyWith
      (BodyProfile.dispatcher input.program (GlobalInfo.ofDecls [input.declaration]))
      (BodyModule.ofTargets (program := input.program) (functions := input.linkedFunctions []) [])

example : bodyCheck (recording_of% twoFlags) = some true := by decide +kernel

example : bodyCheck (recording_of% pickArr) = some true := by decide +kernel

example : bodyCheck (recording_of% joinInc) = some true := by decide +kernel

example : bodyCheck (recording_of% addFlags) = some false := by decide +kernel

/-- The input of the first definition of the recording of `joinInc` without `inlineClosure`,
unfiltered (`EntryCheck.inputOf`). -/
noncomputable def joinIncInput : Closing.Input :=
  (EntryCheck.inputOf (recording_of% joinInc) 0 false false).get (by decide +kernel)

example :
    EntryCountedRefines joinIncInput.program joinIncInput.function joinIncInput.declaration
      joinIncInput.code 0 (GlobalInfo.ofDecls [joinIncInput.declaration]) :=
  (Closing.Input.of_calleeEntryChecks joinIncInput (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).joinsCountedRefines_profile [] (fun _ h => by cases h)
    (BodyProfile.dispatcher joinIncInput.program (GlobalInfo.ofDecls [joinIncInput.declaration]))
    (BodyModule.ofTargets []) (by decide +kernel)

end CertiLeanTest.Heap.CalleeJoinsCheck
