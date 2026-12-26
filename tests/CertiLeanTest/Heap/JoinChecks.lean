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
import CertiLean.Simulation.Concrete.Body.FieldShapedCalls
import CertiLean.EndToEnd.Closing.Covered.JoinsWrapper

section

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

end

section

/-!
# The shape checker under claims

`pairBody` is the impure body that Lean 4.35 gives a function of a structure `Pair` with a `Bool`
flag and two lists, `if c.both then listEmpty c.left && listEmpty c.right else listEmpty
c.left`: a scalar read of the flag, a `cases` on it, object projections of the two lists, and
calls of `listEmpty`, a function of the module whose parameter needs the list shape. The checks
are kernel evaluations:

* `codeClaimShapeOk` accepts it at the list shape for the projected locals and the claims of the
  parameter on both fields (`accepted`);
* it rejects it without the claims (`rejected_without_claims`), as `codeShapeOk` does
  (`codeShapeOk_rejects`): an object projection gets a shape only from a claim;
* it rejects it when the projected locals have no shape (`rejected_without_shapes`): the call
  arguments then do not fit the parameter shape of `listEmpty`.
-/

namespace CertiLeanTest.Heap.ClaimShapeCheck

open Lean Lean.Compiler.LCNF CertiLean.Simulation.Concrete.Heap

/-- The parameter `c`. -/
def x1 : FVarId := ⟨`x_1⟩
/-- The flag. -/
def x2 : FVarId := ⟨`x_2⟩
/-- The left list in the `false` arm. -/
def x3 : FVarId := ⟨`x_3⟩
/-- The result in the `false` arm. -/
def x4 : FVarId := ⟨`x_4⟩
/-- The left list in the `true` arm. -/
def x5 : FVarId := ⟨`x_5⟩
/-- The right list in the `true` arm. -/
def x6 : FVarId := ⟨`x_6⟩
/-- The first result in the `true` arm. -/
def x7 : FVarId := ⟨`x_7⟩
/-- The second result in the `true` arm. -/
def x8 : FVarId := ⟨`x_8⟩
/-- The parameter of `listEmpty`. -/
def xp : FVarId := ⟨`p⟩
/-- The type of every local. -/
def ty : Expr := .const `obj []

/-- The shape of a list: `nil` without fields, `cons` with two object fields. -/
def listShape : ObjectShape := .constructor [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩]

/-- The constructor `Bool.false`. -/
def boolFalse : CtorInfo := { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
/-- The constructor `Bool.true`. -/
def boolTrue : CtorInfo := { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }

/-- `let x := v; k`. -/
def letD (x : FVarId) (v : LetValue .impure) (k : Code .impure) : Code .impure :=
  .let { fvarId := x, binderName := x.name, type := ty, value := v } k

/-- A `cases` on a `Bool` local. -/
def u8Cases (d : FVarId) (f t : Code .impure) : Code .impure :=
  .cases ⟨`Bool, ty, d, #[.ctorAlt boolFalse f, .ctorAlt boolTrue t]⟩

/-- The body. -/
def pairBody : Code .impure :=
  letD x2 (.sproj 2 0 x1) <|
    u8Cases x2
      (letD x3 (.oproj 0 x1) <| letD x4 (.fap `listEmpty #[.fvar x3]) <| .return x4)
      (letD x5 (.oproj 0 x1) <| letD x6 (.oproj 1 x1) <|
        letD x7 (.fap `listEmpty #[.fvar x5]) <|
          u8Cases x7 (.return x7) (letD x8 (.fap `listEmpty #[.fvar x6]) <| .return x8))

/-- The declaration `listEmpty` (only its name and parameters matter to the checker). -/
def listEmptyDecl : Decl .impure :=
  { name := `listEmpty, levelParams := [], type := ty,
    params := #[{ fvarId := xp, binderName := `p, type := ty, borrow := true }],
    value := .code (.return xp), inlineAttr? := none }

/-- The signature: the parameter of `listEmpty` has the list shape; no result shapes. -/
def signature : ShapeSignature :=
  { locals := fun name => if name == `listEmpty then
        fun id => if id == xp then some listShape else none
      else fun _ => none,
    result := fun _ => none }

/-- The list shape for the projected locals. -/
def shapes : ShapeContext := fun id =>
  if id == x3 || id == x5 || id == x6 then some listShape else none

/-- The parameter claims the list shape on its fields 0 and 1. -/
def claims : ClaimContext := fun id =>
  if id == x1 then [([0], listShape), ([1], listShape)] else []

/-- Accepted under the claims. -/
theorem accepted :
    codeClaimShapeOk [listEmptyDecl] signature shapes claims none pairBody = true := by
  decide
/-- Rejected without the claims (the projections carry shapes). -/
theorem rejected_without_claims :
    codeClaimShapeOk [listEmptyDecl] signature shapes (fun _ => []) none pairBody = false := by
  decide
/-- Rejected by `codeShapeOk`. -/
theorem codeShapeOk_rejects :
    codeShapeOk [listEmptyDecl] signature shapes none pairBody = false := by
  decide
/-- Rejected when the projections carry no shapes (the call arguments do not fit). -/
theorem rejected_without_shapes :
    codeClaimShapeOk [listEmptyDecl] signature (fun _ => none) claims none pairBody = false := by
  decide
/-- The module `[listEmptyDecl]` passes `checkModule`. -/
theorem module_checked : checkModule [listEmptyDecl] signature = true := by decide

end CertiLeanTest.Heap.ClaimShapeCheck

end

section

/-!
# Tests of the check of a wrapper of a joins member

`checkJoinsWrapper` takes a body `let y := f x; return y` whose call the call check accepts on
owned or borrowed arguments, and `joinsLayoutsLinked` the arguments whose layouts are those of the
parameters:

* the wrapper body `let y := f x; return y` with `x` owned passes the check, as it does with `x`
  borrowed when the call borrows it; the argument `x` of a parameter `p` with the layouts `[]`
  passes the layouts check when `x` has them, as it passes the check of field layouts when both
  have the field layouts `[(0, [])]`;
* rejections: the check is `false` when `x` is neither owned nor borrowed, when `x` is borrowed but
  the call takes it owned, when the call check rejects the `let` and on a body that is not a
  wrapper, and the layouts check when `x` has other layouts.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318.Concrete.Runtime CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.JoinsWrapperCheck

/-- `let y := f x`. -/
def callLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := ImpureType.object,
    value := .fap `f #[.fvar ⟨`x⟩] }

/-- A call check that takes `callLet` on the owned argument `x`. -/
def call (declaration : LetDecl .impure) (_ : Code .impure) :
    Option (List Bool × List FVarId × Nat) :=
  if declaration.fvarId == ⟨`y⟩ then some ([false], [⟨`x⟩], 0) else none

/-- A call check that takes `callLet` on the borrowed argument `x`. -/
def callBorrowed (declaration : LetDecl .impure) (_ : Code .impure) :
    Option (List Bool × List FVarId × Nat) :=
  if declaration.fvarId == ⟨`y⟩ then some ([true], [⟨`x⟩], 0) else none

/-- The parameter `p`. -/
def parameter : Param .impure :=
  { fvarId := ⟨`p⟩, binderName := `p, type := ImpureType.object, borrow := false }

/-- The layouts `[]` at `p`. -/
def layoutsOf (x : FVarId) : Option (List ConstructorLayout) :=
  if x == ⟨`p⟩ then some [] else none

/-- The layouts `[]` at the argument `x`. -/
def argumentLayouts (x : FVarId) : Option (List ConstructorLayout) :=
  if x == ⟨`x⟩ then some [] else none

example : checkJoinsWrapper call [⟨`x⟩] (fun _ => true) (.let callLet (.return ⟨`y⟩)) = true := by
  decide

example : checkJoinsWrapper callBorrowed [] (fun _ => true) (.let callLet (.return ⟨`y⟩))
    [⟨`x⟩] = true := by
  decide

example : joinsLayoutsLinked [parameter] layoutsOf argumentLayouts [⟨`x⟩] = true := by
  decide

example : joinsLayoutsLinked (α := List (Nat × List ConstructorLayout)) [parameter]
    (fun x => if x == ⟨`p⟩ then some [(0, [])] else none)
    (fun x => if x == ⟨`x⟩ then some [(0, [])] else none) [⟨`x⟩] = true := by
  decide

example : checkJoinsWrapper call [] (fun _ => true) (.let callLet (.return ⟨`y⟩)) = false := by
  decide

example :
    checkJoinsWrapper callBorrowed [] (fun _ => true) (.let callLet (.return ⟨`y⟩)) = false := by
  decide

example :
    checkJoinsWrapper call [] (fun _ => true) (.let callLet (.return ⟨`y⟩)) [⟨`x⟩] = false := by
  decide

example : checkJoinsWrapper (fun _ _ => none) [⟨`x⟩] (fun _ => true)
    (.let callLet (.return ⟨`y⟩)) = false := by
  decide

example : checkJoinsWrapper call [⟨`x⟩] (fun _ => true) (.return ⟨`x⟩) = false := by
  decide

example : joinsLayoutsLinked [parameter] layoutsOf (fun _ => none) [⟨`x⟩] = false := by
  decide

end CertiLeanTest.Heap.JoinsWrapperCheck

end
