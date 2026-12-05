/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Codegen.Certify
import LeanCodegenTest.Codegen.Counted

/-!
# Tests for partial applications on the counted route of `certify_codegen`

The Lean 4.35 compiler represents the structure `Adder`, which has one field, by that field, so
the impure body of `addTo xs = ⟨fun n => xs.length + n⟩` is
`let _f.1 := pap addTo._lam_0._boxed xs; return _f.1`: the partial application of the boxed
lifted lambda of the C file, with two parameters, to the object parameter `xs`, which the closure
captures; the body has no increment. The JSON report of `lake exe certify` shows this `let`. The
counted route takes the body (`Counted.certify?`, for a
body without nonpersistent increments that partially applies a function of the C file): it adds
`body_ready`, a `CalleeBodyReadyAt … true` from one kernel evaluation of `BodyModule.validateAt`,
and `refines`, an `EntryCountedRefines` at headroom 0 at the arities of `addTo` and of
`addTo._lam_0._boxed` (`addToGlobals`).

The theorems after it take the certificate apart: `addTo_checkPap` is one kernel evaluation of
`BodyProfile.checkPap` on the `let` of the partial application; `addTo_bodyReady` applies
`BodyProfile.checkPap_sound` to it and to the `return`; `addTo_refines` is the Clight statement
from it; and `addTo_clightRun` runs the Clight function of `addTo` on every object argument, from
a source run of the body that the arities `addToGlobals` give (claim level 1, with
`CountsReady 0` of the caller's memory at the entry). The body of `addToBorrowed`, whose list is
borrowed, is `inc xs; let _f.1 := pap …; return _f.1`: the callee route takes the increment
before the partial application (`Closing.ProjectedLineReady.increment`), and the counted route
certifies it with its nonpersistent increment.
The body of `lengthAdder xs = ⟨addLength xs⟩` is `let _x.1 := pap addLength._boxed ◾ xs;
return _x.1`, whose first fixed argument is the erased type of the elements; EmitC stores
`lean_box(0)` for it, and the counted route certifies it with the header of `lean_box` of its
profile (`BodyProfile.checkPap`). The body of `addToPair`, a pair of two closures that capture its
list, is an increment of the list, the two partial applications and the constructor `Prod.mk` of
the closures: the callee route takes the constructor after the partial applications
(`Closing.ProjectedLineReady.constructor`), and the counted route certifies it.

The rejections: `addBoxed n = ⟨Nat.add n⟩` partially applies `Nat.add._boxed`, which is not a
function of the C file, and ends in G before K (`Counted.papRejection?`); the `let` of `addTo`
with a second argument is a partial application with as many arguments as its function has
parameters, which `checkPap` rejects (`addTo_checkPap_arity`, a kernel evaluation) and for which
`Counted.papReason?` gives the arity.
-/

namespace LeanCodegen.Tactic.CountedPapTests

/-- A structure with one function field, which the compiler represents by the field. -/
structure Adder where
  /-- The function. -/
  run : Nat → Nat

/-- The closure that adds the length of `xs`, a partial application with a captured object. -/
def addTo (xs : List Nat) : Adder := ⟨fun n => xs.length + n⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addTo

/-- `addTo` adds the length of its list. -/
example : (addTo [1, 2, 3]).run 4 = 7 := rfl

/-- `addTo` with a borrowed list, which the body increments before the closure captures it. -/
def addToBorrowed (xs : @& List Nat) : Adder := ⟨fun n => xs.length + n⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addToBorrowed

/-- The length of `xs` plus `n`, at every element type `α`. -/
def addLength {α : Type} (xs : List α) (n : Nat) : Nat := xs.length + n

/-- The closure that adds the length of `xs`: the compiler partially applies `addLength._boxed`
to the erased element type `◾` and to `xs`, and EmitC passes `lean_box(0)` for `◾`. -/
def lengthAdder {α : Type} (xs : List α) : Adder := ⟨addLength xs⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen lengthAdder

/-- `lengthAdder` adds the length of its list. -/
example : (lengthAdder [true, false]).run 4 = 6 := rfl

/-- The pair of the closures that add the length of `xs` before and after their argument: two
partial applications that capture `xs` and the constructor `Prod.mk` of the closures. -/
def addToPair (xs : List Nat) : Adder × Adder :=
  (⟨fun n => xs.length + n⟩, ⟨fun n => n + xs.length⟩)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addToPair

/-- Both closures of `addToPair` add the length of its list. -/
example : (addToPair [1, 2]).1.run 4 = 6 ∧ (addToPair [1, 2]).2.run 4 = 6 := ⟨rfl, rfl⟩

section Certificate

open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd

/-- The arities of the counted route for `addTo`: those of its declaration and of the lifted
lambda `addTo._lam_0._boxed`, the definition `1` of the C file. -/
noncomputable abbrev addToGlobals : GlobalInfo :=
  GlobalInfo.ofDecls (addTo.codegen.declaration :: addTo.codegen.evaluation.declarationsAt [1])

/-- The `let` of the partial application of the body of `addTo`. -/
noncomputable def addToPap : LetDecl .impure :=
  match addTo.codegen.code with
  | .let declaration _ => declaration
  | _ => default

/-- The variable that the body of `addTo` returns. -/
noncomputable def addToResult : FVarId :=
  match addTo.codegen.code with
  | .let _ (.return result) => result
  | _ => default

/-- The body of `addTo` is the `let` of the partial application and the `return` of its closure. -/
theorem addTo_code : addTo.codegen.code = .let addToPap (.return addToResult) := rfl

/-- The value of the `let`: the partial application of `addTo._lam_0._boxed` to the parameter. -/
theorem addToPap_value :
    addToPap.value = .pap `LeanCodegen.Tactic.CountedPapTests.addTo._lam_0._boxed
      #[.fvar addTo.codegen.declaration.params[0]!.fvarId] := rfl

/-- The generated callee of `addTo` at its certified program. -/
noncomputable abbrev addToCallee :=
  addTo.codegen.ready.callee addTo.codegen.program (dispatcher addTo.codegen.program)
    (same := Closing.Input.SameInput.refl _)

/-- `BodyProfile.checkPap` holds on the `let` of the partial application of `addTo`, by one kernel
evaluation. -/
theorem addTo_checkPap :
    (BodyProfile.dispatcher addTo.codegen.program addToGlobals).checkPap addToCallee addToPap =
      true := by
  decide +kernel

/-- The body of `addTo` is certified over its generated callee with counts, from
`BodyProfile.checkPap_sound` on `addTo_checkPap` and the `return`. -/
theorem addTo_bodyReady :
    CalleeBodyReadyAt addTo.codegen.input.programCertificate addTo.codegen.program
      (dispatcher addTo.codegen.program) dispatcherIds [addTo.codegen.declaration]
      (Source.Model.prims.withPartialApply addToGlobals) addTo.codegen.input.functions
      addToCallee true [] addTo.codegen.code := by
  rw [addTo_code]
  exact BodyProfile.checkPap_sound rfl addTo_checkPap (.return _)

/-- The Clight function of `addTo` refines its body at headroom 0, at the arities
`addToGlobals`: the statement of `addTo.codegen.refines`, from `addTo_bodyReady`. -/
theorem addTo_refines :
    EntryCountedRefines addTo.codegen.program addTo.codegen.function addTo.codegen.declaration
      addTo.codegen.code 0 addToGlobals :=
  addTo.codegen.ready.entryCountedRefines addTo_bodyReady

/-- `addTo.codegen.refines` has the statement of `addTo_refines`. -/
example :
    EntryCountedRefines addTo.codegen.program addTo.codegen.function addTo.codegen.declaration
      addTo.codegen.code 0 addToGlobals :=
  addTo.codegen.refines

/-- The function of the partial application of `addTo`. -/
abbrev addToTarget : Name := `LeanCodegen.Tactic.CountedPapTests.addTo._lam_0._boxed

/-- The parameter of `addTo`. -/
noncomputable def addToParameter : Param .impure := addTo.codegen.declaration.params[0]!

/-- `addToGlobals` gives the function of the partial application of `addTo` its two parameters,
by one kernel evaluation. -/
theorem addToGlobals_target : addToGlobals.functionArity addToTarget = some 2 := by
  decide +kernel

/-- The state of the body of `addTo` entered in `state` with the heap argument `address`, after
its return: the closure of `addToTarget` at arity 2 with the fixed argument `.heap address`,
allocated at `state.next`, in the variable of the `let`. -/
noncomputable def addToFinal (state : Runtime.State) (address : Runtime.Address) : Runtime.State :=
  (((state.write addToParameter.fvarId (.heap address)).allocateClosure addToTarget 2
    [.heap address]).1).write addToPap.fvarId (.heap state.next)

/-- The body of `addTo` runs at the arities `addToGlobals` from every state in which its parameter
holds a heap address: it allocates the closure that captures the argument and returns it. -/
theorem addTo_sourceRun (state : Runtime.State) (address : Runtime.Address) :
    Exec (Runtime.model (Source.Model.prims.withPartialApply addToGlobals)) .empty
      (state.write addToParameter.fvarId (.heap address)) addTo.codegen.code
      (.returned (.heap state.next) (addToFinal state address)) := by
  rw [addTo_code]
  exact .letStep
    (.partialApply
      (.cons (.fvar (Source.Model.read_write_same state addToParameter.fvarId (.heap address)))
        .nil)
      (Runtime.closurePartialApply_iff.mpr
        ⟨2, addToGlobals_target, Nat.one_lt_two, fun _ member => (by
          cases member with
          | head => trivial
          | tail _ rest => cases rest), rfl, rfl⟩))
    (.return (Source.Model.read_write_same
      ((state.write addToParameter.fvarId (.heap address)).allocateClosure addToTarget 2
        [.heap address]).1 addToPap.fvarId (.heap state.next)))

/-- **The Clight function of `addTo` runs on every heap argument.** For every caller state `state`
and heap address `address`, `addTo.codegen.function` has an `EntryCountedCallRun` at headroom 0
on the argument `.heap address`, which returns the closure of `addToTarget` that captures it:
`addTo_refines` on the source run `addTo_sourceRun`. -/
theorem addTo_clightRun (state : Runtime.State) (address : Runtime.Address) :
    EntryCountedCallRun addTo.codegen.program (dispatcher addTo.codegen.program) dispatcherIds
      addTo.codegen.function (GeneratedValueType · addTo.codegen.declaration.type) 0
      [.heap address] state
      (Source.Model.leave state (addToFinal (Source.Model.enter state) address))
      (.heap state.next) :=
  addTo_refines [.heap address] state _ _ _ (.cons (.heap address _ rfl) .nil) rfl
    (addTo_sourceRun (Source.Model.enter state) address)

/-- The `let` of `addTo` with a second argument: as many arguments as `addToTarget` has
parameters. -/
noncomputable def addToPapArity : LetDecl .impure :=
  { addToPap with
    value := .pap addToTarget #[.fvar addToParameter.fvarId, .fvar addToParameter.fvarId] }

/-- `BodyProfile.checkPap` rejects the partial application `addToPapArity`, whose function has no
more parameters than arguments, by one kernel evaluation. -/
theorem addTo_checkPap_arity :
    (BodyProfile.dispatcher addTo.codegen.program addToGlobals).checkPap addToCallee
      addToPapArity = false := by
  decide +kernel

end Certificate

/-- `Nat.add` partially applied to `n`: the compiler partially applies `Nat.add._boxed`, which is
not a function of the C file. -/
def addBoxed (n : Nat) : Adder := ⟨Nat.add n⟩

/--
error: certify_codegen: G (residual): callee: the body validator takes a partial application only on the counted route (`BodyProfile.checkPap`), of variables and erased arguments, of a function of the C file with more parameters than arguments and fewer than 2 ^ 16: let _x.2 := pap Nat.add._boxed: Nat.add._boxed is not a function of the C file, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen addBoxed

open Lean Lean.Compiler.LCNF in
/-- The body `let closure := pap papTarget x y; return closure`, with two arguments for the two
parameters of `CountedTests.papTargetDeclaration`. -/
def papArityBody : Code .impure :=
  .let (LetDecl.mk ⟨`closure⟩ `closure default (.pap `papTarget #[.fvar ⟨`x⟩, .fvar ⟨`y⟩]))
    (.return ⟨`closure⟩)

/--
info: some
  "callee: the body validator takes a partial application only on the counted route (`BodyProfile.checkPap`), of variables and erased arguments, of a function of the C file with more parameters than arguments and fewer than 2 ^ 16: let closure := pap papTarget: papTarget has 2 parameters for 2 arguments, so certify stops before the kernel evaluation"
-/
#guard_msgs in
#eval Codegen.Counted.papReason? [CountedTests.papTargetDeclaration] papArityBody

end LeanCodegen.Tactic.CountedPapTests
