/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.ContractModule.SelfCalls
import CertiLeanTest.Certify.CountedCaller
import CertiLeanTest.Certify.DropsScalar

/-!
# Tests for the claims of the modules with checked drops at reached memories

Certify adds, beside the claim `f.certified.refines` of a module with checked drops whose function has
an object parameter, the theorem `f.certified.refines_reached`: `EndToEnd.CountedReachedRuns` at the
runtime map of the headed ghost of the caller's world and heap, the run of the function from every
memory reached from the initial memory of the program by emitted closure placements and constructor
objects (`EndToEnd.ClosureEntryReached`), where the memory invariant is derived under that
restriction of the construction histories, with the premise `countedBigArguments` of the claim on
its arguments, or with no premise on them when the body drops and passes to a call of the module no
parameter (`bigArgumentsTyped` at no source type, `EndToEnd.CountedReachedRuns.of_repsNil`). The example states
it for `sumTo` of `CertiLeanTest.Certify.ContractModule.SelfCalls`
(`EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines`), whose body drops and passes no
parameter, so with no premise on its arguments. When the body drops or passes parameters of source
type `Nat` or `Int` only, the premise is `Runtime.SourceReps` at the source types of the parameters
(`bigArgumentsTyped`, `EndToEnd.CountedReachedRuns.of_reps`): each such argument represents a
number of its type. The example states it for `pickIfLe` of `CertiLeanTest.Certify.CountedCaller`
(`HeaderCountedDropsModuleCallRefines`), which drops or passes its `Nat` parameters `m` and `n`; at
source types that do not type them as numbers the check is `false`. The source type of a parameter
is its type at run time (the compiler's mono phase): `pickFinIfLe`, the same at `Fin 5`, states the
premise at `Nat`, and `pickNonnegIfLe`, whose parameters are nonnegative integers (a subtype of
`Int`), at `Int`. A parameter that the compiled code passes unboxed has the source type `scalar`,
and the premise asks its argument to be a scalar value: `powByte`, a copy of `UInt8.pow`, passes its
byte `x` to its recursive call and drops its count, so the premise is at `[.scalar, .nat]`, and at
`[.other, .nat]` the check is `false`. The last check: `sumTo` has the
theorem, and `ordinalOf` of `CertiLeanTest.Certify.DropsScalar`, whose parameter is a scalar and
whose claim holds from the initial memory with no premise, has none. This is an example; the theorem
it applies holds for every program (`EndToEnd.CountedReachedRuns.of_drops`,
`EndToEnd.CountedReachedRuns.of_reps`, `EndToEnd.CountedReachedRuns.of_repsNil`).
-/

namespace CertiLean.Tactic.DropsReachedTests

open CertiLean.Tactic.ContractModuleTests

/-- `refines_reached` of `sumTo` is the run from every reached memory in the model of its module,
from the arguments of its parameters that are not void, with no premise on them. -/
example :
    ∃ runtime,
      EndToEnd.CountedReachedRuns sumTo.certified.program runtime EndToEnd.dispatcherIds
        (Source.Model.prims.closeCalls
          (List.map EndToEnd.Closing.Input.declaration [sumTo.certified.input]))
        (CompCert.V318.Concrete.Runtime.nonvoidEntries sumTo.certified.declaration.params.toList)
        sumTo.certified.function sumTo.certified.declaration sumTo.certified.code :=
  ⟨_, sumTo.certified.refines_reached⟩

open CountedCallerTests in
/-- `refines_reached` of `pickIfLe` is the run from every reached memory in the model of its module,
under the premise that the arguments at its parameters of source type `Nat`, `m` and `n`,
represent natural numbers; its structure parameter `p` is `.other`. -/
example :
    ∃ runtime projectionIds primitives entries,
      EndToEnd.CountedReachedRuns pickIfLe.certified.program runtime projectionIds primitives entries
        pickIfLe.certified.function pickIfLe.certified.declaration pickIfLe.certified.code
        (Runtime.SourceReps [.other, .nat, .nat]) :=
  ⟨_, _, _, _, pickIfLe.certified.refines_reached⟩

open CountedCallerTests in
/-- The check fails at source types that leave `m` and `n` untyped: the body of `pickIfLe` drops or
passes them. -/
example : CompCert.V318.Concrete.Runtime.bigArgumentsTyped
    (List.map EndToEnd.Closing.Input.declaration
      [pickIfLe.certified.input,
        pickIfLe.certified.callee.CertiLean.Tactic.CountedCallerTests.pickOwned.input])
    pickIfLe.certified.declaration.name [.other, .other, .other] = false := by
  decide

/-- The smaller of two values of `Fin 5` (a call of `Nat.decLe` on their values); exported, so it
owns its arguments. -/
@[export certilean_test_drops_reached_min_fin, noinline]
def minFin (m n : Fin 5) : Fin 5 := if m ≤ n then m else n

open CountedCallerTests in
/-- `pickIfLe` at `Fin 5`: `minFin m n` if the first field of a pair is at most the second, else
`m`; the caller releases `n` in the second arm. -/
def pickFinIfLe (p : NatPair) (m n : Fin 5) : Fin 5 := if p.first ≤ p.second then minFin m n else m

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickFinIfLe

/-- `refines_reached` of `pickFinIfLe` states `Runtime.SourceReps` at `Nat` for `m` and `n`: their
type `Fin 5` is `Nat` at run time (the mono phase of the compiler), so each argument there
represents a natural number. -/
example :
    ∃ runtime projectionIds primitives entries,
      EndToEnd.CountedReachedRuns pickFinIfLe.certified.program runtime projectionIds primitives
        entries pickFinIfLe.certified.function pickFinIfLe.certified.declaration pickFinIfLe.certified.code
        (Runtime.SourceReps [.other, .nat, .nat]) :=
  ⟨_, _, _, _, pickFinIfLe.certified.refines_reached⟩

/-- The check fails at the types `.other` that the declared type `Fin 5` would give `m` and `n`. -/
example : CompCert.V318.Concrete.Runtime.bigArgumentsTyped
    (List.map EndToEnd.Closing.Input.declaration
      [pickFinIfLe.certified.input,
        pickFinIfLe.certified.callee.CertiLean.Tactic.DropsReachedTests.minFin.input])
    pickFinIfLe.certified.declaration.name [.other, .other, .other] = false := by
  decide

/-- The smaller of two integers (a call of `Int.decLe`); exported, so it owns its arguments. -/
@[export certilean_test_drops_reached_min_int, noinline]
def minInt (a b : Int) : Int := if a ≤ b then a else b

open CountedCallerTests in
/-- `minInt a b` of the values of two nonnegative integers if the first field of a pair is at most
the second, else the value of `a`. -/
def pickNonnegIfLe (p : NatPair) (a b : {k : Int // 0 ≤ k}) : Int :=
  if p.first ≤ p.second then minInt a.1 b.1 else a.1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickNonnegIfLe

/-- `refines_reached` of `pickNonnegIfLe` states `Runtime.SourceReps` at `Int` for `a` and `b`: a
subtype of `Int` is `Int` at run time, so each argument there represents an integer. -/
example :
    ∃ runtime projectionIds primitives entries,
      EndToEnd.CountedReachedRuns pickNonnegIfLe.certified.program runtime projectionIds primitives
        entries pickNonnegIfLe.certified.function pickNonnegIfLe.certified.declaration
        pickNonnegIfLe.certified.code (Runtime.SourceReps [.other, .int, .int]) :=
  ⟨_, _, _, _, pickNonnegIfLe.certified.refines_reached⟩

/-- `x ^ n` for a byte `x`, by recursion on `n`: a copy of `UInt8.pow`. -/
def powByte (x : UInt8) : Nat → UInt8
  | 0 => 1
  | n + 1 => powByte x n * x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean powByte

/-- `refines_reached` of `powByte` states `Runtime.SourceReps` at `scalar` for `x`, which the
compiled code passes unboxed, and at `Nat` for the count. -/
example :
    ∃ runtime projectionIds primitives entries,
      EndToEnd.CountedReachedRuns powByte.certified.program runtime projectionIds primitives entries
        powByte.certified.function powByte.certified.declaration powByte.certified.code
        (Runtime.SourceReps [.scalar, .nat]) :=
  ⟨_, _, _, _, powByte.certified.refines_reached⟩

/-- The check fails at source types that leave the byte untyped: the recursive call passes it. -/
example : CompCert.V318.Concrete.Runtime.bigArgumentsTyped
    (List.map EndToEnd.Closing.Input.declaration [powByte.certified.input])
    powByte.certified.declaration.name [.other, .nat] = false := by
  decide

/-- info: [true, false] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [`ContractModuleTests.sumTo, `DropsScalarTests.ordinalOf].map fun f =>
    env.contains (`CertiLean.Tactic ++ f ++ `certified.refines_reached)

end CertiLean.Tactic.DropsReachedTests
