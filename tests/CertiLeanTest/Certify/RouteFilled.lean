/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Route.All
import CertiLean.Tactic.Axioms

/-! # Constructor setter coverage on the counted route -/

namespace CertiLeanTest.Certify.RouteFilled

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete.Runtime

private def x : FVarId := ⟨`x⟩
private def y : FVarId := ⟨`y⟩
private def info : CtorInfo := { name := `Wide.mk, cidx := 0, size := 0, usize := 1, ssize := 17 }
private def d : LetDecl .impure := ⟨x, `x, ImpureType.object, .ctor info #[]⟩
private def word (off : Nat) (next : Code .impure) : Code .impure :=
  .sset x 1 off y ImpureType.uint64 next

/-- Rewriting the first word does not initialize the second. -/
example : RouteWitness.filled? d (.uset x 0 y (word 0 (word 0 (.return x)))) = none := by
  rfl

/-- Writing a different object's field cannot close the pending constructor. -/
example : RouteWitness.filled? d
    (.uset x 0 y (word 0 (.sset y 1 8 y ImpureType.uint64 (.return x)))) = none := by
  rfl

/-- An object field is outside the range of size_t slots. -/
example : RouteWitness.fill? x { info with size := 1, ssize := 0 } (.initial 0)
    (.uset x 0 y (.return x)) = none := by
  rfl

/-- A scalar setter must start from the correct base word. -/
example : RouteWitness.filled? d
    (.uset x 0 y (word 0 (.sset x 0 8 y ImpureType.uint64 (.return x)))) = none := by
  rfl

/-- The trailing partial word starts initialized. Stores may arrive out of order. -/
example : FillChain x info (.return x) (.initial info.ssize)
    (word 8 (.uset x 0 y (word 0 (.return x)))) :=
  RouteWitness.fill?_sound _ _ _ _ _ rfl

/-- Two adjacent four-byte stores cover a full word. -/
example : RouteWitness.filled? d
    (.sset x 1 0 y ImpureType.uint32 (.sset x 1 4 y ImpureType.uint32
      (word 8 (.uset x 0 y (.return x))))) = some (.return x) := by
  rfl

#assert_axioms ScalarReads.of_constructor ScalarReads.store ScalarReads.setWord ScalarReads.close
  ScalarsBut.of_constructor ScalarsBut.store ScalarsBut.scalarSet ScalarsBut.usizeSet ScalarsBut.close
  ScalarsBut.transport RouteStep.filled RouteWitness.fill?_sound RouteWitness.check_sound
  RouteBodyReady.recursive RouteBodyReady.mono RouteNeeds.all_extends
  ScalarReads.agrees PendingConstructorRelationCore.freshValid
  PendingConstructorRelationCore.initialized_fieldAssignment
  LocatedEntryRelation.exists_referenceConstructorStepFilled
  LocatedEntryRelation.exists_scalarSetStepFilled LocatedEntryRelation.exists_usizeSetStepFilled
  LocatedEntryRelation.exists_scalarSetInternalStepFilled
  LocatedEntryRelation.exists_usizeSetInternalStepFilled
  LocatedEntryRelation.countedFramedScalarSetRecursiveStoreTo
  LocatedEntryRelation.countedFramedUSizeSetRecursiveStoreTo
  LocatedEntryRelation.countedFramedScalarSetInternalRecursiveStoreTo
  LocatedEntryRelation.countedFramedUSizeSetInternalRecursiveStoreTo
  LocatedEntryRelation.countedReferenceConstructorLetRecursiveScalarTo
  ScalarSetters.countedScalarSetRecursiveStoreTo ScalarSetters.countedUSizeSetRecursiveStoreTo
  Filling.setter Filling.close RouteStep.scalarSetTo RouteStep.usizeSetTo RouteStep.fill
  FillChain.returns FillChain.letIn WideCovered.next WideCovered.unchanged
  CalleeBodyReadyWith.liftDropsJoined RouteBodyReady.afterFill

end CertiLeanTest.Certify.RouteFilled
