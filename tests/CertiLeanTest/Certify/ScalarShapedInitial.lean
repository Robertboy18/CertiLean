/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Scalar.ShapedInitial
import CertiLeanTest.Certify.CountedFieldReads
import CertiLeanTest.Certify.ScalarReadsByte

/-!
# The counted scalar shaped claims from the initial memory, at certified functions

`zoneOf` (`CertiLeanTest.Certify.CountedFieldReads`) is certified by
`CountedScalarShapedCallRefines`, and `wrapPos` (`CertiLeanTest.Certify.ScalarReadsByte`) by
`CountedScalarShapedModuleCallRefines`, both from headroom 0 and under `ScalarHeapReady` of the
caller's memory. `.staticInitialRuns` at the world of no statics of their closing inputs
(`Closing.Input.emptyInitialWorld_header`: both claims are stated at the inline-closure header
program) gives the run from the initial memory of the program
(`CountedScalarShapedStaticInitialRuns`), with no premise on that memory. These are examples; the
theorems are the library theorems for every program, shape context, function, body and table of
statics.
-/

namespace CertiLeanTest.Certify.ScalarShapedInitial

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

/-- `refines` of `zoneOf` from the initial memory of its program
(`CountedScalarShapedCallRefines.staticInitialRuns`). -/
theorem zoneOf_staticInitialRuns :
    type_of% (CountedFieldReads.zoneOf.certified.refines.staticInitialRuns
      (Closing.Input.emptyInitialWorld_header CountedFieldReads.zoneOf.certified.input _)) :=
  CountedFieldReads.zoneOf.certified.refines.staticInitialRuns
    (Closing.Input.emptyInitialWorld_header CountedFieldReads.zoneOf.certified.input _)

/-- `zoneOf_staticInitialRuns` is `CountedScalarShapedStaticInitialRuns` at the one declaration
and the empty table. -/
example := (zoneOf_staticInitialRuns :
  CountedScalarShapedStaticInitialRuns _ _ _ _ _ [_] _ _ _ [] [] [])

/-- `refines` of `wrapPos` from the initial memory of its program
(`CountedScalarShapedModuleCallRefines.staticInitialRuns`). -/
theorem wrapPos_staticInitialRuns :
    type_of% (ScalarReadsByte.wrapPos.certified.refines.staticInitialRuns
      (Closing.Input.emptyInitialWorld_header ScalarReadsByte.wrapPos.certified.input _)) :=
  ScalarReadsByte.wrapPos.certified.refines.staticInitialRuns
    (Closing.Input.emptyInitialWorld_header ScalarReadsByte.wrapPos.certified.input _)

/-- `wrapPos_staticInitialRuns` is `CountedScalarShapedStaticInitialRuns` at the declarations of
the module and the empty table. -/
example := (wrapPos_staticInitialRuns :
  CountedScalarShapedStaticInitialRuns _ _ _ _ _ _ _ _ _ [] [] [])

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms zoneOf_staticInitialRuns wrapPos_staticInitialRuns

end CertiLeanTest.Certify.ScalarShapedInitial
