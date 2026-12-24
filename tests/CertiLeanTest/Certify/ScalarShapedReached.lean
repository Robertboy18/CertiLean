/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Scalar.ShapedReached
import CertiLeanTest.Certify.CountedFieldReads
import CertiLeanTest.Certify.ScalarReadsByte

/-!
# The counted scalar shaped claims at reached memories, at certified functions

`zoneOf` (`CertiLeanTest.Certify.CountedFieldReads`) is certified by
`CountedScalarShapedCallRefines`, and `wrapPos` (`CertiLeanTest.Certify.ScalarReadsByte`) by
`CountedScalarShapedModuleCallRefines`, both from headroom 0. `.staticReached` gives the same run
from every memory reached from an initial world with statics
(`CountedScalarShapedStaticReachedAt`), with no premise on the counts, the relation or the
validity of that memory, and `certilean` adds that claim as `f.certified.refines_reached`.
These are examples; the theorems are the library theorems for every program, shape context,
function and body.
-/

namespace CertiLeanTest.Certify.ScalarShapedReached

open CertiLean.CompCert.V318.Concrete.Runtime

/-- `refines` of `zoneOf` from every memory reached from an initial world with statics
(`CountedScalarShapedCallRefines.staticReached`). -/
theorem zoneOf_staticReached :
    type_of% CountedFieldReads.zoneOf.certified.refines.staticReached :=
  CountedFieldReads.zoneOf.certified.refines.staticReached

/-- `zoneOf_staticReached` is `CountedScalarShapedStaticReachedAt` at the one declaration. -/
example := (zoneOf_staticReached : CountedScalarShapedStaticReachedAt _ _ _ _ _ [_] _ _ _)

/-- `refines` of `wrapPos` from every memory reached from an initial world with statics
(`CountedScalarShapedModuleCallRefines.staticReached`). -/
theorem wrapPos_staticReached :
    type_of% ScalarReadsByte.wrapPos.certified.refines.staticReached :=
  ScalarReadsByte.wrapPos.certified.refines.staticReached

/-- `wrapPos_staticReached` is `CountedScalarShapedStaticReachedAt` at the declarations of the
module. -/
example := (wrapPos_staticReached : CountedScalarShapedStaticReachedAt _ _ _ _ _ _ _ _ _)

/-- `certilean` adds the same claim as `zoneOf.certified.refines_reached`, beside `refines`
(`WarmReached.add?`). -/
example :=
  (CountedFieldReads.zoneOf.certified.refines_reached :
    CountedScalarShapedStaticReachedAt _ _ _ _ _ [_] _ _ _)

/-- `certilean` adds the same claim as `wrapPos.certified.refines_reached`, beside `refines`
(`WarmReached.add?`). -/
example :=
  (ScalarReadsByte.wrapPos.certified.refines_reached :
    CountedScalarShapedStaticReachedAt _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms zoneOf_staticReached wrapPos_staticReached

end CertiLeanTest.Certify.ScalarShapedReached
