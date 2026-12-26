/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Field reads of a parameter before a counted body without an object `cases`

The module imports only `Init`. `zoneOf` has the shape of
`Std.Time.TimeZone.LocalTimeType.getTimeZone`: it rebuilds a structure from the fields of a
borrowed parameter, which the Lean 4.35 compiler emits as object projections (`proj`), a read of
the `Bool` field (`sproj`), a nonpersistent increment of each projected object, the constructor and
the store of the `Bool` into it (`sset`). The body has no object `cases`, and the scalar validator
has no increment, so the shaped route takes it as a candidate with counted field reads
(`Shaped.Candidate.countedReads`) at the shape context that claims nothing: the witness is `value`
at the first projection and at the read, and the counted search's `body` below
(`Shaped.countedReadsWitness`), and the body is certified by compiler IR → C refinement
(`CountedScalarShapedCallRefines`, with the premises `ParametersShaped`, `CountsReady` and
`ScalarHeapReady` at the entry) by
`Closing.Input.countedScalarShapedCallRefines_of_validateCountedScalarShaped`, one kernel
evaluation of `BodyModule.validateCountedScalarShaped`, whose `value` node takes the object
projection (`CountedScalarShapedReadyAt.fieldProjection`). The function is an example: the
validator and its closing theorem hold for every body of this shape. `zoneShifted`, the same shape
that calls another function of the module, is outside this route, which takes call-free bodies only
(`certilean_before_passes` pins the rejection); the counted route, one of the last passes, certifies it.
-/

namespace CertiLeanTest.Certify.CountedFieldReads

open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether a time is a wall time or a standard time. -/
inductive Wall where
  | standard
  | wall

/-- An offset from UTC in seconds. -/
structure Offset where
  second : Int

/-- A local time type: its offset, whether it is daylight saving time, and its names. -/
structure LocalType where
  offset : Offset
  isDst : Bool
  abbreviation : String
  wall : Wall
  identifier : String

/-- A time zone. -/
structure Zone where
  offset : Offset
  name : String
  abbreviation : String
  isDst : Bool

/-- The time zone of a local time type. -/
def zoneOf (time : LocalType) : Zone :=
  ⟨time.offset, time.identifier, time.abbreviation, time.isDst⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zoneOf
example := (zoneOf.certified.refines : CountedScalarShapedCallRefines _ _ _ _ _ _ _ _)

/-- The offset one hour later. -/
def Offset.later (offset : Offset) : Offset := ⟨offset.second + 3600⟩

/-- The time zone of a local time type, one hour later: the shape of `zoneOf` with a call. -/
def zoneShifted (time : LocalType) : Zone :=
  ⟨time.offset.later, time.identifier, time.abbreviation, time.isDst⟩

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.CountedFieldReads.zoneShifted (witness value (hole), without node checks): let isDst.8 := sproj[3, 0] time.6; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes zoneShifted

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zoneShifted
example := (zoneShifted.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ .none false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.family.entries))

end CertiLeanTest.Certify.CountedFieldReads
