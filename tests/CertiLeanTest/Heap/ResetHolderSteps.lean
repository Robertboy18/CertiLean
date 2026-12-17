/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Heap.ScalarNestedReset
import Std.Http.Data.Request

/-!
# Scalar stores at the start of the inner reuse body of a nested reset block

`builderMethod` and `builderVersion` below are copies of `Std.Http.Request.Builder.method` and
`Std.Http.Request.Builder.version`, `{ builder with line := { builder.line with method } }`. Lean
4.35 compiles each to a reset block of `builder` whose body reads the fields of `builder.line` and
declares the reset block of `builder.line`, as for `Std.Http.Request.Builder.headers`
(`CertiLeanTest.Heap.CoveredResetNested`), except that the body of the inner reuse join point
starts with a scalar store of the new field into the reused object, `sset z[2, 0] := method`,
before the reuse join point of the outer block. The nested reset check at `scalar = true`
(`checkResetHolderWith`) takes the steps of `resetHeldSteps` there, and its soundness gives the
constructor `CoveredScalarJoinsReadyWith.resetHolderLiterals` at no literal `let`.

Each example below is one kernel evaluation (`decide +kernel`) of
`CertiLeanTest.Heap.ScalarNestedReset.casesOnVerdict` (`checkScalarCasesOn … true`) on the
recorded impure body, with the layouts of `Std.Http.Request.Builder` at `builder` (two object fields,
`CertiLeanTest.Heap.CoveredJoinsCheck.pairLayouts`): both bodies pass
it with the field layouts of `Std.Http.Request.Head` at position 0 with budget 8, and not with no
field layouts or with budget 2.
-/

open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.CoveredJoinsCheck (pairLayouts)
open CertiLeanTest.Heap.ScalarNestedReset (casesOnVerdict)

namespace CertiLeanTest.Heap.ResetHolderSteps

/-- `builder` with the method `method`, a copy of `Std.Http.Request.Builder.method`. -/
def builderMethod (builder : Std.Http.Request.Builder) (method : Std.Http.Method) :
    Std.Http.Request.Builder :=
  { builder with line := { builder.line with method } }

/-- `builder` with the version `version`, a copy of `Std.Http.Request.Builder.version`. -/
def builderVersion (builder : Std.Http.Request.Builder) (version : Std.Http.Version) :
    Std.Http.Request.Builder :=
  { builder with line := { builder.line with version } }

/-- The layouts of `Std.Http.Request.Head`: two object fields and two scalar bytes. -/
def headLayouts : List ConstructorLayout := [⟨0, 2, 0, 2⟩]

example : casesOnVerdict (recording_of% builderMethod) [some pairLayouts, none]
    [some [(0, headLayouts)], none] 8 = true := by
  decide +kernel

example : casesOnVerdict (recording_of% builderVersion) [some pairLayouts, none]
    [some [(0, headLayouts)], none] 8 = true := by
  decide +kernel

example : casesOnVerdict (recording_of% builderMethod) [some pairLayouts, none]
    [none, none] 8 = false := by
  decide +kernel

example : casesOnVerdict (recording_of% builderMethod) [some pairLayouts, none]
    [some [(0, headLayouts)], none] 2 = false := by
  decide +kernel

end CertiLeanTest.Heap.ResetHolderSteps
