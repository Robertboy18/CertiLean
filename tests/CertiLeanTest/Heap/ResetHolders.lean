/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Reset.HeldSteps
import CertiLeanTest.Heap.ScalarNestedReset
import Std.Http.Data.Request

section

/-!
# A field of an owned local before the reuse switch

`HeldReach`, the premise of `LocatedEntryRelation.countedHeldIncRecursive`, holds at a state in
which the owned local `m` reads a constructor object with one object field and `y` reads that
field, as after `let y := oproj[0] m` (`field_reach`), and it holds for an owned local at every
state (`owned_reach`).
-/

open Lean
open CertiLean.Runtime

namespace CertiLeanTest.Heap.ResetHeldReach

/-- The owned local `m`. -/
def m : FVarId := ⟨`m⟩

/-- The projected local `y`. -/
def y : FVarId := ⟨`y⟩

/-- A constructor object of count 1 with the single object field `.heap 1`. -/
def pair : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [.heap 1] [] []

/-- The heap with `pair` at address 0 and no local bound. -/
def base : State where
  locals := fun _ => none
  heap := Heap.empty.insert 0 pair
  next := 2

/-- `base` after `m` is bound to address 0 and `y` to the field of `pair`. -/
def state : State :=
  (base.write m (.heap 0)).write y (.heap 1)

/-- `y` reads the field of the object that the owned local `m` reads. -/
theorem field_reach : CertiLean.CompCert.V318.Concrete.Runtime.HeldReach [m] y state :=
  Or.inr ⟨m, List.mem_singleton_self m, 0, pair, [.heap 1], .heap 1, rfl, rfl, rfl, rfl,
    List.mem_singleton_self _⟩

/-- An owned local reaches itself at every state. -/
theorem owned_reach (held : List FVarId) (objectId : FVarId) (member : objectId ∈ held)
    (state : State) : CertiLean.CompCert.V318.Concrete.Runtime.HeldReach held objectId state :=
  Or.inl member

end CertiLeanTest.Heap.ResetHeldReach

end

section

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

end
