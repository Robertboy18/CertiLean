/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Tests for a field projection with a nonpersistent increment, alone in its module

The functions below read one field of a constructor object and return it: their impure body is
`let x := oproj[i] s; inc x; return x`, the shape of `ForInStep.value` and `Subarray.start`, with
an increment that does not know whether the field is persistent (`inc x 1 true false`). They call
no other definition of their C file. The check of a projection asks the facts of the generated-main
projection helpers, which the profile `BodyProfile.dispatcher` of `Config.lp64` lacks, so before
this route the body validator left a hole at the projection (phase G). Now the verdict evaluates
such a body under `Config.lp64InlineClosure` as a module of its own (`Module.members?` at
`alone`, `Counted.takesCalls`), and the counted route certifies it under the profile
`BodyProfile.header`: it adds `inline_closure`, a `CalleeBodyReadyAt … true` theorem for the body at
the header program and runtime, and `refines`, stated as `EndToEnd.ModuleEntryCountedRefinesAt` at
the header program, runtime and projection identifiers and headroom 0
(`Closing.moduleEntryCountedRefinesAt_linked`): compiler IR → C refinement with the premise `CountsReady 0` at
the entry. `Step.value` also produces a `total` proof. `Window.start` retains only `refines`.

`Step.value` is a copy of `ForInStep.value`, `Window.start` of `Subarray.start` (field 1 of three,
borrowed parameter).

`keepOr` releases its parameter with a nonpersistent decrement (`dec p 1 false false`,
`lean_dec_ref`) that may free it, which the counted route does not take (its claim knows only
`CountsReady 0` at the entry). The run-check route (`Tactic.Certify.RunCheck`) certifies it: the
kernel evaluates `BodyProfile.checkRun` on the body under `BodyProfile.header`, and `refines` is
`ArgumentsCountedRefines` at the header program, runtime and projection identifiers from headroom 1
to 0, with the premise `Runtime.ArgumentsReady` of the arguments, which `keepOr_argumentsReady`
satisfies on a real argument state.

`firstOwn` projects a field of the result of a call and then releases that result; the run check
has no call node and the counted route before the last passes takes no nonpersistent decrement, so
the earlier routes reject it. The counted route of the last passes certifies it.

`keepOrNo` releases its parameter with a nonpersistent decrement and reads a ground static, an
extracted closed term: the run-check route certifies it beside the statics that it reads, and
`refines` is `StaticsCountedRefines` at every value of the statics, with the premise
`Runtime.CountedArgumentsReady` of the arguments and the persistence of the statics' values.
`keepOrPair` passes such a read to a constructor beside a field projection, which the run check
does not take. `keepOrBig` reads a closed term through its once cell instead: the same route
certifies it, and `refines` also takes the premise that the cell's value has the term's type.
`keepOrBigPair` adds a field projection in a reset join point, which the run check does not take.
The routes before the last passes reject `keepOrPair` and `keepOrBigPair`, and the counted route of
the last passes (`Tactic.Certify.CountedRoute`) certifies both, with `refines` stated as
`HeaderRouteTablesModuleCallRefines` at every value of the closed term.
-/

namespace CertiLean.Tactic.CountedProjectionTests

universe u

/-- A step of a loop, as `ForInStep`. -/
inductive Step (α : Type u) where
  /-- Stop with a value. -/
  | done : α → Step α
  /-- Go on with a value. -/
  | yield : α → Step α

/-- The value of a step, as `ForInStep.value`. -/
def Step.value {α : Type u} (x : Step α) : α :=
  match x with
  | .done a => a
  | .yield a => a

/-- An array with bounds, as `Subarray`. -/
structure Window where
  /-- The array. -/
  array : Array Nat
  /-- The first position. -/
  begin : Nat
  /-- The position after the last. -/
  stop : Nat

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Step.value
#assert_axioms Step.value.certified.refines Step.value.certified.total

/-- `refines` of `Step.value` is `ModuleEntryCountedRefinesAt` at the program and the runtime of
the inline-closure header and headroom 0. -/
example :=
  (Step.value.certified.refines :
    EndToEnd.ModuleEntryCountedRefinesAt
      (EndToEnd.Closing.Input.headerProgram Step.value.certified.input
        Step.value.certified.inline_closure)
      (EndToEnd.Closing.Input.headerRuntime Step.value.certified.input
        Step.value.certified.inline_closure)
      _ _ Step.value.certified.function Step.value.certified.declaration Step.value.certified.code 0)

/-- The first position of a window, as `Subarray.start`. -/
def Window.start (w : Window) : Nat := w.begin

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Window.start

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Window.start.certified.refines_placed

/-- An array of the window can be placed before its enclosing constructor. -/
example {xs : List CertiLean.Runtime.Value} {cap : Nat}
    (room : xs.length ≤ cap) (objects : CertiLean.Runtime.allObjectValues xs) :
    EndToEnd.OpaqueObject (Source.Model.arrayObject cap xs) 1 :=
  ⟨Source.Model.ArrayOp.arrayObject_valid room objects, fun _ _ _ => nofun,
    fun _ _ _ => nofun, ⟨Nat.one_pos, by decide⟩⟩

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains
    `CertiLean.Tactic.CountedProjectionTests.Window.start.certified.total

/-- Two lists. -/
structure Lists where
  /-- The first list. -/
  first : List Nat
  /-- The second list. -/
  second : List Nat

/-- The lists of `p`, swapped, not inlined. -/
@[noinline]
def own (p : Lists) : Lists := ⟨p.second, p.first⟩

/-- The first list of `own p`: the body releases `own p` after the projection. The run check has
no call node, so the run-check route does not take the body; the counted route of the last
passes does. -/
def firstOwn (p : Lists) : List Nat := (own p).first

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.CountedProjectionTests.firstOwn (witness hole, without node checks): let _x.12 := CertiLean.Tactic.CountedProjectionTests.own p.11; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes firstOwn

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstOwn
example := (firstOwn.certified.refines :
  EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ (asked := []))

/-- The lists, or one list. -/
inductive Two where
  /-- The lists. -/
  | one : Lists → Two
  /-- One list. -/
  | two : List Nat → Two

/-- `Two.one p`, or `Two.two p.first`. The `false` arm projects the first list, increments it and
releases `p` with `dec p 1 false false` (`lean_dec_ref`), which may free `p`. -/
def keepOr (b : Bool) (p : Lists) : Two := if b then .one p else .two p.first

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepOr

/-- `refines` of `keepOr` is `ArgumentsCountedRefines` at the program and the runtime of the
inline-closure header, from headroom 1 (the increment of the `false` arm) to 0. -/
example :=
  (keepOr.certified.refines :
    CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines
      (EndToEnd.Closing.Input.headerProgram keepOr.certified.input keepOr.certified.inline_closure)
      (EndToEnd.Closing.Input.headerRuntime keepOr.certified.input keepOr.certified.inline_closure)
      _ _ keepOr.certified.function keepOr.certified.declaration keepOr.certified.code 1 0)

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `CertiLean.Tactic.CountedProjectionTests.keepOr.certified.total

open CompCert.V318.Concrete.Runtime in
/-- The premise of `keepOr.certified.refines` holds on a real argument state: the byte `1` and the
object `.heap 0` of the heap image of `⟨[], []⟩`, a constructor of count 1 whose two fields are
boxed scalars, are `ArgumentsReady` (`HeapImage.argumentsReady`). -/
theorem keepOr_argumentsReady :
    CertiLean.Runtime.ArgumentsReady [.scalar (.uint8 1), .heap 0]
      (HeapImage.source [⟨0, [.tagged 0, .tagged 0], [], []⟩]) := by
  refine HeapImage.argumentsReady ?_ rfl rfl ?_ ?_
  · simp [HeapImage.WellFormed, HeapImage.WellFormedFrom, ConstructorImage.WellFormed,
      ImageValue.WellFormed, CertiLean.Runtime.smallNatBound, CertiLean.RuntimeLimits.lean64]
  · intro address member
    simp at member
    simp [member]
  · intro address
    by_cases zero : address = 0
    · subst zero
      simp [HeapImage.fieldRefs, ImageValue.source]
    · simp [HeapImage.fieldRefs, ImageValue.source, Ne.symm zero]

/-- `Except.ok p`, or the ground static `Except.error "no"`. The `false` arm releases `p` with
`dec p 1 false false` (`lean_dec_ref`), which may free it, and then reads the extracted closed term
`keepOrNo._closed_1`, a ground constructor whose global points to its static object. -/
def keepOrNo (b : Bool) (p : Lists) : Except String Lists := if b then .ok p else .error "no"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepOrNo

/-- `refines` of `keepOrNo` is `StaticsCountedRefines` at the program and the runtime of the
inline-closure header, from headroom 0 to 0, at every value of its one ground static, with no once
cell. -/
example :=
  (keepOrNo.certified.refines :
    ∀ value, CompCert.V318.Concrete.Runtime.StaticsCountedRefines
      (EndToEnd.Closing.Input.headerProgram keepOrNo.certified.input keepOrNo.certified.inline_closure)
      (EndToEnd.Closing.Input.headerRuntime keepOrNo.certified.input keepOrNo.certified.inline_closure)
      _ _ _ ⟨_, value⟩ (CompCert.V318.Concrete.Runtime.OnceTarget.statics [] value)
      keepOrNo.certified.function keepOrNo.certified.declaration
      keepOrNo.certified.code 0 0)

/-- `Except.ok p`, or `Except.error (p.first, "no")`: the `false` arm projects a field of `p`
inside a reset join point and passes the read of a ground static to a constructor; the run check
takes neither (a constructor takes owned arguments), and the counted route takes both. -/
def keepOrPair (b : Bool) (p : Lists) : Except (List Nat × String) Lists :=
  if b then .ok p else .error (p.first, "no")

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let first.4 := proj[0] p.3 is not an erased value, a small natural literal or a scalar literal
  line: join point resetjp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes keepOrPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepOrPair

example :=
  (keepOrPair.certified.refines :
    ∀ value, _ → EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _
      (asked := []))

/-- `Except.ok p`, or `Except.error 100000000000000000000`: the `false` arm releases `p` with
`dec p 1 false false` and then reads an extracted closed term whose value holds a big integer, so
the compiler reads it through its once cell (`lean_obj_once`). -/
def keepOrBig (b : Bool) (p : Lists) : Except Int Lists :=
  if b then .ok p else .error 100000000000000000000

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepOrBig

/-- `refines` of `keepOrBig` is `StaticsCountedRefines` at every value of the statics, with the
once cell of its closed term, under the premise that the value of that term has its type. -/
example :=
  (keepOrBig.certified.refines :
    ∀ value, (∀ target : CompCert.V318.Concrete.Runtime.OnceTarget
        (EndToEnd.Closing.Input.headerProgram keepOrBig.certified.input keepOrBig.certified.inline_closure),
        target ∈ _ → CompCert.V318.Concrete.Runtime.GeneratedValueType
          (value target.name) (.const target.typeName [])) →
      CompCert.V318.Concrete.Runtime.StaticsCountedRefines
        (EndToEnd.Closing.Input.headerProgram keepOrBig.certified.input keepOrBig.certified.inline_closure)
        (EndToEnd.Closing.Input.headerRuntime keepOrBig.certified.input keepOrBig.certified.inline_closure)
        _ _ _ ⟨[], value⟩ (CompCert.V318.Concrete.Runtime.OnceTarget.statics _ value)
        keepOrBig.certified.function keepOrBig.certified.declaration
        keepOrBig.certified.code 0 0)

/-- `Except.ok p`, or `Except.error (p.first, 100000000000000000000)`: the `false` arm reads a once
cell and projects a field of `p` inside a reset join point; the run check takes no projection
there, and the counted route takes it. -/
def keepOrBigPair (b : Bool) (p : Lists) : Except (List Nat × Int) Lists :=
  if b then .ok p else .error (p.first, 100000000000000000000)

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let first.6 := proj[0] p.5 is not an erased value, a small natural literal or a scalar literal
  line: join point resetjp.7 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes keepOrBigPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepOrBigPair

example :=
  (keepOrBigPair.certified.refines :
    ∀ value, _ → EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _)

end CertiLean.Tactic.CountedProjectionTests
