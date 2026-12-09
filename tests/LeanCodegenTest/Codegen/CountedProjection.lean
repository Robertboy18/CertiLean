/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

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
(`Closing.moduleEntryCountedRefinesAt_linked`): claim level 1 with the premise `CountsReady 0` at
the entry, and no `total`.

`Step.value` is a copy of `ForInStep.value`, `Window.start` of `Subarray.start` (field 1 of three,
borrowed parameter).

`keepOr` releases its parameter with a nonpersistent decrement (`dec p 1 false false`,
`lean_dec_ref`) that may free it, which the counted route does not take (its claim knows only
`CountsReady 0` at the entry). The run-check route (`Tactic.Codegen.RunCheck`) certifies it: the
kernel evaluates `BodyProfile.checkRun` on the body under `BodyProfile.header`, and `refines` is
`ArgumentsCountedRefines` at the header program, runtime and projection identifiers from headroom 1
to 0, with the premise `Runtime.ArgumentsReady` of the arguments, which `keepOr_argumentsReady`
satisfies on a real argument state.

`firstOwn` projects a field of the result of a call and then releases that result; the run check
has no call node and the counted route takes no nonpersistent decrement, so it stays rejected.
-/

namespace LeanCodegen.Tactic.CountedProjectionTests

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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen Step.value

/-- `refines` of `Step.value` is `ModuleEntryCountedRefinesAt` at the program and the runtime of
the inline-closure header and headroom 0. -/
example :=
  (Step.value.codegen.refines :
    EndToEnd.ModuleEntryCountedRefinesAt
      (EndToEnd.Closing.Input.headerProgram Step.value.codegen.input
        Step.value.codegen.inline_closure)
      (EndToEnd.Closing.Input.headerRuntime Step.value.codegen.input
        Step.value.codegen.inline_closure)
      _ _ Step.value.codegen.function Step.value.codegen.declaration Step.value.codegen.code 0)

/-- The first position of a window, as `Subarray.start`. -/
def Window.start (w : Window) : Nat := w.begin

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen Window.start

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains
    `LeanCodegen.Tactic.CountedProjectionTests.Window.start.codegen.total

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
no call node, so the run-check route does not take the body. -/
def firstOwn (p : Lists) : List Nat := (own p).first

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of LeanCodegen.Tactic.CountedProjectionTests.firstOwn (witness hole, without node checks): let _x.12 := LeanCodegen.Tactic.CountedProjectionTests.own p.11; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen firstOwn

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
certify_codegen keepOr

/-- `refines` of `keepOr` is `ArgumentsCountedRefines` at the program and the runtime of the
inline-closure header, from headroom 1 (the increment of the `false` arm) to 0. -/
example :=
  (keepOr.codegen.refines :
    CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines
      (EndToEnd.Closing.Input.headerProgram keepOr.codegen.input keepOr.codegen.inline_closure)
      (EndToEnd.Closing.Input.headerRuntime keepOr.codegen.input keepOr.codegen.inline_closure)
      _ _ keepOr.codegen.function keepOr.codegen.declaration keepOr.codegen.code 1 0)

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `LeanCodegen.Tactic.CountedProjectionTests.keepOr.codegen.total

open CompCert.V318.Concrete.Runtime in
/-- The premise of `keepOr.codegen.refines` holds on a real argument state: the byte `1` and the
object `.heap 0` of the heap image of `⟨[], []⟩`, a constructor of count 1 whose two fields are
boxed scalars, are `ArgumentsReady` (`HeapImage.argumentsReady`). -/
theorem keepOr_argumentsReady :
    LeanCodegen.Runtime.ArgumentsReady [.scalar (.uint8 1), .heap 0]
      (HeapImage.source [⟨0, [.tagged 0, .tagged 0]⟩]) := by
  refine HeapImage.argumentsReady ?_ rfl rfl ?_ ?_
  · simp [HeapImage.WellFormed, HeapImage.WellFormedFrom, ConstructorImage.WellFormed,
      ImageValue.WellFormed, LeanCodegen.Runtime.smallNatBound, LeanCodegen.RuntimeLimits.lean64]
  · intro address member
    simp at member
    simp [member]
  · intro address
    by_cases zero : address = 0
    · subst zero
      simp [HeapImage.fieldRefs, ImageValue.source]
    · simp [HeapImage.fieldRefs, ImageValue.source, Ne.symm zero]

end LeanCodegen.Tactic.CountedProjectionTests
