/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Jump.MemberLet

/-!
# Field reads, projections and unboxes before a body with join points

A body often reads the scalar fields of its object parameters first and only then calls other
functions, as the derived `BEq` of a structure with a `Bool` field and the tests of such a
structure do. The field reads need the scalar areas of the heap related to the memory
(`ScalarHeapReady`); a call whose claim does not keep that relation ends it. So
`JoinedCallee.shapedCallRunAt` and `JoinedCallee.memberRefinesAt` take a prefix `StepPrefix` of
`let`s run under the entry premises `good :: extra` before the rest of the body under `[good]`.
This module gives the prefixes of field reads, projections and unboxes:

* `ReadOrData`: a `let` that is a field read of `ScalarPrefix.readCheck` or a projection or unbox
  of `JoinDataStep`;
* `StepPrefix.split` and `StepPrefix.of_split`: the rest after the longest prefix of `let`s that a
  Boolean check accepts, and its prefix when the check is sound;
* `ReadOrData.check` and `ReadOrData.check_sound`: such a check of `ReadOrData` `let`s that keep
  `HeapInvariant shapes`, which the kernel evaluates.

The results hold for every program, profile, shape context, check and body (claim level 1).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- `ReadOrData program declaration`: `declaration` is a field read that `ScalarPrefix.readCheck`
accepts or a projection or unbox `let` (`JoinDataStep`) at the projection identifiers of the
generated-main inline header: the `let`s of the read prefixes of `JoinedCallee.memberRefinesAt`.
-/
def ReadOrData (program : CheckedProgram) (declaration : LetDecl .impure) : Prop :=
  ScalarPrefix.readCheck declaration = true ∨
    JoinDataStep program Program.GeneratedMainInlineHeader.identifiers.projection declaration

/-- `StepPrefix.split check code`: the rest of `code` after its longest prefix of `let`s that
`check` accepts. -/
def StepPrefix.split (check : LetDecl .impure → Bool) : Code .impure → Code .impure
  | .let declaration next =>
      if check declaration then StepPrefix.split check next else .let declaration next
  | code => code

/-- `StepPrefix.split` is sound: when every `let` that `check` accepts has `step` and keeps
`invariant` (`sound`), `code` is `StepPrefix.split check code` after a `StepPrefix`. For every
invariant, primitive set, step predicate, check and body. -/
theorem StepPrefix.of_split {invariant : Runtime.State → Prop} {primitives : Runtime.Primitives}
    {step : LetDecl .impure → Prop} {check : LetDecl .impure → Bool}
    (sound : ∀ declaration, check declaration = true →
      step declaration ∧ LetPreserves invariant primitives declaration) :
    ∀ code, StepPrefix invariant primitives step code (StepPrefix.split check code)
  | .let declaration next => by
      by_cases accepted : check declaration = true
      · rw [StepPrefix.split, ite_eq_left accepted]
        exact .cons (sound _ accepted).1 (sound _ accepted).2 (StepPrefix.of_split sound next)
      · rw [StepPrefix.split, ite_eq_right accepted]
        exact .done
  | .jp .. | .return .. | .jmp .. | .cases .. | .fun .. | .unreach .. | .oset .. | .uset ..
  | .sset .. | .setTag .. | .inc .. | .dec .. | .del .. => .done

/-- The Boolean check of a `let` of the prefixes of `ReadOrData` at the profile `profile`, which
the kernel evaluates: a field read that `ScalarPrefix.readCheck` accepts or a projection or unbox
`let` that `JoinDataStep.check` accepts, whose destination shape `letShapeOk` accepts under
`shapes` (`letShapedWith` with no calls, so the module and signature are immaterial). -/
def ReadOrData.check {program : CheckedProgram} {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary} {primitives : Runtime.Primitives}
    (profile :
      BodyProfile program runtime Program.GeneratedMainInlineHeader.identifiers.projection
        runtimeHeader primitives)
    (shapes : ShapeContext) (declaration : LetDecl .impure) : Bool :=
  (ScalarPrefix.readCheck declaration || JoinDataStep.check profile declaration) &&
    letShapedWith [] ⟨fun _ => shapes, fun _ => none⟩ shapes false declaration.fvarId
      declaration.value

/-- `ReadOrData.check` is sound: a `let` that it accepts is a `ReadOrData` of the program of the
profile and keeps `HeapInvariant shapes` at every primitive set `stepPrimitives` whose literal and
boxing steps are the concrete ones (`heapInvariant_letPreserves` at no calls). -/
theorem ReadOrData.check_sound {program : CheckedProgram} {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary} {primitives stepPrimitives : Runtime.Primitives}
    {profile :
      BodyProfile program runtime Program.GeneratedMainInlineHeader.identifiers.projection
        runtimeHeader primitives}
    {shapes : ShapeContext} {declaration : LetDecl .impure}
    (literal : Runtime.LiteralRefinement stepPrimitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement stepPrimitives)
    (checked : ReadOrData.check profile shapes declaration = true) :
    ReadOrData program declaration ∧
      LetPreserves (HeapInvariant shapes) stepPrimitives declaration := by
  simp only [ReadOrData.check, Bool.and_eq_true, Bool.or_eq_true] at checked
  exact ⟨checked.1.imp_right JoinDataStep.check_sound,
    heapInvariant_letPreserves literal boxing (fun called => absurd called Bool.false_ne_true)
      checked.2⟩

end CertiLean.CompCert.V318.Concrete.Runtime
