/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Heap.CoveredJoinsCheck
import Std.Http.Data.URI.Basic

/-!
# Reset blocks in the arms of an object `cases` emitted as a `switch`

The C backend emits an object `cases` as a `switch` on `lean_obj_tag` unless its arms are two
constructors or a constructor and a default (`caseAlternativesUseSwitch`). Lean 4.35 compiles
`setInfo` below (a copy of `Lean.Syntax.setInfo`) to such a `switch` on the owned syntax `stx`
with four arms, three of which read the fields of `stx` and then declare a reset block of `stx`
that rebuilds the same constructor with the new source info, and `authority?` (a copy of
`Std.Http.RequestTarget.authority?`) to a `switch` with three arms on the owned target `t`, whose
`authorityForm` arm reads its field and declares a reset block of `t` that makes `some a` in its
cell. `stepToMonadic` and `stepToPure` (copies of `Std.Iter.Step.toMonadic` and
`Std.IterM.Step.toPure`, with the inline attributes of the originals) compile to a `switch` on the
owned step with the arms `yield`, `skip` and `done`, whose first two arms read the fields of the
step and declare a reset block of it that rebuilds the same constructor around the converted
iterator. The covered joins check takes such a `switch` when its flag `resetCalls` is set
(`CoveredJoinsReadyWith.objectCases`), which `checkCoveredJoins` sets; the arms are taken followed
by their own join points (`LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive`,
`LocatedEntryRelation.countedObjectTagJoinsRecursive`).

Each `verdict` example below is one kernel evaluation (`decide +kernel`) of `checkCoveredJoins` on
the recorded impure body, as in `CertiLeanTest.Heap.CoveredJoinsCheck`, with the layouts of the
inductive of the matched parameter:
* `setInfo` passes it with budget 3 and not with budget 2, and `authority?`, `stepToMonadic` and
  `stepToPure` with budget 2 and not with budget 1 (the increments of the slow arms of their reset
  blocks);
* `setTri`, whose arm `a` declares its reset block with no field read before it, does not pass it
  (shown with budget 4): the check takes a reset block only after a field read of its reset local.

certify takes `setInfo`, `authority?`, `stepToMonadic` and `stepToPure` by the covered route
with reset blocks (`CoveredJoinsRoute`): `f.certified.refines` is `CoveredJoinsEntryRefines` at the
budget above and the layouts of the inductive at the matched parameter, from
`Closing.Input.coveredJoinsEntryRefines`, which holds for every program; these four declarations
are examples of it. `setTri` stays rejected.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.CoveredJoinsCheck (verdict)

namespace CertiLeanTest.Heap.CoveredResetSwitch

universe w

/-- `stx` with the source info `info`, a copy of `Lean.Syntax.setInfo`. -/
def setInfo (info : SourceInfo) : Syntax → Syntax
  | .atom _ val => .atom info val
  | .ident _ rawVal val pre => .ident info rawVal val pre
  | .node _ kind args => .node info kind args
  | .missing => .missing

/-- The authority of the request target, a copy of `Std.Http.RequestTarget.authority?`. -/
def authority? : Std.Http.RequestTarget → Option Std.Http.URI.Authority
  | .authorityForm a => some a
  | .absoluteForm uri => uri.authority
  | _ => none

/-- The step of `it` as a step of `it.toIterM`, a copy of `Std.Iter.Step.toMonadic` with its inline
attributes. -/
@[always_inline, inline]
def stepToMonadic {α : Type w} {β : Type w} [Std.Iterator α Id β] {it : Std.Iter (α := α) β}
    (step : it.Step) : it.toIterM.Step :=
  ⟨step.val.mapIterator Std.Iter.toIterM, step.property⟩

/-- The step of `it` as a step of `it.toIter`, a copy of `Std.IterM.Step.toPure` with its inline
attributes. -/
@[always_inline, inline]
def stepToPure {α : Type w} {β : Type w} [Std.Iterator α Id β] {it : Std.IterM (α := α) Id β}
    (step : it.Step) : it.toIter.Step :=
  ⟨step.val.mapIterator Std.IterM.toIter, (by simp [Std.Iter.IsPlausibleStep, step.property])⟩

/-- Three constructors, two of them with string fields. -/
inductive Tri where
  /-- One string. -/
  | a (s : String)
  /-- Two strings. -/
  | b (s t : String)
  /-- No field. -/
  | c

/-- `t` with its first string replaced by `s`. -/
def setTri (s : String) : Tri → Tri
  | .a _ => .a s
  | .b _ t => .b s t
  | .c => .c

/-- The layouts of `Lean.Syntax`: `missing` with no field, `node` with three object fields, `atom`
with two and `ident` with four. -/
def syntaxLayouts : List ConstructorLayout :=
  [⟨0, 0, 0, 0⟩, ⟨1, 3, 0, 0⟩, ⟨2, 2, 0, 0⟩, ⟨3, 4, 0, 0⟩]

/-- The layouts of `Std.Http.RequestTarget`: `originForm` with two object fields, `absoluteForm`
and `authorityForm` with one and `asteriskForm` with none. -/
def targetLayouts : List ConstructorLayout :=
  [⟨0, 2, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨2, 1, 0, 0⟩, ⟨3, 0, 0, 0⟩]

/-- The layouts of `Std.IterStep`: `yield` with two object fields, `skip` with one and `done` with
none. -/
def stepLayouts : List ConstructorLayout := [⟨0, 2, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨2, 0, 0, 0⟩]

/-- The layouts of `Tri`: `a` with one object field, `b` with two and `c` with none. -/
def triLayouts : List ConstructorLayout := [⟨0, 1, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨2, 0, 0, 0⟩]

example : verdict (recording_of% setInfo) [none, some syntaxLayouts] 3 = true := by decide +kernel

example : verdict (recording_of% setInfo) [none, some syntaxLayouts] 2 = false := by decide +kernel

example : verdict (recording_of% authority?) [some targetLayouts] 2 = true := by decide +kernel

example : verdict (recording_of% authority?) [some targetLayouts] 1 = false := by decide +kernel

example :
    verdict (recording_of% stepToMonadic) [none, none, none, none, some stepLayouts] 2 = true := by
  decide +kernel

example :
    verdict (recording_of% stepToMonadic) [none, none, none, none, some stepLayouts] 1 = false := by
  decide +kernel

example :
    verdict (recording_of% stepToPure) [none, none, none, none, some stepLayouts] 2 = true := by
  decide +kernel

example :
    verdict (recording_of% stepToPure) [none, none, none, none, some stepLayouts] 1 = false := by
  decide +kernel

example : verdict (recording_of% setTri) [none, some triLayouts] 4 = false := by decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setInfo

/-- `refines` of `setInfo` is the claim of the covered route with reset blocks in the module of
`setInfo` alone, at budget 3 and the layouts of `Lean.Syntax` at `stx`. -/
example : CoveredJoinsEntryRefines
    (setInfo.certified.input.headerProgram setInfo.certified.inline_closure)
    (setInfo.certified.input.headerRuntime setInfo.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [setInfo.certified.input.declaration]))
    [setInfo.certified.input.declaration] setInfo.certified.input.declaration
    setInfo.certified.input.function 3 setInfo.certified.layouts :=
  setInfo.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean authority?

/-- `refines` of `authority?` is the claim of the covered route with reset blocks in the module of
`authority?` alone, at budget 2 and the layouts of `Std.Http.RequestTarget` at its parameter. -/
example : CoveredJoinsEntryRefines
    (authority?.certified.input.headerProgram authority?.certified.inline_closure)
    (authority?.certified.input.headerRuntime authority?.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [authority?.certified.input.declaration]))
    [authority?.certified.input.declaration] authority?.certified.input.declaration
    authority?.certified.input.function 2 authority?.certified.layouts :=
  authority?.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean stepToMonadic

/-- `refines` of `stepToMonadic` is the claim of the covered route with reset blocks in the module
of `stepToMonadic` alone, at budget 2 and the layouts of `Std.IterStep` at `step`. -/
example : CoveredJoinsEntryRefines
    (stepToMonadic.certified.input.headerProgram stepToMonadic.certified.inline_closure)
    (stepToMonadic.certified.input.headerRuntime stepToMonadic.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [stepToMonadic.certified.input.declaration]))
    [stepToMonadic.certified.input.declaration] stepToMonadic.certified.input.declaration
    stepToMonadic.certified.input.function 2 stepToMonadic.certified.layouts :=
  stepToMonadic.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean stepToPure

/-- `refines` of `stepToPure` is the claim of the covered route with reset blocks in the module of
`stepToPure` alone, at budget 2 and the layouts of `Std.IterStep` at `step`. -/
example : CoveredJoinsEntryRefines
    (stepToPure.certified.input.headerProgram stepToPure.certified.inline_closure)
    (stepToPure.certified.input.headerRuntime stepToPure.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [stepToPure.certified.input.declaration]))
    [stepToPure.certified.input.declaration] stepToPure.certified.input.declaration
    stepToPure.certified.input.function 2 stepToPure.certified.layouts :=
  stepToPure.certified.refines

-- `setTri`: the arm `a` declares its reset block of the matched `Tri` with no field read before
-- it, so the covered joins check rejects the body; the other routes do not read reset blocks.
/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment
casesLine after increments, field projections, UInt32 unboxes, partial applications and
constructors: cases on x.2 : tobj: the discriminant has the type tobj in the emitter context, not
UInt8
  line: join point resetjp.3 is not a let, a cases block, an inc, a dec, a scalar set, a return or
unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean setTri

end CertiLeanTest.Heap.CoveredResetSwitch
