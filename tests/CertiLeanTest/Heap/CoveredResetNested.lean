/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Heap.CoveredJoinsCheck
import Std.Time.DateTime.PlainDateTime
import Std.Http.Data.Request
import Std.Http.Protocol.H1.Reader

/-!
# Reset blocks of the fields of a parameter

The covered route knows the constructor layouts of the parameters (`layoutsOf` of
`CoveredJoinsEntryRefines`) and the field layouts of the parameters that a field claim gives
(`fieldLayoutsOf`): it takes a reset block of a parameter or of a local read from a field of known
layouts, but no reset block inside the reset block of another local. Lean 4.35 compiles the three
copies below to reset blocks of fields:
* `withHours` (a copy of `Std.Time.PlainDateTime.withHours`, `{ dt with time := { dt.time with
  hour } }`) declares a reset block of `dt` whose body reads the fields of `dt.time`, a masked
  local of the block, and declares a reset block of it. The reuse body of that inner block is the
  reuse switch of the outer one.
* `builderHeaders` (a copy of `Std.Http.Request.Builder.headers`) has the same two blocks, and its
  inner block also reads and stores scalar fields of `builder.line`.
* `getError` (a copy of `Std.Http.Protocol.H1.Reader.getError`) reads the state of the reader,
  releases the reader and cases on the state. Its arm `failed` declares a reset block of the
  state, which is a field of the parameter, not the parameter.

Each `verdict` example below is one kernel evaluation (`decide +kernel`) of `checkCoveredJoins`
on the recorded impure body, as in `CertiLeanTest.Heap.CoveredJoinsCheck`, with the layouts of
the inductive of the parameter: no body passes it (shown with budget 8). certify rejects
`withHours` and `builderHeaders` (the pins below). It certifies `getError`: its route checks the
body with the field layouts of the parameter (`checkCoveredJoinsOn`), the layouts of the
constructors of the state at the position of the state, so the reset block of the state is one of
a local with known layouts. Its theorem `getError.certified.refines` states
`CoveredJoinsEntryRefines` at the field layouts `getError.certified.fieldLayouts` (the last check).
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.CoveredJoinsCheck (verdict)

namespace CertiLeanTest.Heap.CoveredResetNested

/-- `dt` with the hour `hour`, a copy of `Std.Time.PlainDateTime.withHours` with its inline
attribute. -/
@[inline]
def withHours (dt : Std.Time.PlainDateTime) (hour : Std.Time.Hour.Ordinal) :
    Std.Time.PlainDateTime :=
  { dt with time := { dt.time with hour } }

/-- `builder` with the headers `headers`, a copy of `Std.Http.Request.Builder.headers`. -/
def builderHeaders (builder : Std.Http.Request.Builder) (headers : Std.Http.Headers) :
    Std.Http.Request.Builder :=
  { builder with line := { builder.line with headers } }

/-- The error of a failed reader, a copy of `Std.Http.Protocol.H1.Reader.getError` with its inline
attribute. -/
@[inline]
def getError {dir : Std.Http.Protocol.H1.Direction} (reader : Std.Http.Protocol.H1.Reader dir) :
    Option Std.Http.Protocol.H1.Error :=
  match reader.state with
  | .failed err => some err
  | _ => none

/-- The layout of a structure with two object fields and no scalar fields. -/
def pairLayouts : List ConstructorLayout := [⟨0, 2, 0, 0⟩]

/-- The layout of `Std.Http.Protocol.H1.Reader`: six object fields and one byte. -/
def readerLayouts : List ConstructorLayout := [⟨0, 6, 0, 1⟩]

example : verdict (recording_of% withHours) [some pairLayouts, none] 8 = false := by
  decide +kernel

example : verdict (recording_of% builderHeaders) [some pairLayouts, none] 8 = false := by
  decide +kernel

example : verdict (recording_of% getError) [none, some readerLayouts] 8 = false := by
  decide +kernel

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment
casesLine after increments, field projections, UInt32 unboxes, partial applications and
constructors: join point resetjp.5 is not a let, a cases block on a byte or a return
  line: join point resetjp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or
unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean withHours

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment
casesLine after increments, field projections, UInt32 unboxes, partial applications and
constructors: join point resetjp.5 is not a let, a cases block on a byte or a return
  line: join point resetjp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or
unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean builderHeaders

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean getError

run_meta do
  let states (theorem_ claim : Lean.Name) : Lean.MetaM Bool := do
    return ((← Lean.getConstInfo theorem_).type.find? (·.isConstOf claim)).isSome
  unless ← states ``getError.certified.refines
      ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines do
    throwError "getError.certified.refines is not stated in CoveredJoinsEntryRefines"
  unless ← states ``getError.certified.refines ``getError.certified.fieldLayouts do
    throwError "getError.certified.refines is not stated at getError.certified.fieldLayouts"

end CertiLeanTest.Heap.CoveredResetNested
