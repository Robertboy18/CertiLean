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
layouts, and a reset block of a masked local of known layouts inside the reset block of another
local (`checkResetHolder`, and `checkResetHolderWith` at `scalar = true` when the inner block also
reads scalar fields). Lean 4.35 compiled the
three original operations to reset blocks of fields:
* `withHours` (a copy of `Std.Time.PlainDateTime.withHours`, `{ dt with time := { dt.time with
  hour } }`) declares a reset block of `dt` whose body reads the fields of `dt.time`, a masked
  local of the block, and declares a reset block of it. The reuse body of that inner block is the
  reuse switch of the outer one.
* `builderHeaders` (a copy of `Std.Http.Request.Builder.headers`) has the same two blocks, and its
  inner block also reads and stores scalar fields of `builder.line`.
* `getError` (the historical `Std.Http.Protocol.H1.Reader.getError` operation) reads the state
  of the reader, releases the reader and cases on the state. Its arm `failed` declares a reset block
  of the state, which is a field of the parameter, not the parameter.

Lean 4.37 removed `Reader.getError` and `Reader.State.failed`. The local `HistoricalReader`
retains their old constructor and field shape for this regression, with current Std payload types.
It is not the current HTTP reader and makes no claim about the current machine's error field.

Each `verdict` example below is one kernel evaluation (`decide +kernel`) of `checkCoveredJoins`
on the recorded impure body, as in `CertiLeanTest.Heap.CoveredJoinsCheck`, with the layouts of
the inductive of the parameter and no field layouts: no body passes it (shown with budget 8).
certify certifies all three: their routes check the body with the field layouts of the parameter.
For `getError` these are the layouts of the constructors of the state at the position of the
state, so the reset block of the state is one of a local with known layouts. For `withHours` they
are the layouts of `Std.Time.PlainTime` at the position of `dt.time`, so the inner reset block is
one of a held local with known layouts (`checkCoveredJoinsOn`). For `builderHeaders` they are the
layouts of the constructor that the inner reset block reuses at the position of `builder.line`; its
inner block also reads scalar fields of the held local, which the scalar join check takes
(`checkScalarJoinsOn`, whose reset prefix checks the inner block with `checkResetHolderWith` at
`scalar = true`). Their theorems `getError.certified.refines` and `withHours.certified.refines` state
`CoveredJoinsEntryRefines`, and `builderHeaders.certified.refines` states
`CoveredScalarJoinsEntryRefines`, at their field layouts `getError.certified.fieldLayouts`,
`withHours.certified.fieldLayouts` and `builderHeaders.certified.fieldLayouts` (the last checks).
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

/-- The eight reader-state constructors used by the Lean 4.35 reset regression, in their original
order. The payload types are the current Std types; this is a representation fixture. -/
inductive HistoricalReaderState (dir : Std.Http.Protocol.H1.Direction) : Type
  | needStartLine : HistoricalReaderState dir
  | needHeader : Nat → HistoricalReaderState dir
  | readBody : Std.Http.Protocol.H1.Reader.BodyState → HistoricalReaderState dir
  | «continue» : HistoricalReaderState dir → HistoricalReaderState dir
  | pending : HistoricalReaderState dir
  | complete : HistoricalReaderState dir
  | closed : HistoricalReaderState dir
  | failed : Std.Http.Protocol.H1.Error → HistoricalReaderState dir

/-- The six object fields and one byte of the historical reader reset fixture. -/
structure HistoricalReader (dir : Std.Http.Protocol.H1.Direction) where
  state : HistoricalReaderState dir
  input : ByteArray.Iterator
  messageHead : Std.Http.Protocol.H1.Message.Head dir
  messageCount : Nat
  bodyBytesRead : Nat
  headerBytesRead : Nat
  noMoreInput : Bool

/-- The historical reader error operation used by the field-reset regression. -/
@[inline]
def getError {dir : Std.Http.Protocol.H1.Direction} (reader : HistoricalReader dir) :
    Option Std.Http.Protocol.H1.Error :=
  match reader.state with
  | .failed err => some err
  | _ => none

/-- The layout of a structure with two object fields and no scalar fields. -/
def pairLayouts : List ConstructorLayout := [⟨0, 2, 0, 0⟩]

/-- The layout of `HistoricalReader`: six object fields and one byte. -/
def readerLayouts : List ConstructorLayout := [⟨0, 6, 0, 1⟩]

example : verdict (recording_of% withHours) [some pairLayouts, none] 8 = false := by
  decide +kernel

example : verdict (recording_of% builderHeaders) [some pairLayouts, none] 8 = false := by
  decide +kernel

example : verdict (recording_of% getError) [none, some readerLayouts] 8 = false := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean withHours

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean builderHeaders

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean getError

/-- Keep the covered claims at both inferred layout functions, without added premises. -/
example := (getError.certified.refines : CoveredJoinsEntryRefines _ _ _ _ _ _ _ _
  getError.certified.layouts getError.certified.fieldLayouts)
example := (withHours.certified.refines : CoveredJoinsEntryRefines _ _ _ _ _ _ _ _
  withHours.certified.layouts withHours.certified.fieldLayouts)
example := (builderHeaders.certified.refines : CoveredScalarJoinsEntryRefines _ _ _ _ _ _ _ _
  builderHeaders.certified.layouts builderHeaders.certified.fieldLayouts)

run_meta do
  let states (theorem_ claim : Lean.Name) : Lean.MetaM Bool := do
    return ((← Lean.getConstInfo theorem_).type.find? (·.isConstOf claim)).isSome
  unless ← states ``getError.certified.refines
      ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines do
    throwError "getError.certified.refines is not stated in CoveredJoinsEntryRefines"
  unless ← states ``getError.certified.refines ``getError.certified.fieldLayouts do
    throwError "getError.certified.refines is not stated at getError.certified.fieldLayouts"
  unless ← states ``withHours.certified.refines
      ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines do
    throwError "withHours.certified.refines is not stated in CoveredJoinsEntryRefines"
  unless ← states ``withHours.certified.refines ``withHours.certified.fieldLayouts do
    throwError "withHours.certified.refines is not stated at withHours.certified.fieldLayouts"
  unless ← states ``builderHeaders.certified.refines
      ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsEntryRefines do
    throwError "builderHeaders.certified.refines is not stated in CoveredScalarJoinsEntryRefines"
  unless ← states ``builderHeaders.certified.refines ``builderHeaders.certified.fieldLayouts do
    throwError "builderHeaders.certified.refines is not stated at builderHeaders.certified.fieldLayouts"

end CertiLeanTest.Heap.CoveredResetNested
