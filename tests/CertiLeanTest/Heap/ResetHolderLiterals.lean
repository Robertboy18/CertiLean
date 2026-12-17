/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Heap.ScalarNestedReset
import Std.Http.Protocol.H1

/-!
# Scalar literals, boxed scalars and constructors in the inner reset body of a nested reset block

`closeReader`, `noMoreInput` and `userClosedBody` below are copies of
`Std.Http.Protocol.H1.Machine.closeReader`, `Std.Http.Protocol.H1.Machine.noMoreInput` and
`Std.Http.Protocol.H1.Machine.userClosedBody` at one direction. Lean 4.35 compiles each to a reset
block of `machine` whose body reads the fields of `machine.reader` (or `machine.writer`) and
declares the reset block of that field, whose body starts with the scalar literal `let _x := 1`
before its reuse join point, whose body stores that literal into the reused object,
`sset z[6, 0] := _x`. The nested
reset check at `scalar = true` (`checkResetHolderWith`) takes the literal `let`s there, and its
soundness gives the constructor `CoveredScalarJoinsReadyWith.resetHolderLiterals`.
`closeWriter`, a copy of `Std.Http.Protocol.H1.Machine.closeWriter` at one direction, also
declares the boxed scalar `let _x := Writer.State.closed`, a constructor without fields, in the
inner reset body, which the inner reuse stores into the reused object as an owned local; the check
takes it too. `setKnownSize`, a copy of `Std.Http.Protocol.H1.Machine.setKnownSize`, declares the
constructor `some size` with a field there, which allocates from the owned local `size`; the check
takes it too, on the owned locals that the constructor leaves. `fixedUserDataBytes` declares
`some (.fixed userDataBytes)` there after `inc userDataBytes` on a field local of the writer, a step
that is not a `let`, and the check rejects it.

Each example below is one kernel evaluation (`decide +kernel`) of
`CertiLeanTest.Heap.ScalarNestedReset.casesOnVerdict` (`checkScalarCasesOn … true`) on the
recorded impure body, with the layout of `Std.Http.Protocol.H1.Machine` at `machine` (six object
fields and three scalar bytes): the three bodies pass it with the layout of
`Std.Http.Protocol.H1.Reader` (six object fields and one scalar byte) at position 0, or of
`Std.Http.Protocol.H1.Writer` (six object fields and three scalar bytes) at position 1, with budget
16, `closeWriter` and `setKnownSize` pass it with the layout of `Std.Http.Protocol.H1.Writer` at
position 1, and `closeReader` does not with no field layouts or with budget 2, nor
`fixedUserDataBytes` at all.

`closeReaderAny`, `noMoreInputAny`, `userClosedBodyAny`, `closeWriterAny` and `setKnownSizeAny` are
the copies at every direction, as in the library, with `@[inline]`; they are certified
(`certilean`), and their claims elaborate in more than the default heartbeats.
-/

open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.ScalarNestedReset (casesOnVerdict)
open Std.Http.Protocol.H1

namespace CertiLeanTest.Heap.ResetHolderLiterals

/-- `machine` with a closed reader, a copy of `Std.Http.Protocol.H1.Machine.closeReader`. -/
def closeReader (machine : Machine .receiving) : Machine .receiving :=
  { machine with reader := { machine.reader with noMoreInput := true } }

/-- `machine` with no more input, a copy of `Std.Http.Protocol.H1.Machine.noMoreInput`. -/
def noMoreInput (machine : Machine .receiving) : Machine .receiving :=
  { machine with reader := { machine.reader with noMoreInput := true }, pullBodyStalled := false }

/-- `machine` whose user closed the body, a copy of
`Std.Http.Protocol.H1.Machine.userClosedBody`. -/
def userClosedBody (machine : Machine .receiving) : Machine .receiving :=
  { machine with writer := { machine.writer with userClosedBody := true } }

/-- The layouts of `Std.Http.Protocol.H1.Machine`: six object fields and three scalar bytes. -/
def machineLayouts : List ConstructorLayout := [⟨0, 6, 0, 3⟩]

/-- The layouts of `Std.Http.Protocol.H1.Reader`: six object fields and one scalar byte. -/
def readerLayouts : List ConstructorLayout := [⟨0, 6, 0, 1⟩]

example : casesOnVerdict (recording_of% closeReader) [some machineLayouts]
    [some [(0, readerLayouts)]] 16 = true := by
  decide +kernel

example : casesOnVerdict (recording_of% noMoreInput) [some machineLayouts]
    [some [(0, readerLayouts)]] 16 = true := by
  decide +kernel

/-- The layouts of `Std.Http.Protocol.H1.Writer`: six object fields and three scalar bytes. -/
def writerLayouts : List ConstructorLayout := [⟨0, 6, 0, 3⟩]

example : casesOnVerdict (recording_of% userClosedBody) [some machineLayouts]
    [some [(1, writerLayouts)]] 16 = true := by
  decide +kernel

/-- `machine` with a closed writer, a copy of `Std.Http.Protocol.H1.Machine.closeWriter`. -/
def closeWriter (machine : Machine .receiving) : Machine .receiving :=
  { machine with writer := { machine.writer with state := .closed, userClosedBody := true } }

example : casesOnVerdict (recording_of% closeWriter) [some machineLayouts]
    [some [(1, writerLayouts)]] 16 = true := by
  decide +kernel

/-- `machine` whose writer knows the body size, a copy of
`Std.Http.Protocol.H1.Machine.setKnownSize`. -/
def setKnownSize (machine : Machine .receiving) (size : Std.Http.Body.Length) :
    Machine .receiving :=
  { machine with writer := { machine.writer with knownSize := some size } }

example : casesOnVerdict (recording_of% setKnownSize) [some machineLayouts]
    [some [(1, writerLayouts)]] 16 = true := by
  decide +kernel

/-- `machine` whose writer knows the body size from the bytes of its user data. -/
def fixedUserDataBytes (machine : Machine .receiving) : Machine .receiving :=
  { machine with writer := { machine.writer with
      knownSize := some (.fixed machine.writer.userDataBytes) } }

example : casesOnVerdict (recording_of% fixedUserDataBytes) [some machineLayouts]
    [some [(1, writerLayouts)]] 16 = false := by
  decide +kernel

example : casesOnVerdict (recording_of% closeReader) [some machineLayouts] [none] 16 = false := by
  decide +kernel

example : casesOnVerdict (recording_of% closeReader) [some machineLayouts]
    [some [(0, readerLayouts)]] 2 = false := by
  decide +kernel

/-- `machine` with a closed reader at every direction, a copy of
`Std.Http.Protocol.H1.Machine.closeReader`. -/
@[inline] def closeReaderAny {dir : Direction} (machine : Machine dir) : Machine dir :=
  { machine with reader := { machine.reader with noMoreInput := true } }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean closeReaderAny

/-- `machine` with no more input at every direction, a copy of
`Std.Http.Protocol.H1.Machine.noMoreInput`. -/
@[inline] def noMoreInputAny {dir : Direction} (machine : Machine dir) : Machine dir :=
  { machine with reader := { machine.reader with noMoreInput := true }, pullBodyStalled := false }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean noMoreInputAny

/-- `machine` whose user closed the body at every direction, a copy of
`Std.Http.Protocol.H1.Machine.userClosedBody`. -/
@[inline] def userClosedBodyAny {dir : Direction} (machine : Machine dir) : Machine dir :=
  { machine with writer := { machine.writer with userClosedBody := true } }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean userClosedBodyAny

/-- `machine` with a closed writer at every direction, a copy of
`Std.Http.Protocol.H1.Machine.closeWriter`. -/
@[inline] def closeWriterAny {dir : Direction} (machine : Machine dir) : Machine dir :=
  { machine with writer := { machine.writer with state := .closed, userClosedBody := true } }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean closeWriterAny

/-- `machine` whose writer knows the body size at every direction, a copy of
`Std.Http.Protocol.H1.Machine.setKnownSize`. -/
@[inline] def setKnownSizeAny {dir : Direction} (machine : Machine dir)
    (size : Std.Http.Body.Length) : Machine dir :=
  { machine with writer := { machine.writer with knownSize := some size } }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean setKnownSizeAny

end CertiLeanTest.Heap.ResetHolderLiterals
