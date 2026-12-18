/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Heap.ScalarNestedReset
import Std.Http.Protocol.H1

/-!
# Scalar literals, boxed scalars and constructors in the inner reset body of a nested reset block

`closeReader`, `noMoreInput` and `userClosedBody` below are copies of the current
`Std.Http.Protocol.H1.Machine.closeReader`, `Std.Http.Protocol.H1.Machine.noMoreInput` and
`Std.Http.Protocol.H1.Machine.userClosedBody` at one direction. The original Lean 4.35 copies
compiled to a reset block of `machine` whose body reads the fields of `machine.reader` (or
`machine.writer`) and declares the reset block of that field, whose body starts with the scalar
literal `let _x := 1` before its reuse join point, whose body stores that literal into the reused
object (`sset z[6, 0] := _x` in the old reader copies). The nested reset check at `scalar = true`
(`checkResetHolderWith`) takes the literal `let`s there, and its soundness gives the constructor
`CoveredScalarJoinsReadyWith.resetHolderLiterals`.

Lean 4.37 distinguishes stopping input (`inputStopped`) from peer closure (`peerClosed`); both
Machine operations also clear `pullBodyStalled`. The name `Reader.noMoreInput` now denotes the
query `peerClosed || inputStopped`, rather than a writable structure field. All five Machine
methods copied here survive in Std, and the `Any` copies are equated to those current methods.

`closeWriter`, a copy of `Std.Http.Protocol.H1.Machine.closeWriter` at one direction, also
declares the boxed scalar `let _x := Writer.State.closed`, a constructor without fields, in the
inner reset body, which the inner reuse stores into the reused object as an owned local; the check
takes it too. `setKnownSize`, a copy of `Std.Http.Protocol.H1.Machine.setKnownSize`, declares the
constructor `some size` with a field there, which allocates from the owned local `size`; the check
takes it too, on the owned locals that the constructor leaves. `fixedUserDataBytes` declares
`some (.fixed userDataBytes)` there after `inc userDataBytes` on a field local of the writer, a step
that is not a `let`. The nested reset check rejects it, and the chain check at `scalar = true`
(`checkResetChainWith … true`) takes the body: the reset block of `machine` with the holder `writer`,
whose reads also read scalar fields, before the reset block of `writer`, whose held steps
(`resetHeldStepsWith`) are that `inc` of a held field local and the two constructors.

Each example below is one kernel evaluation (`decide +kernel`) of
`CertiLeanTest.Heap.ScalarNestedReset.casesOnVerdict` (`checkScalarCasesOn … true`) on the
recorded impure body. The current Machine, Reader and Writer each have six object fields and two
scalar bytes. The five bodies pass with the reader layout at position 0 or the writer layout at
position 1, with budget 16, and so does `fixedUserDataBytes` with the writer layout at position 1.
`closeReader` and `fixedUserDataBytes` do not pass with no field layouts or with budget 2.

`closeReaderAny`, `noMoreInputAny`, `userClosedBodyAny`, `closeWriterAny` and `setKnownSizeAny` are
the copies at every direction, as in the library, with `@[inline]`; they are certified
(`certilean`), and their claims elaborate in more than the default heartbeats. The final
ascriptions require all five unconditional covered scalar principals at their inferred layouts.
-/

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.ScalarNestedReset (casesOnVerdict)
open Std.Http.Protocol.H1

namespace CertiLeanTest.Heap.ResetHolderLiterals

/-- `machine` with a closed reader, a copy of `Std.Http.Protocol.H1.Machine.closeReader`. -/
def closeReader (machine : Machine .receiving) : Machine .receiving :=
  { machine with reader := { machine.reader with inputStopped := true }, pullBodyStalled := false }

/-- `machine` with no more input, a copy of `Std.Http.Protocol.H1.Machine.noMoreInput`. -/
def noMoreInput (machine : Machine .receiving) : Machine .receiving :=
  { machine with reader := { machine.reader with peerClosed := true }, pullBodyStalled := false }

/-- `machine` whose user closed the body, a copy of
`Std.Http.Protocol.H1.Machine.userClosedBody`. -/
def userClosedBody (machine : Machine .receiving) : Machine .receiving :=
  { machine with writer := { machine.writer with userClosedBody := true } }

/-- The layouts of `Std.Http.Protocol.H1.Machine`: six object fields and two scalar bytes. -/
def machineLayouts : List ConstructorLayout := [⟨0, 6, 0, 2⟩]

/-- The layouts of `Std.Http.Protocol.H1.Reader`: six object fields and two scalar bytes. -/
def readerLayouts : List ConstructorLayout := [⟨0, 6, 0, 2⟩]

example : casesOnVerdict (recording_of% closeReader) [some machineLayouts]
    [some [(0, readerLayouts)]] 16 = true := by
  decide +kernel

example : casesOnVerdict (recording_of% noMoreInput) [some machineLayouts]
    [some [(0, readerLayouts)]] 16 = true := by
  decide +kernel

/-- The layouts of `Std.Http.Protocol.H1.Writer`: six object fields and two scalar bytes. -/
def writerLayouts : List ConstructorLayout := [⟨0, 6, 0, 2⟩]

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
    [some [(1, writerLayouts)]] 16 = true := by
  decide +kernel

example : casesOnVerdict (recording_of% fixedUserDataBytes) [some machineLayouts]
    [some [(1, writerLayouts)]] 2 = false := by
  decide +kernel

example : casesOnVerdict (recording_of% fixedUserDataBytes) [some machineLayouts] [none] 16 =
    false := by
  decide +kernel

example : casesOnVerdict (recording_of% closeReader) [some machineLayouts] [none] 16 = false := by
  decide +kernel

example : casesOnVerdict (recording_of% closeReader) [some machineLayouts]
    [some [(0, readerLayouts)]] 2 = false := by
  decide +kernel

/-- `machine` with a closed reader at every direction, a copy of
`Std.Http.Protocol.H1.Machine.closeReader`. -/
@[inline] def closeReaderAny {dir : Direction} (machine : Machine dir) : Machine dir :=
  { machine with reader := { machine.reader with inputStopped := true }, pullBodyStalled := false }

example {dir : Direction} (machine : Machine dir) :
    closeReaderAny machine = Machine.closeReader machine := rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean closeReaderAny

/-- `machine` with no more input at every direction, a copy of
`Std.Http.Protocol.H1.Machine.noMoreInput`. -/
@[inline] def noMoreInputAny {dir : Direction} (machine : Machine dir) : Machine dir :=
  { machine with reader := { machine.reader with peerClosed := true }, pullBodyStalled := false }

example {dir : Direction} (machine : Machine dir) :
    noMoreInputAny machine = Machine.noMoreInput machine := rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean noMoreInputAny

/-- `machine` whose user closed the body at every direction, a copy of
`Std.Http.Protocol.H1.Machine.userClosedBody`. -/
@[inline] def userClosedBodyAny {dir : Direction} (machine : Machine dir) : Machine dir :=
  { machine with writer := { machine.writer with userClosedBody := true } }

example {dir : Direction} (machine : Machine dir) :
    userClosedBodyAny machine = Machine.userClosedBody machine := rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean userClosedBodyAny

/-- `machine` with a closed writer at every direction, a copy of
`Std.Http.Protocol.H1.Machine.closeWriter`. -/
@[inline] def closeWriterAny {dir : Direction} (machine : Machine dir) : Machine dir :=
  { machine with writer := { machine.writer with state := .closed, userClosedBody := true } }

example {dir : Direction} (machine : Machine dir) :
    closeWriterAny machine = Machine.closeWriter machine := rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean closeWriterAny

/-- `machine` whose writer knows the body size at every direction, a copy of
`Std.Http.Protocol.H1.Machine.setKnownSize`. -/
@[inline] def setKnownSizeAny {dir : Direction} (machine : Machine dir)
    (size : Std.Http.Body.Length) : Machine dir :=
  { machine with writer := { machine.writer with knownSize := some size } }

example {dir : Direction} (machine : Machine dir) (size : Std.Http.Body.Length) :
    setKnownSizeAny machine size = Machine.setKnownSize machine size := rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 1000000 in
certilean setKnownSizeAny

/-- Each generated principal retains the covered scalar claim at both inferred layouts. -/
example := (closeReaderAny.certified.refines : CoveredScalarJoinsEntryRefines _ _ _ _ _ _ _ _
  closeReaderAny.certified.layouts closeReaderAny.certified.fieldLayouts)
example := (noMoreInputAny.certified.refines : CoveredScalarJoinsEntryRefines _ _ _ _ _ _ _ _
  noMoreInputAny.certified.layouts noMoreInputAny.certified.fieldLayouts)
example := (userClosedBodyAny.certified.refines : CoveredScalarJoinsEntryRefines _ _ _ _ _ _ _ _
  userClosedBodyAny.certified.layouts userClosedBodyAny.certified.fieldLayouts)
example := (closeWriterAny.certified.refines : CoveredScalarJoinsEntryRefines _ _ _ _ _ _ _ _
  closeWriterAny.certified.layouts closeWriterAny.certified.fieldLayouts)
example := (setKnownSizeAny.certified.refines : CoveredScalarJoinsEntryRefines _ _ _ _ _ _ _ _
  setKnownSizeAny.certified.layouts setKnownSizeAny.certified.fieldLayouts)

end CertiLeanTest.Heap.ResetHolderLiterals
