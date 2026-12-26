/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.ScalarJoinsCheck
import CertiLean.EndToEnd.Closing.Covered.ScalarJoinsEntry
import CertiLeanTest.Heap.CoveredJoinsCheck
import CertiLeanTest.Certify.EarlierDecision

/-!
# Reset blocks that bind an unboxed scalar literal

Lean 4.35 compiles a structure update that reuses the cell of an owned structure and writes a
constant to a scalar field, as `markDone` below (`{ r with done := true }`), to a reset block whose
body binds the scalar literal before the reuse join point, and a reuse body that stores it:
`jp resetjp _x isShared := (let _x.4 := 1; jp reusejp z := (sset z[2, 0] := _x.4; return z);
cases isShared | false => goto reusejp _x | true => let a := ctor ...; goto reusejp a)`.
`resetLets` takes that `let` when its literal is an unboxed scalar (`uint8` to `usize`), its local
has no object type and is fresh (the constructor `scalar` of `ResetLets`); the reset block's claim
then reads the literal step of the runtime (`ResetLiterals`).

Each `verdict` example below is one kernel evaluation (`decide +kernel`) of `checkCoveredJoins` on
the recorded impure body, as in `CertiLeanTest.Heap.CoveredJoinsCheck`, with the layouts of the
structure of the parameter:
* `markDone` passes it with budget 2 (the two increments of the slow arm), and not with budget 1;
  `clearSent` passes it with budget 1, and not with budget 0;
* `setText`, which reads the scalar field before the reset block, and `restart`, whose reset block
  binds a string constant, do not pass it (shown with budget 4).

`scalarVerdict` is the same evaluation of `checkScalarJoins`, which takes the scalar field reads
`let y := sproj[n, k] x` before a body that passes `checkCoveredJoinsWith` at `resetCalls = false`:
`setText` passes it with budget 1 (the increment of the slow arm), and not with budget 0. Its reset
block's slow arm copies the field read into the fresh cell (`sset reuseFailAlloc[2, 0] := done`), a
scalar store whose slot fits (`scalarSlotFits`). `checkScalarJoinsOn_sound` and
`CoveredScalarJoinsReady.ofWith` give `CoveredScalarJoinsReady` for its body. `restart` still fails
it.

When the scalar field follows the object fields, as in `Request` and `Parser` below, the structure
update reads it after an object field read of the reset local: `setTarget` reads
`let body := r.1; let done := sproj[2, 0] r` and `setRest` interleaves them
(`let input := p.0; let failed := sproj[3, 0] p; let message := p.1`) before the reset block.
`checkCoveredJoins` stops at the scalar read and rejects both (`verdict`, budget 4);
`checkScalarJoins` takes them through `checkScalarResetWith`, the reset branch of
`checkCoveredJoinsWith` past scalar field reads: `setTarget` with budget 1 and not 0, `setRest`
with budget 2 (the increments of the slow arm) and not 1.

certify takes `markDone` and `clearSent` by the covered route with reset blocks
(`CoveredJoinsRoute`). Their bodies pass `checkCoveredJoins` at the budget above and store a scalar
field (`touchesScalars`), and `checkScalarJoins` takes them at no larger budget, so the route states
the scalar claim: `f.certified.refines` is `CoveredScalarJoinsEntryRefines` at the budget above and
the layouts of the structure, from `Closing.Input.coveredScalarJoinsEntryRefinesWith` at
`resetCalls = true`, which holds for every program; these two declarations are examples of it. The
same route takes `setText`, `setTarget` and `setRest`, which `checkCoveredJoins` rejects at every
budget and `checkScalarJoins` accepts: `f.certified.refines` is `CoveredScalarJoinsEntryRefines` at
the least budget above and the layouts of the structure. That claim gives a world of the boundary
that relates the scalar fields of the source heap to the placed memory (`ScalarHeapReady`) and
states its call in that world. The heap image places every object with its object fields, `size_t`
fields and scalar bytes (`ConstructorImage`), so at the structure parameter the claim covers calls
with a heap-allocated constructor argument. The earlier check rejects `restart`, whose reset block
binds a string constant. The counted route handles its statics.

`scalarVerdictWith` is the evaluation of `checkScalarJoinsWith` at a given `resetCalls`, and
`scalarVerdict` is it at `false`. At `true` the reset block may also hold the steps of
`resetHeldSteps` (call `let`s, boxed scalar `let`s, releases). `MessageWriter.close` sets the state
of a writer to `closed`, a constructor without fields of an inductive that also has a constructor
with a field, so its reset block binds that constructor, a boxed scalar, before the reuse join
point. `checkScalarJoinsWith` takes the body with budget 5 and not 4, both at `true` and at
`false` (`resetLets` takes a boxed scalar `let`, the constructor `boxed` of `ResetLets`). The route
runs the check at `true`, so certify takes `MessageWriter.close`: its `refines` is
`CoveredScalarJoinsEntryRefines` at budget 5.

`Marked.setValue` reads the scalar flag of `m` and then declares a reset block of `m` that calls
the other member `wrapSome` of its module. The route runs `checkScalarJoinsWith` with the call
check of the module (`memberCall`), so certify takes it by
`Closing.Input.coveredScalarJoinsMembersRefinesWith`: its `refines` is
`CoveredScalarJoinsEntryRefines` in the module of `Marked.setValue` and `wrapSome`.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.CoveredJoinsCheck (verdict)

namespace CertiLeanTest.Heap.CoveredResetScalar

/-- A reader: the text, whether it is done and the number of reads. -/
structure Reader where
  /-- The text. -/
  text : String
  /-- Whether the reader is done. -/
  done : Bool
  /-- The number of reads. -/
  reads : Nat

/-- A writer: a buffer and the number of bytes sent. -/
structure Writer where
  /-- The buffer. -/
  buffer : String
  /-- The number of bytes sent. -/
  sent : UInt64

/-- The layouts of `Reader`: two object fields and one scalar byte. -/
def readerLayouts : List ConstructorLayout := [⟨0, 2, 0, 1⟩]

/-- The layouts of `Writer`: one object field and eight scalar bytes. -/
def writerLayouts : List ConstructorLayout := [⟨0, 1, 0, 8⟩]

/-- The reader `r`, done. -/
def markDone (r : Reader) : Reader := { r with done := true }

/-- The writer `w` with nothing sent. -/
def clearSent (w : Writer) : Writer := { w with sent := 0 }

/-- The reader `r` with the text `s`. -/
def setText (r : Reader) (s : String) : Reader := { r with text := s }

/-- The reader `r` with no text, done. -/
def restart (r : Reader) : Reader := { r with text := "", done := true }

example : verdict (recording_of% markDone) [some readerLayouts] 2 = true := by decide +kernel

example : verdict (recording_of% markDone) [some readerLayouts] 1 = false := by decide +kernel

example : verdict (recording_of% clearSent) [some writerLayouts] 1 = true := by decide +kernel

example : verdict (recording_of% clearSent) [some writerLayouts] 0 = false := by decide +kernel

example : verdict (recording_of% setText) [some readerLayouts, none] 4 = false := by
  decide +kernel

example : verdict (recording_of% restart) [some readerLayouts] 4 = false := by decide +kernel

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkScalarJoinsWith` at `resetCalls` (and `arms = resetCalls`) on the first
body of the recording `r`, as `verdict` of `checkCoveredJoins`: in its emitter context, with the
layouts `layouts` of its parameters in order, no calls, fuel 64 and the budget `budget`, at the
parameters and the owned parameters. -/
def scalarVerdictWith (resetCalls : Bool) (r : Recording)
    (layouts : List (Option (List ConstructorLayout))) (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, CoveredJoinsCheck.contextOf r d with
      | .code code, some context =>
          let params := d.params.toList
          checkScalarJoinsWith context (fun _ _ => none) resetCalls budget (params.map (·.fvarId))
            (fun x => ((params.zip layouts).find? (·.1.fvarId == x)).bind (·.2))
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
            [] 64 code resetCalls
      | _, _ => false

/-- The verdict of `checkScalarJoins` on the first body of the recording `r`: `scalarVerdictWith`
at `resetCalls = false`. -/
def scalarVerdict (r : Recording) (layouts : List (Option (List ConstructorLayout)))
    (budget : Nat) : Bool :=
  scalarVerdictWith false r layouts budget

example : scalarVerdict (recording_of% setText) [some readerLayouts, none] 1 = true := by
  decide +kernel

example : scalarVerdict (recording_of% setText) [some readerLayouts, none] 0 = false := by
  decide +kernel

example : scalarVerdict (recording_of% restart) [some readerLayouts] 4 = false := by
  decide +kernel

/-- A request: a target, a body and whether it is done, the scalar field after the object
fields. -/
structure Request where
  /-- The target. -/
  target : String
  /-- The body. -/
  body : String
  /-- Whether the request is done. -/
  done : Bool

/-- A parser: its input, whether it failed, its message and the rest of its input. -/
structure Parser where
  /-- The input. -/
  input : String
  /-- Whether the parser failed. -/
  failed : Bool
  /-- The message. -/
  message : String
  /-- The rest of the input. -/
  rest : String

/-- The layouts of `Parser`: three object fields and one scalar byte. -/
def parserLayouts : List ConstructorLayout := [⟨0, 3, 0, 1⟩]

/-- The request `r` with the target `s`. -/
def setTarget (r : Request) (s : String) : Request := { r with target := s }

/-- The parser `p` with the rest `s`. -/
def setRest (p : Parser) (s : String) : Parser := { p with rest := s }

example : scalarVerdict (recording_of% setTarget) [some readerLayouts, none] 1 = true := by
  decide +kernel

example : scalarVerdict (recording_of% setTarget) [some readerLayouts, none] 0 = false := by
  decide +kernel

example : verdict (recording_of% setTarget) [some readerLayouts, none] 4 = false := by
  decide +kernel

example : scalarVerdict (recording_of% setRest) [some parserLayouts, none] 2 = true := by
  decide +kernel

example : scalarVerdict (recording_of% setRest) [some parserLayouts, none] 1 = false := by
  decide +kernel

example : verdict (recording_of% setRest) [some parserLayouts, none] 4 = false := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean markDone

/-- `refines` of `markDone` is the claim of the covered route with reset blocks for a body with
scalar fields, in the module of `markDone` alone, at budget 2, the increments of the slow arm, and
the layouts of `Reader` at `r`. -/
example : CoveredScalarJoinsEntryRefines
    (markDone.certified.input.headerProgram markDone.certified.inline_closure)
    (markDone.certified.input.headerRuntime markDone.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [markDone.certified.input.declaration]))
    [markDone.certified.input.declaration] markDone.certified.input.declaration
    markDone.certified.input.function 2 markDone.certified.layouts :=
  markDone.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean clearSent

/-- `refines` of `clearSent` is the claim of the covered route with reset blocks for a body with
scalar fields, in the module of `clearSent` alone, at budget 1, the increment of the slow arm, and
the layouts of `Writer` at `w`. -/
example : CoveredScalarJoinsEntryRefines
    (clearSent.certified.input.headerProgram clearSent.certified.inline_closure)
    (clearSent.certified.input.headerRuntime clearSent.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [clearSent.certified.input.declaration]))
    [clearSent.certified.input.declaration] clearSent.certified.input.declaration
    clearSent.certified.input.function 1 clearSent.certified.layouts :=
  clearSent.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setText

/-- `refines` of `setText` is the claim of the covered route with reset blocks for a body with
scalar field reads before its reset block, in the module of `setText` alone, at budget 1, the
increment of the slow arm, and the layouts of `Reader` at `r`. -/
example : CoveredScalarJoinsEntryRefines
    (setText.certified.input.headerProgram setText.certified.inline_closure)
    (setText.certified.input.headerRuntime setText.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [setText.certified.input.declaration]))
    [setText.certified.input.declaration] setText.certified.input.declaration
    setText.certified.input.function 1 setText.certified.layouts :=
  setText.certified.refines

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point resetjp.4 is not a let, a cases block on a byte or a return
  line: join point resetjp.4 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes restart

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean restart

/-- There are no once cells, so every assignment satisfies the type check. -/
example (value : Name → SourceValue) : HeaderRouteTablesModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    restart.certified.program [restart.certified.input] restart.certified.module_statics [] value
    (List.map Closing.Input.declaration [restart.certified.input]) restart.certified.function
    restart.certified.declaration restart.certified.code (asked := []) :=
  restart.certified.refines value (by simp)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setTarget

/-- `refines` of `setTarget` is the claim of the covered route with reset blocks for a body with
scalar field reads before its reset block, in the module of `setTarget` alone, at budget 1, the
increment of the slow arm, and the layouts of `Request` at `r`. -/
example : CoveredScalarJoinsEntryRefines
    (setTarget.certified.input.headerProgram setTarget.certified.inline_closure)
    (setTarget.certified.input.headerRuntime setTarget.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [setTarget.certified.input.declaration]))
    [setTarget.certified.input.declaration] setTarget.certified.input.declaration
    setTarget.certified.input.function 1 setTarget.certified.layouts :=
  setTarget.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setRest

/-- `refines` of `setRest` is the claim of the covered route with reset blocks for a body with
scalar field reads before its reset block, in the module of `setRest` alone, at budget 2, the
increments of the slow arm, and the layouts of `Parser` at `p`. -/
example : CoveredScalarJoinsEntryRefines
    (setRest.certified.input.headerProgram setRest.certified.inline_closure)
    (setRest.certified.input.headerRuntime setRest.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [setRest.certified.input.declaration]))
    [setRest.certified.input.declaration] setRest.certified.input.declaration
    setRest.certified.input.function 2 setRest.certified.layouts :=
  setRest.certified.refines

/-- The state of a message writer: `writingFixed` has a field, so a state is an object. -/
inductive WriterState where
  /-- Nothing written. -/
  | pending
  /-- Waiting for the headers. -/
  | waitingHeaders
  /-- Waiting for a flush. -/
  | waitingForFlush
  /-- Writing a body of `n` bytes. -/
  | writingFixed (n : Nat)
  /-- Writing a chunked body. -/
  | writingChunked
  /-- Writing the closing frame of a chunked body. -/
  | writingClosingFrame
  /-- The message is written. -/
  | complete
  /-- The writer is closed. -/
  | closed

/-- A message writer: six object fields, its state among them, and three flags. -/
structure MessageWriter where
  /-- The data from the user. -/
  userData : Array Nat
  /-- The data to send. -/
  outputData : List String
  /-- The state. -/
  state : WriterState
  /-- The size of the body, if known. -/
  knownSize : Option Nat
  /-- The head of the message. -/
  messageHead : List String
  /-- Whether the message is sent. -/
  sentMessage : Bool
  /-- Whether the user closed the body. -/
  userClosedBody : Bool
  /-- Whether the body is left out. -/
  omitBody : Bool
  /-- The number of bytes from the user. -/
  userDataBytes : Nat

/-- The layouts of `MessageWriter`: six object fields and three scalar bytes. -/
def messageWriterLayouts : List ConstructorLayout := [⟨0, 6, 0, 3⟩]

/-- The writer `w`, closed. -/
def MessageWriter.close (w : MessageWriter) : MessageWriter := { w with state := .closed }

example : scalarVerdictWith true (recording_of% MessageWriter.close) [some messageWriterLayouts] 5 =
    true := by
  decide +kernel

example : scalarVerdictWith true (recording_of% MessageWriter.close) [some messageWriterLayouts] 4 =
    false := by
  decide +kernel

example : scalarVerdict (recording_of% MessageWriter.close) [some messageWriterLayouts] 5 =
    true := by
  decide +kernel

example : scalarVerdict (recording_of% MessageWriter.close) [some messageWriterLayouts] 4 =
    false := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean MessageWriter.close

/-- `refines` of `MessageWriter.close` is the claim of the covered route with reset blocks for a
body whose reset block binds a constructor without fields, in the module of `MessageWriter.close`
alone, at budget 5 and the layouts of `MessageWriter` at `w`. -/
example : CoveredScalarJoinsEntryRefines
    (MessageWriter.close.certified.input.headerProgram MessageWriter.close.certified.inline_closure)
    (MessageWriter.close.certified.input.headerRuntime MessageWriter.close.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [MessageWriter.close.certified.input.declaration]))
    [MessageWriter.close.certified.input.declaration] MessageWriter.close.certified.input.declaration
    MessageWriter.close.certified.input.function 5 MessageWriter.close.certified.layouts :=
  MessageWriter.close.certified.refines

/-- `some x`, behind a call boundary. -/
@[noinline] def wrapSome (x : Nat) : Option Nat := some x

/-- A marked value: an optional number and a flag. -/
structure Marked where
  /-- The number, if any. -/
  value : Option Nat
  /-- The flag. -/
  marked : Bool

/-- `m` with the value `wrapSome a`. -/
def Marked.setValue (m : Marked) (a : Nat) : Marked := { m with value := wrapSome a }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Marked.setValue

/-- `refines` of `Marked.setValue` is the claim of the covered route with the scalar join check
in the module of `Marked.setValue` and `wrapSome`, at budget 0 and the layouts of `Marked` at `m`. -/
example : CoveredScalarJoinsEntryRefines
    (Marked.setValue.certified.input.headerProgram Marked.setValue.certified.inline_closure)
    (Marked.setValue.certified.input.headerRuntime Marked.setValue.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [Marked.setValue.certified.input,
          Marked.setValue.certified.callee.CertiLeanTest.Heap.CoveredResetScalar.wrapSome.input])))
    (List.map Closing.Input.declaration
      [Marked.setValue.certified.input,
        Marked.setValue.certified.callee.CertiLeanTest.Heap.CoveredResetScalar.wrapSome.input])
    Marked.setValue.certified.input.declaration Marked.setValue.certified.input.function 0
    Marked.setValue.certified.layouts :=
  Marked.setValue.certified.refines

end CertiLeanTest.Heap.CoveredResetScalar
