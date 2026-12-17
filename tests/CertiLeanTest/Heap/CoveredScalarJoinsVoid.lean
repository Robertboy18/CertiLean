/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The scalar covered route with reset blocks at a void parameter

An action of `EIO` takes the world token, a parameter of the void type `lcVoid`, which the emitter
leaves out of the parameters of its C function. `markDoneIO`, `clearSentIO` and `setTextIO` below
update one field of a structure with a scalar field (a `Bool` or a `UInt64`): their bodies reuse
the cell of the parameter in a reset block with a join point.

certify takes the three by the scalar covered route with reset blocks (`CoveredJoinsRoute`) at the
arguments of the parameters that are not void: `f.certified.refines` is
`CoveredScalarJoinsPresentEntryRefines`, from
`Closing.Input.coveredScalarJoinsPresentEntryRefinesWithAt` at `boxes = false`, whose theorem has
no premise that the parameters are not void. That theorem holds for every program; the three
declarations are examples of it.

`setValueIO` below also calls `wrapSome`, a member of its module kept out of line: certify takes it
by the same route at the members of its module, and `setValueIO.certified.refines` is the same claim,
from `Closing.Input.coveredScalarJoinsMembersPresentRefinesWithAt`, whose premises
(`Closing.Input.MembersReadyAt`) have no premise that the parameters are not void either;
`setValueIO` is one example of it.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.CoveredScalarJoinsVoid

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

/-- The reader `r`, done, as an action. -/
def markDoneIO (r : Reader) : EIO Nat Reader := pure { r with done := true }

/-- The writer `w` with no bytes sent, as an action. -/
def clearSentIO (w : Writer) : EIO Nat Writer := pure { w with sent := 0 }

/-- The text of the reader `r` with `s`, as an action. -/
def setTextIO (r : Reader) (s : String) : EIO Nat Reader := pure { r with text := s }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean markDoneIO

/-- `refines` of `markDoneIO` is the claim of the scalar covered route with reset blocks in the
module of `markDoneIO` alone, at the arguments of the parameters that are not void, at budget 2. -/
example : CoveredScalarJoinsPresentEntryRefines
    (markDoneIO.certified.input.headerProgram markDoneIO.certified.inline_closure)
    (markDoneIO.certified.input.headerRuntime markDoneIO.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [markDoneIO.certified.input.declaration]))
    [markDoneIO.certified.input.declaration] markDoneIO.certified.input.declaration
    markDoneIO.certified.input.function 2 markDoneIO.certified.layouts :=
  markDoneIO.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean clearSentIO

/-- `refines` of `clearSentIO` is the claim of the scalar covered route with reset blocks in the
module of `clearSentIO` alone, at the arguments of the parameters that are not void, at budget 1. -/
example : CoveredScalarJoinsPresentEntryRefines
    (clearSentIO.certified.input.headerProgram clearSentIO.certified.inline_closure)
    (clearSentIO.certified.input.headerRuntime clearSentIO.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [clearSentIO.certified.input.declaration]))
    [clearSentIO.certified.input.declaration] clearSentIO.certified.input.declaration
    clearSentIO.certified.input.function 1 clearSentIO.certified.layouts :=
  clearSentIO.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setTextIO

/-- `refines` of `setTextIO` is the claim of the scalar covered route with reset blocks in the
module of `setTextIO` alone, at the arguments of the parameters that are not void, at budget 1. -/
example : CoveredScalarJoinsPresentEntryRefines
    (setTextIO.certified.input.headerProgram setTextIO.certified.inline_closure)
    (setTextIO.certified.input.headerRuntime setTextIO.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [setTextIO.certified.input.declaration]))
    [setTextIO.certified.input.declaration] setTextIO.certified.input.declaration
    setTextIO.certified.input.function 1 setTextIO.certified.layouts :=
  setTextIO.certified.refines

/-- `some x`, behind a call boundary. -/
@[noinline] def wrapSome (x : Nat) : Option Nat := some x

/-- A marked value: an optional number and a flag. -/
structure Marked where
  /-- The number, if any. -/
  value : Option Nat
  /-- The flag. -/
  marked : Bool

/-- `m` with the value `wrapSome a`, as an action. -/
def setValueIO (m : Marked) (a : Nat) : EIO Nat Marked := pure { m with value := wrapSome a }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setValueIO

/-- `refines` of `setValueIO` is the claim of the scalar covered route with reset blocks in the
module of `setValueIO` and `wrapSome`, at the arguments of the parameters that are not void, at
budget 0. -/
example : CoveredScalarJoinsPresentEntryRefines
    (setValueIO.certified.input.headerProgram setValueIO.certified.inline_closure)
    (setValueIO.certified.input.headerRuntime setValueIO.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [setValueIO.certified.input,
          setValueIO.certified.callee.CertiLeanTest.Heap.CoveredScalarJoinsVoid.wrapSome.input])))
    (List.map Closing.Input.declaration
      [setValueIO.certified.input,
        setValueIO.certified.callee.CertiLeanTest.Heap.CoveredScalarJoinsVoid.wrapSome.input])
    setValueIO.certified.input.declaration setValueIO.certified.input.function 0
    setValueIO.certified.layouts :=
  setValueIO.certified.refines

end CertiLeanTest.Heap.CoveredScalarJoinsVoid
