/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.RecordingOf
public import CertiLean.Base.Kernel

/-!
# A self tail call that moves one parameter into another: `shiftLoop`

`shiftLoop b x y` calls itself once on `false`, `y` and `y` when `b` is `true`, and returns `x`
when `b` is `false`.

`recording` is `recording_of% shiftLoop`, what the compiler and the emitter's preparation
compute for `emitCForDecls` on `shiftLoop`. It is not a constant `shiftLoop.certified.record`:
certify checks a constant so named as a certificate of `shiftLoop`, and rejects `shiftLoop` in
phase V when it generates no certificate of it. `check_bridge recording`
at the end of the file runs the real compiler, preparation and emitter in this module's
environment and fails the build unless they compute the recorded declarations, environment
answers, closure-arity limit and C text.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ShiftLoop

open Lean

/-- The definition whose generated C has a self tail call with two assignments: on `true` it
calls itself on `false`, `y` and `y`, on `false` it returns `x`. -/
def shiftLoop (b : Bool) (x y : UInt8) : UInt8 :=
  match b with
  | true => shiftLoop false y y
  | false => x
termination_by b.toNat
decreasing_by decide

/--
The run of `emitCForDecls Source #[shiftLoop]` as a `Recording`, built by
`recording_of% shiftLoop`.
-/
def recording : Recording := recording_of% shiftLoop

check_bridge recording

end CertiLean.EndToEnd.ShiftLoop
