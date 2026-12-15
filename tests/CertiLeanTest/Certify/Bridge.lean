/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.Tactic.Kernel

/-!
# Tests for `certilean_record`, `recording_of%` and `check_bridge`

`certilean_record identity` records what Lean's compiler and the emitter's
preparation compute for `identity`; the kernel reduces the recording to the
transcribed internalized declaration; `check_bridge` accepts the recording and
rejects each mutated copy with the disagreement it finds. `recording_of% twice` is the recording
`twice.certified.record`, and `recording_of% triple` adds no constant `triple.certified.record`.
-/

namespace CertiLean.Tactic.BridgeTests

open Lean
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- The identity on `UInt32`. -/
def identity (x : UInt32) : UInt32 := x

certilean_record identity

/-- The recording holds the emitter's internalized copy of `identity`. -/
example :
    identity.certified.record.internalized.declarations = #[{
      name := ``identity
      levelParams := []
      type := .const ``UInt32 []
      params := #[{
        fvarId := ⟨.num `_uniq 1⟩
        binderName := .num `x 1
        type := .const ``UInt32 []
        borrow := false }]
      value := .code (.return ⟨.num `_uniq 1⟩)
      inlineAttr? := none }] := by
  kernel_rfl

check_bridge identity.certified.record

/-- A recording with a different closure-arity limit. -/
def wrongArity : Recording := { identity.certified.record with closureMaxArgs := 17 }

/-- error: check_bridge CertiLean.Tactic.BridgeTests.wrongArity: the closure-arity limit differs: recorded 17, runtime 16 -/
#guard_msgs in
check_bridge wrongArity

/-- A recording without the local declaration. -/
def noDeclarations : Recording := { identity.certified.record with localDeclarations := #[] }

/-- error: check_bridge CertiLean.Tactic.BridgeTests.noDeclarations: the prepared local declarations differ -/
#guard_msgs in
check_bridge noDeclarations

/-- A recording whose environment claims a module-system file. -/
def wrongEnvironment : Recording :=
  { identity.certified.record with
    environment := { identity.certified.record.environment with isModule := true } }

/-- error: check_bridge CertiLean.Tactic.BridgeTests.wrongEnvironment: the environment answers differ at [isModule] -/
#guard_msgs in
check_bridge wrongEnvironment

/-- A recording for another module name, which changes the C file header. -/
def wrongModule : Recording :=
  { identity.certified.record with moduleName := `Other }

/-- error: check_bridge CertiLean.Tactic.BridgeTests.wrongModule: the recording is for module Other, not this module -/
#guard_msgs in
check_bridge wrongModule

/-- A constant that is not a recording is rejected. -/
def notRecording : Nat := 0

/-- error: check_bridge: CertiLean.Tactic.BridgeTests.notRecording is not a `Recording` -/
#guard_msgs in
check_bridge notRecording

/-- A helper used by `twice`, so the recording also covers it. -/
@[noinline] def double (n : UInt64) : UInt64 := n + n

/-- A function calling a local helper. -/
def twice (n : UInt64) : UInt64 := double (double n)

certilean_record twice

/-- The recording is closed under the local declarations `twice` uses. -/
example : twice.certified.record.declarationNames = #[``twice, ``double] := by
  kernel_rfl

check_bridge twice.certified.record

/-- `recording_of% twice` is the recording that `certilean_record twice` adds. -/
example : recording_of% twice = twice.certified.record := by
  kernel_rfl

/-- A function recorded only by `recording_of%`. -/
def triple (x : UInt32) : UInt32 := x + x + x

/-- The recording of `triple`, a definition of this module. -/
def tripleRecording : Recording := recording_of% triple

check_bridge tripleRecording

/-- `recording_of% triple` adds no constant named like a certificate of `triple`. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains `CertiLean.Tactic.BridgeTests.triple.certified.record then
      throwError "recording_of% added triple.certified.record"
  trivial

/-- info: some "line 2:\n  recorded: b\n  emitted:  x" -/
#guard_msgs in
#eval CertiLean.Tactic.Certify.lineDifference "a\nb\nc" "a\nx\nc"

/-- info: some "line 3:\n  recorded: (end of text)\n  emitted:  c" -/
#guard_msgs in
#eval CertiLean.Tactic.Certify.lineDifference "a\nb" "a\nb\nc"

/-- info: none -/
#guard_msgs in
#eval CertiLean.Tactic.Certify.lineDifference "a\nb" "a\nb"

end CertiLean.Tactic.BridgeTests
