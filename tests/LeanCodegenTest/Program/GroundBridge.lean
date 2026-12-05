/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Ground

/-!
# The bridge check of the ground route

`certify_ground` runs the bridge check of `certify` (`Tactic.Codegen.bridgedRecording`, phase B)
on its recording before it adds anything. Through the command, the recording is the one
`recordingFor` computes in the current module, which the check rejects only when the transparent
emitter's C text differs from that of Lean 4.35's `EmitC`; no input is known to make them differ.
So this file checks the rejection on a tampered recording, through `certifyGroundRecorded`, the
function behind the command.

`tampered` is the recording of `pair := (1, 2)` in which the closed terms that Lean's compiler
stored for `pair` (`environment.simpleGroundExpr?`, the entries of `pair` and `pair._closed_0`)
have each tagged field of a constructor increased by one. Only the entry of `pair._closed_0`
changes, so the bridge reports that one. The reader reads `(2, 3)` from the C of `tampered`, so
without the check the route would state that the global of `pair` represents `(2, 3)`. The check
rejects `tampered` with the bridge's reason, and the route adds nothing.

Without the bridge check (`certifyGround` on `tampered` directly), the route rejects `tampered`
too, for another reason: `Nat × Nat` has a `GroundLayout` instance, and the kernel does not check
`GroundLayout.layout pair = V` for the value `V` read, `(2, 3)`, since the layout of `(1, 2)` is
`(1, 2)` (`groundLayoutEquation?`). It adds nothing either.
-/

namespace LeanCodegenTest.Program.GroundBridge

open Lean
open Lean.Compiler.LCNF (SimpleGroundArg SimpleGroundExpr)
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.Codegen

/-- A pair constant, a simple ground declaration. -/
def pair : Nat × Nat := (1, 2)

record_codegen pair

/-- The argument `arg` with a tagged literal `n` replaced by `n + 1`. -/
def bumpArgument : SimpleGroundArg → SimpleGroundArg
  | .tagged n => .tagged (n + 1)
  | arg => arg

/-- The ground value `value` with the tagged literals of its object fields increased by one. -/
def bump : SimpleGroundExpr → SimpleGroundExpr
  | .ctor index objects words scalars => .ctor index (objects.map bumpArgument) words scalars
  | value => value

/-- The recording of `pair` with the closed terms of its environment answers bumped. -/
def tampered : Recording :=
  let recording := pair.codegen.record
  let table := recording.environment.simpleGroundExpr?
  { recording with
    environment := { recording.environment with
      simpleGroundExpr? := { table with
        entries := table.entries.map fun (name, value) => (name, value.map bump) } } }

/-- The reader reads `(2, 3)` from the global of `pair` in the C of `tampered` (by the
interpreter; this states nothing). -/
def tamperedValue : Except String LeanCodegen.EmitC.ToClight.GroundValue :=
  match evaluate Config.lp64InlineClosure tampered with
  | .ok evaluation => do groundValue evaluation ``pair (← groundCName evaluation ``pair)
  | .error _ => .error "the evaluation fails"

/--
info: Except.ok (LeanCodegen.EmitC.ToClight.GroundValue.constructor
  0
  [LeanCodegen.EmitC.ToClight.GroundValue.boxed 2, LeanCodegen.EmitC.ToClight.GroundValue.boxed 3]
  [])
-/
#guard_msgs (whitespace := lax) in
#eval tamperedValue

/--
error: certify_ground: check_bridge LeanCodegenTest.Program.GroundBridge.tampered: the environment
answers differ at [simpleGroundExpr? LeanCodegenTest.Program.GroundBridge.pair._closed_0]
-/
#guard_msgs (whitespace := lax) in
run_elab discard <| certifyGroundRecorded ``tampered #[``pair]

/--
error: certify_ground: the value LeanCodegen.EmitC.ToClight.GroundValue.constructor
  0
  [LeanCodegen.EmitC.ToClight.GroundValue.boxed 2, LeanCodegen.EmitC.ToClight.GroundValue.boxed 3]
  [] that the reader reads from the C of the recording for LeanCodegenTest.Program.GroundBridge.pair
is not GroundLayout.layout LeanCodegenTest.Program.GroundBridge.pair, the layout of the value of
the definition: the kernel does not check their equation by rfl
-/
#guard_msgs (whitespace := lax) in
run_elab discard <| certifyGround ``tampered (← evalRecording ``tampered) #[``pair]

/-- The rejected routes added neither the claims nor the shared declarations. -/
example : True := by
  run_tac do
    for name in [``pair ++ `codegen ++ `ground, ``pair ++ `codegen ++ `groundRead,
        ``pair ++ `codegen ++ `groundLayout,
        `LeanCodegenTest.Program.GroundBridge.groundEvaluation] do
      if (← getEnv).contains name then
        throwError "the rejected ground route added {name}"
  trivial

end LeanCodegenTest.Program.GroundBridge
