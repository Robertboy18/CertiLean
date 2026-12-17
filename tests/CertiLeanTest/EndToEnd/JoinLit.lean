/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.JoinLit.Certified
import CertiLean.Tactic.Axioms

/-!
# Tests for the returned byte of `joinLit`

`joinLit b x` binds `y` to `3` or `x` by a `match` on `b` and returns `1` if `y == 0` and `y`
otherwise. Its generated C function declares a join point for the `if` and calls the header's
`lean_uint8_dec_eq`. `returns`, from `certilean joinLit`, at the fixed runtime
`dispatcher checked` reads off the returned byte. The examples instantiate it at concrete bytes
and check its axioms.
-/

namespace CertiLeanTest.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.EndToEnd.JoinLit

/-- On `true` the function returns `3`, whatever `x` is. -/
example (x : UInt8) (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 1, .int x.toUInt32] continuation
          initialMemory)
        traces (.returning (.int 3) continuation.callContinuation finalMemory) :=
  returns true x (dispatcher checked) initialMemory continuation

/-- On `false` and `0` the function returns `1`. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 0, .int 0] continuation initialMemory)
        traces (.returning (.int 1) continuation.callContinuation finalMemory) :=
  returns false 0 (dispatcher checked) initialMemory continuation

/-- On `false` and `200` the function returns `200`. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 0, .int 200] continuation
          initialMemory)
        traces (.returning (.int 200) continuation.callContinuation finalMemory) :=
  returns false 200 (dispatcher checked) initialMemory continuation

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms returns

end CertiLeanTest.EndToEnd.JoinLit
