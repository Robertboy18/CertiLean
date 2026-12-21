/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Release

/-!
# The exclusive saturating closure application

`exclusiveApplyClosure call` is an `applyClosure` primitive of the concrete heap model for the
case of a closure application that `lean_apply_n` of the Lean 4.37 runtime
(`src/runtime/apply.cpp`) runs by calling the closure's function directly on its fixed arguments
and the applied ones: the closure is a heap object with the single-threaded count one (exclusive),
its payload `.closure function arity fixedArgs` is saturated by the applied arguments
(`arity = fixedArgs.length + arguments.length`), and the arity is at most 16
(`LEAN_CLOSURE_MAX_ARGS`, `lean.h:48`; above it the runtime passes an argument array). The
application calls `function` on `fixedArgs ++ arguments` with the call relation `call` in the
state as it is, passing the ownership of the fixed arguments to the callee, and then erases the
closure object (`State.eraseObject`). This order follows Lean 4.35's `lean_apply_n`, which frees
the closure block with `lean_free_object` after the callee returns. Lean 4.37's `lean_apply_n`
instead reads the function and the fixed arguments, frees the closure block and then makes the
call, so its callee runs in the state without the closure object. A shared closure, an
application that does not saturate the closure or saturates it with arguments to spare, and an
arity above 16 have no transition.

The call relation is a parameter, so a closed model stratifies the knot: the closure application
of one level calls the closed call relation of the level below.

`exclusiveApplyClosure` is the primitive; `saturatingApplyClosure`
(`Runtime/ClosureApplication/Shared.lean`) joins it with the shared case. No `Primitives` of the
library installs it.
-/

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/--
The exclusive saturating application of `closure` to `arguments` with the call relation `call`:
`closure` is the address of an object with the single-threaded count one whose payload is the
closure `.closure function (fixedArgs.length + arguments.length) fixedArgs`, `arguments` is
nonempty and the arity is at most 16; the call of `function` on `fixedArgs ++ arguments` goes
from `state` to `returnState` with result `result`, and `state'` is `returnState` with the
closure object erased.
-/
def exclusiveApplyClosure (call : Name → List Value → State → State → Value → Prop)
    (closure : Value) (arguments : List Value) (state state' : State) (result : Value) : Prop :=
  ∃ address object function fixedArgs returnState,
    closure = .heap address ∧
      state.heap address = some object ∧
      object.header.references = .singleThreaded 1 ∧
      object.payload = .closure function (fixedArgs.length + arguments.length) fixedArgs ∧
      0 < arguments.length ∧
      fixedArgs.length + arguments.length ≤ 16 ∧
      call function (fixedArgs ++ arguments) state returnState result ∧
      state' = returnState.eraseObject address

end CertiLean.Runtime
