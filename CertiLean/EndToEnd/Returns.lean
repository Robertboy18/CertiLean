/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Laws
public import CertiLean.Runtime.Object

/-! # Scalar return claims

`scalarValue` maps a source scalar to its Clight value: `uint8` and `uint16` are zero-extended to
an `int`, `uint32` is an `int`, `uint64` and `usize` are a `long`, and the two float kinds are a
`float` and a `single`. `Returns program function arguments result` states that the call of the
internal function `function` on the Clight values of `arguments` steps to a return of the Clight
value of `result` to `continuation.callContinuation`, for every runtime interface, initial memory
and continuation. It constrains neither the traces nor the final memory.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318 Concrete Laws

/-- The Clight value of a scalar: integers below 32 bits zero-extended to an `int`. -/
def scalarValue : CertiLean.Runtime.Scalar → Value
  | .uint8 value => .int value.toUInt32
  | .uint16 value => .int value.toUInt32
  | .uint32 value => .int value
  | .uint64 value => .long value
  | .usize value => .long value
  | .floatBits bits => .float bits
  | .float32Bits bits => .single bits

/--
The call of the Clight function `function` of `program` on the Clight values
of `arguments` returns the Clight value of `result`, from every memory and
continuation of every runtime interface. The returning state carries
`continuation.callContinuation`, the start continuation without its sequence,
loop and switch frames.
-/
def Returns (program : CheckedProgram) (function : Clight.Function)
    (arguments : List CertiLean.Runtime.Scalar) (result : CertiLean.Runtime.Scalar) :
    Prop :=
  ∀ (runtime : Concrete.Runtime.Interface) (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)),
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) (arguments.map scalarValue) continuation
          initialMemory)
        traces (.returning (scalarValue result) continuation.callContinuation finalMemory)

end CertiLean.EndToEnd
