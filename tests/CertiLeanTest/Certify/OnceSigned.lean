/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Base.Kernel
import CertiLean.Tactic.Axioms

/-!
# Nested once cells of the signed integer types

`Int8.minValue` is `-128`: `Int8.neg` (`lean_int8_neg`) of the literal `128`. Lean's compiler
extracts two closed terms, both of the IR type `UInt8` that represents `Int8`: `int8Min._closed_0`,
the literal, and `int8Min._closed_1`, its negation, whose initializer reads `_closed_0` through
`lean_uint8_once`; the body of `int8Min` reads `_closed_1` the same way. The same holds of
`Int16.minValue` and `Int32.minValue` at `UInt16` and `UInt32`.

The mono code of `_closed_1` still applies `Int8.neg` to the cell of `_closed_0`, which it types
`UInt8`, so the Lean meaning of `_closed_1` substitutes the Lean meaning of `_closed_0` itself, of
type `Int8`, not its field `Int8.toUInt8` (`Once.readerMeaning?`), and certify states the claim
`f.certified.refines_initial_nested` (`Once.addNestedInitialClaim`) of `int8Min`, `int16Min` and
`int32Min`: the cold claim from the initial memory of the program at the runtime of depth 2, with no
premise left.

The magnitude of `Int64.minValue`, `2 ^ 63`, is in the `lean_uint64_to_nat` interval. The
`int64Min` test expects `refines_cold` and `refines_initial`, both with a premise on its
initializers, and no claim without one.

Proof scope: three examples; the claim is stated by certify for every function whose body starts
with one scalar once read whose chain of initializers ends at one that the call route takes.
-/

namespace OnceSigned

/-- The smallest `Int8`, the negation of the literal `128`. -/
def int8Min : Int8 := Int8.minValue

/-- The smallest `Int16`, the negation of the literal `32768`. -/
def int16Min : Int16 := Int16.minValue

/-- The smallest `Int32`, the negation of the literal `2 ^ 31`. -/
def int32Min : Int32 := Int32.minValue

/-- The smallest `Int64`, the negation of the literal `2 ^ 63`. -/
def int64Min : Int64 := Int64.minValue

end OnceSigned

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceSigned.int8Min

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceSigned.int16Min

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceSigned.int32Min

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceSigned.int64Min

/-- The generated certificate has a genuine source result. Starting cold,
the executable model can return the bit pattern of the Lean constant. -/
example : CertiLean.EndToEnd.OnceTotal.First OnceSigned.int16Min.certified.program 2
    OnceSigned.int16Min.certified.function (fun _ : Unit => [])
    (fun b : Int16 => CertiLean.EndToEnd.scalarValue (.uint16 b.toUInt16))
    (fun _ _ h => congrArg UInt16.toInt16 (CertiLean.Source.Claim.uint16Value_injective _ _ h))
    (fun _ => OnceSigned.int16Min) :=
  OnceSigned.int16Min.certified.total_warm.2.1

/-- The initialized domain is inhabited. -/
example := OnceSigned.int16Min.certified.total_warm.2.2.1

/-- Every compatible initialized caller gets the Lean value. -/
example := OnceSigned.int16Min.certified.total_warm.2.2.2

/-- info: 'OnceSigned.int16Min.certified.total_warm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OnceSigned.int16Min.certified.total_warm

open Lean in
/-- The functions of this module whose claim from the initial memory has no premise left. -/
def OnceSigned.nestedClaims : CoreM (List Name) := do
  let env ← getEnv
  return [``OnceSigned.int8Min, ``OnceSigned.int16Min, ``OnceSigned.int32Min,
    ``OnceSigned.int64Min].filter fun f => env.contains (f ++ `certified ++ `refines_initial_nested)

/-- info: [`OnceSigned.int8Min, `OnceSigned.int16Min, `OnceSigned.int32Min] -/
#guard_msgs in
#eval OnceSigned.nestedClaims

/--
info: 'OnceSigned.int8Min.certified.refines_initial_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OnceSigned.int8Min.certified.refines_initial_nested

open Lean in
/-- The claims certify states of `int64Min`: none without a premise (`refines_initial_closed`,
`refines_initial_nested`). -/
def OnceSigned.int64Claims : CoreM (List Name) := do
  let env ← getEnv
  return [`refines, `refines_cold, `refines_initial, `refines_initial_closed,
    `refines_initial_nested].filter fun c => env.contains (``OnceSigned.int64Min ++ `certified ++ c)

/-- info: [`refines, `refines_cold, `refines_initial] -/
#guard_msgs in
#eval OnceSigned.int64Claims
