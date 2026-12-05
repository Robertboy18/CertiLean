/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Codegen.Certify

/-!
# Results of 64 bits for `certify --bridge`

`audit/bridge/certify/tests/run.sh` (check `wide`) runs `certify --bridge` on `mix`, a `UInt64`
result, and on `grow`, a `USize` result: their C functions return `uint64_t` and `size_t`, a
`long` Clight type, and the run of the entry states the low 32 bits of the 64-bit result as the
exit word (`Word64.toInt .i32 .signed`, the entry's cast to `int`), not its high 32 bits. `pick`,
a `Nat` result, has the total with the outputs `MemRep.nat.holds Memory.empty` (the tagged word
`lean_box(n)` = `2 * n + 1` of a `Nat` below `2 ^ 63`) and a C function that returns the pointer
`lean_object *`: the run states the low 32 bits of that tagged word (`entry_runs_of_value_total`,
the scalar `.uint64 (taggedWord n)` of the relation). `one`,
a `Float` result, stays refused: certify states no total for it, and the cast of a `double` to
`int` is partial, so the entry would have no word at every value (`wordOf`, tested in
tests/LeanCodegenTest/CompCert/Bridge.lean).
-/

namespace BridgeWide

/-- A `UInt64` result: `3 * x + 1`, with the high 32 bits in use. -/
def mix (x : UInt64) : UInt64 := 3 * x + 1

certify_codegen mix

/-- A `USize` result: `x` widened. -/
def grow (x : UInt32) : USize := x.toUSize

certify_codegen grow

/-- A `Nat` result, the tagged word `lean_box(n)`: `40` or `2`. -/
def pick (x : Bool) : Nat := if x then 40 else 2

certify_codegen pick

/-- A `Float` result, which the bridge refuses. -/
def one (_ : UInt32) : Float := 1.5

certify_codegen one

end BridgeWide
