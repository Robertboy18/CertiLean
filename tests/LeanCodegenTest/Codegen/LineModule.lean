/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the module route of `certify_codegen`

The module route certifies `callByte`, `middleByte`, `chainByte`, `bothBytes`, `pickByte`,
`keepByte` and `keptByte`, whose bodies call other functions of the C file, with the functions
they reach as one module: `refines` is stated as `ModuleCallRefines` over the declarations of the
module, from `Closing.moduleCallRefines`. For the results of an `Option` or a product type
(`callByte`, `middleByte`, `chainByte`, `bothBytes`, `pickByte`), `total` is level (3) over
`Source.Claim.clightMemorySystem` in the runtime interface
`GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` with
`GeneratedRuntime.ExcludesOn base`, with the result read from the final memory
(`Tactic.Codegen.moduleObjectTotalTheorem?`, from the refinement of the module there,
`Tactic.Codegen.moduleRefinesAtGenerated?`); its instance at `excludesOn_empty` is the one in
`EndToEnd.dispatcher`. For `keptByte`, whose call of `keepByte._redArg` the call route does not
take, `total` is stated in `GeneratedRuntime base program EndToEnd.dispatcherIds` for every
`base`. The callee `someByte` (a box and a constructor application) is
certified first, on the line route; `LeanCodegenTest.Codegen.Line` tests that route with its own
`someByte`. `succByte` (a call of the external
`UInt8.add`, a function of `lean.h` with a header row, before a call of `middleByte`) is certified
with `middleByte` and `someByte` as one module, with the header function linked (`links`), and
its `total` is in the same runtime interfaces as the one of `callByte`.
The bodies of the callee route on an object parameter, `callWord`,
`nestSome` and `pickSome`, are in `LeanCodegenTest.Codegen.LineModuleWord`, a module of its own so
that the two build in parallel.
-/

namespace LeanCodegen.Tactic.LineModuleTests

/-- `some` on a byte: a box and a constructor application. -/
@[noinline]
def someByte (x : UInt8) : Option UInt8 := some x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someByte

/-- A call of `someByte`: the module route certifies it with `someByte` as one module. -/
def callByte (x : UInt8) : Option UInt8 := someByte x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen callByte

/-- The module route states `ModuleCallRefines` over the declarations of `callByte` and
`someByte`, from the module's ready callees (`Closing.moduleCallRefines`). -/
example :
    LeanCodegen.EndToEnd.ModuleCallRefines callByte.codegen.program
      ([callByte.codegen.input,
          callByte.codegen.callee.LeanCodegen.Tactic.LineModuleTests.someByte.input].map
        LeanCodegen.EndToEnd.Closing.Input.declaration)
      callByte.codegen.function callByte.codegen.declaration callByte.codegen.code :=
  callByte.codegen.refines

/-- **Level (3) of `callByte` at its Lean definition, with the result read from the final memory,
in every generated runtime whose base `base` has no transition for a payload external
function.** Every execution of the C function of `callByte` from a call on the byte `x` ends, and
every outcome is a pointer to a constructor block with tag `1` whose field is `lean_box(x)`
(`Source.Claim.Encoding.option Source.Claim.Encoding.uint8`), in the final memory
(`Source.Claim.totalCorrect_of_generatedRuntime_image_scalars`). -/
example (base : LeanCodegen.CompCert.V318.Concrete.Runtime.Interface)
    (excludes : LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn base) :
    LeanCodegen.Source.Claim.TotalCorrect
      (LeanCodegen.Source.Claim.clightMemorySystem callByte.codegen.program
        (LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime base callByte.codegen.program
          LeanCodegen.EndToEnd.dispatcherIds) callByte.codegen.function)
      (LeanCodegen.Source.Claim.clightCallInputs callByte.codegen.program
        (LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime base callByte.codegen.program
          LeanCodegen.EndToEnd.dispatcherIds)
        fun x => [LeanCodegen.EndToEnd.scalarValue (.uint8 x)])
      ((LeanCodegen.Source.Claim.MemRep.image LeanCodegen.EndToEnd.dispatcherIds
          (.option LeanCodegen.Source.Claim.Encoding.uint8)).outputs
        callByte.codegen.program
        (LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime base callByte.codegen.program
          LeanCodegen.EndToEnd.dispatcherIds))
      callByte :=
  callByte.codegen.total base excludes

/-- The same in the runtime interface `EndToEnd.dispatcher`, the generated runtime over the empty
interface (`EndToEnd.excludesOn_empty`). -/
example :
    LeanCodegen.Source.Claim.TotalCorrect
      (LeanCodegen.Source.Claim.clightMemorySystem callByte.codegen.program
        (LeanCodegen.EndToEnd.dispatcher callByte.codegen.program) callByte.codegen.function)
      (LeanCodegen.Source.Claim.clightCallInputs callByte.codegen.program
        (LeanCodegen.EndToEnd.dispatcher callByte.codegen.program)
        fun x => [LeanCodegen.EndToEnd.scalarValue (.uint8 x)])
      ((LeanCodegen.Source.Claim.MemRep.image LeanCodegen.EndToEnd.dispatcherIds
          (.option LeanCodegen.Source.Claim.Encoding.uint8)).outputs
        callByte.codegen.program (LeanCodegen.EndToEnd.dispatcher callByte.codegen.program))
      callByte :=
  callByte.codegen.total _ LeanCodegen.EndToEnd.excludesOn_empty

/-- `someByte` behind a function that is not inlined. -/
@[noinline]
def middleByte (x : UInt8) : Option UInt8 := someByte x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen middleByte

/-- A chain of calls: the module of `chainByte` has `middleByte` and `someByte`. -/
def chainByte (x : UInt8) : Option UInt8 := middleByte x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen chainByte

/-- Two calls of `someByte` under a constructor application. -/
def bothBytes (x y : UInt8) : Option UInt8 × Option UInt8 := (someByte x, someByte y)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen bothBytes

/-- **Level (3) of `bothBytes`, a pair of options read from the final memory, in the dispatcher
runtime**, the instance of its statement in every generated runtime at the empty interface
(`EndToEnd.excludesOn_empty`). -/
example :=
  (bothBytes.codegen.total _ LeanCodegen.EndToEnd.excludesOn_empty :
    LeanCodegen.Source.Claim.TotalCorrect
      (LeanCodegen.Source.Claim.clightMemorySystem bothBytes.codegen.program
        (LeanCodegen.EndToEnd.dispatcher bothBytes.codegen.program) bothBytes.codegen.function)
      _
      ((LeanCodegen.Source.Claim.MemRep.image LeanCodegen.EndToEnd.dispatcherIds
          (.prod (.option .uint8) (.option .uint8))).outputs
        bothBytes.codegen.program (LeanCodegen.EndToEnd.dispatcher bothBytes.codegen.program))
      fun (p : UInt8 × UInt8) => bothBytes p.1 p.2)

/-- A call in each alternative of a `cases`. -/
def pickByte (b : Bool) (x : UInt8) : Option UInt8 := if b then someByte x else middleByte x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen pickByte

/-- The byte `x`, with a proof argument that the compiler erases: its C function is that of
`keepByte._redArg`, which has no Lean declaration and so no scalar signature. -/
@[noinline]
def keepByte (x : UInt8) (_ : x = x) : UInt8 := x

/-- A call of `keepByte`: the call route does not take it, since `keepByte._redArg` has no scalar
signature, and the module route states `keptByte.codegen.total` in the runtime interface
`GeneratedRuntime base keptByte.codegen.program EndToEnd.dispatcherIds` for every `base`
(`moduleTotalTheorem?`), and from it `keptByte.codegen.returnsAtCalls` (`EndToEnd.ReturnsAtCalls`
at every runtime that meets the helper contracts, `GeneratedRuntime.IncludesOn (fun _ => True)`).
-/
def keptByte (x : UInt8) : UInt8 := keepByte x rfl

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen keptByte

/-- **Level (3) of `keptByte` at its Lean definition, in every generated runtime.** -/
example (base : LeanCodegen.CompCert.V318.Concrete.Runtime.Interface) :=
  (keptByte.codegen.total base :
    LeanCodegen.Source.Claim.TotalCorrect
      (LeanCodegen.Source.Claim.clightSystem keptByte.codegen.program
        (LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime base keptByte.codegen.program
          LeanCodegen.EndToEnd.dispatcherIds) keptByte.codegen.function)
      _ _ keptByte)

/-- The same in the dispatcher runtime, the generated runtime over the empty interface. -/
example :=
  (keptByte.codegen.total _ :
    LeanCodegen.Source.Claim.TotalCorrect
      (LeanCodegen.Source.Claim.clightSystem keptByte.codegen.program
        (LeanCodegen.EndToEnd.dispatcher keptByte.codegen.program) keptByte.codegen.function)
      _ _ keptByte)

/-- A call of `middleByte` after the external `UInt8.add`, whose function of `lean.h` has a
header row: the module route certifies it with `middleByte` and `someByte` as one module, with a
`total` in `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` with
`GeneratedRuntime.ExcludesOn base`. -/
def succByte (x : UInt8) : Option UInt8 := middleByte (x + 1)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen succByte

/-- The module route links the function of `lean_uint8_add` to `UInt8.add`. -/
example : succByte.codegen.links.map Prod.fst = [``UInt8.add] := rfl

-- The total of `succByte` does not depend on the heartbeats the command has left: its second
-- module-route statement (with `lean_uint8_add`, after the call route) does not fit in the default
-- `maxHeartbeats` on the count of the whole command. On its own count (`tryFresh`) it fits: the
-- total is the one in `GeneratedRuntime base program EndToEnd.dispatcherIds`, as `lake exe certify`,
-- without a heartbeat limit, states it, not the one over `EndToEnd.dispatcher` only.
run_meta do
  let type := (← Lean.getConstInfo ``succByte.codegen.total).type
  unless (type.find? (·.isConstOf ``CompCert.V318.Concrete.Runtime.GeneratedRuntime)).isSome do
    throwError "succByte.codegen.total is not stated in GeneratedRuntime"

end LeanCodegen.Tactic.LineModuleTests
