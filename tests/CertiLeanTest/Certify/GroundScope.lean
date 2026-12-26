/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Phase K lowers only the declarations a function uses

`certilean f` records `f` closed under the local declarations it uses
(`recordingFor #[f]`, the closure `emitCForDecls` computes), and phase K lowers the C file of
that recording. A static of the module that `f` does not reach is not in that file. The
module below has the string static of `greeting`: the scalar function `tagOf`, which uses no
declaration of the module, is certified. The scalar function `pickTag` calls `pick`, which names
`greeting`. Phase K lowers the string static and its pointer global
(`ToClight.objectInitializer?`). The body validator leaves a hole at `pick`, and
`lean_string_utf8_byte_size` has no header row. The counted route takes the member and
the string operation together.
-/

namespace CertiLean.Tactic.GroundScopeTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry)

/-- A string constant: a static `lean_string_object` and a pointer global to it in the C file. -/
def greeting : String := "hello"

/-- A `cases` block on the byte of a `Bool` whose arms return literals. -/
def tagOf (b : Bool) : UInt8 := if b then 7 else 9

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tagOf

/-- A function whose result in one arm is `greeting`. -/
@[noinline] def pick (b : Bool) : String := if b then greeting else "no"

/-- A scalar function that calls `pick`: its recording holds `pick` and `greeting`. -/
def pickTag (b : Bool) : UInt8 := if (pick b).isEmpty then 1 else 0

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLean.Tactic.GroundScopeTests.pickTag (witness hole, without node checks): let _x.7 :=
CertiLean.Tactic.GroundScopeTests.pick b.6; the search has no case for this node, and the search
with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
  calls: the body of CertiLean.Tactic.GroundScopeTests.pickTag has a call of
lean_string_utf8_byte_size, which the C file declares as an external function: its calls in
`clightModel program runtime` step through the external calls of the runtime interface, so that its
result is not determined for every runtime interface; lean_string_utf8_byte_size has no header row; the contract module route fails: array: a `let` of a body of the module that the body drops calls an operation of the `Array` table whose result can be a heap address (`immediateBigLets`)
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickTag

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickTag
example := fun gives value typed => (pickTag.certified.refines gives value typed :
  EndToEnd.HeaderRouteTablesModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := true }
    _ _ _ _ _ _ _ _ _ (.tables gives) (asked := Contract.registry))

end CertiLean.Tactic.GroundScopeTests
