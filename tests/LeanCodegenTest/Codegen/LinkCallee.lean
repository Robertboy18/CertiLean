/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# The callee module of the linking tests

`tagByte` is certified at home on the line route: `tagByte.codegen.refines` states `CallRefines` of
its declaration in the C file of this module, and `tagByte.codegen.total` is level (3) in
`GeneratedRuntime base` for every `base` with `GeneratedRuntime.ExcludesOn base`, with the result
read from the final memory (`Tactic.Codegen.calleeGeneratedTotal?`).
`LeanCodegenTest.Codegen.LinkCaller` calls it from another module and turns this certificate into
the contract of its calls (`Closing.Input.CalleeEntryReady.callsRefine_importModule`).
-/

namespace LeanCodegenTest.Codegen.LinkCallee

/-- A byte tagged twice: two boxes and two constructor applications, kept as a function of its
own in the C file. -/
@[noinline]
def tagByte (x : UInt8) : Option (UInt8 × UInt8) := some (x, x)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen tagByte

end LeanCodegenTest.Codegen.LinkCallee
