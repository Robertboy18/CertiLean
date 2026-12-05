/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the calls of header-table functions on the line route of `certify_codegen`

On the line route the call table of the body validator holds the functions of `lean.h` with a
header row of the source model (`Source.rowOf?`) that the body calls and whose
bodies the lowered C file takes from `UIntHeaderClight.definitions` (`lineHeaders`).
`certify_codegen` adds `links`, these functions with their Clight functions, and states
`body_ready` over the declaration's function linked with them
(`Closing.Input.linkedFunctions`); `refines` is
`Closing.Input.LineCalleeReady.callRefines_linked`, whose header calls refine by
`Header.callsRefine_rows`.

`eqSome` and `eq64Some` box the result of a call of `lean_uint32_dec_eq`, resp.
`lean_uint64_dec_eq`, into an `Option Bool`; both are certified. `addSome` calls `Nat.add`, an
modeled extern without a row of the header table: the validator has no call target for it and
rejects the body in G before the kernel evaluation.

On the module route (`Module.certify`) the header functions are call targets after the members:
`zeroWide`, whose body calls `zeroWide._redArg`, whose body calls `lean_uint64_dec_eq`, is
certified with `zeroWide._redArg` as one module, over `Closing.moduleLinkedFunctions`;
`refines` is `Closing.moduleCallRefines_linked`.
-/

namespace LeanCodegen.Tactic.LineHeaderTests

/-- Whether two `UInt32` are equal, as an `Option`: a call of `lean_uint32_dec_eq` and a box. -/
def eqSome (x y : UInt32) : Option Bool := some (x == y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen eqSome

/-- The line route links the function of `lean_uint32_dec_eq` to `UInt32.decEq`. -/
example : eqSome.codegen.links.map Prod.fst = [``UInt32.decEq] := rfl

/-- `eqSome.codegen.refines` is `LineCalleeReady.callRefines_linked` over the links. -/
example :
    LeanCodegen.EndToEnd.CallRefines eqSome.codegen.program eqSome.codegen.function
      eqSome.codegen.declaration eqSome.codegen.code :=
  LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.callRefines_linked eqSome.codegen.ready
    eqSome.codegen.links
    (fun link member => by
      simp only [eqSome.codegen.links, List.mem_singleton] at member
      subst member
      apply Or.inl
      exact LeanCodegen.CompCert.V318.Concrete.Runtime.Header.HeaderLink.of_headerFunctions
        LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier_injective rfl)
    eqSome.codegen.body_ready

/-- Whether two `UInt64` are equal, as an `Option`: a call of `lean_uint64_dec_eq` and a box. -/
def eq64Some (x y : UInt64) : Option Bool := some (x == y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen eq64Some

/-- The line route links the function of `lean_uint64_dec_eq` to `UInt64.decEq`. -/
example : eq64Some.codegen.links.map Prod.fst = [``UInt64.decEq] := rfl

/-- The sum of two natural numbers, as an `Option`: a call of `Nat.add`, which has no row of the
header table. -/
def addSome (x y : Nat) : Option Nat := some (x + y)

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegen.Tactic.LineHeaderTests.addSome (witness hole, without node checks): let _x.3 :=
Nat.add x.1 y.2; the search has no case for this node, and the search with node checks leaves a
hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen addSome

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains (`LeanCodegen.Tactic.LineHeaderTests.addSome ++ `codegen.refines)
    then throwError "addSome.codegen.refines was added"
  trivial

/-- `65536` when a `UInt64` is zero and `1` otherwise, with an unused `Option` parameter: the
compiler moves the body into `zeroWide._redArg`, a call of `lean_uint64_dec_eq`, and the body of
`zeroWide` calls it. -/
def zeroWide (x : UInt64) (_y : Option UInt32) : Nat := if x == 0 then 65536 else 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen zeroWide

/-- The module route links the function of `lean_uint64_dec_eq` to `UInt64.decEq`. -/
example : zeroWide.codegen.links.map Prod.fst = [``UInt64.decEq] := rfl

/-- The module route states `ModuleCallRefines` over the declarations of `zeroWide` and
`zeroWide._redArg`. -/
example :
    LeanCodegen.EndToEnd.ModuleCallRefines zeroWide.codegen.program
      ([zeroWide.codegen.input,
          zeroWide.codegen.callee.LeanCodegen.Tactic.LineHeaderTests.zeroWide._redArg.input].map
        LeanCodegen.EndToEnd.Closing.Input.declaration)
      zeroWide.codegen.function zeroWide.codegen.declaration zeroWide.codegen.code :=
  zeroWide.codegen.refines

end LeanCodegen.Tactic.LineHeaderTests
