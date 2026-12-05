/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the line route of `certify_codegen`

The line route takes the bodies that neither the plain fragments nor the validator route take, when
the parameters are scalars of the rows or objects and the call route may not take the body
(`Closing.LineReady`, decided by `Closing.lineCheck`). `someByte` (a box and a constructor
application), `pairOf` (a constructor application on object parameters), `emptyWord` (an
`unreachable` body) and `systemTime` (a constructor application and a scalar set) are certified on
it, and so are `someOption` and `optionByte`, whose `Option UInt32` parameter sends them to the
object-tag route first, which does not take them; `certifyRecorded` then tries the other routes
under `Config.lp64`: `certify_codegen` adds `ready`, the `Closing.Input.LineCalleeReady` of the
input, `body_ready` from one kernel evaluation of the body validator, and `refines`, stated as
`CallRefines`, from `Closing.Input.LineCalleeReady.callRefines`. The module route, for bodies that
call other functions of the C file, is tested in `LeanCodegenTest.Codegen.LineModule`. `addTo` (a
closure in `some`), which the line route does not take, passes S on the callee route and is rejected
in the phase G: it partially applies `Nat.add._boxed`, which is not a function of the C file
(`Counted.papRejection?`). `keepOption` (an increment) passes S, the body validator leaves a hole at
the increment, and the counted route certifies it (`refines`, stated as
`EndToEnd.EntryCountedRefines`). `systemTimeSucc` (a call of the external `UInt32.add` before a
scalar set) is certified: its call target is the function of `lean_uint32_add` of the header table
(`LeanCodegenTest.Codegen.LineHeader`). The
last examples evaluate `Closing.lineCheck` on scalar sets: it accepts a set of a `UInt32` of a bound
variable into a bound variable, and rejects a set at `USize`, which is not a stored scalar type, and
a set of an unbound variable. The section `ArbitraryProgram` builds the generated callee of
`someByte` on the line route, and the `ReadyCallee` of every input on the line route, at an
arbitrary checked program, with no `SameInput` premise.
-/

namespace LeanCodegen.Tactic.LineTests

/-- `some` on a byte: a box and a constructor application. -/
@[noinline]
def someByte (x : UInt8) : Option UInt8 := some x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someByte

/-- The line route states `CallRefines` of the declaration, from the readiness
`someByte.codegen.ready` of the line route and the body validator's certificate
`someByte.codegen.body_ready`. -/
example :
    LeanCodegen.EndToEnd.CallRefines someByte.codegen.program someByte.codegen.function
      someByte.codegen.declaration someByte.codegen.code :=
  LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.callRefines someByte.codegen.ready
    someByte.codegen.body_ready

/-- The pair of two natural numbers: a constructor application on object parameters. -/
def pairOf (x y : Nat) : Nat × Nat := (x, y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen pairOf

/-- `pairOf.codegen.ready` is the readiness of the line route. -/
example : LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady pairOf.codegen.input :=
  pairOf.codegen.ready

/-- A function on the empty type, whose body is `unreachable`. -/
def emptyWord (e : Empty) : UInt16 := nomatch e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen emptyWord

/-- A system time of seconds and nanoseconds: a constructor application and a scalar set of the
nanoseconds. -/
def systemTime (sec : Int) (nsec : UInt32) : IO.FS.SystemTime := ⟨sec, nsec⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen systemTime

/-- The line route states `CallRefines` of `systemTime`, whose body sets a scalar field. -/
example :
    LeanCodegen.EndToEnd.CallRefines systemTime.codegen.program systemTime.codegen.function
      systemTime.codegen.declaration systemTime.codegen.code :=
  LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.callRefines systemTime.codegen.ready
    systemTime.codegen.body_ready

/-- `some` on an `Option UInt32`: the object-tag route does not take the body, the line route
does. -/
def someOption (o : Option UInt32) : Option (Option UInt32) := some o

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someOption

/-- `someOption.codegen.ready` is the readiness of the line route, on an input under
`Config.lp64`, not under the configuration `Config.lp64InlineClosure` of the object-tag route. -/
example : LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady someOption.codegen.input :=
  someOption.codegen.ready

example : someOption.codegen.input.inlineClosure = false := rfl

/-- A byte constant on a borrowed `Option UInt32`, with a total on the input image
(`Tactic.Codegen.calleeImageTotalTheorem?`). -/
def optionByte (_ : @& Option UInt32) : UInt8 := 1

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen optionByte

/-- A borrowed `Option UInt32` returned: the body increments it, the body validator leaves the
increment as a hole, and the counted route certifies it. -/
def keepOption (o : @& Option UInt32) : Option UInt32 := o

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen keepOption

/-- `some` on the partial application of `Nat.add` to `x`, a closure, which the line route does
not take; the callee route takes the constructor after the partial application, and the counted
route takes no partial application of `Nat.add._boxed`, which is not a function of the C file. -/
def addTo (x : Nat) : Option (Nat → Nat) := some (Nat.add x)

/--
error: certify_codegen: G (residual): callee: the body validator takes a partial application only on the counted route (`BodyProfile.checkPap`), of variables and erased arguments, of a function of the C file with more parameters than arguments and fewer than 2 ^ 16: let _x.2 := pap Nat.add._boxed: Nat.add._boxed is not a function of the C file, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen addTo

/-- Nanoseconds computed by the external `UInt32.add` and set into a system time: the line route
takes the body, and the call target of the external call is the function of `lean_uint32_add`. -/
def systemTimeSucc (sec : Int) (nsec : UInt32) : IO.FS.SystemTime := ⟨sec, nsec + 1⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen systemTimeSucc

/-- The line route links the function of `lean_uint32_add` to `UInt32.add`. -/
example : systemTimeSucc.codegen.links.map Prod.fst = [``UInt32.add] := rfl

open Lean.Compiler.LCNF in
/-- `Closing.lineCheck` accepts a set of the bound word `b` into the bound object `a`. -/
example : LeanCodegen.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) `f [⟨`a⟩, ⟨`b⟩]
    (.sset ⟨`a⟩ 1 0 ⟨`b⟩ ImpureType.uint32 (.return ⟨`a⟩)) = true := rfl

open Lean.Compiler.LCNF in
/-- `Closing.lineCheck` rejects a scalar set at `USize`, which is not a stored scalar type. -/
example : LeanCodegen.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) `f [⟨`a⟩, ⟨`b⟩]
    (.sset ⟨`a⟩ 1 0 ⟨`b⟩ ImpureType.usize (.return ⟨`a⟩)) = false := rfl

open Lean.Compiler.LCNF in
/-- `Closing.lineCheck` rejects a scalar set of the unbound variable `b`. -/
example : LeanCodegen.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) `f [⟨`a⟩]
    (.sset ⟨`a⟩ 1 0 ⟨`b⟩ ImpureType.uint32 (.return ⟨`a⟩)) = false := rfl

section ArbitraryProgram

open LeanCodegen.CompCert.V318.Concrete (CheckedProgram)
open LeanCodegen.CompCert.V318.Concrete.Runtime (GeneratedCallee ReadyCallee CalleeBodyReady)

/-- The generated callee of `someByte` on the line route at an arbitrary checked program `program`
and runtime interface `runtime`: `Closing.Input.LineCalleeReady.callee` asks no `SameInput`
premise, since a body of the line route creates no partial application
(`Closing.LineReady.partialApplicationsReady`). -/
noncomputable example (program : CheckedProgram)
    (runtime : LeanCodegen.CompCert.V318.Concrete.Runtime.Interface) :
    GeneratedCallee program runtime :=
  someByte.codegen.ready.callee program runtime

/-- At every program, that callee has the declaration and the body of `someByte`. -/
example (program : CheckedProgram)
    (runtime : LeanCodegen.CompCert.V318.Concrete.Runtime.Interface) :
    (someByte.codegen.ready.callee program runtime).declaration = someByte.codegen.declaration ∧
      (someByte.codegen.ready.callee program runtime).code = someByte.codegen.code :=
  ⟨rfl, rfl⟩

/-- For every input on the line route, the `ReadyCallee` of its declaration in a module over an
arbitrary checked program `program` (`Closing.Input.LineCalleeReady.readyCallee`), from the body
validator's `CalleeBodyReady` over its generated callee at `program`. -/
noncomputable example {input : LeanCodegen.EndToEnd.Closing.Input} (ready : input.LineCalleeReady)
    (program : CheckedProgram) (runtime : LeanCodegen.CompCert.V318.Concrete.Runtime.Interface)
    {projectionIds : LeanCodegen.EmitC.ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    {functions : Lean.Name → Option LeanCodegen.CompCert.V318.Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate program runtime projectionIds P primitives functions
        (ready.callee program runtime) input.code) :
    ReadyCallee input.programCertificate program runtime projectionIds P primitives functions
      input.declaration :=
  ready.readyCallee lookup bodyReady

end ArbitraryProgram

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    for name in [`LeanCodegen.Tactic.LineTests.addTo] do
      if env.contains (name ++ `codegen.refines) then
        throwError "{name}.codegen.refines was added"
  trivial

end LeanCodegen.Tactic.LineTests
