/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the line route of `certilean`

The line route takes the bodies that neither the plain fragments nor the validator route take, when
the parameters are scalars of the rows or objects and the call route may not take the body
(`Closing.LineReady`, decided by `Closing.lineCheck`). `someByte` (a box and a constructor
application), `pairOf` (a constructor application on object parameters), `emptyWord` (an
`unreachable` body) and `systemTime` (a constructor application and a scalar set) are certified on
it, and so are `someOption` and `optionByte`, whose `Option UInt32` parameter sends them to the
object-tag route first, which does not take them; `certifyRecorded` then tries the other routes
under `Config.lp64`: `certilean` adds `ready`, the `Closing.Input.LineCalleeReady` of the
input, `body_ready` from one kernel evaluation of the body validator, and `refines`, stated as
`CallRefines`, from `Closing.Input.LineCalleeReady.callRefines`. The module route, for bodies that
call other functions of the C file, is tested in `CertiLeanTest.Certify.LineModule`. `addTo` (a
closure in `some`), which the line route does not take, passes S on the callee route and the counted
route certifies it: it partially applies `Nat.add._boxed`, which the C file declares from another
module, at the arity of its entry in the function table (`Counted.tablePapTargets`). `keepOption`
(an increment) passes S, the body validator leaves a hole at the increment, and the counted route
certifies it (`refines`, stated as `EndToEnd.EntryCountedRefines`). `systemTimeSucc` (a call of
the external `UInt32.add` before a scalar set) is certified: its call target is the function of
`lean_uint32_add` of the header table (`CertiLeanTest.Certify.LineHeader`). The last examples
evaluate `Closing.lineCheck` on scalar sets: it accepts a set of a `UInt32` of a bound variable into
a bound variable, and rejects a set at `USize`, which is not a stored scalar type, and a set of an
unbound variable; and `Closing.selfCallsCheck` on self calls: it accepts an erased argument at a
parameter of the void type, and rejects one at a parameter of the object type and a self call with
fewer arguments than parameters. The section `ArbitraryProgram` builds the generated callee of
`someByte` on the line route, and the `ReadyCallee` of every input on the line route, at an
arbitrary checked program, with no `SameInput` premise.
-/

namespace CertiLean.Tactic.LineTests

/-- `some` on a byte: a box and a constructor application. -/
@[noinline]
def someByte (x : UInt8) : Option UInt8 := some x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someByte

/-- The line route states `CallRefines` of the declaration, from the readiness
`someByte.certified.ready` of the line route and the body validator's certificate
`someByte.certified.body_ready`. -/
example :
    CertiLean.EndToEnd.CallRefines someByte.certified.program someByte.certified.function
      someByte.certified.declaration someByte.certified.code :=
  CertiLean.EndToEnd.Closing.Input.LineCalleeReady.callRefines someByte.certified.ready
    someByte.certified.body_ready

/-- The pair of two natural numbers: a constructor application on object parameters. -/
def pairOf (x y : Nat) : Nat × Nat := (x, y)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairOf
#assert_axioms pairOf.certified.refines
#assert_axioms pairOf.certified.total

/-- `pairOf.certified.ready` is the readiness of the line route. -/
example : CertiLean.EndToEnd.Closing.Input.LineCalleeReady pairOf.certified.input :=
  pairOf.certified.ready

/-- A function on the empty type, whose body is `unreachable`. -/
def emptyWord (e : Empty) : UInt16 := nomatch e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean emptyWord

/-- A system time of seconds and nanoseconds: a constructor application and a scalar set of the
nanoseconds. -/
def systemTime (sec : Int) (nsec : UInt32) : IO.FS.SystemTime := ⟨sec, nsec⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean systemTime

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms systemTime.certified.refines systemTime.certified.total

/-- The line route states `CallRefines` of `systemTime`, whose body sets a scalar field. -/
example :
    CertiLean.EndToEnd.CallRefines systemTime.certified.program systemTime.certified.function
      systemTime.certified.declaration systemTime.certified.code :=
  CertiLean.EndToEnd.Closing.Input.LineCalleeReady.callRefines systemTime.certified.ready
    systemTime.certified.body_ready

/-- `some` on an `Option UInt32`: the object-tag route does not take the body, the line route
does. -/
def someOption (o : Option UInt32) : Option (Option UInt32) := some o

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someOption
#assert_axioms someOption.certified.refines
#assert_axioms someOption.certified.total

/-- `someOption.certified.ready` is the readiness of the line route, on an input under
`Config.lp64`, not under the configuration `Config.lp64InlineClosure` of the object-tag route. -/
example : CertiLean.EndToEnd.Closing.Input.LineCalleeReady someOption.certified.input :=
  someOption.certified.ready

example : someOption.certified.input.inlineClosure = false := rfl

/-- A byte constant on a borrowed `Option UInt32`, with a total on the input image
(`Tactic.Certify.calleeImageTotalTheorem?`). -/
def optionByte (_ : @& Option UInt32) : UInt8 := 1

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optionByte

/-- A borrowed `Option UInt32` returned: the body increments it, the body validator leaves the
increment as a hole, and the counted route certifies it. -/
def keepOption (o : @& Option UInt32) : Option UInt32 := o

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepOption
#assert_axioms keepOption.certified.refines keepOption.certified.total

/-- `some` on the partial application of `Nat.add` to `x`, a closure, which the line route does
not take; the callee route takes the constructor after the partial application, and the counted
route takes the partial application of `Nat.add._boxed`, a function of another module that the C
file declares, at the two parameters of its entry in the function table. -/
def addTo (x : Nat) : Option (Nat → Nat) := some (Nat.add x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addTo

/-- Nanoseconds computed by the external `UInt32.add` and set into a system time: the line route
takes the body, and the call target of the external call is the function of `lean_uint32_add`. -/
def systemTimeSucc (sec : Int) (nsec : UInt32) : IO.FS.SystemTime := ⟨sec, nsec + 1⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean systemTimeSucc

/-- The line route links the function of `lean_uint32_add` to `UInt32.add`. -/
example : systemTimeSucc.certified.links.map Prod.fst = [``UInt32.add] := rfl

open Lean.Compiler.LCNF in
/-- `Closing.lineCheck` accepts a set of the bound word `b` into the bound object `a`. -/
example : CertiLean.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) [⟨`a⟩, ⟨`b⟩]
    (.sset ⟨`a⟩ 1 0 ⟨`b⟩ ImpureType.uint32 (.return ⟨`a⟩)) = true := rfl

open Lean.Compiler.LCNF in
/-- `Closing.lineCheck` rejects a scalar set at `USize`, which is not a stored scalar type. -/
example : CertiLean.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) [⟨`a⟩, ⟨`b⟩]
    (.sset ⟨`a⟩ 1 0 ⟨`b⟩ ImpureType.usize (.return ⟨`a⟩)) = false := rfl

open Lean.Compiler.LCNF in
/-- `Closing.lineCheck` rejects a scalar set of the unbound variable `b`. -/
example : CertiLean.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) [⟨`a⟩]
    (.sset ⟨`a⟩ 1 0 ⟨`b⟩ ImpureType.uint32 (.return ⟨`a⟩)) = false := rfl

open Lean.Compiler.LCNF in
/-- `Closing.selfCallsCheck` accepts a self call of `f` with an erased argument at its parameter
`u` of the void type. -/
example : CertiLean.EndToEnd.Closing.selfCallsCheck `f
    [⟨⟨`a⟩, `a, ImpureType.object, false⟩, ⟨⟨`u⟩, `u, ImpureType.void, false⟩]
    (.let ⟨⟨`y⟩, `y, ImpureType.object, .fap `f #[.fvar ⟨`a⟩, .erased]⟩ (.return ⟨`y⟩)) =
      true := rfl

open Lean.Compiler.LCNF in
/-- `Closing.selfCallsCheck` rejects a self call of `f` with an erased argument at its parameter
`a` of the object type. -/
example : CertiLean.EndToEnd.Closing.selfCallsCheck `f
    [⟨⟨`a⟩, `a, ImpureType.object, false⟩, ⟨⟨`u⟩, `u, ImpureType.void, false⟩]
    (.let ⟨⟨`y⟩, `y, ImpureType.object, .fap `f #[.erased, .erased]⟩ (.return ⟨`y⟩)) =
      false := rfl

open Lean.Compiler.LCNF in
/-- `Closing.selfCallsCheck` rejects a self call of `f` with one argument for two parameters. -/
example : CertiLean.EndToEnd.Closing.selfCallsCheck `f
    [⟨⟨`a⟩, `a, ImpureType.object, false⟩, ⟨⟨`u⟩, `u, ImpureType.void, false⟩]
    (.let ⟨⟨`y⟩, `y, ImpureType.object, .fap `f #[.fvar ⟨`a⟩]⟩ (.return ⟨`y⟩)) = false := rfl

section ArbitraryProgram

open CertiLean.CompCert.V318.Concrete (CheckedProgram)
open CertiLean.CompCert.V318.Concrete.Runtime (GeneratedCallee ReadyCallee CalleeBodyReady)

/-- The generated callee of `someByte` on the line route at an arbitrary checked program `program`
and runtime interface `runtime`: `Closing.Input.LineCalleeReady.callee` asks no `SameInput`
premise, since a body of the line route creates no partial application
(`Closing.LineReady.partialApplicationsReady`). -/
noncomputable example (program : CheckedProgram)
    (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface) :
    GeneratedCallee program runtime :=
  someByte.certified.ready.callee program runtime

/-- At every program, that callee has the declaration and the body of `someByte`. -/
example (program : CheckedProgram)
    (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface) :
    (someByte.certified.ready.callee program runtime).declaration = someByte.certified.declaration ∧
      (someByte.certified.ready.callee program runtime).code = someByte.certified.code :=
  ⟨rfl, rfl⟩

/-- For every input on the line route, the `ReadyCallee` of its declaration in a module over an
arbitrary checked program `program` (`Closing.Input.LineCalleeReady.readyCallee`), from the body
validator's `CalleeBodyReady` over its generated callee at `program`. -/
noncomputable example {input : CertiLean.EndToEnd.Closing.Input} (ready : input.LineCalleeReady)
    (program : CheckedProgram) (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface)
    {projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Lean.Name → Option CertiLean.CompCert.V318.Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate program runtime projectionIds P primitives functions
        (ready.callee program runtime) input.code) :
    ReadyCallee input.programCertificate program runtime projectionIds P primitives functions
      input.declaration :=
  ready.readyCallee lookup bodyReady

end ArbitraryProgram

open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd in
/-- `addTo.certified.refines` is the refinement at the arities of the declaration of `addTo` and of
the entry `Nat.add._boxed` of the function table. -/
example :
    EntryCountedRefines addTo.certified.program addTo.certified.function addTo.certified.declaration
      addTo.certified.code 0
      (GlobalInfo.ofDecls (addTo.certified.declaration ::
        addTo.certified.evaluation.tableDeclarations [`Nat.add._boxed])) :=
  addTo.certified.refines

end CertiLean.Tactic.LineTests
