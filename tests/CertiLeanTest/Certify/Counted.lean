/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the counted route of `certilean`

The Lean compiler gives each function below a borrowed object parameter that the body
returns or stores, so the body begins with increments of that parameter. `runExcept` has the shape
of `ExceptT.run` (Init/Control/Except.lean:149), `instCoeSelf` the shape of `instCoeT`
(Init/Coe.lean:258, `instance : CoeT α a α where coe := a`), `secondNat` the shape of `sample16` of
`CertiLeanTest.Corpus.Random` (the identity on the second of two `Nat` parameters), and
`tripleSelf` begins with `inc[2] n; inc m` before two constructor applications. The body validator
leaves each increment as a hole, and the counted route (`Counted.certify?`) certifies each: it adds
`body_ready`, a `CalleeBodyReadyAt … true` from one kernel evaluation of `BodyModule.validateAt` at
`counted = true` (`BodyModule.validateAt_sound`), and `refines`, stated as
`EndToEnd.EntryCountedRefines` at headroom 0.
A separate source check also proves `total` for `runExcept`, `instCoeSelf`, `secondNat` and `tripleSelf`.
`EntryCountedRefines` at
headroom 0 assumes `CountsReady 0` of the caller's memory at the entry
(compiler IR → C refinement with that premise; stuck counts are accepted and the increments ask no room) and
runs the body with primitive calls and calls of header rows. `callThenInc` calls a function of the
module, `sideScalar`, before an increment: the counted route takes it on the module route
(`Counted.certifyModule`), with one call target per member of the module, and states `refines` as
`EndToEnd.ModuleEntryCountedRefines` at headroom 0, with the calls of the module closed.
The last three examples prove the statements of the three `entryCountedRefines` theorems of
`EndToEnd/Closing/Counted.lean` over a `CountedBodyReady` body without shapes at the zero floor,
which they had before they took a `CalleeBodyReadyAt … counted` body, through
`CountedBodyReady.calleeBodyReadyAt`.
The example after them proves the statement of `CalleeBodyReadyAt.countedClightCallRun_zero` under
the primitive calls, which it had before it took a call relation of closed calls of the module.
The section `PartialApplicationGlobals` shows that the globals parameter of
`EntryCountedRefines` is not vacuous on a body with a partial application: the counted route
passes the arities `GlobalInfo.ofDecls (declaration :: Evaluation.declarationsAt …)` of the
declaration and of the functions of the C file that it partially applies, and the body
`let closure := pap papTarget; return closure` of `papCaller` runs at the arities of
`[papCaller, papTarget]` and has no run at the arities of `[papCaller]` alone.
The JSON report of `lake exe certify` gives the fragment `counted` to the five functions of the
counted route.
-/

namespace CertiLean.Tactic.CountedTests

/-- `ExceptT.run` at `String`, `Id` and `Nat`. -/
def runExcept (x : ExceptT String Id Nat) : Id (Except String Nat) := x.run

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean runExcept

/-- `refines` of the counted route is `EntryCountedRefines` at headroom 0, for a body whose
increment counts sum to 1. -/
example :
    EndToEnd.EntryCountedRefines runExcept.certified.program runExcept.certified.function
      runExcept.certified.declaration runExcept.certified.code 0 :=
  runExcept.certified.refines

/-- info: true -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `CertiLean.Tactic.CountedTests.runExcept.certified.total

/-- A class with one field, like `CoeT`. -/
class CoeSelf (α : Type) (a : α) (β : Type) where
  /-- The coerced value. -/
  coe : β

/-- The instance of `CoeSelf` at `β := α`, like `instCoeT`. -/
instance instCoeSelf {α : Type} {a : α} : CoeSelf α a α where
  coe := a

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instCoeSelf

/-- The second of two natural numbers, like `sample16`. -/
def secondNat (_ : Nat) (y : Nat) : Nat := y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean secondNat

/-- The triple `(n, m, n)` of two borrowed natural numbers. -/
def tripleSelf (n : @& Nat) (m : @& Nat) : Nat × Nat × Nat := (n, m, n)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tripleSelf
#assert_axioms tripleSelf.certified.refines tripleSelf.certified.total

/-- `refines` of `tripleSelf` is `EntryCountedRefines` at headroom 0, although the counts of
`inc[2] n` and `inc m` sum to 3: no room is asked. -/
example :
    EndToEnd.EntryCountedRefines tripleSelf.certified.program tripleSelf.certified.function
      tripleSelf.certified.declaration tripleSelf.certified.code 0 :=
  tripleSelf.certified.refines

/-- info: true -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `CertiLean.Tactic.CountedTests.tripleSelf.certified.total

/-- `x + 1`, not inlined. -/
@[noinline]
def sideScalar (x : UInt32) : UInt32 := x + 1

/-- `n` when `sideScalar x` is `0`, else `0`: the body calls `sideScalar` and then increments
`n` in one arm. -/
def callThenInc (x : UInt32) (n : Nat) : Nat := if sideScalar x == 0 then n else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callThenInc

/-- `refines` of `callThenInc` is `ModuleEntryCountedRefines` at headroom 0, over the declarations
of `callThenInc` and its callee `sideScalar`. -/
example :
    EndToEnd.ModuleEntryCountedRefines callThenInc.certified.program
      ([callThenInc.certified.input,
          callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
        EndToEnd.Closing.Input.declaration)
      callThenInc.certified.function callThenInc.certified.declaration callThenInc.certified.code 0 :=
  callThenInc.certified.refines

section CountedBodyReadyStatements

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

/-- `Closing.Input.CalleeEntryReady.entryCountedRefines` over a `CountedBodyReady` body without
shapes at the zero floor, for a body whose setters are guarded (`Runtime.setsGuarded`). -/
example {input : Closing.Input} (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    {shapes : Simulation.Concrete.Heap.ShapeContext} {headroom : Nat}
    (bodyReady :
      CountedBodyReady input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions (ready.callee body input.program (dispatcher input.program)) shapes false
        headroom (fun _ => 0) input.code)
    (guarded : CertiLean.Runtime.setsGuarded true [] [] input.code = true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 :=
  ready.entryCountedRefines body (bodyReady.calleeBodyReadyAt rfl fun _ => rfl) fun _ => guarded

/-- `Closing.Input.CalleeReady.entryCountedRefines` over a `CountedBodyReady` body without shapes
at the zero floor, for a body whose setters are guarded (`Runtime.setsGuarded`). -/
example {input : Closing.Input} (ready : input.CalleeReady)
    {shapes : Simulation.Concrete.Heap.ShapeContext} {headroom : Nat}
    (bodyReady :
      CountedBodyReady input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions (ready.callee input.program (dispatcher input.program)) shapes false
        headroom (fun _ => 0) input.code)
    (guarded : CertiLean.Runtime.setsGuarded true [] [] input.code = true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 :=
  ready.entryCountedRefines (bodyReady.calleeBodyReadyAt rfl fun _ => rfl) fun _ => guarded

/-- `Closing.Input.LineCalleeReady.entryCountedRefines` over a `CountedBodyReady` body without
shapes at the zero floor, for a body whose setters are guarded (`Runtime.setsGuarded`). -/
example {input : Closing.Input} (ready : input.LineCalleeReady)
    {shapes : Simulation.Concrete.Heap.ShapeContext} {headroom : Nat}
    (bodyReady :
      CountedBodyReady input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions (ready.callee input.program (dispatcher input.program)) shapes false
        headroom (fun _ => 0) input.code)
    (guarded : CertiLean.Runtime.setsGuarded true [] [] input.code = true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 :=
  ready.entryCountedRefines (bodyReady.calleeBodyReadyAt rfl fun _ => rfl) fun _ => guarded

end CountedBodyReadyStatements

section CountedClightCallRunStatement

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.Simulation.Concrete.Heap

/-- `CalleeBodyReadyAt.countedClightCallRun_zero` under the primitive calls `primitives.call`,
its statement before it took a call relation `R` of closed calls of the module, from the arguments
of the parameters that are not void (`nonvoidEntries`), for primitives that keep counted objects
writable and a body whose setters are guarded when the run is counted. -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 primitives.call)
    (callee : GeneratedCallee program runtime)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CountedCallsRefineEntries program runtime projectionIds P functions 0 primitives.call)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {counted : Bool}
    (ready :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState))
    (keeps : counted = true → primitives.KeepsCounted)
    (guarded : counted = true → Runtime.setsGuarded true [] [] callee.code = true) :
    CountedClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  ready.countedClightCallRun_zero checkedProgramInput
    (fun _ _ _ _ _ call => Source.closedCall_prim call) refined callee entries baseContext_eq
    typed bound execution keeps guarded

end CountedClightCallRunStatement

section PartialApplicationGlobals

open Lean Lean.Compiler.LCNF

/-- A declaration `papTarget` with two parameters, the target of a partial application. -/
def papTargetDeclaration : Decl .impure :=
  { (default : Decl .impure) with name := `papTarget, params := #[default, default] }

/-- A declaration `papCaller` with one parameter, whose body `papBody` partially applies
`papTarget`. -/
def papCallerDeclaration : Decl .impure :=
  { (default : Decl .impure) with name := `papCaller, params := #[default] }

/-- The body `let closure := pap papTarget; return closure`. -/
def papBody : Code .impure :=
  .let (LetDecl.mk ⟨`closure⟩ `closure default (.pap `papTarget #[])) (.return ⟨`closure⟩)

/-- At the arities of the caller alone, `papTarget` has no partial application. -/
example (fixedArgs : List Runtime.Value) (state state' : Runtime.State) (result : Runtime.Value) :
    ¬ Runtime.closurePartialApply (GlobalInfo.ofDecls [papCallerDeclaration])
      `papTarget fixedArgs state state' result := by
  rintro ⟨_, arity, _⟩
  simp [GlobalInfo.ofDecls, papCallerDeclaration] at arity

/-- At the arities of the caller and of `papTarget`, the partial application of `papTarget` with
no fixed argument allocates its closure. -/
example (state : Runtime.State) :
    Runtime.closurePartialApply
      (GlobalInfo.ofDecls [papCallerDeclaration, papTargetDeclaration]) `papTarget [] state
      (state.allocateClosure `papTarget 2 []).1 (.heap state.next) :=
  Runtime.closurePartialApply_iff.mpr
    ⟨2, by simp [GlobalInfo.ofDecls, papCallerDeclaration, papTargetDeclaration],
      by decide, ⟨(fun _ member => nomatch member), rfl, rfl⟩⟩

/-- The body `papBody` runs from every state at the arities of `[papCaller, papTarget]`, as in the
premise of `EntryCountedRefines` at those globals. -/
example (state : Runtime.State) :
    Exec (Runtime.model (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls [papCallerDeclaration, papTargetDeclaration])))
      .empty state papBody
      (.returned (.heap state.next)
        (((state.allocateClosure `papTarget 2 []).1).write ⟨`closure⟩ (.heap state.next))) :=
  .letStep (.partialApply .nil (Runtime.closurePartialApply_iff.mpr
      ⟨2, by simp [GlobalInfo.ofDecls, papCallerDeclaration, papTargetDeclaration],
        by decide, ⟨(fun _ member => nomatch member), rfl, rfl⟩⟩))
    (.return (Source.Model.read_write_same
      (state.allocateClosure `papTarget 2 []).1 ⟨`closure⟩ (.heap state.next)))

/-- The body `papBody` has no run at the arities of `[papCaller]` alone, where
`EntryCountedRefines` would hold vacuously. -/
example (state : Runtime.State)
    (result : ExecResult (Runtime.model
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [papCallerDeclaration])))) :
    ¬ Exec (Runtime.model (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls [papCallerDeclaration])))
      .empty state papBody result := by
  intro execution
  unfold papBody at execution
  match execution with
  | .letStep (.partialApply _ application) _ =>
    obtain ⟨_, arity, _⟩ := application
    simp [GlobalInfo.ofDecls, papCallerDeclaration] at arity

end PartialApplicationGlobals

end CertiLean.Tactic.CountedTests
