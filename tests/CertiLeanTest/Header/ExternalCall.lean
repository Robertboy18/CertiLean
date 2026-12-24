/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.CallSite
import CertiLean.Simulation.Concrete.IsScalar
import CertiLean.Simulation.Rows.Basic
import CertiLean.Tactic.Axioms

/-!
# A body that calls the adapted `lean_is_scalar`, and the base `CallsReturn`

Scope: the constructor `CallsReturn.external` and the target `ExternalTarget`
in CertiLean/Runtime/Header/Inline/CallSite.lean (the body of `lean_nat_to_int` calls the adapted
external `lean_is_scalar`, which `CallsReturn` could not follow), and the reader
`declaredParameterValue?` of `computes_of_callsReturn_reader` (its parameter `a` is a
`lean_object *`).

* `testProgram type`: a checked program with two definitions, the adapted external
  `lean_is_scalar` (`AdaptedHeader.isScalarFundef` at `type`) and the internal `testFunction type`,
  `uint8_t test_is_scalar(type a) { _t = lean_is_scalar(a); return _t; }`.
* `testFunction_computes`: at every runtime `IsScalarRuntimeLayer.extend base`, for every base and
  every odd word, `testFunction` at `uint64_t` computes the `uint8_t` 1: `computes_of_callsReturn`
  over `CallsReturn.external`, whose premises hold at that program and runtime (the external call
  by `IsScalarRuntimeLayer.Call.tagged`, from every memory, which it keeps). This is the
  satisfiability instance of the new constructor.
* `objectFunction_computes`: the same at `lean_object *` (`objectPointer`), the parameter type of
  `lean_nat_to_int`, which `parameterValue?` does not read: `computes_of_callsReturn_reader` at
  the reader `declaredParameterValue?`, the satisfiability instance of its reader premise.
* The base (7e4b1b275) `CallsReturn`, word for word, under `CertiLeanTest.NoExternalCall.<full name>`,
  citing its base lines. `callsReturn_of_noExternalCall`: every derivation of the base `CallsReturn` is
  one of `CallsReturn`.
-/

namespace CertiLeanTest.Header.ExternalCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline

/-- The identifiers of the test, as small positives (so that `decide` compares them): the
parameter `a`, the temporary `_t`, `lean_is_scalar`, `test_is_scalar` and the structure tag of
`lean_object`. -/
abbrev aId : Clight.Ident := .one
@[inherit_doc aId] abbrev tId : Clight.Ident := .bit0 .one
@[inherit_doc aId] abbrev isScalarId : Clight.Ident := .bit1 .one
@[inherit_doc aId] abbrev testId : Clight.Ident := .bit0 (.bit0 .one)
@[inherit_doc aId] abbrev objectId : Clight.Ident := .bit1 (.bit0 .one)

/-- `lean_object *`, over the structure tag `objectId`. -/
abbrev objectPointer : Clight.CType := .pointer (.struct objectId Clight.noAttr) Clight.noAttr

/-- `uint8_t test_is_scalar(type a) { _t = lean_is_scalar(a); return _t; }`: the adapted
`lean_is_scalar` at the argument type `type` (`AdaptedHeader.isScalarFundef` takes any argument
type), `_t` a temporary. -/
def testFunction (type : Clight.CType) : Clight.Function where
  returnType := AdaptedHeader.uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(aId, type)]
  variables := []
  temporaries := [(tId, AdaptedHeader.uint8Type)]
  body := .sequence
    (.call (some tId)
      (.variable isScalarId
        (.function [type] AdaptedHeader.uint8Type Clight.defaultCallingConvention))
      [.variable aId type])
    (.return (some (.tempVariable tId AdaptedHeader.uint8Type)))

/-- The program input of `testFunction type` and the adapted `lean_is_scalar` it calls. -/
def testInput (type : Clight.CType) : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(isScalarId, .function (AdaptedHeader.isScalarFundef type)),
      (testId, .function (.internal (testFunction type)))]
  publicNames := []
  main := testId

/-- The checked program of `testInput type`. -/
def testProgram (type : Clight.CType) : CheckedProgram where
  input := testInput type
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `CallsReturn.external`.** At every runtime that includes the
adapted `lean_is_scalar` (`IsScalarRuntimeLayer.extend base`), `testFunction` at `uint64_t` on an
odd word has an execution returning the `uint8_t` 1, for every base and odd word:
`computes_of_callsReturn` with the call of the program's external `lean_is_scalar`
(`CallsReturn.external`), which returns 1 from every memory and keeps it
(`IsScalarRuntimeLayer.Call.tagged`). The statement is `Computes`: for every initial memory there
exists a final memory preserving its existing blocks such that, for every continuation, some finite
execution returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem testFunction_computes (base : Interface) (word : UInt64) (odd : word % 2 = 1) :
    Computes (testProgram ScalarClight.uint64Type) (IsScalarRuntimeLayer.extend base)
      (testFunction ScalarClight.uint64Type) [.long word] (.int (UInt32.ofNat 1)) := by
  refine computes_of_callsReturn (by decide) (byValueType_of_all rfl) rfl ⟨fun _ => rfl, trivial⟩
    fun _ => ?_
  exact .sequence (.external (externalFunction := AdaptedHeader.isScalar)
    ⟨by decide, .head _, by decide⟩ (fun _ => rfl)
    (fun memory => ⟨_, memory, .refl memory,
      externalCall_externalUnion_right (.tagged odd)⟩)
    (.next (.tail fun _ => rfl)))

/-- **The satisfiability instance of `computes_of_callsReturn_reader` at
`declaredParameterValue?`.** The same body with the parameter `a` of type `lean_object *`, the type
of the parameter of `lean_nat_to_int`, which `parameterValue?` does not read: on a tagged word (an
odd word in a `lean_object *`, as `lean_box` makes it) it has an execution returning the `uint8_t` 1
at every runtime `IsScalarRuntimeLayer.extend base`. The reader premise holds by
`member_of_declaredParameterValue?`, the argument is canonical for the pointer type, and the
argument of the call reads `a` at `lean_object *`. The statement is `Computes`: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. -/
theorem objectFunction_computes (base : Interface) (word : UInt64) (odd : word % 2 = 1) :
    Computes (testProgram objectPointer) (IsScalarRuntimeLayer.extend base)
      (testFunction objectPointer) [.long word] (.int (UInt32.ofNat 1)) := by
  refine computes_of_callsReturn_reader (var := declaredParameterValue? [(aId, objectPointer)]
      [.long word]) (by decide)
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun _ => ?_
  exact .sequence (.external (externalFunction := AdaptedHeader.isScalar)
    ⟨by decide, .head _, by decide⟩ (fun _ => rfl)
    (fun memory => ⟨_, memory, .refl memory,
      externalCall_externalUnion_right (.tagged odd)⟩)
    (.next (.tail fun _ => rfl)))

end CertiLeanTest.Header.ExternalCall

namespace CertiLeanTest.NoExternalCall.CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open _root_.CertiLean.Runtime.Header.Inline

-- Base CertiLean/Runtime/Header/Inline/CallSite.lean:254-308.
/-- The base `CallsReturn`, word for word: the constructors `tail`, `setTemp`, `call`, `next`,
`sequence`, `label`, `assign`, `ifThenElse` and `switch`, with no `external`. -/
inductive CallsReturn (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) :
    (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      Clight.Statement → List Clight.Statement → TempEnvironment (clightModel program runtime) →
        (clightModel program runtime).Value → Prop where
  | tail {var statement pending temps w}
      (h : ∀ memory, execStmt? (clightModel program runtime) var function.returnType memory
        statement temps = some (.returned w)) :
      CallsReturn program runtime function var statement pending temps w
  | setTemp {var x value pending temps u w}
      (hvalue : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value = some u)
      (hrest : CallsReturn program runtime function var .skip pending (temps.set x u) w) :
      CallsReturn program runtime function var (.setTemp x value) pending temps w
  | call {var result identifier callee args pending temps vs v w}
      (target : CallTarget program function identifier callee)
      (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
        (callee.parameters.map Prod.snd) = some vs)
      (hcallee : Computes program runtime callee vs v)
      (hrest : CallsReturn program runtime function var .skip pending (temps.set result v) w) :
      CallsReturn program runtime function var
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        pending temps w
  | next {var statement pending temps w}
      (hrest : CallsReturn program runtime function var statement pending temps w) :
      CallsReturn program runtime function var .skip (statement :: pending) temps w
  | sequence {var first second pending temps w}
      (hrest : CallsReturn program runtime function var first (second :: pending) temps w) :
      CallsReturn program runtime function var (.sequence first second) pending temps w
  | label {var name body pending temps w}
      (hbody : CallsReturn program runtime function var body pending temps w) :
      CallsReturn program runtime function var (.label name body) pending temps w
  | assign {var x t value pending temps u v w}
      (hlocal : (x, t) ∈ function.parameters ++ function.variables)
      (byValue : scalarTypeBEq t t = true)
      (hvalue : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value = some u)
      (hcast : ∀ memory, (clightModel program runtime).cast u value.typeOf t memory = some v)
      (hrest : CallsReturn program runtime function (setVariable var x t v) .skip pending temps w) :
      CallsReturn program runtime function var (.assign (.variable x t) value) pending temps w
  | ifThenElse {var condition thenBranch elseBranch pending temps u decision w}
      (hcondition : ∀ memory,
        evalExpr? (clightModel program runtime) var temps memory condition = some u)
      (hbool : ∀ memory,
        (clightModel program runtime).boolValue u condition.typeOf memory = some decision)
      (hbranch : CallsReturn program runtime function var
        (if decision then thenBranch else elseBranch) pending temps w) :
      CallsReturn program runtime function var (.ifThenElse condition thenBranch elseBranch)
        pending temps w
  | switch {var discriminant cases pending temps u argument w}
      (hdiscriminant : ∀ memory,
        evalExpr? (clightModel program runtime) var temps memory discriminant = some u)
      (hargument : (clightModel program runtime).switchArgument u discriminant.typeOf =
        some argument)
      (hcase : CallsReturn program runtime function var
        (sequenceOfLabeledStatements (selectSwitch argument cases)) [] temps w) :
      CallsReturn program runtime function var (.switch discriminant cases) pending temps w

end CertiLeanTest.NoExternalCall.CertiLean.Runtime.Header.Inline

namespace CertiLeanTest.Header.ExternalCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline

/-- Every derivation of the base `CallsReturn` (no `external`) is one of `CallsReturn`. -/
theorem callsReturn_of_noExternalCall {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {temps : TempEnvironment (clightModel program runtime)}
    {w : (clightModel program runtime).Value}
    (h : NoExternalCall.CertiLean.Runtime.Header.Inline.CallsReturn program runtime function var
      statement pending temps w) :
    CallsReturn program runtime function var statement pending temps w := by
  induction h with
  | tail h => exact .tail h
  | setTemp hvalue _ ih => exact .setTemp hvalue ih
  | call target hargs hcallee _ ih => exact .call target hargs hcallee ih
  | next _ ih => exact .next ih
  | sequence _ ih => exact .sequence ih
  | label _ ih => exact .label ih
  | assign hlocal byValue hvalue hcast _ ih => exact .assign hlocal byValue hvalue hcast ih
  | ifThenElse hcondition hbool _ ih => exact .ifThenElse hcondition hbool ih
  | switch hdiscriminant hargument _ ih => exact .switch hdiscriminant hargument ih

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms testFunction_computes objectFunction_computes callsReturn_of_noExternalCall

end CertiLeanTest.Header.ExternalCall
