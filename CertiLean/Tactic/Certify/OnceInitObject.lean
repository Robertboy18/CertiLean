/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ClosedInit
import CertiLean.Tactic.Certify.OnceInitInt

/-!
# The initializer of an object once cell in certify

At a body whose head reads an object once cell, certify states the cold claim
`f.certified.refines_cold` (`OnceCellsCallRefines`) under the premise `EndToEnd.ObjectInitRefines`
of the initializer of the cell and a source run of it. `Once.addObjectInitClaim` discharges that
premise when the closed term of the cell is built from constructors only:

* the C definition of the closed term `c`, the initializer, gets the declarations
  `f.certified.init.<c>.certified.input` (its input on the call route), `.ready` (the line route of
  the validator, by the kernel's check), `.body_ready` (its body certified at
  `EndToEnd.dispatcher`, one kernel evaluation of `BodyModule.validate`) and `.refines`
  (`CallRefines` of it, `Closing.Input.LineCalleeReady.callRefines`);
* `.init_refines`: `ObjectInitRefines` of the initializer at the source runs
  `EndToEnd.ClosedInitRun` of its body (`EndToEnd.ObjectInitRefines.of_callRefines`, with the
  check `EndToEnd.constructorsCheck` of the body by the kernel);
* `f.certified.refines_cold_closed`: the cold claim at that initializer and those source runs, with
  the premises on the stored value of the cell left;
* `f.certified.refines_initial_closed` (`Once.addObjectInitialClaim`): that claim from the initial
  memory of the program at every stored object (`EndToEnd.OnceObjectInitialRefines`), with no
  premise, by the kernel's check `OnceStatics.cellsDefinedCheck` of the slot and the cell.

This holds for every closed term whose body the line route and the body validation take and
`constructorsCheck` accepts; the pinned test is an example. A closed term whose body is a small
`Int` literal takes `Once.intInitRefines` instead (`Tactic.Certify.OnceInitInt`).
-/

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The declarations of the initializer of the closed term `c` under `scope.certified`, at the C
definition `index` of `evaluation` (of the record `recordE`, the evaluation `evaluationE`, its
facts `validE` and checks `checksE`, the source identifiers `bits` with their equation `bitsEq`;
`inline` under `Config.lp64InlineClosure`): `input`, `ready` (`Closing.Input.LineCalleeReady`),
`body_ready` (the body certified over the generated callee of the line route at
`EndToEnd.dispatcher`, under `BodyProfile.dispatcher`, with no call target) and `refines`
(`CallRefines`, `Closing.Input.LineCalleeReady.callRefines`); then `init_refines`,
`ObjectInitRefines` of the function of `input` at the source runs `ClosedInitRun` of its
declaration and body, at the IR type `type`, by `ObjectInitRefines.of_callRefines` (the lists of
parameters, the emission of `type` and `constructorsCheck [] [] code` by `Eq.refl`). It returns the
function of `input`, the source runs, the proof `init_refines` and the kernel's cost. An error when
`c` has parameters, its body is not built from constructors only (`constructorsCheck`) or a check
fails. -/
def Once.objectInitRefines (c scope : Name) (evaluation : Evaluation) (index : Nat)
    (recordE evaluationE validE checksE bits bitsEq : Expr) (inline : Bool) (type : Expr) :
    Elab.Term.TermElabM (Expr × Expr × Expr × KernelCost) := do
  let mut kernel : KernelCost := {}
  let add (total cost : KernelCost) : KernelCost :=
    { heartbeats := total.heartbeats + cost.heartbeats,
      milliseconds := total.milliseconds + cost.milliseconds }
  let some definition := evaluation.definitions[index]? | throwError "no definition {index}"
  unless definition.declaration.params.isEmpty do throwError "{c} has parameters"
  let .code code := definition.declaration.value | throwError "{c} has no body"
  unless constructorsCheck [] [] code do
    throwError "the body of {c} is not built from constructors only (constructorsCheck)"
  let ns := scope ++ `certified
  let inputE := mkConst (ns ++ `input)
  addDefinition (ns ++ `input) (mkConst ``Closing.Input)
    (← callsInputOf recordE evaluationE validE checksE index inline)
    s!"The C definition of the closed term `{c}`, the initializer of its once cell: the input \
      of the call route."
  let programE := mkApp (mkConst ``Closing.Input.program) inputE
  let functionE := mkApp (mkConst ``Closing.Input.function) inputE
  let declarationE := mkApp (mkConst ``Closing.Input.declaration) inputE
  let codeE := mkApp (mkConst ``Closing.Input.code) inputE
  let readyE := mkConst (ns ++ `ready)
  kernel := add kernel <| ← addTheorem (ns ++ `ready)
    (mkApp (mkConst ``Closing.Input.LineCalleeReady) inputE)
    (mkAppN (mkConst ``Closing.Input.of_lineCalleeCheck_of_evaluation_eq)
      #[inputE, bits, bitsEq,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
    s!"The facts of the line callee route at `{ns ++ `input}`, by the kernel's check."
  let declarations ← mkListLit
    (mkApp (mkConst ``Lean.Compiler.LCNF.Decl) (mkConst ``Lean.Compiler.LCNF.Purity.impure))
    [declarationE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
  let functionsE := mkApp (mkConst ``Closing.Input.functions) inputE
  let calleeE ← Module.generatedCalleeE true inputE readyE programE runtimeE
  let profileE ← Once.profileInline inputE (← Module.profileAtInput inputE
    (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE))
  let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
    (mkApp (mkConst ``List.nil [.zero]) targetType)
  let searchContext : Body.SearchContext :=
    { profile := profileE, module := moduleE, P := declarations, callee := calleeE,
      targetNames := #[], checkNodes := false }
  let (witness, holes) ← (Body.search searchContext codeE).run #[]
  unless holes.isEmpty do
    throwError "the witness {Body.witnessFormat witness} of {c} has holes"
  let witnessE ← Body.witnessExpr witness
  let valid ← mkAppM ``BodyModule.validate
    #[profileE, moduleE, declarations, calleeE, witnessE, codeE]
  let bodyType ← mkAppM ``CalleeBodyReady
    #[mkApp (mkConst ``Closing.Input.programCertificate) inputE, programE, runtimeE,
      mkConst ``EndToEnd.dispatcherIds, declarations, primitivesE, functionsE, calleeE, codeE]
  let goal ← mkFreshExprMVar bodyType
  Body.applyWith goal.mvarId! ``BodyModule.validate_sound
    #[← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (← mkEq valid (mkConst ``Bool.true))]
  kernel := add kernel <| ← addTheorem (ns ++ `body_ready) bodyType (← instantiateMVars goal)
    s!"The body of `{c}` is certified over the generated callee of the line route with no call \
      target (witness {Body.witnessFormat witness}), one kernel evaluation of \
      `BodyModule.validate`."
  let refinesE := mkApp3 (mkConst ``Closing.Input.LineCalleeReady.callRefines) inputE readyE
    (mkConst (ns ++ `body_ready))
  kernel := add kernel <| ← addTheorem (ns ++ `refines) (← inferType refinesE) refinesE
    s!"The Clight function `{ns ++ `input}.function` refines the body of `{c}` \
      (`CallRefines`, from `{ns ++ `ready}` and `{ns ++ `body_ready}`)."
  let head := mkConst ``ObjectInitRefines.of_callRefines
  let parameters ← mkEqRefl (mkApp (mkConst ``Clight.Function.parameters) functionE)
  let noParams ← mkEqRefl (← mkAppM ``Array.toList
    #[mkApp2 (mkConst ``Lean.Compiler.LCNF.Signature.params) (mkConst ``Purity.impure)
      (mkApp2 (mkConst ``Lean.Compiler.LCNF.Decl.toSignature) (mkConst ``Purity.impure)
        declarationE)])
  let object ← Once.okRefl (mkApp (mkConst ``EmitC.Direct.ofImpureType) type)
    (mkConst ``EmitC.Surface.CType.leanObjectPointer)
  let built := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let arguments := #[programE, functionE, declarationE, codeE, type, parameters, noParams,
    mkConst (ns ++ `refines), object, built]
  let initRefinesE := mkAppN head arguments
  let runE := mkApp2 (mkConst ``ClosedInitRun) declarationE codeE
  kernel := add kernel <| ← addTheorem (ns ++ `init_refines) (← inferType initRefinesE)
    initRefinesE
    s!"The initializer `{ns ++ `input}.function` of the once cell of `{c}` refines the source \
      runs of the body of `{c}` (`EndToEnd.ObjectInitRefines` at `EndToEnd.ClosedInitRun`): its \
      body is built from constructors only (`EndToEnd.constructorsCheck`, by the kernel)."
  return (functionE, runE, mkConst (ns ++ `init_refines), kernel)

/-- The claim `ns.refines_initial_closed` of `f` from its claim `ns.refines_cold_closed` at the
object once read of the closed term `c`: `EndToEnd.OnceObjectInitialRefines`, the cold claim from
the initial memory of the program at every stored object of the IR type of the read, with no
premise, by `EndToEnd.OnceObjectInitialRefines.of_cold` with the kernel's check
`OnceStatics.cellsDefinedCheck` of the slot and the cell of `c` at the 64-bit chunk (by
`Eq.refl true`). The kernel's cost; an error when `ns.refines_cold_closed` is no such claim or the
check fails. -/
def Once.addObjectInitialClaim (ns f c : Name) : MetaM KernelCost := do
  let closed := ns ++ `refines_cold_closed
  let info ← getConstInfo closed
  forallTelescope info.type fun xs body => do
    let #[_, typed, _] := xs | throwError "{closed} has no three premises"
    unless body.isAppOfArity ``OnceCellsCallRefines 6 do
      throwError "the statement of {closed} is no OnceCellsCallRefines"
    let arguments := body.getAppArgs
    let statics := arguments[1]!
    unless statics.isAppOfArity ``OnceStatics.mk 2 do
      throwError "the table of {closed} is no OnceStatics.mk"
    let cells := statics.getArg! 0
    unless cells.isAppOfArity ``List.cons 3 && (cells.getArg! 2).isAppOf ``List.nil do
      throwError "the table of {closed} has no single cell"
    let typedType ← inferType typed
    unless typedType.isAppOfArity ``GeneratedValueType 2 do
      throwError "the second premise of {closed} is no GeneratedValueType"
    let parts := #[cells.getArg! 1, typedType.getArg! 1, arguments[2]!, arguments[3]!,
      arguments[4]!, arguments[5]!]
    if parts.any (·.hasFVar) then
      throwError "the claim {closed} depends on the stored value beyond the value of {c}"
    let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    addTheorem (ns ++ `refines_initial_closed)
      (mkAppN (mkConst ``OnceObjectInitialRefines) (#[arguments[0]!] ++ parts))
      (mkAppN (mkConst ``OnceObjectInitialRefines.of_cold)
        (#[mkConst (ns ++ `input)] ++ parts ++ #[refl, mkConst closed]))
      s!"The claim `{closed}` of `{f}` from the initial memory of the program, with no premise \
        (`EndToEnd.OnceObjectInitialRefines`): at every map of names to source values whose value \
        at `{c}` is an object of its IR type, the program has an initial memory in which the once \
        cell of `{c}` is cold or warm with every source cell empty, and \
        `EndToEnd.OnceCellsCallRefines` holds; by the kernel's check \
        `OnceStatics.cellsDefinedCheck` of the slot and the cell of `{c}`."

/-- The claim `ns.refines_cold_closed` of `f`, whose body starts with the object once read of the
closed term `c` (`reads = [c]`), from its cold claim `ns.refines_cold` (`OnceCellsCallRefines`
under the premise `ObjectInitRefines`, `Once.refinesObjectColdClaim`): the cold claim at the
initializer of `c` and the source runs of its body (`Once.objectInitRefines`, or
`Once.intInitRefines` when the body is a small `Int` literal, `Once.intLiteralAt?`; under
`ns.init.<c>.certified.*` at the last component `<c>` of `c`), with the lookup of the initializer by
`Eq.refl`; the premises on the stored value of `c` stay. Then `ns.refines_initial_closed` from it
(`Once.addObjectInitialClaim`), unless that step fails (the trace class `CertiLean.kernel`
prints the reason). The kernel's cost, or the zero cost with
the environment of before when `ns.refines_cold` is no such claim, a step fails or an error stops
the attempt (the trace class `CertiLean.kernel` prints the reason). -/
def Once.addObjectInitClaim (configName : Name) (evaluation : Evaluation)
    (recordE evaluationE validE checksE : Expr) (ns f : Name) (reads : List Name) :
    Elab.Term.TermElabM KernelCost := do
  let [c] := reads | return {}
  let env ← getEnv
  let cold := ns ++ `refines_cold
  unless Once.objectCold env cold do return {}
  let some coldInfo := env.find? cold | return {}
  let attempt : Elab.Term.TermElabM KernelCost := do
    let some index := evaluation.definitions.findIdx? (·.declaration.name == c)
      | throwError "no C definition of {c}"
    let (bits, bitsEq) ← Quote.unquoteSourceIdentifiers (← getConstInfo (ns ++ `evaluation)).value!
    let scope := ns ++ `init ++ .mkSimple (c.componentsRev.head?.map toString |>.getD "")
    let type ← forallTelescope coldInfo.type fun xs _ => do
      let some last := xs.back? | throwError "{cold} has no premise"
      let premise ← inferType last
      unless premise.isAppOfArity ``ObjectInitRefines 4 do
        throwError "the last premise of {cold} is no ObjectInitRefines"
      let type := premise.getArg! 3
      if type.hasFVar then throwError "the IR type of the read of {c} depends on a premise"
      return type
    let (functionE, runE, initRefinesE, kernel) ←
      if let some n := Once.intLiteralAt? evaluation index then
        Once.intInitRefines c scope configName evaluation index recordE evaluationE validE
          checksE type n
      else
        Once.objectInitRefines c scope evaluation index recordE evaluationE validE checksE bits
          bitsEq (configName == ``Config.lp64InlineClosure) type
    let head := mkConst cold
    forallBoundedTelescope coldInfo.type (some 3) fun xs _ => do
      let arguments := xs.push functionE
      let .forallE _ defined _ _ ← whnfR (← Meta.instantiateForall coldInfo.type arguments)
        | throwError "{cold} has no premise on the lookup of the initializer"
      let arguments := arguments ++ #[← mkEqRefl defined.appArg!, runE, initRefinesE]
      let value := mkAppN head arguments
      let statement ← mkForallFVars xs (← Core.betaReduce (← inferType value))
      let claimKernel ← addTheorem (ns ++ `refines_cold_closed) statement
        (← mkLambdaFVars xs value)
        s!"The cold claim `{cold}` of `{f}` at the initializer of the once cell of `{c}` and the \
          source runs of its body (`EndToEnd.ClosedInitRun`), with the premise \
          `EndToEnd.ObjectInitRefines` of the initializer discharged \
          (`{scope ++ `certified ++ `init_refines}`): at every map of names to source values \
          whose value at `{c}` is an object of its IR type, `EndToEnd.OnceCellsCallRefines`."
      let initialKernel ← tryCatchRuntimeEx (Once.addObjectInitialClaim ns f c) fun e => do
        trace[CertiLean.kernel] "no {ns ++ `refines_initial_closed}: {e.toMessageData}"
        return {}
      return { heartbeats := kernel.heartbeats + claimKernel.heartbeats +
                 initialKernel.heartbeats,
               milliseconds := kernel.milliseconds + claimKernel.milliseconds +
                 initialKernel.milliseconds }
  tryCatchRuntimeEx attempt fun e => do
    setEnv env
    trace[CertiLean.kernel] "no {ns ++ `refines_cold_closed}: {e.toMessageData}"
    return {}

end CertiLean.Tactic.Certify
