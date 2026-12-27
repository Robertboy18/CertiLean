/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Static.Once
public import CertiLean.Simulation.Concrete.Call.Warm

/-!
# Warm call claims as call contracts

`WarmCallRefines.callRunWarm`: a terminating run of the body of a declaration whose function has
a `WarmCallRefines` claim under `premise` gives a `ClightCallRunWarm premise` of the function from
the entry state to the state the run leaves, with a result of the generated type of the result
type of the declaration.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- A `WarmCallRefines` claim under `premise` and a terminating run of `code` entered with
arguments of the parameter types of `declaration` give a `ClightCallRunWarm premise` of `function`
in `clightModel program (dispatcher program)` at `dispatcherIds`, from `state` to
`Source.Model.leave state bodyState` with `result` of the generated type of the result type of
`declaration`. -/
theorem WarmCallRefines.callRunWarm {program : CheckedProgram}
    {stored : Name → Option SourceValue}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (refines : WarmCallRefines program stored premise function declaration code)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound :
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells stored).closeCalls [declaration]))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (run :
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells stored).closeCalls [declaration]))
          .empty entryState code (.returned result bodyState)) :
    ClightCallRunWarm premise program (dispatcher program) dispatcherIds function
      (fun value => GeneratedValueType value declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation warm valid related casted =>
    refines arguments state entryState result bodyState typed bound run reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation valid warm
      related casted

end CertiLean.EndToEnd
