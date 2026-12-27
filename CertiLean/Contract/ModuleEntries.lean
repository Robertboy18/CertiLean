/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Contract.Knot

/-! # Closing a module proof at a selected function -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete

/-- Close the induction over calls once, then run a selected member from
its non-void arguments. Binding the parameters uses the same local writes
before and after installing the module's call relation. -/
theorem closeModuleEntries
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result)
        P functions primitives.call)
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length)
    (bodies :
      BodiesRefineOnEntries pre good program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (value : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ args state entry result final,
      ParametersTyped d.params.toList args →
      pre d.name args state →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) d.params.toList args
        (Source.Model.enter state) = some entry →
      Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entry code
        (.returned result final) →
      ClightCallRunAt good program runtime projectionIds function (GeneratedValueType · d.type)
        (nonvoidEntries d.params.toList args) state (Source.Model.leave state final) result := by
  have entries := callsRefineEntriesOn_closeCalls primitiveRuns length bodies
  intro args state entry result final typed ready bound execution
  exact bodies (primitives.closeCalls P).call (fun _ _ _ _ _ call => call)
    (CallsRefineOn.ofEntries length entries) entries d member code value function mapped
    args state entry result final typed ready
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
      (primitives.closeCalls P).call _ _ _).symm.trans bound) execution

end CertiLean.CompCert.V318.Concrete.Runtime
