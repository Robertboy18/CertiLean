/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Contract.Scalar.Export
public import CertiLean.Simulation.Concrete.Call.External
public import CertiLean.Simulation.Concrete.Call.Header

/-!
# Simulation of the exported functions on scalars

A call of an exported function on scalars (`Source.Model.ScalarOp`) touches neither memory nor
state. So one theorem, `run`, covers all of them, at every invariant of the world and in every
runtime with their contracts.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.ScalarExport

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (ScalarOp)

/-- **The call of an exported function refines its source step**, at every invariant `good` and in
every runtime with the contracts of the exported functions. -/
theorem run {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers} {parameterTypes : List Clight.CType}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {op : ScalarOp}
    (includes : ContractLayer.IncludesOf Contract.ScalarExport.entries runtime ghost)
    (step : op.Step arguments state finalState result) (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds (Contract.ScalarExport.entry op).external
      parameterTypes resultTyped arguments state finalState result := by
  obtain ⟨rfl, called⟩ := step
  obtain ⟨words, read, called⟩ := Option.bind_eq_some_iff.1 called
  obtain ⟨word, value, rfl⟩ := Option.map_eq_some_iff.1 called
  intro reserved allocation memory targets relation held _ related _
  exact ⟨_, _, memory, allocation,
    includes.exact (List.mem_map_of_mem (ScalarOp.mem_all op))
      ⟨words, word, value, Header.argumentValues_of_words? read related, rfl, rfl⟩,
    .refl _, .refl _ _, relation, held, Header.rowValue_related _ _ _, typed⟩

end CertiLean.Tactic.Header.ScalarExport
