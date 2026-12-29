/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Closure.Application

/-! # A callee returning an object from the entry world

After a computation that preserves the existing blocks, every represented
argument is still represented in the resulting world. This permits the
callee to return a pointer to a closure among its arguments.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.EmitC

/-- A computing callee can return a value related in the entry world.
The actual world extension transports the result to the final world. -/
theorem CalleesRunWith.of_computesAtEntry {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (quiet : ∀ external vs m trace value done,
      (clightModel program base).externalCall external vs m trace value done →
        trace = (clightModel program base).emptyTrace)
    (computes : ∀ name xs s t result, call name xs s t result →
      t = s ∧ ∃ function,
        (clightModel program base).findFunction (code name) = some (.internal function) ∧
        ClightSemantics.functionType function =
          ClosureApplicationRuntimeLayer.calleeFunctionType xs.length ∧
        ∀ (a : BlockAllocation) vs, a.ArgumentsRelation xs vs →
          ∃ v, CertiLean.Runtime.Header.Inline.Computes program base function vs v ∧
          a.ValueRelation result v)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise) :
    CalleesRunWith program base ids code call extra := by
  intro name xs s t result called
  obtain ⟨rfl, function, find, type, run⟩ := computes _ _ _ _ _ called
  refine ⟨function, find, type, ?_⟩
  intro reserved a m vs rel counts closures held valid args
  obtain ⟨v, computes, value⟩ := run a vs args
  obtain ⟨done, kept, steps⟩ := computes m
  obtain ⟨traces, steps⟩ := steps .stop
  obtain ⟨world, ext, _, post⟩ := rel.preserveTarget kept
  exact ⟨v, done, world, traces, steps, steps.traces_empty_of_quiet quiet, ext,
    kept.preservesReservedBlocks valid, post, counts.preserveTarget rel ext kept,
    EmbeddedClosureHeapRelation.keepsPreserveTarget code rel ext kept closures,
    fun p hp => preserves p hp rel ext kept (held p hp), value.transport ext⟩

end CertiLean.CompCert.V318.Concrete.Runtime
