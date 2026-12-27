/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Reads

/-!
# Generated-local reads from a checked binding

* `Runtime.State.read_write_unbound`: in a state that binds no local, a local that reads a value
  after one write is the written local, and the value is the written one.
* `AllocationCapturedLocalRead.ofOrigin`: for every checked binding `origin` of a source variable
  (a `LocalBindingOrigin`), block `block` of its generated local, related C value and evaluation
  of the local, the captured read of the variable at that value.
* `ScopedCapturedReadBoundary.ofOrigin`: for every source state that binds only that variable,
  the read boundary of every scope at that state.

All three hold for all programs and every runtime interface.
-/

@[expose] public section

/--
In a source state `state` that binds no local (`unbound`), a local `fvarId` that reads `read` after
`written` is written with `value` is `written`, and `read` is `value`.
-/
theorem CertiLean.Runtime.State.read_write_unbound {state : CertiLean.Runtime.State}
    (unbound : ∀ fvarId, state.read fvarId = none) {written fvarId : Lean.FVarId}
    {value read : CertiLean.Runtime.Value}
    (readSome : (state.write written value).read fvarId = some read) :
    fvarId = written ∧ read = value := by
  rw [CertiLean.Runtime.State.read_write] at readSome
  split at readSome
  · next same =>
      refine ⟨?_, (Option.some.inj readSome).symm⟩
      cases fvarId
      cases written
      exact congrArg Lean.FVarId.mk same
  · rw [unbound] at readSome
    cases readSome

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
The captured read of the source variable `fvarId` through its checked binding `origin`: for every
program, runtime interface, generated locals and temporaries, allocation world and memory, block
`block` that the locals give the binding's identifier and type, C value `targetValue` related to
`sourceValue`, cast at the binding's type when the variable is a `lean_object *`, and evaluation
of the binding's local expression to `targetValue`.
-/
def AllocationCapturedLocalRead.ofOrigin
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {fvarId : Lean.FVarId}
    (origin : LocalBindingOrigin directContext LP64ClightContext.context loweringState fvarId)
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceValue : Runtime.Value}
    {targetValue : Value}
    {block : Block}
    (lookup : targetLocals origin.binding.identifier = some (block, origin.binding.type))
    (related : allocation.ValueRelation sourceValue targetValue)
    (casted :
      origin.sourceSurfaceType = .leanObjectPointer →
        ClightSemantics.CastedValue (clightModel program runtime) origin.binding.type
          targetValue)
    (evaluation :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals targetTemps memory
        (ToClight.decayArray (ToClight.localExpr origin.binding)) targetValue) :
    AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
      targetTemps allocation memory fvarId sourceValue where
  sourceName := origin.sourceName
  sourceSurfaceType := origin.sourceSurfaceType
  sourceBinding := origin.binding
  readBlock := block
  targetValue := targetValue
  argumentEmission := origin.localEmission
  sourceBindingLookup := origin.bindingLookup
  sourceTypeTranslation := origin.typeTranslation
  sourceKind := origin.variableKind
  sourceLocalLookup := lookup
  valueRelated := related
  targetObjectCasted := casted
  evaluation := evaluation

/--
The read boundary of a source state `source` that binds only the variable `fvarId`, to
`sourceValue` (`read`), for every scope: the read `AllocationCapturedLocalRead.ofOrigin` of the
variable through its checked binding `origin` at the C value `targetValue`.
-/
def ScopedCapturedReadBoundary.ofOrigin
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {fvarId : Lean.FVarId}
    (origin : LocalBindingOrigin directContext LP64ClightContext.context loweringState fvarId)
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {source : Runtime.State}
    {sourceValue : Runtime.Value}
    {targetValue : Value}
    {block : Block}
    (read :
      ∀ {readId : Lean.FVarId} {value : Runtime.Value},
        source.read readId = some value → readId = fvarId ∧ value = sourceValue)
    (lookup : targetLocals origin.binding.identifier = some (block, origin.binding.type))
    (related : allocation.ValueRelation sourceValue targetValue)
    (casted :
      origin.sourceSurfaceType = .leanObjectPointer →
        ClightSemantics.CastedValue (clightModel program runtime) origin.binding.type
          targetValue)
    (evaluation :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals targetTemps memory
        (ToClight.decayArray (ToClight.localExpr origin.binding)) targetValue) :
    ScopedCapturedReadBoundary program runtime directContext scope loweringState targetLocals
      targetTemps allocation memory source where
  capture _ sourceRead := by
    obtain ⟨rfl, rfl⟩ := read sourceRead
    exact AllocationCapturedLocalRead.ofOrigin origin lookup related casted evaluation

end CertiLean.CompCert.V318.Concrete.Runtime
