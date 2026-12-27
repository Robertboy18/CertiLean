/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Callee.Caller
public import CertiLean.Simulation.Concrete.Body.Validate
public import CertiLean.Simulation.Concrete.Heap.Counted.ExternalUnion

/-!
# The profile of the callers of a table of contract callees

`BodyProfile.withRows profile Q table named array`: the profile `profile` over the primitives with
the calls of the table (`EndToEnd.CalleeRow.withCalls`), with the result types of the table
(`rowResults`, from `EndToEnd.CalleeRow.moduleResultTyped`). Every fact of `profile` that does
not read the call relation is kept; `externCalls` (every call is a modeled extern step) is
dropped, since a call of the table is not one.

`ContractModuleCallRefinesOver.externalUnion`: the claim of the contract module route over a
runtime `base` is one over `base` with any added external calls (the contract layer over the
union includes the contract layer over `base`). So a caller certified at the contract runtime of
its program and rows certified at a runtime with more contracts, such as the Nat arithmetic
contracts `NatArithRun.extend`, meet at one runtime.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.EndToEnd

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : EmitC.ProjectionHeaderClight.Identifiers}
  {runtimeHeader : EmitC.Program.HeaderBoundary} {primitives : CertiLean.Runtime.Primitives}

/-- The profile `profile` over `CalleeRow.withCalls Q table primitives`, with the result types of
the table: no call of `primitives` names a row (`named`) and no operation of the `Array` table
has the name of a row (`array`). -/
def BodyProfile.withRows
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (Q : List (Decl .impure)) (table : List CalleeRow)
    (named : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → CalleeRow.find table name = none)
    (array : ∀ row ∈ table,
      row.decl.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name) :
    BodyProfile program runtime projectionIds runtimeHeader (CalleeRow.withCalls Q table primitives)
    where
  literal := profile.literal
  boxing := profile.boxing.map fun refinement => ⟨⟨refinement.down.box, refinement.down.unbox⟩⟩
  littleEndian := profile.littleEndian
  boxHeader := profile.boxHeader
  literalHeader := profile.literalHeader
  scalarBoxHeader := profile.scalarBoxHeader
  setterHeader := profile.setterHeader
  unreachableHeader := profile.unreachableHeader
  scalarBoxingLayer := profile.scalarBoxingLayer
  constructorLayer := profile.constructorLayer
  projectionHeader := profile.projectionHeader
  emittedProgram := profile.emittedProgram
  composites := profile.composites
  decrement := profile.decrement.map fun refinement =>
    ⟨⟨refinement.down.decrement, refinement.down.delete⟩⟩
  setterLayer := profile.setterLayer
  setters := profile.setters
  counts := profile.counts
  closure := profile.closure
  partialApplications := profile.partialApplications
  arrayCallees := profile.arrayCallees
  rowResults := some ⟨table.map CalleeRow.decl, ⟨CalleeRow.moduleResultTyped named array⟩⟩
  decrementHeader := profile.decrementHeader

open CertiLean.CompCert.V318 in
/-- The claim of the contract module route over `base` is one over `base` with the external calls
`added ghost` at every ghost: every external call of `ContractLayer.extend (base ghost) ghost` is
one of `ContractLayer.extend (externalUnion (base ghost) (added ghost)) ghost`
(`ClightCallRunBetween.withExternalCall`). -/
theorem ContractModuleCallRefinesOver.externalUnion
    {base : MpzGhost → Runtime.Interface} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines :
      ContractModuleCallRefinesOver base program projectionIds P function declaration code)
    (added :
      ∀ ghost : MpzGhost, Clight.ExternalFunction → List Value → Memory.State →
        (base ghost).Trace → Value → Memory.State → Prop) :
    ContractModuleCallRefinesOver
      (fun ghost => CompCert.V318.Concrete.Runtime.externalUnion (base ghost) (added ghost))
      program projectionIds P function declaration code := by
  intro entry entryHeap arguments state entryState result bodyState typed bound exec
  exact (refines entry entryHeap arguments state entryState result bodyState typed bound
    exec).withExternalCall
      (ContractLayer.extend
        (CompCert.V318.Concrete.Runtime.externalUnion (base (MpzGhost.withWord entry entryHeap))
          (added (MpzGhost.withWord entry entryHeap)))
        (MpzGhost.withWord entry entryHeap)).externalCall
      (fun call => match call with
        | .inl call => .inl (.inl call)
        | .inr (.entry member external_eq trace_eq rule) =>
            .inr (.entry member external_eq trace_eq rule))

end CertiLean.CompCert.V318.Concrete.Runtime
