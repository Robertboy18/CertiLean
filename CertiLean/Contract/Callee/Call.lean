/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Module

/-!
# A contract callee as a call target of its callers

The contract module route (`Contract/Module.lean`) states the refinement of a declaration
`g` of a module `Q` whose body calls the contract registry (`ContractModuleCallRefinesTied`): every
terminating run of the body of `g` in the model with the calls of `Q` closed is a
`ClightCallRunAt (MpzTied …)` of its Clight function under the contracts. This module turns that
claim into the premise that the call steps of a caller read, for every program, every module `P`
of the caller that has no declaration named `g`, and every entry world and heap:

* `calleeCalls Q g code`: the source calls of `g` that run its body `code` in the model with the
  calls of `Q` closed, from the frame `Source.Model.enter` of the caller's state to the state
  `Source.Model.leave` of the caller's state and the body's final state;
* `ContractModuleCallRefinesTied.callsRefineAt`: these calls refine (`CallsRefineAt`) at the
  function map that sends the name of `g` to its Clight function, under the invariant
  `MpzTied` of the contract route and its runtime `ContractLayer.extend`.

A caller whose source model answers the calls of `g` by `calleeCalls Q g code` (its primitives
with this call relation joined) takes `g` as a call target by `CallsRefineAt.or`, as it takes the
primitive calls.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- The source calls of the declaration `g` of the module `Q` with the body `code`: a call of the
name of `g` with argument values of its parameter types whose body run, bound in the frame
`Source.Model.enter state` in the model with the calls of `Q` closed, returns `result` in a final
state `bodyState`, and whose state after the call is `Source.Model.leave state bodyState`. -/
def calleeCalls (Q : List (Decl .impure)) (g : Decl .impure) (code : Code .impure)
    (name : Name) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  name = g.name ∧ ParametersTyped g.params.toList arguments ∧
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls Q)) g.params.toList
          arguments (Source.Model.enter state) = some entryState ∧
        Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls Q)) .empty entryState code
          (.returned result bodyState) ∧
        finalState = Source.Model.leave state bodyState

/-- **A contract callee composes into every caller.** If the Clight function `function` refines
the body `code` of the declaration `g` of the module `Q` under the contracts
(`ContractModuleCallRefinesTied`), then for every entry world `entry` and entry heap `entryHeap`
and every module `P` with no declaration named `g`, the calls of `g` (`calleeCalls Q g code`)
refine at the function map that sends the name of `g` to `function` and no other name to a
function, under `MpzTied (MpzGhost.withWord entry entryHeap) entry` in
`clightModel program (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap))`: each
keeps every local read of the caller and is a `ClightCallRunAt` of `function`. -/
theorem ContractModuleCallRefinesTied.callsRefineAt
    {program : CheckedProgram} {runtime : CompCert.V318.Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {Q P : List (Decl .impure)}
    {function : Clight.Function} {g : Decl .impure} {code : Code .impure}
    (refines : ContractModuleCallRefinesTied program runtime projectionIds Q function g code)
    (outside : ∀ d ∈ P, d.name ≠ g.name)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
      (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)) projectionIds P
      (fun name => if name = g.name then some function else none) (calleeCalls Q g code) := by
  rintro name arguments state finalState result
    ⟨-, rfl, typed, entryState, bodyState, bound, run, rfl⟩ mapped found
  simp only [↓reduceIte, Option.some.injEq] at found
  subst found
  exact ⟨fun _ => rfl, (refines entry entryHeap arguments state entryState result bodyState typed
    bound run).mono fun _ ⟨d, member, named⟩ => absurd named (outside d member)⟩

end CertiLean.EndToEnd
