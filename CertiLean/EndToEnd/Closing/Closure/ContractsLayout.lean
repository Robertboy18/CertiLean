/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ContractsReached
public import CertiLean.EndToEnd.Closing.Closure.RootsReached

/-!
# The closure claim with contract calls at arguments laid out from the initial memory

The closure claim with contract calls at reached memories
(`ModuleEntryClosureContractsReachedRefines`) takes `ArgumentsReady` on its kept arguments. When
the kept arguments are the values of a layout of argument trees that fit, built by emitted
constructor and closure allocations from the initial memory of the program (`InitialLayout`),
that premise is proved (`InitialLayout.argumentsReady`):

* `ModuleEntryClosureContractsLayoutRefines`: the claim at reached memories, and, at every source
  run of the body that meets the tag, sharing, spine and typing premises on its arguments and
  whose kept arguments are the values of such a layout, the call from every memory reached with
  the source state of that layout (`ClosureContractsReachedRun`), with no premise on the kept
  arguments, and the same call with no spine premise when the argument of each spine parameter is
  the value of a spine tree of that layout (`ParametersSpineTrees`);
* `ModuleEntryClosureContractsReachedRefines.layoutRefines`: the claim at reached memories gives
  it, for every program, runtime map, function and body;
* `ModuleEntryClosureContractsLayoutRefines.nilRun`: with no spine parameter the run at a layout
  has no spine premise either.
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

/--
`ModuleEntryClosureContractsLayoutRefines program runtime projectionIds globals P function
declaration body code keep tagged shared spines room closures applyClosure`: the closure claim
with contract calls at reached memories (`ModuleEntryClosureContractsReachedRefines`), and, at
every source run of `body` that meets the tag, sharing, spine and typing premises on its arguments
and whose kept arguments are the values of a layout of argument trees that fit from the program's
initial memory (`InitialLayout`), the Clight call of `function` from every memory reached with the
source state of that layout (`ClosureContractsReachedRun`), with no premise on the kept arguments;
and the same call with no spine premise when the argument of each spine parameter is the value of a
spine tree of that layout (`ParametersSpineTrees`).
-/
def ModuleEntryClosureContractsLayoutRefines (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (body : Code .impure) (code : Name → Value) (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureContractsReachedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure ∧
    (∀ (trees : List CertiLean.Runtime.ArgumentTree), (∀ tree ∈ trees, tree.Fits closures) →
    ∀ state values, InitialLayout program trees state values →
    ∀ arguments entryState result bodyState,
      keptArguments keep declaration.params.toList arguments = values →
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersSpines spines state declaration.params.toList arguments →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureContractsReachedRun program runtime projectionIds code function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result) ∧
    ∀ (trees : List CertiLean.Runtime.ArgumentTree), (∀ tree ∈ trees, tree.Fits closures) →
    ∀ state values, InitialLayout program trees state values →
    ∀ arguments entryState result bodyState,
      keptArguments keep declaration.params.toList arguments = values →
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersSpineTrees spines trees values declaration.params.toList arguments →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureContractsReachedRun program runtime projectionIds code function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result

section Claims

variable {program : CheckedProgram}
  {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {spines : List (FVarId × List Nat)} {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **The closure claim with contract calls at laid-out arguments.** Every closure claim with
contract calls at reached memories gives the claim at kept arguments laid out from the initial
memory, with no `ArgumentsReady` premise there, by `InitialLayout.argumentsReady`, and with no
`ParametersSpines` premise at spine trees of the layout, by `InitialLayout.parametersSpines`. For
every program, runtime map, function and body. -/
theorem ModuleEntryClosureContractsReachedRefines.layoutRefines
    (refines : ModuleEntryClosureContractsReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared spines room closures applyClosure) :
    ModuleEntryClosureContractsLayoutRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure :=
  ⟨refines, fun _ fits _ _ layout _ _ _ _ kept tags sharedValues spined typed bound execution =>
    refines.2 _ _ _ _ _ (kept ▸ layout.argumentsReady fits) tags sharedValues spined typed bound
      execution,
    fun _ fits _ _ layout _ _ _ _ kept tags sharedValues spined typed bound execution =>
      refines.2 _ _ _ _ _ (kept ▸ layout.argumentsReady fits) tags sharedValues
        (layout.parametersSpines spined) typed bound execution⟩

/-- **With no spine parameter the run at a layout has no spine premise.** At `spines = []`,
`ParametersSpines []` holds of all arguments, so the claim at laid-out arguments runs from the
tag, sharing and typing premises alone. For every program, runtime map, function and body. -/
theorem ModuleEntryClosureContractsLayoutRefines.nilRun
    (refines : ModuleEntryClosureContractsLayoutRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared [] room closures applyClosure)
    {trees : List CertiLean.Runtime.ArgumentTree} (fits : ∀ tree ∈ trees, tree.Fits closures)
    {state : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (layout : InitialLayout program trees state values)
    {arguments : List CertiLean.Runtime.Value} {entryState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {bodyState : CertiLean.Runtime.State}
    (kept : keptArguments keep declaration.params.toList arguments = values)
    (tags : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues :
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState body (.returned result bodyState)) :
    ClosureContractsReachedRun program runtime projectionIds code function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result :=
  refines.2.1 trees fits state values layout arguments entryState result bodyState kept tags
    sharedValues (fun _ _ _ _ member => nomatch member) typed bound execution

end Claims

end CertiLean.EndToEnd
