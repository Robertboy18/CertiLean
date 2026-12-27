/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.StaticsReached
public import CertiLean.Simulation.Concrete.Heap.PersistentReadModule

/-!
# The claim of the read routes at memories reached from an initial world with statics

The claim of the read routes, `ReadCallRefines`
(`Simulation/Concrete/Heap/PersistentReadModule.lean`), gives every closed call the outcome
`CoveredCallAbove above`: the top-level counted call of the generated function from every caller
memory at reserved blocks that is related to the source state, has its counts with room for
increments by the entry headroom (`CountsReady`), holds the reserved blocks as valid blocks and
satisfies `above` (`CountedClightCallReturnAt`), with the source invariants at the final state.
This module states the same outcome from every memory reached from an initial world with statics
by emitted closure placements, constructor objects and stores into the reserved blocks
(`EndToEnd.ClosureStaticReached`), where the relation, the counts and the validity hold; only
`above` stays a premise on that memory:

* `CoveredCallReached` and `CoveredCallAbove.staticReached`: the outcome of a covered call with the
  counted call from every reached memory that satisfies `above`
  (`CountedClightCallReturnReached`, by `CountedClightCallReturnAt.staticReachedOf` at the room of
  the entry headroom);
* `ReadCallReached` and `ReadCallRefines.staticReached`: the claim of the read routes with that
  outcome, for every program, runtime, projection identifiers, primitives, module, table, name and
  counted signature.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/-- The outcome of a covered call from the memories reached from an initial world with statics:
`CoveredCallAbove above` with the top-level counted call of the generated function from every
reached memory in which `above` holds (`CountedClightCallReturnReached`, with no premise on the
counts, the relation or the validity of the caller's memory) in place of the one from the caller
worlds with `CountsReady` at the entry headroom and valid reserved blocks, from the arguments of
the non-void parameters (`nonvoidEntries`) as in `CoveredCallAbove`. -/
def CoveredCallReached (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (signature : CountedSignature certified program runtime)
    (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
    ∀ frame : List CertiLean.Runtime.Value,
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      (ParametersTyped signature.callee.declaration.params.toList values →
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallReturnReached above program runtime projectionIds
            signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) headroom
            (nonvoidEntries signature.callee.declaration.params.toList values) state
            finalState result) ∧
      ∀ headroom, CountsFit (headroom + signature.cost) state →
        CertiLean.Runtime.ObjectArgumentsBoxed
          (signature.callee.declaration.params.toList.map fun parameter =>
            Direct.isObjectType parameter.type) values →
        1 + (headroom + signature.cost) < 2 ^ 31 →
        CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
          CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
          finalState.CascadeHeap ∧ CountsFit headroom finalState ∧
          (Direct.isObjectType signature.callee.declaration.type = true →
            ∀ scalar, result ≠ .scalar scalar)

/-- **A covered call from the memories reached from a world with statics.** The outcome
`CoveredCallAbove above` gives `CoveredCallReached above`: its counted call at the entry headroom
`headroom + signature.cost`, which has room (`1 + (headroom + signature.cost) < 2 ^ 31`), runs
from every reached memory in which `above` holds (`CountedClightCallReturnAt.staticReachedOf`:
the reached memory is related to the source state, has the counts and valid reserved blocks); the
source half is unchanged. For every caller premise, signature, arguments, states and result. -/
theorem CoveredCallAbove.staticReached
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signature : CountedSignature certified program runtime}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (covered : CoveredCallAbove above projectionIds signature values state finalState result) :
    CoveredCallReached above projectionIds signature values state finalState result :=
  ⟨covered.1, fun frame entry scope allocated =>
    let call := covered.2 frame entry scope allocated
    ⟨fun typed headroom bounded =>
      (call.1 typed headroom bounded).staticReachedOf bounded fun _ _ _ holds valid =>
        ⟨holds, valid⟩,
      call.2⟩⟩

/-- **The claim of the read routes from the memories reached from an initial world with
statics.** `ReadCallRefines` with the outcome `CoveredCallReached above` in place of
`CoveredCallAbove above`: for the name `name` of the module `P` over `primitives` at the counted
signature `signature`, every closed call of `P` of the name on `values` from a source state
`state`, where every value of the table `pointers` is persistent and no unboxed scalar when
`persistent`, runs the generated function from every memory reached from an initial world with
statics at that source state in which `above` holds. -/
def ReadCallReached (persistent : Bool)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives) (P : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (value : Name → SourceValue) (name : Name)
    (signature : CountedSignature certified program runtime) : Prop :=
  ∀ {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value},
    Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
      Source.Model.leave name values state finalState result →
    (persistent = true → ∀ entry ∈ pointers,
      state.Persistent (value entry.1) ∧ ∀ scalar, value entry.1 ≠ .scalar scalar) →
    CoveredCallReached above projectionIds signature values state finalState result

/-- **Every claim of the read routes holds from the memories reached from a world with
statics.** `ReadCallRefines persistent` gives `ReadCallReached persistent` at the same caller
premise, module, table, name and signature (`CoveredCallAbove.staticReached` at every closed
call). For every program, runtime, projection identifiers and primitives. -/
theorem ReadCallRefines.staticReached {persistent : Bool}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {value : Name → SourceValue} {name : Name}
    {signature : CountedSignature certified program runtime}
    (refines :
      ReadCallRefines persistent above projectionIds primitives P pointers value name signature) :
    ReadCallReached persistent above projectionIds primitives P pointers value name signature :=
  fun call persistentValues => (refines call persistentValues).staticReached

end CertiLean.CompCert.V318.Concrete.Runtime
