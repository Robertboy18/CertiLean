/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Heap.CallRun

/-!
# The counted call runs of a counted module

A `CountedModule` is a module whose counted declarations have `CountedCallRunReady` bodies that
call the counted declarations of the module, themselves included. Its closed calls are
`CountedCallRuns` of its signatures, by two inductions on closed calls
(`Source.closedCall_induction`):

* `CountedModule.callsDropWithin`: the closed calls drop the counts of the caller's heap within
  their entry bounds (`CallsDropWithin`). At a body, the inner calls drop within their bounds by
  the induction hypothesis, so the body keeps `CountsDropWithin` from its entry
  (`CountsDropWithin.bindParams_enter`, `CountedCallRunReady.countsDropWithin`).
* `CountedModule.countedCallReturns`, `CountedModule.countedCallRuns`: the closed calls are
  `CountedClightCallReturn`s at the top level, so `CountedCallRuns`. At a body, the inner calls are
  counted call runs (`run` by the induction hypothesis and `CountedClightCallReturn.callRun`,
  `drops` by `CountedModule.callsDropWithin`), so the body is a counted Clight call at the top
  level (`lower_countedCallClightCallReturn`).

`Heap/ModuleBoundary.lean` gives the closed-call `HeapBoundary` of a `CountedModule`
(`CountedModule.heapBoundary_of_closedCall`), from the shapes that the closed calls keep.

Claim level (1): the source calls are the closed calls of `Source.closedCall` over
`Runtime.model primitives`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap

/--
**The closed calls of a counted module drop counts within their entry bounds (claim level 1).**

For a counted module `P` over `primitives` with signatures `signatures` (`CountedModule`), every
closed call of `P` over `primitives.call` of a name with a signature, on arguments that meet its
parameter floors in the caller's heap, keeps the caller's reads and, at every headroom `h`, from a
caller heap with room for `h + signature.cost` more references, lowers every single-threaded
count of the caller's heap at an address `a` by less than `CountsDropWithin.entryBound … a` and
ends with room for `h` (`CallsDropWithin`, which excludes stuck objects from the counts it
constrains). Without the room the statement is false: an increment can saturate a count to
`RefCount.stuck`.
-/
theorem CountedModule.callsDropWithin
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CountedModule projectionIds primitives P signatures) :
    CallsDropWithin
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures := by
  intro name signature values state finalState result signature_eq meets call
  change Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
    Source.Model.leave name values state finalState result at call
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      ∀ signature : CountedSignature certified program runtime,
        signatures name = some signature →
          ParametersAtLeast signature.floor state.heap signature.callee.declaration.params.toList
            values →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              ∀ headroom, CountsFit (headroom + signature.cost) state →
                CountsDropWithin
                    (CountsDropWithin.entryBound signature.floor
                      signature.callee.declaration.params.toList values)
                    (fun _ => 0) state.heap finalState ∧
                  CountsFit headroom finalState)
    ?_ ?_ call signature signature_eq meets
  · intro name values state finalState result primitive signature signature_eq
    rw [module.primitive _ _ _ _ _ primitive] at signature_eq
    cases signature_eq
  · intro R _ inner d member body value values state entryState result bodyState binding
      execution signature signature_eq meets
    obtain rfl := module.declaration_eq _ signature signature_eq d member rfl
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have entryDrop :
        CountsDropWithin
          (CountsDropWithin.entryBound signature.floor signature.callee.declaration.params.toList
            values)
          signature.floor state.heap entryState :=
      CountsDropWithin.bindParams_enter
        (fun address => CountsDropWithin.one_le_entryBound signature.floor _ values address)
        (fun _ member => CountsDropWithin.le_entryBound signature.floor member) binding
    have calls : CallsDropWithin { primitives with call := R } signatures := by
      intro name signature values state finalState result signature_eq meets call
      exact inner _ _ _ _ _ call signature signature_eq meets
    refine ⟨fun _ => rfl, fun headroom room => ?_⟩
    obtain ⟨finalDrop, finalFits⟩ :=
      ((module.ready _ signature signature_eq headroom).withCall R).countsDropWithin calls
        (CountsAtLeast.bindParams_enter meets binding)
        (room.of_heap_eq (LeanCodegen.Runtime.State.heap_next_of_bindParams binding).1)
        entryDrop execution
    refine ⟨fun address object references lookup single => ?_, finalFits⟩
    obtain ⟨found, laterReferences, foundLookup, foundSingle, lt, -⟩ :=
      finalDrop address object references lookup single
    exact ⟨found, laterReferences, foundLookup, foundSingle, lt,
      fun _ positive => absurd positive (Nat.lt_irrefl 0)⟩

/--
**The closed calls of a counted module return at the top level (claim level 1).**

For a counted module `P` over `primitives` with signatures `signatures` (`CountedModule`), every
closed call of `P` over `primitives.call` of a name with a signature, on arguments of the parameter
types that meet its parameter floors in the caller's heap, keeps the caller's reads and is a
`CountedClightCallReturn` of the generated function of the signature from
`headroom + signature.cost` to `headroom` at every headroom: the call with the continuation `stop`
steps to a state that returns the result value, related to the result of the closed call
(`CountedClightCallReturn.returning` at every call continuation).
-/
theorem CountedModule.countedCallReturns
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CountedModule projectionIds primitives P signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (signature_eq : signatures name = some signature)
    (typed : ParametersTyped signature.callee.declaration.params.toList values)
    (meets :
      ParametersAtLeast signature.floor state.heap signature.callee.declaration.params.toList
        values)
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      ∀ headroom,
        CountedClightCallReturn program runtime projectionIds signature.callee.lowered.function
          (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
          headroom values state finalState result := by
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      ∀ signature : CountedSignature certified program runtime,
        signatures name = some signature →
          ParametersTyped signature.callee.declaration.params.toList values →
          ParametersAtLeast signature.floor state.heap
              signature.callee.declaration.params.toList values →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              ∀ headroom,
                CountedClightCallReturn program runtime projectionIds
                  signature.callee.lowered.function
                  (GeneratedValueType · signature.callee.declaration.type)
                  (headroom + signature.cost) headroom values state finalState result)
    ?_ ?_ call signature signature_eq typed meets
  · intro name values state finalState result primitive signature signature_eq
    rw [module.primitive _ _ _ _ _ primitive] at signature_eq
    cases signature_eq
  · intro R closed inner d member body value values state entryState result bodyState binding
      execution signature signature_eq typed meets
    obtain rfl := module.declaration_eq _ signature signature_eq d member rfl
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have runs :
        CountedCallRuns program runtime projectionIds { primitives with call := R }
          signatures :=
      { run := fun signature_eq typed meets call =>
          let ⟨reads, returns⟩ := inner _ _ _ _ _ call _ signature_eq typed meets
          ⟨reads, fun headroom => (returns headroom).callRun⟩
        drops := by
          intro name signature values state finalState result signature_eq meets call
          exact module.callsDropWithin signature_eq meets (closed _ _ _ _ _ call) }
    have bindingWithCall :
        bindParams (Runtime.model { primitives with call := R })
            signature.callee.declaration.params.toList values (Source.Model.enter state) =
          some entryState :=
      (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding
    exact ⟨fun _ => rfl, fun headroom =>
      lower_countedCallClightCallReturn module.input_eq signature.callee signature.baseContext_eq
        runs ((module.ready _ signature signature_eq headroom).withCall R) typed meets
        bindingWithCall execution⟩

/--
**The closed calls of a counted module are counted call runs (claim level 1).**

For a counted module `P` over `primitives` with signatures `signatures` (`CountedModule`), the
closed calls of `P` over `primitives.call` are `CountedCallRuns` of `signatures`: every closed call
of a name with a signature, on arguments of the parameter types that meet its parameter floors in
the caller's heap, keeps the caller's reads and is a `CountedClightCallRun` of the generated
function of the signature from `headroom + signature.cost` to `headroom` at every headroom
(`CountedModule.countedCallReturns`, `CountedClightCallReturn.callRun`), and the closed calls drop
counts within their entry bounds (`CountedModule.callsDropWithin`).
-/
theorem CountedModule.countedCallRuns
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CountedModule projectionIds primitives P signatures) :
    CountedCallRuns program runtime projectionIds
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures where
  run := fun signature_eq typed meets call =>
    let ⟨reads, returns⟩ := module.countedCallReturns signature_eq typed meets call
    ⟨reads, fun headroom => (returns headroom).callRun⟩
  drops := module.callsDropWithin

end LeanCodegen.CompCert.V318.Concrete.Runtime
