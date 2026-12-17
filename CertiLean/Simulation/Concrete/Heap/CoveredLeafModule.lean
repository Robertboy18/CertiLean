/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ApplicationLet
import CertiLean.Simulation.Concrete.Heap.CoveredLeafContract

/-!
# The closed calls of a covered module with big-number leaves

`CoveredModule.coveredCallRuns` (`Heap/CoveredRun.lean`) gives the counted call runs of the
closed calls of a covered module from heaps of single-threaded constructors. This module gives
them, for modules whose bodies may begin with `let`s of modeled externs, from heaps whose objects
are also single-threaded big numbers (`State.LeafCascade`), from
the caller worlds of a premise `above`, keeping a premise `extra` of the world, the source state
and the memory, for all programs:

* `CoveredLeafModule`: a module whose bodies are `CoveredLeafReady` (`let`s of modeled externs
  with big-number results, then a covered run); `CoveredModule.toLeaf`: every covered module is
  one.
* `CoveredLeafModule.callContractWith`: the closed calls of such a module keep the call contract
  at heaps of `Payload.Leaf` objects (`CoveredLeafReady.returnsAt`).
* `CoveredLeafModule.leafCalls`: every closed call of such a module from `Entry` in the heap scope
  of `Payload.Leaf` objects is a top-level counted call from the caller worlds of `above` that
  keeps `extra` (`CountedClightCallReturnAbove above extra`), for every `above` and `extra` as
  below (`CoveredLeafReady.leafCallReturnAbove`).
* `CoveredLeafModule.leafCallRunsAbove`: the closed calls of such a module are
  `CoveredCallRunsKindAbove Payload.Leaf extra above`, for every `above` that passes to later
  worlds and to larger sets of reserved blocks, and every `extra` that ties each entry to a
  headed ghost, that the steps of the bodies keep and that reads the source state only through
  its heap (`CoveredLeafModule.leafCalls`, `CountedClightCallReturnAbove.callRun`). Its instance
  at a covered module is `CoveredModule.leafCallRunsAbove`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/-- A module `P` over `primitives` whose bodies are `CoveredLeafReady` at the signatures
`signatures`, the Clight functions `functions` of the extern calls and the entry premise `extra`:
the premises of `CoveredModule` with `CoveredLeafReady` (`let`s of modeled externs with big-number
results, then a covered run) at the owned parameters, from `headroom + signature.cost` to
`headroom`, for every caller frame, in place of `CoveredRunReady`. -/
structure CoveredLeafModule (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- The program is the one of the certificate. -/
  input_eq : program.input = certified.program
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- The parameters of every callee have distinct names. -/
  distinct :
    ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup
  /-- Every body is `CoveredLeafReady` at its owned parameters, for every caller frame. -/
  ready :
    ∀ name signature, signatures name = some signature → ∀ frame headroom,
      CoveredLeafReady certified program runtime projectionIds primitives
        signature.callee.directContext signature.callee.declaration.type
        signature.callee.lowered.function signatures frame headroom P functions extra
        (headroom + signature.cost)
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow))
          (signature.callee.declaration.params.toList.map (·.fvarId)))
        signature.callee.code

/-- Every covered module is a `CoveredLeafModule`, at every map `functions` and premise `extra`:
its bodies are `CoveredLeafReady.covered`. -/
theorem CoveredModule.toLeaf {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (module : CoveredModule projectionIds primitives P signatures) :
    CoveredLeafModule projectionIds primitives P functions extra signatures where
  input_eq := module.input_eq
  declaration_eq := module.declaration_eq
  primitive := module.primitive
  distinct := module.distinct
  ready name signature found frame headroom :=
    .covered (module.ready name signature found frame headroom)

/--
**The closed calls of a module with extern `let`s and big-number leaves keep the call contract,
for all programs.** For a module `P` over `primitives` with signatures `signatures` whose bodies
are `CoveredLeafReady` (`CoveredLeafModule`), the closed calls of `P` over `primitives.call` keep
`CallContractWith` at `State.KindHeap Payload.Leaf`, at the borrow flags and costs of the
signatures.

By `callContractWith_closedCall`, whose bodies return by `CoveredLeafReady.returnsAt` at the body
`CoveredLeafReady` at the call relation, within the closed calls (`CoveredLeafReady.withCall`).
-/
theorem CoveredLeafModule.callContractWith
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (module : CoveredLeafModule projectionIds primitives P functions extra signatures) :
    CertiLean.Runtime.CallContractWith
      (CertiLean.Runtime.State.KindHeap CertiLean.Runtime.Payload.Leaf)
      (signatureFlagsCosts signatures) (signatureObjects signatures)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  callContractWith_closedCall module.declaration_eq module.primitive module.distinct
    fun _ signature signature_eq R sub contract frame headroom _ _ _ =>
      ((module.ready _ signature signature_eq frame headroom).withCall R sub).returnsAt contract

/--
**The closed calls of a module with extern `let`s and big-number leaves are top-level counted calls
from the caller worlds of `above`, for all programs.** For a module `P` over `primitives` with
signatures `signatures` whose bodies are `CoveredLeafReady` at the Clight functions `functions` and
the premise `extra` (`CoveredLeafModule`), every premise `above` of caller worlds that passes to
later worlds and to larger sets of reserved blocks (`transport`, `mono`), when `extra` ties each
entry to the headed ghost `ghost.headed` (`ties`), the steps keep it (`keeps`, `keepsIncrement`,
`keepsDecrement`, `keepsRelease`, `keepsErase`, `keepsFree`, `keepsStore`, `keepsPreserve`) and it
reads the source state only through its heap (`heaps`), every closed call of `P` over
`primitives.call` of a name that `signatures` maps to `signature`, on arguments of the parameter
types (`typed`), from `Entry` for the owned arguments and a frame (`entry`), in the heap scope of
`Payload.Leaf` objects (`scope`), with the referenced arguments allocated (`allocated`), keeps the
caller's reads and is, for every headroom with `1 + (headroom + signature.cost) < 2 ^ 31`, a
`CountedClightCallReturnAbove above extra` of the generated function from
`headroom + signature.cost` to `headroom`.

By `Source.closedCall_induction`: a primitive call has no signature (`primitive`); a call of a
declaration of `P` runs the callee's body from `LeafCovered` at its entry
(`CoveredFact.bindParams_kindHeap`, `distinct`), with the calls of the body
`CoveredCallRunsKindAbove Payload.Leaf extra above` by the induction hypothesis rebased onto the
caller's frame (`CountedClightCallReturnAbove.callRun`) and the contract of the closed calls
(`CoveredLeafModule.callContractWith`), and the body `CoveredLeafReady` at the closed calls
(`CoveredLeafReady.withCall`), so `CoveredLeafReady.leafCallReturnAbove` gives the call from the
arguments that the C function takes, which are all the arguments
(`CountedClightCallReturnAbove.allArguments`); leaving the callee restores the caller's locals.
-/
theorem CoveredLeafModule.leafCalls
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (module : CoveredLeafModule projectionIds primitives P functions extra signatures)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport above) (mono : WarmMono above)
    {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsDecrement : KeepsDecrement extra)
    (keepsRelease : KeepsRelease extra)
    (keepsErase : KeepsErase extra)
    (keepsFree : KeepsFree extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (heaps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        extra allocation source memory → later.heap = source.heap → extra allocation later memory)
    {name : Name} {signature : CountedSignature certified program runtime}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value}
    (signature_eq : signatures name = some signature)
    (typed : ParametersTyped signature.callee.declaration.params.toList values)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
        state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧
        state.KindHeap CertiLean.Runtime.Payload.Leaf)
    (allocated :
      ∀ address, CertiLean.Runtime.Value.heap address ∈ values → (state.heap address).isSome)
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
        CountedClightCallReturnAbove above extra program runtime projectionIds
          signature.callee.lowered.function
          (GeneratedValueType · signature.callee.declaration.type)
          (headroom + signature.cost) headroom values state finalState result := by
  have contract := module.callContractWith
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name (values : List CertiLean.Runtime.Value)
        (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) =>
      ∀ (signature : CountedSignature certified program runtime)
        (frame : List CertiLean.Runtime.Value),
        signatures name = some signature →
        ParametersTyped signature.callee.declaration.params.toList values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments
              (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
            state state →
        CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧
          state.KindHeap CertiLean.Runtime.Payload.Leaf →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
            CountedClightCallReturnAbove above extra program runtime projectionIds
              signature.callee.lowered.function
              (GeneratedValueType · signature.callee.declaration.type)
              (headroom + signature.cost) headroom values state finalState result)
    ?_ ?_ call _ _ signature_eq typed entry scope allocated
  · intro name values state finalState result primitive signature _ signature_eq
    rw [module.primitive _ _ _ _ _ primitive] at signature_eq
    cases signature_eq
  · intro R sub inner d member body value values state entryState result bodyState binding
      execution signature frame signature_eq typed entry scope _
    obtain rfl := module.declaration_eq _ signature signature_eq d member rfl
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have runs :
        CoveredCallRunsKindAbove CertiLean.Runtime.Payload.Leaf extra above program runtime
          projectionIds { primitives with call := R } signatures :=
      ⟨fun signature_eq typed entry scope allocated call =>
          have done := inner _ _ _ _ _ call _ _ signature_eq typed entry scope allocated
          ⟨done.1, fun headroom bounded => (done.2 headroom bounded).callRun⟩,
        fun name flags cost values state finalState result frame headroom flags_eq call =>
          contract name flags cost values state finalState result frame headroom flags_eq
            (sub _ _ _ _ _ call)⟩
    have bindingWithCall :
        bindParams (Runtime.model { primitives with call := R })
            signature.callee.declaration.params.toList values (Source.Model.enter state) =
          some entryState :=
      (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding
    refine ⟨fun _ => rfl, fun headroom bounded => ?_⟩
    exact CountedClightCallReturnAbove.allArguments (bindParams_length_eq_of_some binding)
      signature.callee.parameters_length
      (CoveredLeafReady.leafCallReturnAbove module.input_eq signature.callee
        signature.baseContext_eq transport mono runs ties keeps keepsIncrement keepsDecrement
        keepsRelease keepsErase keepsFree keepsStore keepsPreserve heaps
        ((module.ready _ signature signature_eq frame headroom).withCall R sub)
        bounded typed
        bindingWithCall
        (CoveredFact.bindParams_kindHeap (module.distinct _ _ signature_eq) bindingWithCall entry
          scope)
        execution)

/--
**The closed calls of a module with extern `let`s and big-number leaves are counted runs from the
caller worlds of `above`, for all programs.** For a module `P` over `primitives` with signatures
`signatures` whose bodies are `CoveredLeafReady` at the Clight functions `functions` and the
premise `extra` (`CoveredLeafModule`), every premise `above` of caller worlds that passes to later
worlds and to larger sets of reserved blocks (`transport`, `mono`), when `extra` ties each entry
to the headed ghost `ghost.headed` (`ties`), the steps keep it (`keeps`, `keepsIncrement`,
`keepsDecrement`, `keepsRelease`, `keepsErase`, `keepsFree`, `keepsStore`, `keepsPreserve`) and it
reads the source state only through its heap (`heaps`), the closed calls of `P` over
`primitives.call` are `CoveredCallRunsKindAbove Payload.Leaf extra above` of `signatures`.

The contract is `CoveredLeafModule.callContractWith`; the runs are the top-level calls of
`CoveredLeafModule.leafCalls` rebased onto the caller's frame
(`CountedClightCallReturnAbove.callRun`).
-/
theorem CoveredLeafModule.leafCallRunsAbove
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (module : CoveredLeafModule projectionIds primitives P functions extra signatures)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport above) (mono : WarmMono above)
    {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsDecrement : KeepsDecrement extra)
    (keepsRelease : KeepsRelease extra)
    (keepsErase : KeepsErase extra)
    (keepsFree : KeepsFree extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (heaps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        extra allocation source memory → later.heap = source.heap → extra allocation later memory) :
    CoveredCallRunsKindAbove CertiLean.Runtime.Payload.Leaf extra above program runtime
      projectionIds
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures :=
  ⟨fun signature_eq typed entry scope allocated call =>
      have done := module.leafCalls transport mono ties keeps keepsIncrement keepsDecrement
        keepsRelease keepsErase keepsFree keepsStore keepsPreserve heaps signature_eq typed entry
        scope allocated call
      ⟨done.1, fun headroom bounded => (done.2 headroom bounded).callRun⟩,
    module.callContractWith⟩

/-- **The closed calls of a covered module with big-number leaves are counted runs from the
caller worlds of `above`, for all programs:** `CoveredLeafModule.leafCallRunsAbove` at
`CoveredModule.toLeaf` (with no extern function). For every premise `above` of caller worlds that
passes to later worlds and to larger sets of reserved blocks (`transport`, `mono`), and every
premise `extra` that ties each entry to the headed ghost `ghost.headed` (`ties`), that the steps
keep (`keeps`, `keepsIncrement`, `keepsDecrement`, `keepsRelease`, `keepsErase`, `keepsFree`,
`keepsStore`, `keepsPreserve`) and that reads the source state only through its heap (`heaps`),
the closed calls of a covered module `P` over `primitives.call` are
`CoveredCallRunsKindAbove Payload.Leaf extra above` of `signatures`. -/
theorem CoveredModule.leafCallRunsAbove
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport above) (mono : WarmMono above)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsDecrement : KeepsDecrement extra)
    (keepsRelease : KeepsRelease extra)
    (keepsErase : KeepsErase extra)
    (keepsFree : KeepsFree extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (heaps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        extra allocation source memory → later.heap = source.heap → extra allocation later memory) :
    CoveredCallRunsKindAbove CertiLean.Runtime.Payload.Leaf extra above program runtime
      projectionIds
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures :=
  (module.toLeaf (fun _ => none) extra).leafCallRunsAbove transport mono ties keeps keepsIncrement
    keepsDecrement keepsRelease keepsErase keepsFree keepsStore keepsPreserve heaps

end CertiLean.CompCert.V318.Concrete.Runtime
