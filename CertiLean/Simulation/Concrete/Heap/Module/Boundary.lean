/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Module.Run

/-!
# The heap boundary through the closed calls of a counted module

The closed calls of a `CountedModule` keep the shapes of the caller's heap, and so the
`HeapBoundary` of the caller holds again after the counted call of the generated function:

* `CallsKeepShapes primitives signatures`: every call of a name with a signature, on arguments
  that meet its parameter floors, from a state whose objects lie below `next`, keeps every shape
  of the heap and ends with its objects below `next`.
* `CountedCallRunReady.returnShaped`: a `CountedCallRunReady` body whose calls drop counts within
  their entry bounds (`CallsDropWithin`) and keep shapes (`CallsKeepShapes`) keeps the shapes of
  the heap (`ReturnShaped none`), the case with calls of `CountedRunReady.returnShaped`.
* `CountedModule.callsKeepShapes`: the closed calls of a `CountedModule` keep shapes, by
  `Source.closedCall_induction`; at a body, the inner calls keep shapes by the induction
  hypothesis and drop counts within their bounds by `CountedModule.callsDropWithin`.
* `CountedModule.heapBoundary_of_closedCall`: the counted call of the generated function of a
  closed call of a `CountedModule` steps to the caller's frame, where the caller's
  `HeapBoundary` holds again at the headroom lowered by the cost of the signature; with
  `CountedCallees.countedModule` (`Heap/CalleesModule.lean`) it covers call-free counted callees.
* `CountedModule.heapBoundary_of_imageArguments`: the same from arguments placed by a heap image
  (`ImageArguments`) in any initial memory, whose entry `HeapBoundary` is
  `HeapBoundary.of_imageArguments` (`Heap/Boundary.lean`).
* `HeapCallReturns`: the conclusion of the call claims below: the `HeapBoundary` of a source
  state in a memory, and for every source call, the call of a function that returns a related
  value at every call continuation.
* `CountedClightCallReturn.returning_of_imageArguments`: for arguments placed by a heap image,
  the `HeapBoundary` of `HeapBoundary.of_imageArguments` and, for every source call that is a
  `CountedClightCallReturn` of a function, the call of that function that returns a related
  value at every call continuation (`CountedClightCallReturn.returning`); the four theorems
  below on placed arguments are this theorem at their call returns.
  `CountedClightCallReturn.returning_of_presentImageArguments` is the same from the entries of
  the arguments at the parameters that a predicate does not mark (`presentEntries`), as a C
  function without C parameters at the void ones is called; the theorem above is its case at no
  parameters.
* `CountedModule.returning_of_imageArguments`: from the same placed arguments, at every call
  continuation, the call of the generated function steps to a returning state, the state of
  `Source.Claim.clightRun`, with a result value related to the closed call's result
  (`CountedModule.countedCallReturns`).

Compiler IR → C refinement: the source calls are the closed calls of `Source.closedCall` over
`Runtime.model primitives`.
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
open CertiLean.Simulation.Concrete.Heap

/--
`CallsKeepShapes primitives signatures`: every call of `primitives.call` of a name with a counted
signature (`signatures`), on arguments that meet the parameter floors in the caller's heap
(`ParametersAtLeast`), from a caller state whose objects lie below `next` and have room for
`signature.cost` more references (`CountsFit`), keeps every shape of the caller's heap
(`ShapesKept`) and ends with its objects below `next`.
-/
def CallsKeepShapes
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop :=
  ∀ {name : Name} {signature : CountedSignature certified program runtime}
    {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
    signatures name = some signature →
      ParametersAtLeast signature.floor state.heap signature.callee.declaration.params.toList
        values →
        state.HeapBelowNext →
          primitives.call name values state finalState result →
            CountsFit signature.cost state →
              ShapesKept state.heap finalState.heap ∧ finalState.HeapBelowNext

/--
**Counted runs with calls keep the shapes of the heap.** From a source state with
`CountsAtLeast floor` whose objects lie below `next` and have room for `headroom` more references
(`CountsFit`), every run of a body with
`CountedCallRunReady … signatures headroom floor code` whose calls drop counts within their entry
bounds (`CallsDropWithin primitives signatures`) and keep shapes
(`CallsKeepShapes primitives signatures`), in every join environment, keeps every shape of the
heap and, when it returns, ends with the objects below `next` (`ReturnShaped none`).
-/
theorem CountedCallRunReady.returnShaped
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {finalHeadroom headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
    (calls : CallsDropWithin primitives signatures)
    (keeps : CallsKeepShapes primitives signatures)
    (ready :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor code) :
    ∀ {joins : JoinEnv} {state : Runtime.State}
      {outcome : ExecResult (Runtime.model primitives)},
      CountsAtLeast floor state → CountsFit headroom state → state.HeapBelowNext →
        Exec (Runtime.model primitives) joins state code outcome →
          ReturnShaped (primitives := primitives) none state outcome := by
  induction ready with
  | «return» fvarId => exact RunKeepsShapes.return fvarId
  | projection _ _ _ valueShape _ unclaimed _ nextShaped =>
      exact RunKeepsShapes.projection valueShape unclaimed nextShaped
  | inc _ _ _ _ nextShaped => exact RunKeepsShapes.inc nextShaped
  | dec decrementRefinement _ _ _ shared _ nextShaped
  | checkedDec _ decrementRefinement _ _ _ shared _ nextShaped
  | decCall decrementRefinement _ _ shared _ nextShaped =>
      exact RunKeepsShapes.dec decrementRefinement shared nextShaped
  | persistentInc _ nextShaped => exact RunKeepsShapes.persistentInc nextShaped
  | persistentDec decrementRefinement _ nextShaped =>
      exact RunKeepsShapes.persistentDec decrementRefinement nextShaped
  | @call headroom floor declaration _ signature callLet _ signature_eq _ meets unclaimed _ _ _
      nextShaped =>
      intro joins state outcome above fits below execution
      obtain ⟨evaluated, result, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).1 execution
      rw [callLet.value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      have parameters := ParametersAtLeast.of_evalArgs above argumentsEvaluation meets
      obtain ⟨reads, rest⟩ := calls signature_eq parameters called
      obtain ⟨calleeDrop, calleeFits⟩ := rest headroom fits
      obtain ⟨kept, calledBelow⟩ :=
        keeps signature_eq parameters below called (fits.mono (Nat.le_add_left _ _))
      have le := CountsDropWithin.entryBound_le (arguments := values) signature.floor_le_releases
      have zero : floor declaration.fvarId - signature.releases = 0 := by omega
      have shaped :=
        nextShaped ((above.call reads calleeDrop le).write_of_eq_zero zero) (calleeFits.write _ _)
          calledBelow next
      exact ReturnShaped.prepend kept shaped
  | unbox _ _ boxing valueShape _ unclaimed _ nextShaped
  | unboxNarrow _ _ boxing valueShape _ unclaimed _ nextShaped =>
      exact RunKeepsShapes.letKeep
        (fun evaluation => by
          rw [valueShape] at evaluation
          obtain ⟨input, -, unbox⟩ := (EvalLet.unbox_iff _ _ _ _ _ _).1 evaluation
          cases (boxing.unbox _ _ _ _ _ unbox).preservesState
          rfl)
        unclaimed nextShaped

/--
**The closed calls of a counted module keep shapes (compiler IR → C refinement).**

For a counted module `P` over `primitives` with signatures `signatures` (`CountedModule`), every
closed call of `P` over `primitives.call` of a name with a signature, on arguments that meet its
parameter floors in the caller's heap, from a caller state whose objects lie below `next` and
have room for `signature.cost` more references, keeps every shape of the caller's heap and ends
with its objects below `next` (`CallsKeepShapes`).
-/
theorem CountedModule.callsKeepShapes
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
    CallsKeepShapes
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures := by
  intro name signature values state finalState result signature_eq meets below call room
  change Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
    Source.Model.leave name values state finalState result at call
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      ∀ signature : CountedSignature certified program runtime,
        signatures name = some signature →
          ParametersAtLeast signature.floor state.heap signature.callee.declaration.params.toList
            values →
            state.HeapBelowNext → CountsFit signature.cost state →
              ShapesKept state.heap finalState.heap ∧ finalState.HeapBelowNext)
    ?_ ?_ call signature signature_eq meets below room
  · intro name values state finalState result primitive signature signature_eq
    rw [module.primitive _ _ _ _ _ primitive] at signature_eq
    cases signature_eq
  · intro R closed inner d member body value values state entryState result bodyState binding
      execution signature signature_eq meets below room
    obtain rfl := module.declaration_eq _ signature signature_eq d member rfl
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have calls : CallsDropWithin { primitives with call := R } signatures := by
      intro name signature values state finalState result signature_eq meets call
      exact module.callsDropWithin signature_eq meets (closed _ _ _ _ _ call)
    have keeps : CallsKeepShapes { primitives with call := R } signatures := by
      intro name signature values state finalState result signature_eq meets below call room
      exact inner _ _ _ _ _ call signature signature_eq meets below room
    obtain ⟨heap_eq, next_eq⟩ := Runtime.State.heap_next_of_bindParams binding
    have entryBelow : entryState.HeapBelowNext := by
      intro address object lookup
      rw [heap_eq] at lookup
      rw [next_eq]
      exact below address object lookup
    obtain ⟨kept, bodyBelow, -⟩ :=
      ((module.ready _ signature signature_eq 0).withCall R).returnShaped calls keeps
        (CountsAtLeast.bindParams_enter meets binding)
        ((room.mono (Nat.le_of_eq (Nat.zero_add _))).of_heap_eq heap_eq) entryBelow execution
    rw [heap_eq] at kept
    exact ⟨kept, bodyBelow⟩

/--
**The heap boundary through a closed call of a counted module (compiler IR → C refinement).**

For a counted module `P` over `primitives` with signatures `signatures` (`CountedModule`), every
closed call of `P` over `primitives.call` of a name with the signature `signature`, with
arguments of the parameter types (`typed`) that meet the parameter floors of `signature` in the
caller's heap (`meets`), from a caller whose `HeapBoundary` holds at `headroom + signature.cost`
between `state` and `memory` in `allocation`, with every `reserved` block valid and argument values
related to `arguments` and fixed by the cast to the parameter types: the call of the generated C
function steps to the caller's frame with the result in the temporary, in a world extending
`allocation` and a memory that keeps the `reserved` blocks, where the `HeapBoundary` holds again at
`headroom` with the caller's state `finalState` after the call, the result is related, and it has
the generated type of the callee's result type.
-/
theorem CountedModule.heapBoundary_of_closedCall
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
    (signature_eq : signatures name = some signature)
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
    (typed : ParametersTyped signature.callee.declaration.params.toList arguments)
    (meets :
      ParametersAtLeast signature.floor state.heap signature.callee.declaration.params.toList
        arguments)
    {headroom : Nat} {reserved : Block → Prop} {shapes : ShapeContext} {allocation : BlockAllocation}
    {memory : Memory.State} {argumentValues : List Value} {caller : Clight.Function}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {temporary : Clight.Ident}
    (boundary :
      HeapBoundary projectionIds reserved shapes (headroom + signature.cost) allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory
        (signature.callee.lowered.function.parameters.map Prod.snd) argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal signature.callee.lowered.function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      HeapBoundary projectionIds reserved shapes headroom finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result signature.callee.declaration.type := by
  rcases Source.closedCall_cases call with
    primitive | ⟨d, member, name_eq, body, value, entryState, bodyState, bound, execution, rfl⟩
  · rw [module.primitive _ _ _ _ _ primitive] at signature_eq
    cases signature_eq
  · obtain rfl := module.declaration_eq name signature signature_eq d member name_eq
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have entryBelow : entryState.HeapBelowNext := by
      obtain ⟨heap_eq, next_eq⟩ := Runtime.State.heap_next_of_bindParams bound
      intro address object lookup
      rw [heap_eq] at lookup
      rw [next_eq]
      exact boundary.invariant.heapBelowNext address object lookup
    have boundWithCall :
        bindParams
            (Runtime.model
              { primitives with
                call :=
                  Source.closedCall (rt := Runtime.model primitives) P primitives.call
                    Source.Model.enter Source.Model.leave })
            signature.callee.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState :=
      (Source.bindParams_withCall (rt := Runtime.model primitives)
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) _ _ _).trans bound
    have ready :=
      (module.ready _ signature signature_eq headroom).withCall
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave)
    exact
      (lower_countedCallClightCallRun module.input_eq signature.callee signature.baseContext_eq
          module.countedCallRuns ready typed meets boundWithCall execution).heapBoundary_of_returned
        boundary valid related casted bound
        (ready.returnShaped module.callsDropWithin module.callsKeepShapes
          (CountsAtLeast.bindParams_enter meets bound)
          ((CountsFit.of_countsReady boundary.counts).of_heap_eq
            (Runtime.State.heap_next_of_bindParams bound).1)
          entryBelow execution)

/--
**A counted module called on placed arguments (compiler IR → C refinement).** For a counted module `P` over
`primitives` with signatures `signatures` (`CountedModule`), a name with the signature
`signature`, arguments placed by a heap image (`ImageArguments`) in an initial memory
`initialMemory`, and a headroom with `1 + (headroom + signature.cost) < 2 ^ 31`: some world carries
the `HeapBoundary` of `inputs.image.source` at `headroom + signature.cost` in the memory
`(inputs.image.target initialMemory).1` (`HeapBoundary.of_imageArguments`). When the source
arguments `inputs.sources` have the parameter types (`typed`) and meet the parameter floors of
`signature` (`meets`), and the C arguments `inputs.targets initialMemory` are fixed by the cast to
the parameter types (`casted`), every closed call of `P` over `primitives.call` of the name on
`inputs.sources` from `inputs.image.source` to `finalState` with `result` is matched, from every
caller frame, by the call of the generated C function on `inputs.targets initialMemory`: it steps
to the caller's frame with the result in the temporary, in a world extending the first, where the
`HeapBoundary` holds at `headroom` with `finalState`, the result is related, and it has the
generated type of the callee's result type (`CountedModule.heapBoundary_of_closedCall`).
-/
theorem CountedModule.heapBoundary_of_imageArguments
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
    (signature_eq : signatures name = some signature)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (typed : ParametersTyped signature.callee.declaration.params.toList inputs.sources)
    (meets :
      ParametersAtLeast signature.floor inputs.image.source.heap
        signature.callee.declaration.params.toList inputs.sources)
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + signature.cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : Runtime.State} {result : Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
              Source.Model.leave name inputs.sources inputs.image.source finalState result →
          ∀ (caller : Clight.Function)
            (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
            (continuation : ClightSemantics.Continuation (clightModel program runtime))
            (temporary : Clight.Ident),
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps (clightModel program runtime)
                (Clight1FunctionEntry program runtime)
                (.calling (.internal signature.callee.lowered.function)
                  (inputs.targets initialMemory)
                  (.call (some temporary) caller callerLocals callerTemps continuation)
                  (inputs.image.target initialMemory).1)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary resultValue) finalMemory) ∧
              allocation.Extends finalAllocation ∧
              HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none) headroom
                finalAllocation finalState finalMemory ∧
              finalAllocation.ValueRelation result resultValue ∧
              GeneratedValueType result signature.callee.declaration.type := by
  obtain ⟨allocation, boundary, related, -⟩ :=
    HeapBoundary.of_imageArguments projectionIds inputs initialMemory room
  refine ⟨allocation, boundary, fun call caller callerLocals callerTemps continuation temporary => ?_⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, after,
      resultRelated, resultTyped⟩ :=
    module.heapBoundary_of_closedCall (caller := caller) (callerLocals := callerLocals)
      (callerTemps := callerTemps) (continuation := continuation) (temporary := temporary)
      signature_eq call typed meets boundary
      (fun _ held => by
        obtain ⟨_, _, lookup⟩ := held
        first | cases lookup | simp [HeapImage.noLocals] at lookup)
      related casted
  exact
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, after, resultRelated,
      resultTyped⟩

/--
**A heap call's post-condition at a world (the part of the heap call claims after the boundary).**
`HeapCallPost program runtime called function arguments memory allocation`: every source call
`called finalState result` is matched, at every call continuation, by the call of `function` on
`arguments` in `memory`: it steps to a state that returns a value `resultValue` to the
continuation's caller, related to `result` in a world `finalAllocation` that extends `allocation`.
It is an abbreviation, so its statements unfold to this text.
-/
abbrev HeapCallPost (program : CheckedProgram) (runtime : Runtime.Interface)
    (called : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (function : Clight.Function) (arguments : List Value) (memory : Memory.State)
    (allocation : BlockAllocation) : Prop :=
  ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
    called finalState result →
    ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
      continuation.IsCall →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.calling (.internal function) arguments continuation memory)
            traces
            (.returning resultValue continuation.callContinuation finalMemory) ∧
          allocation.Extends finalAllocation ∧
          finalAllocation.ValueRelation result resultValue

/--
**A heap call returns (the conclusion of the heap call claims).** `HeapCallReturns program runtime
projectionIds budget source memory called function arguments`: some world `allocation` carries the
`HeapBoundary` at headroom `budget`, with no locals and no statics, of the source state `source` in
the memory `memory`; and the call of `function` on `arguments` in `memory` has the post-condition
`HeapCallPost` at `allocation`. It is an abbreviation, so its statements unfold to this text.
-/
abbrev HeapCallReturns (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (budget : Nat)
    (source : CertiLean.Runtime.State) (memory : Memory.State)
    (called : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (function : Clight.Function) (arguments : List Value) : Prop :=
  ∃ allocation,
    HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none) budget allocation
        source memory ∧
      HeapCallPost program runtime called function arguments memory allocation

/--
**Counted call returns on placed arguments return at the top level, from the arguments at the
parameters that `drop` does not mark (compiler IR → C refinement).** For arguments placed by a heap image
(`ImageArguments`), parameters `parameters`, every initial memory `initialMemory` and every
headroom with `1 + (headroom + cost) < 2 ^ 31`, when every source call `called` from the source
state of the image is a `CountedClightCallReturn` of `function` from `headroom + cost` on the
entries of the source arguments at the parameters that `drop` does not mark (`presentEntries`,
`run`), some world carries the `HeapBoundary` of the source state of the image in the placed
memory, and every such call is matched, at every call continuation, by the call of `function` on
the entries of the C arguments at those parameters, which returns a related value in a world
extending the first: `HeapBoundary.of_imageArguments`, `ArgumentsRelation.presentEntries` and
`CountedClightCallReturn.returning`.
-/
theorem CountedClightCallReturn.returning_of_presentImageArguments
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {called : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (drop : Param .impure → Bool) (parameters : List (Param .impure))
    (inputs : ImageArguments) (initialMemory : Memory.State) {cost headroom finalHeadroom : Nat}
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (run : ∀ {finalState result}, called finalState result →
      CountedClightCallReturn program runtime projectionIds function resultTyped (headroom + cost)
        finalHeadroom (presentEntries drop parameters inputs.sources) inputs.image.source
        finalState result)
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (function.parameters.map Prod.snd)
        (presentEntries drop parameters (inputs.targets initialMemory))) :
    HeapCallReturns program runtime projectionIds (headroom + cost) inputs.image.source
        (inputs.image.target initialMemory).1 called function
        (presentEntries drop parameters (inputs.targets initialMemory)) := by
  obtain ⟨allocation, boundary, related, -⟩ :=
    HeapBoundary.of_imageArguments projectionIds inputs initialMemory room
  refine ⟨allocation, boundary, fun call _ isCall => ?_⟩
  exact (run call).returning isCall boundary.relation boundary.counts
    (fun _ held => by
      obtain ⟨_, _, lookup⟩ := held
      first | cases lookup | simp [HeapImage.noLocals] at lookup)
    (related.presentEntries drop parameters) casted

/--
**Counted call returns on placed arguments return at the top level (compiler IR → C refinement).** For
arguments placed by a heap image (`ImageArguments`), every initial memory `initialMemory` and every
headroom with `1 + (headroom + cost) < 2 ^ 31`, when every source call `called` from the source
state of the image on the source arguments is a `CountedClightCallReturn` of `function` from
`headroom + cost` (`run`), some world carries the `HeapBoundary` of the source state of the image in
the placed memory, and every such call is matched, at every call continuation, by the call of
`function` on the C arguments, which returns a related value in a world extending the first:
`CountedClightCallReturn.returning_of_presentImageArguments` at no parameters.
-/
theorem CountedClightCallReturn.returning_of_imageArguments
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {called : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (inputs : ImageArguments) (initialMemory : Memory.State) {cost headroom finalHeadroom : Nat}
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (run : ∀ {finalState result}, called finalState result →
      CountedClightCallReturn program runtime projectionIds function resultTyped (headroom + cost)
        finalHeadroom inputs.sources inputs.image.source finalState result)
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (function.parameters.map Prod.snd) (inputs.targets initialMemory)) :
    HeapCallReturns program runtime projectionIds (headroom + cost) inputs.image.source
        (inputs.image.target initialMemory).1 called function (inputs.targets initialMemory) :=
  CountedClightCallReturn.returning_of_presentImageArguments (fun _ => false) [] inputs
    initialMemory room run casted

/--
**A counted module called on placed arguments returns at the top level (compiler IR → C refinement).** For a
counted module `P` over `primitives` with signatures `signatures` (`CountedModule`), a name with
the signature `signature`, arguments placed by a heap image (`ImageArguments`) in an initial memory
`initialMemory`, and a headroom with `1 + (headroom + signature.cost) < 2 ^ 31`: some world carries
the `HeapBoundary` of `inputs.image.source` at `headroom + signature.cost` in the memory
`(inputs.image.target initialMemory).1` (`HeapBoundary.of_imageArguments`). When the source
arguments `inputs.sources` have the parameter types (`typed`) and meet the parameter floors of
`signature` (`meets`), and the C arguments `inputs.targets initialMemory` are fixed by the cast to
the parameter types (`casted`), every closed call of `P` over `primitives.call` of the name on
`inputs.sources` from `inputs.image.source` with `result` is matched, at every call continuation
`continuation` (`stop` or a caller frame), by the call of the generated C function on
`inputs.targets initialMemory`: it steps to a state that returns a value to
`continuation.callContinuation`, the returning state of `Source.Claim.clightRun`, related to
`result` in a world extending the first (`CountedModule.countedCallReturns`,
`CountedClightCallReturn.returning`).
-/
theorem CountedModule.returning_of_imageArguments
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
    (signature_eq : signatures name = some signature)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (typed : ParametersTyped signature.callee.declaration.params.toList inputs.sources)
    (meets :
      ParametersAtLeast signature.floor inputs.image.source.heap
        signature.callee.declaration.params.toList inputs.sources)
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        (inputs.targets initialMemory)) :
    HeapCallReturns program runtime projectionIds (headroom + signature.cost) inputs.image.source
        (inputs.image.target initialMemory).1 (Source.closedCall (rt := Runtime.model primitives) P
        primitives.call Source.Model.enter Source.Model.leave name inputs.sources
        inputs.image.source) signature.callee.lowered.function (inputs.targets initialMemory) :=
  CountedClightCallReturn.returning_of_imageArguments inputs initialMemory room
    (fun call => (module.countedCallReturns signature_eq typed meets call).2 headroom) casted

end CertiLean.CompCert.V318.Concrete.Runtime
