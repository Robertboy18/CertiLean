/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredJumpsReset
import CertiLean.Simulation.Concrete.Heap.CoveredScalarJoinsCall

/-!
# Calls of callees whose bodies jump to their join points

`CoveredCallFacts` bundles the premises of a counted call of a callee that do not depend on its
body: the header facts, the runtime refinement of the decrement, the program and target facts, the
call runs and laws, the object-tag layer and the structural environment of its jumps.
`CoveredTopFacts` bundles the premises of a callee of a covered module, from which
`CoveredTopFacts.callFacts` gives the `CoveredCallFacts` of the callee at the primitives whose
calls are the closed calls of the module.

- `CoveredJumpsReadyAt.countedClightCallReturnAtWith`: the top-level counted call
  (`CountedClightCallReturnAt`) of every callee whose body is `CoveredJumpsReadyAt`, under a further
  entry premise that survives the steps outside its covered bodies, from every caller world whose
  premise gives it at the entry;
- `CoveredTopFacts.jumpsCallReturnWith`: the same for every closed call of a covered module;
- `CoveredTopFacts.jumpsCallReturn`: its case with scalar field reads and no signature, from every
  caller world in whose memory the scalar areas of the source heap's objects are in place
  (`ScalarHeapReady`), from the entries of the arguments at the parameters that are not void
  (`nonvoidEntries`);
- `CoveredTopFacts.jumpsReturning_of_imageArgumentsWith`: the call on the arguments placed by a
  heap image returns a related value, under a further entry premise;
- `CoveredTopFacts.jumpsReturning_of_imageArguments`: its case with scalar field reads and no
  signature.

All six hold for every program, runtime, callee and such body.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
The premises of a counted call of the callee `callee` at the data identifiers `ids`, the
primitives `primitives` and the signatures `signatures` that do not depend on its body: the header
facts `CoveredScalarHeaderFacts`, the runtime refinement of the decrement, the program of the
certificate, the LP64 target and the literal compatibility of the callee's context, the program
environment of its arguments, a little-endian byte order, the covered call runs of `signatures`,
their laws when reset blocks may hold calls (`resetCalls = true`), the object-tag layer and the
structural environment of the callee's jumps at its parameters that are not void and its body.
-/
structure CoveredCallFacts (callee : JoinedCallee program runtime)
    (ids : DataRuntimeHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (resetCalls : Bool) where
  /-- The header facts. -/
  headerFacts : CoveredScalarHeaderFacts program runtime runtimeHeader ids
  /-- The runtime refinement of the decrement. -/
  decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives
  /-- The program is the one of the certificate. -/
  checkedProgramInput : program.input = certified.program
  /-- The callee's context targets LP64. -/
  directTarget : callee.directContext.target = Surface.TargetModel.lp64
  /-- The literals of the callee's context fit the LP64 Clight context. -/
  compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context
  /-- The program environment of the callee's arguments. -/
  argumentsEnvironment :
    ErasedLetProgramEnvironment certified program
      runtime callee.declaration callee.directContext callee.lowered.function
  /-- The byte order is little-endian. -/
  littleEndian : primitives.byteOrder = .little
  /-- The calls of the names of `signatures` are covered runs. -/
  runs : CoveredCallRuns program runtime ids.release.projection primitives signatures
  /-- The laws of those calls when reset blocks may hold calls. -/
  laws :
    resetCalls = true →
      ResetCallLaws program runtime ids.release.projection primitives signatures
  /-- The object-tag layer. -/
  layer : ObjectTagLayer program runtime
  /-- The structural environment of the callee's jumps. -/
  structural :
    JumpStructuralEnvironment program runtime ids.release.projection callee.directContext
      callee.lowered .stop
      (some ⟨(callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
        callee.code⟩)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
**The top-level counted call of a callee whose body jumps to its join points, under a further
entry premise (claim level (1)), for all programs.** For a callee with the premises `facts` whose
body `callee.code` is `CoveredJumpsReadyAt … resetCalls scalarReads ownedAt roomAt JoinEnv.empty`
from `headroom` at `fact` (`ready`), and a further entry premise `extra` that survives the steps
outside the covered bodies at every target locals and root (`keeps`), gives `ScalarHeapReady` when
`scalarReads = true` (`scalarReady`), and holds at the entry state in every world extending a
caller world that satisfies `premise` (`entryExtra`): the counted call `CountedClightCallReturnAt
premise` from `headroom` to `finalHeadroom` from the entries of `arguments` at the parameters that
are not void (`nonvoidEntries`), by `CountedClightCallReturnAt.entries_of_joinedRecursiveWith` and
`CoveredJumpsReady.countedReturnRecursiveWith` at the empty join environment, whose join bodies
hold vacuously (`CountedJoinBodiesWith.empty`).
-/
theorem CoveredJumpsReadyAt.countedClightCallReturnAtWith
    {primitives : Runtime.Primitives} {callee : JoinedCallee program runtime}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {signatures : Name → Option (CountedSignature certified program runtime)} {resetCalls : Bool}
    (facts : CoveredCallFacts callee ids primitives signatures resetCalls)
    {scalarReads : Bool} {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps :
      ∀ {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {root : Option LexicalRoot},
        CoveredJumpsKeeps program runtime primitives ids.release.projection callee.directContext
          callee.lowered targetLocals root signatures scalarReads extra)
    (scalarReady :
      scalarReads = true →
        ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation state memory → ScalarHeapReady allocation state memory)
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {fact : CertiLean.Runtime.State → Prop}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (ready :
      CoveredJumpsReadyAt certified program runtime ids.release.projection primitives
        callee.directContext callee.declaration.type callee.lowered.function signatures frame
        finalHeadroom resetCalls scalarReads ownedAt roomAt JoinEnv.empty headroom fact
        callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (entryExtra :
      ∀ (reserved : Block → Prop) (allocation entryAllocation : BlockAllocation)
        (memory entryMemory : Memory.State),
        premise reserved allocation memory →
        AllocationStateRelation ids.release.projection reserved allocation state memory →
        allocation.Extends entryAllocation → memory.PreservesExistingBlocks entryMemory →
        extra entryAllocation entryState entryMemory)
    (bound : bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution : Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
      (.returned result bodyState)) :
    CountedClightCallReturnAt premise program runtime ids.release.projection
      callee.lowered.function (GeneratedValueType · callee.declaration.type) headroom
      finalHeadroom (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  have header := facts.headerFacts
  CountedClightCallReturnAt.entries_of_joinedRecursiveWith callee (extras := [extra])
    (fun _ _ _ _ _ allocated _ _ _ tailed =>
      CoveredJumpsReady.countedReturnRecursiveWith header.projection_eq header.certificate
        header.composites_eq header.includes facts.decrementRefinement facts.checkedProgramInput
        facts.directTarget header.exclusive header.objectLayout header.namesNodup
        header.incrementHeader header.decrementHeader callee.functionNames facts.compatibility
        facts.argumentsEnvironment header.header header.constructorIncludes header.setterIncludes
        header.objectSetHeader header.tagHeader header.setters facts.littleEndian facts.runs
        facts.laws facts.layer
        (callee.functionNames.objectTagLocalAbsent allocated
          (GeneratedMain.InlineHeaderClight.objectTagIdentifiers facts.layer.ids)
          facts.layer.identifier)
        facts.structural bounded ready keeps (fun _ => header.getters) scalarReady
        CountedJoinBodiesWith.empty (JoinEnv.Extends.empty _) tailed)
    (fun reserved allocation entryAllocation memory entryMemory holds relation extension
        preservation _ member => by
      rcases List.mem_singleton.mp member with rfl
      exact entryExtra reserved allocation entryAllocation memory entryMemory holds relation
        extension preservation)
    bound typed entryFact execution

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
The premises of a callee `top` of a covered module `P` over `primitives` with the signatures
`signatures` that do not depend on its body: the module is covered (`module`), the callee's base
context is the one of the function section, the object-tag layer, the callee's declaration is every
declaration of `P` with its name (`unique`), no primitive call answers its name (`notPrimitive`),
the header facts, the runtime refinement of the decrement, the program environment of its
arguments, a little-endian byte order, the structural environment of its jumps and, when reset
blocks may hold calls (`resetCalls = true`), the image and frame laws of the closed calls of `P`
(`callLaws`).
-/
structure CoveredTopFacts (P : List (Decl .impure)) (top : JoinedCallee program runtime)
    (ids : DataRuntimeHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (resetCalls : Bool) where
  /-- The module is covered. -/
  module : CoveredModule ids.release.projection primitives P signatures
  /-- The callee's base context is the one of the function section. -/
  baseContext_eq : top.baseContext = resolved.context runtimeBoundary
  /-- The object-tag layer. -/
  layer : ObjectTagLayer program runtime
  /-- The callee's declaration is every declaration of `P` with its name. -/
  unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration
  /-- No primitive call answers the callee's name. -/
  notPrimitive :
    ∀ arguments state finalState result,
      ¬ primitives.call top.declaration.name arguments state finalState result
  /-- The header facts. -/
  headerFacts : CoveredScalarHeaderFacts program runtime runtimeHeader ids
  /-- The runtime refinement of the decrement. -/
  decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives
  /-- The program environment of the callee's arguments. -/
  argumentsEnvironment :
    ErasedLetProgramEnvironment certified program
      runtime top.declaration top.directContext top.lowered.function
  /-- The byte order is little-endian. -/
  littleEndian : primitives.byteOrder = .little
  /-- The structural environment of the callee's jumps. -/
  structural :
    JumpStructuralEnvironment program runtime ids.release.projection top.directContext
      top.lowered .stop
      (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
        top.code⟩)
  /-- The image and frame laws of the closed calls of `P`. -/
  callLaws : CoveredScalarCallLaws primitives resetCalls P signatures

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/-- The `CoveredCallFacts` of the callee of `facts` at the primitives whose calls are the closed
calls of its module: the target and literal facts from the base context, the call runs of the
covered module and the call laws from `facts.callLaws`. -/
def CoveredTopFacts.callFacts {P : List (Decl .impure)} {top : JoinedCallee program runtime}
    {ids : DataRuntimeHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {signatures : Name → Option (CountedSignature certified program runtime)} {resetCalls : Bool}
    (facts : CoveredTopFacts P top ids primitives signatures resetCalls) :
    CoveredCallFacts top ids
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures resetCalls where
  headerFacts := facts.headerFacts
  decrementRefinement :=
    decrementRefinement_withCall facts.decrementRefinement
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave)
  checkedProgramInput := facts.module.input_eq
  directTarget := by
    rw [top.context_eq, facts.baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  compatibility :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      (by rw [top.context_eq, facts.baseContext_eq]) rfl
  argumentsEnvironment := facts.argumentsEnvironment
  littleEndian := facts.littleEndian
  runs := facts.module.coveredCallRuns
  laws allowed :=
    ⟨_, facts.module.coveredCallRuns, facts.callLaws.images allowed,
      facts.callLaws.around allowed⟩
  layer := facts.layer
  structural := facts.structural

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
**A closed call of a body that jumps to its join points, over a covered module, under a further
entry premise, for all programs.** For a callee `top` of a covered module with the premises
`facts`, whose body is `CoveredJumpsReadyAt … resetCalls scalarReads ownedAt roomAt JoinEnv.empty`
at the primitives whose calls are the closed calls of `P`, at the covered fact of its owned
parameters and `extra` in the frame `frame`, from `headroom + cost` to `headroom` (`ready`), and a
further entry premise `further` that survives the steps outside the covered bodies (`keeps`) and
gives `ScalarHeapReady` when `scalarReads = true` (`scalarReady`): every closed call of `P` of the
name of `top` on arguments of the parameter types (`typed`), from a state at `Entry` for the owned
arguments and `frame`, in the heap scope, where binding the arguments gives a state of `extra`
(`entryExtra`) and of `further` in every world extending a caller world of `premise`
(`entryFurther`), is a `CountedClightCallReturnAt premise` of the generated function of `top` from
`headroom + cost` to `headroom` from the entries of the arguments at the parameters that are not
void (`nonvoidEntries`), with `CoveredJumpsReadyAt.countedClightCallReturnAtWith` at
`facts.callFacts`.
-/
theorem CoveredTopFacts.jumpsCallReturnWith {P : List (Decl .impure)}
    {top : JoinedCallee program runtime} {ids : DataRuntimeHeaderClight.Identifiers}
    {primitives : Runtime.Primitives}
    {signatures : Name → Option (CountedSignature certified program runtime)} {resetCalls : Bool}
    (facts : CoveredTopFacts P top ids primitives signatures resetCalls)
    {scalarReads : Bool}
    {further : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps :
      ∀ {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {root : Option LexicalRoot},
        CoveredJumpsKeeps program runtime
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          ids.release.projection top.directContext top.lowered targetLocals root signatures
          scalarReads further)
    (scalarReady :
      scalarReads = true →
        ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
          {memory : Memory.State},
          further allocation state memory → ScalarHeapReady allocation state memory)
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    {frame : List CertiLean.Runtime.Value} {headroom : Nat}
    (ready :
        CoveredJumpsReadyAt certified program runtime ids.release.projection
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          top.directContext top.declaration.type top.lowered.function signatures frame headroom
          resetCalls scalarReads ownedAt roomAt JoinEnv.empty (headroom + cost)
          (fun state =>
            CoveredFact frame
                (CertiLean.Runtime.ownedArguments
                  (top.declaration.params.toList.map (·.borrow))
                  (top.declaration.params.toList.map (·.fvarId))) state ∧
              extra state)
          top.code)
    {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave top.declaration.name arguments state finalState result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (entryExtra :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
          extra entryState)
    (entryFurther :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
        ∀ (reserved : Block → Prop) (allocation entryAllocation : BlockAllocation)
          (memory entryMemory : Memory.State),
          premise reserved allocation memory →
          AllocationStateRelation ids.release.projection reserved allocation state memory →
          allocation.Extends entryAllocation → memory.PreservesExistingBlocks entryMemory →
          further entryAllocation entryState entryMemory)
    (bounded : 1 + (headroom + cost) < 2 ^ 31) :
    CountedClightCallReturnAt premise program runtime ids.release.projection
      top.lowered.function (GeneratedValueType · top.declaration.type) (headroom + cost) headroom
      (nonvoidEntries top.declaration.params.toList arguments) state finalState result := by
  rcases Source.closedCall_cases call with primitive | ⟨d, inP, name_eq, body, value, entryState,
    bodyState, binding, execution, rfl⟩
  · exact absurd primitive (facts.notPrimitive _ _ _ _)
  obtain rfl := facts.unique d inP name_eq
  have code_eq : DeclValue.code body = .code top.code := value.symm.trans top.value
  injection code_eq with body_eq
  subst body_eq
  have withCall :
      bindParams
          (Runtime.model
            { primitives with
              call :=
                Source.closedCall (rt := Runtime.model primitives) P primitives.call
                  Source.Model.enter Source.Model.leave })
          top.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall (rt := Runtime.model primitives)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) _ _ _).trans binding
  exact CoveredJumpsReadyAt.countedClightCallReturnAtWith facts.callFacts keeps scalarReady ready
    bounded (entryFurther entryState binding) withCall
    (SourceStateTyped.of_bindParams top.parameterTypes typed
      (SourceStateTyped.enter top.directContext state) withCall)
    ⟨CoveredFact.bindParams top.parametersNodup withCall entry scope,
      entryExtra entryState binding⟩
    execution

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
**A closed call of a body that jumps to its join points, over a covered module, for all programs.**
For a callee `top` of a covered module with the premises `facts`, whose body is
`CoveredJumpsReadyAt … resetCalls true ownedAt roomAt JoinEnv.empty` at the primitives whose calls
are the closed calls of `P`, at the covered fact of its owned parameters and `extra` in the
frame `frame`, from `headroom + cost` to `headroom` (`ready`), where no name has a signature
(`noCalls`): every closed call of `P` of the name of `top` on arguments of the parameter types
(`typed`), from a state at `Entry` for the owned arguments and `frame`, in the heap scope, where
binding the arguments gives a state of `extra` (`entryExtra`), is a `CountedClightCallReturnAt` of
the generated function of `top` from `headroom + cost` to `headroom` from the entries of the
arguments at the parameters that are not void (`nonvoidEntries`), from every caller world whose
memory has `ScalarHeapReady` at the caller state. It is
`CoveredTopFacts.jumpsCallReturnWith` at the further entry premise `ScalarHeapReady`, whose laws
hold without a signature (`CoveredJumpsKeeps.scalarHeap`) and which binding the parameters keeps
(`ScalarHeapReady.of_bindParams`).
-/
theorem CoveredTopFacts.jumpsCallReturn {P : List (Decl .impure)}
    {top : JoinedCallee program runtime} {ids : DataRuntimeHeaderClight.Identifiers}
    {primitives : Runtime.Primitives}
    {signatures : Name → Option (CountedSignature certified program runtime)} {resetCalls : Bool}
    (facts : CoveredTopFacts P top ids primitives signatures resetCalls)
    (noCalls : ∀ name, signatures name = none)
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    {frame : List CertiLean.Runtime.Value} {headroom : Nat}
    (ready :
        CoveredJumpsReadyAt certified program runtime ids.release.projection
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          top.directContext top.declaration.type top.lowered.function signatures frame headroom
          resetCalls true ownedAt roomAt JoinEnv.empty (headroom + cost)
          (fun state =>
            CoveredFact frame
                (CertiLean.Runtime.ownedArguments
                  (top.declaration.params.toList.map (·.borrow))
                  (top.declaration.params.toList.map (·.fvarId))) state ∧
              extra state)
          top.code)
    {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave top.declaration.name arguments state finalState result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (entryExtra :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
          extra entryState)
    (bounded : 1 + (headroom + cost) < 2 ^ 31) :
    CountedClightCallReturnAt (fun _ allocation memory => ScalarHeapReady allocation state memory)
      program runtime ids.release.projection top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + cost) headroom
      (nonvoidEntries top.declaration.params.toList arguments) state finalState result :=
  CoveredTopFacts.jumpsCallReturnWith facts (CoveredJumpsKeeps.scalarHeap noCalls) (fun _ => id)
    ready call typed entry scope entryExtra
    (fun _ binding _ _ _ _ _ scalarHeap relation extension preservation =>
      ScalarHeapReady.of_bindParams scalarHeap relation binding extension preservation)
    bounded

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A body that jumps to its join points returns at the top level on placed arguments under a
further entry premise (claim level 1, all programs).** For a callee `top` of a covered module with
the premises `facts`, whose body is `CoveredJumpsReadyAt … resetCalls scalarReads ownedAt roomAt
JoinEnv.empty` at the primitives whose calls are the closed calls of `P`, at the covered fact of
its owned parameters and `extra` in the empty frame from `cost` to no headroom (`ready`), and a
further entry premise `further` that survives the steps outside the covered bodies (`keeps`),
gives `ScalarHeapReady` when `scalarReads = true` (`scalarReady`) and holds at the entry state of
the source arguments in every world extending a world of `ScalarHeapReady` at the source state of
the image (`entryFurther`): some world carries the `HeapBoundary` of the source state of the image
in the placed memory and `ScalarHeapReady` at that state and memory, and every closed call of `P`
of the name of `top` on the source arguments is matched, at every call continuation, by the call
of the generated function on the entries of the C arguments at the parameters that are not void,
at every `headroom` with room: `CoveredTopFacts.jumpsCallReturnWith` at no headroom,
`ArgumentsRelation.presentEntries`, `CountedClightCallReturnAt.returning` and `CountsReady.mono`.
-/
theorem CoveredTopFacts.jumpsReturning_of_imageArgumentsWith {P : List (Decl .impure)}
    {top : JoinedCallee program runtime} {ids : DataRuntimeHeaderClight.Identifiers}
    {primitives : Runtime.Primitives}
    {signatures : Name → Option (CountedSignature certified program runtime)} {resetCalls : Bool}
    (facts : CoveredTopFacts P top ids primitives signatures resetCalls)
    {scalarReads : Bool}
    {further : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps :
      ∀ {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {root : Option LexicalRoot},
        CoveredJumpsKeeps program runtime
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          ids.release.projection top.directContext top.lowered targetLocals root signatures
          scalarReads further)
    (scalarReady :
      scalarReads = true →
        ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
          {memory : Memory.State},
          further allocation state memory → ScalarHeapReady allocation state memory)
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (ready :
        CoveredJumpsReadyAt certified program runtime ids.release.projection
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          top.directContext top.declaration.type top.lowered.function signatures [] 0
          resetCalls scalarReads ownedAt roomAt JoinEnv.empty cost
          (fun state =>
            CoveredFact []
                (CertiLean.Runtime.ownedArguments
                  (top.declaration.params.toList.map (·.borrow))
                  (top.declaration.params.toList.map (·.fvarId))) state ∧
              extra state)
          top.code)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (typed : ParametersTyped top.declaration.params.toList inputs.sources)
    (entryExtra :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList inputs.sources
            (Source.Model.enter inputs.image.source) = some entryState →
          extra entryState)
    (entryFurther :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList inputs.sources
            (Source.Model.enter inputs.image.source) = some entryState →
        ∀ (reserved : Block → Prop) (allocation entryAllocation : BlockAllocation)
          (memory entryMemory : Memory.State),
          ScalarHeapReady allocation inputs.image.source memory →
          AllocationStateRelation ids.release.projection reserved allocation inputs.image.source
            memory →
          allocation.Extends entryAllocation → memory.PreservesExistingBlocks entryMemory →
          further entryAllocation entryState entryMemory)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd)
        (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))) :
    ∃ allocation,
      HeapBoundary ids.release.projection (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave top.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal top.lowered.function)
                    (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))
                    continuation (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue := by
  obtain ⟨allocation, boundary, related, scalarHeap⟩ :=
    HeapBoundary.of_imageArguments ids.release.projection inputs initialMemory room
  refine ⟨allocation, boundary, scalarHeap, @fun _ _ call _ isCall => ?_⟩
  exact CountedClightCallReturnAt.returning
    (facts.jumpsCallReturnWith keeps scalarReady (headroom := 0) (by rwa [Nat.zero_add]) call
      typed (by rw [List.append_nil]; exact inputs.entry unshared)
      ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩
      entryExtra entryFurther (by omega)) isCall boundary.relation
    (boundary.counts.mono (by omega))
    (fun _ held => by
      obtain ⟨_, _, lookup⟩ := held
      first | cases lookup | simp [HeapImage.noLocals] at lookup)
    scalarHeap (related.presentEntries (·.type.isVoid) top.declaration.params.toList) casted

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A body that jumps to its join points returns at the top level on placed arguments (claim level
1, all programs).** For a callee `top` of a covered module with the premises `facts`, whose body is
`CoveredJumpsReadyAt … resetCalls true ownedAt roomAt JoinEnv.empty` at the primitives whose calls
are the closed calls of `P`, at the covered fact of its owned parameters and `extra` in the empty
frame from `cost` to no headroom (`ready`), where no name has a signature (`noCalls`): some world
carries the `HeapBoundary` of the source state of the image in the placed memory and
`ScalarHeapReady` at that state and memory, and every closed call of `P` of the name of `top` on
the source arguments is matched, at every call continuation, by the call of the generated function
on the entries of the C arguments at the parameters that are not void, at every `headroom` with
room. It is `CoveredTopFacts.jumpsReturning_of_imageArgumentsWith` at the further entry premise
`ScalarHeapReady` (`CoveredJumpsKeeps.scalarHeap`, `ScalarHeapReady.of_bindParams`).
-/
theorem CoveredTopFacts.jumpsReturning_of_imageArguments {P : List (Decl .impure)}
    {top : JoinedCallee program runtime} {ids : DataRuntimeHeaderClight.Identifiers}
    {primitives : Runtime.Primitives}
    {signatures : Name → Option (CountedSignature certified program runtime)} {resetCalls : Bool}
    (facts : CoveredTopFacts P top ids primitives signatures resetCalls)
    (noCalls : ∀ name, signatures name = none)
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (ready :
        CoveredJumpsReadyAt certified program runtime ids.release.projection
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          top.directContext top.declaration.type top.lowered.function signatures [] 0
          resetCalls true ownedAt roomAt JoinEnv.empty cost
          (fun state =>
            CoveredFact []
                (CertiLean.Runtime.ownedArguments
                  (top.declaration.params.toList.map (·.borrow))
                  (top.declaration.params.toList.map (·.fvarId))) state ∧
              extra state)
          top.code)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (typed : ParametersTyped top.declaration.params.toList inputs.sources)
    (entryExtra :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList inputs.sources
            (Source.Model.enter inputs.image.source) = some entryState →
          extra entryState)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd)
        (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))) :
    ∃ allocation,
      HeapBoundary ids.release.projection (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave top.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal top.lowered.function)
                    (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))
                    continuation (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  facts.jumpsReturning_of_imageArgumentsWith (CoveredJumpsKeeps.scalarHeap noCalls) (fun _ => id)
    ready inputs initialMemory room typed entryExtra
    (fun _ binding _ _ _ _ _ scalarHeap relation extension preservation =>
      ScalarHeapReady.of_bindParams scalarHeap relation binding extension preservation)
    unshared casted

end CertiLean.CompCert.V318.Concrete.Runtime
