/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ObjTag

/-!
# Weaker final premises of the owned calls

The last index `after` of `ClosureOwnedBodyReady` and `ClosureCasesReadyOn` is the fact at the
code map that the owned calls of the body give back to the caller. A certificate at one `after`
is a certificate at every weaker one:

* `CountedClightCallRunAboveTo.mono_after`: a call run to the states of `after` is a call run to
  the states of every `weaker` fact that `after` implies at the final source state.
* `ClosureOwnedBodyReady.mono_after` and `ClosureCasesReadyOn.mono_after`: a body certified at
  `after` is certified at every `weaker` fact that `after` implies at every code map, world,
  source state and memory. At `weaker := True` the certificate at the closure heap relation is
  the certificate at the default index.

All results hold for every program, runtime, callee, code map and body. They state no simulation
by themselves: they move certificates between final premises.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A `CountedClightCallRunAboveTo` to the states of `after` is one to the states of `weaker` when
`after` implies `weaker` at the final source state. -/
theorem CountedClightCallRunAboveTo.mono_after {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop}
    {headroom finalHeadroom : Nat} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    {good after weaker : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (weaken :
      ∀ allocation memory, after allocation finalState memory → weaker allocation finalState memory)
    (run :
      CountedClightCallRunAboveTo above good after program runtime projectionIds function
        resultTyped headroom finalHeadroom arguments state finalState result) :
    CountedClightCallRunAboveTo above good weaker program runtime projectionIds function
      resultTyped headroom finalHeadroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary holds relation counts goodAt valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
      finalCounts, finalAfter, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary holds relation counts goodAt valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
    finalCounts, weaken _ _ finalAfter, valueRelated, typed⟩

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {paps : List Name}
  {after weaker : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}

/-- A body certified by `ClosureOwnedBodyReady … after` is certified at every `weaker` fact that
`after` implies (`weaken`): the runs of its owned calls end at `weaker`
(`CountedClightCallRunAboveTo.mono_after`), and every other node carries the index over. -/
theorem ClosureOwnedBodyReady.mono_after
    (weaken :
      ∀ code allocation state memory,
        after code allocation state memory → weaker code allocation state memory)
    {owned borrowed : List FVarId} {room : Nat} {body : Code .impure}
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room body after) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room body weaker := by
  revert weaken
  induction ready with
  | closure ready =>
      intro weaken
      exact .closure ready
  | increment includes header small source nextReady nextReady_ih =>
      intro weaken
      exact .increment includes header small source (nextReady_ih weaken)
  | projection projectionIds_eq certificate composites_eq valueShape objectType source fresh
      nextReady nextReady_ih =>
      intro weaken
      exact .projection projectionIds_eq certificate composites_eq valueShape objectType source
        fresh (nextReady_ih weaken)
  | decrement decrementRefinement header includes member nextReady nextReady_ih =>
      intro weaken
      exact .decrement decrementRefinement header includes member (nextReady_ih weaken)
  | scalarIf discriminantType route armsJoins armsReady armsReady_ih =>
      intro weaken
      exact .scalarIf discriminantType route armsJoins
        (fun alternative member => armsReady_ih alternative member weaken)
  | widen fit ready ready_ih =>
      intro weaken
      exact .widen fit (ready_ih weaken)
  | decrementKnown decrementRefinement header includes fit member nextReady nextReady_ih =>
      intro weaken
      exact .decrementKnown decrementRefinement header includes fit member (nextReady_ih weaken)
  | ownedCall call notTail variables runs nextReady =>
      intro weaken
      exact .ownedCall call notTail variables
        (fun {_} applications resultsObjects {_ _ _ _} holds fits typed evaluation closed =>
          (runs applications resultsObjects holds fits typed evaluation closed).imp_right
            (CountedClightCallRunAboveTo.mono_after fun _ _ => weaken _ _ _ _))
        nextReady
  | scalarSwitch discriminantType route armsJoins armsReady armsReady_ih =>
      intro weaken
      exact .scalarSwitch discriminantType route armsJoins
        (fun alternative member => armsReady_ih alternative member weaken)
  | unbox projectionIds_eq certificate boxingRefinement scalar valueShape declarationType fresh
      nextReady nextReady_ih =>
      intro weaken
      exact .unbox projectionIds_eq certificate boxingRefinement scalar valueShape declarationType
        fresh (nextReady_ih weaken)
  | scalarLiteral literalRefinement valueShape scalarLiteral fresh nextReady nextReady_ih =>
      intro weaken
      exact .scalarLiteral literalRefinement valueShape scalarLiteral fresh (nextReady_ih weaken)
  | box includes scalarBoxHeader boxingRefinement littleEndian valueShape tagged fresh nextReady
      nextReady_ih =>
      intro weaken
      exact .box includes scalarBoxHeader boxingRefinement littleEndian valueShape tagged fresh
        (nextReady_ih weaken)
  | apply header value_eq size_eq objectType bounded argumentTypes erasedBox arguments_eq perm fresh
      keeps rooms nextReady nextReady_ih =>
      intro weaken
      exact .apply header value_eq size_eq objectType bounded argumentTypes erasedBox arguments_eq
        perm fresh keeps rooms (nextReady_ih weaken)
  | ownedPapCall call notTail variables runs nextReady =>
      intro weaken
      exact .ownedPapCall call notTail variables
        (fun {_} applications resultsObjects pointers {_ _ _ _} holds fits typed evaluation closed =>
          (runs applications resultsObjects pointers holds fits typed evaluation closed).imp_right
            (CountedClightCallRunAboveTo.mono_after fun _ _ => weaken _ _ _ _))
        nextReady
  | natural literalHeader literalRefinement valueShape range objectType fresh nextReady
      nextReady_ih =>
      intro weaken
      exact .natural literalHeader literalRefinement valueShape range objectType fresh
        (nextReady_ih weaken)


/-- A body certified by `ClosureCasesReadyOn … after` is certified at every `weaker` fact that
`after` implies (`weaken`): its owned bodies by `ClosureOwnedBodyReady.mono_after`, and every
other node carries the index over. -/
theorem ClosureCasesReadyOn.mono_after
    (weaken :
      ∀ code allocation state memory,
        after code allocation state memory → weaker code allocation state memory)
    {applies : Bool} {kinded : List FVarId} {tails : Bool} {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {body : Code .impure}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines owned borrowed room tagged shared body after) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies kinded tails spines owned borrowed room tagged shared body weaker := by
  revert weaken
  induction ready with
  | owned ready untailed =>
      intro weaken
      exact .owned (ClosureOwnedBodyReady.mono_after weaken ready) untailed
  | objectCases member layer discriminantObject armsJoins armsReady armsReady_ih =>
      intro weaken
      exact .objectCases member layer discriminantObject armsJoins
        (fun alternative member => armsReady_ih alternative member weaken)
  | decrementShared decrementRefinement header includes member nextReady nextReady_ih =>
      intro weaken
      exact .decrementShared decrementRefinement header includes member (nextReady_ih weaken)
  | apply allowed header value_eq size_eq objectType bounded argumentTypes arguments_eq perm fresh
      outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes rooms nextReady
      nextReady_ih =>
      intro weaken
      exact .apply allowed header value_eq size_eq objectType bounded argumentTypes arguments_eq
        perm fresh outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes rooms
        (nextReady_ih weaken)
  | applyCases allowed header value_eq size_eq objectType bounded argumentTypes erasedBox
      arguments_eq perm fresh outside kindedOutside spinesFresh unshared keeps keepsUnreached
      keepsShapes rooms returnsConstructors layer resultObject armsJoins armsReady armsReady_ih =>
      intro weaken
      exact .applyCases allowed header value_eq size_eq objectType bounded argumentTypes erasedBox
        arguments_eq perm fresh outside kindedOutside spinesFresh unshared keeps keepsUnreached
        keepsShapes rooms returnsConstructors layer resultObject armsJoins
        (fun alternative member => armsReady_ih alternative member weaken)
  | increment includes header small source nextReady nextReady_ih =>
      intro weaken
      exact .increment includes header small source (nextReady_ih weaken)
  | decrementOwned decrementRefinement header includes member taggedOwned unshared nextReady
      nextReady_ih =>
      intro weaken
      exact .decrementOwned decrementRefinement header includes member taggedOwned unshared
        (nextReady_ih weaken)
  | projection projectionIds_eq certificate composites_eq valueShape objectType source fresh outside
      kindedOutside sharedFresh spinesPass nextReady nextReady_ih =>
      intro weaken
      exact .projection projectionIds_eq certificate composites_eq valueShape objectType source
        fresh outside kindedOutside sharedFresh spinesPass (nextReady_ih weaken)
  | decrementOwnedKnown decrementRefinement header includes fit member taggedOwned unshared
      nextReady nextReady_ih =>
      intro weaken
      exact .decrementOwnedKnown decrementRefinement header includes fit member taggedOwned unshared
        (nextReady_ih weaken)
  | objectCasesKinded member live layer discriminantObject armsJoins armsReady armsReady_ih =>
      intro weaken
      exact .objectCasesKinded member live layer discriminantObject armsJoins
        (fun alternative member => armsReady_ih alternative member weaken)
  | unbox projectionIds_eq certificate boxingRefinement scalar valueShape declarationType fresh
      outside kindedOutside sharedFresh spinesOutside nextReady nextReady_ih =>
      intro weaken
      exact .unbox projectionIds_eq certificate boxingRefinement scalar valueShape declarationType
        fresh outside kindedOutside sharedFresh spinesOutside (nextReady_ih weaken)
  | scalarIf discriminantType route armsJoins armsReady armsReady_ih =>
      intro weaken
      exact .scalarIf discriminantType route armsJoins
        (fun alternative member => armsReady_ih alternative member weaken)
  | selfTail allowed site header passed moved =>
      intro weaken
      exact .selfTail allowed site header passed moved
  | ret fvarId =>
      intro weaken
      exact .ret fvarId
  | literal literalRefinement valueShape scalarLiteral fresh outside kindedOutside sharedFresh
      spinesOutside nextReady nextReady_ih =>
      intro weaken
      exact .literal literalRefinement valueShape scalarLiteral fresh outside kindedOutside
        sharedFresh spinesOutside (nextReady_ih weaken)
  | objectCasesSpine member live layer discriminantObject armsJoins armsReady armsReady_ih =>
      intro weaken
      exact .objectCasesSpine member live layer discriminantObject armsJoins
        (fun alternative member => armsReady_ih alternative member weaken)


end

end CertiLean.CompCert.V318.Concrete.Runtime
