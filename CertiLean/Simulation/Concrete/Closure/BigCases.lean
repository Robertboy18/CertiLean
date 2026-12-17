/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ObjTagFacts
import CertiLean.Simulation.Concrete.Closure.ObjTagOthers
import CertiLean.Simulation.Concrete.Closure.OwnedBody
import CertiLean.Simulation.Concrete.Closure.Projection
import CertiLean.Simulation.Concrete.Closure.RefCountWith

/-!
# A big number held across object `cases` in front of the closure application that consumes it

The result `m` of a `let m := Nat.sub a b` may be a big number, an `.mpz` object, which no owned
local may hold (`ReleaseReady` asks every reached object to cascade). `ClosureOwnedBodyReady`
covers a `Nat.sub` let right before the closure application that consumes it
(`ClosureOwnedBodyReady.natArithApply`). This module covers the result held across decrements,
increments, field projections and object `cases`, consumed by a closure application in each arm,
the shape of the splitters of `match n, l with | 0, _ | _ + 1, [] | n + 1, _ :: _`:

* `State.DropsBig.increment`: every source increment keeps `State.DropsBig drops`;
* `State.read_of_natGrow` and `ObjectTagDiscriminant.natGrow`: a `Nat` call that keeps the state
  or allocates one big number keeps every local and every constructor value;
* `ClosureBigCasesReadyOn … big owned borrowed room tagged code`: `code` reaches, through
  decrements of owned locals (with or without a field count), increments, field projections and
  object `cases` on the locals of `tagged`, closure applications each of which consumes the big
  local `big` beside owned locals, each in front of a body of `ClosureOwnedBodyReady`;
* `ClosureBigCasesReadyOn.closureCountedRecursiveWith`: every such code has the closure simulation
  at the fact that `owned` and `borrowed` are ready, the counts have room for `room`, the locals of
  `tagged` hold constructor values and `big` reads big numbers only (`State.DropsBig [big]`), at
  every list of further entry premises that the steps keep, when the bodies after the applications
  have theirs (`leaf`);
* `ClosureBigCasesReadyOn.natLetRecursiveWith`: a `Nat` call `let` whose result is the big local of
  such a code has the closure simulation at the fact without `State.DropsBig`.

All results hold for every program, runtime, module, primitives, code map and certificate.
-/

namespace CertiLean.Runtime

/-- Every source increment keeps `State.DropsBig drops`: it keeps the locals and the frontier and
changes the count of one object at most, never a payload. -/
theorem State.DropsBig.increment {drops : List Lean.FVarId} {state later : State}
    (big : state.DropsBig drops) {value : Value} {count : Nat} {check persistent : Bool}
    (increment : Increment value count check persistent state later) :
    later.DropsBig drops := by
  cases increment with
  | persistent | taggedChecked => exact big
  | heap lookup =>
      refine big.of_kept (fun _ _ => rfl) (MpzKept.below ?_ (Nat.le_refl _))
      exact MpzKept.replaceObject lookup fun _ mpz => mpz


/-- The result of a `Nat` call that either keeps the state or allocates one big number keeps
every local. -/
theorem State.read_of_natGrow {state finalState : State} {result : Value}
    (grows : (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
      ∃ n, (finalState, result) = state.allocate (HeapObject.initialMPZ n))
    (fvarId : Lean.FVarId) : finalState.read fvarId = state.read fvarId := by
  rcases grows with ⟨rfl, -⟩ | ⟨n, allocated⟩
  · rfl
  · obtain rfl : finalState = _ := congrArg Prod.fst allocated
    rfl

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

/--
`ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions callee paps
contracts big owned borrowed room tagged code`: `code` is a `cases` on a local `discriminant` among
`tagged` (`member`), of object type in the context of `callee` (`discriminantObject`), at a runtime
with the object-tag layer (`layer`), whose arms emit no join point (`armsJoins`) and are certified
at the same lists (`objectCases`), or a nonpersistent increment `inc x n c false` by
`n ≤ LEAN_RC_INC_MAX` of a local `x` among `owned` or `borrowed` (`source`), at a runtime with the
reference-count layer, in front of a code certified at `List.replicate n x ++ owned` and room
`room` (`increment`, at room `room + n`), or a decrement `dec x 1 c false none` of an owned local
`x` (`member`), at a runtime with the reference-count layer, in front of a code certified at
`owned.erase x`, no borrowed local and the locals `kept` of `tagged` (`keptTagged`) that are owned
other than `x` (`keptOwned`) (`decrementOwned`), or a field projection `let y := x.i` of an owned or
borrowed local `x` (`source`) with an object type, whose name `y` is none of `owned`, `tagged` and
`big` (`fresh`, `outside`, `bigFresh`), at the projection identifiers of the generated-main inline
header, in front of a code certified at `y :: borrowed` (`projection`), or a closure application
`let z := f y₁ … yₙ` with the fields of `ClosureOwnedBodyReady.natArithApply` for its application,
whose non-erased arguments are a permutation `order` of the owned locals `consumed` and `big`
(`order_perm`, `arguments_eq`), `owned` a permutation of `f :: consumed ++ rest`, for primitives
whose closure applications keep the worklists beside big numbers (`ApplicationsKeepReadyBig`) and
the room (`ApplicationsKeepRoom`), in front of a code certified by
`ClosureOwnedBodyReady … (z :: rest) [] room` at the Nat call map `contracts` (`applyBig`), or a
decrement `dec x 1 c false (some n)` with the field count `n < 2 ^ 32` (`fit`) at the lists of
`decrementOwned` (`decrementOwnedKnown`).
-/
inductive ClosureBigCasesReadyOn
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime) (paps : List Name)
    (contracts : Name → Option Clight.Function) (big : FVarId) :
    List FVarId → List FVarId → Nat → List FVarId → Code .impure →
      optParam ((Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop)
        (fun _ _ _ _ => True) → Prop where
  | objectCases
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged : List FVarId}
      {discriminant : FVarId} {typeName : Name}
      {resultType : Expr}
      {alternatives : List (Alt .impure)}
      (member : discriminant ∈ tagged)
      (layer : ObjectTagLayer program runtime)
      (discriminantObject :
        (callee.directContext.localType discriminant).any Direct.isObjectType = true)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions
            callee paps contracts big owned borrowed room tagged alternative.getCode after) :
      ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps contracts big owned borrowed room tagged
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after
  | increment
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged : List FVarId}
      {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (nextReady :
        ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps contracts big (List.replicate count objectId ++ owned) borrowed room tagged
          next after) :
      ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps contracts big owned borrowed (room + count) tagged
        (.inc objectId count check false next) after
  | decrementOwned
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged kept : List FVarId}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (member : objectId ∈ owned)
      (keptTagged : ∀ x ∈ kept, x ∈ tagged)
      (keptOwned : ∀ x ∈ kept, x ∈ owned.erase objectId)
      (nextReady :
        ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps contracts big (owned.erase objectId) [] room kept next after) :
      ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps contracts big owned borrowed room tagged (.dec objectId 1 check false none next) after
  | projection
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (bigFresh : big.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps contracts big owned (declaration.fvarId :: borrowed) room tagged next after) :
      ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps contracts big owned borrowed room tagged (.let declaration next) after
  | applyBig
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged : List FVarId}
      {application : LetDecl .impure} {next : Code .impure}
      {closure : FVarId}
      {arguments : Array (Arg .impure)}
      {arity : ClosureApplicationHeaderClight.FixedArity}
      {consumed rest order : List FVarId}
      (header :
        ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader arity)
      (value_eq : application.value = .fvar closure arguments)
      (size_eq : arguments.size = arity.value)
      (objectType : Direct.ofImpureType application.type = .ok Surface.CType.leanObjectPointer)
      (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
      (argumentTypes :
        CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
          (List.replicate (arity.value + 1)
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
      (erasedBox :
        Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (order_perm : order.Perm (consumed ++ [big]))
      (arguments_eq : arguments.toList.filter (· != .erased) = order.map .fvar)
      (perm : owned.Perm (closure :: consumed ++ rest))
      (fresh : ∀ other ∈ rest, other.name ≠ application.fvarId.name)
      (keeps : CertiLean.Runtime.ApplicationsKeepReadyBig primitives.applyClosure)
      (rooms : ApplicationsKeepRoom room primitives.applyClosure)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps (application.fvarId :: rest) [] room next after contracts) :
      ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps contracts big owned borrowed room tagged (.let application next) after
  | decrementOwnedKnown
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged kept : List FVarId}
      {objectId : FVarId} {check : Bool} {objects : Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (fit : objects < 2 ^ 32)
      (member : objectId ∈ owned)
      (keptTagged : ∀ x ∈ kept, x ∈ tagged)
      (keptOwned : ∀ x ∈ kept, x ∈ owned.erase objectId)
      (nextReady :
        ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps contracts big (owned.erase objectId) [] room kept next after) :
      ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps contracts big owned borrowed room tagged
        (.dec objectId 1 check false (some objects) next) after

/-- A constructor value stays one across a `Nat` call that either keeps the state or allocates one
big number above every object of the heap. -/
theorem ObjectTagDiscriminant.natGrow {state finalState : CertiLean.Runtime.State}
    {result value : CertiLean.Runtime.Value} (tagged : ObjectTagDiscriminant state value)
    (below : state.HeapBelowNext)
    (grows : (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
      ∃ n, (finalState, result) =
        state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)) :
    ObjectTagDiscriminant finalState value := by
  rcases grows with ⟨rfl, -⟩ | ⟨n, allocated⟩
  · exact tagged
  · obtain rfl : finalState = _ := congrArg Prod.fst allocated
    exact tagged.of_constructors fun address _ lookup _ =>
      (state.allocate_preserves_lookup _ _ (Nat.ne_of_lt (below _ _ lookup))).trans lookup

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
  {code : Name → Value}
  (checkedProgramInput : program.input = certified.program)
  {R : Source.CallRel (Runtime.model primitives)}
  (closed :
    ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
  (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
  (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
  (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
  (resultsObjects :
    ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
      {state finalState : Runtime.State} {result : Runtime.Value},
      primitives.applyClosure closureValue values state finalState result → result.IsObject)

include checkedProgramInput closed refined entries applications resultsObjects

omit closed refined entries applications in
/--
**The simulation of a big number held across object `cases` in front of the closure applications
that consume it, at further entry premises.**

For every call relation `R` and closure primitive whose results are objects (`resultsObjects`), at
the entry locals `targetLocals` of `callee.lowered.function` (`allocated`, so no local shadows
`lean_obj_tag`), every code certified by `ClosureBigCasesReadyOn … paps contracts big owned borrowed
room tagged` whose returns have the representation of `returnType` has a
`ClosureCountedRecursiveWith` simulation over the primitives with calls `R` at the result relation
`relation` of the call continuation framed at `returnType`, at `code`, headroom 0, the further
entry premises `extra` and the fact that `owned` and `borrowed` are `OwnedLocalsReady` at
`closures := true`, the counts have room for `room`, every local of `tagged` holds a constructor
value (`ObjectTagDiscriminant`) and `big` reads big numbers only (`State.DropsBig [big]`), when the
closure applications of the certificate keep the members of `extra` (`applicationsWith`), every
member of `extra` survives target-only activity that preserves every existing block (`preserves`),
count writes (`decrements`), releases (`releases`), a source increment and its target effect
(`increments`) and a `let` run as a call with the assignment of a local block (`letAssigns`), and
the bodies of `ClosureOwnedBodyReady` at the Nat call map `contracts` have such a simulation at the
fact of `ClosureOwnedBodyReady.closureCountedRecursiveWith` (`leaf`). By induction on the
certificate: for a `cases` `ClosureCountedRecursiveWith.objectTag` over the arms, whose callee
`lean_obj_tag` returns the tag of a constructor value (`ObjectTagCalleeRuns.of_shape`); for an
increment `ClosureCountedRecursiveWith.incZero` (`OwnedLocalsReady.increment`,
`CountsFit.increment`, `ObjectTagDiscriminant.increment`, `State.DropsBig.increment`); for a
decrement of an owned local `ClosureCountedRecursiveWith.decCall` at the owned locals ready
(`DecrementReady.of_ownedLocalsReady`, `OwnedLocalsReady.release`,
`ObjectTagDiscriminant.decrementOwned`, `State.DropsBig.decrement`); for a decrement with a field
count `ClosureCountedRecursiveWith.decKnownCall`, whose source decrement is a synchronous release
(`ReferenceDecrement.exists_release_of_known`, `ObjectTagDiscriminant.release`), when the further
entry premises also survive erasures and frees (`erases`, `frees`); for a field projection
`ClosureCountedRecursiveWith.projectionLet` (`OwnedLocalsReady.projection`, `CountsFit.write`,
`ObjectTagDiscriminant.of_heap_eq`, `State.DropsBig.write` at a name other than `big`); for a
closure application `ClosureCountedRecursiveWith.closureApplicationLet`, whose application keeps
the owned locals ready beside the big numbers read by `big` (`OwnedLocalsReady.applyClosure_big`)
and the room (`ApplicationsKeepRoom`), in front of `leaf`.
-/
theorem ClosureBigCasesReadyOn.closureCountedRecursiveWith
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name} {contracts : Name → Option Clight.Function} {big : FVarId}
    {owned borrowed : List FVarId} {room : Nat} {tagged : List FVarId}
    {body : Code .impure}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (ready :
      ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps contracts big owned borrowed room tagged body after)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {relation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ExecResult (Runtime.model { primitives with call := R }) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (leaf :
      ∀ {owned borrowed : List FVarId} {room : Nat} {body : Code .impure}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
            callee paps owned borrowed room body after contracts →
          ReturnTypeReadiness.CodeReady callee.directContext returnType body →
          ClosureCountedRecursiveWith program runtime { primitives with call := R }
            projectionIds callee.directContext callee.lowered functionContinuation
            executionContinuation targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0
            (fun source =>
              CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                CountsFit room source)
            extra body) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
            CountsFit room source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          source.DropsBig [big])
      extra body := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  induction ready generalizing executionContinuation with
  | objectCases member layer discriminantObject armsJoins _ armsRecursive =>
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have objectTagAbsent :=
        callee.functionNames.objectTagLocalAbsent allocated
            (InlineHeaderClight.objectTagIdentifiers ids)
          identifier
      obtain ⟨_, discriminantLookup, objectType⟩ := (Option.any_eq_true ..).mp discriminantObject
      refine ClosureCountedRecursiveWith.objectTag slice identifier leanObjectType
        compatibility objectTagAbsent discriminantLookup objectType
        (.of_shape slice fun _ value holds read => holds.2.1 _ member value read) preserves
        armsJoins (fun alternative member armContinuation armCall => ?_)
      have arm :=
        armsRecursive alternative member (returnsReady.alternative member) leaf
          (executionContinuation := armContinuation)
      rw [armCall] at arm
      exact arm
  | @increment _ owned borrowed room tagged objectId count check next includes header small
      incremented _ nextRecursive =>
      exact
        ClosureCountedRecursiveWith.incZero (certified := certified)
          (primitives := { primitives with call := R }) includes checkedProgramInput header
          directTarget callee.functionNames
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                CountsFit (room + count) source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              source.DropsBig [big])
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady (List.replicate count objectId ++ owned)
                borrowed source true ∧ CountsFit room source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              source.DropsBig [big])
          small
          (fun {sourceState _ value} holds read step => by
            have reads := funext (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step)
            have fits : ∀ address object references, value = .heap address →
                sourceState.heap address = some object →
                  object.header.references = .singleThreaded references →
                    references + count < 2 ^ 31 := by
              intro address object _ _ lookup counted
              have fits := holds.1.2.mono (Nat.le_add_left count room) address object lookup
              rw [counted] at fits
              exact fits
            refine ⟨⟨holds.1.1.increment incremented read fits step, holds.1.2.increment step⟩,
              fun x member value valueRead => ?_, holds.2.2.increment step⟩
            rw [reads] at valueRead
            exact ObjectTagDiscriminant.increment step (holds.2.1 x member value valueRead))
          increments
          (nextRecursive returnsReady.increment_next leaf)
  | @decrementOwned _ owned borrowed room tagged kept objectId check next decrementRefinement
      header includes member keptTagged keptOwned _ nextRecursive =>
      exact
        ClosureCountedRecursiveWith.decCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          callee.functionNames
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                CountsFit room source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              source.DropsBig [big])
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady (owned.erase objectId) [] source true ∧
                CountsFit room source) ∧
              (∀ x ∈ kept, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              source.DropsBig [big])
          (fun holds => DecrementReady.of_ownedLocalsReady holds.1.1 member)
          (fun holds read decrement => by
            have heading := holds.1.1.perm (List.perm_cons_erase member)
            refine ⟨⟨?_, holds.1.2.decrement decrement⟩,
              fun x xMember value valueRead =>
                have earlier := (decrement.preserves_read x).symm.trans valueRead
                ObjectTagDiscriminant.decrementOwned holds.1.1 member read decrement
                  (keptOwned x xMember) earlier (holds.2.1 x (keptTagged x xMember) value earlier),
              holds.2.2.decrement decrement⟩
            cases decrement with
            | taggedChecked payload =>
                exact heading.release read (.tail (.tagged payload [] _) (.refl [] _))
            | genericHeap _ release => exact heading.release read release)
          decrements releases preserves
          (nextRecursive returnsReady.decrement_next leaf)
  | @projection _ owned borrowed room tagged declaration next index objectId
      projectionIds_eq certificate composites_eq valueShape objectType projected fresh outside
      bigFresh _ nextRecursive =>
      subst projectionIds_eq
      exact
        ClosureCountedRecursiveWith.projectionLet certificate composites_eq
          callee.functionNames compatibility valueShape objectType
          (fun {sourceState object result} holds read projection => by
            have heap_eq :=
              CertiLean.Runtime.State.write_heap sourceState declaration.fvarId result
            refine ⟨⟨holds.1.1.projection projected read projection fresh, holds.1.2.write _ _⟩,
              fun x member value valueRead => ?_, holds.2.2.write ?_⟩
            · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x member)]
                at valueRead
              exact (holds.2.1 x member value valueRead).of_heap_eq heap_eq
            · intro other member same
              obtain rfl := List.mem_singleton.mp member
              exact absurd same bigFresh)
          letAssigns (nextRecursive returnsReady.letDecl_next leaf)
  | @applyBig _ owned borrowed room tagged application next closure arguments arity consumed
      rest order header value_eq size_eq objectType bounded argumentTypes erasedBox order_perm
      arguments_eq perm fresh keeps rooms nextReady =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      have functionAllocation := located.entry.invariant.localEntry.functionAllocation
      have argumentsSetup :
          CallArgumentsSetups { primitives with call := R } program runtime projectionIds
            callee.directContext targetLocals (.fvar closure :: arguments.toList)
            (List.replicate (arity.value + 1)
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) := by
        by_cases erased : Arg.erased ∈ arguments.toList
        · obtain ⟨boxHeader⟩ := erasedBox erased
          exact AllocationRemainingFVarReads.callArgumentsSetups boxHeader compatibility
            (fun temps memory =>
              Clight1.BoxCallExecution.resolvedTarget (temps := temps)
                certified boxHeader
                (checkedProgramInput ▸ Laws.globalEnvironment program runtime memory)
                (Laws.functionClassification program runtime)
                (functionAllocation.elim (·.localAbsent
                  (callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
                    boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
                    boxHeader.runtime.initialization.boxIdentifier_eq))))
            argumentTypes
        · refine AllocationRemainingFVarReads.callArgumentsSetups_of_variables argumentTypes ?_
          intro argument member same
          subst same
          rcases List.mem_cons.mp member with head | tail
          · cases head
          · exact erased tail
      exact
        ClosureCountedRecursiveWith.closureApplicationLet header value_eq size_eq
          objectType (by cases next <;> simp [Direct.isTailCall, value_eq])
          (fun temps memory =>
            Closure.applicationTarget_of_function_entry certified program checkedProgramInput
              runtime arity header (temps := temps) (memory := memory) functionAllocation
              (callee.functionNames.runtimeIdentifierAbsent _ header.identifier
                (ClosureApplicationFunctionNames.fixedGeneratedNameSeparation _ arity)
                header.identifier_eq))
          argumentsSetup bounded argumentTypes applicationsWith resultsObjects
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                CountsFit room source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              source.DropsBig [big])
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady (application.fvarId :: rest) [] source true ∧
              (CountsFit 0 source → CountsFit room source))
          (fun {sourceState _ _} holds _ step => by
            rw [value_eq] at step
            obtain ⟨closureValue, values, read, evaluation, applied⟩ := step.closureApply_inv
            obtain ⟨others, reads, erased⟩ := evaluation.perm_erased arguments_eq
            replace reads := reads.trans ((order_perm.filterMap _).append_right others)
            have reads' : values.Perm (consumed.filterMap sourceState.read ++ others ++
                [big].filterMap sourceState.read) := by
              rw [List.filterMap_append, List.append_assoc] at reads
              rw [List.append_assoc]
              exact reads.trans (List.Perm.append_left _ List.perm_append_comm)
            refine ⟨CertiLean.Runtime.OwnedLocalsReady.applyClosure_big keeps holds.1.1 perm
                read reads' erased ?_
                applied (applicationsWith _ _ _ _ _ applied).1 fresh,
              fun fits => (rooms applied holds.1.2 (fits.of_heap_eq rfl)).write _ _⟩
            intro value member address named
            obtain ⟨x, xMember, xRead⟩ := List.mem_filterMap.mp member
            exact holds.2.2 xMember (xRead.trans (congrArg some named)))
          preserves letAssigns
          (by
            intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
              allocation targetMemory sourceState located counts holds
            exact
              leaf nextReady returnsReady.letDecl_next reservedValid rootAvoids rootBelow
                localsUnreserved located counts
                ⟨holds.1, holds.2 (CountsFit.of_countsReady counts)⟩)
          reservedValid rootAvoids rootBelow localsUnreserved located
  | @decrementOwnedKnown _ owned borrowed room tagged kept objectId check objects next
      decrementRefinement header includes fit member keptTagged keptOwned _ nextRecursive =>
      exact
        ClosureCountedRecursiveWith.decKnownCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          directTarget callee.functionNames
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                CountsFit room source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              source.DropsBig [big])
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady (owned.erase objectId) [] source true ∧
                CountsFit room source) ∧
              (∀ x ∈ kept, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              source.DropsBig [big])
          fit (fun holds read => holds.1.1.1.releaseReady member read)
          (fun holds read decrement => by
            obtain ⟨_, release⟩ :=
              decrement.exists_release_of_known
                (fun _ equal => holds.1.1.1.releaseReady member (by rw [← equal]; exact read))
                holds.1.1.2.1
            exact
              ⟨⟨(holds.1.1.perm (List.perm_cons_erase member)).release read release,
                  holds.1.2.release release⟩,
                fun x xMember value valueRead =>
                  have earlier := (release.preserves_read x).symm.trans valueRead
                  ObjectTagDiscriminant.release holds.1.1 member read release
                    (keptOwned x xMember) earlier
                    (holds.2.1 x (keptTagged x xMember) value earlier),
                holds.2.2.decrement decrement⟩)
          decrements releases erases frees preserves
          (nextRecursive returnsReady.decrement_next leaf)

omit closed refined entries applications in
/--
**The simulation of a `Nat` call whose result, possibly a big number, is held across object
`cases` in front of the closure applications that consume it.**

For every call relation `R` and closure primitive whose results are objects (`resultsObjects`), a
`let` of `declaration` run as a direct call of `callee.lowered.function` (`call`, `lowering`, not a
tail call) whose source call either keeps the state or allocates one big number (`grows`), runs at
the Nat call map `contracts` (`runs`, `natCalls`) and whose calls of `R` are closed calls of `P`
(`calledClosed`), followed by a code certified by `ClosureBigCasesReadyOn … contracts
declaration.fvarId owned borrowed room tagged`, has a `ClosureCountedRecursiveWith` simulation at
the further entry premises `extra` and the fact that `owned` and `borrowed` are `OwnedLocalsReady`
at `closures := true`, the counts have room for `room` and every local of `tagged` holds a
constructor value, when `declaration` names no local of `owned`, `borrowed` or `tagged` and the
steps keep the members of `extra` as in `ClosureBigCasesReadyOn.closureCountedRecursiveWith`, whose
result gives the code after the `let` at the fact that adds `State.DropsBig [declaration.fvarId]`
(`OwnedLocalsReady.natLetFact`, `ObjectTagDiscriminant.natGrow`).
-/
theorem ClosureBigCasesReadyOn.natLetRecursiveWith
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name} {contracts : Name → Option Clight.Function}
    {owned borrowed : List FVarId} {room : Nat} {tagged : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure}
    {targets : Name → Option Clight.Function}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (call :
      CallLetTarget program callee.directContext callee.lowered.function targets declaration)
    (lowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal callee.directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        call.arguments.toList.mapM (Direct.emitArg callee.directContext) = .ok surfaceArguments →
        surfaceArguments.length = call.function.parameters.length →
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok ((setup, clightArguments), argumentState) →
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
            call.function.returnType,
          ∃ surfaceFunction surfaceResult,
            Direct.emitLet callee.directContext declaration =
                .ok [projectionSurfaceStatement destination surfaceFunction
                  surfaceArguments surfaceResult] ∧
              (ToClight.lowerStatement LP64ClightContext.context
                  (projectionSurfaceStatement destination surfaceFunction
                    surfaceArguments surfaceResult)).run loweringState =
                .ok
                  (.sequence
                    (.sequence (Clight.Statement.makeSeq setup)
                      (.call (some fresh.identifier)
                        (.variable call.identifier
                          (ClightSemantics.functionType call.function))
                        clightArguments))
                    (.assign (ToClight.localExpr destination.generatedLocal.binding)
                      (.tempVariable fresh.identifier call.function.returnType)),
                    fresh.finalState))
    (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
    (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
    (grows :
      ∀ {values : List Runtime.Value} {sourceState evaluatedState : Runtime.State}
        {result : Runtime.Value},
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave call.name values sourceState evaluatedState result →
          (evaluatedState = sourceState ∧ ∀ address, result ≠ .heap address) ∨
            ∃ n, (evaluatedState, result) =
              sourceState.allocate (CertiLean.Runtime.HeapObject.initialMPZ n))
    (runs :
      ∀ {code : Name → Value}
        {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)},
        CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds
          P contracts primitives.call →
        ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
          {result : Runtime.Value},
          CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState true →
          CountsFit room sourceState →
          SourceStateTyped callee.directContext sourceState →
          EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave call.name values sourceState evaluatedState
            result →
          (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
            CountedClightCallRunAboveTo (fun _ _ _ => True) (ClosureHeapAnd code extra)
              (ClosureHeapAnd code extra) program runtime projectionIds call.function
              (fun value => GeneratedValueType value declaration.type) 0 0 values sourceState
              evaluatedState result)
    (calledClosed :
      ∀ {values : List Runtime.Value} {sourceState evaluatedState : Runtime.State}
        {result : Runtime.Value},
        R call.name values sourceState evaluatedState result →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave call.name values sourceState evaluatedState result)
    (freshOwned : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
    (freshTagged : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
    (roomFits : 1 + room < 2 ^ 31)
    (nextReady :
      ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps contracts declaration.fvarId owned borrowed room tagged next after)
    {returnType : Expr}
    (returnsReady :
      ReturnTypeReadiness.CodeReady callee.directContext returnType (.let declaration next))
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {relation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ExecResult (Runtime.model { primitives with call := R }) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (natCalls :
      CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds P
        contracts primitives.call)
    (leaf :
      ∀ {owned borrowed : List FVarId} {room : Nat} {body : Code .impure}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
            callee paps owned borrowed room body after contracts →
          ReturnTypeReadiness.CodeReady callee.directContext returnType body →
          ClosureCountedRecursiveWith program runtime { primitives with call := R }
            projectionIds callee.directContext callee.lowered functionContinuation
            executionContinuation targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0
            (fun source =>
              CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                CountsFit room source)
            extra body) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
            CountsFit room source) ∧
          ∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value)
      extra (.let declaration next) := by
  refine ClosureCountedRecursiveWith.iff_bundled.mpr
    (LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
      (primitives := { primitives with call := R }) (headroom := 0) (nextHeadroom := 0)
      (fact := fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
            CountsFit room source) ∧
          ∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value)
      (nextFact := fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
            CountsFit room source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          source.DropsBig [declaration.fvarId])
      (extra := ClosureHeapAnd code extra)
      (nextExtra := fun allocation sourceState targetMemory =>
        AllocationStateRelation projectionIds (LocalBlock targetLocals) allocation sourceState
            targetMemory ∧
          ClosureHeapAnd code extra allocation sourceState targetMemory)
      (above := fun blocks _ _ => ∀ block, LocalBlock targetLocals block → blocks block)
      (ClosureHeapAnd.keepsPreserveTarget code preserves) ?store
      (fun _ _ _ inFrame => .inl inFrame) call notTail
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
        variables)
      lowering ?calls ?transport
      (LocatedRecursiveWith.of_entryPremises_imp ?drop
        ((ClosureCountedRecursiveWith.iff_bundled (headroom := 0) (code := code)
            (extra := extra)
            (fact := fun source =>
              (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                  CountsFit room source) ∧
                (∀ x ∈ tagged, ∀ value, source.read x = some value →
                  ObjectTagDiscriminant source value) ∧
                source.DropsBig [declaration.fvarId])).mp
          ?application)))
  case store =>
    intro _ _ _ _ _ _ _ outcome kept
    refine ⟨outcome.finalRelation.runtime, ?_, fun premise member =>
      letAssigns premise member kept.1 outcome.finalRelation.runtime
        (CertiLean.Runtime.State.write_heap _ _ _) (BlockAllocation.Extends.refl _)
        (Memory.State.PreservesExistingBlocks.refl _) outcome.destinationLookup
        outcome.assignment (kept.2.2 premise member)⟩
    show EmbeddedClosureHeapRelation _ code _ _
    rw [CertiLean.Runtime.State.write_heap]
    exact kept.2.1.transportAssign (fun _ _ lookup => kept.1.heapAddressBelow lookup)
      (BlockAllocation.Extends.refl _) (Memory.State.PreservesExistingBlocks.refl _)
      outcome.assignment outcome.destinationLookup outcome.finalRelation
  case calls =>
    intro _ _ _ _ holds sourceTyped evaluation called
    obtain ⟨reads, run⟩ :=
      runs natCalls holds.1.1 holds.1.2 sourceTyped
        (Source.evalArgs_withCall (rt := Runtime.model { primitives with call := R })
          (c := primitives.call) evaluation)
        (calledClosed called)
    refine ⟨reads, ?_⟩
    intro blocks allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary aboveHolds related counts extraHolds valid argumentsRelated casted
    obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
        finalRelated, finalCounts, finalExtra, valueRelated, typed⟩ :=
      run blocks allocation memory argumentValues caller callerLocals callerTemps
        continuation temporary trivial related counts extraHolds valid argumentsRelated casted
    exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
      finalRelated, finalCounts,
      ⟨{ finalRelated with
          avoidsReserved := fun address below inFrame =>
            finalRelated.avoidsReserved address below (aboveHolds _ inFrame) },
        finalExtra⟩,
      valueRelated, typed⟩
  case transport =>
    intro sourceState evaluatedState value holds _ evaluation
    rw [call.value_eq] at evaluation
    obtain ⟨_, _, called⟩ := CertiLean.Source.evalLet_fap_inv evaluation
    have grown := grows (calledClosed called)
    obtain ⟨facts, bigAt⟩ :=
      CertiLean.CompCert.V318.Concrete.Runtime.OwnedLocalsReady.natLetFact holds.1 roomFits
        grown freshOwned freshBorrowed
    refine ⟨facts, fun x member tagValue read => ?_, fun objectId member address read => ?_⟩
    · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (freshTagged x member)]
        at read
      exact ((holds.2 x member tagValue
          ((CertiLean.Runtime.State.read_of_natGrow grown x).symm.trans read)).natGrow
        holds.1.1.2.1 grown).of_heap_eq (CertiLean.Runtime.State.write_heap _ _ _)
    · obtain rfl := List.mem_singleton.mp member
      exact bigAt address (Option.some.inj
        ((CertiLean.Runtime.State.read_write_self _ _ _).symm.trans read))
  case drop =>
    intro _ _ _ held premise member
    rcases List.mem_cons.mp member with rfl | member
    · exact held _ (List.mem_cons.mpr (.inl rfl))
    rcases List.mem_cons.mp member with rfl | member
    · exact held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
    rcases List.mem_singleton.mp member with rfl
    exact (held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
      (List.mem_singleton.mpr rfl)))))).2
  case application =>
    exact ClosureBigCasesReadyOn.closureCountedRecursiveWith checkedProgramInput resultsObjects
      baseContext_eq nextReady returnsReady.letDecl_next allocated applicationsWith preserves
      decrements releases increments letAssigns erases frees leaf

end

end CertiLean.CompCert.V318.Concrete.Runtime
