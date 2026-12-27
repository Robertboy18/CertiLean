/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Shaped
public import CertiLean.Simulation.Concrete.Heap.Counted.ObjTag
public import CertiLean.Simulation.Concrete.Heap.Covered.Keeping

import all Lean.Compiler.LCNF.Basic

/-!
# Covered bodies that begin with object `cases`

`CoveredCasesReady … owned extra code`: a body that is covered (`CoveredRunReady`,
`Heap/CoveredRun.lean`) on the owned locals `owned` and the frame `frame` after a tree of object
`cases`, emitted as an `if` or a `switch` on `lean_obj_tag`, on locals that hold a constructor value
(`ObjectTagDiscriminant`) in every source state of the fact `extra` (`discriminantShape`). The
`cases` change no state, so `extra` holds at every one of them when it holds at the entry. The
arms run nonpersistent `inc` and `dec` at every count, which the shaped counted bodies
(`CountedShapedReady`) do not. Between the `cases`, a `let` may read an object field (`oproj`) into
a borrowed local, when the read keeps `extra`, so later `cases` may be on fields, and a
nonpersistent `dec` of an owned local may release it, before a body ready on the other owned
locals at a fact that every such decrement reaches (`decCall`, `decKnownCall`).

* `CoveredCasesReady.countedReturnRecursive`: the counted simulation from `headroom` to
  `finalHeadroom` (`CountedReturnRecursive`) at the fact `CoveredFact frame owned` and `extra`, at
  every runtime with the object-tag layer (`ObjectTagLayer`) whose `lean_obj_tag` is not shadowed
  by a local (`objectTagAbsent`), when the calls of the names of `signatures` are
  `CoveredCallRuns`. Each `cases` is `countedObjectTagRecursive` (`Heap/Counted/ObjTag.lean`),
  each field read is `countedProjectionLetRecursive`, each `dec` is
  `coveredDecCallRecursiveWithStep` or `coveredDecKnownCallRecursiveWithStep`
  (`Heap/Covered/Keeping.lean`), and each covered body is `CoveredRunReady.countedReturnRecursive`
  at the weaker fact.
* `CoveredCasesReady.returns`: a source return of such a body from the covered fact and
  `ObjectLocalsBoxed` ends at `Entry` for the result and the frame, in the heap scope, with room
  for `finalHeadroom` (`CoveredRunReady.returns` at the selected arm).
* `CoveredCasesReady.withCall`: the body stays ready for every call relation of the primitives.
* `lower_coveredCasesCallClightCallReturn`: a `CoveredCasesReady` body of a generated callee,
  entered at the covered fact and `extra`, is a `CountedClightCallReturn`.
* `CoveredModule.casesCallReturn`: a closed call of a module whose other bodies form a covered
  module (`CoveredModule`) is a `CountedClightCallReturn` of the generated function of a callee with
  a `CoveredCasesReady` body, when binding its arguments gives a state of `extra`.

Every program, frame, owned locals, headroom and fact `extra`. For `extra := HeapInvariant shapes`
with a constructor shape for the discriminant, `HeapInvariant.discriminantShape`
(`Heap/Shape.lean`) proves `discriminantShape`.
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
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- `CoveredCasesReady … returnType caller signatures frame finalHeadroom headroom owned extra
code`: `code` is covered (`CoveredRunReady`) at `headroom` after a tree of object `cases` on locals
that hold a constructor value in every source state of `extra`, of field reads and of `dec`s of
owned locals, each `dec` going from `owned` and `extra` to the other owned locals and a fact that
the decrement reaches. -/
inductive CoveredCasesReady
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom headroom : Nat) :
    (owned : List FVarId) → (extra : CertiLean.Runtime.State → Prop) → Code .impure → Prop where
  /-- A covered body. -/
  | covered {owned : List FVarId} {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
      (ready :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom owned code) :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra code
  /-- `cases x` on a local `x` of object type that holds a constructor value in every source
  state of `extra`, whose alternatives emit no join points and are ready. -/
  | objectCases {owned : List FVarId} {extra : CertiLean.Runtime.State → Prop}
      {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)} {discriminantType : Expr}
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (discriminantShape :
        ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
          extra sourceState → sourceState.read discriminant = some value →
            ObjectTagDiscriminant sourceState value)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredCasesReady certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom headroom owned extra
            alternative.getCode) :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `let y := x.i` (`oproj`) of object type with `y` not among `owned`, before a ready body, when
  the projection and the write of `y` keep `extra` (`extraWrite`). -/
  | projection {owned : List FVarId} {extra : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (extraWrite :
        ∀ {source : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value},
          extra source → source.read objectId = some object →
            CertiLean.Runtime.ObjectProjection index object source source result →
            extra (source.write declaration.fvarId result))
      (nextReady :
        CoveredCasesReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom owned extra next) :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra (.let declaration next)
  /-- `dec x 1 c false none; next` (`lean_dec` or `lean_dec_ref`) of an owned local `x`, at every
  count, before a ready body on the other owned locals `kept`, at a fact `extraAfter` that every
  such decrement from a covered state of `extra` reaches (`extraStep`). -/
  | decCall {owned kept : List FVarId} {extra extraAfter : CertiLean.Runtime.State → Prop}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (reorder : owned.Perm (objectId :: kept))
      (extraStep :
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          CoveredFact frame owned source → extra source → source.read objectId = some value →
            CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
              extraAfter later)
      (nextReady :
        CoveredCasesReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom kept extraAfter next) :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra
        (.dec objectId 1 check false none next)
  /-- `dec x 1 c false (some n); next` (`lean_dec_ref_known`) with `n < 2 ^ 32` of an owned local
  `x`, at every count, before a ready body on `kept` at a fact `extraAfter` that every such
  decrement from a covered state of `extra` reaches (`extraStep`). -/
  | decKnownCall {owned kept : List FVarId} {extra extraAfter : CertiLean.Runtime.State → Prop}
      {objectId : FVarId} {check : Bool} {objects : Nat} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (fit : objects < 2 ^ 32)
      (reorder : owned.Perm (objectId :: kept))
      (extraStep :
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          CoveredFact frame owned source → extra source → source.read objectId = some value →
            CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) source
              later → extraAfter later)
      (nextReady :
        CoveredCasesReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom kept extraAfter next) :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra
        (.dec objectId 1 check false (some objects) next)

/--
**Soundness of `CoveredCasesReady`, for all programs.** At every runtime with the object-tag
layer `layer` whose `lean_obj_tag` is not shadowed by a local (`objectTagAbsent`), a
`CoveredCasesReady` body has the counted simulation from `headroom` to `finalHeadroom`
(`CountedReturnRecursive`) at the fact `CoveredFact frame owned` and `extra`, when the calls of the
names of `signatures` are `CoveredCallRuns` (`runs`) and the count 1 has room for `headroom`
(`bounded`), at every lexical root `root` of the located entries (`none` by default):
`countedObjectTagRecursive` at each `cases`,
`CoveredRunReady.countedReturnRecursive` at the weaker fact `CoveredFact frame owned` at each
covered body, `countedProjectionLetRecursive` at each field read, and
`coveredDecCallRecursiveWithStep` or `coveredDecKnownCallRecursiveWithStep` at each `dec`.
-/
theorem CoveredCasesReady.countedReturnRecursive
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {returnType : Expr} {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    (layer : ObjectTagLayer program runtime)
    (objectTagAbsent : targetLocals layer.ids.objectTag = none)
    (ready :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom headroom owned extra code)
    (bounded : 1 + headroom < 2 ^ 31) (root : Option LexicalRoot := none) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun sourceState => CoveredFact frame owned sourceState ∧ extra sourceState) code root := by
  obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
  obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
    ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
  subst runtime_eq
  induction ready generalizing executionContinuation with
  | covered ready =>
      have arm :=
        CoveredRunReady.countedReturnRecursive (functionContinuation := functionContinuation)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult) checkedProgramInput
          directTarget functionNames compatibility runs ready bounded root
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        sourceTyped rootExtension rootFrame execution
      exact arm reservedValid rootAvoids rootBelow localsUnreserved located counts held.1
        sourceTyped rootExtension rootFrame execution
  | objectCases discriminantLookup objectType discriminantShape joinPoints _ ih =>
      exact LocatedEntryRelation.countedObjectTagRecursive slice identifier leanObjectType
        compatibility objectTagAbsent discriminantLookup objectType
        (.of_shape slice fun sourceState value held read =>
          discriminantShape sourceState value held.2 read)
        joinPoints fun alternative member armContinuation armCall => by
          have arm := ih alternative member (executionContinuation := armContinuation)
          unfold CountedReturnRecursive at arm
          rw [armCall] at arm
          exact arm
  | projection projectionIds_eq certificate composites_eq valueShape objectType fresh extraWrite _
      nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq
        functionNames compatibility valueShape objectType
        (fun holds read projection =>
          ⟨⟨holds.1.1.write fresh, holds.1.2.1.write _ _, holds.1.2.2.write _ _⟩,
            extraWrite holds.2 read projection⟩)
        nextRecursive
  | decCall decIncludes decrementRefinement header reorder extraStep _ nextRecursive =>
      exact LocatedEntryRelation.coveredDecCallRecursiveWithStep (certified := certified)
        decIncludes decrementRefinement checkedProgramInput header functionNames reorder extraStep
        nextRecursive
  | decKnownCall decIncludes decrementRefinement header fit reorder extraStep _ nextRecursive =>
      exact LocatedEntryRelation.coveredDecKnownCallRecursiveWithStep (certified := certified)
        decIncludes decrementRefinement checkedProgramInput header directTarget functionNames fit
        reorder extraStep nextRecursive

/-- A source return of a `CoveredCasesReady` body from the covered fact, `ObjectLocalsBoxed` and
room for `headroom` below the largest count (`bounded`) ends at `Entry` for the result and the
frame, in the heap scope, with room for `finalHeadroom`, and with no unboxed scalar result at an
object result type: the `cases` keep the state, a field read writes a local that is not owned, a
`dec` keeps the covered fact of the other owned locals (as in `CoveredRunReady.returns`), and the
selected arm is `CoveredRunReady.returns`. -/
theorem CoveredCasesReady.returns
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
    {joins : JoinEnv} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (ready :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra code)
    (fact : CoveredFact frame owned state) (boxed : ObjectLocalsBoxed directContext owned state)
    (fits : CountsFit headroom state) (bounded : 1 + headroom < 2 ^ 31)
    (execution :
      Exec (Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit finalHeadroom finalState ∧
      (Direct.isObjectType returnType = true →
        ∀ scalar, result ≠ .scalar scalar) := by
  induction ready generalizing state with
  | covered ready => exact ready.returns contract fact boxed fits bounded execution
  | objectCases _ _ _ _ _ ih =>
      obtain ⟨_, _, _, _, _, selection, bodyExecution⟩ :=
        (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
      exact ih alternative member fact boxed fits bodyExecution
  | projection _ _ _ valueShape _ fresh _ _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨object, _, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      cases projection
      exact ih ⟨fact.1.write fresh, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write_fresh fresh) (fits.write _ _) nextExecution
  | @decCall owned kept _ _ objectId check next _ decrementRefinement _ reorder _ _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have step := decrementRefinement.decrement step
      exact ih (fact.decrement reorder read step)
        ((boxed.of_read step.preserves_read).subset fun _ member =>
          reorder.symm.subset (List.mem_cons_of_mem _ member))
        (fits.decrement step) nextExecution
  | @decKnownCall owned kept _ _ objectId check objects next _ decrementRefinement _ _ reorder _ _
      ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have step := decrementRefinement.decrement step
      have after := (fact.1.perm reorder).decrementKnown fact.2.1 fact.2.2 read step
      obtain ⟨_, release⟩ := after.2.2.2
      exact ih ⟨after.1, after.2.1, after.2.2.1⟩
        ((boxed.of_read step.preserves_read).subset fun _ member =>
          reorder.symm.subset (List.mem_cons_of_mem _ member))
        (fits.release release) nextExecution

/-- A `CoveredCasesReady` body stays ready for every call relation `call` of the primitives. -/
theorem CoveredCasesReady.withCall
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (ready :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra code) :
    CoveredCasesReady certified program runtime projectionIds { primitives with call := call }
      directContext returnType caller signatures frame finalHeadroom headroom owned extra
      code := by
  induction ready with
  | covered ready => exact .covered (ready.withCall call)
  | objectCases a b c d _ ih => exact .objectCases a b c d ih
  | projection a b c d e f g _ ih => exact .projection a b c d e f g ih
  | decCall a b c d e _ ih => exact .decCall a (decrementRefinement_withCall b call) c d e ih
  | decKnownCall a b c d e f _ ih =>
      exact .decKnownCall a (decrementRefinement_withCall b call) c d e f ih

/-- A `CoveredCasesReady` body of a generated callee, entered at the covered fact and `extra`, is a
`CountedClightCallReturn`, at every runtime with the object-tag layer `layer`:
`lower_coveredCallClightCallReturn` with `CoveredCasesReady.countedReturnRecursive` in place of
`CoveredRunReady.countedReturnRecursive`, where no local of the function shadows `lean_obj_tag`
(`objectTagLocalAbsent`), when the count 1 has room for `headroom` (`bounded`). -/
theorem lower_coveredCasesCallClightCallReturn
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    (layer : ObjectTagLayer program runtime)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {extra : CertiLean.Runtime.State → Prop}
    (ready :
      CoveredCasesReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom headroom
        owned extra callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState) (entryExtra : extra entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result := by
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility callee.directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  exact (CountedClightCallReturn.of_countedReturnRecursive callee
    (fun _ allocated _ _ _ =>
      CoveredCasesReady.countedReturnRecursive checkedProgramInput directTarget
        callee.functionNames compatibility runs layer
        (callee.functionNames.objectTagLocalAbsent allocated
          (InlineHeaderClight.objectTagIdentifiers layer.ids) layer.identifier)
        ready bounded)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    ⟨entryFact, entryExtra⟩ execution).allArguments (bindParams_length_eq_of_some bound)
      callee.parameters_length

/--
**A closed call of a body that begins with object `cases` over a covered module, for all
programs.** Let `P` be a covered module over `primitives` with signatures `signatures`
(`CoveredModule`) and `top` a generated callee whose declaration is every declaration of `P` with
its name (`unique`), which no primitive call answers (`notPrimitive`), with distinct parameter
names (`distinct`), whose body is `CoveredCasesReady` with the calls of `signatures` at its owned
parameters at every frame and headroom (`ready`), at every runtime with the object-tag layer
`layer`. Then every closed call of `P` of the name of `top` on arguments of the parameter types
(`typed`), from a state at `Entry` for the owned arguments and a frame, in the heap scope, where
binding the arguments gives a state of `extra` (`entryExtra`), is a `CountedClightCallReturn` of
the generated function of `top` from `headroom + cost` to `headroom`, at every headroom with
`1 + (headroom + cost) < 2 ^ 31`: `closedCall_cases`, the
covered fact at the entry (`CoveredFact.bindParams`), the closed calls of the body
(`CoveredModule.coveredCallRuns`), and `lower_coveredCasesCallClightCallReturn`.
-/
theorem CoveredModule.casesCallReturn
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    (top : GeneratedCallee program runtime)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (layer : ObjectTagLayer program runtime)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredCasesReady certified program runtime projectionIds primitives top.directContext
          top.declaration.type top.lowered.function signatures frame headroom (headroom + cost)
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId)))
          extra top.code)
    {arguments frame : List CertiLean.Runtime.Value}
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
    (headroom : Nat) (bounded : 1 + (headroom + cost) < 2 ^ 31) :
    CountedClightCallReturn program runtime projectionIds top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + cost) headroom arguments state
      finalState result := by
  rcases Source.closedCall_cases call with primitive | ⟨d, inP, name_eq, body, value, entryState,
    bodyState, binding, execution, rfl⟩
  · exact absurd primitive (notPrimitive _ _ _ _)
  obtain rfl := unique d inP name_eq
  have code_eq : DeclValue.code body = .code top.code := value.symm.trans top.value
  injection code_eq with body_eq
  subst body_eq
  have bindingWithCall :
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
  exact lower_coveredCasesCallClightCallReturn module.input_eq top baseContext_eq
    module.coveredCallRuns layer
    ((ready frame headroom).withCall _) bounded typed bindingWithCall
    (CoveredFact.bindParams distinct bindingWithCall entry scope)
    (entryExtra entryState binding) execution

end CertiLean.CompCert.V318.Concrete.Runtime
