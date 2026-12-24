/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Closure.Narrow
import CertiLean.Simulation.Concrete.Closure.Selected
import CertiLean.Simulation.Concrete.Closure.CasesReady

/-!
# Object `cases` in front of closure applications

The closure simulations (`ClosureCountedRecursive`, `Closure/ApplicationLet.lean`) of the bodies of
`ClosureBodyReady` and `ClosureOwnedBodyReady` branch only on `UInt8` discriminants. This module
adds a `cases` on a local of object type, which the emitter lowers to
`if (lean_obj_tag(x) == cidx) ... else ...` or to `switch (lean_obj_tag(x)) { ... }`; its step is
`LocatedEntryRelation.countedObjectTagRecursive` (`Heap/CountedObjTag.lean`) at the closure heap
relation, which survives the `lean_obj_tag` call
(`EmbeddedClosureHeapRelation.keepsPreserveTarget`):

* `ClosureCasesReadyOn … applies kinded owned borrowed tagged shared code`: `code` is a
  `ClosureOwnedBodyReady` run from the owned locals `owned` and the borrowed locals `borrowed`
  (`owned`), or, at a runtime with the object-tag layer (`ObjectTagLayer`), a `cases`
  on a local among `tagged` of object type whose arms emit no join point and are such codes
  (`objectCases`), or a decrement `dec x 1 c false none` of a local `x` among `shared` in front of
  such a code over `shared.erase x` (`decrementShared`), or, when `applies` is `true`, a closure
  application `let y := f y₁ … yₙ` that consumes owned locals, as in `ClosureOwnedBodyReady.apply`,
  with no shared local, in front of such a code over the owned locals `y` and the rest
  (`apply`), or a nonpersistent increment `inc x n c false` of an owned or borrowed local `x`, at a
  runtime with the reference-count layer, in front of such a code over `n` more owned
  copies of `x` (`increment`), or, with no shared local, a decrement `dec x 1 c false none` of
  an owned local `x` in front of such a code over `owned.erase x`, when every local of `tagged` is
  an owned local other than `x` (`decrementOwned`), or a field projection `let y := x.i` of an
  owned or borrowed local `x` in front of such a code over `y` among the borrowed locals
  (`projection`), or, at a runtime with the object-tag layer, a `cases` on an owned or borrowed
  local among `kinded` of object type whose arms emit no join point and are such codes
  (`objectCasesKinded`), or the same `cases` on an owned or borrowed local with positions in
  `spines` (`objectCasesSpine`); no closure application and no projection rebinds a local of
  `kinded`.
  `ClosureCasesReadyWith … applies` is `ClosureCasesReadyOn … applies []`, and
  `ClosureCasesReady` is `ClosureCasesReadyWith` at `applies := false`;
* the source facts of these cases and the steps that keep them (`TaggedApart`, `KindedBounded`,
  the decrements and increments of `ObjectTagDiscriminant`, `ClosureCountedRecursive.strengthen`)
  are in `Closure/ObjTagFacts.lean`;
* `ClosureCasesReadyOn.write_fact`: the fact of `ClosureCasesReadyOn.closureCountedRecursiveAt`
  survives the write of a local that is none of the locals it reads, with a value that names no
  heap object;
* `ClosureCasesReadyOn.closureCountedRecursiveAt`: the simulation of such a code at further entry
  premises `extra` and every result relation, from a simulation of the bodies of
  `ClosureOwnedBodyReady` (`leaf`) and of every `return` (`returns`), at a self tail call of the
  restart (`restarts`) and, at a contract call `let`, of the contract calls (`contractCalls`,
  which holds at the empty map `contracts := fun _ => none`);
* `ClosureCasesReadyWith.closureCountedRecursive`: its closure simulation at headroom 0 and the
  fact `OwnedLocalsReady owned borrowed · closures ∧ CountsFit 0` with a constructor value in
  each local of `tagged`, values of `shared` that are `SharedValues` and, when `applies` is `true`,
  the constructor objects of `tagged` apart from the owned locals (`TaggedApart`), at the entry
  locals of the emitted function, at every `closures` that is `false` when `shared` is not empty
  (an owned local then reaches constructors only, so a shared release keeps its counts);
  `ClosureCasesReady.closureCountedRecursive` is the same at `applies := false`, without the last
  conjunct;
* `ClosureCasesReadyOn.closureCountedRecursiveOn`: the same simulation at further entry premises
  `extra` (`ClosureCountedRecursiveWith`), which the closure applications of the certificate keep
  (`CountedApplicationsRefineWith`) and every step of the body keeps (`KeepsPreserveTarget`,
  `KeepsDecrement`, `KeepsRelease`, `KeepsErase`, `KeepsFree`, `KeepsIncrementZero`,
  `KeepsLetAssign`), with `KindedBounded kinded` in the fact and, when `kinded` is not empty, a
  premise of `extra` that gives `OtherHeaders` (`ClosureCountedRecursiveWith.objectTagOthers`);
  `ClosureCasesReadyWith.closureCountedRecursiveWith` is it at `kinded := []`, and
  `ClosureCasesReadyWith.closureCountedRecursive` is that at `extra := []`;
  `ClosureCasesReadyOn.closureCountedRecursiveOn` holds at every map `contracts`, whose contract
  calls are primitive calls, since a closed call of a name that no declaration of `P` has is one
  (`Source.closedCall_prim_of_undeclared`), that refine over `contracts` (`contractsRefine`);
* the counted calls of generated functions whose bodies are such codes
  (`ClosureCasesReadyOn.closureCountedCallRunToOn` and its instances) are in
  `Closure/ObjTagRun.lean`.

The results hold for every program, runtime, primitives, continuation and code map.
-/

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

namespace ClosureCasesReady

section
variable {wide : Bool}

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

/-- Source facts of a closure body, kept separately from its temporary borrow links. -/
private def pathFacts (wide : Bool) (applies closures : Bool) (kinded : List FVarId)
    (spines : List (FVarId × List Nat)) (tagged shared owned borrowed : List FVarId)
    (source : Runtime.State) : Prop :=
  (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧ CountsFit 0 source) ∧
    (∀ x ∈ tagged, ∀ value, source.read x = some value → ObjectTagDiscriminant source value) ∧
    CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
    (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
    LivePaths wide spines owned borrowed source

omit closed refined entries applications in
/-- Simulate each path step with the extra reachability facts. At the end the ordinary
continuation needs only the owned and borrowed lists. -/
private theorem runPathPrefix
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {owned borrowed tagged shared kinded finalOwned finalBorrowed : List FVarId}
    {body final : Code .impure}
    {applies closures : Bool} {spines : List (FVarId × List Nat)}
    {links : List (FVarId × FVarId)}
    (path :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final owned borrowed links body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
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
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (finish : ∀ {closures : Bool},
      ReturnTypeReadiness.CodeReady callee.directContext returnType final →
      (closures = true → shared = []) →
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (pathFacts wide applies closures kinded spines tagged shared finalOwned finalBorrowed)
      extra final) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source => pathFacts wide applies closures kinded spines tagged shared owned borrowed
        source ∧ BorrowedFrom links source)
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
  induction path generalizing closures with
  | done =>
      intro rv ra rb lu _ _ _ _ _ located counts holds
      exact finish returnsReady sharedClosures rv ra rb lu located counts holds.1
  | @applyErased owned borrowed links declaration next closure arguments arity consumed
      rest
      allowed header value_eq size_eq objectType bounded argumentTypes erasedBox arguments_eq perm fresh
      outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes valid _
      nextRecursive =>
      subst unshared
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      have functionAllocation := located.entry.invariant.localEntry.functionAllocation
      have argumentsSetup :
          CallArgumentsSetups { primitives with call := R } program runtime projectionIds
            callee.directContext targetLocals (.fvar closure :: arguments.toList)
            (List.replicate (arity.value + 1)
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :=
        closureApplicationArgumentsSetups checkedProgramInput compatibility
          functionAllocation argumentTypes erasedBox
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
          (fact := (fun source =>
            pathFacts wide applies closures kinded spines tagged [] owned
              borrowed source ∧ BorrowedFrom links source))
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady (declaration.fvarId :: rest) (links.map Prod.fst) source true ∧
              TaggedApart (declaration.fvarId :: rest) tagged source ∧ KindedBounded kinded source ∧
              LivePaths wide spines (declaration.fvarId :: rest) (links.map Prod.fst) source)
          (fun ⟨holds, loans⟩ _ step => by
            rw [value_eq] at step
            obtain ⟨closureValue, values, read, evaluation, applied⟩ := step.closureApply_inv
            -- Keep the erased slots in the call while consuming only the locals.
            obtain ⟨_, reads, erased⟩ := evaluation.perm_erased arguments_eq
            have ready := holds.1.1.closures_true
            have kept := (applicationsWith _ _ _ _ _ applied).1
            obtain ⟨after, shapes⟩ := loans.applyPaths ready holds.2.2.2.2.2 keeps keepsShapes
              perm read reads erased applied kept fresh spinesFresh valid
            exact ⟨after,
              TaggedApart.applyClosure_erased keepsUnreached ready perm read reads erased applied kept fresh
                outside (holds.2.2.2.1 allowed),
              (holds.2.2.2.2.1.of_reads kept).write kindedOutside,
              shapes⟩)
          preserves letAssigns
          (by
            intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
              allocation targetMemory sourceState located counts holds
            exact
              nextRecursive (closures := true) returnsReady.letDecl_next (fun _ => rfl)
                reservedValid rootAvoids rootBelow localsUnreserved located counts
                ⟨⟨⟨holds.1, CountsFit.of_countsReady counts⟩,
                  fun x member value read => (holds.2.1 x member value read).1,
                  by intro _ member; simp at member, fun _ => holds.2.1, holds.2.2⟩, fun _ h => nomatch h⟩)
          reservedValid rootAvoids rootBelow localsUnreserved located
  | @increment owned borrowed links objectId count check next includes header small
      incremented _ nextRecursive =>
      exact
        ClosureCountedRecursiveWith.incZero (certified := certified)
          (primitives := { primitives with call := R }) includes checkedProgramInput header
          directTarget callee.functionNames
          (fact := (fun source =>
            pathFacts wide applies closures kinded spines tagged shared owned
              borrowed source ∧ BorrowedFrom links source))
          (nextFact := (fun source =>
            pathFacts wide applies closures kinded spines tagged shared (List.replicate count objectId ++ owned)
              borrowed source ∧ BorrowedFrom links source))
          small
          (fun {sourceState _ value} ⟨holds, loans⟩ read step => by
            have reads := funext (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step)
            have ready := holds.1.1.increment incremented read step
            refine ⟨?_, loans.increment step ready.2.2.1⟩
            refine ⟨⟨ready, holds.1.2.incrementZero step⟩,
              fun x member value valueRead => ?_, ?_, fun allowed =>
                TaggedApart.increment holds.1.1 incremented step (holds.2.2.2.1 allowed),
              holds.2.2.2.2.1.of_reads fun x => congrFun reads x,
              holds.2.2.2.2.2.increment incremented step⟩
            · rw [reads] at valueRead
              exact ObjectTagDiscriminant.increment step (holds.2.1 x member value valueRead)
            · rw [reads]
              exact holds.2.2.1.increment step)
          increments
          (nextRecursive returnsReady.increment_next sharedClosures)
  | @decrementOwned owned borrowed links objectId check next decrementRefinement
      header includes member taggedOwned unshared valid _ nextRecursive =>
      subst unshared
      exact
        ClosureCountedRecursiveWith.decCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          callee.functionNames
          (fact := (fun source =>
            pathFacts wide applies closures kinded spines tagged [] owned
              borrowed source ∧ BorrowedFrom links source))
          (nextFact := (fun source =>
            pathFacts wide applies closures kinded spines tagged [] (owned.erase objectId)
              (links.map Prod.fst) source ∧ BorrowedFrom links source))
          (fun holds => DecrementReady.of_ownedLocalsReady holds.1.1.1 member)
          (fun ⟨holds, loans⟩ read decrement => by
            obtain ⟨after, shapes, kept⟩ :=
              loans.releasePaths holds.1.1 holds.2.2.2.2.2 member read decrement.release_of_unknown valid
            refine ⟨?_, kept⟩
            exact ⟨⟨after, holds.1.2.decrement decrement⟩,
              fun x xMember value valueRead =>
                have earlier := (decrement.preserves_read x).symm.trans valueRead
                ObjectTagDiscriminant.decrementOwned holds.1.1 member read decrement
                  (taggedOwned x xMember) earlier (holds.2.1 x xMember value earlier),
              by intro _ member; simp at member, fun allowed =>
                TaggedApart.decrement holds.1.1 member read decrement (holds.2.2.2.1 allowed),
              holds.2.2.2.2.1.of_reads decrement.preserves_read, shapes⟩)
          decrements releases preserves
          (nextRecursive returnsReady.decrement_next (fun _ => rfl))
  | @decrementOwnedKnown owned borrowed links objectId check objects next
      decrementRefinement header includes fit member taggedOwned unshared valid _ nextRecursive =>
      subst unshared
      exact
        ClosureCountedRecursiveWith.decKnownCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          directTarget callee.functionNames
          (fact := (fun source =>
            pathFacts wide applies closures kinded spines tagged [] owned
              borrowed source ∧ BorrowedFrom links source))
          (nextFact := (fun source =>
            pathFacts wide applies closures kinded spines tagged [] (owned.erase objectId)
              (links.map Prod.fst) source ∧ BorrowedFrom links source))
          fit (fun holds read => holds.1.1.1.1.releaseReady member read)
          (fun ⟨holds, loans⟩ read decrement => by
            obtain ⟨_, release⟩ :=
              decrement.exists_release_of_known
                (fun _ equal => holds.1.1.1.releaseReady member (by rw [← equal]; exact read))
                holds.1.1.2.1
            obtain ⟨after, shapes, kept⟩ :=
              loans.releasePaths holds.1.1 holds.2.2.2.2.2 member read release valid
            refine ⟨?_, kept⟩
            exact ⟨⟨after, holds.1.2.release release⟩,
                fun x xMember value valueRead =>
                  have earlier := (release.preserves_read x).symm.trans valueRead
                  ObjectTagDiscriminant.release holds.1.1 member read release
                    (taggedOwned x xMember) earlier (holds.2.1 x xMember value earlier),
                by intro _ member; simp at member, fun allowed =>
                  (holds.2.2.2.1 allowed).release holds.1.1 member read release,
                holds.2.2.2.2.1.of_reads release.preserves_read,
                shapes⟩)
          decrements releases erases frees preserves
          (nextRecursive returnsReady.decrement_next (fun _ => rfl))
  | @projection owned borrowed links newLinks declaration next index objectId
      projectionIds_eq certificate composites_eq valueShape objectType projected fresh outside
      kindedOutside sharedFresh spinesPass track _ nextRecursive =>
      subst projectionIds_eq
      exact
        ClosureCountedRecursiveWith.projectionLet certificate composites_eq
          callee.functionNames compatibility valueShape objectType
          (fun {sourceState object result} ⟨holds, loans⟩ read projection => by
            refine ⟨?_, loans.projection holds.1.1.2.2.1 read projection track⟩
            have heap_eq :=
              CertiLean.Runtime.State.write_heap sourceState declaration.fvarId result
            refine ⟨⟨holds.1.1.projection projected read projection fresh, holds.1.2.write _ _⟩,
              fun x member value valueRead => ?_, ?_, fun allowed => ?_,
              holds.2.2.2.2.1.write kindedOutside,
              holds.2.2.2.2.2.projection projected read projection
                (spinesProjected_sound spinesPass)⟩
            · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x member)]
                at valueRead
              exact (holds.2.1 x member value valueRead).of_heap_eq heap_eq
            · rw [CertiLean.Runtime.State.filterMap_read_write sharedFresh]
              exact holds.2.2.1.of_heap_eq heap_eq
            · exact (holds.2.2.2.1 allowed).write outside fun address member => by
                rwa [CertiLean.Runtime.State.filterMap_read_write fresh] at member)
          letAssigns (nextRecursive returnsReady.letDecl_next sharedClosures)

/-- Source facts of a closure body, kept separately from its temporary borrow links. -/
private def prefixFacts (applies closures : Bool) (kinded : List FVarId)
    (spines : List (FVarId × List Nat)) (tagged shared owned borrowed : List FVarId)
    (source : Runtime.State) : Prop :=
  (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧ CountsFit 0 source) ∧
    (∀ x ∈ tagged, ∀ value, source.read x = some value → ObjectTagDiscriminant source value) ∧
    CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
    (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
    LiveSpines spines owned borrowed source

omit closed refined entries applications in
/-- Simulate each path step with the extra reachability facts. At the end the ordinary
continuation needs only the owned and borrowed lists. -/
private theorem runPrefix
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {owned borrowed tagged shared kinded finalOwned finalBorrowed : List FVarId}
    {body final : Code .impure}
    {applies closures : Bool} {spines : List (FVarId × List Nat)}
    {links : List (FVarId × FVarId)}
    (path :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final owned borrowed links body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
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
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (finish : ∀ {closures : Bool},
      ReturnTypeReadiness.CodeReady callee.directContext returnType final →
      (closures = true → shared = []) →
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (prefixFacts applies closures kinded spines tagged shared finalOwned finalBorrowed)
      extra final) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source => prefixFacts applies closures kinded spines tagged shared owned borrowed
        source ∧ BorrowedFrom links source)
      extra body :=
  runPathPrefix (wide := false) checkedProgramInput resultsObjects baseContext_eq path returnsReady
    sharedClosures applicationsWith preserves decrements releases erases frees increments letAssigns
    (relation := relation) (executionContinuation := executionContinuation) finish

omit closed refined entries applications in
/-- Simulate the loop with either strict spines or a reached frame of field
paths. In the latter case every path switch has explicit small tags, and there are
no shared selectors. The matched closure assumptions stay unchanged. -/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.pathExits
    {exits : Bool}
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}

    {tagged shared kinded : List FVarId}
    {applies closures tails : Bool} {contracts : Name → Option Clight.Function}
    {spines : List (FVarId × List Nat)}
    {body : Code .impure}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared body after exits)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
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
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (others :
      kinded ≠ [] → ∃ premise ∈ extra, ∀ allocation state memory, premise allocation state memory →
        OtherHeaders allocation.embedding state.heap memory)
    (leaf :
      tails = false →
        ∀ {owned borrowed : List FVarId} {body : Code .impure}
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
              callee paps owned borrowed body after contracts →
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
                  CountsFit 0 source)
              extra body)
    (returns :
      ∀ (fvarId : FVarId) {fact : Runtime.State → Prop}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ReturnTypeReadiness.ReturnReady callee.directContext returnType fvarId →
          ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0 fact extra (.return fvarId))
    (restarts :
      tails = true →
        ∀ {owned borrowed : List FVarId} {tagged shared : List FVarId}
          {closures : Bool} {declaration : LetDecl .impure} {next : Code .impure}
          (site : SelfTailSite callee.directContext declaration next)
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          spinesPassed spines spines (owned ++ borrowed) callee.declaration.params.toList
              site.argumentArray.toList = true →
            movedArguments owned site.argumentArray.toList = true →
            SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
              { primitives with call := R } projectionIds targetLocals rootAllocation
              (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
              declaration.fvarId
              (CountsReady 0 :: (fun _ source _ =>
                (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                  CountsFit 0 source) ∧
                (∀ x ∈ tagged, ∀ value, source.read x = some value →
                  ObjectTagDiscriminant source value) ∧
                CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
                (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
                LivePaths wide spines owned borrowed source) ::
                (fun allocation sourceState targetMemory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap
                    targetMemory) :: extra)
              (FramedResultRelation reserved rootMemory returnType
                (relation executionContinuation.callContinuation)))
    (contractCalls :
      (∀ name arguments state finalState result, R name arguments state finalState result →
          (∀ d ∈ P, d.name ≠ name) → ∀ function, contracts name = some function →
            primitives.call name arguments state finalState result) ∧
        CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds
          P contracts primitives.call := by
      exact ⟨(fun _ _ _ _ _ _ _ _ mapped => nomatch mapped),
        fun _ _ _ _ _ _ _ mapped => nomatch mapped⟩)
    (tailExtra : exits = true → extra = [] := by
      first | exact fun _ => rfl | exact fun h => nomatch h)
    (safe : wide = true → narrowSwitches spines body = true ∧ shared = []) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit 0 source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
          (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
          LivePaths wide spines owned borrowed source)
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
  have through :
      ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {owned borrowed tagged shared finalOwned finalBorrowed : List FVarId}
        {body final : Code .impure} {closures : Bool},
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final owned borrowed [] body →
        ReturnTypeReadiness.CodeReady callee.directContext returnType body →
        (closures = true → shared = []) →
        (∀ {closures : Bool}, ReturnTypeReadiness.CodeReady callee.directContext returnType final →
          (closures = true → shared = []) →
          ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0
            (pathFacts wide applies closures kinded spines tagged shared finalOwned finalBorrowed)
              extra final) →
        ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
          callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
          (FramedResultRelation reserved rootMemory returnType
            (relation executionContinuation.callContinuation))
          code 0
          (pathFacts wide applies closures kinded spines tagged shared owned borrowed)
          extra body := by
    intro ec _ _ _ _ _ _ _ _ _ path rr sc finish rv ra rb lu _ _ _ _ _ located counts holds
    exact runPathPrefix checkedProgramInput resultsObjects baseContext_eq path rr sc applicationsWith
      preserves decrements releases erases frees increments letAssigns
      (relation := relation) (executionContinuation := ec) finish rv ra rb lu located counts
      ⟨holds, fun _ h => nomatch h⟩
  induction ready generalizing executionContinuation closures with
  | retain path _ nextRecursive =>
      exact through path returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra (fun h => ⟨path.narrow (safe h).1, (safe h).2⟩))
  | owned ready untailed =>
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
        closureBlocks
      exact leaf untailed ready returnsReady reservedValid rootAvoids rootBelow localsUnreserved
        located counts ⟨holds.1.1.closures_true, holds.1.2⟩ closureBlocks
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
        armsRecursive alternative member (returnsReady.alternative member) sharedClosures leaf tailExtra (fun h => ⟨narrowList.arm (safe h).1 member, (safe h).2⟩)
          (executionContinuation := armContinuation)
      rw [armCall] at arm
      exact arm
  | @decrementShared _ _ owned borrowed tagged shared objectId check next decrementRefinement
      header includes member _ nextRecursive =>
      obtain rfl : closures = false := Bool.eq_false_iff.mpr fun isTrue => by
        rw [sharedClosures isTrue] at member
        nomatch member
      have wideEq : wide = false := Bool.eq_false_iff.mpr fun yes => by
        rw [(safe yes).2] at member
        nomatch member
      exact
        ClosureCountedRecursiveWith.decCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          callee.functionNames
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source ∧ CountsFit 0 source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LivePaths wide spines owned borrowed source)
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source ∧ CountsFit 0 source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues ((shared.erase objectId).filterMap source.read)
                source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LivePaths wide spines owned borrowed source)
          (fun holds => DecrementReady.of_sharedValues holds.2.2.1 member)
          (fun holds read decrement => by
            obtain ⟨ownedReady, sharedReady, kept⟩ :=
              CertiLean.Runtime.SharedValues.decrement holds.1.1 holds.2.2.1 member read
                decrement
            exact ⟨⟨ownedReady, holds.1.2.decrement decrement⟩,
              fun x xMember value valueRead =>
                ObjectTagDiscriminant.of_constructors kept
                  (holds.2.1 x xMember value ((decrement.preserves_read x).symm.trans valueRead)),
              sharedReady, fun allowed =>
                TaggedApart.decrementShared holds.1.1 holds.2.2.1 member read decrement
                  (holds.2.2.2.1 allowed), holds.2.2.2.2.1.of_reads decrement.preserves_read,
                by
                  subst wide
                  exact LiveSpines.of_constructors kept decrement.preserves_read holds.2.2.2.2.2⟩)
          decrements releases preserves
          (nextRecursive (closures := false) returnsReady.decrement_next
            (fun freed => nomatch freed) leaf tailExtra (fun h => Bool.noConfusion (wideEq.symm.trans h)))
  | @applyErased _ _ owned borrowed tagged shared declaration next closure arguments arity consumed
      rest
      allowed header value_eq size_eq objectType bounded argumentTypes erasedBox arguments_eq perm fresh
      outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes _
      nextRecursive =>
      subst unshared
      exact through (.applyErased allowed header value_eq size_eq objectType bounded argumentTypes
        erasedBox arguments_eq perm fresh outside kindedOutside spinesFresh rfl keeps keepsUnreached
        (fun need => keepsShapes (need.resolve_right fun h => h rfl))
        (fun _ h => nomatch h) .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra safe)
  | @applyCases _ _ owned borrowed tagged shared declaration typeName resultType alternatives
      closure arguments arity consumed rest allowed header value_eq size_eq objectType bounded
      argumentTypes erasedBox arguments_eq perm fresh outside kindedOutside spinesFresh unshared
      keeps keepsUnreached keepsShapes returnsConstructors layer resultObject armsJoins _
        armsRecursive =>
      subst unshared
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have objectTagAbsent :=
        callee.functionNames.objectTagLocalAbsent allocated
            (InlineHeaderClight.objectTagIdentifiers ids)
          identifier
      obtain ⟨_, resultLookup, resultObjectType⟩ := (Option.any_eq_true ..).mp resultObject
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      have functionAllocation := located.entry.invariant.localEntry.functionAllocation
      have argumentsSetup :
          CallArgumentsSetups { primitives with call := R } program
            (IsScalarRuntimeLayer.extend base) projectionIds callee.directContext targetLocals
            (.fvar closure :: arguments.toList)
            (List.replicate (arity.value + 1)
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :=
        closureApplicationArgumentsSetups checkedProgramInput compatibility
          functionAllocation argumentTypes erasedBox
      refine
        ClosureCountedRecursiveWith.closureApplicationLet header value_eq size_eq
          objectType rfl
          (fun temps memory =>
            Closure.applicationTarget_of_function_entry certified program checkedProgramInput
              (IsScalarRuntimeLayer.extend base) arity header (temps := temps) (memory := memory)
              functionAllocation
              (callee.functionNames.runtimeIdentifierAbsent _ header.identifier
                (ClosureApplicationFunctionNames.fixedGeneratedNameSeparation _ arity)
                header.identifier_eq))
          argumentsSetup bounded argumentTypes applicationsWith resultsObjects
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                CountsFit 0 source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues (([] : List FVarId).filterMap source.read)
                source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LivePaths wide spines owned borrowed source)
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady (declaration.fvarId :: rest) [] source true ∧
              TaggedApart (declaration.fvarId :: rest) tagged source ∧
                KindedBounded kinded source ∧ LivePaths wide spines (declaration.fvarId :: rest) []
                  source) ∧
              ∀ value, source.read declaration.fvarId = some value →
                ObjectTagDiscriminant source value)
          (fun holds _ step => by
            rw [value_eq] at step
            obtain ⟨closureValue, values, read, evaluation, applied⟩ := step.closureApply_inv
            obtain ⟨erasedValues, reads, erased⟩ := evaluation.perm_erased arguments_eq
            have ready := holds.1.1.closures_true
            have kept := (applicationsWith _ _ _ _ _ applied).1
            refine ⟨⟨CertiLean.Runtime.OwnedLocalsReady.applyClosure_erased keeps ready perm read
                reads erased applied kept fresh,
              TaggedApart.applyClosure_erased keepsUnreached ready perm read reads erased applied
                kept fresh outside (holds.2.2.2.1 allowed),
              (holds.2.2.2.2.1.of_reads kept).write kindedOutside,
              (Classical.byCases
                (fun empty : spines = [] => fun _ _ member => by simp [empty] at member)
                fun nonempty => LivePaths.applyClosure_erased  (keepsShapes nonempty) ready
                  perm read reads erased applied kept (fun _ _ member => spinesFresh _ member)
                  holds.2.2.2.2.2)⟩, fun _ written => ?_⟩
            rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at written
            cases written
            exact (returnsConstructors applied).of_heap_eq (by rfl))
          preserves letAssigns ?_ reservedValid rootAvoids rootBelow localsUnreserved located
      refine ClosureCountedRecursiveWith.objectTag slice identifier leanObjectType
        compatibility objectTagAbsent resultLookup resultObjectType
        (.of_shape slice fun _ value holds read => holds.2 value read) preserves armsJoins
        (fun alternative member armContinuation armCall => ?_)
      have arm :=
        armsRecursive alternative member (returnsReady.letDecl_next.alternative member)
          (fun _ => rfl) leaf tailExtra (fun h => ⟨narrowList.arm (safe h).1 member, (safe h).2⟩) (executionContinuation := armContinuation) (closures := true)
      rw [armCall] at arm
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds
      exact arm reservedValid rootAvoids rootBelow localsUnreserved located counts
        ⟨⟨holds.1.1, CountsFit.of_countsReady counts⟩,
          fun x member value read => (holds.1.2.1 x member value read).1,
          by intro _ member; simp at member, fun _ => holds.1.2.1, holds.1.2.2⟩
  | @increment _ _ owned borrowed tagged shared objectId count check next includes header small
      incremented _ nextRecursive =>
      exact through (.increment includes header small incremented .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra safe)
  | @decrementOwned _ _ owned borrowed tagged shared objectId check next decrementRefinement
      header includes member taggedOwned unshared _ nextRecursive =>
      subst unshared
      exact through (.decrementOwned decrementRefinement header includes member taggedOwned
        rfl (fun _ h => nomatch h) .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra safe)
  | @projection _ _ owned borrowed tagged shared declaration next index objectId
      projectionIds_eq certificate composites_eq valueShape objectType projected fresh outside
      kindedOutside sharedFresh spinesPass _ nextRecursive =>
      exact through (.projection (newLinks := []) projectionIds_eq certificate composites_eq
        valueShape objectType projected fresh outside kindedOutside sharedFresh spinesPass
        (fun _ h => nomatch h) .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra safe)
  | @decrementOwnedKnown _ _ owned borrowed tagged shared objectId check objects next
      decrementRefinement header includes fit member taggedOwned unshared _ nextRecursive =>
      subst unshared
      exact through (.decrementOwnedKnown decrementRefinement header includes fit member
        taggedOwned rfl (fun _ h => nomatch h) .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra safe)
  | objectCasesKinded member live layer discriminantObject armsJoins _ armsRecursive =>
      obtain ⟨premise, premiseMember, premiseOthers⟩ := others (List.ne_nil_of_mem member)
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have objectTagAbsent :=
        callee.functionNames.objectTagLocalAbsent allocated
            (InlineHeaderClight.objectTagIdentifiers ids)
          identifier
      obtain ⟨_, discriminantLookup, objectType⟩ := (Option.any_eq_true ..).mp discriminantObject
      refine ClosureCountedRecursiveWith.objectTagOthers slice identifier leanObjectType
        compatibility objectTagAbsent discriminantLookup objectType premiseMember premiseOthers
        (fun _ _ holds read =>
          ObjectHeaderDiscriminant.of_kinded holds.1.1 holds.2.2.2.2.1 member live read)
        preserves armsJoins (fun alternative member armContinuation armCall => ?_)
      have arm :=
        armsRecursive alternative member (returnsReady.alternative member) sharedClosures leaf tailExtra (fun h => ⟨narrowList.arm (safe h).1 member, (safe h).2⟩)
          (executionContinuation := armContinuation)
      rw [armCall] at arm
      exact arm
  | @unbox _ _ owned borrowed tagged shared declaration next valueId type surface
      destinationClightType projectionIds_eq certificate boxingRefinement scalar valueShape
      declarationType fresh outside kindedOutside sharedFresh spinesOutside _ nextRecursive =>
      subst projectionIds_eq
      refine ClosureCountedRecursiveWith.iff_bundled.mpr
        (LocatedEntryRelation.countedUnboxLetRecursiveWith certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ scalar valueShape declarationType
          (fun {sourceState result} holds step => ?_)
          (fun located outcome preservation held =>
            ⟨EmbeddedClosureHeapRelation.afterHeapKeepingCall located.entry.invariant.state
                held.1 outcome preservation,
              fun premise member =>
                letAssigns premise member outcome.initialRelation.runtime
                  outcome.finalRelation.runtime rfl outcome.allocationExtension preservation
                  outcome.destinationLookup outcome.assignment (held.2 premise member)⟩)
          (ClosureCountedRecursiveWith.iff_bundled.mp
            (nextRecursive returnsReady.letDecl_next sharedClosures leaf tailExtra safe)))
      rw [valueShape] at step
      exact ClosureCasesReadyOn.write_paths fresh outside kindedOutside sharedFresh spinesOutside
        (CertiLean.Runtime.unboxLet_unnamed (primitives := { primitives with call := R })
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ step).2 holds
  | scalarIf discriminantType route armsJoins _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      refine withEntryPremises_iff.mpr fun held => ?_
      intro sourceTyped rootExtension rootFrame execution
      obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
      exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType armsJoins
        located sourceTyped execution fun alternative member _ armLocated armExecution =>
          withEntryPremises_iff.mp
            (armsRecursive alternative member (returnsReady.alternative member) sharedClosures leaf tailExtra (fun h => ⟨narrowList.arm (safe h).1 member, (safe h).2⟩)
              reservedValid rootAvoids rootBelow localsUnreserved armLocated)
            held sourceTyped rootExtension rootFrame armExecution
  | scalarSwitch discriminantType route armsJoins _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      refine withEntryPremises_iff.mpr fun held sourceTyped rootExtension rootFrame execution => ?_
      exact
        LocatedEntryRelation.scalarSwitchSimulation located route discriminantType rfl sourceTyped
          execution fun {_ armContinuation armTail _ _} selection armJoins armLocated armExecution
            armReturn => by
          obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
          obtain ⟨surfaceJoins, initialState, _, emission, lowering⟩ := armJoins
          cases Except.ok.inj (emission.symm.trans (armsJoins alternative member))
          rw [ToClight.lowerStatements] at lowering
          cases congrArg Prod.fst
            (Except.ok.inj (show Except.ok ([], initialState) = _ from lowering))
          rw [← armReturn]
          exact
            withEntryPremises_iff.mp
              (armsRecursive alternative member (returnsReady.alternative member) sharedClosures
                leaf tailExtra (fun h => ⟨narrowList.arm (safe h).1 member, (safe h).2⟩) reservedValid rootAvoids rootBelow localsUnreserved armLocated)
              held sourceTyped rootExtension rootFrame armExecution
  | @selfTail _ _ owned borrowed tagged shared declaration next allowed site header passed
      moved =>
      unfold ClosureCountedRecursiveWith
      exact callee.selfTailLetWith checkedProgramInput baseContext_eq site header
        (restarts allowed site passed moved)
  | @constructorOwned _ _ owned borrowed declaration next allowed info arguments consumed
      rest includes setterHeader valueShape reference arguments_eq perm fresh spinesFresh noKinds
      _ nextRecursive =>
      -- The new object owns the moved fields. All earlier spine objects lie below the fresh
      -- address and the destination write touches none of the tracked names.
      have empty := tailExtra allowed
      subst extra
      refine LocatedEntryRelation.closureConstructorLetRecursive (certified := certified)
        (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration) includes checkedProgramInput directContext_eq
        callee.functionNames setterHeader valueShape reference (by decide) ?_
        (nextRecursive (closures := closures) returnsReady.letDecl_next (fun _ => rfl) leaf tailExtra safe)
      intro state evaluatedState value holds evaluation
      rw [valueShape] at evaluation
      obtain ⟨values, argumentsEvaluation, allocation⟩ :=
        (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
      rw [arguments_eq] at argumentsEvaluation
      have values_eq := EvalArgs.filterMap_read argumentsEvaluation
      have allocated := CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference
        allocation
      have eqState : (state.allocateConstructor info values).1 = evaluatedState :=
        congrArg Prod.fst allocated
      have eqVal : (state.allocateConstructor info values).2 = value :=
        congrArg Prod.snd allocated
      subst evaluatedState value
      have moved := (holds.1.1.perm perm).allocateConstructor (info := info) values_eq.symm fresh
      refine ⟨⟨moved, (holds.1.2.allocateConstructor (by decide) info values).write _ _⟩,
        (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h),
        by rw [noKinds]; exact KindedBounded.nil, ?_⟩
      have kept := LivePaths.of_heap (later := (state.allocateConstructor info values).1)
        (fun a obj lookup => by
          change (state.heap.insert state.next
            (CertiLean.Runtime.HeapObject.initialConstructor info values)) a = some obj
          rw [CertiLean.Runtime.Heap.insert_other _ _ _ _
            (Nat.ne_of_lt (holds.1.1.2.1 _ _ lookup))]
          exact lookup)
        (CertiLean.Runtime.State.read_allocateConstructor state info values) holds.2.2.2.2.2
      have written := kept.write (fvarId := declaration.fvarId)
        (value := (state.allocateConstructor info values).2)
        (fun x indices m => spinesFresh (x, indices) m)
      intro x indices member live v read
      refine written x indices member ?_ v read
      rcases live with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact (spinesFresh (_, _) member rfl).elim
        · exact Or.inl (perm.symm.subset (List.mem_append_right _ h))
      · exact Or.inr h
  | returnConstructor allowed includes setterHeader valueShape reference =>
      -- At a self-tail exit only the counts and closure blocks have to survive allocation.
      have empty := tailExtra allowed
      subst extra
      exact LocatedEntryRelation.closureConstructorLetRecursive (certified := certified)
        (nextFact := fun _ => True) (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration) includes checkedProgramInput directContext_eq
        callee.functionNames setterHeader valueShape reference (by decide)
        (fun _ _ => True.intro) (returns _ returnsReady.letDecl_next.returned)
  | returnScalar allowed boxHeader literalRefinement valueShape fit objectType =>
      have empty := tailExtra allowed
      subst extra
      obtain ⟨boxHeader⟩ := boxHeader
      exact LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
        (nextFact := fun _ => True) (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration)
        ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
        literalRefinement valueShape fit objectType
        (extra := fun allocation sourceState targetMemory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
        (fun _ _ => True.intro)
        (fun located edge (blocks : EmbeddedClosureHeapRelation _ code _ _) => by
          show EmbeddedClosureHeapRelation _ code _ _
          rw [CertiLean.Runtime.State.write_heap]
          exact blocks.transportAssign
            (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
            edge.execution.targetExecution.allocationExtension
            edge.execution.targetExecution.callPreservation
            edge.execution.targetExecution.assignment.assignResult
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.finalRelation)
        (returns _ returnsReady.letDecl_next.returned)
  | ret fvarId => exact returns fvarId returnsReady.returned
  | @literal _ _ owned borrowed tagged shared declaration next literal literalRefinement
      valueShape scalarLiteral fresh outside kindedOutside sharedFresh spinesOutside _
      nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds closureBlocks
      refine withEntryPremises_iff.mpr fun held sourceTyped rootExtension rootFrame execution => ?_
      refine LocatedEntryRelation.scalarLiteralLetSimulation (certified := certified)
        (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
        ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral located sourceTyped execution
        fun edge _ childTyped nextExecution => ?_
      have step := edge.execution.sourceEvaluation
      rw [valueShape] at step
      exact withEntryPremises_iff.mp
        (nextRecursive returnsReady.letDecl_next sharedClosures leaf tailExtra safe reservedValid rootAvoids
          rootBelow localsUnreserved edge.child
          (counts.assignLocation (by rw [CertiLean.Runtime.State.write_heap])
            edge.execution.targetExecution.finalRelation.runtime
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment)
          (ClosureCasesReadyOn.write_paths fresh outside kindedOutside sharedFresh spinesOutside
            (CertiLean.Runtime.scalarLiteralLet_unnamed
              (primitives := { primitives with call := R }) literalRefinement scalarLiteral
              step).2
            holds)
          (by
            show EmbeddedClosureHeapRelation _ code _ _
            rw [CertiLean.Runtime.State.write_heap]
            exact closureBlocks.transportAssign
              (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
              (BlockAllocation.Extends.refl allocation)
              (Memory.State.PreservesExistingBlocks.refl targetMemory)
              edge.execution.targetExecution.assignment
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.finalRelation))
        (fun premise member =>
          letAssigns premise member located.entry.invariant.state.runtime
            edge.execution.targetExecution.finalRelation.runtime
            (CertiLean.Runtime.State.write_heap _ _ _) (BlockAllocation.Extends.refl allocation)
            (Memory.State.PreservesExistingBlocks.refl targetMemory)
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment (held premise member))
        childTyped rootExtension
        (rootFrame.assignLocation
          (localsUnreserved edge.execution.targetExecution.destinationLookup)
          edge.execution.targetExecution.assignment)
        nextExecution
  | objectCasesSpine member live layer discriminantObject armsJoins _ armsRecursive =>
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have objectTagAbsent :=
        callee.functionNames.objectTagLocalAbsent allocated
            (InlineHeaderClight.objectTagIdentifiers ids)
          identifier
      obtain ⟨_, discriminantLookup, objectType⟩ := (Option.any_eq_true ..).mp discriminantObject
      cases wide with
      | false =>
        refine ClosureCountedRecursiveWith.objectTag slice identifier leanObjectType
          compatibility objectTagAbsent discriminantLookup objectType
          (.of_shape slice fun _ _ holds read => LiveSpines.objectTag holds.2.2.2.2.2 member live read)
          preserves armsJoins (fun alternative member armContinuation armCall => ?_)
        have arm := armsRecursive alternative member (returnsReady.alternative member)
          sharedClosures leaf tailExtra (fun h => nomatch h) (executionContinuation := armContinuation)
        rw [armCall] at arm
        exact arm
      | true =>
        refine ClosureCountedRecursiveWith.selected slice identifier leanObjectType
          compatibility objectTagAbsent discriminantLookup objectType
          (fun _ holds => holds.2.2.2.2.2.block member live)
          (narrowList.bound member (safe rfl).1)
          preserves armsJoins (fun alternative member armContinuation armCall => ?_)
        have arm := armsRecursive alternative member (returnsReady.alternative member)
          sharedClosures leaf tailExtra
          (fun _ => ⟨narrowList.arm (safe rfl).1 member, (safe rfl).2⟩)
          (executionContinuation := armContinuation)
        rw [armCall] at arm
        exact arm
  | @contractLet _ _ owned borrowed tagged shared declaration next call moduleFree
      fresh outside kindedOutside sharedFresh spinesOutside _ nextRecursive =>
      obtain ⟨primitive, contractRefined⟩ := contractCalls
      refine ClosureCountedRecursiveWith.iff_bundled.mpr
        (LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
          (headroom := 0) (nextHeadroom := 0)
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                CountsFit 0 source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LivePaths wide spines owned borrowed source)
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                CountsFit 0 source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LivePaths wide spines owned borrowed source)
          (extra := ClosureHeapAnd code extra)
          (nextExtra := fun allocation sourceState targetMemory =>
            AllocationStateRelation projectionIds (LocalBlock targetLocals) allocation sourceState
                targetMemory ∧
              ClosureHeapAnd code extra allocation sourceState targetMemory)
          (above := fun blocks _ _ => ∀ block, LocalBlock targetLocals block → blocks block)
          (ClosureHeapAnd.keepsPreserveTarget code preserves) ?_ (fun _ _ _ inFrame => .inl inFrame)
          call.target call.notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.target.argumentTypes
            (by
              intro argument member erased
              rw [call.arguments_eq] at member
              obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
              cases erased))
          call.callLowering ?_ ?_
          (LocatedRecursiveWith.of_entryPremises_imp ?_
            (ClosureCountedRecursiveWith.iff_bundled.mp
              (nextRecursive returnsReady.letDecl_next sharedClosures leaf tailExtra safe))))
      · intro _ _ _ _ _ _ _ outcome kept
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
      · intro sourceState evaluatedState values result _ sourceTyped evaluation called
        have primitiveCall :=
          primitive _ _ _ _ _ called moduleFree _ call.target.functionLookup
        obtain ⟨reads, run⟩ :=
          contractRefined call.target.name values sourceState evaluatedState result
            (CallParameterTypes.typedCall (calls := primitives.call) call.parameterTypes
              sourceTyped evaluation primitiveCall)
            call.target.function call.target.functionLookup
        refine ⟨reads, ?_⟩
        intro blocks allocation memory argumentValues caller callerLocals callerTemps
          continuation temporary aboveHolds related counts extraHolds valid argumentsRelated casted
        obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
            finalRelated, ⟨finalCounts, finalExtra⟩, valueRelated, typed⟩ :=
          run blocks allocation memory argumentValues caller callerLocals callerTemps
            continuation temporary related ⟨counts, extraHolds⟩ valid argumentsRelated casted
        exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
          finalRelated, finalCounts,
          ⟨{ finalRelated with
              avoidsReserved := fun address below inFrame =>
                finalRelated.avoidsReserved address below (aboveHolds _ inFrame) },
            finalExtra⟩,
          valueRelated, call.resultTyped _ _ _ _ primitiveCall typed⟩
      · intro sourceState evaluatedState value holds _ evaluation
        rw [call.target.value_eq] at evaluation
        obtain ⟨_, _, called⟩ := CertiLean.Source.evalLet_fap_inv evaluation
        obtain ⟨rfl, unheaped⟩ := call.pure _ _ _ _ (primitive _ _ _ _ _ called moduleFree _
          call.target.functionLookup)
        exact ClosureCasesReadyOn.write_paths fresh outside kindedOutside sharedFresh spinesOutside
          unheaped holds
      · intro _ _ _ held premise member
        rcases List.mem_cons.mp member with rfl | member
        · exact held _ (List.mem_cons.mpr (.inl rfl))
        rcases List.mem_cons.mp member with rfl | member
        · exact held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
        rcases List.mem_singleton.mp member with rfl
        exact (held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
          (List.mem_singleton.mpr rfl)))))).2
  | @natural _ _ owned borrowed tagged shared declaration next literal literalHeader
      literalRefinement valueShape range objectType fresh outside kindedOutside sharedFresh
      spinesOutside _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds closureBlocks
      refine withEntryPremises_iff.mpr fun held sourceTyped rootExtension rootFrame execution => ?_
      refine LocatedEntryRelation.naturalLetSimulation (certified := certified)
        (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
        ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
        literalRefinement valueShape range objectType located sourceTyped execution
        fun edge _ childTyped nextExecution => ?_
      exact withEntryPremises_iff.mp
        (nextRecursive returnsReady.letDecl_next sharedClosures leaf tailExtra safe reservedValid rootAvoids
          rootBelow localsUnreserved edge.child
          ((counts.preserveTarget located.entry.invariant.state.runtime
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation).assign
            (by rw [CertiLean.Runtime.State.write_heap])
            edge.execution.targetExecution.finalRelation.runtime
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult)
          (ClosureCasesReadyOn.writeOwned_paths fresh outside kindedOutside sharedFresh
            spinesOutside (fun _ => nofun) holds)
          (by
            show EmbeddedClosureHeapRelation _ code _ _
            rw [CertiLean.Runtime.State.write_heap]
            exact closureBlocks.transportAssign
              (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation
              edge.execution.targetExecution.assignment.assignResult
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.finalRelation))
        (fun premise member =>
          letAssigns premise member located.entry.invariant.state.runtime
            edge.execution.targetExecution.finalRelation.runtime
            (CertiLean.Runtime.State.write_heap _ _ _)
            edge.execution.targetExecution.allocationExtension
            edge.execution.targetExecution.callPreservation
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult (held premise member))
        childTyped (rootExtension.trans edge.execution.targetExecution.allocationExtension)
        ((rootFrame.trans
            (edge.execution.targetExecution.callPreservation.preservesReservedBlocks
              fun block member => rootFrame.validBlock (reservedValid block member))).assignLocation
          (localsUnreserved edge.execution.targetExecution.destinationLookup)
          edge.execution.targetExecution.assignment.assignResult)
        nextExecution
  | @natArith _ _ owned borrowed tagged shared declaration next untailed call undeclared
      lowering notTail variables grows runs freshOwned freshBorrowed freshTagged
      nextReady =>
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
        closureBlocks
      exact ClosureBigCasesReadyOn.natLetRecursiveWith checkedProgramInput resultsObjects
        baseContext_eq call lowering notTail variables grows runs
        (fun called => Source.closedCall_prim
          (contractCalls.1 _ _ _ _ _ called undeclared _ call.functionLookup))
        freshOwned freshBorrowed freshTagged nextReady returnsReady allocated
        applicationsWith preserves decrements releases increments letAssigns erases frees
        contractCalls.2 (leaf untailed) reservedValid rootAvoids rootBelow localsUnreserved located counts
        ⟨⟨holds.1.1.closures_true, holds.1.2⟩, holds.2.1⟩ closureBlocks
  | forget keptTagged _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
        closureBlocks
      exact nextRecursive returnsReady sharedClosures leaf tailExtra safe reservedValid rootAvoids rootBelow
        localsUnreserved located counts
        ⟨holds.1, fun x member => holds.2.1 x (keptTagged x member), holds.2.2.1,
          fun allowed x member => holds.2.2.2.1 allowed x (keptTagged x member), holds.2.2.2.2⟩
        closureBlocks

section

variable {exits : Bool} {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary) {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero) {owned borrowed : List FVarId}
    {tagged shared kinded : List FVarId} {applies closures tails : Bool}
    {contracts : Name → Option Clight.Function} {spines : List (FVarId × List Nat)}
    {body : Code .impure}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}

include callee baseContext_eq paps codePointers owned borrowed tagged shared kinded applies
    closures tails contracts spines body after

omit closed refined entries applications in
/--
**The simulation of object `cases` and closure applications in front of closure applications, at
further entry premises and every result relation.**

For every call relation `R` and closure primitive whose results are objects (`resultsObjects`), at
the entry locals `targetLocals` of `callee.lowered.function` (`allocated`, so no local shadows
`lean_obj_tag`), every body certified by `ClosureCasesReadyOn … paps applies kinded owned borrowed
tagged shared` whose returns have the representation of `returnType` has a
`ClosureCountedRecursiveWith` simulation over the primitives with calls `R` at the result relation
`relation` of the call continuation framed at `returnType`, at `code`, headroom 0, the fact of
`ClosureCasesReadyWith.closureCountedRecursive` with the bound of the locals of `kinded`
(`KindedBounded`) and the further entry premises `extra`, at every `closures` that is `false` when
`shared` is not empty (`sharedClosures`), when the closure applications of the certificate keep the
members of `extra` (`applicationsWith`, the contract `CountedApplicationsRefineWith` at `extra`) and
every member of `extra` survives target-only activity that preserves every existing block
(`preserves`), count writes (`decrements`), releases (`releases`), the erasure of a live source
object (`erases`), the free of a block that no live source object embeds into (`frees`), a source
increment and its target effect (`increments`) and a `let` run as a call with the assignment of a
local block (`letAssigns`), and some member of `extra` gives `OtherHeaders` when `kinded` is not
empty (`others`), when, if `tails` is `false`, the bodies of `ClosureOwnedBodyReady` at the Nat
call map `contracts` have such a simulation at the fact of
`ClosureOwnedBodyReady.closureCountedRecursiveWith` and the further entry premises `extra` (`leaf`)
and every `return` of a local with the representation of `returnType` has one at every fact
(`returns`). No premise reads the calls of `R`: only `leaf` does. By induction on the certificate:
`leaf` at the weaker fact (with
`OwnedLocalsReady.closures_true`); `returns` at a `return`; for a `cases`
`ClosureCountedRecursiveWith.objectTag` over the arms, whose callee `lean_obj_tag` returns the tag
of a constructor value (`ObjectTagCalleeRuns.of_shape`); for a decrement of a shared local
`ClosureCountedRecursiveWith.decCall`, whose decrement is not final
(`DecrementReady.of_sharedValues`) and keeps the fact (`SharedValues.decrement`,
`CountsFit.decrement`, `ObjectTagDiscriminant.of_constructors`, `TaggedApart.decrementShared`), at
`closures := false` since `shared` is not empty there; for a closure application
`ClosureCountedRecursiveWith.closureApplicationLet`, whose application keeps the owned locals ready
(`OwnedLocalsReady.applyClosure`) and the tagged locals apart (`TaggedApart.applyClosure`), so each
of them still holds a constructor value, with the code after it at `closures := true` and the counts
in their range by the C relation (`CountsFit.of_countsReady`); for a closure application in front of a `cases` on its result the same,
with the fact that the result is a constructor value (`ApplicationsReturnConstructors`), then
`ClosureCountedRecursiveWith.objectTag` over the arms; for an increment
`ClosureCountedRecursiveWith.incZero`, whose increment keeps the fact at the new owned copies
(`OwnedLocalsReady.increment`, `CountsFit.incrementZero`,
`ObjectTagDiscriminant.increment`, `SharedValues.increment`, `TaggedApart.increment`); for a
decrement of an owned local `ClosureCountedRecursiveWith.decCall` at the owned locals ready
(`DecrementReady.of_ownedLocalsReady`), which leaves the other owned locals ready
(`OwnedLocalsReady.release`), keeps the constructor values of `tagged`
(`ObjectTagDiscriminant.decrementOwned`) and keeps them apart from the owned locals
(`TaggedApart.decrement`); for a field projection `ClosureCountedRecursiveWith.projectionLet`, whose
write of the new borrowed local keeps the fact (`OwnedLocalsReady.projection`, `CountsFit.write`,
and the reads of `owned`, `tagged` and `shared`, which the write leaves as they were, on the same
heap: `ObjectTagDiscriminant.of_heap_eq`, `SharedValues.of_heap_eq`, `TaggedApart.write`); for a
decrement of an owned local with a known number of object fields
`ClosureCountedRecursiveWith.decKnownCall`, whose release is ready (`ReleaseReady` of the owned
locals) and is a release of the object (`ReferenceDecrement.exists_release_of_known`), which keeps
the fact as the decrement of an owned local does (`OwnedLocalsReady.release`, `CountsFit.release`,
`ObjectTagDiscriminant.release`, `TaggedApart.release`); for a `cases` on a live local of `kinded`
`ClosureCountedRecursiveWith.objectTagOthers` over the arms, whose discriminant is one of any kind
(`ObjectHeaderDiscriminant.of_kinded`); for a `cases` on a live local of `spines`
`ClosureCountedRecursiveWith.objectTag` over the arms, whose discriminant is a constructor value
(`LiveSpines.objectTag`). Every step keeps `KindedBounded`: it keeps the values of the
locals (`KindedBounded.of_reads`) or writes a local outside `kinded` (`KindedBounded.write`). For
`let y := unbox x` `LocatedEntryRelation.countedUnboxLetRecursiveWith`, whose write of a scalar
keeps the fact (`ClosureCasesReadyOn.write_fact`); for a scalar literal
`LocatedEntryRelation.scalarLiteralLetSimulation`, whose assignment of the destination local keeps
the counts (`CountsReady.assignLocation`), the closure blocks
(`EmbeddedClosureHeapRelation.transportAssign`) and the members of `extra` (`letAssigns`), and whose
write keeps the fact (`ClosureCasesReadyOn.write_fact`); for a `cases` on a `uint8` local
`LocatedEntryRelation.scalarIfSimulation` or `LocatedEntryRelation.scalarSwitchSimulation` over
the arms on the same state; for a self tail call
`JoinedCallee.selfTailLetWith` at the restart of the call at `_start` at the entry premises of
the conclusion (`restarts`, `SelfTailRestartWith`), which only `tails = true` asks for; for a
contract call `let`, which only a function of `contracts` asks for,
`LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering`, whose calls of `R` outside `P` are
calls of the contract primitives (`contractCalls`, first part) that keep the state and return no
heap reference (`ContractLet.pure`), so the write keeps the fact
(`ClosureCasesReadyOn.write_fact`), and whose typed calls of the contract primitives run their C
functions from the worlds of `CountsReady 0` and the closure blocks with `extra`
(`contractCalls`, second part), which the final relation of the caller's frame and the store of
the result keep (`EmbeddedClosureHeapRelation.transportAssign`, `letAssigns`). Every step
keeps `LiveSpines spines` (`LiveSpines.of_reads`, `LiveSpines.of_constructors`, `LiveSpines.write`,
`LiveSpines.projection`, `LiveSpines.increment`, `LiveSpines.release`,
`LiveSpines.applyClosure_erased`). For a call `let` of a function of `contracts` whose result is
held across the code after it, `ClosureBigCasesReadyOn.natLetRecursiveWith` at the weaker fact of
the owned locals at `closures := true`, the counts and `tagged`, whose calls of `R` are calls of the
primitives (`contractCalls`, first part) and so closed calls, and whose bodies after the closure
applications are `leaf`. For fewer tagged locals, the simulation of the code at them, from the
same fact restricted to them.
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedRecursiveExits
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared body after exits)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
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
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (others :
      kinded ≠ [] → ∃ premise ∈ extra, ∀ allocation state memory, premise allocation state memory →
        OtherHeaders allocation.embedding state.heap memory)
    (leaf :
      tails = false →
        ∀ {owned borrowed : List FVarId} {body : Code .impure}
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
              callee paps owned borrowed body after contracts →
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
                  CountsFit 0 source)
              extra body)
    (returns :
      ∀ (fvarId : FVarId) {fact : Runtime.State → Prop}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ReturnTypeReadiness.ReturnReady callee.directContext returnType fvarId →
          ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0 fact extra (.return fvarId))
    (restarts :
      tails = true →
        ∀ {owned borrowed : List FVarId} {tagged shared : List FVarId}
          {closures : Bool} {declaration : LetDecl .impure} {next : Code .impure}
          (site : SelfTailSite callee.directContext declaration next)
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          spinesPassed spines spines (owned ++ borrowed) callee.declaration.params.toList
              site.argumentArray.toList = true →
            movedArguments owned site.argumentArray.toList = true →
            SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
              { primitives with call := R } projectionIds targetLocals rootAllocation
              (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
              declaration.fvarId
              (CountsReady 0 :: (fun _ source _ =>
                (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                  CountsFit 0 source) ∧
                (∀ x ∈ tagged, ∀ value, source.read x = some value →
                  ObjectTagDiscriminant source value) ∧
                CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
                (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
                LiveSpines spines owned borrowed source) ::
                (fun allocation sourceState targetMemory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap
                    targetMemory) :: extra)
              (FramedResultRelation reserved rootMemory returnType
                (relation executionContinuation.callContinuation)))
    (contractCalls :
      (∀ name arguments state finalState result, R name arguments state finalState result →
          (∀ d ∈ P, d.name ≠ name) → ∀ function, contracts name = some function →
            primitives.call name arguments state finalState result) ∧
        CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds
          P contracts primitives.call := by
      exact ⟨(fun _ _ _ _ _ _ _ _ mapped => nomatch mapped),
        fun _ _ _ _ _ _ _ mapped => nomatch mapped⟩)
    (tailExtra : exits = true → extra = [] := by
      first | exact fun _ => rfl | exact fun h => nomatch h) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit 0 source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
          (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
          LiveSpines spines owned borrowed source)
      extra body :=
  ClosureCasesReadyOn.pathExits (wide := false) checkedProgramInput resultsObjects
    baseContext_eq codePointers ready returnsReady sharedClosures allocated applicationsWith
    preserves decrements releases erases frees increments letAssigns others leaf returns
    restarts contractCalls tailExtra (fun h => nomatch h)

omit closed refined entries applications in
/-- The original simulation permits arbitrary extra premises because its terminal
rules only return values already present in the frame. -/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedRecursiveAt
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared body after)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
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
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (others :
      kinded ≠ [] → ∃ premise ∈ extra, ∀ allocation state memory, premise allocation state memory →
        OtherHeaders allocation.embedding state.heap memory)
    (leaf :
      tails = false →
        ∀ {owned borrowed : List FVarId} {body : Code .impure}
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
              callee paps owned borrowed body after contracts →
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
                  CountsFit 0 source)
              extra body)
    (returns :
      ∀ (fvarId : FVarId) {fact : Runtime.State → Prop}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ReturnTypeReadiness.ReturnReady callee.directContext returnType fvarId →
          ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0 fact extra (.return fvarId))
    (restarts :
      tails = true →
        ∀ {owned borrowed : List FVarId} {tagged shared : List FVarId}
          {closures : Bool} {declaration : LetDecl .impure} {next : Code .impure}
          (site : SelfTailSite callee.directContext declaration next)
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          spinesPassed spines spines (owned ++ borrowed) callee.declaration.params.toList
              site.argumentArray.toList = true →
            movedArguments owned site.argumentArray.toList = true →
            SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
              { primitives with call := R } projectionIds targetLocals rootAllocation
              (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
              declaration.fvarId
              (CountsReady 0 :: (fun _ source _ =>
                (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                  CountsFit 0 source) ∧
                (∀ x ∈ tagged, ∀ value, source.read x = some value →
                  ObjectTagDiscriminant source value) ∧
                CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
                (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
                LiveSpines spines owned borrowed source) ::
                (fun allocation sourceState targetMemory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap
                    targetMemory) :: extra)
              (FramedResultRelation reserved rootMemory returnType
                (relation executionContinuation.callContinuation)))
    (contractCalls :
      (∀ name arguments state finalState result, R name arguments state finalState result →
          (∀ d ∈ P, d.name ≠ name) → ∀ function, contracts name = some function →
            primitives.call name arguments state finalState result) ∧
        CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds
          P contracts primitives.call := by
      exact ⟨(fun _ _ _ _ _ _ _ _ mapped => nomatch mapped),
        fun _ _ _ _ _ _ _ mapped => nomatch mapped⟩) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit 0 source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
          (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
          LiveSpines spines owned borrowed source)
      extra body :=
  ClosureCasesReadyOn.closureCountedRecursiveExits checkedProgramInput resultsObjects
    baseContext_eq codePointers ready returnsReady sharedClosures allocated applicationsWith
    preserves decrements releases erases frees increments letAssigns others leaf returns restarts
    contractCalls (fun h => nomatch h)

end

/--
**The simulation of object `cases` and closure applications in front of closure applications, at
further entry premises**, at the counted result relation at headroom 0:
`ClosureCasesReadyOn.closureCountedRecursiveAt` at `CountedResultRelation`, whose `leaf` is
`ClosureOwnedBodyReady.closureCountedRecursiveWith` (from the calls `closed`, `refined`, `entries`,
the applications `applications` and `applicationsWith`, the kept premises and the Nat calls of the
body at `contracts`, `contractsRefine`) and whose `returns` is
`LocatedEntryRelation.countedReturnRecursive` under the further entry premises
(`LocatedRecursiveWith.append_entryPremises`). The body may also have contract call
`let`s of the map `contracts` of the contract primitives to their C functions: the calls of `R`
outside `P` are calls of the primitives, since they are closed calls of `P` (`closed`,
`Source.closedCall_prim_of_undeclared`), and the typed calls of the primitives refine over
`contracts` from the worlds of `CountsReady 0`, the closure blocks and `extra` (`contractsRefine`,
which holds by default at the empty map `contracts := fun _ => none`).
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedRecursiveOn
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}

    {tagged shared kinded : List FVarId}
    {applies closures tails : Bool} {contracts : Name → Option Clight.Function}
    {spines : List (FVarId × List Nat)}
    {body : Code .impure}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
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
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (others :
      kinded ≠ [] → ∃ premise ∈ extra, ∀ allocation state memory, premise allocation state memory →
        OtherHeaders allocation.embedding state.heap memory)
    (restarts :
      tails = true →
        ∀ {owned borrowed : List FVarId} {tagged shared : List FVarId}
          {closures : Bool} {declaration : LetDecl .impure} {next : Code .impure}
          (site : SelfTailSite callee.directContext declaration next)
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          spinesPassed spines spines (owned ++ borrowed) callee.declaration.params.toList
              site.argumentArray.toList = true →
            movedArguments owned site.argumentArray.toList = true →
            SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
              { primitives with call := R } projectionIds targetLocals rootAllocation
              (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
              declaration.fvarId
              (CountsReady 0 :: (fun _ source _ =>
                (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                  CountsFit 0 source) ∧
                (∀ x ∈ tagged, ∀ value, source.read x = some value →
                  ObjectTagDiscriminant source value) ∧
                CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
                (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
                LiveSpines spines owned borrowed source) ::
                (fun allocation sourceState targetMemory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap
                    targetMemory) :: extra)
              (FramedResultRelation reserved rootMemory returnType
                (CountedResultRelation program runtime { primitives with call := R } projectionIds
                  executionContinuation.callContinuation targetLocals rootAllocation 0)))
    (contractsRefine :
      CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds P
        contracts primitives.call := by
      exact fun _ _ _ _ _ _ _ mapped => nomatch mapped) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit 0 source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
          (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
          LiveSpines spines owned borrowed source)
      extra body :=
  ClosureCasesReadyOn.closureCountedRecursiveAt checkedProgramInput resultsObjects
    baseContext_eq codePointers ready returnsReady sharedClosures
    allocated applicationsWith preserves decrements releases erases frees increments letAssigns
    others
    (relation := fun continuation =>
      CountedResultRelation program runtime { primitives with call := R } projectionIds
        continuation targetLocals rootAllocation 0)
    (fun _ => fun ready returnsReady =>
      ready.closureCountedRecursiveWith checkedProgramInput closed refined entries applications
        resultsObjects baseContext_eq codePointers applicationsWith preserves decrements releases
        erases frees increments letAssigns contractsRefine returnsReady)
    (fun fvarId _ _ ready =>
      (LocatedEntryRelation.countedReturnRecursive fvarId ready
        (Nat.le_refl 0)).append_entryPremises _)
    restarts
    ⟨fun _ _ _ _ _ call undeclared _ _ =>
      Source.closedCall_prim_of_undeclared (closed _ _ _ _ _ call) undeclared,
      contractsRefine⟩

/-- **The simulation of object `cases` and closure applications in front of closure applications, at
further entry premises**, for the certificates with no `cases` on a discriminant of any kind:
`ClosureCasesReadyOn.closureCountedRecursiveOn` at `kinded := []`, where `KindedBounded` holds at
every state (`KindedBounded.nil`). -/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedRecursiveWith
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}

    {tagged shared : List FVarId}
    {applies closures : Bool}
    {body : Code .impure}
    (ready :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
        paps applies owned borrowed tagged shared body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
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
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit 0 source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
          (applies = true → TaggedApart owned tagged source))
      extra body := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
  exact ClosureCasesReadyOn.closureCountedRecursiveOn checkedProgramInput closed refined entries
    applications resultsObjects baseContext_eq codePointers ready returnsReady sharedClosures
    allocated applicationsWith preserves decrements releases erases frees increments letAssigns
    (fun nonempty => absurd rfl nonempty) (fun allowed => absurd allowed Bool.false_ne_true)
    (contractsRefine := fun _ _ _ _ _ _ _ mapped => nomatch mapped)
    reservedValid rootAvoids rootBelow localsUnreserved located counts
    ⟨holds.1, holds.2.1, holds.2.2.1, holds.2.2.2, KindedBounded.nil,
      fun _ _ member => nomatch member⟩

/--
**The simulation of object `cases` and closure applications in front of closure applications.** It
is `ClosureCasesReadyWith.closureCountedRecursiveWith` at `extra := []`, with `applications` as
both application contracts: under the premises of `ClosureOwnedBodyReady.closureCountedRecursive`,
at the entry locals `targetLocals` of `callee.lowered.function` (`allocated`, so no local shadows
`lean_obj_tag`), every body certified by
`ClosureCasesReadyWith … paps applies owned borrowed tagged shared` whose returns have the
representation of `returnType` has a `ClosureCountedRecursive` simulation over the primitives with
calls `R`, at `code`, headroom 0 and the fact that `owned` and `borrowed` are `OwnedLocalsReady` at
`closures`, the counts are in their range, each local of `tagged` holds a constructor value, the
values of `shared` are `SharedValues` and, when `applies` is `true`, the owned locals do not reach
the objects of `tagged` (`TaggedApart`), at every `closures` that is `false` when `shared` is not
empty (`sharedClosures`).
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedRecursive
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}

    {tagged shared : List FVarId}
    {applies closures : Bool}
    {body : Code .impure}
    (ready :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
        paps applies owned borrowed tagged shared body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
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
    {bodyState : Runtime.State} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit 0 source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
          (applies = true → TaggedApart owned tagged source))
      body :=
  ready.closureCountedRecursiveWith checkedProgramInput closed refined entries applications
    resultsObjects baseContext_eq codePointers returnsReady sharedClosures allocated (extra := [])
    (applicationsWith := applications) (preserves := fun _ member => nomatch member)
    (decrements := fun _ member => nomatch member) (releases := fun _ member => nomatch member)
    (erases := fun _ member => nomatch member) (frees := fun _ member => nomatch member)
    (increments := fun _ member => nomatch member) (letAssigns := fun _ member => nomatch member)

/--
**The simulation of object `cases` in front of closure applications.** It is
`ClosureCasesReadyWith.closureCountedRecursive` at `applies := false`, whose last conjunct of the
fact every state meets: under the premises of `ClosureOwnedBodyReady.closureCountedRecursive`, at
the entry locals `targetLocals` of `callee.lowered.function` (`allocated`), every body certified by
`ClosureCasesReady … paps owned borrowed tagged shared` whose returns have the representation
of `returnType` has a `ClosureCountedRecursive` simulation over the primitives with calls `R`, at
`code`, headroom 0 and the fact that `owned` and `borrowed` are `OwnedLocalsReady` at `closures`,
the counts are in their range, each local of `tagged` holds a constructor value and the values
of `shared` are `SharedValues`, at every `closures` that is `false` when `shared` is not empty
(`sharedClosures`).
-/
theorem closureCountedRecursive
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}

    {tagged shared : List FVarId}
    {closures : Bool}
    {body : Code .impure}
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed tagged shared body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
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
    {bodyState : Runtime.State} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit 0 source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source)
      body :=
  LocatedEntryRelation.ClosureCountedRecursive.strengthen
    (ClosureCasesReadyWith.closureCountedRecursive checkedProgramInput closed refined entries
      applications resultsObjects baseContext_eq codePointers ready returnsReady sharedClosures
      allocated)
    fun _ holds => ⟨holds.1, holds.2.1, holds.2.2, nofun⟩

end

end ClosureCasesReady

end CertiLean.CompCert.V318.Concrete.Runtime
