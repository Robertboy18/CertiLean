/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.DropsOnceModule

/-!
# The counted simulation of the suffix after a builder call

`CalleeBodyReadyWith.warmCountedSuffix` proves `LocatedRecursiveWith` for a body `code` under the
closed primitives `(Source.Model.prims.withWarmCells stored).closeCalls P`, at the invariant that
the heap lies below the next address (`HeapBelowNext`) and that the locals
`countedDecIds code ++ countedCallIds P code` that hold heap addresses point to big numbers
(`DropsBig`), with the root-frame result relation at `WithCounts 0 good`. Its premises: `good`
satisfies `DropsKeeps` and ties an mpz ghost (`ties`); `program.input = certified.program` and
`callee.baseContext = resolved.context runtimeBoundary`; the names with a stored value are in
`reads`; `code` passes `ContractLine.checkCountedWith true [] []`, `warmBigLets` and the
return-type check and is ready (`CalleeBodyReadyWith`); the root memory is warm (`rootWarm`); the
statics are placed and the once cells filled with the values that the static and once reads
return, and the values of the cells have their generated types (`valueTyped`); the closed
primitives keep big numbers (`KeepsBig`); and the calls of `P` through `functions` refine their
source calls at warm worlds (`length`, `entries`). The calls are resolved in the table of `P`, which need not contain
the caller. The proof applies `CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime
open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EmitC.RuntimeRefinement
open CertiLean.EndToEnd

/-- Once the retention prefix has delivered the big-number invariant, the
ordinary counted simulation applies to the suffix. Its calls are resolved
only in the helper table, which need not contain the outer caller. -/
theorem CalleeBodyReadyWith.warmCountedSuffix
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties : ∀ {allocation : BlockAllocation} {state : Runtime.State} {memory : Memory.State},
      good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {code : Code .impure} {reads : List Name} {stored : Name → Option Runtime.Value}
    (storedReads : ∀ f, (stored f).isSome = true → f ∈ reads)
    (line : ContractLine.checkCountedWith true [] [] code = true)
    (big : warmBigLets P reads (countedDecIds code ++ countedCallIds P code) code = true)
    (returns : ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code)
    (ready : CalleeBodyReadyWith certified program runtime projectionIds P
      ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P))
      functions callee true pointers cells false true code)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model ((Source.Model.prims.withWarmCells stored).closeCalls P))}
    (rootWarm : warm reserved rootAllocation rootMemory)
    {value : Name → Runtime.Value}
    (placed : (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
      rootAllocation rootMemory)
    (staticReads : ∀ entry ∈ pointers, ∀ {args s t v},
      ((Source.Model.prims.withWarmCells stored).closeCalls P).call entry.1 args s t v →
        t = s ∧ v = value entry.1)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled : ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident},
      (name, type, slot, cell) ∈ cells → ∀ {init : Clight.Ident} {initBlock : Block},
        (Global.ofProgram program.input).findSymbol init = some initBlock →
          RootFrame.OnceFilled (some ⟨reserved, rootMemory, callee.declaration.type⟩) program.input
            rootAllocation (value name) slot cell init)
    (onceReads : ∀ entry ∈ cells, ∀ {args s t v},
      ((Source.Model.prims.withWarmCells stored).closeCalls P).call entry.1 args s t v →
        t = s ∧ v = value entry.1)
    (preserve : ((Source.Model.prims.withWarmCells stored).closeCalls P).KeepsBig)
    (length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (entries : CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        countedBigArguments P name arguments state →
          EntriesRun (ClightCallRunAt (fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧
            RootFrame.WarmWithin warm reserved rootMemory callee.declaration.type targetLocals
              rootAllocation allocation state memory) program runtime projectionIds) P name function
            resultTyped arguments state finalState result) P functions
          ((Source.Model.prims.withWarmCells stored).closeCalls P).call) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
      (some fun s => s.HeapBelowNext ∧ s.DropsBig (countedDecIds code ++ countedCallIds P code))
      program runtime ((Source.Model.prims.withWarmCells stored).closeCalls P) projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, callee.declaration.type⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime
          ((Source.Model.prims.withWarmCells stored).closeCalls P) projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] := by
  let p := (Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)
  let R := ((Source.Model.prims.withWarmCells stored).closeCalls P).call
  have closed : ∀ n a s t v, R n a s t v → Source.closedCall (rt := Runtime.model p) P p.call
      Source.Model.enter Source.Model.leave n a s t v := fun _ _ _ _ _ => id
  exact CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops checkedProgramInput baseContext_eq
    (primitives := p) (R := R)
    (fun _ _ _ _ _ call => Source.closedCall_of_le
      (fun _ _ _ _ _ h => .inl (.inl (.inl (.inl h)))) (closed _ _ _ _ _ call))
    keeps.keeps keeps.increment keeps.replaceStore keeps.preserveTarget
    (invariant := some fun s => s.HeapBelowNext ∧
      s.DropsBig (countedDecIds code ++ countedCallIds P code))
    (fun held step => step.keepsBigBelow.dropsBig held)
    (fun held step => step.keepsBigBelow.dropsBig held)
    (fun held step => step.keepsBigBelow.dropsBig held)
    (within := RootFrame.WarmWithin warm reserved rootMemory callee.declaration.type targetLocals
      rootAllocation)
    (CallsRefineOn.ofEntries length entries)
    (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
    (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
      (fun _ _ _ _ _ => id) closed)
    (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
    (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
    (fun _ _ _ _ _ _ _ outside called => Source.prim_of_closedCall_outside outside
      (Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called)))
    ready line (entries.imp fun _ _ _ _ _ _ _ ran held => ran held.1)
    (fun d mem => Runtime.State.DropsBig.letPreserves_bigLet preserve
      (warmBigLets_bigLet big storedReads R closed d mem))
    (fun _ mem _ _ eq _ _ held => countedBigArguments_of_dropsBig mem eq held.2)
    (fun _ _ mem => CountedDropFrees.of_mpz ⟨⟨ghost, ties⟩, keeps.decrement, keeps.release,
      fun held read lookup => (held.2 (List.mem_append_left _ mem) read).2 lookup,
      fun held _ step => step.keepsBigBelow.dropsBig held⟩)
    returns placed staticReads valueTyped filled onceReads
    (fun _ _ _ _ _ _ extension existing within =>
      RootFrame.WarmWithin.existing extension existing within)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ lookup assignment within =>
      RootFrame.WarmWithin.assign lookup assignment within)
    (fun _ _ _ premises extension preserved => ⟨premises, rootWarm, extension, preserved⟩)

end CertiLean.CompCert.V318.Concrete.Runtime
