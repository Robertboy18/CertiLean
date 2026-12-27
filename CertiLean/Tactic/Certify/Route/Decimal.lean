/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.CstrToNat
public import CertiLean.Contract.Route.Nodes
public import CertiLean.EndToEnd.Closing.Line
public import CertiLean.EndToEnd.Closing.Route.OrderedRuns
public import CertiLean.EndToEnd.Concrete.Let.LiteralRooted
public import CertiLean.Tactic.Certify.Route.Tables

/-! # Counted heap after a decimal natural literal

The contract of `lean_cstr_to_nat` (`Contract.cstrToNatEntry`) gives the count
and the ghost reading of the fresh MPZ object, as natural arithmetic does. They
survive the assignment of the result to the generated local. All results hold at
every runtime that meets this contract.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

variable {need : RouteConfig} {codes : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {entry allocation : BlockAllocation}
  {ids : ProjectionHeaderClight.Identifiers} {memory : Memory.State}
  {state : CertiLean.Runtime.State}

/-- **A number that the runtime made keeps the counted heap relation**: the memory of
every allocation that the contracts allow has all its components, for the new object too. -/
theorem RouteTie.decimalAllocation {reserved : Block → Prop}
    (framed : ghost.Framed) [ghost.headed.Route entry]
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (ready : WithCounts 0 (RouteTie need codes strings ghost.headed entry)
      allocation state memory) {n : Nat} {result : Value} {m : Memory.State}
    (made : Contract.Allocates ghost.headed memory n result m) :
    WithCounts 0 (RouteTie need codes strings ghost.headed entry)
      allocation.extend (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 m := by
  obtain ⟨_, allocated, reading, _, count, writable⟩ := made
  have block : allocation.extend.embedding allocation.sourceNext = memory.nextBlock := by
    rw [BlockAllocation.extend_new, ← relation.targetNext_eq]
  rw [← block] at reading count writable
  exact (RouteTie.tableKeeps framed).withCounts_grows relation ready allocation.extend_extends
    allocated.preservesExistingBlocks reading count writable

open CertiLean

/-- A generated store writes a local block. It preserves every heap object,
including the newly allocated number and the word holding its count. -/
theorem CstrNaturalLetEdge.counted
    {runtime : Runtime.Interface} {program : CheckedProgram} {primitives : Runtime.Primitives}
    {boundary : Program.HeaderBoundary}
    {header : LiteralHeaderClight.ExternalBoundaryCertificate LP64ClightContext.context boundary}
    {direct : Direct.Context} {fn : Clight.Function} {table : ToClight.StringTable}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {lowering : ToClight.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {joins : JoinEnv} {d : LetDecl .impure} {next : Code .impure}
    {n : Nat} {tail : List Clight.Statement}
    (edge : CstrNaturalLetEdge runtime program primitives header ids direct fn table continuation
      lowering locals temps allocation memory joins state d next n tail)
    (framed : ghost.Framed) (large : Runtime.smallNatBound RuntimeLimits.lean64 ≤ n)
    (post : WithCounts 0 (RouteTie need codes strings ghost.headed entry) allocation.extend
      (state.allocate (Runtime.HeapObject.initialMPZ n)).1
      edge.execution.targetExecution.runtimeOutcome.finalMemory) :
    WithCounts 0 (RouteTie need codes strings ghost.headed entry)
      edge.execution.targetExecution.laterAllocation
      (edge.evaluatedState.write d.fvarId edge.sourceValue)
      edge.execution.targetExecution.finalMemory := by
  let target := edge.execution.targetExecution
  have source : edge.evaluatedState = (state.allocate (Runtime.HeapObject.initialMPZ n)).1 := by
    have step := edge.execution.concreteEvaluation
    generalize edge.evaluatedState = evaluated, edge.sourceValue = value at step ⊢
    cases step with
    | natImmediate small => exact False.elim (Nat.not_lt.mpr large small)
    | natMPZ => rfl
  have later := (target.runtimeOutcome.branch.resolve_left fun small =>
    Nat.not_lt.mpr large small.1).2.1
  have before : WithCounts 0 (RouteTie need codes strings ghost.headed entry)
      target.laterAllocation edge.evaluatedState target.callMemory := by
    rw [target.callMemory_eq, target.later_eq, later]
    rw [← source] at post
    exact post
  have call := target.runtimeOutcome.finalRelation.runtime
  rw [← target.later_eq, ← target.callMemory_eq] at call
  exact RouteStep.withCounts_keepsLetAssign (RouteTie.step (projectionIds := ids) framed.headed)
    _ List.mem_cons_self call target.finalRelation.runtime rfl (.refl _)
    (.refl _) target.destinationLookup target.assignment before


open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.RuntimeRefinement

namespace LocatedRecursiveWith

/-- Replay the compiler's decimal call under the counted heap invariant, at every
runtime that meets the contract of `lean_cstr_to_nat`.
The proof reads the registered bytes from the program frame. The continuation
only needs the new count and heap facts, so later writes need no frame premise. -/
theorem countedDecimal
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (framed : ghost.Framed) [ghost.headed.Route entry]
    (includes : ContractLayer.IncludesOf [Contract.cstrToNatEntry] runtime ghost.headed)
    (finalMember :
      ∀ entry, entry ∈ lowered.stringTable.entries →
        entry ∈ certified.clight.lowered.stringTable.entries)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : ¬ literal < UInt64.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        resultRelation next clightTail none
        [WithCounts 0 (RouteTie need codes strings ghost.headed entry)]) :
    LocatedRecursiveWith frame invariant program runtime
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      resultRelation (.let declaration next) clightTail none
      [FrameReady program runtime targetLocals,
        WithCounts 0 (RouteTie need codes strings ghost.headed entry)] :=
  introWith fun premises located held sourceTyped holds rootExtension preserved sourceExecution => by
    obtain ⟨baseline⟩ := held _ List.mem_cons_self
    have counts := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have large : Runtime.smallNatBound RuntimeLimits.lean64 ≤ literal :=
      Nat.le_trans (by decide : Runtime.smallNatBound RuntimeLimits.lean64 ≤ UInt64.size) (Nat.le_of_not_lt range)
    have stringGlobal : LiteralStringGlobalAvailable program.input LP64ClightContext.context
        lowered.stringTable := environment.literalStringGlobalAvailable finalMember
    have stringAddress : LiteralStringAddressAvailable
        (clightModel program runtime) LP64ClightContext.context
        lowered.function lowered.stringTable :=
      environment.literalStringAddressAvailable stringGlobal baseline.initialized
        fun member => ToClight.lowerTranslationUnit_stringNames certified.clight.lower_eq
          (finalMember _ member)
    have notTail : Direct.isTailCall directContext (.let declaration next) = false :=
      isTailCall_let_literal valueShape
    obtain ⟨_, _, valueStep, _⟩ := (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
    obtain ⟨edge, retained⟩ := CstrNaturalLetEdge.ofDecimalLocatedEntry
      ⟨located, baseline⟩ range valueShape valueStep literalRefinement objectType notTail
      (programNatLiteralTargetCompatibilityAtDeclaration certified environment.directContext_eq rfl)
      stringGlobal stringAddress (environment.cstrResolvedTarget header located) environment.namesNodup
      fun _ digits => (includes.cstrToNat (.head _) digits
        (RouteTie.satisfiable located.entry.invariant.state.runtime counts _ (.refl _)).allocates).mono
          fun _ made => RouteTie.decimalAllocation framed located.entry.invariant.state.runtime counts made
    refine FramedLocatedEntryRelation.literalCallLetSimulation literalRefinement valueShape
      (by rw [valueShape]; exact objectType) edge.destination edge.execution.sourceEvaluation
      edge.execution.concreteEvaluation edge.execution.lowering.prefixEmission
      edge.execution.lowering.statementLowering edge.execution.targetExecution.targetSteps
      (by simp [literalCallClightStatement]) sourceTyped sourceExecution ?_
    intro childTyped nextExecution
    exact nextRecursive.elimWith premises edge.child.located
      (fun premise member => by
        rw [List.mem_singleton.mp member]
        exact edge.counted framed large (retained large))
      childTyped (preserves.holds holds edge.execution.sourceEvaluation)
      (rootExtension.trans edge.execution.toObjectLiteral.allocationExtension)
      ((preserved.existing premises edge.execution.toObjectLiteral.callPreservation).assignLocation
        premises edge.execution.toObjectLiteral.destinationLookup edge.execution.toObjectLiteral.assignment)
      nextExecution

end LocatedRecursiveWith
/-- A nullary initializer returning a decimal literal runs on a complete program
memory. The returned pointer has the source allocation and reference count
required by the subsequent cell store. The source can be any heap. -/
theorem GeneratedCallee.decimal
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {result : Runtime.Value} {last : Runtime.State}
    (callee : GeneratedCallee program runtime)
    (includes : ContractLayer.IncludesOf [Contract.cstrToNatEntry] runtime ghost.headed)
    (environment : ErasedLetProgramEnvironment certified program runtime
      callee.declaration callee.directContext callee.lowered.function)
    (header : LiteralHeaderClight.ExternalBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (refines : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (finalMember : ∀ e, e ∈ callee.lowered.stringTable.entries →
      e ∈ certified.clight.lowered.stringTable.entries)
    (framed : ghost.Framed) [ghost.headed.Route entry]
    (parameters : callee.declaration.params.toList = [])
    {d : LetDecl .impure} {n : Nat}
    (body : callee.code = .let d (.return d.fvarId))
    (literal : d.value = .lit (.nat n)) (large : ¬ n < UInt64.size)
    (object : Direct.isObjectType d.type = true)
    (execution : Exec (Runtime.model primitives) .empty (Source.Model.enter state)
      callee.code (.returned result last)) :
    ClightCallRunAtWarm (WithCounts 0 (RouteTie need codes strings ghost.headed entry))
      (fun _ _ m => Nonempty (Global.ProgramMemoryBaseline program.input m))
      program runtime ids callee.lowered.function (GeneratedValueType · callee.declaration.type)
      [] state (Source.Model.leave state last) result := by
  let tie := RouteTie need codes strings ghost.headed entry
  have keeps : KeepsRouteStep need.scalars ids codes tie := RouteTie.step framed.headed
  have bound : bindParams (Runtime.model primitives) callee.declaration.params.toList []
      (Source.Model.enter state) = some (Source.Model.enter state) := by
    rw [parameters]
    rfl
  intro reserved allocation memory args caller locals temps k tmp relation counts valid baseline related casted
  obtain ⟨initial⟩ := baseline
  obtain ⟨target, m, w, traces, steps, grown, frame, held, good, value, typed⟩ :=
    callee.returningAtEntry (atEntry := fun l a s m =>
        FrameReady program runtime l a s m ∧ WithCounts 0 tie a s m)
      (fact := fun _ => True)
      (resultRelation := fun l a => ResultRelationAt (WithCounts 0 tie) program runtime primitives ids
        .stop l a)
      (final := fun a m => WithCounts 0 tie a (Source.Model.leave state last) m)
      (by
        intro l _ root _ hv avoid below apart lo ts a m s located ready _ typed ext kept run
        have returns := callee.returnTypesReady
        rw [body] at located run returns ⊢
        have recursive : LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩)
            none program runtime primitives ids callee.directContext callee.lowered .stop .stop l
            root .empty (.returned result last)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt (WithCounts 0 tie) program runtime primitives ids .stop l root))
            (.let d (.return d.fvarId)) [] none
            [FrameReady program runtime l, WithCounts 0 tie] := by
          refine LocatedRecursiveWith.countedDecimal environment header refines framed includes
            finalMember literal large object trivial ?_
          exact LocatedRecursiveWith.returnLocal_at (fvarId := d.fvarId)
            (fun _ _ _ _ rel freed count => keeps.tieSteps.freeListCounts count rel
              (fun _ h => localBlock_of_mem_blocksOfLocals h) freed)
            returns.letDecl_next.returned
        exact recursive.elimWith ⟨hv, avoid, below, apart⟩ located
          (by
            intro premise member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact ready.1
            · exact ready.2)
          typed trivial ext kept run)
      (fun _ _ t rel => by
        cases t with
        | returning v k m =>
          obtain ⟨rfl, _⟩ := rel.1
          obtain ⟨w, grows, final, value, count⟩ := rel.2 _ _ _ _ _ rfl rfl
          exact ⟨v, m, w, rfl, grows, final, ⟨count.1, keeps.heap count.2 rfl⟩, value⟩
        | _ => cases rel.1)
      bound (SourceStateTyped.enter _ state) trivial execution relation
      (fun l _ w m prologue grows kept =>
        ⟨⟨initial.localFrameOfEntry prologue⟩,
          let count := keeps.tieSteps.preserveCounts counts relation grows kept
          ⟨count.1, keeps.heap count.2 rfl⟩⟩)
      valid (by rw [parameters]; exact related) casted
  exact ⟨target, m, w, _, steps.callReturn (some tmp) caller locals temps k,
    grown, frame, held, good, value, typed⟩

open CertiLean.EndToEnd

/-- The number that a decimal initializer returns is the only object that it allocates, and this
object has no children. The publication of the number marks nothing else, so the heap before it may
hold any closures. -/
theorem decimal_marksFrom {need : RouteNeeds} {primitives : Runtime.Primitives}
    (refines : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {d : LetDecl .impure} {n : Nat} {last : Runtime.State} {result : Runtime.Value}
    (literal : d.value = .lit (.nat n)) (large : ¬ n < UInt64.size)
    (execution : Exec (Runtime.model primitives) .empty (Source.Model.enter state)
      (.let d (.return d.fvarId)) (.returned result last)) :
    need.MarksFrom state.next [result] (Source.Model.leave state last) := by
  obtain ⟨middle, value, step, returned⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
  obtain ⟨_, read, same⟩ := (Exec.return_iff _ _ _ _ _).mp returned
  rw [literal] at step
  have allocated := refines _ _ _ _ step.literal_inv
  cases same
  have result_eq : some value = some result := by
    refine Eq.trans ?_ read
    exact ((CertiLean.Runtime.State.read_write middle d.fvarId d.fvarId value).trans (ite_eq_left rfl)).symm
  cases result_eq
  cases allocated with
  | natImmediate small =>
    exact absurd small (Nat.not_lt.mpr
      (Nat.le_trans (by decide : Runtime.smallNatBound RuntimeLimits.lean64 ≤ UInt64.size)
        (Nat.le_of_not_lt large)))
  | natMPZ =>
    let start := Source.Model.enter state
    have found := start.allocate_lookup (Runtime.HeapObject.initialMPZ n)
    have only : ∀ {a}, MarkReach (start.allocate (Runtime.HeapObject.initialMPZ n)).1.heap
        [.heap start.next] a → a = start.next := by
      intro a reach
      induction reach with
      | root member => exact Runtime.Value.heap.inj (List.mem_singleton.mp member)
      | child _ lookup pushed member ih =>
        subst ih
        cases found.symm.trans lookup
        cases pushed
        cases member
    intro a object reach lookup _
    obtain rfl := only reach
    cases found.symm.trans lookup
    exact ⟨Nat.le_refl _, trivial⟩

/-- Read the checked function body itself, including the identity of the local
whose value the function returns. -/
def decimalBody : Code .impure → Bool
  | .let d (.return x) => match d.value with
    | .lit (.nat n) => x == d.fvarId && decide (¬ n < UInt64.size) && Direct.isObjectType d.type
    | _ => false
  | _ => false

/-- The initializer of `u` returns a decimal constant and can be the first call after the program
globals have been initialized, at every code map and every runtime that meets the contract of
`lean_cstr_to_nat`. Every result satisfies the usual counted mark rule. -/
def DecimalStart (program : CheckedProgram) (inits : List (Name × Clight.Ident))
    (u : CellUnit) : Prop :=
  decimalBody u.code = true ∧ ∀ (need : RouteConfig) (codes : Name → Value) (strings : Prop) (ghost : MpzGhost)
    (entry : BlockAllocation) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (value : Name → SourceValue)
    (reserved : Block → Prop) (state : CertiLean.Runtime.State) (memory : Memory.State),
      ghost.Framed → ghost.headed.Route entry →
      ContractLayer.IncludesOf [Contract.cstrToNatEntry] runtime ghost.headed →
      Global.initialMemory program.input = some memory →
      (∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
        block.toNat < entry.targetNext.toNat) →
      InitializerOrder.FirstCell need codes strings ghost entry entry program runtime ids inits
        members pointers [] value reserved entry state memory u

/-- An accepted initializer assigns its literal to the returned local. -/
theorem decimalBody_sound {code : Code .impure} (h : decimalBody code = true) :
    ∃ (d : LetDecl .impure) (n : Nat), code = .let d (.return d.fvarId) ∧
      d.value = .lit (.nat n) ∧ ¬ n < UInt64.size ∧ Direct.isObjectType d.type = true := by
  unfold decimalBody at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, large⟩, obj⟩ := h
  exact ⟨_, _, rfl, by assumption, large, obj⟩

/-- The body of a decimal initializer has the shape of the line route, so the entry facts that the
counted route checks for every callee give the facts of its generated callee. -/
theorem lineReady_of_decimalBody {input : Closing.Input} (ready : input.RouteCalleeReady)
    (parameters : input.declaration.params.toList = [])
    (check : decimalBody input.code = true) : input.LineCalleeReady := by
  obtain ⟨d, n, body, literal, -, -⟩ := decimalBody_sound check
  refine { ready.toCalleeEntryReady with body := ?_, selfCalls := ready.selfCalls }
  have none : input.cParameters.map (·.fvarId) = [] := by
    rw [input.cParameters_eq, parameters]
    rfl
  rw [none, body]
  exact .letDecl rfl (by rw [literal]; rfl) (.return List.mem_cons_self)

/-- Connect the checked program, the declaration and the initialization slot.
The only external step is the call on its registered decimal string. -/
theorem DecimalStart.of_ready (input : Closing.Input) (inits : List (Name × Clight.Ident))
    (u : CellUnit) (init : Clight.Ident) (index : Nat)
    (listed : inits[0]? = some (u.cell.1, init))
    (defined : input.evaluation.lowered.definitions[index]? =
      some (init, .function (.internal input.function)))
    (ready : input.LineCalleeReady)
    (parameters : input.function.parameters = [] ∧ input.declaration.params.toList = [])
    (same : input.declaration.name = u.cell.1 ∧ input.declaration.type = u.cell.2.1 ∧
      input.code = u.code ∧ u.calls = [input.declaration])
    (check : decimalBody input.code = true)
    (strings : input.lowered.stringTable.entries ⊆
      input.programCertificate.clight.lowered.stringTable.entries) :
    DecimalStart input.program inits u := by
  obtain ⟨d, n, body, literal, large, obj⟩ := decimalBody_sound check
  refine ⟨same.2.2.1 ▸ check, ?_⟩
  intro need codes names ghost first rt ids members pointers value reserved state m framed route
    includes initialized globals last source extension old held valid _ _
  let callee := ready.callee input.program rt
  let prim := ((Source.Model.routePrims u.externs u.smallTags).withWarmCells
    (Closing.tablesStored u.pointers u.cells value)).closeCalls u.calls
  have execution : Exec (Runtime.model prim) .empty (Source.Model.enter state) callee.code
      (.returned (value u.cell.1) last) := by
    change Exec _ _ _ input.code _
    rw [same.2.2.1]
    exact source
  obtain ⟨header⟩ := input.headerCertificates.2
  letI : ghost.headed.Route first := route
  have call := callee.decimal (certified := input.programCertificate)
    (ids := ids) (need := need) (codes := codes) (entry := first) (strings := names)
    includes ⟨rfl, rfl, callee.functionNames⟩
    header.external (fun _ _ _ _ h => h) (fun _ h => strings h)
    framed parameters.2 body literal large obj execution
  obtain ⟨target, middle, world, traces, returns, grown, kept, relation, ⟨counts, tied⟩,
      related, resultTyped⟩ :=
    call reserved first m [] input.function (ClightSemantics.emptyLocalEnvironment _)
      (ClightSemantics.emptyTempEnvironment _) .stop .one held.relation
      ⟨held.counts, held.tied⟩ valid ⟨Global.ProgramMemoryBaseline.atInitial initialized⟩ .nil
      (by change ArgumentsCasted _ _ _ (input.function.parameters.map Prod.snd) []
          rw [parameters.1]
          exact .nil)
  have initial : TieHeld ids reserved 0 (RouteTie need codes names ghost.headed first)
      world (Source.Model.leave state last) middle := ⟨relation, counts, tied⟩
  have marks : need.MarksFrom first.sourceNext [value u.cell.1] (Source.Model.leave state last) := by
    rw [← held.relation.sourceNext_eq]
    change Exec _ _ _ input.code _ at execution
    rw [body] at execution
    exact decimal_marksFrom (fun _ _ _ _ h => h) literal large execution
  have free : DelFree u.code := by
    rw [← same.2.2.1, body]
    constructor
    constructor
  have calls : ∀ other ∈ u.calls, ∀ code, other.value = .code code → DelFree code := by
    rw [same.2.2.2]
    intro other member code h
    obtain rfl := List.mem_singleton.mp member
    rw [ready.value] at h
    cases h
    exact same.2.2.1.symm ▸ free
  have stays : ∀ address, address < first.sourceNext →
      (Source.Model.leave state last).Persistent (.heap address) := fun a below =>
    Exec.persistent
      ((((Source.Model.prims_keepsUncounted.withSmallTags _).withTablesIf _).withWarmCells
        _).withPartialApply _ |>.closedCall calls)
      source free JoinEnv.empty_delFree
      (fun _ _ found => held.relation.sourceNext_eq ▸ held.relation.heapAddressBelow found)
      (old a below)
  change GeneratedValueType _ input.declaration.type at resultTyped
  rw [same.2.1] at resultTyped
  exact ⟨init, input.function, target, middle, world, traces, List.mem_of_getElem? listed,
    input.mem_program (List.mem_of_getElem? defined)
      (.internal (Program.isModuleInitializer_of_parameters_eq_nil parameters.1)),
    returns, grown, kept, initial, related,
    resultTyped, marks.markReady (extension.trans grown) (fun _ _ => relation.heapAddressBelow)
      globals, stays⟩

/-- `DecimalStart.of_ready` with the check of the line route on the initializer alone. -/
theorem DecimalStart.checked (input : Closing.Input) (inits : List (Name × Clight.Ident))
    (u : CellUnit) (init : Clight.Ident) (index : Nat)
    (listed : inits[0]? = some (u.cell.1, init))
    (defined : input.evaluation.lowered.definitions[index]? =
      some (init, .function (.internal input.function)))
    (line : input.lineCalleeCheck = true)
    (parameters : input.function.parameters = [] ∧ input.declaration.params.toList = [])
    (same : input.declaration.name = u.cell.1 ∧ input.declaration.type = u.cell.2.1 ∧
      input.code = u.code ∧ u.calls = [input.declaration])
    (check : decimalBody input.code = true)
    (strings : input.lowered.stringTable.entries ⊆
      input.programCertificate.clight.lowered.stringTable.entries) :
    DecimalStart input.program inits u :=
  .of_ready input inits u init index listed defined (input.of_lineCalleeCheck line) parameters same
    check strings

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The first step fills a once cell whose initializer returns a natural number from `2 ^ 64` on
(`decimalBody`). Its C code calls `lean_cstr_to_nat`, which reads the digits of that number from a
string of the initial memory. -/
def DecimalCalls : StartupCalls := fun program runtime inits value order memory last =>
  match order with
  | .fill u rest => decimalBody u.code = true ∧
      (InitializerOrder.fill u rest).Called program runtime inits value memory last
  | _ => False

/-- The runs of initializers in dependency order of which the first returns a decimal constant
(`DecimalCalls`). -/
def DecimalStarts (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  StartupRuns DecimalCalls base program projectionIds items plan names members units order inits
    ownMembers ownPointers own after

/-- A first decimal cell followed by a ready sequence in dependency order. -/
def DecimalReady (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (decls : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) : InitializerOrder → Prop
  | .fill u rest => DecimalStart program inits u ∧
      rest.Ready good program runtime ids decls inits members pointers [u.cell]
  | _ => False

section

variable {after : AfterCells} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {plan : StaticPlan}
    {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (free : plan.closureFree = true)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit} {order : InitializerOrder} (sequence : units = order.units)
    (checked : constantCheck input members order.assignments = true)
    (disjoint : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((order.assignments ++ order.cells).map (·.cell)) = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}

include sound free reads table objectsChecked sequence checked disjoint defined distinctNames apart all

/-- A first decimal cell uses just the decimal contract of its own runtime.
The remaining calls run at the given base, from the memory that cell left. -/
private theorem AfterCells.FromTie.decimalAt {firstRuntime : MpzGhost → Runtime.Interface}
    {calls : MpzGhost → StartupCalls}
    (ready : ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
      DecimalReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry heap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry heap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own)
    (meets : ∀ g, ContractLayer.IncludesOf [Contract.cstrToNatEntry] (firstRuntime g) g)
    (put : ∀ u rest, order = .fill u rest → decimalBody u.code = true →
      ∀ g value m last, InitializerOrder.Started input.program (firstRuntime g) (base g)
        inits value (.fill u rest) m last →
        calls g input.program (base g) inits value (.fill u rest) m last) :
    StartupAt InitializersRun calls base input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members units order inits ownMembers ownPointers own after := by
  cases order with
  | done | assign => exact (ready (.entry .one) plan.state.heap).elim
  | fill u rest =>
    refine runs.startupAt (boot := firstRuntime) (source := InitializersRun) (calls := calls)
      sound free reads table objectsChecked sequence checked disjoint defined distinctNames apart all
      (put u rest rfl (ready (.entry .one) plan.state.heap).1.1) ?_ within
    intro w reserved m value final initialized globals source
    obtain ⟨first, later⟩ := ready w plan.state.heap
    refine InitializerOrder.Begins.launch
      (decls := input.recording.internalized.declarations.toList) all globals source ?_
    exact ⟨first.2 need noCode (RouteStrings input.program) (MpzGhost.withMalloc w plan.state.heap) w
      _ projectionIds members pointers value reserved plan.state m (MpzGhost.withMalloc_framed _ _)
      (MpzGhost.mallocHeaded_route _ _) (meets _) initialized globals, later⟩

/-- Instantiate the decimal call at the program baseline, then publish its
result before any direct assignment or later lazy read. The runtime meets the
contract of `lean_cstr_to_nat`, so it has the call on the digits. -/
theorem AfterCells.FromTie.decimalStarts
    (ready : ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
      DecimalReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry heap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry heap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own)
    (meets : ∀ ghost, ContractLayer.IncludesOf [Contract.cstrToNatEntry] (base ghost) ghost) :
    DecimalStarts base input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members units order inits ownMembers ownPointers own after :=
  runs.decimalAt (firstRuntime := base) (calls := fun _ => DecimalCalls)
    sound free reads table objectsChecked sequence checked disjoint defined distinctNames apart all
    ready within meets fun _ _ _ body _ _ _ _ called => ⟨body, called.uniform⟩

/-- Add the decimal contract for the first call only. The ordinary array runtime
runs every later initializer, even if the original base has no decimal rule.
Both phases use the entry table, and the second starts at the first one's exact memory. -/
theorem AfterCells.FromTie.decimalStartsExtended
    (ready : ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
      DecimalReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry heap).headed entry)) input.program
        (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry heap).headed)
          (MpzGhost.withMalloc entry heap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    StartupAt InitializersRun
      (fun g p rt => InitializerOrder.Started p
        (externalUnion rt (ContractLayer.Call [Contract.cstrToNatEntry] g rt)) rt)
      (fun g => contractArrayRuntimeOver (base g) g) input.program projectionIds
      input.programCertificate.surfaceUnit.items plan names members units order inits
      ownMembers ownPointers own after :=
  runs.decimalAt (base := fun g => contractArrayRuntimeOver (base g) g)
    (firstRuntime := fun g =>
      let rt := contractArrayRuntimeOver (base g) g
      externalUnion rt (ContractLayer.Call [Contract.cstrToNatEntry] g rt))
    sound free reads table objectsChecked sequence checked disjoint defined distinctNames apart all
    ready within (fun _ => ContractLayer.includesOf_union _ _ _) fun _ _ _ _ _ _ _ _ called => called

end

section
variable {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {items : List Surface.ExternalItem} {ids : ProjectionHeaderClight.Identifiers}
  {plan : StaticPlan} {names : List (Name × String)} {members : List Closing.Input}
  {units : List CellUnit} {order : InitializerOrder} {inits : List (Name × Clight.Ident)}
  {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
  {own : List (Name × Expr × Clight.Ident × Clight.Ident)} {after : AfterCells}

/-- Both the execution of the source initializers and the corresponding
concrete ordered calls, starting from the checked global bytes. -/
def DecimalRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  DecimalStarts base program ids items plan names members units order inits ownMembers ownPointers own
    after ∧ plan.Ran items names units

/-- Check the execution in dependency order, with the initial values of the plan. -/
theorem DecimalStarts.replay
    (claim : DecimalStarts base program ids items plan names members units order inits ownMembers
      ownPointers own after)
    (fuel : Nat) (checked : CellReplay.fromPlan plan items names fuel units = true) :
    DecimalRuns base program ids items plan names members units order inits ownMembers
      ownPointers own after :=
  ⟨claim, CellReplay.fromPlan_sound checked⟩

end

end CertiLean.EndToEnd
