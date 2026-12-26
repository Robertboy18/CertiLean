/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Route.Module

/-! # Running the counted suffix check

A checked body with an empty ordinary call map uses only the two table
certificates. The result is a call run between the two memory predicates.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}

/-- A body with no ordinary call targets needs just the table contracts. Neither ordinary
calls nor reads of closed terms have a witness in the empty module. -/
theorem CountedRun.tablesOnly {gives : Source.Model.ForeignAnswers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {codes : Name → Value} {scalars : Bool}
    {primitives : CertiLean.Runtime.Primitives}
    {callee : JoinedCallee program runtime}
    {excluded : List Name}
    (input : program.input = certified.program)
    (base : callee.baseContext = resolved.context runtimeBoundary)
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    (tables : TablesRefineAt gives (WithCounts 0 good) program runtime projectionIds [] primitives
      callee.directContext callee.lowered.function (primitives.withTables gives).call excluded)
    (reserved : Block → Prop) (rootMemory : Memory.State)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) :
    CountedRun gives certified program runtime projectionIds [] primitives (fun _ => none) callee
      (primitives.withTables gives).call good (fun _ _ _ => True)
      (RootFrame.WarmWithin (fun _ _ _ => True) reserved rootMemory callee.declaration.type
        targetLocals rootAllocation)
      [] [] [] reserved rootMemory callee.declaration.type targetLocals rootAllocation
      (fun _ => .erased) (fun _ => .erased) excluded where
  programInput := input
  baseContext_eq := base
  closed := fun _ _ _ _ _ called => Source.closedCall_prim called
  keeps := keeps.tieSteps
  keepsIncrement := keeps.increment
  keepsPreserve := keeps.preserveTarget
  refined := fun _ _ _ _ _ _ _ lookup => nomatch lookup
  arrays := tables.arrays
  nats := tables.nats
  exacts := tables.exacts
  runtimeCalls := tables.runtimeCalls
  rows := fun _ _ _ _ _ _ lookup => nomatch lookup
  entries := fun _ _ _ _ _ _ _ lookup => nomatch lookup
  placed := fun _ found => nomatch found
  reads := fun _ found => nomatch found
  valueTyped := fun _ found => nomatch found
  filled := nofun
  onceReads := fun _ found => nomatch found
  withinExisting := fun _ _ _ _ _ _ extension existing within =>
    RootFrame.WarmWithin.existing extension existing within
  withinAssign := fun _ _ _ _ _ _ _ _ _ _ _ _ _ lookup assignment within =>
    RootFrame.WarmWithin.assign lookup assignment within
  withinEntry := fun _ _ _ premises extension preserved =>
    ⟨premises, trivial, extension, preserved⟩

/-- A checked body with only table calls, under the release tie at entry and the
potentially weaker tie of the suffix at return. Every full application uses the
contracts checked for that suffix, independently of which branch contains the call. -/
theorem RouteBodyReady.suffixCall {gives : Source.Model.ForeignAnswers}
    {ties : Bool → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {codes : Name → Value} {joins tags scalars closures : Bool}
    {primitives : CertiLean.Runtime.Primitives}
    {callee : JoinedCallee program runtime} {before excluded : List Name}
    (input : program.input = certified.program)
    (base : callee.baseContext = resolved.context runtimeBoundary)
    (forget : ∀ ⦃a s m⦄, ties false a s m → ties true a s m)
    (keeps : ∀ late, KeepsRouteStep scalars projectionIds codes (ties late))
    (released : ∀ ⦃a s m⦄, ties false a s m → ReleasedTie a s m)
    (bigHeaders : ∀ ⦃a s m⦄, ties false a s m → MpzHeaders a s m)
    (others : ∀ late, tags = true → ∀ ⦃a s m⦄, ties late a s m →
      OtherHeaders a.embedding s.heap m)
    (scalarHeap : ∀ late, scalars = true → ∀ ⦃a s m⦄, ties late a s m →
      ScalarHeapReady a s m)
    (tables : ∀ late, TablesRefineAt gives (WithCounts 0 (ties late)) program runtime projectionIds
      [] primitives callee.directContext callee.lowered.function (primitives.withTables gives).call
      (if late then excluded else before))
    (closureNodes : closures = true → ∀ reserved rootMemory
        (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)) rootAllocation,
      ClosureNodes program runtime projectionIds callee.directContext codes
        primitives.applyClosure 0 (ties false)
        (RootFrame.WarmWithin (fun _ _ _ => True) reserved rootMemory callee.declaration.type
          targetLocals rootAllocation))
    (jumps : joins = true → callee.declaration ∈ resolved.internalized.declarations.toList ∧
      callee.declaration.params.size ≤ (resolved.context runtimeBoundary).closureMaxArgs)
    (inPlace : CertiLean.Runtime.declsInPlace [callee.declaration] = true)
    (protects : CertiLean.Runtime.Primitives.KeepsInPlace (primitives.withTables gives))
    (ready : RouteBodyReady certified program runtime projectionIds [] primitives (fun _ => none)
      callee [] [] false joins true tags scalars closures excluded [] .empty callee.code)
    (safe : RouteSuffix.check false false callee.code = true)
    {arguments state entryState result bodyState}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model (primitives.withTables gives))
      callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model (primitives.withTables gives)) JoinEnv.empty entryState
      callee.code (.returned result bodyState)) :
    ClightCallRunBetween (WithCounts 0 (ties false)) (WithCounts 0 (ties true))
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory values caller locals temps k temp relation held valid
  refine ClightCallRunBetween.entries_of_joinedRecursive_warm callee
    (primitives := primitives.withTables gives) (pre := WithCounts 0 (ties false))
    (post := WithCounts 0 (ties true)) (premise := WithCounts 0 (ties true))
    (premises := [WithCounts 0 (ties false)]) (warm := fun _ _ _ => True)
    (invariant := some fun s => CertiLean.Runtime.InPlaceAt .empty s callee.code)
    ?_ bound (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter _ _) bound) ?_ ?_ execution
    (fun _ _ both => ⟨both.1, (keeps true).heap both.2 rfl⟩)
    reserved allocation memory values caller locals temps k temp relation held valid trivial
  · intro res _ mem _ _ _ entryLocals allocated rootAllocation _ tail _
    refine RouteBodyReady.recursivePhased (split := true) (late := false) (under := false)
      (fieldReads := false) (tails := false) (joins := joins) (drops := true)
      (before := before) (ties := ties)
      (primitives := primitives) (R := (primitives.withTables gives).call)
      (staticValue := fun _ => .erased) (cellValue := fun _ => .erased) nofun forget
      (fun late => CountedRun.tablesOnly input base (keeps late) (tables late)
        res mem entryLocals rootAllocation)
      keeps protects (fun _ _ _ _ h => released h) (fun _ _ _ _ h => bigHeaders h)
      (fun late on _ _ _ h => others late on h) scalarHeap
      (fun on => closureNodes on res mem entryLocals rootAllocation)
      (fun _ => allocated) ?_ (fun _ h => False.elim (Bool.false_ne_true h)) ready nofun (fun _ => rfl)
      (fun _ => safe) callee.returnTypesReady rfl JoinBodies.empty (fun _ _ found => found)
    intro on
    obtain ⟨recorded, small⟩ := jumps on
    exact callee.jumpStructuralPresent certified.clight.source.envelope.functionSection
      (callee.sectionMember recorded base) (fun boxed => Nat.not_lt.mpr small boxed.1) .stop
  · intro _ _ _ related _
    have heap := CertiLean.Runtime.State.heap_next_of_bindParams bound
    exact CertiLean.Runtime.InPlaceAtWith.entry (fieldReads := false) inPlace
      List.mem_cons_self callee.value (CertiLean.Runtime.State.keepsConstructors_law.ofHeap
        heap.1 heap.2 related.sourceWellFormed.heapBelowNext).1
  · intro _ _ _ _ _ related both extension preserved p listed
    rcases List.mem_singleton.mp listed with rfl
    exact ⟨both.1.of_bindParams related bound extension preserved,
      (keeps false).heap ((keeps false).tieSteps.preserve both.2 related extension preserved)
        (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩

end CertiLean.CompCert.V318.Concrete.Runtime
