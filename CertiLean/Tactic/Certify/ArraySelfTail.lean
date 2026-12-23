/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.ArrayCounted
import CertiLean.Simulation.Concrete.SelfTail.Counted
import CertiLean.Simulation.Concrete.Jump.Shaped
import CertiLean.Runtime.Contract.CountedShaped
import CertiLean.Runtime.Contract.ShapedHeaders
import CertiLean.Simulation.Concrete.Jump.Frontier

/-!
# The array route with count steps and self tail calls

The bodies of a module with calls of the `Array` table and count steps, some of whose members are
self tail callees (a body that jumps back to its own entry, `SelfTailCallee`), run under the tie of
the array route and the counts of every heap object, for every program and every such module.

* `ArrayTieAt.keepsJump`, `StringTie.keepsJump`, `ThunkTie.keepsJump`,
  `GatedRouteTieAt.keepsJump` (at every count), `GatedRouteTie.keepsJump` and
  `GatedArrayCountedTie.keepsJump`: the ties survive a step that keeps the heap
  (`KeepsJump`): the block of each heap object is that of the earlier world, and the later memory
  agrees with the earlier one there.
* `GatedArrayCountedTie.selfTailCallsRefineWith`: the closed calls of such a module refine under
  `WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks)`. The bodies of the self
  tail members are `CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` with the restarts of
  `SelfTailCallee.restartAt_of_callsPre`, the other bodies are
  `CalleeBodyReadyWith.countedFramedLocatedRecursive_at`, and the knot is
  `SelfTailCallee.startRunsAt_of_module`.
* `EndToEnd.countedArraySelfTailModuleCallRunWith`: the claim of the bodies of such a module
  (`CountedArrayModuleCallRefinesAt`) from the runs of the calls of the primitives, and its
  instance `EndToEnd.countedArraySelfTailModuleCallRunAt_linked` (with `lean.h` links): the module
  claim of `EndToEnd.countedArrayModuleCallRunAt_linked` with self tail members.
-/

namespace CertiLean.Tactic.Certify.ArrayCall
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The array tie at the counts `count` survives a step that keeps the heap (`KeepsJump`): the
block of each array object is that of the earlier world, the later memory agrees with the earlier
one there, and the related elements stay related in the later world. -/
theorem ArrayTieAt.keepsJump [ObjectReading]
    (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount) :
    KeepsJump (ArrayTieAt count) := by
  intro ids reserved allocation laterAllocation source later memory laterMemory relation sameHeap
    extension agrees tie address object size capacity elements found payload
  rw [sameHeap] at found
  obtain ⟨values, array, related⟩ := tie address object size capacity elements found payload
  have block : laterAllocation.embedding address = allocation.embedding address :=
    extension.toBlock_eq (relation.heapAddressBelow found)
  refine ⟨values, ?_, fun i he hv => (related i he hv).transport extension⟩
  rw [block]
  exact array.ofAgreesAt (agrees address object found)

/-- The string tie survives a step that keeps the heap (`KeepsJump`): the block of each string
object is that of the earlier world, and the later memory agrees with the earlier one there
(`StringCall.stringRep_holds_ofAgreesAt`). -/
theorem StringTie.keepsJump [ObjectReading] : KeepsJump StringCall.StringTie := by
  intro ids reserved allocation laterAllocation source later memory laterMemory relation sameHeap
    extension agrees tie address object size capacity length bytes found payload
  rw [sameHeap] at found
  obtain ⟨text, encoded, holds⟩ := tie address object size capacity length bytes found payload
  refine ⟨text, encoded, ?_⟩
  rw [extension.toBlock_eq (relation.heapAddressBelow found)]
  exact StringCall.stringRep_holds_ofAgreesAt holds (agrees address object found)

/-- The thunk tie survives a step that keeps the heap (`KeepsJump`): the word at offset 8 of the
block of each forced thunk object loads the same in the later memory, which agrees with the earlier
one at that block, and stays related to the value of the thunk in the later world. -/
theorem ThunkTie.keepsJump : KeepsJump ThunkCall.ThunkTie := by
  intro ids reserved allocation laterAllocation source later memory laterMemory relation sameHeap
    extension agrees tie address object value closure found payload
  rw [sameHeap] at found
  obtain ⟨word, loaded, related⟩ := tie address object value closure found payload
  have block : laterAllocation.embedding address = allocation.embedding address :=
    extension.toBlock_eq (relation.heapAddressBelow found)
  refine ⟨word, ?_, related.transport extension⟩
  rw [block, ← (agrees address object found).load]
  exact loaded

/-- The tie of the array route at the counts `count`, with the string tie under `strings` and the
thunk tie under `thunks`, survives a step that keeps the heap (`KeepsJump`;
`ArrayTieAt.keepsJump`, `StringTie.keepsJump`, `ThunkTie.keepsJump`). -/
theorem GatedRouteTieAt.keepsJump [ObjectReading]
    (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount)
    (strings thunks : Prop) : KeepsJump (GatedRouteTieAt count strings thunks) := by
  intro ids reserved allocation laterAllocation source later memory laterMemory relation sameHeap
    extension agrees tie
  exact ⟨ArrayTieAt.keepsJump count relation sameHeap extension agrees tie.1, fun present =>
    ⟨StringTie.keepsJump relation sameHeap extension agrees (tie.2 present).1, fun forced =>
      ThunkTie.keepsJump relation sameHeap extension agrees ((tie.2 present).2 forced)⟩⟩

/-- The tie of the array route survives a step that keeps the heap: `GatedRouteTieAt.keepsJump`
at the count of each header. -/
theorem GatedRouteTie.keepsJump [ObjectReading] (strings thunks : Prop) :
    KeepsJump (GatedRouteTie strings thunks) :=
  GatedRouteTieAt.keepsJump _ strings thunks

/-- `GatedArrayCountedTie strings thunks` survives a step that keeps the heap (`KeepsJump`):
the tie by `GatedRouteTie.keepsJump`, the live counts of the array objects because the heap is the
same (`ArraysLive.heap`). -/
theorem GatedArrayCountedTie.keepsJump [ObjectReading] (strings thunks : Prop) :
    KeepsJump (GatedArrayCountedTie strings thunks) := by
  show KeepsJump fun allocation state memory =>
    GatedRouteTie strings thunks allocation state memory ∧ ArraysLive state
  exact KeepsJump.and (second := fun _ state _ => ArraysLive state)
    (GatedRouteTie.keepsJump strings thunks) fun _ heap_eq _ _ live => ArraysLive.heap live heap_eq


end CertiLean.Tactic.Certify.ArrayCall

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

open CertiLean.Tactic.Certify.ArrayCall in
/--
**The closed calls of a module with count steps, `Array` calls and self tail members.**

For a checked program assembled from `certified` (`checkedProgramInput`) whose definitions at the
identifiers of the C names of the operations of the table are their callees (`defines`), a runtime
that includes the contracts of `arrayEntries` (`includes`), a module `P` with a list `tails` of
self tail callees whose declarations are in `P` (`tailsMember`) and are the only declarations of
`P` with their names (`unique`), each emitted in the context of `resolved`, whose lowered function
`functions` maps its name to, with a body certified at `counted = true` with its self tail calls
(`CalleeBodyReadyWith … true [] [] true false`, `tailsReady`), each other declaration of `P` with a
generated callee certified at `counted = true` (`CalleeBodyReadyAt … true []`, `callees`), every body
passing `ContractLine.checkCounted excluded checked` (`lines`), and calls of `primitives` with the
`Array` calls none of which is a call of the name of a self tail callee (`primitiveCalls`) and whose
typed calls refine (`primitiveRuns`): every closed call of `P` over
`primitives` with the `Array` calls refines under
`WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks)`, at every premise `thunks`
that holds when the program defines `lean_thunk_get_own` (`thunked`), as a run of the C function of
the called declaration from the arguments of its parameters that are not void (`EntriesRun`). A
body may call any declaration of `P`.

The knot is `SelfTailCallee.startRunsAt_of_module` at the entry premise of the tie and the counts,
which survives a step that keeps the heap (`GatedArrayCountedTie.keepsJump`, `KeepsJump.withCounts`,
`KeepsJump.up`). A self tail body is `CalleeBodyReadyWith.countedFramedLocatedRecursiveOn`, its
restarts are `SelfTailCallee.restartAt_of_callsPre` and its call is
`ClightCallRunAt.of_locatedRecursiveOn_warm`; any other body is
`CalleeBodyReadyWith.countedFramedLocatedRecursive_at` with `ClightCallRunAt.of_locatedRecursive`,
as in `GatedArrayCountedTie.bodiesRefineAt`. The calls of the table are
`GatedCountedTie.arrayCallsRefineAt`.
-/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.GatedArrayCountedTie.selfTailCallsRefineWith
    [ObjectReading]
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {thunks : Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (tails : List (SelfTailCallee program runtime))
    (tailsMember : ∀ g ∈ tails, g.callee.declaration ∈ P)
    (unique : ∀ d ∈ P, ∀ g ∈ tails, d.name = g.callee.declaration.name → d = g.callee.declaration)
    (tailsReady :
      ∀ g ∈ tails, g.callee.baseContext = resolved.context runtimeBoundary ∧
        functions g.callee.declaration.name = some g.callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions g.callee
          true [] [] true false g.callee.code)
    (callees :
      ∀ d ∈ P, (∀ g ∈ tails, d.name ≠ g.callee.declaration.name) →
        ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
          callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
            true [] callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (thunked : ThunksDefined program → thunks)
    (primitiveCalls :
      ∀ g ∈ tails, ∀ arguments state finalState result,
        ¬ primitives.withArrayCalls.call g.callee.declaration.name arguments state finalState result)
    (primitiveRuns :
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
              program runtime projectionIds) P name)
        P functions primitives.withArrayCalls.call) :
    CallsRefineWith
      (fun name =>
        EntriesRun
          (ClightCallRunAt (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
            program runtime projectionIds) P name)
      P functions
      (Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        primitives.withArrayCalls.call Source.Model.enter Source.Model.leave) := by
  have keeps := GatedArrayCountedTie.keeps (StringsDefined program) thunks projectionIds
  have jumps :
      KeepsJumpUp (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks)) :=
    KeepsJump.up (KeepsJump.withCounts (GatedArrayCountedTie.keepsJump _ _) 0)
  have length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length := by
    intro d member function mapped
    by_cases tail : ∃ g ∈ tails, d.name = g.callee.declaration.name
    · obtain ⟨g, gMember, same⟩ := tail
      obtain rfl := unique d member g gMember same
      rw [(tailsReady g gMember).2.1] at mapped
      cases mapped
      exact g.callee.parameters_length
    · obtain ⟨callee, rfl, -, lookup, -⟩ :=
        callees d member fun g gMember same => tail ⟨g, gMember, same⟩
      rw [lookup] at mapped
      cases mapped
      exact callee.parameters_length
  have entriesOf :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        (∀ name arguments state finalState result, R name arguments state finalState result →
          (∀ h ∈ tails, name = h.callee.declaration.name → True →
            (ParametersTyped h.callee.declaration.params.toList arguments →
              ClightCallRunAt (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
                program runtime projectionIds h.callee.lowered.function
                (GeneratedValueType · h.callee.declaration.type)
                (nonvoidEntries h.callee.declaration.params.toList arguments) state finalState
                result) ∧
            ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
              h.StartRunsAtOn P ⟨fun _ _ => none, fun _ => none⟩
                (some ⟨reserved, rootMemory, h.callee.declaration.type⟩) (fun _ => True)
                (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks)) primitives
                projectionIds name arguments state finalState result) ∧
          ((∀ h ∈ tails, name ≠ h.callee.declaration.name) →
            ModuleArgumentsTyped P name arguments →
              ModuleCallRunWith
                (fun name =>
                  EntriesRun
                    (ClightCallRunAt
                      (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
                      program runtime projectionIds) P name)
                P functions name arguments state finalState result)) →
        CallsRefineWith
          (fun name =>
            EntriesRun
              (ClightCallRunAt (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
                program runtime projectionIds) P name)
          P functions R := by
    intro R closedR runs name arguments state finalState result typed function mapped
    by_cases tail : ∃ h ∈ tails, h.callee.declaration.name = name
    · obtain ⟨h, hMember, rfl⟩ := tail
      rcases Source.closedCall_cases (closedR _ _ _ _ _ typed.2) with
        primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
      · exact (primitiveCalls h hMember _ _ _ _ primitive).elim
      · refine ⟨fun _ => rfl, .inl ⟨h.callee.declaration, tailsMember h hMember, rfl, ?_⟩⟩
        rw [(tailsReady h hMember).2.1] at mapped
        cases mapped
        exact (((runs _ _ _ _ _ typed.2).1 h hMember rfl trivial).1
            (typed.1 _ (tailsMember h hMember) rfl)).mono
          fun resultTyped _ => ⟨h.callee.declaration, tailsMember h hMember, rfl, resultTyped⟩
    · exact (runs _ _ _ _ _ typed.2).2 (fun h hMember same => tail ⟨h, hMember, same.symm⟩)
        typed.1 function mapped
  have knot :=
    SelfTailCallee.startRunsAt_of_module P tails unique (primitives := primitives)
      (base := primitives.withArrayCalls.call) (signature := ⟨fun _ _ => none, fun _ => none⟩)
      primitiveCalls
      (other := fun name arguments state finalState result =>
        ModuleArgumentsTyped P name arguments →
          ModuleCallRunWith
            (fun name =>
              EntriesRun
                (ClightCallRunAt
                  (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
                  program runtime projectionIds) P name)
            P functions name arguments state finalState result)
      (fun name arguments state finalState result primitive typed =>
        primitiveRuns name arguments state finalState result ⟨typed, primitive⟩)
      jumps (rooted := fun _ _ _ => True) (frameType := fun g => g.callee.declaration.type)
      (pre := fun _ _ _ => True) (invariant := fun _ _ => True)
      (Q := fun g arguments state finalState result =>
        ParametersTyped g.callee.declaration.params.toList arguments →
          ClightCallRunAt (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
            program runtime projectionIds g.callee.lowered.function
            (GeneratedValueType · g.callee.declaration.type)
            (nonvoidEntries g.callee.declaration.params.toList arguments) state finalState result)
      (restricted := fun R => R)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ execution => execution)
      (fun _ _ _ _ _ _ _ _ _ => trivial)
      (relation := fun R continuation targetLocals rootAllocation =>
        ResultRelationAt (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
          program runtime { primitives with call := R } projectionIds continuation targetLocals
          rootAllocation)
      (fun related => ResultRelationAt.returned_iff.mp related) ?body ?others
  case body =>
    intro R closedR runs g gMember
    have entries := entriesOf R closedR runs
    have entriesTrue :
        CallsRefineWith
          (fun name function resultTyped arguments state finalState result =>
            True →
              EntriesRun
                (ClightCallRunAt
                  (fun allocation state memory =>
                    WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks) allocation
                      state memory ∧ True)
                  program runtime projectionIds) P name function resultTyped arguments state
                finalState result)
          P functions R :=
      fun name arguments state finalState result typed function mapped =>
        have ⟨reads, ran⟩ := entries name arguments state finalState result typed function mapped
        ⟨reads, fun _ => ran.imp fun _ run =>
          run.of_good (fun _ _ _ holds => holds.1) fun _ _ _ holds => ⟨holds, trivial⟩⟩
    have arrays :
        TableCallsRefineAt Source.Model.ArrayOp.table
          (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks)) program runtime
          projectionIds P primitives g.callee.directContext g.callee.lowered.function R := by
      rw [GatedArrayCountedTie.withCounts_eq]
      exact GatedCountedTie.arrayCallsRefineAt includes defines closedR (fun _ => trivial) thunked
    have located :
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
          (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
          (bodyState : CertiLean.Runtime.State),
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              g.callee.lowered.function targetLocals →
            LocatedRecursiveWith (some ⟨reserved, rootMemory, g.callee.declaration.type⟩)
              (some fun _ => True) program runtime { primitives with call := R }
              projectionIds g.callee.directContext g.callee.lowered continuation continuation
              targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved rootMemory g.callee.declaration.type
                (ResultRelationAt
                  (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks)) program
                  runtime { primitives with call := R } projectionIds continuation.callContinuation
                  targetLocals rootAllocation))
              g.callee.code [] none
              [WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks)] := by
      intro reserved rootMemory continuation targetLocals rootAllocation result bodyState _
      exact CalleeBodyReadyWith.countedFramedLocatedRecursiveOn (primitives := primitives)
        checkedProgramInput (tailsReady g gMember).1 closedR keeps
        (GatedArrayCountedTie.keepsIncrementZero _ _) (GatedArrayCountedTie.keepsReplaceStore _ _)
        (GatedArrayCountedTie.keepsPreserveTarget _ _) (invariant := some fun _ => True)
        (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
        (pre := fun _ _ _ => True) (within := fun _ _ _ => True)
        (CallsRefineOn.ofEntries length entriesTrue) arrays (tailsReady g gMember).2.2
        (lines _ (tailsMember g gMember) _ g.callee.value)
        (fun name _ _ _ _ typed function mapped =>
          have ⟨reads, ran⟩ := entriesTrue name _ _ _ _ typed function mapped
          ⟨reads, fun held => ran held.1⟩)
        (fun _ _ => letPreserves_true) (fun _ _ _ _ _ _ _ _ _ => trivial)
        (fun dropping => nomatch dropping)
        g.callee.returnTypesReady
        (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
        (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
        (fun _ cell => nomatch cell) (by intros; trivial) (by intros; trivial)
        (by intros; trivial)
        (fun _ _ argumentArray resultId =>
          g.restartAt_of_callsPre jumps
            (premises := [WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks)])
            (primitives := primitives) (calls := R) (pre := fun _ _ _ => True)
            (frameType := g.callee.declaration.type) (returnType := g.callee.declaration.type)
            (fun _ _ _ held => held _ List.mem_cons_self)
            (fun name arguments state finalState result call callPre shaped below same =>
              (((runs name arguments state finalState result call).1 g gMember same callPre).2
                reserved rootMemory).unrooted shaped below same)
            (fun _ _ _ _ _ _ _ _ _ _ => Simulation.Concrete.Heap.ParametersShaped.unclaimed _ _ _ fun _ _ => rfl)
            (fun extension related holds valueRelated =>
              ResultRelationAt.returned_iff.mpr
                ⟨_, _, rfl, _, extension, related, holds, valueRelated⟩)
            argumentArray resultId (fun _ _ _ _ _ _ => trivial))
    refine ⟨fun reserved rootMemory _ _ _ _ _ _ => located reserved rootMemory _ _ _ _ _,
      fun arguments state entryState result bodyState _ bound execution typedArguments => ?_⟩
    have boundHeap := (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
    intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid related casted
    exact ClightCallRunAt.of_locatedRecursiveOn_warm g.callee
      (primitives := { primitives with call := R })
      (good := WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
      (pre := WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
      (premise := WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
      (warm := fun _ _ _ => True) (invariant := some fun _ => True)
      (fun reserved _ rootMemory _ _ entryLocals allocated rootAllocation _ =>
        located reserved rootMemory .stop entryLocals rootAllocation _ _ allocated)
      ((Source.bindParams_withCall R _ _ _).trans bound)
      (SourceStateTyped.of_bindParams g.callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ entryRelation both extension preserved =>
        ⟨both.1.of_bindParams entryRelation bound extension preserved,
          keeps.heap (keeps.preserve both.2 entryRelation extension preserved) boundHeap⟩)
      execution (fun _ _ both => ⟨both.1, keeps.heap both.2 rfl⟩) reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation holds
      reservedValid trivial related casted
  case others =>
    intro R closedR runs d member notTail code value arguments state entryState result bodyState
      bound execution typedArguments function mapped
    have entries := entriesOf R closedR runs
    have refined :=
      CallsRefineWith.ofEntries
        (run := ClightCallRunAt (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks))
          program runtime projectionIds)
        (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAt.allArguments length filtered ran)
        length entries
    have arrays : ∀ directContext caller,
        TableCallsRefineAt Source.Model.ArrayOp.table
          (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) thunks)) program runtime
          projectionIds P primitives directContext caller R := by
      intro directContext caller
      rw [GatedArrayCountedTie.withCounts_eq]
      exact GatedCountedTie.arrayCallsRefineAt includes defines closedR (fun _ => trivial) thunked
    obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := callees d member notTail
    cases Option.some.inj (functionLookup.symm.trans mapped)
    cases value.symm.trans callee.value
    have boundHeap : entryState.heap = state.heap :=
      (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
    refine ⟨fun _ => rfl, .inl ⟨callee.declaration, member, rfl, ?_⟩⟩
    exact (ClightCallRunAt.of_locatedRecursive callee (primitives := { primitives with call := R })
      (fun _ _ _ _ _ _ _ _ =>
        CalleeBodyReadyWith.countedFramedLocatedRecursive_at (primitives := primitives)
          checkedProgramInput baseContext_eq closedR keeps
          (GatedArrayCountedTie.keepsIncrementZero _ _) (GatedArrayCountedTie.keepsReplaceStore _ _)
          (GatedArrayCountedTie.keepsPreserveTarget _ _) refined
          entries (arrays _ _) bodyReady (lines _ member _ callee.value) callee.returnTypesReady
          (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell))
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
        bound)
      (SourceStateTyped.of_bindParams callee.parameterTypes (typedArguments _ member rfl)
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ _ _ relation both extension preserved =>
        ⟨both.1.of_bindParams relation bound extension preserved,
          keeps.heap (keeps.preserve both.2 relation extension preserved) boundHeap⟩)
      execution fun _ _ both => both).mono
      fun resultTyped _ => ⟨callee.declaration, member, rfl, resultTyped⟩
  exact entriesOf _ (fun _ _ _ _ _ called => called) knot

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall (GatedArrayCountedTie GatedCountedTie StringsDefined
  ThunksDefined arrayEntries)

/--
**The claim of the certified bodies of a module with count steps, `Array` calls and self tail
members, from the runs of the calls of the primitives.**

For every program and every module `P` with distinct names (`namesNodup`): for a checked program
assembled from `certified` (`checkedProgramInput`) whose definitions at the identifiers of the C
names of the operations of the table are their callees (`defines`), a runtime that includes the
contracts of `arrayEntries` at a ghost `ghost` (`includes`), a list `tails` of self tail callees
whose declarations are in `P` (`tailsMember`), with bodies certified at `counted = true` with
their self tail calls over the top-half primitives with the partial applications at the arities of
`P` (`tailsReady`), a generated callee certified at `counted = true` for every other declaration of
`P` (`callees`), every body passing `ContractLine.checkCounted excluded checked` (`lines`), and
calls of these primitives with the `Array` calls none of which is a call of the name of a self tail
callee (`primitiveCalls`) and whose typed calls refine (`primitiveRuns`): every declaration of `P`
whose name `functions` maps to `function` refines its body at the source model with the `Array`
calls under the calls of `P`, the tie and the counts (`CountedArrayModuleCallRefinesAt`). The calls
are `GatedArrayCountedTie.selfTailCallsRefineWith` (`GatedArrayCountedTie.withCounts_eq`).
-/
theorem countedArraySelfTailModuleCallRunWith [ObjectReading]
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (namesNodup : (P.map (·.name)).Nodup)
    (tails : List (SelfTailCallee program runtime))
    (tailsMember : ∀ g ∈ tails, g.callee.declaration ∈ P)
    (tailsReady :
      ∀ g ∈ tails, g.callee.baseContext = resolved.context runtimeBoundary ∧
        functions g.callee.declaration.name = some g.callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions g.callee true []
          [] true false g.callee.code)
    (callees :
      ∀ d ∈ P, (∀ g ∈ tails, d.name ≠ g.callee.declaration.name) →
        ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
          callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          CalleeBodyReadyAt certified program runtime projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true []
            callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (primitiveCalls :
      ∀ g ∈ tails, ∀ arguments state finalState result,
        ¬ (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withArrayCalls.call
          g.callee.declaration.name arguments state finalState result)
    (primitiveRuns :
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt
              (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) (ThunksDefined program)))
              program runtime projectionIds) P name)
        P functions (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withArrayCalls.call)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedArrayModuleCallRefinesAt program runtime projectionIds P function declaration code := by
  have same : ∀ d ∈ P, ∀ d' ∈ P, d.name = d'.name → d = d' :=
    fun _ inP _ inP' named => Source.eq_of_mem_of_name_eq namesNodup inP inP' named
  have calls :=
    GatedArrayCountedTie.selfTailCallsRefineWith (primitives :=
        Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
      checkedProgramInput tails tailsMember
      (fun d inP g tail named => same d inP _ (tailsMember g tail) named) tailsReady callees lines
      includes defines id primitiveCalls primitiveRuns
  unfold CountedArrayModuleCallRefinesAt
  rw [← GatedArrayCountedTie.withCounts_eq]
  intro arguments state entryState result bodyState typed bound execution
  have closed :=
    Source.closedCall_body (rt := CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
      (prim := (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withArrayCalls.call)
      (enter := Source.Model.enter) (leave := Source.Model.leave) member value
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
        (Source.Model.prims.withArrayCalls.closeCalls P).call _ _ _).symm.trans bound)
      (Source.exec_mono
        (rt := CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
        (c := Source.closedCall (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withArrayCalls.call
          Source.Model.enter Source.Model.leave)
        (fun _ _ _ _ _ called R' primitive body =>
          called R' primitive fun d found code value _ _ _ _ _ bodyBound =>
            body d found code value _ _ _ _ _
              ((Source.bindParams_withCall
                (rt := CertiLean.Runtime.model
                  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
                Source.Model.prims.withArrayCalls.call _ _ _).symm.trans bodyBound))
        execution)
  obtain ⟨-, run⟩ :=
    calls declaration.name arguments state _ result
      ⟨fun d inP named => by rw [same d inP declaration member named]; exact typed, closed⟩
      function mapped
  rcases run with ⟨d, inP, named, ran⟩ | ⟨outside, -⟩
  · obtain rfl := same d inP declaration member named
    exact ran.mono fun resultTyped => by
      obtain ⟨d', inP', named', typed'⟩ := resultTyped ⟨d, inP, rfl⟩
      rw [same d' inP' d inP named'] at typed'
      exact typed'
  · exact (outside declaration member rfl).elim

/--
**The claim of the certified bodies of a module with count steps, `Array` calls, self tail members
and `lean.h` links.**

`countedArraySelfTailModuleCallRunWith` over the function map `functions` linked with a list
`links` of `lean.h` rows and conversions (`Header.ExternLink`, `linked`), for a program whose
runtime header has the literal certificate `header`, with the premises of
`countedArrayModuleCallRunAt_linked` (`undeclared`, `notExtern`, `notArray`, `notLinked`): every
declaration of `P` whose name the linked map takes to `function` refines its body at the source
model with the `Array` calls under the calls of `P`, the tie and the counts
(`CountedArrayModuleCallRefinesAt`). A call of a modeled extern is of no name of `P`
(`undeclared`), so of no self tail callee, and a call of the table is of a name that the linked map
does not map. A call of a linked extern keeps every existing block, so it keeps the counts and the
tie (`TieKeeps.preserveCounts` of `GatedArrayCountedTie.keeps`, `Header.callsRefineAt_externLinks`).
-/
theorem countedArraySelfTailModuleCallRunAt_linked [ObjectReading]
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {links : List (Name × Clight.Function)}
    (checkedProgramInput : program.input = certified.program)
    (header : Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
      runtimeHeader)
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (namesNodup : (P.map (·.name)).Nodup)
    (tails : List (SelfTailCallee program runtime))
    (tailsMember : ∀ g ∈ tails, g.callee.declaration ∈ P)
    (tailsReady :
      ∀ g ∈ tails, g.callee.baseContext = resolved.context runtimeBoundary ∧
        (functions g.callee.declaration.name).or (links.lookup g.callee.declaration.name) =
          some g.callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
          (fun name => (functions name).or (links.lookup name)) g.callee true [] [] true false
          g.callee.code)
    (callees :
      ∀ d ∈ P, (∀ g ∈ tails, d.name ≠ g.callee.declaration.name) →
        ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
          callee.baseContext = resolved.context runtimeBoundary ∧
          (functions d.name).or (links.lookup d.name) = some callee.lowered.function ∧
          CalleeBodyReadyAt certified program runtime projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            (fun name => (functions name).or (links.lookup name)) callee true [] callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    (notLinked : ∀ op : Source.Model.ArrayOp, links.lookup op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : (functions declaration.name).or (links.lookup declaration.name) = some function) :
    CountedArrayModuleCallRefinesAt program runtime projectionIds P function declaration code := by
  have unmappedArray :
      ∀ op : Source.Model.ArrayOp, (functions op.name).or (links.lookup op.name) = none :=
    fun op => by
      rw [notArray op, notLinked op]
      rfl
  have primitiveRuns :
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt
              (WithCounts 0 (GatedArrayCountedTie (StringsDefined program) (ThunksDefined program)))
              program runtime projectionIds) P name)
        P (fun name => (functions name).or (links.lookup name)) Source.Model.prims.call :=
    CallsRefineWith.entries (primsCall_outside undeclared)
      (CallsRefineAt.or
        (fun name _ _ _ _ call _ called => by
          rw [notExtern name (Source.Model.Prim.mem_primNames call.2)] at called
          cases called)
        (Header.callsRefineAt_externLinks certified program checkedProgramInput header runtime
          projectionIds linked undeclared
          fun _ _ _ _ _ _ relation holds extension preservation =>
            (GatedArrayCountedTie.keeps _ _ projectionIds).preserveCounts holds relation
              extension preservation))
  exact countedArraySelfTailModuleCallRunWith checkedProgramInput namesNodup tails tailsMember
    tailsReady callees lines includes defines
    (fun g gMember _ _ _ _ call => by
      rcases call with primitive | ⟨op, named, -⟩
      · exact undeclared _ (tailsMember g gMember) (Source.Model.Prim.mem_primNames primitive)
      · change op.name = _ at named
        have none_eq := unmappedArray op
        rw [named, (tailsReady g gMember).2.1] at none_eq
        cases none_eq)
    (fun name arguments state finalState result typed function mapped => by
      rcases typed.2 with primitive | ⟨op, named, -⟩
      · exact primitiveRuns name arguments state finalState result ⟨typed.1, primitive⟩ function
          mapped
      · change op.name = _ at named
        rw [← named, unmappedArray op] at mapped
        cases mapped)
    member value mapped

end CertiLean.EndToEnd
