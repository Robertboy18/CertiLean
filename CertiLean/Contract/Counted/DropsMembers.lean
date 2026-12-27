/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Big.Results
public import CertiLean.Contract.Counted.Shaped
public import CertiLean.Simulation.Concrete.Jump.Shaped

/-!
# The counted claim of a module of bodies with self tail calls and checked drops

`SelfTailCallee.countedMembersCallRefinesAt`: in a module of several declarations whose bodies are
certified on the contract route with count steps and checked drops, and which may call themselves
in tail position and call each other, every body refines in the model of the closed calls of the
module under `WithCounts 0 good`, as a run of its C function from the arguments of the parameters
that are not void (`nonvoidEntries`). The function map of each member maps the name of a member
only to the C function of that member, so a call of a member that is not a self tail call is a C
call of that function. Every closed call of a member
runs from `_start` and is a C call of the member's function by one knot over the closed calls of
the module, `SelfTailCallee.startRunsAt_of_members`: a self tail call restarts at `_start` by
`SelfTailCallee.restartAt_of_callsPre` and any other call of a member is the C call of the
induction.
It holds for every program and every module of such members; a member without self tail calls is
the case of a body that never restarts.

`SelfTailCallee.countedMembersCallRefinesAtCalls` is the same claim in the model of the closed
calls of the module over a table `calls` within the primitives with the `Nat` table, whose `Nat`
calls refine at every call relation of closed calls (`NatCallsRefineAt`).
`SelfTailCallee.countedMembersArrayCallRefinesAtCalls` is the same over a table `calls` within the
primitives with the `Array` and the `Nat` tables, whose `Array` calls refine at every such call
relation too (`TableCallsRefineAt`).

`SelfTailCallee.countedDropsMembersCallRefinesAt` is its instance at arguments that are big numbers
at the locals that the body drops or passes to a call of the module (`countedBigArguments`), on the
states below the heap frontier with big numbers at those locals, and
`SelfTailCallee.countedDropsMembersCallRefinesAtCalls` the same over a table `calls`, and
`SelfTailCallee.countedDropsMembersArrayCallRefinesAtCalls` the same with the `Array` table, from
any precondition of the drops (`DropsPre`).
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
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : CertiLean.Runtime.Primitives}

/--
**The counted claim of a module of self tail bodies over a table of calls with the `Array` table.**
At the premises of `SelfTailCallee.countedMembersCallRefinesAt` with the closed calls of the module
over a table `calls` in place of the calls of the primitives, when every call of `calls` is a call
of the primitives with the partial applications at the arities of the module, a call of the `Array`
table or a call of the `Nat` table (`within`, `Primitives.withArrayCalls`,
`Primitives.withNatCalls`), `calls` calls no member's name (`primitiveCalls`), the calls of the
`Array` table (`TableCallsRefineAt`) and of the `Nat` table (`NatCallsRefineAt`) refine (`tables`)
under `WithCounts 0 good` at every call relation `R` of closed calls over `calls`, and a call of
`calls` of a name that the map of a member maps and that no member has is a call of the primitives
with the `Array` table (`rows`): every terminating run of the body of a member `g` in the model of
the closed calls of the module over `calls`, from typed arguments at a precondition `pre` of its
name, is a `ClightCallRunAt` of its generated function under `WithCounts 0 good` from the entries of
the arguments at the parameters that are not void (`nonvoidEntries`).

The knot is `SelfTailCallee.startRunsAt_of_members` at the property `Q g` of the calls of `g`: from
typed arguments, a `ClightCallRunAt` of the function of `g` from the non-void entries. Under `R`,
the body of `g` is `CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops` at `invariant g`: a
call of a member `h` is the C call of `Q h` from the induction (its `EntriesRun` from the non-void
entries, and from all the arguments by `CallsRefineOn.ofEntries`, since the function of `h` has one
parameter per non-void parameter, `JoinedCallee.parameters_length`), a call of a name outside the
module is `refined`, a call of the `Array` table or of the `Nat` table is `tables`, the exact
quotients and the reads of a byte array are not called (`TableCallsRefineAt.of_closedCall`: `calls`
is within the primitives with both tables, whose names are no names of an exact quotient or of a
read), every dropped local is `CountedDropFrees` at the invariant of its member (`decs`; big numbers
are by `CountedDropFrees.of_mpz`), and a self tail call
restarts by `restartAt_of_callsPre` from the runs at `_start` of the induction. `Q g` under `R` is
`ClightCallRunAt.of_locatedRecursiveOn_warm` at the same body, and a top call in the model of the
closed calls over `calls` is a closed call over `calls` in the model of the primitives
(`Source.exec_mono`, `Source.closedCall_body`). It holds for every program, every module of such
members, every table `calls` within the primitives with both tables, every precondition and every
family of invariants.
-/
theorem SelfTailCallee.countedMembersArrayCallRefinesAtCalls
    (fs : List (SelfTailCallee program runtime))
    (unique : ∀ d ∈ fs.map (·.callee.declaration), ∀ g ∈ fs,
      d.name = g.callee.declaration.name → d = g.callee.declaration)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : ∀ g ∈ fs, g.callee.baseContext = resolved.context runtimeBoundary)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (jumps : KeepsJumpUp good)
    {functions : SelfTailCallee program runtime → Name → Option Clight.Function}
    {drops : SelfTailCallee program runtime → Bool}
    (bodyReady :
      ∀ g ∈ fs,
        CalleeBodyReadyWith certified program runtime projectionIds
          (fs.map (·.callee.declaration))
          (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
          (functions g) g.callee true [] [] true (drops g) g.callee.code)
    {checked : SelfTailCallee program runtime → List (Decl .impure)}
    {excluded : SelfTailCallee program runtime → List Name}
    (line :
      ∀ g ∈ fs,
        ContractLine.checkCountedWith (drops g) (excluded g) (checked g) g.callee.code = true)
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        (primitives.withPartialApply
            (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).withArrayCalls.withNatCalls.call
          name arguments state finalState result)
    (primitiveCalls :
      ∀ g ∈ fs, ∀ arguments state finalState result,
        ¬ calls g.callee.declaration.name arguments state finalState result)
    {invariant : SelfTailCallee program runtime → CertiLean.Runtime.State → Prop}
    {bigs closures scalars containers : Bool}
    (decs :
      ∀ g ∈ fs, ∀ objectId ∈ countedDecIds g.callee.code,
        CountedDropFrees projectionIds good (some (invariant g)) objectId bigs
          (closures := closures) (scalars := scalars) (containers := containers))
    (incKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool}, invariant g source →
          CertiLean.Runtime.Increment value count check false source later → invariant g later)
    (scalarKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr}, invariant g source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            invariant g later)
    (usizeKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat}, invariant g source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            invariant g later)
    (lets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code,
            LetPreserves (invariant g)
              { primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))) with
                call := R }
              declaration)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            CallsRefineOn pre (WithCounts 0 good) program runtime projectionIds
              (fs.map (·.callee.declaration)) (functions g)
              (fun name arguments state finalState result =>
                R name arguments state finalState result ∧
                  ∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name))
    (tables :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
              projectionIds (fs.map (·.callee.declaration))
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
              g.callee.directContext g.callee.lowered.function R ∧
            NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds
              (fs.map (·.callee.declaration))
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
              g.callee.directContext g.callee.lowered.function R)
    (rows :
      ∀ g ∈ fs, ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions g name = some function →
          (∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name) →
            calls name arguments state finalState result →
              (primitives.withPartialApply
                  (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).withArrayCalls.call
                name arguments state finalState result)
    (callsPre :
      ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃calls : CertiLean.Runtime.Primitives⦄ ⦃source : CertiLean.Runtime.State⦄
            ⦃values : List CertiLean.Runtime.Value⦄, invariant g source →
              EvalArgs (CertiLean.Runtime.model calls) source arguments.toList values →
                pre name values source)
    (entered :
      ∀ g ∈ fs, ∀ ⦃calls : CertiLean.Runtime.Primitives⦄
        ⦃arguments : List CertiLean.Runtime.Value⦄ ⦃state entryState : CertiLean.Runtime.State⦄,
        state.HeapBelowNext → pre g.callee.declaration.name arguments state →
          bindParams (CertiLean.Runtime.model calls) g.callee.declaration.params.toList
              arguments (Source.Model.enter state) = some entryState →
            invariant g entryState)
    (mapped :
      ∀ g ∈ fs, ∀ h ∈ fs, ∀ function, functions g h.callee.declaration.name = some function →
        function = h.callee.lowered.function)
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    ∀ g ∈ fs, ∀ (arguments : List CertiLean.Runtime.Value)
      (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
      (bodyState : CertiLean.Runtime.State),
      ParametersTyped g.callee.declaration.params.toList arguments →
      pre g.callee.declaration.name arguments state →
      bindParams
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls (fs.map (·.callee.declaration))
              { primitives with call := calls }))
          g.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls (fs.map (·.callee.declaration))
              { primitives with call := calls }))
          .empty entryState g.callee.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds g.callee.lowered.function
        (GeneratedValueType · g.callee.declaration.type)
        (nonvoidEntries g.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  have knot :=
    startRunsAt_of_members fs unique
      (base := calls)
      (signature := ⟨fun _ _ => none, fun _ => none⟩) primitiveCalls
      (KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0)) jumps)
      (frameType := fun g => g.callee.declaration.type)
      (pre := pre) (invariant := invariant)
      (Q := fun g arguments state finalState result =>
        ParametersTyped g.callee.declaration.params.toList arguments →
          ClightCallRunAt (WithCounts 0 good) program runtime projectionIds
            g.callee.lowered.function (GeneratedValueType · g.callee.declaration.type)
            (nonvoidEntries g.callee.declaration.params.toList arguments) state finalState result)
      (restricted := fun R => R)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ execution => execution)
      (fun g member _ _ _ _ below callPre bound => entered g member below callPre bound)
      (relation := fun R continuation targetLocals rootAllocation =>
        ResultRelationAt (WithCounts 0 good) program runtime
          { primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))) with
            call := R }
          projectionIds continuation targetLocals rootAllocation)
      (fun related => ResultRelationAt.returned_iff.mp related) ?body
  case body =>
    intro R closedR runs g member
    have length :
        ∀ d ∈ fs.map (·.callee.declaration), ∀ function, functions g d.name = some function →
          (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
            function.parameters.length := by
      intro d dMember function mappedFunction
      obtain ⟨h, hMember, rfl⟩ := List.mem_map.1 dMember
      rw [mapped g member h hMember function mappedFunction]
      exact h.callee.parameters_length
    have entries :
        CallsRefineWith
          (fun name function resultTyped arguments state finalState result =>
            pre name arguments state →
              EntriesRun
                (ClightCallRunAt
                  (fun allocation state memory =>
                    WithCounts 0 good allocation state memory ∧ True)
                  program runtime projectionIds)
                (fs.map (·.callee.declaration)) name function resultTyped arguments state
                finalState result)
          (fs.map (·.callee.declaration)) (functions g) R := by
      intro name arguments state finalState result typed function mappedFunction
      by_cases inside : ∃ h ∈ fs, h.callee.declaration.name = name
      · obtain ⟨h, hMember, rfl⟩ := inside
        rcases Source.closedCall_cases (closedR _ _ _ _ _ typed.2) with
          primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
        · exact (primitiveCalls h hMember _ _ _ _ primitive).elim
        · refine ⟨fun _ => rfl, fun held =>
            .inl ⟨h.callee.declaration, List.mem_map_of_mem hMember, rfl, ?_⟩⟩
          rw [mapped g member h hMember function mappedFunction]
          exact
            (((runs _ _ _ _ _ typed.2 h hMember rfl held).1
                (typed.1 _ (List.mem_map_of_mem hMember) rfl)).mono
              fun resultTyped _ =>
                ⟨h.callee.declaration, List.mem_map_of_mem hMember, rfl, resultTyped⟩).of_good
              (fun _ _ _ holds => holds.1) fun _ _ _ holds => ⟨holds, trivial⟩
      · have outside : ∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name := by
          intro d dMember named
          obtain ⟨h, hMember, rfl⟩ := List.mem_map.1 dMember
          exact inside ⟨h, hMember, named⟩
        have ⟨reads, ran⟩ :=
          refined R closedR g member name arguments state finalState result
            ⟨typed.1, typed.2, outside⟩ function mappedFunction
        exact ⟨reads, fun held => .inr ⟨outside,
          (ran held).of_good (fun _ _ _ holds => holds.1) fun _ _ _ holds => ⟨holds, trivial⟩⟩⟩
    have located :
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
          (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
          (bodyState : CertiLean.Runtime.State),
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              g.callee.lowered.function targetLocals →
            LocatedRecursiveWith (some ⟨reserved, rootMemory, g.callee.declaration.type⟩)
              (some (invariant g)) program runtime
              { primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))
                with call := R }
              projectionIds g.callee.directContext g.callee.lowered continuation continuation
              targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved rootMemory g.callee.declaration.type
                (ResultRelationAt (WithCounts 0 good) program runtime
                  { primitives.withPartialApply
                      (GlobalInfo.ofDecls (fs.map (·.callee.declaration))) with call := R }
                  projectionIds continuation.callContinuation targetLocals rootAllocation))
              g.callee.code [] none [WithCounts 0 good] := by
      intro reserved rootMemory continuation targetLocals rootAllocation result bodyState _
      exact CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops checkedProgramInput
        (baseContext_eq g member) (invariant := some (invariant g))
        (fun _ _ _ _ _ called =>
          Source.closedCall_of_le
            (fun _ _ _ _ _ call => Or.inl (Or.inl (within _ _ _ _ _ call)))
            (closedR _ _ _ _ _ called))
        keeps.keeps keeps.increment keeps.replaceStore keeps.preserveTarget (incKeeps g member)
        (scalarKeeps g member) (usizeKeeps g member) (within := fun _ _ _ => True)
        (CallsRefineOn.ofEntries length entries)
        (tables R closedR g member).1
        (tables R closedR g member).2
        (TableCallsRefineAt.of_closedCall (T := Source.Model.ExactOp.table) (calls := calls)
          (fun op _ _ _ _ call =>
            Source.Model.CallTable.call_of_withTable (T := Source.Model.ArrayOp.table)
              (fun op' same => op.name_ne_arrayOp op' same.symm)
              (Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
                (fun op' same => op.name_ne_natCallOp op' same.symm) (within _ _ _ _ _ call)))
          closedR)
        (TableCallsRefineAt.of_closedCall (T := Source.Model.ByteArrayOp.table) (calls := calls)
          (fun op _ _ _ _ call =>
            Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl
              (Or.inl (within _ _ _ _ _ call)))
          closedR)
        (fun _ _ _ _ _ _ found outside called =>
          rows g member found outside
            (Source.prim_of_closedCall_outside outside (closedR _ _ _ _ _ called)))
        (bodyReady g member) (line g member)
        (fun name _ _ _ _ typed function mappedFunction =>
          have ⟨reads, ran⟩ := entries name _ _ _ _ typed function mappedFunction
          ⟨reads, fun held => ran held.1⟩)
        (lets R closedR g member)
        (fun declaration declarationMember name arguments value_eq _ _ holds evaluated =>
          callsPre g member declaration declarationMember name arguments value_eq holds evaluated)
        (fun _ => decs g member)
        g.callee.returnTypesReady
        (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
        (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
        (fun _ cell => nomatch cell) (by intros; trivial) (by intros; trivial)
        (by intros; trivial)
        (fun _ _ argumentArray resultId jump =>
          g.restartAt_of_callsPre (KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0)) jumps)
            (premises := [WithCounts 0 good] ++ invariantPremises (some (invariant g)))
            (primitives := primitives.withPartialApply
              (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
            (calls := R) (frameType := g.callee.declaration.type)
            (returnType := g.callee.declaration.type)
            (fun _ _ _ held => held _ List.mem_cons_self)
            (fun name arguments state finalState result call callPre shaped below same =>
              (runs name arguments state finalState result call g member same callPre).2
                reserved rootMemory shaped below same)
            (fun _ _ _ _ _ _ _ _ _ _ => ParametersShaped.unclaimed _ _ _ fun _ _ => rfl)
            (fun extension related holds valueRelated =>
              ResultRelationAt.returned_iff.mpr
                ⟨_, _, rfl, _, extension, related, holds, valueRelated⟩)
            argumentArray resultId
            (fun _ _ _ _ held evaluated => by
              have holds := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
              exact jump holds evaluated))
        scalarHeaders
    refine ⟨located, fun arguments state entryState result bodyState callPre bound execution
      typedArguments => ?_⟩
    have boundHeap := (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
    intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid related casted
    exact ClightCallRunAt.of_locatedRecursiveOn_warm g.callee
      (primitives :=
        { primitives.withPartialApply (GlobalInfo.ofDecls
            (fs.map fun h : SelfTailCallee program runtime => h.callee.declaration)) with
          call := R })
      (good := WithCounts 0 good) (pre := WithCounts 0 good) (premise := WithCounts 0 good)
      (warm := fun _ _ _ => True) (invariant := some (invariant g))
      (fun reserved _ rootMemory _ _ entryLocals allocated rootAllocation _ =>
        located reserved rootMemory .stop entryLocals rootAllocation _ _ allocated)
      ((Source.bindParams_withCall R _ _ _).trans bound)
      (SourceStateTyped.of_bindParams g.callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (fun _ _ _ entryRelation _ =>
        entered g member entryRelation.sourceWellFormed.heapBelowNext callPre bound)
      (fun _ _ _ _ _ entryRelation both extension preserved =>
        ⟨both.1.of_bindParams entryRelation bound extension preserved,
          keeps.keeps.heap (keeps.keeps.preserve both.2 entryRelation extension preserved)
            boundHeap⟩)
      execution (fun _ _ both => ⟨both.1, keeps.keeps.heap both.2 rfl⟩) reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation holds
      reservedValid trivial related casted
  have closedAt :
      ∀ name arguments state finalState result,
        (CertiLean.Runtime.Primitives.closeCalls
            (fs.map fun h : SelfTailCallee program runtime => h.callee.declaration)
            { primitives with call := calls }).call name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls
              (fs.map fun h : SelfTailCallee program runtime => h.callee.declaration))))
            (fs.map fun h : SelfTailCallee program runtime => h.callee.declaration) calls
            Source.Model.enter Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      called R' prim fun d found code value _ _ _ _ _ bound =>
        body d found code value _ _ _ _ _
          ((Source.bindParams_withCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls
              (fs.map fun h : SelfTailCallee program runtime => h.callee.declaration))))
            calls _ _ _).symm.trans bound)
  intro g member arguments state entryState result bodyState typedArguments held bound execution
  exact (knot _ _ _ _ _ (Source.closedCall_body (List.mem_map_of_mem member) g.callee.value
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls
        (fs.map fun h : SelfTailCallee program runtime => h.callee.declaration))))
      (CertiLean.Runtime.Primitives.closeCalls
        (fs.map fun h : SelfTailCallee program runtime => h.callee.declaration)
        { primitives with call := calls }).call
      _ _ _).symm.trans bound)
    (Source.exec_mono closedAt execution)) g member rfl held).1 typedArguments

/--
**The counted claim of a module of self tail bodies over a table of calls.** At the premises of
`SelfTailCallee.countedMembersCallRefinesAt` with the closed calls of the module over a table
`calls` in place of the calls of the primitives, when every call of `calls` is a call of the
primitives with the partial applications at the arities of the module or a call of the `Nat` table
(`within`, `Primitives.withNatCalls`), `calls` calls no member's name (`primitiveCalls`), the calls
of the `Nat` table refine under `WithCounts 0 good` at every call relation `R` of closed calls over
`calls` (`nats`, `NatCallsRefineAt`), and a call of `calls` of a name that the map of a member maps
and that no member has is a call of the primitives with the `Array` table (`rows`): every
terminating run of the body of a member `g` in the model of the closed calls of the module over
`calls`, from typed arguments at a precondition `pre` of its name, is a `ClightCallRunAt` of its
generated function under `WithCounts 0 good` from the entries of the arguments at the parameters
that are not void (`nonvoidEntries`).

It is `SelfTailCallee.countedMembersArrayCallRefinesAtCalls`, at which `calls` has no call of the
`Array` table (`TableCallsRefineAt.of_closedCall`: the names of the `Nat` table are no names of the
`Array` table). It holds for every program, every module of such members, every table `calls`
within the primitives with the `Nat` table, every precondition and every family of invariants.
-/
theorem SelfTailCallee.countedMembersCallRefinesAtCalls (fs : List (SelfTailCallee program runtime))
    (unique : ∀ d ∈ fs.map (·.callee.declaration), ∀ g ∈ fs,
      d.name = g.callee.declaration.name → d = g.callee.declaration)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : ∀ g ∈ fs, g.callee.baseContext = resolved.context runtimeBoundary)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (jumps : KeepsJump good)
    {functions : SelfTailCallee program runtime → Name → Option Clight.Function}
    {drops : SelfTailCallee program runtime → Bool}
    (bodyReady :
      ∀ g ∈ fs,
        CalleeBodyReadyWith certified program runtime projectionIds
          (fs.map (·.callee.declaration))
          (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
          (functions g) g.callee true [] [] true (drops g) g.callee.code)
    {checked : SelfTailCallee program runtime → List (Decl .impure)}
    {excluded : SelfTailCallee program runtime → List Name}
    (line :
      ∀ g ∈ fs,
        ContractLine.checkCountedWith (drops g) (excluded g) (checked g) g.callee.code = true)
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        (primitives.withPartialApply
            (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).withNatCalls.call
          name arguments state finalState result)
    (primitiveCalls :
      ∀ g ∈ fs, ∀ arguments state finalState result,
        ¬ calls g.callee.declaration.name arguments state finalState result)
    {invariant : SelfTailCallee program runtime → CertiLean.Runtime.State → Prop}
    (dropsBig :
      ∀ g ∈ fs, ∀ {source : CertiLean.Runtime.State}, invariant g source →
        source.DropsBig (countedDecIds g.callee.code))
    (incKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool}, invariant g source →
          CertiLean.Runtime.Increment value count check false source later → invariant g later)
    (scalarKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr}, invariant g source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            invariant g later)
    (usizeKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat}, invariant g source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            invariant g later)
    (decKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool}, invariant g source →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            invariant g later)
    (lets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code,
            LetPreserves (invariant g)
              { primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))) with
                call := R }
              declaration)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            CallsRefineOn pre (WithCounts 0 good) program runtime projectionIds
              (fs.map (·.callee.declaration)) (functions g)
              (fun name arguments state finalState result =>
                R name arguments state finalState result ∧
                  ∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name))
    (nats :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds
              (fs.map (·.callee.declaration))
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
              g.callee.directContext g.callee.lowered.function R)
    (rows :
      ∀ g ∈ fs, ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions g name = some function →
          (∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name) →
            calls name arguments state finalState result →
              (primitives.withPartialApply
                  (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).withArrayCalls.call
                name arguments state finalState result)
    (callsPre :
      ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃calls : CertiLean.Runtime.Primitives⦄ ⦃source : CertiLean.Runtime.State⦄
            ⦃values : List CertiLean.Runtime.Value⦄, invariant g source →
              EvalArgs (CertiLean.Runtime.model calls) source arguments.toList values →
                pre name values source)
    (entered :
      ∀ g ∈ fs, ∀ ⦃calls : CertiLean.Runtime.Primitives⦄
        ⦃arguments : List CertiLean.Runtime.Value⦄ ⦃state entryState : CertiLean.Runtime.State⦄,
        state.HeapBelowNext → pre g.callee.declaration.name arguments state →
          bindParams (CertiLean.Runtime.model calls) g.callee.declaration.params.toList
              arguments (Source.Model.enter state) = some entryState →
            invariant g entryState)
    (mapped :
      ∀ g ∈ fs, ∀ h ∈ fs, ∀ function, functions g h.callee.declaration.name = some function →
        function = h.callee.lowered.function) :
    ∀ g ∈ fs, ∀ (arguments : List CertiLean.Runtime.Value)
      (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
      (bodyState : CertiLean.Runtime.State),
      ParametersTyped g.callee.declaration.params.toList arguments →
      pre g.callee.declaration.name arguments state →
      bindParams
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls (fs.map (·.callee.declaration))
              { primitives with call := calls }))
          g.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls (fs.map (·.callee.declaration))
              { primitives with call := calls }))
          .empty entryState g.callee.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds g.callee.lowered.function
        (GeneratedValueType · g.callee.declaration.type)
        (nonvoidEntries g.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
  countedMembersArrayCallRefinesAtCalls fs unique checkedProgramInput baseContext_eq keeps
    (KeepsJump.up jumps) bodyReady line
    (fun _ _ _ _ _ call =>
      Or.elim (within _ _ _ _ _ call) (fun prim => Or.inl (Or.inl prim)) Or.inr)
    primitiveCalls
    (fun g member _ declarationMember =>
      CountedDropFrees.of_mpz ⟨⟨ghost, ties⟩, keeps.decrement, keeps.release,
        fun holds read lookup => (dropsBig g member holds declarationMember read).2 lookup,
        fun holds _ decrement => decKeeps g member holds decrement⟩)
    incKeeps scalarKeeps usizeKeeps lets refined
    (fun R closedR g member =>
      ⟨TableCallsRefineAt.of_closedCall (T := Source.Model.ArrayOp.table) (calls := calls)
        (fun op _ _ _ _ call =>
          Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
            (fun op' same => op'.name_ne_arrayOp op same) (within _ _ _ _ _ call))
        closedR, nats R closedR g member⟩)
    rows callsPre entered mapped

/--
**The counted claim of a module of bodies with self tail calls and checked drops.** For a list
`fs` of generated functions whose declarations form the module `fs.map (·.callee.declaration)`
with distinct names (`unique`), each body certified at `counted = true`, with self tail calls and
at its own `drops g` (`bodyReady`), at its own function map `functions g`, for the module over
`primitives` with the partial applications at its arities, passing
`ContractLine.checkCountedWith (drops g)` (`line`), over primitives that call no member's name
(`primitiveCalls`): every terminating run of the body of a member `g` in the model of the closed
calls of the module, from typed arguments at a precondition `pre` of its name, is a
`ClightCallRunAt` of its generated function under `WithCounts 0 good` from the entries of the
arguments at the parameters that are not void (`nonvoidEntries`), for every tie `good` with the
laws of the drops (`keeps`, `DropsKeeps`) that gives the tie of the headed ghost of a ghost `ghost`
(`ties`) and survives the assignments of a self tail call (`jumps`, `KeepsJump`), and every family
`invariant` of invariants of the source states, one per member, with the premises on the
invariant at each member (`dropsBig`, `incKeeps`,
`scalarKeeps`, `usizeKeeps`, `decKeeps`, `lets`, `callsPre`, `entered`), when the calls of names
that no member has refine under every call relation `R` of closed calls under `WithCounts 0 good`
from the calls of `pre` (`refined`, `CallsRefineOn`), and the map of each member maps the name of
a member only to that member's C function (`mapped`).

It is `SelfTailCallee.countedMembersCallRefinesAtCalls` at the calls of the primitives with the
partial applications at the arities of the module, at which the `Nat` table has no call
(`TableCallsRefineAt.of_closedCall`). It holds for every program, every module of such members,
every precondition and every family of invariants.
-/
theorem SelfTailCallee.countedMembersCallRefinesAt (fs : List (SelfTailCallee program runtime))
    (unique : ∀ d ∈ fs.map (·.callee.declaration), ∀ g ∈ fs,
      d.name = g.callee.declaration.name → d = g.callee.declaration)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : ∀ g ∈ fs, g.callee.baseContext = resolved.context runtimeBoundary)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (jumps : KeepsJump good)
    {functions : SelfTailCallee program runtime → Name → Option Clight.Function}
    {drops : SelfTailCallee program runtime → Bool}
    (bodyReady :
      ∀ g ∈ fs,
        CalleeBodyReadyWith certified program runtime projectionIds
          (fs.map (·.callee.declaration))
          (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
          (functions g) g.callee true [] [] true (drops g) g.callee.code)
    {checked : SelfTailCallee program runtime → List (Decl .impure)}
    {excluded : SelfTailCallee program runtime → List Name}
    (line :
      ∀ g ∈ fs,
        ContractLine.checkCountedWith (drops g) (excluded g) (checked g) g.callee.code = true)
    (primitiveCalls :
      ∀ g ∈ fs, ∀ arguments state finalState result,
        ¬ (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).call
          g.callee.declaration.name arguments state finalState result)
    {invariant : SelfTailCallee program runtime → CertiLean.Runtime.State → Prop}
    (dropsBig :
      ∀ g ∈ fs, ∀ {source : CertiLean.Runtime.State}, invariant g source →
        source.DropsBig (countedDecIds g.callee.code))
    (incKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool}, invariant g source →
          CertiLean.Runtime.Increment value count check false source later → invariant g later)
    (scalarKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr}, invariant g source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            invariant g later)
    (usizeKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat}, invariant g source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            invariant g later)
    (decKeeps :
      ∀ g ∈ fs, ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool}, invariant g source →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            invariant g later)
    (lets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code,
            LetPreserves (invariant g)
              { primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))) with
                call := R }
              declaration)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            CallsRefineOn pre (WithCounts 0 good) program runtime projectionIds
              (fs.map (·.callee.declaration)) (functions g)
              (fun name arguments state finalState result =>
                R name arguments state finalState result ∧
                  ∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name))
    (callsPre :
      ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃calls : CertiLean.Runtime.Primitives⦄ ⦃source : CertiLean.Runtime.State⦄
            ⦃values : List CertiLean.Runtime.Value⦄, invariant g source →
              EvalArgs (CertiLean.Runtime.model calls) source arguments.toList values →
                pre name values source)
    (entered :
      ∀ g ∈ fs, ∀ ⦃calls : CertiLean.Runtime.Primitives⦄
        ⦃arguments : List CertiLean.Runtime.Value⦄ ⦃state entryState : CertiLean.Runtime.State⦄,
        state.HeapBelowNext → pre g.callee.declaration.name arguments state →
          bindParams (CertiLean.Runtime.model calls) g.callee.declaration.params.toList
              arguments (Source.Model.enter state) = some entryState →
            invariant g entryState)
    (mapped :
      ∀ g ∈ fs, ∀ h ∈ fs, ∀ function, functions g h.callee.declaration.name = some function →
        function = h.callee.lowered.function) :
    ∀ g ∈ fs, ∀ (arguments : List CertiLean.Runtime.Value)
      (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
      (bodyState : CertiLean.Runtime.State),
      ParametersTyped g.callee.declaration.params.toList arguments →
      pre g.callee.declaration.name arguments state →
      bindParams
          (CertiLean.Runtime.model (primitives.closeCalls (fs.map (·.callee.declaration))))
          g.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls (fs.map (·.callee.declaration))))
          .empty entryState g.callee.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds g.callee.lowered.function
        (GeneratedValueType · g.callee.declaration.type)
        (nonvoidEntries g.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
  countedMembersCallRefinesAtCalls fs unique checkedProgramInput baseContext_eq keeps ties jumps
    bodyReady line (fun _ _ _ _ _ prim => Or.inl prim) primitiveCalls dropsBig incKeeps scalarKeeps
    usizeKeeps decKeeps lets refined
    (fun _ closedR _ _ =>
      TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table) (fun _ _ _ _ _ => id)
        closedR)
    (fun _ _ _ _ _ _ _ _ _ _ called => Or.inl called) callsPre entered mapped

/--
**The counted claim of a module of self tail bodies with checked drops over a table of calls with
the `Array` table, from a precondition of the drops.** At the premises of
`SelfTailCallee.countedDropsMembersCallRefinesAt` with the closed calls of the module over a table
`calls` within the primitives with the `Array` and the `Nat` tables (`within`) that keeps the big
numbers (`callsKeep`) and calls no member's name (`primitiveCalls`), and the premises `tables` and
`rows` of `SelfTailCallee.countedMembersArrayCallRefinesAtCalls`: every terminating run of the body
of a member `g` in the model of the closed calls of the module over `calls`, from typed arguments
of a precondition `pre` of the drops at the locals `ids` (`dropsPre`, `DropsPre`), is a `ClightCallRunAt` of its generated function under `WithCounts 0 good`
from the entries of the arguments at the parameters that are not void (`nonvoidEntries`).

It is `SelfTailCallee.countedMembersArrayCallRefinesAtCalls` at the precondition
`pre` and, at each member `g`, the invariant `State.HeapBelowNext ∧
State.DropsBig (countedDecIds g.callee.code ++ ids g.callee.code)`, which the count steps keep
(`State.KeepsBigBelow.dropsBig`), the `let`s keep (`State.DropsBig.letPreserves_bigLet` over
`Primitives.KeepsBig.closedCall` at `calls`), which gives the precondition of the calls
(`DropsPre.calls`) and which holds at the entry
(`State.DropsBig.of_enter_bindParams`). It holds for every program, every module of such members and
every table `calls` within the primitives with both tables that keeps the big numbers.
-/
theorem SelfTailCallee.countedDropsMembersArrayCallRefinesAtCalls
    (fs : List (SelfTailCallee program runtime))
    (unique : ∀ d ∈ fs.map (·.callee.declaration), ∀ g ∈ fs,
      d.name = g.callee.declaration.name → d = g.callee.declaration)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : ∀ g ∈ fs, g.callee.baseContext = resolved.context runtimeBoundary)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (jumps : KeepsJump good)
    {functions : SelfTailCallee program runtime → Name → Option Clight.Function}
    {drops : SelfTailCallee program runtime → Bool}
    (bodyReady :
      ∀ g ∈ fs,
        CalleeBodyReadyWith certified program runtime projectionIds
          (fs.map (·.callee.declaration))
          (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
          (functions g) g.callee true [] [] true (drops g) g.callee.code)
    {checked : SelfTailCallee program runtime → List (Decl .impure)}
    {excluded : SelfTailCallee program runtime → List Name}
    (line :
      ∀ g ∈ fs,
        ContractLine.checkCountedWith (drops g) (excluded g) (checked g) g.callee.code = true)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (dropsPre : DropsPre (fs.map (·.callee.declaration)) ids pre)
    (primitivesKeep : primitives.KeepsBig)
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        (primitives.withPartialApply
            (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).withArrayCalls.withNatCalls.call
          name arguments state finalState result)
    (primitiveCalls :
      ∀ g ∈ fs, ∀ arguments state finalState result,
        ¬ calls g.callee.declaration.name arguments state finalState result)
    (callsKeep :
      ∀ {name arguments} {state state' : CertiLean.Runtime.State} {result},
        calls name arguments state state' result → state.KeepsBigBelow state')
    (bigLets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code,
            CertiLean.Runtime.BigLet
              { primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))) with
                call := R }
              (countedDecIds g.callee.code ++ ids g.callee.code)
              declaration)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            CallsRefineOn pre (WithCounts 0 good)
              program runtime projectionIds (fs.map (·.callee.declaration)) (functions g)
              (fun name arguments state finalState result =>
                R name arguments state finalState result ∧
                  ∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name))
    (tables :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
              projectionIds (fs.map (·.callee.declaration))
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
              g.callee.directContext g.callee.lowered.function R ∧
            NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds
              (fs.map (·.callee.declaration))
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
              g.callee.directContext g.callee.lowered.function R)
    (rows :
      ∀ g ∈ fs, ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions g name = some function →
          (∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name) →
            calls name arguments state finalState result →
              (primitives.withPartialApply
                  (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).withArrayCalls.call
                name arguments state finalState result)
    (mapped :
      ∀ g ∈ fs, ∀ h ∈ fs, ∀ function, functions g h.callee.declaration.name = some function →
        function = h.callee.lowered.function) :
    ∀ g ∈ fs, ∀ (arguments : List CertiLean.Runtime.Value)
      (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
      (bodyState : CertiLean.Runtime.State),
      ParametersTyped g.callee.declaration.params.toList arguments →
      pre g.callee.declaration.name arguments state →
      bindParams
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls (fs.map (·.callee.declaration))
              { primitives with call := calls }))
          g.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls (fs.map (·.callee.declaration))
              { primitives with call := calls }))
          .empty entryState g.callee.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds g.callee.lowered.function
        (GeneratedValueType · g.callee.declaration.type)
        (nonvoidEntries g.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  have free :
      ∀ d ∈ fs.map (·.callee.declaration), ∀ body, d.value = .code body →
        CertiLean.DelFree body := by
    intro d member body value
    obtain ⟨g, gMember, rfl⟩ := List.mem_map.1 member
    have same := value.symm.trans g.callee.value
    injection same with same
    subst same
    exact ContractLine.checkCountedWith_delFree (line g gMember)
  have keepsBase :=
    primitivesKeep.withPartialApply
      (GlobalInfo.ofDecls (fs.map fun g : SelfTailCallee program runtime => g.callee.declaration))
  exact countedMembersArrayCallRefinesAtCalls fs unique checkedProgramInput baseContext_eq keeps
    (KeepsJump.up jumps) bodyReady line within primitiveCalls
    (invariant := fun g source => source.HeapBelowNext ∧
      source.DropsBig (countedDecIds g.callee.code ++ ids g.callee.code))
    (fun _ _ _ declarationMember =>
      CountedDropFrees.of_mpz ⟨⟨ghost, ties⟩, keeps.decrement, keeps.release,
        fun holds read lookup =>
          (holds.2 (List.mem_append_left _ declarationMember) read).2 lookup,
        fun holds _ decrement => decrement.keepsBigBelow.dropsBig holds⟩)
    (fun _ _ => fun holds step => step.keepsBigBelow.dropsBig holds)
    (fun _ _ => fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun _ _ => fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun R closedR g member declaration declarationMember =>
      CertiLean.Runtime.State.DropsBig.letPreserves_bigLet
        (keepsBase.closedCall callsKeep free closedR)
        (bigLets R closedR g member declaration declarationMember))
    refined tables rows
    (fun g gMember _ member _ _ value_eq _ _ _ holds evaluated =>
      dropsPre.calls _ (List.mem_map_of_mem gMember) _ g.callee.value _ member _ _ value_eq holds.2
        evaluated)
    (fun g member _ _ _ _ below held bound =>
      CertiLean.Runtime.State.DropsBig.of_enter_bindParams bound below
        (dropsPre.big _ (List.mem_map_of_mem member) _ g.callee.value held))
    mapped

/--
**The counted claim of a module of self tail bodies with checked drops over a table of calls, from
big arguments.** At the premises of `SelfTailCallee.countedDropsMembersCallRefinesAt` with the
closed calls of the module over a table `calls` within the primitives with the `Nat` table
(`within`) that keeps the big numbers (`callsKeep`) and calls no member's name (`primitiveCalls`),
and the premises `nats` and `rows` of `SelfTailCallee.countedMembersCallRefinesAtCalls`: every
terminating run of the body of a member `g` in the model of the closed calls of the module over
`calls`, from typed arguments that are big numbers at the locals that the body drops or passes to
a call of the module (`countedBigArguments`), is a `ClightCallRunAt` of its generated function
under `WithCounts 0 good` from the entries of the arguments at the parameters that are not void
(`nonvoidEntries`).

It is `SelfTailCallee.countedDropsMembersArrayCallRefinesAtCalls`, at which `calls` has no call of
the `Array` table (`TableCallsRefineAt.of_closedCall`: the names of the `Nat` table are no names of
the `Array` table). It holds for every program, every module of such members and every table
`calls` within the primitives with the `Nat` table that keeps the big numbers.
-/
theorem SelfTailCallee.countedDropsMembersCallRefinesAtCalls
    (fs : List (SelfTailCallee program runtime))
    (unique : ∀ d ∈ fs.map (·.callee.declaration), ∀ g ∈ fs,
      d.name = g.callee.declaration.name → d = g.callee.declaration)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : ∀ g ∈ fs, g.callee.baseContext = resolved.context runtimeBoundary)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (jumps : KeepsJump good)
    {functions : SelfTailCallee program runtime → Name → Option Clight.Function}
    {drops : SelfTailCallee program runtime → Bool}
    (bodyReady :
      ∀ g ∈ fs,
        CalleeBodyReadyWith certified program runtime projectionIds
          (fs.map (·.callee.declaration))
          (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
          (functions g) g.callee true [] [] true (drops g) g.callee.code)
    {checked : SelfTailCallee program runtime → List (Decl .impure)}
    {excluded : SelfTailCallee program runtime → List Name}
    (line :
      ∀ g ∈ fs,
        ContractLine.checkCountedWith (drops g) (excluded g) (checked g) g.callee.code = true)
    (primitivesKeep : primitives.KeepsBig)
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        (primitives.withPartialApply
            (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).withNatCalls.call
          name arguments state finalState result)
    (primitiveCalls :
      ∀ g ∈ fs, ∀ arguments state finalState result,
        ¬ calls g.callee.declaration.name arguments state finalState result)
    (callsKeep :
      ∀ {name arguments} {state state' : CertiLean.Runtime.State} {result},
        calls name arguments state state' result → state.KeepsBigBelow state')
    (bigLets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code,
            CertiLean.Runtime.BigLet
              { primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))) with
                call := R }
              (countedDecIds g.callee.code ++
                countedCallIds (fs.map (·.callee.declaration)) g.callee.code)
              declaration)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            CallsRefineOn (countedBigArguments (fs.map (·.callee.declaration))) (WithCounts 0 good)
              program runtime projectionIds (fs.map (·.callee.declaration)) (functions g)
              (fun name arguments state finalState result =>
                R name arguments state finalState result ∧
                  ∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name))
    (nats :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds
              (fs.map (·.callee.declaration))
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
              g.callee.directContext g.callee.lowered.function R)
    (rows :
      ∀ g ∈ fs, ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions g name = some function →
          (∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name) →
            calls name arguments state finalState result →
              (primitives.withPartialApply
                  (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).withArrayCalls.call
                name arguments state finalState result)
    (mapped :
      ∀ g ∈ fs, ∀ h ∈ fs, ∀ function, functions g h.callee.declaration.name = some function →
        function = h.callee.lowered.function) :
    ∀ g ∈ fs, ∀ (arguments : List CertiLean.Runtime.Value)
      (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
      (bodyState : CertiLean.Runtime.State),
      ParametersTyped g.callee.declaration.params.toList arguments →
      countedBigArguments (fs.map (·.callee.declaration)) g.callee.declaration.name arguments
        state →
      bindParams
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls (fs.map (·.callee.declaration))
              { primitives with call := calls }))
          g.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls (fs.map (·.callee.declaration))
              { primitives with call := calls }))
          .empty entryState g.callee.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds g.callee.lowered.function
        (GeneratedValueType · g.callee.declaration.type)
        (nonvoidEntries g.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
  countedDropsMembersArrayCallRefinesAtCalls fs unique checkedProgramInput baseContext_eq keeps ties
    jumps bodyReady line (countedBigArguments_dropsPre _) primitivesKeep
    (fun _ _ _ _ _ call =>
      Or.elim (within _ _ _ _ _ call) (fun prim => Or.inl (Or.inl prim)) Or.inr)
    primitiveCalls callsKeep bigLets refined
    (fun R closedR g member =>
      ⟨TableCallsRefineAt.of_closedCall (T := Source.Model.ArrayOp.table) (calls := calls)
        (fun op _ _ _ _ call =>
          Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
            (fun op' same => op'.name_ne_arrayOp op same) (within _ _ _ _ _ call))
        closedR, nats R closedR g member⟩)
    rows mapped

/--
**The counted claim of a module of self tail bodies with checked drops, from big arguments.** At
the premises of `SelfTailCallee.countedMembersCallRefinesAt` other than the invariants and the
precondition, over primitives that keep the big numbers (`primitivesKeep`): every terminating run
of the body of a member `g` in the model of the closed calls of the module, from typed arguments
that are big numbers at the locals that the body drops or passes to a call of the module
(`countedBigArguments`), is a `ClightCallRunAt` of its generated function under
`WithCounts 0 good` from the entries of the arguments at the parameters that are not void
(`nonvoidEntries`), when under every call relation `R` of closed calls the `let`s of each body
evaluate to big numbers at those locals (`bigLets`, `BigLet`), the calls of the names that no
member has refine under `WithCounts 0 good` from the calls of `countedBigArguments` (`refined`,
`CallsRefineOn`) and the map of each member maps the name of a member only to that member's C
function (`mapped`).

It is `SelfTailCallee.countedDropsMembersCallRefinesAtCalls` at the calls of the primitives with
the partial applications at the arities of the module, which keep the big numbers
(`Primitives.KeepsBig.withPartialApply`). It holds for every program and every module of such
members.
-/
theorem SelfTailCallee.countedDropsMembersCallRefinesAt
    (fs : List (SelfTailCallee program runtime))
    (unique : ∀ d ∈ fs.map (·.callee.declaration), ∀ g ∈ fs,
      d.name = g.callee.declaration.name → d = g.callee.declaration)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : ∀ g ∈ fs, g.callee.baseContext = resolved.context runtimeBoundary)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (jumps : KeepsJump good)
    {functions : SelfTailCallee program runtime → Name → Option Clight.Function}
    {drops : SelfTailCallee program runtime → Bool}
    (bodyReady :
      ∀ g ∈ fs,
        CalleeBodyReadyWith certified program runtime projectionIds
          (fs.map (·.callee.declaration))
          (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))
          (functions g) g.callee true [] [] true (drops g) g.callee.code)
    {checked : SelfTailCallee program runtime → List (Decl .impure)}
    {excluded : SelfTailCallee program runtime → List Name}
    (line :
      ∀ g ∈ fs,
        ContractLine.checkCountedWith (drops g) (excluded g) (checked g) g.callee.code = true)
    (primitivesKeep : primitives.KeepsBig)
    (primitiveCalls :
      ∀ g ∈ fs, ∀ arguments state finalState result,
        ¬ (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).call
          g.callee.declaration.name arguments state finalState result)
    (bigLets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code,
            CertiLean.Runtime.BigLet
              { primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))) with
                call := R }
              (countedDecIds g.callee.code ++
                countedCallIds (fs.map (·.callee.declaration)) g.callee.code)
              declaration)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))))
            (fs.map (·.callee.declaration))
            (primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration)))).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            CallsRefineOn (countedBigArguments (fs.map (·.callee.declaration))) (WithCounts 0 good)
              program runtime projectionIds (fs.map (·.callee.declaration)) (functions g)
              (fun name arguments state finalState result =>
                R name arguments state finalState result ∧
                  ∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name))
    (mapped :
      ∀ g ∈ fs, ∀ h ∈ fs, ∀ function, functions g h.callee.declaration.name = some function →
        function = h.callee.lowered.function) :
    ∀ g ∈ fs, ∀ (arguments : List CertiLean.Runtime.Value)
      (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
      (bodyState : CertiLean.Runtime.State),
      ParametersTyped g.callee.declaration.params.toList arguments →
      countedBigArguments (fs.map (·.callee.declaration)) g.callee.declaration.name arguments
        state →
      bindParams
          (CertiLean.Runtime.model (primitives.closeCalls (fs.map (·.callee.declaration))))
          g.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls (fs.map (·.callee.declaration))))
          .empty entryState g.callee.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds g.callee.lowered.function
        (GeneratedValueType · g.callee.declaration.type)
        (nonvoidEntries g.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
  countedDropsMembersCallRefinesAtCalls fs unique checkedProgramInput baseContext_eq keeps ties
    jumps bodyReady line primitivesKeep (fun _ _ _ _ _ prim => Or.inl prim) primitiveCalls
    (primitivesKeep.withPartialApply (GlobalInfo.ofDecls
      (fs.map fun g : SelfTailCallee program runtime => g.callee.declaration))).call
    bigLets refined
    (fun _ closedR _ _ =>
      TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table) (fun _ _ _ _ _ => id)
        closedR)
    (fun _ _ _ _ _ _ _ _ _ _ called => Or.inl called) mapped

end CertiLean.CompCert.V318.Concrete.Runtime
