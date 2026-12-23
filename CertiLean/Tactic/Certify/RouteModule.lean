/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinedCallee
import CertiLean.Runtime.Contract.JoinedCall
import CertiLean.Runtime.Contract.RouteBody
import CertiLean.Simulation.Concrete.Body.OnceReadLet
import CertiLean.Simulation.Concrete.Call.WarmLet
import CertiLean.Tactic.Certify.ReleasedModule
import CertiLean.Tactic.Certify.RouteTie

/-!
# The claim of a module on the counted route

A module whose bodies are `RouteBodyReady` refines from every typed arguments: the bodies may count
references, drop owned objects, test exclusiveness, store into fields, delete the block of an
exclusive constructor, declare join points, take a `cases` on objects, read closed terms, and call
themselves in tail position and each other.

* `RouteBodyReady.moduleCallRunOn`: the members of such a module refine under every tie with the
  laws of the route (`RouteKeeps`) that gives the parts that the nodes read, over every table of
  calls whose calls refine under it, from the caller worlds of a premise `warm` that places the
  ground statics and fills the once cells that the bodies read. A member without join points runs by
  the knot of the self tail calls, a member with join points at the lexical root of its parameters
  and body, where its jumps are simulated.

All results hold for every program and every module of such bodies.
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

/-- **The members of a module on the counted route refine from every typed arguments.** Let `P` be a
module of distinct names (`unique`) and parameters of distinct names (`parameterNamesNodup`), each
declaration of which has a generated callee whose body is `RouteBodyReady` (`callees`) with the
ground statics `pointers` and the once cells `cells`, with join points at the declarations of
`joins` and self tail calls at the others, and whose bodies pass the setter check and the deletion
check (`inPlace`). A declaration with join points is recorded, has no void parameter and at most
`closureMaxArgs` parameters (`jumpsReady`). Let `good` be a tie with the laws of the route (`keeps`)
that gives `ReleasedTie` and the headers of the big numbers at `drops = true` and the tags of the
other objects at `tags = true`.

Let `warm` be a premise on the reserved blocks, the world and the memory of a caller that passes to
later worlds and to more reserved blocks (`transport`, `mono`), places the statics (in `callees`)
and fills the cells (`cellsWarm`), both with the values `values`, of the types of the cells
(`valueTyped`). Let `calls` be a table of calls within `primitives` with the `Array` and `Nat`
tables (`within`) that keeps counted objects counted and constructors constructors (`keepsInPlace`),
whose calls of a name with a function are calls of the source primitives (`prims`) and of
`primitives` (`rows`), which refine under `WithCounts 0 good` (`primitiveRuns`), whose calls of the
two tables refine (`tables`), and whose calls of the name of a static or a cell return its value and
keep the state (`staticReads`, `cellReads`); no declaration of `P` has such a name (`undeclared`).

Then every terminating run of the body of a declaration of `P`, in the model of the closed calls
of `P` over `calls`, is a `ClightCallRunAtWarm` of its function under `WithCounts 0 good` from
the caller worlds of `warm`, from the arguments of the parameters that are not void. There is no
premise on the arguments but their types. -/
theorem RouteBodyReady.moduleCallRunOn
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {codes : Name → Value}
    (keeps : RouteKeeps projectionIds codes good) {drops tags : Bool}
    (released :
      drops = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation state memory → ReleasedTie allocation state memory)
    (bigHeaders :
      drops = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation state memory → MpzHeaders allocation state memory)
    (others :
      tags = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation state memory →
          OtherHeaders allocation.embedding state.heap memory)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (unique : ∀ d ∈ P, ∀ e ∈ P, d.name = e.name → d = e)
    {primitives : CertiLean.Runtime.Primitives} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (values : Name → SourceValue)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (values entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) values).Warm program.input
          reserved allocation memory)
    {joins : Decl .impure → Bool} {excluded : List Name} {checked : List (Decl .impure)}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
          (StaticValues.mk pointers values).PlacedAt callee.directContext program.input reserved
            allocation memory) ∧
        RouteBodyReady certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee
          pointers cells (!joins d) (joins d) drops tags excluded checked JoinEnv.empty callee.code)
    (jumpsReady :
      ∀ d ∈ P, joins d = true →
        d ∈ resolved.internalized.declarations.toList ∧
          d.params.size ≤ (resolved.context runtimeBoundary).closureMaxArgs ∧
            ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false)
    (inPlace : CertiLean.Runtime.declsInPlace P = true)
    (parameterNamesNodup :
      ∀ d ∈ P, (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (undeclared :
      ∀ d ∈ P, (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        (primitives.withPartialApply (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
          name arguments state finalState result)
    (keepsInPlace :
      CertiLean.Runtime.Primitives.KeepsInPlace
        { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := calls })
    (prims :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → calls name arguments state finalState result →
          Source.Model.prims.call name arguments state finalState result)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → calls name arguments state finalState result →
          primitives.call name arguments state finalState result)
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions
        Source.Model.prims.call)
    (tables :
      ∀ R : Source.CallRel (CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
            projectionIds P (primitives.withPartialApply (GlobalInfo.ofDecls P)) directContext
            caller R ∧
          NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) directContext caller R)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        calls entry.1 arguments state finalState result →
          finalState = state ∧ result = values entry.1)
    (cellReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        calls entry.1 arguments state finalState result →
          finalState = state ∧ result = values entry.1)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model
          (CertiLean.Runtime.Primitives.closeCalls P { primitives with call := calls }))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model
          (CertiLean.Runtime.Primitives.closeCalls P { primitives with call := calls }))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
        (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  -- The members without join points, as the self tail callees of the knot.
  obtain ⟨fs, fs_eq, each⟩ :=
    CertiLean.EndToEnd.exists_preimages
      (f := fun g : SelfTailCallee program runtime => g.callee.declaration)
      (p := fun g =>
        g.callee.baseContext = resolved.context runtimeBoundary ∧
          functions g.callee.declaration.name = some g.callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers values).PlacedAt g.callee.directContext program.input reserved
              allocation memory) ∧
          RouteBodyReady certified program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions g.callee
            pointers cells true false drops tags excluded checked JoinEnv.empty g.callee.code)
      (P := P.filter fun d => !joins d)
      (fun d found => by
        obtain ⟨found, off⟩ := List.mem_filter.mp found
        obtain ⟨callee, rfl, baseContext_eq, lookup, placed, ready⟩ := callees d found
        have off : joins callee.declaration = false := by simpa using off
        rw [off] at ready
        exact ⟨⟨callee, parameterNamesNodup _ found, notExtern _ found⟩, rfl, baseContext_eq,
          lookup, placed, ready⟩)
  have inModule : ∀ g ∈ fs, g.callee.declaration ∈ P := fun g found =>
    (List.mem_filter.mp (fs_eq ▸ List.mem_map_of_mem found)).1
  have length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length := by
    intro d found function lookup
    obtain ⟨callee, rfl, _, mapped, _, _⟩ := callees d found
    obtain rfl := Option.some.inj (lookup.symm.trans mapped)
    exact callee.parameters_length
  -- The invariant of a body holds at the bound entry state of every call.
  have entryInPlace :
      ∀ {R : Source.CallRel (CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls P)))} {d : Decl .impure}, d ∈ P →
        ∀ {body : Code .impure}, d.value = .code body →
          ∀ {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
            {state entryState : CertiLean.Runtime.State}, state.HeapBelowNext →
            bindParams (CertiLean.Runtime.model
                { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R })
              params arguments (Source.Model.enter state) = some entryState →
            CertiLean.Runtime.InPlaceAt JoinEnv.empty entryState body :=
    fun found _ value _ _ _ _ bounded bound =>
      have heap := CertiLean.Runtime.State.heap_next_of_bindParams bound
      .entry inPlace found value
        (CertiLean.Runtime.State.keepsConstructors_law.ofHeap heap.1 heap.2 bounded).1
  -- The property that the knot carries for the calls of every member.
  let Runs (name : Name) (arguments : List CertiLean.Runtime.Value)
      (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
    ∀ d ∈ P, d.name = name → ParametersTyped d.params.toList arguments →
      ∀ function, functions d.name = some function →
        ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
          (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments) state finalState
          result
  have notPrim : ∀ d ∈ P, ∀ function, functions d.name = some function →
      ∀ arguments state finalState result, ¬ calls d.name arguments state finalState result :=
    fun d found _ lookup _ _ _ _ call =>
      notExtern d found (Source.Model.Prim.mem_primNames (prims lookup call))
  -- What the steps of a body ask of the calls, from the runs of the calls of every member.
  have runOf :
      ∀ R : Source.CallRel (CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls P))) P calls
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Runs name arguments state finalState result) →
        ∀ callee : GeneratedCallee program runtime,
          callee.baseContext = resolved.context runtimeBoundary →
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers values).PlacedAt callee.directContext program.input reserved
              allocation memory) →
          ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (rootAllocation : BlockAllocation),
            warm reserved rootAllocation rootMemory →
            (∀ block, reserved block → rootMemory.validBlock block) →
            CountedRun certified program runtime projectionIds P
              (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee R good
              (fun _ _ _ => True)
              (RootFrame.WarmWithin warm reserved rootMemory callee.declaration.type targetLocals
                rootAllocation)
              pointers cells checked reserved rootMemory callee.declaration.type targetLocals
              rootAllocation values values := by
    intro R closedR runs callee baseContext_eq placed reserved rootMemory targetLocals
      rootAllocation rootWarm valid
    have entries :
        CallsRefineWith
          (fun name function resultTyped arguments state finalState result =>
            True →
              EntriesRun
                (ClightCallRunAt
                  (fun allocation state memory =>
                    WithCounts 0 good allocation state memory ∧
                      RootFrame.WarmWithin warm reserved rootMemory callee.declaration.type
                        targetLocals rootAllocation allocation state memory)
                  program runtime projectionIds)
                P name function resultTyped arguments state finalState result)
          P functions R := by
      intro name arguments state finalState result typed function lookup
      by_cases inside : ∃ d ∈ P, d.name = name
      · obtain ⟨d, found, rfl⟩ := inside
        rcases Source.closedCall_cases (closedR _ _ _ _ _ typed.2) with
          primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
        · exact absurd primitive (notPrim d found _ lookup _ _ _ _)
        · exact ⟨fun _ => rfl, fun _ => .inl ⟨d, found, rfl,
            ((runs _ _ _ _ _ typed.2 d found rfl (typed.1 _ found rfl) function lookup).within
              transport mono).mono fun resultTyped _ => ⟨d, found, rfl, resultTyped⟩⟩⟩
      · have outside : ∀ d ∈ P, d.name ≠ name := fun d found named => inside ⟨d, found, named⟩
        rcases Source.closedCall_cases (closedR _ _ _ _ _ typed.2) with
          primitive | ⟨d, found, named, _⟩
        · have ⟨reads, ran⟩ :=
            CallsRefineAt.on (pre := fun _ _ _ => True) primitiveRuns name arguments state
              finalState result ⟨typed.1, prims lookup primitive⟩ function lookup
          exact ⟨reads, fun held => .inr ⟨outside,
            ClightCallRunAtWarm.within transport mono
              fun reserved allocation memory argumentValues caller callerLocals callerTemps
                  continuation temporary relation holds reservedValid _ =>
                ran held reserved allocation memory argumentValues caller callerLocals callerTemps
                  continuation temporary relation holds reservedValid⟩⟩
        · exact absurd named (outside d found)
    exact
      { programInput := checkedProgramInput
        baseContext_eq := baseContext_eq
        closed := fun _ _ _ _ _ called =>
          Source.closedCall_of_le
            (fun _ _ _ _ _ call => Or.inl (Or.inl (within _ _ _ _ _ call)))
            (closedR _ _ _ _ _ called)
        keeps := keeps.keeps
        keepsIncrement := keeps.increment
        keepsPreserve := keeps.preserveTarget
        refined := CallsRefineOn.ofEntries length entries
        arrays := (tables R closedR _ _).1
        nats := (tables R closedR _ _).2
        exacts := TableCallsRefineAt.of_closedCall (T := Source.Model.ExactOp.table)
          (calls := calls)
          (fun op _ _ _ _ call =>
            Source.Model.CallTable.call_of_withTable (T := Source.Model.ArrayOp.table)
              (fun op' same => op.name_ne_arrayOp op' same.symm)
              (Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
                (fun op' same => op.name_ne_natCallOp op' same.symm) (within _ _ _ _ _ call)))
          closedR
        bytes := TableCallsRefineAt.of_closedCall (T := Source.Model.ByteArrayOp.table)
          (calls := calls)
          (fun op _ _ _ _ call =>
            Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl
              (Or.inl (within _ _ _ _ _ call)))
          closedR
        rows := fun _ _ _ _ _ _ lookup outside called =>
          Or.inl (rows lookup (Source.prim_of_closedCall_outside outside
            (closedR _ _ _ _ _ called)))
        entries := fun name _ _ _ _ typed function lookup =>
          have ⟨reads, ran⟩ := entries name _ _ _ _ typed function lookup
          ⟨reads, fun held => ran held.1⟩
        placed := placed rootWarm
        reads := fun entry found _ _ _ _ called =>
          staticReads entry found (Source.prim_of_closedCall_outside
            (fun d member => (undeclared d member).1 entry found) (closedR _ _ _ _ _ called))
        valueTyped := valueTyped
        filled := fun found _ _ initSymbol =>
          RootFrame.OnceFilled.of_warm (cellsWarm rootWarm)
            (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) found) valid initSymbol
        onceReads := fun entry found _ _ _ _ called =>
          cellReads entry found (Source.prim_of_closedCall_outside
            (fun d member => (undeclared d member).2 entry found) (closedR _ _ _ _ _ called))
        withinExisting := fun _ _ _ _ _ _ extension existing within =>
          RootFrame.WarmWithin.existing extension existing within
        withinAssign := fun _ _ _ _ _ _ _ _ _ _ _ _ _ lookup assignment within =>
          RootFrame.WarmWithin.assign lookup assignment within
        withinEntry := fun _ _ _ premises extension preserved =>
          ⟨premises, rootWarm, extension, preserved⟩ }
  have inPlaceOf :
      ∀ R : Source.CallRel (CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls P))) P calls
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        CertiLean.Runtime.Primitives.KeepsInPlace
          { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R } :=
    fun R closedR => CertiLean.Runtime.Primitives.KeepsInPlace.closedCall
      (primitives :=
        { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := calls })
      keepsInPlace (R := R) fun _ _ _ _ _ called R' prim body =>
        closedR _ _ _ _ _ called R' prim fun d found code value _ _ _ _ _ bound =>
          body d found code value _ _ _ _ _
            ((Source.bindParams_withCall
              (rt := CertiLean.Runtime.model
                (primitives.withPartialApply (GlobalInfo.ofDecls P)))
              calls _ _ _).trans bound)
  have premiseJumps : KeepsJumpUp (WithCounts 0 good) :=
    KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0)) keeps.jump
  have entryPremise :
      ∀ {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
        {state entryState : CertiLean.Runtime.State},
        bindParams (CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          params arguments (Source.Model.enter state) = some entryState →
        ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
          ⦃memory laterMemory : Memory.State⦄,
          AllocationStateRelation projectionIds reserved allocation state memory →
          WithCounts 0 good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory →
            WithCounts 0 good laterAllocation entryState laterMemory :=
    fun bound _ _ _ _ _ relation both extension preserved =>
      ⟨both.1.of_bindParams relation bound extension preserved,
        keeps.keeps.heap (keeps.keeps.preserve both.2 relation extension preserved)
          (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩
  -- Every call of the module has the runs of its member, whichever part of the knot it is in.
  have runsAll :
      ∀ R : Source.CallRel (CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          (∀ h ∈ fs, name = h.callee.declaration.name → True →
            Runs h.callee.declaration.name arguments state finalState result ∧
              ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
                h.StartRunsAtOn P ⟨fun _ _ => none, fun _ => none⟩
                  (some ⟨reserved, rootMemory, h.callee.declaration.type⟩)
                  (fun rootAllocation => warm reserved rootAllocation rootMemory ∧
                    ∀ block, reserved block → rootMemory.validBlock block)
                  (WithCounts 0 good)
                  (primitives.withPartialApply (GlobalInfo.ofDecls P))
                  projectionIds name arguments state finalState result) ∧
            ((∀ h ∈ fs, name ≠ h.callee.declaration.name) →
              Runs name arguments state finalState result)) →
        ∀ name arguments state finalState result, R name arguments state finalState result →
          Runs name arguments state finalState result := by
    intro R runs name arguments state finalState result called
    by_cases inside : ∃ h ∈ fs, name = h.callee.declaration.name
    · obtain ⟨h, hMember, same⟩ := inside
      exact same ▸ ((runs _ _ _ _ _ called).1 h hMember same trivial).1
    · exact (runs _ _ _ _ _ called).2 fun h hMember same => inside ⟨h, hMember, same⟩
  have knot :=
    SelfTailCallee.startRunsAt_of_module (projectionIds := projectionIds)
      (primitives := primitives.withPartialApply (GlobalInfo.ofDecls P)) P fs
      (fun d found g gMember named => unique d found _ (inModule g gMember) named)
      (base := calls) (signature := ⟨fun _ _ => none, fun _ => none⟩)
      (fun g gMember => notPrim _ (inModule g gMember) _ (each g gMember).2.1)
      (other := Runs)
      (fun _ _ _ _ _ call d found named _ _ lookup =>
        absurd (named ▸ call) (notPrim d found _ lookup _ _ _ _))
      premiseJumps
      (rooted := fun reserved rootMemory rootAllocation => warm reserved rootAllocation rootMemory ∧
        ∀ block, reserved block → rootMemory.validBlock block)
      (frameType := fun g => g.callee.declaration.type)
      (pre := fun _ _ _ => True)
      (invariant := fun g state =>
        CertiLean.Runtime.InPlaceAt JoinEnv.empty state g.callee.code)
      (Q := fun g => Runs g.callee.declaration.name)
      (restricted := fun R => R)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ execution => execution)
      (fun g gMember _ _ _ _ bounded _ bound =>
        entryInPlace (inModule g gMember) g.callee.value bounded bound)
      (relation := fun R continuation targetLocals rootAllocation =>
        ResultRelationAt (WithCounts 0 good) program runtime
          { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }
          projectionIds continuation targetLocals rootAllocation)
      (fun related => ResultRelationAt.returned_iff.mp related) ?body ?others
  case body =>
    intro R closedR runs g gMember
    obtain ⟨baseContext_eq, lookup, placed, ready⟩ := each g gMember
    have run := runOf R closedR (runsAll R runs) g.callee baseContext_eq placed
    have located :
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
          (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
          (bodyState : CertiLean.Runtime.State),
          (warm reserved rootAllocation rootMemory ∧
              ∀ block, reserved block → rootMemory.validBlock block) →
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              g.callee.lowered.function targetLocals →
            LocatedRecursiveWith (some ⟨reserved, rootMemory, g.callee.declaration.type⟩)
              (some fun state => CertiLean.Runtime.InPlaceAt JoinEnv.empty state g.callee.code)
              program runtime
              { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }
              projectionIds g.callee.directContext g.callee.lowered continuation continuation
              targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved rootMemory g.callee.declaration.type
                (ResultRelationAt (WithCounts 0 good) program runtime
                  { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }
                  projectionIds continuation.callContinuation targetLocals rootAllocation))
              g.callee.code [] none [WithCounts 0 good] := by
      intro reserved rootMemory continuation targetLocals rootAllocation result bodyState rootedAt
        allocated
      exact RouteBodyReady.recursive
        (run reserved rootMemory targetLocals rootAllocation rootedAt.1 rootedAt.2) keeps
        (inPlaceOf R closedR) released bigHeaders others (fun _ => allocated)
        (fun off => absurd off Bool.false_ne_true)
        (fun _ _ argumentArray resultId =>
          g.restartAtOn_of_callsPre premiseJumps
            (premises := [WithCounts 0 good])
            (primitives := primitives.withPartialApply (GlobalInfo.ofDecls P))
            (calls := R) (frameType := g.callee.declaration.type)
            (returnType := g.callee.declaration.type) (pre := fun _ _ _ => True)
            (fun _ _ _ held => held _ List.mem_cons_self)
            (fun name arguments state finalState result call _ shaped below same =>
              ((runs name arguments state finalState result call).1 g gMember same trivial).2
                reserved rootMemory shaped below same)
            (fun _ _ _ _ _ _ _ _ _ _ => ParametersShaped.unclaimed _ _ _ fun _ _ => rfl) rootedAt
            (fun extension related holds valueRelated =>
              ResultRelationAt.returned_iff.mpr
                ⟨_, _, rfl, _, extension, related, holds, valueRelated⟩)
            argumentArray resultId (fun _ _ _ _ _ _ => trivial))
        ready g.callee.returnTypesReady rfl JoinBodies.empty (fun _ _ found => found)
    refine ⟨located, fun arguments state entryState result bodyState _ bound execution => ?_⟩
    intro d found named typedArguments function mappedFunction
    obtain rfl := unique d found _ (inModule g gMember) named
    obtain rfl := Option.some.inj (mappedFunction.symm.trans lookup)
    intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid warmed related casted
    exact ClightCallRunAt.of_locatedRecursiveOn_warm g.callee
      (primitives :=
        { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R })
      (good := WithCounts 0 good) (pre := WithCounts 0 good) (premise := WithCounts 0 good)
      (warm := fun reserved allocation memory => warm reserved allocation memory ∧
        ∀ block, reserved block → memory.validBlock block)
      (invariant := some fun state =>
        CertiLean.Runtime.InPlaceAt JoinEnv.empty state g.callee.code)
      (fun reserved _ rootMemory _ callerWarm entryLocals allocated rootAllocation extension =>
        located reserved rootMemory .stop entryLocals rootAllocation _ _
          ⟨transport _ _ _ _ _ callerWarm.1 extension
            (Memory.State.PreservesReservedBlocks.refl _ _), callerWarm.2⟩ allocated)
      ((Source.bindParams_withCall R _ _ _).trans bound)
      (SourceStateTyped.of_bindParams g.callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (fun _ _ _ relation _ =>
        entryInPlace (R := R) (inModule g gMember) g.callee.value
          relation.sourceWellFormed.heapBelowNext
          ((Source.bindParams_withCall R _ _ _).trans bound))
      (entryPremise bound) execution
      (fun _ _ both => ⟨both.1, keeps.keeps.heap both.2 rfl⟩) reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation holds
      reservedValid ⟨warmed, reservedValid⟩ related casted
  case others =>
    intro R closedR runs d found outside code value arguments state entryState result bodyState
      bound execution e eMember named typedArguments function mappedFunction
    obtain rfl := unique e eMember d found named
    have joined : joins e = true := by
      rcases Bool.eq_false_or_eq_true (joins e) with joined | off
      · exact joined
      · have listed : e ∈ fs.map fun g => g.callee.declaration := by
          rw [fs_eq]
          exact List.mem_filter.mpr ⟨found, by simp [off]⟩
        obtain ⟨g, gMember, same⟩ := List.mem_map.mp listed
        exact absurd (same ▸ rfl) (outside g gMember)
    obtain ⟨recorded, small, nonvoid⟩ := jumpsReady e found joined
    obtain ⟨callee, rfl, baseContext_eq, lookup, placed, ready⟩ := callees e found
    rw [joined] at ready
    obtain rfl := Option.some.inj (mappedFunction.symm.trans lookup)
    have code_eq : code = callee.code := by
      have same := value.symm.trans callee.value
      injection same
    subst code_eq
    rw [nonvoidEntries_of_nonvoid (α := CertiLean.Runtime.Value) (entries := arguments) nonvoid]
    have run := runOf R closedR (runsAll R runs) callee baseContext_eq placed
    intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation
    exact ClightCallRunBetween.of_joinedRecursive_warm callee.toJoinedCallee
      (primitives :=
        { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R })
      (pre := WithCounts 0 good) (post := WithCounts 0 good) (premise := WithCounts 0 good)
      (warm := warm) (extra := [])
      (invariant := some fun state =>
        CertiLean.Runtime.InPlaceAt JoinEnv.empty state callee.code)
      (fun reserved _ memory _ valid callerWarm entryLocals allocated rootAllocation extension
          clightTail =>
        RouteBodyReady.recursive
          (run reserved memory entryLocals rootAllocation
            (transport _ _ _ _ _ callerWarm extension
              (Memory.State.PreservesReservedBlocks.refl _ _)) valid) keeps
          (inPlaceOf R closedR) released bigHeaders others (fun _ => allocated)
          (fun _ => callee.toJoinedCallee.jumpStructural
            certified.clight.source.envelope.functionSection
            (callee.toJoinedCallee.sectionMember recorded baseContext_eq)
            (fun boxed => Nat.not_lt.mpr small boxed.1) nonvoid)
          (fun off => absurd off Bool.false_ne_true) ready callee.returnTypesReady rfl
          JoinBodies.empty (fun _ _ found => found))
      ((Source.bindParams_withCall R _ _ _).trans bound)
      (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (entryInPlace (R := R) found callee.value relation.sourceWellFormed.heapBelowNext
        ((Source.bindParams_withCall R _ _ _).trans bound))
      (fun _ _ _ _ _ relation holds extension preserved _ found => by
        rcases List.mem_singleton.mp found with rfl
        exact entryPremise bound relation holds extension preserved)
      execution (fun _ _ both => ⟨both.1, keeps.keeps.heap both.2 rfl⟩) reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation
  have closedAt :
      ∀ name arguments state finalState result,
        (CertiLean.Runtime.Primitives.closeCalls P { primitives with call := calls }).call
            name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls P))) P calls
            Source.Model.enter Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      called R' prim fun d found code value _ _ _ _ _ bound =>
        body d found code value _ _ _ _ _
          ((Source.bindParams_withCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            calls _ _ _).symm.trans bound)
  intro arguments state entryState result bodyState typed bound execution
  have ran := knot _ _ _ _ _ (Source.closedCall_body member value
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (primitives.withPartialApply (GlobalInfo.ofDecls P)))
      (CertiLean.Runtime.Primitives.closeCalls P { primitives with call := calls }).call
      _ _ _).symm.trans bound)
    (Source.exec_mono closedAt execution))
  have runs :
      Runs declaration.name arguments state (Source.Model.leave state bodyState) result := by
    by_cases inside : ∃ g ∈ fs, declaration.name = g.callee.declaration.name
    · obtain ⟨g, gMember, same⟩ := inside
      exact same ▸ (ran.1 g gMember same trivial).1
    · exact ran.2 fun g gMember same => inside ⟨g, gMember, same⟩
  exact runs declaration member rfl typed function mapped

end CertiLean.CompCert.V318.Concrete.Runtime
