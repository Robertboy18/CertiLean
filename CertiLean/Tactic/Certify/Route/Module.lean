/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.JoinedCall
public import CertiLean.Contract.Counted.BodyFrame
public import CertiLean.EmitC.Resolve.Boxed
public import CertiLean.EndToEnd.Certify.ReleasedModule
public import CertiLean.EndToEnd.Closing.Joined.Callee
public import CertiLean.Simulation.Concrete.Body.Once.ReadLet
public import CertiLean.Simulation.Concrete.Call.WarmLet
public import CertiLean.Tactic.Certify.Route.Tie

/-!
# The claim of a module on the counted route

A module whose bodies are `RouteBodyReady` refines from every typed arguments: the bodies may count
references, drop owned objects, test exclusiveness, store into fields, read scalar fields, delete
the block of an exclusive constructor, declare join points anywhere, take a `cases` on objects, read
closed terms, build and apply closures, and call themselves in tail position and each other.

* `RouteBodyReady.moduleCallRunOn`: the members of such a module refine under every tie with the
  step law of the route (`KeepsRouteStep`) that gives the parts that the nodes read, over every
  table of calls whose calls refine under it, from the caller worlds of a premise `warm` that
  places the ground statics and fills the once cells that the bodies read. Every member runs by the
  knot of the self tail calls (`JoinedCallee.startRunsAt_of_module`) at the lexical root of its
  parameters that are not void and its body, where its jumps are simulated.

All results hold for every program and every module of such bodies.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- A route can give each checked frame the original closed-call relation
when the file has a dedicated primitive table. The ordinary setting lets the
file use all of the standard tables. -/
def BodyFrame.calls (ordinaryTables : Bool) (p : CertiLean.Runtime.Primitives)
    (gives : Source.Model.ForeignAnswers) :=
  if ordinaryTables then (p.withTables gives).call else p.call

/-- For a dedicated primitive table, the recursive calls stay inside that table
and the actual declarations. Ordinary route proofs do not need this premise. -/
def BodyFrame.WithCalls (ordinaryTables : Bool) (p : CertiLean.Runtime.Primitives)
    (P : List (Decl .impure)) (R : Source.CallRel (CertiLean.Runtime.model p))
    (goal : Prop) : Prop :=
  if ordinaryTables then goal else
    (∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model p) P p.call
        Source.Model.enter Source.Model.leave f args s t v) → goal

/-- Either choice of file supplies the ordinary upper bound on recursive calls. -/
private theorem BodyFrame.calls_le {ordinaryTables : Bool} {p : CertiLean.Runtime.Primitives}
    {gives : Source.Model.ForeignAnswers} {f args s t v}
    (h : calls ordinaryTables p gives f args s t v) : (p.withTables gives).call f args s t v := by
  cases ordinaryTables
  · exact .inl (.inl (.inl (.inl h)))
  · exact h

/-- Use the original call bound before including the standard table union. -/
private theorem BodyFrame.WithCalls.run {ordinaryTables : Bool} {p : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {R : Source.CallRel (CertiLean.Runtime.model p)}
    {gives : Source.Model.ForeignAnswers} {base : Source.CallRel (CertiLean.Runtime.model p)}
    {goal : Prop} (ready : WithCalls ordinaryTables p P R goal)
    (within : ∀ f args s t v, base f args s t v → calls ordinaryTables p gives f args s t v)
    (closed : ∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model p) P base
        Source.Model.enter Source.Model.leave f args s t v) : goal := by
  cases ordinaryTables
  · exact ready fun _ _ _ _ _ step => Source.closedCall_of_le within (closed _ _ _ _ _ step)
  · exact ready


section

variable (ordinaryTables : Bool)
variable (primary : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
    CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
  (named : ∀ ⦃f xs s t v⦄, primary f xs s t v → f ∈ Source.primNames)

variable (entry : Nat → Decl .impure → Prop)
  (ordinary : ∀ {limit d}, entry limit d → limit < d.params.size → Resolve.endsInBoxed d.name = false)
variable {fieldReads : CertiLean.Runtime.DeleteReads}
variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}

include named ordinary in
/-- The module recursion uses the simulation of each body in every counted
frame. The ordinary route and the checker with an extra standard-extern table
supply this same simulation. -/
theorem BodyFrame.moduleCallRunWithTables {gives : Source.Model.ForeignAnswers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {codes : Name → Value}
    {drops tags scalars closures : Bool} (keeps : KeepsRouteStep scalars projectionIds codes good)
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
    (scalarHeap :
      scalars = true → ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄, good allocation state memory →
          ScalarHeapReady allocation state memory)
    {globals : GlobalInfo} {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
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
      ∀ d ∈ P, ∃ callee : JoinedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
          (StaticValues.mk pointers values).PlacedAt callee.directContext program.input reserved
            allocation memory) ∧
        ∀ frame : BodyFrame certified program runtime projectionIds P
          (primitives.withPartialApply globals) functions callee pointers cells true (joins d)
          drops tags scalars closures excluded checked gives codes good,
          BodyFrame.WithCalls ordinaryTables (primitives.withPartialApply globals) P frame.R
            (frame.Runs fieldReads callee.code))
    (closureNodes :
      closures = true → ∀ callee : JoinedCallee program runtime, callee.declaration ∈ P →
        callee.baseContext = resolved.context runtimeBoundary →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
          (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation),
          ClosureNodes program runtime projectionIds callee.directContext codes
            primitives.applyClosure 0 good
            (RootFrame.WarmWithin warm reserved rootMemory callee.declaration.type targetLocals
              rootAllocation))
    (jumpsReady :
      ∀ d ∈ P, joins d = true →
        d ∈ resolved.internalized.declarations.toList ∧
          entry (resolved.context runtimeBoundary).closureMaxArgs d)
    (inPlace : CertiLean.Runtime.declsInPlaceWith fieldReads P = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (undeclared :
      ∀ d ∈ P, (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        BodyFrame.calls ordinaryTables (primitives.withPartialApply globals) gives name arguments
          state finalState result)
    (keepsInPlace :
      CertiLean.Runtime.Primitives.KeepsInPlace
        { primitives.withPartialApply globals with call := calls })
    (prims :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → calls name arguments state finalState result →
          primary name arguments state finalState result)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → calls name arguments state finalState result →
          primitives.call name arguments state finalState result)
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions
        primary)
    (tables :
      ∀ R : Source.CallRel (CertiLean.Runtime.model (primitives.withPartialApply globals)),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply globals))
            P calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ (directContext : Direct.Context) caller,
          directContext.functionInfo = (resolved.context runtimeBoundary).functionInfo →
          TablesRefineAt gives (WithCounts 0 good) program runtime projectionIds P
            (primitives.withPartialApply globals) directContext caller R excluded)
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
          (CertiLean.Runtime.Primitives.closeCallsAt globals P { primitives with call := calls }))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model
          (CertiLean.Runtime.Primitives.closeCallsAt globals P { primitives with call := calls }))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
        (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  -- The callees of the members, which the knot runs over.
  obtain ⟨fs, fs_eq, each⟩ :=
    CertiLean.EndToEnd.exists_preimages
      (f := fun g : JoinedCallee program runtime => g.declaration)
      (p := fun g =>
        g.baseContext = resolved.context runtimeBoundary ∧
          functions g.declaration.name = some g.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers values).PlacedAt g.directContext program.input reserved
              allocation memory) ∧
          ∀ frame : BodyFrame certified program runtime projectionIds P
            (primitives.withPartialApply globals) functions g pointers cells true
            (joins g.declaration) drops tags scalars closures excluded checked gives codes good,
            BodyFrame.WithCalls ordinaryTables (primitives.withPartialApply globals) P frame.R
              (frame.Runs fieldReads g.code))
      (P := P)
      (fun d found => by
        obtain ⟨callee, rfl, facts⟩ := callees d found
        exact ⟨callee, rfl, facts⟩)
  have inModule : ∀ g ∈ fs, g.declaration ∈ P := fun g found =>
    fs_eq ▸ List.mem_map_of_mem found
  have covered : ∀ d ∈ P, ∃ g ∈ fs, g.declaration = d := fun d found =>
    List.mem_map.mp (fs_eq.symm ▸ found)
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
      ∀ {R : Source.CallRel (CertiLean.Runtime.model (primitives.withPartialApply globals))}
        {d : Decl .impure}, d ∈ P →
        ∀ {body : Code .impure}, d.value = .code body →
          ∀ {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
            {state entryState : CertiLean.Runtime.State}, state.HeapBelowNext →
            bindParams (CertiLean.Runtime.model
                { primitives.withPartialApply globals with call := R })
              params arguments (Source.Model.enter state) = some entryState →
            CertiLean.Runtime.InPlaceAtWith fieldReads JoinEnv.empty entryState body :=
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
      notExtern d found (named (prims lookup call))
  -- What the steps of a body ask of the calls, from the runs of the calls of every member.
  have runOf :
      ∀ R : Source.CallRel (CertiLean.Runtime.model (primitives.withPartialApply globals)),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply globals)) P calls
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Runs name arguments state finalState result) →
        ∀ callee : JoinedCallee program runtime,
          callee.baseContext = resolved.context runtimeBoundary →
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers values).PlacedAt callee.directContext program.input reserved
              allocation memory) →
          ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (rootAllocation : BlockAllocation),
            warm reserved rootAllocation rootMemory →
            (∀ block, reserved block → rootMemory.validBlock block) →
            CountedRun gives certified program runtime projectionIds P
              (primitives.withPartialApply globals) functions callee R good
              (fun _ _ _ => True)
              (RootFrame.WarmWithin warm reserved rootMemory callee.declaration.type targetLocals
                rootAllocation)
              pointers cells checked reserved rootMemory callee.declaration.type targetLocals
              rootAllocation values values excluded := by
    intro R closedR runs callee baseContext_eq placed reserved rootMemory targetLocals
      rootAllocation rootWarm valid
    have tables := tables R closedR callee.directContext callee.lowered.function
      (by rw [callee.context_eq, baseContext_eq])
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
            (fun _ _ _ _ _ h => BodyFrame.calls_le (within _ _ _ _ _ h))
            (closedR _ _ _ _ _ called)
        keeps := keeps.tieSteps
        keepsIncrement := keeps.increment
        keepsPreserve := keeps.preserveTarget
        refined := CallsRefineOn.ofEntries length entries
        arrays := tables.arrays
        nats := tables.nats
        exacts := tables.exacts
        runtimeCalls := tables.runtimeCalls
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
      ∀ R : Source.CallRel (CertiLean.Runtime.model (primitives.withPartialApply globals)),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply globals)) P calls
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        CertiLean.Runtime.Primitives.KeepsInPlace
          { primitives.withPartialApply globals with call := R } :=
    fun R closedR => CertiLean.Runtime.Primitives.KeepsInPlace.closedCall
      (primitives :=
        { primitives.withPartialApply globals with call := calls })
      keepsInPlace (R := R) fun _ _ _ _ _ called R' prim body =>
        closedR _ _ _ _ _ called R' prim fun d found code value _ _ _ _ _ bound =>
          body d found code value _ _ _ _ _
            ((Source.bindParams_withCall
              (rt := CertiLean.Runtime.model (primitives.withPartialApply globals)) calls _ _
              _).trans bound)
  have premiseJumps : KeepsJumpUp (WithCounts 0 good) :=
    KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0)) keeps.jump
  have entryPremise :
      ∀ {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
        {state entryState : CertiLean.Runtime.State},
        bindParams (CertiLean.Runtime.model (primitives.withPartialApply globals))
          params arguments (Source.Model.enter state) = some entryState →
        ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
          ⦃memory laterMemory : Memory.State⦄,
          AllocationStateRelation projectionIds reserved allocation state memory →
          WithCounts 0 good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory →
            WithCounts 0 good laterAllocation entryState laterMemory :=
    fun bound _ _ _ _ _ relation both extension preserved =>
      ⟨both.1.of_bindParams relation bound extension preserved,
        keeps.tieSteps.heap (keeps.tieSteps.preserve both.2 relation extension preserved)
          (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩
  have knot :=
    JoinedCallee.startRunsAt_of_module (projectionIds := projectionIds)
      (primitives := primitives.withPartialApply globals)
      (fun g : JoinedCallee program runtime => g) P fs
      (fun d found g gMember named => unique d found _ (inModule g gMember) named)
      (base := calls) (signature := ⟨fun _ _ => none, fun _ => none⟩)
      (fun g gMember => notPrim _ (inModule g gMember) _ (each g gMember).2.1)
      (other := fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
      premiseJumps
      (rooted := fun reserved rootMemory rootAllocation => warm reserved rootAllocation rootMemory ∧
        ∀ block, reserved block → rootMemory.validBlock block)
      (frameType := fun g => g.declaration.type)
      (pre := fun _ _ _ => True)
      (invariant := fun g state => CertiLean.Runtime.InPlaceAtWith fieldReads JoinEnv.empty state g.code)
      (Q := fun g => Runs g.declaration.name)
      (restricted := fun R => R)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ execution => execution)
      (fun g gMember _ _ _ _ bounded _ bound =>
        entryInPlace (inModule g gMember) g.value bounded bound)
      (relation := fun R continuation targetLocals rootAllocation =>
        ResultRelationAt (WithCounts 0 good) program runtime
          { primitives.withPartialApply globals with call := R }
          projectionIds continuation targetLocals rootAllocation)
      (fun related => ResultRelationAt.returned_iff.mp related) ?body
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  case body =>
    intro R closedR runs g gMember
    obtain ⟨baseContext_eq, lookup, placed, ready⟩ := each g gMember
    have runsAll :
        ∀ name arguments state finalState result, R name arguments state finalState result →
          Runs name arguments state finalState result := by
      intro name arguments state finalState result called d found named
      obtain ⟨h, hMember, rfl⟩ := covered d found
      exact ((runs _ _ _ _ _ called).1 h hMember named.symm trivial).1 _ found rfl
    have run := runOf R closedR runsAll g baseContext_eq placed
    have located :
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
          (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation) (clightTail : List Clight.Statement)
          (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
          (warm reserved rootAllocation rootMemory ∧
              ∀ block, reserved block → rootMemory.validBlock block) →
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              g.lowered.function targetLocals →
            LocatedRecursiveWith (some ⟨reserved, rootMemory, g.declaration.type⟩)
              (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads JoinEnv.empty state g.code)
              program runtime
              { primitives.withPartialApply globals with call := R }
              projectionIds g.directContext g.lowered continuation continuation
              targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved rootMemory g.declaration.type
                (ResultRelationAt (WithCounts 0 good) program runtime
                  { primitives.withPartialApply globals with call := R }
                  projectionIds continuation.callContinuation targetLocals rootAllocation))
              g.code clightTail
              (some ⟨g.declaration.params.toList.filter fun parameter => !parameter.type.isVoid,
                g.code⟩) [WithCounts 0 good] := by
      intro reserved rootMemory continuation targetLocals rootAllocation clightTail result
        bodyState rootedAt allocated
      exact BodyFrame.WithCalls.run (ready ⟨R, _, reserved, rootMemory, targetLocals, rootAllocation, values, values,
        continuation, some ⟨g.declaration.params.toList.filter fun p => !p.type.isVoid, g.code⟩,
        run reserved rootMemory targetLocals rootAllocation rootedAt.1 rootedAt.2, keeps,
        inPlaceOf R closedR, released, bigHeaders, others, scalarHeap,
        (fun on => closureNodes on g (inModule g gMember) baseContext_eq reserved rootMemory
          targetLocals rootAllocation),
        (fun _ => allocated),
        (fun on =>
          have ⟨recorded, accepted⟩ := jumpsReady g.declaration (inModule g gMember) on
          g.jumpStructuralPresent certified.clight.source.envelope.functionSection
            (g.sectionMember recorded baseContext_eq)
            (fun boxed => by
              have flag := Resolve.FunctionSection.boxedName
                (g.sectionMember recorded baseContext_eq).requireFunction_eq
              exact Bool.false_ne_true ((ordinary accepted boxed.1).symm.trans
                (flag.symm.trans boxed.2))) continuation),
        (fun _ _ argumentArray resultId =>
          g.restartAtOn_of_callsPre premiseJumps
            (premises := [WithCounts 0 good])
            (primitives := primitives.withPartialApply globals)
            (calls := R) (frameType := g.declaration.type)
            (returnType := g.declaration.type) (pre := fun _ _ _ => True)
            (fun _ _ _ held => held _ List.mem_cons_self)
            (fun name arguments state finalState result call _ shaped below same =>
              ((runs name arguments state finalState result call).1 g gMember same trivial).2
                reserved rootMemory shaped below same)
            (fun _ _ _ _ _ _ _ _ _ _ => ParametersShaped.unclaimed _ _ _ fun _ _ => rfl) rootedAt
            (fun extension related holds valueRelated =>
              ResultRelationAt.returned_iff.mpr
                ⟨_, _, rfl, _, extension, related, holds, valueRelated⟩)
            argumentArray resultId (fun _ _ _ _ _ _ => trivial))⟩) within closedR g.returnTypesReady rfl
    refine ⟨fun reserved rootMemory continuation targetLocals rootAllocation clightTail result
        bodyState rootedAt allocated _ =>
      located reserved rootMemory continuation targetLocals rootAllocation clightTail result
        bodyState rootedAt allocated,
      fun arguments state entryState result bodyState _ bound execution => ?_⟩
    intro d found named typedArguments function mappedFunction
    obtain rfl := unique d found _ (inModule g gMember) named
    obtain rfl := Option.some.inj (mappedFunction.symm.trans lookup)
    exact ClightCallRunBetween.entries_of_joinedRecursive_warm g
      (primitives := { primitives.withPartialApply globals with call := R })
      (pre := WithCounts 0 good) (post := WithCounts 0 good) (premise := WithCounts 0 good)
      (premises := [WithCounts 0 good]) (warm := warm)
      (invariant := some fun state =>
        CertiLean.Runtime.InPlaceAtWith fieldReads JoinEnv.empty state g.code)
      (fun reserved _ rootMemory _ valid callerWarm entryLocals allocated rootAllocation extension
          clightTail _ =>
        located reserved rootMemory .stop entryLocals rootAllocation clightTail _ _
          ⟨transport _ _ _ _ _ callerWarm extension
            (Memory.State.PreservesReservedBlocks.refl _ _), valid⟩ allocated)
      ((Source.bindParams_withCall R _ _ _).trans bound)
      (SourceStateTyped.of_bindParams g.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (fun _ _ _ relation _ =>
        entryInPlace (R := R) (inModule g gMember) g.value
          relation.sourceWellFormed.heapBelowNext
          ((Source.bindParams_withCall R _ _ _).trans bound))
      (fun _ _ _ _ _ relation holds extension preserved _ held => by
        rcases List.mem_singleton.mp held with rfl
        exact entryPremise bound relation holds extension preserved)
      execution (fun _ _ both => ⟨both.1, keeps.heap both.2 rfl⟩)
  have closedAt :
      ∀ name arguments state finalState result,
        (CertiLean.Runtime.Primitives.closeCallsAt globals P { primitives with call := calls }).call
            name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply globals)) P calls
            Source.Model.enter Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      called R' prim fun d found code value _ _ _ _ _ bound =>
        body d found code value _ _ _ _ _
          ((Source.bindParams_withCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply globals)) calls _ _
            _).symm.trans bound)
  intro arguments state entryState result bodyState typed bound execution
  have ran := knot _ _ _ _ _ (Source.closedCall_body member value
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (primitives.withPartialApply globals))
      (CertiLean.Runtime.Primitives.closeCallsAt globals P { primitives with call := calls }).call
      _ _ _).symm.trans bound)
    (Source.exec_mono closedAt execution))
  obtain ⟨g, gMember, rfl⟩ := covered declaration member
  exact (ran.1 g gMember rfl trivial).1 _ member rfl typed function mapped

/-- The ordinary route includes every standard table in the source call bound. -/
theorem BodyFrame.moduleCallRunFrom : type_of% (@BodyFrame.moduleCallRunWithTables true) :=
  @BodyFrame.moduleCallRunWithTables true

include named ordinary in
/-- **The members of a module on the counted route refine from every typed arguments.** Let `P` be a
module of distinct names (`unique`), each declaration of which has a callee whose body is
`RouteBodyReady` (`callees`) with the ground statics `pointers` and the once cells `cells`, with
self tail calls, and with join points at the declarations of `joins`, and whose bodies pass the
setter check and the deletion check (`inPlace`). Every declaration with join points is recorded and uses individual
parameters (`jumpsReady`, `ordinary`). Let `good` be a tie with the step law of the
route (`keeps`) that gives `ReleasedTie` and the headers of the big numbers at `drops = true`, the
tags of the other objects at `tags = true` and the scalar areas of the constructor objects at
`scalars = true`. At `closures = true` let it also give the closures of the heap, and let the
applications of `primitives` be runs of `lean_apply_n` in every root frame of `warm`
(`closureNodes`).

Let `warm` be a premise on the reserved blocks, the world and the memory of a caller that passes to
later worlds and to more reserved blocks (`transport`, `mono`), places the statics (in `callees`)
and fills the cells (`cellsWarm`), both with the values `values`, of the types of the cells
(`valueTyped`). Let `calls` be a table of calls within `primitives` with the calls of all tables of
standard externs (`within`), where the foreign calls have the answers `gives`, that keeps counted objects counted and constructors constructors
(`keepsInPlace`), whose calls of a name with a function are calls of the primitive relation `primary` (`prims`)
and of `primitives` (`rows`), which refine under `WithCounts 0 good` (`primitiveRuns`), whose calls
of the tables refine in the functions over the function table of the C file (`tables`), and whose
calls of the name of a static or a cell return its value
and keep the state (`staticReads`, `cellReads`); no declaration of `P` has such a name
(`undeclared`).

Then every terminating run of the body of a declaration of `P`, in the model of the closed calls
of `P` over `calls` with the partial applications at the arities `globals` (`closeCallsAt`), is a
`ClightCallRunAtWarm` of its function under `WithCounts 0 good` from the caller worlds of `warm`,
from the arguments of the parameters that are not void. There is no premise on the arguments but
their types, and none on `globals`: a body may partially apply functions that `P` does not
declare. -/
theorem RouteBodyReady.moduleCallRunFrom {gives : Source.Model.ForeignAnswers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {codes : Name → Value}
    {drops tags scalars closures : Bool} (keeps : KeepsRouteStep scalars projectionIds codes good)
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
    (scalarHeap :
      scalars = true → ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄, good allocation state memory →
          ScalarHeapReady allocation state memory)
    {globals : GlobalInfo} {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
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
      ∀ d ∈ P, ∃ callee : JoinedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
          (StaticValues.mk pointers values).PlacedAt callee.directContext program.input reserved
            allocation memory) ∧
        RouteBodyReady certified program runtime projectionIds P
          (primitives.withPartialApply globals) functions callee pointers cells true (joins d)
          drops tags scalars closures excluded checked JoinEnv.empty callee.code)
    (closureNodes :
      closures = true → ∀ callee : JoinedCallee program runtime, callee.declaration ∈ P →
        callee.baseContext = resolved.context runtimeBoundary →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
          (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation),
          ClosureNodes program runtime projectionIds callee.directContext codes
            primitives.applyClosure 0 good
            (RootFrame.WarmWithin warm reserved rootMemory callee.declaration.type targetLocals
              rootAllocation))
    (jumpsReady :
      ∀ d ∈ P, joins d = true →
        d ∈ resolved.internalized.declarations.toList ∧
          entry (resolved.context runtimeBoundary).closureMaxArgs d)
    (inPlace : CertiLean.Runtime.declsInPlaceWith fieldReads P = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (undeclared :
      ∀ d ∈ P, (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        ((primitives.withPartialApply globals).withTables gives).call name arguments state
          finalState result)
    (keepsInPlace :
      CertiLean.Runtime.Primitives.KeepsInPlace
        { primitives.withPartialApply globals with call := calls })
    (prims :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → calls name arguments state finalState result →
          primary name arguments state finalState result)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → calls name arguments state finalState result →
          primitives.call name arguments state finalState result)
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions
        primary)
    (tables :
      ∀ R : Source.CallRel (CertiLean.Runtime.model (primitives.withPartialApply globals)),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply globals))
            P calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ (directContext : Direct.Context) caller,
          directContext.functionInfo = (resolved.context runtimeBoundary).functionInfo →
          TablesRefineAt gives (WithCounts 0 good) program runtime projectionIds P
            (primitives.withPartialApply globals) directContext caller R excluded)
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
          (CertiLean.Runtime.Primitives.closeCallsAt globals P { primitives with call := calls }))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model
          (CertiLean.Runtime.Primitives.closeCallsAt globals P { primitives with call := calls }))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
        (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  refine BodyFrame.moduleCallRunFrom primary named entry ordinary (fieldReads := fieldReads) (checked := checked)
    (joins := joins) (excluded := excluded) (gives := gives) (primitives := primitives)
    (globals := globals) (functions := functions) keeps released bigHeaders others scalarHeap
    checkedProgramInput unique values transport mono valueTyped cellsWarm ?_ closureNodes jumpsReady
    inPlace notExtern undeclared within keepsInPlace prims rows primitiveRuns tables staticReads
    cellReads member value mapped
  intro d found
  obtain ⟨g, named, base, lookup, placed, ready⟩ := callees d found
  exact ⟨g, named, base, lookup, placed, fun frame => frame.ordinary ready⟩

end

/-- The recursive simulation with the ordinary Lean primitives at every mapped name. -/
theorem BodyFrame.moduleCallRunOnFor :
    type_of% (@BodyFrame.moduleCallRunFrom Source.Model.prims.call
      (fun _ _ _ _ _ step => Source.Model.Prim.mem_primNames step)) :=
  @BodyFrame.moduleCallRunFrom Source.Model.prims.call
    (fun _ _ _ _ _ step => Source.Model.Prim.mem_primNames step)

/-- The counted body rule with the ordinary Lean primitives at every mapped name. -/
theorem RouteBodyReady.moduleCallRunOnFor :
    type_of% (@RouteBodyReady.moduleCallRunFrom Source.Model.prims.call
      (fun _ _ _ _ _ step => Source.Model.Prim.mem_primNames step)) :=
  @RouteBodyReady.moduleCallRunFrom Source.Model.prims.call
    (fun _ _ _ _ _ step => Source.Model.Prim.mem_primNames step)

/-- The counted module rule specialized to members with at most `closureMaxArgs`
parameters at join points. -/
theorem RouteBodyReady.moduleCallRunOnWith :
    type_of% (@RouteBodyReady.moduleCallRunOnFor (fun n d => d.params.size ≤ n)
      (fun small wide => (Nat.not_lt.mpr small wide).elim)) :=
  @RouteBodyReady.moduleCallRunOnFor (fun n d => d.params.size ≤ n)
      (fun small wide => (Nat.not_lt.mpr small wide).elim)

open scoped CertiLean.Runtime.InPlaceAt

@[inherit_doc RouteBodyReady.moduleCallRunOnWith]
theorem RouteBodyReady.moduleCallRunOn : in_place_type% RouteBodyReady.moduleCallRunOnWith :=
  @RouteBodyReady.moduleCallRunOnWith false

end CertiLean.CompCert.V318.Concrete.Runtime
