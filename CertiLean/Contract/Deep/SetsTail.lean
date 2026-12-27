/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DropsTail
public import CertiLean.Contract.Deep.FieldsRun

/-!
# The counted claim of a self tail recursive body with checked drops at projected fields

`SelfTailCallee.deepSetsCallRefinesAt`: a self tail recursive body certified on the contract route
with count steps and checked drops refines in the model of the closed calls of its
one-declaration module under `WithCounts 0 good`, as a run of the C function from the arguments of
the parameters that are not void (`nonvoidEntries`), from arguments that are `State.DeepParams` at
a list of locals and depths of the body (`deepSetsArguments`): big numbers at depth `0`, objects
whose fields are such at depth `k + 1`. It is the instance at the module of one member of
`SelfTailCallee.deepSetsMembersCallRefinesAt`, the same for every member of a module of several
self tail recursive bodies, in the model of the closed calls of the module, from arguments at
`deepSetsArguments` of the module. That one is the instance at the calls of the primitives of
`SelfTailCallee.deepSetsMembersCallRefinesAtCalls`, the same over a table of calls within the
primitives with the `Nat` table, which is `SelfTailCallee.countedMembersCallRefinesAtCalls` at the
invariant `State.HeapBelowNext ∧ State.DeepBig` at each member, as
`MpzGhost.Framed.deepFieldsCallRun` is `MpzGhost.Framed.countedInvariantCallRun` there. They hold
for every program, and the last two for every module of such members.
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

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}

/--
**The counted claim of a module of self tail bodies with checked drops that project fields, over a
table of calls.** At the premises of `SelfTailCallee.deepSetsMembersCallRefinesAt` with the closed
calls of the module over a table `calls` in place of the calls of the primitives, when every call of
`calls` is a call of the primitives with the partial applications at the arities of the module or a
call of the `Nat` table (`within`, `Primitives.withNatCalls`), `calls` calls no member's name
(`primitiveCalls`) and keeps the big numbers and the heap fields (`callsKeep`), with the premises
`nats` and `rows` of `SelfTailCallee.countedMembersCallRefinesAtCalls`: every terminating run of the
body of a member in the model of the closed calls of the module over `calls`, from typed arguments
at `deepSetsArguments`, is a `ClightCallRunAt` of its generated function under `WithCounts 0 good`
from the entries of the arguments at the parameters that are not void (`nonvoidEntries`).

It is `SelfTailCallee.countedMembersCallRefinesAtCalls` at the precondition `deepSetsArguments` of
the module and, at each member `g`, the invariant `State.HeapBelowNext ∧ State.DeepBig (deep
g.callee.declaration g.callee.code)`, which `State.KeepsBigBelow.deepBig` (increments, stores and
checked drops) and `State.DeepBig.letPreserves` (the `let`s, over
`Primitives.KeepsBigFields.closedCall` at `calls`) keep, and which holds at the entry by
`State.heap_next_of_bindParams` and `State.DeepBig.of_enter_bindParams`. It holds for every
program, every module of such members and every such table `calls`.
-/
theorem SelfTailCallee.deepSetsMembersCallRefinesAtCalls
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
          (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)
          (primitives.withPartialApply (GlobalInfo.ofDecls
            (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)))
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
            (GlobalInfo.ofDecls
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration))).withNatCalls.call
          name arguments state finalState result)
    (primitiveCalls :
      ∀ g ∈ fs, ∀ arguments state finalState result,
        ¬ calls g.callee.declaration.name arguments state finalState result)
    (fieldsKeep : primitives.KeepsBigFields)
    (callsKeep :
      ∀ {name arguments} {state state' : CertiLean.Runtime.State} {result},
        calls name arguments state state' result →
          state.KeepsBigBelow state' ∧
            (state.HeapBelowNext → CertiLean.Runtime.FieldsKeptBelow state state'))
    {deep : Decl .impure → Code .impure → List (FVarId × Nat)}
    (decs :
      ∀ g ∈ fs, ∀ ⦃objectId : FVarId⦄, objectId ∈ countedDecIds g.callee.code →
        (objectId, 0) ∈ deep g.callee.declaration g.callee.code)
    (callsSets :
      ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃calls : CertiLean.Runtime.Primitives⦄ ⦃source : CertiLean.Runtime.State⦄
            ⦃values : List CertiLean.Runtime.Value⦄,
            source.DeepBig (deep g.callee.declaration g.callee.code) →
              EvalArgs (CertiLean.Runtime.model calls) source arguments.toList values →
                deepSetsArguments (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)
                  deep name values source)
    (deepLets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls
                (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration))))
            (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code,
            CertiLean.Runtime.DeepFieldLet
              { primitives.withPartialApply
                  (GlobalInfo.ofDecls
                    (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)) with
                call := R }
              (deep g.callee.declaration g.callee.code) declaration)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls
                (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration))))
            (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            CallsRefineOn
              (deepSetsArguments (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration) deep)
              (WithCounts 0 good) program runtime projectionIds
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration) (functions g)
              (fun name arguments state finalState result =>
                R name arguments state finalState result ∧
                  ∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name))
    (nats :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls
                (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration))))
            (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)
            calls Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ g ∈ fs,
            NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)
              (primitives.withPartialApply (GlobalInfo.ofDecls
                (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)))
              g.callee.directContext g.callee.lowered.function R)
    (rows :
      ∀ g ∈ fs, ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions g name = some function →
          (∀ d ∈ fs.map (·.callee.declaration), d.name ≠ name) →
            calls name arguments state finalState result →
              (primitives.withPartialApply (GlobalInfo.ofDecls
                (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration))).withArrayCalls.call
                name arguments state finalState result)
    (mapped :
      ∀ g ∈ fs, ∀ h ∈ fs, ∀ function, functions g h.callee.declaration.name = some function →
        function = h.callee.lowered.function) :
    ∀ g ∈ fs, ∀ (arguments : List CertiLean.Runtime.Value)
      (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
      (bodyState : CertiLean.Runtime.State),
      ParametersTyped g.callee.declaration.params.toList arguments →
      deepSetsArguments (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration) deep
        g.callee.declaration.name arguments state →
      bindParams
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)
              { primitives with call := calls }))
          g.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec
          (CertiLean.Runtime.model
            (CertiLean.Runtime.Primitives.closeCalls
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration)
              { primitives with call := calls }))
          .empty entryState g.callee.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds g.callee.lowered.function
        (GeneratedValueType · g.callee.declaration.type)
        (nonvoidEntries g.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  have free :
      ∀ d ∈ fs.map (·.callee.declaration), ∀ body, d.value = .code body →
        CertiLean.DelFree body ∧ CertiLean.SetFree body := by
    intro d member body value
    obtain ⟨g, gMember, rfl⟩ := List.mem_map.1 member
    have same := value.symm.trans g.callee.value
    injection same with same
    subst same
    exact ContractLine.checkCountedWith_free (line g gMember)
  have keepsBase :=
    primitivesKeep.withPartialApply
      (GlobalInfo.ofDecls (fs.map fun g : SelfTailCallee program runtime => g.callee.declaration))
  have fieldsBase :=
    fieldsKeep.withPartialApply
      (GlobalInfo.ofDecls (fs.map fun g : SelfTailCallee program runtime => g.callee.declaration))
  exact SelfTailCallee.countedMembersCallRefinesAtCalls (calls := calls)
    (pre := deepSetsArguments (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration) deep)
    fs unique checkedProgramInput baseContext_eq keeps ties jumps bodyReady line within
    primitiveCalls
    (invariant := fun g source => source.HeapBelowNext ∧
      source.DeepBig (deep g.callee.declaration g.callee.code))
    (fun g gMember => fun holds _ member => holds.2 (decs g gMember member))
    (fun _ _ => fun holds step => step.keepsBigBelow.deepBig (fun _ => step.fieldsKeptBelow) holds)
    (fun _ _ => fun holds set => set.keepsBigBelow.deepBig (fun _ => set.fieldsKeptBelow) holds)
    (fun _ _ => fun holds set => set.keepsBigBelow.deepBig (fun _ => set.fieldsKeptBelow) holds)
    (fun _ _ => fun holds decrement =>
      decrement.keepsBigBelow.deepBig (fun _ => decrement.fieldsKeptBelow) holds)
    (fun R closedR g member declaration declarationMember =>
      have kept := CertiLean.Runtime.Primitives.KeepsBigFields.closedCall keepsBase fieldsBase
        callsKeep free closedR
      CertiLean.Runtime.State.DeepBig.letPreserves kept.1 kept.2
        (deepLets R closedR g member declaration declarationMember))
    refined nats rows
    (fun g gMember _ member _ _ value_eq _ _ _ holds evaluated =>
      callsSets g gMember _ member _ _ value_eq holds.2 evaluated)
    (fun g member _ _ _ _ below sets bound =>
      ⟨fun address object lookup => by
          have entryHeap := CertiLean.Runtime.State.heap_next_of_bindParams bound
          rw [entryHeap.1] at lookup
          rw [entryHeap.2]
          exact below address object lookup,
        CertiLean.Runtime.State.DeepBig.of_enter_bindParams bound
          (sets _ (List.mem_map_of_mem member) rfl _ g.callee.value)⟩)
    mapped

/--
**The counted claim of a module of self tail bodies with checked drops that project fields, at
call tables.** At the premises of `SelfTailCallee.countedDropsMembersCallRefinesAt` with
primitives that also keep the heap fields (`fieldsKeep`) and, at each member `g`, a list
`deep g.callee.declaration g.callee.code` of locals and depths that has the locals that the
checked drops release at depth `0` (`decs`), `let`s that are `DeepFieldLet` at it under every call
relation `R` of closed calls of the module (`deepLets`) and the values of the arguments of each
call of the body in a state with `State.DeepBig` there that are `deepSetsArguments` of the module
(`callsSets`), with the calls of the names that no member has refining from the calls of
`deepSetsArguments` (`refined`): every terminating run of the body of a member in the model of
the closed calls of the module, from typed arguments at `deepSetsArguments`, is a
`ClightCallRunAt` of its generated function under `WithCounts 0 good` from the entries of the
arguments at the parameters that are not void (`nonvoidEntries`).

It is `SelfTailCallee.deepSetsMembersCallRefinesAtCalls` at the calls of the primitives with the
partial applications at the arities of the module, which keep the big numbers and the heap fields
(`Primitives.KeepsBig.withPartialApply`, `Primitives.KeepsBigFields.withPartialApply`) and at which
the `Nat` table has no call (`TableCallsRefineAt.of_closedCall`). It holds for every program and
every module of such members.
-/
theorem SelfTailCallee.deepSetsMembersCallRefinesAt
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
    (fieldsKeep : primitives.KeepsBigFields)
    {deep : Decl .impure → Code .impure → List (FVarId × Nat)}
    (decs :
      ∀ g ∈ fs, ∀ ⦃objectId : FVarId⦄, objectId ∈ countedDecIds g.callee.code →
        (objectId, 0) ∈ deep g.callee.declaration g.callee.code)
    (callsSets :
      ∀ g ∈ fs, ∀ declaration ∈ ContractLine.countedLets g.callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃calls : CertiLean.Runtime.Primitives⦄ ⦃source : CertiLean.Runtime.State⦄
            ⦃values : List CertiLean.Runtime.Value⦄,
            source.DeepBig (deep g.callee.declaration g.callee.code) →
              EvalArgs (CertiLean.Runtime.model calls) source arguments.toList values →
                deepSetsArguments (fs.map (·.callee.declaration)) deep name values source)
    (deepLets :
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
            CertiLean.Runtime.DeepFieldLet
              { primitives.withPartialApply (GlobalInfo.ofDecls (fs.map (·.callee.declaration))) with
                call := R }
              (deep g.callee.declaration g.callee.code) declaration)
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
            CallsRefineOn (deepSetsArguments (fs.map (·.callee.declaration)) deep) (WithCounts 0 good)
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
      deepSetsArguments (fs.map (·.callee.declaration)) deep g.callee.declaration.name arguments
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
  deepSetsMembersCallRefinesAtCalls fs unique checkedProgramInput baseContext_eq keeps ties jumps
    bodyReady line primitivesKeep (fun _ _ _ _ _ prim => Or.inl prim) primitiveCalls fieldsKeep
    (fun called => ⟨(primitivesKeep.withPartialApply _).call called,
      (fieldsKeep.withPartialApply _).call called⟩)
    decs callsSets deepLets refined
    (fun _ closedR _ _ =>
      TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table) (fun _ _ _ _ _ => id)
        closedR)
    (fun _ _ _ _ _ _ _ _ _ _ called => Or.inl called) mapped

/--
**The counted claim of a self tail recursive body with checked drops that projects fields, at a
call table.** At the premises of `SelfTailCallee.countedDropsCallRefinesAt` with primitives that
also keep the heap fields (`fieldsKeep`), a list `deep f.callee.declaration f.callee.code` of
locals and depths of the body that has the locals that the checked drops release at depth `0`
(`decs`), `let`s that are `DeepFieldLet` at it under every call relation `R` of closed calls
(`deepLets`), the values of the arguments of each call of the body in a state with `State.DeepBig`
there that are `deepSetsArguments [f.callee.declaration] deep` (`callsSets`) and calls that refine
from the calls of `deepSetsArguments` (`refined`): every terminating run of the body in the model of
the closed calls, from typed arguments at `deepSetsArguments [f.callee.declaration] deep`, is a
`ClightCallRunAt` of the generated function under `WithCounts 0 good` from the entries of the
arguments at the parameters that are not void (`nonvoidEntries`).

It is `SelfTailCallee.deepSetsMembersCallRefinesAt` at the one member `[f]`: the map maps the
name of no member (`unmapped`), and the calls of the other names refine by `refined`. It holds for
every program and every `deep`.
-/
theorem SelfTailCallee.deepSetsCallRefinesAt (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (jumps : KeepsJump good) {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) functions
        f.callee true [] [] true drops f.callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked f.callee.code = true)
    (primitivesKeep : primitives.KeepsBig) (fieldsKeep : primitives.KeepsBigFields)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    {deep : Decl .impure → Code .impure → List (FVarId × Nat)}
    (decs :
      ∀ ⦃objectId : FVarId⦄, objectId ∈ countedDecIds f.callee.code →
        (objectId, 0) ∈ deep f.callee.declaration f.callee.code)
    (callsSets :
      ∀ declaration ∈ ContractLine.countedLets f.callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃calls : CertiLean.Runtime.Primitives⦄ ⦃source : CertiLean.Runtime.State⦄
            ⦃values : List CertiLean.Runtime.Value⦄,
            source.DeepBig (deep f.callee.declaration f.callee.code) →
              EvalArgs (CertiLean.Runtime.model calls) source arguments.toList values →
                deepSetsArguments [f.callee.declaration] deep name values source)
    (deepLets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ declaration ∈ ContractLine.countedLets f.callee.code,
            CertiLean.Runtime.DeepFieldLet
              { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
                call := R }
              (deep f.callee.declaration f.callee.code) declaration)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CallsRefineOn (deepSetsArguments [f.callee.declaration] deep) (WithCounts 0 good)
            program runtime projectionIds [f.callee.declaration] functions R)
    (unmapped : functions f.callee.declaration.name = none) :
    ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
      (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
      ParametersTyped f.callee.declaration.params.toList arguments →
      deepSetsArguments [f.callee.declaration] deep f.callee.declaration.name arguments state →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls [f.callee.declaration]))
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls [f.callee.declaration])) .empty
          entryState f.callee.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds f.callee.lowered.function
        (GeneratedValueType · f.callee.declaration.type)
        (nonvoidEntries f.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
  have single : ∀ {g}, g ∈ [f] → g = f := fun member => List.mem_singleton.1 member
  deepSetsMembersCallRefinesAt [f]
    (fun _ member _ gMember _ => by rw [List.mem_singleton.1 member, single gMember])
    checkedProgramInput (fun _ member => by obtain rfl := single member; exact baseContext_eq)
    keeps ties jumps (functions := fun _ => functions) (drops := fun _ => drops)
    (fun _ member => by obtain rfl := single member; exact bodyReady)
    (checked := fun _ => checked) (excluded := fun _ => excluded)
    (fun _ member => by obtain rfl := single member; exact line) primitivesKeep
    (fun _ member => by obtain rfl := single member; exact primitiveCalls) fieldsKeep
    (fun _ member => by obtain rfl := single member; exact decs)
    (fun _ member => by obtain rfl := single member; exact callsSets)
    (fun R closedR _ member => by obtain rfl := single member; exact deepLets R closedR)
    (fun R closedR _ _ name arguments state finalState result typed =>
      refined R closedR name arguments state finalState result ⟨typed.1, typed.2.1⟩)
    (fun _ _ _ hMember _ mapped => by
      obtain rfl := single hMember
      exact nomatch unmapped.symm.trans mapped)
    f List.mem_cons_self

end CertiLean.CompCert.V318.Concrete.Runtime
