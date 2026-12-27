/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.World
public import CertiLean.Simulation.Concrete.Data.GeneratedClosures
public import CertiLean.Tactic.Certify.Route.Ready

/-!
# At nesting depth 0 no closure is applied

`RouteForeignClosures` asks that the calls of one relation are runs of C functions at every nesting
depth, so also at depth 0. This module proves that the function of a closure cannot meet it when its
own body begins with an application, which is why the claims take one relation for each depth
(`RouteForeignClosuresAt`).

* `firstCall?`: the function expression of the call that the run of a statement begins with, and
  `Calls.not_returning`: a run that begins with a call of a function without a step does not return;
* `WithoutApply`: a base runtime has no rule for `lean_apply_n`. The runtimes of the claims have none
  (`headerRouteBase_not_apply`, `headerRouteBaseAt_not_apply`);
* `AppliesFirst`: the body of a C function begins with a call of `lean_apply_n`;
  `AppliesFirst.not_returning`: at depth 0 no call of such a function returns;
* `AppliesFirst.not_foreignClosures`: a relation with a call of such a function from a state that
  some memory holds does not meet `RouteForeignClosures`. `World.not_foreignClosures` is the case
  of a function of a world, whose calls meet `RouteForeignClosuresAt` at every depth
  (`World.closuresRun`).

The results hold for every program (compiler IR → C refinement). A body that applies a closure after another
step is not covered: `AppliesFirst` looks at the first call only.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

/-- The function expression of the call that the run of a statement begins with, through labels,
sequences and `skip`; none when it begins with anything else. -/
def firstCall? : Clight.Statement → Option Clight.Expr
  | .call _ function _ => some function
  | .label _ body => firstCall? body
  | .sequence .skip second => firstCall? second
  | .sequence first _ => firstCall? first
  | _ => none

/-- The first call of a sequence is the one of its second statement after a `skip`, or the one of
its first statement. -/
theorem firstCall?_sequence {first second : Clight.Statement} {callee : Clight.Expr}
    (found : firstCall? (.sequence first second) = some callee) :
    first = .skip ∧ firstCall? second = some callee ∨ firstCall? first = some callee := by
  cases first with
  | skip => exact .inl ⟨rfl, found⟩
  | _ => exact .inr found

/-- The first call of a statement with other local names is the one of the statement, renamed. -/
theorem firstCall?_renameLocals (names : Clight.Renaming) (statement : Clight.Statement) :
    firstCall? (statement.renameLocals names) =
      (firstCall? statement).map (Clight.Expr.renameLocals names) := by
  fun_induction firstCall? statement with
  | case1 => rfl
  | case2 _ body ih => exact ih
  | case3 second ih => exact ih
  | case4 first second notSkip ih =>
      cases first with
      | skip => exact (notSkip rfl).elim
      | _ => exact ih
  | case5 statement => cases statement <;> first | rfl | (exfalso; simp_all)

/-- The states of a run that begins with the call of `callee`, up to the call: the statement, the
`skip` before it, and the call of a function of `called`. -/
inductive Calls (model : Model) (callee : Clight.Expr) (called : Clight.Fundef → Prop)
    (locals : LocalEnvironment model) : State model → Prop
  | statement {function statement continuation temps memory}
      (first : firstCall? statement = some callee) :
      Calls model callee called locals
        (.executing function statement continuation locals temps memory)
  | skip {function statement continuation temps memory}
      (first : firstCall? statement = some callee) :
      Calls model callee called locals
        (.executing function .skip (.sequence statement continuation) locals temps memory)
  | calling {function arguments continuation memory} (found : called function) :
      Calls model callee called locals (.calling function arguments continuation memory)

/-- **A run that begins with a call of a function that has no step stays at this call**, so it does
not return. The function expression evaluates to functions of `called` only (`finds`), and the call
of such a function has no step (`stuck`). -/
theorem Calls.not_returning {model : Model} {functionEntry : FunctionEntry model}
    {callee : Clight.Expr} {called : Clight.Fundef → Prop} {locals : LocalEnvironment model}
    (finds :
      ∀ {temps memory value function}, EvalExpr model locals temps memory callee value →
        model.findFunction value = some function → called function)
    (stuck :
      ∀ {function arguments continuation memory trace state}, called function →
        ¬ Step model functionEntry (.calling function arguments continuation memory) trace state)
    {source target : State model} {traces : List model.Trace}
    (run : Steps model functionEntry source traces target)
    (begins : Calls model callee called locals source) :
    Calls model callee called locals target := by
  induction run with
  | refl => exact begins
  | cons step _ ih =>
    refine ih ?_
    cases begins with
    | calling found => exact (stuck found step).elim
    | skip first =>
      cases step with
      | skipSequence => exact .statement first
      | skipCall isCall => cases isCall
    | statement first =>
      cases step with
      | call _ evaluated _ find _ =>
        cases first
        exact .calling (finds evaluated find)
      | sequence =>
        rcases firstCall?_sequence first with ⟨rfl, first⟩ | first
        · exact .skip first
        · exact .statement first
      | label => exact .statement first
      | _ => cases first

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer (ApplyPayload applyExternal)
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Runtime.Header.Inline (ExternalTarget)

/-! ## The base runtime has no rule for `lean_apply_n` -/

/-- The external function is an `EF_external` whose name begins with `lean_apply_`. -/
def namesApply : Clight.ExternalFunction → Bool
  | .external name _ => name.toList.take 11 == "lean_apply_".toList
  | _ => false

/-- The names of the external functions `lean_apply_n` begin with `lean_apply_`: the kernel
evaluates the 16 arities. -/
theorem namesApply_of_payload {external : Clight.ExternalFunction}
    (payload : ApplyPayload external) : namesApply external = true := by
  obtain ⟨arity, rfl⟩ := payload
  have all : ∀ value : Fin (RuntimeHeaderClight.closureMaxArgs + 1), ∀ (positive : 0 < value.val)
      (bounded : value.val ≤ RuntimeHeaderClight.closureMaxArgs),
      namesApply (applyExternal LP64ClightContext.context ⟨value.val, positive, bounded⟩) =
        true := by
    decide +kernel
  exact all ⟨arity.value, Nat.lt_succ_of_le arity.bounded⟩ arity.positive arity.bounded

/-- Contracts whose names do not begin with `lean_apply_` have no rule for `lean_apply_n`. -/
theorem contracts_not_apply {entries : List Contract.Entry}
    (names : entries.all (fun entry => !namesApply entry.external) = true) {ghost : MpzGhost}
    {base : Runtime.Interface} {external : Clight.ExternalFunction}
    {arguments : List Concrete.Value} {memory finalMemory : Memory.State} {trace : base.Trace}
    {result : Concrete.Value} (payload : ApplyPayload external) :
    ¬ ContractLayer.Call entries ghost base external arguments memory trace result
      finalMemory := by
  rintro ⟨member, external_eq, -, -⟩
  have other := List.all_eq_true.mp names _ member
  rw [← external_eq, namesApply_of_payload payload] at other
  cases other

/-- The contracts of the tables of standard externs have no rule for `lean_apply_n`. -/
theorem routeTableEntries_not_apply {gives : Source.Model.ForeignAnswers} {ghost : MpzGhost}
    {base : Runtime.Interface} {external : Clight.ExternalFunction}
    {arguments : List Concrete.Value} {memory finalMemory : Memory.State} {trace : base.Trace}
    {result : Concrete.Value} (payload : ApplyPayload external) :
    ¬ ContractLayer.Call (routeTableEntries gives) ghost base external arguments memory trace result
      finalMemory := by
  have names : ((routeTableEntries .none).map (·.external)).all
      (fun external => !namesApply external) = true := by decide +kernel
  rw [← map_external_routeTableEntries gives, List.all_map] at names
  exact contracts_not_apply names payload

/-- **No layer of the base runtime of the counted route has a rule for `lean_apply_n`**: neither the
data layers nor the contracts, with those of the tables of standard externs when `externs` has them. -/
theorem routeBase_not_apply {externs : Source.Model.Externs} {program : CheckedProgram}
    {ghost : MpzGhost}
    {external : Clight.ExternalFunction} {arguments : List Concrete.Value}
    {memory finalMemory : Memory.State} {trace} {result : Concrete.Value}
    (payload : ApplyPayload external) :
    ¬ (contractArrayRuntimeOver (externBase externs (routeBase program) ghost) ghost).externalCall
      external arguments memory trace result finalMemory := by
  have data : ∀ {trace}, ¬ (routeBase program ghost).externalCall external arguments memory trace
      result finalMemory := by
    rintro _ (call | call)
    · exact GeneratedRuntime.apply_not_call (base := Runtime.Interface.empty) (fun _ => id) payload
        call
    · exact contracts_not_apply (by decide +kernel) payload call
  cases externs
  · rintro (call | call)
    · exact data call
    · exact contracts_not_apply (by decide +kernel) payload call
  · rintro ((call | call) | call)
    · exact data call
    · exact routeTableEntries_not_apply payload call
    · exact contracts_not_apply (by decide +kernel) payload call

/-- A base runtime without a rule for `lean_apply_n`. The layers of the claims and the contracts of the functions for
numbers are for other functions (`headerRouteBase_not_apply`, `headerRouteBaseAt_not_apply`), and a real base runtime has
these rules only over itself (`nestedRouteBase`). -/
def WithoutApply (base : MpzGhost → Runtime.Interface) : Prop :=
  ∀ ⦃ghost : MpzGhost⦄ ⦃external : Clight.ExternalFunction⦄, ApplyPayload external →
    ∀ ⦃arguments : List Concrete.Value⦄ ⦃memory finalMemory : Memory.State⦄ ⦃trace⦄ ⦃result : Concrete.Value⦄,
      ¬ (base ghost).externalCall external arguments memory trace result finalMemory

/-- The runtime with every outcome of all contracts is one. -/
theorem headerRouteBase_not_apply (externs : Source.Model.Externs) (program : CheckedProgram) :
    WithoutApply (headerRouteBase externs program) :=
  fun _ _ payload _ _ _ _ _ => routeBase_not_apply payload

/-- So is the runtime with the contracts `asked` for numbers and no other ones, when none of these is for a
function `lean_apply_n`. -/
theorem headerRouteBaseAt_not_apply {asked : List Contract.Entry}
    (apart : (asked.all fun entry => !namesApply entry.external) = true)
    (externs : Source.Model.Externs) (program : CheckedProgram) :
    WithoutApply (headerRouteBaseAt asked externs program) := by
  intro ghost external payload arguments memory finalMemory trace result
  cases externs
  · rintro (call | call)
    · exact GeneratedRuntime.apply_not_call (base := Runtime.Interface.empty) (fun _ => id) payload
        call
    · exact contracts_not_apply apart payload call
  · rintro ((call | call) | call)
    · exact GeneratedRuntime.apply_not_call (base := Runtime.Interface.empty) (fun _ => id) payload
        call
    · exact routeTableEntries_not_apply payload call
    · exact contracts_not_apply (by rw [askedEntries, List.all_append, apart, Bool.and_true]; decide +kernel)
        payload call

/-! ## Functions that begin with an application -/

/-- **The body of the C function `function` begins with a call of `lean_apply_n`**
(`ClightSemantics.firstCall?`), which `program` declares as the external function of `lean.h` and
no parameter or local of `function` hides (`ExternalTarget`). -/
def AppliesFirst (program : CheckedProgram) (function : Clight.Function) : Prop :=
  ∃ identifier external argumentTypes resultType convention,
    ExternalTarget program function identifier external argumentTypes resultType convention ∧
      ApplyPayload external ∧
        ClightSemantics.firstCall? function.body =
          some (.variable identifier (.function argumentTypes resultType convention))

/-- A function that begins with an application does so with other local names, which are not the name
of a definition of the program. -/
theorem AppliesFirst.renameLocals {program : CheckedProgram} {function : Clight.Function}
    (applies : AppliesFirst program function) {names : Clight.Renaming}
    (fixed : names.Fixes program.input) : AppliesFirst program (function.renameLocals names) := by
  obtain ⟨identifier, external, argumentTypes, resultType, convention, target, payload, first⟩ :=
    applies
  have same : names.to identifier = identifier := fixed _ target.member
  refine ⟨identifier, external, argumentTypes, resultType, convention,
    { target with absent := fun listed => target.absent ?_ }, payload, ?_⟩
  · have listed : identifier ∈ ((function.parameters ++ function.variables).map Prod.fst).map
        names.to := by
      rw [← Clight.renameDeclarations_names, ← Clight.renameDeclarations_append]
      exact listed
    obtain ⟨original, present, equal⟩ := List.mem_map.mp listed
    rwa [names.to_inj.mp (equal.trans same.symm)] at present
  · show ClightSemantics.firstCall? (function.body.renameLocals names) = _
    rw [ClightSemantics.firstCall?_renameLocals, first]
    simp only [Option.map, Clight.Expr.renameLocals, same]

/-- **At nesting depth 0 no call of a function that begins with an application returns**, at every base runtime
without a rule for `lean_apply_n` (`WithoutApply`). -/
theorem AppliesFirst.not_returning {program : CheckedProgram} {function : Clight.Function}
    (applies : AppliesFirst program function) {base : MpzGhost → Runtime.Interface}
    (apart : WithoutApply base) {ghost : MpzGhost}
    {arguments : List Concrete.Value}
    {memory finalMemory : Memory.State} {continuation finalContinuation} {traces}
    {result : Concrete.Value} :
    ¬ ClightSemantics.Steps
      (clightModel program (base ghost))
      (ClightSemantics.FunctionEntry1
        (clightModel program (base ghost))
        (allocator program (base ghost)))
      (.calling (.internal function) arguments continuation memory) traces
      (.returning result finalContinuation finalMemory) := by
  obtain ⟨identifier, external, argumentTypes, resultType, convention, target, payload, first⟩ :=
    applies
  intro run
  cases run with
  | cons step rest =>
    cases step with
    | internalFunction entry =>
      have ended := ClightSemantics.Calls.not_returning
        (called := fun called => called = .external external argumentTypes resultType convention)
        (fun {temps memory value called} evaluated found => ?_)
        (fun same step => by
          subst same
          cases step with
          | externalFunction call => exact apart payload call)
        rest (.statement first)
      · cases ended
      · have laws := (Laws.globalEnvironmentAtEveryMemory program
          (base ghost)).atMemory memory
        have resolution := laws.functionDefinitionResolution target.namesNodup identifier _
          target.member
        cases evaluated with
        | lvalue location dereference =>
          cases location with
          | «local» lookup => rw [entry.localAbsent target.absent] at lookup; cases lookup
          | global _ symbol =>
            cases resolution.symbol.symm.trans symbol
            cases dereference
            exact Option.some.inj
              (found.symm.trans ((laws.findFunctionAtZero _).trans resolution.functionPointer))

/-- **A relation with a call of a function that begins with an application does not meet
`RouteForeignClosures`**, when the call starts in a state that some memory holds under the counts and
the tie of the route (`ready`) with some C arguments (`related`): at depth 0 the C function of the
called name does not return. -/
theorem AppliesFirst.not_foreignClosures {need : RouteConfig}
    (tied : (need.drops || need.closures) = true) {base : MpzGhost → Runtime.Interface}
    (apart : WithoutApply base) {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {codes : Name → Concrete.Value}
    {built : List Name} {call : SourceCalls} {name : Name} {arguments : List SourceValue}
    {state finalState : CertiLean.Runtime.State} {result : SourceValue}
    (outside : name ∉ built) (called : call name arguments state finalState result)
    {function : Clight.Function}
    (found :
      (clightModel program Runtime.Interface.empty).findFunction (codes name) =
        some (.internal function))
    (applies : AppliesFirst program function) {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap} {allocation : BlockAllocation} {memory : Memory.State}
    (ready :
      TieReady projectionIds
        (RouteTie need codes (RouteStrings program) (MpzGhost.withMalloc entry entryHeap).headed
          entry)
        allocation state memory)
    {values : List Concrete.Value} (related : allocation.ArgumentsRelation arguments values) :
    ¬ RouteForeignClosures need base program projectionIds codes built call := by
  intro foreign
  obtain ⟨other, otherFound, -, run⟩ :=
    foreign.runs entry entryHeap 0 name arguments state finalState result ⟨outside, called⟩
  cases (Option.some.inj (found.symm.trans otherFound) : Clight.Fundef.internal function = _)
  obtain ⟨_, _, _, _, steps, -⟩ := run (fun _ => False) allocation memory values ready.1 ready.2.1
    (ready.2.2.closureHeap tied) (by simpa using ready.2.2) nofun related
  exact applies.not_returning apart steps

/-- **The premise at one relation for all depths fails for a world with a function that begins with
an application**: a relation with one call of this function, from a state that some memory holds, does
not meet `RouteForeignClosures`. The calls of the world at each depth meet
`RouteForeignClosuresAt` (`World.closuresRun`). -/
theorem World.not_foreignClosures {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    (apart : WithoutApply base) {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} (w : World need base program projectionIds)
    {f : RouteFunction}
    (member : w.functions f) (applies : AppliesFirst program f.function)
    {codes : Name → Concrete.Value} (named : CodePointers program f.context codes)
    {built : List Name} (outside : f.declaration.name ∉ built) {call : SourceCalls}
    {arguments : List SourceValue} {state finalState : CertiLean.Runtime.State}
    {result : SourceValue} (called : call f.declaration.name arguments state finalState result)
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap} {allocation : BlockAllocation}
    {memory : Memory.State}
    (ready :
      TieReady projectionIds
        (RouteTie need codes (RouteStrings program) (MpzGhost.withMalloc entry entryHeap).headed
          entry)
        allocation state memory)
    {values : List Concrete.Value} (related : allocation.ArgumentsRelation arguments values) :
    ¬ RouteForeignClosures need base program projectionIds codes built call :=
  have ⟨_, fixed, code⟩ := (w.certified member).closureCode codes named
  (applies.renameLocals fixed).not_foreignClosures w.tied apart outside called code.found ready related

end CertiLean.EndToEnd
