/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Module
public import CertiLean.Source.Ownership.Within

import all Lean.Compiler.LCNF.Basic

/-!
# Runs that stay in what they reach

A run over one set of primitives is a run over another one when they agree on the part of the heap
that the run can reach (`State.Within`).

* `paps code`: the functions that `code` partially applies, `modulePaps P` those of a module;
* `Primitives.StepsWithin p q S N`: every step of `p` from a state within `S` and `N`, at values in
  `S`, is a step of `q`, stays within `S` and `N` and has a result in `S`. A partial application has
  to be of a function of `N`;
* `Exec.within`: then **every run of `p` from a state within `S` and `N` is a run of `q`** with the
  same result, which is in `S`, and ends within `S` and `N`, when the code partially applies only
  functions of `N`;
* `Primitives.StepsWithin.withWarmCells`, `.closeCallsAt`: the property passes to the warm reads of
  closed terms with values in `S` and to the closed calls of a module that partially applies only
  functions of `N`.

All results hold for all primitives, modules, codes and runs. They are about the source model alone.
-/

@[expose] public section

namespace CertiLean

open Lean Lean.Compiler.LCNF

/-! ## The functions that a body partially applies -/

mutual
/-- The functions that `code` partially applies (`pap`), in its join points and alternatives too, in
order, with repetitions. -/
def paps : Code .impure → List Name
  | .let d k => (match d.value with | .pap function _ => [function] | _ => []) ++ paps k
  | .fun _ _ _ => []
  | .jp d k => papsFunDecl d ++ paps k
  | .jmp _ _ => []
  | .cases cs => papsCases cs
  | .return _ => []
  | .unreach _ => []
  | .oset _ _ _ k _ => paps k
  | .uset _ _ _ k _ => paps k
  | .sset _ _ _ _ _ k _ => paps k
  | .setTag _ _ k _ => paps k
  | .inc _ _ _ _ k _ => paps k
  | .dec _ _ _ _ _ k _ => paps k
  | .del _ k _ => paps k
  termination_by structural c => c
/-- `paps` of the body of a join point. -/
def papsFunDecl : FunDecl .impure → List Name
  | .mk _ _ _ _ body => paps body
  termination_by structural d => d
/-- `paps` of the alternatives of a `cases`. -/
def papsCases : Cases .impure → List Name
  | .mk _ _ _ alts => papsAlts alts
  termination_by structural cs => cs
/-- `paps` of an array of alternatives. -/
def papsAlts : Array (Alt .impure) → List Name
  | ⟨alts⟩ => papsAltList alts
  termination_by structural alts => alts
/-- `paps` of a list of alternatives. -/
def papsAltList : List (Alt .impure) → List Name
  | [] => []
  | a :: alts => papsAlt a ++ papsAltList alts
  termination_by structural alts => alts
/-- `paps` of an alternative. -/
def papsAlt : Alt .impure → List Name
  | .alt _ _ k _ => paps k
  | .ctorAlt _ k _ => paps k
  | .default k => paps k
  termination_by structural a => a
end

/-- The functions that the bodies of the declarations `P` partially apply. -/
def modulePaps (P : List (Decl .impure)) : List Name :=
  P.flatMap fun declaration => match declaration.value with
    | .code code => paps code
    | .extern _ => []

/-- The partial applications of a body are among those of its module. -/
theorem mem_modulePaps {P : List (Decl .impure)} {declaration : Decl .impure}
    (declared : declaration ∈ P) {code : Code .impure} (value : declaration.value = .code code)
    {name : Name} (applied : name ∈ paps code) : name ∈ modulePaps P :=
  List.mem_flatMap.mpr ⟨declaration, declared, by rw [value]; exact applied⟩

/-- The partial applications of a join point are those of its body. -/
theorem papsFunDecl_eq (declaration : FunDecl .impure) :
    papsFunDecl declaration = paps declaration.value := by
  cases declaration
  rfl

/-- The partial applications of an alternative of a list are among those of the list. -/
theorem mem_papsAltList {alternatives : List (Alt .impure)} {alternative : Alt .impure}
    (member : alternative ∈ alternatives) {name : Name}
    (applied : name ∈ paps alternative.getCode) : name ∈ papsAltList alternatives := by
  induction alternatives with
  | nil => cases member
  | cons first rest ih =>
      rw [papsAltList, List.mem_append]
      rcases List.mem_cons.mp member with rfl | member
      · exact .inl (by cases alternative <;> exact applied)
      · exact .inr (ih member)

/-- The partial applications of the alternative that a `cases` selects are among those of the
`cases`. -/
theorem mem_papsCases {cases : Cases .impure} {tag : Nat} {body : Code .impure}
    (selected : selectAlt? tag cases.alts.toList = some body) {name : Name}
    (applied : name ∈ paps body) : name ∈ papsCases cases := by
  obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selected
  rcases cases with ⟨_, _, _, ⟨alternatives⟩⟩
  exact mem_papsAltList member applied

/-- `joins.PapsIn N`: the join points of `joins` partially apply only functions of `N`. -/
def JoinEnv.PapsIn (joins : JoinEnv) (N : Name → Prop) : Prop :=
  ∀ ⦃fvarId : FVarId⦄ ⦃declaration : FunDecl .impure⦄, joins fvarId = some declaration →
    ∀ name ∈ paps declaration.value, N name

/-- A join point that partially applies only functions of `N` is added. -/
theorem JoinEnv.PapsIn.insert {joins : JoinEnv} {N : Name → Prop} (named : joins.PapsIn N)
    {declaration : FunDecl .impure} (body : ∀ name ∈ paps declaration.value, N name) :
    (joins.insert declaration).PapsIn N := by
  intro fvarId found lookup
  simp only [JoinEnv.insert] at lookup
  split at lookup
  · cases lookup
    exact body
  · exact named lookup

/-- There is no join point in the empty environment. -/
theorem JoinEnv.papsIn_empty (N : Name → Prop) : JoinEnv.empty.PapsIn N := nofun

end CertiLean

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- A result of a run over the primitives `p`, read over `q`: the two models share values and
states. -/
def _root_.CertiLean.ExecResult.over {p : Primitives} (q : Primitives) :
    ExecResult (model p) → ExecResult (model q)
  | .returned value state => .returned value state
  | .unreachable state => .unreachable state

/-- **`p.StepsWithin q S N`**: every step of `p` from a state within `S` and `N` at values in `S` is
a step of `q`, ends within `S` and `N`, and has a result in `S`. For a partial application this is
asked for functions of `N` only. The two read scalars and tags alike. -/
structure Primitives.StepsWithin (p q : Primitives) (S : Address → Prop) (N : Name → Prop) :
    Prop where
  byteOrder : q.byteOrder = p.byteOrder
  smallTags : q.smallTags = p.smallTags
  literal : ∀ {literal : LitValue} {state later : State} {result : Value},
    p.literal literal state later result → state.Within S N →
      q.literal literal state later result ∧ later.Within S N ∧ result.In S
  call : ∀ {function : Name} {values : List Value} {state later : State} {result : Value},
    p.call function values state later result → state.Within S N → (∀ value ∈ values, value.In S) →
      q.call function values state later result ∧ later.Within S N ∧ result.In S
  partialApply : ∀ {function : Name} {values : List Value} {state later : State} {result : Value},
    p.partialApply function values state later result → N function → state.Within S N →
      (∀ value ∈ values, value.In S) →
        q.partialApply function values state later result ∧ later.Within S N ∧ result.In S
  applyClosure : ∀ {closure : Value} {values : List Value} {state later : State} {result : Value},
    p.applyClosure closure values state later result → state.Within S N → closure.In S →
      (∀ value ∈ values, value.In S) →
        q.applyClosure closure values state later result ∧ later.Within S N ∧ result.In S
  reset : ∀ {objects : Nat} {object : Value} {state later : State} {result : Value},
    p.reset objects object state later result → state.Within S N → object.In S →
      q.reset objects object state later result ∧ later.Within S N ∧ result.In S
  reuse : ∀ {token : Value} {info : CtorInfo} {update : Bool} {values : List Value}
    {state later : State} {result : Value},
    p.reuse token info update values state later result → state.Within S N → token.In S →
      (∀ value ∈ values, value.In S) →
        q.reuse token info update values state later result ∧ later.Within S N ∧ result.In S
  box : ∀ {type : Expr} {value : Value} {state later : State} {result : Value},
    p.box type value state later result → state.Within S N → value.In S →
      q.box type value state later result ∧ later.Within S N ∧ result.In S
  unbox : ∀ {type : Expr} {value : Value} {state later : State} {result : Value},
    p.unbox type value state later result → state.Within S N → value.In S →
      q.unbox type value state later result ∧ later.Within S N ∧ result.In S
  decrement : ∀ {value : Value} {count : Nat} {check persistent : Bool} {objects : Option Nat}
    {state later : State},
    p.decrement value count check persistent objects state later → state.Within S N →
      q.decrement value count check persistent objects state later ∧ later.Within S N
  delete : ∀ {value : Value} {state later : State},
    p.delete value state later → state.Within S N → q.delete value state later ∧ later.Within S N

section Runs

variable {p q : Primitives} {S : Address → Prop} {N : Name → Prop}

/-- An argument of a run is a local, which is in `S`, or erased, and it does not depend on the
primitives. -/
theorem EvalArg.within {state : (model p).State} {argument : Arg .impure}
    {value : (model p).Value}
    (evaluation : EvalArg (model p) state argument value) (within : State.Within S N state) :
    EvalArg (model q) state argument value ∧ Value.In S value := by
  cases evaluation with
  | erased => exact ⟨.erased, trivial⟩
  | fvar read => exact ⟨.fvar read, within.locals read⟩

/-- The arguments of a run are in `S` and do not depend on the primitives. -/
theorem EvalArgs.within {state : (model p).State} {arguments : List (Arg .impure)}
    {values : List (model p).Value}
    (evaluation : EvalArgs (model p) state arguments values) (within : State.Within S N state) :
    EvalArgs (model q) state arguments values ∧ ∀ value ∈ values, Value.In S value := by
  induction evaluation with
  | nil => exact ⟨.nil, nofun⟩
  | cons first _ ih =>
      have first := EvalArg.within (q := q) first within
      exact ⟨.cons first.1 ih.1, List.forall_mem_cons.mpr ⟨first.2, ih.2⟩⟩

/-- The binding of parameters to values in `S` stays within `S` and `N` and does not depend on the
primitives. -/
theorem bindParams_within {parameters : List (Param .impure)} {values : List Value}
    {state bound : State} (binding : bindParams (model p) parameters values state = some bound)
    (within : state.Within S N) (held : ∀ value ∈ values, value.In S) :
    bindParams (model q) parameters values state = some bound ∧ bound.Within S N := by
  induction parameters generalizing values state with
  | nil =>
      cases values with
      | nil =>
          cases binding
          exact ⟨rfl, within⟩
      | cons => cases binding
  | cons parameter parameters ih =>
      cases values with
      | nil => cases binding
      | cons value values =>
          have held := List.forall_mem_cons.mp held
          exact ih binding (within.write parameter.fvarId held.1) held.2

/-- **A `let` of `p` from a state within `S` and `N` is a `let` of `q`**, stays within `S` and `N`
and has a value in `S`. -/
theorem EvalLet.within (steps : p.StepsWithin q S N) {state later : (model p).State} {type : Expr}
    {value : LetValue .impure} {result : (model p).Value}
    (evaluation : EvalLet (model p) state type value later result)
    (named : ∀ name ∈ (match value with | .pap function _ => [function] | _ => []), N name)
    (within : State.Within S N state) :
    EvalLet (model q) state type value later result ∧ State.Within S N later ∧
      Value.In S result := by
  have held {fvarId : FVarId} {value : Value} (read : State.read state fvarId = some value) :
      ∀ other ∈ [value], other.In S :=
    fun _ member => List.mem_singleton.mp member ▸ within.locals read
  cases evaluation with
  | literal step => exact (steps.literal step within).imp_left .literal
  | erased => exact ⟨.erased, within, trivial⟩
  | closureApply read arguments step =>
      have arguments := EvalArgs.within (q := q) arguments within
      exact (steps.applyClosure step within (within.locals read) arguments.2).imp_left
        (.closureApply read arguments.1)
  | constructor arguments allocation =>
      have arguments := EvalArgs.within (q := q) arguments within
      exact ⟨.constructor arguments.1 allocation,
        ConstructorAllocation.stays allocation within arguments.2⟩
  | objectProjection read step =>
      exact ⟨.objectProjection read step, ObjectProjection.stays step within (held read)⟩
  | usizeProjection read step =>
      exact ⟨.usizeProjection read step, USizeProjection.stays step within (held read)⟩
  | scalarProjection read step =>
      refine ⟨.scalarProjection read ?_, ScalarProjection.stays step within (held read)⟩
      exact (congrArg (fun order => ScalarProjection order _ _ _ _ _ _ _)
        steps.byteOrder).mpr step
  | fullApply arguments step =>
      have arguments := EvalArgs.within (q := q) arguments within
      exact (steps.call step within arguments.2).imp_left (.fullApply arguments.1)
  | partialApply arguments step =>
      have arguments := EvalArgs.within (q := q) arguments within
      exact (steps.partialApply step (named _ List.mem_cons_self) within arguments.2).imp_left
        (.partialApply arguments.1)
  | reset read step => exact (steps.reset step within (within.locals read)).imp_left (.reset read)
  | reuse read arguments step =>
      have arguments := EvalArgs.within (q := q) arguments within
      exact (steps.reuse step within (within.locals read) arguments.2).imp_left
        (.reuse read arguments.1)
  | box read step => exact (steps.box step within (within.locals read)).imp_left (.box read)
  | unbox read step => exact (steps.unbox step within (within.locals read)).imp_left (.unbox read)
  | isShared read step => exact ⟨.isShared read step, IsShared.stays step within (held read)⟩

/-- The state at the end of a run is within `S` and `N`, and the value that it returns is in `S`. -/
def Primitives.EndsWithin (S : Address → Prop) (N : Name → Prop) : ExecResult (model p) → Prop
  | .returned value later => State.Within S N later ∧ Value.In S value
  | .unreachable later => State.Within S N later

/-- **A run stays in what it reaches, and it is a run of every model that agrees there.** Let every
step of `p` within `S` and `N` be a step of `q` that stays there (`Primitives.StepsWithin`), and let
the code and its join points partially apply only functions of `N`. Then every run of `p` from a
state within `S` and `N` is a run of `q` with the same result, and it ends within `S` and `N` with a
value in `S`. -/
theorem _root_.CertiLean.Exec.within (steps : p.StepsWithin q S N) {joins : JoinEnv}
    {state : (model p).State} {code : Code .impure} {result : ExecResult (model p)}
    (run : Exec (model p) joins state code result) (named : ∀ name ∈ paps code, N name)
    (joinsNamed : joins.PapsIn N) (within : State.Within S N state) :
    Exec (model q) joins state code (result.over q) ∧ Primitives.EndsWithin S N result := by
  induction run with
  | letStep evaluation _ ih =>
      rw [paps, List.forall_mem_append] at named
      have first := EvalLet.within steps evaluation named.1 within
      exact (ih named.2 joinsNamed (first.2.1.write _ first.2.2)).imp_left (.letStep first.1)
  | joinPoint _ ih =>
      rw [paps, List.forall_mem_append, papsFunDecl_eq] at named
      exact (ih named.2 (joinsNamed.insert named.1) within).imp_left .joinPoint
  | jump join arguments binding _ ih =>
      have arguments := EvalArgs.within (q := q) arguments within
      have binding := bindParams_within (q := q) binding within arguments.2
      exact (ih (joinsNamed join) joinsNamed binding.2).imp_left (.jump join arguments.1 binding.1)
  | cases read tag selected _ ih =>
      refine (ih (fun name applied => named name (mem_papsCases selected applied)) joinsNamed
        within).imp_left (.cases read ?_ selected)
      exact (congrArg (fun small => Value.readTag? small _ _) steps.smallTags).trans tag
  | «return» read => exact ⟨.return read, within, within.locals read⟩
  | unreachable => exact ⟨.unreachable, within⟩
  | objectSet read value set _ ih =>
      have value := EvalArg.within (q := q) value within
      exact (ih named joinsNamed (within.objectSet value.2 set)).imp_left
        (.objectSet read value.1 set)
  | usizeSet read value set _ ih =>
      exact (ih named joinsNamed (within.usizeSet set)).imp_left (.usizeSet read value set)
  | scalarSet read value set _ ih =>
      refine (ih named joinsNamed (within.scalarSet set)).imp_left (.scalarSet read value ?_)
      exact (congrArg (fun order => ScalarSet order _ _ _ _ _ _ _) steps.byteOrder).mpr set
  | setTag read set _ ih =>
      exact (ih named joinsNamed (within.setTag set)).imp_left (.setTag read set)
  | increment read step _ ih =>
      exact (ih named joinsNamed (within.increment step)).imp_left (.increment read step)
  | decrement read step _ ih =>
      have step := steps.decrement step within
      exact (ih named joinsNamed step.2).imp_left (.decrement read step.1)
  | delete read step _ ih =>
      have step := steps.delete step within
      exact (ih named joinsNamed step.2).imp_left (.delete read step.1)

/-- The warm reads of closed terms whose values are in `S` stay within `S` and `N`. -/
theorem Primitives.StepsWithin.withWarmCells (steps : p.StepsWithin q S N)
    {cells : Name → Option Value} (held : ∀ name value, cells name = some value → value.In S) :
    (p.withWarmCells cells).StepsWithin (q.withWarmCells cells) S N :=
  { steps with
    call := fun {function _ _ _ _} step within values => by
      cases stored : cells function with
      | some value =>
          rw [Primitives.withWarmCells_call_stored stored] at step ⊢
          refine ⟨step, ?_⟩
          cases step with
          | read found => exact ⟨within, held _ _ found⟩
      | none =>
          rw [Primitives.withWarmCells_call_other stored] at step ⊢
          exact steps.call step within values }

/-- The partial applications at given arities stay within `S` and `N`. -/
theorem Primitives.StepsWithin.withPartialApply (steps : p.StepsWithin q S N)
    (globals : GlobalInfo) :
    (p.withPartialApply globals).StepsWithin (q.withPartialApply globals) S N :=
  { steps with
    partialApply := fun step named within held =>
      ⟨step, State.Within.partialApply within named held step⟩ }

/-- **The closed calls of a module that partially applies only functions of `N` stay within `S` and
`N`**, and they are closed calls over every model that agrees there. -/
theorem Primitives.StepsWithin.closeCallsAt (steps : p.StepsWithin q S N) (globals : GlobalInfo)
    {P : List (Decl .impure)} (named : ∀ name ∈ modulePaps P, N name) :
    (p.closeCallsAt globals P).StepsWithin (q.closeCallsAt globals P) S N :=
  { steps.withPartialApply globals with
    call := fun {function values state later result} called within held => by
      refine Source.closedCall_induction (rt := model (p.withPartialApply globals))
        (T := fun function values state later result =>
          State.Within S N state → (∀ value ∈ values, Value.In S value) →
            (q.closeCallsAt globals P).call function values state later result ∧
              State.Within S N later ∧ Value.In S result)
        (fun _ _ _ _ _ step within held =>
          (steps.call step within held).imp_left Source.closedCall_prim)
        ?_ called within held
      intro inner _ inside declaration declared body value values state bound result final binding
        run within held
      have binding := bindParams_within (p := { p.withPartialApply globals with call := inner })
        (q := q.closeCallsAt globals P)
        ((Source.bindParams_withCall (rt := model (p.withPartialApply globals)) inner _ _
          _).trans binding) within.enter held
      have run := Exec.within (p := { p.withPartialApply globals with call := inner })
        (q := q.closeCallsAt globals P)
        { steps.withPartialApply globals with
          call := fun step within held => inside _ _ _ _ _ step within held }
        run (fun name applied => named name (mem_modulePaps declared value applied))
        (JoinEnv.papsIn_empty N) binding.2
      exact ⟨Source.closedCall_body declared value
        ((Source.bindParams_withCall (rt := model (q.withPartialApply globals))
          (q.closeCallsAt globals P).call _ _ _).symm.trans binding.1) run.1,
        within.leave run.2.1, run.2.2⟩ }

end Runs

end CertiLean.Runtime
