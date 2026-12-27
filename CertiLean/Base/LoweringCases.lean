/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Cases
public meta import Lean.Meta.Tactic.Subst

public import CertiLean.Base.Attributes
public import Lean.Elab.Tactic.ElabTerm
public import Lean.Meta.Tactic.Cases
public import Lean.Meta.Tactic.Subst

/-!
# Inverting successful monadic lowerings

The function-section emitter returns `Except`, and the Surface-C to Clight
lowerer runs in `StateT State (Except Error)`. Their correctness proofs start
from a successful run, such as `(lowerExpr context e).run s = .ok (l, s')`,
and need the equations of the individual steps. This file proves the
inversion lemmas for `bind`, `map`, `pure`, lifts, the state primitives and
list traversals, and the `lowering_cases` tactic that applies them in order.

The lemmas are stated for an arbitrary `Except ε` and `StateT σ (Except ε)`.
None of them mentions a definition of this project, so `lowering_cases` does
not depend on the equation lemmas that Lean generates for the lowerers: the
caller names the definitions it wants unfolded. The tactic normalizes with the
simp set `lower_monad_simps` and evaluates single steps with
`lower_step_simps` (both registered in `Tactic/Attributes`); this module tags
the lemmas it proves and the core lemmas it needs into those sets.
-/

public meta section

namespace CertiLean.Tactic.LoweringCases

open Lean Meta Elab Tactic

section Except

variable {ε : Type u} {α β : Type v}

/-- A bind in `Except` succeeds exactly when both of its steps succeed. -/
theorem bind_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  constructor
  · intro h
    cases x with
    | error e => cases h
    | ok a => exact ⟨a, rfl, h⟩
  · rintro ⟨a, rfl, h⟩
    exact h

/-- A map in `Except` succeeds exactly when the mapped computation does. -/
theorem map_ok {x : Except ε α} {f : α → β} {b : β} :
    f <$> x = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  constructor
  · intro h
    cases x with
    | error e => cases h
    | ok a =>
        refine ⟨a, rfl, ?_⟩
        cases h
        rfl
  · rintro ⟨a, rfl, rfl⟩
    rfl

/-- `pure` in `Except` returns its argument. -/
theorem pure_ok {a b : α} :
    (pure a : Except ε α) = .ok b ↔ a = b := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    rfl

/-- A thrown error is never a success. -/
theorem throw_ne_ok {e : ε} {b : α} :
    (throw e : Except ε α) ≠ .ok b := by
  intro h
  cases h

/-- Binding a success continues with its value. -/
theorem ok_bind {a : α} {f : α → Except ε β} :
    (Except.ok a : Except ε α) >>= f = f a :=
  rfl

/-- Binding an error propagates it. -/
theorem error_bind {e : ε} {f : α → Except ε β} :
    (Except.error e : Except ε α) >>= f = .error e :=
  rfl

/-- Binding a thrown error propagates it. -/
theorem throw_bind {e : ε} {f : α → Except ε β} :
    (throw e : Except ε α) >>= f = throw e :=
  rfl

end Except

section StateT

variable {ε : Type u} {σ α β : Type v}

/--
A bind in `StateT σ (Except ε)` succeeds exactly when the first step succeeds
with some value and state and the continuation succeeds from there.
-/
theorem run_bind_ok
    {x : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β}
    {s : σ} {r : β × σ} :
    (x >>= f).run s = .ok r ↔
      ∃ a s₁, x.run s = .ok (a, s₁) ∧ (f a).run s₁ = .ok r := by
  rw [StateT.run_bind]
  constructor
  · intro h
    obtain ⟨⟨a, s₁⟩, hx, hf⟩ := bind_ok.mp h
    exact ⟨a, s₁, hx, hf⟩
  · rintro ⟨a, s₁, hx, hf⟩
    exact bind_ok.mpr ⟨(a, s₁), hx, hf⟩

/-- A map in `StateT σ (Except ε)` succeeds exactly when its argument does. -/
theorem run_map_ok
    {x : StateT σ (Except ε) α} {f : α → β} {s : σ} {r : β × σ} :
    (f <$> x).run s = .ok r ↔
      ∃ a s₁, x.run s = .ok (a, s₁) ∧ (f a, s₁) = r := by
  rw [StateT.run_map]
  constructor
  · intro h
    obtain ⟨⟨a, s₁⟩, hx, hf⟩ := map_ok.mp h
    exact ⟨a, s₁, hx, hf⟩
  · rintro ⟨a, s₁, hx, hf⟩
    exact map_ok.mpr ⟨(a, s₁), hx, hf⟩

/-- `pure` in `StateT σ (Except ε)` returns its argument and the state. -/
theorem run_pure_ok {a : α} {s : σ} {r : α × σ} :
    (pure a : StateT σ (Except ε) α).run s = .ok r ↔ (a, s) = r := by
  rw [StateT.run_pure]
  exact pure_ok

/-- A lifted `Except` computation keeps the state. -/
theorem run_liftM_ok {x : Except ε α} {s s' : σ} {a : α} :
    (liftM x : StateT σ (Except ε) α).run s = .ok (a, s') ↔
      x = .ok a ∧ s = s' := by
  change (x >>= fun a => pure (a, s)) = .ok (a, s') ↔ _
  rw [bind_ok]
  constructor
  · rintro ⟨b, hx, hpure⟩
    cases pure_ok.mp hpure
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨a, hx, rfl⟩

/-- `StateT.lift` keeps the state. -/
theorem run_lift_ok {x : Except ε α} {s s' : σ} {a : α} :
    (StateT.lift x : StateT σ (Except ε) α).run s = .ok (a, s') ↔
      x = .ok a ∧ s = s' :=
  run_liftM_ok

/-- `get` returns the current state. -/
theorem run_get_ok {s : σ} {r : σ × σ} :
    (get : StateT σ (Except ε) σ).run s = .ok r ↔ (s, s) = r :=
  pure_ok

/-- `set` replaces the state. -/
theorem run_set_ok {s t : σ} {r : PUnit × σ} :
    (set t : StateT σ (Except ε) PUnit).run s = .ok r ↔ (⟨⟩, t) = r :=
  pure_ok

/-- `modify` applies its function to the state. -/
theorem run_modify_ok {g : σ → σ} {s : σ} {r : PUnit × σ} :
    (modify g : StateT σ (Except ε) PUnit).run s = .ok r ↔
      (⟨⟩, g s) = r :=
  pure_ok

/-- `modifyGet` applies its function to the state. -/
theorem run_modifyGet_ok {g : σ → α × σ} {s : σ} {r : α × σ} :
    (modifyGet g : StateT σ (Except ε) α).run s = .ok r ↔ g s = r := by
  change (pure ((g s).1, (g s).2) : Except ε (α × σ)) = .ok r ↔ g s = r
  rw [pure_ok]

/-- A thrown error is never a success, whatever the initial state. -/
theorem run_throw_ne_ok {e : ε} {s : σ} {r : α × σ} :
    (throw e : StateT σ (Except ε) α).run s ≠ .ok r := by
  intro h
  cases h

/-- A lifted success is `pure`. -/
theorem liftM_ok {a : α} :
    (liftM (Except.ok a : Except ε α) : StateT σ (Except ε) α) = pure a :=
  rfl

/-- A lifted `pure` is `pure`. -/
theorem liftM_pure {a : α} :
    (liftM (pure a : Except ε α) : StateT σ (Except ε) α) = pure a :=
  rfl

/-- A lifted error is `throw`. -/
theorem liftM_error {e : ε} :
    (liftM (Except.error e : Except ε α) : StateT σ (Except ε) α) =
      throw e :=
  rfl

/-- Binding a thrown error propagates it. -/
theorem stateT_throw_bind {e : ε} {f : α → StateT σ (Except ε) β} :
    (throw e : StateT σ (Except ε) α) >>= f = throw e :=
  rfl

end StateT

/-! ## The `lowering_cases` tactic -/

/-- A name pattern for one step of `lowering_cases`. -/
declare_syntax_cat loweringPat

/-- Name the result of a step; the step equation is named `h` followed by it. -/
syntax binderIdent : loweringPat

/--
Name the result and the final state of a `StateT` step, or the pattern
variables of a `match` alternative, in order.
-/
syntax "⟨" binderIdent,+ "⟩" : loweringPat

/-- Names that `lowering_cases` gives to one step. -/
structure StepNames where
  names : List (Option Name)

private def binderName : TSyntax ``Lean.binderIdent → Option Name
  | `(binderIdent| $x:ident) => some x.getId
  | _ => none

private def StepNames.ofSyntax (stx : TSyntax `loweringPat) :
    TacticM StepNames := do
  match stx with
  | `(loweringPat| $x:binderIdent) => return ⟨[binderName x]⟩
  | `(loweringPat| ⟨$xs:binderIdent,*⟩) =>
      return ⟨xs.getElems.toList.map binderName⟩
  | _ => throwErrorAt stx "unexpected lowering_cases name pattern"

/-- The name of the step's result. -/
private def StepNames.value (names : StepNames) : Option Name :=
  names.names.head?.bind id

/-- The name of the step's final state. -/
private def StepNames.state (names : StepNames) : Option Name :=
  (names.names.drop 1).head?.bind id

/-- The name of the step equation: `h` followed by the result name. -/
private def StepNames.equation (names : StepNames) : Option Name :=
  names.value.map fun name =>
    Name.mkSimple ("h" ++ name.eraseMacroScopes.toString)

/-- The step names for the next step, and the names left after it. -/
private def nextNames : List StepNames → StepNames × List StepNames
  | [] => (⟨[]⟩, [])
  | names :: rest => (names, rest)

/-- An identifier for `name`, or an inaccessible one. -/
private def binderSyntax (name : Option Name) : TacticM Ident :=
  match name with
  | some name => return mkIdent name
  | none => return mkIdent (← mkFreshUserName `x)

attribute [lower_monad_simps] LawfulMonad.bind_assoc LawfulMonad.pure_bind
  map_eq_pure_bind ok_bind error_bind throw_bind liftM_ok liftM_pure liftM_error
  stateT_throw_bind List.mapM_cons List.mapM_nil ite_true ite_false dite_true
  dite_false Bool.false_eq_true Bool.not_true Bool.not_false Bool.false_or
  Bool.or_false decide_false not_true_eq_false not_false_eq_true ne_eq
  false_implies implies_true

attribute [lower_step_simps] run_pure_ok run_get_ok run_set_ok run_modify_ok
  run_modifyGet_ok run_liftM_ok run_lift_ok pure_ok Except.ok.injEq
  Prod.mk.injEq Option.some.injEq throw_ne_ok run_throw_ne_ok ne_eq
  not_false_eq_true and_true true_and exists_eq_left' exists_eq_left

/-- The arguments of `simp only [set, terms]`. -/
private def simpArgs (set : Name) (terms : Array Term) :
    TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let fixed ← `(Lean.Parser.Tactic.simpLemma| $(mkIdent set):ident)
  let extra ← terms.mapM fun term =>
    `(Lean.Parser.Tactic.simpLemma| $term:term)
  return #[fixed] ++ extra

/-- Run a tactic on one goal and return the goals it produces. -/
private def runOn (goal : MVarId) (tactic : TSyntax `tactic) :
    TacticM (List MVarId) := do
  setGoals [goal]
  evalTactic tactic
  getUnsolvedGoals

/-- Run a tactic on one goal; restore the state and return `none` if it fails. -/
private def tryOn (goal : MVarId) (tactic : TSyntax `tactic) :
    TacticM (Option (List MVarId)) := do
  let saved ← saveState
  try
    some <$> runOn goal tactic
  catch _ =>
    saved.restore
    return none

/-- The hypothesis named `name` in the local context of `goal`. -/
private def findHyp (goal : MVarId) (name : Name) : MetaM LocalDecl := do
  goal.withContext do
    match (← getLCtx).findFromUserName? name with
    | some decl => return decl
    | none => throwError "lowering_cases: lost hypothesis {name}"

/-- The shape of the left side of an inverted equation. -/
private inductive Head where
  | bind (computation : Expr)
  | map
  | pure
  | ok
  | throw
  | split
  | stop

private def throwNames : List Name := [
  ``MonadExcept.throw, ``MonadExceptOf.throw, ``throwThe, ``Except.error ]

/-- Classify a monadic computation by its head symbol. -/
private def classify (computation : Expr) : MetaM Head := do
  let computation ← whnfCore (← instantiateMVars computation)
  if computation.isAppOfArity ``Bind.bind 6 then
    return .bind (computation.getArg! 4)
  if computation.isAppOfArity ``Except.bind 4 then
    return .bind (computation.getArg! 2)
  if computation.isAppOfArity ``Functor.map 6 then
    return .map
  if computation.isAppOfArity ``Pure.pure 4 then
    return .pure
  if computation.isAppOfArity ``Except.ok 3 then
    return .ok
  if let some name := computation.getAppFn.constName? then
    if throwNames.contains name then
      return .throw
    if name == ``ite || name == ``dite then
      return .split
  if (← isMatcherApp computation) then
    return .split
  return .stop

/--
The computation inverted by `goal`'s hypothesis `name`, and whether the
equation is a `StateT.run` equation.
-/
private def invertedComputation (goal : MVarId) (name : Name) :
    MetaM (Option (Expr × Bool)) := do
  let some decl ← goal.withContext do
      return (← getLCtx).findFromUserName? name
    | return none
  goal.withContext do
    let type ← instantiateMVars decl.type
    let some (_, lhs, rhs) := type.eq? | return none
    unless (← whnfCore rhs).isAppOfArity ``Except.ok 3 do return none
    let lhs ← whnfCore lhs
    if lhs.isAppOfArity ``StateT.run 5 then
      return some (lhs.getArg! 3, true)
    return some (lhs, false)

/-- Split the conjunction hypothesis `name` into conjuncts with fresh names. -/
private partial def splitConjunction (goal : MVarId) (name : Name) :
    MetaM (MVarId × List Name) := goal.withContext do
  let some decl := (← getLCtx).findFromUserName? name | return (goal, [])
  let type ← instantiateMVars decl.type
  if type.isAppOfArity ``And 2 then
    let left ← mkFreshUserName `conjunct
    let right ← mkFreshUserName `conjunct
    let subgoals ← goal.cases decl.fvarId #[{ varNames := [left, right] }]
    let some subgoal := subgoals[0]? | return (goal, [])
    let (goal, lefts) ← splitConjunction subgoal.mvarId left
    let (goal, rights) ← splitConjunction goal right
    return (goal, lefts ++ rights)
  return (goal, [name])

/--
Substitute the conjuncts that define one of the variables named `fresh`.
Return the goal and the names of the conjuncts that remain.
-/
private def substituteNewVariables (goal : MVarId) (conjuncts : List Name)
    (fresh : List Name) : MetaM (MVarId × List Name) := do
  let mut goal := goal
  let mut remaining := []
  for conjunct in conjuncts do
    let substituted ← goal.withContext do
      let lctx ← getLCtx
      let some decl := lctx.findFromUserName? conjunct | return some goal
      let freshVars := fresh.filterMap fun name =>
        (lctx.findFromUserName? name).map (·.fvarId)
      let type ← instantiateMVars decl.type
      let some (_, lhs, rhs) := type.eq? | return none
      let defines (side other : Expr) : Bool :=
        side.isFVar && freshVars.contains side.fvarId! &&
          !other.containsFVar side.fvarId!
      if defines rhs lhs then
        return some (← substCore goal decl.fvarId (symm := true)).2
      if defines lhs rhs then
        return some (← substCore goal decl.fvarId (symm := false)).2
      return none
    match substituted with
    | some goal' => goal := goal'
    | none => remaining := remaining ++ [conjunct]
  return (goal, remaining)

/--
Simplify the equation `equation` of one step with the step lemmas and the
caller's equations, and substitute the step's new variables `fresh` that it
determines. Return the goals and, for each, the names of the step equations
that remain.
-/
private def evaluateStep (goal : MVarId) (equation : Name)
    (fresh : List Name) (equations : Array Term) :
    TacticM (List (MVarId × List Name)) := do
  let lemmas ← simpArgs `lower_step_simps equations
  let goals ← match ← tryOn goal
      (← `(tactic| simp only [$lemmas,*] at $(mkIdent equation):ident)) with
    | some goals => pure goals
    | none => pure [goal]
  goals.mapM fun goal => do
    let (goal, conjuncts) ← splitConjunction goal equation
    substituteNewVariables goal conjuncts fresh

/-- Rename the hypothesis named `current`, if it is present. -/
private def renameHyp (goal : MVarId) (current requested : Name) :
    MetaM MVarId := goal.withContext do
  match (← getLCtx).findFromUserName? current with
  | some decl => goal.rename decl.fvarId requested
  | none => return goal

/--
Rename the hypotheses that `split` introduced in one branch, other than the
inverted hypothesis `inverted` itself.
-/
private def nameSplitHypotheses (before : LocalContext) (inverted : Name)
    (goal : MVarId) (names : StepNames) : MetaM MVarId := goal.withContext do
  let fresh := (← getLCtx).foldl (init := #[]) fun acc decl =>
    if before.contains decl.fvarId || decl.isImplementationDetail ||
        decl.userName == inverted then acc
    else acc.push decl
  let mut goal := goal
  -- The equation produced by `split` for a `match`, or the condition of an
  -- `if`, is the last new hypothesis whose type is a proposition.
  let mut propositions := #[]
  let mut values := #[]
  for decl in fresh do
    if ← isProp decl.type then propositions := propositions.push decl
    else values := values.push decl
  if let some equation := propositions.back? then
    if let some name := names.equation then
      goal ← goal.rename equation.fvarId name
    -- Name the pattern variables that occur on the right of a `match`
    -- equation, in order.
    let type ← instantiateMVars equation.type
    if let some (_, _, rhs) := type.eq? then
      let patternVariables := values.filter fun decl =>
        rhs.containsFVar decl.fvarId
      for (decl, name) in patternVariables.toList.zip names.names do
        if let some name := name then
          goal ← goal.rename decl.fvarId name
  return goal

/--
Whether the monadic computation `computation` is a program that
`lowering_cases` inverts further, rather than a named step. A run of a
`StateT` program inside `Except` counts as a program.
-/
private def isProgram (computation : Expr) : MetaM Bool := do
  let computation ← whnfCore (← instantiateMVars computation)
  let computation :=
    if computation.isAppOfArity ``StateT.run 5 then computation.getArg! 3
    else computation
  match ← classify computation with
  | .stop | .ok => return false
  | _ => return true

mutual

/--
Invert the hypothesis `name` in `goal`. Return the remaining goals, each
with the names that are left for later steps.
-/
private partial def invert (goal : MVarId) (name : Name)
    (names : List StepNames) (terms equations : Array Term) (fuel : Nat) :
    TacticM (List (MVarId × List StepNames)) := do
  if fuel = 0 then return [(goal, names)]
  let hypothesis := mkIdent name
  -- Unfold the requested definitions and normalize the monadic structure.
  let lemmas ← simpArgs `lower_monad_simps terms
  let goals ←
    match ← tryOn goal
        (← `(tactic| simp only [$lemmas,*] at $hypothesis:ident)) with
    | some goals => pure goals
    | none => pure [goal]
  let some goal := goals.head? | return []
  let some (computation, stateful) ← invertedComputation goal name
    | return [(goal, names)]
  let head ← goal.withContext (classify computation)
  let finish (goals : List MVarId) : List (MVarId × List StepNames) :=
    goals.map (·, names)
  match head with
  | .throw =>
      let lemma := mkIdent
        (if stateful then ``run_throw_ne_ok else ``throw_ne_ok)
      match ← tryOn goal (← `(tactic| exact absurd $hypothesis $lemma)) with
      | some goals => return finish goals
      | none => return [(goal, names)]
  | .ok =>
      match ← tryOn goal (← `(tactic|
          simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]
            at $hypothesis:ident)) with
      | some goals => return finish goals
      | none => return [(goal, names)]
  | .pure =>
      let lemma := mkIdent (if stateful then ``run_pure_ok else ``pure_ok)
      let goals ← runOn goal (← `(tactic|
        replace $hypothesis:ident := ($lemma).mp $hypothesis))
      let some goal := goals.head? | return []
      match ← tryOn goal (← `(tactic|
          simp only [Prod.mk.injEq, Option.some.injEq]
            at $hypothesis:ident)) with
      | some goals => return finish goals
      | none => return [(goal, names)]
  | .map =>
      let (step, rest) := nextNames names
      let value ← binderSyntax step.value
      let state ← binderSyntax step.state
      let equation ← binderSyntax step.equation
      let lemma := mkIdent (if stateful then ``run_map_ok else ``map_ok)
      let goals ← runOn goal (← `(tactic|
        replace $hypothesis:ident := ($lemma).mp $hypothesis))
      let some goal := goals.head? | return []
      let goals ←
        if stateful then
          runOn goal (← `(tactic|
            obtain ⟨$value:ident, $state:ident, $equation:ident,
              $hypothesis:ident⟩ := $hypothesis:ident))
        else
          runOn goal (← `(tactic|
            obtain ⟨$value:ident, $equation:ident, $hypothesis:ident⟩ :=
              $hypothesis:ident))
      return goals.map (·, rest)
  | .split => return ← splitAndInvert goal name names terms equations fuel
  | .bind component =>
      let componentHead ← goal.withContext (classify component)
      if let .split := componentHead then
        return ← splitAndInvert goal name names terms equations fuel
      let program ← goal.withContext (isProgram component)
      return ← invertBind goal name names terms equations fuel stateful program
  | .stop => return [(goal, names)]

/-- Split the first `if` or `match` of the hypothesis and invert each branch. -/
private partial def splitAndInvert (goal : MVarId) (name : Name)
    (names : List StepNames) (terms equations : Array Term) (fuel : Nat) :
    TacticM (List (MVarId × List StepNames)) := do
  let (step, rest) := nextNames names
  let before ← goal.withContext getLCtx
  let some goals ← tryOn goal (← `(tactic| split at $(mkIdent name):ident))
    | return [(goal, names)]
  let mut result := []
  for branch in goals do
    let branch ← nameSplitHypotheses before name branch step
    result := result ++ (← invert branch name rest terms equations (fuel - 1))
  return result

/--
Invert a bind at the head of the hypothesis: name its first step, invert that
step too when it is a program, evaluate it with the supplied facts, and
continue with the rest of the bind.
-/
private partial def invertBind (goal : MVarId) (name : Name)
    (names : List StepNames) (terms equations : Array Term) (fuel : Nat)
    (stateful program : Bool) :
    TacticM (List (MVarId × List StepNames)) := do
  let hypothesis := mkIdent name
  let valueName ← mkFreshUserName `value
  let stateName ← mkFreshUserName `state
  let equationName ← mkFreshUserName `step
  let lemma := mkIdent (if stateful then ``run_bind_ok else ``bind_ok)
  let goals ← runOn goal (← `(tactic|
    replace $hypothesis:ident := ($lemma).mp $hypothesis))
  let some goal := goals.head? | return []
  let value ← binderSyntax (some valueName)
  let equation ← binderSyntax (some equationName)
  let goals ←
    if stateful then
      let state ← binderSyntax (some stateName)
      runOn goal (← `(tactic|
        obtain ⟨$value:ident, $state:ident, $equation:ident,
          $hypothesis:ident⟩ := $hypothesis:ident))
    else
      runOn goal (← `(tactic|
        obtain ⟨$value:ident, $equation:ident, $hypothesis:ident⟩ :=
          $hypothesis:ident))
  let some goal := goals.head? | return []
  -- A step that is itself a program is inverted first, with the same names.
  let inner ←
    if program then invert goal equationName names terms equations (fuel - 1)
    else pure [(goal, names)]
  let mut result := []
  for (goal, names) in inner do
    for (goal, remaining) in
        ← evaluateStep goal equationName [valueName, stateName] equations do
      if remaining.isEmpty then
        -- The step is fixed by its inversion or by the supplied facts; it
        -- takes no names.
        result := result ++ (← invert goal name names terms equations (fuel - 1))
      else
        let (step, rest) := nextNames names
        let mut goal := goal
        for (current, requested) in
            [(valueName, step.value), (stateName, step.state)] do
          if let some requested := requested then
            goal ← renameHyp goal current requested
        let mut index := 0
        for conjunct in remaining do
          index := index + 1
          let requested := step.equation.map fun equation =>
            if index = 1 then equation
            else equation.appendAfter s!"_{index}"
          if let some requested := requested then
            goal ← renameHyp goal conjunct requested
        result := result ++ (← invert goal name rest terms equations (fuel - 1))
  return result

end

/-- Whether a simp argument names a definition, as opposed to a fact. -/
private def isDefinition (term : Term) : TacticM Bool := do
  match term with
  | `($identifier:ident) =>
      if (← getLCtx).findFromUserName? identifier.getId |>.isSome then
        return false
      try
        let name ← realizeGlobalConstNoOverloadWithInfo identifier
        return !(← isProp (← getConstInfo name).type)
      catch _ =>
        return false
  | _ => return false

/--
`lowering_cases h [d₁, …, dₖ] with p₁ … pₙ` inverts a successful monadic
equation `h : m = .ok r` in `Except ε`, or `h : m.run s = .ok r` in
`StateT σ (Except ε)`, into the equations of its steps.

It repeats the following until `h` is no longer a bind, a map, a `pure`, a
`throw`, an `if` or a `match`:

* `h` is simplified with the listed definitions and facts, the monad laws
  `bind_assoc`, `pure_bind` and `map_eq_pure_bind`, the list traversal
  equations `List.mapM_cons` and `List.mapM_nil`, and `if` reduction;
* a bind `x >>= f` is inverted with `bind_ok` or `run_bind_ok`, giving a
  step equation `x = .ok a` or `x.run s = .ok (a, s₁)`. If `x` is itself a
  program (a bind, `pure`, `if` or `match`, or a `StateT` program run inside
  `Except`), that equation is inverted first in the same way. The step
  equation is then simplified with the listed facts and the evaluation lemmas
  for `pure`, lifts, `get`, `set`, `modify` and `modifyGet`, and equations
  that define `a` or `s₁` are substituted. A step that this fixes completely
  takes no pattern. Otherwise the next pattern names `a` (and, for `StateT`,
  `s₁`), and the remaining step equation is named `h` followed by the name
  of `a`;
* a `map` is inverted the same way with `map_ok` or `run_map_ok`;
* an `if` or `match`, at the head or as the first step of a bind, is split
  with `split at h`. The next pattern names the split's equation or
  condition (`h` followed by the name) and the pattern variables;
* a `throw` closes the goal, and a `pure` turns `h` into the equation of the
  returned value (and state).

Listed constants whose type is not a proposition are only unfolded; the other
listed terms are also used to evaluate step equations. Steps beyond the given
patterns get inaccessible names. The tactic closes a goal only when `h`
becomes contradictory. It fails only if there is no hypothesis `h`; a
hypothesis of another form is left unchanged.
-/
syntax (name := loweringCases) "lowering_cases " ident
  (" [" term,* "]")? (" with" (ppSpace colGt loweringPat)+)? : tactic

/-- Runs `lowering_cases h [d₁, …, dₖ] with p₁ … pₙ` on the main goal: keeps the listed terms that
are not definitions (`isDefinition`) as step-evaluation facts, reads the patterns into step names,
fails unless `h` is a hypothesis, and runs `invert` on `h` with a fuel of 64. The goals it returns
come before the other goals. -/
@[tactic loweringCases] def evalLoweringCases : Tactic := fun stx => do
  match stx with
  | `(tactic| lowering_cases $hypothesis:ident $[[$terms,*]]?
        $[with $patterns*]?) =>
      let terms : Array Term := terms.map (·.getElems) |>.getD #[]
      let mut equations := #[]
      for term in terms do
        unless ← isDefinition term do
          equations := equations.push term
      let names ← (patterns.getD #[]).toList.mapM StepNames.ofSyntax
      let goal ← getMainGoal
      let name := hypothesis.getId
      discard <| findHyp goal name
      let rest ← getUnsolvedGoals
      let goals ← invert goal name names terms equations 64
      setGoals (goals.map (·.1) ++ rest.drop 1)
  | _ => throwUnsupportedSyntax

end CertiLean.Tactic.LoweringCases
