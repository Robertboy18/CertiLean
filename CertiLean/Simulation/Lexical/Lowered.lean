/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Decl
import CertiLean.Simulation.SubStatement
import CertiLean.Simulation.Lexical.Nested

/-!
# Lowered members of lowered lists

`ToClight.lowerStatements` lowers a statement list one statement at a time, in order, and
`ToClight.lowerArms` lowers the body of each switch arm to the source sequence of its lowered
statements. For every successful lowering:

* `lowerStatements_member`: every member of the list is lowered by one `lowerStatement` run from
  some state, and its lowering is a member of the lowered list;
* `lowerStatements_keeps`, `lowerArms_keeps`: a state predicate that every `lowerStatement` run
  keeps is kept by every `lowerStatements` and every `lowerArms` run;
* `lowerArms_member`: the body of every arm is lowered by one `lowerStatements` run from some
  state, and the source sequence of its lowering is an arm of the lowered switch (`SwitchArm`);
* `SurfaceNested.lowered`: every Surface-C statement nested in `outer` (`SurfaceNested`) is lowered
  by one `lowerStatement` run from some state, and its lowering, unless it is `skip`, is nested in
  the lowering of `outer` (`SubStatement`);
* `SurfaceNested.loweredLabel`: every label nested in `outer` lowers to a Clight label at the
  context's identifier of its name, nested in the lowering of `outer`;
* `SurfaceNested.labelPlacement`: when the lowering of `outer` is nested in the body of a function
  whose labels are distinct, such a label is a `ResolvedLabelPlacement` of its lowered body.

The starting state of each of these runs is reached from the starting state of the whole
lowering by `lowerStatement` and `lowerExpr` runs, and the final state of the whole lowering is
reached from its final state by such runs and the restoring of the local bindings after a code
block. So every state predicate that those runs keep holds at its start, and at the end of the
whole lowering when it holds at its end; in particular the local bindings agree with the
context's identifiers at the body of a nested label when they agree at the start
(`State.SourceIdentifiersAgree`).
-/

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/-- A state predicate that every successful `lowerStatement` run keeps is kept by every successful
`lowerStatements` run. -/
theorem lowerStatements_keeps {context : Context} {keep : State → Prop}
    (keeps : ∀ statement before result after, keep before →
      (lowerStatement context statement).run before = .ok (result, after) → keep after)
    {statements : List Surface.Statement} {state finalState : State}
    {lowered : List Clight.Statement} (start : keep state)
    (lowering : (lowerStatements context statements).run state = .ok (lowered, finalState)) :
    keep finalState := by
  induction statements generalizing state lowered with
  | nil =>
      rw [lowerStatements] at lowering
      cases lowering
      exact start
  | cons head statements ih =>
      cases hhead : (lowerStatement context head).run state with
      | error error =>
          rw [lowerStatements, StateT.run_bind, hhead] at lowering
          cases lowering
      | ok result =>
          obtain ⟨headLowered, middleState⟩ := result
          rw [lowerStatements, StateT.run_bind, hhead] at lowering
          change
            (do
              let tail ← lowerStatements context statements
              pure (headLowered :: tail)).run middleState = .ok (lowered, finalState) at lowering
          cases htail : (lowerStatements context statements).run middleState with
          | error error =>
              rw [StateT.run_bind, htail] at lowering
              cases lowering
          | ok result =>
              rw [StateT.run_bind, htail] at lowering
              cases lowering
              exact ih (keeps _ _ _ _ start hhead) htail

/-- A state predicate that every successful `lowerStatement` run keeps is kept by every successful
`lowerArms` run. -/
theorem lowerArms_keeps {context : Context} {keep : State → Prop}
    (keeps : ∀ statement before result after, keep before →
      (lowerStatement context statement).run before = .ok (result, after) → keep after)
    {arms : List (Option Nat × List Surface.Statement)} {state finalState : State}
    {lowered : Clight.LabeledStatements} (start : keep state)
    (lowering : (lowerArms context arms).run state = .ok (lowered, finalState)) :
    keep finalState := by
  induction arms generalizing state lowered with
  | nil =>
      rw [lowerArms] at lowering
      cases lowering
      exact start
  | cons arm arms ih =>
      obtain ⟨armValue, armBody⟩ := arm
      cases hbody : (lowerStatements context armBody).run state with
      | error error =>
          rw [lowerArms, StateT.run_bind, hbody] at lowering
          cases lowering
      | ok result =>
          obtain ⟨loweredBody, middleState⟩ := result
          rw [lowerArms, StateT.run_bind, hbody] at lowering
          change
            (do
              let tail ← lowerArms context arms
              pure (Clight.LabeledStatements.cons (armValue.map Int.ofNat)
                (Clight.Statement.sourceSeq loweredBody) tail)).run middleState =
              .ok (lowered, finalState) at lowering
          cases htail : (lowerArms context arms).run middleState with
          | error error =>
              rw [StateT.run_bind, htail] at lowering
              cases lowering
          | ok result =>
              rw [StateT.run_bind, htail] at lowering
              cases lowering
              exact ih (lowerStatements_keeps keeps start hbody) htail

/-- Every member of a successfully lowered statement list is lowered by one `lowerStatement` run
from some state, and its lowering is a member of the lowered list. That run starts from a state
reached from the list's by `lowerStatement` runs and ends in a state from which those runs reach
the list's final state, so every state predicate `keep` that these runs keep holds at its start
when it holds at the start of the list, and at the end of the list when it holds at its end. -/
theorem lowerStatements_member {context : Context} {statements : List Surface.Statement}
    {statement : Surface.Statement} {state finalState : State} {lowered : List Clight.Statement}
    (lowering : (lowerStatements context statements).run state = .ok (lowered, finalState))
    (member : statement ∈ statements) :
    ∃ beforeState afterState loweredStatement,
      (lowerStatement context statement).run beforeState = .ok (loweredStatement, afterState) ∧
        loweredStatement ∈ lowered ∧
          ∀ keep : State → Prop, (∀ statement before result after, keep before →
              (lowerStatement context statement).run before = .ok (result, after) → keep after) →
            (keep state → keep beforeState) ∧ (keep afterState → keep finalState) := by
  induction statements generalizing state finalState lowered with
  | nil => simp at member
  | cons head statements ih =>
      cases hhead : (lowerStatement context head).run state with
      | error error =>
          rw [lowerStatements, StateT.run_bind, hhead] at lowering
          cases lowering
      | ok result =>
          obtain ⟨headLowered, middleState⟩ := result
          rw [lowerStatements, StateT.run_bind, hhead] at lowering
          change
            (do
              let tail ← lowerStatements context statements
              pure (headLowered :: tail)).run middleState = .ok (lowered, finalState) at lowering
          cases htail : (lowerStatements context statements).run middleState with
          | error error =>
              rw [StateT.run_bind, htail] at lowering
              cases lowering
          | ok result =>
              obtain ⟨tail, tailState⟩ := result
              rw [StateT.run_bind, htail] at lowering
              cases lowering
              rcases List.mem_cons.mp member with rfl | member
              · exact ⟨state, middleState, headLowered, hhead, by simp,
                  fun _ keeps => ⟨id, fun after => lowerStatements_keeps keeps after htail⟩⟩
              · obtain ⟨beforeState, afterState, loweredStatement, run, inList, reach⟩ :=
                  ih htail member
                exact ⟨beforeState, afterState, loweredStatement, run, by simp [inList],
                  fun keep keeps =>
                    ⟨fun start => (reach keep keeps).1 (keeps _ _ _ _ start hhead),
                      (reach keep keeps).2⟩⟩

/-- The body of every arm of a successfully lowered switch is lowered by one `lowerStatements` run
from some state, and the source sequence of its lowering is an arm of the lowered switch; every
state predicate `keep` that `lowerStatement` runs keep holds at the start of that run when it holds
at the start of the switch, and at the end of the switch when it holds at the end of that run. -/
theorem lowerArms_member {context : Context} {arms : List (Option Nat × List Surface.Statement)}
    {value : Option Nat} {body : List Surface.Statement} {state finalState : State}
    {lowered : Clight.LabeledStatements}
    (lowering : (lowerArms context arms).run state = .ok (lowered, finalState))
    (member : (value, body) ∈ arms) :
    ∃ beforeState afterState loweredBody,
      (lowerStatements context body).run beforeState = .ok (loweredBody, afterState) ∧
        Simulation.SwitchArm (Clight.Statement.sourceSeq loweredBody) lowered ∧
          ∀ keep : State → Prop, (∀ statement before result after, keep before →
              (lowerStatement context statement).run before = .ok (result, after) → keep after) →
            (keep state → keep beforeState) ∧ (keep afterState → keep finalState) := by
  induction arms generalizing state finalState lowered with
  | nil => simp at member
  | cons arm arms ih =>
      obtain ⟨armValue, armBody⟩ := arm
      cases hbody : (lowerStatements context armBody).run state with
      | error error =>
          rw [lowerArms, StateT.run_bind, hbody] at lowering
          cases lowering
      | ok result =>
          obtain ⟨loweredBody, middleState⟩ := result
          rw [lowerArms, StateT.run_bind, hbody] at lowering
          change
            (do
              let tail ← lowerArms context arms
              pure (Clight.LabeledStatements.cons (armValue.map Int.ofNat)
                (Clight.Statement.sourceSeq loweredBody) tail)).run middleState =
              .ok (lowered, finalState) at lowering
          cases htail : (lowerArms context arms).run middleState with
          | error error =>
              rw [StateT.run_bind, htail] at lowering
              cases lowering
          | ok result =>
              obtain ⟨tail, tailState⟩ := result
              rw [StateT.run_bind, htail] at lowering
              cases lowering
              rcases List.mem_cons.mp member with equal | member
              · cases equal
                exact ⟨state, middleState, loweredBody, hbody, Or.inl rfl,
                  fun _ keeps => ⟨id, fun after => lowerArms_keeps keeps after htail⟩⟩
              · obtain ⟨beforeState, afterState, armLowered, run, arm, reach⟩ := ih htail member
                exact ⟨beforeState, afterState, armLowered, run, Or.inr arm,
                  fun keep keeps =>
                    ⟨fun start => (reach keep keeps).1 (lowerStatements_keeps keeps start hbody),
                      (reach keep keeps).2⟩⟩

/-- `state.ScopeResolves context scope`: every automatic declaration in `scope` whose type and
name the context checks is bound in the local bindings of `state` to its checked binding. -/
def State.ScopeResolves (context : Context) (scope : List Surface.Statement) (state : State) :
    Prop :=
  ∀ {surfaceType completeType : Surface.CType} {initializer : Option Surface.Initializer}
    {name : String} {identifier : Clight.Ident} {clightType : Clight.CType} {kind : LocalKind},
    .declare .automatic surfaceType name initializer ∈ scope →
      declarationType context surfaceType initializer = .ok (completeType, clightType, kind) →
        context.identifier name = some identifier →
          findLocal? name state.locals =
            some { sourceName := name, identifier := identifier, type := clightType, kind := kind }

/-- The declarations in scope stay resolved in every state that keeps every resolved local. -/
theorem State.ScopeResolves.of_keeps {context : Context} {scope : List Surface.Statement}
    {state next : State} (resolves : state.ScopeResolves context scope)
    (keeps : ∀ name binding, findLocal? name state.locals = some binding →
      findLocal? name next.locals = some binding) :
    next.ScopeResolves context scope := by
  intro _ _ _ _ _ _ _ member typed named
  exact keeps _ _ (resolves member typed named)

/-- After a successful `lowerStatements` run of `before`, the declarations of `before` are
resolved, and so are the declarations in scope at its start. -/
theorem State.ScopeResolves.lowerStatements {context : Context}
    {scope before : List Surface.Statement} {state finalState : State}
    {lowered : List Clight.Statement} (resolves : state.ScopeResolves context scope)
    (lowering : (lowerStatements context before).run state = .ok (lowered, finalState)) :
    finalState.ScopeResolves context (before ++ scope) := by
  intro _ _ _ _ _ _ _ member typed named
  rcases List.mem_append.mp member with member | member
  · exact lowerStatements_declaration_member_resolves_eq lowering member typed named
  · exact lowerStatements_preservesLocal context before state lowered finalState _ _ lowering
      (resolves member typed named)

end CertiLean.EmitC.ToClight

namespace CertiLean.EmitC.Simulation

open CertiLean.CompCert.V318

/-- A successful run of a bind is a successful run of its first step followed by one of the rest. -/
private theorem run_bind_ok {α β : Type} {m : ToClight.LowerM α} {f : α → ToClight.LowerM β}
    {state finalState : ToClight.State} {result : β}
    (h : (m >>= f).run state = .ok (result, finalState)) :
    ∃ value middle, m.run state = .ok (value, middle) ∧
      (f value).run middle = .ok (result, finalState) := by
  rw [StateT.run_bind] at h
  cases hm : m.run state with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

/-- Every successful `lowerStatement` run keeps every resolved local. -/
private theorem statementKeepsLocal (context : ToClight.Context) (name : String)
    (binding : ToClight.LocalBinding) (statement : Surface.Statement)
    (before : ToClight.State) (result : Clight.Statement) (after : ToClight.State)
    (found : ToClight.findLocal? name before.locals = some binding)
    (run : (ToClight.lowerStatement context statement).run before = .ok (result, after)) :
    ToClight.findLocal? name after.locals = some binding :=
  ToClight.lowerStatement_preservesLocal context statement before result after name binding run
    found

/-- Every successful `lowerExpr` run keeps every resolved local. -/
private theorem exprKeepsLocal (context : ToClight.Context) (name : String)
    (binding : ToClight.LocalBinding) (expression : Surface.Expr)
    (before : ToClight.State) (result : ToClight.LoweredExpr) (after : ToClight.State)
    (found : ToClight.findLocal? name before.locals = some binding)
    (run : (ToClight.lowerExpr context expression).run before = .ok (result, after)) :
    ToClight.findLocal? name after.locals = some binding :=
  (ToClight.lowerExpr_preservesLocals context expression).preservesLocal before result after name
    binding run found

/--
**The lowering of a nested statement is nested in the lowering.** For every successful lowering
of `outer`, every statement nested in `outer` is lowered by one `lowerStatement` run from some
state, and its lowering, unless it is `skip`, is nested in the lowering of `outer`: code block and
label bodies by `ToClight.lowerStatements_member`, branches through the `if` that the lowering
builds (when both branches are `skip`, the lowered branch is `skip`), and switch arms by
`ToClight.lowerArms_member`. That run starts from a state where every declaration in the scope of
the nesting is resolved (`State.ScopeResolves`), reached from `state` by `lowerStatement` and
`lowerExpr` runs, and ends in a state from which such runs and the restoring of the local
bindings after a code block reach `finalState`. So every state predicate `keep` that these runs
keep holds at its start when it holds at `state`, and, when restoring the local bindings keeps it
too, at `finalState` when it holds at its end.
-/
theorem SurfaceNested.lowered {context : ToClight.Context} {outer inner : Surface.Statement}
    {scope : List Surface.Statement} (nested : SurfaceNested outer inner scope)
    {state finalState : ToClight.State} {lowered : Clight.Statement}
    (lowering : (ToClight.lowerStatement context outer).run state = .ok (lowered, finalState)) :
    ∃ innerState innerFinal innerLowered,
      (ToClight.lowerStatement context inner).run innerState = .ok (innerLowered, innerFinal) ∧
        (innerLowered ≠ .skip → SubStatement innerLowered lowered) ∧
          innerState.ScopeResolves context scope ∧
          ∀ keep : ToClight.State → Prop,
            (∀ statement before result after, keep before →
              (ToClight.lowerStatement context statement).run before = .ok (result, after) →
                keep after) →
            (∀ expression before result after, keep before →
              (ToClight.lowerExpr context expression).run before = .ok (result, after) →
                keep after) →
            (keep state → keep innerState) ∧
              ((∀ (before : ToClight.State) locals, keep before →
                  keep { before with locals := locals }) →
                keep innerFinal → keep finalState) := by
  induction nested with
  | refl =>
      refine ⟨state, finalState, lowered, lowering, fun _ => .refl, ?_,
        fun _ _ _ => ⟨id, fun _ => id⟩⟩
      intro _ _ _ _ _ _ _ member
      cases member
  | codeBlock _ member ih =>
      obtain ⟨parentState, parentFinal, parentLowered, run, parentSub, parentScope,
        parentReach⟩ := ih
      simp only [ToClight.lowerStatement] at run
      obtain ⟨_, s1, getRun, run⟩ := run_bind_ok run
      obtain ⟨result, s2, bodyRun, run⟩ := run_bind_ok run
      obtain ⟨_, s3, modifyRun, run⟩ := run_bind_ok run
      cases run
      simp only [StateT.run_get] at getRun
      cases getRun
      simp only [StateT.run_modify] at modifyRun
      cases modifyRun
      obtain ⟨loweredBefore, middle, loweredBody, beforeRun, restRun, rfl⟩ :=
        ToClight.lowerStatements_append_success bodyRun
      obtain ⟨b, a, innerLowered, innerRun, inList, reach⟩ :=
        ToClight.lowerStatements_member restRun member
      refine ⟨b, a, innerLowered, innerRun, fun nonSkip => ?_,
        ToClight.State.ScopeResolves.of_keeps
          (ToClight.State.ScopeResolves.lowerStatements parentScope beforeRun)
          fun name binding found =>
          (reach _ (statementKeepsLocal context name binding)).1 found,
        fun keep keeps exprKeeps =>
          ⟨fun start => (reach keep keeps).1 (ToClight.lowerStatements_keeps keeps
            ((parentReach keep keeps exprKeeps).1 start) beforeRun),
          fun restore after => (parentReach keep keeps exprKeeps).2 restore
            (restore _ _ ((reach keep keeps).2 after))⟩⟩
      have sub := SubStatement.sourceSeq .refl (List.mem_append_right loweredBefore inList) nonSkip
      exact sub.trans (parentSub fun equal => nonSkip (by rw [equal] at sub; exact sub.eq_skip))
  | label _ member ih =>
      obtain ⟨parentState, parentFinal, parentLowered, run, parentSub, parentScope,
        parentReach⟩ := ih
      simp only [ToClight.lowerStatement] at run
      obtain ⟨identifier, s1, identifierRun, run⟩ := run_bind_ok run
      obtain ⟨result, s2, bodyRun, run⟩ := run_bind_ok run
      cases run
      cases (ToClight.resolveIdentifier_success identifierRun).2
      obtain ⟨loweredBefore, middle, loweredBody, beforeRun, restRun, rfl⟩ :=
        ToClight.lowerStatements_append_success bodyRun
      obtain ⟨b, a, innerLowered, innerRun, inList, reach⟩ :=
        ToClight.lowerStatements_member restRun member
      exact ⟨b, a, innerLowered, innerRun, fun nonSkip =>
        (SubStatement.labelBody (SubStatement.sourceSeq .refl
          (List.mem_append_right loweredBefore inList) nonSkip)).trans (parentSub (by simp)),
        ToClight.State.ScopeResolves.of_keeps
          (ToClight.State.ScopeResolves.lowerStatements parentScope beforeRun)
          fun name binding found =>
          (reach _ (statementKeepsLocal context name binding)).1 found,
        fun keep keeps exprKeeps =>
          ⟨fun start => (reach keep keeps).1 (ToClight.lowerStatements_keeps keeps
            ((parentReach keep keeps exprKeeps).1 start) beforeRun),
          fun restore after => (parentReach keep keeps exprKeeps).2 restore
            ((reach keep keeps).2 after)⟩⟩
  | @ifThen style condition thenBranch elseBranch _ _ ih =>
      obtain ⟨parentState, parentFinal, parentLowered, run, parentSub, parentScope,
        parentReach⟩ := ih
      simp only [ToClight.lowerStatement] at run
      obtain ⟨condition', s1, conditionRun, run⟩ := run_bind_ok run
      obtain ⟨thenLowered, s2, thenRun, run⟩ := run_bind_ok run
      obtain ⟨elseLowered, s3, elseRun, run⟩ := run_bind_ok run
      have final : s3 = parentFinal := by
        split at run <;> cases run <;> rfl
      cases final
      refine ⟨s1, s2, thenLowered, thenRun, fun nonSkip => ?_,
        ToClight.State.ScopeResolves.of_keeps parentScope fun name binding found =>
          exprKeepsLocal context name binding _ _ _ _ found conditionRun,
        fun keep keeps exprKeeps =>
        ⟨fun start => exprKeeps _ _ _ _ ((parentReach keep keeps exprKeeps).1 start) conditionRun,
          fun restore after => (parentReach keep keeps exprKeeps).2 restore
            (keeps _ _ _ _ after elseRun)⟩⟩
      cases thenBranch <;> cases elseBranch <;> (try simp only at run) <;> (try cases run) <;>
        first
        | exact (SubStatement.sequenceSecond (.thenBranch .refl)).trans (parentSub (by simp))
        | (simp only [ToClight.lowerStatement] at thenRun; cases thenRun; exact absurd rfl nonSkip)
  | @ifElse style condition thenBranch elseBranch _ _ ih =>
      obtain ⟨parentState, parentFinal, parentLowered, run, parentSub, parentScope,
        parentReach⟩ := ih
      simp only [ToClight.lowerStatement] at run
      obtain ⟨condition', s1, conditionRun, run⟩ := run_bind_ok run
      obtain ⟨thenLowered, s2, thenRun, run⟩ := run_bind_ok run
      obtain ⟨elseLowered, s3, elseRun, run⟩ := run_bind_ok run
      have final : s3 = parentFinal := by
        split at run <;> cases run <;> rfl
      cases final
      refine ⟨s2, _, elseLowered, elseRun, fun nonSkip => ?_,
        ToClight.State.ScopeResolves.of_keeps parentScope fun name binding found =>
          statementKeepsLocal context name binding _ _ _ _
            (exprKeepsLocal context name binding _ _ _ _ found conditionRun) thenRun,
        fun keep keeps exprKeeps =>
        ⟨fun start => keeps _ _ _ _
          (exprKeeps _ _ _ _ ((parentReach keep keeps exprKeeps).1 start) conditionRun) thenRun,
          (parentReach keep keeps exprKeeps).2⟩⟩
      cases thenBranch <;> cases elseBranch <;> (try simp only at run) <;> (try cases run) <;>
        first
        | exact (SubStatement.sequenceSecond (.elseBranch .refl)).trans (parentSub (by simp))
        | (simp only [ToClight.lowerStatement] at elseRun; cases elseRun; exact absurd rfl nonSkip)
  | @switchArm discriminant arms arm scope before body inner _ armMember arm_eq member ih =>
      obtain ⟨parentState, parentFinal, parentLowered, run, parentSub, parentScope,
        parentReach⟩ := ih
      simp only [ToClight.lowerStatement] at run
      obtain ⟨discriminant', s1, discriminantRun, run⟩ := run_bind_ok run
      obtain ⟨arms', s2, armsRun, run⟩ := run_bind_ok run
      cases run
      obtain ⟨value, armBody⟩ := arm
      change armBody = before ++ body at arm_eq
      subst arm_eq
      obtain ⟨b, a, loweredArm, armRun, isArm, armReach⟩ :=
        ToClight.lowerArms_member armsRun armMember
      obtain ⟨loweredBefore, middle, loweredRest, beforeRun, restRun, rfl⟩ :=
        ToClight.lowerStatements_append_success armRun
      obtain ⟨b', a', innerLowered, innerRun, inList, reach⟩ :=
        ToClight.lowerStatements_member restRun member
      exact ⟨b', a', innerLowered, innerRun, fun nonSkip =>
        (SubStatement.sequenceSecond (SubStatement.switchArm isArm
          (SubStatement.sourceSeq .refl (List.mem_append_right loweredBefore inList)
            nonSkip))).trans (parentSub (by simp)),
        ToClight.State.ScopeResolves.of_keeps (ToClight.State.ScopeResolves.lowerStatements
          (ToClight.State.ScopeResolves.of_keeps parentScope fun name binding found =>
            (armReach _ (statementKeepsLocal context name binding)).1
              (exprKeepsLocal context name binding _ _ _ _ found discriminantRun))
            beforeRun) fun name binding found =>
          (reach _ (statementKeepsLocal context name binding)).1 found,
        fun keep keeps exprKeeps =>
          ⟨fun start => (reach keep keeps).1 (ToClight.lowerStatements_keeps keeps
            ((armReach keep keeps).1 (exprKeeps _ _ _ _ ((parentReach keep keeps exprKeeps).1 start)
              discriminantRun)) beforeRun),
            fun restore after => (parentReach keep keeps exprKeeps).2 restore
              ((armReach keep keeps).2 ((reach keep keeps).2 after))⟩⟩

/-- **A nested label lowers to a nested Clight label.** For every successful lowering of `outer`,
every label `.label name body` nested in `outer` lowers to `.label identifier (sourceSeq
loweredBody)` nested in the lowering of `outer`, where `identifier` is the context's identifier
of `name` and `loweredBody` is one `lowerStatements` run of `body`, from a state where the local
bindings agree with the context's identifiers when they agree at `state`, where every
declaration in the scope of the nesting is resolved, and which keeps every local resolved at
`state`; every state predicate kept by `lowerStatement` and `lowerExpr` runs and by restoring
the local bindings carries from the end of that run to `finalState`. -/
theorem SurfaceNested.loweredLabel {context : ToClight.Context} {outer : Surface.Statement}
    {name : String} {body scope : List Surface.Statement}
    (nested : SurfaceNested outer (.label name body) scope) {state finalState : ToClight.State}
    {lowered : Clight.Statement}
    (lowering : (ToClight.lowerStatement context outer).run state = .ok (lowered, finalState)) :
    ∃ identifier bodyState bodyFinal loweredBody,
      context.identifier name = some identifier ∧
        (ToClight.lowerStatements context body).run bodyState = .ok (loweredBody, bodyFinal) ∧
          SubStatement (.label identifier (Clight.Statement.sourceSeq loweredBody)) lowered ∧
            (state.SourceIdentifiersAgree context → bodyState.SourceIdentifiersAgree context) ∧
              bodyState.ScopeResolves context scope ∧
                (∀ name binding, ToClight.findLocal? name state.locals = some binding →
                  ToClight.findLocal? name bodyState.locals = some binding) ∧
                ∀ keep : ToClight.State → Prop,
                  (∀ statement before result after, keep before →
                    (ToClight.lowerStatement context statement).run before = .ok (result, after) →
                      keep after) →
                  (∀ expression before result after, keep before →
                    (ToClight.lowerExpr context expression).run before = .ok (result, after) →
                      keep after) →
                  (∀ (before : ToClight.State) locals, keep before →
                    keep { before with locals := locals }) →
                  keep bodyFinal → keep finalState := by
  obtain ⟨labelState, _, _, run, sub, labelScope, reach⟩ := nested.lowered lowering
  simp only [ToClight.lowerStatement] at run
  obtain ⟨identifier, s1, identifierRun, run⟩ := run_bind_ok run
  obtain ⟨loweredBody, _, bodyRun, run⟩ := run_bind_ok run
  cases run
  have resolved := ToClight.resolveIdentifier_success identifierRun
  refine ⟨identifier, s1, _, loweredBody, resolved.1, bodyRun, sub (by simp), fun agree => ?_, ?_,
    fun name binding found => ?_, fun keep keeps exprKeeps restore after =>
      (reach keep keeps exprKeeps).2 restore after⟩
  · rw [resolved.2]
    exact (reach _ (ToClight.lowerStatement_preservesSourceIdentifiers context)
      (fun expression =>
        (ToClight.lowerExpr_preservesLocals context expression).preservesSourceIdentifiers)).1
      agree
  · rw [resolved.2]
    exact labelScope
  · rw [resolved.2]
    exact (reach _ (statementKeepsLocal context name binding)
      (exprKeepsLocal context name binding)).1 found

/-- **A nested label of a lowered function body is a resolved placement.** If `outer` lowers to a
statement nested in the body of `function`, whose labels are distinct, every label `.label name
body` nested in `outer` is a `ResolvedLabelPlacement` of one `lowerStatements` run of `body`, at
the context's identifier of `name`, under every continuation, from a state where the local
bindings agree with the context's identifiers when they agree at `state`, where every
declaration in the scope of the nesting is resolved, and which keeps every local resolved at
`state`; every state predicate kept by `lowerStatement` and `lowerExpr` runs and by restoring
the local bindings carries from the end of that run to `finalState`. -/
theorem SurfaceNested.labelPlacement {model : ClightSemantics.Model} {function : Clight.Function}
    {context : ToClight.Context} {outer : Surface.Statement} {name : String}
    {body scope : List Surface.Statement} (nested : SurfaceNested outer (.label name body) scope)
    {state finalState : ToClight.State} {lowered : Clight.Statement}
    (lowering : (ToClight.lowerStatement context outer).run state = .ok (lowered, finalState))
    (inBody : SubStatement lowered function.body) (nodup : function.body.declaredLabels.Nodup)
    (continuation : ClightSemantics.Continuation model) :
    ∃ identifier bodyState bodyFinal loweredBody bodyContinuation,
      context.identifier name = some identifier ∧
        (ToClight.lowerStatements context body).run bodyState = .ok (loweredBody, bodyFinal) ∧
          SemanticBridge.ResolvedLabelPlacement model function continuation bodyContinuation
            identifier loweredBody ∧
            (state.SourceIdentifiersAgree context → bodyState.SourceIdentifiersAgree context) ∧
              bodyState.ScopeResolves context scope ∧
                (∀ name binding, ToClight.findLocal? name state.locals = some binding →
                  ToClight.findLocal? name bodyState.locals = some binding) ∧
                ∀ keep : ToClight.State → Prop,
                  (∀ statement before result after, keep before →
                    (ToClight.lowerStatement context statement).run before = .ok (result, after) →
                      keep after) →
                  (∀ expression before result after, keep before →
                    (ToClight.lowerExpr context expression).run before = .ok (result, after) →
                      keep after) →
                  (∀ (before : ToClight.State) locals, keep before →
                    keep { before with locals := locals }) →
                  keep bodyFinal → keep finalState := by
  obtain ⟨identifier, bodyState, bodyFinal, loweredBody, named, bodyRun, sub, agree, inScope,
    keeps, reach⟩ := nested.loweredLabel lowering
  obtain ⟨bodyContinuation, placement⟩ :=
    (sub.trans inBody).resolvedLabelPlacement nodup continuation
  exact ⟨identifier, bodyState, bodyFinal, loweredBody, bodyContinuation, named, bodyRun, placement,
    agree, inScope, keeps, reach⟩

end CertiLean.EmitC.Simulation
