/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Basic

/-!
# Expression and statement lowering

Properties of expression lowering, and the statement lowerer itself.
`ExpressionLowersWithoutSetup` singles out expressions that lower to a pure Clight
expression, such as locals, integers and subscripts. `PreservesLocals` and
`PreservesVariables` state that a lowering computation keeps the local-binding stack and
the automatic-variable list unchanged; both are closed under the monad operations and
proved for `lowerExpr`, `lowerExprList` and `lowerLValue`. Lemmas follow for
globals, local l-values, singleton argument lists and integers, which also leave the
lowering state unchanged.

The rest of the module defines the statement-level pieces: `assignLValue`, `lowerEffect`
for expressions evaluated for their effects, `declarationType` for automatic
declarations, `lowerArrayInitializers` and `lowerInitializer` with their preservation
lemmas, and finally the mutually recursive `lowerStatement`, `lowerStatements` and
`lowerArms`.
-/

namespace LeanCodegen.EmitC.ToClight

open LeanCodegen.EmitC

open LeanCodegen.CompCert.V318

/--
Every successful lowering of the expression produces no extracted Clight
setup statements. This isolates the expression fragment that remains a pure
Clight expression after `SimplExpr`-shaped lowering.
-/
def ExpressionLowersWithoutSetup
    (context : Context) (expression : Surface.Expr) : Prop :=
  ∀ initialState lowered finalState,
    (lowerExpr context expression).run initialState =
      .ok (lowered, finalState) →
    lowered.setup = []

/-- A local-variable reference `.local name type` lowers without setup statements. -/
theorem ExpressionLowersWithoutSetup.local
    (context : Context) (name : String) (type : Surface.CType) :
    ExpressionLowersWithoutSetup context (.local name type) := by
  intro initialState lowered finalState hlowering
  simp [lowerExpr, getLocal] at hlowering
  split at hlowering
  · cases hlowering
    rfl
  · cases hlowering

/-- An integer literal `.integer value suffix type` lowers without setup statements. -/
theorem ExpressionLowersWithoutSetup.integer
    (context : Context) (value : Nat)
    (suffix : Surface.IntegerSuffix) (type : Surface.CType) :
    ExpressionLowersWithoutSetup context
      (.integer value suffix type) := by
  intro initialState lowered finalState hlowering
  simp only [lowerExpr, integerExpr, StateT.run_bind,
    StateT.run_lift, StateT.run_pure] at hlowering
  cases hresult :
      integerExprResult context value suffix type with
  | error error =>
      rw [hresult] at hlowering
      cases hlowering
  | ok expression =>
      rw [hresult] at hlowering
      cases hlowering
      rfl

/-- A subscript `.subscript array index type` lowers without setup statements when both `array` and `index` do. -/
theorem ExpressionLowersWithoutSetup.subscript
    {context : Context}
    {array index : Surface.Expr}
    {type : Surface.CType}
    (harray :
      ExpressionLowersWithoutSetup context array)
    (hindex :
      ExpressionLowersWithoutSetup context index) :
    ExpressionLowersWithoutSetup context
      (.subscript array index type) := by
  intro initialState lowered finalState hlowering
  rw [lowerExpr, StateT.run_bind] at hlowering
  cases hlowerArray :
      (lowerExpr context array).run initialState with
  | error error =>
      simp only [hlowerArray, Bind.bind, Except.bind] at hlowering
      cases hlowering
  | ok arrayResult =>
      obtain ⟨loweredArray, arrayState⟩ := arrayResult
      simp only [hlowerArray, Bind.bind, Except.bind] at hlowering
      simp only [Bind.bind, Pure.pure, Except.bind, Except.pure,
        StateT.bind, StateT.lift, StateT.pure, StateT.run, liftM,
        MonadLiftT.monadLift, MonadLift.monadLift] at hlowering
      cases hlowerIndex :
          (lowerExpr context index).run arrayState with
      | error error =>
          change
            lowerExpr context index arrayState =
              .error error at hlowerIndex
          simp only [hlowerIndex] at hlowering
          cases hlowering
      | ok indexResult =>
          obtain ⟨loweredIndex, indexState⟩ := indexResult
          change
            lowerExpr context index arrayState =
              .ok (loweredIndex, indexState) at hlowerIndex
          simp only [hlowerIndex] at hlowering
          cases htype : ofType context type with
          | error error =>
              simp only [htype] at hlowering
              cases hlowering
          | ok elementType =>
              simp only [htype] at hlowering
              cases hlowering
              simp [harray _ _ _ hlowerArray,
                hindex _ _ _ hlowerIndex]

/--
A successful run of `computation` followed by restoring the saved stack of
local bindings comes from a successful run of `computation`: the result is
`finish` applied to its result, and the final state is its final state with
the initial local stack.
-/
theorem scoped_run_eq
    {computation : LowerM α}
    {finish : α → β}
    {initialState finalState : State}
    {output : β}
    (lowered :
      (do
        let savedLocals := (← get).locals
        let result ← computation
        modify fun state => { state with locals := savedLocals }
        pure (finish result) : LowerM β).run initialState =
        .ok (output, finalState)) :
    ∃ value middleState,
      computation.run initialState = .ok (value, middleState) ∧
        output = finish value ∧
        finalState = { middleState with locals := initialState.locals } := by
  cases hcomputation : computation.run initialState with
  | error error =>
      simp [StateT.run_bind, hcomputation] at lowered
      change Except.error error = Except.ok (output, finalState) at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      simp [StateT.run_bind, hcomputation] at lowered
      cases lowered
      exact ⟨value, middleState, rfl, rfl, rfl⟩

/--
A checked-lowering computation preserves the exact stack of Surface-C local
bindings whenever it succeeds.
-/
def PreservesLocals (computation : LowerM α) : Prop :=
  ∀ initialState result finalState,
    computation.run initialState = .ok (result, finalState) →
      finalState.locals = initialState.locals

/-- `pure value` leaves the local-binding stack unchanged. -/
theorem PreservesLocals.pure (value : α) :
    PreservesLocals (pure value) := by
  intro initialState result finalState lowered
  simp at lowered
  cases lowered
  rfl

/-- `throw error` leaves the local-binding stack unchanged, vacuously since it never succeeds. -/
theorem PreservesLocals.throw {α : Type} (error : Error) :
    PreservesLocals (throw error : LowerM α) := by
  intro initialState result finalState lowered
  change Except.error error = Except.ok (result, finalState) at lowered
  cases lowered

/-- A lifted `Except` computation that succeeds leaves the lowering state unchanged. -/
theorem lift_run_state {result : Except Error α} {initialState finalState : State} {value : α}
    (lowered : (StateT.lift result : LowerM α).run initialState = .ok (value, finalState)) :
    finalState = initialState := by
  change
    (result.map fun value => (value, initialState)) =
      Except.ok (value, finalState) at lowered
  cases result with
  | error error =>
      change Except.error error = Except.ok (value, finalState) at lowered
      cases lowered
  | ok result =>
      change
        Except.ok (result, initialState) =
          Except.ok (value, finalState) at lowered
      cases lowered
      rfl

/-- Lifting an `Except` result with `StateT.lift` leaves the local-binding stack unchanged. -/
theorem PreservesLocals.lift (result : Except Error α) :
    PreservesLocals (StateT.lift result) := by
  intro _ _ _ lowered
  rw [lift_run_state lowered]

/-- If `computation` and every continuation `next value` leave the local-binding stack unchanged, so does
`computation >>= next`. -/
theorem PreservesLocals.bind
    {computation : LowerM α}
    {next : α → LowerM β}
    (head : PreservesLocals computation)
    (tail : ∀ value, PreservesLocals (next value)) :
    PreservesLocals (computation >>= next) := by
  intro initialState result finalState lowered
  rw [StateT.run_bind] at lowered
  cases hhead : computation.run initialState with
  | error error =>
      rw [hhead] at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      rw [hhead] at lowered
      have middleLocals := head initialState value middleState hhead
      have finalLocals := tail value middleState result finalState lowered
      exact finalLocals.trans middleLocals

/-- `getLocal name` leaves the local-binding stack unchanged. -/
theorem getLocal_preservesLocals (name : String) :
    PreservesLocals (getLocal name) := by
  intro initialState result finalState lowered
  simp [getLocal] at lowered
  split at lowered
  · cases lowered
    rfl
  · cases lowered

/-- `resolveIdentifier context name` leaves the local-binding stack unchanged. -/
theorem resolveIdentifier_preservesLocals (context : Context)
    (name : String) :
    PreservesLocals (resolveIdentifier context name) := by
  intro initialState result finalState lowered
  exact congrArg State.locals (resolveIdentifier_success lowered).2

/-- `integerExpr context value suffix type` leaves the local-binding stack unchanged. -/
theorem integerExpr_preservesLocals (context : Context) (value : Nat)
    (suffix : Surface.IntegerSuffix) (type : Surface.CType) :
    PreservesLocals (integerExpr context value suffix type) := by
  simpa only [integerExpr] using
    PreservesLocals.lift
      (integerExprResult context value suffix type)

/-- `freshTemporary context type` leaves the local-binding stack unchanged. -/
theorem freshTemporary_preservesLocals (context : Context)
    (type : Clight.CType) :
    PreservesLocals (freshTemporary context type) := by
  intro initialState result finalState lowered
  exact freshTemporary_preserves_locals context type initialState
    finalState result lowered

/-- A successful `registerString` changes only the string table and the list of new strings of
the lowering state. -/
theorem registerString_run_eq (context : Context) (value : String)
    {initialState finalState : State} {result : Clight.Ident}
    (lowered :
      (registerString context value).run initialState = .ok (result, finalState)) :
    ∃ stringTable newStrings,
      finalState =
        { initialState with stringTable := stringTable, newStrings := newStrings } := by
  rw [registerString, Utf8.beq_eq] at lowered
  -- The predicate names the instance of `registerString`'s comparison after `Utf8.beq_eq`, `instBEqOfDecidableEq`
  -- over `instDecidableEqString`: `==` on strings would name `String.instLinearOrderPackage` at Lean 4.36.
  cases hfind :
      initialState.stringTable.entries.find?
        (fun entry => @BEq.beq String instBEqOfDecidableEq entry.1 value) with
  | some entry =>
      obtain ⟨existingValue, identifier⟩ := entry
      simp [hfind] at lowered
      cases lowered
      exact ⟨initialState.stringTable, initialState.newStrings, rfl⟩
  | none =>
      cases hidentifier :
          context.identifier
            ("__stringlit_" ++
              initialState.stringTable.nextIndex.repr) with
      | none =>
          simp [hfind, resolveIdentifier,
            hidentifier] at lowered
          change
            Except.error
                (Error.missingIdentifier
                  ("__stringlit_" ++
                    initialState.stringTable.nextIndex.repr)) =
              Except.ok (result, finalState) at lowered
          cases lowered
      | some identifier =>
          simp [hfind, resolveIdentifier,
            hidentifier] at lowered
          cases lowered
          exact ⟨_, _, rfl⟩

/-- `registerString context value` leaves the local-binding stack unchanged. -/
theorem registerString_preservesLocals (context : Context)
    (value : String) :
    PreservesLocals (registerString context value) := by
  intro initialState result finalState lowered
  obtain ⟨_, _, rfl⟩ := registerString_run_eq context value lowered
  rfl

/--
A checked-lowering computation preserves the exact accumulated Clight
automatic-variable list whenever it succeeds.
-/
def PreservesVariables (computation : LowerM α) : Prop :=
  ∀ initialState result finalState,
    computation.run initialState = .ok (result, finalState) →
      finalState.variables = initialState.variables

/-- `pure value` leaves the automatic-variable list unchanged. -/
theorem PreservesVariables.pure (value : α) :
    PreservesVariables (pure value) := by
  intro initialState result finalState lowered
  simp at lowered
  cases lowered
  rfl

/-- `throw error` leaves the automatic-variable list unchanged, vacuously since it never succeeds. -/
theorem PreservesVariables.throw {α : Type} (error : Error) :
    PreservesVariables (throw error : LowerM α) := by
  intro initialState result finalState lowered
  change Except.error error = Except.ok (result, finalState) at lowered
  cases lowered

/-- Lifting an `Except` result with `StateT.lift` leaves the automatic-variable list unchanged. -/
theorem PreservesVariables.lift (result : Except Error α) :
    PreservesVariables (StateT.lift result) := by
  intro initialState value finalState lowered
  change
    (result.map fun value => (value, initialState)) =
      Except.ok (value, finalState) at lowered
  cases result with
  | error error =>
      change Except.error error = Except.ok (value, finalState) at lowered
      cases lowered
  | ok result =>
      change
        Except.ok (result, initialState) =
          Except.ok (value, finalState) at lowered
      cases lowered
      rfl

/-- If `computation` and every continuation `next value` leave the automatic-variable list unchanged, so does
`computation >>= next`. -/
theorem PreservesVariables.bind
    {computation : LowerM α}
    {next : α → LowerM β}
    (head : PreservesVariables computation)
    (tail : ∀ value, PreservesVariables (next value)) :
    PreservesVariables (computation >>= next) := by
  intro initialState result finalState lowered
  rw [StateT.run_bind] at lowered
  cases hhead : computation.run initialState with
  | error error =>
      rw [hhead] at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      rw [hhead] at lowered
      have middleVariables := head initialState value middleState hhead
      have finalVariables := tail value middleState result finalState lowered
      exact finalVariables.trans middleVariables

/-- `getLocal name` leaves the automatic-variable list unchanged. -/
theorem getLocal_preservesVariables (name : String) :
    PreservesVariables (getLocal name) := by
  intro initialState result finalState lowered
  simp [getLocal] at lowered
  split at lowered
  · cases lowered
    rfl
  · cases lowered

/-- `resolveIdentifier context name` leaves the automatic-variable list unchanged. -/
theorem resolveIdentifier_preservesVariables (context : Context)
    (name : String) :
    PreservesVariables (resolveIdentifier context name) := by
  intro initialState result finalState lowered
  exact congrArg State.variables (resolveIdentifier_success lowered).2

/-- `integerExpr context value suffix type` leaves the automatic-variable list unchanged. -/
theorem integerExpr_preservesVariables (context : Context) (value : Nat)
    (suffix : Surface.IntegerSuffix) (type : Surface.CType) :
    PreservesVariables (integerExpr context value suffix type) := by
  simpa only [integerExpr] using
    PreservesVariables.lift
      (integerExprResult context value suffix type)

/-- `freshTemporary context type` leaves the automatic-variable list unchanged. -/
theorem freshTemporary_preservesVariables (context : Context)
    (type : Clight.CType) :
    PreservesVariables (freshTemporary context type) := by
  intro initialState result finalState lowered
  simp [freshTemporary] at lowered
  split at lowered
  · cases lowered
    rfl
  · cases lowered

/-- `registerString context value` leaves the automatic-variable list unchanged. -/
theorem registerString_preservesVariables (context : Context)
    (value : String) :
    PreservesVariables (registerString context value) := by
  intro initialState result finalState lowered
  obtain ⟨_, _, rfl⟩ := registerString_run_eq context value lowered
  rfl

/--
All mutually recursive expression translators preserve the exact local-binding
stack. Calls may allocate temporaries and strings may extend the string table,
but neither operation can add, remove, or replace a Surface-C local.
-/
theorem lowerExpr_preservesLocals (context : Context)
    (expression : Surface.Expr) :
    PreservesLocals (lowerExpr context expression) := by
  apply lowerExpr.induct
    (context := context)
    (motive1 := fun expression =>
      PreservesLocals (lowerExpr context expression))
    (motive2 := fun expression =>
      PreservesLocals (lowerLValue context expression))
    (motive3 := fun expressions =>
      PreservesLocals (lowerExprList context expressions))
  case case1 =>
    intro name type
    rw [lowerExpr]
    exact (getLocal_preservesLocals name).bind fun _ =>
      PreservesLocals.pure _
  case case2 =>
    intro name type
    rw [lowerExpr]
    exact (resolveIdentifier_preservesLocals context name).bind fun _ =>
      (PreservesLocals.lift (ofType context type)).bind fun _ =>
        PreservesLocals.pure _
  case case3 =>
    intro value suffix type
    rw [lowerExpr]
    exact (integerExpr_preservesLocals context value suffix type).bind fun _ =>
      PreservesLocals.pure _
  case case4 =>
    intro value charSignedness mismatch
    rw [lowerExpr]
    simp only [mismatch, ite_eq_left]
    exact PreservesLocals.throw _
  case case5 =>
    intro value charSignedness notMismatch
    rw [lowerExpr]
    simp only [notMismatch]
    exact (registerString_preservesLocals context value).bind fun _ =>
      PreservesLocals.pure _
  case case6 =>
    intro function arguments
    rw [lowerExpr]
    exact PreservesLocals.throw _
  case case7 =>
    intro function arguments type nonvoid functionIH argumentsIH
    simp only [lowerExpr]
    exact functionIH.bind fun _ =>
      argumentsIH.bind fun _ =>
        (PreservesLocals.lift (ofType context type)).bind fun resultType =>
          (freshTemporary_preservesLocals context resultType).bind fun _ =>
            PreservesLocals.pure _
  case case8 =>
    intro type value valueIH
    rw [lowerExpr]
    exact valueIH.bind fun _ =>
      (PreservesLocals.lift (ofType context type)).bind fun _ =>
        PreservesLocals.pure _
  case case9 =>
    intro value type valueIH
    cases value <;> simp only [lowerExpr]
    all_goals
      exact valueIH.bind fun lowered =>
        match lowered.2 with
        | LValue.variable expression =>
            (PreservesLocals.lift (ofType context type)).bind fun _ =>
              PreservesLocals.pure _
        | LValue.temporary identifier =>
            PreservesLocals.throw _
  case case10 =>
    intro operation value type valueIH
    rw [lowerExpr]
    exact valueIH.bind fun _ =>
      (PreservesLocals.lift (ofType context type)).bind fun _ =>
        PreservesLocals.pure _
  case case11 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    rw [lowerExpr]
    simp only [operation_eq]
    exact leftIH.bind fun _ =>
      rightIH.bind fun _ =>
        (PreservesLocals.lift (ofType context type)).bind fun _ =>
          PreservesLocals.pure _
  case case12 =>
    intro operation left right type unsupported
    rw [lowerExpr]
    split
    · rename_i operation' operation_eq
      exact False.elim (unsupported operation' operation_eq)
    · exact PreservesLocals.throw _
  case case13 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    rw [lowerExpr]
    simp only [operation_eq]
    exact leftIH.bind fun _ =>
      rightIH.bind fun _ =>
        (PreservesLocals.lift (ofType context type)).bind fun _ =>
          PreservesLocals.pure _
  case case14 =>
    intro operation left right type unsupported
    rw [lowerExpr]
    split
    · rename_i operation' operation_eq
      exact False.elim (unsupported operation' operation_eq)
    · exact PreservesLocals.throw _
  case case15 =>
    intro measured type
    rw [lowerExpr]
    exact (PreservesLocals.lift (ofType context measured)).bind fun _ =>
      (PreservesLocals.lift (ofType context type)).bind fun _ =>
        PreservesLocals.pure _
  case case16 =>
    intro array index type arrayIH indexIH
    rw [lowerExpr]
    exact arrayIH.bind fun _ =>
      indexIH.bind fun _ =>
        (PreservesLocals.lift (ofType context type)).bind fun _ =>
          PreservesLocals.pure _
  case case17 =>
    intro value valueIH
    simpa only [lowerExpr] using valueIH
  case case18 =>
    intro name type
    rw [lowerLValue]
    exact (getLocal_preservesLocals name).bind fun binding =>
      match binding.kind with
      | LocalKind.variable => PreservesLocals.pure _
      | LocalKind.temporary => PreservesLocals.pure _
  case case19 =>
    intro name type
    rw [lowerLValue]
    exact (resolveIdentifier_preservesLocals context name).bind fun _ =>
      (PreservesLocals.lift (ofType context type)).bind fun _ =>
        PreservesLocals.pure _
  case case20 =>
    intro array index type arrayIH indexIH
    rw [lowerLValue]
    exact arrayIH.bind fun _ =>
      indexIH.bind fun _ =>
        (PreservesLocals.lift (ofType context type)).bind fun _ =>
          PreservesLocals.pure _
  case case21 =>
    intro value valueIH
    simpa only [lowerLValue] using valueIH
  case case22 =>
    intro value notLocal notGlobal notSubscript notParenthesized
    simp only [lowerLValue]
    exact PreservesLocals.throw _
  case case23 =>
    rw [lowerExprList]
    exact PreservesLocals.pure _
  case case24 =>
    intro expression expressions headIH tailIH
    rw [lowerExprList]
    exact headIH.bind fun _ =>
      tailIH.bind fun _ =>
        PreservesLocals.pure _

/--
Lowering a list of Surface-C expressions preserves the exact local-binding
stack whenever it succeeds.
-/
theorem lowerExprList_preservesLocals
    (context : Context) (expressions : List Surface.Expr) :
    PreservesLocals (lowerExprList context expressions) := by
  induction expressions with
  | nil =>
      rw [lowerExprList]
      exact PreservesLocals.pure _
  | cons expression expressions ih =>
      rw [lowerExprList]
      exact (lowerExpr_preservesLocals context expression).bind fun _ =>
        ih.bind fun _ =>
          PreservesLocals.pure _

/--
Lowering a Surface-C l-value preserves the exact local-binding stack whenever
it succeeds.
-/
theorem lowerLValue_preservesLocals (context : Context)
    (expression : Surface.Expr) :
    PreservesLocals (lowerLValue context expression) := by
  apply lowerLValue.induct
    (context := context)
    (motive1 := fun expression =>
      PreservesLocals (lowerExpr context expression))
    (motive2 := fun expression =>
      PreservesLocals (lowerLValue context expression))
    (motive3 := fun expressions =>
      PreservesLocals (lowerExprList context expressions))
  case case1 =>
    intro name type
    exact lowerExpr_preservesLocals context (.local name type)
  case case2 =>
    intro name type
    exact lowerExpr_preservesLocals context (.global name type)
  case case3 =>
    intro value suffix type
    exact lowerExpr_preservesLocals context (.integer value suffix type)
  case case4 =>
    intro value charSignedness mismatch
    exact lowerExpr_preservesLocals context (.string value charSignedness)
  case case5 =>
    intro value charSignedness notMismatch
    exact lowerExpr_preservesLocals context (.string value charSignedness)
  case case6 =>
    intro function arguments
    exact lowerExpr_preservesLocals context
      (.call function arguments .void)
  case case7 =>
    intro function arguments type nonvoid functionIH argumentsIH
    exact lowerExpr_preservesLocals context
      (.call function arguments type)
  case case8 =>
    intro type value valueIH
    exact lowerExpr_preservesLocals context (.cast type value)
  case case9 =>
    intro value type valueIH
    exact lowerExpr_preservesLocals context (.addressOf value type)
  case case10 =>
    intro operation value type valueIH
    exact lowerExpr_preservesLocals context (.unary operation value type)
  case case11 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    exact lowerExpr_preservesLocals context
      (.binary operation left right type)
  case case12 =>
    intro operation left right type unsupported
    exact lowerExpr_preservesLocals context
      (.binary operation left right type)
  case case13 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    exact lowerExpr_preservesLocals context
      (.binaryCompact operation left right type)
  case case14 =>
    intro operation left right type unsupported
    exact lowerExpr_preservesLocals context
      (.binaryCompact operation left right type)
  case case15 =>
    intro measured type
    exact lowerExpr_preservesLocals context (.sizeOf measured type)
  case case16 =>
    intro array index type arrayIH indexIH
    exact lowerExpr_preservesLocals context (.subscript array index type)
  case case17 =>
    intro value valueIH
    exact lowerExpr_preservesLocals context (.parenthesized value)
  case case18 =>
    intro name type
    rw [lowerLValue]
    exact (getLocal_preservesLocals name).bind fun binding =>
      match binding.kind with
      | .variable => PreservesLocals.pure _
      | .temporary => PreservesLocals.pure _
  case case19 =>
    intro name type
    rw [lowerLValue]
    exact (resolveIdentifier_preservesLocals context name).bind fun _ =>
      (PreservesLocals.lift (ofType context type)).bind fun _ =>
        PreservesLocals.pure _
  case case20 =>
    intro array index type arrayIH indexIH
    rw [lowerLValue]
    exact arrayIH.bind fun _ =>
      indexIH.bind fun _ =>
        (PreservesLocals.lift (ofType context type)).bind fun _ =>
          PreservesLocals.pure _
  case case21 =>
    intro value valueIH
    simpa only [lowerLValue] using valueIH
  case case22 =>
    intro value notLocal notGlobal notSubscript notParenthesized
    simp only [lowerLValue]
    exact PreservesLocals.throw _
  case case23 =>
    exact lowerExprList_preservesLocals context []
  case case24 =>
    intro expression expressions headIH tailIH
    exact lowerExprList_preservesLocals context
      (expression :: expressions)

/--
All mutually recursive expression translators preserve the exact accumulated
Clight automatic-variable list.
-/
theorem lowerExpr_preservesVariables (context : Context)
    (expression : Surface.Expr) :
    PreservesVariables (lowerExpr context expression) := by
  apply lowerExpr.induct
    (context := context)
    (motive1 := fun expression =>
      PreservesVariables (lowerExpr context expression))
    (motive2 := fun expression =>
      PreservesVariables (lowerLValue context expression))
    (motive3 := fun expressions =>
      PreservesVariables (lowerExprList context expressions))
  case case1 =>
    intro name type
    rw [lowerExpr]
    exact (getLocal_preservesVariables name).bind fun _ =>
      PreservesVariables.pure _
  case case2 =>
    intro name type
    rw [lowerExpr]
    exact (resolveIdentifier_preservesVariables context name).bind fun _ =>
      (PreservesVariables.lift (ofType context type)).bind fun _ =>
        PreservesVariables.pure _
  case case3 =>
    intro value suffix type
    rw [lowerExpr]
    exact
      (integerExpr_preservesVariables context value suffix type).bind fun _ =>
        PreservesVariables.pure _
  case case4 =>
    intro value charSignedness mismatch
    rw [lowerExpr]
    simp only [mismatch, ite_eq_left]
    exact PreservesVariables.throw _
  case case5 =>
    intro value charSignedness notMismatch
    rw [lowerExpr]
    simp only [notMismatch]
    exact (registerString_preservesVariables context value).bind fun _ =>
      PreservesVariables.pure _
  case case6 =>
    intro function arguments
    rw [lowerExpr]
    exact PreservesVariables.throw _
  case case7 =>
    intro function arguments type nonvoid functionIH argumentsIH
    simp only [lowerExpr]
    exact functionIH.bind fun _ =>
      argumentsIH.bind fun _ =>
        (PreservesVariables.lift (ofType context type)).bind fun resultType =>
          (freshTemporary_preservesVariables context resultType).bind fun _ =>
            PreservesVariables.pure _
  case case8 =>
    intro type value valueIH
    rw [lowerExpr]
    exact valueIH.bind fun _ =>
      (PreservesVariables.lift (ofType context type)).bind fun _ =>
        PreservesVariables.pure _
  case case9 =>
    intro value type valueIH
    cases value <;> simp only [lowerExpr]
    all_goals
      exact valueIH.bind fun lowered =>
        match lowered.2 with
        | LValue.variable expression =>
            (PreservesVariables.lift (ofType context type)).bind fun _ =>
              PreservesVariables.pure _
        | LValue.temporary identifier =>
            PreservesVariables.throw _
  case case10 =>
    intro operation value type valueIH
    rw [lowerExpr]
    exact valueIH.bind fun _ =>
      (PreservesVariables.lift (ofType context type)).bind fun _ =>
        PreservesVariables.pure _
  case case11 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    rw [lowerExpr]
    simp only [operation_eq]
    exact leftIH.bind fun _ =>
      rightIH.bind fun _ =>
        (PreservesVariables.lift (ofType context type)).bind fun _ =>
          PreservesVariables.pure _
  case case12 =>
    intro operation left right type unsupported
    rw [lowerExpr]
    split
    · rename_i operation' operation_eq
      exact False.elim (unsupported operation' operation_eq)
    · exact PreservesVariables.throw _
  case case13 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    rw [lowerExpr]
    simp only [operation_eq]
    exact leftIH.bind fun _ =>
      rightIH.bind fun _ =>
        (PreservesVariables.lift (ofType context type)).bind fun _ =>
          PreservesVariables.pure _
  case case14 =>
    intro operation left right type unsupported
    rw [lowerExpr]
    split
    · rename_i operation' operation_eq
      exact False.elim (unsupported operation' operation_eq)
    · exact PreservesVariables.throw _
  case case15 =>
    intro measured type
    rw [lowerExpr]
    exact (PreservesVariables.lift (ofType context measured)).bind fun _ =>
      (PreservesVariables.lift (ofType context type)).bind fun _ =>
        PreservesVariables.pure _
  case case16 =>
    intro array index type arrayIH indexIH
    rw [lowerExpr]
    exact arrayIH.bind fun _ =>
      indexIH.bind fun _ =>
        (PreservesVariables.lift (ofType context type)).bind fun _ =>
          PreservesVariables.pure _
  case case17 =>
    intro value valueIH
    simpa only [lowerExpr] using valueIH
  case case18 =>
    intro name type
    rw [lowerLValue]
    exact (getLocal_preservesVariables name).bind fun binding =>
      match binding.kind with
      | LocalKind.variable => PreservesVariables.pure _
      | LocalKind.temporary => PreservesVariables.pure _
  case case19 =>
    intro name type
    rw [lowerLValue]
    exact (resolveIdentifier_preservesVariables context name).bind fun _ =>
      (PreservesVariables.lift (ofType context type)).bind fun _ =>
        PreservesVariables.pure _
  case case20 =>
    intro array index type arrayIH indexIH
    rw [lowerLValue]
    exact arrayIH.bind fun _ =>
      indexIH.bind fun _ =>
        (PreservesVariables.lift (ofType context type)).bind fun _ =>
          PreservesVariables.pure _
  case case21 =>
    intro value valueIH
    simpa only [lowerLValue] using valueIH
  case case22 =>
    intro value notLocal notGlobal notSubscript notParenthesized
    simp only [lowerLValue]
    exact PreservesVariables.throw _
  case case23 =>
    rw [lowerExprList]
    exact PreservesVariables.pure _
  case case24 =>
    intro expression expressions headIH tailIH
    rw [lowerExprList]
    exact headIH.bind fun _ =>
      tailIH.bind fun _ =>
        PreservesVariables.pure _

/--
Lowering a list of Surface-C expressions preserves the exact accumulated
Clight automatic-variable list.
-/
theorem lowerExprList_preservesVariables
    (context : Context) (expressions : List Surface.Expr) :
    PreservesVariables (lowerExprList context expressions) := by
  induction expressions with
  | nil =>
      rw [lowerExprList]
      exact PreservesVariables.pure _
  | cons expression expressions ih =>
      rw [lowerExprList]
      exact (lowerExpr_preservesVariables context expression).bind fun _ =>
        ih.bind fun _ =>
          PreservesVariables.pure _

/--
Lowering a Surface-C l-value preserves the exact accumulated Clight
automatic-variable list.
-/
theorem lowerLValue_preservesVariables (context : Context)
    (expression : Surface.Expr) :
    PreservesVariables (lowerLValue context expression) := by
  apply lowerLValue.induct
    (context := context)
    (motive1 := fun expression =>
      PreservesVariables (lowerExpr context expression))
    (motive2 := fun expression =>
      PreservesVariables (lowerLValue context expression))
    (motive3 := fun expressions =>
      PreservesVariables (lowerExprList context expressions))
  case case1 =>
    intro name type
    exact lowerExpr_preservesVariables context (.local name type)
  case case2 =>
    intro name type
    exact lowerExpr_preservesVariables context (.global name type)
  case case3 =>
    intro value suffix type
    exact lowerExpr_preservesVariables context (.integer value suffix type)
  case case4 =>
    intro value charSignedness mismatch
    exact lowerExpr_preservesVariables context (.string value charSignedness)
  case case5 =>
    intro value charSignedness notMismatch
    exact lowerExpr_preservesVariables context (.string value charSignedness)
  case case6 =>
    intro function arguments
    exact lowerExpr_preservesVariables context
      (.call function arguments .void)
  case case7 =>
    intro function arguments type nonvoid functionIH argumentsIH
    exact lowerExpr_preservesVariables context
      (.call function arguments type)
  case case8 =>
    intro type value valueIH
    exact lowerExpr_preservesVariables context (.cast type value)
  case case9 =>
    intro value type valueIH
    exact lowerExpr_preservesVariables context (.addressOf value type)
  case case10 =>
    intro operation value type valueIH
    exact lowerExpr_preservesVariables context (.unary operation value type)
  case case11 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    exact lowerExpr_preservesVariables context
      (.binary operation left right type)
  case case12 =>
    intro operation left right type unsupported
    exact lowerExpr_preservesVariables context
      (.binary operation left right type)
  case case13 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    exact lowerExpr_preservesVariables context
      (.binaryCompact operation left right type)
  case case14 =>
    intro operation left right type unsupported
    exact lowerExpr_preservesVariables context
      (.binaryCompact operation left right type)
  case case15 =>
    intro measured type
    exact lowerExpr_preservesVariables context (.sizeOf measured type)
  case case16 =>
    intro array index type arrayIH indexIH
    exact lowerExpr_preservesVariables context (.subscript array index type)
  case case17 =>
    intro value valueIH
    exact lowerExpr_preservesVariables context (.parenthesized value)
  case case18 =>
    intro name type
    rw [lowerLValue]
    exact (getLocal_preservesVariables name).bind fun binding =>
      match binding.kind with
      | .variable => PreservesVariables.pure _
      | .temporary => PreservesVariables.pure _
  case case19 =>
    intro name type
    rw [lowerLValue]
    exact (resolveIdentifier_preservesVariables context name).bind fun _ =>
      (PreservesVariables.lift (ofType context type)).bind fun _ =>
        PreservesVariables.pure _
  case case20 =>
    intro array index type arrayIH indexIH
    rw [lowerLValue]
    exact arrayIH.bind fun _ =>
      indexIH.bind fun _ =>
        (PreservesVariables.lift (ofType context type)).bind fun _ =>
          PreservesVariables.pure _
  case case21 =>
    intro value valueIH
    simpa only [lowerLValue] using valueIH
  case case22 =>
    intro value notLocal notGlobal notSubscript notParenthesized
    simp only [lowerLValue]
    exact PreservesVariables.throw _
  case case23 =>
    exact lowerExprList_preservesVariables context []
  case case24 =>
    intro expression expressions headIH tailIH
    exact lowerExprList_preservesVariables context
      (expression :: expressions)

/--
Resolving and translating a Surface C global produces its exact Clight
variable expression without changing lowering state.
-/
theorem lower_global_expression
    (context : Context)
    (state : State)
    (name : String)
    (type : Surface.CType)
    (identifier : Clight.Ident)
    (clightType : Clight.CType)
    (identifierResolution :
      context.identifier name = some identifier)
    (typeTranslation :
      ofType context type = .ok clightType) :
    (lowerExpr context (.global name type)).run state =
      .ok
        ({ setup := []
           value := decayArray (.variable identifier clightType) },
          state) := by
  simp [lowerExpr, resolveIdentifier, identifierResolution,
    typeTranslation, Bind.bind, Pure.pure, Except.bind, Except.pure,
    StateT.bind, StateT.lift, StateT.pure, StateT.run,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift]

/--
Resolving and translating a Surface C global as an l-value produces its exact
Clight variable l-value without changing lowering state.
-/
theorem lower_global_lvalue
    (context : Context)
    (state : State)
    (name : String)
    (type : Surface.CType)
    (identifier : Clight.Ident)
    (clightType : Clight.CType)
    (identifierResolution :
      context.identifier name = some identifier)
    (typeTranslation :
      ofType context type = .ok clightType) :
    (lowerLValue context (.global name type)).run state =
      .ok
        (([], .variable (.variable identifier clightType)),
          state) := by
  simp [lowerLValue, resolveIdentifier, identifierResolution,
    typeTranslation, Bind.bind, Pure.pure, Except.bind, Except.pure,
    StateT.bind, StateT.lift, StateT.pure, StateT.run,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift]

/--
Invert successful lowering of any local l-value. The recovered binding is the
exact source-name lookup used by the lowerer, and the lowering neither emits
setup statements nor changes state.
-/
theorem lower_local_lvalue_success
    {context : Context}
    {initialState finalState : State}
    {name : String}
    {surfaceType : Surface.CType}
    {setup : List Clight.Statement}
    {clightLeft : LValue}
    (lowered :
      (lowerLValue context (.local name surfaceType)).run initialState =
        .ok ((setup, clightLeft), finalState)) :
    ∃ binding,
      findLocal? name initialState.locals = some binding ∧
        setup = [] ∧
        clightLeft =
          (match binding.kind with
          | .variable => .variable (localExpr binding)
          | .temporary => .temporary binding.identifier) ∧
        finalState = initialState := by
  cases localResolution :
      findLocal? name initialState.locals with
  | none =>
      simp [lowerLValue, getLocal, localResolution] at lowered
      change
        Except.error (Error.missingLocal name) =
          Except.ok ((setup, clightLeft), finalState)
        at lowered
      cases lowered
  | some binding =>
      cases bindingKind : binding.kind
      · have expected :
            (lowerLValue context
              (.local name surfaceType)).run initialState =
                .ok
                  (([], .variable (localExpr binding)),
                    initialState) := by
          simp [lowerLValue, getLocal, localResolution,
            bindingKind]
          rfl
        have output_eq :=
          Except.ok.inj (expected.symm.trans lowered)
        cases output_eq
        exact
          ⟨binding, rfl, rfl, by simp [bindingKind], rfl⟩
      · have expected :
            (lowerLValue context
              (.local name surfaceType)).run initialState =
                .ok
                  (([], .temporary binding.identifier),
                    initialState) := by
          simp [lowerLValue, getLocal, localResolution,
            bindingKind]
          rfl
        have output_eq :=
          Except.ok.inj (expected.symm.trans lowered)
        cases output_eq
        exact
          ⟨binding, rfl, rfl, by simp [bindingKind], rfl⟩

/--
Lowering a singleton list containing a local expression produces exactly its
bound Clight expression and does not change lowering state.
-/
theorem lower_single_local_expression_list
    (context : Context)
    (state : State)
    (binding : LocalBinding)
    (name : String)
    (type : Surface.CType)
    (localResolution :
      findLocal? name state.locals = some binding) :
    (lowerExprList context [.local name type]).run state =
      .ok
        (([],
          [decayArray (localExpr binding)]),
          state) := by
  have head :
      (lowerExpr context (.local name type)).run state =
        .ok
          ({ setup := []
             value := decayArray (localExpr binding) },
            state) := by
    simp [lowerExpr, getLocal, localResolution]
    rfl
  rw [lowerExprList, StateT.run_bind, head]
  simp [lowerExprList, Bind.bind, Pure.pure, Except.bind, Except.pure,
    StateT.bind, StateT.pure, StateT.run]

/-- Lowering a global expression only consults immutable lowering context. -/
theorem lower_global_expression_preserves_state
    (context : Context)
    (name : String)
    (type : Surface.CType)
    (initialState finalState : State)
    (loweredExpression : LoweredExpr)
    (lowered :
      (lowerExpr context (.global name type)).run initialState =
        .ok (loweredExpression, finalState)) :
    finalState = initialState := by
  simp [lowerExpr, resolveIdentifier] at lowered
  split at lowered
  · simp only [StateT.run_pure] at lowered
    cases typeResult : ofType context type with
    | error error =>
        rw [typeResult] at lowered
        cases lowered
    | ok clightType =>
        simp [typeResult] at lowered
        cases lowered
        rfl
  · cases lowered

/-- A singleton emitted integer-argument list also leaves lowering state unchanged. -/
theorem lower_single_integer_expression_list_preserves_state
    (context : Context)
    (value : Nat)
    (suffix : Surface.IntegerSuffix)
    (type : Surface.CType)
    (initialState finalState : State)
    (statements : List Clight.Statement)
    (expressions : List Clight.Expr)
    (lowered :
      (lowerExprList context
        [.integer value suffix type]).run initialState =
        .ok ((statements, expressions), finalState)) :
    finalState = initialState := by
  simp only [lowerExprList, lowerExpr, integerExpr,
    StateT.run_bind, StateT.run_lift, StateT.run_pure] at lowered
  cases result :
      integerExprResult context value suffix type with
  | error error =>
      rw [result] at lowered
      cases lowered
  | ok expression =>
      simp [result] at lowered
      cases lowered
      rfl

/-- The Clight statement storing `right` into the lowered l-value `left`: `assign` for a stack variable, `setTemp` for a
temporary. -/
def assignLValue (left : LValue) (right : Clight.Expr) : Clight.Statement :=
  match left with
  | .variable left => .assign left right
  | .temporary identifier => .setTemp identifier right

/-- Lower a Surface-C expression evaluated only for its effects to Clight statements: a call becomes its setup followed
by a Clight `call` with no result, parentheses are dropped, and any other expression keeps only its setup statements. -/
def lowerEffect (context : Context) :
    Surface.Expr → LowerM (List Clight.Statement)
  | .call function arguments _ => do
      let function' ← lowerExpr context function
      let arguments' ← lowerExprList context arguments
      pure <| function'.setup ++ arguments'.1 ++
        [.call none function'.value arguments'.2]
  | .parenthesized value =>
      lowerEffect context value
  | value => do
      pure (← lowerExpr context value).setup

/--
Lowering an expression for its effects preserves the exact local-binding
stack whenever it succeeds.
-/
theorem lowerEffect_preservesLocals (context : Context)
    (expression : Surface.Expr) :
    PreservesLocals (lowerEffect context expression) := by
  apply lowerEffect.induct
    (motive := fun expression =>
      PreservesLocals (lowerEffect context expression))
  case case1 =>
    intro function arguments type
    rw [lowerEffect]
    exact (lowerExpr_preservesLocals context function).bind fun _ =>
      (lowerExprList_preservesLocals context arguments).bind fun _ =>
        PreservesLocals.pure _
  case case2 =>
    intro value valueIH
    simpa only [lowerEffect] using valueIH
  case case3 =>
    intro value notCall notParenthesized
    simp only [lowerEffect]
    exact (lowerExpr_preservesLocals context value).bind fun _ =>
      PreservesLocals.pure _

/--
Lowering an expression for its effects preserves the exact accumulated Clight
automatic-variable list.
-/
theorem lowerEffect_preservesVariables (context : Context)
    (expression : Surface.Expr) :
    PreservesVariables (lowerEffect context expression) := by
  apply lowerEffect.induct
    (motive := fun expression =>
      PreservesVariables (lowerEffect context expression))
  case case1 =>
    intro function arguments type
    rw [lowerEffect]
    exact (lowerExpr_preservesVariables context function).bind fun _ =>
      (lowerExprList_preservesVariables context arguments).bind fun _ =>
        PreservesVariables.pure _
  case case2 =>
    intro value valueIH
    simpa only [lowerEffect] using valueIH
  case case3 =>
    intro value notCall notParenthesized
    simp only [lowerEffect]
    exact (lowerExpr_preservesVariables context value).bind fun _ =>
      PreservesVariables.pure _

/-- The completed Surface-C type, Clight type and local kind of an automatic declaration; an incomplete array type takes
its length from a list initializer and fails with `incompleteArrayType` without one. -/
def declarationType (context : Context) (type : Surface.CType)
    (initializer : Option Surface.Initializer) :
    Result (Surface.CType × Clight.CType × LocalKind) := do
  match type with
  | .array element none =>
      let some (.list values) := initializer
        | throw .incompleteArrayType
      let certified := Surface.CType.array element (some values.length)
      pure (certified, ← ofType context certified, .variable)
  | .array _ (some _) =>
      pure (type, ← ofType context type, .variable)
  | _ =>
      pure (type, ← ofType context type, .variable)

/--
Every successful automatic-declaration translation allocates a Clight stack
variable. Initializers affect the completed type and emitted statements, not
the local-binding kind.
-/
theorem declarationType_kind_variable
    (context : Context)
    (surfaceType completeType : Surface.CType)
    (initializer : Option Surface.Initializer)
    (clightType : Clight.CType)
    (kind : LocalKind)
    (hdeclarationType :
      declarationType context surfaceType initializer =
        .ok (completeType, clightType, kind)) :
    kind = .variable := by
  have translatedKind
      (sourceType translatedSurfaceType : Surface.CType)
      (htranslation :
        (do
          let translated ← ofType context sourceType
          pure
            (translatedSurfaceType, translated,
              LocalKind.variable)) =
            .ok (completeType, clightType, kind)) :
      kind = .variable := by
    cases htype : ofType context sourceType <;>
      simp_all [Bind.bind, Pure.pure, Except.bind, Except.pure]
  unfold declarationType at hdeclarationType
  split at hdeclarationType <;>
    try { exact translatedKind _ _ hdeclarationType }
  split at hdeclarationType <;>
    try { exact translatedKind _ _ hdeclarationType } <;>
    simp_all

/--
Successful typing of an uninitialized automatic declaration returns the
original Surface-C type, its exact Clight translation, and variable storage.
-/
theorem declarationType_none_success
    {context : Context}
    {surfaceType completeType : Surface.CType}
    {clightType : Clight.CType}
    {kind : LocalKind}
    (hdeclarationType :
      declarationType context surfaceType none =
        .ok (completeType, clightType, kind)) :
    completeType = surfaceType ∧
      kind = .variable ∧
      ofType context surfaceType = .ok clightType := by
  have translatedType
      (sourceType : Surface.CType)
      (htranslation :
        (do
          let translated ← ofType context sourceType
          pure (sourceType, translated, LocalKind.variable)) =
            .ok (completeType, clightType, kind)) :
      completeType = sourceType ∧
        kind = .variable ∧
        ofType context sourceType = .ok clightType := by
    cases htype : ofType context sourceType <;>
      simp_all [Bind.bind, Pure.pure, Except.bind, Except.pure]
  unfold declarationType at hdeclarationType
  split at hdeclarationType
  · simp_all
  · exact translatedType _ hdeclarationType
  · exact translatedType _ hdeclarationType

/-- Lower the element initializers of an automatic array to one Clight statement per element (its setup followed by a
store at the next index from 0); only expression initializers are supported. -/
def lowerArrayInitializers (context : Context)
    (binding : LocalBinding) (elementType : Surface.CType)
    (values : List Surface.Initializer) :
    LowerM (List Clight.Statement) := do
  let elementType' ← ofType context elementType
  let pointer := pointerType elementType'
  let array := localExpr binding
  let rec go (index : Nat) :
      List Surface.Initializer → LowerM (List Clight.Statement)
    | [] => pure []
    | .expression value :: rest => do
        let value' ← lowerExpr context value
        let indexExpr :=
          Clight.Expr.constInt (UInt32.ofNat index) (intType .signed)
        let left :=
          Clight.Expr.dereference
            (.binary .add array indexExpr pointer)
            elementType'
        let tail ← go (index + 1) rest
        pure <|
          Clight.Statement.makeSeq
              (value'.setup ++ [.assign left value'.value]) ::
            tail
    | _ :: _ =>
        throw .unsupportedInitializer
  go 0 values

/-- Lower the initializer of a declared local `binding`: an expression is assigned to the binding, and a list
initializes an array of the declared length element by element; other initializer forms are rejected. -/
def lowerInitializer (context : Context)
    (binding : LocalBinding) (surfaceType : Surface.CType) :
    Surface.Initializer → LowerM Clight.Statement
  | .expression value => do
      let value' ← lowerExpr context value
      pure <| Clight.Statement.makeSeq <| value'.setup ++
        [assignLValue
          (match binding.kind with
          | .variable => .variable (localExpr binding)
          | .temporary => .temporary binding.identifier)
          value'.value]
  | .list values =>
      match surfaceType with
      | .array element (some declaredLength) => do
          if declaredLength != values.length then
            throw (.arrayLengthMismatch declaredLength values.length)
          pure <| Clight.Statement.sourceSeq
            (← lowerArrayInitializers context binding element values)
      | _ =>
          throw (.expectedArray surfaceType)
  | .designated .. =>
      throw .unsupportedInitializer
  | .listWith .. =>
      throw .unsupportedInitializer

/--
Lowering the elements of a Surface-C array initializer preserves the exact
local-binding stack whenever it succeeds.
-/
theorem lowerArrayInitializers_preservesLocals
    (context : Context) (binding : LocalBinding)
    (elementType : Surface.CType)
    (values : List Surface.Initializer) :
    PreservesLocals
      (lowerArrayInitializers context binding elementType values) := by
  simp only [lowerArrayInitializers]
  apply PreservesLocals.bind
    (PreservesLocals.lift (ofType context elementType))
  intro elementType'
  let pointer := pointerType elementType'
  let array := localExpr binding
  have go :
      ∀ index values,
        PreservesLocals
          (lowerArrayInitializers.go context elementType'
            pointer array index values) := by
    intro index values
    induction values generalizing index with
    | nil =>
        rw [lowerArrayInitializers.go]
        exact PreservesLocals.pure _
    | cons initializer values ih =>
        cases initializer with
        | expression value =>
            rw [lowerArrayInitializers.go]
            exact (lowerExpr_preservesLocals context value).bind fun _ =>
              (ih (index + 1)).bind fun _ =>
                PreservesLocals.pure _
        | list nested =>
            simp only [lowerArrayInitializers.go]
            exact PreservesLocals.throw _
        | designated field value =>
            simp only [lowerArrayInitializers.go]
            exact PreservesLocals.throw _
        | listWith layout values =>
            simp only [lowerArrayInitializers.go]
            exact PreservesLocals.throw _
  exact go 0 values

/--
Lowering the elements of a Surface-C array initializer preserves the exact
accumulated Clight automatic-variable list.
-/
theorem lowerArrayInitializers_preservesVariables
    (context : Context) (binding : LocalBinding)
    (elementType : Surface.CType)
    (values : List Surface.Initializer) :
    PreservesVariables
      (lowerArrayInitializers context binding elementType values) := by
  simp only [lowerArrayInitializers]
  apply PreservesVariables.bind
    (PreservesVariables.lift (ofType context elementType))
  intro elementType'
  let pointer := pointerType elementType'
  let array := localExpr binding
  have go :
      ∀ index values,
        PreservesVariables
          (lowerArrayInitializers.go context elementType'
            pointer array index values) := by
    intro index values
    induction values generalizing index with
    | nil =>
        rw [lowerArrayInitializers.go]
        exact PreservesVariables.pure _
    | cons initializer values ih =>
        cases initializer with
        | expression value =>
            rw [lowerArrayInitializers.go]
            exact (lowerExpr_preservesVariables context value).bind fun _ =>
              (ih (index + 1)).bind fun _ =>
                PreservesVariables.pure _
        | list nested =>
            simp only [lowerArrayInitializers.go]
            exact PreservesVariables.throw _
        | designated field value =>
            simp only [lowerArrayInitializers.go]
            exact PreservesVariables.throw _
        | listWith layout values =>
            simp only [lowerArrayInitializers.go]
            exact PreservesVariables.throw _
  exact go 0 values

/--
Lowering a Surface-C initializer preserves the exact local-binding stack
whenever it succeeds.
-/
theorem lowerInitializer_preservesLocals
    (context : Context) (binding : LocalBinding)
    (surfaceType : Surface.CType)
    (initializer : Surface.Initializer) :
    PreservesLocals
      (lowerInitializer context binding surfaceType initializer) := by
  cases initializer with
  | expression value =>
      rw [lowerInitializer]
      exact (lowerExpr_preservesLocals context value).bind fun _ =>
        PreservesLocals.pure _
  | list values =>
      cases surfaceType with
      | array element length =>
          cases length with
          | none =>
              simp only [lowerInitializer]
              exact PreservesLocals.throw _
          | some declaredLength =>
              rw [lowerInitializer]
              split
              · exact PreservesLocals.throw _
              · exact
                  (lowerArrayInitializers_preservesLocals
                    context binding element values).bind fun _ =>
                      PreservesLocals.pure _
      | _ =>
          simp only [lowerInitializer]
          exact PreservesLocals.throw _
  | designated field value =>
      rw [lowerInitializer]
      exact PreservesLocals.throw _
  | listWith layout values =>
      rw [lowerInitializer]
      exact PreservesLocals.throw _

/--
Lowering a Surface-C initializer preserves the exact accumulated Clight
automatic-variable list.
-/
theorem lowerInitializer_preservesVariables
    (context : Context) (binding : LocalBinding)
    (surfaceType : Surface.CType)
    (initializer : Surface.Initializer) :
    PreservesVariables
      (lowerInitializer context binding surfaceType initializer) := by
  cases initializer with
  | expression value =>
      rw [lowerInitializer]
      exact (lowerExpr_preservesVariables context value).bind fun _ =>
        PreservesVariables.pure _
  | list values =>
      cases surfaceType with
      | array element length =>
          cases length with
          | none =>
              simp only [lowerInitializer]
              exact PreservesVariables.throw _
          | some declaredLength =>
              rw [lowerInitializer]
              split
              · exact PreservesVariables.throw _
              · exact
                  (lowerArrayInitializers_preservesVariables
                    context binding element values).bind fun _ =>
                      PreservesVariables.pure _
      | _ =>
          simp only [lowerInitializer]
          exact PreservesVariables.throw _
  | designated field value =>
      rw [lowerInitializer]
      exact PreservesVariables.throw _
  | listWith layout values =>
      rw [lowerInitializer]
      exact PreservesVariables.throw _

mutual

/-- Lower one Surface-C statement to a Clight statement; \`block\` and \`codeBlock\` restore the incoming local stack
after lowering their body. -/
def lowerStatement (context : Context) :
    Surface.Statement → LowerM Clight.Statement
  | .skip =>
      pure .skip
  | .expression value => do
      pure (Clight.Statement.makeSeq (← lowerEffect context value))
  | .assign left right => do
      let left' ← lowerLValue context left
      let right' ← lowerExpr context right
      pure <| Clight.Statement.makeSeq
        (left'.1 ++ right'.setup ++
          [assignLValue left'.2 right'.value])
  | .declare storage type name initializer => do
      if storage != .automatic then
        throw (.unsupportedStorage storage)
      let (surfaceType, type', kind) ←
        declarationType context type initializer
      let identifier ← resolveIdentifier context name
      let binding := {
        sourceName := name
        identifier := identifier
        type := type'
        kind := kind
      }
      addDeclaredLocal binding
      match initializer with
      | none => pure .skip
      | some value =>
          lowerInitializer context binding surfaceType value
  | .block body => do
      let savedLocals := (← get).locals
      let result ← lowerStatements context body
      modify fun state => { state with locals := savedLocals }
      pure (Clight.Statement.sourceSeq result)
  | .codeBlock body => do
      let savedLocals := (← get).locals
      let result ← lowerStatements context body
      modify fun state => { state with locals := savedLocals }
      pure (Clight.Statement.sourceSeq result)
  | .sequence body => do
      pure (Clight.Statement.sourceSeq
        (← lowerStatements context body))
  | .ifThenElse _ condition thenBranch elseBranch => do
      let condition' ← lowerExpr context condition
      let thenBranch' ← lowerStatement context thenBranch
      let elseBranch' ← lowerStatement context elseBranch
      let conditionSetup :=
        Clight.Statement.makeSeq condition'.setup
      match thenBranch, elseBranch with
      | .skip, .skip =>
          pure (.sequence conditionSetup .skip)
      | _, _ =>
          pure (.sequence conditionSetup
            (.ifThenElse condition'.value
              thenBranch' elseBranch'))
  | .switch discriminant arms => do
      let discriminant' ← lowerExpr context discriminant
      let arms' ← lowerArms context arms
      pure <| .sequence
        (Clight.Statement.makeSeq discriminant'.setup)
        (.switch discriminant'.value arms')
  | .whileLoop condition body => do
      let condition' ← lowerExpr context condition
      let body' ← lowerStatement context body
      let test :=
        Clight.Statement.makeSeq <|
          condition'.setup ++
            [.ifThenElse condition'.value .skip .break]
      pure (.loop (.sequence test body') .skip)
  | .return none =>
      pure (.return none)
  | .return (some value) => do
      let value' ← lowerExpr context value
      pure (.sequence
        (Clight.Statement.makeSeq value'.setup)
        (.return (some value'.value)))
  | .goto label => do
      pure (.goto (← resolveIdentifier context label))
  | .label name body => do
      pure (.label
        (← resolveIdentifier context name)
        (Clight.Statement.sourceSeq
          (← lowerStatements context body)))

termination_by statement => 6 * sizeOf statement + 3
decreasing_by all_goals decreasing_tactic

/-- Lower a Surface-C statement list to Clight statements, one per statement, in order. -/
def lowerStatements (context : Context) :
    List Surface.Statement → LowerM (List Clight.Statement)
  | [] => pure []
  | statement :: statements => do
      let head ← lowerStatement context statement
      let tail ← lowerStatements context statements
      pure (head :: tail)

termination_by statements => 6 * sizeOf statements + 2
decreasing_by all_goals decreasing_tactic

/-- Lower Surface-C switch arms to Clight labeled statements, mapping each optional case value to an `Int` and each body
to a source sequence. -/
def lowerArms (context : Context) :
    List (Option Nat × List Surface.Statement) → LowerM Clight.LabeledStatements
  | [] => pure .nil
  | (value, body) :: arms => do
      let body' :=
        Clight.Statement.sourceSeq (← lowerStatements context body)
      let tail ← lowerArms context arms
      pure (.cons (value.map Int.ofNat) body' tail)

termination_by arms => 6 * sizeOf arms + 1
decreasing_by all_goals decreasing_tactic

end

end LeanCodegen.EmitC.ToClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the functional induction principles of the mutual block of `lowerStatement` (its `induct` and `mutual_induct`, those
of `lowerStatements` and `lowerArms`; `simp` does not take them, so the `#print axioms` line realizes them). -/
attribute [local simp] LeanCodegen.EmitC.ToClight.lowerArms LeanCodegen.EmitC.ToClight.lowerStatement
  LeanCodegen.EmitC.ToClight.lowerStatements
#guard_msgs (drop info) in #print axioms LeanCodegen.EmitC.ToClight.lowerStatement.induct
