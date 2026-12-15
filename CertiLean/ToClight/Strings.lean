/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Function

/-!
# Monotone generated-string registration

The checked Surface-C to Clight lowerer carries a translation-unit-wide table
of generated string literals. Expressions may reuse an existing entry or add
one entry together with its backing global. All other lowering operations
leave those two collections unchanged.

This module packages the resulting state invariant and proves it
compositionally through expressions. Statement, function, and translation
unit consequences are kept here as well so literal simulations can refer to
one compiler invariant rather than reconstructing state histories locally.
-/

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/--
One checked-lowering state extends another string registry when old entries
and backing globals remain present, and every entry not inherited from the
input is backed by the output's generated-string list.
-/
structure StringRegistryExtension (initialState finalState : State) : Prop where
  entries :
    ∀ entry,
      entry ∈ initialState.stringTable.entries →
        entry ∈ finalState.stringTable.entries
  newStrings :
    ∀ entry,
      entry ∈ initialState.newStrings →
        entry ∈ finalState.newStrings
  covered :
    ∀ entry,
      entry ∈ finalState.stringTable.entries →
        entry ∈ initialState.stringTable.entries ∨
          entry ∈ finalState.newStrings

namespace StringRegistryExtension

/-- Every state extends its own string registry. -/
theorem refl (state : State) :
    StringRegistryExtension state state := by
  constructor
  · exact fun _ member => member
  · exact fun _ member => member
  · exact fun _ member => Or.inl member

/-- String-registry extension is transitive: if `initialState` extends to `middleState` and `middleState` to
`finalState`, then `initialState` extends to `finalState`. -/
theorem trans
    {initialState middleState finalState : State}
    (head : StringRegistryExtension initialState middleState)
    (tail : StringRegistryExtension middleState finalState) :
    StringRegistryExtension initialState finalState := by
  constructor
  · intro entry member
    exact tail.entries entry (head.entries entry member)
  · intro entry member
    exact tail.newStrings entry (head.newStrings entry member)
  · intro entry member
    rcases tail.covered entry member with middleMember | finalGenerated
    · rcases head.covered entry middleMember with
        initialMember | middleGenerated
      · exact Or.inl initialMember
      · exact Or.inr (tail.newStrings entry middleGenerated)
    · exact Or.inr finalGenerated

/--
Preservation of the registry projections yields a registry extension.
-/
theorem ofProjections
    {initialState finalState : State}
    (entries :
      finalState.stringTable.entries =
        initialState.stringTable.entries)
    (newStrings :
      finalState.newStrings = initialState.newStrings) :
    StringRegistryExtension initialState finalState := by
  constructor
  · intro entry member
    rw [entries]
    exact member
  · intro entry member
    rw [newStrings]
    exact member
  · intro entry member
    exact Or.inl (entries ▸ member)

end StringRegistryExtension

/-- Every successful run of a computation monotonically extends the registry. -/
def PreservesStringRegistry (computation : LowerM α) : Prop :=
  ∀ initialState result finalState,
    computation.run initialState = .ok (result, finalState) →
      StringRegistryExtension initialState finalState

namespace PreservesStringRegistry

/-- `pure value` monotonically extends the generated-string registry. -/
theorem pure (value : α) :
    PreservesStringRegistry (pure value) := by
  intro initialState result finalState lowered
  simp at lowered
  cases lowered
  exact StringRegistryExtension.refl initialState

/-- `throw error` monotonically extends the generated-string registry, vacuously since it never succeeds. -/
theorem throw {α : Type} (error : Error) :
    PreservesStringRegistry (throw error : LowerM α) := by
  intro initialState result finalState lowered
  change Except.error error = Except.ok (result, finalState) at lowered
  cases lowered

/-- Lifting an `Except` result with `StateT.lift` monotonically extends the generated-string registry. -/
theorem lift (result : Except Error α) :
    PreservesStringRegistry (StateT.lift result) := by
  intro initialState _ _ lowered
  rw [lift_run_state lowered]
  exact StringRegistryExtension.refl initialState

/-- If `computation` and every continuation `next value` monotonically extend the generated-string registry, so does
`computation >>= next`. -/
theorem bind
    {computation : LowerM α}
    {next : α → LowerM β}
    (head : PreservesStringRegistry computation)
    (tail : ∀ value, PreservesStringRegistry (next value)) :
    PreservesStringRegistry (computation >>= next) := by
  intro initialState result finalState lowered
  rw [StateT.run_bind] at lowered
  cases hhead : computation.run initialState with
  | error error =>
      rw [hhead] at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      rw [hhead] at lowered
      exact
        (head initialState value middleState hhead).trans
          (tail value middleState result finalState lowered)

end PreservesStringRegistry

/-- `getLocal name` monotonically extends the generated-string registry. -/
theorem getLocal_preservesStringRegistry (name : String) :
    PreservesStringRegistry (getLocal name) := by
  intro initialState result finalState lowered
  simp [getLocal] at lowered
  split at lowered
  · cases lowered
    exact StringRegistryExtension.refl initialState
  · cases lowered

/-- `resolveIdentifier context name` monotonically extends the generated-string registry. -/
theorem resolveIdentifier_preservesStringRegistry
    (context : Context) (name : String) :
    PreservesStringRegistry (resolveIdentifier context name) := by
  intro initialState result finalState lowered
  rw [(resolveIdentifier_success lowered).2]
  exact StringRegistryExtension.refl initialState

/-- `integerExpr context value suffix type` monotonically extends the generated-string registry. -/
theorem integerExpr_preservesStringRegistry
    (context : Context) (value : Nat)
    (suffix : Surface.IntegerSuffix) (type : Surface.CType) :
    PreservesStringRegistry (integerExpr context value suffix type) := by
  simpa only [integerExpr] using
    PreservesStringRegistry.lift
      (integerExprResult context value suffix type)

/-- `freshTemporary context type` monotonically extends the generated-string registry. -/
theorem freshTemporary_preservesStringRegistry
    (context : Context) (type : Clight.CType) :
    PreservesStringRegistry (freshTemporary context type) := by
  intro initialState result finalState lowered
  simp [freshTemporary] at lowered
  split at lowered
  · cases lowered
    exact StringRegistryExtension.ofProjections rfl rfl
  · cases lowered

/--
Registering a string either reuses an inherited entry or adds the same pair
to both the registry and its backing-global accumulator.
-/
theorem registerString_preservesStringRegistry
    (context : Context) (value : String) :
    PreservesStringRegistry (registerString context value) := by
  intro initialState result finalState lowered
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
      exact StringRegistryExtension.refl initialState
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
          constructor
          · intro entry member
            exact List.mem_cons_of_mem _ member
          · intro entry member
            exact List.mem_cons_of_mem _ member
          · intro entry member
            rcases entry with ⟨entryValue, entryIdentifier⟩
            simp only [List.mem_cons] at member ⊢
            rcases member with head | tail
            · exact Or.inr (Or.inl head)
            · exact Or.inl tail

/-- The identifier returned by string registration names that exact value. -/
theorem registerString_result_mem
    {context : Context}
    {initialState finalState : State}
    {value : String}
    {identifier : Clight.Ident}
    (lowered :
      (registerString context value).run initialState =
        .ok (identifier, finalState)) :
    (value, identifier) ∈ finalState.stringTable.entries := by
  rw [registerString, Utf8.beq_eq] at lowered
  -- The predicate names the instance of `registerString`'s comparison after `Utf8.beq_eq`, `instBEqOfDecidableEq`
  -- over `instDecidableEqString`: `==` on strings would name `String.instLinearOrderPackage` at Lean 4.36, and
  -- `of_decide_eq_true` below needs no `LawfulBEq String` instance (Lean 4.36 derives that one from the same package).
  cases hfind :
      initialState.stringTable.entries.find?
        (fun entry => @BEq.beq String instBEqOfDecidableEq entry.1 value) with
  | some entry =>
      obtain ⟨existingValue, existingIdentifier⟩ := entry
      have member :=
        List.mem_of_find?_eq_some hfind
      have predicateTrue :
          @BEq.beq String instBEqOfDecidableEq (existingValue, existingIdentifier).1 value = true :=
        List.find?_some
          (p := fun entry : String × Clight.Ident => @BEq.beq String instBEqOfDecidableEq entry.1 value)
          (a := (existingValue, existingIdentifier))
          (l := initialState.stringTable.entries)
          hfind
      have valueEq :
          existingValue = value :=
        of_decide_eq_true predicateTrue
      simp [hfind] at lowered
      cases lowered
      simpa [valueEq] using member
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
              Except.ok (identifier, finalState) at lowered
          cases lowered
      | some generatedIdentifier =>
          simp [hfind, resolveIdentifier,
            hidentifier] at lowered
          cases lowered
          exact List.mem_cons_self

/-- `addLocal binding` monotonically extends the generated-string registry. -/
theorem addLocal_preservesStringRegistry (binding : LocalBinding) :
    PreservesStringRegistry (addLocal binding) := by
  intro initialState result finalState lowered
  simp [addLocal, getThe, MonadState.get, MonadStateOf.get,
    MonadExcept.throw, MonadExceptOf.throw, throwThe, modify,
    MonadState.modifyGet, MonadStateOf.modifyGet,
    StateT.get, StateT.run, StateT.bind,
    Bind.bind, Pure.pure, Except.bind, Except.pure] at lowered
  split at lowered
  · cases lowered
  · cases lowered
    exact StringRegistryExtension.ofProjections rfl rfl

/-- `addDeclaredLocal binding` monotonically extends the generated-string registry. -/
theorem addDeclaredLocal_preservesStringRegistry
    (binding : LocalBinding) :
    PreservesStringRegistry (addDeclaredLocal binding) := by
  rw [addDeclaredLocal]
  exact (addLocal_preservesStringRegistry binding).bind fun _ =>
    match binding.kind with
    | .variable => by
        intro initialState result finalState lowered
        simp [modify, MonadState.modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, StateT.run] at lowered
        cases lowered
        exact StringRegistryExtension.ofProjections rfl rfl
    | .temporary => by
        intro initialState result finalState lowered
        simp [modify, MonadState.modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, StateT.run] at lowered
        cases lowered
        exact StringRegistryExtension.ofProjections rfl rfl

/--
Restoring a block's local stack does not alter registry effects produced by
the enclosed computation.
-/
theorem scoped_preservesStringRegistry
    (computation : LowerM α)
    (finish : α → β)
    (preserves : PreservesStringRegistry computation) :
    PreservesStringRegistry (do
      let savedLocals := (← get).locals
      let result ← computation
      modify fun state => { state with locals := savedLocals }
      pure (finish result)) := by
  intro initialState result finalState lowered
  obtain ⟨value, middleState, hcomputation, rfl, rfl⟩ := scoped_run_eq lowered
  exact
    (preserves initialState value middleState hcomputation).trans
      (StringRegistryExtension.ofProjections rfl rfl)

/--
All mutually recursive expression translators monotonically extend the
generated-string registry.
-/
theorem lowerExpr_preservesStringRegistry
    (context : Context) (expression : Surface.Expr) :
    PreservesStringRegistry (lowerExpr context expression) := by
  apply lowerExpr.induct
    (context := context)
    (motive1 := fun expression =>
      PreservesStringRegistry (lowerExpr context expression))
    (motive2 := fun expression =>
      PreservesStringRegistry (lowerLValue context expression))
    (motive3 := fun expressions =>
      PreservesStringRegistry (lowerExprList context expressions))
  case case1 =>
    intro name type
    rw [lowerExpr]
    exact (getLocal_preservesStringRegistry name).bind fun _ =>
      PreservesStringRegistry.pure _
  case case2 =>
    intro name type
    rw [lowerExpr]
    exact
      (resolveIdentifier_preservesStringRegistry context name).bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
          PreservesStringRegistry.pure _
  case case3 =>
    intro value suffix type
    rw [lowerExpr]
    exact
      (integerExpr_preservesStringRegistry
        context value suffix type).bind fun _ =>
          PreservesStringRegistry.pure _
  case case4 =>
    intro value charSignedness mismatch
    rw [lowerExpr]
    simp only [mismatch, ite_eq_left]
    exact PreservesStringRegistry.throw _
  case case5 =>
    intro value charSignedness notMismatch
    rw [lowerExpr]
    simp only [notMismatch]
    exact
      (registerString_preservesStringRegistry context value).bind fun _ =>
        PreservesStringRegistry.pure _
  case case6 =>
    intro function arguments
    rw [lowerExpr]
    exact PreservesStringRegistry.throw _
  case case7 =>
    intro function arguments type nonvoid functionIH argumentsIH
    simp only [lowerExpr]
    exact functionIH.bind fun _ =>
      argumentsIH.bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind
          fun resultType =>
            (freshTemporary_preservesStringRegistry
              context resultType).bind fun _ =>
                PreservesStringRegistry.pure _
  case case8 =>
    intro type value valueIH
    rw [lowerExpr]
    exact valueIH.bind fun _ =>
      (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
        PreservesStringRegistry.pure _
  case case9 =>
    intro value type valueIH
    cases value <;> simp only [lowerExpr]
    all_goals
      exact valueIH.bind fun lowered =>
        match lowered.2 with
        | LValue.variable expression =>
            (PreservesStringRegistry.lift
              (ofType context type)).bind fun _ =>
                PreservesStringRegistry.pure _
        | LValue.temporary identifier =>
            PreservesStringRegistry.throw _
  case case10 =>
    intro operation value type valueIH
    rw [lowerExpr]
    exact valueIH.bind fun _ =>
      (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
        PreservesStringRegistry.pure _
  case case11 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    rw [lowerExpr]
    simp only [operation_eq]
    exact leftIH.bind fun _ =>
      rightIH.bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
          PreservesStringRegistry.pure _
  case case12 =>
    intro operation left right type unsupported
    rw [lowerExpr]
    split
    · rename_i operation' operation_eq
      exact False.elim (unsupported operation' operation_eq)
    · exact PreservesStringRegistry.throw _
  case case13 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    rw [lowerExpr]
    simp only [operation_eq]
    exact leftIH.bind fun _ =>
      rightIH.bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
          PreservesStringRegistry.pure _
  case case14 =>
    intro operation left right type unsupported
    rw [lowerExpr]
    split
    · rename_i operation' operation_eq
      exact False.elim (unsupported operation' operation_eq)
    · exact PreservesStringRegistry.throw _
  case case15 =>
    intro measured type
    rw [lowerExpr]
    exact
      (PreservesStringRegistry.lift (ofType context measured)).bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
          PreservesStringRegistry.pure _
  case case16 =>
    intro array index type arrayIH indexIH
    rw [lowerExpr]
    exact arrayIH.bind fun _ =>
      indexIH.bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
          PreservesStringRegistry.pure _
  case case17 =>
    intro value valueIH
    simpa only [lowerExpr] using valueIH
  case case18 =>
    intro name type
    rw [lowerLValue]
    exact (getLocal_preservesStringRegistry name).bind fun binding =>
      match binding.kind with
      | .variable => PreservesStringRegistry.pure _
      | .temporary => PreservesStringRegistry.pure _
  case case19 =>
    intro name type
    rw [lowerLValue]
    exact
      (resolveIdentifier_preservesStringRegistry context name).bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
          PreservesStringRegistry.pure _
  case case20 =>
    intro array index type arrayIH indexIH
    rw [lowerLValue]
    exact arrayIH.bind fun _ =>
      indexIH.bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
          PreservesStringRegistry.pure _
  case case21 =>
    intro value valueIH
    simpa only [lowerLValue] using valueIH
  case case22 =>
    intro value notLocal notGlobal notSubscript notParenthesized
    simp only [lowerLValue]
    exact PreservesStringRegistry.throw _
  case case23 =>
    rw [lowerExprList]
    exact PreservesStringRegistry.pure _
  case case24 =>
    intro expression expressions headIH tailIH
    rw [lowerExprList]
    exact headIH.bind fun _ =>
      tailIH.bind fun _ =>
        PreservesStringRegistry.pure _

/-- `lowerExprList context expressions` monotonically extends the generated-string registry. -/
theorem lowerExprList_preservesStringRegistry
    (context : Context) (expressions : List Surface.Expr) :
    PreservesStringRegistry (lowerExprList context expressions) := by
  induction expressions with
  | nil =>
      rw [lowerExprList]
      exact PreservesStringRegistry.pure _
  | cons expression expressions ih =>
      rw [lowerExprList]
      exact
        (lowerExpr_preservesStringRegistry context expression).bind fun _ =>
          ih.bind fun _ =>
            PreservesStringRegistry.pure _

/-- `lowerLValue context expression` monotonically extends the generated-string registry. -/
theorem lowerLValue_preservesStringRegistry
    (context : Context) (expression : Surface.Expr) :
    PreservesStringRegistry (lowerLValue context expression) := by
  apply lowerLValue.induct
    (context := context)
    (motive1 := fun expression =>
      PreservesStringRegistry (lowerExpr context expression))
    (motive2 := fun expression =>
      PreservesStringRegistry (lowerLValue context expression))
    (motive3 := fun expressions =>
      PreservesStringRegistry (lowerExprList context expressions))
  case case1 =>
    intro name type
    exact lowerExpr_preservesStringRegistry context (.local name type)
  case case2 =>
    intro name type
    exact lowerExpr_preservesStringRegistry context (.global name type)
  case case3 =>
    intro value suffix type
    exact
      lowerExpr_preservesStringRegistry context
        (.integer value suffix type)
  case case4 =>
    intro value charSignedness mismatch
    exact
      lowerExpr_preservesStringRegistry context
        (.string value charSignedness)
  case case5 =>
    intro value charSignedness notMismatch
    exact
      lowerExpr_preservesStringRegistry context
        (.string value charSignedness)
  case case6 =>
    intro function arguments
    exact
      lowerExpr_preservesStringRegistry context
        (.call function arguments .void)
  case case7 =>
    intro function arguments type nonvoid functionIH argumentsIH
    exact
      lowerExpr_preservesStringRegistry context
        (.call function arguments type)
  case case8 =>
    intro type value valueIH
    exact lowerExpr_preservesStringRegistry context (.cast type value)
  case case9 =>
    intro value type valueIH
    exact
      lowerExpr_preservesStringRegistry context (.addressOf value type)
  case case10 =>
    intro operation value type valueIH
    exact
      lowerExpr_preservesStringRegistry context
        (.unary operation value type)
  case case11 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    exact
      lowerExpr_preservesStringRegistry context
        (.binary operation left right type)
  case case12 =>
    intro operation left right type unsupported
    exact
      lowerExpr_preservesStringRegistry context
        (.binary operation left right type)
  case case13 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    exact
      lowerExpr_preservesStringRegistry context
        (.binaryCompact operation left right type)
  case case14 =>
    intro operation left right type unsupported
    exact
      lowerExpr_preservesStringRegistry context
        (.binaryCompact operation left right type)
  case case15 =>
    intro measured type
    exact
      lowerExpr_preservesStringRegistry context (.sizeOf measured type)
  case case16 =>
    intro array index type arrayIH indexIH
    exact
      lowerExpr_preservesStringRegistry context
        (.subscript array index type)
  case case17 =>
    intro value valueIH
    exact
      lowerExpr_preservesStringRegistry context (.parenthesized value)
  case case18 =>
    intro name type
    rw [lowerLValue]
    exact (getLocal_preservesStringRegistry name).bind fun binding =>
      match binding.kind with
      | .variable => PreservesStringRegistry.pure _
      | .temporary => PreservesStringRegistry.pure _
  case case19 =>
    intro name type
    rw [lowerLValue]
    exact
      (resolveIdentifier_preservesStringRegistry context name).bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
          PreservesStringRegistry.pure _
  case case20 =>
    intro array index type arrayIH indexIH
    rw [lowerLValue]
    exact arrayIH.bind fun _ =>
      indexIH.bind fun _ =>
        (PreservesStringRegistry.lift (ofType context type)).bind fun _ =>
          PreservesStringRegistry.pure _
  case case21 =>
    intro value valueIH
    simpa only [lowerLValue] using valueIH
  case case22 =>
    intro value notLocal notGlobal notSubscript notParenthesized
    simp only [lowerLValue]
    exact PreservesStringRegistry.throw _
  case case23 =>
    exact lowerExprList_preservesStringRegistry context []
  case case24 =>
    intro expression expressions headIH tailIH
    exact
      lowerExprList_preservesStringRegistry context
        (expression :: expressions)

/-- Effect-only expression lowering monotonically extends the registry. -/
theorem lowerEffect_preservesStringRegistry
    (context : Context) (expression : Surface.Expr) :
    PreservesStringRegistry (lowerEffect context expression) := by
  apply lowerEffect.induct
    (motive := fun expression =>
      PreservesStringRegistry (lowerEffect context expression))
  case case1 =>
    intro function arguments type
    rw [lowerEffect]
    exact
      (lowerExpr_preservesStringRegistry context function).bind fun _ =>
        (lowerExprList_preservesStringRegistry
          context arguments).bind fun _ =>
            PreservesStringRegistry.pure _
  case case2 =>
    intro value valueIH
    simpa only [lowerEffect] using valueIH
  case case3 =>
    intro value notCall notParenthesized
    simp only [lowerEffect]
    exact (lowerExpr_preservesStringRegistry context value).bind fun _ =>
      PreservesStringRegistry.pure _

/-- Array-initializer lowering monotonically extends the registry. -/
theorem lowerArrayInitializers_preservesStringRegistry
    (context : Context) (binding : LocalBinding)
    (elementType : Surface.CType)
    (values : List Surface.Initializer) :
    PreservesStringRegistry
      (lowerArrayInitializers context binding elementType values) := by
  simp only [lowerArrayInitializers]
  apply PreservesStringRegistry.bind
    (PreservesStringRegistry.lift (ofType context elementType))
  intro elementType'
  let pointer := pointerType elementType'
  let array := localExpr binding
  have go :
      ∀ index values,
        PreservesStringRegistry
          (lowerArrayInitializers.go context elementType'
            pointer array index values) := by
    intro index values
    induction values generalizing index with
    | nil =>
        rw [lowerArrayInitializers.go]
        exact PreservesStringRegistry.pure _
    | cons initializer values ih =>
        cases initializer with
        | expression value =>
            rw [lowerArrayInitializers.go]
            exact
              (lowerExpr_preservesStringRegistry
                context value).bind fun _ =>
                  (ih (index + 1)).bind fun _ =>
                    PreservesStringRegistry.pure _
        | list nested =>
            simp only [lowerArrayInitializers.go]
            exact PreservesStringRegistry.throw _
        | designated field value =>
            simp only [lowerArrayInitializers.go]
            exact PreservesStringRegistry.throw _
        | listWith layout values =>
            simp only [lowerArrayInitializers.go]
            exact PreservesStringRegistry.throw _
  exact go 0 values

/-- Automatic-initializer lowering monotonically extends the registry. -/
theorem lowerInitializer_preservesStringRegistry
    (context : Context) (binding : LocalBinding)
    (surfaceType : Surface.CType)
    (initializer : Surface.Initializer) :
    PreservesStringRegistry
      (lowerInitializer context binding surfaceType initializer) := by
  cases initializer with
  | expression value =>
      rw [lowerInitializer]
      exact (lowerExpr_preservesStringRegistry context value).bind fun _ =>
        PreservesStringRegistry.pure _
  | list values =>
      cases surfaceType with
      | array element length =>
          cases length with
          | none =>
              simp only [lowerInitializer]
              exact PreservesStringRegistry.throw _
          | some declaredLength =>
              rw [lowerInitializer]
              split
              · exact PreservesStringRegistry.throw _
              · exact
                  (lowerArrayInitializers_preservesStringRegistry
                    context binding element values).bind fun _ =>
                      PreservesStringRegistry.pure _
      | _ =>
          simp only [lowerInitializer]
          exact PreservesStringRegistry.throw _
  | designated field value =>
      rw [lowerInitializer]
      exact PreservesStringRegistry.throw _
  | listWith layout values =>
      rw [lowerInitializer]
      exact PreservesStringRegistry.throw _

/--
Every successful statement, switch-arm, and statement-list lowering
monotonically extends the generated-string registry.
-/
theorem lowerStatement_preservesStringRegistry
    (context : Context) (statement : Surface.Statement) :
    PreservesStringRegistry (lowerStatement context statement) := by
  apply lowerStatement.induct
    (context := context)
    (motive1 := fun statement =>
      PreservesStringRegistry (lowerStatement context statement))
    (motive2 := fun arms =>
      PreservesStringRegistry (lowerArms context arms))
    (motive3 := fun statements =>
      PreservesStringRegistry (lowerStatements context statements))
  case case1 =>
    rw [lowerStatement]
    exact PreservesStringRegistry.pure _
  case case2 =>
    intro value
    rw [lowerStatement]
    exact
      (lowerEffect_preservesStringRegistry context value).bind fun _ =>
        PreservesStringRegistry.pure _
  case case3 =>
    intro left right
    rw [lowerStatement]
    exact
      (lowerLValue_preservesStringRegistry context left).bind fun _ =>
        (lowerExpr_preservesStringRegistry context right).bind fun _ =>
          PreservesStringRegistry.pure _
  case case4 =>
    intro storage type name initializer unsupported
    rw [lowerStatement]
    simp only [unsupported, ite_eq_left]
    exact PreservesStringRegistry.throw _
  case case5 =>
    intro storage type name initializer supported
    rw [lowerStatement]
    simp only [supported]
    exact
      (PreservesStringRegistry.lift
          (declarationType context type initializer)).bind
        fun declaration =>
          match declaration with
          | (surfaceType, type', kind) =>
              (resolveIdentifier_preservesStringRegistry
                context name).bind fun identifier =>
                let binding : LocalBinding := {
                  sourceName := name
                  identifier := identifier
                  type := type'
                  kind := kind
                }
                (addDeclaredLocal_preservesStringRegistry binding).bind
                  fun _ =>
                    match initializer with
                    | none => PreservesStringRegistry.pure _
                    | some value =>
                        lowerInitializer_preservesStringRegistry
                          context binding surfaceType value
  case case6 =>
    intro body bodyIH
    rw [lowerStatement]
    exact
      scoped_preservesStringRegistry (lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq bodyIH
  case case7 =>
    intro body bodyIH
    rw [lowerStatement]
    exact
      scoped_preservesStringRegistry (lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq bodyIH
  case case8 =>
    intro body bodyIH
    rw [lowerStatement]
    exact bodyIH.bind fun _ =>
      PreservesStringRegistry.pure _
  case case9 =>
    intro style condition thenBranch elseBranch thenIH elseIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesStringRegistry context condition).bind
        fun condition' =>
          thenIH.bind fun thenBranch' =>
            elseIH.bind fun elseBranch' =>
              by
                cases thenBranch <;> cases elseBranch <;>
                  exact PreservesStringRegistry.pure _
  case case10 =>
    intro discriminant arms armsIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesStringRegistry context discriminant).bind
        fun _ =>
          armsIH.bind fun _ =>
            PreservesStringRegistry.pure _
  case case11 =>
    intro condition body bodyIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesStringRegistry context condition).bind fun _ =>
        bodyIH.bind fun _ =>
          PreservesStringRegistry.pure _
  case case12 =>
    rw [lowerStatement]
    exact PreservesStringRegistry.pure _
  case case13 =>
    intro value
    rw [lowerStatement]
    exact
      (lowerExpr_preservesStringRegistry context value).bind fun _ =>
        PreservesStringRegistry.pure _
  case case14 =>
    intro label
    rw [lowerStatement]
    exact
      (resolveIdentifier_preservesStringRegistry context label).bind
        fun _ =>
          PreservesStringRegistry.pure _
  case case15 =>
    intro name body bodyIH
    rw [lowerStatement]
    exact
      (resolveIdentifier_preservesStringRegistry context name).bind
        fun _ =>
          bodyIH.bind fun _ =>
            PreservesStringRegistry.pure _
  case case16 =>
    rw [lowerArms]
    exact PreservesStringRegistry.pure _
  case case17 =>
    intro value body arms bodyIH armsIH
    rw [lowerArms]
    exact bodyIH.bind fun _ =>
      armsIH.bind fun _ =>
        PreservesStringRegistry.pure _
  case case18 =>
    rw [lowerStatements]
    exact PreservesStringRegistry.pure _
  case case19 =>
    intro statement statements headIH tailIH
    rw [lowerStatements]
    exact headIH.bind fun _ =>
      tailIH.bind fun _ =>
        PreservesStringRegistry.pure _

/-- `lowerStatements context statements` monotonically extends the generated-string registry. -/
theorem lowerStatements_preservesStringRegistry
    (context : Context) (statements : List Surface.Statement) :
    PreservesStringRegistry (lowerStatements context statements) := by
  induction statements with
  | nil =>
      rw [lowerStatements]
      exact PreservesStringRegistry.pure _
  | cons statement statements ih =>
      rw [lowerStatements]
      exact
        (lowerStatement_preservesStringRegistry
          context statement).bind fun _ =>
            ih.bind fun _ =>
              PreservesStringRegistry.pure _

/-- `addParameter context parameter` monotonically extends the generated-string registry. -/
theorem addParameter_preservesStringRegistry
    (context : Context) (parameter : Surface.Parameter) :
    PreservesStringRegistry (addParameter context parameter) := by
  cases hname : parameter.name with
  | none =>
      simp [addParameter, hname]
      exact PreservesStringRegistry.throw _
  | some name =>
      rw [addParameter]
      simp only [hname]
      exact
        (resolveIdentifier_preservesStringRegistry context name).bind
          fun _ =>
            (PreservesStringRegistry.lift
              (ofType context parameter.type)).bind fun type =>
                (addLocal_preservesStringRegistry {
                  sourceName := name
                  identifier := _
                  type := type
                  kind := .variable
                }).bind fun _ =>
                  PreservesStringRegistry.pure _

/-- Adding all `parameters` with `addParameter context` monotonically extends the generated-string registry. -/
theorem addParameters_preservesStringRegistry
    (context : Context) (parameters : List Surface.Parameter) :
    PreservesStringRegistry
      (parameters.mapM (addParameter context)) := by
  induction parameters with
  | nil =>
      rw [List.mapM_nil]
      exact PreservesStringRegistry.pure _
  | cons parameter parameters ih =>
      rw [List.mapM_cons]
      exact
        (addParameter_preservesStringRegistry
          context parameter).bind fun _ =>
            ih.bind fun _ =>
              PreservesStringRegistry.pure _

/-- The stateful part of checked lowering for one Surface-C function. -/
def functionComputation
    (context : Context)
    (definition : Surface.FunctionDefinition) :
    LowerM
      (List (Clight.Ident × Clight.CType) × Clight.Statement) := do
  let parameters ← definition.parameters.mapM (addParameter context)
  let body ← lowerStatements context definition.body
  pure (parameters, Clight.Statement.sourceSeq body)

/-- `functionComputation context definition` monotonically extends the generated-string registry. -/
theorem functionComputation_preservesStringRegistry
    (context : Context)
    (definition : Surface.FunctionDefinition) :
    PreservesStringRegistry
      (functionComputation context definition) := by
  unfold functionComputation
  exact
    (addParameters_preservesStringRegistry
      context definition.parameters).bind fun _ =>
        (lowerStatements_preservesStringRegistry
          context definition.body).bind fun _ =>
            PreservesStringRegistry.pure _

/--
The exact registry state hidden by `lowerFunction`'s result packaging.
-/
structure FunctionRegistryCertificate
    (context : Context)
    (definition : Surface.FunctionDefinition)
    (inputStringTable : StringTable)
    (lowered : LoweredFunction) : Type where
  parameters : List (Clight.Ident × Clight.CType)
  body : Clight.Statement
  finalState : State
  computation :
    (functionComputation context definition).run
        { stringTable := inputStringTable } =
      .ok ((parameters, body), finalState)
  stringTable :
    lowered.stringTable = finalState.stringTable
  stringGlobals :
    lowered.stringGlobals =
      finalState.newStrings.reverse.map
        fun (value, identifier) =>
          stringGlobal context identifier value

namespace FunctionRegistryCertificate

/-- If `lowerFunction context definition inputStringTable` returns `lowered`, a `FunctionRegistryCertificate` exists for
that run. -/
theorem ofLowering
    {context : Context}
    {definition : Surface.FunctionDefinition}
    {inputStringTable : StringTable}
    {lowered : LoweredFunction}
    (lowering :
      lowerFunction context definition inputStringTable =
        .ok lowered) :
    Nonempty
      (FunctionRegistryCertificate
        context definition inputStringTable lowered) := by
  change
    (do
      let ((parameters, body), state) ←
        (functionComputation context definition).run
          { stringTable := inputStringTable }
      let resultType ← ofType context definition.result
      pure ({
        function := {
          returnType := resultType
          callingConvention := Clight.defaultCallingConvention
          parameters := parameters
          variables := state.variables.reverse
          temporaries := state.temporaries
          body := body
        }
        stringTable := state.stringTable
        stringGlobals :=
          state.newStrings.reverse.map fun (value, identifier) =>
            stringGlobal context identifier value
      } : LoweredFunction)) = .ok lowered at lowering
  cases computation :
      (functionComputation context definition).run
        { stringTable := inputStringTable } with
  | error error =>
      rw [computation] at lowering
      simp only [Bind.bind, Except.bind] at lowering
      cases lowering
  | ok result =>
      obtain ⟨output, finalState⟩ := result
      obtain ⟨parameters, body⟩ := output
      rw [computation] at lowering
      simp only [Bind.bind, Except.bind] at lowering
      cases resultType : ofType context definition.result with
      | error error =>
          rw [resultType] at lowering
          cases lowering
      | ok clightResult =>
          rw [resultType] at lowering
          injection lowering with loweredEq
          subst lowered
          exact ⟨{
            parameters := parameters
            body := body
            finalState := finalState
            computation := computation
            stringTable := rfl
            stringGlobals := rfl
          }⟩

/-- Every input-table entry survives successful function lowering. -/
theorem inputEntryMember
    {context : Context}
    {definition : Surface.FunctionDefinition}
    {inputStringTable : StringTable}
    {lowered : LoweredFunction}
    (certificate :
      FunctionRegistryCertificate
        context definition inputStringTable lowered)
    {entry : String × Clight.Ident}
    (member : entry ∈ inputStringTable.entries) :
    entry ∈ lowered.stringTable.entries := by
  rw [certificate.stringTable]
  exact
    (functionComputation_preservesStringRegistry
      context definition
      { stringTable := inputStringTable }
      (certificate.parameters, certificate.body)
      certificate.finalState certificate.computation).entries
        entry member

/--
Every function-output registry entry is inherited or has an exact generated
Clight global in that function's output.
-/
theorem entryCovered
    {context : Context}
    {definition : Surface.FunctionDefinition}
    {inputStringTable : StringTable}
    {lowered : LoweredFunction}
    (certificate :
      FunctionRegistryCertificate
        context definition inputStringTable lowered)
    {value : String}
    {identifier : Clight.Ident}
    (member :
      (value, identifier) ∈ lowered.stringTable.entries) :
    (value, identifier) ∈ inputStringTable.entries ∨
      stringGlobal context identifier value ∈
        lowered.stringGlobals := by
  have finalMember :
      (value, identifier) ∈
        certificate.finalState.stringTable.entries := by
    simpa [certificate.stringTable] using member
  have extension :=
    functionComputation_preservesStringRegistry
      context definition
      { stringTable := inputStringTable }
      (certificate.parameters, certificate.body)
      certificate.finalState certificate.computation
  rcases extension.covered (value, identifier) finalMember with
    inherited | generated
  · exact Or.inl inherited
  · right
    rw [certificate.stringGlobals]
    apply List.mem_map.mpr
    exact
      ⟨(value, identifier), List.mem_reverse.mpr generated, rfl⟩

end FunctionRegistryCertificate

/--
Registry coverage accumulated by lowering an ordered list of external items.
-/
structure ItemsRegistryCertificate
    (context : Context)
    (inputStringTable : StringTable)
    (lowered : LoweredTranslationUnit) : Prop where
  inputEntries :
    ∀ entry,
      entry ∈ inputStringTable.entries →
        entry ∈ lowered.stringTable.entries
  covered :
    ∀ value identifier,
      (value, identifier) ∈ lowered.stringTable.entries →
        (value, identifier) ∈ inputStringTable.entries ∨
          stringGlobal context identifier value ∈
            lowered.stringGlobals

/--
Ordered item lowering preserves inherited strings and accumulates an exact
global definition for every newly registered string.
-/
theorem lowerItems_registry
    (context : Context)
    (definedFunctions : List String)
    {items : List Surface.ExternalItem}
    {inputStringTable : StringTable}
    {lowered : LoweredTranslationUnit}
    (lowering :
      lowerItems context definedFunctions items inputStringTable =
        .ok lowered) :
    ItemsRegistryCertificate context inputStringTable lowered := by
  induction items generalizing inputStringTable lowered with
  | nil =>
      unfold lowerItems at lowering
      injection lowering with loweredEq
      subst lowered
      constructor
      · exact fun _ member => member
      · intro value identifier member
        exact Or.inl member
  | cons head tail inductionHypothesis =>
      cases head with
      | «include» header =>
          unfold lowerItems at lowering
          cases lowering
      | conditional condition thenItems elseItems =>
          unfold lowerItems at lowering
          cases lowering
      | pragma body =>
          unfold lowerItems at lowering
          cases lowering
      | functionDeclaration declaration =>
          unfold lowerItems at lowering
          cases tailLowering :
              lowerItems context definedFunctions tail
                inputStringTable with
          | error error =>
              simp only [tailLowering, Bind.bind, Except.bind] at lowering
              cases lowering
          | ok loweredTail =>
              simp only [tailLowering, Bind.bind, Except.bind] at lowering
              split at lowering
              · injection lowering with loweredEq
                subst lowered
                exact inductionHypothesis tailLowering
              · cases declarationLowering :
                    lowerFunctionDeclaration context declaration with
                | error error =>
                    simp only [declarationLowering] at lowering
                    cases lowering
                | ok loweredDeclaration =>
                    simp only [declarationLowering,
                      Pure.pure, Except.pure] at lowering
                    injection lowering with loweredEq
                    subst lowered
                    have tailCertificate :=
                      inductionHypothesis tailLowering
                    exact {
                      inputEntries := tailCertificate.inputEntries
                      covered := tailCertificate.covered
                    }
      | functionDefinition definition =>
          unfold lowerItems at lowering
          cases functionLowering :
              lowerFunction context definition inputStringTable with
          | error error =>
              simp only [functionLowering, Bind.bind, Except.bind]
                at lowering
              cases lowering
          | ok loweredFunction =>
              cases tailLowering :
                  lowerItems context definedFunctions tail
                    loweredFunction.stringTable with
              | error error =>
                  simp only [functionLowering, tailLowering,
                    Bind.bind, Except.bind] at lowering
                  cases lowering
              | ok loweredTail =>
                  cases identifierLookup :
                      context.identifier definition.name with
                  | none =>
                      simp only [functionLowering, tailLowering,
                        identifierLookup, Bind.bind, Except.bind]
                        at lowering
                      cases lowering
                  | some functionIdentifier =>
                      simp only [functionLowering, tailLowering,
                        identifierLookup, Bind.bind, Except.bind,
                        Pure.pure, Except.pure] at lowering
                      injection lowering with loweredEq
                      subst lowered
                      obtain ⟨functionCertificate⟩ :=
                        FunctionRegistryCertificate.ofLowering
                          functionLowering
                      have tailCertificate :=
                        inductionHypothesis tailLowering
                      constructor
                      · intro entry member
                        exact
                          tailCertificate.inputEntries entry
                            (functionCertificate.inputEntryMember member)
                      · intro value identifier member
                        rcases
                            tailCertificate.covered value identifier member
                          with intermediate | tailGlobal
                        · rcases
                              functionCertificate.entryCovered intermediate
                            with inherited | functionGlobal
                          · exact Or.inl inherited
                          · exact Or.inr
                              (List.mem_append.mpr
                                (Or.inl functionGlobal))
                        · exact Or.inr
                            (List.mem_append.mpr (Or.inr tailGlobal))
      | globalDefinition definition =>
          unfold lowerItems at lowering
          cases globalLowering :
              lowerGlobalDefinition context definition with
          | error error =>
              simp only [globalLowering, Bind.bind, Except.bind]
                at lowering
              cases lowering
          | ok loweredGlobal =>
              cases tailLowering :
                  lowerItems context definedFunctions tail
                    inputStringTable with
              | error error =>
                  simp only [globalLowering, tailLowering,
                    Bind.bind, Except.bind] at lowering
                  cases lowering
              | ok loweredTail =>
                  simp only [globalLowering, tailLowering,
                    Bind.bind, Except.bind, Pure.pure, Except.pure]
                    at lowering
                  injection lowering with loweredEq
                  subst lowered
                  have tailCertificate :=
                    inductionHypothesis tailLowering
                  exact {
                    inputEntries := tailCertificate.inputEntries
                    covered := tailCertificate.covered
                  }

/--
An exact lowered-function occurrence together with preservation of its output
string table into the final table of the surrounding item sequence.
-/
def LoweredFunctionRegistryMember
    (context : Context)
    (definition : Surface.FunctionDefinition)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (finalStringTable : StringTable) : Prop :=
  ∃ identifier : Clight.Ident,
    ∃ inputStringTable : StringTable,
      ∃ loweredFunction : LoweredFunction,
        context.identifier definition.name = some identifier ∧
        lowerFunction context definition inputStringTable =
          .ok loweredFunction ∧
        (identifier,
          .function (.internal loweredFunction.function)) ∈ definitions ∧
        ∀ entry,
          entry ∈ loweredFunction.stringTable.entries →
            entry ∈ finalStringTable.entries

/--
Translation-unit lowering retains the exact selected function and
carries all of its output string entries into the unit's final registry.
-/
theorem lowerTranslationUnit_functionRegistry_mem
    {context : Context}
    {unit : Surface.TranslationUnit}
    {definition : Surface.FunctionDefinition}
    {lowered : LoweredTranslationUnit}
    (itemMember :
      .functionDefinition definition ∈ unit.items)
    (lowering :
      lowerTranslationUnit context unit = .ok lowered) :
    LoweredFunctionRegistryMember context definition
      lowered.definitions lowered.stringTable := by
  obtain ⟨loweredItems, _bodies, itemsLowering, -, -, rfl⟩ :=
    lowerTranslationUnit_eq_ok lowering
  obtain ⟨identifier, inputStringTable, loweredFunction, identifier_eq, function_eq, member,
      entries⟩ :=
    lowerItems_functionDefinition_mem context (definedFunctionNames unit.items)
      (fun output final => ∀ entry, entry ∈ output.entries → entry ∈ final.entries)
      (fun lowering => (lowerItems_registry context _ lowering).inputEntries)
      itemMember itemsLowering
  exact ⟨identifier, inputStringTable, loweredFunction, identifier_eq, function_eq,
    List.mem_append_right _ member, entries⟩

end CertiLean.EmitC.ToClight
