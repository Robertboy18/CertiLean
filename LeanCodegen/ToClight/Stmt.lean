/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Expr

/-!
# Locality of statement lowering

Preservation properties of the statement lowerer. `DeclarationFreeStatement`,
`DeclarationFreeStatements` and `DeclarationFreeArms` mark Surface-C syntax without
automatic declarations, and `lower_block` and `lower_codeBlock`, with their success
inversions, show that a block lowers its body and then restores the incoming local
stack.

`PreservesVariable`, `PreservesLocal` and `PreservesSourceIdentifiers` say that a
lowering computation keeps every earlier automatic variable, every earlier local lookup,
and agreement between local bindings and the identifier table; each is closed under the
monad operations and holds for local insertion and scoped computations. The main
theorems, `lowerStatement_preservesSourceIdentifiers`, `lowerStatement_preservesLocal`
and `lowerStatement_preservesVariable`, prove them for every statement, switch arm and
statement list, alongside exact preservation for assignments and declaration-free
syntax. Two final lemmas show that a declaration without an initializer emits no
executable statement and binds its source name.
-/

namespace LeanCodegen.EmitC.ToClight

open LeanCodegen.EmitC

open LeanCodegen.CompCert.V318

/-
Proof-relevant evidence that a Surface-C statement, statement list, or switch
arm list contains no automatic declaration. Such syntax may allocate Clight
temporaries while lowering, but cannot extend the automatic-variable list.
-/

mutual

/-- Evidence that a Surface-C statement contains no automatic declaration, including in nested blocks, labels,
conditionals, loops and switch arms. -/
inductive DeclarationFreeStatement : Surface.Statement → Prop where
  | skip :
      DeclarationFreeStatement .skip
  | expression (value : Surface.Expr) :
      DeclarationFreeStatement (.expression value)
  | assign (left right : Surface.Expr) :
      DeclarationFreeStatement (.assign left right)
  | block
      {body : List Surface.Statement}
      (bodyFree : DeclarationFreeStatements body) :
      DeclarationFreeStatement (.block body)
  | codeBlock
      {body : List Surface.Statement}
      (bodyFree : DeclarationFreeStatements body) :
      DeclarationFreeStatement (.codeBlock body)
  | sequence
      {body : List Surface.Statement}
      (bodyFree : DeclarationFreeStatements body) :
      DeclarationFreeStatement (.sequence body)
  | ifThenElse
      (style : Surface.IfStyle)
      (condition : Surface.Expr)
      {thenBranch elseBranch : Surface.Statement}
      (thenFree : DeclarationFreeStatement thenBranch)
      (elseFree : DeclarationFreeStatement elseBranch) :
      DeclarationFreeStatement
        (.ifThenElse style condition thenBranch elseBranch)
  | switch
      (discriminant : Surface.Expr)
      {arms : List (Option Nat × List Surface.Statement)}
      (armsFree : DeclarationFreeArms arms) :
      DeclarationFreeStatement (.switch discriminant arms)
  | whileLoop
      (condition : Surface.Expr)
      {body : Surface.Statement}
      (bodyFree : DeclarationFreeStatement body) :
      DeclarationFreeStatement (.whileLoop condition body)
  | returnNone :
      DeclarationFreeStatement (.return none)
  | returnSome (value : Surface.Expr) :
      DeclarationFreeStatement (.return (some value))
  | gotoStatement (label : String) :
      DeclarationFreeStatement (.goto label)
  | label
      (name : String)
      {body : List Surface.Statement}
      (bodyFree : DeclarationFreeStatements body) :
      DeclarationFreeStatement (.label name body)

/-- Evidence that every statement of a Surface-C statement list is declaration-free. -/
inductive DeclarationFreeStatements : List Surface.Statement → Prop where
  | nil :
      DeclarationFreeStatements []
  | cons
      {statement : Surface.Statement}
      {statements : List Surface.Statement}
      (headFree : DeclarationFreeStatement statement)
      (tailFree : DeclarationFreeStatements statements) :
      DeclarationFreeStatements (statement :: statements)

/-- Evidence that every body of a switch-arm list is a declaration-free statement list. -/
inductive DeclarationFreeArms :
    List (Option Nat × List Surface.Statement) → Prop where
  | nil :
      DeclarationFreeArms []
  | cons
      (value : Option Nat)
      {body : List Surface.Statement}
      {arms : List (Option Nat × List Surface.Statement)}
      (bodyFree : DeclarationFreeStatements body)
      (tailFree : DeclarationFreeArms arms) :
      DeclarationFreeArms ((value, body) :: arms)

end

/--
Lowering a Surface C block lowers its body, then restores exactly the local
binding stack that was visible before entering the block. All other lowering
state produced by the body is retained.
-/
theorem lower_block
    {context : Context}
    {initialState bodyState : State}
    {surfaceBody : List Surface.Statement}
    {clightBody : List Clight.Statement}
    (hbody :
      (lowerStatements context surfaceBody).run initialState =
        .ok (clightBody, bodyState)) :
    (lowerStatement context (.block surfaceBody)).run initialState =
      .ok
        (Clight.Statement.sourceSeq clightBody,
          { bodyState with locals := initialState.locals }) := by
  change
    lowerStatements context surfaceBody initialState =
      .ok (clightBody, bodyState) at hbody
  simp [lowerStatement, getThe, MonadState.get, MonadStateOf.get,
    modify, MonadState.modifyGet, MonadStateOf.modifyGet,
    StateT.get, StateT.run, StateT.bind, StateT.modifyGet,
    Bind.bind, Pure.pure, Except.bind, Except.pure, hbody]
  rfl

/--
Lowering a code block has the same checked state transition as an
ordinary block: its body is lowered and the incoming local stack is restored.
-/
theorem lower_codeBlock
    {context : Context}
    {initialState bodyState : State}
    {surfaceBody : List Surface.Statement}
    {clightBody : List Clight.Statement}
    (hbody :
      (lowerStatements context surfaceBody).run initialState =
        .ok (clightBody, bodyState)) :
    (lowerStatement context (.codeBlock surfaceBody)).run initialState =
      .ok
        (Clight.Statement.sourceSeq clightBody,
          { bodyState with locals := initialState.locals }) := by
  simpa only [lowerStatement] using lower_block hbody

/--
Invert a successful code-block lowering to expose the exact body
lowering before the block-local stack is restored.
-/
theorem lower_codeBlock_success
    {context : Context}
    {initialState finalState : State}
    {surfaceBody : List Surface.Statement}
    {clightStatement : Clight.Statement}
    (hlowering :
      (lowerStatement context (.codeBlock surfaceBody)).run initialState =
        .ok (clightStatement, finalState)) :
    ∃ clightBody bodyState,
      (lowerStatements context surfaceBody).run initialState =
          .ok (clightBody, bodyState) ∧
        clightStatement = Clight.Statement.sourceSeq clightBody ∧
        finalState =
          { bodyState with locals := initialState.locals } := by
  cases hbody :
      (lowerStatements context surfaceBody).run initialState with
  | error error =>
      have hfailure :
          (lowerStatement context
            (.codeBlock surfaceBody)).run initialState =
              .error error := by
        change
          lowerStatements context surfaceBody initialState =
            .error error at hbody
        simp [lowerStatement, getThe, MonadState.get, MonadStateOf.get,
          modify, MonadState.modifyGet, MonadStateOf.modifyGet,
          StateT.get, StateT.run, StateT.bind,
          Bind.bind, Pure.pure, Except.bind, Except.pure, hbody]
      rw [hfailure] at hlowering
      cases hlowering
  | ok result =>
      obtain ⟨clightBody, bodyState⟩ := result
      have expected := lower_codeBlock hbody
      have output_eq :=
        Except.ok.inj (expected.symm.trans hlowering)
      exact
        ⟨clightBody, bodyState, rfl,
          (congrArg Prod.fst output_eq).symm,
          (congrArg Prod.snd output_eq).symm⟩

/--
A checked-lowering computation preserves every automatic-variable pair that
was already accumulated before it ran.
-/
def PreservesVariable (computation : LowerM α) : Prop :=
  ∀ initialState result finalState item,
    computation.run initialState = .ok (result, finalState) →
      item ∈ initialState.variables →
        item ∈ finalState.variables

/-- A computation that leaves the automatic-variable list unchanged (`PreservesVariables`) keeps every earlier automatic
variable (`PreservesVariable`). -/
theorem PreservesVariables.preservesVariable
    {computation : LowerM α}
    (preserves : PreservesVariables computation) :
    PreservesVariable computation := by
  intro initialState result finalState item lowered member
  rw [preserves initialState result finalState lowered]
  exact member

/-- `pure value` keeps every earlier automatic variable. -/
theorem PreservesVariable.pure (value : α) :
    PreservesVariable (pure value) :=
  (PreservesVariables.pure value).preservesVariable

/-- `throw error` keeps every earlier automatic variable, vacuously since it never succeeds. -/
theorem PreservesVariable.throw {α : Type} (error : Error) :
    PreservesVariable (throw error : LowerM α) :=
  (PreservesVariables.throw error).preservesVariable

/-- If `computation` and every continuation `next value` keep every earlier automatic variable, so does
`computation >>= next`. -/
theorem PreservesVariable.bind
    {computation : LowerM α}
    {next : α → LowerM β}
    (head : PreservesVariable computation)
    (tail : ∀ value, PreservesVariable (next value)) :
    PreservesVariable (computation >>= next) := by
  intro initialState result finalState item lowered member
  rw [StateT.run_bind] at lowered
  cases hhead : computation.run initialState with
  | error error =>
      rw [hhead] at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      rw [hhead] at lowered
      exact tail value middleState result finalState item lowered
        (head initialState value middleState item hhead member)

/--
Adding a declaration never removes an automatic-variable pair accumulated
earlier in the checked-lowering state.
-/
theorem addDeclaredLocal_preservesVariable (binding : LocalBinding) :
    PreservesVariable (addDeclaredLocal binding) := by
  intro initialState result finalState item lowered member
  cases hkind : binding.kind
  · have variablesEq :=
      addDeclaredLocal_variable_success hkind lowered
    rw [variablesEq]
    exact mem_addVariable.mpr (Or.inr member)
  · rw [addDeclaredLocal, StateT.run_bind] at lowered
    cases hlocal :
        (addLocal binding).run initialState with
    | error error =>
        rw [hlocal] at lowered
        cases lowered
    | ok pair =>
        obtain ⟨unitResult, localState⟩ := pair
        cases unitResult
        rw [hlocal] at lowered
        have localVariables :=
          addLocal_preserves_variables hlocal
        simp [hkind, modify, MonadState.modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet,
          StateT.run, Pure.pure, Except.pure] at lowered
        cases lowered
        rw [localVariables]
        exact member

/--
Restoring a saved local-binding stack after a computation leaves the
computation's accumulated automatic variables intact.
-/
theorem scoped_preservesVariable
    (computation : LowerM α)
    (finish : α → β)
    (preserves : PreservesVariable computation) :
    PreservesVariable (do
      let savedLocals := (← get).locals
      let result ← computation
      modify fun state => { state with locals := savedLocals }
      pure (finish result)) := by
  intro initialState result finalState item lowered member
  obtain ⟨value, middleState, hcomputation, rfl, rfl⟩ := scoped_run_eq lowered
  exact preserves initialState value middleState item hcomputation member

/--
Restoring a saved local-binding stack after a computation preserves the exact
automatic-variable list produced by that computation.
-/
theorem scoped_preservesVariables
    (computation : LowerM α)
    (finish : α → β)
    (preserves : PreservesVariables computation) :
    PreservesVariables (do
      let savedLocals := (← get).locals
      let result ← computation
      modify fun state => { state with locals := savedLocals }
      pure (finish result)) := by
  intro initialState result finalState lowered
  obtain ⟨value, middleState, hcomputation, rfl, rfl⟩ := scoped_run_eq lowered
  exact preserves initialState value middleState hcomputation

/--
A checked-lowering computation preserves every local lookup that existed
before it ran.
-/
def PreservesLocal (computation : LowerM α) : Prop :=
  ∀ initialState result finalState name binding,
    computation.run initialState = .ok (result, finalState) →
      findLocal? name initialState.locals = some binding →
        findLocal? name finalState.locals = some binding

/-- A computation that leaves the local stack unchanged (`PreservesLocals`) keeps every earlier local lookup
(`PreservesLocal`). -/
theorem PreservesLocals.preservesLocal
    {computation : LowerM α}
    (preserves : PreservesLocals computation) :
    PreservesLocal computation := by
  intro initialState result finalState name binding lowered resolved
  rw [preserves initialState result finalState lowered]
  exact resolved

/-- `pure value` keeps every earlier local lookup. -/
theorem PreservesLocal.pure (value : α) :
    PreservesLocal (pure value) :=
  (PreservesLocals.pure value).preservesLocal

/-- `throw error` keeps every earlier local lookup, vacuously since it never succeeds. -/
theorem PreservesLocal.throw {α : Type} (error : Error) :
    PreservesLocal (throw error : LowerM α) :=
  (PreservesLocals.throw error).preservesLocal

/-- If `computation` and every continuation `next value` keep every earlier local lookup, so does
`computation >>= next`. -/
theorem PreservesLocal.bind
    {computation : LowerM α}
    {next : α → LowerM β}
    (head : PreservesLocal computation)
    (tail : ∀ value, PreservesLocal (next value)) :
    PreservesLocal (computation >>= next) := by
  intro initialState result finalState name binding lowered resolved
  rw [StateT.run_bind] at lowered
  cases hhead : computation.run initialState with
  | error error =>
      rw [hhead] at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      rw [hhead] at lowered
      exact tail value middleState result finalState name binding lowered
        (head initialState value middleState name binding hhead resolved)

/-- `addDeclaredLocal binding` keeps every earlier local lookup. -/
theorem addDeclaredLocal_preservesLocal (binding : LocalBinding) :
    PreservesLocal (addDeclaredLocal binding) := by
  intro initialState result finalState name existing lowered resolved
  exact addDeclaredLocal_preserves_local lowered resolved

/--
Restoring the saved local stack after an arbitrary checked-lowering
computation preserves that stack exactly.
-/
theorem scoped_preservesLocals (computation : LowerM α)
    (finish : α → β) :
    PreservesLocals (do
      let savedLocals := (← get).locals
      let result ← computation
      modify fun state => { state with locals := savedLocals }
      pure (finish result)) := by
  intro initialState result finalState lowered
  obtain ⟨_, _, _, rfl, rfl⟩ := scoped_run_eq lowered
  rfl

/--
A checked-lowering computation preserves agreement between every retained or
new local binding and the Clight identifier resolved for its Surface-C name.
-/
def PreservesSourceIdentifiers
    (context : Context)
    (computation : LowerM α) : Prop :=
  ∀ initialState result finalState,
    initialState.SourceIdentifiersAgree context →
      computation.run initialState = .ok (result, finalState) →
        finalState.SourceIdentifiersAgree context

/-- A computation that leaves the local stack unchanged (`PreservesLocals`) preserves agreement between local bindings
and the identifier table of `context`. -/
theorem PreservesLocals.preservesSourceIdentifiers
    {context : Context}
    {computation : LowerM α}
    (preserves : PreservesLocals computation) :
    PreservesSourceIdentifiers context computation := by
  intro initialState result finalState initialAgreement lowered
  intro name binding resolved
  exact initialAgreement (by
    simpa only [preserves initialState result finalState lowered] using
      resolved)

/-- `pure value` preserves agreement between local bindings and the identifier table of `context`. -/
theorem PreservesSourceIdentifiers.pure
    (context : Context)
    (value : α) :
    PreservesSourceIdentifiers context (pure value) :=
  (PreservesLocals.pure value).preservesSourceIdentifiers

/-- If `computation` and every continuation `next value` preserve agreement between local bindings and the identifier
table of `context`, so does `computation >>= next`. -/
theorem PreservesSourceIdentifiers.bind
    {context : Context}
    {computation : LowerM α}
    {next : α → LowerM β}
    (head : PreservesSourceIdentifiers context computation)
    (tail : ∀ value, PreservesSourceIdentifiers context (next value)) :
    PreservesSourceIdentifiers context (computation >>= next) := by
  intro initialState result finalState initialAgreement lowered
  rw [StateT.run_bind] at lowered
  cases hhead : computation.run initialState with
  | error error =>
      rw [hhead] at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      rw [hhead] at lowered
      exact
        tail value middleState result finalState
          (head initialState value middleState initialAgreement hhead)
          lowered

/--
One checked automatic-local insertion extends source-identifier agreement by
the exact name/identifier pair used to construct the new binding.
-/
theorem addDeclaredLocal_preservesSourceIdentifiers
    {context : Context}
    {binding : LocalBinding}
    {initialState finalState : State}
    (bindingIdentifier :
      context.identifier binding.sourceName = some binding.identifier)
    (initialAgreement :
      initialState.SourceIdentifiersAgree context)
    (lowered :
      (addDeclaredLocal binding).run initialState =
        .ok ((), finalState)) :
    finalState.SourceIdentifiersAgree context := by
  have insertion := addDeclaredLocal_success lowered
  intro name existing resolved
  rw [insertion.2] at resolved
  by_cases namesEqual : binding.sourceName = name
  · subst name
    simp only [findLocal?] at resolved
    cases resolved
    exact bindingIdentifier
  · simp only [findLocal?, ite_eq_right namesEqual] at resolved
    exact initialAgreement resolved

/--
The automatic-declaration branch of the real statement lowerer preserves
source-identifier agreement, including declarations with initializers.
-/
theorem lower_declaration_preservesSourceIdentifiers
    (context : Context)
    (storage : Surface.StorageClass)
    (surfaceType : Surface.CType)
    (name : String)
    (initializer : Option Surface.Initializer) :
    PreservesSourceIdentifiers context
      (lowerStatement context
        (.declare storage surfaceType name initializer)) := by
  intro initialState statement finalState initialAgreement lowered
  intro localName localBinding resolved
  rw [lowerStatement] at lowered
  by_cases unsupported : storage != .automatic
  · simp only [unsupported, ite_eq_left] at lowered
    cases lowered
  · simp only [unsupported, Bool.false_eq_true, ↓reduceIte] at lowered
    cases htype :
        declarationType context surfaceType initializer with
    | error error =>
        simp only [htype, Bind.bind] at lowered
        cases lowered
    | ok declaration =>
        obtain ⟨completeType, clightType, kind⟩ := declaration
        simp only [htype, Bind.bind, Pure.pure, Except.bind, Except.pure,
          StateT.bind, StateT.lift, StateT.run, liftM,
          MonadLiftT.monadLift, MonadLift.monadLift] at lowered
        cases hidentifier :
            (resolveIdentifier context name).run initialState with
        | error error =>
            change
              resolveIdentifier context name initialState =
                .error error at hidentifier
            simp only [hidentifier] at lowered
            cases lowered
        | ok identifierResult =>
            obtain ⟨identifier, identifierState⟩ := identifierResult
            change
              resolveIdentifier context name initialState =
                .ok (identifier, identifierState) at hidentifier
            simp only [hidentifier] at lowered
            let binding : LocalBinding := {
              sourceName := name
              identifier := identifier
              type := clightType
              kind := kind
            }
            cases hadd :
                (addDeclaredLocal binding).run identifierState with
            | error error =>
                change
                  addDeclaredLocal binding identifierState =
                    .error error at hadd
                simp only [binding, hadd] at lowered
                cases lowered
            | ok addedResult =>
                obtain ⟨unitResult, addedState⟩ := addedResult
                cases unitResult
                change
                  addDeclaredLocal binding identifierState =
                    .ok ((), addedState) at hadd
                simp only [binding, hadd] at lowered
                have identifierFacts :=
                  resolveIdentifier_success hidentifier
                have identifierAgreement :
                    identifierState.SourceIdentifiersAgree context := by
                  rw [identifierFacts.2]
                  exact initialAgreement
                have addedAgreement :
                    addedState.SourceIdentifiersAgree context :=
                  addDeclaredLocal_preservesSourceIdentifiers
                    (binding := binding)
                    (by
                      simpa [binding] using identifierFacts.1)
                    identifierAgreement
                    hadd
                cases initializer with
                | none =>
                    cases lowered
                    exact addedAgreement resolved
                | some initializer =>
                    change
                      (lowerInitializer context binding completeType
                        initializer).run addedState =
                          .ok (statement, finalState) at lowered
                    have localsEqual :=
                      lowerInitializer_preservesLocals context binding
                        completeType initializer addedState statement
                        finalState lowered
                    exact addedAgreement (by
                      simpa only [localsEqual] using resolved)

/--
Every successful statement, switch-arm, and statement-list lowering preserves
agreement between all generated local bindings and the identifier table.
-/
theorem lowerStatement_preservesSourceIdentifiers
    (context : Context)
    (statement : Surface.Statement) :
    PreservesSourceIdentifiers context
      (lowerStatement context statement) := by
  apply lowerStatement.induct
    (context := context)
    (motive1 := fun statement =>
      PreservesSourceIdentifiers context
        (lowerStatement context statement))
    (motive2 := fun arms =>
      PreservesSourceIdentifiers context
        (lowerArms context arms))
    (motive3 := fun statements =>
      PreservesSourceIdentifiers context
        (lowerStatements context statements))
  case case1 =>
    rw [lowerStatement]
    exact PreservesSourceIdentifiers.pure context _
  case case2 =>
    intro value
    rw [lowerStatement]
    exact
      (lowerEffect_preservesLocals context value).preservesSourceIdentifiers
        |>.bind fun _ => PreservesSourceIdentifiers.pure context _
  case case3 =>
    intro left right
    rw [lowerStatement]
    exact
      (lowerLValue_preservesLocals context left).preservesSourceIdentifiers
        |>.bind fun _ =>
          (lowerExpr_preservesLocals context right).preservesSourceIdentifiers
            |>.bind fun _ => PreservesSourceIdentifiers.pure context _
  case case4 =>
    intro storage surfaceType name initializer unsupported
    exact
      lower_declaration_preservesSourceIdentifiers context storage
        surfaceType name initializer
  case case5 =>
    intro storage surfaceType name initializer supported
    exact
      lower_declaration_preservesSourceIdentifiers context storage
        surfaceType name initializer
  case case6 =>
    intro body bodyIH
    rw [lowerStatement]
    exact
      (scoped_preservesLocals (lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq)
        |>.preservesSourceIdentifiers
  case case7 =>
    intro body bodyIH
    rw [lowerStatement]
    exact
      (scoped_preservesLocals (lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq)
        |>.preservesSourceIdentifiers
  case case8 =>
    intro body bodyIH
    rw [lowerStatement]
    exact bodyIH.bind fun _ =>
      PreservesSourceIdentifiers.pure context _
  case case9 =>
    intro style condition thenBranch elseBranch thenIH elseIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesLocals context condition).preservesSourceIdentifiers
        |>.bind fun condition' =>
          thenIH.bind fun thenBranch' =>
            elseIH.bind fun elseBranch' =>
              by
                cases thenBranch <;> cases elseBranch <;>
                  exact PreservesSourceIdentifiers.pure context _
  case case10 =>
    intro discriminant arms armsIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesLocals
        context discriminant).preservesSourceIdentifiers
        |>.bind fun _ =>
          armsIH.bind fun _ =>
            PreservesSourceIdentifiers.pure context _
  case case11 =>
    intro condition body bodyIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesLocals context condition).preservesSourceIdentifiers
        |>.bind fun _ =>
          bodyIH.bind fun _ =>
            PreservesSourceIdentifiers.pure context _
  case case12 =>
    rw [lowerStatement]
    exact PreservesSourceIdentifiers.pure context _
  case case13 =>
    intro value
    rw [lowerStatement]
    exact
      (lowerExpr_preservesLocals context value).preservesSourceIdentifiers
        |>.bind fun _ => PreservesSourceIdentifiers.pure context _
  case case14 =>
    intro label
    rw [lowerStatement]
    exact
      (resolveIdentifier_preservesLocals
        context label).preservesSourceIdentifiers
        |>.bind fun _ => PreservesSourceIdentifiers.pure context _
  case case15 =>
    intro name body bodyIH
    rw [lowerStatement]
    exact
      (resolveIdentifier_preservesLocals
        context name).preservesSourceIdentifiers
        |>.bind fun _ =>
          bodyIH.bind fun _ =>
            PreservesSourceIdentifiers.pure context _
  case case16 =>
    rw [lowerArms]
    exact PreservesSourceIdentifiers.pure context _
  case case17 =>
    intro value body arms bodyIH armsIH
    rw [lowerArms]
    exact bodyIH.bind fun _ =>
      armsIH.bind fun _ =>
        PreservesSourceIdentifiers.pure context _
  case case18 =>
    rw [lowerStatements]
    exact PreservesSourceIdentifiers.pure context _
  case case19 =>
    intro statement statements headIH tailIH
    rw [lowerStatements]
    exact headIH.bind fun _ =>
      tailIH.bind fun _ =>
        PreservesSourceIdentifiers.pure context _

/--
Successful lowering of a statement list preserves identifier agreement for
both retained locals and automatic declarations introduced by the list.
-/
theorem lowerStatements_preservesSourceIdentifiers
    (context : Context)
    (statements : List Surface.Statement) :
    PreservesSourceIdentifiers context
      (lowerStatements context statements) := by
  induction statements with
  | nil =>
      rw [lowerStatements]
      exact PreservesSourceIdentifiers.pure context _
  | cons statement statements ih =>
      rw [lowerStatements]
      exact (lowerStatement_preservesSourceIdentifiers context statement).bind
        fun _ =>
          ih.bind fun _ =>
            PreservesSourceIdentifiers.pure context _

/--
Every successful statement, switch-arm, and statement-list lowering preserves
each local binding that was resolvable before it began. Automatic
declarations may extend the stack; scoped blocks restore the saved stack.
-/
theorem lowerStatement_preservesLocal (context : Context)
    (statement : Surface.Statement) :
    PreservesLocal (lowerStatement context statement) := by
  apply lowerStatement.induct
    (context := context)
    (motive1 := fun statement =>
      PreservesLocal (lowerStatement context statement))
    (motive2 := fun arms =>
      PreservesLocal (lowerArms context arms))
    (motive3 := fun statements =>
      PreservesLocal (lowerStatements context statements))
  case case1 =>
    rw [lowerStatement]
    exact PreservesLocal.pure _
  case case2 =>
    intro value
    rw [lowerStatement]
    exact
      (lowerEffect_preservesLocals context value).preservesLocal.bind
        fun _ => PreservesLocal.pure _
  case case3 =>
    intro left right
    rw [lowerStatement]
    exact
      (lowerLValue_preservesLocals context left).preservesLocal.bind fun _ =>
        (lowerExpr_preservesLocals context right).preservesLocal.bind fun _ =>
          PreservesLocal.pure _
  case case4 =>
    intro storage type name initializer unsupported
    rw [lowerStatement]
    simp only [unsupported, ite_eq_left]
    exact PreservesLocal.throw _
  case case5 =>
    intro storage type name initializer supported
    rw [lowerStatement]
    simp only [supported]
    exact
      (PreservesLocals.lift
          (declarationType context type initializer)).preservesLocal.bind
        fun declaration =>
          match declaration with
          | (surfaceType, type', kind) =>
              (resolveIdentifier_preservesLocals
                context name).preservesLocal.bind fun identifier =>
                let binding : LocalBinding := {
                  sourceName := name
                  identifier := identifier
                  type := type'
                  kind := kind
                }
                (addDeclaredLocal_preservesLocal binding).bind fun _ =>
                  match initializer with
                  | none => PreservesLocal.pure _
                  | some value =>
                      (lowerInitializer_preservesLocals context binding
                        surfaceType value).preservesLocal
  case case6 =>
    intro body bodyIH
    rw [lowerStatement]
    exact
      (scoped_preservesLocals (lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq).preservesLocal
  case case7 =>
    intro body bodyIH
    rw [lowerStatement]
    exact
      (scoped_preservesLocals (lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq).preservesLocal
  case case8 =>
    intro body bodyIH
    rw [lowerStatement]
    exact bodyIH.bind fun _ =>
      PreservesLocal.pure _
  case case9 =>
    intro style condition thenBranch elseBranch thenIH elseIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesLocals context condition).preservesLocal.bind
        fun condition' =>
          thenIH.bind fun thenBranch' =>
            elseIH.bind fun elseBranch' =>
              by
                cases thenBranch <;> cases elseBranch <;>
                  exact PreservesLocal.pure _
  case case10 =>
    intro discriminant arms armsIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesLocals context discriminant).preservesLocal.bind
        fun _ =>
          armsIH.bind fun _ =>
            PreservesLocal.pure _
  case case11 =>
    intro condition body bodyIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesLocals context condition).preservesLocal.bind
        fun _ =>
          bodyIH.bind fun _ =>
            PreservesLocal.pure _
  case case12 =>
    rw [lowerStatement]
    exact PreservesLocal.pure _
  case case13 =>
    intro value
    rw [lowerStatement]
    exact
      (lowerExpr_preservesLocals context value).preservesLocal.bind fun _ =>
        PreservesLocal.pure _
  case case14 =>
    intro label
    rw [lowerStatement]
    exact
      (resolveIdentifier_preservesLocals
        context label).preservesLocal.bind fun _ =>
          PreservesLocal.pure _
  case case15 =>
    intro name body bodyIH
    rw [lowerStatement]
    exact
      (resolveIdentifier_preservesLocals
        context name).preservesLocal.bind fun _ =>
          bodyIH.bind fun _ =>
            PreservesLocal.pure _
  case case16 =>
    rw [lowerArms]
    exact PreservesLocal.pure _
  case case17 =>
    intro value body arms bodyIH armsIH
    rw [lowerArms]
    exact bodyIH.bind fun _ =>
      armsIH.bind fun _ =>
        PreservesLocal.pure _
  case case18 =>
    rw [lowerStatements]
    exact PreservesLocal.pure _
  case case19 =>
    intro statement statements headIH tailIH
    rw [lowerStatements]
    exact headIH.bind fun _ =>
      tailIH.bind fun _ =>
        PreservesLocal.pure _

/--
Every successful statement-list lowering preserves each local binding that
was resolvable before the list began.
-/
theorem lowerStatements_preservesLocal (context : Context)
    (statements : List Surface.Statement) :
    PreservesLocal (lowerStatements context statements) := by
  induction statements with
  | nil =>
      rw [lowerStatements]
      exact PreservesLocal.pure _
  | cons statement statements ih =>
      rw [lowerStatements]
      exact (lowerStatement_preservesLocal context statement).bind fun _ =>
        ih.bind fun _ =>
          PreservesLocal.pure _

/--
Lowering an assignment preserves the exact local-binding stack. Expression
lowering may allocate temporaries, but assignments never introduce or remove
source-visible local bindings.
-/
theorem lower_assignment_preservesLocals
    (context : Context)
    (left right : Surface.Expr) :
    PreservesLocals
      (lowerStatement context (.assign left right)) := by
  rw [lowerStatement]
  exact
    (lowerLValue_preservesLocals context left).bind fun _ =>
      (lowerExpr_preservesLocals context right).bind fun _ =>
        PreservesLocals.pure _

mutual

/-- Lowering a declaration-free statement leaves the local stack unchanged. -/
theorem DeclarationFreeStatement.lowering_preservesLocals
    {statement : Surface.Statement}
    (free : DeclarationFreeStatement statement)
    (context : Context) :
    PreservesLocals (lowerStatement context statement) := by
  cases free with
  | skip =>
      rw [lowerStatement]
      exact PreservesLocals.pure _
  | expression value =>
      rw [lowerStatement]
      exact (lowerEffect_preservesLocals context value).bind fun _ =>
        PreservesLocals.pure _
  | assign left right =>
      exact lower_assignment_preservesLocals context left right
  | block bodyFree =>
      rw [lowerStatement]
      exact scoped_preservesLocals
        (lowerStatements context _)
        Clight.Statement.sourceSeq
  | codeBlock bodyFree =>
      rw [lowerStatement]
      exact scoped_preservesLocals
        (lowerStatements context _)
        Clight.Statement.sourceSeq
  | sequence bodyFree =>
      rw [lowerStatement]
      exact (bodyFree.lowering_preservesLocals context).bind fun _ =>
        PreservesLocals.pure _
  | ifThenElse style condition thenFree elseFree =>
      rw [lowerStatement]
      exact (lowerExpr_preservesLocals context condition).bind fun _ =>
        (thenFree.lowering_preservesLocals context).bind fun _ =>
          (elseFree.lowering_preservesLocals context).bind fun _ => by
            cases thenFree <;> cases elseFree <;>
              exact PreservesLocals.pure _
  | switch discriminant armsFree =>
      rw [lowerStatement]
      exact (lowerExpr_preservesLocals context discriminant).bind fun _ =>
        (armsFree.lowering_preservesLocals context).bind fun _ =>
          PreservesLocals.pure _
  | whileLoop condition bodyFree =>
      rw [lowerStatement]
      exact (lowerExpr_preservesLocals context condition).bind fun _ =>
        (bodyFree.lowering_preservesLocals context).bind fun _ =>
          PreservesLocals.pure _
  | returnNone =>
      rw [lowerStatement]
      exact PreservesLocals.pure _
  | returnSome value =>
      rw [lowerStatement]
      exact (lowerExpr_preservesLocals context value).bind fun _ =>
        PreservesLocals.pure _
  | gotoStatement label =>
      rw [lowerStatement]
      exact (resolveIdentifier_preservesLocals context label).bind fun _ =>
        PreservesLocals.pure _
  | label name bodyFree =>
      rw [lowerStatement]
      exact (resolveIdentifier_preservesLocals context name).bind fun _ =>
        (bodyFree.lowering_preservesLocals context).bind fun _ =>
          PreservesLocals.pure _

/-- Lowering a declaration-free statement list leaves the local stack unchanged. -/
theorem DeclarationFreeStatements.lowering_preservesLocals
    {statements : List Surface.Statement}
    (free : DeclarationFreeStatements statements)
    (context : Context) :
    PreservesLocals (lowerStatements context statements) := by
  cases free with
  | nil =>
      rw [lowerStatements]
      exact PreservesLocals.pure _
  | cons headFree tailFree =>
      rw [lowerStatements]
      exact (headFree.lowering_preservesLocals context).bind fun _ =>
        (tailFree.lowering_preservesLocals context).bind fun _ =>
          PreservesLocals.pure _

/-- Lowering a declaration-free switch-arm list with `lowerArms` leaves the local stack unchanged. -/
theorem DeclarationFreeArms.lowering_preservesLocals
    {arms : List (Option Nat × List Surface.Statement)}
    (free : DeclarationFreeArms arms)
    (context : Context) :
    PreservesLocals (lowerArms context arms) := by
  cases free with
  | nil =>
      rw [lowerArms]
      exact PreservesLocals.pure _
  | cons value bodyFree tailFree =>
      rw [lowerArms]
      exact (bodyFree.lowering_preservesLocals context).bind fun _ =>
        (tailFree.lowering_preservesLocals context).bind fun _ =>
          PreservesLocals.pure _

end

/--
Every successful statement, switch-arm, and statement-list lowering preserves
each automatic-variable pair accumulated before it began.
-/
theorem lowerStatement_preservesVariable (context : Context)
    (statement : Surface.Statement) :
    PreservesVariable (lowerStatement context statement) := by
  apply lowerStatement.induct
    (context := context)
    (motive1 := fun statement =>
      PreservesVariable (lowerStatement context statement))
    (motive2 := fun arms =>
      PreservesVariable (lowerArms context arms))
    (motive3 := fun statements =>
      PreservesVariable (lowerStatements context statements))
  case case1 =>
    rw [lowerStatement]
    exact PreservesVariable.pure _
  case case2 =>
    intro value
    rw [lowerStatement]
    exact
      (lowerEffect_preservesVariables context value).preservesVariable.bind
        fun _ => PreservesVariable.pure _
  case case3 =>
    intro left right
    rw [lowerStatement]
    exact
      (lowerLValue_preservesVariables context left).preservesVariable.bind
        fun _ =>
          (lowerExpr_preservesVariables
            context right).preservesVariable.bind fun _ =>
              PreservesVariable.pure _
  case case4 =>
    intro storage type name initializer unsupported
    rw [lowerStatement]
    simp only [unsupported, ite_eq_left]
    exact PreservesVariable.throw _
  case case5 =>
    intro storage type name initializer supported
    rw [lowerStatement]
    simp only [supported]
    exact
      (PreservesVariables.lift
          (declarationType context type
            initializer)).preservesVariable.bind
        fun declaration =>
          match declaration with
          | (surfaceType, type', kind) =>
              (resolveIdentifier_preservesVariables
                context name).preservesVariable.bind fun identifier =>
                let binding : LocalBinding := {
                  sourceName := name
                  identifier := identifier
                  type := type'
                  kind := kind
                }
                (addDeclaredLocal_preservesVariable binding).bind fun _ =>
                  match initializer with
                  | none => PreservesVariable.pure _
                  | some value =>
                      (lowerInitializer_preservesVariables context binding
                        surfaceType value).preservesVariable
  case case6 =>
    intro body bodyIH
    rw [lowerStatement]
    exact
      scoped_preservesVariable (lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq bodyIH
  case case7 =>
    intro body bodyIH
    rw [lowerStatement]
    exact
      scoped_preservesVariable (lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq bodyIH
  case case8 =>
    intro body bodyIH
    rw [lowerStatement]
    exact bodyIH.bind fun _ =>
      PreservesVariable.pure _
  case case9 =>
    intro style condition thenBranch elseBranch thenIH elseIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesVariables
        context condition).preservesVariable.bind fun condition' =>
          thenIH.bind fun thenBranch' =>
            elseIH.bind fun elseBranch' =>
              by
                cases thenBranch <;> cases elseBranch <;>
                  exact PreservesVariable.pure _
  case case10 =>
    intro discriminant arms armsIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesVariables
        context discriminant).preservesVariable.bind fun _ =>
          armsIH.bind fun _ =>
            PreservesVariable.pure _
  case case11 =>
    intro condition body bodyIH
    rw [lowerStatement]
    exact
      (lowerExpr_preservesVariables
        context condition).preservesVariable.bind fun _ =>
          bodyIH.bind fun _ =>
            PreservesVariable.pure _
  case case12 =>
    rw [lowerStatement]
    exact PreservesVariable.pure _
  case case13 =>
    intro value
    rw [lowerStatement]
    exact
      (lowerExpr_preservesVariables
        context value).preservesVariable.bind fun _ =>
          PreservesVariable.pure _
  case case14 =>
    intro label
    rw [lowerStatement]
    exact
      (resolveIdentifier_preservesVariables
        context label).preservesVariable.bind fun _ =>
          PreservesVariable.pure _
  case case15 =>
    intro name body bodyIH
    rw [lowerStatement]
    exact
      (resolveIdentifier_preservesVariables
        context name).preservesVariable.bind fun _ =>
          bodyIH.bind fun _ =>
            PreservesVariable.pure _
  case case16 =>
    rw [lowerArms]
    exact PreservesVariable.pure _
  case case17 =>
    intro value body arms bodyIH armsIH
    rw [lowerArms]
    exact bodyIH.bind fun _ =>
      armsIH.bind fun _ =>
        PreservesVariable.pure _
  case case18 =>
    rw [lowerStatements]
    exact PreservesVariable.pure _
  case case19 =>
    intro statement statements headIH tailIH
    rw [lowerStatements]
    exact headIH.bind fun _ =>
      tailIH.bind fun _ =>
        PreservesVariable.pure _

/--
Every successful statement-list lowering preserves each automatic-variable
pair accumulated before the list began.
-/
theorem lowerStatements_preservesVariable (context : Context)
    (statements : List Surface.Statement) :
    PreservesVariable (lowerStatements context statements) := by
  induction statements with
  | nil =>
      rw [lowerStatements]
      exact PreservesVariable.pure _
  | cons statement statements ih =>
      rw [lowerStatements]
      exact (lowerStatement_preservesVariable context statement).bind fun _ =>
        ih.bind fun _ =>
          PreservesVariable.pure _

/-
Lowering declaration-free Surface-C syntax preserves the exact accumulated
Clight automatic-variable list.
-/

mutual

/-- Lowering a declaration-free statement leaves the automatic-variable list unchanged. -/
theorem DeclarationFreeStatement.lowering_preservesVariables
    {statement : Surface.Statement}
    (free : DeclarationFreeStatement statement)
    (context : Context) :
    PreservesVariables (lowerStatement context statement) := by
  cases free with
  | skip =>
      rw [lowerStatement]
      exact PreservesVariables.pure _
  | expression value =>
      rw [lowerStatement]
      exact (lowerEffect_preservesVariables context value).bind fun _ =>
        PreservesVariables.pure _
  | assign left right =>
      rw [lowerStatement]
      exact (lowerLValue_preservesVariables context left).bind fun _ =>
        (lowerExpr_preservesVariables context right).bind fun _ =>
          PreservesVariables.pure _
  | block bodyFree =>
      rw [lowerStatement]
      exact scoped_preservesVariables
        (lowerStatements context _)
        Clight.Statement.sourceSeq
        (bodyFree.lowering_preservesVariables context)
  | codeBlock bodyFree =>
      rw [lowerStatement]
      exact scoped_preservesVariables
        (lowerStatements context _)
        Clight.Statement.sourceSeq
        (bodyFree.lowering_preservesVariables context)
  | sequence bodyFree =>
      rw [lowerStatement]
      exact (bodyFree.lowering_preservesVariables context).bind fun _ =>
        PreservesVariables.pure _
  | ifThenElse style condition thenFree elseFree =>
      rw [lowerStatement]
      exact (lowerExpr_preservesVariables context condition).bind fun _ =>
        (thenFree.lowering_preservesVariables context).bind fun _ =>
          (elseFree.lowering_preservesVariables context).bind fun _ => by
            cases thenFree <;> cases elseFree <;>
              exact PreservesVariables.pure _
  | switch discriminant armsFree =>
      rw [lowerStatement]
      exact (lowerExpr_preservesVariables context discriminant).bind fun _ =>
        (armsFree.lowering_preservesVariables context).bind fun _ =>
          PreservesVariables.pure _
  | whileLoop condition bodyFree =>
      rw [lowerStatement]
      exact (lowerExpr_preservesVariables context condition).bind fun _ =>
        (bodyFree.lowering_preservesVariables context).bind fun _ =>
          PreservesVariables.pure _
  | returnNone =>
      rw [lowerStatement]
      exact PreservesVariables.pure _
  | returnSome value =>
      rw [lowerStatement]
      exact (lowerExpr_preservesVariables context value).bind fun _ =>
        PreservesVariables.pure _
  | gotoStatement label =>
      rw [lowerStatement]
      exact (resolveIdentifier_preservesVariables context label).bind fun _ =>
        PreservesVariables.pure _
  | label name bodyFree =>
      rw [lowerStatement]
      exact (resolveIdentifier_preservesVariables context name).bind fun _ =>
        (bodyFree.lowering_preservesVariables context).bind fun _ =>
          PreservesVariables.pure _

/-- Lowering a declaration-free statement list leaves the automatic-variable list unchanged. -/
theorem DeclarationFreeStatements.lowering_preservesVariables
    {statements : List Surface.Statement}
    (free : DeclarationFreeStatements statements)
    (context : Context) :
    PreservesVariables (lowerStatements context statements) := by
  cases free with
  | nil =>
      rw [lowerStatements]
      exact PreservesVariables.pure _
  | cons headFree tailFree =>
      rw [lowerStatements]
      exact (headFree.lowering_preservesVariables context).bind fun _ =>
        (tailFree.lowering_preservesVariables context).bind fun _ =>
          PreservesVariables.pure _

/-- Lowering a declaration-free switch-arm list with `lowerArms` leaves the automatic-variable list unchanged. -/
theorem DeclarationFreeArms.lowering_preservesVariables
    {arms : List (Option Nat × List Surface.Statement)}
    (free : DeclarationFreeArms arms)
    (context : Context) :
    PreservesVariables (lowerArms context arms) := by
  cases free with
  | nil =>
      rw [lowerArms]
      exact PreservesVariables.pure _
  | cons value bodyFree tailFree =>
      rw [lowerArms]
      exact (bodyFree.lowering_preservesVariables context).bind fun _ =>
        (tailFree.lowering_preservesVariables context).bind fun _ =>
          PreservesVariables.pure _

end

/--
A successful lowering of an automatic local declaration without an
initializer emits no executable Clight statement.
-/
theorem lower_declaration_without_initializer_output
    {context : Context}
    {initialState finalState : State}
    {surfaceType : Surface.CType}
    {name : String}
    {statement : Clight.Statement}
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name none)).run
          initialState =
        .ok (statement, finalState)) :
    statement = .skip := by
  simp [lowerStatement] at hlowering
  cases htype :
      declarationType context surfaceType none with
  | error error =>
      simp only [htype, Bind.bind] at hlowering
      cases hlowering
  | ok declaration =>
      obtain ⟨completeType, clightType, kind⟩ := declaration
      simp only [htype, Bind.bind, Except.bind] at hlowering
      cases hidentifier :
          (resolveIdentifier context name).run initialState with
      | error error =>
          simp [hidentifier] at hlowering
      | ok result =>
          obtain ⟨identifier, identifierState⟩ := result
          simp only [hidentifier] at hlowering
          cases hadd :
              (addDeclaredLocal {
                sourceName := name
                identifier := identifier
                type := clightType
                kind := kind
              }).run identifierState with
          | error error =>
              simp [hadd, Functor.map, Except.map] at hlowering
          | ok result =>
              obtain ⟨_, addedState⟩ := result
              simp [hadd, Functor.map, Except.map] at hlowering
              exact hlowering.1.symm

end LeanCodegen.EmitC.ToClight
