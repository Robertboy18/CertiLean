/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Let.Word

/-!
# Exact LP64 lowering of every natural literal

The three emitter routes retain their complete natural-number domains. Only
`NaturalLiteralRoute.decimal` registers a string. These certificates describe
emission and lowering; runtime execution and global initialization are separate.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF CertiLean.CompCert.V318

local notation "ctx" => LP64ClightContext.context

/-- LP64 resolves every generated string name, including on an empty registry. -/
theorem naturalStringRegistration (state : ToClight.State) (value : String) :
    Nonempty (LiteralStringLowering.Registration ctx state value) := by
  cases found : state.stringTable.entries.find?
      (fun entry => @BEq.beq String instBEqOfDecidableEq entry.1 value) with
  | some entry =>
    refine ⟨⟨entry.2, state, ?_⟩⟩
    rw [ToClight.registerString, Utf8.beq_eq]
    simp [found]
    rfl
  | none =>
    let identifier := LP64ClightContext.sourceIdentifier
      ("__stringlit_" ++ toString state.stringTable.nextIndex)
    refine ⟨⟨identifier, { state with
      stringTable := { nextIndex := state.stringTable.nextIndex + 1
                       entries := (value, identifier) :: state.stringTable.entries }
      newStrings := (value, identifier) :: state.newStrings }, ?_⟩⟩
    rw [ToClight.registerString, Utf8.beq_eq]
    simp [found, ToClight.resolveIdentifier, LP64ClightContext.context, identifier]
    rfl

/-- A registration records exactly reuse or insertion, including its complete state update. -/
theorem naturalStringRegistrationShape {state : ToClight.State} {value : String}
    (registration : LiteralStringLowering.Registration ctx state value) :
    match state.stringTable.entries.find?
        (fun entry => @BEq.beq String instBEqOfDecidableEq entry.1 value) with
    | some entry => registration.identifier = entry.2 ∧ registration.finalState = state
    | none =>
      let identifier := LP64ClightContext.sourceIdentifier
        ("__stringlit_" ++ toString state.stringTable.nextIndex)
      registration.identifier = identifier ∧ registration.finalState = { state with
        stringTable := { nextIndex := state.stringTable.nextIndex + 1
                         entries := (value, identifier) :: state.stringTable.entries }
        newStrings := (value, identifier) :: state.newStrings } := by
  have computation := registration.registration
  rw [ToClight.registerString, Utf8.beq_eq] at computation
  cases found : state.stringTable.entries.find?
      (fun entry => @BEq.beq String instBEqOfDecidableEq entry.1 value) with
  | some entry =>
    simp [found] at computation
    change Except.ok (entry.2, state) = Except.ok (registration.identifier, registration.finalState)
      at computation
    have output := Except.ok.inj computation
    exact ⟨(congrArg Prod.fst output).symm, (congrArg Prod.snd output).symm⟩
  | none =>
    simp [found, ToClight.resolveIdentifier, LP64ClightContext.context] at computation
    change Except.ok (_, _) = Except.ok (registration.identifier, registration.finalState)
      at computation
    have output := Except.ok.inj computation
    exact ⟨(congrArg Prod.fst output).symm, (congrArg Prod.snd output).symm⟩

/-- The emitter's three disjoint ranges. Registration belongs only to the decimal route. -/
inductive NaturalLiteralRoute (state : ToClight.State) (value : Nat) : Type
  | unsigned (small : value < UInt32.size)
  | word (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size)
  | decimal (large : ¬ value < UInt64.size)
      (registration : LiteralStringLowering.Registration ctx state (toString value))

namespace NaturalLiteralRoute

/-- All natural values have a route; no successful-registration premise is needed. -/
theorem existsRoute (state : ToClight.State) (value : Nat) :
    Nonempty (NaturalLiteralRoute state value) := by
  by_cases small : value < UInt32.size
  · exact ⟨.unsigned small⟩
  · by_cases fits : value < UInt64.size
    · exact ⟨.word small fits⟩
    · obtain ⟨registration⟩ := naturalStringRegistration state (toString value)
      exact ⟨.decimal fits registration⟩

/-- The exact Surface expression selected by this route on LP64. -/
def surfaceValue {state : ToClight.State} {value : Nat}
    (route : NaturalLiteralRoute state value) : Surface.Expr :=
  match route with
  | .unsigned _ => naturalUnsignedSurfaceValue (.integer value .unsigned (.int .unsigned))
  | .word _ _ => WordNatural.surfaceValue value
  | .decimal _ _ => Direct.runtimeCallWithPrototype "lean_cstr_to_nat" .leanObjectPointer
      [.pointer (.char LP64ClightContext.context.target.charSignedness)]
      [.string (toString value) LP64ClightContext.context.target.charSignedness]

/-- Exact lowered global function designator; no runtime header is assumed. -/
def functionExpression {state : ToClight.State} {value : Nat}
    (route : NaturalLiteralRoute state value) : Clight.Expr :=
  match route with
  | .unsigned _ => .variable (LP64ClightContext.sourceIdentifier "lean_unsigned_to_nat")
      (LiteralInlineClight.unsignedToNatFunctionType ctx)
  | .word _ _ => WordNatural.functionExpression
  | .decimal _ _ => .variable (LP64ClightContext.sourceIdentifier "lean_cstr_to_nat")
      (LiteralCallLowering.cstrFunctionType ctx)

/-- Exact integer constant or registered string address. -/
def argument {state : ToClight.State} {value : Nat}
    (route : NaturalLiteralRoute state value) : Clight.Expr :=
  match route with
  | .unsigned _ => .constInt (UInt32.ofNat value) (ToClight.intType .unsigned)
  | .word _ _ => WordNatural.argument value
  | .decimal _ registration =>
      LiteralStringLowering.clightExpr ctx (toString value) registration.identifier

/-- String registration precedes temporary allocation precisely in the decimal branch. -/
def temporaryState {state : ToClight.State} {value : Nat}
    (route : NaturalLiteralRoute state value) : ToClight.State :=
  match route with
  | .unsigned _ | .word _ _ => state
  | .decimal _ registration => registration.finalState

/-- The actual LP64 temporary allocator's complete output state. -/
def finalState {state : ToClight.State} {value : Nat}
    (route : NaturalLiteralRoute state value) : ToClight.State :=
  (WordNatural.fresh route.temporaryState).finalState

private theorem unsignedIntegerType {value : Nat} (small : value < UInt32.size) :
    Surface.integerLiteralType LP64ClightContext.context.target.integers value .unsigned =
      some (.int .unsigned) := by
  have bound : value < 2 ^ LP64ClightContext.context.target.integers.intBits := small
  simp [Surface.integerLiteralType, Surface.fitsUnsignedDecimal, bound]

/-- The pure source emitter selects the recorded call for every route. -/
theorem emitValue {direct : Direct.Context}
    (target : direct.target = LP64ClightContext.context.target)
    {state : ToClight.State} {value : Nat} (route : NaturalLiteralRoute state value) :
    Direct.emitLiteralValue direct (.nat value) = .ok route.surfaceValue := by
  cases route with
  | unsigned small =>
    rw [Direct.emitLiteralValue_nat_unsigned direct small]
    simp only [Direct.integerLiteral, target, unsignedIntegerType small]
    rfl
  | word notSmall fits =>
    rw [Direct.emitLiteralValue_nat_uint64 direct notSmall fits]
    have bound : value < 2 ^ LP64ClightContext.context.target.integers.longLongBits := fits
    simp [Direct.integerLiteral, target, Surface.integerLiteralType,
      Surface.fitsUnsignedDecimal, bound, surfaceValue, WordNatural.surfaceValue]
    rfl
  | decimal large registration =>
    rw [Direct.emitLiteralValue_nat_decimal direct large]
    simp only [surfaceValue, Direct.cstrToNatParameterTypes, target]

/-- Lowering the exact route allocates one result temporary and assigns the local. -/
theorem lowerPrefix {direct : Direct.Context} {state : ToClight.State}
    {declaration : LetDecl .impure} (destination : LetLocal direct ctx state declaration)
    {value : Nat} (route : NaturalLiteralRoute state value) :
    (ToClight.lowerStatements ctx
      [scalarLiteralSurfaceStatement destination route.surfaceValue]).run state =
      .ok ([literalCallClightStatement destination route.functionExpression [route.argument]
        (WordNatural.fresh route.temporaryState)], route.finalState) := by
  have left := SemanticBridge.lower_local_lvalue ctx state destination.generatedLocal.binding
    (Direct.binderName declaration.binderName) destination.destinationSurfaceType
    destination.generatedLocal.resolves destination.generatedLocal.kind
  cases route with
  | unsigned small =>
    have designator := ToClight.lower_global_expression ctx state "lean_unsigned_to_nat"
      (.function .leanObjectPointer Direct.unsignedToNatParameterTypes)
      (LP64ClightContext.sourceIdentifier "lean_unsigned_to_nat")
      (LiteralInlineClight.unsignedToNatFunctionType ctx) rfl
      (LiteralCallLowering.ofType_unsignedFunction ctx)
    have arg : (ToClight.lowerExpr ctx (.integer value .unsigned (.int .unsigned))).run state =
        .ok ({
          setup := []
          value := .constInt (UInt32.ofNat value) (ToClight.intType .unsigned) }, state) := by
      simp [ToClight.lowerExpr, ToClight.integerExpr, ToClight.integerExprResult,
        unsignedIntegerType small]
      rfl
    exact SemanticBridge.lowerStatements_singleton (ToClight.lower_assignment_call_no_setup
      ctx state state state state (WordNatural.fresh state).finalState _ _ _ .leanObjectPointer
      _ _ _ _ (WordNatural.fresh state).identifier (by decide) left designator
      (ScalarBoxing.lowerExprList_singleton _ _ _ _ arg)
      (RuntimeHeaderClight.ofType_leanObjectPointer _) (WordNatural.fresh state).lower)
  | word notSmall fits => exact WordNatural.lowerPrefix destination fits
  | decimal large registration =>
    have designator := ToClight.lower_global_expression ctx state "lean_cstr_to_nat"
      (.function .leanObjectPointer
        [.pointer (.char LP64ClightContext.context.target.charSignedness)])
      (LP64ClightContext.sourceIdentifier "lean_cstr_to_nat")
      (LiteralCallLowering.cstrFunctionType ctx) rfl (by
        simp [LiteralCallLowering.cstrFunctionType, RuntimeHeaderClight.charPointerType,
          RuntimeHeaderClight.charType, ToClight.ofType, ToClight.ofTypes, ToClight.charType,
          ToClight.pointerType, RuntimeHeaderClight.ofType_leanObjectPointer,
          Bind.bind, Pure.pure, Except.bind, Except.pure])
    exact SemanticBridge.lowerStatements_singleton (ToClight.lower_assignment_call_no_setup
      ctx state state state registration.finalState
      (WordNatural.fresh registration.finalState).finalState
      _ _ _ .leanObjectPointer _ _ _ _ (WordNatural.fresh registration.finalState).identifier
      (by decide) left designator
      (by
        simp only [ToClight.lowerExprList, StateT.run_bind]
        rw [registration.lowerExpression]
        rfl)
      (RuntimeHeaderClight.ofType_leanObjectPointer _)
      (WordNatural.fresh registration.finalState).lower)

/-- Neither integer route registers a string or changes the existing string registry. -/
theorem stringFrame {state : ToClight.State} {value : Nat}
    (route : NaturalLiteralRoute state value) (fits : value < UInt64.size) :
    route.finalState.stringTable = state.stringTable ∧
      route.finalState.newStrings = state.newStrings := by
  cases route with
  | unsigned _ | word _ _ => exact ⟨rfl, rfl⟩
  | decimal large _ => exact False.elim (large fits)

/-- All routes preserve existing automatic-variable declarations and local bindings. -/
theorem localFrame {state : ToClight.State} {value : Nat}
    (route : NaturalLiteralRoute state value) :
    route.finalState.locals = state.locals ∧ route.finalState.variables = state.variables := by
  cases route with
  | unsigned _ | word _ _ => exact ⟨rfl, rfl⟩
  | decimal _ registration =>
    obtain ⟨_, _, output⟩ := ToClight.registerString_run_eq ctx (toString value)
      registration.registration
    change registration.finalState.locals = state.locals ∧
      registration.finalState.variables = state.variables
    rw [output]
    exact ⟨rfl, rfl⟩

/-- Registration does not consume a temporary: every route advances the counter once. -/
theorem temporaryFrame {state : ToClight.State} {value : Nat}
    (route : NaturalLiteralRoute state value) :
    route.finalState.nextFresh = state.nextFresh + 1 ∧
      route.finalState.temporaries =
        ((WordNatural.fresh route.temporaryState).identifier,
          RuntimeHeaderClight.objectPointerType ctx) :: state.temporaries := by
  cases route with
  | unsigned _ | word _ _ => exact ⟨rfl, rfl⟩
  | decimal _ registration =>
    obtain ⟨_, _, output⟩ := ToClight.registerString_run_eq ctx (toString value)
      registration.registration
    change registration.finalState.nextFresh + 1 = state.nextFresh + 1 ∧
      ((WordNatural.fresh registration.finalState).identifier,
        RuntimeHeaderClight.objectPointerType ctx) :: registration.finalState.temporaries =
      ((WordNatural.fresh registration.finalState).identifier,
        RuntimeHeaderClight.objectPointerType ctx) :: state.temporaries
    rw [output]
    exact ⟨rfl, rfl⟩

end NaturalLiteralRoute

/-- Exact emission and singleton lowering for an arbitrary natural literal on LP64. -/
structure NaturalLiteralLowering {direct : Direct.Context} {state : ToClight.State}
    {declaration : LetDecl .impure} (destination : LetLocal direct ctx state declaration)
    (value : Nat) : Type where
  shape : declaration.value = .lit (.nat value)
  route : NaturalLiteralRoute state value
  prefixEmission : Direct.emitLet direct declaration =
    .ok [scalarLiteralSurfaceStatement destination route.surfaceValue]
  prefixLowering :
    (ToClight.lowerStatements ctx
      [scalarLiteralSurfaceStatement destination route.surfaceValue]).run state =
      .ok ([literalCallClightStatement destination route.functionExpression [route.argument]
        (WordNatural.fresh route.temporaryState)], route.finalState)

namespace NaturalLiteralLowering

/-- Construct the exact lowering for every `Nat` under the explicitly fixed LP64 target. -/
theorem ofEmission {direct : Direct.Context} {state : ToClight.State}
    {declaration : LetDecl .impure} (target : direct.target = LP64ClightContext.context.target)
    (destination : LetLocal direct ctx state declaration) {value : Nat}
    (shape : declaration.value = .lit (.nat value)) :
    Nonempty (NaturalLiteralLowering destination value) := by
  obtain ⟨route⟩ := NaturalLiteralRoute.existsRoute state value
  exact ⟨{ shape := shape, route := route
           prefixEmission := SemanticBridge.emitLet_literal_assignment shape
             destination.typeEmission
             (route.emitValue target)
           prefixLowering := route.lowerPrefix destination }⟩

/-- Every certificate identifies the outputs of an actual emitted and checked prefix. -/
theorem identifiesPrefix {direct : Direct.Context} {state finalState : ToClight.State}
    {declaration : LetDecl .impure} {destination : LetLocal direct ctx state declaration}
    {value : Nat} (certificate : NaturalLiteralLowering destination value)
    {surfacePrefix : List Surface.Statement}
    (emission : Direct.emitLet direct declaration = .ok surfacePrefix)
    {clightPrefix : List Clight.Statement}
    (lowering : (ToClight.lowerStatements ctx surfacePrefix).run state =
      .ok (clightPrefix, finalState)) :
    surfacePrefix = [scalarLiteralSurfaceStatement destination certificate.route.surfaceValue] ∧
      clightPrefix = [literalCallClightStatement destination certificate.route.functionExpression
        [certificate.route.argument] (WordNatural.fresh certificate.route.temporaryState)] ∧
      finalState = certificate.route.finalState := by
  have surface := Except.ok.inj (emission.symm.trans certificate.prefixEmission)
  subst surfacePrefix
  have output := Except.ok.inj (lowering.symm.trans certificate.prefixLowering)
  exact ⟨rfl, congrArg Prod.fst output, congrArg Prod.snd output⟩

/-- Identify the actual checked prefix and final state, without a route or registration premise. -/
theorem ofPrefixLowering {direct : Direct.Context} {state finalState : ToClight.State}
    {declaration : LetDecl .impure} (target : direct.target = LP64ClightContext.context.target)
    (destination : LetLocal direct ctx state declaration) {value : Nat}
    (shape : declaration.value = .lit (.nat value)) {surfacePrefix : List Surface.Statement}
    (emission : Direct.emitLet direct declaration = .ok surfacePrefix)
    {clightPrefix : List Clight.Statement}
    (lowering : (ToClight.lowerStatements ctx surfacePrefix).run state =
      .ok (clightPrefix, finalState)) :
    ∃ certificate : NaturalLiteralLowering destination value,
      surfacePrefix = [scalarLiteralSurfaceStatement destination certificate.route.surfaceValue] ∧
      clightPrefix = [literalCallClightStatement destination certificate.route.functionExpression
        [certificate.route.argument] (WordNatural.fresh certificate.route.temporaryState)] ∧
      finalState = certificate.route.finalState := by
  obtain ⟨certificate⟩ := ofEmission target destination shape
  exact ⟨certificate, certificate.identifiesPrefix emission lowering⟩

end NaturalLiteralLowering
end CertiLean.EmitC.Simulation
