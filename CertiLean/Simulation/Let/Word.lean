/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.CallSearch
public import CertiLean.Runtime.Lowering.LP64
public import CertiLean.Simulation.Let.Literal
public import CertiLean.ToClight.Call.Box

import all CertiLean.EmitC.CallSearch
import all CertiLean.EmitC.Surface

/-! # LP64 lowering of a natural literal passed as `uint64_t` -/

@[expose] public section

namespace CertiLean.EmitC.Simulation.WordNatural

open Lean.Compiler.LCNF CertiLean.CompCert.V318

/-- The surface expression of the natural literal `value` passed as `uint64_t`: the runtime call
of `lean_uint64_to_nat` on the `unsigned long long` integer literal `value`. -/
def surfaceValue (value : Nat) : Surface.Expr :=
  Direct.runtimeCallWithPrototype "lean_uint64_to_nat" .leanObjectPointer [.uint64]
    [.integer value .unsignedLongLong (.longLong .unsigned)]

/-- The Clight designator of `lean_uint64_to_nat`, typed as an LP64 function from `uint64_t` to
the object pointer type with the default calling convention. -/
def functionExpression : Clight.Expr :=
  .variable (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat")
    (.function [ScalarClight.uint64Type] (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
      Clight.defaultCallingConvention)

/-- The Clight argument of the call: the `uint64_t` constant `UInt64.ofNat value`. -/
def argument (value : Nat) : Clight.Expr :=
  .constLong (UInt64.ofNat value) ScalarClight.uint64Type

/-- The fresh LP64 identifier, with its certificate, for the object-pointer temporary that
receives the call result in `state`. -/
def fresh (state : ToClight.State) :=
  LP64ClightContext.freshIdentifierSupply.certificate state
    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)

private theorem integerType {value : Nat} (fits : value < UInt64.size) :
    Surface.integerLiteralType LP64ClightContext.context.target.integers value .unsignedLongLong =
      some (.longLong .unsigned) := by
  have bound : value < 2 ^ LP64ClightContext.context.target.integers.longLongBits := fits
  simp [Surface.integerLiteralType, Surface.fitsUnsignedDecimal, bound]

/-- On an LP64 target, `Direct.emitLet` emits for a `let` of the natural literal `value` with
`2 ^ 32 ≤ value < 2 ^ 64` the single assignment of `surfaceValue value` to the destination. -/
theorem emitLet {directContext : Direct.Context} {state : ToClight.State} {declaration : LetDecl .impure}
    (target : directContext.target = LP64ClightContext.context.target)
    (destination : LetLocal directContext LP64ClightContext.context state declaration) {value : Nat}
    (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size)
    (shape : declaration.value = .lit (.nat value)) :
    Direct.emitLet directContext declaration = .ok [scalarLiteralSurfaceStatement destination (surfaceValue value)] := by
  apply SemanticBridge.emitLet_literal_assignment shape destination.typeEmission
  rw [Direct.emitLiteralValue_nat_uint64 _ notSmall fits]
  simp only [Direct.integerLiteral, target, integerType fits]
  rfl

/-- Searching the emitted prefix finds precisely the wrapper, not its transitive allocator. -/
theorem callsAny (selected : String → Bool) {directContext : Direct.Context} {state : ToClight.State}
    {declaration : LetDecl .impure} (target : directContext.target = LP64ClightContext.context.target)
    (destination : LetLocal directContext LP64ClightContext.context state declaration) {value : Nat}
    (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size)
    (shape : declaration.value = .lit (.nat value)) {statements : List Surface.Statement}
    (emission : Direct.emitLet directContext declaration = .ok statements) :
    statements.any (Surface.Statement.callsAny selected) = selected "lean_uint64_to_nat" := by
  cases Except.ok.inj (emission.symm.trans (emitLet target destination notSmall fits shape))
  change ((false || ((selected "lean_uint64_to_nat" || false) || false)) || false) = _
  simp

private theorem lowerArgument (state : ToClight.State) {value : Nat} (fits : value < UInt64.size) :
    (ToClight.lowerExpr LP64ClightContext.context (.integer value .unsignedLongLong (.longLong .unsigned))).run state =
      .ok ({ setup := [], value := argument value }, state) := by
  simp [ToClight.lowerExpr, ToClight.integerExpr, ToClight.integerExprResult, integerType fits,
    ToClight.ofType, show LP64ClightContext.context.target.integers.longLongBits = 64 from rfl]
  rfl

/-- The word call allocates one temporary and no string global. -/
theorem lowerPrefix {directContext : Direct.Context} {state : ToClight.State} {declaration : LetDecl .impure}
    (destination : LetLocal directContext LP64ClightContext.context state declaration) {value : Nat}
    (fits : value < UInt64.size) :
    (ToClight.lowerStatements LP64ClightContext.context [scalarLiteralSurfaceStatement destination (surfaceValue value)]).run
      state = .ok ([literalCallClightStatement destination functionExpression [argument value] (fresh state)],
        (fresh state).finalState) := by
  have left := SemanticBridge.lower_local_lvalue LP64ClightContext.context state
    destination.generatedLocal.binding (Direct.binderName declaration.binderName)
    destination.destinationSurfaceType destination.generatedLocal.resolves destination.generatedLocal.kind
  have designator := ToClight.lower_global_expression LP64ClightContext.context state "lean_uint64_to_nat"
    (.function .leanObjectPointer [.uint64]) (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat")
    (.function [ScalarClight.uint64Type] (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
      Clight.defaultCallingConvention) rfl (by
        simp [ToClight.ofType, ToClight.ofTypes, RuntimeHeaderClight.ofType_leanObjectPointer,
          ScalarClight.uint64Type, Bind.bind, Pure.pure, Except.bind, Except.pure])
  exact SemanticBridge.lowerStatements_singleton (ToClight.lower_assignment_call_no_setup
    LP64ClightContext.context state state state state (fresh state).finalState _ _ _ .leanObjectPointer
    _ _ _ _ (fresh state).identifier (by decide) left designator
    (ScalarBoxing.lowerExprList_singleton _ _ _ _ (lowerArgument state fits))
    (RuntimeHeaderClight.ofType_leanObjectPointer _) (fresh state).lower)

/-- The prefix returned by the actual emitter lowers to the specified call and assignment. -/
theorem lowerEmitted {directContext : Direct.Context} {state : ToClight.State} {declaration : LetDecl .impure}
    (target : directContext.target = LP64ClightContext.context.target)
    (destination : LetLocal directContext LP64ClightContext.context state declaration) {value : Nat}
    (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size)
    (shape : declaration.value = .lit (.nat value)) {statements : List Surface.Statement}
    (emission : Direct.emitLet directContext declaration = .ok statements) :
    (ToClight.lowerStatements LP64ClightContext.context statements).run state =
      .ok ([literalCallClightStatement destination functionExpression [argument value] (fresh state)],
        (fresh state).finalState) := by
  cases Except.ok.inj (emission.symm.trans (emitLet target destination notSmall fits shape))
  exact lowerPrefix destination fits

end CertiLean.EmitC.Simulation.WordNatural
