/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.StraightLine

/-!
# Deciding the straight-line shape

`StraightLineReady.check` is a Boolean test of the shape that
`StraightLineReady` certifies: a chain of `let`s, each binding an erased value
with an object type, a natural literal below `UInt32.size` with an object
type, or a scalar literal (`LiteralLowering.isScalarLiteral`), ending in a
`return`. `StraightLineReady.of_check` shows the test sound, so a closed body
gets its certificate from `decide +kernel` on the test.
-/

@[expose] public section

namespace CertiLean.EmitC.LiteralLowering

open Lean.Compiler.LCNF

/-- Whether a literal is one of the scalar literals of `IsScalarLiteral`. -/
def isScalarLiteral : LitValue → Bool
  | .uint8 _ | .uint16 _ | .uint32 _ | .uint64 _ | .usize _ => true
  | .nat _ | .str _ => false

/-- `isScalarLiteral` decides `IsScalarLiteral`. -/
theorem isScalarLiteral_iff {literal : LitValue} :
    isScalarLiteral literal = true ↔ IsScalarLiteral literal := by
  constructor
  · intro scalar
    cases literal with
    | nat => exact absurd scalar Bool.false_ne_true
    | str => exact absurd scalar Bool.false_ne_true
    | uint8 value => exact .uint8 value
    | uint16 value => exact .uint16 value
    | uint32 value => exact .uint32 value
    | uint64 value => exact .uint64 value
    | usize value => exact .usize value
  · intro scalar
    cases scalar <;> rfl

end CertiLean.EmitC.LiteralLowering

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.EmitC

namespace StraightLineReady

/--
Whether the value of a `let` is one that `StraightLineReady` admits: an erased
value or a natural literal below `UInt32.size`, each with an object type, or a
scalar literal.
-/
def letValueReady (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .erased => Direct.isObjectType declaration.type
  | .lit (.nat literal) => decide (literal < UInt32.size) && Direct.isObjectType declaration.type
  | .lit literal => LiteralLowering.isScalarLiteral literal
  | _ => false

/--
Whether a body is a chain of `let`s whose values satisfy `letValueReady`,
ending in a `return`.
-/
def check : Code .impure → Bool
  | .return _ => true
  | .let declaration next => letValueReady declaration && check next
  | _ => false

/-- A body that passes `check` is straight-line. -/
theorem of_check : {code : Code .impure} → check code = true → StraightLineReady code
  | .return fvarId, _ => .return fvarId
  | .let declaration next, checked => by
      simp only [check, Bool.and_eq_true] at checked
      obtain ⟨valueReady, nextChecked⟩ := checked
      have nextReady := of_check nextChecked
      unfold letValueReady at valueReady
      split at valueReady
      · next value => exact .erased value valueReady nextReady
      · next literal value =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at valueReady
          exact .natural value valueReady.1 valueReady.2 nextReady
      · next literal _ value =>
          exact .scalar value (LiteralLowering.isScalarLiteral_iff.mp valueReady) nextReady
      · cases valueReady

end StraightLineReady

end CertiLean.CompCert.V318.Concrete.Runtime
