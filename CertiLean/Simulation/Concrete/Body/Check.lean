/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Ready

/-!
# The Boolean checks of the body validator

The body validator of `Body/Validate.lean` checks the shape facts of `CalleeBodyReady` with
Boolean functions that the kernel evaluates. `Lean.Expr` equality is an opaque extern the kernel
does not evaluate, so the checks match on the syntax instead. Each check has a soundness lemma:

* `clightTypeBEq`, the structural equality of Clight types (`eq_of_clightTypeBEq`);
* `isConstType name type`, that the LCNF type `type` is the constant `name` with no universe
  levels (`eq_of_isConstType`), such as `ImpureType.uint8` and `ImpureType.uint32`;
* `isScalarLiteral`, that a literal is an unboxed scalar literal (`isScalarLiteral_sound`);
* `CallArgumentTypes.check`, the arguments of a call against the Clight parameter types of the
  callee (`CallArgumentTypes.of_check`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-! ## Clight types -/

mutual

/-- The structural equality of Clight types, which the kernel evaluates. -/
def clightTypeBEq : Clight.CType → Clight.CType → Bool
  | .void, .void => true
  | .int size signedness attr, .int size' signedness' attr' =>
      decide (size = size') && decide (signedness = signedness') && decide (attr = attr')
  | .long signedness attr, .long signedness' attr' =>
      decide (signedness = signedness') && decide (attr = attr')
  | .float size attr, .float size' attr' => decide (size = size') && decide (attr = attr')
  | .pointer element attr, .pointer element' attr' =>
      clightTypeBEq element element' && decide (attr = attr')
  | .array element length attr, .array element' length' attr' =>
      clightTypeBEq element element' && decide (length = length') && decide (attr = attr')
  | .function arguments result convention, .function arguments' result' convention' =>
      clightTypeListBEq arguments arguments' && clightTypeBEq result result' &&
        decide (convention = convention')
  | .struct name attr, .struct name' attr' => decide (name = name') && decide (attr = attr')
  | .union name attr, .union name' attr' => decide (name = name') && decide (attr = attr')
  | _, _ => false

/-- The structural equality of lists of Clight types, position by position. -/
def clightTypeListBEq : List Clight.CType → List Clight.CType → Bool
  | [], [] => true
  | type :: types, type' :: types' => clightTypeBEq type type' && clightTypeListBEq types types'
  | _, _ => false

end

mutual

/-- `clightTypeBEq` is sound. -/
theorem eq_of_clightTypeBEq : ∀ (type type' : Clight.CType), clightTypeBEq type type' = true →
    type = type'
  | .void, type', equal => by cases type' <;> simp_all [clightTypeBEq]
  | .int .., type', equal => by cases type' <;> simp_all [clightTypeBEq]
  | .long .., type', equal => by cases type' <;> simp_all [clightTypeBEq]
  | .float .., type', equal => by cases type' <;> simp_all [clightTypeBEq]
  | .pointer element _, type', equal => by
      cases type' <;> simp only [clightTypeBEq, Bool.and_eq_true, decide_eq_true_eq,
        Bool.false_eq_true] at equal
      rename_i element' _
      rw [eq_of_clightTypeBEq element element' equal.1, equal.2]
  | .array element _ _, type', equal => by
      cases type' <;> simp only [clightTypeBEq, Bool.and_eq_true, decide_eq_true_eq,
        Bool.false_eq_true] at equal
      rename_i element' _ _
      rw [eq_of_clightTypeBEq element element' equal.1.1, equal.1.2, equal.2]
  | .function arguments result _, type', equal => by
      cases type' <;> simp only [clightTypeBEq, Bool.and_eq_true, decide_eq_true_eq,
        Bool.false_eq_true] at equal
      rename_i arguments' result' _
      rw [eq_of_clightTypeListBEq arguments arguments' equal.1.1,
        eq_of_clightTypeBEq result result' equal.1.2, equal.2]
  | .struct .., type', equal => by cases type' <;> simp_all [clightTypeBEq]
  | .union .., type', equal => by cases type' <;> simp_all [clightTypeBEq]

/-- `clightTypeListBEq` is sound. -/
theorem eq_of_clightTypeListBEq : ∀ (types types' : List Clight.CType),
    clightTypeListBEq types types' = true → types = types'
  | [], [], _ => rfl
  | [], _ :: _, equal => by simp [clightTypeListBEq] at equal
  | _ :: _, [], equal => by simp [clightTypeListBEq] at equal
  | type :: types, type' :: types', equal => by
      simp only [clightTypeListBEq, Bool.and_eq_true] at equal
      rw [eq_of_clightTypeBEq type type' equal.1, eq_of_clightTypeListBEq types types' equal.2]

end

/-! ## LCNF types and literals -/

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- `isConstType name type`: the LCNF type `type` is the constant `name` with no universe
levels. The names are compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`).
-/
def isConstType (name : Name) : Expr → Bool
  | .const constant [] => constant == name
  | _ => false

end ByteComparisons

/-- `isConstType` is sound. -/
theorem eq_of_isConstType {name : Name} {type : Expr} (checked : isConstType name type = true) :
    type = .const name [] := by
  match type, checked with
  | .const constant [], checked =>
      rw [isConstType, EmitC.Utf8.Name.bytesBEq_eq, beq_iff_eq] at checked
      rw [checked]

/-- `isScalarLiteral literal`: `literal` is a `UInt8`, `UInt16`, `UInt32`, `UInt64` or `USize`
literal. -/
def isScalarLiteral : LitValue → Bool
  | .uint8 _ | .uint16 _ | .uint32 _ | .uint64 _ | .usize _ => true
  | _ => false

/-- `isScalarLiteral` is sound. -/
theorem isScalarLiteral_sound {literal : LitValue} (checked : isScalarLiteral literal = true) :
    LiteralLowering.IsScalarLiteral literal := by
  cases literal with
  | uint8 value => exact .uint8 value
  | uint16 value => exact .uint16 value
  | uint32 value => exact .uint32 value
  | uint64 value => exact .uint64 value
  | usize value => exact .usize value
  | nat _ | str _ => simp [isScalarLiteral] at checked

/-! ## The arguments of a call -/

/-- The Boolean check of `CallArgumentTypes directContext arguments types`, position by position:
a variable argument has a type in `directContext` that emits to a Surface C type translating to
the Clight type at its position, and an erased argument meets `lean_object*`. -/
def CallArgumentTypes.check (directContext : Direct.Context) :
    List (Arg .impure) → List Clight.CType → Bool
  | [], [] => true
  | .fvar fvarId :: arguments, type :: types =>
      match directContext.localType fvarId with
      | some sourceType =>
          match Direct.ofImpureType? sourceType with
          | some surfaceType =>
              match ToClight.ofType LP64ClightContext.context surfaceType with
              | .ok translated =>
                  clightTypeBEq translated type && CallArgumentTypes.check directContext arguments types
              | .error _ => false
          | none => false
      | none => false
  | .erased :: arguments, type :: types =>
      clightTypeBEq type (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) &&
        CallArgumentTypes.check directContext arguments types
  | _, _ => false

/-- `CallArgumentTypes.check` is sound. -/
theorem CallArgumentTypes.of_check {directContext : Direct.Context} :
    ∀ (arguments : List (Arg .impure)) (types : List Clight.CType),
      CallArgumentTypes.check directContext arguments types = true →
      CallArgumentTypes directContext arguments types
  | [], [], _ => .nil
  | [], _ :: _, checked => by simp [CallArgumentTypes.check] at checked
  | .erased :: _, [], checked => by simp [CallArgumentTypes.check] at checked
  | .fvar _ :: _, [], checked => by simp [CallArgumentTypes.check] at checked
  | .type _ h :: _, _, _ => nomatch h
  | .fvar fvarId :: arguments, type :: types, checked => by
      unfold CallArgumentTypes.check at checked
      split at checked
      · rename_i sourceType lookup
        split at checked
        · rename_i surfaceType emitted
          split at checked
          · rename_i translated translation
            rw [Bool.and_eq_true] at checked
            have same := eq_of_clightTypeBEq _ _ checked.1
            subst same
            exact .cons lookup (by unfold Direct.ofImpureType; rw [emitted]) translation
              (CallArgumentTypes.of_check arguments types checked.2)
          · cases checked
        · cases checked
      · cases checked
  | .erased :: arguments, type :: types, checked => by
      unfold CallArgumentTypes.check at checked
      rw [Bool.and_eq_true] at checked
      have same := eq_of_clightTypeBEq _ _ checked.1
      subst same
      exact .erased (CallArgumentTypes.of_check arguments types checked.2)

end CertiLean.CompCert.V318.Concrete.Runtime
