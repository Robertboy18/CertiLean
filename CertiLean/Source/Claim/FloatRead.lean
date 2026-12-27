/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ScalarArray

/-!
# Float array reads

The table uses the same source steps as byte arrays. It counts eight-byte
elements and transports the bits of each double without doing arithmetic.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- The four read operations of `FloatArray`. -/
inductive FloatOp where
  | size
  | usize
  | get
  | uget
  deriving DecidableEq

namespace FloatOp

/-- Operations whose calls the validator can select. -/
def all : List FloatOp := [.size, .usize, .get, .uget]

/-- No constructor is missing from the selector. -/
theorem mem_all (op : FloatOp) : op ∈ all := by
  cases op <;> simp [all]

/-- Lean declarations with binary64 array arguments. -/
def name : FloatOp → Name
  | .size => ``FloatArray.size
  | .usize => ``FloatArray.usize
  | .get => ``FloatArray.get
  | .uget => ``FloatArray.uget

/-- The corresponding LP64 extern names in `lean.h`. `lean_sarray_size` serves byte arrays too. -/
def symbol : FloatOp → String
  | .size => "lean_float_array_size"
  | .usize => "lean_sarray_size"
  | .get => "lean_float_array_fget"
  | .uget => "lean_float_array_uget"

/-- Both accessors erase their bounds proof. -/
def dropped : FloatOp → List Bool
  | .size | .usize => [false]
  | .get | .uget => [false, false, true]

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- Each Lean declaration identifies one operation. -/
theorem name_inj {op other : FloatOp} (eq : op.name = other.name) : op = other := by
  cases op <;> cases other <;> first | rfl | exact absurd eq (by decide +kernel)

/-- Reading an element preserves the full bit pattern of the selected double. -/
def Step : FloatOp → List Value → State → State → Value → Prop
  | .size => ScalarKind.Size .float .boxed
  | .usize => ScalarKind.Size .float .word
  | .get => ScalarKind.Get .float .boxed
  | .uget => ScalarKind.Get .float .word

/-- A read never changes the source state. -/
theorem Step.same {op : FloatOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : s' = s := by
  cases op with
  | size | usize => obtain ⟨_, _, _, _, _, -, -, -, -, same, -⟩ := step; exact same
  | get | uget => obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, same, -⟩ := step; exact same

/-- Every local is unchanged across the call. -/
theorem Step.reads {op : FloatOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : ∀ x, s'.read x = s.read x := by
  rw [step.same]
  exact fun _ => rfl

/-- The result and the final state are determined by the input. -/
theorem Step.unique {op : FloatOp} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (one : op.Step vs s s₁ r₁) (two : op.Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  cases op with
  | size => exact ScalarKind.Size.unique (k := .float) (form := .boxed) one two
  | usize => exact ScalarKind.Size.unique (k := .float) (form := .word) one two
  | get => exact ScalarKind.Get.unique (k := .float) (idx := .boxed) one two
  | uget => exact ScalarKind.Get.unique (k := .float) (idx := .word) one two

/-- The call table used by the source semantics and the validator. -/
def table : CallTable FloatOp := ⟨name, symbol, dropped, Step, name_inj⟩

end FloatOp
end CertiLean.Source.Model
