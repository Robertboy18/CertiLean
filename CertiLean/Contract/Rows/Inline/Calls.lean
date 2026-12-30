/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.Claim
public import CertiLean.Source.Claim.ScalarPayload
public import Lean.Expr

/-!
# The calls of a Lean function

The source step of a claim says which calls of the source model the claim is about. This module says
which of them are calls of a Lean function, so that the statement of a claim can show that its step
is about the extern of its row:

* `Represents α`: which values of the source model stand for a value of the Lean type `α` at a
  state. `Word` and `Natural` are the types whose values are machine words and natural numbers.
* `Callable φ`: the calls of a function of the type `φ`. The arguments stand for values of the
  parameters before the call, and the result stands for the value of the function after it. A type
  argument is the type of the values of the source model itself: a polymorphic function does not
  look at the elements of an array, so its value on them gives its value at every type. A proof has
  any value.
* `Step.calls f`: the calls of the Lean function `f`.
* `Step.of whole part within`: the step `part`, whose calls are calls of `whole` (`Step.Within`).
* `Step.given name step`: the step of an extern that is opaque in Lean. There is no Lean definition
  to compare the step with, so the claim itself says what the extern does.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.Source.Model (NatRep IntRep ScalarKind)

/-! ## The types of words and of natural numbers -/

/-- A type whose values are machine words: at run time they are unboxed scalars of one kind. -/
class Word (α : Type) where
  /-- The C type. -/
  kind : Source.ScalarKind
  /-- The word of a value. -/
  word : α → kind.Word
  /-- Some value. -/
  some : α

instance : Word UInt8 := ⟨.uint8, fun a => a, 0⟩
instance : Word UInt16 := ⟨.uint16, fun a => a, 0⟩
instance : Word UInt32 := ⟨.uint32, fun a => a, 0⟩
instance : Word UInt64 := ⟨.uint64, fun a => a, 0⟩
instance : Word USize := ⟨.usize, USize.toUInt64, 0⟩
instance : Word Int8 := ⟨.uint8, Int8.toUInt8, 0⟩
instance : Word Int16 := ⟨.uint16, Int16.toUInt16, 0⟩
instance : Word Int32 := ⟨.uint32, Int32.toUInt32, 0⟩
instance : Word Int64 := ⟨.uint64, Int64.toUInt64, 0⟩
instance : Word ISize := ⟨.usize, fun a => a.toUSize.toUInt64, 0⟩
instance : Word Bool := ⟨.uint8, fun a => if a then 1 else 0, false⟩
instance : Word Ordering := ⟨.uint8, fun a => a.ctorIdx.toUInt8, .eq⟩
instance : Word Char := ⟨.uint32, Char.val, 'a'⟩

/-- The source value of a word. -/
def Word.source {α : Type} [Word α] (a : α) : CertiLean.Runtime.Value :=
  .scalar ((Word.kind α).scalar (Word.word a))

/-- A type whose values are natural numbers at run time. -/
class Natural (α : Type) where
  /-- The number of a value. -/
  number : α → Nat
  /-- The value of the number 0. -/
  zero : α
  /-- Its number is 0. -/
  number_zero : number zero = 0

instance : Natural Nat := ⟨fun n => n, 0, rfl⟩
instance {w : Nat} : Natural (BitVec w) := ⟨BitVec.toNat, 0#w, by simp⟩
instance : Natural String.Pos.Raw := ⟨String.Pos.Raw.byteIdx, 0, rfl⟩

/-! ## The values of the Lean types -/

/-- The values of the source model that stand for the values of a Lean type. The source model also
has arguments that no call has at run time, such as a tagged number too large for a word. A result
that stands for a value has the form that the runtime gives it. -/
class Represents (α : Type u) where
  /-- At the state, an argument with this value stands for `a`. -/
  Is : CertiLean.Runtime.State → α → CertiLean.Runtime.Value → Prop
  /-- At the state, a result with this value stands for `a`. -/
  Returns : CertiLean.Runtime.State → α → CertiLean.Runtime.Value → Prop := Is

/-- The value points to an object of the heap with such a payload. -/
def PointsTo (state : CertiLean.Runtime.State) (v : CertiLean.Runtime.Value)
    (payload : CertiLean.Runtime.Payload → Prop) : Prop :=
  ∃ a o, v = .heap a ∧ state.heap a = some o ∧ payload o.payload

instance {α : Type} [Word α] : Represents α where
  Is _ a v := v = Word.source a

/-- A number below `2 ^ 63` is a tagged number, and another one an object with a big number
(`NatRep`). The source model writes an index as a tagged number of any size. -/
instance {α : Type} [Natural α] : Represents α where
  Is state a v := v = .tagged (Natural.number a) ∨ NatRep state (Natural.number a) v
  Returns state a v := NatRep state (Natural.number a) v

/-- The cached data of an expression is a single 64-bit word. -/
instance : Word Lean.Expr.Data := ⟨.uint64, fun a => a, (0 : UInt64)⟩

/-- The object slots preceding the scalar area of each expression constructor.
The computed field does not add an object slot. -/
def ExprCache.slots : Lean.Expr → Nat
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .lit .. => 1
  | .const .. | .app .. | .mdata .. => 2
  | .lam .. | .forallE .. | .proj .. => 3
  | .letE .. => 4

/-- The first eight bytes after the object fields, in the target byte order. -/
def ExprCache.bytes (d : Lean.Expr.Data) : List UInt8 :=
  ((CertiLean.Runtime.Scalar.uint64 d).storedBytes? .little).getD []

/-- The representation needed to read an expression's computed field.
It records the tag, object-slot count and stored `data` prefix. Child
values and trailing bytes are not inspected by the projection. -/
instance : Represents Lean.Expr where
  Is s e v := ∃ a o, ∃ fields : List CertiLean.Runtime.Value, ∃ rest,
    v = .heap a ∧ s.heap a = some o ∧
    o.header.tag = e.ctorIdx ∧ fields.length = ExprCache.slots e ∧
    o.payload = .constructor fields [] (ExprCache.bytes e.data ++ rest)

/-- The runtime boxes the `Char` in an option's object slot, even
though a standalone `Char` argument is an unboxed 32-bit scalar. -/
instance : Represents (Option Char) where
  Is state result v := match result with
    | none => v = .tagged 0
    | some c => ∃ a o, v = .heap a ∧ state.heap a = some o ∧ o.header.tag = 1 ∧
        o.payload = .constructor [.tagged c.val.toNat] [] []

instance : Represents Int where
  Is := IntRep

instance : Represents Unit where
  Is _ _ v := v = .tagged 0

instance : Represents Float where
  Is _ x v := ∃ bits, v = .scalar (.floatBits bits) ∧ .ofBits bits = x

instance : Represents Float32 where
  Is _ x v := ∃ bits, v = .scalar (.float32Bits bits) ∧ .ofBits bits = x

/-- A decision is the Boolean that it decides. -/
instance {p : Prop} : Represents (Decidable p) where
  Is _ d v := v = Word.source d.decide

/-- The values at a type argument are those of the source model. -/
instance : Represents CertiLean.Runtime.Value where
  Is _ a v := v = a

/-- An instance of `Inhabited` is its default value. -/
instance : Represents (Inhabited CertiLean.Runtime.Value) where
  Is _ d v := v = d.default

instance : Represents (Array CertiLean.Runtime.Value) where
  Is state xs v := PointsTo state v fun payload => ∃ capacity,
    payload = .array xs.size capacity xs.toList

/-- A string object has the bytes of the string. The source model does not compare the numbers of
its bytes and characters with them, and in a result they are those of the string. -/
instance : Represents String where
  Is state text v := PointsTo state v fun payload => ∃ size capacity length,
    payload = .string size capacity length (CertiLean.Runtime.stringRuntimeBytes text)
  Returns state text v := PointsTo state v fun payload => ∃ capacity,
    payload = .string (CertiLean.Runtime.stringRuntimeBytes text).length capacity text.length
      (CertiLean.Runtime.stringRuntimeBytes text)

/-! ### Scalar arrays -/

/-- The Lean type of the elements of a scalar array. -/
abbrev _root_.CertiLean.Source.Model.ScalarKind.LeanElement : ScalarKind → Type
  | .byte => UInt8
  | .float => Float

/-- The Lean value of an element, which a float array stores as the bits of a `double`. -/
def _root_.CertiLean.Source.Model.ScalarKind.read : (kind : ScalarKind) → kind.Element →
    kind.LeanElement
  | .byte, b => b
  | .float, bits => .ofBits bits

/-- A scalar array of the source model with the elements `xs`. -/
def Scalars.Holds (kind : ScalarKind) (xs : Array kind.LeanElement)
    (payload : CertiLean.Runtime.Payload) : Prop :=
  ∃ capacity bytes, payload = .scalarArray kind.width xs.size capacity bytes ∧
    (kind.elements bytes).map kind.read = xs.toList

instance : Represents ByteArray where
  Is state xs v := PointsTo state v (Scalars.Holds .byte xs.data)

instance : Represents FloatArray where
  Is state xs v := PointsTo state v (Scalars.Holds .float xs.data)

/-! ### Objects of a well-formed state -/

section Objects

variable {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
  {o o' : CertiLean.Runtime.HeapObject} {payload : CertiLean.Runtime.Payload → Prop}

/-- A write into the header of an object keeps what it stands for. -/
theorem PointsTo.replace (points : PointsTo state (.heap a) payload) (found : state.heap a = some o)
    (same : o'.payload = o.payload) : PointsTo (state.replaceObject a o') (.heap a) payload := by
  obtain ⟨_, _, at_a, found', holds⟩ := points
  cases at_a
  cases found.symm.trans found'
  exact ⟨a, o', rfl, by simp [CertiLean.Runtime.State.replaceObject], same ▸ holds⟩

/-- An object with a new payload stands for what the payload does. -/
theorem PointsTo.of_replace (holds : payload o'.payload) :
    PointsTo (state.replaceObject a o') (.heap a) payload :=
  ⟨a, o', rfl, by simp [CertiLean.Runtime.State.replaceObject], holds⟩

/-- An array object stands for the array of its elements. -/
theorem exists_array
    (wellFormed : CertiLean.Runtime.State.WellFormed CertiLean.RuntimeLimits.lean64 state)
    (found : state.heap a = some o) {n c : Nat} {elements : List CertiLean.Runtime.Value}
    (holds : o.payload = .array n c elements) :
    elements.length = n ∧ Represents.Is state elements.toArray (.heap a) := by
  have valid := wellFormed.validObjects a o found
  rw [CertiLean.Runtime.HeapObject.Valid, holds] at valid
  have length : elements.length = n := valid.2.2.2.2.1
  exact ⟨length, a, o, rfl, found, c, by rw [holds, ← length]; simp⟩

/-- A scalar array object stands for the array of its elements. -/
theorem exists_scalars (kind : ScalarKind)
    (wellFormed : CertiLean.Runtime.State.WellFormed CertiLean.RuntimeLimits.lean64 state)
    (found : state.heap a = some o) {n c : Nat} {bytes : List UInt8}
    (holds : o.payload = .scalarArray kind.width n c bytes) :
    (kind.elements bytes).length = n ∧
      PointsTo state (.heap a)
        (Scalars.Holds kind ((kind.elements bytes).map kind.read).toArray) := by
  have valid := wellFormed.validObjects a o found
  rw [CertiLean.Runtime.HeapObject.Valid, holds] at valid
  have length : (kind.elements bytes).length = n := ScalarKind.length valid.2.2.2.2.2
  exact ⟨length, a, o, rfl, found, c, bytes, by rw [holds, ← length]; simp, rfl⟩

end Objects

/-! ## The calls -/

/-- The types of the functions whose calls the source model has. -/
class Callable (φ : Type u) where
  /-- The function takes the arguments at the first state and gives the result at the second. -/
  Call : φ → List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
    CertiLean.Runtime.Value → Prop

/-- A value is the result of the call without arguments. -/
instance (priority := low) {β : Type} [Represents β] : Callable β where
  Call b arguments _ finalState result := arguments = [] ∧ Represents.Returns finalState b result

/-- An argument stands for a value of the type of the parameter. -/
instance {α : Type u} {β : α → Type v} [Represents α] [∀ a, Callable (β a)] :
    Callable ((a : α) → β a) where
  Call f arguments state finalState result := ∃ a v rest, arguments = v :: rest ∧
    Represents.Is state a v ∧ Callable.Call (f a) rest state finalState result

/-- A proof has any value. -/
instance {p : Prop} {β : p → Type v} [∀ h, Callable (β h)] : Callable ((h : p) → β h) where
  Call f arguments state finalState result := ∃ h v rest, arguments = v :: rest ∧
    Callable.Call (f h) rest state finalState result

/-- A type argument is the type of the values of the source model. -/
instance {β : Type → Type v} [Callable (β CertiLean.Runtime.Value)] :
    Callable ((α : Type) → β α) where
  Call f arguments state finalState result := ∃ v rest, arguments = v :: rest ∧
    Callable.Call (f CertiLean.Runtime.Value) rest state finalState result

/-- An action takes a world. -/
instance {β : Type} [Represents β] : Callable (BaseIO β) where
  Call action arguments _ finalState result := ∃ world v, arguments = [v] ∧
    Represents.Returns finalState (action world).val result

/-! ## Steps with the function that they are about -/

/-- The calls of the Lean function `f`. -/
def Step.calls {φ : Type u} [Callable φ] (f : φ) : Step := Callable.Call f

/-- From a well-formed state, every call of `part` is one of `whole`. -/
def Step.Within (part whole : Step) : Prop :=
  ∀ ⦃arguments state finalState result⦄,
    CertiLean.Runtime.State.WellFormed CertiLean.RuntimeLimits.lean64 state →
      part arguments state finalState result → whole arguments state finalState result

/-- The step `part` with the step `whole` of which it has some calls. In the claim of a row, `whole`
is `Step.calls f` at the extern `f`, so the statement of the claim cannot be made with a step that
is not about `f`. -/
def Step.of (whole part : Step) (_within : part.Within whole) : Step := part

/-- `step` as the calls of the extern `name`, which is opaque in Lean. The registration of a row
checks that it is. -/
def Step.given (_name : Lean.Name) (step : Step) : Step := step

end CertiLean.Tactic.Header.Inline
