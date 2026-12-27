/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Literal

/-!
# Boxing and unboxing on the 64-bit runtime

`HeapObject.initialBoxedScalar` is the tag-zero constructor object allocated by the 64-bit
boxing primitives: a `USize` occupies the machine-word region, any other scalar its bytes
in native order. `HeapObject.initialBoxedScalar_valid` shows that it is valid for
`RuntimeLimits.lean64`.

`BoxEvaluation` is the boxing step of Lean 4.37, selected by type: `UInt8`, `UInt16` and
`UInt32` become tagged immediates, while `UInt64`, `USize`, `Float` and `Float32` allocate
one such object. `UnboxEvaluation` reads the scalar back from a tagged immediate or from a
tag-zero object with the matching payload, and leaves the state unchanged. The theorems
prove that boxing is defined on every scalar at its own type (`BoxEvaluation.total`); that
on a state well formed for `RuntimeLimits.lean64` it keeps the state well formed
(`BoxEvaluation.preserves_wellFormed`) and leaves every existing heap object in place
(`BoxEvaluation.preserves_heap`, whose well-formedness premise puts every existing object
below the fresh allocation address); that unboxing accepts only object values and still
applies after any step that keeps the existing heap objects
(`UnboxEvaluation.transport_heap`), and that unboxing the result of boxing gives back the
original scalar (`BoxEvaluation.unbox`).

`BoxingRefinement` states that the `box` and `unbox` fields of a `Primitives` record are
contained in these relations. `Primitives.withConcreteBoxing` installs them, and
`withConcreteBoxing_refines` shows that the result satisfies `BoxingRefinement`. The
explicit-boxing proofs, starting with `Passes.Boxing.Basic`, run on
`model primitives.withConcreteBoxing`; `Runtime.Concrete.Alloc` uses
`HeapObject.initialBoxedScalar`, and the boxing and unboxing body theorems in
`Simulation.Concrete.Data.Box` and `Simulation.Concrete.Data.Unbox` use `BoxingRefinement`.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean
open Lean.Compiler.LCNF

private def boxedScalarBytes
    (byteOrder : ByteOrder) (scalar : Scalar) : List UInt8 :=
  (scalar.storedBytes? byteOrder).getD []

/--
The tag-zero constructor object used by the 64-bit boxing primitives.

`USize` occupies the machine-word region. The remaining allocating scalar
types occupy the byte region in the target's native byte order.
-/
@[no_expose] def HeapObject.initialBoxedScalar
    (byteOrder : ByteOrder) (scalar : Scalar) : HeapObject where
  header := {
    references := .singleThreaded 1
    tag := 0
    other := 0
  }
  payload :=
    match scalar with
    | .usize value => .constructor [] [value] []
    | _ =>
        .constructor [] []
          (boxedScalarBytes byteOrder scalar)

/-- For any byte order and scalar, the boxed-scalar object is valid for `RuntimeLimits.lean64`. -/
theorem HeapObject.initialBoxedScalar_valid
    (byteOrder : ByteOrder) (scalar : Scalar) :
    (HeapObject.initialBoxedScalar byteOrder scalar).Valid
      RuntimeLimits.lean64 := by
  cases byteOrder <;> cases scalar <;>
    simp [HeapObject.Valid, HeapObject.initialBoxedScalar,
      boxedScalarBytes, Scalar.storedBytes?, Scalar.storedBytesLE?, RefCount.Live,
      allObjectValues, RuntimeLimits.lean64]

/--
Lean 4.37 boxing behavior on the supported 64-bit runtime.

`UInt8`, `UInt16`, and `UInt32` use tagged immediates. The other scalar types
allocate one tag-zero constructor object.
-/
inductive BoxEvaluation (byteOrder : ByteOrder) :
    Expr → Value → State → State → Value → Prop where
  | uint8 :
      BoxEvaluation byteOrder ImpureType.uint8
        (.scalar (.uint8 value)) state state (.tagged value.toNat)
  | uint16 :
      BoxEvaluation byteOrder ImpureType.uint16
        (.scalar (.uint16 value)) state state (.tagged value.toNat)
  | uint32 :
      BoxEvaluation byteOrder ImpureType.uint32
        (.scalar (.uint32 value)) state state (.tagged value.toNat)
  | uint64 :
      BoxEvaluation byteOrder ImpureType.uint64
        (.scalar (.uint64 value)) state
        (state.allocate <|
          HeapObject.initialBoxedScalar byteOrder (.uint64 value)).1
        (state.allocate <|
          HeapObject.initialBoxedScalar byteOrder (.uint64 value)).2
  | usize :
      BoxEvaluation byteOrder ImpureType.usize
        (.scalar (.usize value)) state
        (state.allocate <|
          HeapObject.initialBoxedScalar byteOrder (.usize value)).1
        (state.allocate <|
          HeapObject.initialBoxedScalar byteOrder (.usize value)).2
  | float :
      BoxEvaluation byteOrder ImpureType.float
        (.scalar (.floatBits bits)) state
        (state.allocate <|
          HeapObject.initialBoxedScalar byteOrder (.floatBits bits)).1
        (state.allocate <|
          HeapObject.initialBoxedScalar byteOrder (.floatBits bits)).2
  | float32 :
      BoxEvaluation byteOrder ImpureType.float32
        (.scalar (.float32Bits bits)) state
        (state.allocate <|
          HeapObject.initialBoxedScalar byteOrder (.float32Bits bits)).1
        (state.allocate <|
          HeapObject.initialBoxedScalar byteOrder (.float32Bits bits)).2

/-- Type-selected unboxing behavior on the supported 64-bit runtime. -/
inductive UnboxEvaluation (byteOrder : ByteOrder) :
    Expr → Value → State → State → Value → Prop where
  | uint8 :
      UnboxEvaluation byteOrder ImpureType.uint8
        (.tagged payload) state state
        (.scalar (.uint8 payload.toUInt8))
  | uint16 :
      UnboxEvaluation byteOrder ImpureType.uint16
        (.tagged payload) state state
        (.scalar (.uint16 payload.toUInt16))
  | uint32 :
      UnboxEvaluation byteOrder ImpureType.uint32
        (.tagged payload) state state
        (.scalar (.uint32 payload.toUInt32))
  | uint64
      (hlookup : state.heap address = some object)
      (htag : object.header.tag = 0)
      (hpayload : object.payload = .constructor [] [] bytes)
      (hbytes :
        (Scalar.uint64 value).storedBytes? byteOrder = some bytes) :
      UnboxEvaluation byteOrder ImpureType.uint64
        (.heap address) state state (.scalar (.uint64 value))
  | usize
      (hlookup : state.heap address = some object)
      (htag : object.header.tag = 0)
      (hpayload : object.payload = .constructor [] [value] []) :
      UnboxEvaluation byteOrder ImpureType.usize
        (.heap address) state state (.scalar (.usize value))
  | float
      (hlookup : state.heap address = some object)
      (htag : object.header.tag = 0)
      (hpayload : object.payload = .constructor [] [] bytes)
      (hbytes :
        (Scalar.floatBits bits).storedBytes? byteOrder = some bytes) :
      UnboxEvaluation byteOrder ImpureType.float
        (.heap address) state state (.scalar (.floatBits bits))
  | float32
      (hlookup : state.heap address = some object)
      (htag : object.header.tag = 0)
      (hpayload : object.payload = .constructor [] [] bytes)
      (hbytes :
        (Scalar.float32Bits bits).storedBytes? byteOrder = some bytes) :
      UnboxEvaluation byteOrder ImpureType.float32
        (.heap address) state state (.scalar (.float32Bits bits))

/--
Boxing is defined on every scalar at its own type: from any state, `BoxEvaluation` relates
`.scalar scalar` at `scalar.impureType` to some final state and result.
-/
theorem BoxEvaluation.total
    (byteOrder : ByteOrder) (scalar : Scalar) (state : State) :
    ∃ state' result,
      BoxEvaluation byteOrder scalar.impureType (.scalar scalar)
        state state' result := by
  cases scalar with
  | uint8 => exact ⟨state, _, .uint8⟩
  | uint16 => exact ⟨state, _, .uint16⟩
  | uint32 => exact ⟨state, _, .uint32⟩
  | uint64 value =>
      exact
        ⟨(state.allocate <|
            HeapObject.initialBoxedScalar byteOrder (.uint64 value)).1,
          (state.allocate <|
            HeapObject.initialBoxedScalar byteOrder (.uint64 value)).2,
          .uint64⟩
  | usize value =>
      exact
        ⟨(state.allocate <|
            HeapObject.initialBoxedScalar byteOrder (.usize value)).1,
          (state.allocate <|
            HeapObject.initialBoxedScalar byteOrder (.usize value)).2,
          .usize⟩
  | floatBits bits =>
      exact
        ⟨(state.allocate <|
            HeapObject.initialBoxedScalar byteOrder (.floatBits bits)).1,
          (state.allocate <|
            HeapObject.initialBoxedScalar byteOrder (.floatBits bits)).2,
          .float⟩
  | float32Bits bits =>
      exact
        ⟨(state.allocate <|
            HeapObject.initialBoxedScalar byteOrder (.float32Bits bits)).1,
          (state.allocate <|
            HeapObject.initialBoxedScalar byteOrder (.float32Bits bits)).2,
          .float32⟩

/-- A boxing step keeps a state well formed for `RuntimeLimits.lean64`. -/
theorem BoxEvaluation.preserves_wellFormed
    (hbox : BoxEvaluation byteOrder type input state state' result)
    (hstate : state.WellFormed RuntimeLimits.lean64) :
    state'.WellFormed RuntimeLimits.lean64 := by
  cases hbox with
  | uint8 | uint16 | uint32 =>
      exact hstate
  | uint64 | usize | float | float32 =>
      exact state.allocate_wellFormed _
        hstate (HeapObject.initialBoxedScalar_valid _ _)

/--
Boxing preserves every object that was allocated before the boxing step.

The well-formedness hypothesis rules out an existing object at the fresh
allocation address.
-/
theorem BoxEvaluation.preserves_heap
    (hbox : BoxEvaluation byteOrder type input state state' result)
    (hstate : state.WellFormed RuntimeLimits.lean64) :
    ∀ address object,
      state.heap address = some object →
        state'.heap address = some object := by
  intro address object hlookup
  cases hbox with
  | uint8 | uint16 | uint32 =>
      exact hlookup
  | uint64 | usize | float | float32 =>
      have hne : address ≠ state.next := by
        intro heq
        subst address
        have hlt :=
          hstate.heapBelowNext state.next object hlookup
        exact Nat.lt_irrefl state.next hlt
      rw [State.allocate_preserves_lookup state _ address hne]
      exact hlookup

/-- Unboxing leaves the state unchanged. -/
theorem UnboxEvaluation.preservesState
    (hunbox :
      UnboxEvaluation byteOrder type input state state' result) :
    state' = state := by
  cases hunbox <;> rfl

/-- Every value accepted by a concrete unboxing operation is object-valued. -/
theorem UnboxEvaluation.input_isObject
    (hunbox :
      UnboxEvaluation byteOrder type input state state' result) :
    input.IsObject := by
  cases hunbox <;> trivial

/--
Unboxing remains valid after a transition that preserves every previously
allocated heap object exactly.
-/
theorem UnboxEvaluation.transport_heap
    (hunbox :
      UnboxEvaluation byteOrder type input state state result)
    (hheap :
      ∀ address object,
        state.heap address = some object →
          state'.heap address = some object) :
    UnboxEvaluation byteOrder type input state' state' result := by
  cases hunbox with
  | uint8 =>
      exact .uint8
  | uint16 =>
      exact .uint16
  | uint32 =>
      exact .uint32
  | uint64 hlookup htag hpayload hbytes =>
      exact .uint64 (hheap _ _ hlookup) htag hpayload hbytes
  | usize hlookup htag hpayload =>
      exact .usize (hheap _ _ hlookup) htag hpayload
  | float hlookup htag hpayload hbytes =>
      exact .float (hheap _ _ hlookup) htag hpayload hbytes
  | float32 hlookup htag hpayload hbytes =>
      exact .float32 (hheap _ _ hlookup) htag hpayload hbytes

private theorem unbox_allocated_uint64
    (byteOrder : ByteOrder) (state : State) (value : UInt64) :
    UnboxEvaluation byteOrder ImpureType.uint64
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.uint64 value)).2
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.uint64 value)).1
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.uint64 value)).1
      (.scalar (.uint64 value)) := by
  cases byteOrder with
  | little =>
      exact @UnboxEvaluation.uint64 .little
        (HeapObject.initialBoxedScalar .little (.uint64 value))
        value
        (boxedScalarBytes .little (.uint64 value))
        state.next
        (state.allocate <|
          HeapObject.initialBoxedScalar .little (.uint64 value)).1
        (by simp)
        rfl
        rfl
        rfl
  | big =>
      exact @UnboxEvaluation.uint64 .big
        (HeapObject.initialBoxedScalar .big (.uint64 value))
        value
        (boxedScalarBytes .big (.uint64 value))
        state.next
        (state.allocate <|
          HeapObject.initialBoxedScalar .big (.uint64 value)).1
        (by simp)
        rfl
        rfl
        rfl

private theorem unbox_allocated_usize
    (byteOrder : ByteOrder) (state : State) (value : UInt64) :
    UnboxEvaluation byteOrder ImpureType.usize
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.usize value)).2
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.usize value)).1
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.usize value)).1
      (.scalar (.usize value)) :=
  @UnboxEvaluation.usize byteOrder
    (HeapObject.initialBoxedScalar byteOrder (.usize value))
    state.next
    (state.allocate <|
      HeapObject.initialBoxedScalar byteOrder (.usize value)).1
    value
    (by simp)
    rfl
    rfl

private theorem unbox_allocated_float
    (byteOrder : ByteOrder) (state : State) (bits : UInt64) :
    UnboxEvaluation byteOrder ImpureType.float
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.floatBits bits)).2
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.floatBits bits)).1
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.floatBits bits)).1
      (.scalar (.floatBits bits)) := by
  cases byteOrder with
  | little =>
      exact @UnboxEvaluation.float .little
        (HeapObject.initialBoxedScalar .little (.floatBits bits))
        bits
        (boxedScalarBytes .little (.floatBits bits))
        state.next
        (state.allocate <|
          HeapObject.initialBoxedScalar .little (.floatBits bits)).1
        (by simp)
        rfl
        rfl
        rfl
  | big =>
      exact @UnboxEvaluation.float .big
        (HeapObject.initialBoxedScalar .big (.floatBits bits))
        bits
        (boxedScalarBytes .big (.floatBits bits))
        state.next
        (state.allocate <|
          HeapObject.initialBoxedScalar .big (.floatBits bits)).1
        (by simp)
        rfl
        rfl
        rfl

private theorem unbox_allocated_float32
    (byteOrder : ByteOrder) (state : State) (bits : UInt32) :
    UnboxEvaluation byteOrder ImpureType.float32
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.float32Bits bits)).2
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.float32Bits bits)).1
      (state.allocate <|
        HeapObject.initialBoxedScalar byteOrder (.float32Bits bits)).1
      (.scalar (.float32Bits bits)) := by
  cases byteOrder with
  | little =>
      exact @UnboxEvaluation.float32 .little
        (HeapObject.initialBoxedScalar .little (.float32Bits bits))
        bits
        (boxedScalarBytes .little (.float32Bits bits))
        state.next
        (state.allocate <|
          HeapObject.initialBoxedScalar .little (.float32Bits bits)).1
        (by simp)
        rfl
        rfl
        rfl
  | big =>
      exact @UnboxEvaluation.float32 .big
        (HeapObject.initialBoxedScalar .big (.float32Bits bits))
        bits
        (boxedScalarBytes .big (.float32Bits bits))
        state.next
        (state.allocate <|
          HeapObject.initialBoxedScalar .big (.float32Bits bits)).1
        (by simp)
        rfl
        rfl
        rfl

/-- Unboxing a value produced by boxing recovers the original scalar bits. -/
theorem BoxEvaluation.unbox
    (hbox :
      BoxEvaluation byteOrder type (.scalar scalar) state state' boxed) :
    UnboxEvaluation byteOrder type boxed state' state' (.scalar scalar) := by
  cases scalar with
  | uint8 value =>
      cases hbox
      simpa using (UnboxEvaluation.uint8 (byteOrder := byteOrder)
        (state := state) (payload := value.toNat))
  | uint16 value =>
      cases hbox
      simpa using (UnboxEvaluation.uint16 (byteOrder := byteOrder)
        (state := state) (payload := value.toNat))
  | uint32 value =>
      cases hbox
      simpa using (UnboxEvaluation.uint32 (byteOrder := byteOrder)
        (state := state) (payload := value.toNat))
  | uint64 value =>
      cases hbox
      exact unbox_allocated_uint64 byteOrder state value
  | usize value =>
      cases hbox
      exact unbox_allocated_usize byteOrder state value
  | floatBits bits =>
      cases hbox
      exact unbox_allocated_float byteOrder state bits
  | float32Bits bits =>
      cases hbox
      exact unbox_allocated_float32 byteOrder state bits

/-- The primitive boxing fields agree with the concrete relations. -/
structure BoxingRefinement (primitives : Primitives) : Prop where
  box :
    ∀ type input state state' result,
      primitives.box type input state state' result →
        BoxEvaluation primitives.byteOrder type input state state' result
  unbox :
    ∀ type input state state' result,
      primitives.unbox type input state state' result →
        UnboxEvaluation primitives.byteOrder type input state state' result

/-- Replace only boxing and unboxing by the concrete runtime relations. -/
def Primitives.withConcreteBoxing (primitives : Primitives) : Primitives :=
  { primitives with
    box := BoxEvaluation primitives.byteOrder
    unbox := UnboxEvaluation primitives.byteOrder }

/-- `primitives.withConcreteBoxing` satisfies `BoxingRefinement`. -/
theorem withConcreteBoxing_refines (primitives : Primitives) :
    BoxingRefinement primitives.withConcreteBoxing where
  box := by
    intro type input state state' result hbox
    exact hbox
  unbox := by
    intro type input state state' result hunbox
    exact hunbox

end CertiLean.Runtime
