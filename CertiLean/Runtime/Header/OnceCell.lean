/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Lowering.Scalar

/-!
# Pinned Lean once-cell Clight representation

Lean 4.37.0 declares `lean_once_cell_t` as a two-field structure containing
atomic C `int` objects named `state` and `lock`, and initializes both fields
to zero with `LEAN_ONCE_CELL_INITIALIZER`. Generated code treats the cell as
an opaque object and passes its address to runtime operations, so the Clight
boundary needs its ABI layout and static data while the atomic operations
remain part of the explicit runtime interface.
-/

@[expose] public section

namespace CertiLean.EmitC.OnceCellClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ToClight (Result)

/-- The C name of the once-cell typedef, `lean_once_cell_t`. -/
def typeName : String :=
  "lean_once_cell_t"

/-- The C name of the first field of `lean_once_cell_t`, `state`. -/
def stateName : String :=
  "state"

/-- The C name of the second field of `lean_once_cell_t`, `lock`. -/
def lockName : String :=
  "lock"

/-- The C name of the once-cell initializer macro, `LEAN_ONCE_CELL_INITIALIZER`. -/
def initializerName : String :=
  "LEAN_ONCE_CELL_INITIALIZER"

/-- Clight atoms needed by the pinned once-cell composite. -/
structure Identifiers where
  composite : Clight.Ident
  state : Clight.Ident
  lock : Clight.Ident

set_option backward.match.sparseCases false in
/-- Resolve the once-cell composite and field atoms through the frontend map. -/
def identifiers
    (context : ToClight.Context) :
    Result Identifiers := do
  let some composite := context.identifier typeName
    | throw (.missingIdentifier typeName)
  let some state := context.identifier stateName
    | throw (.missingIdentifier stateName)
  let some lock := context.identifier lockName
    | throw (.missingIdentifier lockName)
  pure { composite, state, lock }

export CertiLean.EmitC.ScalarClight (signedIntType)

/-- The Clight type selected for the `lean_once_cell_t` typedef. -/
def type (ids : Identifiers) : Clight.CType :=
  .struct ids.composite Clight.noAttr

/-- LP64 structure layout exposed by pinned `lean/lean.h`. -/
def composite (ids : Identifiers) : Clight.CompositeDefinition where
  name := ids.composite
  kind := .struct
  members := [
    .plain ids.state signedIntType,
    .plain ids.lock signedIntType
  ]
  attr := Clight.noAttr

/-- Static data corresponding to `{ .state = 0, .lock = 0 }`. -/
def initializerData : List Clight.InitData :=
  [.int32 0, .int32 0]

section ByteComparisons

attribute [local instance high] Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

set_option backward.match.sparseCases false in
/--
Recognize the exact macro-valued once-cell initializer emitted for closed
terms and return its Clight initializer data.
-/
def lowerGlobalInitializer
    (definition : Surface.GlobalDefinition) :
    Option (List Clight.InitData) :=
  match definition.type, definition.initializer with
  | .named declaredType,
      some (.expression
        (.global initializer (.named expressionType))) =>
      if declaredType == typeName &&
          initializer == initializerName &&
          expressionType == typeName then
        some initializerData
      else
        none
  | _, _ =>
      none

end ByteComparisons

/--
Every accepted once-cell initializer lowers to the exact pinned two-word
zero representation.
-/
theorem initializerData_eq_of_lowerGlobalInitializer_eq_some
    (definition : Surface.GlobalDefinition)
    (initializers : List Clight.InitData)
    (lowered :
      lowerGlobalInitializer definition = some initializers) :
    initializers = initializerData := by
  unfold lowerGlobalInitializer at lowered
  split at lowered <;> simp_all

end CertiLean.EmitC.OnceCellClight

/-!
## The kinds of the scalar once reads

The once reads of `lean.h` (lines 3828-3889) for the slots of the unsigned integer and floating
types, `lean_uint8_once` to `lean_usize_once`, `lean_float32_once` and `lean_float_once`, whose
cells are those of `lean_obj_once` (`typeName`):
their names, the names of their cold paths and the Surface C types of their slots. The lowering
defines a read of each kind a unit uses (`ToClight.onceDefinitions`) and declares the cold paths
among the external functions (`RuntimeHeaderClight.scalarOnceColdSpec`).
-/

namespace CertiLean.EmitC.OnceHeaderClight

/-- The scalar once reads of `lean.h` that `EmitC.Direct.closedTermReadName` selects for the
unsigned integer and floating types: `lean_uint8_once`, `lean_uint16_once`, `lean_uint32_once`,
`lean_uint64_once`, `lean_usize_once`, `lean_float32_once` and `lean_float_once`. -/
inductive ScalarOnceKind where
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | float32
  | float

namespace ScalarOnceKind

/-- The name of the once read in `lean.h`. -/
def onceName : ScalarOnceKind → String
  | uint8 => "lean_uint8_once"
  | uint16 => "lean_uint16_once"
  | uint32 => "lean_uint32_once"
  | uint64 => "lean_uint64_once"
  | usize => "lean_usize_once"
  | float32 => "lean_float32_once"
  | float => "lean_float_once"

/-- The name of the cold path of the once read in `lean.h`. -/
def onceColdName : ScalarOnceKind → String
  | uint8 => "lean_uint8_once_cold"
  | uint16 => "lean_uint16_once_cold"
  | uint32 => "lean_uint32_once_cold"
  | uint64 => "lean_uint64_once_cold"
  | usize => "lean_usize_once_cold"
  | float32 => "lean_float32_once_cold"
  | float => "lean_float_once_cold"

/-- The Surface C type of the slot: `uint8_t` to `uint64_t`, `size_t`, `float` and `double`. -/
def surfaceType : ScalarOnceKind → Surface.CType
  | uint8 => .uint8
  | uint16 => .uint16
  | uint32 => .uint32
  | uint64 => .uint64
  | usize => .size
  | float32 => .float32
  | float => .float64

/-- Whether `type` is the Surface C type `kind.surfaceType` of the slot of `kind`. -/
def isSurfaceType : ScalarOnceKind → Surface.CType → Bool
  | uint8, .uint8
  | uint16, .uint16
  | uint32, .uint32
  | uint64, .uint64
  | usize, .size
  | float32, .float32
  | float, .float64 => true
  | _, _ => false

/-- The seven scalar once reads. -/
def all : List ScalarOnceKind :=
  [uint8, uint16, uint32, uint64, usize, float32, float]

end ScalarOnceKind

end CertiLean.EmitC.OnceHeaderClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.OnceCellClight.initializerData
