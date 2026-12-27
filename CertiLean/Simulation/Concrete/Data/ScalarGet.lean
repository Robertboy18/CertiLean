/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Getter
public import CertiLean.Simulation.Concrete.Data.ScalarLoad
public import CertiLean.Simulation.Concrete.Data.Setter

/-!
# The reads of the scalar getters on CompCert 3.18

* `scalarGetRead`: at the data pointer `(block, 8)` and an `offset` below `2 ^ 32`,
  the read `*((T *) ((unsigned char *) $t + offset))` of `lean_ctor_get_<T>` executes
  for every result type `T` with the value of the dereference at byte `8 + offset`.
* `usizeGetRead`: at the data pointer `(block, 8)` and an index `i` below `2 ^ 32`,
  the read `*((size_t *) ($t + i))` of `lean_ctor_get_usize` executes with the value
  of the dereference at byte `8 + 8 * i`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.Clight1.InternalExecution
open CertiLean.EmitC.GeneratedMain

/--
The read of `lean_ctor_get_<T>` at every result type `type`: when `$t` holds the data
pointer `(block, 8)` and the block of `offset` holds an `offset` below `2 ^ 32`, the byte
pointer, the sum and the typed pointer are `(block, 8 + offset)`, and the read yields the
value of the dereference at `type` there.
-/
def scalarGetRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {block : Block}
    {offset : Nat}
    {loadedValue : Value}
    (type : Clight.CType)
    (fit : offset < UInt32.size)
    (offsetRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.offsetParameter ProjectionHeaderClight.uint32Type
        (.int (UInt32.ofNat offset)))
    (load :
      Memory.dereference type memory block (ScalarSetRuntimeLayer.scalarOffset offset)
        .full loadedValue) :
    Clight1Execution.Getter.ScalarReadExecution (clightModel program runtime) ids type
      locals memory (.pointer block (Offset.ofInt 8)) (.int (UInt32.ofNat offset))
      loadedValue where
  bytePointerValue := .pointer block (Offset.ofInt 8)
  fieldPointerValue := .pointer block (ScalarSetRuntimeLayer.scalarOffset offset)
  resultBlock := block
  resultOffset := ScalarSetRuntimeLayer.scalarOffset offset
  offsetParameter := offsetRead
  bytePointerCast := rfl
  byteAddition := by
    have arithmetic :
        FixedWord.add (Offset.ofInt 8)
            (Scalar.scaledOffset 1
              (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat offset))) =
          ScalarSetRuntimeLayer.scalarOffset offset := by
      have computed := dataOffset_add_scaledOffset 1 offset fit (by decide)
      rw [Nat.one_mul] at computed
      exact computed
    have step :
        (clightModel program runtime).binary .add (.pointer block (Offset.ofInt 8))
            ProjectionHeaderClight.bytePointerType (.int (UInt32.ofNat offset))
            ProjectionHeaderClight.uint32Type memory =
          some (.pointer block
            (FixedWord.add (Offset.ofInt 8)
              (Scalar.scaledOffset 1
                (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat offset))))) :=
      rfl
    rw [step, arithmetic]
  typedPointerCast := rfl
  load := load

/--
The read of `lean_ctor_get_usize`: when `$t` holds the data pointer `(block, 8)` and the
block of `i` holds an index below `2 ^ 32`, the sum and the typed pointer are
`(block, 8 + 8 * i)`, and the read yields the value of the dereference at `size_t` there.
-/
def usizeGetRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {block : Block}
    {index : Nat}
    {loadedValue : Value}
    (fit : index < UInt32.size)
    (indexRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.indexParameter ProjectionHeaderClight.uint32Type
        (.int (UInt32.ofNat index)))
    (load :
      Memory.dereference ProjectionHeaderClight.uint64Type memory block
        (Layout.constructorObjectFieldOffset index) .full loadedValue) :
    Clight1Execution.Getter.USizeReadExecution (clightModel program runtime) ids
      locals memory (.pointer block (Offset.ofInt 8)) (.int (UInt32.ofNat index))
      loadedValue where
  wordPointerValue := .pointer block (Layout.constructorObjectFieldOffset index)
  resultBlock := block
  resultOffset := Layout.constructorObjectFieldOffset index
  indexParameter := indexRead
  pointerAddition := by
    have arithmetic :
        FixedWord.add (Offset.ofInt 8)
            (Scalar.scaledOffset 8
              (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat index))) =
          Layout.constructorObjectFieldOffset index :=
      dataOffset_add_scaledOffset 8 index fit (by decide)
    have step :
        (clightModel program runtime).binary .add (.pointer block (Offset.ofInt 8))
            (ProjectionHeaderClight.objectPointerPointerType ids.projection)
            (.int (UInt32.ofNat index)) ProjectionHeaderClight.uint32Type memory =
          some (.pointer block
            (FixedWord.add (Offset.ofInt 8)
              (Scalar.scaledOffset 8
                (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat index))))) :=
      rfl
    rw [step, arithmetic]
  typedPointerCast := rfl
  load := load

end CertiLean.CompCert.V318.Concrete.Runtime
