/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.ScalarGet
import CertiLean.Simulation.Concrete.Data.Unbox

/-!
# Unboxing a boxed `UInt64` on the concrete model

A `UInt64` is not a tagged immediate: `lean_box_uint64` allocates a constructor object with tag
`0`, no object field and an 8-byte scalar area, and `lean_unbox_uint64` reads that area. This
module states the source half of `let y : UInt64 := unbox x`:

* `UnboxEvaluation.heap_of_uint64`: a concrete `UInt64` unbox reads a heap object with tag `0`
  whose payload is a constructor with no object and no `size_t` field and whose scalar bytes are
  the stored bytes of the result, and leaves the state unchanged.
* `UnboxEvaluation.scalarProjection_of_uint64`: the same unbox is the scalar projection of word
  index `0` and byte offset `0` at `UInt64` (`ScalarProjection`), the read that the scalar getter
  `lean_ctor_get_uint64(o, 0)` simulates.
* `EmbeddedConstructorScalarHeapRelation.unboxUInt64GetRead`: the target half of that read, the read
  of `lean_ctor_get_uint64` at offset `0` (`scalarGetRead` at word index `0` and byte offset `0`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.Clight1.InternalExecution

/-- **The source half of a `UInt64` unbox.** A concrete unbox at `UInt64` of `value` in `source`
reads a heap object of `source` with tag `0` and payload `.constructor [] [] bytes`, where `bytes`
are the stored bytes of the result `.scalar (.uint64 word)` in `byteOrder`; the state is unchanged.
It holds for every byte order, value and state. -/
theorem UnboxEvaluation.heap_of_uint64
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {value result : CertiLean.Runtime.Value}
    {source evaluated : CertiLean.Runtime.State}
    (unbox :
      CertiLean.Runtime.UnboxEvaluation byteOrder ImpureType.uint64 value
        source evaluated result) :
    ∃ address object bytes word,
      value = .heap address ∧ evaluated = source ∧ result = .scalar (.uint64 word) ∧
        source.heap address = some object ∧ object.header.tag = 0 ∧
        object.payload = .constructor [] [] bytes ∧
        (CertiLean.Runtime.Scalar.uint64 word).storedBytes? byteOrder = some bytes := by
  generalize type_eq : ImpureType.uint64 = type at unbox
  cases unbox <;> try (simp [ImpureType.uint32, ImpureType.uint8,
    ImpureType.uint16, ImpureType.uint64, ImpureType.usize,
    ImpureType.float, ImpureType.float32] at type_eq)
  case uint64 =>
    exact ⟨_, _, _, _, rfl, rfl, rfl, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- **A `UInt64` unbox is a scalar projection.** A concrete unbox at `UInt64` of `value` in `source`
to `result` leaves the state unchanged and is the scalar projection of word index `0` and byte
offset `0` at `UInt64` from `value` to `result` in `byteOrder`. It holds for every byte order, value
and state. -/
theorem UnboxEvaluation.scalarProjection_of_uint64
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {value result : CertiLean.Runtime.Value}
    {source evaluated : CertiLean.Runtime.State}
    (unbox :
      CertiLean.Runtime.UnboxEvaluation byteOrder ImpureType.uint64 value
        source evaluated result) :
    evaluated = source ∧
      CertiLean.Runtime.ScalarProjection byteOrder 0 0 ImpureType.uint64 value source source
        result := by
  obtain ⟨_, _, _, _, rfl, rfl, rfl, lookup, _, payload, stored⟩ :=
    UnboxEvaluation.heap_of_uint64 unbox
  exact ⟨rfl, .constructor lookup payload rfl rfl stored (by simp) (by simp)⟩

/-- **The getter read of a `UInt64` unbox.** When the scalar areas of the constructor objects of
`source` are related to `memory` (`EmbeddedConstructorScalarHeapRelation`) and a little-endian
concrete unbox at `UInt64` of `.heap address` in `source` gives `.scalar scalar`, related to
`target`, the read of `lean_ctor_get_uint64` at the data pointer of the object's block and the
offset `0` yields `target`. It is `scalarGetRead` at word index `0` and byte offset `0`
(`UnboxEvaluation.scalarProjection_of_uint64`), for every program, runtime and local environment. -/
def EmbeddedConstructorScalarHeapRelation.unboxUInt64GetRead
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {blocks : SourceAddress → Block}
    {source evaluated : CertiLean.Runtime.State} {memory : Memory.State}
    {address : SourceAddress} {scalar : SourceScalar} {target : Value}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (scalarHeap : EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (unbox :
      CertiLean.Runtime.UnboxEvaluation .little ImpureType.uint64 (.heap address) source
        evaluated (.scalar scalar))
    (relation : ValueRelation blocks (.scalar scalar) target)
    (offsetRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.offsetParameter ProjectionHeaderClight.uint32Type
        (.int (UInt32.ofNat 0))) :
    Clight1Execution.Getter.ScalarReadExecution (clightModel program runtime) ids
      (ScalarSetHeaderClight.clightValueType .uint64) locals memory
      (.pointer (embedding address) (Offset.ofInt 8)) (.int (UInt32.ofNat 0)) target :=
  scalarHeap.scalarGetRead (UnboxEvaluation.scalarProjection_of_uint64 unbox).2 rfl relation
    (Nat.zero_mod _) (by decide) offsetRead

end CertiLean.CompCert.V318.Concrete.Runtime
