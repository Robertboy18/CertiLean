/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.Boxing.Relation
import LeanCodegen.Runtime.Ownership

/-!
# Heap updates under the explicit-boxing relation

Frame lemmas showing that the explicit-boxing value and heap relations survive the heap
changes made by reference counting and release. Related objects have the same
reference-count header, and so make the same exclusivity and non-final decrement
decisions. Three kinds of update are covered: changing one object's reference count,
erasing an object that a value does not own, and replacing an unowned object. Each
preserves unboxing witnesses (`UnboxEvaluation`), scalar representations, and every
layer of the explicit relation: values, optional values, object-value lists, task
states, payloads and heap objects.

At the heap level, `ExplicitHeapCorrespondence.replaceReferences`,
`ExplicitHeapCorrespondence.eraseMapped` and `ExplicitHeapCorrespondence.replaceMapped`
preserve the complete correspondence when the target has no incoming owned edge to the
changed object. Ownership-count lemmas derive that condition from
`State.OwnershipBalanced` for a count-one object held once among the external roots.
`ExplicitHeapCorrespondence.clearMappedConstructorField_withRoots` clears corresponding
fields of a mapped count-one constructor pair, for arbitrary external roots.
-/

namespace LeanCodegen.Runtime

open Lean

open Lean.Compiler.LCNF

/-- Related runtime objects have the same reference-count header. -/
theorem ExplicitHeapObjectRelation.references_eq
    (hobject :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject) :
    targetObject.header.references =
      sourceObject.header.references := by
  exact congrArg Header.references hobject.header_eq

/-- Related runtime objects make the same exclusivity decision. -/
theorem ExplicitHeapObjectRelation.isExclusive_eq
    (hobject :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject) :
    targetObject.header.references.isExclusive =
      sourceObject.header.references.isExclusive := by
  rw [hobject.references_eq]

/-- Related runtime objects make the same non-final decrement decision. -/
theorem ExplicitHeapObjectRelation.decrementNonfinal_eq
    (hobject :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject) :
    targetObject.header.references.decrementNonfinal =
      sourceObject.header.references.decrementNonfinal := by
  rw [hobject.references_eq]

/--
Changing only one object's reference count preserves every concrete unboxing
witness.
-/
theorem UnboxEvaluation.replaceReferences
    (hunbox :
      UnboxEvaluation byteOrder type input state state result)
    (hlookup :
      state.heap changedAddress = some changedObject)
    (references : RefCount) :
    UnboxEvaluation byteOrder type input
      (state.replaceObject changedAddress <|
        changedObject.withReferences references)
      (state.replaceObject changedAddress <|
        changedObject.withReferences references)
      result := by
  cases hunbox with
  | uint8 =>
      exact .uint8
  | uint16 =>
      exact .uint16
  | uint32 =>
      exact .uint32
  | @uint64 object value bytes address _ hobject htag hpayload hbytes =>
      by_cases haddress : address = changedAddress
      · subst address
        have hsame : object = changedObject :=
          Option.some.inj <| hobject.symm.trans hlookup
        subst object
        exact @UnboxEvaluation.uint64 byteOrder
          (changedObject.withReferences references)
          value bytes changedAddress
          (state.replaceObject changedAddress <|
            changedObject.withReferences references)
          (by simp [State.replaceObject])
          (by simpa [HeapObject.withReferences] using htag)
          (by simpa [HeapObject.withReferences] using hpayload)
          hbytes
      · exact .uint64
          (by
            simpa [State.replaceObject, Heap.insert, haddress] using
              hobject)
          htag hpayload hbytes
  | @usize object address _ value hobject htag hpayload =>
      by_cases haddress : address = changedAddress
      · subst address
        have hsame : object = changedObject :=
          Option.some.inj <| hobject.symm.trans hlookup
        subst object
        exact @UnboxEvaluation.usize byteOrder
          (changedObject.withReferences references)
          changedAddress
          (state.replaceObject changedAddress <|
            changedObject.withReferences references)
          value
          (by simp [State.replaceObject])
          (by simpa [HeapObject.withReferences] using htag)
          (by simpa [HeapObject.withReferences] using hpayload)
      · exact .usize
          (by
            simpa [State.replaceObject, Heap.insert, haddress] using
              hobject)
          htag hpayload
  | @float object bits bytes address _ hobject htag hpayload hbytes =>
      by_cases haddress : address = changedAddress
      · subst address
        have hsame : object = changedObject :=
          Option.some.inj <| hobject.symm.trans hlookup
        subst object
        exact @UnboxEvaluation.float byteOrder
          (changedObject.withReferences references)
          bits bytes changedAddress
          (state.replaceObject changedAddress <|
            changedObject.withReferences references)
          (by simp [State.replaceObject])
          (by simpa [HeapObject.withReferences] using htag)
          (by simpa [HeapObject.withReferences] using hpayload)
          hbytes
      · exact .float
          (by
            simpa [State.replaceObject, Heap.insert, haddress] using
              hobject)
          htag hpayload hbytes
  | @float32 object bits bytes address _ hobject htag hpayload hbytes =>
      by_cases haddress : address = changedAddress
      · subst address
        have hsame : object = changedObject :=
          Option.some.inj <| hobject.symm.trans hlookup
        subst object
        exact @UnboxEvaluation.float32 byteOrder
          (changedObject.withReferences references)
          bits bytes changedAddress
          (state.replaceObject changedAddress <|
            changedObject.withReferences references)
          (by simp [State.replaceObject])
          (by simpa [HeapObject.withReferences] using htag)
          (by simpa [HeapObject.withReferences] using hpayload)
          hbytes
      · exact .float32
          (by
            simpa [State.replaceObject, Heap.insert, haddress] using
              hobject)
          htag hpayload hbytes

/-- Unboxing survives erasure of an object not used by its input value. -/
theorem UnboxEvaluation.eraseObject
    (hunbox :
      UnboxEvaluation byteOrder type input state state result)
    (erasedAddress : Address)
    (hcount :
      input.ownedAddressCount erasedAddress = 0) :
    UnboxEvaluation byteOrder type input
      (state.eraseObject erasedAddress)
      (state.eraseObject erasedAddress) result := by
  cases hunbox with
  | uint8 =>
      exact .uint8
  | uint16 =>
      exact .uint16
  | uint32 =>
      exact .uint32
  | @uint64 object value bytes address _ hlookup htag hpayload hbytes =>
      have hne : address ≠ erasedAddress := by
        intro heq
        subst address
        simp [Value.ownedAddressCount] at hcount
      exact .uint64
        (by
          simpa [State.eraseObject, Heap.erase, hne] using hlookup)
        htag hpayload hbytes
  | @usize object address _ value hlookup htag hpayload =>
      have hne : address ≠ erasedAddress := by
        intro heq
        subst address
        simp [Value.ownedAddressCount] at hcount
      exact .usize
        (by
          simpa [State.eraseObject, Heap.erase, hne] using hlookup)
        htag hpayload
  | @float object bits bytes address _ hlookup htag hpayload hbytes =>
      have hne : address ≠ erasedAddress := by
        intro heq
        subst address
        simp [Value.ownedAddressCount] at hcount
      exact .float
        (by
          simpa [State.eraseObject, Heap.erase, hne] using hlookup)
        htag hpayload hbytes
  | @float32 object bits bytes address _ hlookup htag hpayload hbytes =>
      have hne : address ≠ erasedAddress := by
        intro heq
        subst address
        simp [Value.ownedAddressCount] at hcount
      exact .float32
        (by
          simpa [State.eraseObject, Heap.erase, hne] using hlookup)
        htag hpayload hbytes

/-- Unboxing survives replacement of an object not owned by its input value. -/
theorem UnboxEvaluation.replaceObject
    (hunbox :
      UnboxEvaluation byteOrder type input state state result)
    (changedAddress : Address) (replacement : HeapObject)
    (hcount :
      input.ownedAddressCount changedAddress = 0) :
    UnboxEvaluation byteOrder type input
      (state.replaceObject changedAddress replacement)
      (state.replaceObject changedAddress replacement) result := by
  cases hunbox with
  | uint8 =>
      exact .uint8
  | uint16 =>
      exact .uint16
  | uint32 =>
      exact .uint32
  | @uint64 object value bytes address _ hlookup htag hpayload hbytes =>
      have hne : address ≠ changedAddress := by
        intro heq
        subst address
        simp [Value.ownedAddressCount] at hcount
      exact .uint64
        (by
          simpa [State.replaceObject, Heap.insert, hne] using hlookup)
        htag hpayload hbytes
  | @usize object address _ value hlookup htag hpayload =>
      have hne : address ≠ changedAddress := by
        intro heq
        subst address
        simp [Value.ownedAddressCount] at hcount
      exact .usize
        (by
          simpa [State.replaceObject, Heap.insert, hne] using hlookup)
        htag hpayload
  | @float object bits bytes address _ hlookup htag hpayload hbytes =>
      have hne : address ≠ changedAddress := by
        intro heq
        subst address
        simp [Value.ownedAddressCount] at hcount
      exact .float
        (by
          simpa [State.replaceObject, Heap.insert, hne] using hlookup)
        htag hpayload hbytes
  | @float32 object bits bytes address _ hlookup htag hpayload hbytes =>
      have hne : address ≠ changedAddress := by
        intro heq
        subst address
        simp [Value.ownedAddressCount] at hcount
      exact .float32
        (by
          simpa [State.replaceObject, Heap.insert, hne] using hlookup)
        htag hpayload hbytes

/-- Reference-count-only updates preserve scalar representations. -/
theorem ScalarRepresentation.replaceReferences
    (hrepresentation :
      ScalarRepresentation byteOrder type scalar state value)
    (hlookup :
      state.heap changedAddress = some changedObject)
    (references : RefCount) :
    ScalarRepresentation byteOrder type scalar
      (state.replaceObject changedAddress <|
        changedObject.withReferences references)
      value := by
  cases hrepresentation with
  | direct htype =>
      exact .direct htype
  | boxed htype hunbox =>
      exact .boxed htype
        (hunbox.replaceReferences hlookup references)

/-- Scalar representations survive erasure of an unreferenced object. -/
theorem ScalarRepresentation.eraseObject
    (hrepresentation :
      ScalarRepresentation byteOrder type scalar state value)
    (erasedAddress : Address)
    (hcount :
      value.ownedAddressCount erasedAddress = 0) :
    ScalarRepresentation byteOrder type scalar
      (state.eraseObject erasedAddress) value := by
  cases hrepresentation with
  | direct htype =>
      exact .direct htype
  | boxed htype hunbox =>
      exact .boxed htype
        (hunbox.eraseObject erasedAddress hcount)

/-- Scalar representations survive replacement of an unowned object. -/
theorem ScalarRepresentation.replaceObject
    (hrepresentation :
      ScalarRepresentation byteOrder type scalar state value)
    (changedAddress : Address) (replacement : HeapObject)
    (hcount :
      value.ownedAddressCount changedAddress = 0) :
    ScalarRepresentation byteOrder type scalar
      (state.replaceObject changedAddress replacement) value := by
  cases hrepresentation with
  | direct htype =>
      exact .direct htype
  | boxed htype hunbox =>
      exact .boxed htype
        (hunbox.replaceObject changedAddress replacement hcount)

/-- Reference-count-only target updates preserve related values. -/
theorem ExplicitValueRelation.replaceTargetReferences
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue)
    (hlookup :
      target.heap changedAddress = some changedObject)
    (references : RefCount) :
    ExplicitValueRelation byteOrder
      (target.replaceObject changedAddress <|
        changedObject.withReferences references)
      embedding targetType sourceValue targetValue := by
  cases hrelation with
  | tagged =>
      exact .tagged _
  | heap =>
      exact .heap _
  | scalar hrepresentation =>
      exact .scalar
        (hrepresentation.replaceReferences hlookup references)

/-- Related values survive erasure of an unreferenced target object. -/
theorem ExplicitValueRelation.eraseTargetObject
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue)
    (erasedAddress : Address)
    (hcount :
      targetValue.ownedAddressCount erasedAddress = 0) :
    ExplicitValueRelation byteOrder
      (target.eraseObject erasedAddress)
      embedding targetType sourceValue targetValue := by
  cases hrelation with
  | tagged =>
      exact .tagged _
  | heap =>
      exact .heap _
  | scalar hrepresentation =>
      exact .scalar
        (hrepresentation.eraseObject erasedAddress hcount)

/-- Related values survive replacement of an unowned target object. -/
theorem ExplicitValueRelation.replaceTargetObject
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue)
    (changedAddress : Address) (replacement : HeapObject)
    (hcount :
      targetValue.ownedAddressCount changedAddress = 0) :
    ExplicitValueRelation byteOrder
      (target.replaceObject changedAddress replacement)
      embedding targetType sourceValue targetValue := by
  cases hrelation with
  | tagged =>
      exact .tagged _
  | heap =>
      exact .heap _
  | scalar hrepresentation =>
      exact .scalar
        (hrepresentation.replaceObject
          changedAddress replacement hcount)

/-- Reference-count-only target updates preserve optional related values. -/
theorem ExplicitOptionalValueRelation.replaceTargetReferences
    {changedAddress : Address} {changedObject : HeapObject}
    (hrelation :
      ExplicitOptionalValueRelation byteOrder target embedding
        sourceValue targetValue)
    (hlookup :
      target.heap changedAddress = Option.some changedObject)
    (references : RefCount) :
    ExplicitOptionalValueRelation byteOrder
      (target.replaceObject changedAddress <|
        changedObject.withReferences references)
      embedding sourceValue targetValue := by
  cases hrelation with
  | none =>
      exact .none
  | some hvalue =>
      exact .some
        (hvalue.replaceTargetReferences hlookup references)

/-- Optional related values survive erasure of an unreferenced object. -/
theorem ExplicitOptionalValueRelation.eraseTargetObject
    (hrelation :
      ExplicitOptionalValueRelation byteOrder target embedding
        sourceValue targetValue)
    (erasedAddress : Address)
    (hcount :
      ownedAddressCount erasedAddress targetValue.toList = 0) :
    ExplicitOptionalValueRelation byteOrder
      (target.eraseObject erasedAddress)
      embedding sourceValue targetValue := by
  cases hrelation with
  | none =>
      exact .none
  | some hvalue =>
      exact .some <|
        hvalue.eraseTargetObject erasedAddress <| by
          simpa [ownedAddressCount] using hcount

/-- Optional related values survive replacement of an unowned object. -/
theorem ExplicitOptionalValueRelation.replaceTargetObject
    (hrelation :
      ExplicitOptionalValueRelation byteOrder target embedding
        sourceValue targetValue)
    (changedAddress : Address) (replacement : HeapObject)
    (hcount :
      ownedAddressCount changedAddress targetValue.toList = 0) :
    ExplicitOptionalValueRelation byteOrder
      (target.replaceObject changedAddress replacement)
      embedding sourceValue targetValue := by
  cases hrelation with
  | none =>
      exact .none
  | some hvalue =>
      exact .some <|
        hvalue.replaceTargetObject changedAddress replacement <| by
          simpa [ownedAddressCount] using hcount

/-- Reference-count-only target updates preserve related value lists. -/
theorem ExplicitObjectValuesRelation.replaceTargetReferences
    {changedAddress : Address} {changedObject : HeapObject}
    (hrelation :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues)
    (hlookup :
      target.heap changedAddress = some changedObject)
    (references : RefCount) :
    ExplicitObjectValuesRelation byteOrder
      (target.replaceObject changedAddress <|
        changedObject.withReferences references)
      embedding sourceValues targetValues := by
  induction hrelation with
  | nil =>
      exact .nil
  | cons hhead _ ih =>
      exact .cons
        (hhead.replaceTargetReferences hlookup references)
        ih

/-- Related value lists survive erasure of an unreferenced object. -/
theorem ExplicitObjectValuesRelation.eraseTargetObject
    (hrelation :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues)
    (erasedAddress : Address)
    (hcount :
      ownedAddressCount erasedAddress targetValues = 0) :
    ExplicitObjectValuesRelation byteOrder
      (target.eraseObject erasedAddress)
      embedding sourceValues targetValues := by
  induction hrelation with
  | nil =>
      exact .nil
  | @cons sourceHead targetHead sourceTail targetTail hhead htail ih =>
      have hzero :
          targetHead.ownedAddressCount erasedAddress = 0 ∧
            ownedAddressCount erasedAddress targetTail = 0 := by
        exact Nat.add_eq_zero_iff.mp hcount
      exact .cons
        (hhead.eraseTargetObject erasedAddress hzero.1)
        (ih hzero.2)

/-- Related value lists survive replacement of an unowned target object. -/
theorem ExplicitObjectValuesRelation.replaceTargetObject
    (hrelation :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues)
    (changedAddress : Address) (replacement : HeapObject)
    (hcount :
      ownedAddressCount changedAddress targetValues = 0) :
    ExplicitObjectValuesRelation byteOrder
      (target.replaceObject changedAddress replacement)
      embedding sourceValues targetValues := by
  induction hrelation with
  | nil =>
      exact .nil
  | @cons sourceHead targetHead sourceTail targetTail hhead htail ih =>
      have hzero :
          targetHead.ownedAddressCount changedAddress = 0 ∧
            ownedAddressCount changedAddress targetTail = 0 :=
        Nat.add_eq_zero_iff.mp hcount
      exact .cons
        (hhead.replaceTargetObject
          changedAddress replacement hzero.1)
        (ih hzero.2)

/-- Clearing the same field index preserves a related object-field list. -/
theorem ExplicitObjectValuesRelation.set_erased
    (hrelation :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues)
    (index : Nat) :
    ExplicitObjectValuesRelation byteOrder target embedding
      (sourceValues.set index Value.erased)
      (targetValues.set index Value.erased) := by
  induction hrelation generalizing index with
  | nil =>
      exact .nil
  | cons hhead htail ih =>
      cases index with
      | zero =>
          exact .cons (.tagged 0) htail
      | succ index =>
          exact .cons hhead (ih index)

/-- Reference-count-only target updates preserve related task states. -/
theorem ExplicitTaskStateRelation.replaceTargetReferences
    {changedAddress : Address} {changedObject : HeapObject}
    (hrelation :
      ExplicitTaskStateRelation byteOrder target embedding
        sourceState targetState)
    (hlookup :
      target.heap changedAddress = some changedObject)
    (references : RefCount) :
    ExplicitTaskStateRelation byteOrder
      (target.replaceObject changedAddress <|
        changedObject.withReferences references)
      embedding sourceState targetState := by
  cases hrelation with
  | queued hclosure =>
      exact .queued
        (hclosure.replaceTargetReferences hlookup references)
  | waiting hclosure =>
      exact .waiting
        (hclosure.replaceTargetReferences hlookup references)
  | promised =>
      exact .promised
  | running =>
      exact .running
  | deactivated =>
      exact .deactivated
  | finished hvalue =>
      exact .finished
        (hvalue.replaceTargetReferences hlookup references)

/-- Reference-count-only target updates preserve exhaustive payload relations. -/
theorem ExplicitPayloadRelation.replaceTargetReferences
    {changedAddress : Address} {changedObject : HeapObject}
    (hrelation :
      ExplicitPayloadRelation byteOrder target embedding
        sourcePayload targetPayload)
    (hlookup :
      target.heap changedAddress = some changedObject)
    (references : RefCount) :
    ExplicitPayloadRelation byteOrder
      (target.replaceObject changedAddress <|
        changedObject.withReferences references)
      embedding sourcePayload targetPayload := by
  cases hrelation with
  | constructor hfields =>
      exact .constructor
        (hfields.replaceTargetReferences hlookup references)
  | promise =>
      exact .promise
  | closure hfixed =>
      exact .closure
        (hfixed.replaceTargetReferences hlookup references)
  | array helements =>
      exact .array
        (helements.replaceTargetReferences hlookup references)
  | structArray =>
      exact .structArray
  | scalarArray =>
      exact .scalarArray
  | string =>
      exact .string
  | mpz =>
      exact .mpz
  | thunk hvalue hclosure =>
      exact .thunk
        (hvalue.replaceTargetReferences hlookup references)
        (hclosure.replaceTargetReferences hlookup references)
  | task hstate =>
      exact .task
        (hstate.replaceTargetReferences hlookup references)
  | ref hvalue =>
      exact .ref
        (hvalue.replaceTargetReferences hlookup references)
  | external =>
      exact .external
  | reserved =>
      exact .reserved

/--
Exhaustive synchronous payload relations survive erasure when none of the
target payload's owned children references the erased object.
-/
theorem ExplicitPayloadRelation.eraseTargetObject
    (hrelation :
      ExplicitPayloadRelation byteOrder target embedding
        sourcePayload targetPayload)
    (erasedAddress : Address)
    (hchildren :
      targetPayload.synchronousChildren? = some targetChildren)
    (hcount :
      ownedAddressCount erasedAddress targetChildren = 0) :
    ExplicitPayloadRelation byteOrder
      (target.eraseObject erasedAddress)
      embedding sourcePayload targetPayload := by
  cases hrelation with
  | constructor hfields =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      exact .constructor
        (hfields.eraseTargetObject erasedAddress hcount)
  | promise =>
      simp [Payload.synchronousChildren?] at hchildren
  | closure hfixed =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      exact .closure
        (hfixed.eraseTargetObject erasedAddress hcount)
  | array helements =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      exact .array
        (helements.eraseTargetObject erasedAddress hcount)
  | structArray =>
      simp [Payload.synchronousChildren?] at hchildren
  | scalarArray =>
      exact .scalarArray
  | string =>
      exact .string
  | mpz =>
      exact .mpz
  | thunk hvalue hclosure =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      rw [ownedAddressCount_append] at hcount
      have hzero := Nat.add_eq_zero_iff.mp hcount
      exact .thunk
        (hvalue.eraseTargetObject erasedAddress hzero.1)
        (hclosure.eraseTargetObject erasedAddress hzero.2)
  | task =>
      simp [Payload.synchronousChildren?] at hchildren
  | ref hvalue =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      exact .ref <|
        hvalue.eraseTargetObject erasedAddress <| by
          simpa [ownedAddressCount] using hcount
  | external =>
      simp [Payload.synchronousChildren?] at hchildren
  | reserved =>
      simp [Payload.synchronousChildren?] at hchildren

/--
Synchronous payload relations survive replacement when none of the target
payload's owned children references the changed object.
-/
theorem ExplicitPayloadRelation.replaceTargetObject
    (hrelation :
      ExplicitPayloadRelation byteOrder target embedding
        sourcePayload targetPayload)
    (changedAddress : Address) (replacement : HeapObject)
    (hchildren :
      targetPayload.synchronousChildren? = some targetChildren)
    (hcount :
      ownedAddressCount changedAddress targetChildren = 0) :
    ExplicitPayloadRelation byteOrder
      (target.replaceObject changedAddress replacement)
      embedding sourcePayload targetPayload := by
  cases hrelation with
  | constructor hfields =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      exact .constructor <|
        hfields.replaceTargetObject
          changedAddress replacement hcount
  | promise =>
      simp [Payload.synchronousChildren?] at hchildren
  | closure hfixed =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      exact .closure <|
        hfixed.replaceTargetObject
          changedAddress replacement hcount
  | array helements =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      exact .array <|
        helements.replaceTargetObject
          changedAddress replacement hcount
  | structArray =>
      simp [Payload.synchronousChildren?] at hchildren
  | scalarArray =>
      exact .scalarArray
  | string =>
      exact .string
  | mpz =>
      exact .mpz
  | thunk hvalue hclosure =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      rw [ownedAddressCount_append] at hcount
      have hzero := Nat.add_eq_zero_iff.mp hcount
      exact .thunk
        (hvalue.replaceTargetObject
          changedAddress replacement hzero.1)
        (hclosure.replaceTargetObject
          changedAddress replacement hzero.2)
  | task hstate =>
      simp [Payload.synchronousChildren?] at hchildren
  | ref hvalue =>
      simp [Payload.synchronousChildren?] at hchildren
      subst targetChildren
      exact .ref <|
        hvalue.replaceTargetObject
          changedAddress replacement <| by
            simpa [ownedAddressCount] using hcount
  | external =>
      simp [Payload.synchronousChildren?] at hchildren
  | reserved =>
      simp [Payload.synchronousChildren?] at hchildren

/-- Reference-count-only target updates preserve mapped object relations. -/
theorem ExplicitHeapObjectRelation.replaceTargetReferences
    {changedAddress : Address} {changedObject : HeapObject}
    (hrelation :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (hlookup :
      target.heap changedAddress = some changedObject)
    (references : RefCount) :
    ExplicitHeapObjectRelation byteOrder
      (target.replaceObject changedAddress <|
        changedObject.withReferences references)
      embedding sourceObject targetObject where
  header_eq := hrelation.header_eq
  payload :=
    hrelation.payload.replaceTargetReferences hlookup references

/-- Synchronous mapped objects survive erasure of an unreferenced object. -/
theorem ExplicitHeapObjectRelation.eraseTargetObject
    (hrelation :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (erasedAddress : Address)
    (hchildren :
      targetObject.payload.synchronousChildren? =
        some targetChildren)
    (hcount :
      ownedAddressCount erasedAddress targetChildren = 0) :
    ExplicitHeapObjectRelation byteOrder
      (target.eraseObject erasedAddress)
      embedding sourceObject targetObject where
  header_eq := hrelation.header_eq
  payload :=
    hrelation.payload.eraseTargetObject
      erasedAddress hchildren hcount

/-- Synchronous mapped objects survive replacement of an unowned object. -/
theorem ExplicitHeapObjectRelation.replaceTargetObject
    (hrelation :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (changedAddress : Address) (replacement : HeapObject)
    (hchildren :
      targetObject.payload.synchronousChildren? =
        some targetChildren)
    (hcount :
      ownedAddressCount changedAddress targetChildren = 0) :
    ExplicitHeapObjectRelation byteOrder
      (target.replaceObject changedAddress replacement)
      embedding sourceObject targetObject where
  header_eq := hrelation.header_eq
  payload :=
    hrelation.payload.replaceTargetObject
      changedAddress replacement hchildren hcount

/--
Updating related objects to the same reference count preserves their complete
object relation.
-/
theorem ExplicitHeapObjectRelation.withReferences
    {changedAddress : Address} {changedObject : HeapObject}
    (hrelation :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (hlookup :
      target.heap changedAddress = some changedObject)
    (references : RefCount) :
    ExplicitHeapObjectRelation byteOrder
      (target.replaceObject changedAddress <|
        changedObject.withReferences references)
      embedding
      (sourceObject.withReferences references)
      (targetObject.withReferences references) where
  header_eq := by
    have htag :=
      congrArg Header.tag hrelation.header_eq
    have hother :=
      congrArg Header.other hrelation.header_eq
    cases sourceObject with
    | mk sourceHeader sourcePayload =>
      cases targetObject with
      | mk targetHeader targetPayload =>
        cases sourceHeader with
        | mk sourceReferences sourceTag sourceOther =>
          cases targetHeader with
          | mk targetReferences targetTag targetOther =>
            simp_all [HeapObject.withReferences]
  payload := by
    simpa [HeapObject.withReferences] using
      hrelation.payload.replaceTargetReferences hlookup references

/--
Replacing the reference count of one mapped source/target object pair
preserves the complete heap correspondence.
-/
theorem ExplicitHeapCorrespondence.replaceReferences
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsource :
      source.heap changedAddress = some sourceObject)
    (htarget :
      target.heap (embedding.toTarget changedAddress) =
        some targetObject)
    (hobjects :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (references : RefCount) :
    ExplicitHeapCorrespondence byteOrder
      (source.replaceObject changedAddress <|
        sourceObject.withReferences references)
      (target.replaceObject (embedding.toTarget changedAddress) <|
        targetObject.withReferences references)
      embedding := by
  constructor
  intro address candidate hcandidate
  by_cases haddress : address = changedAddress
  · subst address
    have hcand :
        candidate = sourceObject.withReferences references := by
      apply Option.some.inj
      simpa [State.replaceObject] using hcandidate.symm
    subst candidate
    exact
      ⟨targetObject.withReferences references,
        by simp [State.replaceObject],
        hobjects.withReferences htarget references⟩
  · have hold :
        source.heap address = some candidate := by
      simpa [State.replaceObject, Heap.insert, haddress] using
        hcandidate
    obtain ⟨mappedObject, hmapped, hrelation⟩ :=
      hcorrespondence.relates address candidate hold
    have haddressBelow :=
      hsourceBelow address candidate hold
    have hchangedBelow :=
      hsourceBelow changedAddress sourceObject hsource
    have hmappedNe :
        embedding.toTarget address ≠
          embedding.toTarget changedAddress := by
      intro heq
      exact haddress <|
        embedding.injective_below
          haddressBelow hchangedBelow heq
    exact
      ⟨mappedObject,
        by
          simpa [State.replaceObject, Heap.insert, hmappedNe] using
            hmapped,
        hrelation.replaceTargetReferences htarget references⟩

/-- A zero finite ownership sum has zero contribution at every live cell. -/
theorem Heap.ownedContribution_eq_zero
    (heap : Heap)
    (haddress : address < bound)
    (hcount :
      heap.ownedCountUpTo bound targetAddress = 0) :
    heap.ownedContribution address targetAddress = 0 := by
  have hsplit :=
    Heap.ownedCountUpTo_erase
      heap address bound targetAddress haddress
  rw [hcount] at hsplit
  exact (Nat.add_eq_zero_iff.mp hsplit.symm).1

/-- Zero heap ownership gives zero synchronous ownership for each live object. -/
theorem State.synchronousOwnedCount_eq_zero
    (state : State)
    (hstate : state.HeapBelowNext)
    (hlookup : state.heap address = some object)
    (hcount : state.heapOwnedCount targetAddress = 0) :
    object.synchronousOwnedCount targetAddress = 0 := by
  have hcontribution :
      state.heap.ownedContribution address targetAddress = 0 := by
    apply Heap.ownedContribution_eq_zero
      state.heap
      (hstate address object hlookup)
    exact hcount
  simpa [Heap.ownedContribution, hlookup] using hcontribution

/-- Zero heap ownership gives zero occurrences in a live object's child list. -/
theorem State.ownedAddressCount_children_eq_zero
    (state : State)
    (hstate : state.HeapBelowNext)
    (hlookup : state.heap address = some object)
    (hchildren :
      object.payload.synchronousChildren? = some children)
    (hcount : state.heapOwnedCount targetAddress = 0) :
    ownedAddressCount targetAddress children = 0 := by
  have hobject :=
    state.synchronousOwnedCount_eq_zero
      hstate hlookup hcount
  simpa [HeapObject.synchronousOwnedCount, hchildren] using hobject

/--
Erasing one mapped object preserves the complete correspondence when the
target heap is synchronous and has no incoming owned edge to that object.
-/
theorem ExplicitHeapCorrespondence.eraseMapped
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (htargetBelow : target.HeapBelowNext)
    (htargetSynchronous : target.SynchronousHeap)
    (hsource :
      source.heap erasedAddress = some erasedSourceObject)
    (htargetOwned :
      target.heapOwnedCount
        (embedding.toTarget erasedAddress) = 0) :
    ExplicitHeapCorrespondence byteOrder
      (source.eraseObject erasedAddress)
      (target.eraseObject (embedding.toTarget erasedAddress))
      embedding := by
  constructor
  intro address sourceObject hsourceObject
  have hne : address ≠ erasedAddress := by
    intro heq
    subst address
    simp [State.eraseObject] at hsourceObject
  have hsourceOld :
      source.heap address = some sourceObject := by
    simpa [State.eraseObject, Heap.erase, hne] using hsourceObject
  obtain ⟨targetObject, htargetObject, hobjects⟩ :=
    hcorrespondence.relates address sourceObject hsourceOld
  have hmappedNe :
      embedding.toTarget address ≠
        embedding.toTarget erasedAddress := by
    intro heq
    exact hne <|
      embedding.injective_below
        (hsourceBelow address sourceObject hsourceOld)
        (hsourceBelow erasedAddress erasedSourceObject hsource)
        heq
  obtain ⟨targetChildren, htargetChildren⟩ :=
    htargetSynchronous _ _ htargetObject
  have hchildrenZero :
      ownedAddressCount (embedding.toTarget erasedAddress)
        targetChildren = 0 :=
    target.ownedAddressCount_children_eq_zero
      htargetBelow htargetObject htargetChildren htargetOwned
  exact
    ⟨targetObject,
      by
        simpa [State.eraseObject, Heap.erase, hmappedNe] using
          htargetObject,
      hobjects.eraseTargetObject
        (embedding.toTarget erasedAddress)
        htargetChildren hchildrenZero⟩

/--
Replacing one mapped object pair preserves the complete correspondence when
the target object has no incoming synchronous heap edge.
-/
theorem ExplicitHeapCorrespondence.replaceMapped
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (htargetBelow : target.HeapBelowNext)
    (htargetSynchronous : target.SynchronousHeap)
    (hsource :
      source.heap changedAddress = some sourceObject)
    (htargetOwned :
      target.heapOwnedCount
        (embedding.toTarget changedAddress) = 0)
    (sourceReplacement targetReplacement : HeapObject)
    (hreplacement :
      ExplicitHeapObjectRelation byteOrder
        (target.replaceObject
          (embedding.toTarget changedAddress) targetReplacement)
        embedding sourceReplacement targetReplacement) :
    ExplicitHeapCorrespondence byteOrder
      (source.replaceObject changedAddress sourceReplacement)
      (target.replaceObject
        (embedding.toTarget changedAddress) targetReplacement)
      embedding := by
  constructor
  intro address candidate hcandidate
  by_cases haddress : address = changedAddress
  · subst address
    have hcand : candidate = sourceReplacement := by
      apply Option.some.inj
      simpa [State.replaceObject] using hcandidate.symm
    subst candidate
    exact
      ⟨targetReplacement,
        by simp [State.replaceObject],
        hreplacement⟩
  · have hsourceOld :
        source.heap address = some candidate := by
      simpa [State.replaceObject, Heap.insert, haddress] using
        hcandidate
    obtain ⟨targetObject, htargetObject, hobjects⟩ :=
      hcorrespondence.relates address candidate hsourceOld
    have hmappedNe :
        embedding.toTarget address ≠
          embedding.toTarget changedAddress := by
      intro heq
      exact haddress <|
        embedding.injective_below
          (hsourceBelow address candidate hsourceOld)
          (hsourceBelow changedAddress sourceObject hsource)
          heq
    obtain ⟨targetChildren, htargetChildren⟩ :=
      htargetSynchronous _ _ htargetObject
    have hchildrenZero :
        ownedAddressCount (embedding.toTarget changedAddress)
          targetChildren = 0 :=
      target.ownedAddressCount_children_eq_zero
        htargetBelow htargetObject htargetChildren htargetOwned
    exact
      ⟨targetObject,
        by
          simpa [State.replaceObject, Heap.insert, hmappedNe] using
            htargetObject,
        hobjects.replaceTargetObject
          (embedding.toTarget changedAddress)
          targetReplacement htargetChildren hchildrenZero⟩

/--
A count-one object represented exactly once among the external roots and with
no pending decrement has no incoming synchronous heap edge.
-/
theorem State.OwnershipBalanced.heapOwnedCount_eq_zero_uniqueRoot
    (state : State) (roots : List Value)
    (address : Address) (object : HeapObject)
    (hbalanced :
      state.OwnershipBalanced roots [])
    (hrootOwned :
      ownedAddressCount address roots = 1)
    (hlookup :
      state.heap address = some object)
    (hreferences :
      object.header.references.count? = some 1) :
    state.heapOwnedCount address = 0 := by
  have hcount :=
    hbalanced address object 1 hlookup hreferences
  simp only [ownedAddressCount_nil, Nat.add_zero] at hcount
  rw [hrootOwned] at hcount
  omega

/--
Clearing corresponding fields of a mapped count-one constructor pair
preserves the full heap correspondence.
-/
theorem ExplicitHeapCorrespondence.clearMappedConstructorField_withRoots
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (htargetWellFormed :
      target.WellFormed RuntimeLimits.lean64)
    (htargetSynchronous : target.SynchronousHeap)
    (hsource :
      source.heap address = some sourceObject)
    (hsourcePayload :
      sourceObject.payload =
        .constructor sourceFields usizeFields scalarBytes)
    (hsourceField :
      sourceFields[index]? = some sourceChild)
    (hsourceReferences :
      sourceObject.header.references = .singleThreaded 1)
    (targetRoots : List Value)
    (htargetBalanced :
      target.OwnershipBalanced
        targetRoots [])
    (htargetRootOwned :
      ownedAddressCount (embedding.toTarget address) targetRoots = 1) :
    ∃ targetObject targetFields targetChild,
      target.heap (embedding.toTarget address) =
          some targetObject ∧
        targetObject.payload =
          .constructor targetFields usizeFields scalarBytes ∧
        targetFields[index]? = some targetChild ∧
        targetObject.header.references = .singleThreaded 1 ∧
        ExplicitValueRelation byteOrder
          (target.replaceObject (embedding.toTarget address) <|
            targetObject.withObjectField index Value.erased)
          embedding
          ImpureType.tobject sourceChild targetChild ∧
        ExplicitHeapCorrespondence byteOrder
          (source.replaceObject address <|
            sourceObject.withObjectField index Value.erased)
          (target.replaceObject (embedding.toTarget address) <|
            targetObject.withObjectField index Value.erased)
          embedding := by
  obtain ⟨targetObject, htarget, hobjects⟩ :=
    hcorrespondence.relates address sourceObject hsource
  obtain ⟨targetFields, htargetPayload, hfields⟩ :=
    hobjects.constructor_data hsourcePayload
  obtain ⟨targetChild, htargetField, hchild⟩ :=
    hfields.get?_some hsourceField
  have htargetReferences :
      targetObject.header.references = .singleThreaded 1 := by
    rw [hobjects.references_eq]
    exact hsourceReferences
  have htargetOwned :
      target.heapOwnedCount
        (embedding.toTarget address) = 0 :=
    State.OwnershipBalanced.heapOwnedCount_eq_zero_uniqueRoot
      target targetRoots (embedding.toTarget address) targetObject
      htargetBalanced htargetRootOwned htarget <| by
        simp [htargetReferences, RefCount.count?]
  have htargetFieldsZero :
      ownedAddressCount (embedding.toTarget address)
        targetFields = 0 := by
    apply target.ownedAddressCount_children_eq_zero
      htargetWellFormed.heapBelowNext htarget
    · simp [htargetPayload, Payload.synchronousChildren?]
    · exact htargetOwned
  have htargetSetZero :
      ownedAddressCount (embedding.toTarget address)
        (targetFields.set index Value.erased) = 0 := by
    have hsplit :=
      ownedAddressCount_set_erased
        targetFields index targetChild
          (embedding.toTarget address) htargetField
    rw [htargetFieldsZero] at hsplit
    exact (Nat.add_eq_zero_iff.mp hsplit.symm).2
  have htargetChildZero :
      targetChild.ownedAddressCount
        (embedding.toTarget address) = 0 := by
    have hsplit :=
      ownedAddressCount_set_erased
        targetFields index targetChild
          (embedding.toTarget address) htargetField
    rw [htargetFieldsZero] at hsplit
    exact (Nat.add_eq_zero_iff.mp hsplit.symm).1
  have hchildCleared :=
    hchild.replaceTargetObject
      (embedding.toTarget address)
      (targetObject.withObjectField index Value.erased)
      htargetChildZero
  have hfieldsCleared :
      ExplicitObjectValuesRelation byteOrder
        (target.replaceObject (embedding.toTarget address) <|
          targetObject.withObjectField index Value.erased)
        embedding
        (sourceFields.set index Value.erased)
        (targetFields.set index Value.erased) :=
    (hfields.set_erased index).replaceTargetObject
      (embedding.toTarget address)
      (targetObject.withObjectField index Value.erased)
      htargetSetZero
  have hreplacement :
      ExplicitHeapObjectRelation byteOrder
        (target.replaceObject (embedding.toTarget address) <|
          targetObject.withObjectField index Value.erased)
        embedding
        (sourceObject.withObjectField index Value.erased)
        (targetObject.withObjectField index Value.erased) := {
    header_eq := by
        simpa [HeapObject.withObjectField,
          hsourcePayload, htargetPayload] using hobjects.header_eq
    payload := by
        simpa [HeapObject.withObjectField,
          hsourcePayload, htargetPayload] using
            ExplicitPayloadRelation.constructor hfieldsCleared
  }
  exact
    ⟨targetObject, targetFields, targetChild,
      htarget, htargetPayload, htargetField, htargetReferences,
      hchildCleared,
      hcorrespondence.replaceMapped
        hsourceBelow htargetWellFormed.heapBelowNext
        htargetSynchronous hsource htargetOwned
        (sourceObject.withObjectField index Value.erased)
        (targetObject.withObjectField index Value.erased)
        hreplacement⟩

end LeanCodegen.Runtime
