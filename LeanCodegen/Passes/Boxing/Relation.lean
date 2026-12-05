/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.Boxing.Plan

/-!
# The explicit-boxing simulation relation

The relation between pre-boxing source states and boxed target states.
`AddressEmbedding` maps allocated source addresses injectively into target addresses and
leaves room for target-only boxing allocations. It can grow its target bound or be
extended by one paired allocation, and embeddings are ordered by
`AddressEmbedding.Extends`. `HeapCorrespondence` embeds a source heap in a target heap
under any object relation.

`ExplicitValueRelation` relates values at an impure type, with scalars held directly or
boxed according to `ScalarRepresentation`. It extends to optional values, object-field
lists, task states, payloads (`ExplicitPayloadRelation`) and heap objects
(`ExplicitHeapObjectRelation`). `ExplicitHeapCorrespondence` requires every source
object to be related to the object at its embedded address, and frontier predicates such
as `Value.ReferencesBelow` and `State.HeapClosed` bound stored pointers. The theorems
transport every layer through target heap extensions, paired allocations and local
writes, and give reflexivity for valid objects and well-formed states. For a
constructor with no runtime field, `ExplicitArgsPlan.scalarConstructorLetSimulation` relates
the source and target constructor-let steps, which yield the same boxed scalar.
-/

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
An injective map from allocated source addresses into allocated target
addresses.

The map is constrained only below `sourceNext`. This permits target-only
boxing allocations without assigning meanings to source addresses that have
not been allocated yet.
-/
structure AddressEmbedding (sourceNext targetNext : Address) where
  toTarget : Address → Address
  maps_below :
    ∀ {address}, address < sourceNext → toTarget address < targetNext
  injective_below :
    ∀ {left right},
      left < sourceNext →
      right < sourceNext →
      toTarget left = toTarget right →
      left = right

/-- Increase the target bound without changing any mapped address. -/
def AddressEmbedding.weakenTarget
    (embedding : AddressEmbedding sourceNext targetNext)
    (hbound : targetNext ≤ largerTargetNext) :
    AddressEmbedding sourceNext largerTargetNext where
  toTarget := embedding.toTarget
  maps_below := by
    intro address haddress
    exact Nat.lt_of_lt_of_le
      (embedding.maps_below haddress) hbound
  injective_below := embedding.injective_below

/-- Two embeddings assign the same target address to every source address. -/
structure AddressEmbedding.Extends
    (earlier : AddressEmbedding sourceNext earlierTargetNext)
    (later : AddressEmbedding sourceNext laterTargetNext) : Prop where
  toTarget_eq :
    ∀ address, later.toTarget address = earlier.toTarget address

/-- Every address embedding extends itself. -/
theorem AddressEmbedding.Extends.refl
    (embedding : AddressEmbedding sourceNext targetNext) :
    embedding.Extends embedding where
  toTarget_eq := by
    intro address
    rfl

/-- `AddressEmbedding.Extends` is transitive: if `later` extends `middle` and `middle` extends `earlier`, then `later`
extends `earlier`. -/
theorem AddressEmbedding.Extends.trans
    {sourceNext earlierTargetNext middleTargetNext laterTargetNext :
      Address}
    {earlier :
      AddressEmbedding sourceNext earlierTargetNext}
    {middle :
      AddressEmbedding sourceNext middleTargetNext}
    {later :
      AddressEmbedding sourceNext laterTargetNext}
    (hearlier :
      AddressEmbedding.Extends earlier middle)
    (hlater :
      AddressEmbedding.Extends middle later) :
    AddressEmbedding.Extends earlier later where
  toTarget_eq := by
    intro address
    exact
      (hlater.toTarget_eq address).trans
        (hearlier.toTarget_eq address)

/-- Weakening the target bound of an embedding with `weakenTarget` gives an extension of it. -/
theorem AddressEmbedding.weakenTarget_extends
    (embedding : AddressEmbedding sourceNext targetNext)
    (hbound : targetNext ≤ largerTargetNext) :
    embedding.Extends (embedding.weakenTarget hbound) where
  toTarget_eq := by
    intro address
    rfl

/--
Extend an address embedding when source and target both allocate one object.

The newly allocated source address maps to the newly allocated target address;
all older source addresses retain their previous images.
-/
def AddressEmbedding.extend
    (embedding : AddressEmbedding sourceNext targetNext) :
    AddressEmbedding (sourceNext + 1) (targetNext + 1) where
  toTarget := fun address =>
    if address = sourceNext then targetNext
    else embedding.toTarget address
  maps_below := by
    intro address haddress
    by_cases hnew : address = sourceNext
    · simp [hnew]
    · have hold : address < sourceNext :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ haddress) hnew
      exact Nat.lt_trans
        (by simpa [hnew] using embedding.maps_below hold)
        (Nat.lt_succ_self targetNext)
  injective_below := by
    intro left right hleft hright heq
    by_cases hleftNew : left = sourceNext
    · by_cases hrightNew : right = sourceNext
      · exact hleftNew.trans hrightNew.symm
      · have hrightOld : right < sourceNext :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hright) hrightNew
        have hrightMapped :=
          embedding.maps_below hrightOld
        have hmapped :
            targetNext = embedding.toTarget right := by
          simpa [hleftNew, hrightNew] using heq
        exact
          (Nat.ne_of_lt hrightMapped hmapped.symm).elim
    · by_cases hrightNew : right = sourceNext
      · have hleftOld : left < sourceNext :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hleft) hleftNew
        have hleftMapped :=
          embedding.maps_below hleftOld
        have hmapped :
            embedding.toTarget left = targetNext := by
          simpa [hleftNew, hrightNew] using heq
        exact
          (Nat.ne_of_lt hleftMapped hmapped).elim
      · have hleftOld : left < sourceNext :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hleft) hleftNew
        have hrightOld : right < sourceNext :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hright) hrightNew
        apply embedding.injective_below hleftOld hrightOld
        simpa [hleftNew, hrightNew] using heq

/-- `embedding.extend` maps the source frontier `sourceNext` to the target frontier `targetNext`. -/
@[simp]
theorem AddressEmbedding.extend_new
    (embedding : AddressEmbedding sourceNext targetNext) :
    embedding.extend.toTarget sourceNext = targetNext := by
  simp [AddressEmbedding.extend]

/-- `embedding.extend` agrees with `embedding` on every address below `sourceNext`. -/
theorem AddressEmbedding.extend_old
    (embedding : AddressEmbedding sourceNext targetNext)
    (haddress : address < sourceNext) :
    embedding.extend.toTarget address =
      embedding.toTarget address := by
  have hne : address ≠ sourceNext := Nat.ne_of_lt haddress
  simp [AddressEmbedding.extend, hne]

/--
A source heap is embedded in a target heap using a caller-supplied object
relation.

The target may contain additional objects introduced by explicit boxing.
-/
structure HeapCorrespondence
    (objectRelation : HeapObject → HeapObject → Prop)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next) : Prop where
  relates :
    ∀ address sourceObject,
      source.heap address = some sourceObject →
      ∃ targetObject,
        target.heap (embedding.toTarget address) = some targetObject ∧
          objectRelation sourceObject targetObject

/--
Type-indexed relation between a pre-boxing source value and a concrete target
value.

Object addresses use the explicit heap embedding. Scalars may be direct or
boxed according to `ScalarRepresentation`.
-/
inductive ExplicitValueRelation
    (byteOrder : ByteOrder)
    (target : State)
    (embedding : AddressEmbedding sourceNext targetNext)
    (targetType : Expr) :
    Value → Value → Prop where
  | tagged (payload : Nat) :
      ExplicitValueRelation byteOrder target embedding targetType
        (.tagged payload) (.tagged payload)
  | heap (address : Address) :
      ExplicitValueRelation byteOrder target embedding targetType
        (.heap address) (.heap (embedding.toTarget address))
  | scalar
      (hrepresentation :
        ScalarRepresentation byteOrder targetType scalar target targetValue) :
      ExplicitValueRelation byteOrder target embedding targetType
        (.scalar scalar) targetValue

/-- Every heap address carried by a value is below the allocation frontier. -/
def Value.ReferencesBelow (next : Address) : Value → Prop
  | .tagged _ | .scalar _ => True
  | .heap address => address < next

/-- Every heap address carried by a list of values is below the frontier. -/
def ValuesReferenceBelow (next : Address) (values : List Value) : Prop :=
  ∀ value ∈ values, value.ReferencesBelow next

/-- Every present heap address in an optional value is below the frontier. -/
def OptionalValueReferencesBelow
    (next : Address) : Option Value → Prop
  | none => True
  | some value => value.ReferencesBelow next

/-- Every heap address carried by a task state is below the frontier. -/
def TaskState.ReferencesBelow
    (next : Address) : TaskState → Prop
  | .queued closure => closure.ReferencesBelow next
  | .waiting dependency closure =>
      dependency < next ∧ closure.ReferencesBelow next
  | .promised | .running | .deactivated => True
  | .finished value => value.ReferencesBelow next

/-- Every heap address carried by a runtime payload is below the frontier. -/
def Payload.ReferencesBelow
    (next : Address) : Payload → Prop
  | .constructor objectFields _ _ =>
      ValuesReferenceBelow next objectFields
  | .promise taskAddress => taskAddress < next
  | .closure _ _ fixedArgs =>
      ValuesReferenceBelow next fixedArgs
  | .array _ _ elements =>
      ValuesReferenceBelow next elements
  | .structArray | .scalarArray .. | .string .. | .mpz .. => True
  | .thunk value closureValue =>
      OptionalValueReferencesBelow next value ∧
        OptionalValueReferencesBelow next closureValue
  | .task state => state.ReferencesBelow next
  | .ref value => value.ReferencesBelow next
  | .external .. | .reserved => True

/-- Every heap address carried by the payload of a heap object is below the frontier `next`. -/
def HeapObject.ReferencesBelow
    (next : Address) (object : HeapObject) : Prop :=
  object.payload.ReferencesBelow next

/-- Every pointer stored in an allocated source object targets an older cell. -/
def State.HeapClosed (state : State) : Prop :=
  ∀ address object,
    state.heap address = some object →
      object.ReferencesBelow state.next

/-- `Value.ReferencesBelow` is monotone in the frontier: a value whose addresses are below `smaller` has them below
every `larger ≥ smaller`. -/
theorem Value.ReferencesBelow.mono
    {smaller larger : Address}
    {value : Value}
    (hvalue : Value.ReferencesBelow smaller value)
    (hbound : smaller ≤ larger) :
    Value.ReferencesBelow larger value := by
  cases value with
  | tagged | scalar =>
      trivial
  | heap address =>
      exact Nat.lt_of_lt_of_le hvalue hbound

/-- `ValuesReferenceBelow` is monotone in the frontier: it holds at every `larger ≥ smaller` when it holds at `smaller`.
-/
theorem ValuesReferenceBelow.mono
    {smaller larger : Address}
    {values : List Value}
    (hvalues : ValuesReferenceBelow smaller values)
    (hbound : smaller ≤ larger) :
    ValuesReferenceBelow larger values := by
  intro value hmem
  exact Value.ReferencesBelow.mono
    (hvalues value hmem) hbound

/-- `OptionalValueReferencesBelow` is monotone in the frontier: it holds at every `larger ≥ smaller` when it holds at
`smaller`. -/
theorem OptionalValueReferencesBelow.mono
    {smaller larger : Address}
    {value : Option Value}
    (hvalue : OptionalValueReferencesBelow smaller value)
    (hbound : smaller ≤ larger) :
    OptionalValueReferencesBelow larger value := by
  cases value with
  | none =>
      trivial
  | some present =>
      exact Value.ReferencesBelow.mono hvalue hbound

/-- `TaskState.ReferencesBelow` is monotone in the frontier: it holds at every `larger ≥ smaller` when it holds at
`smaller`. -/
theorem TaskState.ReferencesBelow.mono
    {smaller larger : Address}
    {state : TaskState}
    (hstate : TaskState.ReferencesBelow smaller state)
    (hbound : smaller ≤ larger) :
    TaskState.ReferencesBelow larger state := by
  cases state with
  | queued closure =>
      exact Value.ReferencesBelow.mono hstate hbound
  | waiting dependency closure =>
      exact
        ⟨Nat.lt_of_lt_of_le hstate.1 hbound,
          Value.ReferencesBelow.mono hstate.2 hbound⟩
  | promised | running | deactivated =>
      trivial
  | finished value =>
      exact Value.ReferencesBelow.mono hstate hbound

/-- `Payload.ReferencesBelow` is monotone in the frontier: it holds at every `larger ≥ smaller` when it holds at
`smaller`. -/
theorem Payload.ReferencesBelow.mono
    {smaller larger : Address}
    {payload : Payload}
    (hpayload : Payload.ReferencesBelow smaller payload)
    (hbound : smaller ≤ larger) :
    Payload.ReferencesBelow larger payload := by
  cases payload with
  | constructor objectFields =>
      exact ValuesReferenceBelow.mono hpayload hbound
  | promise taskAddress =>
      exact Nat.lt_of_lt_of_le hpayload hbound
  | closure function arity fixedArgs =>
      exact ValuesReferenceBelow.mono hpayload hbound
  | array size capacity elements =>
      exact ValuesReferenceBelow.mono hpayload hbound
  | structArray | scalarArray | string | mpz =>
      trivial
  | thunk value closureValue =>
      exact
        ⟨OptionalValueReferencesBelow.mono hpayload.1 hbound,
          OptionalValueReferencesBelow.mono hpayload.2 hbound⟩
  | task taskState =>
      exact TaskState.ReferencesBelow.mono hpayload hbound
  | ref value =>
      exact Value.ReferencesBelow.mono hpayload hbound
  | external | reserved =>
      trivial

/-- `HeapObject.ReferencesBelow` is monotone in the frontier: it holds at every `larger ≥ smaller` when it holds at
`smaller`. -/
theorem HeapObject.ReferencesBelow.mono
    {smaller larger : Address}
    {object : HeapObject}
    (hobject : HeapObject.ReferencesBelow smaller object)
    (hbound : smaller ≤ larger) :
    HeapObject.ReferencesBelow larger object :=
  Payload.ReferencesBelow.mono hobject hbound

/--
Allocating an object whose pointers stay below the new frontier preserves
source-heap closure.
-/
theorem State.HeapClosed.allocate
    {state : State}
    {object : HeapObject}
    (hclosed : state.HeapClosed)
    (hobject :
      object.ReferencesBelow (state.next + 1)) :
    (state.allocate object).1.HeapClosed := by
  intro address candidate hlookup
  by_cases hnew : address = state.next
  · subst address
    have hcand : candidate = object := by
      apply Option.some.inj
      simpa [State.allocate] using hlookup.symm
    subst candidate
    simpa [State.allocate] using hobject
  · have hold :
        state.heap address = some candidate := by
      simpa [State.allocate, Heap.insert, hnew] using hlookup
    have hreferences := hclosed address candidate hold
    simpa [State.allocate] using
      HeapObject.ReferencesBelow.mono
        hreferences (Nat.le_succ state.next)

/--
An exact target heap extension transports every related source value.
-/
theorem ExplicitValueRelation.transportTargetHeap
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue)
    (hheap :
      ∀ address object,
        target.heap address = some object →
          target'.heap address = some object) :
    ExplicitValueRelation byteOrder target' embedding
      targetType sourceValue targetValue := by
  cases hrelation with
  | tagged =>
      exact .tagged _
  | heap =>
      exact .heap _
  | scalar hrepresentation =>
      exact .scalar (hrepresentation.transport_heap hheap)

/-- `ExplicitValueRelation` is preserved by writing any value to any free variable of the target state. -/
theorem ExplicitValueRelation.writeTarget
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue)
    (fvarId : FVarId) (value : Value) :
    ExplicitValueRelation byteOrder (target.write fvarId value)
      embedding targetType sourceValue targetValue := by
  cases hrelation with
  | tagged =>
      exact .tagged _
  | heap =>
      exact .heap _
  | scalar hrepresentation =>
      exact .scalar hrepresentation.write

/-- `ExplicitValueRelation` at an embedding `earlier` also holds, in the same target state, at every embedding `later`
that extends `earlier`. -/
theorem ExplicitValueRelation.transportEmbedding
    (hrelation :
      ExplicitValueRelation byteOrder target earlier
        targetType sourceValue targetValue)
    (hextends : earlier.Extends later) :
    ExplicitValueRelation byteOrder target later
      targetType sourceValue targetValue := by
  cases hrelation with
  | tagged =>
      exact .tagged _
  | heap address =>
      simpa [hextends.toTarget_eq address] using
        (ExplicitValueRelation.heap
          (byteOrder := byteOrder)
          (target := target)
          (embedding := later)
          (targetType := targetType)
          address)
  | scalar hrepresentation =>
      exact .scalar hrepresentation

/--
Transport a related value through an exact target heap extension and an
address embedding that preserves all existing images.
-/
theorem ExplicitValueRelation.transport
    (hrelation :
      ExplicitValueRelation byteOrder target earlier
        targetType sourceValue targetValue)
    (hextends : earlier.Extends later)
    (hheap :
      ∀ address object,
        target.heap address = some object →
          target'.heap address = some object) :
    ExplicitValueRelation byteOrder target' later
      targetType sourceValue targetValue :=
  (hrelation.transportTargetHeap hheap).transportEmbedding hextends

/-- Relation on optional runtime object-pointer fields. -/
inductive ExplicitOptionalValueRelation
    (byteOrder : ByteOrder)
    (target : State)
    (embedding : AddressEmbedding sourceNext targetNext) :
    Option Value → Option Value → Prop where
  | none :
      ExplicitOptionalValueRelation byteOrder target embedding none none
  | some
      (hvalue :
        ExplicitValueRelation byteOrder target embedding
          ImpureType.tobject sourceValue targetValue) :
      ExplicitOptionalValueRelation byteOrder target embedding
        (some sourceValue) (some targetValue)

/-- Pointwise relation on the object-pointer elements of a runtime list. -/
inductive ExplicitObjectValuesRelation
    (byteOrder : ByteOrder)
    (target : State)
    (embedding : AddressEmbedding sourceNext targetNext) :
    List Value → List Value → Prop where
  | nil :
      ExplicitObjectValuesRelation byteOrder target embedding [] []
  | cons
      (hhead :
        ExplicitValueRelation byteOrder target embedding
          ImpureType.tobject sourceHead targetHead)
      (htail :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceTail targetTail) :
      ExplicitObjectValuesRelation byteOrder target embedding
        (sourceHead :: sourceTail) (targetHead :: targetTail)

/-- A scalar represented at a non-scalar type is an object value. -/
theorem ScalarRepresentation.isObject_of_nonScalar
    (hrepresentation :
      ScalarRepresentation byteOrder type scalar state value)
    (hnonScalar :
      isScalarForExplicitBoxing type = false) :
    value.IsObject := by
  cases hrepresentation with
  | direct hpath =>
      have hscalar := hpath.isScalar
      rw [hnonScalar] at hscalar
      contradiction
  | boxed _ hunbox =>
      exact hunbox.input_isObject

/-- The target of a value relation at a non-scalar type is an object value. -/
theorem ExplicitValueRelation.target_isObject
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue)
    (hnonScalar :
      isScalarForExplicitBoxing targetType = false) :
    targetValue.IsObject := by
  cases hrelation with
  | tagged | heap =>
      trivial
  | scalar hrepresentation =>
      exact hrepresentation.isObject_of_nonScalar hnonScalar

/--
A scalar related at the object type carries a concrete unboxing
back to its canonical scalar type.
-/
theorem ExplicitValueRelation.unbox_of_tobject
    {scalarValue : Scalar}
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        ImpureType.tobject (.scalar scalarValue) targetValue) :
    UnboxEvaluation byteOrder scalarValue.impureType
      targetValue target target (.scalar scalarValue) := by
  cases hrelation with
  | scalar hrepresentation =>
      cases hrepresentation with
      | direct hpath =>
          have hscalar := hpath.isScalar
          have hobject :
              isScalarForExplicitBoxing ImpureType.tobject = false :=
            rfl
          rw [hobject] at hscalar
          contradiction
      | boxed _ hunbox =>
          exact hunbox

/-- The pass's no-cast decision transports a value relation to the target type. -/
theorem ExplicitValueRelation.of_typesEquivalent
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        sourceType sourceValue targetValue)
    (hequivalent :
      typesEquivalentForExplicitBoxing sourceType targetType = true) :
    ExplicitValueRelation byteOrder target embedding
      targetType sourceValue targetValue := by
  cases hrelation with
  | tagged =>
      exact .tagged _
  | heap =>
      exact .heap _
  | scalar hrepresentation =>
      exact .scalar
        (hrepresentation.of_typesEqvForBoxing hequivalent)

/-- Related object-field lists have the same number of fields. -/
theorem ExplicitObjectValuesRelation.length_eq
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues) :
    sourceValues.length = targetValues.length := by
  induction hvalues with
  | nil =>
      rfl
  | cons _ _ ih =>
      simp [ih]

/-- A selected source object field has a related target field at the same index. -/
theorem ExplicitObjectValuesRelation.get?_some
    {index : Nat}
    {sourceValue : Value}
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues)
    (hsource :
      sourceValues[index]? = some sourceValue) :
    ∃ targetValue,
      targetValues[index]? = some targetValue ∧
        ExplicitValueRelation byteOrder target embedding
          ImpureType.tobject sourceValue targetValue := by
  induction hvalues generalizing index sourceValue with
  | nil =>
      simp at hsource
  | cons hhead _ ih =>
      cases index with
      | zero =>
          have hvalue := Option.some.inj hsource
          subst sourceValue
          exact ⟨_, rfl, hhead⟩
      | succ index =>
          exact ih hsource

/-- Every target field in an object-field relation is an object value. -/
theorem ExplicitObjectValuesRelation.target_allObjectValues
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues) :
    allObjectValues targetValues := by
  induction hvalues with
  | nil =>
      intro value hmem
      nomatch hmem
  | cons hhead _ ih =>
      intro value hmem
      rcases List.mem_cons.mp hmem with hvalue | hvalue
      · subst value
        exact hhead.target_isObject rfl
      · exact ih value hvalue

/-- Exhaustive relation on task-state payloads. -/
inductive ExplicitTaskStateRelation
    (byteOrder : ByteOrder)
    (target : State)
    (embedding : AddressEmbedding sourceNext targetNext) :
    TaskState → TaskState → Prop where
  | queued
      (hclosure :
        ExplicitValueRelation byteOrder target embedding
          ImpureType.tobject sourceClosure targetClosure) :
      ExplicitTaskStateRelation byteOrder target embedding
        (.queued sourceClosure) (.queued targetClosure)
  | waiting
      (hclosure :
        ExplicitValueRelation byteOrder target embedding
          ImpureType.tobject sourceClosure targetClosure) :
      ExplicitTaskStateRelation byteOrder target embedding
        (.waiting sourceDependency sourceClosure)
        (.waiting (embedding.toTarget sourceDependency) targetClosure)
  | promised :
      ExplicitTaskStateRelation byteOrder target embedding
        .promised .promised
  | running :
      ExplicitTaskStateRelation byteOrder target embedding
        .running .running
  | deactivated :
      ExplicitTaskStateRelation byteOrder target embedding
        .deactivated .deactivated
  | finished
      (hvalue :
        ExplicitValueRelation byteOrder target embedding
          ImpureType.tobject sourceValue targetValue) :
      ExplicitTaskStateRelation byteOrder target embedding
        (.finished sourceValue) (.finished targetValue)

/--
Exhaustive source-to-target relation on every runtime payload represented by
the pinned ABI model.

Object-pointer slots use the explicit-boxing value relation. Machine-word and
byte storage is unchanged by this pass.
-/
inductive ExplicitPayloadRelation
    (byteOrder : ByteOrder)
    (target : State)
    (embedding : AddressEmbedding sourceNext targetNext) :
    Payload → Payload → Prop where
  | constructor
      (hfields :
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceFields targetFields) :
      ExplicitPayloadRelation byteOrder target embedding
        (.constructor sourceFields usizeFields scalarBytes)
        (.constructor targetFields usizeFields scalarBytes)
  | promise :
      ExplicitPayloadRelation byteOrder target embedding
        (.promise sourceTask)
        (.promise (embedding.toTarget sourceTask))
  | closure
      (hfixed :
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceFixed targetFixed) :
      ExplicitPayloadRelation byteOrder target embedding
        (.closure function arity sourceFixed)
        (.closure function arity targetFixed)
  | array
      (helements :
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceElements targetElements) :
      ExplicitPayloadRelation byteOrder target embedding
        (.array size capacity sourceElements)
        (.array size capacity targetElements)
  | structArray :
      ExplicitPayloadRelation byteOrder target embedding
        .structArray .structArray
  | scalarArray :
      ExplicitPayloadRelation byteOrder target embedding
        (.scalarArray elementBytes size capacity bytes)
        (.scalarArray elementBytes size capacity bytes)
  | string :
      ExplicitPayloadRelation byteOrder target embedding
        (.string size capacity utf8Length bytes)
        (.string size capacity utf8Length bytes)
  | mpz :
      ExplicitPayloadRelation byteOrder target embedding
        (.mpz value) (.mpz value)
  | thunk
      (hvalue :
        ExplicitOptionalValueRelation byteOrder target embedding
          sourceValue targetValue)
      (hclosure :
        ExplicitOptionalValueRelation byteOrder target embedding
          sourceClosure targetClosure) :
      ExplicitPayloadRelation byteOrder target embedding
        (.thunk sourceValue sourceClosure)
        (.thunk targetValue targetClosure)
  | task
      (hstate :
        ExplicitTaskStateRelation byteOrder target embedding
          sourceState targetState) :
      ExplicitPayloadRelation byteOrder target embedding
        (.task sourceState) (.task targetState)
  | ref
      (hvalue :
        ExplicitValueRelation byteOrder target embedding
          ImpureType.tobject sourceValue targetValue) :
      ExplicitPayloadRelation byteOrder target embedding
        (.ref sourceValue) (.ref targetValue)
  | external :
      ExplicitPayloadRelation byteOrder target embedding
        (.external classToken dataToken)
        (.external classToken dataToken)
  | reserved :
      ExplicitPayloadRelation byteOrder target embedding
        .reserved .reserved

/-- Relation on mapped runtime heap objects. -/
structure ExplicitHeapObjectRelation
    (byteOrder : ByteOrder)
    (target : State)
    (embedding : AddressEmbedding sourceNext targetNext)
    (sourceObject targetObject : HeapObject) : Prop where
  header_eq : targetObject.header = sourceObject.header
  payload :
    ExplicitPayloadRelation byteOrder target embedding
      sourceObject.payload targetObject.payload

/-- Invert the target payload of a related source constructor payload. -/
theorem ExplicitPayloadRelation.constructor_data
    (hpayload :
      ExplicitPayloadRelation byteOrder target embedding
        (.constructor sourceFields usizeFields scalarBytes)
        targetPayload) :
    ∃ targetFields,
      targetPayload =
          .constructor targetFields usizeFields scalarBytes ∧
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceFields targetFields := by
  cases hpayload with
  | constructor hfields =>
      exact ⟨_, rfl, hfields⟩

/--
A related target object has the same constructor storage regions and
pointwise-related object fields.
-/
theorem ExplicitHeapObjectRelation.constructor_data
    (hobject :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (hsource :
      sourceObject.payload =
        .constructor sourceFields usizeFields scalarBytes) :
    ∃ targetFields,
      targetObject.payload =
          .constructor targetFields usizeFields scalarBytes ∧
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceFields targetFields := by
  have hpayload :
      ExplicitPayloadRelation byteOrder target embedding
        (.constructor sourceFields usizeFields scalarBytes)
        targetObject.payload := by
    simpa [hsource] using hobject.payload
  exact hpayload.constructor_data

/--
Paired allocation transports an old related value through the target
allocation and the extended source-address embedding.
-/
theorem ExplicitValueRelation.allocateBoth_old
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    {targetType : Expr}
    {sourceValue targetValue : Value}
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue)
    (hsource : sourceValue.ReferencesBelow sourceNext)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (extra : HeapObject) :
    ExplicitValueRelation byteOrder (target.allocate extra).1
      embedding.extend targetType sourceValue targetValue := by
  cases hrelation with
  | tagged payload =>
      exact .tagged payload
  | heap address =>
      simpa [embedding.extend_old hsource] using
        (ExplicitValueRelation.heap
          (byteOrder := byteOrder)
          (target := (target.allocate extra).1)
          (embedding := embedding.extend)
          (targetType := targetType)
          address)
  | scalar hrepresentation =>
      apply ExplicitValueRelation.scalar
      apply hrepresentation.transport_heap
      intro address object hlookup
      have hne : address ≠ target.next :=
        Nat.ne_of_lt
          (htarget.heapBelowNext address object hlookup)
      rw [State.allocate_preserves_lookup
        target extra address hne]
      exact hlookup

/-- Paired allocation transports every old object-pointer list. -/
theorem ExplicitObjectValuesRelation.allocateBoth_old
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    {sourceValues targetValues : List Value}
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues)
    (hsource :
      ValuesReferenceBelow sourceNext sourceValues)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (extra : HeapObject) :
    ExplicitObjectValuesRelation byteOrder
      (target.allocate extra).1 embedding.extend
      sourceValues targetValues := by
  induction hvalues with
  | nil =>
      exact .nil
  | cons hhead htail ih =>
      exact .cons
        (hhead.allocateBoth_old
          (hsource _ (List.mem_cons_self)) htarget extra)
        (ih
          (fun value hmem =>
            hsource value (List.mem_cons_of_mem _ hmem)))

/-- Paired allocation transports every old optional object field. -/
theorem ExplicitOptionalValueRelation.allocateBoth_old
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    {sourceValue targetValue : Option Value}
    (hvalue :
      ExplicitOptionalValueRelation byteOrder target embedding
        sourceValue targetValue)
    (hsource :
      OptionalValueReferencesBelow sourceNext sourceValue)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (extra : HeapObject) :
    ExplicitOptionalValueRelation byteOrder
      (target.allocate extra).1 embedding.extend
      sourceValue targetValue := by
  cases hvalue with
  | none =>
      exact .none
  | some hrelation =>
      exact .some
        (hrelation.allocateBoth_old hsource htarget extra)

/-- Paired allocation transports every old task-state relation. -/
theorem ExplicitTaskStateRelation.allocateBoth_old
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    {sourceState targetState : TaskState}
    (hstate :
      ExplicitTaskStateRelation byteOrder target embedding
        sourceState targetState)
    (hsource : sourceState.ReferencesBelow sourceNext)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (extra : HeapObject) :
    ExplicitTaskStateRelation byteOrder
      (target.allocate extra).1 embedding.extend
      sourceState targetState := by
  cases hstate with
  | queued hclosure =>
      exact .queued
        (hclosure.allocateBoth_old hsource htarget extra)
  | @waiting sourceClosure targetClosure sourceDependency hclosure =>
      have hrelation :=
        ExplicitTaskStateRelation.waiting
          (byteOrder := byteOrder)
          (target := (target.allocate extra).1)
          (embedding := embedding.extend)
          (sourceDependency := sourceDependency)
          (hclosure :=
            hclosure.allocateBoth_old hsource.2 htarget extra)
      rw [embedding.extend_old hsource.1] at hrelation
      exact hrelation
  | promised =>
      exact .promised
  | running =>
      exact .running
  | deactivated =>
      exact .deactivated
  | finished hvalue =>
      exact .finished
        (hvalue.allocateBoth_old hsource htarget extra)

/-- Paired allocation transports every old payload relation. -/
theorem ExplicitPayloadRelation.allocateBoth_old
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    {sourcePayload targetPayload : Payload}
    (hpayload :
      ExplicitPayloadRelation byteOrder target embedding
        sourcePayload targetPayload)
    (hsource : sourcePayload.ReferencesBelow sourceNext)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (extra : HeapObject) :
    ExplicitPayloadRelation byteOrder
      (target.allocate extra).1 embedding.extend
      sourcePayload targetPayload := by
  cases hpayload with
  | constructor hfields =>
      exact .constructor
        (hfields.allocateBoth_old
          (by simpa [Payload.ReferencesBelow] using hsource)
          htarget extra)
  | @promise sourceTask =>
      have hsourceTask : sourceTask < sourceNext := by
        simpa [Payload.ReferencesBelow] using hsource
      have hrelation :=
        ExplicitPayloadRelation.promise
          (byteOrder := byteOrder)
          (target := (target.allocate extra).1)
          (embedding := embedding.extend)
          (sourceTask := sourceTask)
      rw [embedding.extend_old hsourceTask] at hrelation
      exact hrelation
  | closure hfixed =>
      exact .closure
        (hfixed.allocateBoth_old
          (by simpa [Payload.ReferencesBelow] using hsource)
          htarget extra)
  | array helements =>
      exact .array
        (helements.allocateBoth_old
          (by simpa [Payload.ReferencesBelow] using hsource)
          htarget extra)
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
        (hvalue.allocateBoth_old hsource.1 htarget extra)
        (hclosure.allocateBoth_old hsource.2 htarget extra)
  | task hstate =>
      exact .task
        (hstate.allocateBoth_old
          (by simpa [Payload.ReferencesBelow] using hsource)
          htarget extra)
  | ref hvalue =>
      exact .ref
        (hvalue.allocateBoth_old
          (by simpa [Payload.ReferencesBelow] using hsource)
          htarget extra)
  | external =>
      exact .external
  | reserved =>
      exact .reserved

/-- Paired allocation transports every old related heap object. -/
theorem ExplicitHeapObjectRelation.allocateBoth_old
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    {sourceObject targetObject : HeapObject}
    (hobject :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (hsource : sourceObject.ReferencesBelow sourceNext)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (extra : HeapObject) :
    ExplicitHeapObjectRelation byteOrder
      (target.allocate extra).1 embedding.extend
      sourceObject targetObject where
  header_eq := hobject.header_eq
  payload :=
    hobject.payload.allocateBoth_old hsource htarget extra

/-- `ExplicitObjectValuesRelation` moves from `target` and `earlier` to `target'` and an extension `later` of `earlier`,
when every heap object of `target` is still at its address in `target'`. -/
theorem ExplicitObjectValuesRelation.transport
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target target' : State}
    {earlier : AddressEmbedding sourceNext target.next}
    {later : AddressEmbedding sourceNext target'.next}
    {sourceValues targetValues : List Value}
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target earlier
        sourceValues targetValues)
    (hextends : earlier.Extends later)
    (hheap :
      ∀ address object,
        target.heap address = some object →
          target'.heap address = some object) :
    ExplicitObjectValuesRelation byteOrder target' later
      sourceValues targetValues := by
  induction hvalues with
  | nil =>
      exact .nil
  | cons hhead htail ih =>
      exact .cons (hhead.transport hextends hheap) ih

/-- `ExplicitOptionalValueRelation` moves from `target` and `earlier` to `target'` and an extension `later` of
`earlier`, when every heap object of `target` is still at its address in `target'`. -/
theorem ExplicitOptionalValueRelation.transport
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target target' : State}
    {earlier : AddressEmbedding sourceNext target.next}
    {later : AddressEmbedding sourceNext target'.next}
    {sourceValue targetValue : Option Value}
    (hvalue :
      ExplicitOptionalValueRelation byteOrder target earlier
        sourceValue targetValue)
    (hextends : earlier.Extends later)
    (hheap :
      ∀ address object,
        target.heap address = Option.some object →
          target'.heap address = Option.some object) :
    ExplicitOptionalValueRelation byteOrder target' later
      sourceValue targetValue := by
  cases hvalue with
  | none =>
      exact .none
  | some hrelation =>
      exact .some (hrelation.transport hextends hheap)

/-- `ExplicitTaskStateRelation` moves from `target` and `earlier` to `target'` and an extension `later` of `earlier`,
when every heap object of `target` is still at its address in `target'`. -/
theorem ExplicitTaskStateRelation.transport
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target target' : State}
    {earlier : AddressEmbedding sourceNext target.next}
    {later : AddressEmbedding sourceNext target'.next}
    {sourceState targetState : TaskState}
    (hstate :
      ExplicitTaskStateRelation byteOrder target earlier
        sourceState targetState)
    (hextends : earlier.Extends later)
    (hheap :
      ∀ address object,
        target.heap address = some object →
          target'.heap address = some object) :
    ExplicitTaskStateRelation byteOrder target' later
      sourceState targetState := by
  cases hstate with
  | queued hclosure =>
      exact .queued (hclosure.transport hextends hheap)
  | waiting hclosure =>
      simpa [hextends.toTarget_eq] using
        (ExplicitTaskStateRelation.waiting
          (embedding := later)
          (hclosure.transport hextends hheap))
  | promised =>
      exact .promised
  | running =>
      exact .running
  | deactivated =>
      exact .deactivated
  | finished hvalue =>
      exact .finished (hvalue.transport hextends hheap)

/-- `ExplicitPayloadRelation` moves from `target` and `earlier` to `target'` and an extension `later` of `earlier`, when
every heap object of `target` is still at its address in `target'`. -/
theorem ExplicitPayloadRelation.transport
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target target' : State}
    {earlier : AddressEmbedding sourceNext target.next}
    {later : AddressEmbedding sourceNext target'.next}
    {sourcePayload targetPayload : Payload}
    (hpayload :
      ExplicitPayloadRelation byteOrder target earlier
        sourcePayload targetPayload)
    (hextends : earlier.Extends later)
    (hheap :
      ∀ address object,
        target.heap address = some object →
          target'.heap address = some object) :
    ExplicitPayloadRelation byteOrder target' later
      sourcePayload targetPayload := by
  cases hpayload with
  | constructor hfields =>
      exact .constructor
        (hfields.transport hextends hheap)
  | @promise sourceTask =>
      simpa [hextends.toTarget_eq] using
        (ExplicitPayloadRelation.promise
          (byteOrder := byteOrder)
          (target := target')
          (embedding := later)
          (sourceTask := sourceTask))
  | closure hfixed =>
      exact .closure
        (hfixed.transport hextends hheap)
  | array helements =>
      exact .array
        (helements.transport hextends hheap)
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
        (hvalue.transport hextends hheap)
        (hclosure.transport hextends hheap)
  | task hstate =>
      exact .task
        (hstate.transport hextends hheap)
  | ref hvalue =>
      exact .ref
        (hvalue.transport hextends hheap)
  | external =>
      exact .external
  | reserved =>
      exact .reserved

/-- `ExplicitHeapObjectRelation` moves from `target` and `earlier` to `target'` and an extension `later` of `earlier`,
when every heap object of `target` is still at its address in `target'`. -/
theorem ExplicitHeapObjectRelation.transport
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target target' : State}
    {earlier : AddressEmbedding sourceNext target.next}
    {later : AddressEmbedding sourceNext target'.next}
    {sourceObject targetObject : HeapObject}
    (hobject :
      ExplicitHeapObjectRelation byteOrder target earlier
        sourceObject targetObject)
    (hextends : earlier.Extends later)
    (hheap :
      ∀ address object,
        target.heap address = some object →
          target'.heap address = some object) :
    ExplicitHeapObjectRelation byteOrder target' later
      sourceObject targetObject where
  header_eq := hobject.header_eq
  payload := hobject.payload.transport hextends hheap

/--
Every source heap object is represented at its embedded target address by an
exhaustively related runtime object.
-/
structure ExplicitHeapCorrespondence
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next) : Prop where
  relates :
    ∀ address sourceObject,
      source.heap address = some sourceObject →
      ∃ targetObject,
        target.heap (embedding.toTarget address) =
          some targetObject ∧
        ExplicitHeapObjectRelation byteOrder target embedding
          sourceObject targetObject

/-- Constructor objects with related fields are exhaustively related. -/
theorem ExplicitHeapObjectRelation.initialConstructor
    {byteOrder : ByteOrder}
    {sourceNext targetNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext targetNext}
    {info : CtorInfo}
    {sourceFields targetFields : List Value}
    (hfields :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceFields targetFields) :
    ExplicitHeapObjectRelation byteOrder target embedding
      (HeapObject.initialConstructor info sourceFields)
      (HeapObject.initialConstructor info targetFields) where
  header_eq := rfl
  payload := .constructor hfields

/--
Paired source and target allocation extends the exhaustive heap
correspondence by one related object.
-/
theorem ExplicitHeapCorrespondence.allocateBoth
    {byteOrder : ByteOrder}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {sourceObject targetObject : HeapObject}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hobjects :
      ExplicitHeapObjectRelation byteOrder
        (target.allocate targetObject).1 embedding.extend
        sourceObject targetObject) :
    ExplicitHeapCorrespondence byteOrder
      (source.allocate sourceObject).1
      (target.allocate targetObject).1
      embedding.extend := by
  constructor
  intro address candidate hlookup
  by_cases hnew : address = source.next
  · subst address
    have hcand : candidate = sourceObject := by
      apply Option.some.inj
      simpa [State.allocate] using hlookup.symm
    subst candidate
    exact
      ⟨targetObject,
        by simp [AddressEmbedding.extend, State.allocate],
        hobjects⟩
  · have hold :
        source.heap address = some candidate := by
      simpa [State.allocate, Heap.insert, hnew] using hlookup
    obtain ⟨mappedObject, hmapped, hrelation⟩ :=
      hcorrespondence.relates address candidate hold
    have hsourceAddress :=
      hsourceBelow address candidate hold
    have hmappedBelow :=
      embedding.maps_below hsourceAddress
    have htargetOld :
        embedding.toTarget address ≠ target.next :=
      Nat.ne_of_lt hmappedBelow
    exact
      ⟨mappedObject,
        by
          rw [embedding.extend_old hsourceAddress]
          exact
            (State.allocate_preserves_lookup
              target targetObject
              (embedding.toTarget address) htargetOld).trans
              hmapped,
        hrelation.allocateBoth_old
          (hsourceClosed address candidate hold)
          htarget targetObject⟩

/--
Checked result of allocating corresponding source and target constructor
objects.

The source may still contain direct scalar fields. The target constructor has
only object-valued fields, and the fresh source address is mapped to the fresh
target address.
-/
structure ExplicitConstructorAllocationSimulation
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (info : CtorInfo)
    (sourceFields targetFields : List Value) : Prop where
  sourceHeapBelowNext :
    (source.allocateConstructor info sourceFields).1.HeapBelowNext
  sourceHeapClosed :
    (source.allocateConstructor info sourceFields).1.HeapClosed
  targetWellFormed :
    (target.allocateConstructor info targetFields).1.WellFormed
      RuntimeLimits.lean64
  heapCorrespondence :
    ExplicitHeapCorrespondence byteOrder
      (source.allocateConstructor info sourceFields).1
      (target.allocateConstructor info targetFields).1
      embedding.extend
  resultRelation :
    ExplicitValueRelation byteOrder
      (target.allocateConstructor info targetFields).1
      embedding.extend ImpureType.tobject
      (source.allocateConstructor info sourceFields).2
      (target.allocateConstructor info targetFields).2

/--
Corresponding constructor allocations preserve the complete source-to-target
heap invariant and relate the two fresh constructor pointers.
-/
theorem ExplicitHeapCorrespondence.allocateConstructors
    {byteOrder : ByteOrder}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {info : CtorInfo}
    {sourceFields targetFields : List Value}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hready :
      CtorReady RuntimeLimits.lean64 info)
    (hsourceSize :
      sourceFields.length = info.size)
    (hsourceFields :
      ValuesReferenceBelow source.next sourceFields)
    (hfields :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceFields targetFields) :
    ExplicitConstructorAllocationSimulation byteOrder
      source target embedding info sourceFields targetFields := by
  let sourceObject :=
    HeapObject.initialConstructor info sourceFields
  let targetObject :=
    HeapObject.initialConstructor info targetFields
  have htargetSize :
      targetFields.length = info.size := by
    exact hfields.length_eq.symm.trans hsourceSize
  have htargetObjects :
      allObjectValues targetFields :=
    hfields.target_allObjectValues
  have hsourceObject :
      sourceObject.ReferencesBelow (source.next + 1) := by
    simpa [sourceObject, HeapObject.ReferencesBelow,
      HeapObject.initialConstructor, Payload.ReferencesBelow] using
      ValuesReferenceBelow.mono hsourceFields
        (Nat.le_succ source.next)
  have htargetObject :
      targetObject.Valid RuntimeLimits.lean64 := by
    exact HeapObject.initialConstructor_valid
      hready htargetSize htargetObjects
  have hfields' :
      ExplicitObjectValuesRelation byteOrder
        (target.allocate targetObject).1 embedding.extend
        sourceFields targetFields :=
    hfields.allocateBoth_old hsourceFields htarget targetObject
  have hobjects :
      ExplicitHeapObjectRelation byteOrder
        (target.allocate targetObject).1 embedding.extend
        sourceObject targetObject :=
    ExplicitHeapObjectRelation.initialConstructor hfields'
  refine {
    sourceHeapBelowNext := ?_
    sourceHeapClosed := ?_
    targetWellFormed := ?_
    heapCorrespondence := ?_
    resultRelation := ?_
  }
  · simpa [State.allocateConstructor, sourceObject] using
      source.allocate_heapBelowNext sourceObject hsourceBelow
  · simpa [State.allocateConstructor, sourceObject] using
      hsourceClosed.allocate hsourceObject
  · simpa [State.allocateConstructor, targetObject] using
      target.allocate_wellFormed targetObject htarget htargetObject
  · simpa [State.allocateConstructor, sourceObject, targetObject] using
      hcorrespondence.allocateBoth hsourceBelow hsourceClosed
        htarget hobjects
  · change
      ExplicitValueRelation byteOrder
        (target.allocate targetObject).1 embedding.extend
        ImpureType.tobject
        (.heap source.next) (.heap target.next)
    simpa using
      (ExplicitValueRelation.heap
        (byteOrder := byteOrder)
        (target := (target.allocate targetObject).1)
        (embedding := embedding.extend)
        (targetType := ImpureType.tobject)
        source.next)

/--
A constructor with no runtime field (`info.isScalar = true`) takes the same step in the source
and the transformed program: on evaluated arguments, both `let`s keep their states and yield the
boxed scalar `.tagged info.cidx`, which the value relation relates to itself at `tobject`.
-/
theorem ExplicitArgsPlan.scalarConstructorLetSimulation
    {primitives : Primitives}
    {source target : State}
    {sourceNext targetNext : Address}
    {embedding : AddressEmbedding sourceNext targetNext}
    {info : CtorInfo}
    {arguments : ExplicitArgsPlan}
    {sourceType targetType : Expr}
    {sourceFields targetFields : List Value}
    (hsourceArgs :
      EvalArgs (model primitives.withConcreteBoxing) source
        arguments.sourceArgs sourceFields)
    (htargetArgs :
      EvalArgs (model primitives.withConcreteBoxing) target
        arguments.outputArgs targetFields)
    (scalar : info.isScalar = true) :
    EvalLet (model primitives.withConcreteBoxing) source sourceType
        (.ctor info arguments.sourceArgs.toArray) source (.tagged info.cidx) ∧
      EvalLet (model primitives.withConcreteBoxing) target targetType
        (.ctor info arguments.outputArgs.toArray) target (.tagged info.cidx) ∧
      ExplicitValueRelation primitives.byteOrder target embedding ImpureType.tobject
        (.tagged info.cidx) (.tagged info.cidx) := by
  refine ⟨?_, ?_, .tagged info.cidx⟩
  · apply EvalLet.constructor
    · simpa using hsourceArgs
    · exact (ConstructorAllocation.scalar_iff scalar).mpr ⟨rfl, rfl⟩
  · apply EvalLet.constructor
    · simpa using htargetArgs
    · exact (ConstructorAllocation.scalar_iff scalar).mpr ⟨rfl, rfl⟩

/--
An exact target heap extension preserves the exhaustive runtime-object
correspondence.
-/
theorem ExplicitHeapCorrespondence.transportTarget
    {byteOrder : ByteOrder}
    {source target target' : State}
    {earlier : AddressEmbedding source.next target.next}
    {later : AddressEmbedding source.next target'.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target earlier)
    (hextends : earlier.Extends later)
    (hheap :
      ∀ address object,
        target.heap address = some object →
          target'.heap address = some object) :
    ExplicitHeapCorrespondence byteOrder source target' later := by
  constructor
  intro address sourceObject hsource
  obtain ⟨targetObject, htarget, hobject⟩ :=
    hcorrespondence.relates address sourceObject hsource
  exact
    ⟨targetObject,
      by
        simpa [hextends.toTarget_eq address] using
          hheap _ _ htarget,
      hobject.transport hextends hheap⟩

/-- A local write does not change the source heap frontier invariant. -/
theorem State.HeapBelowNext.write
    {state : State}
    (hstate : state.HeapBelowNext)
    (fvarId : FVarId) (value : Value) :
    (state.write fvarId value).HeapBelowNext := by
  change state.HeapBelowNext
  exact hstate

/-- A local write does not change source-heap pointer closure. -/
theorem State.HeapClosed.write
    {state : State}
    (hstate : state.HeapClosed)
    (fvarId : FVarId) (value : Value) :
    (state.write fvarId value).HeapClosed := by
  change state.HeapClosed
  exact hstate

/-- Paired local writes preserve the exhaustive heap correspondence. -/
theorem ExplicitHeapCorrespondence.writePair
    {byteOrder : ByteOrder}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (sourceId targetId : FVarId)
    (sourceValue targetValue : Value) :
    ExplicitHeapCorrespondence byteOrder
      (source.write sourceId sourceValue)
      (target.write targetId targetValue)
      embedding := by
  have htargetWritten :
      ExplicitHeapCorrespondence byteOrder source
        (target.write targetId targetValue) embedding :=
    hcorrespondence.transportTarget
      (AddressEmbedding.Extends.refl embedding)
      (by
        intro address object hlookup
        simpa [State.write] using hlookup)
  constructor
  intro address sourceObject hlookup
  exact htargetWritten.relates address sourceObject
    (by simpa [State.write] using hlookup)

/-- A target-only local write preserves the exhaustive heap correspondence. -/
theorem ExplicitHeapCorrespondence.writeTarget
    {byteOrder : ByteOrder}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (targetId : FVarId) (targetValue : Value) :
    ExplicitHeapCorrespondence byteOrder source
      (target.write targetId targetValue) embedding :=
  hcorrespondence.transportTarget
    (AddressEmbedding.Extends.refl embedding)
    (by
      intro address object hlookup
      simpa [State.write] using hlookup)

end Runtime

end LeanCodegen
