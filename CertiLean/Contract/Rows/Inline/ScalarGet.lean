/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.ScalarArrays

public import CertiLean.Contract.Rows.Inline.ScalarArrays

import all Init.Data.FloatArray.Basic

/-!
# The claims of the checked reads of scalar arrays

`lean_byte_array_get` and `lean_float_array_get` take any natural number as the index and return 0
when it is not one of the array. The body tests whether the index is a scalar object, compares it
with the size of the array and calls the unchecked read.

* `function`: the body at both element types.
* `refines`: it implements the read with the default 0 (`GetOrZero`), at every array of fewer than
  `2 ^ 63` elements and every natural number. A big number is not an index of such an array.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ScalarGet

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Clight (Expr CType Statement)
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (signedIntType uint8Type float64Type)
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ByteArrayCall (PayloadTie)
open ObjectBody (Shape Called defined element object size scalarUget scalarUgetName var t1 t2 t3 t4
  t5 object_same size_same)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- All element types. -/
def all : List ScalarKind := [.byte, .float]

/-- The type of `c ? e : 0` for an element `e`. -/
def conditional : ScalarKind → CType
  | .byte => signedIntType
  | .float => float64Type

/-- `0` or `0.0`. -/
def zeroConstant : ScalarKind → Expr
  | .byte => .constInt 0 signedIntType
  | .float => .constFloat 0 float64Type

/-- The element 0. -/
def zero : (kind : ScalarKind) → kind.Element
  | .byte => (0 : UInt8)
  | .float => (0 : UInt64)

/-- The end `_t'3 = (type)e` of a branch of the conditional expression. -/
def choose (kind : ScalarKind) (e : Expr) : Statement :=
  .setTemp t3 (.cast e (conditional kind))

/-- The body of `lean_byte_array_get` (lean.h:1325-1333)
```c
static inline uint8_t lean_byte_array_get(b_lean_obj_arg a, b_lean_obj_arg i) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        return idx < lean_sarray_size(a) ? lean_byte_array_uget(a, idx) : 0;
    } else {
        return 0;
    }
}
```
and of `lean_float_array_get` (lean.h:1394-1402), which returns a `double` and `0.0`. -/
def function (kind : ScalarKind) : Clight.Function where
  returnType := element kind
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object), (cName "i", object)]
  variables := [(cName "idx", size)]
  temporaries := [(t5, uint8Type), (t4, element kind), (t3, conditional kind), (t2, size),
    (t1, size)]
  body :=
    .sequence (Statement.makeSeq [
        .call (some t5) (.variable Inline.isScalar.1
          (.function [object] uint8Type Clight.defaultCallingConvention)) [var "i" object]])
      (.ifThenElse (.tempVariable t5 uint8Type)
        (.sequence
          (.sequence
            (Statement.makeSeq [(Called.mk t1 Inline.unbox.1 ObjectBody.unbox
              [var "i" object]).statement])
            (.assign (var "idx" size) (.tempVariable t1 size)))
          (.sequence
            (Statement.makeSeq [
              (Called.mk t2 (cName "lean_sarray_size") (Shape.sarray.word "m_size")
                [var "a" object]).statement,
              .ifThenElse (.binary .less (var "idx" size) (.tempVariable t2 size) signedIntType)
                (Statement.makeSeq [
                  (Called.mk t4 (cName (scalarUgetName kind)) (scalarUget kind)
                    [var "a" object, var "idx" size]).statement,
                  choose kind (.tempVariable t4 (element kind))])
                (Statement.makeSeq [choose kind (zeroConstant kind)])])
            (.return (some (.tempVariable t3 (conditional kind))))))
        (.sequence (Statement.makeSeq []) (.return (some (zeroConstant kind)))))

section Reads

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}

/-- An element keeps its value in the type of the conditional expression. -/
theorem choose_casts (kind : ScalarKind) (x : kind.Element) (m : Memory.State) :
    (clightModel program runtime).cast (kind.value x) (element kind) (conditional kind) m =
      some (kind.value x) := by
  cases kind <;> rfl

/-- And at the return. -/
theorem return_casts (kind : ScalarKind) (x : kind.Element) (m : Memory.State) :
    (clightModel program runtime).cast (kind.value x) (conditional kind) (element kind) m =
      some (kind.value x) := by
  cases kind with
  | byte => exact congrArg (fun w => some (Value.int w)) (Contract.cast_uint8 x)
  | float => rfl

/-- At a scalar index the function returns the element, or 0 past the end. -/
theorem reads_scalar {kind : ScalarKind} (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (sized : ScalarArray.sizeWord ∈ program.input.definitions)
    (gets : defined (scalarUgetName kind) (scalarUget kind) ∈ program.input.definitions)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {block : Block} {i : Nat}
    {xs : List kind.Element} (small : i < Source.Model.bound)
    (few : xs.length < Source.Model.bound)
    (length : Reads program runtime memory (Shape.sarray.word "m_size")
      [.pointer block Offset.zero] (.long (UInt64.ofNat xs.length)))
    (read : ∀ x, xs[i]? = some x → Reads program runtime memory (scalarUget kind)
      [.pointer block Offset.zero, .long (UInt64.ofNat i)] (kind.value x)) :
    Reads program runtime memory (function kind)
      [.pointer block Offset.zero, .long (taggedWord i)]
      (kind.value (xs[i]?.getD (zero kind))) := by
  refine .of_body (by cases kind <;> decide +kernel) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, by cases kind <;> decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, isScalar.call (.tagged (MpzGhost.taggedWord_odd small))⟩) <| .next <|
    .ifThenElse true (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, by cases kind <;> decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (ObjectBody.unbox_reads small) <| .next <|
    .assign (.tail _ (.tail _ (.head _))) (.long _ _) (.temporary (ite_eq_left rfl))
      (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, sized, by cases kind <;> decide +kernel⟩
      (.cons (.other (by decide +kernel) (.first object_same)) (fun _ => rfl) .nil) length <|
    .next <|
    .ifThenElse (decide (i < xs.length))
      (.binary (.assigned size_same) (.temporary (ite_eq_left rfl)) (ObjectBody.less_words
        (Nat.lt_trans small (by decide)) (Nat.lt_trans few (by decide))))
      (fun _ => by cases decide (i < xs.length) <;> rfl) ?_
  by_cases inside : i < xs.length
  · have at_i : xs[i]? = some xs[i] := List.getElem?_eq_getElem inside
    rw [decide_eq_true inside, at_i]
    exact .sequence <| .sequence <| .next <|
      .call ⟨nodup, gets, by cases kind <;> decide +kernel⟩
        (.cons (.other (by decide +kernel) (.first object_same)) (fun _ => rfl)
          (.cons (.assigned size_same) (fun _ => rfl) .nil)) (read _ at_i) <| .next <|
      .setTemp (.cast (.temporary (ite_eq_left rfl)) (choose_casts kind _)) <| .next <|
      .return (.temporary (ite_eq_left rfl)) (return_casts kind _)
  · rw [decide_eq_false inside, List.getElem?_eq_none (Nat.not_lt.mp inside)]
    exact .sequence <| .next <|
      .setTemp (.cast (v := kind.value (zero kind)) (u := kind.value (zero kind))
        (fun _ _ => by cases kind <;> rfl) fun _ => by cases kind <;> rfl) <| .next <|
      .return (.temporary (ite_eq_left rfl)) (return_casts kind _)

/-- At an index that is an object, a big number, the function returns 0. -/
theorem reads_heap {kind : ScalarKind} (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {block other : Block} :
    Reads program runtime memory (function kind)
      [.pointer block Offset.zero, .pointer other Offset.zero] (kind.value (zero kind)) :=
  .of_body (by cases kind <;> decide +kernel) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, by cases kind <;> decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, isScalar.call (.heap (by decide))⟩) <| .next <|
    .ifThenElse false (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .next <|
    .return (u := kind.value (zero kind)) (fun _ _ => by cases kind <;> rfl)
      fun _ => by cases kind <;> rfl

end Reads

/-- `lean_byte_array_get` and `lean_float_array_get`. -/
def code (kind : ScalarKind) : Code where
  symbol := match kind with
    | .byte => "lean_byte_array_get"
    | .float => "lean_float_array_get"
  function := function kind
  callees := Inline.isScalar :: Inline.unbox :: ScalarArray.sizeWord ::
    defined (scalarUgetName kind) (scalarUget kind) :: ScalarArray.pointers kind
  fields := [ScalarArray.sizeField, ScalarArray.dataField]

/-- The externs. -/
def name : ScalarKind → Lean.Name
  | .byte => ``ByteArray.get!
  | .float => ``FloatArray.get!

/-- The calls of the externs. -/
def calls : ScalarKind → Step
  | .byte => .calls ByteArray.get!
  | .float => .calls FloatArray.get!

/-- The calls of `get!`: an array of fewer than `2 ^ 63` elements and a natural number, with the
element at the number, or 0 when the array has none. -/
def GetOrZero (kind : ScalarKind) : Step := fun arguments state finalState result =>
  ∃ a o n c bytes i index, arguments = [.heap a, index] ∧ state.heap a = some o ∧
    o.payload = .scalarArray kind.width n c bytes ∧ n < Source.Model.bound ∧
    Source.Model.NatRep state i index ∧ finalState = state ∧
    result = .scalar (kind.scalar ((kind.elements bytes)[i]?.getD (zero kind)))

/-- These calls are calls of `ByteArray.get!` and `FloatArray.get!`. -/
theorem GetOrZero.within (kind : ScalarKind) : (GetOrZero kind).Within (calls kind) := by
  rintro _ _ _ _ wellFormed ⟨a, o, n, c, bytes, i, index, rfl, found, payload, -, is, -, rfl⟩
  obtain ⟨-, array⟩ := exists_scalars kind wellFormed found payload
  cases kind with
  | byte =>
    refine ⟨⟨_⟩, _, _, rfl, array, i, index, _, rfl, .inr is, rfl, ?_⟩
    simp only [Represents.Returns, Word.source, ByteArray.get!, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
    cases (ScalarKind.byte.elements bytes)[i]? <;> rfl
  | float =>
    refine ⟨⟨_⟩, _, _, rfl, array, i, index, _, rfl, .inr is, rfl, _, rfl, ?_⟩
    simp only [FloatArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      List.getElem?_toArray, List.getElem?_map]
    cases (ScalarKind.float.elements bytes)[i]?
    · decide +kernel
    · rfl

/-- **`lean_byte_array_get` and `lean_float_array_get` implement the read with the default 0.** -/
@[inline_family all name]
theorem refines (kind : ScalarKind) :
    Refines (.of (calls kind) (GetOrZero kind) (GetOrZero.within kind)) (Scalars kind)
      (code kind) :=
  refines_of_reads (PayloadTie.keepsPreserveTarget (ScalarArrayCall.held_agrees kind))
    (fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, same, _⟩ => same)
    (by
      rintro program runtime ids ghost within data - _ state _ _ ⟨a, o, n, c, bytes, i, index, rfl,
        found, payload, few, represents, rfl, rfl⟩ reserved allocation memory values relation tied
        related
      have scalar (x : kind.Element) : allocation.ValueRelation (.scalar (kind.scalar x))
          (kind.value x) := by
        cases kind
        · exact ⟨.uint8 _, trivial⟩
        · exact ⟨.floatBits _, trivial⟩
      cases related with
      | cons head rest =>
        cases rest with
        | cons second rest =>
          cases rest
          obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
          have holds := tied a o found n c bytes payload
          have valid := relation.sourceWellFormed.validObjects a o found
          rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
          have length := ScalarKind.length valid.2.2.2.2.2
          have live := relation.heapBlockValid found
          rcases represents with ⟨small, rfl⟩ | ⟨large, b, big, rfl, -, -⟩
          · obtain ⟨representation, -⟩ := second
            cases representation
            refine ⟨_, reads_scalar within.nodup (within.callee (.head _))
              (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.head _))))
              (within.callee (.tail _ (.tail _ (.tail _ (.head _))))) data.isScalar small
              (length ▸ few) ?_ ?_, scalar _⟩
            · obtain ⟨_, same, _, load, _⟩ := id holds
              cases same
              exact Shape.sarray.word_reads within.nodup
                (within.callee (.tail _ (.tail _ (.tail _ (.tail _
                  (by cases kind <;> exact .head _)))))) (within.offsets _ (.head _))
                (by decide +kernel) live load
            · exact fun x at_i => ScalarArray.uget_reads within.nodup
                (fun _ member => within.callee (.tail _ (.tail _ (.tail _ (.tail _ member)))))
                (within.offsets _ (.tail _ (.head _))) live holds at_i
          · obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp second
            rw [List.getElem?_eq_none (by omega)]
            exact ⟨_, reads_heap within.nodup (within.callee (.head _)) data.isScalar, scalar _⟩)
    (by simp [code])
    (Sample.covers (by cases kind <;> decide +kernel) (by cases kind <;> decide +kernel)
      (Sample.held kind) (by
        cases kind
        · exact ⟨[.heap 1, .tagged 0], _, _, ⟨1, _, _, _, _, 0, _, rfl, rfl, rfl, by decide,
            Sample.natZero, rfl, rfl⟩, by passes⟩
        · exact ⟨[.heap 2, .tagged 0], _, _, ⟨2, _, _, _, _, 0, _, rfl, rfl, rfl, by decide,
            Sample.natZero, rfl, rfl⟩, by passes⟩))

end CertiLean.Tactic.Header.Inline.ScalarGet
