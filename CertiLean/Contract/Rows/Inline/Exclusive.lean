/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Inline.Objects
import CertiLean.Contract.Rows.Inline.UpdateBodies

/-!
# The claim of `isExclusiveUnsafe`

`lean_is_exclusive_obj` tells whether an object has one owner: a scalar object always has, and a
heap object has when its count is 1 and it belongs to one thread. The function is `unsafe opaque` in
Lean, because equal values can have different counts, so the claim says what the C function returns
for the count of the source object and nothing about a Lean definition.
-/

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Statement)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (signedIntType boolType uint8Type)
open ObjectBody (object var t1 t2 returned testScalar object_same)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- `lean_is_exclusive_obj` (lean.h:791-797)
```c
static inline uint8_t lean_is_exclusive_obj(lean_object * o) {
    if (lean_is_scalar(o)) {
        return 1;
    } else {
        return lean_is_exclusive(o);
    }
}
``` -/
def ObjectBody.isExclusiveObj : Clight.Function where
  returnType := uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "o", object)]
  variables := []
  temporaries := [(t2, boolType), (t1, uint8Type)]
  body :=
    .sequence (Statement.makeSeq [testScalar t1 (var "o" object)]) <|
    .ifThenElse (.tempVariable t1 uint8Type) (returned [] (.constInt 1 signedIntType))
      (returned [⟨t2, exclusiveNames.isExclusive,
          GeneratedMain.DataRuntimeHeaderClight.isExclusiveFunction exclusiveNames,
          [var "o" object]⟩] (.tempVariable t2 boolType))

/-- `lean_is_exclusive_obj`. -/
def isExclusiveObj : Code where
  symbol := "lean_is_exclusive_obj"
  function := ObjectBody.isExclusiveObj
  callees := Inline.isScalar :: isExclusive
  fields := [countField]
  dropped := [true]

/-- Whether an object with the count has one owner. -/
def _root_.CertiLean.Runtime.RefCount.exclusive : CertiLean.Runtime.RefCount → Bool
  | .singleThreaded 1 => true
  | _ => false

/-- The word 1 encodes the count of an object with one owner and no other count. -/
theorem exclusive_of_encodes {references : CertiLean.Runtime.RefCount} {rc : Int32}
    (encodes : references.Encodes rc) : (rc.toUInt32 == 1) = references.exclusive := by
  have same : (rc.toUInt32 == 1) = decide (rc.toInt = 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro word
      obtain ⟨bits⟩ := rc
      obtain rfl : bits = 1 := word
      rfl
    · intro number
      obtain rfl : rc = 1 := Int32.toInt_inj.mp number
      rfl
  rw [same]
  cases references with
  | uncounted => cases encodes; rfl
  | singleThreaded n =>
    obtain ⟨-, number⟩ := encodes
    rw [number]
    match n with
    | 0 | 1 => rfl
    | n + 2 => exact decide_eq_false (by omega)
  | multiThreaded n =>
    obtain ⟨positive, -, number⟩ := encodes
    exact decide_eq_false (by omega)
  | stuck =>
    refine decide_eq_false fun number => ?_
    obtain rfl : rc = 1 := Int32.toInt_inj.mp number
    exact absurd (show CertiLean.Runtime.RcModel.isDropStopped 1 = true from encodes) (by decide)

/-- **`lean_is_exclusive_obj`** returns 1 on a scalar object. -/
theorem isExclusiveObj_tagged {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} (within : isExclusiveObj.In program)
    (layer : IsScalarRuntimeLayer.Includes runtime) {w : UInt64} (odd : w % 2 = 1) :
    Reads program runtime memory ObjectBody.isExclusiveObj [.long w] (.int 1) :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, layer.call (.tagged odd)⟩) <| .next <|
    .ifThenElse true (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .next <| .return (.int 1 _) fun _ => rfl

/-- **`lean_is_exclusive_obj`** returns whether the count of a heap object is 1. -/
theorem isExclusiveObj_heap {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} (within : isExclusiveObj.In program)
    (layer : IsScalarRuntimeLayer.Includes runtime) {block : Block}
    (valid : memory.validBlock block) {count : UInt32}
    (load : memory.load .int32 block ((0 : Nat) : Int) = some (.int count)) :
    Reads program runtime memory ObjectBody.isExclusiveObj [.pointer block Offset.zero]
      (Scalar.valueOfBool (count == 1)) :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, layer.call (.heap (by decide))⟩) <| .next <|
    .ifThenElse false (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.tail _ (.tail _ (.head _)))),
        by decide +kernel⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      (isExclusive_reads within.nodup (fun _ member => within.callee (.tail _ member))
        (within.offsets _ (.head _)) valid load) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => by cases count == 1 <;> rfl

/-- The calls of `isExclusiveUnsafe`, with the type argument `t`: a scalar object is exclusive, and
an object of the heap is when it has one owner. -/
def IsExclusive : Step := fun arguments state finalState result =>
  ∃ t v, arguments = [t, v] ∧ finalState = state ∧
    ((∃ n, v = .tagged n ∧ result = .scalar (.uint8 1)) ∨
      ∃ a o, v = .heap a ∧ state.heap a = some o ∧
        result = .scalar (.uint8 o.header.references.exclusive.toUInt8))

/-- **`lean_is_exclusive_obj` implements `isExclusiveUnsafe`.** -/
@[inline_row isExclusiveUnsafe]
theorem isExclusiveObj_refines :
    Refines (.given ``isExclusiveUnsafe IsExclusive) Objects isExclusiveObj :=
  refines_of_reads objects_keep (fun ⟨_, _, _, same, _⟩ => same)
    (by
      rintro program runtime ids ghost within data - _ state _ _ ⟨t, v, rfl, -, call⟩ reserved
        allocation memory values relation tied related
      rcases call with ⟨n, rfl, rfl⟩ | ⟨a, o, rfl, found, rfl⟩
      · obtain ⟨_, rfl, none⟩ := tagged_argument related
        cases none
        exact ⟨_, isExclusiveObj_tagged within data.isScalar (taggedWord_mod_two n), .uint8 _,
          trivial⟩
      · obtain ⟨_, rfl, none⟩ := heap_argument related
        cases none
        obtain ⟨⟨rc, count, encodes⟩, -⟩ := tied.2 trivial a o found
        have reads := isExclusiveObj_heap (runtime := runtime) within data.isScalar
          (relation.heapBlockValid found) count
        rw [exclusive_of_encodes encodes] at reads
        refine ⟨_, reads, ?_, trivial⟩
        cases o.header.references.exclusive <;> exact .uint8 _)
    (by simp [isExclusiveObj])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0], _, _, ⟨_, _, rfl, rfl, .inr ⟨0, _, rfl, rfl, rfl⟩⟩, by passes⟩)

end CertiLean.Tactic.Header.Inline
