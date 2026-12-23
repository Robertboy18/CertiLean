/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.Allocate
import CertiLean.Tactic.Header.Inline.ColdTests

/-!
# The functions of `lean.h` that make objects

CompCert 3.18 Clight of the `static inline` functions of `lean.h` (Lean 4.37.0) that take the memory
of a new object from an allocator of the runtime library and set its header and the two words after
it, and what their calls return:

* `mulChecked`, `addChecked`, `align`: the arithmetic of the sizes.
* `setHeader`: `lean_set_st_header`, the header of an object with one owner.
* `Made`: the three structures with two words after the header, `lean_array_object`,
  `lean_sarray_object` and `lean_thunk_object`. `Made.construct` is the end that their functions
  share, and `Made.finish_runs` what it does.
* `allocArray`, `allocScalars`, `emptyWith`, `thunkPure`: `lean_alloc_array`, `lean_alloc_sarray`,
  the functions `lean_mk_empty_*` over them, and `lean_thunk_pure`.
* `New`: the result of a call, a pointer to an object in a block that the caller does not have.

The allocators are functions of the runtime library without a body in the header. The theorems are
over their contracts, `Contract.allocObjectEntry` and `Contract.allocSmallObjectEntry`, for every
value `left` of the bytes that an allocator does not write: the header of the new object does not
depend on them (`headerWord_allocated`). `allocSmall_returned` is about the sizes up to 1024, so not
about the branch that calls `mi_malloc`. CompCert does not define `__GNUC__`, so the checked
operations are those of the `#else` branches.
-/

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open Contract (Room Cell)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The bit field `m_tag` of `lean_object`: 8 bits from bit 24 of the word at byte 4. -/
def tagField : Field where
  struct := cName "lean_object"
  name := cName "m_tag"
  offset := 4
  bits := .bits .i32 .unsigned 24 8

/-! ## The bodies -/

namespace ObjectBody

open CertiLean.EmitC.ScalarClight (signedIntType boolType uint32Type)
open CertiLean.CompCert.V318.Clight (Expr CType Statement noAttr)

/-- `SIZE_MAX`. -/
def sizeMax : Expr := .constLong (UInt64.ofNat (2 ^ 64 - 1)) size

/-- `name(arguments);` for a function of the runtime library that stops the program. -/
def panics (name : String) (parameters : List CType) (arguments : List Expr) : Statement :=
  Statement.makeSeq [.call none (.variable (cName name)
    (.function parameters .void Clight.defaultCallingConvention)) arguments]

/-- `size_t lean_usize_mul_checked(size_t a, size_t b) {
if (a != 0 && b > SIZE_MAX / a) lean_internal_panic_overflow(); return a * b; }`. -/
def mulChecked : Clight.Function where
  returnType := size
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", size), (cName "b", size)]
  variables := []
  temporaries := [(t1, signedIntType)]
  body :=
    .sequence (.sequence (Statement.makeSeq [.ifThenElse
          (.binary .notEqual (var "a" size) (.constInt 0 signedIntType) signedIntType)
          (Statement.makeSeq [.setTemp t1 (.cast (.binary .greater (var "b" size)
            (.binary .div sizeMax (var "a" size) size) signedIntType) boolType)])
          (.setTemp t1 (.constInt 0 signedIntType))])
        (.ifThenElse (.tempVariable t1 signedIntType) (panics "lean_internal_panic_overflow" [] [])
          .skip)) <|
      returned [] (.binary .mul (var "a" size) (var "b" size) size)

/-- `size_t lean_usize_add_checked(size_t a, size_t b) {
if (a > SIZE_MAX - b) lean_internal_panic_overflow(); return a + b; }`. -/
def addChecked : Clight.Function where
  returnType := size
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", size), (cName "b", size)]
  variables := []
  temporaries := []
  body :=
    .sequence (branch [] (.binary .greater (var "a" size)
        (.binary .sub sizeMax (var "b" size) size) signedIntType)
        (panics "lean_internal_panic_overflow" [] []) .skip) <|
      returned [] (.binary .add (var "a" size) (var "b" size) size)

/-- The field `field` of the `lean_object` that `e` points to, which C reads as an `int`. -/
def header (e : Expr) (field : Field) : Expr :=
  .field (.dereference e (.struct field.struct noAttr)) field.name signedIntType

/-- `void lean_internal_set_rc(lean_object * o, int rc) { o->m_rc = rc; }`. -/
def setCount : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "o", object), (cName "rc", signedIntType)]
  variables := []
  temporaries := []
  body := store [] (header (var "o" object) countField) (var "rc" signedIntType)

/-- `lean_set_st_header` (lean.h:820-828), with `LEAN_MIMALLOC`
```c
static inline void lean_set_st_header(lean_object * o, unsigned tag, unsigned other) {
    lean_internal_set_rc(o, 1);
    o->m_tag      = tag;
    o->m_other    = other;
}
``` -/
def setHeader : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "o", object), (cName "tag", uint32Type), (cName "other", uint32Type)]
  variables := []
  temporaries := []
  body :=
    .sequence (Statement.makeSeq [.call none (.variable (cName "lean_internal_set_rc")
      (ClightSemantics.functionType setCount)) [var "o" object, .constInt 1 signedIntType]]) <|
    .sequence (store [] (header (var "o" object) tagField) (var "tag" uint32Type)) <|
    store [] (header (var "o" object) otherField) (var "other" uint32Type)

/-- The structures with two words after the header: `lean_array_object`, `lean_sarray_object` and
`lean_thunk_object`. -/
inductive Made
  | array
  | scalars
  | thunk

namespace Made

/-- The name of the structure. -/
def struct : Made → String
  | .array => "lean_array_object"
  | .scalars => "lean_sarray_object"
  | .thunk => "lean_thunk_object"

/-- `LeanArray`, `LeanScalarArray` and `LeanThunk`. -/
def tag : Made → UInt32
  | .array => 246
  | .scalars => 248
  | .thunk => 251

/-- The name of the first word. -/
def first : Made → String
  | .array | .scalars => "m_size"
  | .thunk => "m_value"

/-- The name of the second word. -/
def second : Made → String
  | .array | .scalars => "m_capacity"
  | .thunk => "m_closure"

/-- The type of the two words. -/
def word : Made → CType
  | .array | .scalars => size
  | .thunk => object

/-- The structure. -/
def type (made : Made) : CType := .struct (cName made.struct) noAttr

/-- A pointer to the structure. -/
def pointer (made : Made) : CType := .pointer made.type noAttr

/-- The word `name` of `o`. -/
def member (made : Made) (name : String) : Expr :=
  .field (.dereference (var "o" made.pointer) made.type) (cName name) made.word

/-- `lean_set_st_header((lean_object*)o, tag, other); o->first = a; o->second = b;
return (lean_object*)o;`. -/
def finish (made : Made) (other a b : Expr) : Statement :=
  .sequence (Statement.makeSeq [.call none (.variable (cName "lean_set_st_header")
    (ClightSemantics.functionType setHeader))
    [.cast (var "o" made.pointer) object, .constInt made.tag signedIntType, other]]) <|
  .sequence (store [] (made.member made.first) a) <|
  .sequence (store [] (made.member made.second) b) <|
  returned [] (.cast (var "o" made.pointer) object)

/-- The end of the functions, where the calls leave the new block in the temporary `allocated`:
`T * o = (T*)allocated;` and then `finish`. -/
def construct (made : Made) (calls : List Statement) (allocated : Clight.Ident)
    (other a b : Expr) : Statement :=
  .sequence (.sequence (Statement.makeSeq calls)
    (.assign (var "o" made.pointer) (.cast (.tempVariable allocated object) made.pointer)))
    (made.finish other a b)

/-- The calls of `lean_alloc_object(lean_usize_add_checked(sizeof(T),
lean_usize_mul_checked(width, capacity)))`. -/
def allocation (made : Made) (width : Expr) : List Statement := [
  (Called.mk t1 (cName "lean_usize_mul_checked") mulChecked [width, var "capacity" size]).statement,
  (Called.mk t2 (cName "lean_usize_add_checked") addChecked
    [.sizeOf made.type size, .tempVariable t1 size]).statement,
  .call (some t3) (.variable (cName "lean_alloc_object")
    (.function [size] object Clight.defaultCallingConvention)) [.tempVariable t2 size]]

end Made

/-- `lean_alloc_array` (lean.h:1033-1039)
```c
static inline lean_obj_res lean_alloc_array(size_t size, size_t capacity) {
    lean_array_object * o = (lean_array_object*)lean_alloc_object(lean_usize_add_checked(
        sizeof(lean_array_object), lean_usize_mul_checked(sizeof(void*), capacity)));
    lean_set_st_header((lean_object*)o, LeanArray, 0);
    o->m_size = size;
    o->m_capacity = capacity;
    return (lean_object*)o;
}
``` -/
def allocArray : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "size", size), (cName "capacity", size)]
  variables := [(cName "o", Made.array.pointer)]
  temporaries := [(t3, object), (t2, size), (t1, size)]
  body := Made.array.construct (Made.array.allocation (.sizeOf (.pointer .void noAttr) size)) t3
    (.constInt 0 signedIntType) (var "size" size) (var "capacity" size)

/-- `lean_alloc_sarray` (lean.h:1241-1249)
```c
static inline lean_obj_res lean_alloc_sarray(unsigned elem_size, size_t size, size_t capacity) {
    if (LEAN_UNLIKELY(elem_size >= LEAN_LINEAR_MARK_MASK))
        lean_internal_panic("scalar array element size is larger than 2^7");
    lean_sarray_object * o = (lean_sarray_object*)lean_alloc_object(lean_usize_add_checked(
        sizeof(lean_sarray_object), lean_usize_mul_checked(elem_size, capacity)));
    lean_set_st_header((lean_object*)o, LeanScalarArray, elem_size);
    o->m_size = size;
    o->m_capacity = capacity;
    return (lean_object*)o;
}
``` -/
def allocScalars : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "elem_size", uint32Type), (cName "size", size), (cName "capacity", size)]
  variables := [(cName "o", Made.scalars.pointer)]
  temporaries := [(t3, object), (t2, size), (t1, size)]
  body :=
    .sequence (branch [] (.binary .greaterEqual (var "elem_size" uint32Type) markMask signedIntType)
      (panics "lean_internal_panic" [.pointer char noAttr]
        [.variable (cName "__stringlit_1") (.array char 45 noAttr)]) .skip) <|
    Made.scalars.construct (Made.scalars.allocation (var "elem_size" uint32Type)) t3
      (var "elem_size" uint32Type) (var "size" size) (var "capacity" size)

/-- The functions that make an empty array with room for `capacity` elements (lean.h:1094, 1313 and
1373), over a function `g` that takes the width of an element, when it does, the size and the
capacity:
```c
static inline lean_object * f(b_lean_obj_arg capacity) {
    if (!lean_is_scalar(capacity)) lean_internal_panic_out_of_memory();
    return g(width, 0, lean_unbox(capacity));
}
``` -/
def emptyWith (name : String) (function : Clight.Function) (width : List Expr) :
    Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "capacity", object)]
  variables := []
  temporaries := [(t3, object), (t2, size), (t1, ScalarClight.uint8Type)]
  body :=
    .sequence (.sequence (Statement.makeSeq [testScalar t1 (var "capacity" object)])
      (.ifThenElse (negated t1) (panics "lean_internal_panic_out_of_memory" [] []) .skip)) <|
    returned [⟨t2, Inline.unbox.1, unbox, [var "capacity" object]⟩,
      ⟨t3, cName name, function, width ++ [.constInt 0 signedIntType, .tempVariable t2 size]⟩]
      (.tempVariable t3 object)

/-- `size_t lean_align(size_t v, size_t a) { return (v / a)*a + a * (v % a != 0); }`. -/
def align : Clight.Function :=
  straight size [(cName "v", size), (cName "a", size)] []
    (.binary .add
      (.binary .mul (.binary .div (var "v" size) (var "a" size) size) (var "a" size) size)
      (.binary .mul (var "a" size) (.binary .notEqual (.binary .mod (var "v" size) (var "a" size)
        size) (.constInt 0 signedIntType) signedIntType) size) size)

/-- `void *`. -/
abbrev anything : CType := .pointer .void noAttr

/-- `lean_alloc_small_object` (lean.h:527-549), with `LEAN_MIMALLOC`
```c
static inline lean_object * lean_alloc_small_object(unsigned sz) {
    sz = lean_align(sz, LEAN_OBJECT_SIZE_DELTA);
    if (LEAN_LIKELY(sz <= MI_SMALL_SIZE_MAX)) {
        return lean_alloc_small_object_core(sz);
    }
    lean_inc_heartbeat();
    void * mem = mi_malloc(sz);
    if (mem == 0) lean_internal_panic_out_of_memory();
    lean_object * o = (lean_object*)mem;
    o->m_cs_sz = sz;
    return o;
}
``` -/
def allocSmall : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "sz", uint32Type)]
  variables := [(cName "mem", anything), (cName "o", object)]
  temporaries := [(t3, anything), (t2, object), (t1, size)]
  body :=
    .sequence (store [⟨t1, cName "lean_align", align,
      [var "sz" uint32Type, .constInt 8 signedIntType]⟩] (var "sz" uint32Type)
      (.tempVariable t1 size)) <|
    .sequence (branch [] (.binary .lessEqual (var "sz" uint32Type)
        (.binary .mul (.constInt 128 signedIntType) (.sizeOf anything size) size) signedIntType)
      (returnedExternal t2 "lean_alloc_small_object_core" [uint32Type] [var "sz" uint32Type])
      .skip) <|
    .sequence (Statement.makeSeq [.call none (.variable (cName "lean_inc_heartbeat")
      (.function [] .void Clight.defaultCallingConvention)) []]) <|
    .sequence (.sequence (Statement.makeSeq [.call (some t3) (.variable (cName "mi_malloc")
        (.function [size] anything Clight.defaultCallingConvention)) [var "sz" uint32Type]])
      (.assign (var "mem" anything) (.tempVariable t3 anything))) <|
    .sequence (branch [] (.binary .equal (var "mem" anything) (.constInt 0 signedIntType)
      signedIntType) (panics "lean_internal_panic_out_of_memory" [] []) .skip) <|
    .sequence (declare "o" object [] (.cast (var "mem" anything) object)) <|
    .sequence (store [] (.field (.dereference (var "o" object)
      (.struct (cName "lean_object") noAttr)) (cName "m_cs_sz") signedIntType)
      (var "sz" uint32Type)) <|
    returned [] (var "o" object)

/-- `lean_thunk_pure` (lean.h:1587-1593)
```c
static inline lean_obj_res lean_thunk_pure(lean_obj_arg v) {
    lean_thunk_object * o = (lean_thunk_object*)lean_alloc_small_object(sizeof(lean_thunk_object));
    lean_set_st_header((lean_object*)o, LeanThunk, 0);
    o->m_value   = v;
    o->m_closure = (lean_object*)0;
    return (lean_object*)o;
}
```
The two fields are `_Atomic`, and no other thread has the new object: their writes are the plain
ones. -/
def thunkPure : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "v", object)]
  variables := [(cName "o", Made.thunk.pointer)]
  temporaries := [(t1, object)]
  body := Made.thunk.construct
    [(Called.mk t1 (cName "lean_alloc_small_object") allocSmall
      [.sizeOf Made.thunk.type size]).statement] t1
    (.constInt 0 signedIntType) (var "v" object) (.cast (.constInt 0 signedIntType) object)

end ObjectBody

/-! ## The arithmetic of the sizes -/

open ObjectBody (Shape Made defined object size var t1 t2 t3 object_same size_same setHeader setCount
  mulChecked addChecked align allocSmall allocArray allocScalars emptyWith thunkPure)

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}

/-- The empty memory has no block, so every memory preserves its blocks. -/
theorem empty_preserved (memory : Memory.State) : Memory.empty.PreservesExistingBlocks memory where
  frontierMonotone := memory.nextBlock.toNat_pos
  agrees block valid := by
    have positive := block.toNat_pos
    have below : block.toNat < 1 := valid
    omega

/-- A divisor that is not 0. -/
theorem divisor {a : UInt64} (positive : a.toNat ≠ 0) : a.toBitVec ≠ FixedWidth.zero 64 :=
  fun none => positive (by
    show a.toBitVec.toNat = 0
    rw [none]
    rfl)

/-- `v / a` of two sizes. -/
theorem quotient_value {v a : UInt64} (positive : a.toNat ≠ 0) (m : Memory.State) :
    (clightModel program runtime).binary .div (.long v) size (.long a) size m =
      some (.long (v / a)) := by
  show ((FixedWidth.unsignedDiv? v.toBitVec a.toBitVec).map UInt64.ofBitVec).map Value.long = _
  rw [FixedWidth.unsignedDiv?, ite_eq_right (divisor positive)]
  rfl

/-- `v % a` of two sizes. -/
theorem remainder_value {v a : UInt64} (positive : a.toNat ≠ 0) (m : Memory.State) :
    (clightModel program runtime).binary .mod (.long v) size (.long a) size m =
      some (.long (v % a)) := by
  show ((FixedWidth.unsignedRem? v.toBitVec a.toBitVec).map UInt64.ofBitVec).map Value.long = _
  rw [FixedWidth.unsignedRem?, ite_eq_right (divisor positive)]
  rfl

/-- **`lean_usize_mul_checked`** returns the product when it is below `2 ^ 64`. -/
theorem mulChecked_reads {a b : UInt64} (fits : a.toNat * b.toNat < 2 ^ 64) :
    Reads program runtime memory mulChecked [.long a, .long b] (.long (a * b)) := by
  have ends : ∀ temps, BodyUpdates program runtime mulChecked memory (.long (a * b)) .skip
      [ObjectBody.returned [] (.binary .mul (var "a" size) (var "b" size) size)] memory
      (declaredParameterValue? mulChecked.parameters [.long a, .long b]) temps := fun _ =>
    .next <| .sequence <| .next <| .return
      (.binary (.first size_same) (.second (by decide +kernel) size_same) fun _ => rfl) fun _ => rfl
  refine .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .ifThenElse (!(FixedWord.equal a 0))
      (.binary (v := Scalar.valueOfBool (!(FixedWord.equal a 0))) (.first size_same) (.int 0 _)
        fun _ => rfl) (fun _ => by cases FixedWord.equal a 0 <;> rfl) ?_
  cases zero : FixedWord.equal a 0 with
  | true =>
    exact .setTemp (.int 0 _) <| .next <|
      .ifThenElse false (.temporary (ite_eq_left rfl)) (fun _ => rfl) <| ends _
  | false =>
    have positive : a.toNat ≠ 0 := fun none => by
      obtain rfl : a = 0 := UInt64.toNat_inj.mp none
      exact absurd zero (by decide)
    have order : FixedWord.unsignedLess (UInt64.ofNat (2 ^ 64 - 1) / a) b = false := by
      show decide ((UInt64.ofNat (2 ^ 64 - 1) / a).toNat < b.toNat) = false
      rw [decide_eq_false_iff_not, UInt64.toNat_div, Nat.not_lt,
        Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero positive), Nat.mul_comm]
      show a.toNat * b.toNat ≤ 2 ^ 64 - 1
      omega
    exact .sequence <| .next <| .setTemp (u := .int 0) (.cast (u := .int 0) (.binary
        (.second (by decide +kernel) size_same)
        (.binary (.long _ _) (.first size_same) (quotient_value positive))
        fun _ => congrArg (fun truth => some (Scalar.valueOfBool truth)) order) fun _ => rfl) <|
      .next <| .ifThenElse false (.temporary (ite_eq_left rfl)) (fun _ => rfl) <| ends _

/-- **`lean_usize_add_checked`** returns the sum when it is below `2 ^ 64`. -/
theorem addChecked_reads {a b : UInt64} (fits : a.toNat + b.toNat < 2 ^ 64) :
    Reads program runtime memory addChecked [.long a, .long b] (.long (a + b)) := by
  have order : FixedWord.unsignedLess (UInt64.ofNat (2 ^ 64 - 1) - b) a = false := by
    have room : (UInt64.ofNat (2 ^ 64 - 1) - b).toNat = 2 ^ 64 - 1 - b.toNat :=
      UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le]
        show b.toNat ≤ 2 ^ 64 - 1
        omega)
    show decide ((UInt64.ofNat (2 ^ 64 - 1) - b).toNat < a.toNat) = false
    rw [decide_eq_false_iff_not, room]
    omega
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .ifThenElse false (u := .int 0) (.binary (.first size_same)
      (.binary (.long _ _) (.second (by decide +kernel) size_same) fun _ => rfl)
      fun _ => congrArg (fun truth => some (Scalar.valueOfBool truth)) order) (fun _ => rfl) <|
    .next <| .sequence <| .next <| .return
      (.binary (.first size_same) (.second (by decide +kernel) size_same) fun _ => rfl) fun _ => rfl

/-! ## The header -/

section Header

variable {block : Block} {word tag other : UInt32}

/-- `lean_internal_set_rc` stores the count. -/
theorem setCount_updates {after : Memory.State} {count : UInt32}
    (offset : countField.At program.composites) (valid : memory.validBlock block)
    (writes : memory.store .int32 block 0 (.int count) = some after) :
    Updates program runtime memory setCount [.pointer block Offset.zero, .int count] after
      .undefined :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .next <| .store (.field (.first object_same) offset) valid rfl
      (.second (by decide +kernel) (by decide +kernel)) (fun _ => rfl)
      (Memory.assignLocation_of_store rfl (byte := 0) (by decide +kernel) writes) <| .fallOff rfl

/-- The word at byte 4 of a header after `lean_set_st_header`. -/
def headerWord (word tag other : UInt32) : UInt32 :=
  ObjectBody.withOther (Memory.insertBitfield 24 8 word tag) other

/-- **`lean_set_st_header` writes all the bits that an allocator leaves**: the header has the field
`m_cs_sz` of the allocation, the tag and the byte `m_other`, whatever the word `left` was. -/
theorem headerWord_allocated (small : Nat) (left tag other : UInt32) :
    headerWord (Contract.allocatedWord small left) tag other =
      headerWord (sizeFieldCarrier small) tag other := by
  have written : ∀ i < 32,
      (BitVec.ofNat 32 (2 ^ (16 : Int).toNat - 1) <<< (0 : Int).toNat).getLsbD i ||
      (BitVec.ofNat 32 (2 ^ (8 : Int).toNat - 1) <<< (24 : Int).toNat).getLsbD i ||
      (BitVec.ofNat 32 (2 ^ (8 : Int).toNat - 1) <<< (16 : Int).toNat).getLsbD i := by
    decide +kernel
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i below
  have set := written i below
  simp only [headerWord, ObjectBody.withOther, Contract.allocatedWord, sizeFieldCarrier,
    Memory.insertBitfield, UInt32.toBitVec_ofBitVec, FixedWidth.bitOr, FixedWidth.bitAnd,
    FixedWidth.bitNot, FixedWidth.shiftLeft, FixedWidth.zeroExtend, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, Int.toNat_natCast]
  revert set
  generalize (BitVec.ofNat 32 (2 ^ (16 : Int).toNat - 1) <<< (0 : Int).toNat).getLsbD i = size
  generalize (BitVec.ofNat 32 (2 ^ (8 : Int).toNat - 1) <<< (24 : Int).toNat).getLsbD i = high
  generalize (BitVec.ofNat 32 (2 ^ (8 : Int).toNat - 1) <<< (16 : Int).toNat).getLsbD i = middle
  cases size <;> cases high <;> cases middle <;> simp

/-- **`lean_set_st_header`** gives the object one owner, the tag and the byte `m_other`. -/
theorem setHeader_updates {counted tagged after : Memory.State}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (counts : defined "lean_internal_set_rc" setCount ∈ program.input.definitions)
    (countAt : countField.At program.composites) (tagAt : tagField.At program.composites)
    (otherAt : otherField.At program.composites) (valid : memory.validBlock block)
    (load : memory.load .int32 block 4 = some (.int word))
    (count : memory.store .int32 block 0 (.int 1) = some counted)
    (first : counted.store .int32 block 4 (.int (Memory.insertBitfield 24 8 word tag)) =
      some tagged)
    (second : tagged.store .int32 block 4 (.int (headerWord word tag other)) = some after) :
    Updates program runtime memory setHeader [.pointer block Offset.zero, .int tag, .int other]
      after .undefined := by
  have validCounted : counted.validBlock block := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store count]
    exact valid
  have validTagged : tagged.validBlock block := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store first]
    exact validCounted
  have loadCounted : counted.load .int32 block 4 = some (.int word) :=
    (Memory.State.load_store_other_same_block count (.inl (by decide))).trans load
  have loadTagged : tagged.load .int32 block 4 =
      some (.int (Memory.insertBitfield 24 8 word tag)) :=
    (Memory.State.load_store_same first).trans (congrArg some
      (Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.signedIntType)
        (chunk := .int32) rfl rfl))
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
    fun _ => .sequence <| .sequence <| .next <|
    .callNone ⟨nodup, counts, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) (.cons (.int 1 _) (fun _ => rfl) .nil))
      (setCount_updates countAt valid count) <| .next <|
    .sequence <| .sequence <| .next <| .store (.field (.first object_same) tagAt) validCounted rfl
      (.second (by decide +kernel) (by decide +kernel)) (fun _ => rfl)
      (Memory.assignLocation_bits (by decide) (by decide) (byte := 4) (by decide +kernel)
        loadCounted first) <| .next <|
    .sequence <| .next <| .store (.field (.first object_same) otherAt) validTagged rfl
      (.third (by decide +kernel) (by decide +kernel) (by decide +kernel)) (fun _ => rfl)
      (Memory.assignLocation_bits (by decide) (by decide) (byte := 4) (by decide +kernel)
        loadTagged second) <| .fallOff rfl

end Header

/-! ## The end of the functions -/

/-- The two words of the structure as fields. -/
def ObjectBody.Made.fields (made : Made) : List Field := [
  countField, tagField, otherField,
  { struct := cName made.struct, name := cName made.first, offset := 8 },
  { struct := cName made.struct, name := cName made.second, offset := 16 }]

/-- The functions that set the header. -/
def headerFunctions : List (Clight.Ident × Clight.GlobDef) :=
  [defined "lean_set_st_header" setHeader, defined "lean_internal_set_rc" setCount]

/-- What the end of the functions needs of a program: distinct names, the functions that set the
header and the fields of the structure. -/
structure ObjectBody.Made.Ready (made : Made) (program : CheckedProgram) : Prop where
  nodup : (program.input.definitions.map Prod.fst).Nodup
  headers : headerFunctions ⊆ program.input.definitions
  offsets : ∀ field ∈ made.fields, field.At program.composites

/-- **The end of the functions that make an object** (`Made.finish`), from a memory where the
allocator has returned the block `block` with room for the object, the field `m_cs_sz` and any other
bits `left` in the word at byte 4. The block is one that the frame may change (`inside`) and none of
its variables (`apart`). It leaves the object with one owner, the field `m_cs_sz`, the tag of the
structure, the byte `m_other` and the two words, and returns the pointer to it. -/
theorem ObjectBody.Made.finish_runs {made : Made} (ready : made.Ready program)
    {function : Clight.Function} {locals : LocalEnvironment (clightModel program runtime)}
    {owned : Block → Prop} {Q : Memory.State → Value → Prop} {var : Reader}
    {temps : TempEnvironment (clightModel program runtime)} {allocated : Clight.Ident}
    {other a b : Clight.Expr} {block : Block} {bytes small : Nat} {left otherWord : UInt32}
    {u v v' w w' : Value}
    (declared : (cName "o", made.pointer) ∈ function.parameters ++ function.variables)
    (absent : cName "lean_set_st_header" ∉
      (function.parameters ++ function.variables).map Prod.fst)
    (returns : function.returnType = object)
    (apart : ∀ {x type}, locals x ≠ some (block, type)) (inside : owned block)
    (room : Room memory block bytes) (large : 24 ≤ bytes)
    (load : memory.load .int32 block 4 = some (.int (Contract.allocatedWord small left)))
    (pointer : temps allocated = some (.pointer block Offset.zero))
    (others : HasValue program runtime Memory.empty
      (setDeclaredVariable var (cName "o") made.pointer (.pointer block Offset.zero)) temps other u)
    (otherCasts : ∀ m, (clightModel program runtime).cast u other.typeOf ScalarClight.uint32Type m =
      some (.int otherWord))
    (first : HasValue program runtime Memory.empty
      (setDeclaredVariable var (cName "o") made.pointer (.pointer block Offset.zero)) temps a v)
    (firstCasts : ∀ m, (clightModel program runtime).cast v a.typeOf made.word m = some v')
    (firstCanonical : Scalar.CanonicalFor made.word v')
    (second : HasValue program runtime Memory.empty
      (setDeclaredVariable var (cName "o") made.pointer (.pointer block Offset.zero)) temps b w)
    (secondCasts : ∀ m, (clightModel program runtime).cast w b.typeOf made.word m = some w')
    (secondCanonical : Scalar.CanonicalFor made.word w')
    (post : ∀ exit,
      Cell exit block bytes (headerWord (sizeFieldCarrier small) made.tag otherWord) v' w' →
        Q exit (.pointer block Offset.zero)) :
    BodyRuns program runtime function locals owned Q true .skip
      [.assign (ObjectBody.var "o" made.pointer)
        (.cast (.tempVariable allocated object) made.pointer), made.finish other a b]
      memory var temps := by
  rw [← headerWord_allocated small left] at post
  generalize Contract.allocatedWord small left = word at load post
  have mode : accessMode made.word = .byValue .int64 := by cases made <;> rfl
  have same : Program.declarationTypeBEq made.pointer made.pointer = true := by
    cases made <;> decide +kernel
  have at8 := ready.offsets _ (.tail _ (.tail _ (.tail _ (.head _))))
  have at16 := ready.offsets _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have object_value {later : Memory.State}
      {temps' : TempEnvironment (clightModel program runtime)} :
      HasValue program runtime later
        (setDeclaredVariable var (cName "o") made.pointer (.pointer block Offset.zero)) temps'
        (ObjectBody.var "o" made.pointer) (.pointer block Offset.zero) := .assigned same
  refine .next <| .assign (u := .pointer block Offset.zero) declared (.pointer _ _)
    (by simp only [value?, pointer]; rfl) rfl fun other_block assigned lookup assignment => ?_
  have different : block ≠ other_block := fun equal => apart (equal ▸ lookup)
  have agreement := Memory.assignLocation_agreesAt_of_ne different assignment
  have valid : assigned.validBlock block := by
    unfold Memory.State.validBlock
    rw [Memory.nextBlock_assignLocation assignment]
    exact room.valid
  replace room := room.agrees agreement valid
  replace load := (agreement.load .int32 4).symm.trans load
  obtain ⟨counted, (count : assigned.store .int32 block 0 _ = _), countedRoom⟩ :=
    room.store .int32 0 (.int 1) (by show 0 + 4 ≤ bytes; omega) rfl
  obtain ⟨tagged, (tag : counted.store .int32 block 4 _ = _), taggedRoom⟩ :=
    countedRoom.store .int32 4 (.int (Memory.insertBitfield 24 8 word made.tag))
      (by show 4 + 4 ≤ bytes; omega) rfl
  obtain ⟨headed, (head : tagged.store .int32 block 4 _ = _), headedRoom⟩ :=
    taggedRoom.store .int32 4 (.int (headerWord word made.tag otherWord))
      (by show 4 + 4 ≤ bytes; omega) rfl
  obtain ⟨started, kept, -, run⟩ := (setHeader_updates (runtime := runtime) ready.nodup
    (ready.headers (.tail _ (.head _))) (ready.offsets _ (.head _))
    (ready.offsets _ (.tail _ (.head _))) (ready.offsets _ (.tail _ (.tail _ (.head _)))) valid load
    count tag head).run assigned (.refl _)
  have agrees := kept.agrees block headedRoom.valid
  have startedRoom := headedRoom.agrees agrees (kept.validBlock headedRoom.valid)
  obtain ⟨sized, (size : started.store .int64 block 8 _ = _), sizedRoom⟩ :=
    startedRoom.store .int64 8 v' (by show 8 + 8 ≤ bytes; omega) rfl
  obtain ⟨final, (capacity : sized.store .int64 block 16 _ = _), finalRoom⟩ :=
    sizedRoom.store .int64 16 w' (by show 16 + 8 ≤ bytes; omega) rfl
  refine .next <| .sequence <| .sequence <| .next <| .call (vs := [.pointer block Offset.zero,
      .int made.tag, .int otherWord]) (v := .undefined) (after := started)
    ⟨ready.nodup, ready.headers (.head _), absent⟩
    ((HasValues.cons (.cast object_value fun _ => rfl) (fun _ => rfl) <|
      .cons (.int made.tag _) (fun _ => rfl) <| .cons others otherCasts .nil) assigned
      (empty_preserved _))
    ((((Memory.State.PreservesBlocksOutside.refl owned assigned).store (.inr inside) count).store
      (.inr inside) tag |>.store (.inr inside) head).trans (kept.outside _)) run <| .next <|
    .sequence <| .sequence <| .next <| .store (after := sized)
      (HasPlace.field object_value at8 started (empty_preserved _)) inside
      (first started (empty_preserved _)) (firstCasts _)
      (Memory.assignLocation_of_store mode (byte := 8)
        (show (Offset.ofInt 8).toNat = 8 by decide +kernel) size) <| .next <|
    .sequence <| .sequence <| .next <| .store (after := final)
      (HasPlace.field object_value at16 sized (empty_preserved _)) inside
      (second sized (empty_preserved _)) (secondCasts _)
      (Memory.assignLocation_of_store mode (byte := 16)
        (show (Offset.ofInt 16).toNat = 16 by decide +kernel) capacity) <| .next <|
    .sequence <| .next <| .return (u := .pointer block Offset.zero)
      ((HasValue.cast object_value fun _ => rfl) final (empty_preserved _))
      (by rw [returns]; rfl) (post _ ⟨finalRoom, ?_, ?_, ?_, ?_⟩)
  · rw [Memory.State.load_store_other_same_block capacity (.inr (by decide)),
      Memory.State.load_store_other_same_block size (.inr (by decide)), ← agrees.load,
      Memory.State.load_store_other_same_block head (.inr (by decide)),
      Memory.State.load_store_other_same_block tag (.inr (by decide)),
      Memory.State.load_store_same count]
    exact congrArg some (Memory.decode_encode_of_canonical
      (type := ProjectionHeaderClight.signedIntType) (chunk := .int32) rfl rfl)
  · rw [Memory.State.load_store_other_same_block capacity (.inr (by decide)),
      Memory.State.load_store_other_same_block size (.inr (by decide)), ← agrees.load,
      Memory.State.load_store_same head]
    exact congrArg some (Memory.decode_encode_of_canonical
      (type := ProjectionHeaderClight.signedIntType) (chunk := .int32) rfl rfl)
  · rw [Memory.State.load_store_other_same_block capacity (.inr (by decide)),
      Memory.State.load_store_same size]
    exact congrArg some (Memory.decode_encode_of_canonical mode firstCanonical)
  · rw [Memory.State.load_store_same capacity]
    exact congrArg some (Memory.decode_encode_of_canonical mode secondCanonical)

/-! ## The new object -/

/-- The value `v` points to a new object: its block is not one of `memory`, and in `final` it has an
object with one owner, the word `header` at byte 4 and the words `first` and `second` after the
header. -/
def New (bytes : Nat) (header : UInt32) (first second : Value) (memory final : Memory.State)
    (v : Value) : Prop :=
  ∃ block : Block, v = .pointer block Offset.zero ∧ ¬ memory.validBlock block ∧
    Cell final block bytes header first second

/-- The end of a call keeps a new object of its body, and it is new for the caller. -/
theorem New.leaves {bytes : Nat} {header : UInt32} {first second : Value}
    {entry body exit final : Memory.State} {v : Value}
    (entered : entry.PreservesExistingBlocks body) (leaves : Leaves entry body exit final)
    (new : New bytes header first second body exit v) :
    New bytes header first second entry final v := by
  obtain ⟨block, rfl, fresh, cell⟩ := new
  exact ⟨block, rfl, fun valid => fresh (entered.validBlock valid),
    cell.agrees (leaves.agrees block (.inr fresh)) (by
      unfold Memory.State.validBlock
      rw [leaves.frontier]
      exact cell.room.valid)⟩

/-- Parameters whose types pass the test `byValue` are passed by value. -/
theorem byValue_parameters {parameters : List (Clight.Ident × Clight.CType)}
    (types : (parameters.map Prod.snd).all byValue = true) :
    ∀ parameter ∈ parameters, ClightSemantics.ByValueType parameter.2 :=
  fun parameter member => byValueType_of_byValue
    (List.all_eq_true.mp types parameter.2 (List.mem_map_of_mem member))

/-- A temporary that was just set has its value. -/
theorem temporary_self {temps : TempEnvironment (clightModel program runtime)} {x : Clight.Ident}
    {v : Value} : setOptionalTemp (some x) v temps x = some v := by
  simp only [setOptionalTemp, TempEnvironment.set, ↓reduceIte]
  rfl

/-- A call that only reads returns its value from a memory that keeps the blocks. -/
theorem _root_.CertiLean.Runtime.Header.Inline.Updates.returns {function : Clight.Function}
    {arguments : List Value} {v : Value}
    (reads : Reads program runtime memory function arguments v) :
    ∃ final, memory.PreservesExistingBlocks final ∧
      CallReturns program runtime function arguments memory final v :=
  have ⟨final, kept, _, run⟩ := reads.run memory (.refl _)
  ⟨final, kept, run⟩

/-- The functions that compute the size of an object and allocate it. The declaration of the
allocator does not depend on what an allocation finds in the memory. -/
def allocating : List (Clight.Ident × Clight.GlobDef) :=
  [defined "lean_usize_mul_checked" mulChecked, defined "lean_usize_add_checked" addChecked,
    coldFunction (Contract.allocObjectEntry fun _ _ => 0)]

/-- **The calls of an allocation** (`Made.allocation`) with `width * capacity` bytes after the 24 of
the structure, when the size is below `2 ^ 64`: they leave a new block with room for the object in
the temporary `_t'3`, whose field `m_cs_sz` is 0. -/
theorem ObjectBody.Made.allocation_runs {made : Made} {ghost : MpzGhost}
    {left : Memory.State → Nat → UInt32}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (defines : allocating ⊆ program.input.definitions)
    (contracts : ContractLayer.IncludesOf [Contract.allocObjectEntry left] runtime ghost)
    (structure_size : Concrete.sizeOf program.composites made.type = 24)
    {function : Clight.Function} {locals : LocalEnvironment (clightModel program runtime)}
    {owned : Block → Prop} {Q : Memory.State → Value → Prop} {var : Reader}
    {temps : TempEnvironment (clightModel program runtime)} {pending : List Clight.Statement}
    (absent : ∀ definition ∈ allocating,
      definition.1 ∉ (function.parameters ++ function.variables).map Prod.fst)
    {width : Clight.Expr} {u : Value} {n capacity : Nat}
    (widths : HasValue program runtime Memory.empty var temps width u)
    (widthCasts : ∀ m, (clightModel program runtime).cast u width.typeOf size m =
      some (.long (UInt64.ofNat n)))
    (capacities : HasValue program runtime Memory.empty var temps (ObjectBody.var "capacity" size)
      (.long (UInt64.ofNat capacity)))
    (few : capacity < 2 ^ 64) (narrow : n < 2 ^ 64) (fits : 24 + n * capacity < 2 ^ 64)
    (rest : ∀ {later : Memory.State} {block : Block} {word : UInt32}
      {temps : TempEnvironment (clightModel program runtime)}, ¬ memory.validBlock block →
        Room later block (24 + n * capacity) →
          later.load .int32 block 4 = some (.int (Contract.allocatedWord 0 word)) →
            temps t3 = some (.pointer block Offset.zero) →
              BodyRuns program runtime function locals owned Q true .skip pending later var temps) :
    BodyRuns program runtime function locals owned Q true
      (Clight.Statement.makeSeq (made.allocation width)) pending memory var temps := by
  have width_word : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' narrow
  have capacity_word : (UInt64.ofNat capacity).toNat = capacity := UInt64.toNat_ofNat_of_lt' few
  have product : (UInt64.ofNat n * UInt64.ofNat capacity).toNat = n * capacity := by
    rw [UInt64.toNat_mul, width_word, capacity_word]
    exact Nat.mod_eq_of_lt (by omega)
  have total : (24 : UInt64) + UInt64.ofNat n * UInt64.ofNat capacity =
      UInt64.ofNat (24 + n * capacity) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, product, UInt64.toNat_ofNat_of_lt' fits]
    exact Nat.mod_eq_of_lt fits
  obtain ⟨first, firstKept, multiplies⟩ := (mulChecked_reads (program := program)
    (runtime := runtime) (memory := memory) (a := UInt64.ofNat n) (b := UInt64.ofNat capacity)
    (by rw [width_word, capacity_word]; omega)).returns
  obtain ⟨second, secondKept, adds⟩ := (addChecked_reads (program := program)
    (runtime := runtime) (memory := first) (a := 24) (b := UInt64.ofNat n * UInt64.ofNat capacity)
    (by rw [product]; exact fits)).returns
  rw [total] at adds
  obtain ⟨after, taken, kept, room, word⟩ := Contract.allocObject_exists left ghost second
    (size := 24 + n * capacity) (by omega) fits
  have frontier := (firstKept.trans secondKept).frontierMonotone
  have sized {temps : TempEnvironment (clightModel program runtime)} :
      HasValue program runtime Memory.empty var temps (.sizeOf made.type size) (.long 24) :=
    fun _ _ => congrArg (fun bytes => some ((clightModel program runtime).sizeValue bytes))
      structure_size
  exact .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, defines (.head _), absent _ (.head _)⟩
      ((HasValues.cons widths widthCasts <| .cons capacities (fun _ => rfl) .nil) memory
        (empty_preserved _)) (firstKept.outside _) multiplies <| .next <|
    .call ⟨nodup, defines (.tail _ (.head _)), absent _ (.tail _ (.head _))⟩
      ((HasValues.cons sized (fun _ => rfl) <| .cons (.temporary temporary_self) (fun _ => rfl)
        .nil) first (empty_preserved _))
      (secondKept.outside _) adds <| .next <|
    .external ⟨nodup, defines (.tail _ (.tail _ (.head _))),
        absent _ (.tail _ (.tail _ (.head _)))⟩
      ((HasValues.cons (.temporary temporary_self) (fun _ => rfl) .nil) second
        (empty_preserved _)) (kept.outside _)
      (contracts.call (.entry (List.mem_singleton_self _) rfl rfl taken)) <|
    rest (fun valid => by unfold Memory.State.validBlock at valid; omega) room word
      temporary_self

/-- An `unsigned` as a `size_t`. -/
theorem widened {n : Nat} (fits : n < 2 ^ 32) :
    Word32.toLong .unsigned (UInt32.ofNat n) = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' (by show n < 2 ^ 64; omega)]
  show ((UInt32.ofNat n).toBitVec.zeroExtend 64).toNat = n
  rw [BitVec.toNat_setWidth]
  show (UInt32.ofNat n).toNat % 2 ^ 64 = n
  rw [UInt32.toNat_ofNat_of_lt' fits]
  omega

/-! ## Arrays -/

/-- The definitions and the fields of a function that makes an object. -/
theorem ObjectBody.Made.ready_of_in {made : Made} {code : Code} (within : code.In program)
    (callees : headerFunctions ⊆ code.callees) (fields : made.fields ⊆ code.fields) :
    made.Ready program :=
  ⟨within.nodup, fun _ member => within.callee (callees member),
    fun field member => within.offsets field (fields member)⟩

/-- **`lean_alloc_array`** returns a new array object with one owner, the size and the capacity. -/
theorem allocArray_returned (ready : Made.array.Ready program)
    (defines : allocating ⊆ program.input.definitions) {ghost : MpzGhost}
    {left : Memory.State → Nat → UInt32}
    (contracts : ContractLayer.IncludesOf [Contract.allocObjectEntry left] runtime ghost)
    (structure_size : Concrete.sizeOf program.composites Made.array.type = 24) {n capacity : Nat}
    (fits : 24 + 8 * capacity < 2 ^ 64) :
    Returned program runtime allocArray [.long (UInt64.ofNat n), .long (UInt64.ofNat capacity)]
      memory (New (24 + 8 * capacity) (headerWord (sizeFieldCarrier 0) Made.array.tag 0)
        (.long (UInt64.ofNat n)) (.long (UInt64.ofNat capacity)) memory) := by
  refine returned_of_bodyRuns (by decide +kernel) (byValue_parameters rfl) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩
    fun {locals temps bodyMemory} entered fresh => .sequence <| .sequence <|
      Made.allocation_runs (u := .long 8) ready.nodup defines contracts structure_size
        (by decide +kernel) (fun _ _ => rfl) (fun _ => rfl)
        (.second (by decide +kernel) size_same) (by omega) (by decide) fits
        fun {later block _ temps} new room word pointer =>
          Made.finish_runs (u := .int 0) ready (.tail _ (.tail _ (.head _))) (by decide +kernel) rfl
            (fun lookup => new (fresh lookup).2)
            (by unfold Memory.State.validBlock at new; omega) room (by omega) word pointer
            (.int 0 _) (fun _ => rfl)
            (.other (by decide +kernel) (.first size_same)) (fun _ => rfl) trivial
            (.other (by decide +kernel) (.second (by decide +kernel) size_same)) (fun _ => rfl)
            trivial fun exit cell final leaves => New.leaves entered leaves ⟨block, rfl, new, cell⟩

/-- **`lean_alloc_sarray`** returns a new scalar array object with one owner, the width of the
elements, below `2 ^ 7`, the size and the capacity. -/
theorem allocScalars_returned (ready : Made.scalars.Ready program)
    (defines : allocating ⊆ program.input.definitions) {ghost : MpzGhost}
    {left : Memory.State → Nat → UInt32}
    (contracts : ContractLayer.IncludesOf [Contract.allocObjectEntry left] runtime ghost)
    (structure_size : Concrete.sizeOf program.composites Made.scalars.type = 24)
    {width n capacity : Nat} (narrow : width < 128) (few : capacity < 2 ^ 64)
    (fits : 24 + width * capacity < 2 ^ 64) :
    Returned program runtime allocScalars [.int (UInt32.ofNat width), .long (UInt64.ofNat n),
      .long (UInt64.ofNat capacity)] memory
      (New (24 + width * capacity)
        (headerWord (sizeFieldCarrier 0) Made.scalars.tag (UInt32.ofNat width))
        (.long (UInt64.ofNat n)) (.long (UInt64.ofNat capacity)) memory) := by
  have order : FixedWord.unsignedLessEqual (128 : UInt32) (UInt32.ofNat width) = false := by
    show decide ((128 : UInt32).toNat ≤ (UInt32.ofNat width).toNat) = false
    rw [UInt32.toNat_ofNat_of_lt' (by show width < 2 ^ 32; omega), decide_eq_false_iff_not]
    show ¬ 128 ≤ width
    omega
  have test {temps : TempEnvironment (clightModel program runtime)} :
      HasValue program runtime Memory.empty (declaredParameterValue? allocScalars.parameters
        [.int (UInt32.ofNat width), .long (UInt64.ofNat n), .long (UInt64.ofNat capacity)]) temps
        (.binary .greaterEqual (var "elem_size" ScalarClight.uint32Type) ObjectBody.markMask
          ScalarClight.signedIntType) (.int 0) :=
    .binary (.first (by decide +kernel)) (.int 128 _) fun _ =>
      congrArg (fun truth => some (Scalar.valueOfBool truth)) order
  refine returned_of_bodyRuns (by decide +kernel) (byValue_parameters rfl) rfl
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
    fun {locals temps bodyMemory} entered fresh => .sequence <| .sequence <| .next <|
      .ifThenElse (decision := false) (test bodyMemory (empty_preserved _)) rfl <|
      .next <| .sequence <| .sequence <|
      Made.allocation_runs (u := .int (UInt32.ofNat width)) ready.nodup defines contracts
        structure_size (by decide +kernel) (.first (by decide +kernel))
        (fun _ => congrArg (fun word => some (Value.long word)) (widened (by omega)))
        (.third (by decide +kernel) (by decide +kernel) size_same) few (by omega) fits
        fun {later block _ temps} new room word pointer =>
          Made.finish_runs ready (.tail _ (.tail _ (.tail _ (.head _)))) (by decide +kernel) rfl
            (fun lookup => new (fresh lookup).2)
            (by unfold Memory.State.validBlock at new; omega) room (by omega) word pointer
            (.other (by decide +kernel) (.first (by decide +kernel))) (fun _ => rfl)
            (.other (by decide +kernel) (.second (by decide +kernel) size_same)) (fun _ => rfl)
            trivial
            (.other (by decide +kernel) (.third (by decide +kernel) (by decide +kernel) size_same))
            (fun _ => rfl) trivial
            fun exit cell final leaves => New.leaves entered leaves ⟨block, rfl, new, cell⟩

/-- **The functions `lean_mk_empty_*`** return the object that the function under them returns at
the size 0 and the capacity, for a capacity that is a scalar object. -/
theorem emptyWith_returned {name : String} {function : Clight.Function} {width : List Clight.Expr}
    {arguments : List Value} (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (callee : defined name function ∈ program.input.definitions)
    (absent : cName name ∉ [cName "capacity"]) {n : Nat} (small : n < Source.Model.bound)
    (passes : ∀ {m : Memory.State} {var : Reader}
      {temps : TempEnvironment (clightModel program runtime)},
      temps t2 = some (.long (UInt64.ofNat n)) →
        HasValues program runtime m var temps
          (width ++ [.constInt 0 ScalarClight.signedIntType, .tempVariable t2 size])
          (function.parameters.map Prod.snd) arguments)
    {bytes : Nat} {header : UInt32} {first second : Value}
    (makes : ∀ m, Returned program runtime function arguments m
      (New bytes header first second m)) :
    Returned program runtime (emptyWith name function width) [.long (taggedWord n)] memory
      (New bytes header first second memory) := by
  refine returned_of_bodyRuns (show [cName "capacity"].Nodup from List.pairwise_singleton _ _)
    (byValue_parameters rfl) rfl ⟨fun _ => rfl, trivial⟩
    fun {locals temps bodyMemory} entered fresh => ?_
  obtain ⟨unboxed, kept, unboxing⟩ := (ObjectBody.unbox_reads (program := program)
    (runtime := runtime) (memory := bodyMemory) small).returns
  obtain ⟨_, final, made, ⟨block, rfl, new, cell⟩, run⟩ := makes unboxed
  have capacity {temps : TempEnvironment (clightModel program runtime)} :
      HasValue program runtime Memory.empty (declaredParameterValue?
        (emptyWith name function width).parameters [.long (taggedWord n)]) temps
        (var "capacity" object) (.long (taggedWord n)) := .first object_same
  exact .sequence <| .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, show Inline.isScalar.1 ∉ [cName "capacity"] by decide +kernel⟩
      ((HasValues.cons capacity (fun _ => rfl) .nil) bodyMemory (empty_preserved _))
      (.refl _ _) (layer.call (.tagged (MpzGhost.taggedWord_odd small))) <| .next <|
    .ifThenElse (u := .int 0) (decision := false)
      ((HasValue.unary (u := .int 1) (.temporary temporary_self) fun _ => rfl) bodyMemory
        (empty_preserved _)) rfl <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, show Inline.unbox.1 ∉ [cName "capacity"] by decide +kernel⟩
      ((HasValues.cons capacity (fun _ => rfl) .nil) bodyMemory (empty_preserved _))
      (kept.outside _) unboxing <| .next <|
    .callBack ⟨nodup, callee, absent⟩ (passes temporary_self unboxed (.refl _))
      (made.outside _) run <| .next <|
    .return (value?_set _ _ _) rfl fun final leaves => New.leaves entered leaves
      ⟨block, rfl, fun valid => new (kept.validBlock valid), cell⟩

/-! ## Thunks -/

/-- The size that `lean_align` computes. -/
def aligned (v a : UInt64) : UInt64 := v / a * a + a * (if v % a = 0 then 0 else 1)

/-- **`lean_align`** at an alignment that is not 0. -/
theorem align_reads {v a : UInt64} (positive : a.toNat ≠ 0) :
    Reads program runtime memory align [.long v, .long a] (.long (aligned v a)) := by
  have rest : ∀ m, (clightModel program runtime).binary .mul (.long a) size
      (Scalar.valueOfBool (!(FixedWord.equal (v % a) 0))) ScalarClight.signedIntType m =
        some (.long (a * (if v % a = 0 then 0 else 1))) := fun m => by
    cases zero : FixedWord.equal (v % a) 0 with
    | true =>
      rw [ite_eq_left (UInt64.toBitVec_inj.mp (beq_iff_eq.mp zero))]
      rfl
    | false =>
      rw [ite_eq_right fun same => by rw [same] at zero; exact absurd zero (by decide)]
      rfl
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .next <| .return (.binary
      (.binary (.binary (.first size_same) (.second (by decide +kernel) size_same)
        (quotient_value positive)) (.second (by decide +kernel) size_same) fun _ => rfl)
      (.binary (.second (by decide +kernel) size_same)
        (.binary (v := Scalar.valueOfBool (!(FixedWord.equal (v % a) 0)))
          (.binary (.first size_same) (.second (by decide +kernel) size_same)
            (remainder_value positive)) (.int 0 _) fun _ => rfl) rest) fun _ => rfl) fun _ => rfl

/-- The size of a small object: `n` rounded up to a multiple of 8. -/
def small (n : Nat) : Nat := (n + 7) / 8 * 8

/-- It is what `lean_align` computes, as an `unsigned`. -/
theorem aligned_small {n : Nat} (few : n ≤ 1024) :
    aligned (UInt64.ofNat n) 8 = UInt64.ofNat (small n) := by
  have word : (UInt64.ofNat n).toNat = n :=
    UInt64.toNat_ofNat_of_lt' (by show n < 2 ^ 64; omega)
  have eight : (8 : UInt64).toNat = 8 := rfl
  have rounded : (UInt64.ofNat (small n)).toNat = small n :=
    UInt64.toNat_ofNat_of_lt' (by show (n + 7) / 8 * 8 < 2 ^ 64; omega)
  have quotient : (UInt64.ofNat n / 8 * 8).toNat = n / 8 * 8 := by
    rw [UInt64.toNat_mul, UInt64.toNat_div, word, eight]
    exact Nat.mod_eq_of_lt (by omega)
  apply UInt64.toNat_inj.mp
  unfold aligned
  by_cases whole : UInt64.ofNat n % 8 = 0
  · have even : n % 8 = 0 := by
      have remainder := congrArg UInt64.toNat whole
      rwa [UInt64.toNat_mod, word, eight] at remainder
    rw [ite_eq_left whole, UInt64.toNat_add, quotient, rounded]
    show (n / 8 * 8 + 0) % 2 ^ 64 = (n + 7) / 8 * 8
    omega
  · have odd : n % 8 ≠ 0 := fun even => whole (UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_mod, word, eight]
      exact even))
    rw [ite_eq_right whole, UInt64.toNat_add, quotient, rounded]
    show (n / 8 * 8 + 8) % 2 ^ 64 = (n + 7) / 8 * 8
    omega

/-- **`lean_alloc_small_object`** at a size up to 1024 returns a new block with room for the size
rounded up to a multiple of 8, which is the field `m_cs_sz` of the header. The other bits of that
word are those of some word that was there. -/
theorem allocSmall_returned (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (aligns : defined "lean_align" align ∈ program.input.definitions)
    {left : Memory.State → Nat → UInt32}
    (allocates : coldFunction (Contract.allocSmallObjectEntry left) ∈ program.input.definitions)
    {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf [Contract.allocSmallObjectEntry left] runtime ghost)
    {n : Nat} (positive : 0 < n) (few : n ≤ 1024) :
    Returned program runtime allocSmall [.int (UInt32.ofNat n)] memory fun final v =>
      ∃ block : Block, v = .pointer block Offset.zero ∧ ¬ memory.validBlock block ∧
        Room final block (small n) ∧ ∃ word,
          final.load .int32 block 4 = some (.int (Contract.allocatedWord (small n) word)) := by
  have large : 8 ≤ small n := by unfold small; omega
  have bounded : small n ≤ 1024 := by unfold small; omega
  have multiple : small n % 8 = 0 := by unfold small; omega
  have narrowed : ∀ m, (clightModel program runtime).cast (.long (aligned (UInt64.ofNat n) 8)) size
      ScalarClight.uint32Type m = some (.int (UInt32.ofNat (small n))) := fun m => by
    rw [aligned_small few]
    refine congrArg (fun word => some (Value.int word)) (UInt32.toNat_inj.mp ?_)
    show ((UInt64.ofNat (small n)).toBitVec.truncate 32).toNat = _
    rw [BitVec.toNat_setWidth]
    show (UInt64.ofNat (small n)).toNat % 2 ^ 32 = _
    rw [UInt64.toNat_ofNat_of_lt' (by show small n < 2 ^ 64; omega),
      UInt32.toNat_ofNat_of_lt' (by show small n < 2 ^ 32; omega)]
    omega
  have order : ∀ m, (clightModel program runtime).binary .lessEqual (.int (UInt32.ofNat (small n)))
      ScalarClight.uint32Type (.long 1024) size m = some (.int 1) := fun m => by
    show some (Scalar.valueOfBool (FixedWord.unsignedLessEqual
      (Word32.toLong .unsigned (UInt32.ofNat (small n))) (1024 : UInt64))) = _
    rw [widened (by omega)]
    have holds : FixedWord.unsignedLessEqual (UInt64.ofNat (small n)) (1024 : UInt64) = true := by
      show decide ((UInt64.ofNat (small n)).toNat ≤ 1024) = true
      rw [UInt64.toNat_ofNat_of_lt' (by show small n < 2 ^ 64; omega)]
      exact decide_eq_true bounded
    rw [holds]
    rfl
  have passed {temps : TempEnvironment (clightModel program runtime)} :
      HasValues program runtime Memory.empty
        (declaredParameterValue? allocSmall.parameters [.int (UInt32.ofNat n)]) temps
        [var "sz" ScalarClight.uint32Type, .constInt 8 ScalarClight.signedIntType] [size, size]
        [.long (UInt64.ofNat n), .long 8] :=
    .cons (.first (by decide +kernel))
      (fun _ => congrArg (fun word => some (Value.long word)) (widened (by omega))) <|
      .cons (.int 8 _) (fun _ => rfl) .nil
  refine returned_of_bodyRuns (by decide +kernel) (byValue_parameters rfl) rfl ⟨fun _ => rfl, trivial⟩
    fun {locals temps bodyMemory} entered fresh => ?_
  obtain ⟨rounded, kept, rounds⟩ := (align_reads (program := program) (runtime := runtime)
    (memory := bodyMemory) (v := UInt64.ofNat n) (a := 8) (by decide)).returns
  refine .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, aligns, by decide +kernel⟩
      (passed bodyMemory (empty_preserved _))
      (kept.outside _) rounds <| .next <|
    .assign (.head _) (.int _ _ _) temporary_self (narrowed _)
      fun _ assigned lookup assignment => ?_
  obtain ⟨after, taken, keptNew, room, word⟩ :=
    Contract.allocSmallObject_exists left ghost assigned large bounded multiple
  have frontier : bodyMemory.nextBlock.toNat ≤ assigned.nextBlock.toNat := by
    rw [Memory.nextBlock_assignLocation assignment]
    exact kept.frontierMonotone
  have new : ¬ bodyMemory.validBlock assigned.nextBlock := by
    unfold Memory.State.validBlock
    omega
  exact .next <| .sequence <| .sequence <| .next <|
    .ifThenElse (u := .int 1) (decision := true)
      ((HasValue.binary (a := .int (UInt32.ofNat (small n))) (b := .long 1024)
        (.assigned (by decide +kernel))
        (.binary (.int 128 _) (fun _ _ => rfl) fun _ => rfl) order) assigned (empty_preserved _))
      rfl <|
    .sequence <| .sequence <| .next <|
    .external ⟨nodup, allocates, by decide +kernel⟩
      ((HasValues.cons (.assigned (by decide +kernel)) (fun _ => rfl) .nil) assigned
        (empty_preserved _)) (keptNew.outside _)
      (contracts.call (.entry (List.mem_singleton_self _) rfl rfl taken)) <| .next <|
    .return temporary_self rfl fun final leaves =>
      have agrees := leaves.agrees _ (.inr new)
      ⟨_, rfl, fun valid => new (entered.validBlock valid), room.agrees agrees (by
        unfold Memory.State.validBlock
        rw [leaves.frontier]
        exact room.valid), _, by rw [← agrees.load]; exact word⟩

/-- **`lean_thunk_pure`** returns a new thunk object with one owner that has the value. -/
theorem thunkPure_returned (ready : Made.thunk.Ready program)
    (aligns : defined "lean_align" align ∈ program.input.definitions)
    {left : Memory.State → Nat → UInt32}
    (allocates : coldFunction (Contract.allocSmallObjectEntry left) ∈ program.input.definitions)
    (smalls : defined "lean_alloc_small_object" allocSmall ∈ program.input.definitions)
    {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf [Contract.allocSmallObjectEntry left] runtime ghost)
    (structure_size : Concrete.sizeOf program.composites Made.thunk.type = 24) {v : Value}
    (canonical : Scalar.CanonicalFor object v) :
    Returned program runtime thunkPure [v] memory
      (New 24 (headerWord (sizeFieldCarrier 24) Made.thunk.tag 0) v (.long 0) memory) := by
  have sized {var : Reader} {temps : TempEnvironment (clightModel program runtime)} :
      HasValue program runtime Memory.empty var temps (.sizeOf Made.thunk.type size) (.long 24) :=
    fun _ _ => congrArg (fun bytes => some ((clightModel program runtime).sizeValue bytes))
      structure_size
  refine returned_of_bodyRuns (by decide +kernel) (byValue_parameters rfl) rfl
    ⟨ObjectBody.canonical_casts canonical, trivial⟩ fun {locals temps bodyMemory} entered fresh => ?_
  obtain ⟨_, after, kept, ⟨block, rfl, new, room, _, word⟩, run⟩ := allocSmall_returned
    (memory := bodyMemory) ready.nodup aligns allocates contracts (n := 24) (by decide) (by decide)
  exact .sequence <| .sequence <| .sequence <| .next <|
    .callBack ⟨ready.nodup, smalls, by decide +kernel⟩
      ((HasValues.cons sized (fun _ => rfl) .nil) bodyMemory (empty_preserved _))
      (kept.outside _) run <|
    Made.finish_runs (u := .int 0) ready (.tail _ (.head _)) (by decide +kernel) rfl
      (fun lookup => new (fresh lookup).2)
      (by unfold Memory.State.validBlock at new; omega) room (by decide) word (ite_eq_left rfl)
      (.int 0 _) (fun _ => rfl) (.other (by decide +kernel) (.first object_same))
      (ObjectBody.canonical_casts canonical) canonical (.cast (.int 0 _) fun _ => rfl)
      (fun _ => rfl) trivial fun exit cell final leaves => New.leaves entered leaves ⟨block, rfl, new, cell⟩

end CertiLean.Tactic.Header.Inline
