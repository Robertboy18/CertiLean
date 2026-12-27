/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.Counts

/-!
# The Clight bodies of the functions that write into arrays

CompCert 3.18 Clight of the `static inline` functions of `lean.h` (Lean 4.37.0) that write an
element, the size or the mark of an array, a scalar array or a string, before `SimplLocals`, in the
style of `ObjectBodies`. The numbers of the temporaries `_t'1`, `_t'2` have no effect on what a body
does.

* `declare`, `returned`, `release`: the statements `T x = value;`, `return value;` and
  `lean_dec(e);`, with the calls that C evaluates first.
* `Shape.ensureExclusive`: the function that copies an object with more than one owner. The bodies
  of the writes start with a call of it (`Shape.owner`).
* `testScalar`: the statement `t = lean_is_scalar(e);`.
* `uset`, `arraySwap` and the others: the writes.
* `checked`: the form of the accesses of an array that test the index, `arrayGetBang` and
  `arraySetBang`.

This module holds definitions only.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ObjectBody

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (signedIntType boolType)
open CertiLean.CompCert.V318.Clight (Expr CType Statement noAttr)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- `lean_object **`, a pointer to a slot of an array. -/
abbrev slot : CType := .pointer object noAttr

/-! ## Statements -/

/-- The declaration `type x = value;`, after the calls that `value` contains. -/
def declare (x : String) (type : CType) (calls : List Called) (value : Expr) : Statement :=
  .sequence (Statement.makeSeq (calls.map Called.statement)) (.assign (var x type) value)

/-- `return value;`, after the calls that `value` contains. -/
def returned (calls : List Called) (value : Expr) : Statement :=
  .sequence (Statement.makeSeq (calls.map Called.statement)) (.return (some value))

/-- `place = value;`, after the calls that `place` contains. -/
def store (calls : List Called) (place value : Expr) : Statement :=
  Statement.makeSeq (calls.map Called.statement ++ [.assign place value])

/-- `lean_dec(e);`. -/
def release (e : Expr) : Statement :=
  Statement.makeSeq [.call none
    (.variable Inline.dec.1 (ClightSemantics.functionType decBody)) [e]]

/-- `lean_inc(e);`. -/
def retain (e : Expr) : Statement :=
  Statement.makeSeq [.call none (.variable Inline.inc.1
    (.function [object] .void Clight.defaultCallingConvention)) [e]]

/-- `return f(e₁, …);` of a function of the runtime library that returns an object. -/
def returnedExternal (temporary : Clight.Ident) (name : String) (parameters : List CType)
    (arguments : List Expr) : Statement :=
  .sequence (Statement.makeSeq [.call (some temporary) (.variable (cName name)
      (.function parameters object Clight.defaultCallingConvention)) arguments])
    (.return (some (.tempVariable temporary object)))

/-- `if (condition) yes else no`, after the calls that `condition` contains. -/
def branch (calls : List Called) (condition : Expr) (yes no : Statement) : Statement :=
  .sequence (Statement.makeSeq (calls.map Called.statement)) (.ifThenElse condition yes no)

/-- `temporary = lean_is_scalar(e);`. -/
def testScalar (temporary : Clight.Ident) (e : Expr) : Statement :=
  .call (some temporary) (.variable Inline.isScalar.1
    (.function [object] ScalarClight.uint8Type Clight.defaultCallingConvention)) [e]

/-- `!temporary`, of a temporary that holds the result of `lean_is_scalar`. -/
def negated (temporary : Clight.Ident) : Expr :=
  .unary .notBool (.tempVariable temporary ScalarClight.uint8Type) signedIntType

/-! ## Exclusive objects -/

namespace Shape

/-- The name of the parameter that takes the object. -/
def parameter : Shape → String
  | .array | .sarray => "a"
  | .string => "s"

/-- The name of the function that copies an object with more than one owner. -/
def exclusiveName : Shape → String
  | .array => "lean_ensure_exclusive_array"
  | .sarray => "lean_sarray_ensure_exclusive"
  | .string => "lean_string_ensure_exclusive"

/-- The temporaries and the statement of the copy:
`return lean_copy_expand_array_nonlinear(a, false);` for an array,
`return lean_copy_sarray_nonlinear(a, lean_sarray_capacity(a));` for a scalar array and
`return lean_copy_string_nonlinear(s, lean_string_capacity(s));` for a string. -/
def copy (shape : Shape) : List (Clight.Ident × CType) × Statement :=
  let copied (name : String) (type : CType) (temporary : Clight.Ident) (value : Expr) : Statement :=
    .call (some temporary) (.variable (cName name)
      (.function [object, type] object Clight.defaultCallingConvention))
      [var shape.parameter object, value]
  let sized (capacity name : String) : List (Clight.Ident × CType) × Statement :=
    ([(t3, object), (t2, size)],
      .sequence (Statement.makeSeq [
          (Called.mk t2 (cName capacity) (shape.word "m_capacity")
            [var shape.parameter object]).statement,
          copied name size t3 (.tempVariable t2 size)])
        (.return (some (.tempVariable t3 object))))
  match shape with
  | .array => ([(t2, object)],
      .sequence (Statement.makeSeq [
          copied "lean_copy_expand_array_nonlinear" boolType t2 (.constInt 0 signedIntType)])
        (.return (some (.tempVariable t2 object))))
  | .sarray => sized "lean_sarray_capacity" "lean_copy_sarray_nonlinear"
  | .string => sized "lean_string_capacity" "lean_copy_string_nonlinear"

/-- `lean_obj_res lean_ensure_exclusive_array(lean_obj_arg a) {
if (lean_is_exclusive(a)) return a; return lean_copy_expand_array_nonlinear(a, false); }`, and the
same for the other two structures. -/
def ensureExclusive (shape : Shape) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName shape.parameter, object)]
  variables := []
  temporaries := shape.copy.1 ++ [(t1, boolType)]
  body :=
    .sequence (branch
        [⟨t1, exclusiveNames.isExclusive,
          GeneratedMain.DataRuntimeHeaderClight.isExclusiveFunction exclusiveNames,
          [var shape.parameter object]⟩]
        (.tempVariable t1 boolType) (returned [] (var shape.parameter object)) .skip)
      shape.copy.2

/-- The declaration `lean_object * r = lean_ensure_exclusive_array(a);`. -/
def owner (shape : Shape) : Statement :=
  declare "r" object
    [⟨t1, cName shape.exclusiveName, shape.ensureExclusive, [var shape.parameter object]⟩]
    (.tempVariable t1 object)

end Shape

/-! ## Elements -/

/-- The write of one element,
```c
lean_object * f(lean_obj_arg a, size_t i, T v) {
    lean_object * r = lean_ensure_exclusive_array(a);
    T * it = data(r) + i;
    released
    *it = v;
    return r;
}
```
`lean_array_uset` with `lean_dec(*it);` for `released`, and `lean_byte_array_uset` and
`lean_float_array_uset`, which have no such statement. -/
def uset (shape : Shape) (data : String) (function : Clight.Function) (type : CType)
    (value : String) (released : List Statement) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object), (cName "i", size), (cName value, type)]
  variables := [(cName "r", object), (cName "it", .pointer type noAttr)]
  temporaries := [(t2, .pointer type noAttr), (t1, object)]
  body :=
    .sequence shape.owner <|
    .sequence (declare "it" (.pointer type noAttr) [⟨t2, cName data, function, [var "r" object]⟩]
      (.binary .add (.tempVariable t2 (.pointer type noAttr)) (var "i" size)
        (.pointer type noAttr))) <|
    released.foldr .sequence <|
    .sequence (store [] (.dereference (var "it" (.pointer type noAttr)) type) (var value type)) <|
    returned [] (var "r" object)

/-- `lean_object ** lean_array_cptr(lean_object * o) { return lean_to_array(o)->m_data; }`. -/
abbrev arrayData : Clight.Function := Shape.array.cptr object

/-- `lean_array_uset`. -/
def arrayUset : Clight.Function :=
  uset .array "lean_array_cptr" arrayData object "v" [release (.dereference (var "it" slot) object)]

/-- `lean_byte_array_uset` and `lean_float_array_uset`. -/
def scalarUset : CertiLean.Source.Model.ScalarKind → Clight.Function
  | .byte => uset .sarray "lean_sarray_cptr" (Shape.sarray.cptr ScalarClight.uint8Type)
      ScalarClight.uint8Type "v" []
  | .float => uset .sarray "lean_float_array_cptr" floatData ScalarClight.float64Type "d" []

/-- The C name of `scalarUset`. -/
def scalarUsetName : CertiLean.Source.Model.ScalarKind → String
  | .byte => "lean_byte_array_uset"
  | .float => "lean_float_array_uset"

/-- `lean_object * f(lean_obj_arg a, b_lean_obj_arg i, T v) { return g(a, lean_unbox(i), v); }`:
`lean_array_fset`, `lean_byte_array_fset` and `lean_float_array_fset`. -/
def fset (name value : String) (type : CType) (function : Clight.Function) : Clight.Function :=
  straight object [(cName "a", object), (cName "i", object), (cName value, type)]
    [⟨t1, Inline.unbox.1, unbox, [var "i" object]⟩,
      ⟨t2, cName name, function, [var "a" object, .tempVariable t1 size, var value type]⟩]
    (.tempVariable t2 object)

/-- The name of the parameter for the element in `scalarSet` and in the `fset` of scalar arrays. -/
def scalarValue : CertiLean.Source.Model.ScalarKind → String
  | .byte => "b"
  | .float => "d"

/-- `lean_byte_array_set` (lean.h:1347-1358)
```c
static inline lean_obj_res lean_byte_array_set(lean_obj_arg a, b_lean_obj_arg i, uint8_t b) {
    if (!lean_is_scalar(i)) {
        return a;
    } else {
        size_t idx = lean_unbox(i);
        if (idx >= lean_sarray_size(a)) {
            return a;
        } else {
            return lean_byte_array_uset(a, idx, b);
        }
    }
}
```
and `lean_float_array_set`, which takes a `double d`. -/
def scalarSet (kind : CertiLean.Source.Model.ScalarKind) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object), (cName "i", object), (cName (scalarValue kind), element kind)]
  variables := [(cName "idx", size)]
  temporaries := [(t4, object), (t3, size), (t2, size), (t1, ScalarClight.uint8Type)]
  body :=
    .sequence (Statement.makeSeq [testScalar t1 (var "i" object)]) <|
    .ifThenElse (negated t1) (returned [] (var "a" object)) <|
    .sequence (declare "idx" size [⟨t2, Inline.unbox.1, unbox, [var "i" object]⟩]
      (.tempVariable t2 size)) <|
    branch [⟨t3, cName "lean_sarray_size", Shape.sarray.word "m_size", [var "a" object]⟩]
      (.binary .greaterEqual (var "idx" size) (.tempVariable t3 size) signedIntType)
      (returned [] (var "a" object))
      (returned [⟨t4, cName (scalarUsetName kind), scalarUset kind,
        [var "a" object, var "idx" size, var (scalarValue kind) (element kind)]⟩]
        (.tempVariable t4 object))

/-! ## Arrays -/

/-- `lean_array_pop` (lean.h:1192-1202)
```c
static inline lean_object * lean_array_pop(lean_obj_arg a) {
    lean_object * r  = lean_ensure_exclusive_array(a);
    size_t sz = lean_to_array(r)->m_size;
    lean_object ** last;
    if (sz == 0) return r;
    sz--;
    last = lean_array_cptr(r) + sz;
    lean_to_array(r)->m_size = sz;
    lean_dec(*last);
    return r;
}
``` -/
def arrayPop : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object)]
  variables := [(cName "r", object), (cName "sz", size), (cName "last", slot)]
  temporaries := [(t4, Shape.array.pointer), (t3, slot), (t2, Shape.array.pointer), (t1, object)]
  body :=
    .sequence Shape.array.owner <|
    .sequence (declare "sz" size [Shape.array.called t2 (var "r" object)]
      (Shape.array.member "m_size" size t2)) <|
    .sequence (branch [] (.binary .equal (var "sz" size) (.constInt 0 signedIntType) signedIntType)
      (returned [] (var "r" object)) .skip) <|
    .sequence (store [] (var "sz" size)
      (.binary .sub (var "sz" size) (.constInt 1 signedIntType) size)) <|
    .sequence (declare "last" slot [⟨t3, cName "lean_array_cptr", arrayData, [var "r" object]⟩]
      (.binary .add (.tempVariable t3 slot) (var "sz" size) slot)) <|
    .sequence (store [Shape.array.called t4 (var "r" object)] (Shape.array.member "m_size" size t4)
      (var "sz" size)) <|
    .sequence (release (.dereference (var "last" slot) object)) <|
    returned [] (var "r" object)

/-- `lean_array_uswap` (lean.h:1204-1211)
```c
static inline lean_object * lean_array_uswap(lean_obj_arg a, size_t i, size_t j) {
    lean_object * r   = lean_ensure_exclusive_array(a);
    lean_object ** it = lean_array_cptr(r);
    lean_object * v1  = it[i];
    it[i]        = it[j];
    it[j]        = v1;
    return r;
}
``` -/
def arrayUswap : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object), (cName "i", size), (cName "j", size)]
  variables := [(cName "r", object), (cName "it", slot), (cName "v1", object)]
  temporaries := [(t2, slot), (t1, object)]
  body :=
    .sequence Shape.array.owner <|
    .sequence (declare "it" slot [⟨t2, cName "lean_array_cptr", arrayData, [var "r" object]⟩]
      (.tempVariable t2 slot)) <|
    .sequence (declare "v1" object [] (index (var "it" slot) (var "i" size) object)) <|
    .sequence (store [] (index (var "it" slot) (var "i" size) object)
      (index (var "it" slot) (var "j" size) object)) <|
    .sequence (store [] (index (var "it" slot) (var "j" size) object) (var "v1" object)) <|
    returned [] (var "r" object)

/-- `lean_object * lean_array_fswap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
return lean_array_uswap(a, lean_unbox(i), lean_unbox(j)); }`. -/
def arrayFswap : Clight.Function :=
  straight object [(cName "a", object), (cName "i", object), (cName "j", object)]
    [⟨t1, Inline.unbox.1, unbox, [var "i" object]⟩, ⟨t2, Inline.unbox.1, unbox, [var "j" object]⟩,
      ⟨t3, cName "lean_array_uswap", arrayUswap,
        [var "a" object, .tempVariable t1 size, .tempVariable t2 size]⟩]
    (.tempVariable t3 object)

/-- `lean_array_swap` (lean.h:1217-1225)
```c
static inline lean_object * lean_array_swap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
    if (!lean_is_scalar(i) || !lean_is_scalar(j)) return a;
    size_t ui = lean_unbox(i);
    size_t uj = lean_unbox(j);
    size_t sz = lean_to_array(a)->m_size;
    if (ui >= sz || uj >= sz) return a;
    return lean_array_uswap(a, ui, uj);
}
``` -/
def arraySwap : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object), (cName "i", object), (cName "j", object)]
  variables := [(cName "ui", size), (cName "uj", size), (cName "sz", size)]
  temporaries := [(t8, object), (t7, signedIntType), (t6, Shape.array.pointer), (t5, size),
    (t4, size), (t3, ScalarClight.uint8Type), (t2, signedIntType), (t1, ScalarClight.uint8Type)]
  body :=
    let outside (name : String) : Expr :=
      .binary .greaterEqual (var name size) (var "sz" size) signedIntType
    .sequence (.sequence (Statement.makeSeq [testScalar t1 (var "i" object),
        .ifThenElse (negated t1) (.setTemp t2 ScalarClight.one)
          (Statement.makeSeq [testScalar t3 (var "j" object),
            .setTemp t2 (.cast (negated t3) boolType)])])
      (.ifThenElse (.tempVariable t2 signedIntType) (returned [] (var "a" object)) .skip)) <|
    .sequence (declare "ui" size [⟨t4, Inline.unbox.1, unbox, [var "i" object]⟩]
      (.tempVariable t4 size)) <|
    .sequence (declare "uj" size [⟨t5, Inline.unbox.1, unbox, [var "j" object]⟩]
      (.tempVariable t5 size)) <|
    .sequence (declare "sz" size [Shape.array.called t6 (var "a" object)]
      (Shape.array.member "m_size" size t6)) <|
    .sequence (.sequence (Statement.makeSeq [
        .ifThenElse (outside "ui") (.setTemp t7 ScalarClight.one)
          (Statement.makeSeq [.setTemp t7 (.cast (outside "uj") boolType)])])
      (.ifThenElse (.tempVariable t7 signedIntType) (returned [] (var "a" object)) .skip)) <|
    returned [⟨t8, cName "lean_array_uswap", arrayUswap,
      [var "a" object, var "ui" size, var "uj" size]⟩] (.tempVariable t8 object)

/-! ## Checked accesses of arrays -/

/-- The body of a checked access,
```c
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_array_size(a)) inside
    }
    outside
``` -/
def checked (inside outside : Statement) : Statement :=
  .sequence (.sequence (Statement.makeSeq [testScalar t1 (var "i" object)])
    (.ifThenElse (.tempVariable t1 ScalarClight.uint8Type)
      (.sequence (declare "idx" size [⟨t2, Inline.unbox.1, unbox, [var "i" object]⟩]
          (.tempVariable t2 size))
        (branch [⟨t3, cName "lean_array_size", Shape.array.word "m_size", [var "a" object]⟩]
          (.binary .less (var "idx" size) (.tempVariable t3 size) signedIntType) inside .skip))
      .skip)) outside

/-- `lean_array_uget` (lean.h:1099-1102)
```c
static inline lean_object * lean_array_uget(b_lean_obj_arg a, size_t i) {
    lean_object * r = lean_array_get_core(a, i); lean_inc(r);
    return r;
}
``` -/
def arrayUget : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object), (cName "i", size)]
  variables := [(cName "r", object)]
  temporaries := [(t1, object)]
  body :=
    .sequence (declare "r" object
      [⟨t1, cName "lean_array_get_core", arrayGetCore, [var "a" object, var "i" size]⟩]
      (.tempVariable t1 object)) <|
    .sequence (retain (var "r" object)) <|
    returned [] (var "r" object)

/-- The read of an element or of the default value, with `f` for `name` and `function`:
`lean_array_get` (lean.h:1114-1127) with `lean_array_uget` and `lean_array_get_borrowed`
(lean.h:1128-1141) with `lean_array_get_core`.
```c
static inline lean_object * lean_array_get(b_lean_obj_arg def_val, b_lean_obj_arg a,
    b_lean_obj_arg i) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_array_size(a)) {
            return f(a, idx);
        }
    }
    lean_inc(def_val);
    return lean_array_get_panic(def_val);
}
``` -/
def arrayGetBang (name : String) (function : Clight.Function) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "def_val", object), (cName "a", object), (cName "i", object)]
  variables := [(cName "idx", size)]
  temporaries := [(t5, object), (t4, object), (t3, size), (t2, size), (t1, ScalarClight.uint8Type)]
  body := checked
    (returned [⟨t4, cName name, function, [var "a" object, var "idx" size]⟩]
      (.tempVariable t4 object))
    (.sequence (retain (var "def_val" object))
      (returnedExternal t5 "lean_array_get_panic" [object] [var "def_val" object]))

/-- `lean_array_set` (lean.h:1183-1190)
```c
static inline lean_object * lean_array_set(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_array_size(a))
            return lean_array_uset(a, idx, v);
    }
    return lean_array_set_panic(a, v);
}
``` -/
def arraySetBang : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object), (cName "i", object), (cName "v", object)]
  variables := [(cName "idx", size)]
  temporaries := [(t5, object), (t4, object), (t3, size), (t2, size), (t1, ScalarClight.uint8Type)]
  body := checked
    (returned [⟨t4, cName "lean_array_uset", arrayUset,
      [var "a" object, var "idx" size, var "v" object]⟩] (.tempVariable t4 object))
    (returnedExternal t5 "lean_array_set_panic" [object, object] [var "a" object, var "v" object])

/-! ## Thunks -/

/-- `lean_thunk_object`. -/
def thunk : CType := .struct (cName "lean_thunk_object") noAttr

/-- `lean_thunk_object * lean_to_thunk(lean_object * o) { return (lean_thunk_object*)(o); }`. -/
def thunkCast : Clight.Function :=
  straight (.pointer thunk noAttr) [(cName "o", object)] []
    (.cast (var "o" object) (.pointer thunk noAttr))

/-- `lean_thunk_get` (lean.h:1596-1600)
```c
static inline b_lean_obj_res lean_thunk_get(b_lean_obj_arg t) {
    lean_object * r = lean_to_thunk(t)->m_value;
    if (r) return r;
    return lean_thunk_get_core(t);
}
```
The field `m_value` is `_Atomic`. Clight has no atomic access, so the load is an ordinary one. -/
def thunkGet : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "t", object)]
  variables := [(cName "r", object)]
  temporaries := [(t2, object), (t1, .pointer thunk noAttr)]
  body :=
    .sequence (declare "r" object [⟨t1, cName "lean_to_thunk", thunkCast, [var "t" object]⟩]
      (.field (.dereference (.tempVariable t1 (.pointer thunk noAttr)) thunk) (cName "m_value")
        object)) <|
    .sequence (branch [] (var "r" object) (returned [] (var "r" object)) .skip) <|
    returnedExternal t2 "lean_thunk_get_core" [object] [var "t" object]

/-- `lean_thunk_get_own` (lean.h:1603-1607)
```c
static inline lean_obj_res lean_thunk_get_own(b_lean_obj_arg t) {
    lean_object * r = lean_thunk_get(t);
    lean_inc(r);
    return r;
}
``` -/
def thunkGetOwn : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "t", object)]
  variables := [(cName "r", object)]
  temporaries := [(t1, object)]
  body :=
    .sequence (declare "r" object [⟨t1, cName "lean_thunk_get", thunkGet, [var "t" object]⟩]
      (.tempVariable t1 object)) <|
    .sequence (retain (var "r" object)) <|
    returned [] (var "r" object)

end CertiLean.Tactic.Header.Inline.ObjectBody
