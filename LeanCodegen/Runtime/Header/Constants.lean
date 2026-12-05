/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Runtime constants of the pinned `lean.h`

This file is generated from `lean.h`
(sha256 `eb951e1171d39b828e7ad60aed0b90759598b678bfe58cf85c65a1559c021bf9`).
Do not edit it: regenerate it after a toolchain change.

`LeanHeader.constants` holds the values of `lean.h` compiled for x86-64 LP64: the macros
(`#define`, by line), the bit positions of the header bit-fields `m_cs_sz`, `m_other` and
`m_tag` in the 64-bit image of `lean_object`, and `sizeof` and `offsetof` of the object
structures. `LeanCodegen.Runtime.Header.ConstantsAgree` proves every definition of the
repository that restates one of them equal to its field. The module imports nothing, so
any module can use it.
-/

namespace LeanCodegen.LeanHeader

/-- The runtime constants of `lean.h` that the repository restates. -/
structure Constants where
  /--
  `LeanMaxCtorTag` (`lean.h:101`): the largest constructor tag; `lean_alloc_ctor` asserts
  `tag <= LeanMaxCtorTag`.
  -/
  maxCtorTag : Nat
  /-- `LeanPromise` (`lean.h:102`): the tag of a promise. -/
  promiseTag : Nat
  /-- `LeanClosure` (`lean.h:103`): the tag of a closure. -/
  closureTag : Nat
  /-- `LeanArray` (`lean.h:104`): the tag of an array. -/
  arrayTag : Nat
  /-- `LeanStructArray` (`lean.h:105`): the tag of a structure array. -/
  structArrayTag : Nat
  /-- `LeanScalarArray` (`lean.h:106`): the tag of a scalar array. -/
  scalarArrayTag : Nat
  /-- `LeanString` (`lean.h:107`): the tag of a string. -/
  stringTag : Nat
  /-- `LeanMPZ` (`lean.h:108`): the tag of a big number. -/
  mpzTag : Nat
  /-- `LeanThunk` (`lean.h:109`): the tag of a thunk. -/
  thunkTag : Nat
  /-- `LeanTask` (`lean.h:110`): the tag of a task. -/
  taskTag : Nat
  /-- `LeanRef` (`lean.h:111`): the tag of a reference. -/
  refTag : Nat
  /-- `LeanExternal` (`lean.h:112`): the tag of an external object. -/
  externalTag : Nat
  /-- `LeanReserved` (`lean.h:113`): the reserved tag. -/
  reservedTag : Nat
  /--
  `LEAN_MAX_CTOR_FIELDS` (`lean.h:115`): `lean_alloc_ctor` asserts
  `num_objs < LEAN_MAX_CTOR_FIELDS`.
  -/
  maxCtorFields : Nat
  /--
  `LEAN_MAX_CTOR_SCALARS_SIZE` (`lean.h:116`): `lean_alloc_ctor` asserts
  `scalar_sz < LEAN_MAX_CTOR_SCALARS_SIZE`.
  -/
  maxCtorScalarsSize : Nat
  /--
  `LEAN_CLOSURE_MAX_ARGS` (`lean.h:31`): the largest number of arguments of a closure call without
  an argument array.
  -/
  closureMaxArgs : Nat
  /-- `LEAN_LINEAR_MARK_MASK` (`lean.h:231`): the linearity marker bit of `m_other`. -/
  linearMarkMask : Nat
  /--
  `LEAN_RC_STICKY` (`lean.h:651`): once a count is at or below it, increments no longer change the
  count.
  -/
  rcSticky : Int
  /--
  `LEAN_RC_STICKY_DROP` (`lean.h:652`): once a count is at or below it, decrements no longer change
  the count.
  -/
  rcStickyDrop : Int
  /--
  `LEAN_RC_INC_MAX` (`lean.h:679`): the largest `n` that `lean_inc_ref_n` adds inline; it passes
  larger ones to `lean_inc_ref_huge_n`.
  -/
  rcIncMax : Nat
  /--
  `LEAN_RC_STUCK_ST` (`lean.h:688`): an overflowing single-threaded count ends at or below it.
  -/
  rcStuckSt : Int
  /--
  `LEAN_MAX_SMALL_NAT` (`lean.h:1615`): the largest natural number that `lean_box` represents
  (`SIZE_MAX >> 1`).
  -/
  maxSmallNat : Nat
  /-- `sizeof(lean_object)` (`lean.h:166`): the size of the object header. -/
  objectSize : Nat
  /--
  `offsetof(lean_ctor_object, m_objs)` (`lean.h:203`): the offset of the first object field of a
  constructor.
  -/
  ctorObjectsOffset : Nat
  /-- The byte offset of the header word holding `m_cs_sz`, `m_other` and `m_tag` (`lean.h:166`). -/
  headerWordOffset : Nat
  /-- The first bit of `m_cs_sz` in the header word (`lean.h:166`). -/
  csSzBit : Nat
  /-- The width in bits of `m_cs_sz` (`lean.h:166`). -/
  csSzWidth : Nat
  /-- The first bit of `m_other` in the header word (`lean.h:166`). -/
  otherBit : Nat
  /-- The width in bits of `m_other` (`lean.h:166`). -/
  otherWidth : Nat
  /-- The first bit of `m_tag` in the header word (`lean.h:166`). -/
  tagBit : Nat
  /-- The width in bits of `m_tag` (`lean.h:166`). -/
  tagWidth : Nat
  /--
  `sizeof` of the object structures of `lean.h`, in the order of `ToClight.Objects.typeNames`.
  -/
  objectSizes : List (String × Nat)
  /--
  `offsetof` of the members of the object structures of `lean.h`, in the order of
  `EmitC.LP64ClightContext.objectMemberOffsets`.
  -/
  objectMemberOffsets : List (String × String × Nat)

/-- The runtime constants of the pinned `lean.h` on x86-64 LP64. -/
def constants : Constants where
  maxCtorTag := 243
  promiseTag := 244
  closureTag := 245
  arrayTag := 246
  structArrayTag := 247
  scalarArrayTag := 248
  stringTag := 249
  mpzTag := 250
  thunkTag := 251
  taskTag := 252
  refTag := 253
  externalTag := 254
  reservedTag := 255
  maxCtorFields := 256
  maxCtorScalarsSize := 1024
  closureMaxArgs := 16
  linearMarkMask := 128
  rcSticky := -1879048192
  rcStickyDrop := -1610612736
  rcIncMax := 65536
  rcStuckSt := -2147418112
  maxSmallNat := 9223372036854775807
  objectSize := 8
  ctorObjectsOffset := 8
  headerWordOffset := 4
  csSzBit := 0
  csSzWidth := 16
  otherBit := 16
  otherWidth := 8
  tagBit := 24
  tagWidth := 8
  objectSizes := [
    ("lean_object", 8), ("lean_ctor_object", 8), ("lean_array_object", 24),
    ("lean_sarray_object", 24), ("lean_string_object", 32), ("lean_closure_object", 24),
    ("lean_ref_object", 16), ("lean_thunk_object", 24), ("lean_task_imp", 32),
    ("lean_task_object", 24)]
  objectMemberOffsets := [
    ("lean_object", "m_rc", 0), ("lean_ctor_object", "m_header", 0),
    ("lean_ctor_object", "m_objs", 8), ("lean_array_object", "m_size", 8),
    ("lean_array_object", "m_capacity", 16), ("lean_array_object", "m_data", 24),
    ("lean_sarray_object", "m_size", 8), ("lean_sarray_object", "m_capacity", 16),
    ("lean_sarray_object", "m_data", 24), ("lean_string_object", "m_size", 8),
    ("lean_string_object", "m_capacity", 16), ("lean_string_object", "m_length", 24),
    ("lean_string_object", "m_data", 32), ("lean_closure_object", "m_fun", 8),
    ("lean_closure_object", "m_arity", 16), ("lean_closure_object", "m_num_fixed", 18),
    ("lean_closure_object", "m_objs", 24), ("lean_ref_object", "m_value", 8),
    ("lean_thunk_object", "m_value", 8), ("lean_thunk_object", "m_closure", 16),
    ("lean_task_imp", "m_closure", 0), ("lean_task_imp", "m_head_dep", 8),
    ("lean_task_imp", "m_next_dep", 16), ("lean_task_imp", "m_prio", 24),
    ("lean_task_imp", "m_canceled", 28), ("lean_task_imp", "m_keep_alive", 29),
    ("lean_task_imp", "m_deleted", 30), ("lean_task_object", "m_value", 8),
    ("lean_task_object", "m_imp", 16)]

end LeanCodegen.LeanHeader
