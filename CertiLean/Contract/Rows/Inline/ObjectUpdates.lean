/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.UpdateBodies

/-!
# What the functions that write into arrays do to the memory

For each body of `UpdateBodies`, the value that a call returns and the memory that it leaves to the
caller (`Runtime.Header.Inline.Updates`), at an object with one owner and, where the body releases
an element, at an element that is a scalar object. The premises are the definitions that the body
calls, the offsets of the structure fields, the words that the object has in memory and the stores.
They say nothing of the kind of object. The branches of the bodies that copy an object with more
than one owner are not reached.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ObjectBody

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType Expr Statement noAttr)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Source.Model (ScalarKind)

local notation "cName" => LP64ClightContext.sourceIdentifier

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}

/-- A read at the type `lean_object **` finds a variable of that type. -/
theorem slot_same : Program.declarationTypeBEq slot slot = true := by decide +kernel

/-- A value of type `lean_object *` keeps its value at that type. -/
theorem canonical_casts {x : Value} (canonical : Scalar.CanonicalFor object x) (m : Memory.State) :
    (clightModel program runtime).cast x object object m = some x := by
  cases x <;> first | rfl | exact canonical.elim

/-- A value that the cast to `lean_object *` keeps is one of that type. -/
theorem canonical_of_cast {x : Value} {m : Memory.State}
    (cast : (clightModel program runtime).cast x object object m = some x) :
    Scalar.CanonicalFor object x := by
  cases x <;> first | trivial | exact nomatch (show (none : Option Value) = some _ from cast)

/-- What the bodies of the writes need of a program and of an object at `block` with one owner: the
definitions of `lean_is_exclusive` and of the function that copies shared objects, and the count 1
in the header. -/
structure Owned (shape : Shape) (program : CheckedProgram) (memory : Memory.State) (block : Block) :
    Prop where
  /-- No name is defined twice. -/
  nodup : (program.input.definitions.map Prod.fst).Nodup
  /-- `lean_is_exclusive` and the functions that it calls. -/
  exclusive : isExclusive ⊆ program.input.definitions
  /-- The function that copies shared objects. -/
  ensures : defined shape.exclusiveName shape.ensureExclusive ∈ program.input.definitions
  /-- The field `m_rc`. -/
  offset : countField.At program.composites
  /-- The object is in a block of the memory. -/
  valid : memory.validBlock block
  /-- It has one owner. -/
  one : memory.load .int32 block ((0 : Nat) : Int) = some (.int 1)

/-- **`lean_ensure_exclusive_array`** and the functions for scalar arrays and strings return an
object with one owner. -/
theorem Shape.ensureExclusive_reads {shape : Shape} {block : Block}
    (owned : Owned shape program memory block) :
    Reads program runtime memory shape.ensureExclusive [.pointer block Offset.zero]
      (.pointer block Offset.zero) :=
  .of_body (show [cName shape.parameter].Nodup from List.pairwise_singleton _ _) rfl rfl
    ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨owned.nodup, owned.exclusive (.tail _ (.tail _ (.head _))),
        by cases shape <;> decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil)
      (isExclusive_reads owned.nodup owned.exclusive owned.offset owned.valid owned.one) <| .next <|
    .ifThenElse true (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .next <| .return (.first object_same) fun _ => rfl

/-- The declaration `lean_object * r = lean_ensure_exclusive_array(a);` at an object with one
owner. -/
theorem Shape.owner_updates {shape : Shape} {block : Block}
    (owned : Owned shape program memory block) {function : Clight.Function} {after : Memory.State}
    {v : Value} {pending : List Statement} {var : Reader}
    {temps : TempEnvironment (clightModel program runtime)}
    (declared : (cName "r", object) ∈ function.parameters ++ function.variables)
    (absent : cName shape.exclusiveName ∉
      (function.parameters ++ function.variables).map Prod.fst)
    (argument : HasValue program runtime memory var temps
      (ObjectBody.var shape.parameter object) (.pointer block Offset.zero))
    (rest : ∀ temps, BodyUpdates program runtime function after v .skip pending memory
      (setDeclaredVariable var (cName "r") object (.pointer block Offset.zero)) temps) :
    BodyUpdates program runtime function after v shape.owner pending memory var temps :=
  .sequence <| .sequence <| .next <|
  .call ⟨owned.nodup, owned.ensures, absent⟩ (.cons argument (fun _ => rfl) .nil)
    (Shape.ensureExclusive_reads owned) <| .next <|
  .assign declared (.pointer _ _) (.temporary (ite_eq_left rfl)) (fun _ => rfl) (rest _)

/-- **The write of one element** at the index `i`, of a value `x` of the type `type`, into the table
at byte 24 of an object with one owner. `skips` says that the statements before the store
(`released`) do nothing. -/
theorem uset_updates {shape : Shape} {data value : String} {function : Clight.Function}
    {type : CType} {released : List Statement} {block : Block}
    (owned : Owned shape program memory block) (parameter : shape.parameter = "a")
    (names : [cName "a", cName "i", cName value, cName "r", cName "it"].Nodup)
    (absent : cName shape.exclusiveName ∉
      [cName "a", cName "i", cName value, cName "r", cName "it"])
    (absentData : cName data ∉ [cName "a", cName "i", cName value, cName "r", cName "it"])
    (called : defined data function ∈ program.input.definitions)
    (takes : function.parameters.map Prod.snd = [object])
    (pointer : Reads program runtime memory function [.pointer block Offset.zero]
      (.pointer block (Offset.ofInt 24)))
    (typed : byValue type = true) (same : Program.declarationTypeBEq type type = true)
    (samePointer : Program.declarationTypeBEq (.pointer type noAttr) (.pointer type noAttr) = true)
    {chunk : Clight.MemoryChunk} (mode : accessMode type = .byValue chunk) {width : Nat}
    (sized : Concrete.sizeOf program.composites type = width) (small : width < 2 ^ 64)
    (adds : classifyAdd (.pointer type noAttr) size = .pointerLong type)
    {i : UInt64} {x : Value}
    (casts : ∀ m, (clightModel program runtime).cast x type type m = some x)
    (fits : 24 + width * i.toNat < 2 ^ 64) {stored : Memory.State}
    (writes : memory.store chunk block ((24 + width * i.toNat : Nat) : Int) x = some stored)
    (skips : ∀ {statement : Statement} {var : Reader}
      {temps : TempEnvironment (clightModel program runtime)},
      HasValue program runtime memory var temps (.variable (cName "it") (.pointer type noAttr))
        (.pointer block (FixedWord.add (Offset.ofInt 24) (Scalar.scaledOffset width i))) →
      BodyUpdates program runtime (uset shape data function type value released) stored
        (.pointer block Offset.zero) statement [] memory var temps →
      BodyUpdates program runtime (uset shape data function type value released) stored
        (.pointer block Offset.zero) (released.foldr .sequence statement) [] memory var temps) :
    Updates program runtime memory (uset shape data function type value released)
      [.pointer block Offset.zero, .long i, x] stored (.pointer block Offset.zero) := by
  have at_byte : (FixedWord.add (Offset.ofInt 24) (Scalar.scaledOffset width i)).toNat =
      24 + width * i.toNat :=
    HasValue.toNat_add_scaledOffset (start := Offset.ofInt 24) small fits
  have distinct := names
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at distinct
  obtain ⟨⟨ai, av, -, -⟩, ⟨iv, ir, -⟩, ⟨vr, vt⟩, rt, -⟩ := distinct
  refine .of_body names (show (true && (true && (byValue type && true))) = true by rw [typed]; rfl)
    rfl
    ⟨fun _ => rfl, fun _ => rfl, casts, trivial⟩ fun _ => .sequence <|
    Shape.owner_updates owned (.tail _ (.tail _ (.tail _ (.head _)))) absent
      (parameter ▸ .first object_same) fun _ => .next <| .sequence <| .sequence <| .sequence <|
    .next <| .call ⟨owned.nodup, called, absentData⟩
      (takes ▸ .cons (.assigned object_same) (fun _ => rfl) .nil) pointer <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.pointer _ _)
      (.shifted (.temporary (ite_eq_left rfl)) (.other ir (.second ai size_same))
        adds sized) (fun _ => rfl) <| .next <|
    skips (.assigned samePointer) <| .sequence <| .sequence <| .next <|
    .store (.pointed (.assigned samePointer)) owned.valid typed
      (.other vt (.other vr (.third av iv same))) casts
      (Memory.assignLocation_of_store mode at_byte writes) <| .next <|
    .sequence <| .next <| .return (.other rt (.assigned object_same)) fun _ => rfl

/-- **An index that is a scalar object**: `return g(a, lean_unbox(i), v);`. -/
theorem fset_updates {name value : String} {type : CType} {function : Clight.Function}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (called : defined name function ∈ program.input.definitions)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (names : [cName "a", cName "i", cName value].Nodup)
    (absent : cName name ∉ [cName "a", cName "i", cName value])
    (absentUnbox : Inline.unbox.1 ∉ [cName "a", cName "i", cName value])
    (takes : function.parameters.map Prod.snd = [object, size, type])
    (typed : byValue type = true)
    (same : Program.declarationTypeBEq type type = true) {block : Block} {n : Nat}
    (small : n < Source.Model.bound) {x : Value}
    (casts : ∀ m, (clightModel program runtime).cast x type type m = some x)
    {stored : Memory.State}
    (updates : Updates program runtime memory function
      [.pointer block Offset.zero, .long (UInt64.ofNat n), x] stored (.pointer block Offset.zero)) :
    Updates program runtime memory (fset name value type function)
      [.pointer block Offset.zero, .long (taggedWord n), x] stored
      (.pointer block Offset.zero) := by
  have distinct := names
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at distinct
  obtain ⟨⟨ai, av⟩, iv, -⟩ := distinct
  exact .of_body names (show (true && (true && (byValue type && true))) = true by rw [typed]; rfl)
    rfl ⟨fun _ => rfl, fun _ => rfl, casts, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, absentUnbox⟩
      (.cons (.second ai object_same) (fun _ => rfl) .nil) (unbox_reads small) <| .next <|
    .call ⟨nodup, called, absent⟩
      (takes ▸ .cons (.first object_same) (fun _ => rfl)
        (.cons (.temporary (ite_eq_left rfl)) (fun _ => rfl)
          (.cons (.third av iv same) casts .nil))) updates <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-! ## Scalar arrays -/

/-- **`lean_byte_array_uset` and `lean_float_array_uset`** write the element. -/
theorem scalarUset_updates (k : ScalarKind) {block : Block}
    (owned : Owned .sarray program memory block)
    (cast : defined Shape.sarray.castName Shape.sarray.cast ∈ program.input.definitions)
    (bytes : defined "lean_sarray_cptr" (Shape.sarray.cptr ScalarClight.uint8Type) ∈
      program.input.definitions)
    (floats : k = .float → defined "lean_float_array_cptr" floatData ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.sarray.struct)
      (cName "m_data") = some (Offset.ofInt 24, .full))
    {i : UInt64} {x : k.Element} (fits : 24 + k.offset i.toNat < 2 ^ 64) {stored : Memory.State}
    (writes : memory.store k.chunk block ((24 + k.offset i.toNat : Nat) : Int) (k.value x) =
      some stored) :
    Updates program runtime memory (scalarUset k) [.pointer block Offset.zero, .long i, k.value x]
      stored (.pointer block Offset.zero) := by
  have pointer := Shape.sarray.cptr_reads (runtime := runtime) (memory := memory)
    ScalarClight.uint8Type owned.nodup cast offset block
  cases k with
  | byte =>
    exact uset_updates owned rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) bytes
      rfl pointer rfl (by decide +kernel) (by decide +kernel) (chunk := .int8Unsigned) rfl
      (width := 1) rfl (by decide) rfl (element_casts .byte x) (by rw [Nat.one_mul]; exact fits)
      (by rw [Nat.one_mul]; exact writes) fun _ rest => rest
  | float =>
    exact uset_updates owned rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (floats rfl) rfl (floatData_reads owned.nodup bytes pointer) rfl (by decide +kernel)
      (by decide +kernel) (chunk := .float64) rfl (width := 8) rfl (by decide) rfl
      (element_casts .float x) fits writes fun _ rest => rest

/-- A read at the type of an element finds a variable of that type. -/
theorem element_same (k : ScalarKind) :
    Program.declarationTypeBEq (element k) (element k) = true := by cases k <;> decide +kernel

/-- **`lean_byte_array_set` and `lean_float_array_set`** at an index that is a scalar object: they
write the element when the index is below the size, and return the array otherwise. -/
theorem scalarSet_updates (k : ScalarKind) (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (sizes : defined "lean_sarray_size" (Shape.sarray.word "m_size") ∈ program.input.definitions)
    (sets : defined (scalarUsetName k) (scalarUset k) ∈ program.input.definitions)
    {block : Block} {i n : Nat} {x : k.Element} (small : i < Source.Model.bound)
    (few : n < 2 ^ 64)
    (length : Reads program runtime memory (Shape.sarray.word "m_size")
      [.pointer block Offset.zero] (.long (UInt64.ofNat n)))
    {final : Memory.State} (outside : n ≤ i → final = memory)
    (updates : i < n → Updates program runtime memory (scalarUset k)
      [.pointer block Offset.zero, .long (UInt64.ofNat i), k.value x] final
      (.pointer block Offset.zero)) :
    Updates program runtime memory (scalarSet k)
      [.pointer block Offset.zero, .long (taggedWord i), k.value x] final
      (.pointer block Offset.zero) := by
  refine .of_body (by cases k <;> decide +kernel) (by cases k <;> rfl) rfl
    ⟨fun _ => rfl, fun _ => rfl, element_casts k x, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, by cases k <;> decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, layer.call (.tagged (MpzGhost.taggedWord_odd small))⟩) <| .next <|
    .ifThenElse false (.unary (u := .int (UInt32.ofNat 1)) (.temporary (ite_eq_left rfl))
      fun _ => rfl) (fun _ => rfl) <| .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, by cases k <;> decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (unbox_reads small) <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.head _)))) (.long _ _) (.temporary (ite_eq_left rfl))
      (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .next <|
    .call ⟨nodup, sizes, by cases k <;> decide +kernel⟩
      (.cons (.other (by decide +kernel) (.first object_same)) (fun _ => rfl) .nil) length <|
    .next <|
    .ifThenElse (decide (n ≤ i)) (.binary (.assigned size_same) (.temporary (ite_eq_left rfl))
      (atLeast_words (Nat.lt_trans small (by decide)) few))
      (fun _ => by cases decide (n ≤ i) <;> rfl) ?_
  by_cases past : n ≤ i
  · rw [decide_eq_true past, outside past]
    exact .sequence <| .next <|
      .return (.other (by decide +kernel) (.first object_same)) fun _ => rfl
  · have takes : (scalarUset k).parameters.map Prod.snd = [object, size, element k] := by
      cases k <;> rfl
    rw [decide_eq_false past]
    exact .sequence <| .sequence <| .next <|
      .call ⟨nodup, sets, by cases k <;> decide +kernel⟩
        (takes ▸ .cons (.other (by decide +kernel) (.first object_same)) (fun _ => rfl)
          (.cons (.assigned size_same) (fun _ => rfl)
            (.cons (.other (by cases k <;> decide +kernel) (.third (by cases k <;> decide +kernel)
              (by cases k <;> decide +kernel) (element_same k)))
              (element_casts k x) .nil))) (updates (by omega)) <| .next <|
      .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- At an index that is a heap object, a big number, they return the array. -/
theorem scalarSet_reads (k : ScalarKind) (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (layer : IsScalarRuntimeLayer.Includes runtime) {block other : Block} {x : k.Element} :
    Reads program runtime memory (scalarSet k)
      [.pointer block Offset.zero, .pointer other Offset.zero, k.value x]
      (.pointer block Offset.zero) :=
  .of_body (by cases k <;> decide +kernel) (by cases k <;> rfl) rfl
    ⟨fun _ => rfl, fun _ => rfl, element_casts k x, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, by cases k <;> decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, layer.call (.heap (by decide))⟩) <| .next <|
    .ifThenElse true (.unary (u := .int (UInt32.ofNat 0)) (.temporary (ite_eq_left rfl))
      fun _ => rfl) (fun _ => rfl) <|
    .sequence <| .next <| .return (.first object_same) fun _ => rfl

/-! ## Arrays -/

/-- What the bodies of the writes into arrays need besides `Owned`: the definitions of
`lean_to_array`, `lean_array_cptr`, `lean_dec` and `lean_is_scalar`, and the places of `m_size` and
`m_data`. -/
structure OwnedArray (program : CheckedProgram) (runtime : Runtime.Interface)
    (memory : Memory.State) (block : Block) : Prop
    extends Owned .array program memory block where
  /-- `lean_to_array`. -/
  casts : defined Shape.array.castName Shape.array.cast ∈ program.input.definitions
  /-- `lean_array_cptr`. -/
  datas : defined "lean_array_cptr" arrayData ∈ program.input.definitions
  /-- `lean_dec`. -/
  drops : Inline.dec ∈ program.input.definitions
  /-- `lean_is_scalar`. -/
  scalars : Inline.isScalar ∈ program.input.definitions
  /-- The behavior of `lean_is_scalar`. -/
  layer : IsScalarRuntimeLayer.Includes runtime
  /-- The field `m_size`. -/
  sizeOffset : FieldLayout.structFieldOffset program.composites (cName Shape.array.struct)
    (cName "m_size") = some (Offset.ofInt 8, .full)
  /-- The field `m_data`. -/
  dataOffset : FieldLayout.structFieldOffset program.composites (cName Shape.array.struct)
    (cName "m_data") = some (Offset.ofInt 24, .full)

/-- `lean_array_cptr` returns the pointer to the first slot. -/
theorem OwnedArray.data {block : Block} (owned : OwnedArray program runtime memory block)
    (m : Memory.State) :
    Reads program runtime m arrayData [.pointer block Offset.zero]
      (.pointer block (Offset.ofInt 24)) :=
  Shape.array.cptr_reads object owned.nodup owned.casts owned.dataOffset block

/-- The statement `lean_dec(e);` at a scalar object. -/
theorem release_updates {block : Block} (owned : OwnedArray program runtime memory block)
    {function : Clight.Function} {m after : Memory.State} {v : Value} {pending : List Statement}
    {var : Reader} {temps : TempEnvironment (clightModel program runtime)} {e : Expr} {w : UInt64}
    (absent : Inline.dec.1 ∉ (function.parameters ++ function.variables).map Prod.fst)
    (typed : e.typeOf = object) (value : HasValue program runtime m var temps e (.long w))
    (odd : w % 2 = 1)
    (rest : BodyUpdates program runtime function after v .skip pending m var temps) :
    BodyUpdates program runtime function after v (release e) pending m var temps :=
  .sequence <| .next <| .callNone ⟨owned.nodup, owned.drops, absent⟩
    (.cons value (fun _ => by rw [typed]; rfl) .nil)
    (dec_reads owned.nodup owned.scalars owned.layer odd) rest

/-- **`lean_array_uset`** at a slot that holds a scalar object. -/
theorem arrayUset_updates {block : Block} (owned : OwnedArray program runtime memory block)
    {i old : UInt64} {x : Value} (fits : 24 + 8 * i.toNat < 2 ^ 64)
    (load : memory.load .int64 block ((24 + 8 * i.toNat : Nat) : Int) = some (.long old))
    (odd : old % 2 = 1) (canonical : Scalar.CanonicalFor object x) {stored : Memory.State}
    (writes : memory.store .int64 block ((24 + 8 * i.toNat : Nat) : Int) x = some stored) :
    Updates program runtime memory arrayUset [.pointer block Offset.zero, .long i, x] stored
      (.pointer block Offset.zero) :=
  uset_updates owned.toOwned rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    owned.datas rfl (owned.data memory) rfl object_same slot_same (chunk := .int64) rfl
    (width := 8) rfl (by decide) rfl (canonical_casts canonical) fits writes
    fun {_ _ _} pointer rest => .sequence <| release_updates owned (by decide +kernel) rfl
      (.pointed pointer (chunk := .int64) rfl owned.valid (by
        rw [HasValue.toNat_add_scaledOffset (start := Offset.ofInt 24) (by decide) fits]
        exact load)) odd <| .next rest

/-- A store keeps the blocks of the memory. -/
theorem valid_of_store {chunk : Clight.MemoryChunk} {stored : Memory.State} {block other : Block}
    {offset : Int} {x : Value} (writes : memory.store chunk block offset x = some stored)
    (valid : memory.validBlock other) : stored.validBlock other :=
  validBlock_of_frontier (Memory.State.nextBlock_store writes).symm valid

/-- **`lean_array_pop`** of an empty array returns it. -/
theorem arrayPop_reads {block : Block} (owned : OwnedArray program runtime memory block)
    (sized : memory.load .int64 block ((8 : Nat) : Int) = some (.long 0)) :
    Reads program runtime memory arrayPop [.pointer block Offset.zero]
      (.pointer block Offset.zero) :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ => .sequence <|
    Shape.owner_updates owned.toOwned (.tail _ (.head _)) (by decide +kernel)
      (.first object_same) fun _ => .next <| .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨owned.nodup, owned.casts, by decide +kernel⟩
      (.cons (.assigned object_same) (fun _ => rfl) .nil) (Shape.array.cast_reads block _) <|
    .next <| .assign (.tail _ (.tail _ (.head _))) (.long _ _)
      (.field (.temporary (ite_eq_left rfl)) owned.sizeOffset (by decide +kernel) rfl owned.valid
        sized) (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .next <|
    .ifThenElse true (.binary (.assigned size_same) (.int 0 _) fun _ => rfl) (fun _ => rfl) <|
    .sequence <| .next <|
    .return (.other (by decide +kernel) (.assigned object_same)) fun _ => rfl

/-- **`lean_array_pop`** of an array whose last slot holds a scalar object writes the size. -/
theorem arrayPop_updates {block : Block} (owned : OwnedArray program runtime memory block)
    {n : Nat} {old : UInt64} (fits : 24 + 8 * n < 2 ^ 64)
    (sized : memory.load .int64 block ((8 : Nat) : Int) = some (.long (UInt64.ofNat (n + 1))))
    (load : memory.load .int64 block ((24 + 8 * n : Nat) : Int) = some (.long old))
    (odd : old % 2 = 1) {stored : Memory.State}
    (writes : memory.store .int64 block ((8 : Nat) : Int) (.long (UInt64.ofNat n)) =
      some stored) :
    Updates program runtime memory arrayPop [.pointer block Offset.zero] stored
      (.pointer block Offset.zero) := by
  have word : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (show n < 2 ^ 64 by omega)
  have positive : (UInt64.ofNat (n + 1) == 0) = false := by
    have : (UInt64.ofNat (n + 1)).toNat = n + 1 :=
      UInt64.toNat_ofNat_of_lt' (show n + 1 < 2 ^ 64 by omega)
    refine beq_eq_false_iff_ne.mpr fun zero => ?_
    rw [zero] at this
    exact absurd this (by simp)
  have kept : stored.load .int64 block ((24 + 8 * n : Nat) : Int) = some (.long old) :=
    (Memory.State.load_store_other_same_block writes
      (.inl (by simp [Memory.chunkSize]; omega))).trans load
  have at_byte := HasValue.toNat_add_scaledOffset (start := Offset.ofInt 24) (width := 8)
    (index := UInt64.ofNat n) (by decide) (by rw [word]; exact fits)
  rw [word] at at_byte
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ => .sequence <|
    Shape.owner_updates owned.toOwned (.tail _ (.head _)) (by decide +kernel)
      (.first object_same) fun _ => .next <| .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨owned.nodup, owned.casts, by decide +kernel⟩
      (.cons (.assigned object_same) (fun _ => rfl) .nil) (Shape.array.cast_reads block _) <|
    .next <| .assign (.tail _ (.tail _ (.head _))) (.long _ _)
      (.field (.temporary (ite_eq_left rfl)) owned.sizeOffset (by decide +kernel) rfl owned.valid
        sized) (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .next <|
    .ifThenElse false (.binary (v := Scalar.valueOfBool (UInt64.ofNat (n + 1) == 0))
      (.assigned size_same) (.int 0 _) fun _ => rfl) (fun _ => by rw [positive]; rfl) <| .next <|
    .sequence <| .sequence <| .next <|
    .assign (.tail _ (.tail _ (.head _))) (.long _ _)
      (.binary (.assigned size_same) (.int 1 _) (size_sub n)) (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨owned.nodup, owned.datas, by decide +kernel⟩
      (.cons (.other (by decide +kernel) (.other (by decide +kernel) (.assigned object_same)))
        (fun _ => rfl) .nil) (owned.data memory) <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.head _)))) (.pointer _ _)
      (.shifted (width := 8) (.temporary (ite_eq_left rfl)) (.assigned size_same) rfl rfl)
      (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨owned.nodup, owned.casts, by decide +kernel⟩
      (.cons (.other (by decide +kernel) (.other (by decide +kernel)
        (.other (by decide +kernel) (.assigned object_same)))) (fun _ => rfl) .nil)
      (Shape.array.cast_reads block _) <| .next <|
    .store (.field (.temporary (ite_eq_left rfl)) owned.sizeOffset) owned.valid rfl
      (.other (by decide +kernel) (.assigned size_same)) (fun _ => rfl)
      (Memory.assignLocation_of_store (chunk := .int64) rfl (by decide +kernel) writes) <| .next <|
    .sequence <| release_updates owned (by decide +kernel) rfl
      (.pointed (.assigned slot_same) (chunk := .int64) rfl (valid_of_store writes owned.valid)
        (by rw [at_byte]; exact kept)) odd <| .next <|
    .sequence <| .next <|
    .return (.other (by decide +kernel) (.other (by decide +kernel)
      (.other (by decide +kernel) (.assigned object_same)))) fun _ => rfl

/-- **`lean_array_uswap`** writes the word of each slot into the other one. -/
theorem arrayUswap_updates {block : Block} (owned : OwnedArray program runtime memory block)
    {i j : UInt64} {x y : Value} (fitsI : 24 + 8 * i.toNat < 2 ^ 64)
    (fitsJ : 24 + 8 * j.toNat < 2 ^ 64)
    (loadI : memory.load .int64 block ((24 + 8 * i.toNat : Nat) : Int) = some x)
    (loadJ : memory.load .int64 block ((24 + 8 * j.toNat : Nat) : Int) = some y)
    (canonicalX : Scalar.CanonicalFor object x) (canonicalY : Scalar.CanonicalFor object y)
    {middle final : Memory.State}
    (writesI : memory.store .int64 block ((24 + 8 * i.toNat : Nat) : Int) y = some middle)
    (writesJ : middle.store .int64 block ((24 + 8 * j.toNat : Nat) : Int) x = some final) :
    Updates program runtime memory arrayUswap [.pointer block Offset.zero, .long i, .long j] final
      (.pointer block Offset.zero) := by
  have at_byte {k : UInt64} (fits : 24 + 8 * k.toNat < 2 ^ 64) :=
    HasValue.toNat_add_scaledOffset (start := Offset.ofInt 24) (width := 8) (index := k)
      (by decide) fits
  have typed : ClightSemantics.ByValueType object := .pointer _ _
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
    fun _ => .sequence <|
    Shape.owner_updates owned.toOwned (.tail _ (.tail _ (.tail _ (.head _)))) (by decide +kernel)
      (.first object_same) fun _ => .next <| .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨owned.nodup, owned.datas, by decide +kernel⟩
      (.cons (.assigned object_same) (fun _ => rfl) .nil) (owned.data memory) <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.pointer _ _)
      (.temporary (ite_eq_left rfl)) (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) typed
      (.element (width := 8) (byte := 24) (chunk := .int64) (.assigned slot_same)
        (.other (by decide +kernel) (.other (by decide +kernel)
          (.second (by decide +kernel) size_same))) rfl rfl (by decide) rfl (by decide +kernel)
        owned.valid fitsI loadI) (canonical_casts canonicalX) <| .next <|
    .sequence <| .sequence <| .next <|
    .store (.pointed (.shifted (width := 8)
        (.other (by decide +kernel) (.assigned slot_same))
        (.other (by decide +kernel) (.other (by decide +kernel) (.other (by decide +kernel)
          (.second (by decide +kernel) size_same)))) rfl rfl)) owned.valid rfl
      (.element (width := 8) (byte := 24) (chunk := .int64)
        (.other (by decide +kernel) (.assigned slot_same))
        (.other (by decide +kernel) (.other (by decide +kernel) (.other (by decide +kernel)
          (.third (by decide +kernel) (by decide +kernel) size_same)))) rfl rfl (by decide) rfl
        (by decide +kernel) owned.valid fitsJ loadJ) (canonical_casts canonicalY)
      (Memory.assignLocation_of_store (chunk := .int64) rfl (at_byte fitsI) writesI) <| .next <|
    .sequence <| .sequence <| .next <|
    .store (.pointed (.shifted (width := 8)
        (.other (by decide +kernel) (.assigned slot_same))
        (.other (by decide +kernel) (.other (by decide +kernel) (.other (by decide +kernel)
          (.third (by decide +kernel) (by decide +kernel) size_same)))) rfl rfl))
      (valid_of_store writesI owned.valid) rfl (.assigned object_same)
      (canonical_casts canonicalX)
      (Memory.assignLocation_of_store (chunk := .int64) rfl (at_byte fitsJ) writesJ) <| .next <|
    .sequence <| .next <|
    .return (.other (by decide +kernel) (.other (by decide +kernel) (.assigned object_same)))
      fun _ => rfl

/-- **`lean_array_fswap`** is `lean_array_uswap` at two indices that are scalar objects. -/
theorem arrayFswap_updates (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (called : defined "lean_array_uswap" arrayUswap ∈ program.input.definitions) {block : Block}
    {i j : Nat} (smallI : i < Source.Model.bound) (smallJ : j < Source.Model.bound)
    {final : Memory.State}
    (updates : Updates program runtime memory arrayUswap
      [.pointer block Offset.zero, .long (UInt64.ofNat i), .long (UInt64.ofNat j)] final
      (.pointer block Offset.zero)) :
    Updates program runtime memory arrayFswap
      [.pointer block Offset.zero, .long (taggedWord i), .long (taggedWord j)] final
      (.pointer block Offset.zero) :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, by decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (unbox_reads smallI) <| .next <|
    .call ⟨nodup, unboxes, by decide +kernel⟩
      (.cons (.third (by decide +kernel) (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (unbox_reads smallJ) <| .next <|
    .call ⟨nodup, called, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl)
        (.cons (.temporary ((ite_eq_right (by decide +kernel)).trans (ite_eq_left rfl)))
          (fun _ => rfl) (.cons (.temporary (ite_eq_left rfl)) (fun _ => rfl) .nil))) updates <|
    .next <| .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- **`lean_array_swap`** at two indices that are scalar objects: when both are below the size it is
`lean_array_uswap`, and otherwise it returns the array. -/
theorem arraySwap_updates (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (casts : defined Shape.array.castName Shape.array.cast ∈ program.input.definitions)
    (called : defined "lean_array_uswap" arrayUswap ∈ program.input.definitions)
    (sizeOffset : FieldLayout.structFieldOffset program.composites (cName Shape.array.struct)
      (cName "m_size") = some (Offset.ofInt 8, .full))
    {block : Block} (valid : memory.validBlock block) {i j n : Nat}
    (smallI : i < Source.Model.bound) (smallJ : j < Source.Model.bound) (few : n < 2 ^ 64)
    (sized : memory.load .int64 block ((8 : Nat) : Int) = some (.long (UInt64.ofNat n)))
    {final : Memory.State} (outside : n ≤ i ∨ n ≤ j → final = memory)
    (updates : i < n → j < n → Updates program runtime memory arrayUswap
      [.pointer block Offset.zero, .long (UInt64.ofNat i), .long (UInt64.ofNat j)] final
      (.pointer block Offset.zero)) :
    Updates program runtime memory arraySwap
      [.pointer block Offset.zero, .long (taggedWord i), .long (taggedWord j)] final
      (.pointer block Offset.zero) := by
  have big : Source.Model.bound < 2 ^ 64 := by decide
  have atLeastI := atLeast_words (program := program) (runtime := runtime)
    (Nat.lt_trans smallI big) few
  have atLeastJ := atLeast_words (program := program) (runtime := runtime)
    (Nat.lt_trans smallJ big) few
  have test (b : Bool) (m : Memory.State) : (clightModel program runtime).boolValue
      (Scalar.valueOfBool b) ScalarClight.signedIntType m = some b := by cases b <;> rfl
  refine .of_body (by decide +kernel) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, by decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, layer.call (.tagged (MpzGhost.taggedWord_odd smallI))⟩) <| .next <|
    .ifThenElse false (.unary (u := .int (UInt32.ofNat 1)) (.temporary (ite_eq_left rfl))
      fun _ => rfl) (fun _ => rfl) <| .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, by decide +kernel⟩
      (.cons (.third (by decide +kernel) (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, layer.call (.tagged (MpzGhost.taggedWord_odd smallJ))⟩) <| .next <|
    .setTemp (.cast (v := .int 0) (.unary (u := .int (UInt32.ofNat 1))
      (.temporary (ite_eq_left rfl)) fun _ => rfl) fun _ => rfl) <| .next <|
    .ifThenElse false (.temporary (ite_eq_left rfl)) (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, by decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (unbox_reads smallI) <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.head _)))) (.long _ _) (.temporary (ite_eq_left rfl))
      (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, by decide +kernel⟩
      (.cons (.other (by decide +kernel) (.third (by decide +kernel) (by decide +kernel)
        object_same)) (fun _ => rfl) .nil) (unbox_reads smallJ) <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.long _ _)
      (.temporary (ite_eq_left rfl)) (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, casts, by decide +kernel⟩
      (.cons (.other (by decide +kernel) (.other (by decide +kernel) (.first object_same)))
        (fun _ => rfl) .nil) (Shape.array.cast_reads block _) <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.long _ _)
      (.field (.temporary (ite_eq_left rfl)) sizeOffset (by decide +kernel) rfl valid sized)
      (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .ifThenElse (decide (n ≤ i)) (.binary (.other (by decide +kernel) (.other (by decide +kernel)
      (.assigned size_same))) (.assigned size_same) atLeastI) (test _) ?_
  have ends (temps : TempEnvironment (clightModel program runtime))
      (either : temps t7 = some (Scalar.valueOfBool (decide (n ≤ i ∨ n ≤ j)))) :
      BodyUpdates program runtime arraySwap final (.pointer block Offset.zero) .skip
        [.ifThenElse (.tempVariable t7 ScalarClight.signedIntType)
          (returned [] (ObjectBody.var "a" object)) .skip,
        returned [⟨t8, cName "lean_array_uswap", arrayUswap,
          [ObjectBody.var "a" object, ObjectBody.var "ui" size, ObjectBody.var "uj" size]⟩]
          (.tempVariable t8 object)] memory
        (setDeclaredVariable (setDeclaredVariable (setDeclaredVariable
          (declaredParameterValue? arraySwap.parameters
            [.pointer block Offset.zero, .long (taggedWord i), .long (taggedWord j)])
          (cName "ui") size (.long (UInt64.ofNat i))) (cName "uj") size (.long (UInt64.ofNat j)))
          (cName "sz") size (.long (UInt64.ofNat n))) temps := by
    refine .next <| .ifThenElse (decide (n ≤ i ∨ n ≤ j)) (.temporary either) (test _) ?_
    by_cases past : n ≤ i ∨ n ≤ j
    · rw [decide_eq_true past, outside past]
      exact .sequence <| .next <| .return (.other (by decide +kernel) (.other (by decide +kernel)
        (.other (by decide +kernel) (.first object_same)))) fun _ => rfl
    · rw [decide_eq_false past]
      exact .next <| .sequence <| .sequence <| .next <|
        .call ⟨nodup, called, by decide +kernel⟩
          (.cons (.other (by decide +kernel) (.other (by decide +kernel)
              (.other (by decide +kernel) (.first object_same)))) (fun _ => rfl)
            (.cons (.other (by decide +kernel) (.other (by decide +kernel)
                (.assigned size_same))) (fun _ => rfl)
              (.cons (.other (by decide +kernel) (.assigned size_same)) (fun _ => rfl) .nil)))
          (updates (by omega) (by omega)) <| .next <|
        .return (.temporary (ite_eq_left rfl)) fun _ => rfl
  by_cases pastI : n ≤ i
  · rw [decide_eq_true pastI]
    exact .setTemp (.int 1 _) (ends _ (by rw [decide_eq_true (.inl pastI)]; exact ite_eq_left rfl))
  · rw [decide_eq_false pastI]
    refine .sequence <| .next <| .setTemp (u := Scalar.valueOfBool (decide (n ≤ j)))
      (.cast (.binary (.other (by decide +kernel) (.assigned size_same)) (.assigned size_same)
        atLeastJ) fun _ => by cases decide (n ≤ j) <;> rfl) (ends _ ?_)
    rw [show decide (n ≤ i ∨ n ≤ j) = decide (n ≤ j) from by simp [pastI]]
    exact ite_eq_left rfl

/-! ## Checked accesses -/

/-- **A checked access** at an index in bounds that is a scalar object runs the statement for this
case, with the index in the variable `idx`. The functions are those that the test calls. -/
theorem checked_updates (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (sizes : defined "lean_array_size" (Shape.array.word "m_size") ∈ program.input.definitions)
    {function : Clight.Function} {after : Memory.State} {v : Value} {var : Reader}
    {inside outside : Statement} {block : Block} {i n : Nat}
    (absentScalar : Inline.isScalar.1 ∉ (function.parameters ++ function.variables).map Prod.fst)
    (absentUnbox : Inline.unbox.1 ∉ (function.parameters ++ function.variables).map Prod.fst)
    (absentSize : cName "lean_array_size" ∉
      (function.parameters ++ function.variables).map Prod.fst)
    (declared : (cName "idx", size) ∈ function.parameters ++ function.variables)
    (array : ∀ temps, HasValue program runtime memory var temps (ObjectBody.var "a" object)
      (.pointer block Offset.zero))
    (index : ∀ temps, HasValue program runtime memory var temps (ObjectBody.var "i" object)
      (.long (taggedWord i)))
    (small : i < Source.Model.bound) (few : n < 2 ^ 64) (below : i < n)
    (length : Reads program runtime memory (Shape.array.word "m_size")
      [.pointer block Offset.zero] (.long (UInt64.ofNat n)))
    (rest : ∀ temps, BodyUpdates program runtime function after v inside [outside] memory
      (setDeclaredVariable var (cName "idx") size (.long (UInt64.ofNat i))) temps)
    (temps : TempEnvironment (clightModel program runtime)) :
    BodyUpdates program runtime function after v (checked inside outside) [] memory var temps :=
  .sequence <| .sequence <| .sequence <| .next <|
  .external ⟨nodup, scalars, absentScalar⟩ (.cons (index _) (fun _ => rfl) .nil)
    (fun _ _ => ⟨_, layer.call (.tagged (MpzGhost.taggedWord_odd small))⟩) <| .next <|
  .ifThenElse true (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
  .sequence <| .sequence <| .sequence <| .next <|
  .call ⟨nodup, unboxes, absentUnbox⟩ (.cons (index _) (fun _ => rfl) .nil) (unbox_reads small) <|
  .next <|
  .assign declared (.long _ _) (.temporary (ite_eq_left rfl)) (fun _ => rfl) <| .next <|
  .sequence <| .sequence <| .next <|
  .call ⟨nodup, sizes, absentSize⟩ (.cons (.other (by decide +kernel) (array _)) (fun _ => rfl)
    .nil) length <| .next <|
  .ifThenElse true (.binary (v := Scalar.valueOfBool (decide (i < n))) (.assigned size_same)
      (.temporary (ite_eq_left rfl)) (less_words (Nat.lt_trans small (by decide)) few))
    (fun _ => by rw [decide_eq_true below]; rfl) (rest _)

/-- **`lean_array_uget`** returns the word of the slot, with one more reference to the object. -/
theorem arrayUget_updates (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (core : defined "lean_array_get_core" arrayGetCore ∈ program.input.definitions)
    (incs : Inline.inc ∈ program.input.definitions) (layer : RefCountRuntimeLayer.Includes runtime)
    {block : Block} {i : UInt64} {v : Value} {after : Memory.State}
    (retains : Retains memory v after)
    (reads : Reads program runtime memory arrayGetCore [.pointer block Offset.zero, .long i] v) :
    Updates program runtime memory arrayUget [.pointer block Offset.zero, .long i] after v :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, core, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl)
        (.cons (.second (by decide +kernel) size_same) (fun _ => rfl) .nil)) reads <| .next <|
    .assign (.tail _ (.tail _ (.head _))) (.pointer _ _) (.temporary (ite_eq_left rfl))
      retains.casts <| .next <|
    .sequence <| .sequence <| .next <| .externalUpdates ⟨nodup, incs, by decide +kernel⟩
      (.cons (.assigned object_same) retains.casts .nil) (retains.inc_updates layer) <| .next <|
    .sequence <| .next <| .return (.assigned object_same) retains.casts

/-- **`lean_array_get` and `lean_array_get_borrowed`** at an index in bounds are the read that they
call. -/
theorem arrayGetBang_updates {name : String} {function : Clight.Function}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (sizes : defined "lean_array_size" (Shape.array.word "m_size") ∈ program.input.definitions)
    (called : defined name function ∈ program.input.definitions)
    (absent : cName name ∉ [cName "def_val", cName "a", cName "i", cName "idx"])
    (takes : function.parameters.map Prod.snd = [object, size])
    {default v : Value} (canonical : Scalar.CanonicalFor object default) {block : Block}
    {i n : Nat} (small : i < Source.Model.bound) (few : n < 2 ^ 64) (below : i < n)
    (length : Reads program runtime memory (Shape.array.word "m_size")
      [.pointer block Offset.zero] (.long (UInt64.ofNat n)))
    (casts : ∀ m, (clightModel program runtime).cast v object object m = some v)
    {after : Memory.State} (updates : Updates program runtime memory function
      [.pointer block Offset.zero, .long (UInt64.ofNat i)] after v) :
    Updates program runtime memory (arrayGetBang name function)
      [default, .pointer block Offset.zero, .long (taggedWord i)] after v :=
  .of_body (show [cName "def_val", cName "a", cName "i", cName "idx"].Nodup from by decide +kernel)
    rfl rfl ⟨canonical_casts canonical, fun _ => rfl, fun _ => rfl, trivial⟩
    (checked_updates nodup scalars layer unboxes sizes
      (show Inline.isScalar.1 ∉ [cName "def_val", cName "a", cName "i", cName "idx"] from by
        decide +kernel)
      (show Inline.unbox.1 ∉ [cName "def_val", cName "a", cName "i", cName "idx"] from by
        decide +kernel)
      (show cName "lean_array_size" ∉ [cName "def_val", cName "a", cName "i", cName "idx"] from by
        decide +kernel) (.tail _ (.tail _ (.tail _ (.head _))))
      (fun _ => .second (by decide +kernel) object_same)
      (fun _ => .third (by decide +kernel) (by decide +kernel) object_same) small few below length
      fun _ => .sequence <| .sequence <| .next <|
        .call ⟨nodup, called, absent⟩
          (takes ▸ .cons (.other (by decide +kernel) (.second (by decide +kernel) object_same))
            (fun _ => rfl) (.cons (.assigned size_same) (fun _ => rfl) .nil)) updates <| .next <|
        .return (.temporary (ite_eq_left rfl)) casts)

/-- **`lean_array_set`** at an index in bounds is `lean_array_uset`. -/
theorem arraySetBang_updates (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (sizes : defined "lean_array_size" (Shape.array.word "m_size") ∈ program.input.definitions)
    (called : defined "lean_array_uset" arrayUset ∈ program.input.definitions)
    {x : Value} (canonical : Scalar.CanonicalFor object x) {block : Block}
    {i n : Nat} (small : i < Source.Model.bound) (few : n < 2 ^ 64) (below : i < n)
    (length : Reads program runtime memory (Shape.array.word "m_size")
      [.pointer block Offset.zero] (.long (UInt64.ofNat n))) {after : Memory.State}
    (updates : Updates program runtime memory arrayUset
      [.pointer block Offset.zero, .long (UInt64.ofNat i), x] after
      (.pointer block Offset.zero)) :
    Updates program runtime memory arraySetBang
      [.pointer block Offset.zero, .long (taggedWord i), x] after (.pointer block Offset.zero) :=
  .of_body (by decide +kernel) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, canonical_casts canonical, trivial⟩
    (checked_updates nodup scalars layer unboxes sizes (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (.tail _ (.tail _ (.tail _ (.head _))))
      (fun _ => .first object_same) (fun _ => .second (by decide +kernel) object_same) small few
      below length fun _ => .sequence <| .sequence <| .next <|
        .call ⟨nodup, called, by decide +kernel⟩
          (.cons (.other (by decide +kernel) (.first object_same)) (fun _ => rfl)
            (.cons (.assigned size_same) (fun _ => rfl)
              (.cons (.other (by decide +kernel) (.third (by decide +kernel) (by decide +kernel)
                object_same)) (canonical_casts canonical) .nil))) updates <| .next <|
        .return (.temporary (ite_eq_left rfl)) fun _ => rfl)

/-! ## Thunks -/

/-- `lean_to_thunk` returns its argument. -/
theorem thunkCast_reads (block : Block) :
    Reads program runtime memory thunkCast [.pointer block Offset.zero]
      (.pointer block Offset.zero) :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .next <| .return (.cast (.first object_same) fun _ => rfl) fun _ => rfl

/-- **`lean_thunk_get_own`** of a thunk that has its value returns it, with one more reference. -/
theorem thunkGetOwn_updates (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (cast : defined "lean_to_thunk" thunkCast ∈ program.input.definitions)
    (gets : defined "lean_thunk_get" thunkGet ∈ program.input.definitions)
    (incs : Inline.inc ∈ program.input.definitions) (layer : RefCountRuntimeLayer.Includes runtime)
    (offset : FieldLayout.structFieldOffset program.composites (cName "lean_thunk_object")
      (cName "m_value") = some (Offset.ofInt 8, .full)) {block : Block}
    (valid : memory.validBlock block) {v : Value} {after : Memory.State}
    (load : memory.load .int64 block ((8 : Nat) : Int) = some v)
    (retains : Retains memory v after) :
    Updates program runtime memory thunkGetOwn [.pointer block Offset.zero] after v := by
  have reads : Reads program runtime memory thunkGet [.pointer block Offset.zero] v :=
    .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
      .sequence <| .sequence <| .sequence <| .next <|
      .call ⟨nodup, cast, by decide +kernel⟩
        (.cons (.first object_same) (fun _ => rfl) .nil) (thunkCast_reads block) <| .next <|
      .assign (.tail _ (.head _)) (.pointer _ _)
        (.field (.temporary (ite_eq_left rfl)) offset (by decide +kernel) rfl valid load)
        retains.casts <| .next <|
      .sequence <| .sequence <| .next <|
      .conditional true (.assigned object_same) retains.truth <|
      .sequence <| .next <| .return (.assigned object_same) retains.casts
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, gets, by decide +kernel⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      reads <| .next <|
    .assign (.tail _ (.head _)) (.pointer _ _) (.temporary (ite_eq_left rfl)) retains.casts <|
    .next <| .sequence <| .sequence <| .next <|
    .externalUpdates ⟨nodup, incs, by decide +kernel⟩
      (.cons (.assigned object_same) retains.casts .nil) (retains.inc_updates layer) <| .next <|
    .sequence <| .next <| .return (.assigned object_same) retains.casts

end CertiLean.Tactic.Header.Inline.ObjectBody
