/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Byte.ArrayPush
public import CertiLean.Contract.Closing.GroundStringTie
public import CertiLean.Contract.Of.Nat
public import CertiLean.Contract.Rows.Inline.ObjectBodies
public import CertiLean.Contract.Rows.Unbox
public import CertiLean.Contract.Scalar.Array
public import CertiLean.Runtime.Header.Inline.Read
public import CertiLean.Simulation.Rows.Bool

/-!
# What the functions that read objects return

For each body of `ObjectBody`, the value that a call returns from every memory that preserves the
blocks of a memory with the object (`Runtime.Header.Inline.Reads`). The premises are the
definitions that the body calls, the offsets of the structure fields and the words that the object
has in memory. They say nothing of the kind of object, so the contracts of arrays, strings and
scalar arrays all follow from them.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ObjectBody

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType noAttr)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)
open CertiLean.Source.Model (ScalarKind)

local notation "cName" => LP64ClightContext.sourceIdentifier

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}

/-- The definition of a function with a body at a C name. -/
abbrev defined (name : String) (function : Clight.Function) : Clight.Ident × Clight.GlobDef :=
  (cName name, .function (.internal function))

/-- A read at the type `lean_object *` finds a parameter of that type. -/
theorem object_same : Program.declarationTypeBEq object object = true :=
  StringSize.objectPointer_declarationTypeBEq

/-- A read at the type `size_t` finds a parameter of that type. -/
theorem size_same : Program.declarationTypeBEq size size = true := by decide +kernel

/-- The comparison `a < b` of two sizes. -/
theorem less_words {i n : Nat} (first : i < 2 ^ 64) (second : n < 2 ^ 64) (m : Memory.State) :
    (clightModel program runtime).binary .less (.long (UInt64.ofNat i)) size
      (.long (UInt64.ofNat n)) size m = some (Scalar.valueOfBool (decide (i < n))) := by
  have order : FixedWord.unsignedLess (UInt64.ofNat i) (UInt64.ofNat n) = decide (i < n) := by
    show decide ((UInt64.ofNat i).toNat < (UInt64.ofNat n).toNat) = _
    rw [UInt64.toNat_ofNat_of_lt' first, UInt64.toNat_ofNat_of_lt' second]
  show some (Scalar.valueOfBool (FixedWord.unsignedLess (UInt64.ofNat i) (UInt64.ofNat n))) = _
  rw [order]

/-- The comparison `a >= b` of two sizes. -/
theorem atLeast_words {i n : Nat} (first : i < 2 ^ 64) (second : n < 2 ^ 64) (m : Memory.State) :
    (clightModel program runtime).binary .greaterEqual (.long (UInt64.ofNat i)) size
      (.long (UInt64.ofNat n)) size m = some (Scalar.valueOfBool (decide (n ≤ i))) := by
  have order : FixedWord.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat i) = decide (n ≤ i) := by
    show decide ((UInt64.ofNat n).toNat ≤ (UInt64.ofNat i).toNat) = _
    rw [UInt64.toNat_ofNat_of_lt' first, UInt64.toNat_ofNat_of_lt' second]
  show some (Scalar.valueOfBool (FixedWord.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat i))) = _
  rw [order]

/-- A defined 64-bit word of the memory is a word or a pointer, and keeps its value as a
`lean_object *`. -/
theorem object_casts {block : Block} {offset : Int} {v : Value}
    (load : memory.load .int64 block offset = some v) (defined : v ≠ .undefined)
    (m : Memory.State) : (clightModel program runtime).cast v object object m = some v := by
  have shape : (∃ w, v = .long w) ∨ ∃ b o, v = .pointer b o := by
    unfold Memory.State.load at load
    split at load
    · cases load
      unfold Memory.decode at defined ⊢
      split at defined
      · exact .inl ⟨_, by simp only; rfl⟩
      · simp only
        generalize Memory.projectValue .q64 _ = word at defined ⊢
        cases word with
        | long w => exact .inl ⟨w, rfl⟩
        | pointer b o => exact .inr ⟨b, o, rfl⟩
        | _ => exact absurd rfl defined
    · cases load
  rcases shape with ⟨w, rfl⟩ | ⟨b, o, rfl⟩ <;> rfl

/-- `lean_unbox` at the scalar object of a small number. -/
theorem unbox_reads {n : Nat} (small : n < Source.Model.bound) :
    Reads program runtime memory unbox [.long (taggedWord n)] (.long (UInt64.ofNat n)) := by
  rw [← Contract.OfNat.taggedWord_shiftRight small]
  exact (Unbox.computes_unbox _ _).reads memory

/-- `lean_box`. -/
theorem box_reads (w : UInt64) :
    Reads program runtime memory box [.long w] (.long (taggedWord w.toNat)) :=
  (Bool.computes_box _ _).reads memory

/-! ## The object structures -/

/-- `lean_to_array`, `lean_to_sarray` and `lean_to_string` return their argument. -/
theorem Shape.cast_reads (shape : Shape) (block : Block) (offset : Offset) :
    Reads program runtime memory shape.cast [.pointer block offset] (.pointer block offset) :=
  .of_body (show [cName "o"].Nodup from by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .next <| .return (.cast (.first object_same) fun _ => rfl) fun _ => rfl

/-- The name of a cast function is not the name of a parameter `o`. -/
theorem Shape.castName_absent (shape : Shape) : cName shape.castName ∉ [cName "o"] := by
  cases shape <;> decide +kernel

/-- **The functions that return the word of a field.** -/
theorem Shape.word_reads (shape : Shape) {field : String} {delta : Offset} {byte : Nat}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (cast : ObjectBody.defined shape.castName shape.cast ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName shape.struct)
      (cName field) = some (delta, .full)) (at_byte : delta.toNat = byte)
    {block : Block} (valid : memory.validBlock block) {w : UInt64}
    (load : memory.load .int64 block (byte : Int) = some (.long w)) :
    Reads program runtime memory (shape.word field) [.pointer block Offset.zero] (.long w) :=
  .of_body (show [cName "o"].Nodup from by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨nodup, cast, shape.castName_absent⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) (shape.cast_reads block _) <| .next <|
    .return (.field (.temporary (ite_eq_left rfl)) offset at_byte rfl valid load) fun _ => rfl

/-- **The functions that return a pointer to the elements.** -/
theorem Shape.cptr_reads (shape : Shape) (element : CType) {delta : Offset}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (cast : ObjectBody.defined shape.castName shape.cast ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName shape.struct)
      (cName "m_data") = some (delta, .full)) (block : Block) :
    Reads program runtime memory (shape.cptr element) [.pointer block Offset.zero]
      (.pointer block delta) :=
  .of_body (show [cName "o"].Nodup from by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨nodup, cast, shape.castName_absent⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) (shape.cast_reads block _) <| .next <|
    .return (.table (.temporary (ite_eq_left rfl)) offset) fun _ => rfl

/-! ## The forms that several functions have -/

/-- **A size as a scalar object**: `return lean_box(g(a));`. -/
theorem boxed_reads {parameter name : String} {function : Clight.Function}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (called : ObjectBody.defined name function ∈ program.input.definitions)
    (boxes : Inline.box ∈ program.input.definitions)
    (absent : cName name ∉ [cName parameter]) (absentBox : Inline.box.1 ∉ [cName parameter])
    (types : function.parameters.map Prod.snd = [object]) {block : Block} {w : UInt64}
    (reads : Reads program runtime memory function [.pointer block Offset.zero] (.long w)) :
    Reads program runtime memory (boxed parameter name function) [.pointer block Offset.zero]
      (.long (taggedWord w.toNat)) :=
  .of_body (show [cName parameter].Nodup from List.pairwise_singleton _ _) rfl rfl
    ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, called, absent⟩
      (types ▸ .cons (.first object_same) (fun _ => rfl) .nil) reads <| .next <|
    .call ⟨nodup, boxes, absentBox⟩
      (.cons (.temporary (ite_eq_left rfl)) (fun _ => rfl) .nil) (box_reads w) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- **An index that is a scalar object**: `return g(a, lean_unbox(i));`. -/
theorem unboxed_updates {name : String} {function : Clight.Function}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (called : ObjectBody.defined name function ∈ program.input.definitions)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (absent : cName name ∉ [cName "a", cName "i"])
    (types : function.parameters.map Prod.snd = [object, size]) {block : Block} {n : Nat}
    (small : n < Source.Model.bound) {v : Value}
    (casts : ∀ m, (clightModel program runtime).cast v function.returnType function.returnType m =
      some v)
    {after : Memory.State} (updates : Updates program runtime memory function
      [.pointer block Offset.zero, .long (UInt64.ofNat n)] after v) :
    Updates program runtime memory (unboxed name function)
      [.pointer block Offset.zero, .long (taggedWord n)] after v :=
  .of_body (show [cName "a", cName "i"].Nodup from by decide +kernel) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, show Inline.unbox.1 ∉ [cName "a", cName "i"] from by decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (unbox_reads small) <| .next <|
    .call ⟨nodup, called, absent⟩
      (types ▸ .cons (.first object_same) (fun _ => rfl)
        (.cons (.temporary (ite_eq_left rfl)) (fun _ => rfl) .nil)) updates <| .next <|
    .return (.temporary (ite_eq_left rfl)) casts

/-! ## Arrays -/

/-- **`lean_array_get_core`** returns the word of a slot. -/
theorem arrayGetCore_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (cast : ObjectBody.defined Shape.array.castName Shape.array.cast ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.array.struct)
      (cName "m_data") = some (Offset.ofInt 24, .full))
    {block : Block} (valid : memory.validBlock block) {i : UInt64} {v : Value}
    (fits : 24 + 8 * i.toNat < 2 ^ 64)
    (load : memory.load .int64 block ((24 + 8 * i.toNat : Nat) : Int) = some v)
    (defined : v ≠ .undefined) :
    Reads program runtime memory arrayGetCore [.pointer block Offset.zero, .long i] v :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨nodup, cast, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) (Shape.array.cast_reads block _) <| .next <|
    .return (.element (width := 8) (byte := 24) (.table (.temporary (ite_eq_left rfl)) offset)
      (.second (by decide +kernel) size_same) rfl rfl (by decide) rfl (by decide +kernel) valid
      fits load) (object_casts load defined)

/-- **`lean_array_uget_borrowed`** is `lean_array_get_core`. -/
theorem arrayUgetBorrowed_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (core : defined "lean_array_get_core" arrayGetCore ∈ program.input.definitions)
    {block : Block} {i : UInt64} {v : Value}
    (casts : ∀ m, (clightModel program runtime).cast v object object m = some v)
    (reads : Reads program runtime memory arrayGetCore [.pointer block Offset.zero, .long i] v) :
    Reads program runtime memory arrayUgetBorrowed [.pointer block Offset.zero, .long i] v :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨nodup, core, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl)
        (.cons (.second (by decide +kernel) size_same) (fun _ => rfl) .nil)) reads <| .next <|
    .return (.temporary (ite_eq_left rfl)) casts

/-! ## Scalar arrays -/

/-- An element of a scalar array keeps its value at its own type. -/
theorem element_casts (k : ScalarKind) (x : k.Element) (m : Memory.State) :
    (clightModel program runtime).cast (k.value x) (element k) (element k) m =
      some (k.value x) := by
  cases k with
  | byte => exact congrArg (fun w => some (Value.int w)) (Contract.cast_uint8 x)
  | float => rfl

/-- **`lean_float_array_cptr`** is `lean_sarray_cptr`, as a pointer to doubles. -/
theorem floatData_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (bytes : defined "lean_sarray_cptr" (Shape.sarray.cptr ScalarClight.uint8Type) ∈
      program.input.definitions) {block : Block} {delta : Offset}
    (pointer : Reads program runtime memory (Shape.sarray.cptr ScalarClight.uint8Type)
      [.pointer block Offset.zero] (.pointer block delta)) :
    Reads program runtime memory floatData [.pointer block Offset.zero] (.pointer block delta) :=
  .of_body (show [cName "a"].Nodup from by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨nodup, bytes, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) pointer <| .next <|
    .return (.cast (.temporary (ite_eq_left rfl)) fun _ => rfl) fun _ => rfl

/-- **`lean_byte_array_uget` and `lean_float_array_uget`** return the element at a word index. -/
theorem scalarUget_reads (k : ScalarKind) (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (cast : defined Shape.sarray.castName Shape.sarray.cast ∈ program.input.definitions)
    (bytes : defined "lean_sarray_cptr" (Shape.sarray.cptr ScalarClight.uint8Type) ∈
      program.input.definitions)
    (floats : k = .float → defined "lean_float_array_cptr" floatData ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.sarray.struct)
      (cName "m_data") = some (Offset.ofInt 24, .full))
    {block : Block} (valid : memory.validBlock block) {i : UInt64} {x : k.Element}
    (fits : 24 + k.offset i.toNat < 2 ^ 64)
    (load : memory.load k.chunk block (Int.ofNat (24 + k.offset i.toNat)) = some (k.value x)) :
    Reads program runtime memory (scalarUget k) [.pointer block Offset.zero, .long i]
      (k.value x) := by
  have pointer := Shape.sarray.cptr_reads (runtime := runtime) (memory := memory)
    ScalarClight.uint8Type nodup cast offset block
  cases k with
  | byte =>
    exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
      .sequence <| .sequence <| .next <|
      .call ⟨nodup, bytes, by decide +kernel⟩
        (.cons (.first object_same) (fun _ => rfl) .nil) pointer <| .next <|
      .return (.element (width := 1) (byte := 24) (.temporary (ite_eq_left rfl))
        (.second (by decide +kernel) size_same) rfl rfl (by decide) rfl (by decide +kernel) valid
        (by rw [Nat.one_mul]; exact fits) (by rw [Nat.one_mul]; exact load)) (element_casts .byte x)
  | float =>
    exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
      .sequence <| .sequence <| .next <|
      .call ⟨nodup, floats rfl, by decide +kernel⟩
        (.cons (.first object_same) (fun _ => rfl) .nil) (floatData_reads nodup bytes pointer) <|
      .next <|
      .return (.element (width := 8) (byte := 24) (.temporary (ite_eq_left rfl))
        (.second (by decide +kernel) size_same) rfl rfl (by decide) rfl (by decide +kernel) valid
        fits load) (element_casts .float x)

/-! ## Strings -/

/-- One concrete byte decodes with `Mint8signed` to its sign extension. -/
theorem decode_char (byte : UInt8) :
    Memory.decode .int8Signed [.byte byte] =
      .int (Word32.cast .i8 .signed byte.toUInt32) := by
  have word : UInt32.ofNat (Memory.natOfBytes [byte]) = byte.toUInt32 := by
    apply UInt32.toNat.inj
    simp [Memory.natOfBytes]
  simp only [Memory.decode, Memory.projectBytes, Option.map, word]

/-- The byte `n` of the text of a string object, as a `char`. -/
theorem char_load {text : String} {block : Block} {n : Nat}
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero))
    (before : n < text.toByteArray.size) :
    memory.load .int8Signed block ((32 + n : Nat) : Int) =
      some (.int (Word32.cast .i8 .signed text.toByteArray[n].toUInt32)) := by
  obtain ⟨_, same, -, -, -, -, -, data, -⟩ := holds
  cases same
  have inside : n < text.toUTF8.data.toList.length := by simpa using before
  have one := Memory.State.loadBytes_of_loadBytes_sub data (skip := n) (count := 1)
    (by have below : n < text.utf8ByteSize := before; simp; omega)
  have cells : ((Memory.injectBytes text.toUTF8.data.toList).drop n).take 1 =
      [.byte text.toByteArray[n]] := by
    rw [Memory.injectBytes, ← List.map_drop, ← List.map_take, List.drop_eq_getElem_cons inside]
    rfl
  rw [cells] at one
  exact (Memory.State.load_of_loadBytes (chunk := .int8Signed) one
    (by simp [Memory.aligned, Memory.chunkAlignment])).trans (congrArg some (decode_char _))

/-- The size word of a string object is the UTF-8 size plus the terminator. -/
theorem size_load {text : String} {block : Block}
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero)) :
    memory.load .int64 block ((8 : Nat) : Int) =
        some (.long (UInt64.ofNat (text.utf8ByteSize + 1))) ∧
      32 + (text.utf8ByteSize + 1) < 2 ^ 64 := by
  obtain ⟨_, same, fits, -, size, -⟩ := holds
  cases same
  exact ⟨size, fits⟩

/-- `lean_string_size(s) - 1` is the UTF-8 size. -/
theorem size_sub (n : Nat) (m : Memory.State) :
    (clightModel program runtime).binary .sub (.long (UInt64.ofNat (n + 1))) size
      (.int 1) ScalarClight.signedIntType m = some (.long (UInt64.ofNat n)) := by
  have word : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
    rw [UInt64.ofNat_add]
    simp
  exact congrArg (fun w => some (Value.long w)) word

/-- The size reader needs only the stored byte count, including the final NUL.
The Clight subtraction removes exactly that byte before the call to `lean_box`. -/
theorem stringByteSize_from_word (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (sized : defined "lean_string_size" (Shape.string.word "m_size") ∈ program.input.definitions)
    (cast : defined Shape.string.castName Shape.string.cast ∈ program.input.definitions)
    (boxes : Inline.box ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.string.struct)
      (cName "m_size") = some (Offset.ofInt 8, .full))
    {n : Nat} {block : Block} (valid : memory.validBlock block) (fits : n < 2 ^ 64)
    (load : memory.load .int64 block ((8 : Nat) : Int) = some (.long (UInt64.ofNat (n + 1)))) :
    Reads program runtime memory stringByteSize [.pointer block Offset.zero]
      (.long (taggedWord n)) := by
  have boxed := box_reads (program := program) (runtime := runtime) (memory := memory)
    (UInt64.ofNat n)
  rw [UInt64.toNat_ofNat_of_lt' fits] at boxed
  exact .of_body (show [cName "s"].Nodup from by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩
    fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, sized, by decide +kernel⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      (Shape.string.word_reads nodup cast offset (by decide +kernel) valid load) <| .next <|
    .call ⟨nodup, boxes, by decide +kernel⟩
      (.cons (.binary (.temporary (ite_eq_left rfl)) (.int 1 _) (size_sub _)) (fun _ => rfl) .nil)
      boxed <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- **`lean_string_utf8_byte_size`** returns the scalar object of the UTF-8 size. -/
theorem stringByteSize_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (sized : defined "lean_string_size" (Shape.string.word "m_size") ∈ program.input.definitions)
    (cast : defined Shape.string.castName Shape.string.cast ∈ program.input.definitions)
    (boxes : Inline.box ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.string.struct)
      (cName "m_size") = some (Offset.ofInt 8, .full))
    {text : String} {block : Block} (valid : memory.validBlock block)
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero)) :
    Reads program runtime memory stringByteSize [.pointer block Offset.zero]
      (.long (taggedWord text.utf8ByteSize)) := by
  obtain ⟨load, fits⟩ := size_load holds
  exact stringByteSize_from_word nodup sized cast boxes offset valid (by omega) load

/-- The element `n` of the characters of a string. -/
theorem char_value {var : Reader} {temps : TempEnvironment (clightModel program runtime)}
    {e i : Clight.Expr} {text : String} {block : Block} {n : Nat}
    (table : HasValue program runtime memory var temps e (.pointer block (Offset.ofInt 32)))
    (position : HasValue program runtime memory var temps i (.long (UInt64.ofNat n)))
    (adds : classifyAdd e.typeOf i.typeOf = .pointerLong char)
    (valid : memory.validBlock block)
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero))
    (before : n < text.toByteArray.size) :
    HasValue program runtime memory var temps (index e i char)
      (.int (Word32.cast .i8 .signed text.toByteArray[n].toUInt32)) := by
  have fits := (size_load holds).2
  have below : n < text.utf8ByteSize := before
  have word : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (show n < 2 ^ 64 by omega)
  exact .element (width := 1) (byte := 32) table position adds rfl (by decide) rfl
    (by decide +kernel) valid (by rw [word]; omega)
    (by rw [word, Nat.one_mul]; exact char_load holds before)

/-- A `char` as a `uint8_t` is the byte. -/
theorem char_casts (b : UInt8) (m : Memory.State) :
    (clightModel program runtime).cast (.int (Word32.cast .i8 .signed b.toUInt32)) char
      ScalarClight.uint8Type m = some (.int b.toUInt32) :=
  congrArg (fun w => some (Value.int w))
    ((Contract.OfNat.cast_i8_unsigned_signed _).trans (by rw [UInt8.toUInt8_toUInt32]))

/-- **`lean_string_uget_byte_fast`** returns the byte at a word index before the end. -/
theorem stringUgetByte_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (chars : defined "lean_string_cstr" (Shape.string.cptr char) ∈ program.input.definitions)
    (cast : defined Shape.string.castName Shape.string.cast ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.string.struct)
      (cName "m_data") = some (Offset.ofInt 32, .full))
    {text : String} {block : Block} (valid : memory.validBlock block)
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero)) {n : Nat}
    (before : n < text.toByteArray.size) :
    Reads program runtime memory stringUgetByte
      [.pointer block Offset.zero, .long (UInt64.ofNat n)]
      (.int text.toByteArray[n].toUInt32) :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨nodup, chars, by decide +kernel⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      (Shape.string.cptr_reads char nodup cast offset block) <| .next <|
    .return (.cast (char_value (.temporary (ite_eq_left rfl))
      (.second (by decide +kernel) size_same) rfl valid holds before) (char_casts _))
      fun _ => congrArg (fun w => some (Value.int w)) (Contract.cast_uint8 _)

/-- **`lean_string_get_byte_fast`** returns the byte at an index before the end that is a scalar
object. -/
theorem stringGetByte_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (chars : defined "lean_string_cstr" (Shape.string.cptr char) ∈ program.input.definitions)
    (cast : defined Shape.string.castName Shape.string.cast ∈ program.input.definitions)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.string.struct)
      (cName "m_data") = some (Offset.ofInt 32, .full))
    {text : String} {block : Block} (valid : memory.validBlock block)
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero)) {n : Nat}
    (small : n < Source.Model.bound) (before : n < text.toByteArray.size) :
    Reads program runtime memory stringGetByte [.pointer block Offset.zero, .long (taggedWord n)]
      (.int text.toByteArray[n].toUInt32) :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, chars, by decide +kernel⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      (Shape.string.cptr_reads char nodup cast offset block) <| .next <|
    .assign (.tail _ (.tail _ (.head _))) (.pointer _ _) (.temporary (ite_eq_left rfl))
      (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, by decide +kernel⟩
      (.cons (.other (by decide +kernel) (.second (by decide +kernel) object_same))
        (fun _ => rfl) .nil) (unbox_reads small) <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.head _)))) (.long _ _) (.temporary (ite_eq_left rfl))
      (fun _ => rfl) <| .next <|
    .sequence <| .next <|
    .return (char_value (.other (by decide +kernel) (.assigned (by decide +kernel)))
      (.assigned size_same) rfl valid holds before) (char_casts _)

/-- **`lean_string_utf8_at_end`** at a position that is a scalar object returns whether it is at or
past the UTF-8 size. -/
theorem stringAtEnd_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (sized : defined "lean_string_size" (Shape.string.word "m_size") ∈ program.input.definitions)
    (cast : defined Shape.string.castName Shape.string.cast ∈ program.input.definitions)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.string.struct)
      (cName "m_size") = some (Offset.ofInt 8, .full))
    {text : String} {block : Block} (valid : memory.validBlock block)
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero)) {n : Nat}
    (small : n < Source.Model.bound) :
    Reads program runtime memory stringAtEnd [.pointer block Offset.zero, .long (taggedWord n)]
      (.int (decide (text.utf8ByteSize ≤ n)).toUInt8.toUInt32) := by
  obtain ⟨load, fits⟩ := size_load holds
  have compares (m : Memory.State) : (clightModel program runtime).binary .greaterEqual
      (.long (UInt64.ofNat n)) size (.long (UInt64.ofNat text.utf8ByteSize)) size m =
        some (.int (decide (text.utf8ByteSize ≤ n)).toUInt8.toUInt32) := by
    rw [atLeast_words (Nat.lt_trans small (by decide)) (by omega)]
    cases decide (text.utf8ByteSize ≤ n) <;> rfl
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, by decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, isScalar.call (.tagged (MpzGhost.taggedWord_odd small))⟩) <| .next <|
    .ifThenElse false (.unary (u := .int (UInt32.ofNat 1)) (.temporary (ite_eq_left rfl))
      fun _ => rfl) (fun _ => rfl) <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, by decide +kernel⟩
      (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil) (unbox_reads small) <|
    .next <|
    .call ⟨nodup, sized, by decide +kernel⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      (Shape.string.word_reads nodup cast offset (by decide +kernel) valid load) <| .next <|
    .setTemp (.cast (.binary (.temporary rfl)
      (.binary (.temporary (ite_eq_left rfl)) (.int 1 _) (size_sub _)) compares)
      (v := .int (decide (text.utf8ByteSize ≤ n)).toUInt8.toUInt32)
      fun _ => by cases decide (text.utf8ByteSize ≤ n) <;> rfl) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => by
      cases decide (text.utf8ByteSize ≤ n) <;> rfl

end CertiLean.Tactic.Header.Inline.ObjectBody
