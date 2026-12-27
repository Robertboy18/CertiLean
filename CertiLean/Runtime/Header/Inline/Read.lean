/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.StoreStore
public import CertiLean.Runtime.Header.Inline.Run

/-!
# What the bodies of `lean.h` do to the memory of the caller

Many `static inline` functions of `lean.h` read a field or an element of an object and return a
word, and others also write one. What such a call does depends only on the blocks of the caller, so
it can be stated from the memory of the caller alone, and its run needs no reasoning about the
blocks of the frames:

* `HasValue program runtime memory var temps e v`, `HasPlace` and `HasValues`: an expression has the
  value `v`, is a place, and the arguments of a call have the values `vs`, in every memory that
  preserves the blocks of `memory`. The rules are one per form of expression; `HasValue.field` reads
  a structure field and `HasValue.element` an element of a table, from a valid block of `memory`.
* `Updates program runtime memory function arguments after v`: from every memory that preserves the
  blocks of `memory`, the call of `function` returns `v` and changes these blocks to those of
  `after`. It changes no other block.
* `Reads program runtime memory function arguments v`: the case where `after` is `memory`.
* `ExternalUpdates`: the same for a function of the runtime library.
* `BodyUpdates`: a statement and the statements after it do so. A call in the body needs `Updates`
  or `ExternalUpdates` of its callee.
* `Updates.of_body`: the call of a function whose body does so.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318

/-- An assignment to a place of a type that is not copied as a block, at a block where two memories
agree: when `right` assigns `value` to `stored`, `left` assigns it to a memory that agrees with
`stored` at the block. -/
theorem State.AgreesAt.exists_assignLocation {composites : CompositeEnvironment}
    {type : Clight.CType} {left right stored : State} {block : Block} {offset : Offset}
    {bits : Bitfield} {value : Value} (mode : accessMode type ≠ .byCopy)
    (agreement : left.AgreesAt right block)
    (assigned : assignLocation composites type right block offset bits value = some stored) :
    ∃ leftStored, assignLocation composites type left block offset bits value = some leftStored ∧
      leftStored.AgreesAt stored block := by
  cases bits with
  | full =>
    unfold assignLocation at assigned ⊢
    cases access : accessMode type with
    | byValue chunk =>
      simp only [access, State.storePointer_eq] at assigned ⊢
      exact agreement.exists_store assigned
    | byCopy => exact absurd access mode
    | byReference => simp [access] at assigned
    | byNothing => simp [access] at assigned
  | bits size signedness position width =>
    unfold assignLocation at assigned ⊢
    simp only [State.loadPointer_eq, State.storePointer_eq, agreement.load] at assigned ⊢
    split at assigned
    · split at assigned
      · split at assigned
        · next valid _ _ _ =>
          simp only [valid, ↓reduceIte]
          exact agreement.exists_store assigned
        · cases assigned
      · cases assigned
    · cases assigned

/-- A store is an assignment to the place, at a type that the memory writes by value. -/
theorem assignLocation_of_store {composites : CompositeEnvironment} {type : Clight.CType}
    {chunk : Clight.MemoryChunk} {memory stored : State} {block : Block} {offset : Offset}
    {byte : Nat} {value : Value} (mode : accessMode type = .byValue chunk)
    (at_byte : offset.toNat = byte)
    (writes : memory.store chunk block (byte : Int) value = some stored) :
    assignLocation composites type memory block offset .full value = some stored := by
  subst at_byte
  simp only [assignLocation, mode, State.storePointer_eq]
  exact writes

/-- A store into a block of a memory can be made in every memory that preserves its blocks. What it
leaves preserves the blocks of the memory after the store, and no other block changes. -/
theorem State.PreservesExistingBlocks.exists_store {memory after later : State}
    {chunk : Clight.MemoryChunk} {block : Block} {offset : Int} {value : Value}
    (kept : memory.PreservesExistingBlocks later) (valid : memory.validBlock block)
    (writes : memory.store chunk block offset value = some after) :
    ∃ final, later.store chunk block offset value = some final ∧
      after.PreservesExistingBlocks final ∧
        later.PreservesBlocksOutside memory.validBlock final := by
  obtain ⟨final, stored, agrees⟩ := (kept.agrees block valid).symm.exists_store writes
  have same := State.nextBlock_store writes
  refine ⟨final, stored, ⟨?_, fun other at_other => ?_⟩,
    (State.PreservesBlocksOutside.refl _ _).store (.inr valid) stored⟩
  · rw [same, State.nextBlock_store stored]
    exact kept.frontierMonotone
  · by_cases equal : other = block
    · exact equal ▸ agrees.symm
    · have before : memory.validBlock other := by
        unfold State.validBlock at at_other ⊢
        rwa [← same]
      exact ((State.store_agreesAt_of_ne equal writes).symm.trans (kept.agrees other before)).trans
        (State.store_agreesAt_of_ne equal stored)

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface} {memory : Memory.State}
  {var : Reader} {temps : TempEnvironment (clightModel program runtime)}

/-! ## Expressions -/

/-- The expression has the value `v` in every memory that preserves the blocks of `memory`. -/
def HasValue (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (memory : Memory.State) (var : Reader) (temps : TempEnvironment (clightModel program runtime))
    (e : Clight.Expr) (v : Concrete.Value) : Prop :=
  ∀ later : Memory.State, memory.PreservesExistingBlocks later →
    value? program runtime var temps later e = some v

namespace HasValue

theorem named {x : Clight.Ident} {type : Clight.CType} {v : Concrete.Value}
    (read : var x type = some v) :
    HasValue program runtime memory var temps (.variable x type) v :=
  fun _ _ => read

theorem temporary {x : Clight.Ident} {type : Clight.CType} {v : Concrete.Value}
    (read : temps x = some v) :
    HasValue program runtime memory var temps (.tempVariable x type) v :=
  fun _ _ => read

theorem int (bits : UInt32) (type : Clight.CType) :
    HasValue program runtime memory var temps (.constInt bits type) (.int bits) :=
  fun _ _ => rfl

theorem long (bits : UInt64) (type : Clight.CType) :
    HasValue program runtime memory var temps (.constLong bits type) (.long bits) :=
  fun _ _ => rfl

theorem cast {e : Clight.Expr} {type : Clight.CType} {u v : Concrete.Value}
    (value : HasValue program runtime memory var temps e u)
    (casts : ∀ m, (clightModel program runtime).cast u e.typeOf type m = some v) :
    HasValue program runtime memory var temps (.cast e type) v :=
  fun later kept => (value?_cast type (value later kept)).trans (casts later)

theorem unary {e : Clight.Expr} {operation : Clight.UnaryOperation} {type : Clight.CType}
    {u v : Concrete.Value} (value : HasValue program runtime memory var temps e u)
    (computes : ∀ m, (clightModel program runtime).unary operation u e.typeOf m = some v) :
    HasValue program runtime memory var temps (.unary operation e type) v :=
  fun later kept => by
    simp only [value?, value later kept]
    exact computes later

theorem binary {left right : Clight.Expr} {operation : Clight.BinaryOperation}
    {type : Clight.CType} {a b v : Concrete.Value}
    (first : HasValue program runtime memory var temps left a)
    (second : HasValue program runtime memory var temps right b)
    (computes : ∀ m, (clightModel program runtime).binary operation a left.typeOf b right.typeOf m =
      some v) :
    HasValue program runtime memory var temps (.binary operation left right type) v :=
  fun later kept => by
    simp only [value?, first later kept, second later kept]
    exact computes later

/-- The value at a place of a block, at a type that the memory reads by value. -/
theorem dereferenced {type : Clight.CType} {chunk : Clight.MemoryChunk} {block : Block}
    {offset : Offset} {v : Concrete.Value} (mode : accessMode type = .byValue chunk)
    (load : memory.load chunk block (offset.toNat : Int) = some v) :
    Memory.dereferenceLocation type memory block offset .full = some v := by
  unfold Memory.dereferenceLocation
  simp only [mode, Memory.State.loadPointer_eq]
  exact load

/-- The place of the field `member` of the structure at offset 0 of a block. -/
theorem place {e : Clight.Expr} {name member : Clight.Ident} {attributes : Clight.Attr}
    {block : Block} {delta : Offset} {bits : Bitfield}
    (pointer : HasValue program runtime memory var temps e (.pointer block Offset.zero))
    (offset : FieldLayout.structFieldOffset program.composites name member = some (delta, bits))
    {later : Memory.State} (kept : memory.PreservesExistingBlocks later) :
    fieldPlace? program.composites
      (value? program runtime var temps later (.dereference e (.struct name attributes)))
      (.struct name attributes) member = some (block, delta, bits) := by
  have whole : value? program runtime var temps later (.dereference e (.struct name attributes)) =
      some (.pointer block Offset.zero) := by
    simp only [value?, pointer later kept]
    rfl
  have zero : Offset.add Offset.zero delta = delta := by
    show (0 : UInt64) + delta = delta
    exact UInt64.zero_add delta
  simp only [whole, fieldPlace?, offset, zero]

/-- A structure field, a bit field included, with the value that the memory reads at its place in a
valid block. -/
theorem member {e : Clight.Expr} {name member : Clight.Ident} {attributes : Clight.Attr}
    {type : Clight.CType} {block : Block} {delta : Offset} {bits : Bitfield} {v : Concrete.Value}
    (pointer : HasValue program runtime memory var temps e (.pointer block Offset.zero))
    (offset : FieldLayout.structFieldOffset program.composites name member = some (delta, bits))
    (valid : memory.validBlock block)
    (read : Memory.dereferenceLocation type memory block delta bits = some v) :
    HasValue program runtime memory var temps
      (.field (.dereference e (.struct name attributes)) member type) v :=
  fun later kept => by
    rw [value?]
    simp only [Clight.Expr.typeOf, place pointer offset kept]
    exact (kept.dereferenceLocation valid _ _ _).symm.trans read

/-- A structure field that the memory reads by value, at a byte of a valid block. -/
theorem field {e : Clight.Expr} {name member : Clight.Ident} {attributes : Clight.Attr}
    {type : Clight.CType} {chunk : Clight.MemoryChunk} {block : Block} {delta : Offset}
    {byte : Nat} {v : Concrete.Value}
    (pointer : HasValue program runtime memory var temps e (.pointer block Offset.zero))
    (offset : FieldLayout.structFieldOffset program.composites name member = some (delta, .full))
    (at_byte : delta.toNat = byte) (mode : accessMode type = .byValue chunk)
    (valid : memory.validBlock block) (load : memory.load chunk block (byte : Int) = some v) :
    HasValue program runtime memory var temps
      (.field (.dereference e (.struct name attributes)) member type) v :=
  .member pointer offset valid (dereferenced mode (by subst at_byte; exact load))

/-- A structure field of an array type is a pointer to the first element. -/
theorem table {e : Clight.Expr} {name member : Clight.Ident} {attributes : Clight.Attr}
    {element : Clight.CType} {count : Int} {tableAttributes : Clight.Attr} {block : Block}
    {delta : Offset}
    (pointer : HasValue program runtime memory var temps e (.pointer block Offset.zero))
    (offset : FieldLayout.structFieldOffset program.composites name member = some (delta, .full)) :
    HasValue program runtime memory var temps
      (.field (.dereference e (.struct name attributes)) member
        (.array element count tableAttributes)) (.pointer block delta) :=
  fun later kept => by
    rw [value?]
    simp only [Clight.Expr.typeOf, place pointer offset kept]
    rfl

/-- The byte of the element `index` of a table with elements of `width` bytes, when it is below
`2 ^ 64`. -/
theorem toNat_add_scaledOffset {start : Offset} {index : UInt64} {width : Nat}
    (small : width < 2 ^ 64) (fits : start.toNat + width * index.toNat < 2 ^ 64) :
    (FixedWord.add start (Scalar.scaledOffset width index)).toNat =
      start.toNat + width * index.toNat := by
  have scale : ((width : Int) % ((2 ^ 64 : Nat) : Int)).toNat = width := by
    rw [← Int.natCast_emod, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt small
  simp only [FixedWord.add, FixedWord.mul, FixedWord.repr, Scalar.scaledOffset, FixedWord.toBits,
    FixedWord.ofBits, Word64.ofBits, FixedWidth.add, FixedWidth.mul, FixedWidth.repr,
    UInt64.toNat_ofBitVec, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofInt,
    UInt64.toNat_toBitVec, scale]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits), Nat.mod_eq_of_lt fits]

/-- The pointer to the element `index` of a table with elements of `width` bytes. -/
theorem shifted {e i : Clight.Expr} {type pointed : Clight.CType} {block : Block} {start : Offset}
    {width : Nat} {index : UInt64}
    (table : HasValue program runtime memory var temps e (.pointer block start))
    (position : HasValue program runtime memory var temps i (.long index))
    (adds : Concrete.classifyAdd e.typeOf i.typeOf = .pointerLong type)
    (size : Concrete.sizeOf program.composites type = width) :
    HasValue program runtime memory var temps (.binary .add e i pointed)
      (.pointer block (FixedWord.add start (Scalar.scaledOffset width index))) :=
  fun later kept => by
    simp only [value?, table later kept, position later kept]
    show Scalar.add (Memory.scalarContext program.composites) _ _ _ _ later = _
    unfold Scalar.add
    rw [adds]
    show some (Concrete.Value.pointer block (FixedWord.add start
      (Scalar.scaledOffset (Concrete.sizeOf program.composites type) index))) = _
    rw [size]

/-- The value that a pointer into a valid block points to, at a type that the memory reads by
value. -/
theorem pointed {e : Clight.Expr} {type : Clight.CType} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Offset} {v : Concrete.Value}
    (pointer : HasValue program runtime memory var temps e (.pointer block offset))
    (mode : accessMode type = .byValue chunk) (valid : memory.validBlock block)
    (load : memory.load chunk block (offset.toNat : Int) = some v) :
    HasValue program runtime memory var temps (.dereference e type) v :=
  fun later kept => by
    rw [value?, pointer later kept]
    exact (kept.dereferenceLocation valid _ _ _).symm.trans (dereferenced mode load)

/-- The element `index` of a table of elements that the memory reads by value, in a valid block. -/
theorem element {e i : Clight.Expr} {type pointed : Clight.CType} {chunk : Clight.MemoryChunk}
    {block : Block} {start : Offset} {byte width : Nat} {index : UInt64} {v : Concrete.Value}
    (table : HasValue program runtime memory var temps e (.pointer block start))
    (position : HasValue program runtime memory var temps i (.long index))
    (adds : Concrete.classifyAdd e.typeOf i.typeOf = .pointerLong type)
    (size : Concrete.sizeOf program.composites type = width) (small : width < 2 ^ 64)
    (mode : accessMode type = .byValue chunk) (at_byte : start.toNat = byte)
    (valid : memory.validBlock block) (fits : byte + width * index.toNat < 2 ^ 64)
    (load : memory.load chunk block ((byte + width * index.toNat : Nat) : Int) = some v) :
    HasValue program runtime memory var temps (.dereference (.binary .add e i pointed) type) v :=
  .pointed (.shifted table position adds size) mode valid
    (by subst at_byte; rw [toNat_add_scaledOffset small fits]; exact load)

end HasValue

/-- The first parameter of a call has the first argument. -/
theorem HasValue.first {x : Clight.Ident} {type : Clight.CType}
    {parameters : List (Clight.Ident × Clight.CType)} {v : Concrete.Value}
    {arguments : List Concrete.Value} (same : Program.declarationTypeBEq type type = true) :
    HasValue program runtime memory
      (declaredParameterValue? ((x, type) :: parameters) (v :: arguments)) temps
      (.variable x type) v :=
  .named (declaredParameterValue?_cons_self _ _ same)

/-- The second parameter of a call has the second argument. -/
theorem HasValue.second {x y : Clight.Ident} {first type : Clight.CType}
    {parameters : List (Clight.Ident × Clight.CType)} {u v : Concrete.Value}
    {arguments : List Concrete.Value} (other : x ≠ y)
    (same : Program.declarationTypeBEq type type = true) :
    HasValue program runtime memory
      (declaredParameterValue? ((x, first) :: (y, type) :: parameters) (u :: v :: arguments)) temps
      (.variable y type) v :=
  .named (by simp [declaredParameterValue?, other, same])

/-- The third parameter of a call has the third argument. -/
theorem HasValue.third {x y z : Clight.Ident} {first second type : Clight.CType}
    {parameters : List (Clight.Ident × Clight.CType)} {t u v : Concrete.Value}
    {arguments : List Concrete.Value} (other : x ≠ z) (another : y ≠ z)
    (same : Program.declarationTypeBEq type type = true) :
    HasValue program runtime memory
      (declaredParameterValue? ((x, first) :: (y, second) :: (z, type) :: parameters)
        (t :: u :: v :: arguments)) temps (.variable z type) v :=
  .named (by simp [declaredParameterValue?, other, another, same])

/-- A local variable has the value that was assigned to it. -/
theorem HasValue.assigned {x : Clight.Ident} {type : Clight.CType} {v : Concrete.Value}
    (same : Program.declarationTypeBEq type type = true) :
    HasValue program runtime memory (setDeclaredVariable var x type v) temps (.variable x type)
      v :=
  .named (by simp [setDeclaredVariable, same])

/-- An assignment keeps the values of the other variables. -/
theorem HasValue.other {x y : Clight.Ident} {assigned type : Clight.CType}
    {u v : Concrete.Value} (other : y ≠ x)
    (value : HasValue program runtime memory var temps (.variable y type) v) :
    HasValue program runtime memory (setDeclaredVariable var x assigned u) temps
      (.variable y type) v :=
  fun later kept => by
    have read := value later kept
    simp only [value?, setDeclaredVariable, other, ↓reduceIte] at read ⊢
    exact read

/-- The expression is the place `place` in every memory that preserves the blocks of `memory`. -/
def HasPlace (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (memory : Memory.State) (var : Reader) (temps : TempEnvironment (clightModel program runtime))
    (e : Clight.Expr) (place : Block × Offset × Bitfield) : Prop :=
  ∀ later : Memory.State, memory.PreservesExistingBlocks later →
    place? program runtime var temps later e = some place

/-- What a pointer points to. -/
theorem HasPlace.pointed {e : Clight.Expr} {type : Clight.CType} {block : Block} {offset : Offset}
    (pointer : HasValue program runtime memory var temps e (.pointer block offset)) :
    HasPlace program runtime memory var temps (.dereference e type) (block, offset, .full) :=
  fun later kept => by rw [place?, pointer later kept]

/-- A field of the structure at offset 0 of a block. -/
theorem HasPlace.field {e : Clight.Expr} {name member : Clight.Ident} {attributes : Clight.Attr}
    {type : Clight.CType} {block : Block} {delta : Offset} {bits : Bitfield}
    (pointer : HasValue program runtime memory var temps e (.pointer block Offset.zero))
    (offset : FieldLayout.structFieldOffset program.composites name member = some (delta, bits)) :
    HasPlace program runtime memory var temps
      (.field (.dereference e (.struct name attributes)) member type) (block, delta, bits) :=
  fun _ kept => HasValue.place pointer offset kept

/-- The arguments of a call, cast to the parameter types, have the values `vs` in every memory that
preserves the blocks of `memory`. -/
def HasValues (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (memory : Memory.State) (var : Reader) (temps : TempEnvironment (clightModel program runtime))
    (es : List Clight.Expr) (types : List Clight.CType) (vs : List Concrete.Value) : Prop :=
  ∀ later : Memory.State, memory.PreservesExistingBlocks later →
    values? program runtime var temps later es types = some vs

theorem HasValues.nil : HasValues program runtime memory var temps [] [] [] :=
  fun _ _ => rfl

theorem HasValues.cons {e : Clight.Expr} {es : List Clight.Expr} {type : Clight.CType}
    {types : List Clight.CType} {u v : Concrete.Value} {vs : List Concrete.Value}
    (value : HasValue program runtime memory var temps e u)
    (casts : ∀ m, (clightModel program runtime).cast u e.typeOf type m = some v)
    (rest : HasValues program runtime memory var temps es types vs) :
    HasValues program runtime memory var temps (e :: es) (type :: types) (v :: vs) :=
  fun later kept => by
    simp only [values?, value later kept, casts later, rest later kept]

/-! ## Functions and bodies -/

/-- **What a call does to the memory of the caller.** From every memory that preserves the blocks of
`memory`, the call of `function` on `arguments` returns `v`. The memory after the call preserves the
blocks of `after`, which are those of `memory`, and every block of its own memory that `memory` does
not have. -/
structure Updates (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (memory : Memory.State) (function : Clight.Function) (arguments : List Concrete.Value)
    (after : Memory.State) (v : Concrete.Value) : Prop where
  /-- No block of the caller is allocated. -/
  frontier : after.nextBlock = memory.nextBlock
  /-- The call, from every memory with the blocks of the caller. -/
  run : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
    ∃ final, after.PreservesExistingBlocks final ∧
      later.PreservesBlocksOutside memory.validBlock final ∧
        CallReturns program runtime function arguments later final v

/-- From every memory that preserves the blocks of `memory`, the call of `function` on `arguments`
returns `v`, in a memory that preserves the blocks of its own memory. -/
abbrev Reads (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (memory : Memory.State) (function : Clight.Function) (arguments : List Concrete.Value)
    (v : Concrete.Value) : Prop :=
  Updates program runtime memory function arguments memory v

/-- **What a call of an external function does to the memory of the caller.** From every memory that
preserves the blocks of `memory`, the runtime has a call of the function on `arguments` that returns
`v` and changes these blocks to those of `after`, and no other block. -/
structure ExternalUpdates (runtime : Concrete.Runtime.Interface) (memory : Memory.State)
    (function : Clight.ExternalFunction) (arguments : List Concrete.Value) (after : Memory.State)
    (v : Concrete.Value) : Prop where
  /-- No block of the caller is allocated. -/
  frontier : after.nextBlock = memory.nextBlock
  /-- The call, from every memory with the blocks of the caller. -/
  run : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
    ∃ trace final, after.PreservesExistingBlocks final ∧
      later.PreservesBlocksOutside memory.validBlock final ∧
        runtime.externalCall function arguments later trace v final

/-- An external function that has a call from every memory and keeps it. -/
theorem ExternalUpdates.of_keeps {function : Clight.ExternalFunction}
    {arguments : List Concrete.Value} {v : Concrete.Value}
    (returns : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ∃ trace, runtime.externalCall function arguments later trace v later) :
    ExternalUpdates runtime memory function arguments memory v where
  frontier := rfl
  run later kept :=
    have ⟨trace, call⟩ := returns later kept
    ⟨trace, later, kept, .refl _ _, call⟩

/-- A function that `Computes` a value reads nothing else. -/
theorem Computes.reads {function : Clight.Function} {arguments : List Concrete.Value}
    {v : Concrete.Value} (computes : Computes program runtime function arguments v)
    (memory : Memory.State) : Reads program runtime memory function arguments v where
  frontier := rfl
  run later kept :=
    have ⟨final, preserved, returns⟩ := computes.callReturnsFrom later
    ⟨final, kept.trans preserved, preserved.outside _, returns.callReturns⟩

/-- Whether an expression of the type is read, written and passed by value: the types of the
parameters of `lean.h`. -/
def byValue : Clight.CType → Bool
  | .int .. | .long .. | .float .. | .pointer .. => true
  | _ => false

theorem byValueType_of_byValue : ∀ {type : Clight.CType}, byValue type = true →
    ClightSemantics.ByValueType type
  | .int .., _ => .int _ _ _
  | .long .., _ => .long _ _
  | .float .., _ => .float _ _
  | .pointer .., _ => .pointer _ _

/-- A type that is passed by value is not copied as a block. -/
theorem accessMode_ne_byCopy : ∀ {type : Clight.CType}, byValue type = true →
    accessMode type ≠ .byCopy
  | .int size sign _, _ => by cases size <;> cases sign <;> simp [accessMode]
  | .long .., _ => by simp [accessMode]
  | .float size _, _ => by cases size <;> simp [accessMode]
  | .pointer .., _ => by simp [accessMode]

/-- In every memory that preserves the blocks of `memory`, the statement and then the statements
`pending` of a frame of `function` with the variables `var` and the temporaries `temps` return `v`
and change the blocks of `memory` to those of `after`. The rules are those of `BodyRuns`, for a body
whose values depend on the blocks of the caller only: `store` writes into one of them, `call` stores
the result of the callee in a temporary and `callNone` drops it, and `externalUpdates` does either.
`BodyUpdates.external` and `BodyUpdates.ifThenElse` are the rules for a call that keeps the memory
and for a condition whose truth does not depend on it. -/
inductive BodyUpdates (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (after : Memory.State) (v : Concrete.Value) :
    Clight.Statement → List Clight.Statement → Memory.State → Reader →
      TempEnvironment (clightModel program runtime) → Prop where
  | return {e pending var temps u} (value : HasValue program runtime after var temps e u)
      (casts : ∀ m, (clightModel program runtime).cast u e.typeOf function.returnType m = some v) :
      BodyUpdates program runtime function after v (.return (some e)) pending after var temps
  | fallOff {var : Reader} {temps : TempEnvironment (clightModel program runtime)}
      (nothing : v = .undefined) :
      BodyUpdates program runtime function after v .skip [] after var temps
  | setTemp {x e pending memory var temps u}
      (value : HasValue program runtime memory var temps e u)
      (rest : BodyUpdates program runtime function after v .skip pending memory var
        (temps.set x u)) :
      BodyUpdates program runtime function after v (.setTemp x e) pending memory var temps
  | assign {x type e pending memory var temps u w}
      (declared : (x, type) ∈ function.parameters ++ function.variables)
      (typed : ClightSemantics.ByValueType type)
      (value : HasValue program runtime memory var temps e u)
      (casts : ∀ m, (clightModel program runtime).cast u e.typeOf type m = some w)
      (rest : BodyUpdates program runtime function after v .skip pending memory
        (setDeclaredVariable var x type w) temps) :
      BodyUpdates program runtime function after v (.assign (.variable x type) e) pending memory
        var temps
  | store {target e pending memory stored var temps block offset bits u w}
      (place : HasPlace program runtime memory var temps target (block, offset, bits))
      (valid : memory.validBlock block) (typed : byValue target.typeOf = true)
      (value : HasValue program runtime memory var temps e u)
      (casts : ∀ m, (clightModel program runtime).cast u e.typeOf target.typeOf m = some w)
      (writes : Memory.assignLocation program.composites target.typeOf memory block offset bits w =
        some stored)
      (rest : BodyUpdates program runtime function after v .skip pending stored var temps) :
      BodyUpdates program runtime function after v (.assign target e) pending memory var temps
  | call {result identifier callee args pending memory changed var temps vs u}
      (target : CallTarget program function identifier callee)
      (arguments : HasValues program runtime memory var temps args
        (callee.parameters.map Prod.snd) vs)
      (updates : Updates program runtime memory callee vs changed u)
      (rest : BodyUpdates program runtime function after v .skip pending changed var
        (temps.set result u)) :
      BodyUpdates program runtime function after v
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        pending memory var temps
  | callNone {identifier callee args pending memory changed var temps vs u}
      (target : CallTarget program function identifier callee)
      (arguments : HasValues program runtime memory var temps args
        (callee.parameters.map Prod.snd) vs)
      (updates : Updates program runtime memory callee vs changed u)
      (rest : BodyUpdates program runtime function after v .skip pending changed var temps) :
      BodyUpdates program runtime function after v
        (.call none (.variable identifier (ClightSemantics.functionType callee)) args)
        pending memory var temps
  | externalUpdates {result identifier externalFunction argumentTypes resultType convention args
      pending memory changed var temps vs u}
      (target : ExternalTarget program function identifier externalFunction argumentTypes
        resultType convention)
      (arguments : HasValues program runtime memory var temps args argumentTypes vs)
      (updates : ExternalUpdates runtime memory externalFunction vs changed u)
      (rest : BodyUpdates program runtime function after v .skip pending changed var
        (setOptionalTemp result u temps)) :
      BodyUpdates program runtime function after v
        (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
        pending memory var temps
  | next {statement pending memory var temps}
      (rest : BodyUpdates program runtime function after v statement pending memory var temps) :
      BodyUpdates program runtime function after v .skip (statement :: pending) memory var temps
  | sequence {first second pending memory var temps}
      (rest : BodyUpdates program runtime function after v first (second :: pending) memory var
        temps) :
      BodyUpdates program runtime function after v (.sequence first second) pending memory var temps
  | conditional {condition thenBranch elseBranch pending memory var temps u} (decision : Bool)
      (value : HasValue program runtime memory var temps condition u)
      (truth : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
        (clightModel program runtime).boolValue u condition.typeOf later = some decision)
      (rest : BodyUpdates program runtime function after v
        (if decision then thenBranch else elseBranch) pending memory var temps) :
      BodyUpdates program runtime function after v (.ifThenElse condition thenBranch elseBranch)
        pending memory var temps

variable {function : Clight.Function} {after : Memory.State} {v : Concrete.Value}

/-- A call of an external function that keeps the memory, with the result in a temporary. -/
theorem BodyUpdates.external {result identifier : Clight.Ident}
    {externalFunction : Clight.ExternalFunction} {argumentTypes : List Clight.CType}
    {resultType : Clight.CType} {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement} {vs : List Concrete.Value} {u : Concrete.Value}
    (target : ExternalTarget program function identifier externalFunction argumentTypes
      resultType convention)
    (arguments : HasValues program runtime memory var temps args argumentTypes vs)
    (returns : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ∃ trace, runtime.externalCall externalFunction vs later trace u later)
    (rest : BodyUpdates program runtime function after v .skip pending memory var
      (temps.set result u)) :
    BodyUpdates program runtime function after v
      (.call (some result) (.variable identifier (.function argumentTypes resultType convention))
        args) pending memory var temps :=
  .externalUpdates target arguments (.of_keeps returns) rest

/-- A condition whose truth does not depend on the memory. -/
theorem BodyUpdates.ifThenElse {condition : Clight.Expr} {thenBranch elseBranch : Clight.Statement}
    {pending : List Clight.Statement} {u : Concrete.Value} (decision : Bool)
    (value : HasValue program runtime memory var temps condition u)
    (truth : ∀ m, (clightModel program runtime).boolValue u condition.typeOf m = some decision)
    (rest : BodyUpdates program runtime function after v
      (if decision then thenBranch else elseBranch) pending memory var temps) :
    BodyUpdates program runtime function after v (.ifThenElse condition thenBranch elseBranch)
      pending memory var temps :=
  .conditional decision value (fun later _ => truth later) rest

/-- A body that updates the blocks of the caller allocates none. -/
theorem BodyUpdates.frontier {statement : Clight.Statement} {pending : List Clight.Statement}
    (updates : BodyUpdates program runtime function after v statement pending memory var temps) :
    after.nextBlock = memory.nextBlock := by
  induction updates with
  | «return» | fallOff => rfl
  | store _ _ _ _ _ writes _ ih => exact ih.trans (Memory.nextBlock_assignLocation writes)
  | call _ _ updates _ ih | callNone _ _ updates _ ih | externalUpdates _ _ updates _ ih =>
    exact ih.trans updates.frontier
  | setTemp _ _ ih | assign _ _ _ _ _ ih | next _ ih | sequence _ ih | conditional _ _ _ _ ih =>
    exact ih

/-- Memories with the same frontier have the same valid blocks. -/
theorem validBlock_of_frontier {first second : Memory.State}
    (same : second.nextBlock = first.nextBlock) {block : Block} (valid : second.validBlock block) :
    first.validBlock block := by
  unfold Memory.State.validBlock at valid ⊢
  rwa [← same]

/-- **A body that updates the blocks of the caller runs**, from every memory that preserves the
blocks of `memory`, in a frame whose blocks `memory` does not have and that may change those of
`memory`, to every postcondition that holds of the value in the memories that preserve the blocks of
`after`. -/
theorem BodyUpdates.runs {statement : Clight.Statement} {pending : List Clight.Statement}
    (updates : BodyUpdates program runtime function after v statement pending memory var temps) :
    ∀ {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
      {Q : Memory.State → Concrete.Value → Prop},
      (∀ exit, after.PreservesExistingBlocks exit → Q exit v) →
      ∀ {later : Memory.State}, memory.PreservesExistingBlocks later →
        (∀ block, memory.validBlock block → owned block) →
        (∀ {x block type}, locals x = some (block, type) → ¬ memory.validBlock block) →
          BodyRuns program runtime function locals owned Q true statement pending later var
            temps := by
  induction updates with
  | «return» value casts =>
    intro _ _ _ post later kept _ _
    exact .return (value later kept) (casts later) (post later kept)
  | fallOff nothing =>
    intro _ _ _ post later kept _ _
    exact .fallOff (nothing ▸ post later kept)
  | setTemp value _ ih =>
    intro _ _ _ post later kept inside fresh
    exact .setTemp (value later kept) (ih post kept inside fresh)
  | assign declared typed value casts _ ih =>
    intro _ _ _ post later kept inside fresh
    exact .assign declared typed (value later kept) (casts later) fun _ _ lookup assignment =>
      ih post (kept.assignLocation (fresh lookup) assignment) inside fresh
  | @store _ _ _ memory stored _ _ block _ _ _ _ place valid typed value casts writes _ ih =>
    intro _ _ _ post later kept inside fresh
    have same := Memory.nextBlock_assignLocation writes
    obtain ⟨laterStored, laterWrites, agrees⟩ :=
      (kept.agrees block valid).symm.exists_assignLocation (accessMode_ne_byCopy typed) writes
    refine .store (place later kept) (inside block valid) (value later kept) (casts later)
      laterWrites (ih post ⟨?_, fun other at_other => ?_⟩
        (fun other at_other => inside other (validBlock_of_frontier same at_other))
        fun lookup at_other => fresh lookup (validBlock_of_frontier same at_other))
    · rw [same, Memory.nextBlock_assignLocation laterWrites]
      exact kept.frontierMonotone
    · by_cases equal : other = block
      · exact equal ▸ agrees.symm
      · exact ((Memory.assignLocation_agreesAt_of_ne equal writes).symm.trans
          (kept.agrees other (validBlock_of_frontier same at_other))).trans
            (Memory.assignLocation_agreesAt_of_ne equal laterWrites)
  | call target arguments updates _ ih | callNone target arguments updates _ ih =>
    intro _ _ _ post later kept inside fresh
    obtain ⟨final, changed, others, run⟩ := updates.run later kept
    exact .call target (arguments later kept) (others.mono fun block _ valid => inside block valid)
      run (ih post changed
        (fun block valid => inside block (validBlock_of_frontier updates.frontier valid))
        fun lookup valid => fresh lookup (validBlock_of_frontier updates.frontier valid))
  | externalUpdates target arguments updates _ ih =>
    intro _ _ _ post later kept inside fresh
    obtain ⟨_, final, changed, others, call⟩ := updates.run later kept
    exact .external target (arguments later kept)
      (others.mono fun block _ valid => inside block valid) call (ih post changed
        (fun block valid => inside block (validBlock_of_frontier updates.frontier valid))
        fun lookup valid => fresh lookup (validBlock_of_frontier updates.frontier valid))
  | next _ ih =>
    intro _ _ _ post later kept inside fresh
    exact .next (ih post kept inside fresh)
  | sequence _ ih =>
    intro _ _ _ post later kept inside fresh
    exact .sequence (ih post kept inside fresh)
  | conditional decision value truth _ ih =>
    intro _ _ _ post later kept inside fresh
    exact .ifThenElse (value later kept) (truth later kept) (ih post kept inside fresh)

/-- **The call of a function whose body updates the blocks of the caller.** -/
theorem Updates.of_body {arguments : List Concrete.Value}
    (names : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (types : (function.parameters.map Prod.snd).all byValue = true)
    (length : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (body : ∀ temps, BodyUpdates program runtime function after v function.body [] memory
      (declaredParameterValue? function.parameters arguments) temps) :
    Updates program runtime memory function arguments after v := by
  have same := (body fun _ => none).frontier
  refine ⟨same, fun later kept => ?_⟩
  obtain ⟨_, final, others, ⟨rfl, changed⟩, run⟩ := returns_of_bodyRuns
    (G := fun final w => w = v ∧ after.PreservesExistingBlocks final) memory.validBlock
    (fun _ => kept.validBlock) names
    (fun parameter member => byValueType_of_byValue
      (List.all_eq_true.mp types parameter.2 (List.mem_map_of_mem member)))
    length casted fun {_ temps _} entered separate =>
      (body temps).runs (fun exit changed final leaves =>
        ⟨rfl, by rw [leaves.frontier]; exact changed.frontierMonotone, fun block valid =>
          (changed.agrees block valid).trans (leaves.agrees block
            (.inl (kept.validBlock (validBlock_of_frontier same valid))))⟩)
        (kept.trans entered) (fun _ => .inl) fun lookup valid =>
          (separate lookup).1 (kept.validBlock valid)
  exact ⟨final, changed, others, run⟩

end CertiLean.Runtime.Header.Inline
