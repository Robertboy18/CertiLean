/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.ObjectBodies
public meta import CertiLean.Contract.Rows.Inline.UpdateBodies

public import CertiLean.Contract.ObjectsTie
public import CertiLean.Contract.Rows.Inline.ObjectUpdates
public import CertiLean.Contract.Rows.Inline.ScalarArrays
public import CertiLean.Contract.Rows.Inline.Strings
public import CertiLean.Simulation.Concrete.Heap.SetTag
public import CertiLean.Source.Claim.ScalarPayload

/-!
# The claims of `markLinear` and `propagateMark`

`markLinear` of `Array`, `ByteArray`, `FloatArray` and `String` sets the top bit of the byte
`m_other` in the header of an object with one owner. `propagateMark` does the same to its second
argument when the first has the bit. In Lean both return an argument, so the bit is visible only in
the state: `HeapObject.withMark` sets it in the header of the source object.

* `ObjectBody.isMarkedCore`, `ObjectBody.Shape.markLinear`, `ObjectBody.Shape.propagateMark`: the
  bodies, for the structures of arrays, scalar arrays and strings.
* `Linear`: the four types.
* `Header`: what the header of such an object has in memory. The byte `m_other` is the one of the
  source object. With one owner the count is 1 and the word of `m_other` can be written.
* `markLinear_updates`: the body of `markLinear` leaves a memory of the state with the mark.
* `markLinear_refines`, `propagateMark_refines`: the claims, each proved once for the four types.

The claims say nothing of the mark of an object with more than one owner, which the C functions copy
first.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- **A bit field has the value that was written to it**, up to its width. -/
theorem extractBitfield_insertBitfield {position width : Int}
    (fits : position.toNat + width.toNat ≤ 32) (carrier inserted : UInt32) :
    extractBitfield .i32 .unsigned position width
        (insertBitfield position width carrier inserted) =
      UInt32.ofBitVec (FixedWidth.zeroExtend width.toNat inserted.toBitVec) := by
  apply UInt32.toBitVec_inj.mp
  simp only [extractBitfield, insertBitfield, UInt32.toBitVec_ofBitVec, FixedWidth.zeroExtend,
    FixedWidth.unsignedShiftRight, FixedWidth.bitOr, FixedWidth.shiftLeft, FixedWidth.bitAnd,
    FixedWidth.bitNot]
  ext index small
  by_cases inside : index < width.toNat
  · have shifted : position.toNat + index < 32 := by omega
    have mask : (BitVec.ofNat 32 (2 ^ width.toNat - 1))[index] = true := by
      rw [← BitVec.getLsbD_eq_getElem small, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp [inside, small]
    have above : ¬ max position 0 + (index : Int) < position := by omega
    simp [inside, small, shifted, mask, above]
  · simp [inside]

variable {memory after : State} {block : Block} {word value : UInt32}

/-- The read of a bit field of fewer than 32 bits in the word at an offset. -/
theorem dereferenceLocation_bits {position width : Int}
    (valid : bitfieldRangeValid .i32 position width = true)
    (narrow : bitfieldValueSignedness .i32 .unsigned width = .signed) {offset : Offset} {byte : Nat}
    (at_byte : offset.toNat = byte)
    (load : memory.load .int32 block (byte : Int) = some (.int word)) :
    dereferenceLocation (.int .i32 .signed Clight.noAttr) memory block offset
        (.bits .i32 .unsigned position width) =
      some (.int (extractBitfield .i32 .unsigned position width word)) := by
  subst at_byte
  simp only [dereferenceLocation, State.loadPointer_eq, valid, narrow, bitfieldCarrierChunk,
    decide_true, Bool.and_self, ↓reduceIte]
  exact (by rw [show memory.load .int32 block (Int.ofNat offset.toNat) = some (.int word)
    from load])

/-- The write of a bit field of fewer than 32 bits is a store of the word with the new bits. -/
theorem assignLocation_bits {composites : CompositeEnvironment} {position width : Int}
    (valid : bitfieldRangeValid .i32 position width = true)
    (narrow : bitfieldValueSignedness .i32 .unsigned width = .signed) {offset : Offset} {byte : Nat}
    (at_byte : offset.toNat = byte)
    (load : memory.load .int32 block (byte : Int) = some (.int word))
    (writes : memory.store .int32 block (byte : Int)
      (.int (insertBitfield position width word value)) = some after) :
    assignLocation composites (.int .i32 .signed Clight.noAttr) memory block offset
        (.bits .i32 .unsigned position width) (.int value) = some after := by
  subst at_byte
  simp only [assignLocation, State.loadPointer_eq, State.storePointer_eq, valid, narrow,
    bitfieldCarrierChunk, decide_true, Bool.and_self, ↓reduceIte]
  rw [show memory.load .int32 block (Int.ofNat offset.toNat) = some (.int word) from load]
  exact writes

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Runtime (linearMarkMask LinearMarkedOther)
open CertiLean.Source.Model (ScalarKind)
open ObjectBody (Shape defined Owned object t1 t2)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The bit field `m_other` of `lean_object`: 8 bits from bit 16 of the word at byte 4. -/
def otherField : Field where
  struct := cName "lean_object"
  name := cName "m_other"
  offset := 4
  bits := .bits .i32 .unsigned 16 8

/-! ## The bodies -/

namespace ObjectBody

open CertiLean.EmitC.ScalarClight (signedIntType boolType uint32Type)
open CertiLean.CompCert.V318.Clight (Expr CType Statement noAttr)

/-- `e->m_other`, which C reads as an `int`. -/
def other (e : Expr) : Expr :=
  .field (.dereference e (.struct (cName "lean_object") noAttr)) (cName "m_other") signedIntType

/-- `LEAN_LINEAR_MARK_MASK`, which is `0x80u`. -/
def markMask : Expr := .constInt 128 uint32Type

/-- `bool lean_is_marked_linear_core(b_lean_obj_arg o) {
return (o->m_other & LEAN_LINEAR_MARK_MASK) != 0; }`. -/
def isMarkedCore : Clight.Function :=
  straight boolType [(cName "o", object)] []
    (.binary .notEqual (.binary .and (other (var "o" object)) markMask uint32Type)
      (.constInt 0 signedIntType) signedIntType)

/-- `void lean_mark_linear_core(u_lean_obj_arg o) { o->m_other |= LEAN_LINEAR_MARK_MASK; }`. -/
def markCore : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "o", object)]
  variables := []
  temporaries := []
  body := store [] (other (var "o" object))
    (.binary .or (other (var "o" object)) markMask uint32Type)

/-- `bool lean_array_is_marked_linear(b_lean_obj_arg o) { return lean_is_marked_linear_core(o); }`,
and the same for scalar arrays and strings. -/
def isMarked : Clight.Function :=
  straight boolType [(cName "o", object)]
    [⟨t1, cName "lean_is_marked_linear_core", isMarkedCore, [var "o" object]⟩]
    (.tempVariable t1 boolType)

/-- `void lean_array_mark_linear_core(u_lean_obj_arg o) { lean_mark_linear_core(o); }`, and the same
for scalar arrays and strings. -/
def mark : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "o", object)]
  variables := []
  temporaries := []
  body := Statement.makeSeq [.call none (.variable (cName "lean_mark_linear_core")
    (ClightSemantics.functionType markCore)) [var "o" object]]

namespace Shape

/-- The name of `isMarked` for the structure. -/
def isMarkedName : Shape → String
  | .array => "lean_array_is_marked_linear"
  | .sarray => "lean_sarray_is_marked_linear"
  | .string => "lean_string_is_marked_linear"

/-- The name of `mark` for the structure. -/
def markName : Shape → String
  | .array => "lean_array_mark_linear_core"
  | .sarray => "lean_sarray_mark_linear_core"
  | .string => "lean_string_mark_linear_core"

/-- The name of `markLinear`. -/
def markLinearName : Shape → String
  | .array => "lean_array_mark_linear"
  | .sarray => "lean_sarray_mark_linear"
  | .string => "lean_string_mark_linear"

/-- The name of `propagateMark`. -/
def propagateMarkName : Shape → String
  | .array => "lean_array_propagate_mark"
  | .sarray => "lean_sarray_propagate_mark"
  | .string => "lean_string_propagate_mark"

/-- `lean_array_mark_linear` (lean.h:1158-1162)
```c
static inline lean_obj_res lean_array_mark_linear(lean_obj_arg a) {
    lean_object * r = lean_ensure_exclusive_array(a);
    lean_array_mark_linear_core(r);
    return r;
}
```
and the same for scalar arrays and strings. -/
def markLinear (shape : Shape) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName shape.parameter, object)]
  variables := [(cName "r", object)]
  temporaries := [(t1, object)]
  body :=
    .sequence shape.owner <|
    .sequence (Statement.makeSeq [.call none (.variable (cName shape.markName)
      (ClightSemantics.functionType mark)) [var "r" object]]) <|
    returned [] (var "r" object)

/-- `lean_array_propagate_mark` (lean.h:1164-1167)
```c
static inline lean_obj_res lean_array_propagate_mark(b_lean_obj_arg src, lean_obj_arg dst) {
    if (!lean_array_is_marked_linear(src)) return dst;
    return lean_array_mark_linear(dst);
}
```
and the same for scalar arrays and strings. -/
def propagateMark (shape : Shape) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "src", object), (cName "dst", object)]
  variables := []
  temporaries := [(t2, object), (t1, boolType)]
  body :=
    .sequence (branch [⟨t1, cName shape.isMarkedName, isMarked, [var "src" object]⟩]
      (.unary .notBool (.tempVariable t1 boolType) signedIntType)
      (returned [] (var "dst" object)) .skip) <|
    returned [⟨t2, cName shape.markLinearName, shape.markLinear, [var "dst" object]⟩]
      (.tempVariable t2 object)

end Shape

/-! ## What the bodies do -/

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory after : Memory.State}
  {block : Block} {word : UInt32}

/-- The byte `m_other` in the word at byte 4 of a header. -/
def otherByte (word : UInt32) : UInt32 := Memory.extractBitfield .i32 .unsigned 16 8 word

/-- The word with the byte `m_other` replaced. -/
def withOther (word value : UInt32) : UInt32 := Memory.insertBitfield 16 8 word value

/-- `m_other` as C reads it. -/
theorem other_value {var : Reader} {temps : TempEnvironment (clightModel program runtime)}
    {e : Expr} (pointer : HasValue program runtime memory var temps e (.pointer block Offset.zero))
    (offset : otherField.At program.composites) (valid : memory.validBlock block)
    (load : memory.load .int32 block ((4 : Nat) : Int) = some (.int word)) :
    HasValue program runtime memory var temps (other e) (.int (otherByte word)) :=
  .member pointer offset valid
    (Memory.dereferenceLocation_bits (by decide) (by decide) (by decide +kernel) load)

/-- **`lean_array_is_marked_linear`** returns whether the byte `m_other` has the mark. -/
theorem isMarked_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (core : defined "lean_is_marked_linear_core" isMarkedCore ∈ program.input.definitions)
    (offset : otherField.At program.composites) (valid : memory.validBlock block)
    (load : memory.load .int32 block ((4 : Nat) : Int) = some (.int word)) :
    Reads program runtime memory isMarked [.pointer block Offset.zero]
      (Scalar.valueOfBool (!(otherByte word &&& 128 == 0))) := by
  have reads : Reads program runtime memory isMarkedCore [.pointer block Offset.zero]
      (Scalar.valueOfBool (!(otherByte word &&& 128 == 0))) :=
    .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
      .sequence <| .next <| .return (u := Scalar.valueOfBool (!(otherByte word &&& 128 == 0)))
        (.binary (a := .int (otherByte word &&& 128))
          (.binary (other_value (.first object_same) offset valid load) (.int 128 _) fun _ => rfl)
          (.int 0 _) fun _ => rfl)
        fun _ => by cases otherByte word &&& 128 == 0 <;> rfl
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <| .call ⟨nodup, core, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) reads <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => by
      cases otherByte word &&& 128 == 0 <;> rfl

/-- **`lean_array_mark_linear_core`** sets the mark in the byte `m_other`. -/
theorem mark_updates (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (core : defined "lean_mark_linear_core" markCore ∈ program.input.definitions)
    (offset : otherField.At program.composites) (valid : memory.validBlock block)
    (load : memory.load .int32 block ((4 : Nat) : Int) = some (.int word))
    (writes : memory.store .int32 block ((4 : Nat) : Int)
      (.int (withOther word (otherByte word ||| 128))) = some after) :
    Updates program runtime memory mark [.pointer block Offset.zero] after .undefined := by
  have updates : Updates program runtime memory markCore [.pointer block Offset.zero] after
      .undefined :=
    .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
      .sequence <| .next <| .store (.field (.first object_same) offset) valid rfl
        (.binary (v := .int (otherByte word ||| 128))
          (other_value (.first object_same) offset valid load) (.int 128 _) fun _ => rfl)
        (fun _ => rfl)
        (Memory.assignLocation_bits (by decide) (by decide) (by decide +kernel) load writes) <|
      .fallOff rfl
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .next <| .callNone ⟨nodup, core, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) updates <| .fallOff rfl

/-- **`lean_array_mark_linear`** sets the mark of an object with one owner and returns it. -/
theorem Shape.markLinear_updates {shape : Shape} (owned : Owned shape program memory block)
    (marks : defined shape.markName mark ∈ program.input.definitions)
    (core : defined "lean_mark_linear_core" markCore ∈ program.input.definitions)
    (offset : otherField.At program.composites)
    (load : memory.load .int32 block ((4 : Nat) : Int) = some (.int word))
    (writes : memory.store .int32 block ((4 : Nat) : Int)
      (.int (withOther word (otherByte word ||| 128))) = some after) :
    Updates program runtime memory shape.markLinear [.pointer block Offset.zero] after
      (.pointer block Offset.zero) :=
  .of_body (by cases shape <;> decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| Shape.owner_updates owned (.tail _ (.head _))
      (by cases shape <;> decide +kernel) (.first object_same) fun _ => .next <|
    .sequence <| .sequence <| .next <|
    .callNone ⟨owned.nodup, marks, by cases shape <;> decide +kernel⟩
      (.cons (.assigned object_same) (fun _ => rfl) .nil)
      (mark_updates owned.nodup core offset owned.valid load writes) <| .next <|
    .sequence <| .next <| .return (.assigned object_same) fun _ => rfl

/-- **`lean_array_propagate_mark`** returns its second argument, after `lean_array_mark_linear` when
the first one has the mark. -/
theorem Shape.propagateMark_updates {shape : Shape}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (tests : defined shape.isMarkedName isMarked ∈ program.input.definitions)
    (marks : defined shape.markLinearName shape.markLinear ∈ program.input.definitions)
    {source target : Block} {marked : Bool}
    (reads : Reads program runtime memory isMarked [.pointer source Offset.zero]
      (Scalar.valueOfBool marked))
    (same : marked = false → after = memory)
    (updates : marked = true → Updates program runtime memory shape.markLinear
      [.pointer target Offset.zero] after (.pointer target Offset.zero)) :
    Updates program runtime memory shape.propagateMark
      [.pointer source Offset.zero, .pointer target Offset.zero] after
      (.pointer target Offset.zero) := by
  have second {temps : TempEnvironment (clightModel program runtime)} {memory : Memory.State} :
      HasValue program runtime memory (declaredParameterValue? shape.propagateMark.parameters
        [.pointer source Offset.zero, .pointer target Offset.zero]) temps (var "dst" object)
        (.pointer target Offset.zero) :=
    .second (by decide +kernel) object_same
  refine .of_body (show [cName "src", cName "dst"].Nodup by decide +kernel) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ => .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, tests, by cases shape <;> decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) reads <| .next <|
    .ifThenElse (!marked)
      (.unary (v := Scalar.valueOfBool (!marked)) (.temporary (ite_eq_left rfl))
        fun _ => by cases marked <;> rfl) (fun _ => by cases marked <;> rfl) ?_
  cases marked with
  | false =>
    obtain rfl := same rfl
    exact .sequence <| .next <| .return second fun _ => rfl
  | true =>
    exact .next <| .sequence <| .sequence <| .next <|
      .call ⟨nodup, marks, by cases shape <;> decide +kernel⟩ (.cons second (fun _ => rfl) .nil)
        (updates rfl) <| .next <| .return (.temporary (ite_eq_left rfl)) fun _ => rfl

end ObjectBody

/-! ## The mark of a source object -/

/-- The object with the mark of a linear object. -/
def _root_.CertiLean.Runtime.HeapObject.withMark (o : CertiLean.Runtime.HeapObject) :
    CertiLean.Runtime.HeapObject :=
  { o with header := { o.header with other := o.header.other ||| linearMarkMask } }

/-- The types whose objects can have the mark. -/
inductive Linear
  | array
  | scalars (kind : ScalarKind)
  | string

namespace Linear

/-- The C structure of the objects. -/
def shape : Linear → Shape
  | .array => .array
  | .scalars _ => .sarray
  | .string => .string

/-- The payload is one of the type. The bytes of a string object and its number of characters are
those of a string of Lean. -/
def Holds : Linear → CertiLean.Runtime.Payload → Prop
  | .array, .array .. => True
  | .string, .string _ _ length bytes => ∃ text : _root_.String, length = text.length ∧
      bytes = CertiLean.Runtime.stringRuntimeBytes text
  | .scalars kind, .scalarArray width .. => width = kind.width
  | _, _ => False

/-- The number of type arguments of a function that takes one value of the type. -/
def types : Linear → Nat
  | .array => 1
  | _ => 0

/-- Setting the mark keeps a byte `m_other` one with or without the mark. -/
theorem linearMarked_or {base other : Nat} (small : base < linearMarkMask)
    (linear : LinearMarkedOther base other) :
    LinearMarkedOther base (other ||| linearMarkMask) := by
  have set : ∀ base < linearMarkMask, base ||| linearMarkMask = base + linearMarkMask ∧
      (base + linearMarkMask) ||| linearMarkMask = base + linearMarkMask := by decide +kernel
  rcases linear with rfl | rfl
  · exact .inr (set _ small).1
  · exact .inr (set _ small).2

/-- A byte `m_other` with or without the mark is below 256. -/
theorem linearMarked_lt {base other : Nat} (small : base < linearMarkMask)
    (linear : LinearMarkedOther base other) : other < 256 := by
  unfold linearMarkMask at small
  rcases linear with rfl | rfl
  · omega
  · show base + 128 < 256
    omega

/-- The byte `m_other` of a valid object of the type is below 256, and the object with the mark is
valid. -/
theorem valid_withMark {kind : Linear} {limits : CertiLean.RuntimeLimits}
    {o : CertiLean.Runtime.HeapObject} (valid : o.Valid limits) (holds : kind.Holds o.payload) :
    o.header.other < 256 ∧ o.withMark.Valid limits := by
  obtain ⟨⟨references, tag, other⟩, payload⟩ := o
  cases kind <;> cases payload <;> first | exact holds.elim | skip
  · obtain ⟨live, tagged, linear, rest⟩ := valid
    exact ⟨linearMarked_lt (by decide) linear, live, tagged, linearMarked_or (by decide) linear,
      rest⟩
  · obtain ⟨live, tagged, linear, small, rest⟩ := valid
    exact ⟨linearMarked_lt small linear, live, tagged, linearMarked_or small linear, small, rest⟩
  · obtain ⟨live, tagged, linear, rest⟩ := valid
    exact ⟨linearMarked_lt (by decide) linear, live, tagged, linearMarked_or (by decide) linear,
      rest⟩

end Linear

/-! ## The source steps -/

/-- The object at `a`, of the type `kind` and with one owner, gets the mark. -/
def Marks (kind : Linear) (state : CertiLean.Runtime.State) (a : CertiLean.Runtime.Address)
    (finalState : CertiLean.Runtime.State) : Prop :=
  ∃ o, state.heap a = some o ∧ kind.Holds o.payload ∧
    o.header.references = .singleThreaded 1 ∧ finalState = state.replaceObject a o.withMark

/-- The calls of `markLinear`: an object with one owner. `types` are the type arguments. -/
def MarkLinear (kind : Linear) : Step := fun arguments state finalState result =>
  ∃ types a, types.length = kind.types ∧ arguments = types ++ [.heap a] ∧
    Marks kind state a finalState ∧ result = .heap a

/-- The calls of `propagateMark`: the object `b` gets the mark when `a` has it, and has one owner
then. `types` are the type arguments. -/
def PropagateMark (kind : Linear) : Step := fun arguments state finalState result =>
  ∃ types a b o o', types.length = 2 * kind.types ∧ arguments = types ++ [.heap a, .heap b] ∧
    state.heap a = some o ∧ kind.Holds o.payload ∧ state.heap b = some o' ∧ kind.Holds o'.payload ∧
    (if o.header.other &&& linearMarkMask = 0 then finalState = state
      else Marks kind state b finalState) ∧ result = .heap b

/-! ### They are calls of the Lean functions -/

namespace Linear

/-- The Lean type of the objects. -/
abbrev LeanType : Linear → Type
  | .array => Array CertiLean.Runtime.Value
  | .scalars .byte => ByteArray
  | .scalars .float => FloatArray
  | .string => _root_.String

instance : (kind : Linear) → Represents kind.LeanType
  | .array => inferInstanceAs (Represents (Array _))
  | .scalars .byte => inferInstanceAs (Represents ByteArray)
  | .scalars .float => inferInstanceAs (Represents FloatArray)
  | .string => inferInstanceAs (Represents _root_.String)

/-- An object with a payload of the type stands for a value of the Lean type, as an argument and as
a result. -/
theorem exists_value (kind : Linear) {state : CertiLean.Runtime.State}
    {a : CertiLean.Runtime.Address} {o : CertiLean.Runtime.HeapObject}
    (wellFormed : CertiLean.Runtime.State.WellFormed CertiLean.RuntimeLimits.lean64 state)
    (found : state.heap a = some o) (holds : kind.Holds o.payload) :
    ∃ x : kind.LeanType,
      Represents.Is state x (.heap a) ∧ Represents.Returns state x (.heap a) := by
  cases payload : o.payload <;> rw [payload] at holds <;> rcases kind with _ | ⟨_ | _⟩ | _ <;>
    first
    | exact False.elim holds
    | (have stands := (exists_array wellFormed found payload).2
       exact ⟨_, stands, stands⟩)
    | (obtain rfl := holds
       have stands := (exists_scalars .byte wellFormed found payload).2
       exact ⟨⟨_⟩, stands, stands⟩)
    | (obtain rfl := holds
       have stands := (exists_scalars .float wellFormed found payload).2
       exact ⟨⟨_⟩, stands, stands⟩)
    | (obtain ⟨text, rfl, rfl⟩ := holds
       have valid := wellFormed.validObjects a o found
       rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
       obtain rfl := valid.2.2.2.2.2
       exact ⟨text, ⟨a, o, rfl, found, _, _, _, payload⟩, a, o, rfl, found, _, payload⟩)

/-- The object with the mark stands for the same value. -/
theorem returns_withMark (kind : Linear) {state : CertiLean.Runtime.State}
    {a : CertiLean.Runtime.Address} {o : CertiLean.Runtime.HeapObject} {x : kind.LeanType}
    (returns : Represents.Returns state x (.heap a)) (found : state.heap a = some o) :
    Represents.Returns (state.replaceObject a o.withMark) x (.heap a) := by
  rcases kind with _ | ⟨_ | _⟩ | _ <;> exact PointsTo.replace returns found rfl

/-- The calls of the externs `markLinear`. -/
def markLinearCalls : Linear → Step
  | .array => .calls @_root_.Array.markLinear.{0}
  | .scalars .byte => .calls ByteArray.markLinear
  | .scalars .float => .calls FloatArray.markLinear
  | .string => .calls _root_.String.markLinear

/-- The calls of the externs `propagateMark`. -/
def propagateMarkCalls : Linear → Step
  | .array => .calls @_root_.Array.propagateMark.{0, 0}
  | .scalars .byte => .calls ByteArray.propagateMark
  | .scalars .float => .calls FloatArray.propagateMark
  | .string => .calls _root_.String.propagateMark

end Linear

/-- The calls of `MarkLinear` are calls of the four functions `markLinear`. -/
theorem MarkLinear.within (kind : Linear) : (MarkLinear kind).Within kind.markLinearCalls := by
  rintro _ _ _ _ wellFormed ⟨types, a, length, rfl, ⟨o, found, holds, -, rfl⟩, rfl⟩
  obtain ⟨x, is, returns⟩ := kind.exists_value wellFormed found holds
  have marked := kind.returns_withMark returns found
  rcases kind with _ | ⟨_ | _⟩ | _
  · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp length
    exact ⟨t, _, rfl, x, _, _, rfl, is, rfl, marked⟩
  all_goals
    obtain rfl := List.length_eq_zero_iff.mp length
    exact ⟨x, _, _, rfl, is, rfl, marked⟩

/-- The calls of `PropagateMark` are calls of the four functions `propagateMark`. -/
theorem PropagateMark.within (kind : Linear) :
    (PropagateMark kind).Within kind.propagateMarkCalls := by
  rintro _ state finalState _ wellFormed ⟨types, a, b, o, o', length, rfl, found, holds, found',
    holds', step, rfl⟩
  obtain ⟨x, is, -⟩ := kind.exists_value wellFormed found holds
  obtain ⟨y, is', returns⟩ := kind.exists_value wellFormed found' holds'
  have marked : Represents.Returns finalState y (.heap b) := by
    split at step
    · exact step ▸ returns
    · obtain ⟨_, found, -, -, rfl⟩ := step
      exact kind.returns_withMark returns found
  rcases kind with _ | ⟨_ | _⟩ | _
  · match types, length with
    | [t, u], _ => exact ⟨t, _, rfl, u, _, rfl, x, _, _, rfl, is, y, _, _, rfl, is', rfl, marked⟩
  all_goals
    obtain rfl := List.length_eq_zero_iff.mp length
    exact ⟨x, _, _, rfl, is, y, _, _, rfl, is', rfl, marked⟩

/-! ## The tie -/

/-- What the block of an array, a scalar array or a string has in its header: the byte `m_other` of
the source object, and for an object with one owner the count 1 and a word of `m_other` that can be
written. -/
def Header (object : CertiLean.Runtime.HeapObject) (memory : Memory.State) (block : Block) : Prop :=
  (∃ kind : Linear, kind.Holds object.payload) →
    (∃ word, memory.load .int32 block 4 = some (.int word) ∧
      ObjectBody.otherByte word = UInt32.ofNat object.header.other) ∧
    (object.header.references = .singleThreaded 1 →
      memory.load .int32 block 0 = some (.int 1) ∧
        memory.validAccess .int32 block 4 .writable = true)

/-- It depends on the block alone. -/
theorem Header.stable : ObjectsTie.Stable Header := by
  intro object memory later block held same linear
  obtain ⟨⟨word, load, byte⟩, owned⟩ := held linear
  exact ⟨⟨word, by rw [← same.load]; exact load, byte⟩, fun one =>
    ⟨by rw [← same.load]; exact (owned one).1, by rw [← same.validAccess]; exact (owned one).2⟩⟩

/-- Every array, scalar array and string of the state has its header in the memory. -/
def Headers : Tie := fun _ _ => ObjectsTie Header

/-- Memory that a call uses for itself does not change it. -/
theorem headers_keep : KeepsPreserveTarget (ObjectsTie Header) :=
  fun relation extension preserved tie =>
    ObjectsTie.preserveTarget Header.stable relation tie preserved extension

open Sample in
/-- The tie of the headers holds. -/
theorem Sample.headers :
    Headers Sample.ghost Sample.allocation Sample.allocation Sample.state Sample.memory := by
  have linear {a : Nat} {o : CertiLean.Runtime.HeapObject} (word : UInt32)
      (load : memory.load .int32 (block a) 4 = some (.int word))
      (byte : ObjectBody.otherByte word = UInt32.ofNat o.header.other)
      (count : memory.load .int32 (block a) 0 = some (.int 1))
      (writable : memory.validAccess .int32 (block a) 4 .writable = true) :
      Header o memory (allocation.embedding a) :=
    fun _ => ⟨⟨word, load, byte⟩, fun _ => ⟨count, writable⟩⟩
  refine all (P := fun a o => Header o memory (allocation.embedding a))
    (linear (a := 0) (246 * 0x1000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (linear (a := 1) (248 * 0x1000000 + 0x10000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (linear (a := 2) (248 * 0x1000000 + 8 * 0x10000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (linear (a := 3) (249 * 0x1000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) ?_
  rintro ⟨kind, holds⟩
  rcases kind with _ | ⟨_ | _⟩ | _ <;> exact holds.elim

/-! ## The rows -/

namespace Linear

/-- The functions that `markLinear` calls. -/
def marking (shape : Shape) : List (Clight.Ident × Clight.GlobDef) :=
  defined shape.exclusiveName shape.ensureExclusive :: defined shape.markName ObjectBody.mark ::
    defined "lean_mark_linear_core" ObjectBody.markCore :: Inline.isExclusive

/-- `lean_array_mark_linear`, `lean_sarray_mark_linear` and `lean_string_mark_linear`. -/
def markLinear (kind : Linear) : Code where
  symbol := kind.shape.markLinearName
  function := kind.shape.markLinear
  callees := marking kind.shape
  fields := [otherField, countField]
  dropped := List.replicate kind.types true

/-- `lean_array_propagate_mark`, `lean_sarray_propagate_mark` and `lean_string_propagate_mark`. -/
def propagateMark (kind : Linear) : Code where
  symbol := kind.shape.propagateMarkName
  function := kind.shape.propagateMark
  callees := defined kind.shape.markLinearName kind.shape.markLinear ::
    defined kind.shape.isMarkedName ObjectBody.isMarked ::
    defined "lean_is_marked_linear_core" ObjectBody.isMarkedCore :: marking kind.shape
  fields := [otherField, countField]
  dropped := List.replicate (2 * kind.types) true

/-- A call that drops its type arguments passes the others. -/
theorem present_after_types {values : List CertiLean.Runtime.Value} :
    ∀ {n : Nat} {types : List CertiLean.Runtime.Value}, types.length = n →
      presentBy (List.replicate n true) (types ++ values) = values
  | 0, [], _ => rfl
  | n + 1, _ :: types, length =>
    present_after_types (n := n) (types := types) (Nat.succ.inj length)

section Tied

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state finalState : CertiLean.Runtime.State}
  {memory : Memory.State} {a : CertiLean.Runtime.Address}

/-- **The mark of an object with one owner.** At the memory of a tied state, the body of
`markLinear` leaves a memory of the state in which the object has the mark. -/
theorem markLinear_updates {kind : Linear} {code : Code} {program : CheckedProgram}
    (within : code.In program) (callees : marking kind.shape ⊆ code.callees)
    (other : otherField ∈ code.fields) (count : countField ∈ code.fields)
    {runtime : Runtime.Interface}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tie : ObjectsTie Header allocation state memory) (step : Marks kind state a finalState) :
    ∃ after, Updates program runtime memory kind.shape.markLinear
        [.pointer (allocation.embedding a) Offset.zero] after
        (.pointer (allocation.embedding a) Offset.zero) ∧
      (∀ block, reserved block → memory.AgreesAt after block) ∧
        AllocationStateRelation ids reserved allocation finalState after ∧
          ObjectsTie Header allocation finalState after := by
  obtain ⟨o, found, holds, one, rfl⟩ := step
  obtain ⟨⟨word, load, byte⟩, owned⟩ := tie a o found ⟨kind, holds⟩
  obtain ⟨counted, access⟩ := owned one
  obtain ⟨small, valid⟩ :=
    valid_withMark (relation.sourceWellFormed.validObjects a o found) holds
  obtain ⟨after, writes⟩ := memory.store_exists_of_validAccess _ _ _
    (.int (ObjectBody.withOther word (ObjectBody.otherByte word ||| 128))) access
  have others : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt after block :=
    fun _ different => Memory.State.store_agreesAt_of_ne different writes
  have marked : ObjectBody.otherByte
      (ObjectBody.withOther word (ObjectBody.otherByte word ||| 128)) =
        UInt32.ofNat (o.header.other ||| linearMarkMask) := by
    unfold ObjectBody.otherByte ObjectBody.withOther
    rw [Memory.extractBitfield_insertBitfield (by decide)]
    have byte : Memory.extractBitfield .i32 .unsigned 16 8 word = UInt32.ofNat o.header.other :=
      byte
    rw [byte]
    exact (by decide +kernel : ∀ other < 256, UInt32.ofBitVec
      (FixedWidth.zeroExtend (8 : Int).toNat (UInt32.ofNat other ||| 128).toBitVec) =
        UInt32.ofNat (other ||| linearMarkMask)) _ small
  refine ⟨after, ObjectBody.Shape.markLinear_updates
    { nodup := within.nodup
      exclusive := fun _ member =>
        within.callee (callees (.tail _ (.tail _ (.tail _ member))))
      ensures := within.callee (callees (.head _))
      offset := within.offsets _ count
      valid := relation.heapBlockValid found
      one := counted }
    (within.callee (callees (.tail _ (.head _))))
    (within.callee (callees (.tail _ (.tail _ (.head _))))) (within.offsets _ other) load writes,
    fun block inside => others block fun same =>
      relation.heapBlock_not_reserved found (by rw [← same]; exact inside),
    relation.replaceObject_store (state.replaceObject_wellFormed a o _ relation.sourceWellFormed
      found valid) found writes (fun _ _ _ same => ?_),
    ObjectsTie.replace Header.stable tie relation found others fun _ => ⟨⟨_, ?_, marked⟩, fun _ =>
      ⟨?_, by rw [Memory.State.validAccess_store writes]; exact access⟩⟩⟩
  · have payload : o.payload = _ := same
    rw [payload] at holds
    cases kind <;> exact holds.elim
  · rw [Memory.State.load_store_same writes]
    exact congrArg some
      (Memory.decode_encode_of_canonical (type := ScalarClight.signedIntType) rfl rfl)
  · rw [Memory.State.load_store_other_same_block writes (.inr (by decide))]
    exact counted

end Tied

/-- The four types. -/
def all : List Linear := [.array, .scalars .byte, .scalars .float, .string]

/-- The `markLinear` of the type. -/
def markLinearOf : Linear → Lean.Name
  | .array => ``_root_.Array.markLinear
  | .scalars .byte => ``ByteArray.markLinear
  | .scalars .float => ``FloatArray.markLinear
  | .string => ``_root_.String.markLinear

/-- The `propagateMark` of the type. -/
def propagateMarkOf : Linear → Lean.Name
  | .array => ``_root_.Array.propagateMark
  | .scalars .byte => ``ByteArray.propagateMark
  | .scalars .float => ``FloatArray.propagateMark
  | .string => ``_root_.String.propagateMark

/-- **`lean_array_mark_linear`, `lean_sarray_mark_linear` and `lean_string_mark_linear` implement
`markLinear`** on an object with one owner. -/
@[inline_family all markLinearOf]
theorem markLinear_refines (kind : Linear) :
    Refines (.of kind.markLinearCalls (MarkLinear kind) (MarkLinear.within kind)) Headers
      (markLinear kind) :=
  refines_of_updates headers_keep
    (by
      rintro program runtime ids ghost within - - _ state finalState _ ⟨types, a, length, rfl,
        step, rfl⟩ reserved allocation memory values relation tie related -
      rw [show (markLinear kind).dropped = List.replicate kind.types true from rfl,
        present_after_types length] at related
      have pointer := related
      obtain ⟨_, rfl, none⟩ := heap_argument related
      cases none
      obtain ⟨after, updates, rest⟩ := markLinear_updates (runtime := runtime) within
        (fun _ => id) (.head _) (.tail _ (.head _)) relation tie step
      cases pointer with
      | cons first _ => exact ⟨after, _, updates, rest.1, rest.2.1, rest.2.2, first⟩)
    (by simp [markLinear])
    (Sample.covers (by rcases kind with _ | ⟨_ | _⟩ | _ <;> decide +kernel)
      (by rcases kind with _ | ⟨_ | _⟩ | _ <;> decide +kernel) Sample.headers (by
        rcases kind with _ | ⟨_ | _⟩ | _
        · exact ⟨[.tagged 0, .heap 0], _, _,
            ⟨[.tagged 0], _, rfl, rfl, ⟨_, rfl, trivial, rfl, rfl⟩, rfl⟩, by passes⟩
        · exact ⟨[.heap 1], _, _, ⟨[], _, rfl, rfl, ⟨_, rfl, rfl, rfl, rfl⟩, rfl⟩, by passes⟩
        · exact ⟨[.heap 2], _, _, ⟨[], _, rfl, rfl, ⟨_, rfl, rfl, rfl, rfl⟩, rfl⟩, by passes⟩
        · exact ⟨[.heap 3], _, _,
            ⟨[], _, rfl, rfl, ⟨_, rfl, ⟨"a", by decide +kernel, rfl⟩, rfl, rfl⟩, rfl⟩,
            by passes⟩))

/-- **`lean_array_propagate_mark`, `lean_sarray_propagate_mark` and `lean_string_propagate_mark`
implement `propagateMark`**, on a second object with one owner when the first has the mark. -/
@[inline_family all propagateMarkOf]
theorem propagateMark_refines (kind : Linear) :
    Refines (.of kind.propagateMarkCalls (PropagateMark kind) (PropagateMark.within kind)) Headers
      (propagateMark kind) :=
  refines_of_updates headers_keep
    (by
      rintro program runtime ids ghost within - - _ state finalState _ ⟨types, a, b, o, _, length,
        rfl, found, holds, -, -, step, rfl⟩ reserved allocation memory values relation tie related -
      rw [show (propagateMark kind).dropped = List.replicate (2 * kind.types) true from rfl,
        present_after_types length] at related
      obtain ⟨_, rfl, second⟩ := heap_argument related
      have pointer := second
      obtain ⟨_, rfl, none⟩ := heap_argument second
      cases none
      obtain ⟨⟨word, load, byte⟩, -⟩ := tie a o found ⟨kind, holds⟩
      obtain ⟨small, -⟩ :=
        valid_withMark (relation.sourceWellFormed.validObjects a o found) holds
      have reads := ObjectBody.isMarked_reads (runtime := runtime) within.nodup
        (within.callee (.tail _ (.tail _ (.head _)))) (within.offsets otherField (.head _))
        (relation.heapBlockValid found) load
      rw [byte, (by decide +kernel : ∀ other < 256, (UInt32.ofNat other &&& 128 == 0) =
        decide (other &&& linearMarkMask = 0)) _ small] at reads
      have value : allocation.ValueRelation (.heap b)
          (.pointer (allocation.embedding b) Offset.zero) := by
        cases pointer with
        | cons first _ => exact first
      by_cases unmarked : o.header.other &&& linearMarkMask = 0
      · rw [ite_eq_left unmarked] at step
        subst step
        exact ⟨memory, _, ObjectBody.Shape.propagateMark_updates within.nodup
          (within.callee (.tail _ (.head _))) (within.callee (.head _)) reads (fun _ => rfl)
          (fun marked => by simp [unmarked] at marked), fun _ _ => .refl _ _, relation, tie, value⟩
      · rw [ite_eq_right unmarked] at step
        obtain ⟨after, updates, kept, finalRelation, finalTie⟩ := markLinear_updates
          (runtime := runtime) within (fun _ member => .tail _ (.tail _ (.tail _ member))) (.head _)
          (.tail _ (.head _)) relation tie step
        exact ⟨after, _, ObjectBody.Shape.propagateMark_updates within.nodup
          (within.callee (.tail _ (.head _))) (within.callee (.head _)) reads
          (fun marked => by simp [unmarked] at marked) (fun _ => updates), kept, finalRelation,
          finalTie, value⟩)
    (by simp [propagateMark])
    (Sample.covers (by rcases kind with _ | ⟨_ | _⟩ | _ <;> decide +kernel)
      (by rcases kind with _ | ⟨_ | _⟩ | _ <;> decide +kernel) Sample.headers (by
        rcases kind with _ | ⟨_ | _⟩ | _
        · exact ⟨[.tagged 0, .tagged 0, .heap 0, .heap 0], Sample.state, _,
            ⟨[.tagged 0, .tagged 0], _, _, _, _, rfl, rfl, rfl, trivial, rfl, trivial, rfl, rfl⟩,
            by passes⟩
        · exact ⟨[.heap 1, .heap 1], Sample.state, _,
            ⟨[], _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by passes⟩
        · exact ⟨[.heap 2, .heap 2], Sample.state, _,
            ⟨[], _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by passes⟩
        · exact ⟨[.heap 3, .heap 3], Sample.state, _,
            ⟨[], _, _, _, _, rfl, rfl, rfl, ⟨"a", by decide +kernel, rfl⟩, rfl,
              ⟨"a", by decide +kernel, rfl⟩, rfl, rfl⟩, by passes⟩))

end Linear

end CertiLean.Tactic.Header.Inline
