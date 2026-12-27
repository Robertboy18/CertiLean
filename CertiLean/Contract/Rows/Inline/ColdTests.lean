/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.ScalarArrays
public meta import CertiLean.Contract.Rows.Inline.ScalarGet

public import CertiLean.Contract.ColdTests
public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Contract.Exact.String
public import CertiLean.Contract.Rows.Inline.Marks
public import CertiLean.Contract.Rows.Inline.OfNat
public import CertiLean.Contract.ShapedHeaders

/-!
# The claims of the tests that call the runtime library

`lean_sarray_dec_eq`, `lean_string_dec_lt` and `lean_int_dec_nonneg` are `static inline`, and each
calls a test of the runtime library, for which `lean.h` has no body. The claims are over the
contracts of these tests (`Contract.ColdTests`).

* `ByteArray.beq` and `ByteArray.decEq`: the body compares the pointers, then the sizes, and calls
  `lean_sarray_eq_cold` on two different objects of the same size. `ObjectBody.eq_reads` runs this
  body, which is the one of `lean_string_eq` at other names, from what the size function and the
  test of the runtime return. The contract asks for elements of one byte, which the header has
  (`Bytes`).
* `String.decidableLT`: the body returns the result of `lean_string_lt`.
* `Int.decNonneg`: the body compares a small integer with 0 and calls `lean_int_big_nonneg` on the
  others.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Clight (Expr CType Statement)
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (signedIntType uint8Type boolType)
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (IntSmall ScalarKind)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ByteArrayCall (PayloadTie)
open ObjectBody (Shape Called defined object size var t1 t2 t3 t4 object_same)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-! ## The bodies -/

namespace ObjectBody

/-- The names of `lean_sarray_eq` and `lean_sarray_dec_eq`, whose bodies are those of
`lean_string_eq` and `lean_string_dec_eq`. -/
def bytesEqNames : StringEqClight.Identifiers where
  toString := cName Shape.sarray.castName
  size := cName "lean_sarray_size"
  box := Inline.box.1
  stringObject := cName Shape.sarray.struct
  sizeMember := cName "m_size"
  object := cName "o"
  string := cName "a"
  firstTemporary := t1
  secondTemporary := t2
  eq := cName "lean_sarray_eq"
  cold := cName "lean_sarray_eq_cold"
  first := cName "a1"
  second := cName "a2"
  orTemporary := t1
  firstSize := t2
  secondSize := t3
  coldTemporary := t4
  decTemporary := t1

/-- `return name(arguments);` of a test of the runtime library on objects. -/
def returnedTest (temporary : Clight.Ident) (name : String) (types : List CType)
    (arguments : List Expr) : Statement :=
  .sequence (Statement.makeSeq [.call (some temporary) (.variable (cName name)
      (.function types boolType Clight.defaultCallingConvention)) arguments])
    (.return (some (.tempVariable temporary boolType)))

/-- `uint8_t lean_string_dec_lt(b_lean_obj_arg s1, b_lean_obj_arg s2) {
return lean_string_lt(s1, s2); }` (lean.h:1568). -/
def stringDecLt : Clight.Function where
  returnType := uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "s1", object), (cName "s2", object)]
  variables := []
  temporaries := [(t1, boolType)]
  body := returnedTest t1 "lean_string_lt" [object, object] [var "s1" object, var "s2" object]

/-- The body of `lean_scalar_to_int`. -/
abbrev scalarToInt : Clight.Function :=
  NatCompareClight.clight1ScalarToIntFunction object Inline.unbox.1 (cName "a")
    (cName UIntHeaderClight.temporaryName)

/-- The body of `lean_int_dec_nonneg` (lean.h:2228-2233)
```c
static inline uint8_t lean_int_dec_nonneg(b_lean_obj_arg a) {
    if (LEAN_LIKELY(lean_is_scalar(a)))
        return lean_scalar_to_int(a) >= 0;
    else
        return lean_int_big_nonneg(a);
}
``` -/
def intNonneg : Clight.Function where
  returnType := uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object)]
  variables := []
  temporaries := [(t3, boolType), (t2, signedIntType), (t1, uint8Type)]
  body :=
    .sequence (Statement.makeSeq [testScalar t1 (var "a" object)]) <|
    .ifThenElse (.tempVariable t1 uint8Type)
      (returned [⟨t2, cName NatCompareClight.scalarToIntName, scalarToInt, [var "a" object]⟩]
        (.binary .greaterEqual (.tempVariable t2 signedIntType) (.constInt 0 signedIntType)
          signedIntType))
      (returnedTest t3 "lean_int_big_nonneg" [object] [var "a" object])

/-! ## What the bodies return -/

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}
  {var : Reader} {temps : TempEnvironment (clightModel program runtime)}

/-- The comparison `e1 == e2` of the pointers to two live blocks. -/
theorem same_pointers {left right : Expr} {type : CType} {block block' : Block}
    (first : HasValue program runtime memory var temps left (.pointer block Offset.zero))
    (second : HasValue program runtime memory var temps right (.pointer block' Offset.zero))
    (typed : left.typeOf = object) (typed' : right.typeOf = object)
    (live : Live memory block) (live' : Live memory block') :
    HasValue program runtime memory var temps (.binary .equal left right type)
      (Scalar.valueOfBool (decide (block = block'))) :=
  fun later kept => by
    simp only [value?, first later kept, second later kept, typed, typed']
    exact StringEq.binary_sameObject (StringEq.validPointer_preserved kept live.1 live.2)
      (StringEq.validPointer_preserved kept live'.1 live'.2)

/-- The equality of two words is the one of Lean, for a type whose words have different bits. -/
theorem equal_decide {W : Type} {width : Nat} [FixedWord W width] [DecidableEq W]
    (injective : ∀ {x y : W}, FixedWord.toBits x = FixedWord.toBits y → x = y) (word word' : W) :
    FixedWord.equal word word' = decide (word = word') := by
  unfold FixedWord.equal FixedWidth.equal
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨injective, congrArg _⟩

/-- The comparison `e1 == e2` of two words of type `size_t`. -/
theorem equal_words (word word' : UInt64) (m : Memory.State) :
    (clightModel program runtime).binary .equal (.long word) size (.long word') size m =
      some (Scalar.valueOfBool (decide (word = word'))) :=
  congrArg (fun b => some (Scalar.valueOfBool b)) (equal_decide UInt64.toBitVec_inj.mp word word')

/-- **`lean_string_eq` and `lean_sarray_eq`** on two objects return `same`, when the objects are one
object only if `same` holds, `same` does not hold if the sizes differ, and the test of the runtime
library returns `same` if they do not. -/
theorem eq_reads {ids : StringEqClight.Identifiers} (distinct : ids.first ≠ ids.second)
    (sizes : ids.firstSize ≠ ids.secondSize) {shape : Shape}
    (sized : CallTarget program (StringEqClight.eqFunction objectPointer ids) ids.size
      (shape.word "m_size")) {external : Clight.ExternalFunction}
    (cold : ExternalTarget program (StringEqClight.eqFunction objectPointer ids) ids.cold external
      [object, object] boolType Clight.defaultCallingConvention)
    {block block' : Block} (live : Live memory block) (live' : Live memory block')
    {word word' : UInt64} {same : Bool}
    (first : Reads program runtime memory (shape.word "m_size") [.pointer block Offset.zero]
      (.long word))
    (second : Reads program runtime memory (shape.word "m_size") [.pointer block' Offset.zero]
      (.long word'))
    (one : block = block' → same = true) (differ : word ≠ word' → same = false)
    (returns : word = word' → ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ∃ trace, runtime.externalCall external
        [.pointer block Offset.zero, .pointer block' Offset.zero] later trace
        (Scalar.valueOfBool same) later) :
    Reads program runtime memory (StringEqClight.eqFunction objectPointer ids)
      [.pointer block Offset.zero, .pointer block' Offset.zero] (Scalar.valueOfBool same) := by
  refine .of_body (by simp [StringEqClight.eqFunction, distinct]) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun temps =>
    .sequence <| .sequence <| .next <|
    .ifThenElse (decide (block = block'))
      (same_pointers (.first object_same) (.second distinct object_same) rfl rfl live live')
      (fun _ => by cases decide (block = block') <;> rfl) ?_
  by_cases equal : block = block'
  · rw [decide_eq_true equal, one equal]
    exact .setTemp (.int 1 _) <| .next <| .return (.temporary (ite_eq_left rfl)) fun _ => rfl
  · rw [decide_eq_false equal]
    refine .sequence <| .sequence <| .sequence <| .next <|
      .call (callee := shape.word "m_size") sized
        (.cons (.first object_same) (fun _ => rfl) .nil) first <| .next <|
      .call (callee := shape.word "m_size") sized
        (.cons (.second distinct object_same) (fun _ => rfl) .nil) second <| .next <|
      .ifThenElse (decide (word = word'))
        (.binary (a := .long word) (b := .long word')
          (.temporary ((ite_eq_right sizes).trans (ite_eq_left rfl)))
          (.temporary (ite_eq_left rfl)) (equal_words word word'))
        (fun _ => by cases decide (word = word') <;> rfl) ?_
    by_cases equal : word = word'
    · rw [decide_eq_true equal]
      exact .sequence <| .sequence <| .sequence <| .next <|
        .external cold (.cons (.first object_same) (fun _ => rfl)
          (.cons (.second distinct object_same) (fun _ => rfl) .nil)) (returns equal) <| .next <|
        .setTemp (.cast (v := Scalar.valueOfBool same) (.temporary (ite_eq_left rfl))
          fun _ => by cases same <;> rfl) <| .next <|
        .setTemp (.cast (v := Scalar.valueOfBool same) (.temporary (ite_eq_left rfl))
          fun _ => by cases same <;> rfl) <| .next <|
        .return (.temporary (ite_eq_left rfl)) fun _ => by cases same <;> rfl
    · rw [decide_eq_false equal, differ equal]
      exact .sequence <| .next <| .setTemp (.cast (v := .int 0) (.int 0 _) fun _ => rfl) <|
        .next <| .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- **`lean_string_dec_eq` and `lean_sarray_dec_eq`** return what `lean_string_eq` and
`lean_sarray_eq` return. -/
theorem decEq_reads {ids : StringEqClight.Identifiers} (distinct : ids.first ≠ ids.second)
    (eqs : CallTarget program (StringEqClight.decEqFunction objectPointer ids) ids.eq
      (StringEqClight.eqFunction objectPointer ids)) {block block' : Block} {same : Bool}
    (reads : Reads program runtime memory (StringEqClight.eqFunction objectPointer ids)
      [.pointer block Offset.zero, .pointer block' Offset.zero] (Scalar.valueOfBool same)) :
    Reads program runtime memory (StringEqClight.decEqFunction objectPointer ids)
      [.pointer block Offset.zero, .pointer block' Offset.zero] (Scalar.valueOfBool same) :=
  .of_body (by simp [StringEqClight.decEqFunction, distinct]) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ => .sequence <| .sequence <| .next <|
    .call (callee := StringEqClight.eqFunction objectPointer ids) eqs
      (.cons (.first object_same) (fun _ => rfl)
        (.cons (.second distinct object_same) (fun _ => rfl) .nil)) reads <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => by cases same <;> rfl

/-- `return name(arguments);` returns what the test of the runtime library returns. -/
theorem returnedTest_updates {function : Clight.Function} {temporary : Clight.Ident} {name : String}
    {types : List CType} {arguments : List Expr} {values : List Value} {same : Bool}
    {external : Clight.ExternalFunction} {pending : List Statement}
    (returnType : function.returnType = uint8Type)
    (target : ExternalTarget program function (cName name) external types boolType
      Clight.defaultCallingConvention)
    (passes : HasValues program runtime memory var temps arguments types values)
    (returns : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ∃ trace, runtime.externalCall external values later trace (Scalar.valueOfBool same) later) :
    BodyUpdates program runtime function memory (Scalar.valueOfBool same)
      (returnedTest temporary name types arguments) pending memory var temps :=
  .sequence <| .sequence <| .next <| .external target passes returns <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => by
      rw [returnType]; cases same <;> rfl

/-- **`lean_int_dec_nonneg`** on the word of a small integer. -/
theorem intNonneg_small (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (converts : defined NatCompareClight.scalarToIntName scalarToInt ∈ program.input.definitions)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {i : Int} (small : IntSmall i) :
    Reads program runtime memory intNonneg [.long (taggedWord (Source.Model.intPayload i))]
      (Scalar.valueOfBool (decide (0 ≤ i))) := by
  have order : FixedWord.signedLessEqual (0 : UInt32)
      (Word64.lowWord (taggedWord (Source.Model.intPayload i) >>> 1)) = decide (0 ≤ i) :=
    Contract.NatComparison.wordTest_of_read (ghost := MpzGhost.ofExtent) (memory := memory) .intLe
      (Contract.IntArith.intOf_tagged MpzGhost.ofExtent memory (i := 0) (by decide))
      (Contract.IntArith.intOf_tagged MpzGhost.ofExtent memory small)
  have fits : Source.Model.intPayload i < Source.Model.bound :=
    Nat.lt_of_lt_of_le (Source.Model.intPayload_lt i) (by decide)
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, isScalar.call (.tagged (MpzGhost.taggedWord_odd fits))⟩) <| .next <|
    .ifThenElse true (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .sequence <| .next <|
    .call ⟨nodup, converts, by decide +kernel⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      ((NatCompare.computes_scalarToInt (headerIds := Program.GeneratedMainInlineHeader.identifiers)
        ⟨nodup, unboxes, by decide +kernel⟩ _).reads memory) <| .next <|
    .return (.binary (.temporary (ite_eq_left rfl)) (.int 0 _) fun _ => congrArg
      (fun b => some (Scalar.valueOfBool b)) order) fun _ => by cases decide (0 ≤ i) <;> rfl

/-- **`lean_int_dec_nonneg`** on a big integer returns what `lean_int_big_nonneg` returns. -/
theorem intNonneg_big (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : Inline.isScalar ∈ program.input.definitions)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {external : Clight.ExternalFunction}
    (target : ExternalTarget program intNonneg (cName "lean_int_big_nonneg") external [object]
      boolType Clight.defaultCallingConvention) {block : Block} {same : Bool}
    (returns : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ∃ trace, runtime.externalCall external [.pointer block Offset.zero] later trace
        (Scalar.valueOfBool same) later) :
    Reads program runtime memory intNonneg [.pointer block Offset.zero] (Scalar.valueOfBool same) :=
  .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨nodup, scalars, by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, isScalar.call (.heap (by decide))⟩) <| .next <|
    .ifThenElse false (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    returnedTest_updates rfl target (.cons (.first object_same) (fun _ => rfl) .nil) returns

end ObjectBody

/-- A function of the runtime library, at the name of its contract. -/
def coldFunction (entry : Contract.Entry) : Clight.Ident × Clight.GlobDef :=
  (cName entry.spec.name, .function entry.fundef)

/-- The value of a Boolean result. -/
theorem related_bool (allocation : BlockAllocation) (b : Bool) :
    allocation.ValueRelation (.scalar (.uint8 b.toUInt8)) (Scalar.valueOfBool b) := by
  cases b <;> exact ⟨.uint8 _, trivial⟩

/-! ## The equality of byte arrays -/

/-- The tie of a test of two byte arrays: the byte arrays of the state are those of the memory, with
their counts and their headers, which have the size of an element. -/
def Bytes : Tie := fun _ _ => WithCounts 0 fun allocation state memory =>
  PayloadTie (ScalarArrayCall.Held .byte) allocation state memory ∧
    ObjectsTie Header allocation state memory

/-- Memory that a call uses for itself does not change it. -/
theorem bytes_keep : KeepsPreserveTarget (WithCounts 0 fun allocation state memory =>
    PayloadTie (ScalarArrayCall.Held .byte) allocation state memory ∧
      ObjectsTie Header allocation state memory) :=
  KeepsPreserveTarget.withCounts (KeepsPreserveTarget.and
    (PayloadTie.keepsPreserveTarget (ScalarArrayCall.held_agrees .byte)) headers_keep) 0

/-- The tie holds in the sample. -/
theorem Sample.bytes :
    Bytes Sample.ghost Sample.allocation Sample.allocation Sample.state Sample.memory :=
  ⟨Sample.counts, Sample.held .byte, Sample.headers⟩

/-- `lean_sarray_dec_eq`, which calls `lean_sarray_eq`, and that one `lean_sarray_eq_cold` of the
runtime library on two objects of the same size. -/
def bytesEq : Code where
  symbol := "lean_sarray_dec_eq"
  function := StringEqClight.decEqFunction objectPointer ObjectBody.bytesEqNames
  callees := [
    (ObjectBody.bytesEqNames.eq, .function (.internal
      (StringEqClight.eqFunction objectPointer ObjectBody.bytesEqNames))),
    ScalarArray.sizeWord, ScalarArray.cast, coldFunction Contract.byteArrayEqColdEntry]
  contracts := [Contract.byteArrayEqColdEntry]
  fields := [ScalarArray.sizeField]

/-- **`lean_sarray_dec_eq` implements every test that decides the equality of two byte arrays**,
over the contract of `lean_sarray_eq_cold`. -/
theorem bytesEq_refines {test : ByteArray → ByteArray → Bool}
    (decides : ∀ x y, test x y = decide (x = y)) :
    Refines (Source.Model.ByteArrayOp.PairStep test) Bytes bytesEq :=
  refines_of_reads bytes_keep Source.Model.ByteArrayOp.PairStep.same
    (by
      rintro program runtime ids ghost within - contracts _ _ state _ ⟨a, o, n, c, bytes, b, o', n',
        c', bytes', rfl, found, payload, found', payload', rfl, rfl⟩ reserved allocation memory
        values relation ⟨counts, tied, headers⟩ related
      obtain ⟨_, rfl, second⟩ := heap_argument related
      obtain ⟨_, rfl, none⟩ := heap_argument second
      cases none
      have live {a : CertiLean.Runtime.Address} {o : CertiLean.Runtime.HeapObject}
          (found : state.heap a = some o) : Live memory (allocation.embedding a) :=
        ⟨relation.heapBlockValid found, by
          obtain ⟨⟨_, count, -⟩, -⟩ := counts a o found
          exact validPointer_of_load count (by decide)⟩
      have holds : Source.Claim.byteArrayRep.holds memory bytes
        (.pointer (allocation.embedding a) Offset.zero) := tied a o found n c bytes payload
      have holds' : Source.Claim.byteArrayRep.holds memory bytes'
        (.pointer (allocation.embedding b) Offset.zero) := tied b o' found' n' c' bytes' payload'
      have elements : Contract.OneByteElements memory
          (.pointer (allocation.embedding a) Offset.zero) := by
        have valid := relation.sourceWellFormed.validObjects a o found
        rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
        obtain ⟨⟨word, load, byte⟩, -⟩ := headers a o found ⟨.scalars .byte, by
          rw [payload]; exact rfl⟩
        refine ⟨_, word, rfl, load, ?_⟩
        have byte : Memory.extractBitfield .i32 .unsigned 16 8 word =
          UInt32.ofNat o.header.other := byte
        rw [byte]
        rcases valid.2.2.1 with other | other <;> rw [other] <;> decide
      have sized {block : Block} {bytes : List UInt8} (live : Live memory block)
          (holds : Source.Claim.byteArrayRep.holds memory bytes (.pointer block Offset.zero)) :
          Reads program runtime memory (Shape.sarray.word "m_size") [.pointer block Offset.zero]
            (.long (UInt64.ofNat bytes.length)) := by
        obtain ⟨_, same, _, load, _⟩ := id holds
        cases same
        exact Shape.sarray.word_reads within.nodup (within.callee (.tail _ (.tail _ (.head _))))
          (within.offsets _ (.head _)) (by decide +kernel) live.1 load
      have short {block : Block} {bytes : List UInt8}
          (holds : Source.Claim.byteArrayRep.holds memory bytes (.pointer block Offset.zero)) :
          bytes.length < UInt64.size := by
        obtain ⟨_, _, fits, _⟩ := holds
        exact Nat.lt_of_le_of_lt (by simp) fits
      have answer : test (ByteArray.mk bytes.toArray) (ByteArray.mk bytes'.toArray) =
          decide (bytes = bytes') := by
        rw [decides]
        exact decide_eq_decide.mpr (by simp)
      refine ⟨_, ObjectBody.decEq_reads (by decide +kernel)
        ⟨within.nodup, within.callee (.head _), by decide +kernel⟩ (ObjectBody.eq_reads
          (shape := .sarray) (external := Contract.byteArrayEqColdEntry.external)
          (by decide +kernel) (by decide +kernel)
          ⟨within.nodup, within.callee (.tail _ (.head _)), by decide +kernel⟩
          ⟨within.nodup, within.callee (.tail _ (.tail _ (.tail _ (.head _)))),
            by decide +kernel⟩ (live found) (live found') (sized (live found) holds)
          (sized (live found') holds') (same := decide (bytes = bytes')) (fun same => ?_)
          (fun differ => decide_eq_false fun same => differ (by rw [same]))
          fun sizes later kept => ⟨_, contracts.exact (List.mem_singleton_self _)
            ⟨_, _, bytes, bytes', rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩⟩), ?_⟩
      · have held := holds'
        rw [← same] at held
        exact decide_eq_true (Source.Claim.byteArrayRep.functional memory bytes bytes' _ holds held)
      · exact ScalarKind.holds_agrees (k := .byte) holds (kept.agrees _ (live found).1)
      · exact ScalarKind.holds_agrees (k := .byte) holds' (kept.agrees _ (live found').1)
      · obtain ⟨_, word, same, load, one⟩ := elements
        cases same
        exact ⟨_, word, rfl, by rw [← (kept.agrees _ (live found).1).load]; exact load, one⟩
      · have := congrArg UInt64.toNat sizes
        rwa [UInt64.toNat_ofNat_of_lt' (short holds), UInt64.toNat_ofNat_of_lt' (short holds')]
          at this
      · rw [answer]
        exact related_bool _ _)
    (by simp [bytesEq, Contract.byteArrayEqColdEntry])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.bytes
      ⟨[.heap 1, .heap 1], _, _,
        ⟨1, _, _, _, _, 1, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by passes⟩)

/-- A byte array object stands for the `ByteArray` of its bytes. -/
theorem exists_byteArray {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {n c : Nat} {bytes : List UInt8}
    (wellFormed : CertiLean.Runtime.State.WellFormed CertiLean.RuntimeLimits.lean64 state)
    (found : state.heap a = some o) (payload : o.payload = .scalarArray 1 n c bytes) :
    Represents.Is state (ByteArray.mk bytes.toArray) (.heap a) := by
  have stands := (exists_scalars .byte wellFormed found payload).2
  rwa [show (ScalarKind.byte.elements bytes).map ScalarKind.byte.read = bytes from
    List.map_id bytes] at stands

/-- The calls of a test of two byte arrays are calls of `ByteArray.beq` at that function. -/
theorem beq_within :
    Step.Within (Source.Model.ByteArrayOp.PairStep ByteArray.beq) (.calls ByteArray.beq) := by
  rintro _ _ _ _ wellFormed ⟨a, _, _, _, bytes, b, _, _, _, bytes', rfl, found, payload, found',
    payload', -, rfl⟩
  exact ⟨⟨bytes.toArray⟩, _, _, rfl, exists_byteArray wellFormed found payload,
    ⟨bytes'.toArray⟩, _, _, rfl, exists_byteArray wellFormed found' payload', rfl, rfl⟩

/-- `ByteArray.beq`. -/
@[inline_row ByteArray.beq]
theorem bytesBeq_refines :
    Refines (.of _ (Source.Model.ByteArrayOp.PairStep ByteArray.beq) beq_within) Bytes bytesEq :=
  bytesEq_refines fun x y => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (beq_iff_eq (a := x.data) (b := y.data)).trans ByteArray.ext_iff.symm

/-- `ByteArray.decEq`. -/
@[inline_row ByteArray.decEq]
theorem bytesDecEq_refines :
    Refines (Source.Model.ByteArrayOp.table.Step .decEq) Bytes bytesEq :=
  bytesEq_refines fun _ _ => rfl

/-! ## The order of strings -/

/-- `lean_string_dec_lt`, which calls `lean_string_lt` of the runtime library. -/
def stringLt : Code where
  symbol := "lean_string_dec_lt"
  function := ObjectBody.stringDecLt
  callees := [coldFunction Contract.stringLtEntry]
  contracts := [Contract.stringLtEntry]

/-- The calls of `String.decidableLT`: two strings. -/
def StringLt : Step := fun arguments state finalState result =>
  ∃ a b o o' n c l n' c' l' text text', arguments = [.heap a, .heap b] ∧ state.heap a = some o ∧
    o.payload = .string n c l (CertiLean.Runtime.stringRuntimeBytes text) ∧
    state.heap b = some o' ∧
    o'.payload = .string n' c' l' (CertiLean.Runtime.stringRuntimeBytes text') ∧
    finalState = state ∧
    result = .scalar (.uint8 (_root_.String.decidableLT text text').decide.toUInt8)

/-- These calls are calls of `String.decidableLT`. -/
theorem StringLt.within : StringLt.Within (.calls _root_.String.decidableLT) := by
  rintro _ _ _ _ - ⟨_, _, _, _, _, _, _, _, _, _, text, text', rfl, found, payload, found',
    payload', -, rfl⟩
  exact ⟨text, _, _, rfl, ⟨_, _, rfl, found, _, _, _, payload⟩, text', _, _, rfl,
    ⟨_, _, rfl, found', _, _, _, payload'⟩, rfl, rfl⟩

/-- **`lean_string_dec_lt` implements `String.decidableLT`**, over the contract of
`lean_string_lt`. -/
@[inline_row _root_.String.decidableLT]
theorem stringLt_refines : Refines (.of _ StringLt StringLt.within) Objects stringLt :=
  refines_of_reads objects_keep
    (fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, same, _⟩ => same)
    (by
      rintro program runtime ids ghost within - contracts _ _ state _ ⟨a, b, o, o', n, c, l, n', c',
        l', text, text', rfl, found, payload, found', payload', rfl, rfl⟩ reserved allocation memory
        values relation tied related
      obtain ⟨_, rfl, second⟩ := heap_argument related
      obtain ⟨_, rfl, none⟩ := heap_argument second
      cases none
      have holds := String.string_holds tied found payload
      have holds' := String.string_holds tied found' payload'
      refine ⟨_, .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩
        fun _ => ObjectBody.returnedTest_updates (same := decide (text < text')) rfl
          ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
          (.cons (.first object_same) (fun _ => rfl)
            (.cons (.second (by decide +kernel) object_same) (fun _ => rfl) .nil))
          fun later kept => ⟨_, contracts.exact (List.mem_singleton_self _)
            ⟨_, _, text, text', rfl, ?_, ?_, rfl, rfl⟩⟩, related_bool _ _⟩
      · exact @StringSize.stringRep_holds_preserved ObjectReading.constant _ _ kept _
          (relation.heapBlockValid found) _ holds
      · exact @StringSize.stringRep_holds_preserved ObjectReading.constant _ _ kept _
          (relation.heapBlockValid found') _ holds')
    (by simp [stringLt, Contract.stringLtEntry])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3, .heap 3], _, _,
        ⟨3, 3, _, _, _, _, _, _, _, _, "a", "a", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by passes⟩)

/-! ## The sign of an integer -/

/-- `lean_int_dec_nonneg`, which calls `lean_int_big_nonneg` of the runtime library on a big
integer. -/
def intNonneg : Code where
  symbol := "lean_int_dec_nonneg"
  function := ObjectBody.intNonneg
  callees := [isScalar, defined NatCompareClight.scalarToIntName ObjectBody.scalarToInt, unbox,
    coldFunction Contract.bigNonnegEntry]
  contracts := [Contract.bigNonnegEntry]

/-- The calls of `fun i => (Int.decNonneg i).decide` are calls of `Int.decNonneg`. -/
theorem decNonneg_within :
    Step.Within (Step.unary fun i => (Int.decNonneg i).decide) (.calls Int.decNonneg) := by
  rintro _ _ _ _ - ⟨i, v, rfl, is, -, rfl⟩
  exact ⟨i, v, _, rfl, is, rfl, rfl⟩

/-- The sign test returns the Boolean of the Lean decision at every
representation of the argument, including an arbitrary heap integer. -/
theorem nonneg_returned {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {memory : Memory.State}
    (setting : Setting intNonneg program runtime ids ghost memory) {i : Int} {x : Value}
    (passed : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ghost.intOf later x = some i) :
    Returned program runtime intNonneg.function [x] memory
      (fun _ v => v = Word.target (Int.decNonneg i).decide) := by
  have callee {definition} (member : definition ∈ intNonneg.callees) :=
    setting.within.callee member
  have reads : Reads program runtime memory ObjectBody.intNonneg [x]
      (Scalar.valueOfBool (decide (0 ≤ i))) := by
    rcases OfNat.int_shape (passed _ (.refl _)) with ⟨small, rfl⟩ | ⟨block, rfl⟩
    · exact ObjectBody.intNonneg_small setting.within.nodup (callee (.head _))
        (callee (.tail _ (.tail _ (.head _)))) (callee (.tail _ (.head _)))
        setting.data.isScalar small
    · exact ObjectBody.intNonneg_big setting.within.nodup (callee (.head _))
        setting.data.isScalar
        ⟨setting.within.nodup, callee (.tail _ (.tail _ (.tail _ (.head _)))),
          by decide +kernel⟩
        fun later kept => ⟨_, setting.contracts.exact (List.mem_singleton_self _)
          (Contract.bigNonneg_rule (passed later kept))⟩
  obtain ⟨final, kept, run⟩ := reads.meets
  refine ⟨_, final, kept, ?_, run⟩
  have same : (Int.decNonneg i).decide = decide (0 ≤ i) :=
    decide_eq_decide.mpr (by rw [Int.le_def, Int.sub_zero])
  show _ = Word.target (Int.decNonneg i).decide
  rw [same]
  cases decide (0 ≤ i) <;> rfl

/-- **`lean_int_dec_nonneg` implements `Int.decNonneg`** on every integer, over the contract of
`lean_int_big_nonneg`. -/
@[inline_row Int.decNonneg]
theorem intNonneg_refines :
    Refines (.of _ (Step.unary fun i => (Int.decNonneg i).decide) decNonneg_within) MpzTied
      intNonneg :=
  refines_unary
    { names := by decide +kernel
      placed := by decide +kernel
      foreign := by simp [intNonneg, Contract.bigNonnegEntry] } rfl rfl
    fun setting _ _ passed => nonneg_returned setting passed

end CertiLean.Tactic.Header.Inline
