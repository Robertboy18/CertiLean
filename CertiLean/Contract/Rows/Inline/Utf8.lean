/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.Strings

public import CertiLean.Contract.Exact.String
public import CertiLean.Contract.Rows.Inline.ColdTests
public import CertiLean.Contract.Rows.Inline.Strings
public import CertiLean.Contract.String.Cold

meta import CertiLean.Contract.Rows.Inline.ColdTests

/-!
# The claims of the fast UTF-8 reads

`lean_string_utf8_get_fast` (`String.decodeChar`, `String.Pos.Raw.get'`) and
`lean_string_utf8_next_fast` (`String.Pos.next`, `String.Pos.Raw.next'`) start with the same three
declarations: the characters of the string, the position, and the byte at the position. If the byte
does not have the bit `0x80`, the character is this byte, and the body returns it or the next
position. Otherwise it calls a function of the runtime library.

* `ObjectBody.firstByte` is the common body, and `ObjectBody.firstByte_reads` runs it to the test.
* `getFast_refines` is over the contract of `lean_string_utf8_get_fast_cold` and `nextFast_refines`
  over that of `lean_string_utf8_next_fast_cold` (`Contract.String.Cold`).
  `rawGetFast_refines` and `rawNextFast_refines` are their restrictions to valid positions. The
  contracts of `lean_string_utf8_get_fast` and `lean_string_utf8_next_fast` themselves
  (`Contract.stringDecodeCharEntry`, `Contract.stringNextFastEntry`) are proved, not trusted.
* The deprecated `String.get'` and `String.next'` have the same C functions and the same values.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Clight (Expr CType Statement noAttr)
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (signedIntType uint8Type uint32Type)
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify

local notation "cName" => LP64ClightContext.sourceIdentifier

namespace ObjectBody

/-! ## The bodies -/

/-- The C type `char const *`. -/
abbrev characters : CType := .pointer char noAttr

/-- `(c & 0x80) == 0`. -/
def asciiTest : Expr :=
  .binary .equal (.binary .and (var "c" uint8Type) (.constInt 128 signedIntType) signedIntType)
    (.constInt 0 signedIntType) signedIntType

/-- The common body
```c
char const * str = lean_string_cstr(s);
size_t idx = lean_unbox(i);
unsigned char c = (unsigned char)(str[idx]);
if ((c & 0x80) == 0) ascii
cold
``` -/
def firstByte (returnType : CType) (temporaries : List (Clight.Ident × CType))
    (ascii cold : Statement) : Clight.Function where
  returnType := returnType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "s", object), (cName "i", object)]
  variables := [(cName "str", characters), (cName "idx", size), (cName "c", uint8Type)]
  temporaries := temporaries
  body :=
    .sequence (.sequence (Statement.makeSeq [charsCalled.statement])
      (.assign (var "str" characters) (.tempVariable t1 characters))) <|
    .sequence (.sequence
      (Statement.makeSeq [(Called.mk t2 Inline.unbox.1 unbox [var "i" object]).statement])
      (.assign (var "idx" size) (.tempVariable t2 size))) <|
    .sequence (Statement.makeSeq [.assign (var "c" uint8Type)
      (.cast (index (var "str" characters) (var "idx" size) char) uint8Type)]) <|
    .sequence (Statement.makeSeq [.ifThenElse asciiTest ascii .skip]) cold

/-- The body of `lean_string_utf8_get_fast` (lean.h:1526-1532), which ends
```c
  if ((c & 0x80) == 0) return c;
  return lean_string_utf8_get_fast_cold(str, idx, lean_string_size(s), c);
``` -/
def stringGetFast : Clight.Function :=
  firstByte uint32Type [(t4, uint32Type), (t3, size), (t2, size), (t1, characters)]
    (.sequence (Statement.makeSeq []) (.return (some (var "c" uint8Type))))
    (.sequence (Statement.makeSeq [
        (Called.mk t3 (cName "lean_string_size") (Shape.string.word "m_size")
          [var "s" object]).statement,
        .call (some t4) (.variable (cName "lean_string_utf8_get_fast_cold")
            (.function [characters, size, size, uint8Type] uint32Type
              Clight.defaultCallingConvention))
          [var "str" characters, var "idx" size, .tempVariable t3 size, var "c" uint8Type]])
      (.return (some (.tempVariable t4 uint32Type))))

/-- The body of `lean_string_utf8_next_fast` (lean.h:1544-1550), which ends
```c
  if ((c & 0x80) == 0) return lean_box(idx+1);
  return lean_string_utf8_next_fast_cold(idx, c);
``` -/
def stringNextFast : Clight.Function :=
  firstByte object [(t4, object), (t3, object), (t2, size), (t1, characters)]
    (.sequence (Statement.makeSeq [(Called.mk t3 Inline.box.1 box
        [.binary .add (var "idx" size) (.constInt 1 signedIntType) size]).statement])
      (.return (some (.tempVariable t3 object))))
    (.sequence (Statement.makeSeq [
        .call (some t4) (.variable (cName "lean_string_utf8_next_fast_cold")
            (.function [size, uint8Type] object Clight.defaultCallingConvention))
          [var "idx" size, var "c" uint8Type]])
      (.return (some (.tempVariable t4 object))))

/-! ## What the bodies return -/

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}

/-- The variables after the three declarations: the string, its characters, the position and the
byte there. -/
structure FirstByte (program : CheckedProgram) (runtime : Runtime.Interface)
    (memory : Memory.State) (var' : Reader) (block : Block) (n : Nat) (byte : UInt8) : Prop where
  string (temps) :
    HasValue program runtime memory var' temps (var "s" object) (.pointer block Offset.zero)
  chars (temps) : HasValue program runtime memory var' temps (var "str" characters)
    (.pointer block (Offset.ofInt 32))
  position (temps) :
    HasValue program runtime memory var' temps (var "idx" size) (.long (UInt64.ofNat n))
  byte (temps) :
    HasValue program runtime memory var' temps (var "c" uint8Type) (.int byte.toUInt32)

/-- The reader after the three declarations. -/
def declared (block : Block) (n : Nat) (byte : UInt8) : Reader :=
  setDeclaredVariable (setDeclaredVariable (setDeclaredVariable
    (declaredParameterValue? [(cName "s", object), (cName "i", object)]
      [Value.pointer block Offset.zero, .long (taggedWord n)])
    (cName "str") characters (.pointer block (Offset.ofInt 32)))
    (cName "idx") size (.long (UInt64.ofNat n))) (cName "c") uint8Type (.int byte.toUInt32)

/-- That reader has the four values. -/
theorem firstByte_declared (block : Block) (n : Nat) (byte : UInt8) :
    FirstByte program runtime memory (declared block n byte) block n byte where
  string _ := .other (by decide +kernel) (.other (by decide +kernel)
    (.other (by decide +kernel) (.first object_same)))
  chars _ := .other (by decide +kernel) (.other (by decide +kernel) (.assigned (by decide +kernel)))
  position _ := .other (by decide +kernel) (.assigned size_same)
  byte _ := .assigned (by decide +kernel)

/-- The test `(c & 0x80) == 0` on a byte. -/
theorem ascii_value (byte : UInt8) :
    decide (byte.toUInt32 &&& 128 = 0) = decide (byte &&& 0x80 = 0) := by
  refine decide_eq_decide.mpr ?_
  rw [← UInt32.toNat_inj, ← UInt8.toNat_inj, UInt32.toNat_and, UInt8.toNat_and,
    UInt8.toNat_toUInt32]
  rfl

/-- **The common body** at a position before the end that is a scalar object returns what its first
branch returns if the byte there does not have the bit `0x80`, and what follows the branch
otherwise. -/
theorem firstByte_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (chars : defined "lean_string_cstr" (Shape.string.cptr char) ∈ program.input.definitions)
    (cast : defined Shape.string.castName Shape.string.cast ∈ program.input.definitions)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.string.struct)
      (cName "m_data") = some (Offset.ofInt 32, .full))
    {text : String} {block : Block} (valid : memory.validBlock block)
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero)) {n : Nat}
    (small : n < Source.Model.bound) (before : n < text.toByteArray.size)
    {returnType : CType} {temporaries : List (Clight.Ident × CType)} {ascii cold : Statement}
    {v : Value} (names : (((firstByte returnType temporaries ascii cold).parameters ++
      (firstByte returnType temporaries ascii cold).variables).map Prod.fst).Nodup)
    (returns : ∀ var' temps, FirstByte program runtime memory var' block n text.toByteArray[n] →
      if text.toByteArray[n] &&& 0x80 = 0 then
        BodyUpdates program runtime (firstByte returnType temporaries ascii cold) memory v ascii
          [cold] memory var' temps
      else
        BodyUpdates program runtime (firstByte returnType temporaries ascii cold) memory v cold
          [] memory var' temps) :
    Reads program runtime memory (firstByte returnType temporaries ascii cold)
      [.pointer block Offset.zero, .long (taggedWord n)] v := by
  have global {x : Clight.Ident}
      (other : x ∉ [cName "s", cName "i", cName "str", cName "idx", cName "c"]) :
      x ∉ ((firstByte returnType temporaries ascii cold).parameters ++
        (firstByte returnType temporaries ascii cold).variables).map Prod.fst := other
  refine .of_body names rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, chars, global (by decide +kernel)⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      (Shape.string.cptr_reads char nodup cast offset block) <| .next <|
    .assign (.tail _ (.tail _ (.head _))) (.pointer _ _) (.temporary (ite_eq_left rfl))
      (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨nodup, unboxes, global (by decide +kernel)⟩
      (.cons (.other (by decide +kernel) (.second (by decide +kernel) object_same))
        (fun _ => rfl) .nil) (unbox_reads small) <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.head _)))) (.long _ _) (.temporary (ite_eq_left rfl))
      (fun _ => rfl) <| .next <|
    .sequence <| .sequence <| .next <|
    .assign (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.int _ _ _)
      (.cast (char_value (.other (by decide +kernel) (.assigned (by decide +kernel)))
        (.assigned size_same) rfl valid holds before) (char_casts _))
      (fun _ => congrArg (fun w => some (Value.int w)) (Contract.cast_uint8 _)) <| .next <| ?_
  have held : FirstByte program runtime memory _ block n text.toByteArray[n] :=
    firstByte_declared block n _
  refine .sequence <| .sequence <| .next <|
    .ifThenElse (decide (text.toByteArray[n] &&& 0x80 = 0))
      (.binary (b := .int 0) (v := Scalar.valueOfBool (decide (text.toByteArray[n] &&& 0x80 = 0)))
        (.binary (held.byte _) (.int 128 _) fun _ => rfl) (.int 0 _) fun _ => ?_)
      (fun _ => by cases decide (text.toByteArray[n] &&& 0x80 = 0) <;> rfl) ?_
  · rw [← ascii_value]
    exact congrArg (fun b => some (Scalar.valueOfBool b)) (equal_decide UInt32.toBitVec_inj.mp _ _)
  · by_cases one : text.toByteArray[n] &&& 0x80 = 0
    · rw [decide_eq_true one]
      exact _root_.cast (ite_eq_left one) (returns _ _ held)
    · rw [decide_eq_false one]
      exact .next <| _root_.cast (ite_eq_right one) (returns _ _ held)

/-- **`lean_string_utf8_get_fast`** at a position where a character is decoded returns its code
point, over the contract of `lean_string_utf8_get_fast_cold`. -/
theorem stringGetFast_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (chars : defined "lean_string_cstr" (Shape.string.cptr char) ∈ program.input.definitions)
    (cast : defined Shape.string.castName Shape.string.cast ∈ program.input.definitions)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (sized : defined "lean_string_size" (Shape.string.word "m_size") ∈ program.input.definitions)
    (cold : coldFunction Contract.stringGetColdEntry ∈ program.input.definitions)
    (data : FieldLayout.structFieldOffset program.composites (cName Shape.string.struct)
      (cName "m_data") = some (Offset.ofInt 32, .full))
    (count : FieldLayout.structFieldOffset program.composites (cName Shape.string.struct)
      (cName "m_size") = some (Offset.ofInt 8, .full)) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf [Contract.stringGetColdEntry] runtime ghost)
    {text : String} {block : Block} (valid : memory.validBlock block)
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero)) {n : Nat} {c : Char}
    (small : n < Source.Model.bound) (decoded : text.toByteArray.utf8DecodeChar? n = some c) :
    Reads program runtime memory stringGetFast [.pointer block Offset.zero, .long (taggedWord n)]
      (.int c.val) := by
  have before : n < text.toByteArray.size :=
    ByteArray.lt_size_of_isSome_utf8DecodeChar? (by rw [decoded]; rfl)
  refine firstByte_reads nodup chars cast unboxes data valid holds small before
    (by decide +kernel) fun var' temps held => ?_
  split
  · next one =>
    rw [Contract.first_ascii decoded before one]
    exact .sequence <| .next <| .return (held.byte _) fun _ => rfl
  · next many =>
    exact .sequence <| .sequence <| .sequence <| .next <|
      .call ⟨nodup, sized, by decide +kernel⟩ (.cons (held.string _) (fun _ => rfl) .nil)
        (Shape.string.word_reads nodup cast count (by decide +kernel) valid (size_load holds).1) <|
      .next <|
      .external ⟨nodup, cold, by decide +kernel⟩
        (.cons (held.chars _) (fun _ => rfl) <| .cons (held.position _) (fun _ => rfl) <|
          .cons (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
          .cons (held.byte _)
            (fun _ => congrArg (fun w => some (Value.int w)) (Contract.cast_uint8 _)) .nil)
        (fun later kept => ⟨_, contracts.exact (List.mem_singleton_self _)
          ⟨block, text, n, c, before, rfl, @StringSize.stringRep_holds_preserved
            ObjectReading.constant _ _ kept _ valid _ holds, many, decoded, rfl, rfl⟩⟩) <|
      .next <| .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- `idx + 1` of a size. -/
theorem size_add (n : Nat) (m : Memory.State) :
    (clightModel program runtime).binary .add (.long (UInt64.ofNat n)) size (.int 1)
      signedIntType m = some (.long (UInt64.ofNat (n + 1))) :=
  congrArg (fun w => some (Value.long w))
    (show UInt64.ofNat n + 1 = UInt64.ofNat (n + 1) by rw [UInt64.ofNat_add]; rfl)

/-- **`lean_string_utf8_next_fast`** at a position where a character is decoded returns the scalar
object of the position after it, over the contract of `lean_string_utf8_next_fast_cold`. -/
theorem stringNextFast_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (chars : defined "lean_string_cstr" (Shape.string.cptr char) ∈ program.input.definitions)
    (cast : defined Shape.string.castName Shape.string.cast ∈ program.input.definitions)
    (unboxes : Inline.unbox ∈ program.input.definitions)
    (boxes : Inline.box ∈ program.input.definitions)
    (cold : coldFunction Contract.stringNextColdEntry ∈ program.input.definitions)
    (data : FieldLayout.structFieldOffset program.composites (cName Shape.string.struct)
      (cName "m_data") = some (Offset.ofInt 32, .full)) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf [Contract.stringNextColdEntry] runtime ghost)
    {text : String} {block : Block} (valid : memory.validBlock block)
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero)) {n : Nat} {c : Char}
    (small : n < Source.Model.bound) (decoded : text.toByteArray.utf8DecodeChar? n = some c)
    (fits : n + c.utf8Size < Source.Model.bound) :
    Reads program runtime memory stringNextFast [.pointer block Offset.zero, .long (taggedWord n)]
      (.long (taggedWord (n + c.utf8Size))) := by
  have before : n < text.toByteArray.size :=
    ByteArray.lt_size_of_isSome_utf8DecodeChar? (by rw [decoded]; rfl)
  have length := Contract.size_of_first decoded before
  refine firstByte_reads nodup chars cast unboxes data valid holds small before
    (by decide +kernel) fun var' temps held => ?_
  split
  · next one =>
    rw [ite_eq_left one] at length
    rw [length] at fits ⊢
    have boxed := box_reads (program := program) (runtime := runtime) (memory := memory)
      (UInt64.ofNat (n + 1))
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans fits (by decide))] at boxed
    exact .sequence <| .sequence <| .next <|
      .call ⟨nodup, boxes, by decide +kernel⟩
        (.cons (.binary (held.position _) (.int 1 _) (size_add n)) (fun _ => rfl) .nil) boxed <|
      .next <| .return (.temporary (ite_eq_left rfl)) fun _ => rfl
  · next many =>
    rw [ite_eq_right many] at length
    rw [length] at fits ⊢
    exact .sequence <| .sequence <| .next <|
      .external ⟨nodup, cold, by decide +kernel⟩
        (.cons (held.position _) (fun _ => rfl) <| .cons (held.byte _)
          (fun _ => congrArg (fun w => some (Value.int w)) (Contract.cast_uint8 _)) .nil)
        (fun _ _ => ⟨_, contracts.exact (List.mem_singleton_self _)
          (Contract.stringNextCold_rule fits)⟩) <|
      .next <| .return (.temporary (ite_eq_left rfl)) fun _ => rfl

end ObjectBody

namespace String

/-! ## The claims -/

/-- `lean_string_utf8_get_fast`, which calls `lean_string_utf8_get_fast_cold` of the runtime
library on a character of more than one byte. -/
def getFast : Code where
  symbol := "lean_string_utf8_get_fast"
  function := ObjectBody.stringGetFast
  callees := [chars, cast, unbox, sizeWord, coldFunction Contract.stringGetColdEntry]
  contracts := [Contract.stringGetColdEntry]
  fields := [field "m_data" 32, field "m_size" 8]
  dropped := ArrayOp.decodeChar.dropped

/-- `lean_string_utf8_next_fast`, which calls `lean_string_utf8_next_fast_cold` of the runtime
library on a character of more than one byte. -/
def nextFast : Code where
  symbol := "lean_string_utf8_next_fast"
  function := ObjectBody.stringNextFast
  callees := [chars, cast, unbox, box, coldFunction Contract.stringNextColdEntry]
  contracts := [Contract.stringNextColdEntry]
  fields := [field "m_data" 32]
  dropped := ArrayOp.posNext.dropped

/-- **`lean_string_utf8_get_fast` does what its contract says**, over the one of
`lean_string_utf8_get_fast_cold`. -/
theorem getFast_meets {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (within : getFast.In program)
    (contracts : ContractLayer.IncludesOf getFast.contracts runtime ghost) :
    Meets Live [0] program runtime ghost getFast.function Contract.stringDecodeCharEntry := by
  rintro _ memory _ _ valid - - ⟨_, text, n, rfl, holds, small, read, rfl⟩
  obtain ⟨block, rfl, -⟩ := id holds
  obtain ⟨c, decoded, rfl⟩ := Option.map_eq_some_iff.mp read
  exact (ObjectBody.stringGetFast_reads within.nodup (within.callee (.head _))
    (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.head _))))
    (within.callee (.tail _ (.tail _ (.tail _ (.head _)))))
    (within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (within.offsets _ (.head _)) (within.offsets _ (.tail _ (.head _))) contracts
    (valid 0 (.head _) block _ rfl).1 holds small decoded).meets

/-- **`lean_string_utf8_next_fast` does what its contract says**, over the one of
`lean_string_utf8_next_fast_cold`. -/
theorem nextFast_meets {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (within : nextFast.In program)
    (contracts : ContractLayer.IncludesOf nextFast.contracts runtime ghost) :
    Meets Live [0] program runtime ghost nextFast.function Contract.stringNextFastEntry := by
  rintro _ memory _ _ valid - - ⟨_, text, n, rfl, holds, small, read, rfl⟩
  obtain ⟨block, rfl, -⟩ := id holds
  obtain ⟨c, decoded, sum⟩ := Option.bind_eq_some_iff.mp read
  split at sum
  · next fits =>
    cases sum
    exact (ObjectBody.stringNextFast_reads within.nodup (within.callee (.head _))
      (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.head _))))
      (within.callee (.tail _ (.tail _ (.tail _ (.head _)))))
      (within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (within.offsets _ (.head _)) contracts (valid 0 (.head _) block _ rfl).1 holds small decoded
      fits).meets
  · cases sum

/-- **`lean_string_utf8_get_fast` implements `String.decodeChar`.** -/
@[inline_row _root_.String.decodeChar]
theorem getFast_refines : Refines (ArrayOp.table.Step .decodeChar) Objects getFast :=
  refines_array .decodeChar (entry := Contract.stringDecodeCharEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨a, o, _, _, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (fun within _ contracts => getFast_meets within contracts)
    (by simp [getFast, Contract.stringGetColdEntry])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3, .tagged 0, .tagged 0], _, _,
        ⟨3, _, _, _, _, _, "a", 0, _, rfl, rfl, rfl, by decide +kernel, by decide, by decide +kernel,
          rfl, rfl⟩, by passes⟩)

/-- **`lean_string_utf8_get_fast` implements `String.Pos.Raw.get'`** at a valid position before the
end, where `String.decodeChar` has the same value. -/
@[inline_row _root_.String.Pos.Raw.get']
theorem rawGetFast_refines : Refines (ArrayOp.table.Step .rawGetFast) Objects getFast :=
  getFast_refines.mono
    (by
      rintro _ _ _ _ ⟨a, o, _, _, _, _, text, n, p, call, lookup, payload, same, small, valid, ne,
        kept, rfl⟩
      have decoded : (text.toByteArray.utf8DecodeChar? n).isSome :=
        Option.isSome_iff_exists.mpr
          ⟨_, Contract.decode_offset _ (Contract.raw_ne_endPos valid ne)⟩
      exact ⟨a, o, _, _, _, _, text, n, p, call, lookup, payload, same, small, decoded, kept,
        congrArg (fun c => CertiLean.Runtime.Value.scalar (.uint32 c)) <| Value.int.inj <|
          Option.some.inj <|
          (Contract.stringCharRead_of_get' valid ne).symm.trans
            (Contract.stringCharRead_of_isSome decoded)⟩)
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3, .tagged 0, .tagged 0], _, _,
        ⟨3, _, _, _, _, _, "a", 0, _, rfl, rfl, rfl, by decide +kernel, by decide, by simp,
          by decide +kernel, rfl, rfl⟩, by passes⟩)

/-- **`lean_string_utf8_next_fast` implements `String.Pos.next`.** -/
@[inline_row _root_.String.Pos.next]
theorem nextFast_refines : Refines (ArrayOp.table.Step .posNext) Objects nextFast :=
  refines_array .posNext (entry := Contract.stringNextFastEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨a, o, _, _, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (fun within _ contracts => nextFast_meets within contracts)
    (by simp [nextFast, Contract.stringNextColdEntry])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3, .tagged 0, .tagged 0], _, _,
        ⟨3, _, _, _, _, _, "a", 0, _, rfl, rfl, rfl, by decide +kernel, "a".startPos,
          by decide +kernel, rfl, by decide +kernel, rfl, rfl⟩, by passes⟩)

/-- **`lean_string_utf8_next_fast` implements `String.Pos.Raw.next'`** at a valid position before
the end, where `String.Pos.next` has the same value. -/
@[inline_row _root_.String.Pos.Raw.next']
theorem rawNextFast_refines : Refines (ArrayOp.table.Step .rawNextFast) Objects nextFast :=
  nextFast_refines.mono
    (by
      rintro _ _ _ _ ⟨a, o, _, _, _, _, text, n, p, call, lookup, payload, same, valid, ne, fits,
        kept, rfl⟩
      have before := Contract.raw_ne_endPos valid ne
      have next : _root_.String.Pos.Raw.next' text ⟨n⟩ ne =
          ((⟨⟨n⟩, valid⟩ : text.Pos).next before).offset := by
        rw [_root_.String.Pos.offset_next, ← Contract.rawGet_offset _ before]
        rfl
      exact ⟨a, o, _, _, _, _, text, n, p, call, lookup, payload, same, ⟨⟨n⟩, valid⟩, before, rfl,
        next ▸ fits, kept, congrArg (fun i => CertiLean.Runtime.Value.tagged i.byteIdx) next⟩)
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3, .tagged 0, .tagged 0], _, _,
        ⟨3, _, _, _, _, _, "a", 0, _, rfl, rfl, rfl, by decide +kernel, by simp, by decide +kernel,
          by decide +kernel, rfl, rfl⟩, by passes⟩)

set_option linter.deprecated false in
/-- The calls of the deprecated `String.get'`: a string, a valid position before its end and the
erased proof. -/
def CharAt : Step := fun arguments state finalState result =>
  ∃ a o size capacity length bytes text n p, arguments = [.heap a, .tagged n, p] ∧
    state.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
    CertiLean.Runtime.stringRuntimeBytes text = bytes ∧ n < Source.Model.bound ∧
    (⟨n⟩ : _root_.String.Pos.Raw).IsValid text ∧
    ∃ ne : ¬ _root_.String.Pos.Raw.atEnd text ⟨n⟩, finalState = state ∧
      result = .scalar (.uint32 (_root_.String.get' text ⟨n⟩ ne).val)

set_option linter.deprecated false in
/-- These calls are calls of `String.get'`. -/
theorem CharAt.within : CharAt.Within (.calls _root_.String.get') := by
  rintro _ _ _ _ - ⟨a, o, _, _, _, _, text, n, p, rfl, found, payload, rfl, -, -, before, -, rfl⟩
  exact ⟨text, _, _, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩, ⟨n⟩, _, _, rfl, .inl rfl, before, p,
    _, rfl, rfl, rfl⟩

set_option linter.deprecated false in
/-- The deprecated `String.get'` has the C function and the value of `String.Pos.Raw.get'`. -/
@[inline_row _root_.String.get']
theorem oldGetFast_refines : Refines (.of _ CharAt CharAt.within) Objects getFast :=
  rawGetFast_refines

set_option linter.deprecated false in
/-- The calls of the deprecated `String.next'`: a string, a valid position before its end and the
erased proof, with a next position below `2 ^ 63`. -/
def NextAt : Step := fun arguments state finalState result =>
  ∃ a o size capacity length bytes text n p, arguments = [.heap a, .tagged n, p] ∧
    state.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
    CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
    (⟨n⟩ : _root_.String.Pos.Raw).IsValid text ∧
    ∃ ne : ¬ _root_.String.Pos.Raw.atEnd text ⟨n⟩,
      (_root_.String.next' text ⟨n⟩ ne).byteIdx < Source.Model.bound ∧ finalState = state ∧
      result = .tagged (_root_.String.next' text ⟨n⟩ ne).byteIdx

set_option linter.deprecated false in
/-- These calls are calls of `String.next'`. -/
theorem NextAt.within : NextAt.Within (.calls _root_.String.next') := by
  rintro _ _ _ _ - ⟨a, o, _, _, _, _, text, n, p, rfl, found, payload, rfl, -, before, small, -,
    rfl⟩
  exact ⟨text, _, _, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩, ⟨n⟩, _, _, rfl, .inl rfl, before, p,
    _, rfl, rfl, Source.Model.NatRep.small small⟩

set_option linter.deprecated false in
/-- The deprecated `String.next'` has the C function and the value of `String.Pos.Raw.next'`. -/
@[inline_row _root_.String.next']
theorem oldNextFast_refines : Refines (.of _ NextAt NextAt.within) Objects nextFast :=
  rawNextFast_refines

end String

end CertiLean.Tactic.Header.Inline
