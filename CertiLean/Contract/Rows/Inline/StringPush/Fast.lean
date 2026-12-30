/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.StringPush.Write
public import CertiLean.Contract.Rows.Inline.StringPush.Code

/-!
# In-place execution of the inline writer
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.StringPush

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType Expr Statement noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline ObjectBody

local notation "cName" => LP64ClightContext.sourceIdentifier
open CertiLean.Source.Claim (stringRep)
open Contract

variable {p : CheckedProgram} {rt : Runtime.Interface} {m out : Memory.State}
  {vars : Reader} {temps : TempEnvironment (clightModel p rt)} {c : UInt32} {b : Block}

/-- The pointer calculation adds the size first, then subtracts one byte. -/
theorem start_value (within : code.In p) {n : Nat}
    (obj : temps t2 = some (.pointer b Offset.zero))
    (sz : temps t3 = some (.long (UInt64.ofNat (n + 1)))) :
    HasValue p rt m vars temps start (.pointer b (UInt64.ofNat (stringDataOffset + n))) := by
  have base : HasValue p rt m vars temps
      (.cast (Shape.string.member "m_data" (.array char 0 noAttr) t2) bytePointer)
      (.pointer b (Offset.ofInt 32)) :=
    .cast (.table (.temporary obj)
      (within.offsets (String.field "m_data" 32) (by simp [code]))) fun _ => rfl
  refine .binary (.binary
    (v := .pointer b (UInt64.ofNat (stringDataOffset + (n + 1)))) base
      (.temporary sz) (fun _ => ?_)) (.int 1 _) (fun _ => ?_)
  · change some (Value.pointer b (FixedWord.add (UInt64.ofNat stringDataOffset)
      (FixedWord.mul (UInt64.ofNat 1) (UInt64.ofNat (n + 1))))) = _
    rw [Word64.mul_ofNat, Nat.one_mul, Word64.add_ofNat]
  · have sub : UInt64.ofNat (stringDataOffset + (n + 1)) - 1 = UInt64.ofNat (stringDataOffset + n) := by
      rw [← Nat.add_assoc, UInt64.ofNat_add]
      simp
    exact congrArg (fun w => some (Value.pointer b w)) sub

/-- The width stored in the unsigned temporary widens exactly when added to the size. -/
private theorem add_width (n width : Nat) (bound : width ≤ 4) (mem : Memory.State) :
    (clightModel p rt).binary .add (.long (UInt64.ofNat (n + 1))) size
      (.int width.toUInt32) uint32Type mem =
    some (.long (UInt64.ofNat (n + width + 1))) := by
  have wide : Word32.toLong .unsigned width.toUInt32 = UInt64.ofNat width := by
    apply UInt64.toNat_inj.mp
    simp [Word32.toLong, Nat.mod_eq_of_lt (show width < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show width < 2 ^ 64 by omega)]
  change some (Value.long (FixedWord.add (UInt64.ofNat (n + 1))
    (Word32.toLong .unsigned width.toUInt32))) = _
  rw [wide, Word64.add_ofNat, Nat.add_right_comm]
  rfl

/-- The NUL is not counted in the increment. It remains included in
the size field. The length field counts one more character. -/
private theorem terminate_updates (within : code.In p)
    {n len width : Nat} {ended sized : Memory.State}
    (live : m.validBlock b)
    (lenWord : m.load .int64 b 24 = some (.long (UInt64.ofNat len)))
    (short : width ≤ 4) (fits : stringDataOffset + (n + width) < 2 ^ 64)
    (last : m.store .int8Unsigned b (stringDataOffset + (n + width) : Nat) (.int 0) = some ended)
    (sizeWord : ended.store .int64 b 8 (.long (UInt64.ofNat (n + width + 1))) = some sized)
    (lenStore : sized.store .int64 b 24 (.long (UInt64.ofNat (len + 1))) = some out)
    (arg : vars (cName "s") object = some (.pointer b Offset.zero))
    (obj : temps t2 = some (.pointer b Offset.zero))
    (sz : temps t3 = some (.long (UInt64.ofNat (n + 1))))
    (ptr : temps t4 = some (.pointer b (UInt64.ofNat (stringDataOffset + n))))
    (w : temps t5 = some (.int width.toUInt32)) :
    BodyUpdates p rt push out (.pointer b Offset.zero) terminate [cold] m vars temps := by
  have valid := valid_of_store last live
  have loaded : sized.load .int64 b 24 = some (.long (UInt64.ofNat len)) := by
    rw [Memory.State.load_store_other_same_block sizeWord (by decide),
      Memory.State.load_store_other_same_block last (by
        right; simp only [Memory.chunkSize, stringDataOffset, Int.ofNat_eq_natCast]; omega), lenWord]
  have pos := UInt64.toNat_ofNat_of_lt' (show stringDataOffset + n < 2 ^ 64 by omega)
  have place := destination (p := p) (rt := rt) (vars := vars) (m := m)
    (sg := .unsigned) (e := .tempVariable t5 uint32Type) (i := width) ptr (by omega)
    (by rw [pos]; omega) (.temporary w) rfl
  rw [pos, Nat.add_assoc] at place
  refine .sequence <| .store place live rfl (.int 0 _) (fun _ => rfl)
    (Memory.assignLocation_of_store (chunk := .int8Unsigned) rfl
      (UInt64.toNat_ofNat_of_lt' fits) last) <| .next <| .sequence <|
    .store (.field (.temporary obj)
      (within.offsets (String.field "m_size" 8) (by simp [code]))) valid rfl
      (.binary (.temporary sz) (.temporary w) (add_width n width short)) (fun _ => rfl)
      (Memory.assignLocation_of_store (chunk := .int64) (byte := 8) rfl (by decide) sizeWord) <|
      .next ?_
  have alive := valid_of_store sizeWord valid
  have offset := within.offsets (String.field "m_length" 24) (by simp [code])
  exact .sequence <| .store (.field (.temporary obj) offset) alive rfl
    (.binary (.field (.temporary obj) offset (chunk := .int64) (byte := 24) (by decide)
      rfl alive loaded) (.int 1 _) (size_add len)) (fun _ => rfl)
    (Memory.assignLocation_of_store (chunk := .int64) (byte := 24) rfl (by decide) lenStore) <|
    .next <| .return (.named arg) fun _ => rfl

/-- The block write in the contract is exactly the selected sequence of byte
stores. These stores leave the old length accessible for the increment. -/
private theorem write_room (within : code.In p) {text : String} {ch : Char}
    (live : m.validBlock b)
    (lenWord : m.load .int64 b 24 = some (.long (UInt64.ofNat text.length)))
    (fits : stringDataOffset + (text.utf8ByteSize + 4) < 2 ^ 64)
    (writes : PushWrites m out b text ch)
    (arg : vars (cName "s") object = some (.pointer b Offset.zero))
    (chr : vars (cName "c") uint32Type = some (.int ch.val))
    (obj : temps t2 = some (.pointer b Offset.zero))
    (sz : temps t3 = some (.long (UInt64.ofNat (text.utf8ByteSize + 1)))) :
    BodyUpdates p rt push out (.pointer b Offset.zero)
      (.sequence (.setTemp t4 start) (.sequence (emit thresholds) terminate))
      [cold] m vars temps := by
  obtain ⟨copied, ended, sized, copy, last, sizeWord, lengthWord⟩ := writes
  have valid := validBlock_of_frontier (Memory.State.nextBlock_storeBytes copy).symm live
  have len := (Memory.State.load_storeBytes_of_le copy (chunk := .int64) (readOffset := 24)
    (by simp [Memory.chunkSize, stringDataOffset]; omega)).trans lenWord
  obtain ⟨short, safe⟩ := safe_parts ch.val
  have pos := UInt64.toNat_ofNat_of_lt' (show stringDataOffset + text.utf8ByteSize < 2 ^ 64 by omega)
  rw [encoded] at copy
  rw [← length_parts] at last sizeWord
  refine .sequence <| .setTemp (start_value within obj sz) <| .next <|
    .sequence <| emit_updates (bs := thresholds) (out := copied) chr (ite_eq_left rfl)
    live (Nat.lt_of_le_of_lt short (by decide)) ?_ safe ?_ <| .next ?_
  · rw [pos, Nat.add_assoc]
    change _ + (_ + (parts ch.val).length) < _
    omega
  · rw [pos]
    exact copy
  · exact terminate_updates within valid len short (by omega) last sizeWord lengthWord arg
      (by simp [TempEnvironment.set, obj, show t2 ≠ t5 by decide +kernel,
        show t2 ≠ t4 by decide +kernel])
      (by simp [TempEnvironment.set, sz, show t3 ≠ t5 by decide +kernel,
        show t3 ≠ t4 by decide +kernel])
      (by simp [TempEnvironment.set, show t4 ≠ t5 by decide +kernel]) (ite_eq_left rfl)

/-- Strengthen containment of the string code to inclusion of the count helpers. -/
theorem count_helpers (within : code.In p) : isExclusive ⊆ p.input.definitions :=
  fun _ member => within.callee (.tail _ (.tail _ member))

/-- The unsigned comparison in the second guard, including the mixed-width addition.
The size includes the existing terminator. -/
theorem capacity_test (within : code.In p) {n : Nat} {cap : UInt64}
    (live : m.validBlock b) (fits : n + 4 < 2 ^ 64)
    (capacity : m.load .int64 b 16 = some (.long cap))
    (obj : temps t2 = some (.pointer b Offset.zero))
    (sz : temps t3 = some (.long (UInt64.ofNat n))) :
    HasValue p rt m vars temps
      (.binary .lessEqual (.binary .add (sizeTemp t3) (.constInt 4 signedIntType) size)
        (Shape.string.member "m_capacity" size t2) signedIntType)
      (Scalar.valueOfBool (decide (n + 4 ≤ cap.toNat))) := by
  have add (later : Memory.State) :
      (clightModel p rt).binary .add (.long (UInt64.ofNat n)) size
        (.int 4) signedIntType later = some (.long (UInt64.ofNat (n + 4))) :=
    congrArg (fun w => some (Value.long w))
      (show UInt64.ofNat n + 4 = UInt64.ofNat (n + 4) by rw [UInt64.ofNat_add]; rfl)
  exact .binary (.binary (.temporary sz) (.int 4 _) add)
    (.field (.temporary obj) (within.offsets (String.field "m_capacity" 16)
      (by simp [code])) (chunk := .int64) (byte := 16) (by decide) rfl live capacity)
    fun _ => by
      show some (Scalar.valueOfBool (decide ((UInt64.ofNat (n + 4)).toNat ≤ cap.toNat))) = _
      rw [UInt64.toNat_ofNat_of_lt' fits]

/-- In-place execution needs no runtime hypothesis beyond the inline definitions.
In particular the proof never calls the allocating implementation. -/
theorem fast_updates (within : code.In p) {text : String} {ch : Char} {cap : UInt64}
    (live : m.validBlock b)
    (held : stringRep.holds m text (.pointer b Offset.zero))
    (one : m.load .int32 b 0 = some (.int Word32.one))
    (capacity : m.load .int64 b 16 = some (.long cap))
    (limit : stringDataOffset + cap.toNat < UInt64.size)
    (room : text.utf8ByteSize + 1 + 4 ≤ cap.toNat)
    (writes : PushWrites m out b text ch) :
    Updates p rt m push [.pointer b Offset.zero, .int ch.val] out (.pointer b Offset.zero) := by
  obtain ⟨_, eq, -, -, sz, -, len, -⟩ := held
  cases eq
  have bound : text.utf8ByteSize + 1 + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt room cap.toNat_lt
  refine .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .call ⟨within.nodup, (count_helpers within) (.tail _ (.tail _ (.head _))),
        by decide +kernel⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      (isExclusive_reads within.nodup (count_helpers within) (within.offsets _ (.head _))
        live one) <| .next <| .sequence <|
    .ifThenElse true (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .call ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) (Shape.string.cast_reads b _) <|
    .next <| .sequence <| .setTemp (.field (.temporary (ite_eq_left rfl))
      (within.offsets (String.field "m_size" 8) (by simp [code]))
      (chunk := .int64) (byte := 8) (by decide) rfl live sz) <| .next <|
    .ifThenElse true (capacity_test within live bound capacity ?_ (ite_eq_left rfl))
      (fun _ => by rw [decide_eq_true room]; rfl) <|
    write_room within live len (by unfold UInt64.size at limit; omega) writes ?_ ?_ ?_ (ite_eq_left rfl)
  all_goals first | rfl | simp [TempEnvironment.set, show t2 ≠ t3 by decide +kernel]

end CertiLean.Tactic.Header.Inline.StringPush
