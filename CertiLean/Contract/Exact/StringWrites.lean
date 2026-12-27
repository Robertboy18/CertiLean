/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Counts
public import CertiLean.Contract.String.Append
public import CertiLean.Contract.String.Push
public import CertiLean.Contract.String.Set

/-!
# The contracts of the string writes have one outcome

`lean_string_append`, `lean_string_push` and `lean_string_utf8_set`.

* The copy of a shared string leaves one memory (`StringCopies.functional`), and no string is both copied and written in
  place.
* The contract of the push has two ways to grow a string with one reference: the one of the source, which copies the
  text and frees the old block, and the one of the C code. They leave the same memory (`StringPush.grow_eq`). To compare
  them, `SameBut` says that two memories differ in some cells of one block only.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (taggedWord_injective stringRep stringObjectRep stringRep_object)
open CertiLean.Runtime (stringRuntimeBytes stringRuntimeBytes_length)

variable {args : List Value} {m out out' : Memory.State} {v v' : Value} {block : Block}

/-! ## The copy -/

theorem StringStorage.functional {capacity length : Nat} {cells : List Memory.MemValue}
    (first : StringStorage m out capacity length cells) (second : StringStorage m out' capacity length cells) :
    out = out' := by
  obtain ⟨a, c, h, s, k, l, ma, mc, mh, ms, mk, ml, mb⟩ := first
  obtain ⟨a', c', h', s', k', l', ma', mc', mh', ms', mk', ml', mb'⟩ := second
  obtain rfl := Option.some.inj (ma.symm.trans ma')
  obtain rfl := Option.some.inj (mc.symm.trans mc')
  obtain rfl := Option.some.inj (mh.symm.trans mh')
  obtain rfl := Option.some.inj (ms.symm.trans ms')
  obtain rfl := Option.some.inj (mk.symm.trans mk')
  obtain rfl := Option.some.inj (ml.symm.trans ml')
  exact Option.some.inj (mb.symm.trans mb')

/-- A drop that keeps the object is not that of the last shared reference. -/
theorem KeptDrop.not_last (drop : KeptDrop m block out) (last : DecRef.CountAt m block Offset.zero (-1)) :
    False := by
  obtain ⟨rc, rc', count, dropped, -⟩ := drop
  obtain rfl := count.unique last
  rw [CertiLean.Runtime.RcModel.decRef_neg_one] at dropped
  cases dropped

theorem GiveUpString.functional {exclusive : Bool} (first : GiveUpString exclusive block m out)
    (second : GiveUpString exclusive block m out') : out = out' := by
  cases exclusive with
  | true =>
    have first : RefCountRuntimeLayer.SizedBlock .string m block ∧ m.mallocFree block = some out := first
    have second : RefCountRuntimeLayer.SizedBlock .string m block ∧ m.mallocFree block = some out' := second
    exact Option.some.inj (first.2.symm.trans second.2)
  | false =>
    have first : KeptDrop m block out ∨ (DecRef.CountAt m block Offset.zero (-1) ∧
      RefCountRuntimeLayer.SizedBlock .string m block ∧ m.mallocFree block = some out) := first
    have second : KeptDrop m block out' ∨ (DecRef.CountAt m block Offset.zero (-1) ∧
      RefCountRuntimeLayer.SizedBlock .string m block ∧ m.mallocFree block = some out') := second
    rcases first with first | ⟨last, -, freed⟩
    · rcases second with second | ⟨last, -, -⟩
      · exact KeptDrop.functional first second
      · exact (KeptDrop.not_last first last).elim
    · rcases second with second | ⟨-, -, freed'⟩
      · exact (KeptDrop.not_last second last).elim
      · exact Option.some.inj (freed.symm.trans freed')

theorem StringCopies.functional {exclusive : Bool} {capacity : Nat} {text : String}
    (first : StringCopies exclusive block capacity text m out)
    (second : StringCopies exclusive block capacity text m out') : out = out' := by
  obtain ⟨-, -, -, -, -, allocated, made, gave⟩ := first
  obtain ⟨-, -, -, -, -, allocated', made', gave'⟩ := second
  obtain rfl := made.functional made'
  exact gave.functional gave'

theorem StringAfterCopy.det {op : StringCopyRule} {write : List Value → Memory.State → Value → Memory.State → Prop}
    (one : Det write) : Det (StringAfterCopy op write) := by
  intro args m v v' out out' first second
  obtain ⟨b, rest, text, old, exclusive, copy, rfl, capacity, -, copies, call⟩ := first
  obtain ⟨b', rest', text', old', exclusive', copy', same, capacity', -, copies', call'⟩ := second
  obtain ⟨rfl, rfl⟩ : b = b' ∧ rest = rest' := by simpa using same
  obtain rfl : old = old' := Value.long.inj (Option.some.inj (capacity.symm.trans capacity'))
  obtain rfl := stringObjectRep.functional _ _ _ _ copies.2.1 copies'.2.1
  obtain rfl : exclusive = exclusive' := Bool.eq_iff_iff.mpr (copies.2.2.1.symm.trans copies'.2.2.1)
  obtain rfl := copies.functional copies'
  exact one call call'

/-! ## Two memories that differ in some cells of one block -/

/-- The memories have the same blocks and permissions, and the same cells outside the offsets `places` of the
block. -/
structure SameBut (block : Block) (places : Int → Prop) (left right : Memory.State) : Prop where
  next : left.nextBlock = right.nextBlock
  current : left.currentPermission = right.currentPermission
  maximum : left.maximumPermission = right.maximumPermission
  cells : ∀ b offset, (b = block → ¬ places offset) → left.contents b offset = right.contents b offset

namespace SameBut

variable {places places' : Int → Prop} {left right left' right' : Memory.State}

theorem refl : SameBut block places m m := ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem mono (same : SameBut block places left right) (le : ∀ offset, places offset → places' offset) :
    SameBut block places' left right :=
  ⟨same.next, same.current, same.maximum, fun b offset away =>
    same.cells b offset fun eq held => away eq (le _ held)⟩

theorem eq (same : SameBut block (fun _ => False) left right) : left = right := by
  have contents : left.contents = right.contents :=
    funext fun b => funext fun offset => same.cells b offset fun _ => id
  obtain ⟨next, current, maximum, -⟩ := same
  rcases left with ⟨c, p, x, n⟩
  rcases right with ⟨c', p', x', n'⟩
  have : c = c' := contents
  have : p = p' := current
  have : x = x' := maximum
  have : n = n' := next
  subst_vars
  rfl

/-- The same cells written into both memories: they agree there afterwards. -/
theorem write (same : SameBut block places left right) (b : Block) (offset : Int) (cells : List Memory.MemValue) :
    SameBut block (fun q => places q ∧ ¬ (b = block ∧ offset ≤ q ∧ q < offset + (cells.length : Int)))
      { left with contents := Memory.updateBlock left.contents b (Memory.setCells cells offset (left.contents b)) }
      { right with contents :=
          Memory.updateBlock right.contents b (Memory.setCells cells offset (right.contents b)) } := by
  refine ⟨same.next, same.current, same.maximum, fun c q away => ?_⟩
  by_cases here : c = b
  · subst here
    simp only [Memory.updateBlock, ↓reduceIte]
    by_cases inside : offset ≤ q ∧ q < offset + (cells.length : Int)
    · obtain ⟨index, rfl⟩ : ∃ index : Nat, q = offset + index := ⟨(q - offset).toNat, by omega⟩
      have below : index < cells.length := by omega
      rw [Memory.setCells_inside _ _ _ _ below, Memory.setCells_inside _ _ _ _ below]
    · have outside : left.contents c q = right.contents c q :=
        same.cells c q fun eq held => away eq ⟨held, fun found => inside found.2⟩
      by_cases before : q < offset
      · rw [Memory.setCells_of_lt _ _ before, Memory.setCells_of_lt _ _ before, outside]
      · have after : offset + Int.ofNat cells.length ≤ q := by
          simp only [Int.ofNat_eq_natCast]
          omega
        rw [Memory.setCells_of_ge _ _ after, Memory.setCells_of_ge _ _ after, outside]
  · simp only [Memory.updateBlock, here, ↓reduceIte]
    exact same.cells c q fun eq held => away eq ⟨held, fun found => here (eq.trans found.1.symm)⟩

theorem storeBytes (same : SameBut block places left right) {b : Block} {offset : Int}
    {cells : List Memory.MemValue} (first : left.storeBytes b offset cells = some left')
    (second : right.storeBytes b offset cells = some right') : SameBut block places left' right' := by
  obtain rfl := Memory.State.eq_of_storeBytes first
  obtain rfl := Memory.State.eq_of_storeBytes second
  exact (same.write b offset cells).mono fun _ held => held.1

theorem store (same : SameBut block places left right) {chunk : Clight.MemoryChunk} {b : Block} {offset : Int}
    {value : Value} (first : left.store chunk b offset value = some left')
    (second : right.store chunk b offset value = some right') :
    SameBut block
      (fun q => places q ∧ ¬ (b = block ∧ offset ≤ q ∧ q < offset + (Memory.chunkSize chunk : Int))) left' right' := by
  obtain rfl := Memory.State.eq_of_store first
  obtain rfl := Memory.State.eq_of_store second
  exact (same.write b offset (Memory.encode chunk value)).mono fun q held =>
    ⟨held.1, fun found => held.2 ⟨found.1, found.2.1, by rw [Memory.encode_length]; exact found.2.2⟩⟩

/-- A store that only the second memory makes, inside the offsets where the memories may differ. -/
theorem store_right (same : SameBut block places left right) {chunk : Clight.MemoryChunk} {offset : Int}
    {value : Value} (within : ∀ q, offset ≤ q → q < offset + (Memory.chunkSize chunk : Int) → places q)
    (second : right.store chunk block offset value = some right') : SameBut block places left right' := by
  obtain rfl := Memory.State.eq_of_store second
  refine ⟨same.next, same.current, same.maximum, fun c q away => ?_⟩
  rw [same.cells c q away]
  by_cases here : c = block
  · subst here
    have outside : ¬ places q := away rfl
    simp only [Memory.updateBlock, ↓reduceIte]
    by_cases before : q < offset
    · exact (Memory.setCells_of_lt _ _ before).symm
    · refine (Memory.setCells_of_ge _ _ ?_).symm
      have past : ¬ q < offset + (Memory.chunkSize chunk : Int) := fun below =>
        outside (within q (by omega) below)
      rw [Memory.encode_length, Int.ofNat_eq_natCast]
      omega
  · simp only [Memory.updateBlock, here, ↓reduceIte]

/-- The free of another block in both memories. -/
theorem mallocFree (same : SameBut block places left right) {b : Block} (other : b ≠ block)
    (first : left.mallocFree b = some left') (second : right.mallocFree b = some right') :
    SameBut block places left' right' := by
  have agree : left.AgreesAt right b :=
    ⟨funext fun q => same.cells b q fun eq => absurd eq other, congrFun same.current b, congrFun same.maximum b⟩
  have load := agree.load .int64 (-8)
  obtain ⟨size, read, freed⟩ := Memory.State.mallocFree_eq_some first
  obtain ⟨size', read', freed'⟩ := Memory.State.mallocFree_eq_some second
  obtain rfl : size = size' := Value.long.inj (Option.some.inj (read.symm.trans (load.trans read')))
  simp only [Memory.State.free] at freed freed'
  split at freed
  · split at freed'
    · cases freed
      cases freed'
      exact ⟨same.next, by simp only [same.current], by simp only [same.maximum], same.cells⟩
    · cases freed'
  · cases freed

end SameBut

/-! ## The push -/

/-- The cells of a string object are its bytes and the terminator. -/
theorem stringRep_cells {text : String} (held : stringRep.holds m text (.pointer block Offset.zero)) :
    m.loadBytes block (stringDataOffset : Int) ((text.utf8ByteSize + 1 : Nat) : Int) =
      some (Memory.injectBytes (stringRuntimeBytes text)) := by
  obtain ⟨_, same, -, -, -, -, -, data, last⟩ := held
  cases same
  have terminator : m.loadBytes block ((stringDataOffset : Int) + (text.utf8ByteSize : Int)) ((1 : Nat) : Int) =
      some [.byte 0] := by
    rw [Int.natCast_add] at last
    unfold Memory.State.load at last
    unfold Memory.State.loadBytes
    split at last
    · rename_i access
      have access : (m.rangePermission .current block ((stringDataOffset : Int) + (text.utf8ByteSize : Int))
          ((stringDataOffset : Int) + (text.utf8ByteSize : Int) + ((1 : Nat) : Int)) .readable &&
            Memory.aligned .int8Unsigned ((stringDataOffset : Int) + (text.utf8ByteSize : Int))) = true := access
      rw [ite_eq_left (Bool.and_eq_true_iff.mp access).1]
      have decoded : Memory.decode .int8Unsigned
          [m.contents block ((stringDataOffset : Int) + (text.utf8ByteSize : Int))] = .int 0 := Option.some.inj last
      show some [m.contents block ((stringDataOffset : Int) + (text.utf8ByteSize : Int))] = some [.byte 0]
      generalize m.contents block ((stringDataOffset : Int) + (text.utf8ByteSize : Int)) = cell at decoded ⊢
      cases cell with
      | byte b =>
        rw [Memory.decode_byte] at decoded
        have zero : b.toUInt32 = (0 : UInt8).toUInt32 := Value.int.inj decoded
        rw [UInt8.toUInt32_inj.mp zero]
      | undefined => cases decoded
      | fragment => cases decoded
    · cases last
  rw [Memory.State.loadBytes_append data terminator]
  simp [Memory.injectBytes, stringRuntimeBytes, String.toUTF8]

/-- The four writes of a push into the room. -/
def PushWrites (mem out : Memory.State) (dst : Block) (s : String) (c : Char) : Prop :=
  ∃ copied ended sized,
    mem.storeBytes dst ((stringDataOffset + s.utf8ByteSize : Nat) : Int)
      (Memory.injectBytes (String.singleton c).toUTF8.data.toList) = some copied ∧
    copied.store .int8Unsigned dst
      ((stringDataOffset + (s.utf8ByteSize + (String.singleton c).utf8ByteSize) : Nat) : Int) (.int 0) = some ended ∧
    ended.store .int64 dst 8
      (.long (UInt64.ofNat (s.utf8ByteSize + (String.singleton c).utf8ByteSize + 1))) = some sized ∧
    sized.store .int64 dst 24 (.long (UInt64.ofNat (s.length + 1))) = some out

theorem stringPushMemory_eq_some {s : String} {c : Char} {cap : UInt64} {dst : Block}
    (run : stringPushMemory m block s c cap = some (dst, out)) :
    ∃ mem, pushRoom m block (s.utf8ByteSize + 1) cap.toNat = some (dst, mem) ∧ PushWrites mem out dst s c := by
  unfold stringPushMemory at run
  obtain ⟨⟨d, mem⟩, prepared, run⟩ := Option.bind_eq_some_iff.mp run
  simp only [bind, Option.bind_eq_some_iff] at run
  obtain ⟨copied, copy, ended, last, sized, size, final, len, ret⟩ := run
  cases ret
  exact ⟨mem, prepared, copied, ended, sized, copy, last, size, len⟩

/-- **The two derivations of a push that grows an exclusive string reach the same memory.** Both follow
`string_ensure_capacity` (object.cpp:2102) and the write of the character. The second one stores the size and the
length of the old string into the new block first, as the C code does, and the push stores both again. -/
theorem StringPush.grow_eq (first : StringPush args m v out)
    (second : StringAfterCopy .push StringPush args m v' out') : v = v' ∧ out = out' := by
  obtain ⟨b, s, c, cap, dst, rfl, held, one, capacity, fits, run, rfl⟩ := first
  obtain ⟨b', rest, text, old, exclusive, copy, same, capacity', grows, copies, call⟩ := second
  obtain ⟨rfl, rfl⟩ : b = b' ∧ [Value.int c.val] = rest := by simpa using same
  obtain rfl : cap = old := Value.long.inj (Option.some.inj (capacity.symm.trans capacity'))
  obtain rfl := stringObjectRep.functional _ _ _ _ (stringRep_object held) copies.2.1
  obtain rfl : exclusive = true := copies.2.2.1.mp (countAt_one one)
  have cold : ¬ s.utf8ByteSize + 1 + 4 ≤ cap.toNat := by
    have small : cap.toNat < s.utf8ByteSize + 1 + 4 := grows rfl
    omega
  obtain ⟨valid, -, -, room, below, allocated, made, -, freed⟩ := copies
  have big : StringCopyRule.capacity .push true (s.utf8ByteSize + 1) cap.toNat =
      cap.toNat + (s.utf8ByteSize + 1) + 5 := rfl
  rw [big] at room below made
  have other : b ≠ m.nextBlock := by
    rintro rfl
    exact Nat.lt_irrefl _ valid
  -- The first derivation.
  obtain ⟨mem, prepared, writes⟩ := stringPushMemory_eq_some run
  unfold pushRoom at prepared
  rw [ite_eq_right cold] at prepared
  simp only [bind, Option.bind_eq_some_iff] at prepared
  obtain ⟨_, -, _, -, cells, loaded, a, ma, x, mx, y, my, z, mz, filled, fill, gone, free, ret⟩ := prepared
  cases ret
  obtain rfl := Option.some.inj (loaded.symm.trans (stringRep_cells held))
  -- The second derivation: the copy is the string object, with room for the character.
  have agrees := Memory.State.mallocFree_agreesAt_of_ne other.symm freed
  obtain ⟨-, spaceRead, copyHeld⟩ := made.read room below
  have copyHeld : stringRep.holds copy s (.pointer m.nextBlock Offset.zero) := by
    obtain ⟨_, eq, small, header, size, ⟨cap', read, enough⟩, len, data, last⟩ := copyHeld
    cases eq
    exact ⟨_, rfl, small, (agrees.load _ _).symm.trans header, (agrees.load _ _).symm.trans size,
      ⟨cap', (agrees.load _ _).symm.trans read, enough⟩, (agrees.load _ _).symm.trans len,
      (agrees.loadBytes _ _).symm.trans data, (agrees.load _ _).symm.trans last⟩
  obtain ⟨b₂, s₂, c₂, cap₂, dst₂, same₂, held₂, -, capacity₂, -, run₂, rfl⟩ := call
  obtain ⟨rfl, sameChar⟩ : m.nextBlock = b₂ ∧ c.val = c₂.val := by simpa using same₂
  obtain rfl := Char.ext sameChar
  obtain rfl := stringRep.functional _ _ _ _ copyHeld held₂
  obtain rfl : UInt64.ofNat (cap.toNat + (s.utf8ByteSize + 1) + 5) = cap₂ :=
    Value.long.inj (Option.some.inj
      ((spaceRead.symm.trans (agrees.load .int64 16)).trans capacity₂))
  obtain ⟨mem₂, prepared₂, writes₂⟩ := stringPushMemory_eq_some run₂
  have warm : s.utf8ByteSize + 1 + 4 ≤ (UInt64.ofNat (cap.toNat + (s.utf8ByteSize + 1) + 5)).toNat := by
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    omega
  unfold pushRoom at prepared₂
  rw [ite_eq_left warm] at prepared₂
  cases prepared₂
  -- Side by side.
  obtain ⟨a', x', y', s', z', l', ma', mx', my', ms', mz', ml', fill'⟩ := made
  have sizes : ((stringDataOffset + (cap.toNat + (s.utf8ByteSize + 1) + 5) : Nat) : Int) =
      32 + ((cap.toNat + (s.utf8ByteSize + 1) + 5 : Nat) : Int) := by
    unfold stringDataOffset
    omega
  rw [sizes] at ma
  obtain rfl := Option.some.inj (ma.symm.trans ma')
  obtain rfl := Option.some.inj (mx.symm.trans mx')
  obtain rfl := Option.some.inj (my.symm.trans my')
  have width : (Memory.chunkSize .int64 : Int) = 8 := rfl
  have start : SameBut m.nextBlock (fun q => (8 ≤ q ∧ q < 16) ∨ (24 ≤ q ∧ q < 32)) y s' :=
    SameBut.refl.store_right (fun q low high => .inl ⟨low, by rw [width] at high; omega⟩) ms'
  have capacities : SameBut m.nextBlock (fun q => (8 ≤ q ∧ q < 16) ∨ (24 ≤ q ∧ q < 32)) z z' :=
    (start.store mz mz').mono fun _ held => held.1
  have lengths : SameBut m.nextBlock (fun q => (8 ≤ q ∧ q < 16) ∨ (24 ≤ q ∧ q < 32)) z l' :=
    capacities.store_right (fun q low high => .inr ⟨low, by rw [width] at high; omega⟩) ml'
  have before := (lengths.storeBytes fill fill').mallocFree other free freed
  obtain ⟨copied, ended, sized, copy₁, last₁, size₁, len₁⟩ := writes
  obtain ⟨copied', ended', sized', copy₂, last₂, size₂, len₂⟩ := writes₂
  have after := (((before.storeBytes copy₁ copy₂).store last₁ last₂).store size₁ size₂).store len₁ len₂
  have equal : SameBut m.nextBlock (fun _ => False) out out' := after.mono fun q held => by
    obtain ⟨⟨⟨places, -⟩, notSize⟩, notLength⟩ := held
    rw [width] at notSize notLength
    rcases places with ⟨low, high⟩ | ⟨low, high⟩
    · exact notSize ⟨rfl, low, by omega⟩
    · exact notLength ⟨rfl, low, by omega⟩
  exact ⟨rfl, equal.eq⟩

theorem StringPush.counted_det : Det StringPush.counted := by
  intro args m v v' out out' first second
  rcases first with first | first
  · rcases second with second | second
    · exact first.det second
    · exact first.grow_eq second
  · rcases second with second | second
    · have same := second.grow_eq first
      exact ⟨same.1.symm, same.2.symm⟩
    · exact StringAfterCopy.det (fun _ _ _ _ _ _ first second => first.det second) first second

instance : stringPushEntry.Exact := .of_one fun first second => StringPush.counted_det first second

/-! ## The append -/

theorem StringAppendAt.det {suffix : CertiLean.Source.Claim.MemRep String} : Det (StringAppendAt suffix) := by
  intro args m v v' out out' first second
  obtain ⟨target, source, left, right, capacity, rfl, -, heldLeft, heldRight, -, -, -, -, run, rfl⟩ := first
  obtain ⟨target', source', left', right', capacity', same, -, heldLeft', heldRight', -, -, -, -, run', rfl⟩ :=
    second
  obtain ⟨rfl, rfl⟩ : target = target' ∧ source = source' := by simpa using same
  obtain rfl := stringRep.functional _ _ _ _ heldLeft heldLeft'
  obtain rfl := suffix.functional _ _ _ _ heldRight heldRight'
  exact ⟨rfl, Option.some.inj (run.symm.trans run')⟩

/-- An append in place has room for the suffix, and an exclusive string is copied only when it has none. -/
theorem StringAppendAt.not_copied {text : String} {write : List Value → Memory.State → Value → Memory.State → Prop}
    {target source : Block} (direct : StringAppendAt stringObjectRep args m v out)
    (same : args = [.pointer target Offset.zero, .pointer source Offset.zero])
    (held : stringObjectRep.holds m text (.pointer source Offset.zero))
    (call : StringAfterCopy (.append text.utf8ByteSize) write args m v' out') : False := by
  obtain ⟨target', source', left, right, capacity, rfl, -, heldLeft, heldRight, one, read, room, -, -, -⟩ := direct
  obtain ⟨rfl, rfl⟩ : target' = target ∧ source' = source := by simpa using same
  obtain rfl := stringObjectRep.functional _ _ _ _ heldRight held
  obtain ⟨b, rest, text, old, exclusive, copy, same, read', grows, copies, -⟩ := call
  obtain ⟨rfl, -⟩ : target' = b ∧ [Value.pointer source' Offset.zero] = rest := by simpa using same
  obtain rfl : capacity = old := Value.long.inj (Option.some.inj (read.symm.trans read'))
  obtain rfl := stringObjectRep.functional _ _ _ _ (stringRep_object heldLeft) copies.2.1
  have small : capacity.toNat < left.utf8ByteSize + 1 + right.utf8ByteSize :=
    grows (copies.2.2.1.mp (countAt_one one))
  omega

theorem StringAppend.det : Det StringAppend := by
  intro args m v v' out out' first second
  rcases first with first | ⟨target, source, right, rfl, -, held, first⟩
  · rcases second with second | ⟨target, source, right, same, -, held, second⟩
    · exact StringAppendAt.det first second
    · exact (first.not_copied same held second).elim
  · rcases second with second | ⟨target', source', right', same, -, held', second⟩
    · exact (second.not_copied rfl held first).elim
    · obtain ⟨rfl, rfl⟩ : target = target' ∧ source = source' := by simpa using same
      obtain rfl := stringObjectRep.functional _ _ _ _ held held'
      exact StringAfterCopy.det StringAppendAt.det first second

instance : stringAppendEntry.Exact := .of_one fun first second => StringAppend.det first second

/-! ## The write of a character at a position -/

theorem StringUtf8Set.det : Det StringUtf8Set := by
  intro args m v v' out out' first second
  obtain ⟨x, text, n, c, rfl, held, small, rfl, effect⟩ := first
  obtain ⟨x', text', n', c', same, held', small', rfl, effect'⟩ := second
  obtain ⟨rfl, sameIndex, sameChar⟩ : v = v' ∧ taggedWord n = taggedWord n' ∧ c.val = c'.val := by
    simpa using same
  obtain rfl := taggedWord_injective small small' sameIndex
  obtain rfl := Char.ext sameChar
  obtain rfl := stringRep.functional _ _ _ _ held held'
  refine ⟨rfl, ?_⟩
  rcases effect with ⟨past, rfl⟩ | ⟨b, _, rfl, -, inside, -, -, -, stored⟩
  · rcases effect' with ⟨-, rfl⟩ | ⟨_, _, -, -, inside, -⟩
    · rfl
    · omega
  · rcases effect' with ⟨past, -⟩ | ⟨b', _, same, -, -, -, -, -, stored'⟩
    · omega
    · cases same
      exact Option.some.inj (stored.symm.trans stored')

theorem SetUnicode.functional {text : String} {p : text.Pos} {hp : p ≠ text.endPos} {c : Char}
    (first : SetUnicode m out block text p hp c v) (second : SetUnicode m out' block text p hp c v') :
    v = v' ∧ out = out' := by
  obtain ⟨-, exclusive, released, one, gave, rfl, made⟩ := first
  obtain ⟨-, exclusive', released', one', gave', rfl, made'⟩ := second
  obtain rfl : exclusive = exclusive' := Bool.eq_iff_iff.mpr (one.symm.trans one')
  obtain rfl := gave.functional gave'
  exact ⟨rfl, made.functional made'⟩

/-- An ASCII byte of a string begins a character. -/
theorem isValid_of_ascii {text : String} {n : Nat} {b : UInt8} (below : n < text.utf8ByteSize)
    (byte : (stringRuntimeBytes text)[n]? = some b) (ascii : b.toNat < 128) :
    (⟨n⟩ : String.Pos.Raw).IsValid text ∧ (text.toByteArray[n]'(by simpa using below)) < 128 := by
  have inner : n < text.toByteArray.data.toList.length := by
    simpa [← String.size_toByteArray] using below
  have same : text.toByteArray[n]'(by simpa using below) = b := by
    rw [stringRuntimeBytes, List.getElem?_append_left inner, List.getElem?_eq_getElem inner] at byte
    exact Option.some.inj byte
  have small : b < 128 := UInt8.lt_iff_toNat_lt.mpr ascii
  have clear : b &&& 0x80 = 0 := by
    refine UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => ?_)
    rw [UInt8.toNat_and, Nat.testBit_and, show (0x80 : UInt8).toNat = 2 ^ 7 from rfl, Nat.testBit_two_pow,
      show (0 : UInt8).toNat = 0 from rfl, Nat.zero_testBit]
    by_cases high : 7 = i
    · subst high
      rw [Nat.testBit_lt_two_pow (i := 7) ascii, Bool.false_and]
    · simp [high]
  have first : (text.toByteArray[n]'(by simpa using below)).IsUTF8FirstByte := by
    rw [same]
    exact Or.inl clear
  refine ⟨String.Pos.Raw.isValid_iff_isUTF8FirstByte.mpr (.inr ⟨?_, ?_⟩), ?_⟩
  · simpa [String.Pos.Raw.lt_iff] using below
  · exact first
  · rw [same]
    exact small

/-- A write in place and any other call with the same arguments. -/
theorem StringUtf8Set.counted_eq (first : StringUtf8Set args m v out)
    (second : StringUtf8Set.counted args m v' out') : v = v' ∧ out = out' := by
  rcases second with second | ⟨b, text', i, c', same, held', call⟩
  · exact StringUtf8Set.det first second
  obtain ⟨x, text, n, c, rfl, held, small, rfl, effect⟩ := first
  obtain ⟨rfl, rfl, sameChar⟩ : v = .pointer b Offset.zero ∧ Value.long (taggedWord n) = i ∧ c.val = c'.val := by
    simpa using same
  obtain rfl := Char.ext sameChar
  obtain rfl := stringObjectRep.functional _ _ _ _ (stringRep_object held) held'
  rcases call with ⟨⟨_, none⟩, -⟩ | ⟨n', sameIndex, small', call⟩
  · cases none
  obtain rfl := taggedWord_injective small small' (Value.long.inj sameIndex)
  rcases effect with ⟨past, rfl⟩ | ⟨b', byte, sameBlock, one, inside, read, ascii, smallChar, -⟩
  · have no : ¬ (n < text.utf8ByteSize ∧ (⟨n⟩ : String.Pos.Raw).IsValid text) := fun h => absurd h.1 (by omega)
    rw [dite_eq_right no] at call
    exact ⟨call.1.symm, call.2.symm⟩
  · cases sameBlock
    have ⟨valid, asciiByte⟩ := isValid_of_ascii inside read ascii
    have both : n < text.utf8ByteSize ∧ (⟨n⟩ : String.Pos.Raw).IsValid text := ⟨inside, valid⟩
    have ascii : (text.toByteArray[n]'(by simpa using both.1)) < 128 ∧ c.val < 128 :=
      ⟨asciiByte, UInt32.lt_iff_toNat_lt.mpr smallChar⟩
    rw [dite_eq_left both, ite_eq_left ascii] at call
    obtain ⟨b₂, rest, text₂, old, exclusive, copy, same₂, capacity, grows, copies, -⟩ := call
    obtain rfl : b = b₂ := by simpa using (List.cons.inj same₂).1
    obtain rfl := stringObjectRep.functional _ _ _ _ (stringRep_object held) copies.2.1
    have less : old.toNat < text.utf8ByteSize + 1 := grows (copies.2.2.1.mp (countAt_one one))
    obtain ⟨_, eq, -, -, -, ⟨cap, read', enough⟩, -⟩ := held
    cases eq
    obtain rfl : old = cap := Value.long.inj (Option.some.inj (capacity.symm.trans read'))
    omega

theorem StringUtf8Set.counted_det : Det StringUtf8Set.counted := by
  intro args m v v' out out' first second
  rcases first with first | first
  · exact first.counted_eq second
  rcases second with second | second
  · have same := second.counted_eq (.inr first)
    exact ⟨same.1.symm, same.2.symm⟩
  obtain ⟨b, text, i, c, rfl, held, call⟩ := first
  obtain ⟨b', text', i', c', same, held', call'⟩ := second
  obtain ⟨rfl, rfl, sameChar⟩ : b = b' ∧ i = i' ∧ c.val = c'.val := by simpa using same
  obtain rfl := Char.ext sameChar
  obtain rfl := stringObjectRep.functional _ _ _ _ held held'
  rcases call with ⟨⟨_, rfl⟩, rfl, rfl⟩ | ⟨n, rfl, small, call⟩
  · rcases call' with ⟨-, rfl, rfl⟩ | ⟨_, none, -⟩
    · exact ⟨rfl, rfl⟩
    · cases none
  · rcases call' with ⟨⟨_, none⟩, -⟩ | ⟨n', sameIndex, small', call'⟩
    · cases none
    obtain rfl := taggedWord_injective small small' (Value.long.inj sameIndex)
    split at call
    · rename_i h
      rw [dite_eq_left h] at call'
      split at call
      · rename_i ascii
        rw [ite_eq_left ascii] at call'
        exact StringAfterCopy.det StringUtf8Set.det call call'
      · rename_i ascii
        rw [ite_eq_right ascii] at call'
        exact call.functional call'
    · rename_i h
      rw [dite_eq_right h] at call'
      exact ⟨call.1.trans call'.1.symm, call.2.trans call'.2.symm⟩

instance : stringUtf8SetEntry.Exact := .of_one fun first second => StringUtf8Set.counted_det first second

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
