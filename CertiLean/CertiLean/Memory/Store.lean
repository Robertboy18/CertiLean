/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Memory

/-!
# Memory stores, allocation and freeing

For all agreeing memories (`CertiLean.Memory.Agrees`), at every chunk, block, offset, value and
bounds:
* encoding is ours (`encode_val_map`), and `setN` writes our cells (`cells_setN`);
* a store of ours that succeeds succeeds in CompCert4Lean with the translated value, and the
  memories after it agree (`store`); likewise for pointer stores (`storev`) and for stores of
  cells (`storebytes`);
* allocation preserves agreement and returns the same block (`alloc`);
* a free of ours that succeeds succeeds in CompCert4Lean, and the memories after it agree
  (`free`); likewise for sequences of frees (`free_list`) and for permission drops
  (`drop_perm`).
-/

namespace CertiLean.Memory

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Memory (State MemValue Permission PermissionKind
  setCells updateBlock updateOffset encode bytesOfNat injectBytes clearRange)
open CompCert4Lean.Common
open CompCert4Lean.Common.Memory
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat)
open Translate (ident)
open CertiLean.Values (val)

variable {memory : State} {m : Mem.mem}

/-! ## Encoding -/

/-- `zOfInt` is injective. -/
private theorem zOfInt_injective : Function.Injective zOfInt := fun a b h => by
  rw [← intOfZ_zOfInt a, ← intOfZ_zOfInt b, h]

/-- The unsigned value of the word of a bit vector is the vector's value. -/
private theorem unsigned_word {w : Nat} (b : BitVec w) :
    Integers.WordCore.unsigned (Words.word b) = Z.of_nat b.toNat := by
  rw [← zOfInt_intOfZ (Integers.WordCore.unsigned _), Words.intOfZ_unsigned, Words.val_word]
  rfl

/-- `Int.repr` of a natural number is the byte of its residue modulo `256`. -/
private theorem repr_byte (n : Nat) :
    Integers.Byte.repr (Z.of_nat n) = byte (UInt8.ofNat (n % 256)) := by
  have e : (UInt8.ofNat (n % 256)).toBitVec = BitVec.ofNat 8 n :=
    BitVec.eq_of_toNat_eq (by simp)
  show Integers.WordCore.repr 8 (Z.of_nat n) = Words.word (w := 8) (UInt8.ofNat (n % 256)).toBitVec
  rw [e, Words.word_ofNat]

/-- `Z.div` by `256` of a natural number is its quotient. -/
private theorem div_256 (n : Nat) :
    ZArith.BinInt.Z.div (Z.of_nat n) (Z.of_nat 256) = Z.of_nat (n / 256) := by
  apply intOfZ_injective
  unfold ZArith.BinInt.Z.div
  rw [intOfZ_zOfInt, Words.intOfZ_of_nat, Words.intOfZ_of_nat, Words.intOfZ_of_nat]
  show (if ((256 : Nat) : Int) = 0 then 0 else if 0 < ((256 : Nat) : Int) then
    Int.ediv (n : Int) ((256 : Nat) : Int) else _) = _
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  show (n : Int) / ((256 : Nat) : Int) = ((n / 256 : Nat) : Int)
  omega

/-- `bytes_of_int` of a natural number is our `bytesOfNat`, byte for byte, at every count. -/
private theorem bytes_of_int_eq : ∀ (k n : Nat),
    Memdata.bytes_of_int k (Z.of_nat n) = (bytesOfNat k n).map byte
  | 0, _ => rfl
  | k + 1, n => by
      show Integers.Byte.repr (Z.of_nat n) ::
          Memdata.bytes_of_int k (ZArith.BinInt.Z.div (Z.of_nat n) (Z.of_nat 256)) =
        byte (UInt8.ofNat (n % 256)) :: (bytesOfNat k (n / 256)).map byte
      rw [repr_byte, div_256, bytes_of_int_eq k (n / 256)]

/-- The cells of `k` encoded little-endian bytes of `n` are our cells of `bytesOfNat k n`. -/
private theorem inj_bytes_eq (k n : Nat) :
    Memdata.inj_bytes (Memdata.encode_int k (Z.of_nat n)) =
      (injectBytes (bytesOfNat k n)).map memval := by
  show (Memdata.bytes_of_int k (Z.of_nat n)).map Memdata.memval.Byte = _
  rw [bytes_of_int_eq, injectBytes, List.map_map, List.map_map]
  rfl

/-- The bits of the translated double are the translated 64-bit word. -/
private theorem to_bits_float (b : UInt64) :
    Floats.Float.to_bits (Translate.float b) = Translate.int64 b := by
  show Integers.WordCore.repr 64 (Z.of_nat (Words.word (w := 64) b.toBitVec).val) =
    Words.word (w := 64) b.toBitVec
  rw [Words.val_word]
  rfl

/-- The bits of the translated single are the translated 32-bit word. -/
private theorem to_bits_single (b : UInt32) :
    Floats.Float32.to_bits (Translate.single b) = Translate.int32 b := by
  show Integers.WordCore.repr 32 (Z.of_nat (Words.word (w := 32) b.toBitVec).val) =
    Words.word (w := 32) b.toBitVec
  rw [Words.val_word]
  rfl

/-- `encode_val` of the translated value is our `encode`, cell for cell, at every chunk and
value. -/
theorem encode_val_map (c : Clight.MemoryChunk) (v : Value) :
    Memdata.encode_val (Translate.chunk c) (val v) = (encode c v).map memval := by
  cases v <;> cases c
  case int.bool | int.int8Signed | int.int8Unsigned =>
    show Memdata.inj_bytes (Memdata.encode_int 1 (Integers.WordCore.unsigned
      (Words.word (w := 32) _))) = _
    rw [unsigned_word]
    exact inj_bytes_eq 1 _
  case int.int16Signed | int.int16Unsigned =>
    show Memdata.inj_bytes (Memdata.encode_int 2 (Integers.WordCore.unsigned
      (Words.word (w := 32) _))) = _
    rw [unsigned_word]
    exact inj_bytes_eq 2 _
  case int.int32 =>
    show Memdata.inj_bytes (Memdata.encode_int 4 (Integers.WordCore.unsigned
      (Words.word (w := 32) _))) = _
    rw [unsigned_word]
    exact inj_bytes_eq 4 _
  case long.int64 =>
    show Memdata.inj_bytes (Memdata.encode_int 8 (Integers.WordCore.unsigned
      (Words.word (w := 64) _))) = _
    rw [unsigned_word]
    exact inj_bytes_eq 8 _
  case single.float32 =>
    show Memdata.inj_bytes (Memdata.encode_int 4 (Integers.Int.unsigned
      (Floats.Float32.to_bits (Translate.single _)))) = _
    rw [to_bits_single]
    show Memdata.inj_bytes (Memdata.encode_int 4 (Integers.WordCore.unsigned
      (Words.word (w := 32) _))) = _
    rw [unsigned_word]
    exact inj_bytes_eq 4 _
  case float.float64 =>
    show Memdata.inj_bytes (Memdata.encode_int 8 (Integers.Int64.unsigned
      (Floats.Float.to_bits (Translate.float _)))) = _
    rw [to_bits_float]
    show Memdata.inj_bytes (Memdata.encode_int 8 (Integers.WordCore.unsigned
      (Words.word (w := 64) _))) = _
    rw [unsigned_word]
    exact inj_bytes_eq 8 _
  all_goals rfl

/-! ## Stores -/

/-- `ZMap.set` at offset `o` writes our cell at `o`. -/
private theorem cells_set {f : Int → MemValue} {c : ZMap.t Memdata.memval} (h : Cells f c)
    (o : Int) (x : MemValue) :
    Cells (updateOffset f o x) (ZMap.set (zOfInt o) (memval x) c) := by
  intro o'
  show _ = memval (if o' = o then x else f o')
  by_cases e : o' = o
  · subst e
    rw [ite_eq_left rfl]
    exact ZMap.gss_proof _ _ _ _
  · rw [ite_eq_right e]
    exact (ZMap.gso_proof _ _ _ _ _ (fun e' => e (zOfInt_injective e'))).trans (h o')

/-- `setN` writes our cells, at every list of cells and offset. -/
theorem cells_setN : ∀ (cells : List MemValue) (o : Int) {f : Int → MemValue}
    {c : ZMap.t Memdata.memval}, Cells f c →
      Cells (setCells cells o f) (Mem.setN (cells.map memval) (zOfInt o) c)
  | [], _, _, _, h => h
  | x :: cells, o, f, c, h => by
      show Cells (setCells cells (o + 1) (updateOffset f o x))
        (Mem.setN (cells.map memval) (ZArith.BinInt.Z.add (zOfInt o) (zOfInt 1))
          (ZMap.set (zOfInt o) (memval x) c))
      rw [Words.zOfInt_add]
      exact cells_setN cells (o + 1) (cells_set h o x)

/-- Writing the contents of block `b` writes ours, when the contents agree at every block. -/
private theorem contents_set {contents : Block → Int → MemValue}
    {mc : PMap.t (ZMap.t Memdata.memval)} (h : ∀ b, Cells (contents b) (PMap.get (ident b) mc))
    {b : Block} {f : Int → MemValue} {c : ZMap.t Memdata.memval} (hc : Cells f c)
    (b' : Block) :
    Cells (updateBlock contents b f b') (PMap.get (ident b') (PMap.set (ident b) c mc)) := by
  show Cells (if b' = b then f else contents b') _
  by_cases e : b' = b
  · subst e
    rw [ite_eq_left rfl, PMap.gss]
    exact hc
  · rw [ite_eq_right e, PMap.gso _ _ (fun e' => e (Values.ident_injective e'))]
    exact h b'

/-- A store of ours that succeeds succeeds in CompCert4Lean with the translated value, and the
memories after it agree, at every chunk, block, offset and value. -/
theorem store (h : Agrees memory m) {c : Clight.MemoryChunk} {b : Block} {o : Int} {v : Value}
    {memory' : State} (hs : memory.store c b o v = some memory') :
    ∃ m', Mem.store (Translate.chunk c) m (ident b) (zOfInt o) (val v) = some m' ∧
      Agrees memory' m' := by
  unfold State.store at hs
  by_cases hv : memory.validAccess c b o .writable = true
  · rw [ite_eq_left hv] at hs
    cases hs
    have hd := (decided (Mem.valid_access_dec m (Translate.chunk c) (ident b) (zOfInt o)
      .Writable)).mpr (valid_access h hv)
    unfold Mem.store
    rw [ite_eq_left hd]
    refine ⟨_, rfl, fun b' => ?_, h.access, h.nextblock⟩
    show Cells _ (PMap.get (ident b') (PMap.set (ident b)
      (Mem.setN (Memdata.encode_val (Translate.chunk c) (val v)) (zOfInt o)
        (PMap.get (ident b) m.mem_contents)) m.mem_contents))
    rw [encode_val_map]
    exact contents_set h.contents (cells_setN (encode c v) o (h.contents b)) b'
  · rw [ite_eq_right hv] at hs
    cases hs

/-- A pointer store of ours that succeeds is a `storev` of CompCert4Lean at the translated
pointer that succeeds, and the memories after it agree. -/
theorem storev (h : Agrees memory m) {c : Clight.MemoryChunk} {b : Block} {o : Offset}
    {v : Value} {memory' : State} (hs : memory.storePointer c b o v = some memory') :
    ∃ m', Mem.storev (Translate.chunk c) m (val (.pointer b o)) (val v) = some m' ∧
      Agrees memory' m' := by
  rw [State.storePointer_eq] at hs
  show ∃ m', Mem.store (Translate.chunk c) m (ident b)
    (Integers.Ptrofs.unsigned (Integers.Ptrofs.repr (Z.of_nat o.toNat))) (val v) = some m' ∧ _
  rw [Cast.unsigned_offset]
  exact store h hs

/-- A store of cells of ours that succeeds is a `storebytes` of the translated cells that
succeeds, and the memories after it agree, at every block, offset and list of cells. -/
theorem storebytes (h : Agrees memory m) {b : Block} {o : Int} {cells : List MemValue}
    {memory' : State} (hs : memory.storeBytes b o cells = some memory') :
    ∃ m', Mem.storebytes m (ident b) (zOfInt o) (cells.map memval) = some m' ∧
      Agrees memory' m' := by
  unfold State.storeBytes at hs
  by_cases hr : memory.rangePermission .current b o (o + Int.ofNat cells.length) .writable = true
  · rw [ite_eq_left hr] at hs
    cases hs
    have hd := (decided (Mem.range_perm_dec m (ident b) (zOfInt o)
      (ZArith.BinInt.Z.add (zOfInt o) (Z.of_nat (cells.map memval).length)) .Cur .Writable)).mpr
      (by
        rw [List.length_map]
        show Mem.range_perm m (ident b) (zOfInt o)
          (ZArith.BinInt.Z.add (zOfInt o) (zOfInt (Int.ofNat cells.length)))
          (kind .current) (permission .writable)
        rw [Words.zOfInt_add]
        exact (range_perm_iff h .current b o _ .writable).mpr hr)
    unfold Mem.storebytes
    rw [ite_eq_left hd]
    exact ⟨_, rfl, fun b' => contents_set h.contents (cells_setN cells o (h.contents b)) b',
      h.access, h.nextblock⟩
  · rw [ite_eq_right hr] at hs
    cases hs

/-! ## Allocation and freeing -/

/-- `inRange` of integers is the bounds test. -/
private theorem inRange_eq (lo hi o : Int) :
    (private% CompCert4Lean.Common.Memory.Mem.inRange) (zOfInt lo) (zOfInt hi) (zOfInt o) =
      decide (lo ≤ o ∧ o < hi) := by
  show ((if intOfZ (zOfInt lo) ≤ intOfZ (zOfInt o) then true else false) &&
    (if intOfZ (zOfInt o) < intOfZ (zOfInt hi) then true else false)) = _
  rw [intOfZ_zOfInt, intOfZ_zOfInt, intOfZ_zOfInt]
  by_cases h1 : lo ≤ o <;> by_cases h2 : o < hi <;> simp [h1, h2]

/-- Allocation preserves agreement and returns the same block, at every bounds. -/
theorem alloc (h : Agrees memory m) (lo hi : Int) :
    Agrees (memory.allocate lo hi).1 (Mem.alloc m (zOfInt lo) (zOfInt hi)).1 ∧
      (Mem.alloc m (zOfInt lo) (zOfInt hi)).2 = ident (memory.allocate lo hi).2 := by
  refine ⟨⟨fun b' => ?_, fun k b' o => ?_, ?_⟩, h.nextblock⟩
  · show Cells (updateBlock memory.contents memory.nextBlock (fun _ => .undefined) b')
      (PMap.get (ident b') (PMap.set m.nextblock (ZMap.init .Undef) m.mem_contents))
    rw [h.nextblock]
    exact contents_set h.contents (fun _ => rfl) b'
  · have hp : (memory.allocate lo hi).1.permissionAt k b' o =
        if b' = memory.nextBlock then (if lo ≤ o ∧ o < hi then some .freeable else none)
        else memory.permissionAt k b' o := by
      have hu : ∀ (map : Block → Int → Option Permission) (f : Int → Option Permission),
          updateBlock map memory.nextBlock f b' o =
            if b' = memory.nextBlock then f o else map b' o := by
        intro map f
        show (if b' = memory.nextBlock then f else map b') o = _
        by_cases e : b' = memory.nextBlock
        · rw [ite_eq_left e, ite_eq_left e]
        · rw [ite_eq_right e, ite_eq_right e]
      cases k
      · exact hu memory.maximumPermission
          (fun o => if lo ≤ o ∧ o < hi then some .freeable else none)
      · exact hu memory.currentPermission
          (fun o => if lo ≤ o ∧ o < hi then some .freeable else none)
    rw [hp]
    show PMap.get (ident b') (PMap.set m.nextblock (fun ofs _ =>
      if (private% CompCert4Lean.Common.Memory.Mem.inRange) (zOfInt lo) (zOfInt hi) ofs = true
      then some Memtype.permission.Freeable else none) m.mem_access) (zOfInt o) (kind k) = _
    rw [h.nextblock]
    by_cases e : b' = memory.nextBlock
    · subst e
      rw [PMap.gss, ite_eq_left rfl]
      show (if (private% CompCert4Lean.Common.Memory.Mem.inRange) (zOfInt lo) (zOfInt hi)
        (zOfInt o) = true then some Memtype.permission.Freeable else none) = _
      rw [inRange_eq]
      by_cases r : lo ≤ o ∧ o < hi
      · rw [ite_eq_left (decide_eq_true r), ite_eq_left r]
        rfl
      · rw [ite_eq_right (fun h' => r (of_decide_eq_true h')), ite_eq_right r]
        rfl
    · rw [PMap.gso _ _ (fun e' => e (Values.ident_injective e')), ite_eq_right e]
      exact h.access k b' o
  · show CompCert4Lean.Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.succ m.nextblock =
      ident (FrontendHelpers.positiveSucc memory.nextBlock)
    rw [h.nextblock, ident_succ]

/-- Setting the access of block `b` on `[lo, hi)` to `x` and keeping it elsewhere is ours set the
same way, at every bounds, kind, block and offset. -/
private theorem access_range (h : Agrees memory m) (b : Block) (lo hi : Int)
    (x : Option Permission) (k : PermissionKind) (b' : Block) (o : Int) :
    PMap.get (ident b') (PMap.set (ident b) (fun ofs k =>
      if (private% CompCert4Lean.Common.Memory.Mem.inRange) (zOfInt lo) (zOfInt hi) ofs = true
      then x.map permission else PMap.get (ident b) m.mem_access ofs k) m.mem_access)
        (zOfInt o) (kind k) =
      (if b' = b ∧ lo ≤ o ∧ o < hi then x else memory.permissionAt k b' o).map permission := by
  by_cases e : b' = b
  · subst e
    rw [PMap.gss]
    show (if (private% CompCert4Lean.Common.Memory.Mem.inRange) (zOfInt lo) (zOfInt hi)
      (zOfInt o) = true then x.map permission
      else PMap.get (ident b') m.mem_access (zOfInt o) (kind k)) = _
    rw [inRange_eq, h.access k b' o]
    by_cases r : lo ≤ o ∧ o < hi
    · rw [ite_eq_left (decide_eq_true r), ite_eq_left ⟨rfl, r⟩]
    · rw [ite_eq_right (fun h' => r (of_decide_eq_true h')), ite_eq_right (fun h' => r h'.2)]
  · rw [PMap.gso _ _ (fun e' => e (Values.ident_injective e')), ite_eq_right (fun h' => e h'.1)]
    exact h.access k b' o

/-- A free of ours that succeeds succeeds in CompCert4Lean, and the memories after it agree,
at every block and bounds. -/
theorem free (h : Agrees memory m) {b : Block} {lo hi : Int} {memory' : State}
    (hf : memory.free b lo hi = some memory') :
    ∃ m', Mem.free m (ident b) (zOfInt lo) (zOfInt hi) = some m' ∧ Agrees memory' m' := by
  unfold State.free at hf
  by_cases hr : memory.rangePermission .current b lo hi .freeable = true
  · rw [ite_eq_left hr] at hf
    cases hf
    have hd := (decided (Mem.range_perm_dec m (ident b) (zOfInt lo) (zOfInt hi) .Cur
      .Freeable)).mpr ((range_perm_iff h .current b lo hi .freeable).mpr hr)
    unfold Mem.free
    rw [ite_eq_left hd]
    exact ⟨_, rfl, h.contents,
      fun k b' o => (access_range h b lo hi none k b' o).trans (by cases k <;> rfl), h.nextblock⟩
  · rw [ite_eq_right hr] at hf
    cases hf

/-- A sequence of frees of ours that succeeds succeeds in CompCert4Lean on the translated
ranges, and the memories after it agree, at every list of ranges. -/
theorem free_list : ∀ {memory : State} {m : Mem.mem} (ranges : List (Block × Int × Int))
    {memory' : State}, Agrees memory m → memory.freeList ranges = some memory' →
      ∃ m', Mem.free_list m (ranges.map fun r => (ident r.1, zOfInt r.2.1, zOfInt r.2.2)) =
        some m' ∧ Agrees memory' m'
  | _, _, [], _, h, hf => by
      cases hf
      exact ⟨_, rfl, h⟩
  | memory, m, (b, lo, hi) :: ranges, memory', h, hf => by
      unfold State.freeList at hf
      cases e : memory.free b lo hi with
      | none =>
          rw [e] at hf
          cases hf
      | some freed =>
          rw [e] at hf
          obtain ⟨m1, h1, a1⟩ := free h e
          obtain ⟨m2, h2, a2⟩ := free_list ranges a1 hf
          refine ⟨m2, ?_, a2⟩
          simp only [List.map_cons, Mem.free_list, h1]
          exact h2

/-- A permission drop of ours that succeeds succeeds in CompCert4Lean with the translated
permission, and the memories after it agree, at every block, bounds and permission. -/
theorem drop_perm (h : Agrees memory m) {b : Block} {lo hi : Int} {p : Permission}
    {memory' : State} (hd : memory.dropPermission b lo hi p = some memory') :
    ∃ m', Mem.drop_perm m (ident b) (zOfInt lo) (zOfInt hi) (permission p) = some m' ∧
      Agrees memory' m' := by
  unfold State.dropPermission at hd
  by_cases hr : memory.rangePermission .current b lo hi .freeable = true
  · rw [ite_eq_left hr] at hd
    cases hd
    have hR := (range_perm_iff h .current b lo hi .freeable).mpr hr
    unfold Mem.drop_perm
    cases Mem.range_perm_dec m (ident b) (zOfInt lo) (zOfInt hi) .Cur .Freeable with
    | right hn => exact absurd hR hn
    | left _ =>
        exact ⟨_, rfl, h.contents,
          fun k b' o => (access_range h b lo hi (some p) k b' o).trans (by cases k <;> rfl),
          h.nextblock⟩
  · rw [ite_eq_right hr] at hd
    cases hd

end CertiLean.Memory
