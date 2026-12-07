/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Concrete.Memory.Lemmas
import CompCert4Lean.Common.Memory
import CertiLean.Cast

/-!
# Memory: our memory states as CompCert4Lean's

`Agrees memory m` says that CompCert4Lean's memory `m` is our memory state `memory`: at every
block and offset the same cell (`memval`) and the same current and maximum permissions
(`permission`), and the same next block. Blocks are joined by `Translate.ident`, offsets by
`zOfInt`. The empty memories agree (`empty`).

For all agreeing memories, at every block, offset, chunk and permission:
* permissions and pointer validity are ours (`perm_iff`, `range_perm_iff`, `valid_pointer`), so
  the memory premise `Cast.Valid` of the value operations holds (`valid`);
* our valid accesses are valid in CompCert4Lean (`valid_access`). The converse fails for the
  8-byte float and `Many64` chunks, which we align to 8 and CompCert4Lean aligns to 4, so the
  load results go from ours to CompCert4Lean's;
* decoding is ours (`decode_val_map`, with `proj_value_map` and `load_result`), so a load of
  ours that succeeds succeeds in CompCert4Lean with the translated value (`load`, `loadv`), and
  `loadbytes` is our `loadBytes` with the cells translated (`loadbytes`).

At every memory of ours, `rangePermission` is `hasPermission` at every offset of the range
(`rangePermission_iff`).

Stores, allocation and freeing are in `CertiLean.Memory.Store`.
-/

namespace CertiLean.Memory

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Memory (State MemValue Permission PermissionKind Quantity
  getCells setCells allOffsets updateBlock updateOffset projectBytes projectValue injectValue
  injectValueRec natOfBytes decode encode loadResult chunkSize chunkAlignment aligned
  allOffsets_eq_true_iff_range)
open CompCert4Lean.Common
open CompCert4Lean.Common.Memory
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Foundation.Logic.Support (Sumbool)
open CompCert4Lean.Lib
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat)
open Translate (ident)
open CertiLean.Values (val)

/-- Permissions, constructor for constructor (`freeable` is `Freeable`, ..., `nonempty` is
`Nonempty`). -/
def permission : Permission → Memtype.permission
  | .freeable => .Freeable
  | .writable => .Writable
  | .readable => .Readable
  | .nonempty => .Nonempty

/-- Permission kinds: `maximum` is `Max`, `current` is `Cur`. -/
def kind : PermissionKind → Memtype.perm_kind
  | .maximum => .Max
  | .current => .Cur

/-- Fragment quantities: `q32`, `q64` are `Q32`, `Q64`. -/
def quantity : Quantity → Memdata.quantity
  | .q32 => .Q32
  | .q64 => .Q64

/-- A byte as CompCert4Lean's 8-bit word. -/
def byte (b : UInt8) : Integers.byte :=
  Words.word b.toBitVec

/-- Memory cells, constructor for constructor: `undefined` is `Undef`, a byte is `Byte` of its
word, a fragment is `Fragment` of the translated value, quantity and the same index. -/
def memval : MemValue → Memdata.memval
  | .undefined => .Undef
  | .byte b => .Byte (byte b)
  | .fragment v q n => .Fragment (val v) (quantity q) n

/-- CompCert4Lean's block contents `c` hold the cells `f` at every offset. -/
def Cells (f : Int → MemValue) (c : ZMap.t Memdata.memval) : Prop :=
  ∀ o, ZMap.get (zOfInt o) c = memval (f o)

/-- CompCert4Lean's memory `m` is our memory `memory`: at every block and offset the same cell
and the same current and maximum permissions, and the same next block. Blocks are joined by
`Translate.ident`, offsets by `zOfInt`. -/
structure Agrees (memory : State) (m : Mem.mem) : Prop where
  contents : ∀ b, Cells (memory.contents b) (PMap.get (ident b) m.mem_contents)
  access : ∀ k b o, PMap.get (ident b) m.mem_access (zOfInt o) (kind k) =
    (memory.permissionAt k b o).map permission
  nextblock : m.nextblock = ident memory.nextBlock

/-- The empty memories agree. -/
theorem empty : Agrees Concrete.Memory.empty Mem.empty where
  contents _ _ := rfl
  access k _ _ := by cases k <;> rfl
  nextblock := rfl

/-- `Translate.ident` maps our successor to CompCert4Lean's `Pos.succ`. -/
theorem ident_succ (p : Clight.Positive) :
    ident (FrontendHelpers.positiveSucc p) =
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.succ (ident p) := by
  induction p with
  | one => rfl
  | bit0 _ => rfl
  | bit1 _ ih => exact congrArg Numbers.BinNums.positive.xO ih

/-- `perm_order` of the translated permissions is our `implies`. -/
theorem perm_order_iff (a p : Permission) :
    Memtype.perm_order (permission a) (permission p) ↔ a.implies p = true := by
  cases a <;> cases p <;>
    simp only [permission, Permission.implies, Permission.rank] <;>
    first
    | exact iff_of_true (by constructor!) (by decide)
    | exact iff_of_false (fun h => by cases h) (by decide)

/-- A boolean of a decision of `P` is true exactly when `P` holds, for every function `f` that
maps left decisions to `true` and right decisions to `false`. -/
private theorem sumbool_true {P Q : Prop} (f : Sumbool P Q → Bool)
    (hl : ∀ h, f (.left h) = true) (hr : ∀ h, f (.right h) = false) (hq : Q → ¬P)
    (d : Sumbool P Q) : f d = true ↔ P := by
  cases d with
  | left h => exact iff_of_true (hl h) h
  | right h => exact iff_of_false (fun e => Bool.false_ne_true ((hr h).symm.trans e)) (hq h)

/-- The boolean of a decision in `Common.Memory` is true exactly when the decided proposition
holds. -/
theorem decided {P : Prop} (d : Sumbool P (¬P)) :
    (private% CompCert4Lean.Common.Memory.boolOfSumbool) d = true ↔ P :=
  sumbool_true (fun d => (private% CompCert4Lean.Common.Memory.boolOfSumbool) d)
    (fun _ => rfl) (fun _ => rfl) id d

/-- The boolean of the decision `Val.eq x y` in `Common.Values` is true exactly when `x = y`. -/
private theorem decidedV {x y : CompCert4Lean.Common.Values.val} :
    (private% CompCert4Lean.Common.Values.boolOfSumbool) (Values.Val.eq x y) = true ↔ x = y :=
  sumbool_true (fun d => (private% CompCert4Lean.Common.Values.boolOfSumbool) d)
    (fun _ => rfl) (fun _ => rfl) id _

/-- The boolean of a decision in `Common.Memdata` is true exactly when the decided proposition
holds. -/
private theorem decidedD {P : Prop} (d : Sumbool P (¬P)) :
    (private% CompCert4Lean.Common.Memdata.sumboolBool) d = true ↔ P :=
  sumbool_true (fun d => (private% CompCert4Lean.Common.Memdata.sumboolBool) d)
    (fun _ => rfl) (fun _ => rfl) id d

/-- `intOfZ` of `Z.add` is the sum. -/
private theorem intOfZ_add (x y : Z) :
    intOfZ (ZArith.BinInt.Z.add x y) = intOfZ x + intOfZ y :=
  intOfZ_zOfInt _

/-- `intOfZ` of `Z.mul` is the product. -/
private theorem intOfZ_mul (x y : Z) :
    intOfZ (ZArith.BinInt.Z.mul x y) = intOfZ x * intOfZ y :=
  intOfZ_zOfInt _

variable {memory : State} {m : Mem.mem}

/-- CompCert4Lean's permission test is ours, at every kind, block, offset and permission. -/
theorem perm_iff (h : Agrees memory m) (k : PermissionKind) (b : Block) (o : Int)
    (p : Permission) :
    Mem.perm m (ident b) (zOfInt o) (kind k) (permission p) ↔
      memory.hasPermission k b o p = true := by
  unfold Mem.perm State.hasPermission
  rw [h.access k b o]
  cases memory.permissionAt k b o with
  | none => exact iff_of_false id (by simp)
  | some a => exact perm_order_iff a p

/-- `valid_pointer` is ours, at every block and offset. -/
theorem valid_pointer (h : Agrees memory m) (b : Block) (o : Int) :
    Mem.valid_pointer m (ident b) (zOfInt o) = memory.validPointer b o :=
  Bool.eq_iff_iff.mpr ((decided _).trans (perm_iff h .current b o .nonempty))


/-- CompCert4Lean's memory has our pointer validity at every block and offset, which is the
memory premise `Cast.Valid` (and with `Cast.Valid.weak`, `Cast.WeakValid`) of the value
operations. -/
theorem valid (h : Agrees memory m) (ce : CompositeEnvironment) :
    Cast.Valid (Concrete.Memory.scalarContext ce) memory m :=
  fun b z => valid_pointer h b z

/-- Our `rangePermission` holds exactly when `hasPermission` holds at every offset of the range,
at every memory, kind, block, bounds and permission, with no premise on the order of the
bounds. -/
theorem rangePermission_iff (memory : State) (k : PermissionKind) (b : Block) (lo hi : Int)
    (p : Permission) :
    memory.rangePermission k b lo hi p = true ↔
      ∀ o, lo ≤ o → o < hi → memory.hasPermission k b o p = true := by
  unfold State.rangePermission
  rw [allOffsets_eq_true_iff_range]
  have bound : ∀ o, lo ≤ o → (o < lo + Int.ofNat (hi - lo).toNat ↔ o < hi) := by
    intro o hlo
    rw [Int.ofNat_eq_natCast]
    omega
  exact ⟨fun hr o a c => hr o a ((bound o a).mpr c), fun hr o a c => hr o a ((bound o a).mp c)⟩

/-- `range_perm` is our `rangePermission`, at every kind, block, bounds and permission. -/
theorem range_perm_iff (h : Agrees memory m) (k : PermissionKind) (b : Block) (lo hi : Int)
    (p : Permission) :
    Mem.range_perm m (ident b) (zOfInt lo) (zOfInt hi) (kind k) (permission p) ↔
      memory.rangePermission k b lo hi p = true := by
  refine Iff.trans ?_ (rangePermission_iff memory k b lo hi p).symm
  constructor
  · intro hr o hlo hhi
    refine (perm_iff h k b o p).mp (hr (zOfInt o) ⟨?_, ?_⟩)
    · show intOfZ (zOfInt lo) ≤ intOfZ (zOfInt o)
      rw [intOfZ_zOfInt, intOfZ_zOfInt]
      exact hlo
    · show intOfZ (zOfInt o) < intOfZ (zOfInt hi)
      rw [intOfZ_zOfInt, intOfZ_zOfInt]
      exact hhi
  · intro hr z hz
    have hlo : lo ≤ intOfZ z := by
      have e : intOfZ (zOfInt lo) ≤ intOfZ z := hz.1
      rwa [intOfZ_zOfInt] at e
    have hhi : intOfZ z < hi := by
      have e : intOfZ z < intOfZ (zOfInt hi) := hz.2
      rwa [intOfZ_zOfInt] at e
    rw [← zOfInt_intOfZ z]
    exact (perm_iff h k b _ p).mpr (hr _ hlo hhi)

/-- The size of a translated chunk is our chunk size. -/
private theorem size_chunk_eq (c : Clight.MemoryChunk) :
    intOfZ (Memdata.size_chunk (Translate.chunk c)) = Int.ofNat (chunkSize c) := by
  cases c <;> rfl

/-- The natural size of a translated chunk is our chunk size. -/
private theorem size_chunk_nat_eq (c : Clight.MemoryChunk) :
    Memdata.size_chunk_nat (Translate.chunk c) = chunkSize c := by
  cases c <;> rfl

/-- The alignment of a translated chunk divides ours (they differ only for `float64` and
`any64`, where it is 4 and ours is 8). -/
private theorem align_dvd (c : Clight.MemoryChunk) :
    intOfZ (Memdata.align_chunk (Translate.chunk c)) ∣ chunkAlignment c := by
  cases c <;> first | exact Int.dvd_refl _ | exact ⟨2, rfl⟩

/-- Our valid access gives CompCert4Lean's, at every chunk, block, offset and permission. The
converse fails at 64-bit float chunks, whose alignment is 4 there and 8 here. -/
theorem valid_access (h : Agrees memory m) {c : Clight.MemoryChunk} {b : Block} {o : Int}
    {p : Permission} (hv : memory.validAccess c b o p = true) :
    Mem.valid_access m (Translate.chunk c) (ident b) (zOfInt o) (permission p) := by
  unfold State.validAccess at hv
  rw [Bool.and_eq_true] at hv
  refine ⟨?_, ?_⟩
  · show Mem.range_perm m (ident b) (zOfInt o)
      (ZArith.BinInt.Z.add (zOfInt o) (Memdata.size_chunk (Translate.chunk c))) (kind .current)
      (permission p)
    rw [← zOfInt_intOfZ (Memdata.size_chunk _), Words.zOfInt_add, size_chunk_eq]
    exact (range_perm_iff h .current b _ _ p).mpr hv.1
  · have hd : intOfZ (Memdata.align_chunk (Translate.chunk c)) ∣ o :=
      Int.dvd_trans (align_dvd c) (Int.dvd_of_emod_eq_zero (of_decide_eq_true hv.2))
    refine ⟨zOfInt (o / intOfZ (Memdata.align_chunk (Translate.chunk c))), ?_⟩
    show zOfInt o = zOfInt (intOfZ _ * intOfZ (zOfInt _))
    rw [intOfZ_zOfInt, Int.mul_ediv_cancel' hd]

/-- `getN` reads our cells, at every count and offset. -/
theorem getN_cells {f : Int → MemValue} {c : ZMap.t Memdata.memval} (h : Cells f c) :
    ∀ (n : Nat) (o : Int), Mem.getN n (zOfInt o) c = (getCells f o n).map memval
  | 0, _ => rfl
  | n + 1, o => by
      show ZMap.get (zOfInt o) c :: Mem.getN n (ZArith.BinInt.Z.add (zOfInt o) (zOfInt 1)) c =
        memval (f o) :: (getCells f (o + 1) n).map memval
      rw [h o, Words.zOfInt_add, getN_cells h n (o + 1)]

/-! ## Decoding -/

/-- `quantity` is injective. -/
private theorem quantity_injective : Function.Injective quantity := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- `proj_bytes` of translated cells is the translation of `projectBytes`. -/
private theorem proj_bytes_map : ∀ cells : List MemValue,
    Memdata.proj_bytes (cells.map memval) = (projectBytes cells).map (List.map byte)
  | [] => rfl
  | .undefined :: _ => rfl
  | .fragment .. :: _ => rfl
  | .byte x :: cells => by
      show (match Memdata.proj_bytes (cells.map memval) with
          | none => none
          | some bl => some (byte x :: bl)) =
        ((projectBytes cells).map (x :: ·)).map (List.map byte)
      rw [proj_bytes_map cells]
      cases projectBytes cells <;> rfl

/-- `int_of_bytes` of translated bytes is `natOfBytes`. -/
private theorem int_of_bytes_map : ∀ bytes : List UInt8,
    intOfZ (Memdata.int_of_bytes (bytes.map byte)) = (natOfBytes bytes : Int)
  | [] => rfl
  | x :: bytes => by
      show intOfZ (ZArith.BinInt.Z.add (Integers.WordCore.unsigned (byte x))
        (ZArith.BinInt.Z.mul (Memdata.int_of_bytes (bytes.map byte)) (Z.of_nat 256))) =
          ((x.toNat + 256 * natOfBytes bytes : Nat) : Int)
      have hx : ((byte x).val : Int) = (x.toNat : Int) :=
        congrArg (fun n : Nat => (n : Int)) (Words.val_word (w := 8) x.toBitVec)
      rw [intOfZ_add, intOfZ_mul, int_of_bytes_map bytes, Words.intOfZ_of_nat,
        Words.intOfZ_unsigned, hx]
      omega

/-- `Int.repr` of the decoding of translated bytes is the word of `natOfBytes`. -/
private theorem repr_decode (bytes : List UInt8) :
    Integers.Int.repr (Memdata.decode_int (bytes.map byte)) =
      Translate.int32 (UInt32.ofNat (natOfBytes bytes)) := by
  have e : Memdata.decode_int (bytes.map byte) = Z.of_nat (natOfBytes bytes) :=
    intOfZ_injective ((int_of_bytes_map bytes).trans (Words.intOfZ_of_nat _).symm)
  rw [e]
  exact (Words.word_ofNat (w := 32) _).symm

/-- `Int64.repr` of the decoding of translated bytes is the word of `natOfBytes`. -/
private theorem repr64_decode (bytes : List UInt8) :
    Integers.Int64.repr (Memdata.decode_int (bytes.map byte)) =
      Translate.int64 (UInt64.ofNat (natOfBytes bytes)) := by
  have e : Memdata.decode_int (bytes.map byte) = Z.of_nat (natOfBytes bytes) :=
    intOfZ_injective ((int_of_bytes_map bytes).trans (Words.intOfZ_of_nat _).symm)
  rw [e]
  exact (Words.word_ofNat (w := 64) _).symm

/-- `Val.is_bool` of the word of `x` holds exactly when `x` is zero or one. -/
private theorem is_bool_int (x : UInt32) :
    Values.Val.is_bool (.Vint (Translate.int32 x)) = true ↔ x = Word32.zero ∨ x = Word32.one := by
  unfold Values.Val.is_bool
  rw [Bool.or_eq_true, decidedV, decidedV]
  constructor
  · rintro (h | h)
    · exact Or.inr (Values.int32_injective
        ((CompCert4Lean.Common.Values.val.Vint.inj h).trans Values.int32_one.symm))
    · exact Or.inl (Values.int32_injective
        ((CompCert4Lean.Common.Values.val.Vint.inj h).trans Values.int32_zero.symm))
  · rintro (rfl | rfl)
    · exact Or.inr (congrArg CompCert4Lean.Common.Values.val.Vint Values.int32_zero)
    · exact Or.inl (congrArg CompCert4Lean.Common.Values.val.Vint Values.int32_one)

/-- `Val.load_result Mbool` of an integer is our `loadResult .bool`. -/
private theorem load_result_bool (a : UInt32) :
    Values.Val.load_result .Mbool (.Vint (Translate.int32 a)) = val (loadResult .bool (.int a)) := by
  show Values.Val.norm_bool (.Vint (CompCert4Lean.Cfrontend.Cop.cast_int_int
    (Translate.intsize .i8) (Translate.signedness .unsigned) (Translate.int32 a))) =
      val (if Word32.cast .i8 .unsigned a = Word32.zero ∨ Word32.cast .i8 .unsigned a = Word32.one
        then .int (Word32.cast .i8 .unsigned a) else .undefined)
  rw [← Values.int32_cast, Values.Val.norm_bool]
  by_cases hc : Word32.cast .i8 .unsigned a = Word32.zero ∨ Word32.cast .i8 .unsigned a = Word32.one
  · rw [ite_eq_left ((is_bool_int _).mpr hc), ite_eq_left hc]
    rfl
  · rw [ite_eq_right (mt (is_bool_int _).mp hc), ite_eq_right hc]
    rfl

/-- `Val.load_result` is our `loadResult`, at every chunk and value. -/
theorem load_result (c : Clight.MemoryChunk) (v : Value) :
    Values.Val.load_result (Translate.chunk c) (val v) = val (loadResult c v) := by
  cases c <;> cases v
  case bool.int a => exact load_result_bool a
  case int8Signed.int a =>
    exact congrArg CompCert4Lean.Common.Values.val.Vint (Values.int32_cast .i8 .signed a).symm
  case int8Unsigned.int a =>
    exact congrArg CompCert4Lean.Common.Values.val.Vint (Values.int32_cast .i8 .unsigned a).symm
  case int16Signed.int a =>
    exact congrArg CompCert4Lean.Common.Values.val.Vint (Values.int32_cast .i16 .signed a).symm
  case int16Unsigned.int a =>
    exact congrArg CompCert4Lean.Common.Values.val.Vint (Values.int32_cast .i16 .unsigned a).symm
  all_goals rfl

/-- `check_value n` of translated cells holds exactly when the cells are the `n` fragments of
`v` at `q` that `injectValueRec` builds. -/
private theorem check_value_iff (v : Value) (q : Quantity) :
    ∀ (n : Nat) (cells : List MemValue),
      Memdata.check_value n (val v) (quantity q) (cells.map memval) = true ↔
        cells = injectValueRec v q n
  | 0, [] => iff_of_true rfl rfl
  | 0, _ :: _ => iff_of_false Bool.false_ne_true (fun e => nomatch e)
  | _ + 1, [] => iff_of_false Bool.false_ne_true (fun e => nomatch e)
  | _ + 1, .undefined :: _ => iff_of_false Bool.false_ne_true (fun e => nomatch e)
  | _ + 1, .byte _ :: _ => iff_of_false Bool.false_ne_true (fun e => nomatch e)
  | n + 1, .fragment v' q' n' :: cells => by
      show ((private% CompCert4Lean.Common.Memdata.sumboolBool) (Values.Val.eq (val v) (val v')) &&
          (private% CompCert4Lean.Common.Memdata.sumboolBool)
            (Memdata.quantity_eq (quantity q) (quantity q')) &&
          decide (n = n') && Memdata.check_value n (val v) (quantity q) (cells.map memval)) = true ↔
        MemValue.fragment v' q' n' :: cells = .fragment v q n :: injectValueRec v q n
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decidedD, decidedD,
        decide_eq_true_eq, check_value_iff v q n cells, List.cons.injEq, MemValue.fragment.injEq]
      constructor
      · rintro ⟨⟨⟨hv, hq⟩, hn⟩, hc⟩
        exact ⟨⟨(Values.val_injective hv).symm, (quantity_injective hq).symm, hn.symm⟩, hc⟩
      · rintro ⟨⟨rfl, rfl, rfl⟩, hc⟩
        exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, hc⟩

/-- `proj_value` of translated cells is our `projectValue`, at every quantity and cell list. -/
theorem proj_value_map (q : Quantity) : ∀ cells : List MemValue,
    Memdata.proj_value (quantity q) (cells.map memval) = val (projectValue q cells)
  | [] => rfl
  | .undefined :: _ => rfl
  | .byte _ :: _ => rfl
  | .fragment v q' n :: cells => by
      have hs : Memdata.size_quantity_nat (quantity q) = q.size := by cases q <;> rfl
      show (if Memdata.check_value (Memdata.size_quantity_nat (quantity q)) (val v) (quantity q)
          ((MemValue.fragment v q' n :: cells).map memval) = true then val v else .Vundef) =
        val (if MemValue.fragment v q' n :: cells = injectValue q v then v else .undefined)
      rw [hs]
      by_cases hc : MemValue.fragment v q' n :: cells = injectValue q v
      · rw [ite_eq_left ((check_value_iff v q _ _).mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt (check_value_iff v q _ _).mp hc), ite_eq_right hc]
        all_goals rfl

/-- `decode_val` of translated cells is our `decode`, at every chunk and cell list. -/
theorem decode_val_map (c : Clight.MemoryChunk) (cells : List MemValue) :
    Memdata.decode_val (Translate.chunk c) (cells.map memval) = val (decode c cells) := by
  unfold Memdata.decode_val decode
  rw [proj_bytes_map]
  cases projectBytes cells with
  | none =>
      cases c
      case int64 =>
        exact (congrArg (Values.Val.load_result (Translate.chunk .int64))
          (proj_value_map .q64 cells)).trans (load_result .int64 _)
      case any64 =>
        exact (congrArg (Values.Val.load_result (Translate.chunk .any64))
          (proj_value_map .q64 cells)).trans (load_result .any64 _)
      case any32 =>
        exact (congrArg (Values.Val.load_result (Translate.chunk .any32))
          (proj_value_map .q32 cells)).trans (load_result .any32 _)
      all_goals rfl
  | some bytes =>
      have e32 := repr_decode bytes
      have e64 := repr64_decode bytes
      cases c
      case bool =>
        exact (congrArg (fun x => Values.Val.load_result .Mbool (.Vint x)) e32).trans
          (load_result .bool (.int _))
      case int8Signed =>
        exact (congrArg (fun x => Values.Val.load_result .Mint8signed (.Vint x)) e32).trans
          (load_result .int8Signed (.int _))
      case int8Unsigned =>
        exact (congrArg (fun x => Values.Val.load_result .Mint8unsigned (.Vint x)) e32).trans
          (load_result .int8Unsigned (.int _))
      case int16Signed =>
        exact (congrArg (fun x => Values.Val.load_result .Mint16signed (.Vint x)) e32).trans
          (load_result .int16Signed (.int _))
      case int16Unsigned =>
        exact (congrArg (fun x => Values.Val.load_result .Mint16unsigned (.Vint x)) e32).trans
          (load_result .int16Unsigned (.int _))
      case int32 => exact congrArg CompCert4Lean.Common.Values.val.Vint e32
      case int64 => exact congrArg CompCert4Lean.Common.Values.val.Vlong e64
      case float32 =>
        exact congrArg (fun x => CompCert4Lean.Common.Values.val.Vsingle (Floats.Float32.of_bits x))
          e32
      case float64 =>
        exact congrArg (fun x => CompCert4Lean.Common.Values.val.Vfloat (Floats.Float.of_bits x))
          e64
      all_goals rfl

/-! ## Loads -/

/-- A load of ours that succeeds succeeds in CompCert4Lean with the translated value, at every
chunk, block and offset. -/
theorem load (h : Agrees memory m) {c : Clight.MemoryChunk} {b : Block} {o : Int} {v : Value}
    (hl : memory.load c b o = some v) :
    Mem.load (Translate.chunk c) m (ident b) (zOfInt o) = some (val v) := by
  unfold State.load at hl
  by_cases hv : memory.validAccess c b o .readable = true
  · rw [ite_eq_left hv] at hl
    cases hl
    have hd := (decided (Mem.valid_access_dec m (Translate.chunk c) (ident b) (zOfInt o)
      .Readable)).mpr (valid_access h hv)
    unfold Mem.load
    rw [ite_eq_left hd, size_chunk_nat_eq, getN_cells (h.contents b), decode_val_map]
  · rw [ite_eq_right hv] at hl
    cases hl

/-- A pointer load of ours that succeeds is a `loadv` of CompCert4Lean at the translated
pointer, with the translated value. -/
theorem loadv (h : Agrees memory m) {c : Clight.MemoryChunk} {b : Block} {o : Offset}
    {v : Value} (hl : memory.loadPointer c b o = some v) :
    Mem.loadv (Translate.chunk c) m (val (.pointer b o)) = some (val v) := by
  rw [State.loadPointer_eq] at hl
  show Mem.load (Translate.chunk c) m (ident b)
    (Integers.Ptrofs.unsigned (Integers.Ptrofs.repr (Z.of_nat o.toNat))) = _
  rw [Cast.unsigned_offset]
  exact load h hl

/-- `loadbytes` is our `loadBytes` with the cells translated, at every block, offset and
count. -/
theorem loadbytes (h : Agrees memory m) (b : Block) (o n : Int) :
    Mem.loadbytes m (ident b) (zOfInt o) (zOfInt n) =
      (memory.loadBytes b o n).map (List.map memval) := by
  have key : (private% CompCert4Lean.Common.Memory.boolOfSumbool)
      (Mem.range_perm_dec m (ident b) (zOfInt o) (ZArith.BinInt.Z.add (zOfInt o) (zOfInt n))
        .Cur .Readable) = memory.rangePermission .current b o (o + n) .readable :=
    Bool.eq_iff_iff.mpr ((decided _).trans (by
      rw [Words.zOfInt_add]
      exact range_perm_iff h .current b o (o + n) .readable))
  unfold Mem.loadbytes State.loadBytes
  rw [key]
  cases memory.rangePermission .current b o (o + n) .readable
  · rfl
  · show some (Mem.getN (Int.toNat (intOfZ (zOfInt n))) (zOfInt o) _) = some _
    rw [intOfZ_zOfInt, getN_cells (h.contents b)]

end CertiLean.Memory
