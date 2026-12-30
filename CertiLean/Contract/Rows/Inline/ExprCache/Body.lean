/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Marks
public import CertiLean.Runtime.Concrete.CtorData
public import CertiLean.Simulation.Concrete.Data.ScalarGet

/-!
# Projecting the cached expression word

Lean 4.37.0, lean.h:3724–3726. Inline `lean_ctor_num_objs`,
`lean_ptr_other`, `lean_ctor_get_uint64`, `lean_ctor_obj_cptr` and
`lean_to_ctor` in the release build. The byte offset is the unsigned
parameter of the getter, after the multiplication by `sizeof(void*)`
at width `size_t`. The header byte and flexible member offsets are
checked against the same composites as the other object queries.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ExprCache

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr CType noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (bytePointer object size straight)

local notation "cName" => LP64ClightContext.sourceIdentifier

def objects : Field where
  struct := cName "lean_ctor_object"
  name := cName "m_objs"
  offset := 8
  bits := .full

def argument : Expr := .variable (cName "expr") object

def byteOffset : Expr :=
  let count := Expr.cast (ObjectBody.other argument) uint32Type
  .cast (.binary .mul count (.sizeOf (.pointer .void noAttr) size) size) uint32Type

def firstSlot : Expr :=
  let ctor := CType.struct (cName "lean_ctor_object") noAttr
  let p := Expr.cast argument (.pointer ctor noAttr)
  .cast (.field (.dereference p ctor) (cName "m_objs") (.array object 0 noAttr)) bytePointer

def address : Expr :=
  .cast (.binary .add firstSlot byteOffset bytePointer) (.pointer uint64Type noAttr)

def code : Code where
  symbol := "lean_expr_data"
  function := straight uint64Type [(cName "expr", object)] [] (.dereference address uint64Type)
  fields := [otherField, objects]

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
  {v : Reader} {t : TempEnvironment (clightModel p rt)} {block : Block}

/-- The offset computed by `lean_expr_data` cannot overflow the 32-bit
offset argument. It starts as a size product on LP64. -/
theorem offset {n : Nat} (small : n < 256)
    (count : HasValue p rt m v t (ObjectBody.other argument) (.int (UInt32.ofNat n))) :
    HasValue p rt m v t byteOffset (.int (UInt32.ofNat (8 * n))) := by
  have width : HasValue p rt m v t (.sizeOf (.pointer .void noAttr) size) (.long 8) :=
    fun _ _ => rfl
  refine .cast (u := Value.long (UInt64.ofNat (8 * n)))
    (.binary (.cast (v := Value.int (UInt32.ofNat n)) count (fun _ => rfl)) width ?_) ?_
  · intro mem
    change some (Value.long ((UInt32.ofNat n).toUInt64 * 8)) = _
    have eq : (UInt32.ofNat n).toUInt64 = UInt64.ofNat n := by
      apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans small (by decide)),
        UInt64.toNat_ofNat_of_lt' (Nat.lt_trans small (by decide))]
    rw [eq, Nat.mul_comm 8 n, UInt64.ofNat_mul]
    rfl
  · intro mem
    change some (Value.int (UInt64.ofNat (8 * n)).toUInt32) = _
    rw [UInt64.toUInt32_ofNat']

/-- Pointer arithmetic starts at `m_objs`, then skips exactly the object
fields in bytes. This exposes the first 64-bit scalar, even when the
number of fields differs among constructors. -/
theorem locate {n : Nat} (small : n < 256) (within : code.In p)
    (read : HasValue p rt m v t argument (.pointer block Offset.zero))
    (count : HasValue p rt m v t (ObjectBody.other argument) (.int (UInt32.ofNat n))) :
    HasValue p rt m v t address (.pointer block (Offset.ofInt (Int.ofNat (8 + 8 * n)))) := by
  have start : HasValue p rt m v t firstSlot (.pointer block (Offset.ofInt 8)) :=
    .cast (.table (.cast (v := Value.pointer block Offset.zero) read (fun _ => rfl))
      (within.offsets objects (.tail _ (.head _)))) (fun _ => rfl)
  refine .cast (u := Value.pointer block (Offset.ofInt (Int.ofNat (8 + 8 * n))))
    (.binary start (offset small count) ?_) (fun _ => rfl)
  intro mem
  have shifted := dataOffset_add_scaledOffset 1 (8 * n) (by change 8 * n < 2^32; omega) (by decide)
  rw [Nat.one_mul] at shifted
  rw [← shifted]
  rfl

/-- The actual dereference, for any constructor with a readable
64-bit word after its object fields. No source expression is needed
to establish this machine execution. -/
theorem reads {tag n : Nat} {span : Int} {word : UInt64}
    (within : code.In p) (valid : m.validBlock block) (small : n < 256)
    (header : m.load .int32 block 4 = some (.int (packedConstructorHeader tag n span)))
    (cache : m.load .int64 block (Int.ofNat (8 + 8 * n)) = some (.long word)) :
    Reads p rt m code.function [.pointer block Offset.zero] (.long word) := by
  refine .of_body (show [cName "expr"].Nodup from by decide +kernel) rfl rfl
    ⟨fun _ => rfl, trivial⟩ fun temps => .sequence <| .next <|
      .return (u := Value.long word) ?_ fun _ => rfl
  have count := ObjectBody.other_value (program := p) (runtime := rt)
    (HasValue.first (x := cName "expr") (parameters := []) (arguments := []) (temps := temps)
      ObjectBody.object_same) (within.offsets otherField (.head _)) valid header
  unfold ObjectBody.otherByte at count
  rw [extractBitfield_otherByte_packedConstructorHeader tag n span small] at count
  refine .pointed (locate small within (.first ObjectBody.object_same) count) rfl valid ?_
  have pos : (Offset.ofInt (Int.ofNat (8 + 8 * n))).toNat = 8 + 8 * n := by
    simp only [Offset.ofInt, UInt64.toNat_ofNat', Int.ofNat_eq_natCast]
    omega
  rw [pos]
  exact cache

end CertiLean.Tactic.Header.Inline.ExprCache
