/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Get.Body

/-!
# Assembling Unicode scalar values

The byte loads have already been converted to unsigned integers.
The masks, shifts and ORs return precisely the unchecked integer of
each source decoding branch. The range tests follow separately.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Get

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (t5 t6 t7 t8)
open ByteArray.utf8DecodeChar?

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {v : Reader}
    {w x y z mask : UInt8} {id : Clight.Ident}

theorem masked_value (read : t id = some (.int w.toUInt32)) :
    HasValue p rt m v t (masked id mask) (.int (w &&& mask).toUInt32) := by
  rw [UInt8.toUInt32_and]
  exact .binary (.temporary read) (.int _ _) (fun _ => rfl)

theorem shifted_value {k : UInt32} (read : t id = some (.int w.toUInt32))
    (safe : k = 6 ∨ k = 12 ∨ k = 18) :
    HasValue p rt m v t (shifted id mask k) (.int ((w &&& mask).toUInt32 <<< k)) :=
  .binary (masked_value read) (.int _ _) (fun _ => by rcases safe with rfl | rfl | rfl <;> rfl)

theorem or_value {a b : UInt32} {l r : Expr} (left : l.typeOf = uint32Type)
    (right : r.typeOf = uint32Type)
    (lh : HasValue p rt m v t l (.int a)) (rh : HasValue p rt m v t r (.int b)) :
    HasValue p rt m v t (join l r) (.int (a ||| b)) :=
  .binary lh rh (fun _ => by rw [left, right]; rfl)

theorem pair_value (a : t t5 = some (.int w.toUInt32)) (b : t t6 = some (.int x.toUInt32)) :
    HasValue p rt m v t pair (.int (assemble₂Unchecked w x)) :=
  or_value rfl rfl (shifted_value a (by decide)) (masked_value b)

theorem triple_value (a : t t5 = some (.int w.toUInt32)) (b : t t6 = some (.int x.toUInt32))
    (c : t t7 = some (.int y.toUInt32)) :
    HasValue p rt m v t triple (.int (assemble₃Unchecked w x y)) :=
  or_value rfl rfl (or_value rfl rfl (shifted_value a (by decide))
    (shifted_value b (by decide))) (masked_value c)

theorem quad_value (a : t t5 = some (.int w.toUInt32)) (b : t t6 = some (.int x.toUInt32))
    (c : t t7 = some (.int y.toUInt32)) (d : t t8 = some (.int z.toUInt32)) :
    HasValue p rt m v t quad (.int (assemble₄Unchecked w x y z)) :=
  or_value rfl rfl (or_value rfl rfl
    (or_value rfl rfl (shifted_value a (by decide)) (shifted_value b (by decide)))
    (shifted_value c (by decide))) (masked_value d)

end CertiLean.Tactic.Header.Inline.Utf8Get
