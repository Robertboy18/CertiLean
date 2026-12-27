/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayGrow
public import CertiLean.Simulation.Concrete.Layers.RefCountFunctional

import all CertiLean.Contract.ReplayByteBuffer

/-!
# Results of byte array writes

The argument words and the input memory determine the edit. The branch,
allocation, reference decrement and stores then determine the result pointer
and the entire output memory.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (ByteWriteOp)
open CertiLean.Source.Model.ByteWriteOp (Edit)
open CertiLean.Source.Claim (byteArrayRep taggedWord_injective arrayDataOffset)

variable {m out out' : Memory.State} {v v' : Value} {e f : Edit Block} {b a : Block}
  {ys : List UInt8} {c : Nat} {r : Int32}

/-- An encoded argument list determines both the destination and the edit,
including the source bytes fixed by the borrowed block. -/
private theorem values_inj {read : Block → List UInt8 → Prop}
    (unique : ∀ ⦃a x y⦄, read a x → read a y → x = y)
    (first : e.Reads read) (second : f.Reads read) (same : values b e = values a f) :
    b = a ∧ e = f := by
  cases e <;> cases f <;> simp only [values, ByteSlice.args, List.cons.injEq, Value.pointer.injEq,
    Value.long.injEq, Value.int.injEq, and_true, reduceCtorEq, UInt8.toUInt32_inj] at same
  · exact ⟨same.1, by rw [same.2]⟩
  · exact same.2.1.elim
  · exact same.2.1.elim
  · obtain ⟨rfl, ei, rfl, ej, en, flag⟩ := same
    obtain ⟨sx, si, sj, sn⟩ := first
    obtain ⟨sy, ti, tj, tn⟩ := second
    cases unique sx sy
    cases taggedWord_injective si ti ei
    cases taggedWord_injective sj tj ej
    cases taggedWord_injective sn tn en
    cases (by decide : ∀ p q : Bool, p.toUInt8 = q.toUInt8 → p = q) _ _ flag
    exact ⟨rfl, rfl⟩

/-- At the chosen destination the payload lengths and bytes are the ones
read from memory. The store sequence is a partial function. -/
private theorem stores_unique (left : stores e b m v out) (right : stores e b m v' out') :
    v = v' ∧ out = out' := by
  cases e with
  | push byte =>
    obtain ⟨_, _, _, _, args, held, _, _, _, _, write, rfl⟩ := left
    obtain ⟨_, _, _, _, args', held', _, _, _, _, write', rfl⟩ := right
    obtain ⟨dest, same⟩ := List.cons.inj (args.symm.trans args')
    cases dest
    cases UInt8.toUInt32_inj.mp (Value.int.inj (List.cons.inj same).1)
    cases byteArrayRep.functional _ _ _ _ held held'
    exact ⟨rfl, Option.some.inj (write.symm.trans write')⟩
  | slice =>
    obtain ⟨s, i, d, j, n, p, xs, _, _, args, sx, sy, _, si, sj, sn, _, _, write, rfl⟩ := left
    obtain ⟨t, k, a, l, h, q, zs, _, _, args', sz, sy', _, tk, tl, th, _, _, write', rfl⟩ := right
    obtain ⟨rfl, eq⟩ := values_inj (b := d) (a := a)
      (e := .slice s xs i j n p) (f := .slice t zs k l h q)
      (read := fun b ys => byteArrayRep.holds m ys (.pointer b Offset.zero))
      (fun _ _ _ => byteArrayRep.functional _ _ _ _) ⟨sx, si, sj, sn⟩ ⟨sz, tk, tl, th⟩
      (args.symm.trans args')
    cases eq
    cases byteArrayRep.functional _ _ _ _ sy sy'
    exact ⟨rfl, Option.some.inj (write.symm.trans write')⟩

/-- Capacity and exclusivity force one branch. CompCert allocation and
reference decrement are functional, so two moves also agree after releasing
the old block. -/
theorem Action.functional (left : Action e m b ys c r v out)
    (right : Action e m b ys c r v' out') : v = v' ∧ out = out' := by
  have conflict (past : e.skip = true) (active : e.skip = false) : False :=
    (by decide : true ≠ false) (past.symm.trans active)
  have incompatible (one : r = 1) (room : (e.result ys).length ≤ c)
      (need : r ≠ 1 ∨ c < (e.result ys).length) : False :=
    need.elim (· one) (Nat.not_lt_of_ge room)
  cases left <;> cases right
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact False.elim (conflict (by assumption) (by assumption))
    | exact False.elim (incompatible (by assumption) (by assumption) (by assumption))
    | rename_i lw _ _ _ _ rw
      exact stores_unique lw rw
    | rename_i alloc drop writes _ _ _ _ _ alloc' drop' writes'
      cases Option.some.inj (alloc.symm.trans alloc')
      cases drop.functional drop'
      exact stores_unique writes writes'

/-- A push or slice call fixes both the returned pointer and every output block. -/
theorem Call.functional {op : ByteWriteOp} {args : List Value}
    (left : Call op args m v out) (right : Call op args m v' out') : v = v' ∧ out = out' := by
  obtain ⟨_, _, _, c, _, _, rfl, dst, _, buf, xs, action⟩ := left
  obtain ⟨_, _, _, k, _, _, same, dst', _, buf', xs', action'⟩ := right
  obtain ⟨rfl, rfl⟩ := values_inj
    (fun _ _ _ p q => byteArrayRep.functional _ _ _ _ p.2 q.2) xs xs' same
  cases byteArrayRep.functional _ _ _ _ dst.2 dst'.2
  cases DecRef.CountAt.unique buf.count buf'.count
  have fits : c < UInt64.size := Nat.lt_of_le_of_lt (Nat.le_add_left ..) buf.fits
  have fits' : k < UInt64.size := Nat.lt_of_le_of_lt (Nat.le_add_left ..) buf'.fits
  have capacity := Value.long.inj (Option.some.inj (buf.capacity.symm.trans buf'.capacity))
  have eq := congrArg UInt64.toNat capacity
  rw [UInt64.toNat_ofNat_of_lt' fits, UInt64.toNat_ofNat_of_lt' fits'] at eq
  cases eq
  exact action.functional action'

/-- Every permitted execution returns the Lean bytes. In the moving case
successful allocation already checks that the new capacity fits. -/
theorem Call.result_rep (call : Call e.op (values b e) m v out)
    (held : byteArrayRep.holds m ys (.pointer b Offset.zero)) (reads : e.Reads (Readable m)) :
    byteArrayRep.holds out (e.result ys) v := by
  obtain ⟨f, a, zs, c, r, _, args, dst, room, buf, src, action⟩ := id call
  obtain ⟨rfl, rfl⟩ := values_inj
    (fun _ _ _ p q => byteArrayRep.functional _ _ _ _ p.2 q.2) reads src args
  cases byteArrayRep.functional _ _ _ _ held dst.2
  have small (h : (e.result ys).length ≤ c) : arrayDataOffset + e.capacity c ys < UInt64.size := by
    simpa [Edit.capacity, h] using buf.fits
  have needed : (e.skip = false → e.Safe b (CertiLean.Runtime.RcModel.decRef r ≠ none)) ∧
      arrayDataOffset + e.capacity c ys < UInt64.size := by
    cases action with
    | skip past =>
      exact ⟨by simp [past], small (by rwa [Edit.skipped past])⟩
    | reuse _ apart _ space =>
      refine ⟨fun _ => ?_, small space⟩
      cases e with
      | push => trivial
      | slice => exact apart.imp_right False.elim
    | move _ safe _ built =>
      refine ⟨fun _ => safe, ?_⟩
      apply Decidable.byContradiction
      intro tooLarge
      simp [EndToEnd.Replay.ByteBuffer.build, guard, tooLarge] at built
      cases built
  obtain ⟨_, _, run, result⟩ := model dst room buf reads needed.1 needed.2
  obtain ⟨rfl, rfl⟩ := call.functional run
  exact result

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite
