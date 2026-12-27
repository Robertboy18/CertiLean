/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Counts
public import CertiLean.Contract.Ref

/-!
# The contracts of thunks, references and finished tasks have one outcome

`lean_mark_mt` leaves one memory (`MarkRun.functional`), because the header of an object tells which fields its loop
reads (`MarkFields.unique`). So each function on a thunk, a reference or a finished task has one result and one memory,
for the calling thread alone (`RefCell.det`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean (RuntimeLimits)
open CertiLean.Runtime (SpecialTag)
open CertiLean.Source.Model (RefOp)

private theorem tag_one {m : Memory.State} {b : Block} {x y : Nat} (left : TagAt m b x) (right : TagAt m b y)
    (hx : x < UInt32.size) (hy : y < UInt32.size) : x = y := by
  unfold TagAt Memory.dereference at left right
  exact RefCountRuntimeLayer.ofNat_inj_of_lt hx hy (Value.int.inj (Option.some.inj (left.symm.trans right)))

private theorem words_one {m : Memory.State} {b : Block} {i : Nat} {xs ys : List Value} (same : xs.length = ys.length)
    (left : WordsAt m b i xs) (right : WordsAt m b i ys) : xs = ys :=
  List.ext_getElem same fun j hx hy => Option.some.inj
    ((left j xs[j] (List.getElem?_eq_getElem hx)).symm.trans (right j ys[j] (List.getElem?_eq_getElem hy)))

private theorem optional_one {m : Memory.State} {b : Block} {o : Int} {xs ys : List Value}
    (left : OptionalWord m b o xs) (right : OptionalWord m b o ys) : xs = ys := by
  obtain ⟨_, read, rfl⟩ := left
  obtain ⟨_, read', rfl⟩ := right
  cases Option.some.inj (read.symm.trans read')
  rfl

private theorem encode_small (kind : SpecialTag) : kind.encode < UInt32.size := by cases kind <;> decide

/-- The loop of `lean_mark_mt` adds one list of entries for a block: its header tells which fields the loop reads. -/
theorem MarkFields.unique {m : Memory.State} {b : Block} {xs ys : List Value} (left : MarkFields m b xs)
    (right : MarkFields m b ys) : xs = ys := by
  have ctor {t : Nat} (fit : t ≤ RuntimeLimits.lean64.maxCtorTag) : t < UInt32.size :=
    Nat.lt_of_le_of_lt fit (by decide)
  have apart {t : Nat} (fit : t ≤ RuntimeLimits.lean64.maxCtorTag) (kind : SpecialTag) : t ≠ kind.encode := by
    have : RuntimeLimits.lean64.maxCtorTag < 244 := by decide
    have : 244 ≤ kind.encode := by cases kind <;> decide
    omega
  rcases left with @⟨tag, xs, read, fit, count, small, held⟩ | @⟨kind, leaf, read, -⟩ |
    @⟨xs, read, count, small, held⟩ | @⟨size, xs, read, count, length, held⟩ | @⟨_, _, read, first, second⟩ |
    @⟨_, read, held⟩ | @⟨_, read, held, -⟩ | @⟨_, read, held⟩ <;>
  rcases right with @⟨tag', ys, read', fit', count', small', held'⟩ | @⟨kind', leaf', read', -⟩ |
    @⟨ys, read', count', small', held'⟩ | @⟨size', ys, read', count', length', held'⟩ |
    @⟨_, _, read', first', second'⟩ | @⟨_, read', held'⟩ | @⟨_, read', held', -⟩ | @⟨_, read', held'⟩ <;>
  first
  | rfl
  | exact absurd (tag_one read read' (ctor fit) (encode_small _)) (apart fit _)
  | exact absurd (tag_one read read' (encode_small _) (ctor fit')).symm (apart fit' _)
  | exact absurd (tag_one read read' (encode_small _) (encode_small _)) (by decide)
  | (rcases leaf with rfl | rfl | rfl | rfl <;>
      exact absurd (tag_one read read' (encode_small _) (encode_small _)) (by decide))
  | (rcases leaf' with rfl | rfl | rfl | rfl <;>
      exact absurd (tag_one read read' (encode_small _) (encode_small _)) (by decide))
  | (unfold Memory.dereference at count count'
     exact words_one (RefCountRuntimeLayer.ofNat_inj_of_lt small small'
       (Value.int.inj (Option.some.inj (count.symm.trans count')))) held held')
  | exact words_one (RefCountRuntimeLayer.ofNat_inj_of_lt small small'
      (Value.int.inj (Option.some.inj (count.symm.trans count')))) held held'
  | (cases Option.some.inj (count.symm.trans count')
     exact words_one (length.trans length'.symm) held held')
  | rw [optional_one first first', optional_one second second']
  | exact optional_one held held'
  | (cases Option.some.inj (held.symm.trans held'); rfl)

/-- `lean_mark_mt` leaves one memory. -/
theorem MarkRun.functional {vs : List Value} {m out out' : Memory.State} (left : MarkRun vs m out)
    (right : MarkRun vs m out') : out = out' := by
  induction left generalizing out' with
  | done => cases right; rfl
  | tagged _ _ ih => cases right with | tagged _ next => exact ih next
  | skip count shared _ ih =>
    cases right with
    | skip _ _ next => exact ih next
    | mark count' single =>
      cases DecRef.CountAt.unique count count'
      exact absurd single (Int.not_lt.mpr shared.1)
  | mark count single store held _ ih =>
    cases right with
    | skip count' shared =>
      cases DecRef.CountAt.unique count count'
      exact absurd single (Int.not_lt.mpr shared.1)
    | mark count' _ store' held' next =>
      cases DecRef.CountAt.unique count count'
      cases Option.some.inj (store.symm.trans store')
      cases held.unique held'
      exact ih next

/-- What a reference does to a value before it takes it leaves one memory. -/
theorem RefCell.Takes.functional {p : Block} {v : Value} {m mid mid' : Memory.State} (left : RefCell.Takes p v m mid)
    (right : RefCell.Takes p v m mid') : mid = mid' := by
  obtain ⟨_, count, left⟩ := left
  obtain ⟨_, count', right⟩ := right
  cases DecRef.CountAt.unique count count'
  rcases left with ⟨own, rfl⟩ | ⟨shared, left⟩ <;> rcases right with ⟨own', rfl⟩ | ⟨shared', right⟩
  · rfl
  · omega
  · omega
  · exact left.functional right

/-- The write of a reference in place has one old value and leaves one memory. -/
theorem RefCell.Replace.functional {p : Block} {old old' new : Value} {m out out' : Memory.State}
    (left : RefCell.Replace p old new m out) (right : RefCell.Replace p old' new m out') : old = old' ∧ out = out' :=
  ⟨Option.some.inj (left.1.value.symm.trans right.1.value), Option.some.inj (left.2.symm.trans right.2)⟩

/-- **The functions on thunks, references and finished tasks have one outcome**, for the calling thread alone. -/
theorem RefCell.det (op : RefOp) (ghost : MpzGhost) : Det ((RefCell.entry op).rule ghost) := by
  intro args m v v' out out' left right
  cases op with
  | make k =>
    obtain ⟨_, _, _, _, _, rfl, rfl, a, b, c, d, last⟩ := left
    obtain ⟨_, _, _, _, _, eq, rfl, a', b', c', d', last'⟩ := right
    cases eq
    cases Option.some.inj (a.symm.trans a')
    cases Option.some.inj (b.symm.trans b')
    cases Option.some.inj (c.symm.trans c')
    cases Option.some.inj (d.symm.trans d')
    split at last
    next ref => rw [ite_eq_left ref] at last'; exact ⟨rfl, last.trans last'.symm⟩
    next ref => rw [ite_eq_right ref] at last'; exact ⟨rfl, Option.some.inj (last.symm.trans last')⟩
  | get =>
    obtain ⟨_, rfl, holds, left⟩ := left
    obtain ⟨_, eq, holds', right⟩ := right
    cases eq
    cases Option.some.inj (holds.value.symm.trans holds'.value)
    exact ⟨rfl, left.functional right⟩
  | swap =>
    obtain ⟨_, _, _, rfl, -, left, last⟩ := left
    obtain ⟨_, _, _, eq, -, right, last'⟩ := right
    cases eq
    cases left.functional right
    exact last.functional last'
  | take =>
    obtain ⟨_, rfl, -, left⟩ := left
    obtain ⟨_, eq, -, right⟩ := right
    cases eq
    exact left.functional right
  | put =>
    obtain ⟨_, _, _, rfl, rfl, left, last⟩ := left
    obtain ⟨_, _, _, eq, rfl, right, last'⟩ := right
    cases eq
    cases left.functional right
    exact ⟨rfl, (last.functional last').2⟩
  | token =>
    obtain ⟨_, rfl, left, rfl⟩ := left
    obtain ⟨_, eq, right, rfl⟩ := right
    cases eq
    exact ⟨rfl, left.functional right⟩

instance RefCell.entry_exact {op : RefOp} : (RefCell.entry op).Exact :=
  .of_one fun first second => RefCell.det op _ first second

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
