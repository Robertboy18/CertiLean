/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.EndToEnd.Evaluation.PartialPrefix
import CertiLean.Tactic.Certify.Certify
import Std.Data.ExtDTreeMap.Basic

/-! # A function returned by an instance

The comparator is captured between erased type and proof slots.
The decision to build the function and the behavior when applying it
are separate claims. The latter uses the contract of the resolved entry.
-/

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.ExtDTreeMap.instInterOfTransCmp

open Std

example {α : Type u} {β : α → Type v} {cmp : α → α → Ordering} [TransCmp cmp] :
    ExtDTreeMap.inter = (Inter.inter : ExtDTreeMap α β cmp → _ → _) :=
  (ExtDTreeMap.instInterOfTransCmp.certified.total (β := β) (cmp := cmp)).2.1

namespace ReturnedFunction

open CertiLean.EmitC.Partial CertiLean.CompCert.V318.Concrete.Runtime

private abbrev Comparator (α : Type u) := PSigma fun cmp : α → α → Ordering => TransCmp cmp

/-- The first map fixes one argument. Four saved slots, three erased,
become five, leaving precisely one map argument to be supplied. -/
example {α : Type u} {β : α → Type v}
    {cmp : α → α → Ordering} [inst : TransCmp cmp]
    (env : Encoding (Comparator α) 1)
    (represented : ∃ m vs, env.reads m vs ⟨cmp, inst⟩)
    (arg : ∀ z : Comparator α, Encoding (ExtDTreeMap α β z.fst) 1) (base : Interface) :=
  (ExtDTreeMap.instInterOfTransCmp.certified.total (β := β) (cmp := cmp)).fixArgs
    (A := Comparator α) (D := fun (z : Comparator α) => ExtDTreeMap α β z.fst)
    (R := fun (z : Comparator α) _ => ExtDTreeMap α β z.fst → ExtDTreeMap α β z.fst)
    (arity := 6) (flags := [true, true, false, true]) (extra := [false])
    (applied := ⟨1, by decide, by decide⟩)
    env represented arg base rfl (by decide) (by decide)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Computes.fixArgs Encoding.afterFreshRelease prefixCall_unique

end ReturnedFunction

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Array.instHAppendList

/-- The getter reads an initialized closure with an erased type parameter.
The recovered payload determines the whole instance. -/
example {α : Type u} (h : HAppend (Array α) (List α) (Array α)) :
    @Array.appendList α = @HAppend.hAppend _ _ _ h ↔
      h = (Array.instHAppendList : HAppend (Array α) (List α) (Array α)) :=
  (Array.instHAppendList.certified.total (α := α)).2.2.2.2 h

/-! A lifted eta expansion has no Lean declaration for its helper. Check
the equation at the source and the arity of the actual forwarding entry. -/

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instHMul

/-- A homogeneous operation becomes the corresponding heterogeneous operation. -/
example {α : Type u} [m : Mul α] :
    @Mul.mul α m = @HMul.hMul α α α instHMul :=
  (instHMul.certified.total (α := α)).1.2.1

/-- The returned code accepts two arguments and captures the second source slot. -/
example {α : Type u} [m : Mul α] :
    ∃ name symbol fn, CertiLean.EmitC.Partial.Forwarder.Computes
      instHMul.certified.input name symbol fn ⟨2, by decide, by decide⟩
      ⟨2, [1], rfl, by decide, by decide⟩ (@Mul.mul α m)
      (fun r => @HMul.hMul α α α r) instHMul :=
  ⟨_, _, _, instHMul.certified.total (α := α)⟩

namespace ReturnedFunction

open CertiLean.EmitC.Partial CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Supply one factor, then invoke the returned closure on the other.
The only remaining call contract is that of the application primitive
on the multiplication operation and the two factors. -/
example {α : Type u} [mul : Mul α] (env : Encoding (α → α → α) 1)
    (represented : ∃ m vs, env.reads m vs (@Mul.mul α mul)) (arg : Encoding α 1)
    (base : Interface) (silent : ∀ tr : base.Trace, tr = base.emptyTrace)
    (second : Value) (valid : Word second) (post : (α → α) → Memory.State → Value → Prop) :=
  let checked := instHMul.certified.total (α := α)
  let extend := checked.1.fixArgs
    (A := α → α → α) (D := fun _ => α) (R := fun _ _ => α → α)
    (arity := 3) (flags := [false]) (extra := [false])
    (applied := ⟨1, by decide, by decide⟩)
    env represented (fun _ => arg) base rfl (by decide) (by decide)
  fun call rep y run x first input survive tr c done step =>
    let law := (extend call rep y run x [first] input survive).2 tr c done step
    checked.2.invoke (i := instHMul.certified.input) (args := [second])
      (applied := ⟨1, by decide, by decide⟩) base silent post
      ((law _).mpr rfl) rfl rfl (by decide) (by simpa using valid)

/-- The same signature and a different application order. -/
@[instance_reducible] def flipped {α : Type u} [Mul α] : HMul α α α :=
  ⟨fun x y => Mul.mul y x⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flipped

run_elab
  if (← Lean.getEnv).contains `ReturnedFunction.flipped.certified.total then
    throwError "a reversed operand list passed the forwarding check"

end ReturnedFunction
