/- Released under the Apache 2.0 license as described in the file LICENSE. -/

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

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Array.instHAppendList

/-- The getter reads an initialized closure with an erased type parameter.
The recovered payload determines the whole instance. -/
example {α : Type u} (h : HAppend (Array α) (List α) (Array α)) :
    @Array.appendList α = @HAppend.hAppend _ _ _ h ↔
      h = (Array.instHAppendList : HAppend (Array α) (List α) (Array α)) :=
  (Array.instHAppendList.certified.total (α := α)).2.2.2.2 h
