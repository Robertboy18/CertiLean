/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Refs
public import CertiLean.Contract.PromiseCall

/-!
# The contracts of promises have one outcome

`lean_io_promise_resolve` and `lean_io_promise_result_opt` have one result and one memory, for the calling thread alone
(`PromiseCall.det`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (PromiseOp)

/-- The stores of a value into a task leave one memory. -/
theorem PromiseCall.Stores.functional {t : Block} {v : Value} {m out out' : Memory.State}
    (left : PromiseCall.Stores t v m out) (right : PromiseCall.Stores t v m out') : out = out' := by
  obtain ⟨_, a, b⟩ := left
  obtain ⟨_, a', b'⟩ := right
  cases Option.some.inj (a.symm.trans a')
  exact Option.some.inj (b.symm.trans b')

/-- A promise has one task. -/
theorem PromiseCall.PromiseBlock.unique {m : Memory.State} {p t t' : Block} (left : PromiseCall.PromiseBlock m p t)
    (right : PromiseCall.PromiseBlock m p t') : t = t' := by
  cases Option.some.inj (left.result.symm.trans right.result)
  rfl

/-- **`IO.Promise.resolve` and `IO.Promise.result?` have one outcome**, for the calling thread alone. -/
theorem PromiseCall.det (op : PromiseOp) (ghost : MpzGhost) : Det ((PromiseCall.entry op).rule ghost) := by
  intro args m v v' out out' left right
  cases op with
  | resolve =>
    obtain ⟨_, _, _, rfl, rfl, block, -, left⟩ := left
    obtain ⟨_, _, _, eq, rfl, block', -, right⟩ := right
    cases eq
    cases block.unique block'
    refine ⟨rfl, ?_⟩
    rcases left with ⟨none, -, _, marks, stores⟩ | ⟨⟨_, some, ne⟩, left⟩ <;>
      rcases right with ⟨none', -, _, marks', stores'⟩ | ⟨⟨_, some', ne'⟩, right⟩
    · cases marks.functional marks'
      exact stores.functional stores'
    · exact absurd (Option.some.inj (some'.symm.trans none)) ne'
    · exact absurd (Option.some.inj (some.symm.trans none')) ne
    · exact left.functional right
  | result =>
    obtain ⟨_, _, rfl, rfl, block, left⟩ := left
    obtain ⟨_, _, eq, rfl, block', right⟩ := right
    cases eq
    cases block.unique block'
    exact ⟨rfl, left.functional right⟩

instance PromiseCall.entry_exact {op : PromiseOp} : (PromiseCall.entry op).Exact :=
  .of_one fun first second => PromiseCall.det op _ first second

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
