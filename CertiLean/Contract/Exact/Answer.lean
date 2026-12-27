/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Answer
public import CertiLean.Contract.Exact.Refs

/-!
# Rules with one outcome: the counts of a foreign call

A foreign call changes the counts of its arguments and then allocates its answer (`Contract.Answer`). The contract
leaves open where the new objects lie. The changes of the counts leave one memory (`Called.functional`), so the calls
with one answer start their allocations from the same memory.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (Answer ForeignCall)

theorem IncrementWords.functional : ∀ {words : List Value} {m out out' : Memory.State},
    IncrementWords words m out → IncrementWords words m out' → out = out'
  | [], _, _, _, first, second => first.trans second.symm
  | _ :: _, _, _, _, ⟨_, one, first⟩, ⟨_, other, second⟩ => by
    cases one.functional other
    exact IncrementWords.functional first second

theorem DecrementWords.functional : ∀ {words : List Value} {m out out' : Memory.State},
    DecrementWords words m out → DecrementWords words m out' → out = out'
  | [], _, _, _, first, second => first.trans second.symm
  | _ :: _, _, _, _, ⟨_, one, first⟩, ⟨_, other, second⟩ => by
    cases one.functional other
    exact DecrementWords.functional first second

/-- **The changes of the counts in a foreign call leave one memory.** -/
theorem Called.functional {ghost : MpzGhost} {c : ForeignCall} {inputs : List Answer} {x : Answer}
    {args : List Value} {m w w' : Memory.State} (first : Called ghost c inputs x args m w)
    (second : Called ghost c inputs x args m w') : w = w' := by
  obtain ⟨_, _, raised, lowered, marked⟩ := first.counts
  obtain ⟨_, _, raised', lowered', marked'⟩ := second.counts
  cases IncrementWords.functional raised raised'
  cases DecrementWords.functional lowered lowered'
  exact marked.functional marked'

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
