/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Promises
public import CertiLean.Contract.Others

/-!
# Rules with one outcome: the changes of other threads

A change of another thread is a step on the memory (`Contract.Moves`), at the block of each address. When these blocks
are given it leaves one memory (`Moves.functional`), unless it makes a new tree of objects: then the blocks that no
address names, and the bytes that an object leaves open, can differ.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (Change)

variable {names : SourceAddress → Block}

theorem WordOf.unique {v : Option SourceValue} {word word' : Value} (left : WordOf names v word)
    (right : WordOf names v word') : word = word' := by
  cases v with
  | none => exact left.trans right.symm
  | some => exact ValueRelation.target_unique left right

/-- **Every change of another thread but a new tree of objects leaves one memory**, when the block of each address is
given. -/
theorem Moves.functional {ghost : MpzGhost} {c : Change} {m out out' : Memory.State}
    (apart : ∀ start x parts, c ≠ .make start x parts) (left : Moves ghost names c m out)
    (right : Moves ghost names c m out') : out = out' := by
  cases left with
  | count _ _ _ _ _ store =>
    cases right with | count _ _ _ _ _ store' => exact Option.some.inj (store.symm.trans store')
  | free _ freed => cases right with | free _ freed' => exact Option.some.inj (freed.symm.trans freed')
  | make => exact absurd rfl (apart _ _ _)
  | cell related _ _ made shares =>
    cases right with
    | cell related' _ _ made' shares' =>
      cases ValueRelation.target_unique related related'
      obtain ⟨-, rfl⟩ := RefCell.det (.make _) ghost made made'
      exact shares.functional shares'
  | finish _ _ related _ _ _ stores =>
    cases right with
    | finish _ _ related' _ _ _ stores' =>
      cases ValueRelation.target_unique related related'
      exact stores.functional stores'
  | write _ _ related _ store =>
    cases right with
    | write _ _ related' _ store' =>
      cases related.unique related'
      exact Option.some.inj (store.symm.trans store')
  | force _ _ related _ _ stores =>
    cases right with
    | force _ _ related' _ _ stores' =>
      cases related.unique related'
      exact stores.functional stores'

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
