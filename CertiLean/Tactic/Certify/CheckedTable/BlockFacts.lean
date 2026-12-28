/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Tables

/-!
# Carrying additional block facts through header calls

An extra heap invariant for the blocks of selected objects can accompany the
ordinary route tie. Arithmetic allocates only big numbers, so a separate
freshness condition on those objects suffices for the table laws.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete

/-- Require a block predicate alongside an existing heap invariant. -/
def Along (held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  good w s m ∧ AtBlocks held w s m

/-- The fresh object must satisfy the additional predicate at its block. -/
def Fresh (held fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (w : BlockAllocation) (o : CertiLean.Runtime.HeapObject) (m : Memory.State) (p : Block) : Prop :=
  fresh w o m p ∧ held w o m p

variable {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {held fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- Count writes preserve both invariants. -/
theorem increment (fact : BlockFact held) (inc : KeepsIncrementZero good) :
    KeepsIncrementZero (Along held good) :=
  inc.and (AtBlocks.keepsIncrementZero fact)

/-- Replacing one object preserves the additional facts at all the other blocks. -/
theorem alongReplace (fact : BlockFact held) (rep : KeepsReplacement fresh good) :
    KeepsReplacement (Fresh held fresh) (Along held good) := by
  have other : KeepsReplacement held (AtBlocks held) := AtBlocks.keepsInsert.keepsReplacement
    (AtBlocks.keepsErase fact.transport) (KeepsJump.up (AtBlocks.keepsJump fact.transport))
  intro _ _ _ _ _ _ _ _ _ relation found le kept new h
  exact ⟨rep relation found le kept new.1 h.1, other relation found le kept new.2 h.2⟩

/-- Regular allocation preserves the new invariant when each fresh block has it. -/
theorem alongAllocate (fact : BlockFact held) (alloc : KeepsAllocation fresh good) :
    KeepsAllocation (Fresh held fresh) (Along held good) :=
  KeepsAllocation.and alloc (AtBlocks.keepsAllocation fact.transport)

/-- Extend the arithmetic table laws by any block fact available at fresh big numbers. -/
theorem tableKeeps {ghost : MpzGhost} {base : BlockAllocation} (fact : BlockFact held)
    (mpz : ∀ w n m p, held w (CertiLean.Source.Model.intObject n) m p)
    (laws : TableKeeps ghost base good) : TableKeeps ghost base (Along held good) where
  tie := fun _ _ _ h => laws.tie h.1
  increment := increment fact laws.increment
  jump := KeepsJumpUp.and laws.jump (KeepsJump.up (AtBlocks.keepsJump fact.transport))
  mpz := (alongAllocate fact laws.mpz).mono fun w _ m p h => by
    refine ⟨h, ?_⟩
    obtain ⟨n, rfl, _⟩ := h
    exact mpz w n m p

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks
