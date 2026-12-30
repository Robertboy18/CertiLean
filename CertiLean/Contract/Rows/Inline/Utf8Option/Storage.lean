/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Claim
public import CertiLean.Simulation.Concrete.Main.Init

/-!
# A one-field constructor containing a tagged word

The caller chooses the extended allocation world after the function
returns. A tagged field is independent of its embedding, so the store
establishes the exact constructor relation in every such world.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Option

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.EmitC

def cell (c : Char) : CertiLean.Runtime.HeapObject :=
  ⟨⟨.singleThreaded 1, 1, 1⟩, .constructor [.tagged c.val.toNat] [] []⟩

theorem valid (c : Char) : (cell c).Valid RuntimeLimits.lean64 := by
  exact ⟨Nat.zero_lt_succ _, by change 1 ≤ _; decide, rfl, by change 1 < _; decide, by decide, by simp [CertiLean.Runtime.allObjectValues,
    CertiLean.Runtime.Value.IsObject]⟩

variable {ids : ProjectionHeaderClight.Identifiers} {entry allocated stored : Memory.State}
    {ce : CompositeEnvironment}

theorem singleton {tag n : Nat} (fit : tag < 256) (small : n < Source.Model.bound)
    (allocation : ConstructorAllocationMemory entry allocated tag 1 0 0)
    (store : Memory.assign ce ids.objectPointerType allocated entry.nextBlock
      (Layout.constructorObjectFieldOffset 0) .full (.long (taggedWord n)) stored)
    (w : BlockAllocation) :
    EmbeddedConstructorBlockRelation ids w.embedding ⟨.singleThreaded 1, tag, 1⟩
      [.tagged n] [] [] stored entry.nextBlock := by
  have init : EmbeddedConstructorPrefixRelation ids w.embedding tag [.tagged n]
      0 allocated entry.nextBlock := by
    refine ⟨allocation.validBlock, Nat.lt_trans fit (by decide), allocation.tagRead fit,
      Nat.zero_le _, allocation.objectFieldWritable, fun _ _ h => absurd h (Nat.not_lt_zero _), ?_⟩
    rintro (_ | i) v eq
    · cases eq
      trivial
    · simp at eq
  have full := init.advance (sourceValue := .tagged n) (by decide) rfl
    ⟨.tagged n small, trivial⟩ trivial store
  exact ⟨full.embeddedConstructorRelation rfl,
    allocation.constructorHeaderRelation.objectFieldAssignment (by decide) store⟩

def answer (ids : ProjectionHeaderClight.Identifiers) (entry : Memory.State) :
    Option Char → Memory.State → Value → Prop
  | none, _, v => v = .long 1
  | some c, m, v => ∃ b, v = .pointer b Offset.zero ∧ ¬ entry.validBlock b ∧ m.validBlock b ∧
      ∀ w : BlockAllocation, EmbeddedConstructorBlockRelation ids w.embedding (cell c).header
        [.tagged c.val.toNat] [] [] m b

end CertiLean.Tactic.Header.Inline.Utf8Option
