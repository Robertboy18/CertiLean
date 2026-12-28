/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Address.Placement
public import CertiLean.Contract.Rows.Inline.Address
public import CertiLean.Source.Claim.AllTables
import all Init.Util

/-!
# Address observations in a caller's graph

The address view is a parameter of the execution. The source reads
the placement through the entry world's object map. The C operation
uses it directly on the pointer produced by the checked cast. World
extension preserves the map on all entry objects.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean

variable {p : Placement} {base now : BlockAllocation}
  {a b : SourceValue} {x y : UInt64} {v : Value}

/-- The immediate case is total on LP64 payloads. A heap observation
requires a location for this entry object. -/
inductive Read (p : Placement) (base : BlockAllocation) : SourceValue → UInt64 → Prop
  | tagged (n : Nat) (fits : n < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64) :
      Read p base (.tagged n) (taggedWord n)
  | heap {a : SourceAddress} {x : UInt64} (below : a < base.sourceNext)
      (placed : p.atOffset (base.embedding a) .zero = some x) : Read p base (.heap a) x

/-- A placed heap address cannot be the representation of any immediate. -/
theorem Read.not_tagged {b : Block} (base : p.atOffset b .zero = some x) (n : Nat) :
    x ≠ taggedWord n := by
  intro same
  subst x
  have wrong := (Placement.even base).2
  rw [taggedWord_mod_two] at wrong
  exact absurd wrong (by decide)

/-- The comparison in the caller observes exact aliasing, including the
mixed and two-immediate cases. -/
theorem Read.equal_iff (left : Read p base a x) (right : Read p base b y) :
    x = y ↔ a = b := by
  cases left with
  | tagged n fits =>
    cases right with
    | tagged m bound =>
      exact ⟨fun same => congrArg _ (Source.Claim.taggedWord_injective fits bound same),
        fun same => by cases same; rfl⟩
    | heap _ placed => exact ⟨fun h => absurd h.symm (not_tagged placed n), nofun⟩
  | heap below placed =>
    cases right with
    | tagged n _ => exact ⟨fun h => absurd h (not_tagged placed n), nofun⟩
    | heap other next =>
      rw [Placement.equal_iff placed next]
      constructor
      · exact fun ⟨h, _⟩ => congrArg _ (base.embedding.address_unique below other h)
      · intro same
        cases same
        exact ⟨rfl, rfl⟩

/-- A later world gives the same numeric observation of the represented
object, even if it has created new blocks in the meantime. -/
theorem Read.target (read : Read p base a x) (ext : base.Extends now)
    (rep : now.ValueRelation a v) : p.word v = some x := by
  cases read with
  | tagged =>
    cases rep.representation
    exact Placement.tagged _ _
  | heap below placed =>
    cases rep.representation
    rw [ext.toBlock_eq below]
    exact placed

/-- Execute the existing opaque-token observation on a live object
before requesting the numeric ABI result. The object is borrowed. -/
def Step (p : Placement) (base : BlockAllocation) (args : List SourceValue)
    (s t : CertiLean.Runtime.State) (r : SourceValue) : Prop :=
  ∃ a x, Tactic.Header.Inline.Address.observe args s t a ∧
    (∀ b, a = .heap b → (s.heap b).isSome) ∧ Read p base a x ∧ r = .scalar (.usize x)

/-- The erased type argument is omitted from the external call. -/
def table (p : Placement) (base : BlockAllocation) : Source.Model.CallTable Unit where
  name _ := ``ptrAddrUnsafe
  symbol _ := "lean_ptr_addr"
  dropped _ := [true, false]
  Step _ := Step p base
  name_inj _ := Subsingleton.elim _ _

/-- Taking an address leaves locals, object data and counts unchanged. -/
theorem unchanged {args : List SourceValue} {s t : CertiLean.Runtime.State}
    (obs : Step p base args s t a) : t = s := by
  obtain ⟨_, _, ⟨_, _, _, same⟩, _⟩ := obs
  exact same

end CertiLean.CompCert.V318.Concrete.Runtime.Address
