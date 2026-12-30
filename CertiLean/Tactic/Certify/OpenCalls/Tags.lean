/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.OpenCalls.Provided
public import CertiLean.EndToEnd.CalleeEntry
public import CertiLean.Simulation.Concrete.Cases.ObjTagNat

/-!
# Borrowed constructor tags among the imports of a checked caller

The source reads `objectTag?`. The external contract computes the same
scalar from the LP64 tagged word or the packed header in the actual
memory. Neither step consumes the argument. The caller still requires
this exact contract for the imported C symbol.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

/-- An operation on one borrowed object. Erased parameters may occur
anywhere in the source argument list. Every possible tag gives the
declared scalar type. -/
structure Tags (item : Import) where
  eval : Nat → CertiLean.Runtime.Scalar
  retained : item.dropped.count false = 1
  arguments : item.arguments = [objectPointer]
  prototyped : item.unprototyped = false
  scalar : Name
  declared : item.scalar = some scalar
  result : ∀ tag, (eval tag).impureType = .const scalar []
  abi : ((Direct.ofImpureType? (.const scalar [])).bind fun ty =>
    (ToClight.ofType LP64ClightContext.context ty).toOption) = some item.result

namespace Tags

/-- The common case of an imported predicate with a byte result.
The mask is checked even when the declaration erases arguments. -/
def predicate (name : Name) (symbol : String) (test : Nat → Bool)
    (dropped : List Bool := [false]) (one : dropped.count false = 1 := by rfl) :
    Tags ⟨name, symbol, dropped, [objectPointer], ScalarClight.uint8Type, some ``UInt8, false⟩ where
  eval tag := .uint8 (test tag).toUInt8
  retained := one
  arguments := rfl
  prototyped := rfl
  scalar := ``UInt8
  declared := rfl
  result _ := rfl
  abi := by
    change (ToClight.ofType _ .uint8).toOption = _
    rw [ToClight.ofType]
    rfl

/-- Decode the unsigned discriminant. A pointer must designate the
object base. A tagged immediate must fit the source tag domain. -/
def read? (m : Memory.State) : Value → Option Nat
  | .long word =>
    if word % 2 = 1 ∧ word.toNat / 2 < UInt32.size then some (word.toNat / 2) else none
  | .pointer b offset => do
    guard (offset = .zero)
    let .int tag ← Memory.dereferenceLocation ProjectionHeaderClight.signedIntType m b
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) | none
    return tag.toNat
  | _ => none

/-- Odd words in the discriminant domain decode without truncation. -/
theorem read_tagged (m : Memory.State) {tag : Nat} (fits : tag < UInt32.size) :
    read? m (.long (taggedWord tag)) = some tag := by
  have bound : 2 * tag + 1 < UInt64.size := by
    change tag < 2 ^ 32 at fits
    change 2 * tag + 1 < 2 ^ 64
    omega
  have half : (taggedWord tag).toNat / 2 = tag := by
    rw [taggedWord, UInt64.toNat_ofNat_of_lt' bound]
    omega
  simp [read?, taggedWord_mod_two, half, fits]

/-- The constructor relation supplies the exact packed header read
independently of reference count, allocation order or aliasing. -/
theorem read_of_related {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {a : BlockAllocation} {s : CertiLean.Runtime.State}
    {m : Memory.State} {x : SourceValue} {v : Value} {tag : Nat}
    (relation : AllocationStateRelation ids reserved a s m) (related : a.ValueRelation x v)
    (source : Source.Model.objectTag? s x = some tag) :
    read? m v = some tag := by
  obtain ⟨disc, found⟩ := Source.Model.objectTag?_eq_some.mp source
  have representation := related.representation
  cases disc with
  | tagged payload fits =>
    cases Option.some.inj (show some payload = some tag from found)
    cases representation
    exact read_tagged _ fits
  | heap address obj lookup os us bytes constructor =>
    have same : obj.header.tag = tag := by
      simpa [CertiLean.Runtime.Value.caseTag?, lookup] using found
    subst tag
    have layout := (relation.constructors address obj os us bytes lookup constructor).layout
    have tagRead := layout.tagRead
    unfold Memory.dereference at tagRead
    cases representation
    simp [read?, guard, tagRead, UInt32.toNat_ofNat_of_lt' layout.tagFits]

variable {item : Import} (query : Tags item)

/-- Source and external operations. The contract reads only actual
arguments and memory and returns the ABI encoding of the scalar. -/
def implementation : Implementation where
  step args s t v := t = s ∧ ∃ x tag, presentBy item.dropped args = [x] ∧
    Source.Model.objectTag? s x = some tag ∧ v = .scalar (query.eval tag)
  rule _ args m v out := out = m ∧ ∃ word tag, args = [word] ∧
    read? m word = some tag ∧ v = scalarValue (query.eval tag)
  parts part := part = fun _ _ _ _ _ => True

/-- A fixed input word and memory determine the scalar and the entire
memory after the call. -/
theorem deterministic (ghost : MpzGhost) : Contract.Det (query.implementation.rule ghost) := by
  rintro _ _ _ _ _ _ ⟨rfl, word, tag, rfl, read, rfl⟩ ⟨rfl, other, k, eq, got, rfl⟩
  cases eq
  cases Option.some.inj (read.symm.trans got)
  exact ⟨rfl, rfl⟩

/-- Each supported source read has an outcome. Every outcome for the
actual memory leaves the allocation intact and returns the same scalar. -/
theorem agrees (origin : BlockAllocation) : Agrees origin item query.implementation where
  effect _ _ _ _ h := by
    obtain ⟨rfl, _⟩ := h
    exact ⟨.refl _, CertiLean.Runtime.State.keepsConstructors_law.refl _⟩
  frame _ _ _ _ h := by obtain ⟨rfl, _⟩ := h; exact fun _ => rfl
  typed ty _ _ _ _ h := by
    obtain ⟨_, _, tag, _, _, rfl⟩ := h
    rw [query.declared] at ty
    change _ = Expr.const query.scalar [] at ty
    rw [ty, ← query.result tag]
    exact .scalar _
  refines h := by
    obtain ⟨rfl, x, tag, same, source, rfl⟩ := h
    intro need codes strings ghost initial ids _
    refine .of_part rfl fun reserved a m words relation tied _ args => ?_
    rw [same] at args
    cases args with
    | @cons _ word _ _ related tail =>
      cases tail
      have read := read_of_related relation related source
      have chosen : query.implementation.rule ghost [word] m (scalarValue (query.eval tag)) m :=
        ⟨rfl, word, tag, rfl, read, rfl⟩
      refine ⟨⟨_, _, chosen, trivial⟩, ?_⟩
      rintro _ _ ⟨returned, _⟩
      obtain ⟨rfl, rfl⟩ := query.deterministic ghost chosen returned
      exact ⟨a, .refl relation tied, valueRelation_scalarValue _ _, trivial⟩

end Tags

end CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls
