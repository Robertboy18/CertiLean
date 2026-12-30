/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.LayoutQuery
public meta import CertiLean.Contract.Rows.Inline.ToNat
public import CertiLean.Contract.Rows.Inline.LayoutQuery
public import CertiLean.Contract.Rows.Inline.ToNat
import all Lean.Runtime

/-!
# Runtime bounds returned through natural conversions

In runtime/object.cpp, lines 2918–2924, one bound is passed through
lean_unsigned_to_nat and the other directly through lean_usize_to_nat.
On LP64 the largest small natural takes the immediate branch, as does 16.
Neither query calls the large-number allocator.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Query

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.EmitC CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Header.NatArithRun (lp64InitializationIds lp64LiteralIds)
open ObjectBody (straight object size t1)
open ScalarClight (signedIntType uint32Type)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The size conversion takes a small input on both paths. -/
def converter : Clight.Ident × Clight.GlobDef :=
  (lp64LiteralIds.usizeToNat, .function (.internal ToNat.usizeFunction))

/-- The unsigned conversion in lean.h, lines 1714–1716. -/
def fromUnsigned : Clight.Function :=
  straight object [(cName "n", uint32Type)]
    [⟨t1, converter.1, ToNat.usizeFunction, [.variable (cName "n") uint32Type]⟩]
    (.tempVariable t1 object)

/-- lean_closure_max_args returns lean_unsigned_to_nat((unsigned)16). -/
def closure : Code where
  symbol := "lean_closure_max_args"
  function := straight object [(cName "_unit", object)]
    [⟨t1, cName "lean_unsigned_to_nat", fromUnsigned,
      [.cast (.constInt 16 signedIntType) uint32Type]⟩] (.tempVariable t1 object)
  callees := [(cName "lean_unsigned_to_nat", .function (.internal fromUnsigned)), converter, box]

/-- lean_max_small_nat passes SIZE_MAX >> 1 to the size conversion. -/
def small : Code where
  symbol := "lean_max_small_nat"
  function := straight object [(cName "_unit", object)]
    [⟨t1, converter.1, ToNat.usizeFunction,
      [.binary .shiftRight (.constLong 18446744073709551615 size) ScalarClight.one size]⟩]
    (.tempVariable t1 object)
  callees := [converter, box]

variable {p : CheckedProgram} {rt : Interface} {m : Memory.State}

/-- On a small input the conversion needs only lean_box. -/
private theorem immediate {w : UInt64} (below : w.toNat < Source.Model.bound)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (member : box ∈ p.input.definitions) :
    Reads p rt m ToNat.usizeFunction [.long w] (.long (taggedWord w.toNat)) :=
  (NatAdd.computes_usizeToNat_small lp64InitializationIds (literalIds := lp64LiteralIds)
    (by decide +kernel) (by decide +kernel) ⟨names, member, by decide +kernel⟩ below).reads m

/-- On LP64 every unsigned argument widens to a small natural. -/
theorem unsigned_reads (within : closure.In p) (n : UInt32) :
    Reads p rt m fromUnsigned [.int n] (.long (taggedWord n.toNat)) := by
  have below : (Word32.toLong .unsigned n).toNat < Source.Model.bound := by
    simp [Word32.toLong]
    change n.toNat < 2 ^ 63
    have := n.toNat_lt
    omega
  have result := immediate (rt := rt) (m := m) below within.nodup
    (within.callee (.tail _ (.tail _ (.head _))))
  have eq : (Word32.toLong .unsigned n).toNat = n.toNat := by simp [Word32.toLong]
  rw [eq] at result
  exact .of_body (show [cName "n"].Nodup from List.pairwise_singleton _ _) rfl rfl
    ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.head _)), by decide +kernel⟩
      (.cons (.first (by decide +kernel)) (fun _ => rfl) .nil) result <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- The query that takes the unsigned path returns 16. -/
@[inline_row Lean.closureMaxArgsFn]
theorem closure_refines :
    Refines (.given ``Lean.closureMaxArgsFn (answer (.tagged 16))) Untied closure := by
  refine refines ⟨by decide +kernel, by decide +kernel, by simp [closure]⟩ rfl (by passes) ?_
  intro p rt m a within
  refine ⟨_, ?_, .tagged _ (by decide), trivial⟩
  exact .of_body (show [cName "_unit"].Nodup from List.pairwise_singleton _ _) rfl rfl
    ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.cast (.int _ _) fun _ => rfl) (fun _ => rfl) .nil)
      (unsigned_reads within 16) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- The word size calculation gives the greatest tagged payload, exactly
at the boundary of the fast path of lean_usize_to_nat. -/
@[inline_row Lean.maxSmallNatFn]
theorem small_refines :
    Refines (.given ``Lean.maxSmallNatFn (answer (.tagged (2 ^ 63 - 1)))) Untied small := by
  refine refines ⟨by decide +kernel, by decide +kernel, by simp [small]⟩ rfl (by passes) ?_
  intro p rt m a within
  refine ⟨_, ?_, .tagged _ (by decide), trivial⟩
  exact .of_body (show [cName "_unit"].Nodup from List.pairwise_singleton _ _) rfl rfl
    ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.binary (.long _ _) (.int _ _) (Clight1Literal.sizeMaximum_shiftRight p rt))
        (fun _ => rfl) .nil)
      (immediate (w := Clight1Literal.smallNatLimitWord) (by decide +kernel)
        within.nodup (within.callee (.tail _ (.head _)))) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

end CertiLean.Tactic.Header.Inline.Query
