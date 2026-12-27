/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.NumberScalar
public import CertiLean.Contract.Rows.Inline.ColdTests
public import CertiLean.Contract.Rows.Inline.ToNat
public import CertiLean.Contract.Rows.Inline.NumberCalls

/-!
# Word operations for the trailing-zero counters

The runtime uses the standard library word operation only on nonzero
inputs. The MPZ method acts on the magnitude and returns a machine word.
Both operations count low zero bits without allocating a Lean number.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.TrailingZeros

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (signedIntType uint8Type)
open CertiLean.Source.Model (IntSmall intPayload)
open ObjectBody (object size var t1 t2 t3 t4 t5)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The first set bit of an integer is exactly the position where
divisibility by another factor of two fails. This excludes zero. -/
structure FirstBit (i : Int) (k : Nat) : Prop where
  divides : (2 : Int) ^ k ∣ i
  boundary : ¬ (2 : Int) ^ (k + 1) ∣ i

/-- The source count satisfies the bit contract at every nonzero input. -/
theorem first {i : Int} (nonzero : i ≠ 0) : FirstBit i i.trailingZeros :=
  ⟨Int.two_pow_trailingZeros_dvd nonzero,
    Int.two_pow_trailingZeros_add_one_not_dvd nonzero⟩

/-- No smaller exponent can be the boundary. -/
theorem FirstBit.unique {i : Int} {m n : Nat} (a : FirstBit i m) (b : FirstBit i n) :
    m = n := by
  have le {u v : Nat} (x : FirstBit i u) (y : FirstBit i v) : u ≤ v := by
    apply Nat.le_of_not_gt
    intro lt
    apply y.boundary
    apply Int.dvd_trans _ x.divides
    exact ⟨2 ^ (u - (v + 1)), by rw [← Int.pow_add, Nat.add_sub_of_le lt]⟩
  exact Nat.le_antisymm (le a b) (le b a)

/-- The C++ standard library on nonzero unsigned words. Its result is
an int in [0, 64). The zero input takes another branch in object.cpp. -/
def library : Contract.Entry where
  spec := ⟨"std::countr_zero<size_t>", [size], signedIntType⟩
  rule _ args m result out := ∃ (w : UInt64) (k : Nat),
    args = [.long w] ∧ FirstBit w.toNat k ∧ k < 64 ∧
      result = .int (UInt32.ofNat k) ∧ out = m

/-- The MPZ method on a borrowed pointer (runtime/mpz.h:301). The
two backends use mpz_scan1 or scan limbs (runtime/mpz.cpp:259–262,
918–923). The contract specifies only their nonzero inputs. Neither
operation allocates or boxes a Lean result. -/
def mpz : Contract.Entry where
  spec := ⟨"mpz_value(a).trailing_zeros()", [object], size⟩
  rule ghost args m result out := ∃ b i k,
    args = [.pointer b Offset.zero] ∧ ghost.mpzOf m b = some i ∧ FirstBit i k ∧
      k < 2 ^ 64 ∧ result = .long (UInt64.ofNat k) ∧ out = m

variable {p : CheckedProgram} {rt : Interface} {ghost : MpzGhost}
  {entries : List Contract.Entry} {m : Memory.State} {w : UInt64} {i : Int}

/-- A nonzero unsigned word has a count representable as a signed int. -/
theorem small (nonzero : w ≠ 0) : w.toNat.trailingZeros < 64 :=
  Nat.trailingZeros_lt_of_lt_two_pow (fun h => nonzero (UInt64.toNat_inj.mp h)) w.toNat_lt

/-- The count computed by the standard library, before promotion to size_t. -/
theorem wordCall (includes : ContractLayer.IncludesOf entries rt ghost)
    (member : library ∈ entries) (nonzero : w ≠ 0) (m : Memory.State) :
    rt.externalCall library.external [.long w] m rt.emptyTrace
      (.int (UInt32.ofNat w.toNat.trailingZeros)) m := by
  have nz : (w.toNat : Int) ≠ 0 := by
    have : w.toNat ≠ 0 := fun h => nonzero (UInt64.toNat_inj.mp h)
    omega
  have bit : FirstBit w.toNat w.toNat.trailingZeros := first nz
  obtain ⟨_, _, ⟨x, k, arg, other, _, rfl, rfl⟩, call⟩ :=
    includes.outcome member (arguments := [.long w]) (memory := m)
      (result := .int (UInt32.ofNat w.toNat.trailingZeros)) (finalMemory := m)
      ⟨w, _, rfl, bit, small nonzero, rfl, rfl⟩
  cases arg
  rw [bit.unique other]
  exact call

/-- Both natural and integer MPZ values use this one word read. -/
theorem mpzCall {b : Block} (includes : ContractLayer.IncludesOf entries rt ghost)
    (member : mpz ∈ entries) (read : ghost.mpzOf m b = some i) (nonzero : i ≠ 0)
    (fits : i.trailingZeros < 2 ^ 64) :
    rt.externalCall mpz.external [.pointer b Offset.zero] m rt.emptyTrace
      (.long (UInt64.ofNat i.trailingZeros)) m := by
  obtain ⟨_, _, ⟨_, _, _, arg, value, other, _, rfl, rfl⟩, call⟩ :=
    includes.outcome member (arguments := [.pointer b Offset.zero]) (memory := m)
      (result := .long (UInt64.ofNat i.trailingZeros)) (finalMemory := m)
      ⟨b, i, _, rfl, read, first nonzero, fits, rfl, rfl⟩
  cases arg
  cases Option.some.inj (read.symm.trans value)
  rw [(first nonzero).unique other]
  exact call

/-- A small positive int is unchanged by the conversion to size_t. -/
theorem promote {n : Nat} (bound : n < 64) (m : Memory.State) :
    (clightModel p rt).cast (.int (UInt32.ofNat n)) signedIntType size m =
      some (.long (UInt64.ofNat n)) := by
  have smallInt : IntSmall (n : Int) := by unfold IntSmall; omega
  have payload : intPayload (n : Int) = n := by unfold intPayload; omega
  have promoted := Contract.OfNat.scalarToInt64_taggedWord smallInt
  have residue : ((n : Int) % 2 ^ 64).toNat = n := by omega
  rw [payload, residue] at promoted
  have low : Word64.lowWord (taggedWord n >>> 1) = UInt32.ofNat n := by
    rw [Contract.OfNat.taggedWord_shiftRight (show n < 2 ^ 63 by omega)]
    apply UInt32.toNat_inj.mp
    simp [Word64.lowWord]
  rw [low] at promoted
  exact congrArg (fun x => some (Value.long x)) promoted

/-- The signed scalar branch of lean_int_trailing_zeros uses an unsigned
cast. Its LP64 sign extension preserves the position of the first set bit. -/
theorem scalarCount (smallInt : IntSmall i) :
    (Word32.toLong .signed (Word64.lowWord (taggedWord (intPayload i) >>> 1))).toNat.trailingZeros =
      i.trailingZeros := by
  have fits : i.natAbs < 2 ^ 64 := by unfold IntSmall at smallInt; omega
  have nonnegative := Int.emod_nonneg i (show (2 : Int) ^ 64 ≠ 0 by decide)
  have bounded := Int.emod_lt_of_pos i (show (0 : Int) < 2 ^ 64 by decide)
  have cast : (i % 2 ^ 64).toNat = (i % 2 ^ 64).natAbs := by omega
  rw [Contract.OfNat.scalarToInt64_taggedWord smallInt, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), cast,
    ← Int.trailingZeros_eq_natAbs, Contract.Number.trailingZeros_unsigned fits]

/-- Lean 4.37.0, runtime/object.cpp, lines 1732–1734, with the zero
constant converted to size_t for the comparison.
```cpp
static size_t trailing_zeros(size_t n) {
    return n == 0 ? 0 : std::countr_zero(n);
}
``` -/
def helper : Clight.Function where
  returnType := size
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "n", size)]
  variables := []
  temporaries := [(t1, signedIntType)]
  body := .ifThenElse (.binary .equal (var "n" size) (.constLong 0 size) signedIntType)
    (.return (some (.constInt 0 signedIntType)))
    (.sequence
      (.call (some t1) (.variable (cName library.spec.name)
        (.function [size] signedIntType Clight.defaultCallingConvention)) [var "n" size])
      (.return (some (.tempVariable t1 signedIntType))))

/-- On zero the helper returns zero directly. On every other word it
calls the standard library and promotes its signed result to size_t. -/
theorem helperReads
    (target : ExternalTarget p helper (cName library.spec.name) library.external [size]
      signedIntType Clight.defaultCallingConvention)
    (includes : ContractLayer.IncludesOf entries rt ghost) (member : library ∈ entries)
    (m : Memory.State) (w : UInt64) :
    Reads p rt m helper [.long w] (.long (UInt64.ofNat w.toNat.trailingZeros)) := by
  refine .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun temps => ?_
  have check : HasValue p rt m (declaredParameterValue? helper.parameters [.long w]) temps
      (.binary .equal (var "n" size) (.constLong 0 size) signedIntType)
      (Scalar.valueOfBool (decide (w = 0))) :=
    .binary (.first ObjectBody.size_same) (.long 0 _) (ObjectBody.equal_words _ _)
  by_cases zero : w = 0
  · subst w
    exact .ifThenElse true check (fun _ => rfl)
      (.return (.int 0 _) (fun _ => rfl))
  rw [decide_eq_false zero] at check
  exact .ifThenElse false check (fun _ => rfl) <| .sequence <|
    .external target (.cons (.first ObjectBody.size_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, wordCall includes member zero _⟩) <| .next <|
    .return (.temporary (ite_eq_left rfl)) (promote (small zero))

/-- The only numerical allocation contract used by the result conversion
is lean_big_usize_to_nat (runtime/object.cpp:1425–1431). -/
def allocate : Contract.Entry := Contract.NatArith.family.entry .usizeToNat

/-- A large size_t is converted to a new natural object with a live count.
Only the contract of lean_big_usize_to_nat is needed for this operation. -/
theorem largeCall (includes : ContractLayer.IncludesOf entries rt ghost)
    (member : allocate ∈ entries) (ready : Contract.Satisfiable ghost m)
    (large : Source.Model.bound ≤ w.toNat) :
    ∃ v out, m.PreservesExistingBlocks out ∧ ReturnsNat ghost m w.toNat out v ∧
      rt.externalCall allocate.external [.long w] m rt.emptyTrace v out := by
  have dom : Contract.NatArith.family.Domain .usizeToNat ghost m [.long w] w.toNat :=
    ⟨w, rfl, large, rfl⟩
  obtain ⟨_, _, rule⟩ := Contract.NatArith.family.admits_of_satisfiable ready dom trivial
  obtain ⟨v, out, ⟨_, other, result⟩, call⟩ := includes.outcome member rule
  rw [← Contract.NatArith.family.domain_unique dom other] at result
  have made : Contract.NatArith.Returns ghost m .built w.toNat v out := result
  have read := Contract.NatArith.natOf_of_returns made
  rcases made with ⟨small, _, _⟩ | ⟨_, rfl, alloc, _, _, count, writable⟩
  · exact absurd small (Nat.not_lt.mpr large)
  exact ⟨_, out, alloc.preservesExistingBlocks,
    ⟨read, fun _ => ⟨_, rfl, Nat.le_refl _, alloc.freshBlockValid, count, writable⟩⟩, call⟩

/-- The linked lean_usize_to_nat (lean.h:1708–1713), including its slow
path. The proof requires just the one allocation contract. -/
theorem convert (within : (ToNat.code .usize).In p)
    (framed : ghost.Framed) (includes : ContractLayer.IncludesOf entries rt ghost)
    (member : allocate ∈ entries)
    (ready : ∀ t, m.PreservesExistingBlocks t → Contract.Satisfiable ghost t)
    (w : UInt64) :
    Returned p rt ToNat.usizeFunction [.long w] m (ReturnsNat ghost m w.toNat) := by
  by_cases small : w.toNat < Source.Model.bound
  · exact ToNat.usize_small within.nodup (within.callee (.head _)) small
  have large := Nat.not_lt.mp small
  refine returned_of_bodyRuns (List.pairwise_singleton _ _)
    (fun _ h => by cases List.mem_singleton.mp h; exact .long _ _) rfl
    ⟨fun _ => rfl, trivial⟩ fun {_ temps body} entered _ => ?_
  obtain ⟨v, out, kept, result, call⟩ := largeCall includes member (ready body entered) large
  have target : ExternalTarget p ToNat.usizeFunction NatArithRun.lp64LiteralIds.bigUSizeToNat
      allocate.external [size] object Clight.defaultCallingConvention :=
    ⟨within.nodup, within.callee (.tail _ (.head _)), by decide +kernel⟩
  have check : HasValue p rt body
      (declaredParameterValue? ToNat.usizeFunction.parameters [.long w]) temps
      (Clight1.LiteralHeader.smallNatCondition LP64ClightContext.context NatArithRun.lp64LiteralIds)
      (.int Word32.zero) :=
    .binary (.first ObjectBody.size_same)
      (.binary (.long _ _) (.int _ _) (Clight1Literal.sizeMaximum_shiftRight p rt))
      (ToNat.compare_large large)
  exact .ifThenElse (decision := false) (check body (.refl _)) rfl <|
    .sequence <| .external target
      (HasValues.cons (.first ObjectBody.size_same) (fun _ => rfl) .nil body (.refl _))
      (kept.outside _) call <| .next <|
    .return (value?_set ..)
      (NatArithBig.castedValue_of_natOf Program.GeneratedMainInlineHeader.identifiers result.1 _)
      fun final leaves => result.leaves framed entered leaves

end CertiLean.Tactic.Header.Inline.TrailingZeros
