/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Simulation.Rows.Row
public import CertiLean.Contract.Rows.Inline.MulMod.Loop

/-!
# The portable `UInt64.mulMod` implementation

The row covers lean.h:2371–2394 on targets without `__SIZEOF_INT128__`.
The alternate 128-bit implementation is outside the claim. Modulus
zero returns the wrapping product and modulus one returns zero. For
every other modulus the proof executes the entire double-and-add loop
on the allocated parameter and local blocks.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.MulMod

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Laws
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {mem : Memory.State}
  {f : Frame locals} {a b m : UInt64}

theorem Holds.body (h : Holds f mem ⟨a, b, m, none⟩) :
    ∃ final, Runs (clightModel p rt) locals uint64Type function.body temps mem
      (.returned (.long (a.mulMod b m)) final) := by
  obtain ⟨v, test, first⟩ := eqZero (p := p) (rt := rt) m mem
  have entry : EvalExpr (clightModel p rt) locals temps mem
      (.binary .equal Slot.modulus.read zero signedIntType) v :=
    .binary (h.read .modulus rfl) .constInt test
  by_cases hz : m = 0
  · subst m
    have answer : a.mulMod b 0 = a * b := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mulMod_zero, UInt64.toNat_mul]
    rw [answer]
    have value : EvalExpr (clightModel p rt) locals temps mem product (.long (a * b)) :=
      .binary (h.read .a rfl) (h.read .b rfl) (times _ _ _)
    exact ⟨mem, .sequenceReturn (.ifThenElse entry first
      (.returnSome value (UIntWidth.uint64.castedValue _ mem)))⟩
  rw [decide_eq_false hz] at first
  obtain ⟨v', test', second⟩ := eqOne (p := p) (rt := rt) m mem
  have early : EvalExpr (clightModel p rt) locals temps mem
      (.binary .equal Slot.modulus.read one signedIntType) v' :=
    .binary (h.read .modulus rfl) .constInt test'
  by_cases hu : m = 1
  · subst m
    have answer : a.mulMod b 1 = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mulMod hz, UInt64.toNat_one,
        Nat.mod_one, UInt64.toNat_zero]
    rw [answer]
    exact ⟨mem, .sequence (.ifThenElse entry first .skip)
      (.sequenceReturn (.ifThenElse early second (.returnSome .constInt (zero_cast mem))))⟩
  rw [decide_eq_false hu] at second
  obtain ⟨final, run⟩ := h.start (temps := temps) hz
  exact ⟨final, .sequence (.ifThenElse entry first .skip)
    (.sequence (.ifThenElse early second .skip) run)⟩

/-- Clight1 binds three inputs and allocates one uninitialized result.
Distinct local names get distinct blocks at function entry. -/
theorem entered {initial : Memory.State}
    (entry : FunctionEntry1 (clightModel p rt) (allocator p rt) function
      [.long a, .long b, .long m] initial locals temps mem) :
    ∃ f : Frame locals, Holds f mem ⟨a, b, m, none⟩ := by
  have separated : LocalEnvironment.BlocksInjective locals :=
    (functionEntryLocalBlocksInjective p rt) entry
  have typ : ByValueType uint64Type := by constructor
  obtain ⟨xa, la, ra⟩ := entry.parameterDereference (assignmentSeparation p rt)
    separated (.head _ _)
    ((byValueAssignment p rt).byValueReadback typ (UIntWidth.uint64.castedValue a))
  obtain ⟨xb, lb, rb⟩ := entry.parameterDereference (assignmentSeparation p rt)
    separated (.tail _ _ _ (.head _ _))
    ((byValueAssignment p rt).byValueReadback typ (UIntWidth.uint64.castedValue b))
  obtain ⟨xm, lm, rm⟩ := entry.parameterDereference (assignmentSeparation p rt)
    separated (.tail _ _ _ (.tail _ _ _ (.head _ _)))
    ((byValueAssignment p rt).byValueReadback typ (UIntWidth.uint64.castedValue m))
  obtain ⟨xr, lr⟩ := entry.variableLookup (List.mem_singleton_self (Slot.result.id, uint64Type))
  let block : Slot → Block
    | .a => xa
    | .b => xb
    | .modulus => xm
    | .result => xr
  have lookup : ∀ x : Slot, locals x.id = some (block x, uint64Type) := by
    intro x
    cases x
    · exact la
    · exact lb
    · exact lm
    · exact lr
  let f : Frame locals := ⟨block, lookup, fun diff eq =>
    diff (Slot.id_injective (separated (lookup _) (lookup _) eq))⟩
  refine ⟨f, Memory.functionEntry_localAllocationInvariant p rt entry, ?_⟩
  intro x v known
  cases x
  · obtain rfl := Option.some.inj known
    exact ra
  · obtain rfl := Option.some.inj known
    exact rb
  · obtain rfl := Option.some.inj known
    exact rm
  · contradiction

/-- The portable loop computes the full product modulo `m`, including
when the product itself is too large for the input word type. -/
@[header_row UInt64.mulMod "lean_uint64_mul_mod"]
theorem computes (a b m : UInt64) :
    Computes p rt function [.long a, .long b, .long m] (.long (a.mulMod b m)) := by
  refine computes_of_runs (by decide +kernel) ?_ rfl ?_
  · intro param member
    simp only [function, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> constructor
  · intro initial locals temps mem entry
    obtain ⟨_, h⟩ := entered entry
    exact h.body

end CertiLean.Tactic.Header.Inline.MulMod
