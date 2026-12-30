/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.StringPush.Fast

/-!
# Execution of the capacity and ownership guards
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.StringPush

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType Expr Statement noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline ObjectBody

local notation "cName" => LP64ClightContext.sourceIdentifier
open CertiLean.Source.Claim (stringRep)
open Contract

variable {p : CheckedProgram} {rt : Runtime.Interface} {m out : Memory.State}
  {own : Block → Prop} {Q : Memory.State → Value → Prop}
  {l : LocalEnvironment (clightModel p rt)} {t : TempEnvironment (clightModel p rt)}
  {b : Block} {c : UInt32}

/-- The two tests reach the slow call precisely on its domain. Local allocations
by the count check and the cast preserve every block present at entry. -/
theorem reach_cold (within : code.In p) (live : m.validBlock b)
    (test : Cold [.pointer b Offset.zero, .int c] m)
    (next : ∀ {later temps}, m.PreservesExistingBlocks later →
      BodyRuns p rt push l own Q true cold [] later
        (declaredParameterValue? push.parameters [.pointer b Offset.zero, .int c]) temps) :
    BodyRuns p rt push l own Q true push.body [] m
      (declaredParameterValue? push.parameters [.pointer b Offset.zero, .int c]) t := by
  obtain ⟨_, _, count, h, load, small⟩ := test
  cases h
  obtain ⟨after, kept, _, checked⟩ := (isExclusive_reads (runtime := rt) within.nodup
    (count_helpers within) (within.offsets _ (.head _)) live load).run _ (.refl _)
  refine .sequence <| .call ⟨within.nodup, (count_helpers within) (.tail _ (.tail _ (.head _))),
    by decide +kernel⟩ rfl (kept.outside own) checked <| .next <| .sequence <|
    .ifThenElse (decision := count == 1) rfl (by cases count == 1 <;> rfl) ?_
  by_cases one : count = 1
  · obtain ⟨sz, cap, sizeWord, capacity, fits, less⟩ := small one
    obtain ⟨now, same, _, cast⟩ := (Shape.string.cast_reads (program := p)
      (runtime := rt) (memory := after) b _).run _ (.refl _)
    have both := kept.trans same
    have valid := both.validBlock live
    have sized := (both.load live _ _).symm.trans sizeWord
    have room := (both.load live _ _).symm.trans capacity
    rw [← show UInt64.ofNat sz.toNat = sz from UInt64.ofNat_toNat] at sized
    subst count
    refine .sequence <| .call ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      rfl (same.outside own) cast <| .next <| .sequence <| .setTemp
      (HasValue.field (.temporary rfl)
        (within.offsets (String.field "m_size" 8) (by simp [code]))
        (chunk := .int64) (byte := 8) (by decide) rfl valid sized now (.refl _)) <|
      .next <| .ifThenElse (decision := false)
        (capacity_test within valid fits room rfl rfl now (.refl _))
        (by rw [decide_eq_false (Nat.not_le_of_gt less)]; rfl) <| .next (next both)
  · rw [ite_eq_right (by simpa using one)]
    exact .next (next kept)

/-- Only the out-of-line function requires an external call. The frame and
result are the actual ones returned by its contract. -/
theorem return_cold (within : code.In p) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf code.contracts rt ghost)
    {dest : Block} (change : m.PreservesBlocksOutside own out)
    (rule : slow.rule ghost [.pointer b Offset.zero, .int c] m (.pointer dest Offset.zero) out)
    (post : Q out (.pointer dest Offset.zero)) :
    BodyRuns p rt push l own Q true cold [] m
      (declaredParameterValue? push.parameters [.pointer b Offset.zero, .int c]) t := by
  exact .sequence <| .sequence <| .next <|
    .external (externalFunction := slow.external)
      ⟨within.nodup, within.callee (.tail _ (.head _)), by decide +kernel⟩ rfl change
      (contracts.exact (.head _) rule) <| .next <| .return rfl rfl post

/-- The two guards depend only on the contents of the original block. -/
theorem Cold.kept (test : Cold [.pointer b Offset.zero, .int c] m)
    (live : m.validBlock b) (same : m.PreservesExistingBlocks out) :
    Cold [.pointer b Offset.zero, .int c] out := by
  obtain ⟨_, _, count, eq, load, grow⟩ := test
  cases eq
  refine ⟨b, c, count, rfl, (same.load live _ _).symm.trans load, fun one => ?_⟩
  obtain ⟨sz, cap, sizeWord, capacity, rest⟩ := grow one
  exact ⟨sz, cap, (same.load live _ _).symm.trans sizeWord,
    (same.load live _ _).symm.trans capacity, rest⟩

/-- Every push returns a pointer, including a push after copying. -/
theorem pointer_result {vs : List Value} {v : Value}
    (rule : Contract.StringPush.counted vs m v out) :
    ∃ dest, v = .pointer dest Offset.zero := by
  have direct {args : List Value} {mem : Memory.State}
      (call : Contract.StringPush args mem v out) : ∃ dest, v = .pointer dest Offset.zero := by
    obtain ⟨_, _, _, _, dest, -, -, -, -, -, -, returned⟩ := call
    exact ⟨dest, returned⟩
  rcases rule with hit | ⟨_, _, _, _, _, _, -, -, -, -, write⟩
  · exact direct hit
  · exact direct write

/-- The room and size tests in the runtime's copying rule imply the exact
unsigned comparison in the header. -/
private theorem growing {n : Nat} {cap : UInt64}
    (fits : stringDataOffset + n < UInt64.size)
    (small : cap.toNat < n + 4) :
    (UInt64.ofNat n).toNat + 4 < 2 ^ 64 ∧ cap.toNat < (UInt64.ofNat n).toNat + 4 := by
  unfold stringDataOffset UInt64.size at fits
  rw [UInt64.toNat_ofNat_of_lt' (show n < 2 ^ 64 by omega)]
  exact ⟨by omega, small⟩

/-- Separate the internal writes from the external call using the *input*
count and capacity. The slow contract is never used in the in-place case. -/
theorem classify (within : code.In p) (live : m.validBlock b) {count : UInt32} {v : Value}
    (load : m.load .int32 b 0 = some (.int count))
    (rule : Contract.StringPush.counted [.pointer b Offset.zero, .int c] m v out) :
    Updates p rt m push [.pointer b Offset.zero, .int c] out v ∨
      Cold [.pointer b Offset.zero, .int c] m := by
  rcases rule with direct | copied
  · obtain ⟨_, text, ch, cap, dst, eq, held, one, capacity, limit, result, rfl⟩ := direct
    cases eq
    by_cases room : text.utf8ByteSize + 1 + 4 ≤ cap.toNat
    · obtain ⟨mem, enough, writes⟩ := stringPushMemory_eq_some result
      rw [pushRoom, ite_eq_left room] at enough
      cases enough
      exact .inl (fast_updates within live held one capacity limit room writes)
    · obtain ⟨_, same, fits, -, sizeWord, -⟩ := held
      cases same
      exact .inr ⟨_, _, _, rfl, load, fun _ => ⟨_, _, sizeWord, capacity,
        growing fits (Nat.lt_of_not_ge room)⟩⟩
  · obtain ⟨_, _, text, old, excl, copy, eq, capacity, grows, copies, -⟩ := copied
    cases eq
    obtain ⟨_, same, fits, -, sizeWord, -⟩ := copies.2.1
    cases same
    refine .inr ⟨_, _, _, rfl, load, fun eq => ⟨_, _, sizeWord, capacity, growing fits ?_⟩⟩
    subst count
    exact grows (copies.2.2.1.mp (countAt_one load))

end CertiLean.Tactic.Header.Inline.StringPush
