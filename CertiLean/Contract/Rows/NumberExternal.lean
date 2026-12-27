/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Contract.MixHash
public import CertiLean.Contract.Platform
public import CertiLean.Contract.Rows.Int.ArithRun
public import CertiLean.Contract.Rows.NumberRelease
public import CertiLean.Simulation.Concrete.Call.Header

/-!
# Simulation of the number contracts

Negative successor and the trailing-zero counter use the same allocation
and representation laws as signed arithmetic and the natural runtime table, at
every invariant of the calls that build a number (`NatExternal.CallInvariant`).
Negative successor consumes its argument, so its invariant also has the laws
`Consumed`. Mixing two hashes touches neither memory nor state, so its call
refines at every predicate of the world, the state and the memory.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NumberExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (HashWord IntSmall NumberOp)
open Contract (NumberDomain)
open Contract.Number (negative negativeEffect trailing trailingOp)

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
  {projectionIds : ProjectionHeaderClight.Identifiers} {parameterTypes : List Clight.CType}
  {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
  {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- On every table of digits, the positive temporary in `lean_int_neg_succ_of_nat`
advances the frontier exactly when `lean_nat_to_int (lean_nat_succ n)` needs an MPZ.
When the successor is already an MPZ the conversion reuses it. -/
theorem negativeFrontier_of_table (digits : DigitTable) (block : Block) (n : Nat) :
    Contract.Number.negativeFrontier digits.ghost block (.negSucc n) =
      if n + 1 < 2 ^ 31 then block else FrontendHelpers.positiveSucc block := by
  unfold Contract.Number.negativeFrontier
  by_cases small : n + 1 < 2 ^ 31
  · rw [ite_eq_left small, ite_eq_right]
    intro pair
    exact pair.1 (by unfold IntSmall; omega)
  · rw [ite_eq_right small, ite_eq_left]
    exact ⟨by unfold IntSmall; omega, fun m _ =>
      (Contract.digitsHeaded_satisfiable digits m).allocates⟩

/-- Compose the build of the positive intermediate and the build of its negation.
The result allocation is measured after projecting away the temporary's dead
bytes. Releasing a temporary keeps the allocation frontier, and neither operation
changes the older blocks. This covers both the scalar and heap branches. -/
theorem negativeBuild_of_inline {digits : DigitTable} {m positive before out : Memory.State}
    {n : Nat} {x result : Value}
    (converted : Contract.IntArith.Builds digits.ghost m (↑(n + 1) : Int) x positive)
    (kept : m.PreservesExistingBlocks before)
    (released : before.nextBlock = positive.nextBlock)
    (negated : Contract.IntArith.Builds digits.ghost before (- (↑(n + 1) : Int)) result out) :
    Contract.Number.NegativeBuild digits.ghost m (.negSucc n) result out := by
  refine ⟨before, kept, ?_, negated⟩
  rw [released, negativeFrontier_of_table]
  rcases converted with ⟨small, -, rfl⟩ | ⟨large, -, fresh, -⟩
  · rw [ite_eq_left (by unfold IntSmall at small; omega)]
  · rw [ite_eq_right (by unfold IntSmall at large; omega), fresh.nextBlock]

/-- The result pointer of a large negative successor is the second new block.
The first block held the positive intermediate and is dead on return. At the
boundary the positive intermediate still needs a block but negation returns
the tagged minimum integer, so the pointer conclusion starts at `2 ^ 31`. -/
theorem negative_large {digits : DigitTable} {m out : Memory.State} {n : Nat}
    {effect : Contract.Effect} {v : Value} (large : 2 ^ 31 ≤ n)
    (made : Contract.Number.NegativeReturns digits.ghost m effect (.negSucc n) v out) :
    v = .pointer (FrontendHelpers.positiveSucc m.nextBlock) Offset.zero := by
  have result {start : Memory.State} (same : start.nextBlock = m.nextBlock)
      (built : Contract.Number.NegativeBuild digits.ghost start (.negSucc n) v out) :
      v = .pointer (FrontendHelpers.positiveSucc m.nextBlock) Offset.zero := by
    obtain ⟨before, -, frontier, value⟩ := built
    rw [negativeFrontier_of_table, same, ite_eq_right (by omega)] at frontier
    rcases value with ⟨small, -⟩ | ⟨-, eqn, -⟩
    · unfold IntSmall at small
      omega
    · rw [eqn, frontier]
  cases effect with
  | retained => exact False.elim made
  | built => exact result (start := m) rfl made
  | consumed =>
    obtain ⟨_, released, built⟩ := made
    exact result released.nextBlock_eq built

/-- The negative successor consumes its argument. An immediate requires
no release. A heap input runs the RC transition before the result allocation. -/
theorem negSuccRun (invariant : NatExternal.CallInvariant projectionIds ghost entry good)
    (consumed : Consumed good)
    (includes : ContractLayer.IncludesOf negative.entries runtime ghost)
    (step : NumberOp.negSucc.Step arguments state finalState result) (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      (negative.entry ()).external parameterTypes resultTyped arguments state finalState result := by
  obtain ⟨n, v, kept, rfl, rep, drop, built⟩ := step
  intro reserved allocation memory targets relation holds valid related _
  let i := Int.negSucc n
  have inputs : negative.Domain () ghost memory targets i ∧
      (negativeEffect targets).Ready memory ∧
      ∀ ⦃rv m⦄, Contract.Number.NegativeReturns ghost memory (negativeEffect targets) i rv m →
        ∃ dropped, AllocationStateRelation projectionIds reserved allocation kept dropped ∧
          good allocation kept dropped ∧
          memory.PreservesReservedBlocks reserved dropped ∧
          Contract.Number.NegativeBuild ghost dropped i rv m := by
    cases related with
    | cons head tail =>
      cases tail
      have read := MpzGhost.natOf_of_natRep (invariant.tie holds).2 rep head
      refine ⟨⟨_, n, rfl, read, rfl⟩, ?_⟩
      rcases rep with ⟨-, rfl⟩ | ⟨-, addr, object, rfl, lookup, payload⟩
      · cases drop
        cases head.representation
        exact ⟨trivial, fun _ _ builds =>
          ⟨memory, relation, holds, Memory.State.PreservesReservedBlocks.refl _ _, builds⟩⟩
      · obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
        refine ⟨(consumed.counts holds lookup payload).ready, ?_⟩
        intro rv m returns
        obtain ⟨dropped, released, builds⟩ := returns
        obtain ⟨later, held, preserved⟩ :=
          consumed.released relation holds lookup payload drop released
        exact ⟨dropped, later, held, preserved, builds⟩
  obtain ⟨admits, -⟩ := NatArithRun.mpzTied_reads negative relation (invariant.tie holds)
    (Memory.State.PreservesExistingBlocks.refl memory)
  obtain ⟨domain, ready, effect⟩ := inputs
  obtain ⟨rv, m, external, returns⟩ := negative.call_returns includes admits
    (s := ()) (arguments := targets) domain ready
  obtain ⟨dropped, rel, held, preserved, before, temporary, -, builds⟩ := effect returns
  have preserve : before.PreservesExistingBlocks m := by
    rcases builds with ⟨-, -, rfl⟩ | ⟨-, -, allocated, -⟩
    · exact Memory.State.PreservesExistingBlocks.refl _
    · exact allocated.preservesExistingBlocks
  have fresh : ¬ IntSmall i → ∃ block : Block,
      rv = .pointer block Offset.zero ∧ dropped.nextBlock.toNat ≤ block.toNat ∧
        block.toNat < m.nextBlock.toNat ∧ DecRef.CountAt m block Offset.zero 1 ∧
        m.validAccess .int32 block 0 .writable = true := by
    intro large
    rcases builds with ⟨small, -⟩ | ⟨-, rfl, allocated, -, -, count, writable⟩
    · exact absurd small large
    · exact ⟨before.nextBlock, rfl, temporary.frontierMonotone, allocated.freshBlockValid, count, writable⟩
  obtain ⟨finalAllocation, post⟩ := IntArithRun.intReturn
    (fun _ _ _ _ _ relation holds extension preserved =>
      invariant.keeps relation holds extension preserved)
    (fun _ _ allocates _ _ _ _ _ relation holds extension laterNext preserved reading count
        writable => by
      subst allocates
      exact invariant.grows relation holds extension laterNext preserved reading count writable)
    built typed rel held valid preserved
    (temporary.trans preserve) builds.intOf fresh
  exact ⟨_, rv, m, finalAllocation, external, post⟩

/-- Both representations of a natural number and of an integer are read by the same ghost. The
natural result is the source literal evaluation of the trailing-zero count. -/
theorem trailingRun {domain : NumberDomain}
    (invariant : NatExternal.CallInvariant projectionIds ghost entry good)
    (includes : ContractLayer.IncludesOf trailing.entries runtime ghost)
    (step : (trailingOp domain).Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      (trailing.entry domain).external parameterTypes resultTyped arguments state finalState
      result := by
  cases domain with
  | nat =>
    obtain ⟨n, v, rfl, rep, fits, literal⟩ := step
    refine NatExternal.callRunAt_of_domain (family := trailing) rfl invariant includes ?_ literal typed
    intro allocation memory targets ties related
    cases related with
    | cons head tail =>
      cases tail
      exact ⟨⟨_, n, rfl, NumberDomain.read_of_rep .nat ties ⟨n, rfl, rep⟩ head, fits, rfl⟩, rfl⟩
  | int =>
    obtain ⟨i, v, rfl, rep, fits, literal⟩ := step
    refine NatExternal.callRunAt_of_domain (family := trailing) rfl invariant includes ?_ literal typed
    intro allocation memory targets ties related
    cases related with
    | cons head tail =>
      cases tail
      exact ⟨⟨_, i, rfl, NumberDomain.read_of_rep .int ties rep head, fits, rfl⟩, rfl⟩

/-- Mixing two hashes keeps the world, the state and the memory, so the call refines the source
step at every invariant `good` and in every runtime with the two contracts. -/
theorem mixHashRun {w : HashWord}
    (includes : ContractLayer.IncludesOf Contract.MixHash.entries runtime ghost)
    (step : (NumberOp.mixHash w).Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds (Contract.MixHash.entry w).external
      parameterTypes resultTyped arguments state finalState result := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := step
  intro reserved allocation memory targets relation held _ related _
  have words : Source.RowKind.words? [w.kind, w.kind] [w.scalar a, w.scalar b] =
      some (a, b, ()) := by cases w <;> rfl
  exact ⟨_, _, memory, allocation,
    includes.exact (List.mem_map_of_mem (HashWord.mem_all w))
      ⟨a, b, Header.argumentValues_of_words? words related, rfl, rfl⟩,
    .refl _, .refl _ _, relation, held, Header.scalarValue_related _ _ _, typed⟩

/-- The ABI boundary of a heap-preserving query at unit. The representation of
the result is the only part that differs between boxed constants and flags. -/
private theorem unitRun {rows : List Contract.Entry} {row : Contract.Entry} [row.Exact]
    (includes : ContractLayer.IncludesOf rows runtime ghost) (member : row ∈ rows)
    {answer : CertiLean.Runtime.Value} {word : Value}
    (call : ∀ m, row.rule ghost [.long (taggedWord 0)] m word m)
    (rep : ∀ w : BlockAllocation, w.ValueRelation answer word)
    (step : arguments = [.tagged 0] ∧ finalState = state ∧ result = answer)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds row.external
      parameterTypes resultTyped arguments state finalState result := by
  obtain ⟨rfl, rfl, rfl⟩ := step
  intro reserved allocation memory targets relation held _ related _
  cases related with
  | cons head tail =>
    cases tail
    change EmbeddedValueRelation allocation.embedding (.tagged 0) _ at head
    cases head.1
    exact ⟨_, _, memory, allocation,
      includes.exact member (call memory), .refl _, .refl _ _,
      relation, held, rep allocation, typed⟩

/-- The LP64 word-size query preserves every world invariant. The representation
of its unit argument forces the target to receive exactly the boxed zero. -/
theorem platformBitsRun
    (includes : ContractLayer.IncludesOf [Contract.platformBitsEntry] runtime ghost)
    (step : NumberOp.platformBits.Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds Contract.platformBitsEntry.external
      parameterTypes resultTyped arguments state finalState result :=
  unitRun includes List.mem_cons_self (answer := .tagged (RuntimeLimits.lean64.wordBytes * 8))
    (word := .long (taggedWord (RuntimeLimits.lean64.wordBytes * 8)))
    Contract.platformBits_model (fun _ => ⟨.tagged _ (by decide), trivial⟩) step typed

/-- A platform query refines its byte result in every world. The tagged unit
argument forces the same boxed zero at the C boundary. -/
theorem platformFlagRun {q : Source.Model.PlatformFlag}
    (includes : ContractLayer.IncludesOf (Source.Model.PlatformFlag.all.map Contract.Flag.entry)
      runtime ghost)
    (step : (NumberOp.platformFlag q).Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds (Contract.Flag.entry q).external
      parameterTypes resultTyped arguments state finalState result :=
  unitRun includes (List.mem_map_of_mem q.mem_all)
    (answer := .scalar (.uint8 q.value.toUInt8)) (word := .int q.value.toUInt8.toUInt32)
    (fun m => by
      have h := Contract.Flag.model_call q m
      exact ⟨h.1, rfl, h.2.2⟩)
    (fun w => Header.scalarValue_related w .uint8 q.value.toUInt8) step typed

/-- The constant wrappers proved in `Inline.Constant.refines` have exactly these
result representations when called as externs from initializers. -/
theorem constantRun {q : Inline.Constant}
    (includes : ContractLayer.IncludesOf (Inline.Constant.all.map Contract.BuildNumber.entry)
      runtime ghost)
    (step : (NumberOp.constant q).Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds (Contract.BuildNumber.entry q).external
      parameterTypes resultTyped arguments state finalState result :=
  unitRun includes (List.mem_map_of_mem q.mem_all) (answer := q.result)
    (word := Contract.BuildNumber.result q) (Contract.BuildNumber.model q ghost)
    (by
      intro w
      cases q
      all_goals first
        | exact ⟨.tagged _ (by decide), trivial⟩
        | exact ⟨.uint8 _, trivial⟩) step typed

end CertiLean.Tactic.Header.NumberExternal
