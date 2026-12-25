/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.MixHash
import CertiLean.Contract.Platform
import CertiLean.Simulation.Concrete.Call.Header
import CertiLean.Contract.Rows.NumberRelease
import CertiLean.Contract.Rows.Int.ArithRun

/-!
# Simulation of the number contracts

Negative successor and the trailing-zero counter use the same allocation
and representation laws as signed arithmetic and the natural runtime table, at
every invariant of the calls that build a number (`NatExternal.CallInvariant`).
Negative successor consumes its argument, so its invariant also has the laws
`Consumed`. Mixing two hashes touches neither memory nor state, so its call
refines at every predicate of the world, the state and the memory.
-/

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
      ∀ ⦃rv m⦄, Contract.IntArith.Returns ghost memory (negativeEffect targets) i rv m →
        ∃ dropped, AllocationStateRelation projectionIds reserved allocation kept dropped ∧
          good allocation kept dropped ∧
          memory.PreservesReservedBlocks reserved dropped ∧
          Contract.IntArith.Builds ghost dropped i rv m := by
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
  obtain ⟨dropped, rel, held, preserved, builds⟩ := effect returns
  have preserve : dropped.PreservesExistingBlocks m := by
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
    · exact ⟨dropped.nextBlock, rfl, Nat.le_refl _, allocated.freshBlockValid, count, writable⟩
  obtain ⟨finalAllocation, post⟩ := IntArithRun.intReturn
    (fun _ _ _ _ _ relation holds extension preserved =>
      invariant.keeps relation holds extension preserved)
    (fun _ _ allocates _ _ _ _ _ relation holds extension laterNext preserved reading count
        writable => by
      subst allocates
      exact invariant.grows relation holds extension laterNext preserved reading count writable)
    built typed rel held valid preserved
    preserve builds.intOf fresh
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
    includes.call (.entry (List.mem_map_of_mem (HashWord.mem_all w)) rfl rfl
      ⟨a, b, Header.argumentValues_of_words? words related, rfl, rfl⟩),
    .refl _, .refl _ _, relation, held, Header.scalarValue_related _ _ _, typed⟩

/-- The LP64 word-size query preserves every world invariant. The representation
of its unit argument forces the target to receive exactly the boxed zero. -/
theorem platformBitsRun
    (includes : ContractLayer.IncludesOf [Contract.platformBitsEntry] runtime ghost)
    (step : NumberOp.platformBits.Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds Contract.platformBitsEntry.external
      parameterTypes resultTyped arguments state finalState result := by
  obtain ⟨rfl, rfl, rfl⟩ := step
  intro reserved allocation memory targets relation held _ related _
  cases related with
  | cons head tail =>
    cases tail
    change EmbeddedValueRelation allocation.embedding (.tagged 0) _ at head
    cases head.1
    exact ⟨_, _, memory, allocation,
      includes.call (.entry List.mem_cons_self rfl rfl (Contract.platformBits_model memory)),
      .refl _, .refl _ _, relation, held, ⟨.tagged _ (by decide), trivial⟩, typed⟩

/-- A platform query refines its byte result in every world. The tagged unit
argument forces the same boxed zero at the C boundary. -/
theorem platformFlagRun {q : Source.Model.PlatformFlag}
    (includes : ContractLayer.IncludesOf (Source.Model.PlatformFlag.all.map Contract.Flag.entry)
      runtime ghost)
    (step : (NumberOp.platformFlag q).Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds (Contract.Flag.entry q).external
      parameterTypes resultTyped arguments state finalState result := by
  obtain ⟨rfl, rfl, rfl⟩ := step
  intro reserved allocation memory targets relation held _ related _
  cases related with
  | cons head tail =>
    cases tail
    change EmbeddedValueRelation allocation.embedding (.tagged 0) _ at head
    cases head.1
    have call := Contract.Flag.model_call q memory
    exact ⟨_, _, memory, allocation,
      includes.call (.entry (List.mem_map_of_mem q.mem_all) rfl rfl call),
      .refl _, .refl _ _, relation, held, call.2.1.symm ▸
        Header.scalarValue_related allocation .uint8 q.value.toUInt8, typed⟩

end CertiLean.Tactic.Header.NumberExternal
