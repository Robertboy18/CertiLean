/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.MixHash
import CertiLean.Simulation.Concrete.Call.Header
import CertiLean.Tactic.Header.NumberRelease
import CertiLean.Tactic.Header.IntArithRun

/-!
# Simulation of the number contracts

Negative successor and the trailing-zero counter use the same allocation
and representation laws as signed arithmetic and the natural runtime table.
Mixing two hashes touches neither memory nor state, so its call refines at every
invariant, not only at the MPZ tie.
-/

namespace CertiLean.Tactic.Header.NumberExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (HashWord IntSmall NumberOp)
open Contract.Number (negative negativeEffect trailing)

variable {consumes : Prop} {program : CheckedProgram} {runtime : Runtime.Interface}
  {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
  {projectionIds : ProjectionHeaderClight.Identifiers} {parameterTypes : List Clight.CType}
  {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
  {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}

/-- The negative successor consumes its argument. An immediate requires
no release. A heap input runs the RC transition before the result allocation. -/
theorem negSuccRun (consume : consumes)
    (includes : ContractLayer.IncludesOf negative.entries runtime ghost)
    (step : NumberOp.negSucc.Step arguments state finalState result) (typed : resultTyped result) :
    ExternalCallRunAt (Tied consumes ghost entry) program runtime projectionIds
      (negative.entry ()).external parameterTypes resultTyped arguments state finalState result := by
  obtain ⟨n, v, kept, rfl, rep, drop, built⟩ := step
  intro reserved allocation memory targets relation tied valid related _
  let i := Int.negSucc n
  have inputs : negative.Domain () ghost memory targets i ∧
      (negativeEffect targets).Ready memory ∧
      ∀ ⦃rv m⦄, Contract.IntArith.Returns ghost memory (negativeEffect targets) i rv m →
        ∃ dropped, AllocationStateRelation projectionIds reserved allocation kept dropped ∧
          Tied consumes ghost entry allocation kept dropped ∧
          memory.PreservesReservedBlocks reserved dropped ∧
          Contract.IntArith.Builds ghost dropped i rv m := by
    cases related with
    | cons head tail =>
      cases tail
      have read := MpzGhost.natOf_of_natRep tied.1.2 rep head
      refine ⟨⟨_, n, rfl, read, rfl⟩, ?_⟩
      rcases rep with ⟨-, rfl⟩ | ⟨-, addr, object, rfl, lookup, payload⟩
      · cases drop
        cases head.representation
        exact ⟨trivial, fun _ _ builds =>
          ⟨memory, relation, tied, Memory.State.PreservesReservedBlocks.refl _ _, builds⟩⟩
      · obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
        refine ⟨(tied.2 consume lookup payload).ready, ?_⟩
        intro rv m returns
        obtain ⟨dropped, released, builds⟩ := returns
        obtain ⟨later, held, preserved⟩ :=
          Tied.release route.framed consume relation tied lookup payload drop released
        exact ⟨dropped, later, held, preserved, builds⟩
  obtain ⟨admits, -⟩ := NatArithRun.mpzTied_reads negative relation tied.1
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
      (Tied.keeps consumes route projectionIds).preserve holds relation extension preserved)
    (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading count writable => by
      subst allocates
      exact Tied.grows rfl rfl relation tied extension laterNext preserved reading count writable)
    built typed rel held valid preserved
    preserve builds.intOf fresh
  exact ⟨_, rv, m, finalAllocation, external, post⟩

/-- Both integer representations are read by the same ghost. The natural
result is the source literal evaluation of the trailing-zero count. -/
theorem trailingRun (includes : ContractLayer.IncludesOf trailing.entries runtime ghost)
    (step : NumberOp.trailingZeros.Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (Tied consumes ghost entry) program runtime projectionIds
      (trailing.entry ()).external parameterTypes resultTyped arguments state finalState result := by
  obtain ⟨i, v, rfl, rep, fits, literal⟩ := step
  refine NatExternal.callRunAt_of_domain (family := trailing) rfl
    (Tied.natural consumes) includes ?_ literal typed
  intro allocation memory targets ties related
  cases related with
  | cons head tail =>
    cases tail
    exact ⟨⟨_, i, rfl, MpzGhost.intOf_of_intRep ties rep head, fits, rfl⟩, rfl⟩

/-- Mixing two hashes keeps the world, the state and the memory, so the call refines the source
step at every invariant `good` and in every runtime with the two contracts. -/
theorem mixHashRun {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {w : HashWord} (includes : ContractLayer.IncludesOf Contract.MixHash.entries runtime ghost)
    (step : (NumberOp.mixHash w).Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds (Contract.MixHash.entry w).external
      parameterTypes resultTyped arguments state finalState result := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := step
  intro reserved allocation memory targets relation held _ related _
  have words : Source.ScalarKind.words? [w.kind, w.kind] [w.scalar a, w.scalar b] =
      some (a, b, ()) := by cases w <;> rfl
  exact ⟨_, _, memory, allocation,
    includes.call (.entry (List.mem_map_of_mem (HashWord.mem_all w)) rfl rfl
      ⟨a, b, Header.argumentValues_of_words? words related, rfl, rfl⟩),
    .refl _, .refl _ _, relation, held, Header.scalarValue_related _ _ _, typed⟩

end CertiLean.Tactic.Header.NumberExternal
