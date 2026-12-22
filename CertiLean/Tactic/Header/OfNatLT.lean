/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.Number
import CertiLean.Runtime.Contract.OfNat
import CertiLean.Runtime.Contract.RouteLine
import CertiLean.Simulation.Concrete.Call.Present
import CertiLean.Runtime.Header.OfNatHeap

/-!
# The full `UInt64.ofNatLT` range

The erased proof bounds the natural by 2^64. Values below 2^63 take the
existing scalar header proof. The upper half runs the heap branch of that
same header using its borrowed big-natural helper.
-/

namespace CertiLean.Tactic.Header.OfNatLT

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (NumberOp)

/-- The unsigned header together with the definition of its heap helper. -/
structure Slice (program : CheckedProgram) (ids : OfNatClight.Identifiers) : Prop
    extends Contract.OfNat.Slice program ids where
  bigMember : (ids.big, .function
    (RuntimeHeaderClight.externalFundef LP64ClightContext.context
      Contract.Number.bigNat.spec)) ∈ program.input.definitions
  big_not_mem : ids.big ∉ [ids.argument]

/-- Every represented source natural in range is converted by the lowered
header. The call erases only the proof argument and leaves the source unchanged. -/
theorem run {ids : OfNatClight.Identifiers} {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {entry : BlockAllocation} {good : BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop}
    (slice : Slice program ids) (scalar : IsScalarRuntimeLayer.Includes runtime)
    (unbox : ContractLayer.Includes runtime ghost)
    (big : ContractLayer.IncludesOf [Contract.Number.bigNat] runtime ghost)
    (framed : ghost.Framed)
    (tie : ∀ ⦃a s m⦄, good a s m → MpzTied ghost entry a s m)
    (keeps : TieKeeps projectionIds good)
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {args : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : NumberOp.ofNatLT.Step args state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds
      (OfNatClight.clight1OfNatFunction .uint64 Contract.NatComparison.objectPointer ids)
      resultTyped (presentBy NumberOp.ofNatLT.dropped args) state finalState result := by
  obtain ⟨n, v, _, rfl, rep, h, rfl, rfl⟩ := step
  rw [UInt64.ofNatLT_eq_ofNat] at typed ⊢
  rcases rep with ⟨small, rfl⟩ | ⟨large, address, object, rfl, found, payload⟩
  · exact Contract.OfNat.clightCallRunAt (signed := false) (kind := .uint64)
      slice.toSlice scalar unbox
      (fun _ _ _ _ _ relation held extension preserved =>
        keeps.preserve held relation extension preserved)
      rfl (.uintOfNat (signed := false) (kind := .uint64) rfl small) typed
  · intro reserved allocation memory targets caller callerLocals callerTemps continuation
      temporary relation held valid related _
    change allocation.ArgumentsRelation [.heap address] targets at related
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      obtain ⟨locals, temps, bodyMemory, entered⟩ :=
        GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
          (OfNatClight.clight1OfNatFunction .uint64 Contract.NatComparison.objectPointer ids)
          ids.argument Contract.NatComparison.objectPointer
          (.pointer (allocation.embedding address) Offset.zero) memory rfl rfl (.pointer _ _)
      have atBody := MpzTied.of_preservesExistingBlocks framed relation (tie held)
        (BlockAllocation.Extends.refl allocation)
        (Memory.functionEntry_preservesExistingBlocks program runtime entered)
      have readNat : ghost.natOf bodyMemory (.pointer (allocation.embedding address) Offset.zero) =
          some n := by
        simp only [MpzGhost.natOf, ite_true, atBody.2 below found payload, large]
      obtain ⟨finalMemory, freeLocals, preservation⟩ :=
        Memory.functionEntry_freeLocals program runtime entered
      obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entered
        (by exact .head _ _)
        ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
      let test := (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
        slice.namesNodup slice.isScalarMember locals (entered.localAbsent slice.isScalar_not_mem)
      let helper := (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
        slice.namesNodup slice.bigMember locals (entered.localAbsent slice.big_not_mem)
      have call := big.call (.entry (List.mem_singleton_self Contract.Number.bigNat) rfl rfl
        (Contract.Number.bigNat_rule readNat))
      obtain ⟨traces, run⟩ := OfNatClight.clight1_ofNat_big_steps entered
        (fun _ => read.evaluation) rfl rfl test.evaluation test.findFunction
        (scalar.call (.heap (by decide))) rfl rfl helper.evaluation helper.findFunction
        call rfl rfl freeLocals
      obtain ⟨later, extension, _, laterRel⟩ := relation.preserveTarget preservation
      exact ⟨_, finalMemory, later, traces, run caller temporary callerLocals callerTemps continuation,
        extension, preservation.preservesReservedBlocks valid, laterRel,
        keeps.preserve held relation extension preservation, ⟨.uint64 _, trivial⟩, typed⟩

end CertiLean.Tactic.Header.OfNatLT
