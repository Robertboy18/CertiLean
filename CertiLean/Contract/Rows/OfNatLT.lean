/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Inline.OfNat
public import CertiLean.Simulation.Concrete.Call.Present

/-!
# The conversions of a number with a proof of its bound

The erased proof bounds the natural number by the width of the word, by `2 ^ 32`
or by the last code of a character (`BoundedWord.Bound`). Their C function is
`lean_uintN_of_nat`, which returns the word of every number
(`Inline.OfNat.nat_returned_of`). Only the kinds of 64 bits hold a number that is an
object, so only these need its helper for big numbers. The slice takes both forms of
`lean_unbox`: the external function of the LP64 header, and the body of the inline
header, which the programs of the counted route have. The conversion runs at every tie
that gives the MPZ tie and survives a step that keeps every existing block.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.OfNatLT

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (BoundedWord NumberOp)

/-- The definitions that `lean_uintN_of_nat` of a kind calls at the identifiers `ids`:
`lean_is_scalar`, either form of `lean_unbox` (`NatArithRun.unboxDefinition`) and, at the kinds of
64 bits, the helper for big numbers. None of these names is the parameter. -/
structure Slice (program : CheckedProgram) (kind : Source.ScalarKind)
    (ids : OfNatClight.Identifiers) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember : (ids.isScalar, Inline.isScalar.2) ∈ program.input.definitions
  unboxMember : ∃ inline, (ids.unbox, NatArithRun.unboxDefinition inline) ∈
    program.input.definitions
  isScalar_not_mem : ids.isScalar ∉ [ids.argument]
  unbox_not_mem : ids.unbox ∉ [ids.argument]
  bigMember : (Contract.OfNat.clightKind kind).wide = true → (ids.big, .function
    (RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (Contract.Number.bigNat kind).spec)) ∈ program.input.definitions
  big_not_mem : ids.big ∉ [ids.argument]

/-- Every represented source natural within the bound is converted by the lowered
header. The call erases only the proof argument and leaves the source unchanged. -/
theorem run {w : BoundedWord} {ids : OfNatClight.Identifiers} {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {entry : BlockAllocation}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slice : Slice program w.kind ids) (scalar : IsScalarRuntimeLayer.Includes runtime)
    (unbox : ContractLayer.Includes runtime ghost)
    (big : (Contract.OfNat.clightKind w.kind).wide = true →
      ContractLayer.IncludesOf [Contract.Number.bigNat w.kind] runtime ghost)
    (framed : ghost.Framed)
    (tie : ∀ ⦃a s m⦄, good a s m → MpzTied ghost entry a s m)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃a later : BlockAllocation⦄ ⦃s⦄ ⦃m m' : Memory.State⦄,
      AllocationStateRelation projectionIds reserved a s m → good a s m → a.Extends later →
        m.PreservesExistingBlocks m' → good later s m')
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {args : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : (NumberOp.ofNatLT w).Step args state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds
      (OfNatClight.clight1OfNatFunction (Contract.OfNat.clightKind w.kind)
        Contract.NatComparison.objectPointer ids)
      resultTyped (presentBy (NumberOp.ofNatLT w).dropped args) state finalState result := by
  obtain ⟨n, v, _, rfl, rep, bound, rfl, rfl⟩ := step
  rw [w.value_eq n bound] at typed ⊢
  intro reserved allocation memory targets caller callerLocals callerTemps continuation
    temporary relation held valid related _
  change allocation.ArgumentsRelation [v] targets at related
  rcases related with _ | ⟨passed, _ | _⟩
  rename_i target _
  have large : (∃ block, target = .pointer block Offset.zero) →
      (ids.big, .function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.Number.bigNat w.kind).spec)) ∈ program.input.definitions ∧
        ids.big ∉ [ids.argument] ∧
          ContractLayer.IncludesOf [Contract.Number.bigNat w.kind] runtime ghost := by
    rintro ⟨block, rfl⟩
    have wide : (Contract.OfNat.clightKind w.kind).wide = true := by
      rcases rep with ⟨-, rfl⟩ | ⟨large, -⟩
      · cases passed.representation
      · rcases bound.kind_of_large (Nat.not_lt.mpr large) with same | same <;> rw [same] <;> rfl
    exact ⟨slice.bigMember wide, slice.big_not_mem, big wide⟩
  have unboxMember : (ids.unbox, Inline.unbox.2) ∈ program.input.definitions ∨
      (ids.unbox, NatArithRun.unboxDefinition false) ∈ program.input.definitions ∧
        ContractLayer.Includes runtime ghost := by
    obtain ⟨_ | _, member⟩ := slice.unboxMember
    · exact .inr ⟨member, unbox⟩
    · exact .inl member
  obtain ⟨_, finalMemory, preserved, rfl, returns⟩ :=
    Inline.OfNat.nat_returned_of slice.namesNodup scalar slice.isScalarMember
      slice.isScalar_not_mem unboxMember slice.unbox_not_mem large
      fun later preserved => MpzGhost.natOf_of_natRep
        (MpzTied.of_preservesExistingBlocks framed relation (tie held)
          (BlockAllocation.Extends.refl allocation) preserved).2 rep passed
  obtain ⟨traces, steps⟩ := returns caller temporary callerLocals callerTemps continuation
  obtain ⟨later, extension, _, laterRelation⟩ := relation.preserveTarget preserved
  exact ⟨_, finalMemory, later, traces, steps, extension, preserved.preservesReservedBlocks valid,
    laterRelation, keeps relation held extension preserved,
    Contract.OfNat.resultValue_related later w.kind n, typed⟩

end CertiLean.Tactic.Header.OfNatLT
