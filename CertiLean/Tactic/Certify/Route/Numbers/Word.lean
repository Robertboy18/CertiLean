/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Inline.ToNat
public import CertiLean.Contract.Rows.Nat.ArithCounted
public import CertiLean.EndToEnd.Closing.Line
public import CertiLean.EndToEnd.Concrete.Let.LiteralRooted
public import CertiLean.Tactic.Certify.Route.Numbers.Cast

/-! # Allocation for a word literal above the tagged range

The inline helper already certifies `UInt64.toNat`. Here its result is
installed in the very same heap as the preceding initializers, including
the MPZ value, count and writability of the newly allocated block.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit.Literal

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Header.Inline CertiLean.Tactic.Header.Inline.ToNat
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.RuntimeRefinement
open CertiLean.Runtime.Header.Inline CertiLean.Tactic.Header

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {entry world : BlockAllocation}
  {need : RouteConfig} {codes : Name → Value} {strings : Prop}
  {s : CertiLean.Runtime.State} {memory after : Memory.State}
  {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}

/-- The word boundary includes both branches of the header conversion. -/
theorem within (boundary : WordProgramBoundary program) : (ToNat.code .uint64).In program := by
  have boxed : Inline.box ∈ program.input.definitions := by
    rw [boundary.checkedInput]
    let header := boundary.literalHeader.inline
    have name : header.initializationIds.box = NatArithRun.lp64InitializationIds.box :=
      Option.some.inj header.initializationIdentifiers.boxIdentifier_eq.symm
    have arg : header.initializationIds.boxParameter = NatArithRun.lp64InitializationIds.boxParameter :=
      Option.some.inj header.initializationIdentifiers.boxParameterIdentifier_eq.symm
    have member := boundary.certified.headerDefinition_mem header.boxMember
    simp only [Clight1.InitializationHeader.boxFunction, InitializationHeaderClight.boxFunction,
      InitializationHeaderClight.boxExpression, name, arg] at member
    exact member
  refine ⟨boundary.definitionNamesNodup, ?_, ?_, ?_⟩
  · exact List.cons_subset.mpr ⟨boundary.wrapperMember, List.cons_subset.mpr ⟨boxed,
      List.cons_subset.mpr ⟨boundary.allocatorMember, List.nil_subset _⟩⟩⟩
  · intro f h; cases h
  · intro f h; cases h

/-- A word conversion may allocate a stack frame before the new object.
Split the preserved memory at the returned block, and transport the result
past any further blocks of the callee. -/
theorem allocated (framed : ghost.Framed) [ghost.headed.Route entry]
    (relation : GeneratedFunctionStateRelation ids program.composites locals world s memory)
    (ready : WithCounts 0 (RouteTie need codes strings ghost.headed entry) world s memory)
    {n : Nat} {v : Value} (large : Source.Model.bound ≤ n)
    (kept : memory.PreservesExistingBlocks after)
    (ret : ReturnsNat ghost.headed memory n after v) :
    let new := s.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)
    ∃ later, world.Extends later ∧
      GeneratedFunctionStateRelation ids program.composites locals later new.1 after ∧
      later.ValueRelation new.2 v ∧
      WithCounts 0 (RouteTie need codes strings ghost.headed entry) later new.1 after := by
  obtain ⟨b, rfl, bound, valid, count, writable⟩ := ret.2 large
  let before : Memory.State := { after with nextBlock := b }
  let placed : Memory.State := { after with nextBlock := FrontendHelpers.positiveSucc b }
  have first : memory.PreservesExistingBlocks before := ⟨bound, fun block h =>
    let old := kept.agrees block h
    ⟨old.contents, old.currentPermission, old.maximumPermission⟩⟩
  have alloc : ObjectAllocationMemory before placed := by
    refine ⟨⟨?_, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, ?_, rfl⟩ <;>
      simp [Memory.State.validBlock, before, placed, FrontendHelpers.positiveSucc_toNat]
  have last : placed.PreservesExistingBlocks after := by
    refine ⟨?_, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    simp only [placed, FrontendHelpers.positiveSucc_toNat]
    exact valid
  obtain ⟨middle, ext, size, stage⟩ := relation.preserveTarget first
  obtain ⟨paired, related⟩ := stage.allocateMPZ n alloc
  obtain ⟨later, more, -, final⟩ := paired.preserveTarget last
  have grows := (ext.trans middle.extend_extends).trans more
  have block : later.embedding world.sourceNext = b := by
    rw [more.toBlock_eq (by rw [← size]; exact Nat.lt_succ_self _), ← size,
      BlockAllocation.extend_new, ← stage.runtime.targetNext_eq]
  have reading := (NatArithRun.mpzOf_of_natOf ret.1).2
  rw [← block] at reading count writable
  exact ⟨later, grows, final, .transport more related,
    (RouteTie.tableKeeps framed).withCounts_grows relation.runtime ready grows kept reading count writable⟩

end CertiLean.EndToEnd.NumberInit.Literal
