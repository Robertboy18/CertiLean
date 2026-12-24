/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Route.Tables
import CertiLean.Contract.Rows.Int.OfNatCounted
import CertiLean.EndToEnd.Rows.NatIntArithDropsModule

/-!
# The `Int` arithmetic keeps the tie of a counted body

The calls of the `Int` arithmetic of `lean.h` refine under the counts and every tie with the laws of
the contract tables (`TableKeeps`), as those of the Nat arithmetic do
(`CalleeEntryReady.natArithPrimitivesRefineAtTable`).

* `TableKeeps.intArithCallRunAt`: a source step of an operation of a kind has a call run of its
  Clight body, for the kinds that build their result and for the remainders, which may retain
  their first argument (`KeepsJumpUp.retained`).
* `TableKeeps.intArithCallsRefineAt`: the calls of a selection of kinds refine.
* `TableKeeps.intOfNatCallsRefineAt`: the calls of `Int.ofNat` refine.
* `CalleeEntryReady.natIntArithPrimitivesRefineAtTable`: the calls of the modeled externs, the Nat and
  the `Int` arithmetic and, when it is selected, `Int.ofNat` included, refine over the function map
  of a module with them.

All results hold for every program, runtime with the contracts, ghost of the route, selection of
kinds and tie with the laws.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Adding further rules to a runtime keeps the contracts of a list of entries.
`ContractLayer.Includes.lift` is the same at the registry. -/
theorem ContractLayer.IncludesOf.lift {entries : List Contract.Entry} {runtime : Runtime.Interface}
    {ghost : MpzGhost} (includes : ContractLayer.IncludesOf entries runtime ghost)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop) :
    ContractLayer.IncludesOf entries (externalUnion runtime added) ghost :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
      exact Or.inl (includes.call (.entry member external_eq trace_eq rule))⟩

namespace TableKeeps

open CertiLean.EmitC
open CertiLean.EmitC.IntArithClight (Kind)
open CertiLean.Tactic.Header
open CertiLean.Tactic.Header.IntArithRun
open CertiLean.Tactic.Header.IntArithBig
open CertiLean.Tactic.Header.NatArithRun (countsReady_retained mpzTied_reads)

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
  {entry : BlockAllocation}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/--
**A call of the `Int` arithmetic refines its source step under the counts and every tie with the laws
of the tables.** In every program with the program facts of `kind` (`SliceCore`), at every runtime
with the adapted `lean_is_scalar`, the contracts of the layer and those of
`Contract.IntArith.family` at a ghost of the route, a source step of the extern of `kind` has a
`ClightCallRunAt` of its Clight body under `WithCounts 0 good`. A kind that builds its result
allocates a big number that the ghost reads (`withCounts_grows`) or keeps the state
(`withCounts_keeps`); a remainder may also retain its first argument (`KeepsJumpUp.retained`).
`SliceCore.withCountsCallRunAtRoute` is the same at the tie of the ghost alone.
-/
theorem intArithCallRunAt (laws : TableKeeps ghost entry good) {kind : Kind}
    (slice : SliceCore program kind) (isScalar : IsScalarRuntimeLayer.Includes runtime)
    [route : ghost.Route entry] (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim (intOp kind).name arguments state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts 0 good) program runtime projectionIds (lp64Function kind)
      resultTyped arguments state finalState result := by
  have framed := route.framed
  have reads : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        WithCounts 0 good allocation state memory → memory.PreservesExistingBlocks laterMemory →
          Contract.IntArith.family.Admits ghost laterMemory ∧
            ghost.Ties allocation state.heap laterMemory :=
    fun _ _ _ _ relation held preserved =>
      mpzTied_reads Contract.IntArith.family relation (laws.tie held.2) preserved
  have grows : ∀ ⦃i : Int⦄, ¬ Source.Model.IntSmall i →
      finalState = (state.allocate (Source.Model.intObject i)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          WithCounts 0 good allocation state memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some i →
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  WithCounts 0 good laterAllocation finalState laterMemory := by
    intro i _ allocates _ _ _ _ _ relation held extension _ preserved reading count writable
    subst allocates
    exact laws.withCounts_grows relation held extension preserved reading count writable
  cases builds : kind.builds
  · obtain ⟨op, rfl, remainder⟩ : ∃ op, kind = .division op ∧ op.quotient = false := by
      rcases kind with _ | _ | op
      · simp [IntArithClight.Kind.builds] at builds
      · simp [IntArithClight.Kind.builds] at builds
      · exact ⟨op, rfl, builds⟩
    obtain ⟨first, second, rfl⟩ := prim_arguments op.contract step
    have targets := slice.divisionTargets layer
    exact IntRemainder.intRemainder_clightCallRunAt op.contract
      (fun _ _ _ _ memory built reads =>
        targets.callReturn (divisionNames_nodup op) isScalar contracts framed built memory reads)
      (IntRemainder.intRemainder_retainsApply op remainder (divisionNames_nodup op)
        targets.isScalarTarget targets.bigTarget isScalar contracts)
      reads laws.withCounts_keeps grows
      (fun _ _ isHeap represents _ _ _ _ relation held preserved => by
        cases isHeap
        exact NatRemainder.MpzCounted.intRetainedReads framed represents relation
          (NatRemainder.MpzCounted.of_countsReady (laws.tie held.2) held.1) preserved
          (reads relation held preserved).1)
      (fun _ isHeap increment _ _ _ _ _ _ _ relation held extension same body kept agrees frontier
          _ => by
        cases isHeap
        obtain ⟨_, samePointer, incremented⟩ := kept.2.1
        cases samePointer
        exact ⟨countsReady_retained increment relation held.1 same body kept agrees,
          KeepsJumpUp.retained laws.jump laws.increment increment relation extension body
            incremented agrees frontier held.2⟩)
      step typed
  · exact clightCallRunAt (retained?_intOp kind builds)
      (Slice.returnsEval { toSliceCore := slice, builds } isScalar layer contracts framed) reads
      laws.withCounts_keeps grows step typed

/--
**The calls of a selection of kinds of the `Int` arithmetic refine under the counts and every tie
with the laws of the tables**, the remainders included, for every module `P` that declares no name
whose canonical name is the extern of the source operation of a selected kind (`undeclared`):
`intArithCallRunAt` for each kind. `callsRefineAt_selected_withCountsRoute` is the same at the tie of
the ghost alone.
-/
theorem intArithCallsRefineAt (laws : TableKeeps ghost entry good)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) [route : ghost.Route entry]
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {selected : List Kind}
    (sliced : ∀ kind ∈ selected, SliceCore program kind)
    (undeclared : ∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (intOp kind).name) :
    CallsRefineAt (WithCounts 0 good) program runtime projectionIds P (selectedFunctions selected)
      Source.Model.prim :=
  NatArithRun.callsRefineAt_selectedMap fun kind found =>
    callsRefineAt_prim_of
      (fun step typed => laws.intArithCallRunAt (sliced kind found) isScalar layer contracts step
        typed)
      fun d member => undeclared d member kind found

/--
**The calls of `Int.ofNat` refine under the counts and every tie with the laws of the tables**, for
every module `P` that declares no name whose canonical name is `Int.ofNat` (`undeclared`), in every
program with the slice of `lean_nat_to_int`, at every ghost of the route: `IntOfNat.clightCallRunAt`,
whose call keeps the state (`withCounts_keeps`) or allocates a big number that the ghost reads
(`withCounts_grows`). `IntOfNat.callsRefineAt_prim_withCounts` is the same at the tie of the ghost
alone.
-/
theorem intOfNatCallsRefineAt (laws : TableKeeps ghost entry good)
    {ids : NatToIntClight.Identifiers} (slice : Contract.IntOfNat.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) [route : ghost.Route entry]
    (contracts : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.ofNat) :
    CallsRefineAt (WithCounts 0 good) program runtime projectionIds P
      (Contract.IntOfNat.functions ids) Source.Model.prim :=
  Contract.IntOfNat.callsRefineAt_prim_of
    (fun step typed => Contract.IntOfNat.clightCallRunAt slice isScalar contracts route.framed
      (by
        intro _ large small _ _ _ _ _ relation held preserved
        exact Contract.IntOfNat.admits_route large small relation (laws.tie held.2) preserved)
      laws.withCounts_keeps
      (by
        intro _ _ _ allocates _ _ _ _ _ relation held extension _ preserved reading count writable
        subst allocates
        exact laws.withCounts_grows relation held extension preserved reading count writable)
      step typed)
    undeclared

end TableKeeps

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd.Closing.Input

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Header

/-- **The primitive calls of a module with the Nat and the `Int` arithmetic refine under the counts and
every tie with the laws of the tables**, at every ghost of the route: the calls of the modeled externs
over `input.contractModuleTableFunctionsNatInt … intSelected intIds natSelected arithSelected [] []`,
which is `contractModuleFunctionsNat` and, at the other names, the functions of the kinds
`arithSelected`, for every selection `intSelected` of `Int.ofNat` whose slice is in `input.program`
(`intSliced`). It is `CalleeEntryReady.natArithPrimitivesRefineAtTable` joined with
`TableKeeps.intArithCallsRefineAt` (`CallsRefineAt.or`) and `TableKeeps.intOfNatCallsRefineAt`, at a
runtime with the contracts of both families. -/
theorem CalleeEntryReady.natIntArithPrimitivesRefineAtTable {input : Input}
    (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (contracts : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost)
    (natContracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (intContracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : TableKeeps ghost entry good) :
    CallsRefineAt (WithCounts 0 good) input.program runtime projectionIds
      (members.map Input.declaration)
      (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected [] [])
      Source.Model.prims.call := by
  rw [contractModuleTableFunctionsNatInt_nil]
  have arith := (ready.natArithPrimitivesRefineAtTable links linked
      (projectionIds := projectionIds) isScalar sliced (intIds := intIds) natSliced notExtern
      contracts natContracts laws).or
    (laws.intArithCallsRefineAt isScalar
      (contracts.mono Contract.mem_layerRegistry_of_mem_registry) intContracts arithSliced
      fun d declarationMem kind _ =>
        canonical_ne_of_members notExtern (f := (IntArithRun.intOp kind).name)
          (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel)
          d declarationMem)
  cases intSelected with
  | false => exact arith
  | true =>
    intro name arguments state finalState result call function mapped
    have found : (input.contractModuleFunctionsNat members links selection false intIds natSelected
          name).or (IntArithRun.selectedFunctions arithSelected name) = some function ∨
        Contract.IntOfNat.functions intIds name = some function := by
      unfold contractModuleFunctionsNat contractModuleFunctions contractFunctionsTied at mapped ⊢
      simp only [Bool.cond_true, Bool.cond_false, Option.or_none] at mapped ⊢
      generalize moduleFunctions members name = first at mapped ⊢
      generalize input.contractFunctions links selection name = second at mapped ⊢
      generalize Contract.IntOfNat.functions intIds name = third at mapped ⊢
      cases first <;> cases second <;> cases third <;> simp_all
    rcases found with found | found
    · exact arith name arguments state finalState result call function found
    · exact laws.intOfNatCallsRefineAt (intSliced rfl) isScalar contracts
        (canonical_ne_of_members notExtern (by decide +kernel)) name arguments state finalState
        result call function found

end CertiLean.EndToEnd.Closing.Input
