/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Functions

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Arithmetic headers preserving additional heap invariants

A function map can carry any invariant with the table and decrement laws.
The recorded header choices and the contracts they require remain those of
the ordinary route. This version lets a helper carry an extra block fact
through calls, including the decrement in `lean_nat_abs`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.Tactic.Header

/-- Checked member and primitive targets at every admissible table invariant. -/
structure HeaderFunctions (externs : Bool) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (functions : Name → Option Clight.Function) : Prop where
  outside : externs = true → ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, functions name = none
  refines : ∀ {ghost : MpzGhost} {entry : BlockAllocation} [ghost.Route entry]
      {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop},
    TableKeeps ghost entry good → KeepsDecrement good →
    CallsRefineAt (WithCounts 0 good) program (base ghost) ids P functions Source.Model.prims.call

/-- A stored name must not dispatch to one of the arithmetic targets. -/
theorem HeaderFunctions.withoutTables {externs : Bool} {program : CheckedProgram}
    {base : MpzGhost → Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (map : HeaderFunctions externs program base ids P functions)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    HeaderFunctions externs program base ids P (Closing.withoutTables functions pointers cells) where
  outside on name listed := by
    cases found : Closing.withoutTables functions pointers cells name with
    | none => rfl
    | some _ => exact absurd ((Closing.eq_some_of_withoutTables found).symm.trans
        (map.outside on name listed)) nofun
  refines := by
    intro _ _ _ _ laws decrement name arguments state finalState result typed function found
    exact map.refines laws decrement name arguments state finalState result typed function
      (Closing.eq_some_of_withoutTables found)

namespace Closing.Input

variable {input : Input} (ready : input.CalleeEntryReady) {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (contracts : ∀ ghost, ContractLayer.IncludesOf
      (selectedContracts selection intSelected natSelected arithSelected) (base ghost) ghost)

include ready linked isScalar sliced intSliced natSliced arithSliced contracts

/-- Check the same selected headers at every table invariant. -/
theorem CalleeEntryReady.headerFunctions
    {need : RouteConfig} {gives : Source.Model.ForeignAnswers} {externs : Bool} {excluded : List Name}
    (tables : externs = true → ExternsUnit gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    HeaderFunctions externs input.program base projectionIds (members.map Input.declaration)
      (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected pointers cells) := by
  rw [contractModuleTableFunctionsNatInt_eq]
  refine HeaderFunctions.withoutTables ⟨?_, ?_⟩ _ _
  · exact (ready.routeFunctions links linked isScalar sliced intSliced natSliced arithSliced
      contracts tables notExtern [] [] (projectionIds := projectionIds)).outside
  · intro ghost entry _ good laws _
    exact ready.selectedPrimitivesRefineAt links linked (isScalar _) sliced intSliced natSliced
      arithSliced notExtern (contracts _) laws

/-- Include the real `lean_nat_abs` header, including its decrement and both slow paths. -/
theorem CalleeEntryReady.headerFunctions_natAbs
    {need : RouteConfig} {gives : Source.Model.ForeignAnswers} {excluded : List Name}
    (tables : ExternsUnit gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (refCounts : ∀ ghost, RefCountRuntimeLayer.Includes (base ghost))
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds) :
    HeaderFunctions true input.program base projectionIds (members.map Input.declaration)
      (input.natAbsIntFunctions members links selection intSelected intIds natSelected arithSelected
        ids) where
  outside := (ready.routeFunctions_natAbs links linked isScalar sliced intSliced natSliced
    arithSliced contracts tables notExtern refCounts targets (projectionIds := projectionIds)).outside
  refines := by
    intro ghost _ _ _ laws decrement
    exact (ready.selectedPrimitivesRefineAt links linked (isScalar _) sliced intSliced natSliced
      arithSliced notExtern (contracts _) laws).or
      (laws.natAbsCallsRefineAt decrement targets (isScalar _) (refCounts _)
        ((tables.arrays ghost).mono fun _ => List.mem_append_left _)
        ((tables.contracts ghost).mono fun _ => natAbs_mem_routeTableEntries)
        ((tables.contracts ghost).mono fun _ => intArith_mem_routeTableEntries)
        (canonical_ne_of_members notExtern (f := ``Int.natAbs) (by decide +kernel)))

end Closing.Input
end CertiLean.EndToEnd
