/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.Parts
public import CertiLean.Contract.Rows.Nat.CallDropsModule
public import CertiLean.EndToEnd.Closing.Counted.ContractReached
public import CertiLean.EndToEnd.Rows.NatAbsCall
public import CertiLean.Tactic.Certify.Route.Functions

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-! # Releasing arguments of counted arithmetic modules on reached heaps -/

@[expose] public section

namespace CertiLean.EndToEnd
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- Preserve the release invariant through allocation of an integer object.
Its payload has no child pointers and needs no scalar-array header. -/
theorem ReleasedNumbers.grows {ghost : MpzGhost} :
    KeepsAllocation (FreshMpz ghost) ReleasedTie := by
  intro ids reserved a b s t m n o rel heap ext next same fresh held
  obtain ⟨i, rfl, _⟩ := fresh
  obtain ⟨objects, headers, code, closures⟩ := held
  refine ⟨ReleasedObjects.keepsAllocation false rel heap ext next same ?_ objects,
    PayloadHeaders.keepsAllocation rel heap ext next same ?_ headers, code,
    EmbeddedClosureHeapRelation.keepsAllocation code rel heap ext next same ?_ closures⟩
  · exact .of_cascades (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))
  · intro kind select
    exact False.elim (CertiLean.Runtime.Payload.ScalarOf.not_mpz select)
  · intro f arity args h
    cases h

/-- The arithmetic tables preserve the facts needed to release objects
alongside the ghost's readings. -/
theorem ReleasedNumbers.tables {ghost : MpzGhost} {entry : BlockAllocation}
    (framed : ghost.Framed) :
    TableKeeps ghost entry (fun a s m => MpzTied ghost entry a s m ∧ ReleasedTie a s m) where
  tie := fun _ _ _ h => h.1
  increment := KeepsIncrementZero.and (framed.keepsIncrementZero entry)
    (ReleasedTie.dropsKeeps dispatcherIds).increment
  jump := KeepsJumpUp.and (KeepsJump.up (framed.keepsJump entry)) ReleasedTie.keepsJumpUp
  mpz := by
    have mpz := KeepsInsert.keepsAllocation (MpzTied.keepsInsert ghost entry)
      (KeepsJump.up (framed.keepsJump entry))
    refine KeepsAllocation.mono (KeepsAllocation.and mpz (ReleasedNumbers.grows (ghost := ghost))) ?_
    intro a o m b fresh
    refine ⟨?_, fresh⟩
    obtain ⟨i, rfl, read⟩ := fresh
    intro v h
    cases h
    exact read

namespace Closing.Input

/-- The existing closed runtime, with the external Nat table only when
the original certificate uses it. -/
def numberBase (table : Bool) (base : MpzGhost → Concrete.Runtime.Interface) (ghost : MpzGhost) :=
  if table then NatExternal.extend (base ghost) ghost else NatArithRun.extend (base ghost) ghost

/-- The corresponding source call model. -/
def numberPrims (table : Bool) :=
  { Source.Model.prims with call := if table then Source.Model.prims.withNatCalls.call
      else Source.Model.prims.call }

/-- The arithmetic calls at the combined invariant before enabling the
optional table of exported Nat functions. -/
def NumberCalls (input : Input) (members : List Input)
    (projectionIds : ProjectionHeaderClight.Identifiers) (base : MpzGhost → Concrete.Runtime.Interface)
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
    let ghost := (MpzGhost.withMalloc entry heap).headed
    CallsRefineAt (WithCounts 0 fun a s m => MpzTied ghost entry a s m ∧ ReleasedTie a s m)
      input.program (ContractLayer.extend (NatArithRun.extend (base ghost) ghost) ghost)
      projectionIds (members.map Input.declaration) functions Source.Model.prims.call

/-- The primitive calls of the Nat-only module. -/
theorem CalleeEntryReady.natNumbers {input : Input}
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {base : Concrete.Runtime.Interface} (projectionIds : ProjectionHeaderClight.Identifiers)
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {intIds : NatToIntClight.Identifiers}
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames) :
    NumberCalls input members projectionIds (fun _ => base)
      (input.contractModuleFunctionsNat members links selection false intIds natSelected) := by
  intro entry heap
  let ghost := (MpzGhost.withMalloc entry heap).headed
  exact ready.natArithPrimitivesRefineAtTable links linked
    ((isScalar.lift _).lift _) sliced
    natSliced notExtern (intIds := intIds) (entry := entry) (ghost := ghost)
    (projectionIds := projectionIds) (ContractLayer.includesOf_extend _ _)
    ((NatArithRun.includesOf_extend _ _).lift _)
    (ReleasedNumbers.tables (MpzGhost.withMalloc_framed entry heap).headed)

/-- The primitive calls of a module using both Int and Nat. -/
theorem CalleeEntryReady.intNumbers {input : Input}
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames) :
    NumberCalls input members dispatcherIds (IntArithRun.extend (dispatcher input.program))
      (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected [] []) := by
  intro entry heap
  let ghost := (MpzGhost.withMalloc entry heap).headed
  exact ready.natIntArithPrimitivesRefineAtTable links linked
    ((((dataRuntimeIncludes_dispatcher input.program).isScalar.lift _).lift _).lift _) sliced
    intSliced natSliced arithSliced notExtern (entry := entry) (ghost := ghost)
    (projectionIds := dispatcherIds) (ContractLayer.includesOf_extend _ _)
    ((NatArithRun.includesOf_extend _ _).lift _)
    (((IntArithRun.includesOf_extend _ _).lift _).lift _)
    (ReleasedNumbers.tables (MpzGhost.withMalloc_framed entry heap).headed)

/-- Calls of the absolute-value header can retain a big integer. Use
the same decrement law as the counted bodies. -/
theorem CalleeEntryReady.absNumbers {input : Input}
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames) :
    NumberCalls input members dispatcherIds
      (fun ghost => NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost)
      (input.natAbsIntFunctions members links selection intSelected intIds
        natSelected arithSelected ids) := by
  intro entry heap
  let ghost := (MpzGhost.withMalloc entry heap).headed
  let base := NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost
  let runtime := ContractLayer.extend (NatArithRun.extend base ghost) ghost
  have data : DataRuntimeIncludes base input.program dispatcherIds :=
    ((dataRuntimeIncludes_dispatcher input.program).lift _).lift _
  have ints : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost :=
    ((((IntArithRun.includesOf_extend _ _).lift _).lift _).lift _)
  have abs : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost :=
    ((ContractLayer.includesOf_union _ _ _).lift _).lift _
  have framed := (MpzGhost.withMalloc_framed entry heap).headed
  have laws := ReleasedNumbers.tables (entry := entry) framed
  exact (ready.natIntArithPrimitivesRefineAtTable links linked
    ((data.isScalar.lift _).lift _) sliced intSliced natSliced arithSliced notExtern
    (projectionIds := dispatcherIds) (ContractLayer.includesOf_extend _ _)
    ((NatArithRun.includesOf_extend _ _).lift _) ints laws).or
    (laws.natAbsCallsRefineAt
      ((framed.dropsKeeps dispatcherIds entry).and (ReleasedTie.dropsKeeps dispatcherIds)).decrement
      targets ((data.isScalar.lift _).lift _) ((data.refCount.lift _).lift _)
      (ContractLayer.includes_extend _ _) abs ints
      (canonical_ne_of_members notExtern (f := ``Int.natAbs) (by decide +kernel)))

/-- With no extra Int operations the table lookup reduces to the Nat
lookup followed by the absolute-value header. -/
theorem CalleeEntryReady.absNatNumbers {input : Input}
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames) :
    NumberCalls input members dispatcherIds
      (fun ghost => NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost)
      (input.contractModuleTableFunctionsNatNatAbs members links selection intSelected
        intIds natSelected ids [] []) := by
  have calls := ready.absNumbers links linked sliced intSliced targets natSliced
    (arithSelected := []) (by simp) notExtern
  refine Eq.mp (congrArg (NumberCalls input members dispatcherIds _) ?_) calls
  funext name
  simp [natAbsIntFunctions, contractModuleTableFunctionsNatInt, IntArithRun.selectedFunctions,
    NatArithRun.selectedMap, contractModuleTableFunctionsNatNatAbs]

/-- The absolute-value header adds no call target of the Nat table. -/
theorem absOutside (ids : NatAbsClight.Identifiers) {f : Name → Option Clight.Function}
    (outside : ∀ op : Source.Model.NatCallOp, f op.name = none) (op : Source.Model.NatCallOp) :
    (f op.name).or (NatAbs.functions (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      op.name) = none := by
  rw [outside op]
  cases op <;> rfl

/-- Ordinary Nat programs use the dispatcher as their base. -/
theorem numericScalar (input : Input) : IsScalarRuntimeLayer.Includes (dispatcher input.program) :=
  (dataRuntimeIncludes_dispatcher input.program).isScalar

/-- The original runtime and arithmetic table, on all reached heaps. Use their
release facts instead of classifying each dropped parameter as a number. -/
theorem numberReached {input : Input} {members : List Input}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {base : MpzGhost → Concrete.Runtime.Interface} {functions : Name → Option Clight.Function}
    (calls : NumberCalls input members projectionIds base functions)
    (table tails : Bool)
    (callees : ∀ entry heap,
      let ghost := (MpzGhost.withMalloc entry heap).headed
      let runtime := ContractLayer.extend (numberBase table base ghost) ghost
      ∀ d ∈ members.map Input.declaration,
        ∃ callee : GeneratedCallee input.program runtime,
          callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
          functions d.name = some callee.lowered.function ∧
          CalleeBodyReadyWith input.programCertificate input.program runtime projectionIds
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
            functions callee true [] [] tails true callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (namesNodup : (members.map fun member => member.declaration.name).Nodup)
    (parameterNamesNodup :
      ∀ member ∈ members,
        (member.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked code = true)
    (enabled : table = true →
      (input.program.input.definitions.map Prod.fst).Nodup ∧ NatExternal.Externals input.program ∧
      ∀ op : Source.Model.NatCallOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedReachedRuns input.program (fun entry heap =>
      ContractLayer.extend (numberBase table base
        (MpzGhost.withMalloc entry heap).headed) (MpzGhost.withMalloc entry heap).headed)
      projectionIds ((numberPrims table).closeCalls (members.map Input.declaration))
      (nonvoidEntries declaration.params.toList) function declaration code := by
  refine CountedReachedRuns.of_tied
    (tie := fun entry heap a s m =>
      MpzTied (MpzGhost.withMalloc entry heap).headed entry a s m ∧ ReleasedTie a s m)
    (fun reached => ⟨reached.mpzTied _, reached.releasedTie⟩) ?_
  intro entry heap args s b result last typed _ bind run
  let ghost := (MpzGhost.withMalloc entry heap).headed
  have framed := (MpzGhost.withMalloc_framed entry heap).headed
  have names : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact namesNodup
  have prim := calls entry heap
  have baseCalls : CallsRefineAt (WithCounts 0 fun a s m =>
      MpzTied ghost entry a s m ∧ ReleasedTie a s m) input.program
      (ContractLayer.extend (numberBase table base ghost) ghost) projectionIds
      (members.map Input.declaration) functions Source.Model.prims.call := by
    cases table
    · exact prim
    · exact NatExternal.callsRefineAt_extend prim
  refine ReleasedTie.moduleCallRunOn (certified := input.programCertificate)
    ((framed.dropsKeeps projectionIds entry).and (ReleasedTie.dropsKeeps projectionIds))
    (KeepsJumpUp.and (KeepsJump.up (framed.keepsJump entry)) ReleasedTie.keepsJumpUp)
    (fun held => held.2) (fun held => MpzGhost.Ties.mpzHeaders held.1.2) rfl
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (callees entry heap)
    (fun _ found => by
      obtain ⟨other, mem, rfl⟩ := List.mem_map.mp found
      exact parameterNamesNodup other mem)
    lines (fun _ found => by
      obtain ⟨other, mem, rfl⟩ := List.mem_map.mp found
      exact notExtern other mem)
    (calls := (numberPrims table).call) ?_ ?_
    baseCalls ?_ member value mapped args s b result last typed bind run
  · intro _ _ _ _ _ call
    cases table
    · exact Or.inl (Or.inl call)
    · exact call.imp_left Or.inl
  · intro _ _ _ _ _ _ lookup call
    cases table
    · exact call
    rcases call with primitive | ⟨op, named, _⟩
    · exact primitive
    · subst named
      exact nomatch lookup.symm.trans ((enabled rfl).2.2 op)
  · intro R closed direct caller
    cases table
    · exact ⟨TableCallsRefineAt.of_closedCall (T := Source.Model.ArrayOp.table)
        (fun _ _ _ _ _ call => call) closed,
        TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
          (fun _ _ _ _ _ call => call) closed⟩
    obtain ⟨nodup, externals, _⟩ := enabled rfl
    refine ⟨TableCallsRefineAt.of_closedCall (T := Source.Model.ArrayOp.table) ?_ closed,
      NatExternal.natCallsRefineAt ((ReleasedNumbers.tables framed).callInvariant _)
        (NatExternal.includesOf_extend (base ghost) ghost)
        (NatExternal.defines_of_externals nodup externals) closed⟩
    intro op _ _ _ _ call
    rcases call with primitive | ⟨nat, same, _⟩
    · exact primitive
    · exact False.elim (nat.name_ne_arrayOp op same)

end Closing.Input
end CertiLean.EndToEnd
