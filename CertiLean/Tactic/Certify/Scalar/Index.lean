/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Nat.ArithModule
public import CertiLean.Tactic.Certify.Scalar.Boxes

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Arithmetic and comparisons in scalar array readers

One invariant tracks large numbers and the live array payloads. A comparison
leaves those payloads alone. An arithmetic operation may allocate a number,
which is disjoint from all scalar arrays already in the heap.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ScalarTable

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Tactic.Certify CertiLean.Tactic.Header
open Contract (NatComparison)
open Closing

/-- The comparison wrappers present in the program and the selected arithmetic bodies. -/
structure Selection where
  compares : NatComparison → Bool
  ids : NatComparison → NatCompareClight.Identifiers
  arithmetic : List NatArithClight.Kind

/-- Every selected wrapper has its own checked Clight slice. A remainder can
retain its dividend and therefore needs a different ownership argument. -/
structure Selection.Checked (ops : Selection) (program : CheckedProgram) : Prop where
  comparisons : ∀ c : NatComparison, ops.compares c = true → c.Slice program (ops.ids c)
  noMod : NatArithClight.Kind.mod ∉ ops.arithmetic
  slices : ∀ k ∈ ops.arithmetic, NatArithRun.Slice program k

/-- Local declarations and header links take precedence over numeric wrappers. -/
def functions (ops : Selection) (members : List Input) (links : List (Name × Clight.Function))
    (name : Name) : Option Clight.Function :=
  ((moduleLinkedFunctions members links name).or
    (NatComparison.functions ops.compares ops.ids name)).or
    (NatArithRun.selectedFunctions ops.arithmetic name)

/-- These calls require the selected reads, the comparison helpers and the
large-result branches of natural arithmetic. -/
def withIndex (k : ScalarKind) (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  tableRuntime (entries k ++ Contract.registry ++ Contract.NatArith.family.entries)
    program ghost (tableIds true)

/-- Use the ordinary inline header and the same read validator for both layouts. -/
noncomputable def profile (k : ScalarKind) (input : Input) (inline : input.inlineClosure = true)
    (globals : GlobalInfo) (ghost : MpzGhost)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile input.program (withIndex k input.program ghost) (tableIds true) input.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.headerContractOver input inline globals
      ((DataRuntimeIncludes.dataRuntime _ _ _).lift _) with
    tableCalls := some ([.fixed (kind k)], .all nodup) }

/-- The operational claim on the caller's MPZ representation. -/
def IndexedRefines (k : ScalarKind) (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (d : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
    let ghost := MpzGhost.withWord entry heap
    ModelCallRefinesAt (Tied k ghost entry) program (withIndex k program ghost)
      (tableIds true) (Source.Model.prims.withTable (kind k).table) P function d code

/-- The linked primitives and both numeric wrapper families preserve the read
invariant under their ordinary calls. The index of a read may therefore be
computed from a size, tested, or computed in another module member. -/
theorem indexedRefines (k : ScalarKind) (ops : Selection) {input : Input} {members : List Input}
    {links : List (Name × Clight.Function)}
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : check k input.program)
    (selected : ops.Checked input.program)
    (ready : ∀ m ∈ members, m.LineCalleeReady)
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees : ∀ ghost : MpzGhost, ∀ m ∈ members,
      Nonempty (ReadyCallee input.programCertificate input.program
        (withIndex k input.program ghost)
        (tableIds true) (members.map Input.declaration)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        (functions ops members links) m.declaration))
    (checked : tableChecks (kind k) true members (functions ops members links) = true)
    (member : input ∈ members)
    (lookup : functions ops members links input.declaration.name = some input.function) :
    IndexedRefines k input.program (members.map Input.declaration) input.function
      input.declaration input.code := by
  intro entry heap ghost
  let runtime := withIndex k input.program ghost
  let ids := tableIds true
  have available : ContractLayer.IncludesOf
      (entries k ++ Contract.registry ++ Contract.NatArith.family.entries) runtime ghost :=
    ContractLayer.includesOf_union _ (DataRuntime dispatcherBase input.program ids) ghost
  have layer : ContractLayer.Includes runtime ghost :=
    available.mono fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  have scalar : IsScalarRuntimeLayer.Includes runtime :=
    ((DataRuntimeIncludes.dataRuntime dispatcherBase input.program ids).lift _).isScalar
  have payload := ScalarArrayCall.keeps k ids
  have keep : TieKeeps ids (Tied k ghost entry) :=
    ((MpzGhost.withWord_framed entry heap).keeps ids entry).and payload
  have outside : ∀ m ∈ members, m.declaration.name ∉ Source.primNames :=
    fun m mem => (ready m mem).toCalleeEntryReady.notExtern
  refine tableMembers (kind k) keep (boxes k (MpzGhost.withWord_framed entry heap))
    (calls k nodup externals (available.mono fun _ h =>
      List.mem_append_left _ (List.mem_append_left _ h))) ready ?_
    (callees ghost) checked member lookup
  refine ((tableLinks input keep ready linked).or ?_).or ?_
  · exact NatComparison.callsRefineAt_of_runs
      (fun c chosen => NatComparison.clightCallRunAt (selected.comparisons c chosen) scalar layer
        (fun _ _ _ _ rel tied same =>
          (keep.preserve tied rel (BlockAllocation.Extends.refl _) same).1.2)
        (fun _ _ _ _ _ rel tied ext same => keep.preserve tied rel ext same))
      (fun d mem c => Input.canonical_ne_of_members outside (f := c.source)
        (by cases c <;> decide +kernel) d mem)
  · refine NatArithRun.callsRefineAt_selected_and payload.preserve ?_ scalar layer
      (available.mono fun _ h => List.mem_append_right _ h)
      selected.noMod selected.slices
      (fun d mem k _ => Input.canonical_ne_of_members outside (f := (NatArithRun.kindOp k).source)
        (by cases k <;> decide +kernel) d mem)
    intro n reserved alloc later state m out rel held ext same
    exact ByteArrayCall.PayloadTie.allocate (ScalarArrayCall.held_agrees _) held rel same ext
      (fun _ _ _ eq => by cases eq)

end CertiLean.EndToEnd.ScalarTable
