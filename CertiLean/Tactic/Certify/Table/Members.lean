/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Module
public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# Closing runtime contracts across local calls

A translation unit may contain helper functions, header functions and external
calls from the same table. All bodies use the same invariant. The name checks
below keep header links and local functions from masking an external.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (RuntimeTable)

/-- The table and the definitions in this file have disjoint names, and every
member uses the fragment for which the world invariant is preserved. -/
def tableChecks (kind : RuntimeTable) (heap : Bool) (members : List Input)
    (functions : Name → Option Clight.Function) : Bool :=
  (members.all fun member => ScalarLine.check heap [] [] member.code) &&
    kind.all.all fun op => (functions (kind.table.name op)).isNone

/-- The module functions cannot shadow a primitive. Therefore the proofs of
the linked header functions lift to the combined function map. -/
theorem tableLinks {ids : ProjectionHeaderClight.Identifiers}
    {runtime : Runtime.Interface}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {members : List Input} {links : List (Name × Clight.Function)}
    (input : Input)
    (invariants : TieKeeps ids good)
    (ready : ∀ m ∈ members, m.LineCalleeReady)
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) :
    CallsRefineAt good input.program runtime ids (members.map Input.declaration)
      (moduleLinkedFunctions members links) Source.Model.prim := by
  have outside : ∀ m ∈ members, m.declaration.name ∉ Source.primNames :=
    fun m mem => (ready m mem).toCalleeEntryReady.notExtern
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames :=
    List.forall_mem_map.mpr outside
  obtain ⟨header⟩ := input.headerCertificates.2
  have linksRun := Header.callsRefineAt_externLinks
    (good := good) input.programCertificate input.program rfl header runtime
    ids linked undeclared fun _ _ _ _ _ _ relation tied extension frame =>
      invariants.preserve tied relation extension frame
  rw [moduleLinkedFunctions_eq_or]
  exact CallsRefineAt.or
    (fun name _ _ _ _ call _ called => by
      rw [moduleFunctions_eq_none_of_mem_primNames outside (Source.Model.Prim.mem_primNames call.2)]
        at called
      cases called)
    linksRun

/-- Close a module at any function map whose primitive entries refine.
The checks keep table externs disjoint from every local and linked function. -/
theorem tableMembers {ids : ProjectionHeaderClight.Identifiers} (kind : RuntimeTable)
    {runtime : Runtime.Interface}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {input : Input} {members : List Input} {functions : Name → Option Clight.Function}
    (invariants : TieKeeps ids good)
    {heap : Bool} (boxes : LocatedRecursiveWith.KeepsBox ids good heap)
    (calls : TableCallsAt kind good input.program runtime ids (members.map Input.declaration)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
    (ready : ∀ m ∈ members, m.LineCalleeReady)
    (primitiveRuns : CallsRefineAt good input.program runtime ids
      (members.map Input.declaration) functions Source.Model.prim)
    (callees : ∀ m ∈ members,
      Nonempty (ReadyCallee input.programCertificate input.program runtime ids (members.map Input.declaration)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        functions m.declaration))
    (checked : tableChecks kind heap members functions = true) (member : input ∈ members)
    (lookup : functions input.declaration.name = some input.function) :
    ModelCallRefinesAt good input.program runtime ids (Source.Model.prims.withTable kind.table)
      (members.map Input.declaration) input.function input.declaration input.code := by
  let P := members.map Input.declaration
  let prims := Source.Model.prims.withTable kind.table
  have values : ∀ m ∈ members, m.declaration.value = .code m.code :=
    fun m mem => (ready m mem).toCalleeEntryReady.value
  have outside : ∀ m ∈ members, m.declaration.name ∉ Source.primNames :=
    fun m mem => (ready m mem).toCalleeEntryReady.notExtern
  have undeclared : ∀ d ∈ P, d.name ∉ Source.primNames := List.forall_mem_map.mpr outside
  obtain ⟨lines, distinct⟩ := Bool.and_eq_true_iff.mp checked
  have unmapped : ∀ op : kind.Op, functions (kind.table.name op) = none :=
    fun op => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp distinct op (kind.mem_all op))
  have valid : ∀ d ∈ P, Nonempty (ReadyCallee input.programCertificate input.program runtime
      ids P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions d) :=
    List.forall_mem_map.mpr callees
  have bodies := ReadyCallee.bodiesRefineAt_withTable kind
    (certified := input.programCertificate) rfl valid
    (checked := []) (excluded := []) (by
      intro d mem code eq
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
      rw [values m hm] at eq
      cases eq
      exact List.all_eq_true.mp lines m hm)
    invariants boxes unmapped calls
  have length : ∀ d ∈ P, ∀ f, functions d.name = some f →
      (d.params.toList.filter (!·.type.isVoid)).length = f.parameters.length :=
    fun d mem _ mapped => (valid d mem).elim fun callee =>
      (callee.entriesCallee rfl).parameters_length mapped
  have runs := callsRefineEntriesAt_closeCalls (primitives := prims)
    (fun name args s s' v call f found => by
      rcases call.2 with prim | ⟨op, named, -⟩
      · exact CallsRefineWith.entries (primsCall_outside undeclared) primitiveRuns
          name args s s' v ⟨call.1, prim⟩ f found
      · rw [← named, unmapped op] at found
        cases found) length bodies
  have refined := CallsRefineWith.ofEntries
    (run := ClightCallRunAt good input.program runtime ids)
    (fun _ _ _ _ _ _ _ n filtered run => ClightCallRunAt.allArguments n filtered run) length runs
  intro args s bound result final typed bind exec
  exact bodies (prims.closeCalls P).call (fun _ _ _ _ _ call => call) refined runs
    input.declaration (List.mem_map_of_mem member) input.code (values input member)
    input.function lookup args s bound result final typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (prims.withPartialApply (GlobalInfo.ofDecls P)))
      (prims.closeCalls P).call _ _ _).symm.trans bind) exec

end CertiLean.EndToEnd.Closing
