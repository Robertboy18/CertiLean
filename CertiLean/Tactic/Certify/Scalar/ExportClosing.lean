/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.ScalarExport
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# Refinement for bodies that call exported functions on scalars

The check requires the declaration of each called symbol in the translation unit to have the C
signature of its row. The calls refine at every invariant of the world (`calls`), so the claim of a
single body asks nothing of the memory of its caller.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ScalarOp)

namespace CertiLean.Tactic.Certify.ScalarExport

/-- The C declaration of an exported function, from the signature of its contract. -/
def callee (op : ScalarOp) : Clight.Fundef :=
  (Contract.ScalarExport.entry op).fundef

/-- Every exported function that the program defines is the external function of its contract. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : ScalarOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- Every call of the table whose C function is one of the definitions of `unit`, which pass the check,
refines, at every program, every invariant `good` and in every runtime with the contracts. -/
theorem calls {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ids : ProjectionHeaderClight.Identifiers} {unit program : CheckedProgram}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (nodup : (unit.input.definitions.map Prod.fst).Nodup) (externals : Externals unit)
    (available : ContractLayer.IncludesOf Contract.ScalarExport.entries runtime ghost) :
    EndToEnd.TableCallsAt .scalars good program runtime ids P primitives
      unit.input.definitions := by
  intro R closed context caller
  refine TableCallsRefineAt.of_runs (T := ScalarOp.table) (q := primitives)
    callee (fun op => (Contract.ScalarExport.entry op).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => ScalarOp.Step.reads step) (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .scalars callee nodup externals) closed ?_
  intro op _ _ _ _ _ _ _ _ _ step typed
  rw [presentBy_eq_self (dropped := ScalarOp.table.dropped op)
    (List.forall_mem_map.mpr fun _ _ => rfl)]
  exact (Header.ScalarExport.run available step typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.ScalarExport

namespace CertiLean.EndToEnd

open CertiLean.Tactic.Certify

/-- The dispatcher with the contracts of the exported functions on scalars. -/
abbrev scalarExportRuntime (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  tableRuntime Contract.ScalarExport.entries program ghost

/-- The validator profile that accepts calls of the exported functions on scalars. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.scalarExport :=
  BodyProfile.tableCall .scalars Contract.ScalarExport.entries

/-- Refinement of one declaration that calls exported functions on scalars. It asks nothing of the
memory of the caller. -/
def ScalarExportRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  TableModuleRefines .scalars Contract.ScalarExport.entries (fun _ _ _ _ _ => True) program
    [declaration] function declaration code

namespace Closing.Input

/-- Every body accepted at this profile refines the corresponding Clight function. -/
theorem CalleeEntryReady.scalarExportRefines {input : Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : ScalarExport.Externals input.program)
    (outside : input.declaration.name ∉ ScalarOp.all.map ScalarOp.name)
    (bodyReady : ∀ ghost : MpzGhost, CalleeBodyReady input.programCertificate input.program
      (scalarExportRuntime input.program ghost) dispatcherIds [input.declaration]
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      input.functions (ready.callee body input.program (scalarExportRuntime input.program ghost))
      input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ScalarExportRefines input.program input.function input.declaration input.code :=
  ready.tableCallRefines .scalars Contract.ScalarExport.entries (fun _ _ _ _ _ => True) body
    (fun _ _ _ => TieKeeps.trivial dispatcherIds)
    (fun ghost _ _ => ScalarExport.calls nodup externals
      (ContractLayer.includesOf_union _ (DataRuntime dispatcherBase _ _) ghost)) outside bodyReady line

end Closing.Input
end CertiLean.EndToEnd
