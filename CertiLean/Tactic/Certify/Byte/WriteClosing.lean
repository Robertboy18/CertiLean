/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Byte.WriteCalls
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# Refinement of callers of byte array writes

A body checked against the byte write table may interleave reads, pushes and slice copies.
The write can reuse an exclusive buffer, copy a shared buffer or grow the allocation.
Slice indices and lengths are tagged. An aliased source must survive the write.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ByteWriteOp)
open CertiLean.Tactic.Certify

/-- Every byte operation mentioned by the translation unit has its external prototype. -/
def _root_.CertiLean.Tactic.Certify.ByteWrite.Externals (program : CheckedProgram) : Prop :=
  ∀ op : ByteWriteOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (ByteWrite.callee op)

/-- The dispatcher with the read and write contracts. -/
def byteWriteRuntime (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  tableRuntime ByteWrite.entries program ghost

/-- Every call of the combined table refines under any invariant with the precise edit rule, when its C
function is one of the definitions of `unit`, which pass the check. -/
theorem _root_.CertiLean.Tactic.Certify.ByteWrite.callsEdit {unit program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (nodup : (unit.input.definitions.map Prod.fst).Nodup)
    (externals : ByteWrite.Externals unit) {ghost : MpzGhost} {base : BlockAllocation}
    {runtime : Runtime.Interface} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : ByteWrite.EditRule ghost base good)
    (included : ContractLayer.IncludesOf ByteWrite.entries runtime ghost) :
    TableCallsAt .writes good program runtime
      ids P primitives unit.input.definitions := by
  intro R closed context caller
  exact TableCallsRefineAt.of_runs (T := ByteWriteOp.table) (q := primitives)
    ByteWrite.callee (fun op => (ByteWrite.entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun _ _ _ _ _ step => ByteWriteOp.Step.reads step)
    (fun _ _ _ _ _ => id) (tableDefines .writes ByteWrite.callee nodup externals) closed
    (fun op _ _ _ _ => fun step typed =>
      ByteWrite.runEdit (op := op) laws included
        step typed)

/-- Every call of the combined table refines under any invariant with the copy rule. -/
theorem _root_.CertiLean.Tactic.Certify.ByteWrite.callsWith {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (externals : ByteWrite.Externals program) {ghost : MpzGhost} {base : BlockAllocation}
    {runtime : Runtime.Interface} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : ByteWrite.CopyRule ghost base good)
    (included : ContractLayer.IncludesOf ByteWrite.entries runtime ghost) :
    TableCallsAt .writes good program runtime
      ids P primitives :=
  ByteWrite.callsEdit (base := base) nodup externals
    ⟨laws.tied, fun rel ext _ _ frame => laws.keeps rel ext frame.afterCopy, laws.empty⟩ included

/-- Every call of the combined table refines under the byte buffer invariant. -/
theorem _root_.CertiLean.Tactic.Certify.ByteWrite.calls {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (externals : ByteWrite.Externals program) (ghost : MpzGhost) (base : BlockAllocation) :
    TableCallsAt .writes (ByteWrite.Tied ghost base) program (tableRuntime ByteWrite.entries program ghost ids)
      ids P primitives :=
  ByteWrite.callsWith (base := base) nodup externals .buffers
    (ContractLayer.includesOf_union _ (DataRuntime dispatcherBase program ids) ghost)

/-- A checked function refines the source model with reads and byte writes. -/
def ByteWriteRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  TableModuleRefines .writes ByteWrite.entries ByteWrite.Tied program [declaration]
    function declaration code

/-- Enable the byte write table for a body with distinct definition names. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.byteWrite
    (program : CheckedProgram) (globals : GlobalInfo) (ghost : MpzGhost)
    (nodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program (byteWriteRuntime program ghost) dispatcherIds Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.tableCall .writes ByteWrite.entries program globals ghost nodup

namespace Closing.Input

/-- A successful byte write body check gives the refinement claim for its declaration.
The external and name checks prevent a call from resolving to a different definition. -/
theorem CalleeEntryReady.byteWriteRefines {input : Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : ByteWrite.Externals input.program)
    (outside : input.declaration.name ∉ ByteWriteOp.all.map ByteWriteOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReady input.programCertificate input.program
          (byteWriteRuntime input.program ghost) dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions (ready.callee body input.program (byteWriteRuntime input.program ghost))
          input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ByteWriteRefines input.program input.function input.declaration input.code :=
  CalleeEntryReady.tableCallRefines .writes ByteWrite.entries ByteWrite.Tied ready body
    (fun ghost base _ => ByteWrite.keeps dispatcherIds ghost base)
    (fun ghost base _ => ByteWrite.calls nodup externals ghost base) outside bodyReady line

end Closing.Input
end CertiLean.EndToEnd
