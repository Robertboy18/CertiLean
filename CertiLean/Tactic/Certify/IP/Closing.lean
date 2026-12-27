/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.IP.Call
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# Closing functions that parse or print an IP address

All four signatures are checked against the lowered unit. The caller
supplies the representations of any strings and addresses it passes.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (IPOp)
open CertiLean.Tactic.Certify

namespace CertiLean.Tactic.Certify.IPCall

/-- The address operations selected by this profile. -/
def entries := IPOp.all.map Contract.IP.entry

/-- The Clight declaration derived from each contract's signature. -/
def callee (op : IPOp) : Clight.Fundef :=
  (Contract.IP.entry op).fundef

/-- Every address helper present in the unit must be the matching external. -/
def Externals (prog : CheckedProgram) : Prop :=
  ∀ op : IPOp,
    functionAt prog.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt prog.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- The generic table proof uses the same simulation for every address operation. -/
theorem calls {prog : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {prims : CertiLean.Runtime.Primitives}
    (nodup : (prog.input.definitions.map Prod.fst).Nodup)
    (checks : Externals prog) (ghost : MpzGhost) :
    EndToEnd.TableCallsAt .ip (ByteArrayCall.PayloadTie Held) prog
      (EndToEnd.tableRuntime entries prog ghost ids) ids P prims := by
  intro R closed ctx caller
  refine TableCallsRefineAt.of_runs (T := IPOp.table) (q := prims)
    callee (fun op => (Contract.IP.entry op).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => IPOp.Step.reads step) (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .ip callee nodup checks) closed ?_
  intro op _ _ _ _ resultTyped values s t r step typed
  have member : Contract.IP.entry op ∈ entries := List.mem_map_of_mem (IPOp.mem_all op)
  have idArgs : presentBy (IPOp.table.dropped op) values = values := by cases values <;> rfl
  rw [idArgs]
  exact (run (op := op) (ghost := ghost) (runtime := EndToEnd.tableRuntime entries prog ghost ids)
    ((ContractLayer.includesOf_union entries (DataRuntime EndToEnd.dispatcherBase prog ids) ghost).mono
      (by intro e h; cases List.mem_singleton.mp h; exact member)) step typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.IPCall

namespace CertiLean.EndToEnd

/-- Address calls extend the same dispatcher as ordinary module calls. -/
def ipRuntime (prog : CheckedProgram) (ghost : MpzGhost) :=
  tableRuntime IPCall.entries prog ghost

/-- Select the address table when checking a single body. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.ip :=
  BodyProfile.tableCall .ip IPCall.entries

/-- Clight refinement for a declaration using only the address table and base calls. -/
def IPRefines (prog : CheckedProgram) (fn : Clight.Function)
    (d : Decl .impure) (body : Code .impure) : Prop :=
  TableModuleRefines .ip IPCall.entries (fun _ _ => ByteArrayCall.PayloadTie IPCall.Held)
    prog [d] fn d body

namespace Closing.Input

/-- The declaration cannot shadow a conversion. The validated body and ABI checks
instantiate the general one-declaration refinement theorem. -/
theorem CalleeEntryReady.ipRefines {input : Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (checks : IPCall.Externals input.program)
    (outside : input.declaration.name ∉ IPOp.all.map IPOp.name)
    (validated : ∀ ghost, CalleeBodyReady input.programCertificate input.program
      (ipRuntime input.program ghost) dispatcherIds [input.declaration]
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      input.functions (ready.callee body input.program (ipRuntime input.program ghost)) input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    IPRefines input.program input.function input.declaration input.code :=
  ready.tableCallRefines .ip IPCall.entries (fun _ _ => ByteArrayCall.PayloadTie IPCall.Held) body
    (fun _ _ _ => IPCall.keeps dispatcherIds) (fun ghost _ _ => IPCall.calls nodup checks ghost)
    outside validated line

end Closing.Input
end CertiLean.EndToEnd
