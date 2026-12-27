/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.ArrayCall
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# Refinement for bodies that read binary64 arrays

The check requires the actual declaration of each called symbol to have the
right ABI. The proof extends the dispatcher by just the four reads. The payload
invariant relates each eight-byte scalar array to the double loads at its block.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (FloatOp ScalarKind)

namespace CertiLean.Tactic.Certify.FloatCall

/-- The contract read by a step of each operation. -/
def entry : FloatOp → Contract.Entry
  | .size => Contract.floatArraySizeEntry
  | .usize => Contract.scalarArraySizeEntry
  | .get => Contract.floatArrayFgetEntry
  | .uget => Contract.floatArrayUgetEntry

instance entry_exact {op : FloatOp} : (entry op).Exact := by
  cases op with
  | size => exact (inferInstance : Contract.floatArraySizeEntry.Exact)
  | usize => exact (inferInstance : Contract.scalarArraySizeEntry.Exact)
  | get => exact (inferInstance : Contract.floatArrayFgetEntry.Exact)
  | uget => exact (inferInstance : Contract.floatArrayUgetEntry.Exact)

/-- The runtime declarations for the entire table, including the two index types. -/
def entries := FloatOp.all.map entry

/-- The C declaration of the selected operation. -/
def callee (op : FloatOp) : Clight.Fundef :=
  (entry op).fundef

/-- No definition may shadow a used external with another signature or body. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : FloatOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- Both layouts use a number invariant and a read-only payload invariant. -/
def _root_.CertiLean.EndToEnd.ScalarTable.Tied (k : ScalarKind) (ghost : MpzGhost) (entry alloc : BlockAllocation)
    (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  MpzTied ghost entry alloc s m ∧ ByteArrayCall.PayloadTie (ScalarArrayCall.Held k) alloc s m

/-- Every step of the table runs in the extended dispatcher, at every caller, when its C function is
one of the definitions of `unit`, which pass the check. The program can have others.
The generic scalar-array rule supplies the memory and value arguments. -/
theorem callsRefineAt {ids : ProjectionHeaderClight.Identifiers} {unit program : CheckedProgram}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    (nodup : (unit.input.definitions.map Prod.fst).Nodup) (externals : Externals unit)
    (ghost : MpzGhost) {runtime : Runtime.Interface}
    (available : ContractLayer.IncludesOf entries runtime ghost) :
    ∀ {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop},
      (∀ {a s m}, good a s m → ByteArrayCall.PayloadTie (ScalarArrayCall.Held .float) a s m) →
      ∀ {context caller} {R : Source.CallRel (CertiLean.Runtime.model primitives)},
      (∀ name args s t v, R name args s t v →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable FloatOp.table).call Source.Model.enter Source.Model.leave
          name args s t v) →
      TableCallsRefineAt FloatOp.table good program runtime ids P primitives context caller R
        (definitions := unit.input.definitions) := by
  intro good tied context caller R closed
  refine TableCallsRefineAt.of_runs (T := FloatOp.table) (q := primitives)
    callee (fun op => (entry op).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => FloatOp.Step.reads step) (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .floats callee nodup externals) closed ?_
  intro op _ _ _ _ resultTyped values s s' v step typed
  have included := available.one
    (entry op) (List.mem_map_of_mem (FloatOp.mem_all op))
  cases op with
  | size =>
    obtain ⟨_, _, _, _, _, rfl, found, payload, small, rfl, rfl⟩ := step
    exact (ScalarArrayCall.size (good := good) .float .boxed "lean_float_array_size" tied
      included found payload small typed).fundefCallRunAt _ _
  | usize =>
    obtain ⟨_, _, _, _, _, rfl, found, payload, small, rfl, rfl⟩ := step
    exact (ScalarArrayCall.size (good := good) .float .word "lean_sarray_size" tied
      (ScalarArrayCall.includes_size .float included) found payload small typed).fundefCallRunAt _ _
  | get | uget =>
    obtain ⟨_, _, _, _, _, i, _, bits, rfl, found, payload, small, got, rfl, rfl⟩ := step
    exact (ScalarArrayCall.get (good := good) .float _ _ ScalarClight.float64Type (i := i) (x := bits)
      tied included found payload small got typed).fundefCallRunAt _ _

/-- The standalone float table supplies the payload tie at every caller. -/
theorem calls {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (externals : Externals program)
    (ghost : MpzGhost) (start : BlockAllocation) {runtime : Runtime.Interface}
    (available : ContractLayer.IncludesOf entries runtime ghost) :
    EndToEnd.TableCallsAt .floats (EndToEnd.ScalarTable.Tied .float ghost start) program runtime ids P primitives := by
  intro R closed context caller
  exact callsRefineAt nodup externals ghost available (fun h => h.2) closed

end CertiLean.Tactic.Certify.FloatCall

namespace CertiLean.EndToEnd

open CertiLean.Tactic.Certify

/-- The dispatcher with the four binary64 array reads enabled. -/
abbrev floatCallRuntime (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  tableRuntime FloatCall.entries program ghost

/-- Validator profile selecting binary64 reads with unique definitions. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.floatCall :=
  BodyProfile.tableCall .floats FloatCall.entries

/-- Refinement of one declaration under the arithmetic and scalar array invariants. -/
def FloatCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  TableModuleRefines .floats FloatCall.entries (ScalarTable.Tied .float) program [declaration] function
    declaration code

namespace Closing.Input

/-- Every body accepted at this profile refines the corresponding Clight function. -/
theorem CalleeEntryReady.floatCallRefines {input : Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : FloatCall.Externals input.program)
    (outside : input.declaration.name ∉ FloatOp.all.map FloatOp.name)
    (bodyReady : ∀ ghost : MpzGhost, CalleeBodyReady input.programCertificate input.program
      (floatCallRuntime input.program ghost) dispatcherIds [input.declaration]
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      input.functions (ready.callee body input.program (floatCallRuntime input.program ghost))
      input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    FloatCallRefines input.program input.function input.declaration input.code :=
  ready.tableCallRefines .floats FloatCall.entries (ScalarTable.Tied .float) body
    (fun _ start route => (route.framed.keeps dispatcherIds start).and
      (ScalarArrayCall.keeps .float dispatcherIds))
    (fun ghost start _ => FloatCall.calls nodup externals ghost start
      (ContractLayer.includesOf_union _ (DataRuntime dispatcherBase _ _) ghost)) outside bodyReady line

end Closing.Input
end CertiLean.EndToEnd
