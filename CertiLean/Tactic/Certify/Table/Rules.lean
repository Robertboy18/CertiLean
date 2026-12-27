/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Header
public import CertiLean.Simulation.Concrete.Call.AllTables
public import CertiLean.Tactic.Certify.Byte.ArrayClosing
public import CertiLean.Tactic.Certify.Byte.WriteClosing
public import CertiLean.Tactic.Certify.Closing.Float
public import CertiLean.Tactic.Certify.Closing.Number
public import CertiLean.Tactic.Certify.IP.Closing
public import CertiLean.Tactic.Certify.Scalar.ExportClosing
public import CertiLean.Tactic.Certify.Table.Members

/-!
# The contracts of a checked module

Selecting a runtime table fixes the source calls, Clight entries, memory
invariant and program checks together. A module uses the same invariant
for all its functions, including compiler-generated helpers.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (RuntimeTable ScalarKind)
open CertiLean.Tactic.Certify

/-- A table and the proofs required for all callers of its entries. -/
structure TableRules (kind : RuntimeTable) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) where
  entries : List Contract.Entry
  tie : MpzGhost → BlockAllocation → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop
  check : Prop
  keeps : ∀ ghost entry, MpzGhost.Route ghost entry → TieKeeps ids (tie ghost entry)
  calls : ∀ {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}, (program.input.definitions.map Prod.fst).Nodup →
    check → ∀ ghost entry, MpzGhost.Route ghost entry →
    TableCallsAt kind (tie ghost entry) program (tableRuntime entries program ghost ids)
      ids P primitives

namespace ScalarTable

/-- Which externs a body can read for each scalar layout. -/
def kind : ScalarKind → RuntimeTable
  | .byte => .bytes
  | .float => .floats

/-- The contracts selected by the layout. -/
def entries : ScalarKind → List Contract.Entry
  | .byte => ByteArrayCall.entries
  | .float => FloatCall.entries

/-- Check only the definitions that occur in this translation unit. -/
def check (k : ScalarKind) (program : CheckedProgram) : Prop :=
  match k with
  | .byte => ByteArrayCall.Externals program
  | .float => FloatCall.Externals program

/-- The read proof only requires the corresponding rows to be present.
A caller may include additional arithmetic contracts. -/
theorem calls (k : ScalarKind) {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {runtime : Runtime.Interface} {ghost : MpzGhost} {base : BlockAllocation}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (checks : check k program) (available : ContractLayer.IncludesOf (entries k) runtime ghost) :
    TableCallsAt (kind k) (Tied k ghost base) program runtime ids P primitives := by
  cases k with
  | byte =>
    intro R closed ctx caller
    exact ByteArrayCall.byteArrayCallsRefineAt (fun tie => tie.2)
      (fun op _ _ _ _ => available.one _ (ByteArrayCall.entry_mem op))
      (ByteArrayCall.defines_of_externals nodup checks)
      (fun _ _ _ _ _ none => none) closed
  | float => exact FloatCall.calls nodup checks ghost base available

/-- Scalar reads without an arithmetic header use just their own rows. -/
def rules (k : ScalarKind) (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) :
    TableRules (kind k) program ids where
  entries := entries k
  tie := Tied k
  check := check k program
  keeps _ entry route := (route.framed.keeps ids entry).and (ScalarArrayCall.keeps k ids)
  calls nodup checks ghost _ _ :=
    calls k nodup checks (ContractLayer.includesOf_union _ (DataRuntime dispatcherBase program ids) ghost)

end ScalarTable

/-- The rules of a table that only the counted route takes. No program that defines one of its
operations passes the check, so the standalone route takes no call of it. -/
def TableRules.none (kind : RuntimeTable) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) : TableRules kind program ids where
  entries := []
  tie := MpzTied
  check := definesAny (kind.all.map kind.table.symbol) program = false
  keeps _ entry route := route.framed.keeps ids entry
  calls _ none _ _ _ := by
    intro _ _ _ _
    exact .of_undefined fun op _ _ named =>
      not_mem_of_definesAny none (List.mem_map_of_mem (kind.mem_all op)) named

/-- The only external assumptions of each table are its own runtime contracts. -/
def tableRules (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) :
    (kind : RuntimeTable) → TableRules kind program ids
  | .bytes => ScalarTable.rules .byte program ids
  | .floats => ScalarTable.rules .float program ids
  | .ip => {
      entries := IPCall.entries, tie := fun _ _ => ByteArrayCall.PayloadTie IPCall.Held
      check := IPCall.Externals program
      keeps := fun _ _ _ => IPCall.keeps ids
      calls := fun nodup checks ghost _ _ => IPCall.calls nodup checks ghost }
  | .writes => {
      entries := ByteWrite.entries, tie := ByteWrite.Tied, check := ByteWrite.Externals program
      keeps := fun ghost entry _ => ByteWrite.keeps ids ghost entry
      calls := fun nodup checks ghost entry _ => ByteWrite.calls nodup checks ghost entry }
  | .numbers => {
      entries := Number.entries
      tie := Tactic.Header.NumberExternal.Tied (Number.consumes program)
      check := Number.Checks program
      keeps := fun _ _ route => Tactic.Header.NumberExternal.Tied.keeps _ route ids
      calls := fun nodup checks => Number.calls nodup checks }
  | .scalars => {
      entries := Contract.ScalarExport.entries, tie := fun _ _ _ _ _ => True
      check := ScalarExport.Externals program
      keeps := fun _ _ _ => TieKeeps.trivial ids
      calls := fun nodup checks ghost _ _ => ScalarExport.calls nodup checks
        (ContractLayer.includesOf_union _ (DataRuntime dispatcherBase program ids) ghost) }
  | .names => .none .names program ids
  | .panics => .none .panics program ids
  | .refs => .none .refs program ids
  | .stringWrites => .none .stringWrites program ids
  | .freshBytes => .none .freshBytes program ids
  | .stringTests => .none .stringTests program ids
  | .arrayMarks => .none .arrayMarks program ids
  | .owners => .none .owners program ids
  | .allocations => .none .allocations program ids
  | .promises => .none .promises program ids
  | .waits => .none .waits program ids

/-- Only a body that needs projection or unboxing helpers uses the inline header. -/
def tableIds (inline : Bool) : ProjectionHeaderClight.Identifiers :=
  if inline then Program.GeneratedMainInlineHeader.identifiers.projection else dispatcherIds

/-- Runtime interface for any selected table at the unit's projection identifiers. -/
def runtimeFor (kind : RuntimeTable) (inline : Bool) (program : CheckedProgram)
    (ghost : MpzGhost) : Runtime.Interface :=
  tableRuntime (tableRules program (tableIds inline) kind).entries program ghost (tableIds inline)

/-- The inline-header profile checks projections, links and runtime calls together. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.headerTable
    (kind : RuntimeTable) (input : Closing.Input) (inline : input.inlineClosure = true)
    (globals : GlobalInfo) (ghost : MpzGhost)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile input.program (runtimeFor kind true input.program ghost) (tableIds true) input.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.headerContractOver input inline globals
      ((DataRuntimeIncludes.dataRuntime _ _ _).lift _) with
    tableCalls := some ([.fixed kind], .all nodup) }

/-- Every call of a module member runs with this table and its memory invariant. -/
def RuntimeModuleRefines (kind : RuntimeTable) (inline : Bool) (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (d : Decl .impure)
    (code : Code .impure) : Prop :=
  let rules := tableRules program (tableIds inline) kind
  TableModuleRefines kind rules.entries rules.tie program P function d code (tableIds inline)

namespace Closing

/-- Validated bodies and definition checks suffice for the module claim. -/
theorem runtimeModuleRefines (kind : RuntimeTable) (inline : Bool) {input : Input} {members : List Input}
    {links : List (Name × Clight.Function)}
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : (tableRules input.program (tableIds inline) kind).check)
    (ready : ∀ m ∈ members, m.LineCalleeReady)
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees : ∀ ghost : MpzGhost, ∀ m ∈ members,
      Nonempty (ReadyCallee input.programCertificate input.program
        (runtimeFor kind inline input.program ghost)
        (tableIds inline) (members.map Input.declaration)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        (moduleLinkedFunctions members links) m.declaration))
    (checked : tableChecks kind false members (moduleLinkedFunctions members links) = true)
    (member : input ∈ members)
    (lookup : moduleLinkedFunctions members links input.declaration.name = some input.function) :
    RuntimeModuleRefines kind inline input.program (members.map Input.declaration)
      input.function input.declaration input.code := by
  intro ghost entry route
  let rules := tableRules input.program (tableIds inline) kind
  have keep := rules.keeps ghost entry route
  exact tableMembers kind keep (.tagged keep.preserve) (rules.calls nodup externals ghost entry route) ready
    (tableLinks input keep ready linked) (callees ghost) checked member lookup

end Closing
end CertiLean.EndToEnd
