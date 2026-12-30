/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Array.SetBang
public import CertiLean.Tactic.Certify.Route.Externs

import all Init.Meta.Defs
import all Init.Prelude

/-! # The checked store as an explicit runtime requirement

A store does not change the contracts required of every counted module.
The ordinary definition checks omit its family from their list of enabled
calls. We restore exactly this family below, by verifying the prototypes,
the original ownership test contract and the extra store contract.
The body check still sees all names of this family. Other families keep
their definition checks and any prior exclusions.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ArrayOp CallFamily FamilyOp RuntimeTable OwnedOp)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Header

/-- Names handled by the supplementary proof for the ownership family. -/
def ownedNames : List Name := OwnedOp.all.map OwnedOp.name

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- No operation of another family has one of these names. -/
theorem other_ownedNames {kind : CallFamily} (other : kind ≠ .fixed .owners) (op : kind.Op) :
    kind.name op ∉ ownedNames := by
  cases kind with
  | fixed kind =>
    rintro member
    obtain ⟨owned, -, same⟩ := List.mem_map.mp member
    rcases RuntimeTable.same_table_of_name (a := .owners) (b := kind)
      (x := owned) (y := op) same with rfl | ⟨eq, -⟩ | ⟨eq, -⟩
    · exact other rfl
    · cases eq
    · cases eq
  | foreign row =>
    have checked : row.1.name ∉ ownedNames :=
      of_decide_eq_true (Source.Model.ForeignOp.check
        (p := fun c => decide (c.name ∉ ownedNames)) (by decide +kernel) row)
    exact checked

/-- Keep the ordinary array and arithmetic calls, restoring the complete
ownership family at the explicit contract for `lean_array_set`. -/
theorem ownedTables {gives : Source.Model.ForeignAnswers} {need : RouteConfig}
    {codes : Name → Value} {ghost : MpzGhost}
    {entry : BlockAllocation} (framed : ghost.Framed) [route : ghost.headed.Route entry]
    (enabled : need.hasArrayCall .set = true)
    {program : CheckedProgram} {excluded : List Name} {directContext : Direct.Context}
    (unitDefined : TablesUnit need program directContext.functionInfo (ownedNames ++ excluded))
    {runtime : Runtime.Interface}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (arrays : ContractLayer.IncludesOf tableRunEntries runtime ghost.headed)
    (tables : ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost.headed)
    (extra : ContractLayer.IncludesOf OwnedCall.entries runtime ghost.headed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTables gives).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TablesRefineAt gives
      (WithCounts 0 (RouteTie need codes (RouteStrings program) ghost.headed entry)) program
      runtime projectionIds P primitives directContext caller R excluded := by
  have ordinary := RouteTie.tablesRefineAt (code := codes) (entry := entry)
    (projectionIds := projectionIds) (caller := caller) framed unitDefined isScalar
    (arrays.mono fun _ found => List.mem_append_left _ found)
    (arrays.mono fun _ found => List.mem_append_right _ found)
    tables (fun _ _ _ _ _ call => call) closed
  refine ⟨ordinary.arrays, ordinary.nats, ordinary.exacts, ?_⟩
  intro kind decl call op named symbol outside stuck checked member
  by_cases eq : kind = .fixed .owners
  · subst kind
    obtain ⟨unit, _, defined, own⟩ := unitDefined
    have present := own rfl call (symbol ▸ (CallFamily.fixed .owners).symbol_mem_tableSymbols op)
    rcases defined.runtimeCalls (.fixed .owners) with none | passed
    · exact (not_mem_of_definesAny none
        (List.mem_map_of_mem ((CallFamily.fixed .owners).mem_all op))
        ((congrArg LP64ClightContext.context.identifier symbol).symm.trans
          call.identifierResolution) present).elim
    refine TableCallsRefineAt.of_alone (T := OwnedOp.table) (primitives := primitives)
      (definitions := unit.input.definitions)
      (accepts := fun op ps => ps.map DroppedParameter = op.dropped)
      (fun op _ _ _ _ call => FamilyOp.alone_of_withTables ⟨.fixed .owners, op⟩ call)
      closed ?_ call op named symbol outside stuck checked.1 present
    intro R closed
    refine TableCallsRefineAt.of_runs (T := OwnedOp.table) (q := primitives)
      OwnedCall.callee OwnedCall.parameters (fun op => by cases op <;> exact ⟨_, _, rfl⟩)
      (fun op _ _ _ _ step => OwnedOp.Step.reads (op := op) step)
      (fun _ _ _ _ _ => id)
      (tableDefines .owners OwnedCall.callee defined.nodup passed) closed ?_
    intro op _ _ _ _ _ _ _ _ _ step typed
    cases op with
    | exclusive =>
      have owner : ContractLayer.IncludesOf [OwnerCall.entry] runtime ghost.headed :=
        tables.mono fun _ => mem_routeTableEntries (kind := .fixed .owners)
      exact ((OwnerCall.refines (op := .exclusive) step).externalCallRunAt owner
        (.head _) typed).fundefCallRunAt _ _
    | setBang =>
      exact ((OwnedCall.refines framed enabled step).externalCallRunAt extra
        (.head _) typed).fundefCallRunAt _ _
  · exact ordinary.runtimeCalls kind call op named symbol outside stuck
      ⟨checked.1, fun mem => (List.mem_append.mp mem).elim (other_ownedNames eq op) checked.2⟩
      member

/-- Ordinary tables or tables with an additional checked store. In the latter
case the general table proof omits the ownership family. The separate
`ownedTables` proof restores that family using the actual runtime contract
and the configuration's array-set capability. -/
abbrev StoreTables (checked : Bool) (gives : Source.Model.ForeignAnswers) (need : RouteConfig)
    (base : MpzGhost → Runtime.Interface) (input : Closing.Input)
    (members : List Closing.Input) (excluded : List Name) : Prop :=
  if checked then
    ExternsUnit gives need base input members (ownedNames ++ excluded) ∧
      need.hasArrayCall .set = true ∧
      ∀ ghost, ContractLayer.IncludesOf OwnedCall.entries (base ghost) ghost
  else
    ExternsUnit gives need base input members excluded

/-- Assemble the checked variant from the three obligations discharged by the caller. -/
theorem StoreTables.checked {gives : Source.Model.ForeignAnswers} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {members : List Closing.Input} {excluded : List Name}
    (tables : ExternsUnit gives need base input members (ownedNames ++ excluded))
    (enabled : need.hasArrayCall .set = true)
    (extra : ∀ ghost, ContractLayer.IncludesOf OwnedCall.entries (base ghost) ghost) :
    StoreTables true gives need base input members excluded :=
  ⟨tables, enabled, extra⟩

/-- A change of runtime preserving each external contract leaves both
table variants available. In particular the added closure rules at each
application depth do not change the program's table declarations. -/
theorem StoreTables.lift {stores : Bool} {gives : Source.Model.ForeignAnswers}
    {need : RouteConfig} {base extended : MpzGhost → Runtime.Interface}
    {input : Closing.Input} {members : List Closing.Input} {excluded : List Name}
    (tables : StoreTables stores gives need base input members excluded)
    (preserves : ∀ entries : List Contract.Entry,
      (∀ ghost, ContractLayer.IncludesOf entries (base ghost) ghost) →
      ∀ ghost, ContractLayer.IncludesOf entries (extended ghost) ghost) :
    StoreTables stores gives need extended input members excluded := by
  have transfer : ∀ {names}, ExternsUnit gives need base input members names →
      ExternsUnit gives need extended input members names :=
    fun unit => ⟨preserves _ unit.contracts, preserves _ unit.arrays, unit.defined, unit.outside⟩
  cases stores with
  | false => exact transfer tables
  | true =>
    obtain ⟨unit, enabled, extra⟩ := tables
    exact StoreTables.checked (transfer unit) enabled (preserves _ extra)

end CertiLean.EndToEnd
