/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Array.SetBang
public import CertiLean.Tactic.Certify.Route.Claim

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

namespace Closing.Input

/-- The members of a counted module using an ownership-sensitive store.
The ordinary function map and all body checks still apply. The only extra
runtime obligation is the checked store, used by `ownedTables`. -/
theorem checkedArrayModuleCallRefinesOver
    {input : Closing.Input}
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {gives : Source.Model.ForeignAnswers} {smallTags fieldReads : Bool}
    {excluded : List Name}
    (tables : ExternsUnit gives need base input members (ownedNames ++ excluded))
    (enabled : need.hasArrayCall .set = true)
    (extra : ∀ ghost, ContractLayer.IncludesOf OwnedCall.entries (base ghost) ghost)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlaceWith fieldReads (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map :
      RouteFunctions need true input.program base projectionIds (members.map Input.declaration)
        functions)
    {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            RouteBodyReady input.programCertificate input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              ((Source.Model.primsAt smallTags).withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              functions callee [] [] true (joinsOf d) need.drops need.tags need.scalars false
              excluded checked JoinEnv.empty callee.code)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteModuleCallRefinesOver need base input.program projectionIds
      (members.map Input.declaration) function declaration code (.tables gives) smallTags := by
  intro codes entry entryHeap arguments state entryState result bodyState typed bound execution
    reserved allocation memory argumentValues caller callerLocals callerTemps continuation temporary
    relation holds reservedValid related casted
  have framed := MpzGhost.withMalloc_framed entry entryHeap
  have declarationsNotExtern :
      ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := fun _ found => by
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp found
    exact notExtern other otherMem
  have names : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodups
  have prims : ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
      functions name = some function →
        (Source.Model.routePrims (.tables gives) smallTags).call name arguments state finalState
          result → Source.Model.prims.call name arguments state finalState result := by
    intro name _ _ _ _ _ found call
    exact CertiLean.Runtime.Primitives.call_of_notMem_tableNames
      (fun listed => nomatch found.symm.trans (map.outside rfl _ listed)) call
  refine RouteBodyReady.moduleCallRunOnFor (fun n d => directEntry n d = true)
    (@directEntry_wide) (gives := gives)
    (certified := input.programCertificate) (codes := codes)
    (good := RouteTie need codes (RouteStrings input.program)
      (MpzGhost.withMalloc entry entryHeap).headed entry)
    (RouteTie.step (projectionIds := projectionIds) framed.headed)
    (fun on _ _ _ held => held.releasedTie on) (fun _ _ _ _ held => held.mpzHeaders)
    (fun on _ _ _ held => held.others on) (fun on _ _ _ held => held.scalarHeap on) rfl
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (primitives := Source.Model.primsAt smallTags)
    (globals := GlobalInfo.ofDecls (members.map Input.declaration))
    (pointers := []) (cells := []) (fun _ => .tagged 0) (warm := fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) nofun (fun _ _ _ _ => nofun)
    (joins := joinsOf)
    (fun d found =>
      have ⟨callee, same, baseContext_eq, lookup, bodyReady⟩ := callees entry entryHeap d found
      ⟨callee, same, baseContext_eq, lookup, fun _ _ _ _ => nofun, bodyReady⟩)
    (fun on => absurd on Bool.false_ne_true)
    (joinEntries.ready entries recorded)
    inPlace declarationsNotExtern (fun _ _ => ⟨nofun, nofun⟩)
    (calls := (Source.Model.routePrims (.tables gives) smallTags).call)
    (fun _ _ _ _ _ call => call)
    ((Source.Model.routePrims_keepsInPlace (.tables gives) smallTags).withPartialApply _)
    prims prims (map.refines codes entry entryHeap)
    (fun R closedR _ _ sameTable =>
      ownedTables framed enabled (sameTable ▸ tables.defined)
        (isScalar _) (tables.arrays _) (tables.contracts _) (extra _) closedR)
    nofun nofun member value mapped arguments state entryState result bodyState typed bound
    execution reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid trivial related casted

end Closing.Input
end CertiLean.EndToEnd
