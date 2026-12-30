/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Claim

import all Init.Meta.Defs
import all Init.Prelude

/-! # Counted modules that use checked stores without static data or closures -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Header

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
