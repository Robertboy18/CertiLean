/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Route.Claim

/-! # Counted modules on the data runtime of the inline header -/

namespace CertiLean.EndToEnd
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

namespace Closing.Input

/-- Run a module whose function map is disjoint from all primitive names
on the same header runtime as the original shaped certificate. -/
theorem headerCalls (input : Input) {members : List Input}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {need : RouteConfig} {excluded : List Name}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlace (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (free : Source.primNames.all (fun n => (functions n).isNone) = true)
    {checked : List (Decl .impure)}
    (callees : ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program runtime,
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            RouteBodyReady input.programCertificate input.program runtime
              projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
              functions callee [] [] true (joinsOf d) need.drops need.tags need.scalars false
              excluded checked JoinEnv.empty callee.code)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) (plain : need.scalars = false) :
    CountedReachedRuns input.program (fun _ _ => runtime) projectionIds
      (Source.Model.prims.closeCalls (members.map Input.declaration))
      (nonvoidEntries declaration.params.toList) function declaration code := by
  intro args s b result last typed _ bind run
  have names : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodups
  apply CountedReachedRun.of_routeTie (strings := RouteStrings input.program)
    (fun entry heap => (MpzGhost.withMalloc entry heap).headed) plain
  intro codes entry reserved allocation memory vs caller locals temps cont tmp rel held valid related cast
  have framed := MpzGhost.withMalloc_framed entry s.heap
  refine RouteBodyReady.moduleCallRunOn (certified := input.programCertificate)
    (RouteTie.step (projectionIds := projectionIds) (need := need) (code := codes)
      (strings := RouteStrings input.program) framed.headed)
    (fun on _ _ _ held => held.releasedTie on) (fun _ _ _ _ held => held.mpzHeaders)
    (fun on _ _ _ held => held.others on) (fun on _ _ _ held => held.scalarHeap on) rfl
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (primitives := Source.Model.prims) (globals := GlobalInfo.ofDecls (members.map Input.declaration))
    (pointers := []) (cells := []) (warm := fun _ _ _ => True)
    (fun _ => .tagged 0) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    nofun (fun _ _ _ _ => nofun) (joins := joinsOf) (closures := false)
    (functions := functions) (excluded := excluded) (checked := checked)
    (fun d mem => by
      obtain ⟨callee, same, base, lookup, ready⟩ := callees d mem
      exact ⟨callee, same, base, lookup, fun _ _ _ _ => nofun, ready⟩)
    nofun
    (fun d found on => by
      obtain ⟨other, memberFound, rfl⟩ := List.mem_map.mp found
      have passed := List.all_eq_true.mp entries _ found
      rw [on, Bool.not_true, Bool.false_or, decide_eq_true_eq] at passed
      exact ⟨recorded other memberFound, passed⟩)
    inPlace (fun _ found => by
      obtain ⟨other, mem, rfl⟩ := List.mem_map.mp found
      exact notExtern other mem) (fun _ _ => ⟨nofun, nofun⟩)
    (calls := Source.Model.prims.call)
    (fun _ _ _ _ _ call => CertiLean.Runtime.Primitives.withTables_of_call call)
    (Source.Model.prims_keepsInPlace.withPartialApply _)
    (fun _ _ _ _ _ _ _ call => call) (fun _ _ _ _ _ _ _ call => call)
    (fun name _ _ _ _ call _ found => by
      have absent := List.all_eq_true.mp free name (Source.Model.Prim.mem_primNames call.2)
      simp [found] at absent)
    (fun _ closed _ _ => TablesRefineAt.of_closedCall (fun _ _ _ _ _ call => call) closed)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    member value mapped args s b result last typed bind run reserved allocation memory vs
    caller locals temps cont tmp rel held valid trivial related cast

/-- Recheck the data operations without any contract layer. -/
noncomputable def dataProfile (input : Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (nd : (input.program.input.definitions.map Prod.fst).Nodup) :=
  RouteProfile.headerAt input inline globals
    (DataRuntimeIncludes.dataRuntime dispatcherBase input.program _) nd

/-- Use the checked program and runtime of the original header certificate. -/
theorem onHeader (input : Input) (inline : input.inlineClosure = true)
    {prim entries function declaration code}
    (runs : CountedReachedRuns input.program (fun _ _ => DataRuntime dispatcherBase input.program
        Program.GeneratedMainInlineHeader.identifiers.projection)
      Program.GeneratedMainInlineHeader.identifiers.projection prim entries function declaration code) :
    CountedReachedRuns (input.headerProgram inline) (fun _ _ => input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection prim entries function declaration code := by
  rw [input.program_eq_headerProgram inline] at runs
  exact runs

end Closing.Input
end CertiLean.EndToEnd
