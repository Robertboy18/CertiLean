/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.OpenCalls.Rules
public import CertiLean.Tactic.Certify.CheckedTable.Applications
public import CertiLean.Tactic.Certify.CheckedTable.Member
public import CertiLean.Tactic.Certify.CheckedTable.Reached
public import CertiLean.Tactic.Certify.CheckedTable.Runtime
public import CertiLean.Tactic.Certify.CheckedTable.Check

/-!
# Link an optimized function with any matching providers

The kernel checks the file once. The theorem quantifies over the provider
and the runtime, so replacing a provider never requires rechecking the
caller. The interface and its agreement premise stay in the statement.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {i : Imports} {origin : BlockAllocation} {impl : i.Index → Implementation} {value : Name → SourceValue}
  {codes : Name → Value} {ordinary : List Contract.Entry} {gives : Source.Model.ForeignAnswers}
  {rt : MpzGhost → Runtime.Interface}
  {held : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
  {stores : Bool}

/-- A checked file with exact external prototypes and header bodies. Layout and
body proofs cannot rely on any laws of the implementation. The store
variant also checks the ownership family and its separate contract. -/
structure Verified (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (i : Imports) (stores : Bool := false) : Prop where
  inline : input.inlineClosure = true
  layout : ∀ impl value, file.TypedCells value → file.Layout (i.table impl) value
  bodies : ∀ impl value apply {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
    file.Bodies (i.table impl) i.bindings value apply inline layers
  linked : i.Linked input.program
  maps : ∀ gives impl (rt : MpzGhost → Runtime.Interface),
    RouteRuntime input.program rt (.tables gives) (ordinary ++ i.entries impl) →
    StoreTables stores gives file.need rt input file.members file.excluded ∧
      RouteFunctions file.need true input.program rt
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions
  found : member ∈ file.members
  lookup : file.functions member.declaration.name = some member.function

/-- A checked import cannot shadow any built-in operation or stored value. -/
private theorem separate {apply : CheckedTable.Application}
    (layout : file.Layout (i.table impl) value) (op args s t v) :
    ¬ ((file.base value apply).withPartialApply file.globals).call (i.get op).name args s t v := by
  intro called
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    ((i.table impl).name op) args s t v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.fresh op)] at called
  exact Source.Model.Prim.not_of_not_mem (i.outside op).1 called

/-- Install the external rules once. Every call in the mutual group,
including calls beneath joins and case splits, uses the same provider. -/
theorem Verified.warm (v : Verified file member ordinary i stores) (agree : i.Agreement origin impl)
    {apply : CheckedTable.Application}
    (runtime : RouteRuntime input.program rt (.tables gives) (ordinary ++ i.entries impl))
    (typed : file.TypedCells value)
    (safe : (((Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells
      (file.stored value)).withApplyClosure apply).KeepsInPlace)
    (apps : ∀ a heap, file.Applications value (rt (MpzGhost.withMalloc a heap).headed)
      apply codes a heap) :
    ∀ initial, origin.Extends initial → ∀ heap args s bound result final,
      RouteWarmCallRefines codes file.globals file.need rt
        (file.source (i.table impl) value apply gives) (file.warm value)
        input.program Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
        member.function member.declaration member.code (RouteStrings input.program)
        initial heap args s bound result final := by
  intro initial fixed heap
  obtain ⟨tables, map⟩ := v.maps gives impl rt runtime
  have checked := v.bodies impl value apply (runtime.layers (MpzGhost.withMalloc initial heap).headed)
  have layout := v.layout impl value typed
  have contracts := runtime.part (List.subset_append_right ordinary (i.entries impl))
  exact CheckedTable.File.runAtStores
    (layers := runtime.layers (MpzGhost.withMalloc initial heap).headed)
    layout layout.extra layout.fresh (agree.keeps safe) map
    (checked.callees layout
      (fun _ => agree.rules (MpzGhost.withMalloc_framed initial heap).headed fixed
        input.contains.nodup v.linked (contracts _) (separate layout)))
    (apps initial heap) (List.mem_map_of_mem (f := Closing.Input.declaration) v.found)
    (checked.code v.found) v.lookup tables

/-- With no applications there is no premise on callbacks. -/
theorem Verified.reached (v : Verified file member ordinary i stores) (agree : i.Agreement origin impl)
    (runtime : RouteRuntime input.program rt (.tables gives) (ordinary ++ i.entries impl))
    (typed : file.TypedCells value)
    (premise : ReachedPremise file.need (file.warm value) held)
    (closed : file.need.closures = false) :
    CountedStaticReachedRunsAt codes input.program
      (fun a heap => rt (MpzGhost.withMalloc a heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((file.source (i.table impl) value (Source.Model.primsAt file.smallTags).applyClosure
        gives).closeCallsAt file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList)
      (fun s reserved a m => held s reserved a m ∧ origin.Extends a)
      member.function member.declaration member.code := by
  have apps : ∀ a heap, file.Applications value (rt (MpzGhost.withMalloc a heap).headed)
      (Source.Model.primsAt file.smallTags).applyClosure codes a heap := by
    intro _ _ on
    cases Bool.false_ne_true (closed.symm.trans on)
  have run := v.warm (apply := (Source.Model.primsAt file.smallTags).applyClosure) agree runtime typed
    ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _) apps
  exact CheckedTable.File.reached
    (apply := (Source.Model.primsAt file.smallTags).applyClosure) premise origin.Extends run

/-- Calls through closures require the callback theorem for the same
program, runtime and depth as the enclosing execution. -/
theorem Verified.reachedWithCallbacks (v : Verified file member ordinary i stores)
    (agree : i.Agreement origin impl)
    (runtime : RouteRuntime input.program rt (.tables gives) (ordinary ++ i.entries impl))
    (typed : file.TypedCells value)
    (premise : ReachedPremise file.need (file.warm value) held)
    (calls : SourceCalls) (depth : Nat)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (callbacks : file.Callbacks value rt codes calls depth) :
    CountedStaticReachedRunsAt codes input.program
      (fun a heap => nestedRouteBase input.program rt (depth + 1) (MpzGhost.withMalloc a heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((file.source (i.table impl) value (MatchedApplyClosure calls) gives).closeCallsAt
        file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList)
      (fun s reserved a m => held s reserved a m ∧ origin.Extends a)
      member.function member.declaration member.code := by
  have run := v.warm agree (CheckedTable.nested runtime _) typed (CheckedTable.File.inPlace callbacks)
    (CheckedTable.File.Applications.ofCallbacks callbacks pointers)
  exact CheckedTable.File.reached premise origin.Extends run

end CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls
