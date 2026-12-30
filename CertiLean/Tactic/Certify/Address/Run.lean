/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Address.Bindings
public import CertiLean.Tactic.Certify.CheckedTable.Applications
public import CertiLean.Tactic.Certify.CheckedTable.Member
public import CertiLean.Tactic.Certify.CheckedTable.Reached
public import CertiLean.Tactic.Certify.CheckedTable.Runtime
public import CertiLean.Tactic.Certify.CheckedTable.Check

import all Init.Util

/-!
# A counted file with LP64 address reads

The world used for source observations can be the caller's own allocation
or any earlier world. The placement is the same in each recursive call
and at every closure depth.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {p : Placement} {base : BlockAllocation} {value : Name → SourceValue}
  {codes : Name → Value} {ordinary : List Contract.Entry} {gives : Source.Model.ForeignAnswers}
  {rt : MpzGhost → Runtime.Interface}

/-- The only additional runtime entry. -/
def entries (p : Placement) := [entry p]

/-- The file, checked independently of the caller's placement, heap,
foreign answers and closure implementation. A bounds-checked store
uses its own runtime contract while the placement stays arbitrary. -/
structure Verified (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (stores : Bool := false) : Prop where
  inline : input.inlineClosure = true
  layout : ∀ p base value, file.TypedCells value → file.Layout (table p base) value
  bodies : ∀ p base value apply {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
    file.Bodies (table p base) bindings value apply inline layers
  linked : functionAt input.program.input.definitions
    (LP64ClightContext.sourceIdentifier "lean_ptr_addr") = some prototype
  maps : ∀ gives p (rt : MpzGhost → Runtime.Interface),
    RouteRuntime input.program rt (.tables gives) (ordinary ++ entries p) →
    StoreTables stores gives file.need rt input file.members file.excluded ∧
      RouteFunctions file.need true input.program rt
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions
  found : member ∈ file.members
  lookup : file.functions member.declaration.name = some member.function

/-- The ordinary primitives and the warm cells leave the operation free. -/
private theorem separate {apply : CheckedTable.Application}
    (layout : file.Layout (table p base) value) (args s t v) :
    ¬ ((file.base value apply).withPartialApply file.globals).call ``ptrAddrUnsafe args s t v := by
  intro called
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    ((table p base).name ()) args s t v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.fresh ())] at called
  exact Source.Model.Prim.not_of_not_mem outside.1 called

/-- The same checked body applies to reached memories and constructed
graphs. All the ordinary lookup checks and application premises remain. -/
theorem Verified.warm {stores : Bool} (v : Verified file member ordinary stores) {apply : CheckedTable.Application}
    (runtime : RouteRuntime input.program rt (.tables gives) (ordinary ++ entries p))
    (typed : file.TypedCells value)
    (safe : (((Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells
      (file.stored value)).withApplyClosure apply).KeepsInPlace)
    (apps : ∀ a heap, file.Applications value (rt (MpzGhost.withMalloc a heap).headed)
      apply codes a heap) :
    ∀ initial, base.Extends initial → ∀ heap args s bound result final,
      RouteWarmCallRefines codes file.globals file.need rt
        (file.source (table p base) value apply gives) (file.warm value)
        input.program Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
        member.function member.declaration member.code (RouteStrings input.program)
        initial heap args s bound result final := by
  intro initial fixed heap
  obtain ⟨tables, map⟩ := v.maps gives p rt runtime
  have checked := v.bodies p base value apply (runtime.layers (MpzGhost.withMalloc initial heap).headed)
  have layout := v.layout p base value typed
  have contracts := runtime.part (List.subset_append_right ordinary (entries p))
  exact CheckedTable.File.runAtStores
    (layers := runtime.layers (MpzGhost.withMalloc initial heap).headed)
    layout layout.extra layout.fresh (keepsInPlace safe) map
    (checked.callees layout
      (fun _ => rules fixed input.contains.nodup v.linked (contracts _) (separate layout)))
    (apps initial heap) (List.mem_map_of_mem (f := Closing.Input.declaration) v.found)
    (checked.code v.found) v.lookup tables

end CertiLean.CompCert.V318.Concrete.Runtime.Address
