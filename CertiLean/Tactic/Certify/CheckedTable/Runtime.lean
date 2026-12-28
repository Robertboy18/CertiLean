/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Everywhere

/-!
# A runtime for a checked file

The ordinary runtime extended by the additional contracts is an instance
of the very same runtime premise as on the counted route. Thus the
additional contracts need no change of the existing registry.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

/-- Extend a base runtime by the declared contracts at the same ghost. -/
noncomputable def withEntries (base : MpzGhost → Runtime.Interface)
    (entries : List Contract.Entry) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion (base ghost) (ContractLayer.Call entries ghost (base ghost))

/-- Adding calls preserves every layer of the counted runtime and provides
all the additional contracts. -/
theorem added {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {externs : Source.Model.Externs} {asked : List Contract.Entry}
    (runtime : RouteRuntime program base externs asked) (entries : List Contract.Entry) :
    RouteRuntime program (withEntries base entries) externs entries where
  layers ghost := {
    data := (runtime.layers ghost).data.lift _
    closures := (runtime.layers ghost).closures.lift _
    unboxes := fun on => ((runtime.layers ghost).unboxes on).lift _ }
  tables on ghost := (runtime.tables on ghost).lift _
  arrays on ghost := (runtime.arrays on ghost).lift _
  contracts ghost := ContractLayer.includesOf_union entries (base ghost) ghost
  silent := runtime.silent

/-- Nested applications preserve the complete interface, including each
additional extern and its answers. -/
theorem nested {program : CheckedProgram} {externs : Source.Model.Externs}
    {rt : MpzGhost → Runtime.Interface} {ordinary : List Contract.Entry}
    (runtime : RouteRuntime program rt externs ordinary) (depth : Nat) :
    RouteRuntime program (nestedRouteBase program rt depth) externs ordinary where
  layers := RouteLayers.nested runtime.layers _
  tables on := nestedRouteBase_contracts (runtime.tables on) _
  arrays on := nestedRouteBase_contracts (runtime.arrays on) _
  contracts := nestedRouteBase_contracts runtime.contracts _
  silent := nestedRouteBase_silent runtime.silent _

/-- The canonical runtime with all ordinary operations, arbitrary foreign
answers and the additional entries. -/
noncomputable def canonical (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (entries : List Contract.Entry) :=
  withEntries (headerRouteBase (.tables gives) program) entries

/-- A concrete instance for every checked program and set of contracts. -/
theorem canonical_ready (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (entries : List Contract.Entry) :
    RouteRuntime program (canonical program gives entries) (.tables gives) entries :=
  added (RouteRuntime.base (asked := []) (fun _ => rfl) program (fun _ h => nomatch h)) entries

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
