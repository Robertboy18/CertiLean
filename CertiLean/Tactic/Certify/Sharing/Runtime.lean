/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Run
public import CertiLean.Tactic.Certify.CheckedTable.Applications

/-!
# Extending a standard callback runtime by one concrete sharing rule

Both external method calls and direct applications in the wrapper
use the same application layer. No call back into this layer is
assumed by its construction.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model (Answer)

open CertiLean.CompCert.V318.Concrete.Laws
local notation "projection" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {program : CheckedProgram} {base : MpzGhost → Runtime.Interface} {ghost : MpzGhost}
  {codes : Name → Value} {apply : CheckedTable.Application}

/-- The ordinary application runtime plus the independently interpreted
State.shareCommon operation. -/
noncomputable def model (program : CheckedProgram) (base : MpzGhost → Runtime.Interface)
    (ghost : MpzGhost) : Runtime.Interface :=
  let callbacks := ClosureApplicationRuntimeLayer.extend program (base ghost)
  externalUnion callbacks (ContractLayer.Call [entry projection callbacks] ghost callbacks)

/-- Every concrete sharing script gives an actual external call. -/
theorem includes (program : CheckedProgram) (base : MpzGhost → Runtime.Interface)
    (ghost : MpzGhost) :
    Includes projection (model program base ghost)
      (ClosureApplicationRuntimeLayer.extend program (base ghost)) ghost :=
  fun _ _ _ _ action => .inr (.entry (List.mem_singleton_self _) rfl rfl action)

/-- Ordinary runtime requirements survive addition of the sharing external. -/
theorem runtime {externs : Source.Model.Externs} {ordinary : List Contract.Entry}
    (ok : RouteRuntime program base externs ordinary) :
    RouteRuntime program (model program base) externs ordinary where
  layers g :=
    let layers := RouteLayers.nested ok.layers 1 g
    { data := layers.data.lift _
      closures := layers.closures.lift _
      unboxes := fun on => (layers.unboxes on).lift _ }
  tables on g := (nestedRouteBase_contracts (ok.tables on) 1 g).lift _
  arrays on g := (nestedRouteBase_contracts (ok.arrays on) 1 g).lift _
  contracts g := (nestedRouteBase_contracts ok.contracts 1 g).lift _
  silent := nestedRouteBase_silent (program := program) ok.silent 1

/-- The model accepts the same calling convention and callback code
for direct applications in the Lean wrapper. -/
theorem applications {extra}
    (run : CountedApplicationsRefineWith
      (ClosureApplicationRuntimeLayer.extend program (base ghost)) projection codes apply 0 extra) :
    CountedApplicationsRefineWith (model program base ghost) projection codes apply 0 extra := by
  intro closure args s t v applied
  obtain ⟨reads, call⟩ := run _ _ _ _ _ applied
  refine ⟨reads, ?_⟩
  intro arity size reserved allocation memory fn words relation counts closures held valid related
  obtain ⟨word, final, next, called, post⟩ :=
    call arity size reserved allocation memory fn words relation counts closures held valid related
  exact ⟨word, final, next, .inl called, post⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
