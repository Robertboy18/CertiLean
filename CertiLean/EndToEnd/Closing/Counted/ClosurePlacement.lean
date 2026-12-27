/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Reached
public import CertiLean.EndToEnd.Closing.Counted.Placement

/-!
# Closure calls on a counted heap

Placing a graph in the initial heap preserves the runs of closures reached
from an earlier placement.
-/

@[expose] public section
namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The closure module at counted placements for its own code map. Callee
contracts remain those of the original module. -/
def ClosurePlacedRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (prims : CertiLean.Runtime.Primitives)
    (function : Clight.Function) (decl : Decl .impure) (body : Code .impure)
    (code : Name → Value) : Prop :=
  ∀ arguments state entry result final,
    ParametersTyped decl.params.toList arguments →
    bindParams (CertiLean.Runtime.model prims) decl.params.toList arguments
      (Source.Model.enter state) = some entry →
    Exec (CertiLean.Runtime.model prims) .empty entry body (.returned result final) →
    ∀ w m targets, CountedPlacement program code w state m →
      w.ArgumentsRelation (nonvoidEntries decl.params.toList arguments) targets →
      ArgumentsCasted program runtime m (function.parameters.map Prod.snd) targets →
      ∀ caller locals temps continuation temporary,
        ClightCallReturns program runtime ids (fun _ => False) (fun _ => False)
          function targets caller locals temps continuation temporary m w
          (GeneratedValueType · decl.type) (Source.Model.leave state final) result

/-- Count stores also preserve the closure blocks of every earlier placement. -/
theorem ModuleEntryClosureCountedReachedRefines.placed
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {P : List (Decl .impure)}
    {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure} {code : Name → Value}
    {applyClosure : SourceValue → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    (runs : ModuleEntryClosureCountedReachedRefines program runtime ids globals P
      fn decl body code applyClosure) :
    ClosurePlacedRuns program runtime ids
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P) fn decl body code := by
  intro args state entry result final typed bound exec w m targets placed related casted
    caller locals temps continuation temporary
  obtain ⟨relation, counts, closures⟩ := placed.ready ids
  exact runs.1.2.toWith args state entry result final typed bound exec (fun _ => False) w m targets
    caller locals temps continuation temporary relation counts closures (fun _ => False.elim)
    related casted

end CertiLean.EndToEnd
