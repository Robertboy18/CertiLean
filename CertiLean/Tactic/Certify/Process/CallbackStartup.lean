/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.ClosureGraphs
public import CertiLean.Tactic.Certify.Process.Installed

/-! # Process callbacks after the initializer publishes the final task -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

variable {input : Closing.Input} {file : CheckedTable.File input}
  {member : Closing.Input} {ordinary : List Contract.Entry} {built : List Name}

/-- The initializer reader records its ordinary contracts and exactly
which closures use checked bodies at every nesting depth. -/
structure CallbackPlan where
  ordinary : List Contract.Entry
  built : List Name

/-- At the actual memory left by the stores, keep the reader's answers
and external callbacks arbitrary. The initializer and the graph proof
supply the code pointers, registered task blocks, counts and warm cells. -/
def CallbackInstalled (file : CheckedTable.File input) (member : Closing.Input)
    (plan : CallbackPlan) (order : InitializerOrder) : AfterCells :=
  PublishedGraphs file order fun slots value codes reserve later state memory =>
    ∀ cls gives (base : MpzGhost → Runtime.Interface),
      RouteRuntime input.program base (.tables gives) (plan.ordinary ++ entries cls slots gives) →
      ∀ calls depth, (∀ n ≤ depth, Callbacks file slots value base codes plan.built
        (RouteStrings input.program) (calls n) n) →
      CheckedTable.File.AtGraph member input.program
        (nestedRouteBase input.program base (depth + 1) (MpzGhost.withMalloc later state.heap).headed)
        ((applying file cls slots value gives plan.built calls depth).closeCallsAt
          file.globals file.declarations)
        reserve later state memory

/-- Initialization supplies the ordinary string profile. The checked
process file must establish its string reads under this profile as well. -/
theorem WithCallbacks.forStrings (v : WithCallbacks file member ordinary built True)
    (read : RouteStrings input.program) :
    WithCallbacks file member ordinary built (RouteStrings input.program) :=
  { v with toChecked := v.toChecked.forStrings read }

/-- Use every reached heap premise supplied by publication and discharge
the reader's actual code-pointer obligation at the generated map. -/
theorem WithCallbacks.installed
    (v : WithCallbacks file member ordinary built (RouteStrings input.program))
    {more : RouteConfig} {ids : ProjectionHeaderClight.Identifiers}
    (le : more.Extends file.need) (order : InitializerOrder) :
    (CallbackInstalled file member ⟨ordinary, built⟩ order).FromPublication more input.program ids
      file.members file.module.statics file.module.cells order
      FixedTask.inspect (FixedTask.accept file.module.cells order) := by
  apply publishedGraphs v.linked.scheduled le order
  intro value slots codes reserved initial s snapshot typed held bytes warm physical pointers
  exact fun cls gives base runtime =>
    v.callsOn typed held bytes warm physical cls gives base runtime pointers

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
