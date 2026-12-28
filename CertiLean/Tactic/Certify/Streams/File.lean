/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Run
public import CertiLean.Tactic.Certify.Streams.Linked
public import CertiLean.Tactic.Certify.CheckedTable.Member
public import CertiLean.Tactic.Certify.CheckedTable.Runtime

/-!
# A member using the stream of the current thread

The generated proof checks the file once, including the called helpers,
the ordinary tables and the prototypes of the enabled getters. Their
semantics use the same fixed roots throughout an invocation. For each
entry, the program and heap determine where their pointers must be.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean CertiLean.EndToEnd

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {used : StreamChannel → Bool} {inline : input.inlineClosure = true}

/-- The ordinary warm call at any given placement of the thread's streams.
All callback applications use the actual functions available in the
program at the chosen nesting depth. -/
def Runs (file : CheckedTable.File input) (member : Closing.Input) : Prop :=
  ∀ (roots : StreamChannel → SourceAddress) (slots : StreamChannel → Block)
      (value : Name → SourceValue),
    (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
    ∀ (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) (entries slots) →
    ∀ (codes : Name → Value),
    CodePointers input.program (input.resolved.context input.runtime) codes →
    ∀ (calls : SourceCalls) (depth : Nat),
    file.Callbacks value base codes calls depth →
    ∀ initial, Placed roots slots initial → ∀ heap args s bound result final,
      RouteWarmCallRefines codes file.globals file.need
        (nestedRouteBase input.program base (depth + 1))
        (file.source (StreamChannel.table roots) value (MatchedApplyClosure calls) gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations member.function member.declaration member.code
        (RouteStrings input.program) initial heap args s bound result final

/-- Apply the ordinary table and member checks to the code at the selected
input. The result contains no premise on the program's internal calls. -/
theorem fileRuns
    (layout : ∀ roots value,
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
        file.Layout (StreamChannel.table roots) value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (bodies : ∀ roots slots value apply {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (StreamChannel.table roots) (bindings slots used) value apply inline layers)
    (defined : TablesDefined file.need input.program file.excluded)
    (ordinary : Closing.Input.declaresTable (input :: file.members) = false)
    (linked : ∀ slots, Linked input.program slots used)
    (found : member ∈ file.members) :
    Runs file member := by
  intro roots slots value typed gives base runtime codes pointers calls depth callbacks initial placed heap
  have accepted := layout roots value typed
  have checked := bodies roots slots value (MatchedApplyClosure calls)
    (runtime.layers (MpzGhost.withMalloc initial heap).headed)
  exact runMember (file := file) (inline := inline) (heap := heap) accepted internal
    (fun layers => bodies roots slots value _ layers) runtime (defined.unit _) ordinary
    pointers callbacks placed (linked slots)
    (List.mem_map_of_mem (f := Closing.Input.declaration) found) (checked.code found)
    (accepted.lookup internal found)

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
