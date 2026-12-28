/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.Continuation
public import CertiLean.Tactic.Certify.Debug.Host

/-!
# A runtime with visible host requests

The execution of the wrapper has a trace type with a distinct event for
each request. Ordinary data operations and the standard extern tables use
the same concrete layers over this trace type. A closure still has to run
in the program's application layer, which requires the callback's own
execution to be silent.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

/-- No calls before adding data operations and standard extern tables. -/
def empty : Runtime.Interface := Host.empty Event

/-- Ordinary operations over the event trace type. -/
noncomputable def ordinary (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (ghost : MpzGhost) : Runtime.Interface :=
  Host.ordinary Event program gives ghost

/-- Ordinary applications use `lean_apply_n` under their existing rules.
Only the debug operations add a host event. -/
def additional (callbacks : Runtime.Interface) (external : Clight.ExternalFunction)
    (args : List Value) (memory : Memory.State) (trace : Option Event)
    (result : Value) (later : Memory.State) : Prop :=
  Host.additional Action callbacks external args memory trace result later

/-- The concrete wrapper runtime for a given program and callback runtime.
The closure layer uses this same program, including any linked functions. -/
noncomputable def model (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) : Runtime.Interface :=
  Host.model (fun _ => Action) program gives base ghost

variable {program : CheckedProgram} {gives : Source.Model.ForeignAnswers}
  {base : MpzGhost → Runtime.Interface} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
  {calls : SourceCalls}

/-- Every request is a visible, unambiguous event of the model. -/
noncomputable def includes (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    Includes (model program gives base ghost)
      (ClosureApplicationRuntimeLayer.extend program (base ghost)) where
  emit := some
  visible := fun _ => nofun
  distinct := fun _ _ eq => Option.some.inj eq
  action := fun _ _ _ _ _ _ called => .inr (.inl called)

/-- Every ordinary layer required by a checked file remains available. -/
theorem layers (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    RouteLayers program (model program gives base ghost) ghost true :=
  Host.layers (fun _ => Action) program gives base ghost

/-- The original contracts of the standard externs. -/
theorem tables (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf (routeTableEntries gives) (model program gives base ghost) ghost :=
  Host.tables (fun _ => Action) program gives base ghost

/-- The contracts used underneath the ordinary tables. -/
theorem arrays (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf tableRunEntries (model program gives base ghost) ghost :=
  Host.arrays (fun _ => Action) program gives base ghost

/-- Direct applications, including the untraced branch of a conditional,
retain every caller obligation and carry the empty trace. -/
theorem applications {extra}
    (ordinary : CountedApplicationsRefineWith
      (ClosureApplicationRuntimeLayer.extend program (base ghost))
      ids codes (MatchedApplyClosure calls) 0 extra) :
    CountedApplicationsRefineWith (model program gives base ghost)
      ids codes (MatchedApplyClosure calls) 0 extra :=
  Host.applications (fun _ => Action) ordinary

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
