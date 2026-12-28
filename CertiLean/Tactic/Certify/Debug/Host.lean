/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.CheckedTable.Applications

/-!
# Data operations and ordinary callbacks in a runtime with visible requests

A request supplies its own argument and effect relation. The data layers,
standard tables and closure applications are common to all request types.
Ordinary applications keep the silent trace and the original caller frame.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Host

/-- One host operation, with the ordinary closure runtime for its continuation. -/
abbrev Operation (Event : Type) := Runtime.Interface → Clight.ExternalFunction →
  List Value → Memory.State → Option Event → Value → Memory.State → Prop

/-- No calls before adding data operations and standard extern tables. -/
def empty (Event : Type) : Runtime.Interface where
  Trace := Option Event
  emptyTrace := none
  externalCall _ _ _ _ _ _ := False

/-- Ordinary operations over the event trace type. -/
noncomputable def ordinary (Event : Type) (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (ghost : MpzGhost) : Runtime.Interface :=
  let lower := externBase (.tables gives) (fun _ => GeneratedRuntime (empty Event) program
    Program.GeneratedMainInlineHeader.identifiers.projection) ghost
  externalUnion lower (ContractLayer.Call tableRunEntries ghost lower)

/-- Ordinary applications use `lean_apply_n` under their existing rules.
Only the debug operations add a host event. -/
def additional {Event : Type} (action : Operation Event) (callbacks : Runtime.Interface)
    (external : Clight.ExternalFunction) (args : List Value) (memory : Memory.State) (trace : Option Event)
    (result : Value) (later : Memory.State) : Prop :=
  action callbacks external args memory trace result later ∨
  (trace = none ∧ ∃ arity,
    external = ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arity ∧
    callbacks.externalCall external args memory callbacks.emptyTrace result later)

/-- The concrete wrapper runtime for a given program and callback runtime.
The closure layer uses this same program, including any linked functions. -/
noncomputable def model {Event : Type} (act : MpzGhost → Operation Event)
    (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion (ordinary Event program gives ghost)
    (additional (act ghost) (ClosureApplicationRuntimeLayer.extend program (base ghost)))

variable {program : CheckedProgram} {gives : Source.Model.ForeignAnswers}
  {base : MpzGhost → Runtime.Interface} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
  {calls : SourceCalls}

/-- Every ordinary layer required by a checked file remains available. -/
theorem layers {Event : Type} (act : MpzGhost → Operation Event)
    (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    RouteLayers program (model act program gives base ghost) ghost true where
  data := (((DataRuntimeIncludes.dataRuntime (ClosureRuntimeLayer.extend (empty Event)) program
    Program.GeneratedMainInlineHeader.identifiers.projection).lift _).lift _).lift _
  closures := (((ClosureRuntimeLayer.includes_generatedRuntime (empty Event) program
    Program.GeneratedMainInlineHeader.identifiers.projection).lift _).lift _).lift _
  unboxes := fun _ => ((externBase_unboxes (externs := .tables gives) rfl _ ghost).lift _).lift _

/-- The original contracts of the standard externs. -/
theorem tables {Event : Type} (act : MpzGhost → Operation Event)
    (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf (routeTableEntries gives) (model act program gives base ghost) ghost :=
  ((externBase_contracts gives (fun _ => GeneratedRuntime (empty Event) program
    Program.GeneratedMainInlineHeader.identifiers.projection) ghost).lift _).lift _

/-- The contracts used underneath the ordinary tables. -/
theorem arrays {Event : Type} (act : MpzGhost → Operation Event)
    (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf tableRunEntries (model act program gives base ghost) ghost :=
  (ContractLayer.includesOf_union tableRunEntries _ ghost).lift _

/-- Direct applications, including the untraced branch of a conditional,
retain every caller obligation and carry the empty trace. -/
theorem applications {Event : Type} (act : MpzGhost → Operation Event) {extra}
    (ordinary : CountedApplicationsRefineWith
      (ClosureApplicationRuntimeLayer.extend program (base ghost))
      ids codes (MatchedApplyClosure calls) 0 extra) :
    CountedApplicationsRefineWith (model act program gives base ghost)
      ids codes (MatchedApplyClosure calls) 0 extra := by
  intro closure args s t v applied
  obtain ⟨reads, run⟩ := ordinary _ _ _ _ _ applied
  refine ⟨reads, ?_⟩
  intro arity size reserved allocation memory fn words relation counts closures held valid related
  obtain ⟨word, final, next, called, post⟩ :=
    run arity size reserved allocation memory fn words relation counts closures held valid related
  exact ⟨word, final, next, .inr (.inr ⟨rfl, arity, rfl, called⟩), post⟩

end Host

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
