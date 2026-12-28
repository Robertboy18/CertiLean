/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.Runtime

/-!
# Header operations in a program with visible host calls

Selected arithmetic and conversion contracts have their ordinary Clight
semantics. Adding them leaves each request event and the identity of the
callback runtime intact. In particular, this runtime is never required
to satisfy a hypothesis that all of its traces are empty.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Header

variable {program : CheckedProgram} {gives : Source.Model.ForeignAnswers}
  {base : MpzGhost → Runtime.Interface} {ghost : MpzGhost}
  {asked : List Contract.Entry}
  {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
  {calls : SourceCalls}

/-- Add precisely the contracts selected for these header functions. -/
noncomputable def model (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (asked : List Contract.Entry)
    (ghost : MpzGhost) : Runtime.Interface :=
  let target := Debug.model program gives base ghost
  externalUnion target (ContractLayer.Call asked ghost target)

/-- The request has the same visible event in the extended runtime. -/
noncomputable def includes (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (asked : List Contract.Entry) (ghost : MpzGhost) :
    Includes (model program gives base asked ghost)
      (ClosureApplicationRuntimeLayer.extend program (base ghost)) where
  emit := some
  visible := fun _ => nofun
  distinct := fun _ _ eq => Option.some.inj eq
  action := fun _ _ _ _ _ _ called => .inl (.inr (.inl called))

/-- Preserve all ordinary data, closure and unboxing operations. -/
theorem layers (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (asked : List Contract.Entry) (ghost : MpzGhost) :
    RouteLayers program (model program gives base asked ghost) ghost true where
  data := (Debug.layers program gives base ghost).data.lift _
  closures := (Debug.layers program gives base ghost).closures.lift _
  unboxes := fun on => ((Debug.layers program gives base ghost).unboxes on).lift _

/-- The selected scalar rows test the same pointer representation. -/
theorem isScalar (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (asked : List Contract.Entry) (ghost : MpzGhost) :
    IsScalarRuntimeLayer.Includes (model program gives base asked ghost) :=
  (layers program gives base asked ghost).data.isScalar

/-- The selected functions may perform ordinary counted releases. -/
theorem refCount (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (asked : List Contract.Entry) (ghost : MpzGhost) :
    RefCountRuntimeLayer.Includes (model program gives base asked ghost) :=
  (layers program gives base asked ghost).data.refCount

/-- The header map supplies a checked subset for each group of functions. -/
theorem part (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (asked : List Contract.Entry)
    {selected : List Contract.Entry} (sub : selected ⊆ asked) (ghost : MpzGhost) :
    ContractLayer.IncludesOf selected (model program gives base asked ghost) ghost :=
  (ContractLayer.includesOf_union asked _ ghost).mono sub

/-- Direct closure application retains its original silent step. -/
theorem applications {extra}
    (run : CountedApplicationsRefineWith
      (ClosureApplicationRuntimeLayer.extend program (base ghost))
      ids codes (MatchedApplyClosure calls) 0 extra) :
    CountedApplicationsRefineWith (model program gives base asked ghost)
      ids codes (MatchedApplyClosure calls) 0 extra := by
  intro closure args s t v applied
  obtain ⟨reads, call⟩ := Debug.applications (gives := gives) run _ _ _ _ _ applied
  refine ⟨reads, ?_⟩
  intro arity size reserved allocation memory fn words relation counts closures held valid related
  obtain ⟨word, final, next, called, post⟩ :=
    call arity size reserved allocation memory fn words relation counts closures held valid related
  exact ⟨word, final, next, .inl called, post⟩

end Header

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
