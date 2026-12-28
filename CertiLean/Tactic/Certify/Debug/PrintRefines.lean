/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.PrintAction
public import CertiLean.Tactic.Certify.Debug.Continuation

/-!
# Checking each returning debug trace call

First execute the stderr export in this program. The asserted tag is read
in the returned memory. The continuation pointer remains related through
the write and the drop, so the concrete closure operation can run on that
same pointer after both.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Print

local notation "ids" => Program.GeneratedMainInlineHeader.identifiers.projection

/-- The only eventful operation here is a request to the stderr writer. -/
noncomputable def model (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (base output : MpzGhost → Runtime.Interface) :=
  Host.model (fun ghost => action program (output ghost)) program gives base

variable {program : CheckedProgram} {gives : Source.Model.ForeignAnswers}
  {base output : MpzGhost → Runtime.Interface} {ghost : MpzGhost}
  {writer : Writer} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {calls : SourceCalls} {codes : Name → Value}
  {args : List SourceValue} {state later : CertiLean.Runtime.State} {result : SourceValue}

local notation "target" => model program gives base output ghost
local notation "callbacks" => ClosureApplicationRuntimeLayer.extend program (base ghost)

/-- Execute the external declaration at the exact two arguments of the caller. -/
theorem run (writes : Writes writer program (output ghost) (WithCounts 0 good))
    (releases : ReleasesObjects (WithCounts 0 good))
    (applications : CountedApplicationsRefineWith (callbacks) ids codes
      (MatchedApplyClosure calls) 0 [good])
    (closures : ∀ a s m, good a s m → EmbeddedClosureHeapRelation a.embedding codes s.heap m)
    {typed : SourceValue → Prop}
    (step : Step writer (MatchedApplyClosure calls) args state later result)
    (type : typed result) :
    FundefCallRunAt (WithCounts 0 good) program (target) ids fundef [resultType, resultType] typed
      (presentBy [true, false, false] args) state later result := by
  apply ExternalCallRunAt.fundefCallRunAt
  intro reserved allocation memory words relation held valid related _
  obtain ⟨erased, message, thunk, reply, written, released, rfl, sent, ok, release, applied⟩ := step
  change allocation.ArgumentsRelation [message, thunk] words at related
  cases related with
  | cons text tail =>
    cases tail with
    | cons fn last =>
      cases last
      obtain ⟨raw, mid, first, called, initial, resultWord⟩ :=
        writes sent relation held valid text
      obtain ⟨tag, out, dropped, more⟩ :=
        drop releases initial.relation initial.tied resultWord ok release
      have before := initial.trans more
      obtain ⟨word, final, next, app, after, value⟩ :=
        applyUnit applications closures applied before.relation before.tied
          (fun b used => before.frame.validBlock (valid b used)) (fn.transport before.extension)
      have steps := before.trans after
      exact ⟨some _, word, final, next,
        .inr (.inl ⟨_, _, raw, mid, out, rfl, rfl, rfl, called, tag, dropped, app⟩),
        steps.extension, steps.frame, steps.relation, steps.tied, value, type⟩

/-- The single external prototype of a checked trace site. -/
def bindings : CheckedTable.Bindings Unit where
  fundef _ := some fundef
  resultScalar _ := none

/-- The actual declaration must be retained in containing programs. -/
def declaration : Clight.Ident × Clight.GlobDef :=
  (LP64ClightContext.sourceIdentifier "lean_dbg_trace", .function fundef)

/-- All accepted sites have this exact prototype and the callback's object result. -/
theorem refines {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {callee : JoinedCallee program (target)}
    (keeps : Keeps writer)
    (writes : Writes writer program (output ghost) (WithCounts 0 good))
    (releases : ReleasesObjects (WithCounts 0 good))
    (applications : CountedApplicationsRefineWith (callbacks) ids codes
      (MatchedApplyClosure calls) 0 [good])
    (closures : ∀ a s m, good a s m → EmbeddedClosureHeapRelation a.embedding codes s.heap m)
    (objects : ∀ {name args s t v}, calls name args s t v → v.IsObject)
    (absent : ∀ args s t v, ¬ primitives.call ``dbgTrace args s t v)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (linked : declaration ∈ program.input.definitions) :
    CheckedTable.Refines bindings (table writer (MatchedApplyClosure calls))
      program (target) ids P primitives gives callee good [declaration] where
  nodup := nodup
  member := by
    intro op fn found
    obtain rfl := Option.some.inj found
    exact linked
  listed := by
    intro op fn found
    obtain rfl := Option.some.inj found
    exact List.mem_singleton.mpr rfl
  typed := by
    rintro _ type resultType _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, applied⟩
    obtain ⟨_, _, _, _, called⟩ := MatchedApplyClosure.called applied
    exact GeneratedValueType.of_isObject (objects called) resultType
  absent := fun _ _ _ _ _ call =>
    absent _ _ _ _ (CertiLean.Runtime.Primitives.call_of_notMem_tableNames outside.2 call)
  calls := by
    intro R closed
    refine TableCallsRefineAt.of_runs (q := primitives.withTables gives)
      (fun _ => fundef) (fun _ => [resultType, resultType]) (fun _ => ⟨_, _, rfl⟩) ?_
      (fun _ _ _ _ _ => id) ?_ closed ?_
    · rintro _ _ _ _ _ ⟨_, _, _, _, _, _, _, written, _, release, applied⟩ id
      exact ((applications _ _ _ _ _ applied).1 id).trans
        ((release.preserves_read id).trans (by
          simp only [CertiLean.Runtime.State.read, (keeps written).1.1]))
    · intro _ _ _ _ member
      exact Clight.GlobDef.function.inj (Prod.mk.inj (List.mem_singleton.mp member)).2
    · exact fun _ _ _ _ _ _ _ _ _ _ step type =>
        run writes releases applications closures step type

end Print

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
