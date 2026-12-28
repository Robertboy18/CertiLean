/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Run
public import CertiLean.Tactic.Certify.CheckedTable.Linked

/-!
# Exact linkage of the sharing operation

A matching Lean name alone cannot select the table. The emitted external
declaration must have the matching C symbol and three object parameters.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model (Answer)

open Lean.Compiler.LCNF CertiLean.EmitC.GeneratedMain

/-- The precise external declaration in a module using State.shareCommon. -/
def prototype : Clight.Fundef :=
  .external (ToClight.externalFunction LP64ClightContext.context "lean_state_sharecommon"
    (ToClight.externalSignature [Debug.resultType, Debug.resultType, Debug.resultType]
      Debug.resultType Clight.defaultCallingConvention))
    [Debug.resultType, Debug.resultType, Debug.resultType] Debug.resultType Clight.defaultCallingConvention

/-- Only the object-valued entry has a declaration in this table. -/
def bindings : CheckedTable.Bindings Unit where
  fundef _ := some prototype
  resultScalar _ := none

variable {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {target callbacks : Runtime.Interface} {P : List (Decl .impure)}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ghost : MpzGhost} {apply : CheckedTable.Application}
  {primitives : CertiLean.Runtime.Primitives} {gives : Source.Model.ForeignAnswers}
  {callee : JoinedCallee program target}

/-- Every selected call site runs the intern operation at its own
current memory. The operation preserves the caller's assignment. -/
theorem rulesFor {action : Action SourceValue CertiLean.Runtime.State}
    (returns : ∀ ⦃args s t v⦄, Invoke action args s t v → v.IsObject)
    (includes : Includes ids target callbacks ghost)
    (ops : Simulates ids (WithCounts 0 good) action (TargetOp ids ghost callbacks))
    (locals : ∀ ⦃args s t v⦄, Invoke action args s t v → t.locals = s.locals)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (lookup : functionAt program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_state_sharecommon") = some prototype)
    (absent : ∀ args s t v, ¬ primitives.call ``ShareCommon.State.shareCommon args s t v) :
    CheckedTable.Refines bindings (tableFor action) program target ids P primitives gives callee
      good program.input.definitions := by
  have member : ∀ {op fn}, bindings.fundef op = some fn →
      (LP64ClightContext.sourceIdentifier ((tableFor action).symbol op), .function fn) ∈
        program.input.definitions := by
    intro _ _ same
    obtain rfl := Option.some.inj same
    exact mem_of_functionAt lookup
  refine ⟨nodup, member, member, ?_, ?_, ?_⟩
  · intro op tp typed args s t v step
    exact GeneratedValueType.of_isObject (returns step) typed
  · intro op args s t v called
    exact absent args s t v
      (CertiLean.Runtime.Primitives.call_of_notMem_tableNames outside.2 called)
  · intro R closed
    refine TableCallsRefineAt.of_runs (q := primitives.withTables gives) (fun _ => prototype)
      (fun _ => [Debug.resultType, Debug.resultType, Debug.resultType]) (fun _ => ⟨_, _, rfl⟩) ?_
      (fun _ _ _ _ _ => id) ?_ closed ?_
    · intro op args s t result step i
      simp only [CertiLean.Runtime.State.read, locals step]
    · intro op identifier fn resolved listed
      obtain rfl := Option.some.inj resolved.symm
      exact Option.some.inj ((functionAt_of_mem nodup listed).symm.trans lookup)
    · exact fun _ _ _ _ _ _ _ _ _ _ step type => runFor includes ops step type

/-- Specialize the checked call sites to the ordinary operations. -/
theorem rules (includes : Includes ids target callbacks ghost)
    (ops : Simulates ids (WithCounts 0 good) (SourceOp apply) (TargetOp ids ghost callbacks))
    (locals : ∀ ⦃args s t v⦄, Step apply args s t v → t.locals = s.locals)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (lookup : functionAt program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_state_sharecommon") = some prototype)
    (absent : ∀ args s t v, ¬ primitives.call ``ShareCommon.State.shareCommon args s t v) :
    CheckedTable.Refines bindings (table apply) program target ids P primitives gives callee
      good program.input.definitions :=
  rulesFor (fun _ _ _ _ => Step.object) includes ops locals nodup lookup absent

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
