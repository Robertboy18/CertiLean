/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.Continuation
public import CertiLean.Tactic.Certify.CheckedTable.Linked

/-!
# Debug continuations in a counted file

The prototype test uses the original declarations and does not add a
synthetic implementation of any runtime symbol to the file.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

/-- The finite list of operations used for checking prototypes. -/
def operations : List Op := [.stack, .sleep]

/-- The prototype and layout checks cover the entire table. -/
theorem all (op : Op) : op ∈ operations := by
  cases op <;> simp [operations]

/-- Only prototypes present in the actual program can be selected. -/
def enabled (program : CheckedProgram) := CheckedTable.enabled program Op.symbol

/-- Every enabled continuation returns an object. -/
def bindings (used : Op → Bool) : CheckedTable.Bindings Op where
  fundef op := if used op then some op.fundef else none
  resultScalar _ := none

/-- All selected prototypes occur with their exact signatures. -/
def Linked (program : CheckedProgram) (used : Op → Bool) : Prop :=
  ∀ op fn, (bindings used).fundef op = some fn →
    (LP64ClightContext.sourceIdentifier op.symbol, .function fn) ∈ program.input.definitions

/-- The file determines the enabled operations by C symbol lookup. -/
def Matches (program : CheckedProgram) : Prop :=
  operations.map (CheckedTable.definition program Op.symbol) =
    operations.map (bindings (enabled program)).fundef

/-- Membership at a selected prototype follows from the equality checked
at that symbol, with no assumptions about unrelated symbols. -/
theorem linked_of_check {program : CheckedProgram} (checked : Matches program) :
    Linked program (enabled program) := by
  intro op fn found
  exact mem_of_functionAt ((List.map_inj_left.mp checked op (all op)).trans found)

/-- Declarations covered by the continuation simulation, independent of which
ones a given file uses. -/
def declarations : List (Clight.Ident × Clight.GlobDef) :=
  operations.map fun op =>
    (LP64ClightContext.sourceIdentifier op.symbol, .function op.fundef)

/-- Each C symbol determines a unique continuation prototype. -/
private theorem defines (op : Op) (identifier : Clight.Ident) (fundef : Clight.Fundef)
    (resolution : LP64ClightContext.context.identifier op.symbol = some identifier)
    (member : (identifier, .function fundef) ∈ declarations) :
    fundef = op.fundef := by
  obtain ⟨other, _, eq⟩ := List.mem_map.mp member
  obtain ⟨same, defn⟩ := Prod.mk.inj eq
  have resolved : LP64ClightContext.sourceIdentifier op.symbol = identifier :=
    Option.some.inj resolution
  have symbols := LP64ClightContext.sourceIdentifier_injective (same.trans resolved.symm)
  have sameOp : other = op := by cases other <;> cases op <;> first | rfl | contradiction
  subst other
  exact (Clight.GlobDef.function.inj defn).symm

variable {program : CheckedProgram} {callbacks target : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {calls : SourceCalls} {P : List (Decl .impure)} {gives : Source.Model.ForeignAnswers}
  {primitives : CertiLean.Runtime.Primitives} {callee : JoinedCallee program target}
  {used : Op → Bool}

/-- A checked prototype runs at every counted caller. All callback results
are furnished by the same checked calls as ordinary closure applications. -/
theorem refines (includes : Includes target callbacks)
    (applications : CountedApplicationsRefineWith callbacks ids codes
      (MatchedApplyClosure calls) 0 [good])
    (closures : ∀ a s m, good a s m → EmbeddedClosureHeapRelation a.embedding codes s.heap m)
    (objects : ∀ {name args s t v}, calls name args s t v → v.IsObject)
    (absent : ∀ (op : Op) args s t v, ¬ primitives.call op.name args s t v)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (linked : Linked program used) :
    CheckedTable.Refines (bindings used) (table (MatchedApplyClosure calls))
      program target ids P primitives gives callee good declarations where
  nodup := nodup
  member := linked _ _
  listed := by
    intro op fn found
    have actual : fn = op.fundef := by
      cases on : used op <;> simp [bindings, on] at found
      exact found.symm
    subst fn
    exact List.mem_map_of_mem (all op)
  typed := by
    rintro op type resultType _ _ _ _ ⟨_, _, _, _, _, applied⟩
    obtain ⟨_, _, _, _, called⟩ := MatchedApplyClosure.called applied
    exact GeneratedValueType.of_isObject (objects called) resultType
  absent := fun op _ _ _ _ call =>
    absent op _ _ _ _
      (CertiLean.Runtime.Primitives.call_of_notMem_tableNames (outside op).2 call)
  calls := by
    intro R closed
    refine TableCallsRefineAt.of_runs (q := primitives.withTables gives)
      Op.fundef Op.parameters (fun _ => ⟨_, _, rfl⟩) ?_ (fun _ _ _ _ _ => id) defines closed ?_
    · rintro _ _ _ _ _ ⟨_, _, _, _, _, applied⟩
      exact (applications _ _ _ _ _ applied).1
    · exact fun _ _ _ _ _ _ _ _ _ _ step type =>
        run includes applications closures step type

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
