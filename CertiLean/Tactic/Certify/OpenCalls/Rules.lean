/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.OpenCalls.Interface

/-!
# Calling a linked external implementation

The same agreement proof serves every use of an import. The body checker
still proves argument setup, erased positions and the result store.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

variable {i : Imports} {impl : i.Index → Implementation}
  {origin initial : BlockAllocation} {need : RouteConfig} {codes : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {rt : Runtime.Interface} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {gives : Source.Model.ForeignAnswers}
  {callee : JoinedCallee program rt}

/-- No operation in the interface overrides a built-in operation. -/
theorem Imports.outside (i : Imports) (op : i.Index) :
    (i.get op).name ∉ Source.primNames ∧
      (i.get op).name ∉ CertiLean.Runtime.Primitives.tableNames :=
  i.fresh _ (List.get_mem _ op)

/-- The ordinary in-place update rules are stable through every imported step. -/
theorem Imports.Agreement.keeps (ok : i.Agreement origin impl) (safe : primitives.KeepsInPlace) :
    (primitives.withTable (i.table impl)).KeepsInPlace := by
  apply CheckedTable.keepsOfEffects safe
  intro op args s t v step
  change (i.get op).Step (impl op) args s t v at step
  unfold Import.Step at step
  cases h : (i.get op).header? with
  | none =>
    rw [h] at step
    exact (ok op h).effect _ _ _ _ step
  | some header =>
    rw [h] at step
    obtain ⟨rfl, _⟩ := step
    exact ⟨.refl _, CertiLean.Runtime.State.keepsConstructors_law.refl _⟩

/-- Internal calls keep the entire state. For an external call this part
of the frame follows from the provider's proof. -/
theorem Imports.Agreement.frame (ok : i.Agreement origin impl) (op : i.Index) :
    ∀ args s t v, (i.table impl).Step op args s t v → ∀ id, t.read id = s.read id := by
  change ∀ args s t v, (i.get op).Step (impl op) args s t v → _
  unfold Import.Step
  cases h : (i.get op).header? with
  | none => exact (ok op h).frame
  | some header =>
    intro _ _ _ _ step _
    obtain ⟨rfl, _⟩ := step
    rfl

/-- A signature checked by the kernel gives the call at the actual
identifier. The protocol about the callee is uniform in the caller. -/
theorem Imports.Agreement.rules (ok : i.Agreement origin impl)
    (framed : ghost.Framed) (fixed : origin.Extends initial)
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (link : i.Linked program)
    (contracts : ContractLayer.IncludesOf (i.entries impl) rt ghost)
    (absent : ∀ op args s t v, ¬ primitives.call (i.get op).name args s t v) :
    CheckedTable.Refines i.bindings (i.table impl) program rt ids P primitives gives callee
      (RouteTie need codes strings ghost initial) program.input.definitions := by
  have member : ∀ {op fn}, i.bindings.fundef op = some fn →
      (LP64ClightContext.sourceIdentifier ((i.table impl).symbol op), .function fn) ∈
        program.input.definitions := by
    intro op fn same
    change some (i.get op).target = some fn at same
    obtain rfl := Option.some.inj same
    exact mem_of_functionAt (link op)
  refine ⟨nodup, member, member, ?_, ?_, ?_⟩
  · intro op ty typed args s t v step
    change ExternResultType (i.get op).resultScalar ty at typed
    change (i.get op).Step (impl op) args s t v at step
    unfold Import.Step at step
    unfold Import.resultScalar at typed
    cases h : (i.get op).header? <;> rw [h] at step typed
    · exact (ok op h).typed typed _ _ _ _ step
    · rename_i header
      obtain ⟨_, x, _, rfl⟩ := step
      change ty = .const header.scalar [] at typed
      rw [typed, ← header.typed x]
      exact .scalar _
  · intro op args s t v called
    exact absent op args s t v
      (CertiLean.Runtime.Primitives.call_of_notMem_tableNames (i.outside op).2 called)
  · intro R closed
    have runs : CheckedTable.ImportRuns i.bindings (i.table impl) program rt ids
        (WithCounts 0 (RouteTie need codes strings ghost initial)) := by
      intro op fn found params ret cc typed _ args s t r step type
      change some (i.get op).target = some fn at found
      obtain rfl := Option.some.inj found
      change (i.get op).Step (impl op) args s t r at step
      refine ⟨ok.frame op _ _ _ _ step, ?_⟩
      unfold Import.Step at step
      unfold Import.target at typed ⊢
      cases h : (i.get op).header? <;> rw [h] at step typed
      · have paramEq : (i.get op).arguments = params := (Clight.CType.function.inj typed).1
        subst params
        have present : (i.get op).entry (impl op) ∈ i.entries impl :=
          List.mem_map_of_mem (f := fun op => (i.get op).entry (impl op))
            (List.mem_filter.mpr ⟨List.mem_finRange op, by simp [h]⟩)
        exact (EntryRefines.externalCallRunAt contracts present
          ((ok op h).refines step fixed) type).fundefCallRunAt _ _
      · rename_i header
        have paramEq : header.function.parameters.map Prod.snd = params :=
          (Clight.CType.function.inj typed).1
        subst params
        exact header.runs framed step type
    refine And.intro ?_ runs
    refine TableCallsRefineAt.of_runs (q := primitives.withTables gives)
      (fun op => (i.get op).target) (fun op => (i.get op).parameters)
      (fun op => (i.get op).callable) ok.frame (fun _ _ _ _ _ => id) ?_ closed ?_
    · intro op identifier fn resolved listed
      obtain rfl := Option.some.inj resolved.symm
      exact Option.some.inj ((functionAt_of_mem nodup listed).symm.trans (link op))
    · intro op _ _ _ _ typed args s t r step type
      obtain ⟨_, _, signature⟩ := (i.get op).callable
      exact (runs op (i.get op).target rfl _ _ _ signature
        (resultTyped := typed) step type).2

end CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls
