/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Closure.CallsWithin
public import CertiLean.Tactic.Certify.PersistentRef.Nested
public import CertiLean.Tactic.Certify.PersistentRef.Endpoint

/-! # Coverage of the original reader's executions

At the same answers, code map and caller relations, a returning execution
of any ordinary reader remains one of the extended reader. This includes
closure calls at every finite depth and the full recursive declaration
list. No hypothesis here requires the caller to have a source run.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef.Scheduled

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Source.Model.PersistentRef
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLean.Runtime (Primitives State model)
open CertiLean.Source.Model (ForeignAnswers)

variable {input : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {gives : ForeignAnswers}
  {built : List Name} {calls : Nat → SourceCalls} {depth : Nat}
  {state final : State} {result : SourceValue} {code : Code .impure}

/-- Using every address and every name adds no heap restriction. -/
private theorem unrestricted (state : State) : state.Within (fun _ => True) (fun _ => True) :=
  ⟨fun _ _ => trivial,
    fun _ _ _ _ => ⟨fun v _ => v.in_all, fun _ _ _ _ => trivial⟩, fun _ v _ => v.in_all⟩

/-- The original counted source before closing the recorded members. -/
noncomputable def ordinary (file : CheckedTable.File input) (gives : ForeignAnswers)
    (value : Name → SourceValue) :=
  (Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells (file.stored value)

/-- Every warm-cell read and every ordinary primitive remains a step.
Both sides carry the same foreign answers and schedules. -/
theorem ordinarySteps :
    (ordinary file gives value).StepsWithin (original file gives value)
      (fun _ => True) (fun _ => True) := by
  have kept := (Source.Model.routePrims_stepsWithin (.tables gives) file.smallTags
    (fun _ => True) (fun _ => True) fun v _ => v.in_all).withWarmCells
    (cells := file.stored value) (fun _ v _ => v.in_all)
  exact { kept with call := fun step _ _ => ⟨.inl step, unrestricted _, CertiLean.Runtime.Value.in_all _⟩ }

/-- A closed body has the same parameters, local state, returned value
and final heap after extending the call relation. -/
theorem returning {p q : Primitives}
    (steps : p.StepsWithin q (fun _ => True) (fun _ => True))
    (run : Exec (model p) .empty state code (.returned result final)) :
    Exec (model q) .empty state code (.returned result final) :=
  (Exec.within steps run (fun _ _ => trivial) (JoinEnv.papsIn_empty _) (unrestricted _)).1

/-- The direct reader covers all ordinary runs over the same declarations. -/
theorem directRuns
    (run : Exec (model ((ordinary file gives value).closeCallsAt file.globals file.declarations))
      .empty state code (.returned result final)) :
    Exec (model (prims file gives value)) .empty state code (.returned result final) :=
  returning (ordinarySteps.closeCallsAt file.globals (fun _ _ => trivial)) run

/-- The caller's closure calls stay fixed. A closure built by this file
can execute the same helper body at the next smaller depth. -/
theorem gradedWithin {p q : Primitives} {globals : GlobalInfo} {P : List (Decl .impure)}
    (steps : p.StepsWithin q (fun _ => True) (fun _ => True)) :
    AgreeWithin (fun _ => True) (fun _ => True)
      (gradedCalls p globals P built calls depth) (gradedCalls q globals P built calls depth) := by
  induction depth with
  | zero => exact fun _ _ _ _ _ _ run _ _ => ⟨run, unrestricted _, CertiLean.Runtime.Value.in_all _⟩
  | succ depth earlier =>
    intro name args state last result _ run _ _
    refine ⟨?_, unrestricted _, CertiLean.Runtime.Value.in_all _⟩
    rcases run with other | ⟨localName, obj, decl, member, same, body, valid,
      typed, bound, final, bind, ran, returned⟩
    · exact .inl other
    have bodySteps := (steps.withApplyClosure earlier).closeCallsAt globals
      (P := P) (fun _ _ => trivial)
    refine .inr ⟨localName, obj, decl, member, same, body, valid,
      typed, bound, final, ?_, returning bodySteps ran, returned⟩
    exact (CertiLean.Runtime.bindParams_within bind (unrestricted _) (fun v _ => v.in_all)).1

/-- Every returning execution at every callback depth survives, with
the original schedules, argument closures and warm storage. -/
theorem nestedRuns
    (run : Exec (model (((ordinary file gives value).withApplyClosure
      (MatchedApplyClosure (gradedCalls (ordinary file gives value) file.globals
        file.declarations built calls depth))).closeCallsAt file.globals file.declarations))
      .empty state code (.returned result final)) :
    Exec (model ((applying file gives built calls depth value).closeCallsAt
      file.globals file.declarations)) .empty state code (.returned result final) :=
  returning ((ordinarySteps.withApplyClosure (gradedWithin ordinarySteps)).closeCallsAt
    file.globals (fun _ _ => trivial)) run

/-- The earlier direct simulation uses no intervening steps at the two
accesses. Its executions are included whenever that schedule is allowed. -/
theorem isolatedRuns
    (alone : ∀ op : Op, ∀ x : Source.Model.Interleaving, x.Alone → gives.others op.base.symbol x)
    (run : Exec (model (PersistentRef.prims file value)) .empty state code (.returned result final)) :
    Exec (model (prims file gives value)) .empty state code (.returned result final) := by
  have kept := (Source.Model.routePrims_stepsWithin .none file.smallTags
    (fun _ => True) (fun _ => True) fun v _ => v.in_all).withWarmCells
    (cells := file.stored value) (fun _ v _ => v.in_all)
  have steps : (PersistentRef.source file value).StepsWithin (original file gives value)
      (fun _ => True) (fun _ => True) := by
    refine { kept with call := ?_ }
    intro f vs s t v step _ _
    refine ⟨?_, unrestricted _, CertiLean.Runtime.Value.in_all _⟩
    rcases step with old | ⟨op, rfl, action⟩
    · left
      change ((Source.Model.primsAt file.smallTags).withWarmCells
        (file.stored value)).call f vs s t v at old
      change (ordinary file gives value).call f vs s t v
      unfold ordinary
      cases found : file.stored value f with
      | some y =>
        rw [Primitives.withWarmCells_call_stored found] at old ⊢
        exact old
      | none =>
        rw [Primitives.withWarmCells_call_other found] at old ⊢
        exact Primitives.withTables_of_call (gives := gives) old
    · exact .inr ⟨op, rfl, scheduled.of_persistent (op := op)
        (Source.Model.Beside.of_own (alone op) action)⟩
  exact returning (steps.closeCallsAt file.globals (fun _ _ => trivial)) run

end CertiLean.Tactic.Certify.PersistentRef.Scheduled
