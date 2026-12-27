/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Concrete.Closure.OwnedPapCases
public import CertiLean.Tactic.Certify.Route.EntrySwitch

import all Lean.Compiler.LCNF.Basic

/-! # Recover tag selectors from the first source step -/

@[expose] public section

namespace CertiLean.EndToEnd
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.Simulation.Concrete.Heap

/-- Check that all tagged parameters are tested at entry by an explicit switch
or by a constructor field read. -/
def usesTag (c : Code .impure) (x : FVarId) : Bool :=
  match c with
  | .cases cs => cs.discr == x && EntrySwitch.ordinary cs.alts.toList
  | .let d _ => match d.value with
    | .oproj _ y => y == x
    | _ => false
  | _ => false

/-- Check all tag selectors, including the runtime type of the parameter. -/
def usedTags (c : Code .impure) (tagged : Param .impure → Bool) (ps : List (Param .impure)) : Bool :=
  ps.all fun p => !tagged p || (Direct.isObjectType p.type && usesTag c p.fvarId)

/-- Recover object tags from successful source steps. -/
theorem usedTags.tags {ps : List (Param .impure)} {args : List CertiLean.Runtime.Value}
    {s b : CertiLean.Runtime.State} {rt : CertiLean.Runtime.Primitives}
    {c : Code .impure} {tagged} {r : ExecResult (CertiLean.Runtime.model rt)}
    (ok : usedTags c tagged ps = true)
    (nd : (ps.map fun p => p.fvarId.name).Nodup)
    (wf : s.WellFormed RuntimeLimits.lean64)
    (typed : ParametersTyped ps args)
    (bind : bindParams (Runtime.model rt) ps args (Source.Model.enter s) = some b)
    (run : Exec (Runtime.model rt) .empty b c r) :
    ∀ v ∈ keptArguments tagged ps args, ObjectTagDiscriminant s v := by
  intro v mem
  obtain ⟨p, sel, z, ty⟩ := mem_keptArguments tagged typed mem
  have check := List.all_eq_true.mp ok p (List.of_mem_zip z).1
  simp only [sel, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
  obtain ⟨obj, test⟩ := check
  have read := bindParams_read_of_mem_zip nd bind z
  have heap : b.heap = s.heap := (Runtime.State.heap_next_of_bindParams
    (state := Source.Model.enter s) bind).1
  cases c <;> try cases test
  case cases cs =>
    rcases cs with ⟨n, resultType, y, ⟨alts⟩⟩
    simp only [usesTag, Bool.and_eq_true, beq_iff_eq] at test
    rw [← test.1] at read
    obtain ⟨t, body, tag, hit⟩ := tagSelected_of_exec run read
    have tag' : v.caseTag? s = some t := by
      cases v <;> simpa only [Runtime.Value.caseTag?, heap] using tag
    exact ObjectTagDiscriminant.of_caseTag wf (ty.isObject_of_isObjectType obj) tag'
      (EntrySwitch.selected test.2 hit)
  case «let» d next =>
    obtain ⟨u, w, ev, _⟩ := (Exec.let_iff _ _ _ _ _ _).mp run
    simp only [usesTag] at test
    split at test <;> try contradiction
    rename_i i y eq
    rw [eq] at ev
    obtain ⟨x, lookup, proj⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp ev
    have step : CertiLean.Runtime.ObjectProjection i x b u w := proj
    have same : b.read y = some x := lookup
    rw [beq_iff_eq.mp test, read] at same
    cases Option.some.inj same
    cases step with
    | constructor found payload _ =>
      exact .heap _ _ (heap ▸ found) _ _ _ payload

end CertiLean.EndToEnd
