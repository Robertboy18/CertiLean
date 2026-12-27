/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Module
public import CertiLean.Simulation.Concrete.Heap.SelectedTag
public import CertiLean.Source.Model

import all Lean.Compiler.LCNF.Basic

/-! # Transfer a local body to the source model with bounded case tags -/

@[expose] public section

namespace CertiLean.EndToEnd.TagSwitch

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Exclude direct calls so their bodies cannot introduce an unchecked switch. -/
def localStep : LetValue .impure → Bool
  | .fap .. => false
  | _ => true

mutual

/-- The first switch may inspect an argument. Every later switch must
determine the tag from its selected arm. Track jump bodies as well. -/
def checked (entry : Bool) : Code .impure → Bool
  | .cases (.mk _ _ _ alts) => (entry || constructorArms alts.toList) && arms alts
  | .let d k => localStep d.value && checked false k
  | .jp (.mk _ _ _ _ body) k => checked false body && checked false k
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k => checked false k
  | _ => true

/-- Check a switch table. -/
def arms : Array (Alt .impure) → Bool
  | ⟨as⟩ => choices as

/-- Check every arm, including the default if there is one. -/
def choices : List (Alt .impure) → Bool
  | [] => true
  | a :: as => arm a && choices as

/-- The first step has already consumed the entry condition. -/
def arm : Alt .impure → Bool
  | .ctorAlt _ code _ | .default code => checked false code
  | .alt _ _ _ h => nomatch h

end

/-- Registering a join checks both its body and its continuation. -/
private theorem join {e j k} (ok : checked e (.jp j k) = true) :
    checked false j.value = true ∧ checked false k = true := by
  cases j
  exact Bool.and_eq_true_iff.mp ok

/-- A switch outside the first node has explicit bounded arms. -/
private theorem switch {e cs} (ok : checked e (.cases cs) = true) :
    (e = true ∨ constructorArms cs.alts.toList = true) ∧ choices cs.alts.toList = true := by
  rcases cs with ⟨_, _, _, ⟨as⟩⟩
  exact ⟨Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1, (Bool.and_eq_true_iff.mp ok).2⟩

/-- The body of the selected arm passed the check. -/
theorem choices.get {as : List (Alt .impure)} (ok : choices as = true)
    {a} (member : a ∈ as) : checked false a.getCode = true := by
  induction as with
  | nil => cases member
  | cons b as ih =>
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp member with rfl | mem
    · cases a with
      | alt _ _ _ h => cases h
      | ctorAlt | default => exact one
    · exact ih rest mem

/-- Closed calls of a fixed module with or without the tag check. -/
abbrev model (P : List (Decl .impure)) (small : Bool) :=
  Runtime.model ((Source.Model.primsAt small).closeCalls P)

variable {P : List (Decl .impure)}

/-- The switch flag is not involved in parameter binding. -/
theorem bind :
    ∀ (ps : List (Param .impure)) (vs : List CertiLean.Runtime.Value) (s : CertiLean.Runtime.State),
      bindParams (model P true) ps vs s = bindParams (model P false) ps vs s
  | [], [], _ => rfl
  | _ :: ps, _ :: vs, _ => bind ps vs _
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

/-- The switch flag is not involved in reading an argument. -/
private theorem arg {s a v} : EvalArg (model P false) s a v → EvalArg (model P true) s a v
  | .erased => .erased
  | .fvar h => .fvar h

/-- Read a list of arguments in the same order. -/
private theorem args {s as vs} :
    EvalArgs (model P false) s as vs → EvalArgs (model P true) s as vs
  | .nil => .nil
  | .cons h t => .cons (arg h) (args t)

/-- Non-call let steps are unchanged. -/
private theorem step {s t ty lv v} (ok : localStep lv = true)
    (run : EvalLet (model P false) s ty lv t v) : EvalLet (model P true) s ty lv t v := by
  cases run with
  | literal h => exact .literal h
  | erased => exact .erased
  | closureApply a b c => exact .closureApply a (args b) c
  | constructor a b => exact .constructor (args a) b
  | objectProjection a b => exact .objectProjection a b
  | usizeProjection a b => exact .usizeProjection a b
  | scalarProjection a b => exact .scalarProjection a b
  | fullApply => cases ok
  | partialApply a b => exact .partialApply (args a) b
  | reset a b => exact .reset a b
  | reuse a b c => exact .reuse a (args b) c
  | box a b => exact .box a b
  | unbox a b => exact .unbox a b
  | isShared a b => exact .isShared a b

/-- The result records the same state and value in both models. -/
def result (P : List (Decl .impure)) : ExecResult (model P false) → ExecResult (model P true)
  | .returned v s => .returned v s
  | .unreachable s => .unreachable s

/-- Tag bounds for the initial locals. -/
def Fits (s : CertiLean.Runtime.State) : Prop :=
  ∀ x v t, s.read x = some v → v.caseTag? s = some t → t < 2 ^ 32

/-- Every switch other than an entry switch selects a bounded explicit arm.
A jump uses the same fact about the body registered at the join point. -/
theorem exec {J s c r} (ran : Exec (model P false) J s c r) {entry : Bool}
    (ok : checked entry c = true)
    (joins : ∀ x j, J x = some j → checked false j.value = true)
    (fits : entry = true → Fits s) : Exec (model P true) J s c (result P r) := by
  induction ran generalizing entry with
  | letStep h _ ih =>
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .letStep (step one h) (ih (entry := false) rest joins (fun h => nomatch h))
  | joinPoint _ ih =>
    obtain ⟨body, rest⟩ := join ok
    refine .joinPoint (ih (entry := false) rest ?_ (fun h => nomatch h))
    intro x j found
    unfold JoinEnv.insert at found
    split at found
    · cases found; exact body
    · exact joins _ _ found
  | jump h a b _ ih =>
    exact .jump h (args a) ((bind _ _ _).trans b) (ih (joins _ _ h) joins (fun h => nomatch h))
  | cases read tag selected _ ih =>
    obtain ⟨top, rest⟩ := switch ok
    refine .cases read (Runtime.Value.readTag?_of_caseTag? (small := true) tag fun _ => ?_) selected
      (ih (entry := false) ?_ joins (fun h => nomatch h))
    · rcases top with yes | arms
      · exact fits yes _ _ _ read tag
      · exact selectAlt?_lt_of_constructorArms arms selected
    · obtain ⟨a, mem, rfl⟩ := selectAlt?_mem selected
      exact choices.get rest mem
  | «return» h => exact .return h
  | unreachable => exact .unreachable
  | objectSet a b c _ ih => exact .objectSet a (arg b) c (ih (entry := false) ok joins (fun h => nomatch h))
  | usizeSet a b c _ ih => exact .usizeSet a b c (ih (entry := false) ok joins (fun h => nomatch h))
  | scalarSet a b c _ ih => exact .scalarSet a b c (ih (entry := false) ok joins (fun h => nomatch h))
  | setTag a b _ ih => exact .setTag a b (ih (entry := false) ok joins (fun h => nomatch h))
  | increment a b _ ih => exact .increment a b (ih (entry := false) ok joins (fun h => nomatch h))
  | decrement a b _ ih => exact .decrement a b (ih (entry := false) ok joins (fun h => nomatch h))
  | delete a b _ ih => exact .delete a b (ih (entry := false) ok joins (fun h => nomatch h))

end CertiLean.EndToEnd.TagSwitch
