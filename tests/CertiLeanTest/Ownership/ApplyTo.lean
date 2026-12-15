/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.Enter
import CertiLean.Source.Ownership.JumpOwned
import CertiLeanTest.Ownership.Apply
import CertiLeanTest.Ownership.Closure

/-!
# The recorded body of `applyTo`

`applyTo f x := f x` (`Ownership/Closure.lean`) is recorded by `certilean_record`; the checker
accepts its declaration (`applyTo_accepted`). This module reads the recorded impure body:
`applyToDecl_body` says it is the one closure application `let _x.1 := f x` followed by
`return _x.1`, with `f` and `x` the free variables `_uniq.1` and `_uniq.2`, and
`applyTo_finalTree` that this body is a `FinalTree` (`FinalTree.closureApplication`, then the
return leaf) under the primitives `guardedApply` of `Ownership/Apply.lean`, and
`applyTo_bodyLiftsOwned` that the body lifts (`BodyLiftsOwned`, through
`FinalTree.bodyLiftsOwned`) from the checker's entry state of its two owned parameters.
`applyTo_owningStep` turns that lift into `OwningStep` for the call of `applyTo` (through
`OwningStep.ofLift`), from its four premises: the parameters bind, the logical body runs, both
parameters hold heap values, and every counted run of the body is a call of `applyTo`.
`applyTo_owningStep_heap` meets the four premises at every state and every two heap values,
under `applyToCalls`: primitives whose call of `applyTo` allocates the closure object that the
body allocates.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Apply (guardedApply guardedApply_owning)

namespace CertiLeanTest.Ownership

/-- The declaration `applyTo` of its recording, found as `ruleOfRecording` finds it. -/
def applyToDecl : Option (Decl .impure) :=
  (programOf applyTo.certified.record).decls.find? (·.name == ``applyTo)

/-- `let _x.1 := f x; return _x.1` at `f = _uniq.1`, `x = _uniq.2` and `_x.1 : tobj`. -/
def applyToBody : Code .impure :=
  .let { fvarId := uniqFVarId 3, binderName := .num `_x 1, type := .const `tobj [],
         value := .fvar (uniqFVarId 1) #[.fvar (uniqFVarId 2)] } (.return (uniqFVarId 3))

/-- The recorded body of `applyTo` is `applyToBody`. -/
theorem applyToDecl_body : applyToDecl.map (·.value) = some (.code applyToBody) := by
  with_unfolding_all rfl

/-- The recorded body of `applyTo` is a `FinalTree` under `guardedApply`, at every borrow flags
that name a function, with the parameters `f` and `x` as its variables: every application of
`f` meets `OwningApply` and returns an object. -/
theorem applyTo_finalTree (primitives : Primitives) {signs : Name → Option (List Bool)}
    (hsigned : ∃ function, (signs function).isSome = true) :
    FinalTree (guardedApply primitives) (guardedApply primitives) signs (fun _ => []) false
      [(uniqFVarId 1).name, (uniqFVarId 2).name] [uniqFVarId 1, uniqFVarId 2] applyToBody :=
  .closureApplication rfl hsigned
    (fun _ closure values _ _ => guardedApply_owning primitives closure values)
    (fun _ _ _ _ _ _ _ happly => by
      obtain ⟨-, -, rfl⟩ := happly
      exact (ite_eq_left (by with_unfolding_all rfl)).mpr ⟨trivial, fun _ h => nomatch h⟩)
    (by simp) (.final (.return [] _) (fun _ h => nomatch h))

/-- `applyTo_finalTree`'s premise holds at the borrow flags `fun _ => some []`. -/
example (primitives : Primitives) :
    FinalTree (guardedApply primitives) (guardedApply primitives) (fun _ => some []) (fun _ => [])
      false [(uniqFVarId 1).name, (uniqFVarId 2).name] [uniqFVarId 1, uniqFVarId 2] applyToBody :=
  applyTo_finalTree primitives ⟨.anonymous, rfl⟩

/-- The parameters of the recorded `applyTo`: `f : obj` and `x : tobj`, both owned. -/
def applyToParams : List (Param .impure) :=
  [{ fvarId := uniqFVarId 1, binderName := `f, type := .const `obj [], borrow := false },
   { fvarId := uniqFVarId 2, binderName := `x, type := .const `tobj [], borrow := false }]

/-- The recorded parameters of `applyTo` are `applyToParams`. -/
theorem applyToDecl_params : applyToDecl.map (·.params.toList) = some applyToParams := by
  with_unfolding_all rfl

/-- A checker context of the recording of `applyTo`, with no join point entries. -/
def applyToCtx : Ctx :=
  { program := programOf applyTo.certified.record, witness := witnessOf applyTo.certified.record,
    entries := [] }

/-- The checker accepts the body of `applyTo` from the entry state of its parameters. -/
theorem applyTo_checked : (checkCodeWithFuel (codeFuel applyToBody + 1) applyToCtx
    (paramState applyToParams) applyToBody matches .ok _) = true := by
  decide +kernel

/-- `applyTo` has borrow flags in `applyToCtx`. -/
theorem applyTo_signed : (signature applyToCtx ``applyTo).isSome = true := by
  decide +kernel

/-- The body of `applyTo` lifts under `guardedApply`: every logical run from a state tracked from
the entry state of its parameters lifts to a counted run with the same outcome and the token of
the returned value; with `grows = true`, the counted run also grows its start state. -/
theorem applyTo_bodyLiftsOwned (primitives : Primitives) (joins : JoinEnv) (grows : Bool) :
    BodyLiftsOwned (guardedApply primitives) (guardedApply primitives) joins
      (paramState applyToParams) [uniqFVarId 1, uniqFVarId 2] applyToBody grows := by
  have hchecked := applyTo_checked
  revert hchecked
  generalize hrun : checkCodeWithFuel (codeFuel applyToBody + 1) applyToCtx
    (paramState applyToParams) applyToBody = run
  intro hmatch
  cases run with
  | error => simp at hmatch
  | ok out =>
    exact FinalTree.bodyLiftsOwned (ctx := applyToCtx)
      (applyTo_finalTree primitives ⟨_, applyTo_signed⟩) (fun _ _ h => h)
      (by simp only [applyToBody, LetsHold, LetTyped]; simp)
      hrun (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => .let .return)

/-- The call of `applyTo` under `guardedApply primitives` meets `OwningStep` at the values
`values`, consuming its owned parameters and keeping its borrowed ones, when the parameters bind
to `values` (`hbind`), the logical body returns `result` (`hrun`), both parameters hold heap
values (`hheap`), and every counted run of the body that returns `result` is a call of `applyTo`
under `primitives` (`hcall`). -/
theorem applyTo_owningStep (primitives : Primitives)
    {values : List Runtime.Value} {logical bound final : Runtime.State} {result : Runtime.Value}
    (hbind : CertiLean.bindParams (ghostRC (model (guardedApply primitives))) applyToParams
      values (Source.Model.enter logical) = some bound)
    (hrun : Exec (ghostRC (model (guardedApply primitives))) .empty bound applyToBody
      (.returned result final))
    (hheap : ∀ x ∈ [uniqFVarId 1, uniqFVarId 2], ∃ address, bound.read x = some (.heap address))
    (hcall : ∀ counted countedEntry countedFinal : Runtime.State,
      CertiLean.bindParams (model (guardedApply primitives)) applyToParams values
        (Source.Model.enter counted) = some countedEntry →
      Exec (model (guardedApply primitives).withConcreteReferenceEffects) .empty countedEntry
        applyToBody (.returned result countedFinal) →
      (guardedApply primitives).call ``applyTo values counted
        (Source.Model.leave counted countedFinal) result) :
    OwningStep (guardedApply primitives) ``applyTo values
      (((applyToParams.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
      ((applyToParams.zip values).filterMap fun entry =>
        if entry.1.borrow then some entry.2 else none)
      logical (Source.Model.leave logical final) result :=
  OwningStep.ofLift (byteOrder := (guardedApply primitives).byteOrder) (by decide) hbind
    (fun param _ hmem hnone _ => by
      have hp := (List.of_mem_zip hmem).1
      simp only [applyToParams, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [refType] at hnone)
    (fun kept countedEntry htracks hbacked hchildren => by
      obtain ⟨resultC, hexec, hlifted, hgrows⟩ :=
        applyTo_bodyLiftsOwned primitives .empty true bound countedEntry kept _
          (fun _ _ _ => True) htracks hbacked hheap (fun _ _ _ => trivial) hchildren hrun
      exact ⟨resultC, hexec, hlifted, fun countedFinal h => hgrows rfl _ _ h⟩)
    hcall

/-- `primitives` whose call of `applyTo` on values allocates the closure object of `g` at the
arity one holding the values and returns it, as the body of `applyTo` does under
`guardedApply`; no other function has a call. -/
def applyToCalls (primitives : Primitives) : Primitives :=
  { primitives with call := fun function values state state' result =>
      function = ``applyTo ∧ state' = (state.allocate (.initialClosure `g 1 values)).1 ∧
        result = .heap state.next }

/-- For every state and every two heap values of `f` and `x`: the call of `applyTo` under
`guardedApply (applyToCalls primitives)` meets `OwningStep`, consuming both values. -/
theorem applyTo_owningStep_heap (primitives : Primitives) (logical : Runtime.State)
    (f x : Nat) :
    OwningStep (guardedApply (applyToCalls primitives)) ``applyTo [.heap f, .heap x]
      [.heap f, .heap x] [] logical
      (logical.allocate (.initialClosure `g 1 [.heap f, .heap x])).1 (.heap logical.next) := by
  have hread : ∀ state : Runtime.State,
      ((state.write (uniqFVarId 1) (.heap f)).write (uniqFVarId 2) (.heap x)).read
          (uniqFVarId 1) = some (.heap f) ∧
        ((state.write (uniqFVarId 1) (.heap f)).write (uniqFVarId 2) (.heap x)).read
          (uniqFVarId 2) = some (.heap x) := fun state => by
    simp [State.read_write, uniqFVarId]
  have hscalar : ∀ value ∈ [Value.heap f, Value.heap x], ∀ scalar, value ≠ .scalar scalar := by
    intro value hmem scalar heq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl <;> cases heq
  have happlied : ∀ {rt : RuntimeModel} {before after : rt.State} {type : Expr} {f : FVarId}
      {args : Array (Arg .impure)} {value : rt.Value},
      EvalLet rt before type (.fvar f args) after value →
        ∃ closure values, rt.read before f = some closure ∧
          EvalArgs rt before args.toList values ∧
          rt.applyClosure closure values before after value := fun hvalue => by
    cases hvalue with
    | closureApply hfn hargs happly => exact ⟨_, _, hfn, hargs, happly⟩
  have hentry := hread (Source.Model.enter logical)
  have h := applyTo_owningStep (applyToCalls primitives)
    (values := [.heap f, .heap x]) (logical := logical)
    (bound := ((Source.Model.enter logical).write (uniqFVarId 1) (.heap f)).write (uniqFVarId 2)
      (.heap x))
    (final := (((((Source.Model.enter logical).write (uniqFVarId 1) (.heap f)).write
      (uniqFVarId 2) (.heap x)).allocate (.initialClosure `g 1 [.heap f, .heap x])).1.write
        (uniqFVarId 3) (.heap logical.next)))
    (result := .heap logical.next) rfl
    (.letStep (.closureApply hentry.1 (.cons (.fvar hentry.2) .nil) ⟨hscalar, rfl, rfl⟩)
      (.return rfl))
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_, hentry.1⟩
      · exact ⟨_, hentry.2⟩)
    (fun counted countedEntry countedFinal hbind hexec => by
      obtain rfl := Option.some.inj hbind
      obtain ⟨state', value, hvalue, hret⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      obtain ⟨value', hread', hreturned⟩ := (Exec.return_iff _ _ _ _ _).mp hret
      obtain ⟨closure, values, hfn, hargs, happly⟩ := happlied hvalue
      obtain rfl := Option.some.inj (hfn.symm.trans (hread (Source.Model.enter counted)).1)
      obtain rfl := hargs.values_eq (.cons (.fvar (hread (Source.Model.enter counted)).2) .nil)
      obtain ⟨-, rfl, rfl⟩ := happly
      obtain rfl := Option.some.inj hread'.symm
      obtain ⟨hnext, rfl⟩ := ExecResult.returned.inj hreturned
      exact ⟨rfl, rfl, hnext⟩)
  exact h

end CertiLeanTest.Ownership
