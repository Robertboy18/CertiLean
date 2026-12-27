/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Call

/-!
# One accepted closure application under the closure's ownership contract

The checker accepts `let x := f args` of a closure `f` (`LetValue.fvar`) only at a reference type
or at `tagged`, as a call whose parameters are all owned: it consumes `f` and every argument and
gives `x` the record `freshVar` of its type. The C code is `lean_apply_n`, which takes the reference
of the closure and of each argument. What the application must do for that to be sound is
`OwningApply primitives primitives' closure values`: the contract `OwningCall` of the calls
`Primitives.applyAt primitives closure` (every call is an application of `closure`) at the owned
values `closure :: values` and no borrowed value.

* `Primitives.applyAt` and `OwningApply` (in `Ownership/Final.lean`): the primitives whose calls
  are the applications of one closure, and the ownership contract of the applications of a
  closure to a list of values.
* `callOwnedArgs_replicate_false`: with no borrowed flag every argument is owned.
* `letValue_of_closureApplication`: the checker's rule, inverted.
* `Tracks.check_closureApplication`: from `Tracks` before `let x := f args; next`, accepted by the
  checker, when the applications of the value of `f` to the values of `args` meet `OwningApply`
  and the objects of the variables that the checker considers alive are present (`AlivePresent`),
  at a reference type or with a result that is no heap reference, the counted application has an
  outcome and `Tracks` and `Backed` hold after it for the state
  with which the checker continues. For every program, every closure and every argument list.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- With no borrowed flag every argument is at an owned position. -/
theorem callOwnedArgs_replicate_false :
    ∀ args : List (Arg .impure), callOwnedArgs (List.replicate args.length false) args = args
  | [] => rfl
  | arg :: args => by
      have ih := callOwnedArgs_replicate_false args
      simp only [callOwnedArgs] at ih ⊢
      simp [List.replicate_succ, ih]

/-- The checker accepts `let x := f args` of a closure `f` (`letValue` gives `state'`) only at a
reference type or at `tagged`, and then `state'` is `x`, with `freshVar` of its type, in front of
the state after the checker's call with no borrowed flag on `f` and the arguments. -/
theorem letValue_of_closureApplication {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {f : FVarId} {args : Array (Arg .impure)}
    (hdecl : decl.value = .fvar f args) (h : letValue ctx state decl = .ok state') :
    ((refType decl.type).isSome || isTaggedType decl.type) = true ∧ ∃ middle,
      Ownership.call state (List.replicate (args.size + 1) false) (.fvar f :: args.toList) =
        .ok middle ∧ state' = (decl.fvarId, freshVar decl.type) :: middle := by
  unfold letValue at h
  rw [hdecl] at h
  by_cases htype : ((refType decl.type).isSome || isTaggedType decl.type) = true
  · simp only [htype, ↓reduceIte] at h
    obtain ⟨middle, hcall, hpush⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
    cases hpush
    exact ⟨htype, middle, hcall, rfl⟩
  · simp only [htype, Bool.false_eq_true, ↓reduceIte] at h
    all_goals cases h

/-- `let x := f args; next`, an application of the closure `f`, accepted by
the checker with `fuel + 1` from a state with `Tracks`, where no variable of the state has the
name of `x`: for the value `closure` of `f` and the values `values` of the arguments in `logical`
and a logical application of `closure` to them, when the applications meet `OwningApply` and the
objects of the variables that the checker considers alive are present (`AlivePresent`), and `x`
has a reference type or the result is no heap reference (as at `tagged`), there are
a state `state'` from which the checker accepts `next` with `fuel` and a counted outcome
`counted'` of the application such that `Tracks` and `Backed` hold for `state'` after the logical
outcome `logical'` and `counted'` write the result to `x` (when `Backed` holds before), and the
counted objects keep their children present. -/
theorem Tracks.check_closureApplication {byteOrder : ByteOrder}
    {primitives primitives' : Primitives} {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {logical counted : Runtime.State}
    (h : Tracks byteOrder state frame [] logical counted) {decl : LetDecl .impure}
    {f : FVarId} {args : Array (Arg .impure)} {next : Code .impure} {out : Out}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hdecl : decl.value = .fvar f args)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name)
    {closure : Runtime.Value} {values : List Runtime.Value}
    (hclosure : (Runtime.model primitives).read logical f = some closure)
    (heval : EvalArgs (Runtime.model primitives) logical args.toList values)
    (hcontract : OwningApply primitives primitives' closure values)
    {logical' : Runtime.State} {result : Runtime.Value}
    (happly : primitives.applyClosure closure values logical logical' result)
    (hkind : (refType decl.type).isSome = true ∨ ∀ address, result ≠ .heap address)
    (halive : AlivePresent state counted) (hbacked : Backed state frame logical counted)
    (hchildren : ChildrenPresent counted) :
    ∃ state' counted', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      primitives'.applyClosure closure values counted counted' result ∧
      Tracks byteOrder state' frame [] (logical'.write decl.fvarId result)
        (counted'.write decl.fvarId result) ∧
      Backed state' frame (logical'.write decl.fvarId result) (counted'.write decl.fvarId result) ∧
      ChildrenPresent counted' := by
  obtain ⟨state'', hlet, hnext⟩ := checkCodeWithFuel_let hcheck
  obtain ⟨-, middle, hcallChecked, rfl⟩ := letValue_of_closureApplication hdecl hlet
  have hall : EvalArgs (Runtime.model primitives) logical (.fvar f :: args.toList)
      (closure :: values) := .cons (.fvar hclosure) heval
  have howned : EvalArgs (Runtime.model (primitives.applyAt closure)) logical
      (callOwnedArgs (List.replicate (args.size + 1) false) (.fvar f :: args.toList))
      (closure :: values) := by
    have hargs : callOwnedArgs (List.replicate (args.size + 1) false) (.fvar f :: args.toList) =
        .fvar f :: args.toList := by
      simpa using callOwnedArgs_replicate_false (.fvar f :: args.toList)
    rw [hargs]
    exact hall.ofLocals rfl
  have hconsume := consumeArgs_of_call hcallChecked
  have hpresent := halive.evalArgs_heap (alive_of_call hcallChecked)
    (hall.ofLocals (primitives' := primitives) h.rel.erasure.locals)
  obtain ⟨hlocals, counted', hcallC, htracks, -, hgrows, hchildren'⟩ :=
    h.consumeCall (primitives := primitives.applyAt closure)
      (primitives' := primitives'.applyAt closure) (function := .anonymous) hconsume hfresh
      howned (hcontract logical) happly
      hkind hchildren (fun value hmem => hpresent value (List.mem_cons_of_mem _ hmem))
      (fun _ hmem => by cases hmem)
  exact ⟨_, counted', hnext, hcallC, htracks,
    ((hbacked.call h.nodup hcallChecked).locals hlocals).cons
      (fresh_consumeArgs (consumeArgs_of_call hcallChecked) hfresh)
      ((Keeps.grows h.below hgrows).trans (.of_heap rfl rfl)) KindBacked.fresh, hchildren'⟩

end CertiLean.Source.Ownership.Invariant
