/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.HeapFields
import CertiLean.Source.Ownership.TypedRun
import CertiLeanTest.Ownership.Call

/-!
# Typed body runs

`OwningCall.closedTyped` at a program of two declarations, one of which applies the other:
`caller p := let s := forward p; return s` and `forward p := let s := g p; return s`
(`forwardDecl`), from the caller states in which every object field of the heap is an object
(`inv := fun _ _ => FieldsObjects`). The body premise comes from `exec_typed`: `checkedCalls`
accepts both bodies (`decide`), so each body run applies `forward` only at a value that fits its
parameter. The checks of `checkedCalls`, `letVars` and `kindFits` are pinned below, accepted and
rejected. At `twice p := let s := forward p; let t := forward s; return t` the kinds of the results
of the functions with borrow flags (`callKinds`) make `s` a typed variable, and at the result
condition that every result fits the kind of its function (`KindResults`) the result premise is
`KindResults.object`. A field read is a typed variable at `tobj` (`fieldBody`). A literal is a
typed variable at the
kind of `litKind` (`literalBody`), a closure application at `tobj` (`closureBody`); the
primitives give their results these kinds (`Primitives.FitsKinds`, `prims_fitsKinds` at the source
model). The check `objectArgs` of the arguments stored as object fields is pinned accepted and
rejected, also as the check of `checkedCalls` at a constructor (`ctorBody`), and the source model
keeps the condition that every object field of the heap is an object (`prims_keepsFields`,
`evalLet_fieldsObjects`, `exec_fieldsObjects`). Every closed call of `[forward, twice]` at values
that fit the parameters keeps that condition and returns a value of its function's kind
(`twice_fieldsObjects`, by `closedCall_typed`), so `OwningCall.closedTyped` holds from the caller
states of that condition with the body premise `bodies_fields` (`twice_fields`). A join point
is checked at a table of join parameters (`joinParamsOf`) and of the variables in scope at join
points (`joinVarsOf`): its body from its parameters and the variables in scope at it, each jump at
the parameters of its target (`jumpBody`, accepted and rejected) from typed variables that cover
the variables in scope at the target (`scopeBody`, accepted and rejected), so `closedCall_typed`
also holds at a program whose bodies return through join points (`jumpDecl`, `scopeDecl`). The
premise `hcases` of `bodies_fields` follows from `CasesFit.ofEveryAlt` at bodies whose `cases` have
only default alternatives (`defaultBody`) or none (`twice_fields`, `jumpBody`).
-/

namespace CertiLeanTest.Ownership.TypedRun

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant CertiLean.Tactic.Ownership
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call

/-- `let s : ty := f p; return s`, binding the variable `s` that `uniqFVarId 2` names to a call of
`f` on `p` (`uniqFVarId 1`) at the type `ty`, and returning it (`forwardBody ty` at `f = g`). -/
def callBody (f : Name) (ty : Expr) : Code .impure :=
  let value : LetValue .impure := .fap f #[.fvar (uniqFVarId 1)]
  .let { fvarId := uniqFVarId 2, binderName := `s, type := ty, value } (.return (uniqFVarId 2))

/-- The declaration `caller p := let s := forward p; return s` (`callBody forward ty`) at the
type `ty`, with the one owned parameter `ownedParam` (`p`). -/
def callerDecl (ty : Expr) : Decl .impure where
  toSignature := { name := `caller, levelParams := [], type := ty, params := #[ownedParam] }
  value := .code (callBody `forward ty)
  recursive := false
  inlineAttr? := none

/-- `checkedCalls` accepts the body of `caller` from its parameter: the call of `forward` passes
`p`, a typed variable of the parameter's kind. -/
example : checkedCalls (fun _ => []) (fun _ => []) [forwardDecl obj, callerDecl obj] (fun _ => none)
    none [(uniqFVarId 1, ownedParam.type)] (callBody `forward obj) = true := by decide

/-- `checkedCalls` rejects a call of `forward` at a variable that is not typed. -/
example : checkedCalls (fun _ => []) (fun _ => []) [forwardDecl obj, callerDecl obj] (fun _ => none)
    none [] (callBody `forward obj) = false := by decide

/-- `let s : tobj := g p; let t : obj := forward s; return t`: a call of `forward` at the result
of `g`. -/
def forwardResult : Code .impure :=
  let first : LetDecl .impure :=
    { fvarId := uniqFVarId 2, binderName := `s, type := ownedParam.type,
      value := .fap `g #[.fvar (uniqFVarId 1)] }
  let second : LetDecl .impure :=
    { fvarId := uniqFVarId 3, binderName := `t, type := obj,
      value := .fap `forward #[.fvar (uniqFVarId 2)] }
  .let first (.let second (.return (uniqFVarId 3)))

/-- `checkedCalls` at `forwardResult`: rejected when `g` has no kind (`letFits`), accepted when
`g` returns a value of the parameter's kind (`letVars`). -/
example : checkedCalls (fun _ => []) (fun _ => [])
      [forwardDecl obj] (fun _ => none) none [] forwardResult = false ∧
    checkedCalls (fun _ => []) (fun _ => [])
      [forwardDecl obj] (fun f => if f == `g then some (some false) else none) none []
      forwardResult = true := by
  decide

/-- `kindFits`: a definite reference fits a type that is not definite, not the converse. -/
example : kindFits (some true) (some false) = true ∧ kindFits (some false) (some true) = false ∧
    kindFits none (some false) = false := by decide

/-- `ValueFits.weaken` at a definite reference read as one that is not definite. -/
example (value : Value) (h : ValueFits (some true) value) : ValueFits (some false) value :=
  h.weaken rfl

/-- The calls of `moveLogical` keep the state, so they keep the locals. -/
theorem moveLogical_keepsLocals (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (ok : Value → Prop) : (moveLogical primitives ok).KeepsLocals :=
  ⟨hkeeps.literal, fun h => congrArg Runtime.State.locals h.1, hkeeps.partialApply,
    hkeeps.applyClosure, hkeeps.reset, hkeeps.reuse, hkeeps.box, hkeeps.unbox⟩

/-- The primitives of `moveLogical` give their results the kinds of `primitives`: they differ only
in their calls. -/
theorem moveLogical_fitsKinds (primitives : Primitives) (hprims : primitives.FitsKinds)
    (ok : Value → Prop) : (moveLogical primitives ok).FitsKinds :=
  ⟨hprims.literal, hprims.partialApply, hprims.applyClosure, hprims.reset, hprims.reuse, hprims.box,
    hprims.unbox⟩

/-- `OwningCall.closedTyped` at the program `[forwardDecl ty, callerDecl ty]`, in which `caller`
applies the declaration `forward`, at the precondition `pre := fun _ _ => True`, over the calls of
`moveLogical` that return the one argument they own, a value that meets `ok`, under primitives
that keep the locals, the kinds and `FieldsObjects`, from the caller states of `FieldsObjects`.
The body premise is `exec_typed`: both bodies pass `checkedCalls` (`decide`), so every body run
applies each declaration only at values that fit its parameters, from states of `FieldsObjects`
(the calls of `moveLogical` keep the state, so the closed calls keep it, `closedCall_typed`), and
the call of `forward` in `caller` meets `OwningStep` and `ok`. -/
theorem caller_typed (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields) {ty : Expr}
    (hty : ty = obj ∨ ty = tobj ∨ ty = .const ``UInt8 []) {ok : Value → Prop}
    (hok : ∀ result, ok result →
      if (refType ty).isSome then
        result.IsObject ∧ ∀ payload, result = .tagged payload → refType ty = some false
      else ∀ address, result ≠ .heap address)
    (function : Name) (values : List Value)
    (htyped : ∀ d ∈ [forwardDecl ty, callerDecl ty], d.name = function →
      ArgsTyped d.params.toList values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => FieldsObjects state ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok)))
            [forwardDecl ty, callerDecl ty] (moveLogical primitives ok).call Model.enter
            Model.leave function values state state' result }
      (closedCounted [forwardDecl ty, callerDecl ty] (moveCounted primitives)) function values
      (values.take 1) [] ∧
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok)))
        [forwardDecl ty, callerDecl ty] (moveLogical primitives ok).call Model.enter Model.leave
        function values state state' result →
      ok result := by
  have hflags : ∀ function flags, signature
      { program := { decls := [forwardDecl ty, callerDecl ty], prims := [] },
        witness := { imports := [(`g, [false])] }, entries := [] } function = some flags →
      flags = [false] := by
    intro function flags hsign
    cases h1 : (forwardDecl ty).name == function <;>
      cases h2 : (callerDecl ty).name == function <;>
      simp only [signature, List.find?, h1, h2] at hsign
    all_goals first
      | exact (Option.some.inj hsign).symm
      | simp only [List.lookup] at hsign
        split at hsign
        · exact (Option.some.inj hsign).symm
        · cases hsign
  have hnames : ∀ d ∈ [forwardDecl ty, callerDecl ty], (d.params.toList.map (·.fvarId.name)).Nodup
      := by
    intro d hd
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [forwardDecl, callerDecl]
  have hchecks : ∀ d ∈ [forwardDecl ty, callerDecl ty], ∀ body, d.value = .code body →
      checkedCalls (fun _ => []) (fun _ => []) [forwardDecl ty, callerDecl ty] (fun _ => none) none
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true := by
    intro d hd body hval
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> injection hval with hval <;> subst hval <;>
      rcases hty with rfl | rfl | rfl <;> decide
  have hkeeps' := moveLogical_keepsLocals primitives hkeeps ok
  have hprims' := moveLogical_fitsKinds primitives hprims ok
  have hfields' : (moveLogical primitives ok).KeepsFields :=
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩
  refine OwningCall.closedTyped (inv := fun _ _ => FieldsObjects) (fits := fun _ => [])
    (checked := []) (P := { decls := [forwardDecl ty, callerDecl ty], prims := [] })
    (W := { imports := [(`g, [false])] }) (primitives := moveLogical primitives ok)
    (primitives' := moveCounted primitives) (owned := fun _ values => values.take 1)
    (borrowed := fun _ _ => []) (scalar := fun _ => !(refType ty).isSome)
    (tagged := fun _ => refType ty == some false)
    (lets := fun _ => false) (calls := fun _ => none) (pending := fun _ => [])
    (Q := fun _ _ _ _ result => ok result) (pre := fun _ _ => True) ?_
    (by simp [Program.names, forwardDecl, callerDecl])
    hnames ?_ (fun _ _ _ h => (nomatch h)) (fun _ h => (nomatch h)) (fun _ _ => rfl)
    (fun _ _ h => nomatch h) ?_ (fun _ _ _ _ _ _ hcall => hcall.2.2)
    ?_ ?_ ?_ ?_ function values trivial htyped
  · rcases hty with rfl | rfl | rfl <;> decide
  · intro d hd body hval
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> injection hval with hval <;> subst hval <;>
      rcases hty with rfl | rfl | rfl <;> decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ _ _ result h
    have hres := hok result h
    cases htype : (refType ty).isSome
    · rw [ite_eq_right (by simp [htype])] at hres
      exact (ite_eq_left (by simp)).mpr hres
    · rw [ite_eq_left htype] at hres
      obtain ⟨hobject, htagged⟩ := hres
      exact (ite_eq_right (by simp)).mpr
        ⟨hobject, fun payload hpayload => by simpa using htagged payload hpayload⟩
  · intro R hsub hR d hd body hval values _ hargs state bound result final hstate hbind hexec
    have hcheck := hchecks d hd body hval
    have hvars := hargs.vars (hnames d hd) hbind
    have hentry : FieldsObjects (Model.enter state) := hstate.ofHeap rfl
    have hheap : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v →
        ArgsFit [forwardDecl ty, callerDecl ty] f vs → FieldsObjects s → FieldsObjects s' :=
      fun _ _ _ _ _ h hf hs => (closedCall_typed (kinds := fun _ => none) hkeeps' hprims' hfields'
        hnames (fun _ _ _ _ _ hcall _ => by
          obtain ⟨rfl, rfl, -⟩ := hcall
          exact ⟨id, fun _ h => by cases h⟩)
          (fun d hd body hval => ⟨_, _, hchecks d hd body hval⟩) (hsub _ _ _ _ _ h) hf hs).1
    obtain ⟨f, rfl⟩ : ∃ f, body = callBody f ty := by
      rw [List.mem_cons, List.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact ⟨`g, by injection hval with h; exact h.symm⟩
      · exact ⟨`forward, by injection hval with h; exact h.symm⟩
    obtain ⟨c, hc, hexec', hfit⟩ := exec_typed (kinds := fun _ => none) (fit := AltValue)
      (jumps := fun _ _ _ => False) hkeeps' hprims' hfields' hsub (fun _ _ h => nomatch h) hheap
      hargs (hnames d hd) hbind hentry hcheck hexec (by simp [callBody, CasesFit])
    obtain ⟨state', value, hvalue, hnext⟩ :=
      (Exec.let_iff (withCall (ghostRC (model (moveLogical primitives ok))) R) _ _ _ _ _).mp
        hexec
    obtain ⟨vs, hev, hcall⟩ :=
      evalLet_fap_inv (rt := withCall (ghostRC (model (moveLogical primitives ok))) R) hvalue
    obtain ⟨value', hread, hresult⟩ :=
      (Exec.return_iff (withCall (ghostRC (model (moveLogical primitives ok))) R) _ _ _ _).mp
        hnext
    have hres : result = value := by
      injection hresult with h
      rw [h]
      exact (Option.some.inj
        (by simpa [Source.withCall, ghostRC, model, State.read, State.write] using hread)).symm
    simp only [callBody, checkedCalls, Bool.and_eq_true] at hcheck
    exact ⟨c, fun _ _ _ => False, fun _ _ _ _ _ h =>
        ⟨(hc _ _ _ _ _ h).1, fun _ _ _ _ => ⟨trivial, (hc _ _ _ _ _ h).2.1, (hc _ _ _ _ _ h).2.2⟩⟩,
      hexec', hfit,
      hres ▸ (hR _ _ _ _ _ hcall trivial (callChecked_args hvars hcheck.1.1 _ _ rfl _ hev)
        (hentry.bindParams hbind)).2⟩

/-- `let s : ty := forward p; let t : ty := forward s; return t`: `forward` applied to `p`, then
to its own result. -/
def twiceBody (ty : Expr) : Code .impure :=
  let first : LetDecl .impure :=
    { fvarId := uniqFVarId 2, binderName := `s, type := ty,
      value := .fap `forward #[.fvar (uniqFVarId 1)] }
  let second : LetDecl .impure :=
    { fvarId := uniqFVarId 3, binderName := `t, type := ty,
      value := .fap `forward #[.fvar (uniqFVarId 2)] }
  .let first (.let second (.return (uniqFVarId 3)))

/-- The declaration `twice p := let s := forward p; let t := forward s; return t` (`twiceBody ty`)
at the type `ty`, with the one owned parameter `ownedParam` (`p`). -/
def twiceDecl (ty : Expr) : Decl .impure where
  toSignature := { name := `twice, levelParams := [], type := ty, params := #[ownedParam] }
  value := .code (twiceBody ty)
  recursive := false
  inlineAttr? := none

/-- The context of the program `[forwardDecl tobj, twiceDecl tobj]` with the import `g`, which
borrows nothing. -/
def twiceCtx : Ctx :=
  { program := { decls := [forwardDecl tobj, twiceDecl tobj], prims := [] },
    witness := { imports := [(`g, [false])] }, entries := [] }

/-- The kinds of the results at the program `[forwardDecl tobj, twiceDecl tobj]` with the import
`g`: a reference that is not definite at each of `g`, `forward` and `twice`. -/
def twiceKinds : Name → Option (Option Bool) :=
  callKinds twiceCtx (fun _ => none) (fun _ => false) (fun _ => true)

/-- `checkedCalls` accepts the bodies of `twice` and `forward` at the kinds `callKinds`, with their
returns at the kind of `tobj`: `s`, the result of `forward` (of `g`), is a typed variable of the
parameter's kind. Rejected: `twice` without the kinds, and `forward` with its returns at the
definite kind of `obj`. -/
example : checkedCalls (fun _ => []) (fun _ => [])
      [forwardDecl tobj, twiceDecl tobj] twiceKinds (some (some false))
      [(uniqFVarId 1, ownedParam.type)] (twiceBody tobj) = true ∧
    checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj, twiceDecl tobj] twiceKinds
      (some (some false)) [(uniqFVarId 1, ownedParam.type)] (forwardBody tobj) = true ∧
    checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj, twiceDecl tobj] (fun _ => none) none
      [(uniqFVarId 1, ownedParam.type)] (twiceBody tobj) = false ∧
    checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj, twiceDecl tobj] twiceKinds
      (some (some true)) [(uniqFVarId 1, ownedParam.type)] (forwardBody tobj) = false := by
  decide

/-- The join parameter `y : ty` (`uniqFVarId 4`). -/
def joinParam (ty : Expr) : Param .impure :=
  { ownedParam with fvarId := uniqFVarId 4, binderName := `y, type := ty }

/-- `jp k (y : ty) := return y; let s : tobj := forward p; jmp k s`: a join point `k`
(`uniqFVarId 5`) that returns its parameter, entered by a jump with the result of `forward`. -/
def jumpBody (ty : Expr) : Code .impure :=
  let first : LetDecl .impure :=
    { fvarId := uniqFVarId 2, binderName := `s, type := tobj,
      value := .fap `forward #[.fvar (uniqFVarId 1)] }
  let join : FunDecl .impure := .mk (uniqFVarId 5) `k #[joinParam ty] ty (.return (uniqFVarId 4))
  .jp join (.let first (.jmp (uniqFVarId 5) #[.fvar (uniqFVarId 2)]))

/-- `checkedCalls` at a join point: `jumpBody tobj` is accepted at its own table `joinParamsOf`,
since the jump passes `s`, a typed variable of the kind of `y`, and the join body returns `y`.
Rejected: the join parameter at `UInt8` (`s` is not of its kind), the table that gives `k` no
parameters, and the table that gives `k` a parameter of another kind than its declaration. -/
example : checkedCalls (joinParamsOf twiceKinds [] (jumpBody tobj)) (fun _ => []) [forwardDecl tobj]
      twiceKinds (some (some false)) [(uniqFVarId 1, ownedParam.type)] (jumpBody tobj) = true ∧
    checkedCalls (joinParamsOf twiceKinds [] (jumpBody (.const ``UInt8 []))) (fun _ => [])
      [forwardDecl tobj] twiceKinds
      (some (some false)) [(uniqFVarId 1, ownedParam.type)] (jumpBody (.const ``UInt8 [])) =
      false ∧
    checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj] twiceKinds (some (some false))
      [(uniqFVarId 1, ownedParam.type)] (jumpBody tobj) = false ∧
    checkedCalls (joinParamsOf twiceKinds [] (jumpBody (.const ``UInt8 []))) (fun _ => [])
      [forwardDecl tobj] twiceKinds
      (some (some false)) [(uniqFVarId 1, ownedParam.type)] (jumpBody tobj) = false := by
  decide

/-- `let n : ty := literal; let s : tobj := forward n; return s`: `forward` applied to a
literal. -/
def literalBody (ty : Expr) (literal : LitValue) : Code .impure :=
  let first : LetDecl .impure :=
    { fvarId := uniqFVarId 2, binderName := `n, type := ty, value := .lit literal }
  let second : LetDecl .impure :=
    { fvarId := uniqFVarId 3, binderName := `s, type := tobj,
      value := .fap `forward #[.fvar (uniqFVarId 2)] }
  .let first (.let second (.return (uniqFVarId 3)))

/-- `checkedCalls` types a literal by `litKind`: a natural number and a string at `tobj` are typed
variables that `forward` accepts. Rejected: a natural number at the definite kind of `obj` (it may
be a tagged scalar), and a fixed-width literal at `UInt8`, which is no reference. -/
example : checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj] twiceKinds (some (some false))
      [] (literalBody tobj (.nat 5)) = true ∧
    checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj] twiceKinds (some (some false)) []
      (literalBody tobj (.str "a")) = true ∧
    checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj] twiceKinds (some (some false)) []
      (literalBody obj (.nat 5)) = false ∧
    checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj] twiceKinds (some (some false)) []
      (literalBody (.const ``UInt8 []) (.uint8 5)) = false := by
  decide

/-- `argsKind` passes a variable of a definite reference type where the parameter's reference is
not definite (`kindFits`): a string at `obj` is an argument of `forward` at `tobj`. Rejected: a
natural number at `tobj` (it may be a tagged scalar) as the argument of `forward` with its
parameter at `obj`. -/
example : checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj] twiceKinds (some (some false))
      [] (literalBody obj (.str "a")) = true ∧
    checkedCalls (fun _ => []) (fun _ => [])
      [{ forwardDecl obj with params := #[{ ownedParam with type := obj }] }]
      twiceKinds (some (some false)) [] (literalBody tobj (.nat 5)) = false := by
  decide

/-- `let s : ty := c n; let t : tobj := forward s; return t`: `forward` applied to the result of
the application of the closure `c` (the parameter) to `n`. -/
def closureBody (ty : Expr) : Code .impure :=
  let first : LetDecl .impure :=
    { fvarId := uniqFVarId 3, binderName := `s, type := ty,
      value := .fvar (uniqFVarId 1) #[.fvar (uniqFVarId 2)] }
  let second : LetDecl .impure :=
    { fvarId := uniqFVarId 4, binderName := `t, type := tobj,
      value := .fap `forward #[.fvar (uniqFVarId 3)] }
  .let first (.let second (.return (uniqFVarId 4)))

/-- `checkedCalls` types a closure application at `tobj` (`Primitives.FitsKinds.applyClosure`), so
`forward` accepts its result. Rejected: the same application at the definite kind of `obj` (it may
be a tagged scalar). -/
example : checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj] twiceKinds (some (some false))
      [] (closureBody tobj) = true ∧
    checkedCalls (fun _ => []) (fun _ => []) [forwardDecl tobj] twiceKinds (some (some false)) []
      (closureBody obj) = false := by
  decide

/-- `objectArgs` accepts the arguments that a constructor or a `reuse` stores as object fields when
each is erased or a typed variable of an object kind. Rejected: a variable at `UInt8`, which is no
reference, and a variable that is not typed. -/
example : objectArgs [(uniqFVarId 1, tobj), (uniqFVarId 2, obj)]
      [.fvar (uniqFVarId 1), .erased, .fvar (uniqFVarId 2)] = true ∧
    objectArgs [(uniqFVarId 1, .const ``UInt8 [])] [.fvar (uniqFVarId 1)] = false ∧
    objectArgs [] [.fvar (uniqFVarId 1)] = false := by
  decide

/-- `let y : obj := C x; return y`, storing the variable `x` (`uniqFVarId 1`) as the one object
field of a constructor `C`. -/
def ctorBody : Code .impure :=
  let info : CtorInfo := { name := `C, cidx := 0, size := 1, usize := 0, ssize := 0 }
  let decl : LetDecl .impure :=
    { fvarId := uniqFVarId 2, binderName := `y, type := obj,
      value := .ctor info #[.fvar (uniqFVarId 1)] }
  .let decl (.return (uniqFVarId 2))

/-- `checkedCalls` asks that a constructor store only objects (`objectArgs`): accepted at a
variable of `tobj`; rejected at a variable of `UInt8`, which is no reference, and at a variable
that is not typed. -/
example : checkedCalls (fun _ => []) (fun _ => [])
      [] (fun _ => none) none [(uniqFVarId 1, tobj)] ctorBody = true ∧
    checkedCalls (fun _ => []) (fun _ => [])
      [] (fun _ => none) none [(uniqFVarId 1, .const ``UInt8 [])] ctorBody = false ∧
    checkedCalls (fun _ => []) (fun _ => []) [] (fun _ => none) none [] ctorBody = false := by
  decide

/-- `let y : ty := oproj[0] x; let s : tobj := forward y; return s`: `forward` applied to a field
of the parameter `x`. -/
def fieldBody (ty : Expr) : Code .impure :=
  let first : LetDecl .impure :=
    { fvarId := uniqFVarId 2, binderName := `y, type := ty, value := .oproj 0 (uniqFVarId 1) }
  let second : LetDecl .impure :=
    { fvarId := uniqFVarId 3, binderName := `s, type := tobj,
      value := .fap `forward #[.fvar (uniqFVarId 2)] }
  .let first (.let second (.return (uniqFVarId 3)))

/-- `checkedCalls` types a field read at `tobj`: in a state of `FieldsObjects` it reads an object
(`FieldsObjects.objectProjection`), so `y` is a typed variable that `forward` accepts. Rejected: a
field read at the definite kind of `obj` (the field may be a tagged scalar), and at `UInt8`, which
is no reference. -/
example : checkedCalls (fun _ => []) (fun _ => [])
      [forwardDecl tobj] twiceKinds (some (some false)) [(uniqFVarId 1, obj)]
      (fieldBody tobj) = true ∧
    checkedCalls (fun _ => []) (fun _ => [])
      [forwardDecl tobj] twiceKinds (some (some false)) [(uniqFVarId 1, obj)]
      (fieldBody obj) = false ∧
    checkedCalls (fun _ => []) (fun _ => [])
      [forwardDecl tobj] twiceKinds (some (some false)) [(uniqFVarId 1, obj)]
      (fieldBody (.const ``UInt8 [])) = false := by
  decide

/-- `prims_keepsFields`: the primitives of the source model keep `FieldsObjects`, so a `let` of the
source model whose stored arguments evaluate to objects keeps it (`evalLet_fieldsObjects`) under
calls that keep it. -/
example (R : Source.CallRel (ghostRC (model Model.prims)))
    (hcalls : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → FieldsObjects s → FieldsObjects s')
    (state state' : Runtime.State) (ty : Expr) (value : LetValue .impure) (result : Value)
    (hargs : ∀ values : List Value, EvalArgs (Source.withCall (ghostRC (model Model.prims)) R)
      state (fieldArgs value) values → allObjectValues values)
    (h : EvalLet (Source.withCall (ghostRC (model Model.prims)) R) state ty value state' result)
    (hf : FieldsObjects state) : FieldsObjects state' :=
  evalLet_fieldsObjects prims_keepsFields (fun f _ _ _ _ _ _ h => hcalls f _ _ _ _ h) hargs h hf

/-- `exec_fieldsObjects` at the primitives of the source model: a run of a body that `checkedCalls`
accepts from typed variables, in a state where every object field of the heap is an object,
returns in such a state under calls that keep the locals and keep it. -/
example (decls : List (Decl .impure)) (R : Source.CallRel (ghostRC (model Model.prims)))
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hheap : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit decls f vs →
      FieldsObjects s → FieldsObjects s')
    (vars : List (FVarId × Expr)) (code : Code .impure) (state final : Runtime.State)
    (value : Value)
    (hexec : Exec (Source.withCall (ghostRC (model Model.prims)) R) .empty state code
      (.returned value final))
    (h : VarsTyped vars state) (hf : FieldsObjects state)
    (hcheck :
      checkedCalls (fun _ => []) (fun _ => []) decls (fun _ => none) none vars code = true) :
    FieldsObjects final :=
  (exec_fieldsObjects prims_keepsLocals prims_fitsKinds prims_keepsFields hlocals
    (fun _ _ hkind => by cases hkind) hheap hexec
    (fun _ _ h => by simp [JoinEnv.empty] at h) h hf hcheck).1

/-- The premises `Primitives.KeepsLocals` and `Primitives.KeepsFields` of `caller_typed` hold at
the primitives of the source model (`prims_keepsLocals`, `prims_keepsFields`). -/
example (ok : Value → Prop)
    (hok : ∀ result, ok result → result.IsObject ∧ ∀ payload, result = .tagged payload →
      refType tobj = some false)
    (function : Name) (values : List Value)
    (htyped : ∀ d ∈ [forwardDecl tobj, callerDecl tobj], d.name = function →
      ArgsTyped d.params.toList values) :
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (moveLogical Model.prims ok)))
        [forwardDecl tobj, callerDecl tobj] (moveLogical Model.prims ok).call Model.enter
        Model.leave function values state state' result →
      ok result :=
  (caller_typed Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    (Or.inr (Or.inl rfl)) (fun result h => by rw [ite_eq_left (by decide)]; exact hok result h)
    function values htyped).2

/-- `closedCall_typed` at the program `[forwardDecl tobj, twiceDecl tobj]` over the calls of
`moveLogical`, which keep the state and return an object that meets `ok`: every closed call at
values that fit the parameters, from a state of `FieldsObjects`, keeps `FieldsObjects` and returns
a value of the kind of its function in `twiceKinds`, from the static check of both bodies
(`decide`). -/
theorem twice_fieldsObjects (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    {ok : Value → Prop} (hok : ∀ result, ok result → result.IsObject)
    {function : Name} {values : List Value} {state state' : Runtime.State} {result : Value}
    (h : closedCall (rt := ghostRC (model (moveLogical primitives ok)))
      [forwardDecl tobj, twiceDecl tobj] (moveLogical primitives ok).call Model.enter Model.leave
      function values state state' result)
    (hfit : ArgsFit [forwardDecl tobj, twiceDecl tobj] function values) :
    FieldsObjects state → FieldsObjects state' ∧
      ∀ kind, twiceKinds function = some kind → ValueFits kind result := by
  refine closedCall_typed (moveLogical_keepsLocals primitives hkeeps ok)
    (moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ ?_ ?_ h hfit
  · intro d hd
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [forwardDecl, twiceDecl]
  · intro _ _ _ _ _ hcall _
    obtain ⟨rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold twiceKinds callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hresult, fun _ _ => rfl⟩
    · cases hkind
  · intro d hd body hval
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> injection hval with hval <;> subst hval <;>
      first | decide | exact ⟨fun _ => [], fun _ => [], by decide⟩

/-- The premises of `twice_fieldsObjects` hold at the primitives of the source model
(`prims_keepsFields`): a closed call of `twice` at values that fit its parameter keeps
`FieldsObjects`. -/
example {values : List Value} {state state' : Runtime.State} {result : Value}
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims Value.IsObject)))
      [forwardDecl tobj, twiceDecl tobj] (moveLogical Model.prims Value.IsObject).call
      Model.enter Model.leave `twice values state state' result)
    (hfit : ArgsFit [forwardDecl tobj, twiceDecl tobj] `twice values)
    (hstate : FieldsObjects state) : FieldsObjects state' :=
  (twice_fieldsObjects Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    (fun _ h => h) h hfit hstate).1

/-- The declaration `twice p := jumpBody tobj`: the signature of `twiceDecl tobj` with a body that
returns through the join point `k`. -/
def jumpDecl : Decl .impure := { twiceDecl tobj with value := .code (jumpBody tobj) }

/-- `let s : tobj := forward p; jp k (y : tobj) := return s; jmp k s`: the code of the join point
`k` returns `s`, a variable in scope at it. -/
def scopeBody : Code .impure :=
  let first : LetDecl .impure :=
    { fvarId := uniqFVarId 2, binderName := `s, type := tobj,
      value := .fap `forward #[.fvar (uniqFVarId 1)] }
  let join : FunDecl .impure :=
    .mk (uniqFVarId 5) `k #[joinParam tobj] tobj (.return (uniqFVarId 2))
  .let first (.jp join (.jmp (uniqFVarId 5) #[.fvar (uniqFVarId 2)]))

/-- The typed variable `p : obj` that `scopeBody` starts from. -/
def scopeVars : List (FVarId × Expr) := [(uniqFVarId 1, ownedParam.type)]

/-- `checkedCalls` checks the code of a join point also from the variables in scope at it:
`scopeBody` is accepted at its own tables `joinParamsOf` and `joinVarsOf`, and rejected without
the variables in scope (the code of `k` returns `s`, which is no parameter of `k`). A jump to `k`
passes only from typed variables that cover those in scope at `k` (`varsCover`): from `s` and `p`,
not from `s` alone. -/
example : checkedCalls (joinParamsOf twiceKinds scopeVars scopeBody)
      (joinVarsOf twiceKinds scopeVars scopeBody) [forwardDecl tobj] twiceKinds
      (some (some false)) scopeVars scopeBody = true ∧
    checkedCalls (joinParamsOf twiceKinds scopeVars scopeBody) (fun _ => []) [forwardDecl tobj]
      twiceKinds (some (some false)) scopeVars scopeBody = false ∧
    checkedCalls (joinParamsOf twiceKinds scopeVars scopeBody)
      (joinVarsOf twiceKinds scopeVars scopeBody) [forwardDecl tobj] twiceKinds
      (some (some false)) ((uniqFVarId 2, tobj) :: scopeVars)
      (.jmp (uniqFVarId 5) #[.fvar (uniqFVarId 2)]) = true ∧
    checkedCalls (joinParamsOf twiceKinds scopeVars scopeBody)
      (joinVarsOf twiceKinds scopeVars scopeBody) [forwardDecl tobj] twiceKinds
      (some (some false)) [(uniqFVarId 2, tobj)]
      (.jmp (uniqFVarId 5) #[.fvar (uniqFVarId 2)]) = false := by
  decide

/-- The declaration `twice p := scopeBody`: the signature of `twiceDecl tobj` with a body whose
join point returns a variable in scope at it. -/
def scopeDecl : Decl .impure := { twiceDecl tobj with value := .code scopeBody }

/-- `closedCall_typed` at a program with join points, `[forwardDecl tobj, jumpDecl, scopeDecl]`,
over the calls of `moveLogical`: every closed call at values that fit the parameters, from a state
of `FieldsObjects`, keeps it, from the static check of each body at its own tables `joinParamsOf`
and `joinVarsOf` (`decide`). -/
example (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    {ok : Value → Prop} (hok : ∀ result, ok result → result.IsObject)
    {function : Name} {values : List Value} {state state' : Runtime.State} {result : Value}
    (h : closedCall (rt := ghostRC (model (moveLogical primitives ok)))
      [forwardDecl tobj, jumpDecl, scopeDecl] (moveLogical primitives ok).call Model.enter
        Model.leave
      function values state state' result)
    (hfit : ArgsFit [forwardDecl tobj, jumpDecl, scopeDecl] function values)
    (hstate : FieldsObjects state) : FieldsObjects state' := by
  refine (closedCall_typed (kinds := twiceKinds) (moveLogical_keepsLocals primitives hkeeps ok)
    (moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ ?_ ?_ h hfit hstate).1
  · intro d hd
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> simp [forwardDecl, jumpDecl, scopeDecl, twiceDecl]
  · intro _ _ _ _ _ hcall _
    obtain ⟨rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold twiceKinds callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hresult, fun _ _ => rfl⟩
    · cases hkind
  · intro d hd body hval
    refine ⟨joinParamsOf twiceKinds [] body,
      joinVarsOf twiceKinds (d.params.toList.map fun param => (param.fvarId, param.type)) body, ?_⟩
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> injection hval with hval <;> subst hval <;> decide

/-- The `cases p` whose one alternative is the default `return p`. -/
def defaultBody : Code .impure :=
  .cases (.mk `T tobj (uniqFVarId 1) #[.default (.return (uniqFVarId 1))])

/-- `everyAlt` asks every alternative of every `cases`, also inside a join point: `jumpBody tobj`
has no `cases` and passes at the condition that is never met, `defaultBody` fails there and
passes at the default alternatives. -/
example : everyAlt (fun _ => false) (jumpBody tobj) = true ∧
    everyAlt (fun _ => false) defaultBody = false ∧
    everyAlt (fun | .default _ => true | _ => false) defaultBody = true := by
  decide

/-- `CasesFit.ofEveryAlt` at `AltValue`, which holds at every default alternative: the body
premise `hcases` of `bodies_fields` at `jumpBody tobj` and at `defaultBody`, from every state. -/
example (primitives : Primitives) (state : Runtime.State) :
    CasesFit (ghostRC (model primitives)) AltValue (fun _ _ _ => True) state (jumpBody tobj) ∧
      CasesFit (ghostRC (model primitives)) AltValue (fun _ _ _ => True) state defaultBody :=
  ⟨CasesFit.ofEveryAlt (p := fun _ => false) (fun _ _ _ h => nomatch h) _
      (fun _ _ _ => trivial) (by decide) _,
    CasesFit.ofEveryAlt (p := fun | .default _ => true | _ => false)
      (fun _ alt _ h => by cases alt <;> simp_all [AltValue]) _ (fun _ _ _ => trivial)
      (by decide) _⟩

/-- `closedCall_typed` over the calls of the source model itself (`Model.prims`, whose calls are
the modeled externs `Model.Prim`): the externs keep `FieldsObjects` (`FieldsObjects.prim`), so
every closed call of the program `[forwardDecl obj, callerDecl obj]` at values that fit the
parameters keeps it. -/
example {function : Name} {values : List Value} {state state' : Runtime.State} {result : Value}
    (h : closedCall (rt := ghostRC (model Model.prims)) [forwardDecl obj, callerDecl obj]
      Model.prims.call Model.enter Model.leave function values state state' result)
    (hfit : ArgsFit [forwardDecl obj, callerDecl obj] function values)
    (hstate : FieldsObjects state) : FieldsObjects state' := by
  refine (closedCall_typed (kinds := fun _ => none) prims_keepsLocals prims_fitsKinds
    prims_keepsFields ?_
    (fun _ _ _ _ _ hcall _ => ⟨fun hf => hf.prim hcall, fun _ h => by cases h⟩) ?_ h hfit
    hstate).1
  · intro d hd
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [forwardDecl, callerDecl]
  · intro d hd body hval
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> injection hval with hval <;> subst hval <;>
      first | decide | exact ⟨fun _ => [], fun _ => [], by decide⟩

/-- `OwningCall.closedTyped` at the program `[forwardDecl tobj, twiceDecl tobj]` from the caller
states in which every object field of the heap is an object (`inv := fun _ _ => FieldsObjects`), at
the precondition `pre := fun _ _ => True` and the result condition `KindResults`, over the calls of
`moveLogical`, under primitives that keep the locals, the kinds and `FieldsObjects`. The body
premise is `bodies_fields`: the calls of `moveLogical` keep the state and return an object, and
both bodies pass `checkedCalls` (`decide`) and have no `cases`. -/
theorem twice_fields (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    {ok : Value → Prop} (hok : ∀ result, ok result → result.IsObject)
    (function : Name) (values : List Value)
    (htyped : ∀ d ∈ [forwardDecl tobj, twiceDecl tobj], d.name = function →
      ArgsTyped d.params.toList values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => FieldsObjects state ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok)))
            [forwardDecl tobj, twiceDecl tobj] (moveLogical primitives ok).call Model.enter
            Model.leave function values state state' result }
      (closedCounted [forwardDecl tobj, twiceDecl tobj] (moveCounted primitives)) function values
      (values.take 1) [] ∧
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok)))
        [forwardDecl tobj, twiceDecl tobj] (moveLogical primitives ok).call Model.enter
        Model.leave function values state state' result →
      KindResults twiceCtx (fun _ => none) (fun _ => false) (fun _ => true) function values state
        state' result := by
  have hflags : ∀ function flags, signature
      { program := { decls := [forwardDecl tobj, twiceDecl tobj], prims := [] },
        witness := { imports := [(`g, [false])] }, entries := [] } function = some flags →
      flags = [false] := by
    intro function flags hsign
    cases h1 : (forwardDecl tobj).name == function <;>
      cases h2 : (twiceDecl tobj).name == function <;>
      simp only [signature, List.find?, h1, h2] at hsign
    all_goals first
      | exact (Option.some.inj hsign).symm
      | simp only [List.lookup] at hsign
        split at hsign
        · exact (Option.some.inj hsign).symm
        · cases hsign
  have hnames : ∀ d ∈ [forwardDecl tobj, twiceDecl tobj],
      (d.params.toList.map (·.fvarId.name)).Nodup := by
    intro d hd
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [forwardDecl, twiceDecl]
  refine OwningCall.closedTyped (inv := fun _ _ => FieldsObjects)
    (P := { decls := [forwardDecl tobj, twiceDecl tobj], prims := [] })
    (W := { imports := [(`g, [false])] }) (primitives := moveLogical primitives ok)
    (primitives' := moveCounted primitives) (owned := fun _ values => values.take 1)
    (borrowed := fun _ _ => []) (scalar := fun _ => false) (tagged := fun _ => true)
    (lets := fun _ => false) (calls := fun _ => none) (pending := fun _ => [])
    (Q := KindResults twiceCtx (fun _ => none) (fun _ => false) (fun _ => true))
    (pre := fun _ _ => True) (ctors := []) (checked := []) (fits := fun _ => []) (by decide)
    (by simp [Program.names, forwardDecl, twiceDecl])
    hnames ?_ (fun _ _ _ h => (nomatch h)) (fun _ h => (nomatch h)) (fun _ _ => rfl)
    (fun _ _ h => nomatch h) ?_ ?_ ?_ ?_ KindResults.object
    (fun R₀ h₀ _ d₀ e₀ b₀ v₀ x₀ p₀ a₀ s₀ n₀ r₀ f₀ i₀ m₀ c₀ =>
      (bodies_fields (jumps := fun _ _ _ => True) (moveLogical_keepsLocals primitives hkeeps ok)
        (moveLogical_fitsKinds primitives hprims ok)
        ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
          hfields.box, hfields.unbox⟩ hnames ?_ (fun _ _ _ _ _ _ => trivial) ?_ ?_
        R₀ h₀ d₀ e₀ b₀ v₀ x₀ p₀ a₀ s₀ n₀ r₀ f₀ i₀ m₀ c₀).imp
        fun _ ⟨jumps, hR', hrest⟩ => ⟨jumps, fun _ _ _ _ _ h => ⟨(hR' _ _ _ _ _ h).1,
          fun flags hsign hnone _ => (hR' _ _ _ _ _ h).2 flags hsign hnone⟩, hrest⟩)
    function values trivial htyped
  · intro d hd body hval
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> injection hval with hval <;> subst hval <;>
      first | decide | exact ⟨fun _ => [], fun _ => [], by decide⟩
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function _ _ _ result _ hcall kind hkind
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hcall.2.2, fun _ _ => rfl⟩
    · cases hkind
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ hcall _
    obtain ⟨rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hresult, fun _ _ => rfl⟩
    · cases hkind
  · intro d hd body hval
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> injection hval with hval <;> subst hval <;>
      first | decide | exact ⟨fun _ => [], fun _ => [], by decide⟩
  · intro R _ d hd body hval _ _ _ _ _
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> injection hval with hval <;> subst hval <;>
      exact CasesFit.ofEveryAlt (p := fun _ => false) (fun _ _ _ h => nomatch h) _
        (fun _ _ _ => trivial) (by decide) _

/-- The premises of `twice_fields` hold at the primitives of the source model
(`prims_keepsFields`): a closed call of `twice` from a state of `FieldsObjects` returns an
object. -/
example (values : List Value)
    (htyped : ∀ d ∈ [forwardDecl tobj, twiceDecl tobj], d.name = `twice →
      ArgsTyped d.params.toList values) :
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (moveLogical Model.prims Value.IsObject)))
        [forwardDecl tobj, twiceDecl tobj] (moveLogical Model.prims Value.IsObject).call
        Model.enter Model.leave `twice values state state' result →
      result.IsObject := fun state state' result hstate h =>
  And.left ((twice_fields Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    (fun _ h => h) `twice values htyped).2 state state' result hstate h (some false) (by decide))

end CertiLeanTest.Ownership.TypedRun
