/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Ownership.TypedContract
import CertiLeanTest.Ownership.TypedCtors

/-!
# Typed body runs at the annotation with the constructors that the bodies return

`viaWrap p := let c := wrap p; let s := forward c; return s` passes `forward`, whose parameter is
assumed to be a cell of `C`, the value of `wrap p := let c := ctor C[p]; return c`. The checker
knows no constructor of the value of a call, so it rejects the program `[forward, wrap, viaWrap]`
with `Rule.argCtorUnknown` when it checks the assumption at the calls; it accepts the program
annotated with the constructors that `resultCtors` finds (`viaWrap_annotated`), in which
`cases c` of the one alternative `C` follows the call of `wrap`.

`viaWrap_fields` is `OwningCall.closedFields_annotateResultCtors` at `wrapProgram`, as
`ctorCaller_fields` is `OwningCall.closedTyped` at a program without calls of known constructor,
with the primitive calls only of `g`, the function outside the program that `forward` calls
(`outsideMove`): its premises hold at the annotated program, except the one on the `cases` of the
typed body runs, which holds at `wrapProgram`, whose bodies have no `cases`. It gives the ownership
contract and the result kinds of every closed call of `[forward, wrap, viaWrap]`, against the
counted calls closed over the annotated program. The program is one example; the theorem it
instantiates holds for every program with distinct names whose primitive calls are of functions
outside it.

`viaWrap_fieldsLayouts` is `OwningCall.closedFieldsLayouts_annotateResultCtors` at the same
program and premises, under primitives that also keep the layouts, with no typed variable: the
same contract with no premise on the `cases`, the `cases c` that the annotation adds included
(its fit comes from the constructor that `resultCtors` finds, inside the theorem).

`viaKeep_model` is `OwningCall.closedFieldsModelChecked` at `[keep, wrap, viaKeep]`, whose `keep`
assumes `C` of its parameter and calls no function: the typed ownership contract under the
source model itself (`Model.prims` on both sides), with no premise on the primitives and the
per-program premises decided as one `Bool` (`viaKeep_typedModelCheck`). The checker rejects this
program as well and accepts its annotation (`viaKeep_annotated`).
-/

namespace CertiLeanTest.Ownership.ResultCtorsTyped

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant CertiLean.Tactic.Ownership
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call
open CertiLeanTest.Ownership.TypedRun CertiLeanTest.Ownership.TypedCtors

/-- `let c : obj := ctor C[p]; return c`, with `p = _uniq.1` and `c = _uniq.2`. -/
def wrapBody : Code .impure :=
  .let { fvarId := uniqFVarId 2, binderName := `c, type := obj,
         value := .ctor (ctorInfo `C 0 1) #[.fvar (uniqFVarId 1)] }
    (.return (uniqFVarId 2))

/-- The declaration `wrap p := wrapBody` at `obj`, with the one owned parameter `ownedParam`. -/
def wrapDecl : Decl .impure where
  toSignature := { name := `wrap, levelParams := [], type := obj, params := #[ownedParam] }
  value := .code wrapBody
  recursive := false
  inlineAttr? := none

/-- The `let` of `viaWrap` that calls `wrap`: `c : tobj := wrap p`, with `c = _uniq.3`. -/
def wrapCall : LetDecl .impure :=
  { fvarId := uniqFVarId 3, binderName := `c, type := tobj,
    value := .fap `wrap #[.fvar (uniqFVarId 1)] }

/-- `let s : tobj := forward c; return s`, with `s = _uniq.4`. -/
def forwardWrapped : Code .impure :=
  .let { fvarId := uniqFVarId 4, binderName := `s, type := tobj,
         value := .fap `forward #[.fvar (uniqFVarId 3)] }
    (.return (uniqFVarId 4))

/-- The declaration `viaWrap p := let c := wrap p; let s := forward c; return s` at `tobj`, with
the one owned parameter `ownedParam`. -/
def viaWrapDecl : Decl .impure where
  toSignature := { name := `viaWrap, levelParams := [], type := tobj, params := #[ownedParam] }
  value := .code (.let wrapCall forwardWrapped)
  recursive := false
  inlineAttr? := none

/-- `viaWrapDecl` with `cases c` of the one alternative `C` after the call of `wrap`. -/
def viaWrapCasesDecl : Decl .impure :=
  { viaWrapDecl with
    value := .code (.let wrapCall (resultCases (uniqFVarId 3) (ctorInfo `C 0 1) forwardWrapped)) }

/-- The program `[forward, wrap, viaWrap]`. -/
def wrapProgram : Program :=
  { decls := [forwardDecl tobj, wrapDecl, viaWrapDecl], prims := [] }

/-- The program `[forward, wrap, viaWrap]` with `cases c` after the call of `wrap`. -/
def wrapCasesProgram : Program :=
  { decls := [forwardDecl tobj, wrapDecl, viaWrapCasesDecl], prims := [] }

/-- The context of `wrapCasesProgram` with the witness `ctorWitness`. -/
def wrapCasesCtx : Ctx := { program := wrapCasesProgram, witness := ctorWitness, entries := [] }

/-- `resultCtors` finds the constructor `C` of the value of `wrap`, and the annotation with it is
`wrapCasesProgram`. -/
theorem wrap_annotated :
    wrapProgram.annotateResults (resultCtors wrapProgram.decls) = wrapCasesProgram :=
  rfl

/-- With `C` assumed of the parameter of `forward` and checked at the calls, `check` rejects
`wrapProgram`: `viaWrap` passes `forward` the value of `wrap p`, of unknown constructor
(`Rule.argCtorUnknown`). It accepts the annotated program `wrapCasesProgram`. -/
theorem viaWrap_annotated :
    Ownership.check wrapProgram ctorWitness forwardCtors forwardCtors = false ∧
      (checkDecl wrapProgram ctorWitness viaWrapDecl [] forwardCtors
        matches .error .argCtorUnknown) = true ∧
      Ownership.check wrapCasesProgram ctorWitness forwardCtors forwardCtors = true := by
  decide +kernel

/-- The calls of `moveLogical` restricted to the function `g`. -/
def outsideMove (primitives : Primitives) (ok : Value → Prop) : Primitives :=
  { moveLogical primitives ok with
    call := fun function values state state' result =>
      function = `g ∧ (moveLogical primitives ok).call function values state state' result }

/-- The primitives of `outsideMove` keep the locals when `primitives` does: their calls keep the
state. -/
theorem outsideMove_keepsLocals (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (ok : Value → Prop) : (outsideMove primitives ok).KeepsLocals :=
  ⟨hkeeps.literal, fun h => congrArg Runtime.State.locals h.2.1, hkeeps.partialApply,
    hkeeps.applyClosure, hkeeps.reset, hkeeps.reuse, hkeeps.box, hkeeps.unbox⟩

/-- `g` is the name of no declaration of `wrapProgram`. -/
theorem g_outside : ∀ d ∈ wrapProgram.decls, d.name ≠ `g := by
  intro d hd
  simp only [wrapProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> decide

/-- The primitive calls of `outsideMove` are of no function of `wrapProgram`. -/
theorem outsideMove_outside (primitives : Primitives) (ok : Value → Prop) :
    ∀ f values state state' result, (outsideMove primitives ok).call f values state state' result →
      ∀ d ∈ wrapProgram.decls, d.name ≠ f :=
  fun _ _ _ _ _ hcall d hd hname => g_outside d hd (hname.trans hcall.1)

/-- `finalShape` accepts every body of `wrapCasesProgram` with the owned parameter `p` pending,
no function scalar and every function tagged. -/
theorem wrapCases_shape : ∀ d ∈ wrapCasesProgram.decls, ∀ body, d.value = .code body →
    finalShape (signature wrapCasesCtx) (fun _ => false) (fun _ => true) (fun _ => false)
      (fun _ => none) false (codeFuel body) (d.params.toList.map (·.fvarId.name))
      [uniqFVarId 1] [] body = true := by
  intro d hd body hval
  simp only [wrapCasesProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> injection hval with hval <;> subst hval <;> decide

/-- The checker's signatures at `wrapCasesProgram` with `ctorWitness`: every signed function has
one owned parameter. -/
theorem wrapCases_flags (function : Name) (flags : List Bool)
    (hsign : signature wrapCasesCtx function = some flags) : flags = [false] := by
  cases h1 : (forwardDecl tobj).name == function <;>
    cases h2 : wrapDecl.name == function <;>
    cases h3 : viaWrapCasesDecl.name == function <;>
    simp only [signature, wrapCasesCtx, wrapCasesProgram, List.find?, h1, h2, h3] at hsign
  all_goals first
    | exact (Option.some.inj hsign).symm
    | simp only [ctorWitness, List.lookup] at hsign
      split at hsign
      · exact (Option.some.inj hsign).symm
      · cases hsign

/-- `OwningCall.closedFields_annotateResultCtors` at `wrapProgram` and its annotation
`wrapCasesProgram` (`wrap_annotated`), with the constructor `C` assumed of the parameter of
`forward` and checked at the calls (`forwardCtors`): the ownership contract of every closed call of
`[forward, wrap, viaWrap]` over the calls of `outsideMove`, from the caller states in which every
object field of the heap is an object and at which the values are cells of the constructors
assumed of the callee's parameters, against the counted calls closed over the annotated program,
and the result kinds of those calls, at the precondition `pre := fun _ _ => True`, under primitives
that keep the locals, the kinds and `FieldsObjects`, with the owned parameter `p` pending. -/
theorem viaWrap_fields (primitives : Primitives) (plain : primitives.smallTags = false)
    (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    {ok : Value → Prop} (hok : ∀ result, ok result → result.IsObject)
    (function : Name) (values : List Value)
    (htyped : ∀ d ∈ wrapProgram.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { outsideMove primitives ok with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((forwardCtors.lookup function).getD []) state values) ∧
          closedCall (rt := ghostRC (model (outsideMove primitives ok))) wrapProgram.decls
            (outsideMove primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted wrapCasesProgram.decls (moveCounted primitives)) function values
      (values.take 1) [] ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((forwardCtors.lookup function).getD []) state values →
      closedCall (rt := ghostRC (model (outsideMove primitives ok))) wrapProgram.decls
        (outsideMove primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults wrapCasesCtx (fun _ => none) (fun _ => false) (fun _ => true) function values
        state state' result := by
  refine OwningCall.closedFields_annotateResultCtors
    (P := wrapProgram) (P' := wrapCasesProgram) (W := ctorWitness)
    (primitives := outsideMove primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => false) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (pending := fun _ => [uniqFVarId 1]) (pre := fun _ _ => True)
    (ctors := forwardCtors) (jumps := fun _ _ _ => True) plain wrap_annotated (by decide)
    (outsideMove_outside primitives ok) viaWrap_annotated.2.2
    (fun d hd => by
      simp only [wrapCasesProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl <;>
        simp [forwardDecl, wrapDecl, viaWrapCasesDecl, viaWrapDecl])
    wrapCases_shape
    (fun d hd x hx => by
      obtain rfl := List.mem_singleton.mp hx
      simp only [wrapCasesProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide)
    (fun _ h => (nomatch h)) (fun _ _ => rfl) (fun _ _ h => nomatch h) ?_ ?_ ?_ ?_
    (outsideMove_keepsLocals primitives hkeeps ok)
    ⟨hprims.literal, hprims.partialApply, hprims.applyClosure, hprims.reset, hprims.reuse,
      hprims.box, hprims.unbox⟩
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ _ => trivial) ?_ ?_ function values trivial
    htyped
  · intro function values _ logical logical' result hstep
    obtain ⟨-, rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function _ _ _ result _ hcall kind hkind
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hcall.2.2.2, fun _ _ => rfl⟩
    · cases hkind
  · intro function flags hsign _ values
    obtain rfl := wrapCases_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := wrapCases_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ hcall _
    obtain ⟨-, rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hresult, fun _ _ => rfl⟩
    · cases hkind
  · intro d hd body hval
    simp only [wrapCasesProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> injection hval with hval <;> subst hval <;>
      exact ⟨fun _ => [], fun _ => [], by decide⟩
  · intro R _ d hd body hval _ _ _ _ _
    simp only [wrapProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> injection hval with hval <;> subst hval <;>
      exact CasesFit.ofEveryAlt (p := fun _ => false) (fun _ _ _ h => nomatch h) _
        (fun _ _ _ => trivial) (by decide) _

/-- The premises of `viaWrap_fields` hold at the primitives of the source model: a closed call of
`viaWrap` over the calls of `outsideMove Model.prims Value.IsObject` from a state of
`FieldsObjects` returns an object, with no premise on the argument, as no constructor is assumed
of the parameter of `viaWrap`. -/
example (values : List Value)
    (htyped : ∀ d ∈ wrapProgram.decls, d.name = `viaWrap → ArgsTyped d.params.toList values) :
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (outsideMove Model.prims Value.IsObject)))
        wrapProgram.decls (outsideMove Model.prims Value.IsObject).call
        Model.enter Model.leave `viaWrap values state state' result →
      result.IsObject := fun state state' result hstate h =>
  And.left ((viaWrap_fields Model.prims rfl prims_keepsLocals prims_fitsKinds prims_keepsFields
    (fun _ h => h) `viaWrap values htyped).2 state state' result
      ⟨hstate, by
        have hnone : (forwardCtors.lookup `viaWrap).isNone = true := by decide +kernel
        show CtorsAt ((forwardCtors.lookup `viaWrap).getD []) state values
        rw [Option.isNone_iff_eq_none.mp hnone]
        exact ctorsAt_nil state values⟩ h (some false) (by decide))

/-- `OwningCall.closedFieldsLayouts_annotateResultCtors` at `wrapProgram` and its annotation
`wrapCasesProgram`, at the premises of `viaWrap_fields`, with no typed variable (`layoutChecked`
accepts the three bodies, which have no `cases`): the same contract with no premise on the
`cases`, the `cases c` that the annotation adds after the call of `wrap` included, under
primitives that also keep the layouts. -/
theorem viaWrap_fieldsLayouts (primitives : Primitives) (plain : primitives.smallTags = false)
    (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    (hlayouts : primitives.KeepsLayouts) {ok : Value → Prop}
    (hok : ∀ result, ok result → result.IsObject) (function : Name) (values : List Value)
    (htyped : ∀ d ∈ wrapProgram.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { outsideMove primitives ok with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((forwardCtors.lookup function).getD []) state values ∧
            CallLayouts (fun _ _ => none) [] wrapProgram.decls function values state) ∧
          closedCall (rt := ghostRC (model (outsideMove primitives ok))) wrapProgram.decls
            (outsideMove primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted wrapCasesProgram.decls (moveCounted primitives)) function values
      (values.take 1) [] ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((forwardCtors.lookup function).getD []) state values ∧
        CallLayouts (fun _ _ => none) [] wrapProgram.decls function values state →
      closedCall (rt := ghostRC (model (outsideMove primitives ok))) wrapProgram.decls
        (outsideMove primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults wrapCasesCtx (fun _ => none) (fun _ => false) (fun _ => true) function values
        state state' result := by
  have hcalls : ∀ d, CallsLayoutTyped [] wrapProgram.decls d :=
    fun _ _ _ _ _ _ _ => List.all_eq_true.2 fun _ _ => rfl
  refine OwningCall.closedFieldsLayouts_annotateResultCtors
    (P := wrapProgram) (P' := wrapCasesProgram) (W := ctorWitness)
    (primitives := outsideMove primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => false) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (pending := fun _ => [uniqFVarId 1]) (pre := fun _ _ => True)
    (ctors := forwardCtors) (layouts := fun _ _ => none) (types := []) plain wrap_annotated
    (by decide) (outsideMove_outside primitives ok) viaWrap_annotated.2.2
    (fun d hd => by
      simp only [wrapCasesProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl <;>
        simp [forwardDecl, wrapDecl, viaWrapCasesDecl, viaWrapDecl])
    wrapCases_shape
    (fun d hd x hx => by
      obtain rfl := List.mem_singleton.mp hx
      simp only [wrapCasesProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide)
    (fun _ h => (nomatch h)) (fun _ _ => rfl) (fun _ _ h => nomatch h) ?_ ?_ ?_ ?_
    (outsideMove_keepsLocals primitives hkeeps ok)
    ⟨hprims.literal, hprims.partialApply, hprims.applyClosure, hprims.reset, hprims.reuse,
      hprims.box, hprims.unbox⟩
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ _ => trivial) ?_
    ⟨hlayouts.literal, hlayouts.partialApply, hlayouts.applyClosure, hlayouts.reset,
      hlayouts.reuse, hlayouts.box, hlayouts.unbox⟩
    (fun _ _ _ _ _ h => by obtain ⟨-, rfl, -⟩ := h; exact LayoutsKept.refl _) ?_ ?_ function
    values trivial htyped
  · intro function values _ logical logical' result hstep
    obtain ⟨-, rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function _ _ _ result _ hcall kind hkind
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hcall.2.2.2, fun _ _ => rfl⟩
    · cases hkind
  · intro function flags hsign _ values
    obtain rfl := wrapCases_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := wrapCases_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ hcall _
    obtain ⟨-, rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hresult, fun _ _ => rfl⟩
    · cases hkind
  · intro d hd body hval
    simp only [wrapCasesProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> injection hval with hval <;> subst hval <;>
      exact ⟨fun _ => [], fun _ => [], by decide⟩
  · intro d hd body hval
    simp only [wrapProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> injection hval with hval <;> subst hval <;> decide
  · intro d hd body hval
    simp only [wrapProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> injection hval with hval <;> subst hval <;>
      exact ⟨hcalls _, by first | trivial | exact ⟨hcalls _, trivial⟩⟩

/-- The premises of `viaWrap_fieldsLayouts` hold at the primitives of the source model: a closed
call of `viaWrap` over the calls of `outsideMove Model.prims Value.IsObject` from a state of
`FieldsObjects` returns an object, with no premise on the argument and none on the `cases`. -/
example (values : List Value)
    (htyped : ∀ d ∈ wrapProgram.decls, d.name = `viaWrap → ArgsTyped d.params.toList values) :
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (outsideMove Model.prims Value.IsObject)))
        wrapProgram.decls (outsideMove Model.prims Value.IsObject).call
        Model.enter Model.leave `viaWrap values state state' result →
      result.IsObject := fun state state' result hstate h =>
  And.left ((viaWrap_fieldsLayouts Model.prims rfl prims_keepsLocals prims_fitsKinds
    prims_keepsFields prims_keepsLayouts (fun _ h => h) `viaWrap values htyped).2 state state'
      result ⟨hstate, by
        have hnone : (forwardCtors.lookup `viaWrap).isNone = true := by decide +kernel
        show CtorsAt ((forwardCtors.lookup `viaWrap).getD []) state values
        rw [Option.isNone_iff_eq_none.mp hnone]
        exact ctorsAt_nil state values, fun _ _ _ _ _ h => nomatch h⟩ h (some false) (by decide))

/-! ### At the source model -/

/-- `keep p := return p` at `tobj`, with the one owned parameter `ownedParam`. -/
def keepDecl : Decl .impure where
  toSignature := { name := `keep, levelParams := [], type := tobj, params := #[ownedParam] }
  value := .code (.return (uniqFVarId 1))
  recursive := false
  inlineAttr? := none

/-- The constructor `C` (index 0, one object field) assumed of the one parameter of `keep`. -/
def keepCtors : List (Name × List (Option CtorInfo)) :=
  [(`keep, [some (ctorInfo `C 0 1)])]

/-- `let s : tobj := keep c; return s`, with `c = _uniq.3` and `s = _uniq.4`. -/
def keepWrapped : Code .impure :=
  .let { fvarId := uniqFVarId 4, binderName := `s, type := tobj,
         value := .fap `keep #[.fvar (uniqFVarId 3)] }
    (.return (uniqFVarId 4))

/-- The declaration `viaKeep p := let c := wrap p; let s := keep c; return s` at `tobj`, with the
one owned parameter `ownedParam`. -/
def viaKeepDecl : Decl .impure where
  toSignature := { name := `viaKeep, levelParams := [], type := tobj, params := #[ownedParam] }
  value := .code (.let wrapCall keepWrapped)
  recursive := false
  inlineAttr? := none

/-- The program `[keep, wrap, viaKeep]`, which calls no function outside it. -/
def keepProgram : Program :=
  { decls := [keepDecl, wrapDecl, viaKeepDecl], prims := [] }

/-- The program `[keep, wrap, viaKeep]` with `cases c` of the one alternative `C` after the call
of `wrap`. -/
def keepCasesProgram : Program :=
  { decls := [keepDecl, wrapDecl,
      { viaKeepDecl with
        value := .code (.let wrapCall
          (resultCases (uniqFVarId 3) (ctorInfo `C 0 1) keepWrapped)) }],
    prims := [] }

/-- `resultCtors` finds the constructor `C` of the value of `wrap`, and the annotation with it is
`keepCasesProgram`. -/
theorem keep_annotated :
    keepProgram.annotateResults (resultCtors keepProgram.decls) = keepCasesProgram :=
  rfl

/-- With `C` assumed of the parameter of `keep` and checked at the calls, and the empty witness,
`check` rejects `keepProgram` (`viaKeep` passes `keep` the value of `wrap p`, of unknown
constructor) and accepts `keepCasesProgram`; no declaration of `keepProgram` is named like a
modeled extern. -/
theorem viaKeep_annotated :
    Ownership.check keepProgram {} keepCtors keepCtors = false ∧
      Ownership.check keepCasesProgram {} keepCtors keepCtors = true ∧
      ∀ d ∈ keepProgram.decls, d.name ∉ primNames := by
  decide +kernel

/-- The per-program checks of the typed contract at `keepProgram`, as one `Bool`, with `C`
assumed of the parameter of `keep` and checked at the calls, the parameter of every declaration
pending, and no class. -/
theorem viaKeep_typedModelCheck : typedModelCheck keepProgram {} keepCtors (fun _ => false)
    (fun _ => true) (fun _ => false) (fun _ => none) (fun _ => [uniqFVarId 1]) = true := by
  decide +kernel

/-- `OwningCall.closedFieldsModelChecked` at `keepProgram`: the typed ownership contract of every
closed call of `[keep, wrap, viaKeep]` under the source model (`Model.prims` on both sides), from
the caller states of `FieldsObjects` at which the values are cells of the constructors `keepCtors`
assumes of the callee's parameters, against the counted calls closed over the annotated program,
with no premise on the primitives and the per-program premises from `viaKeep_typedModelCheck`. -/
theorem viaKeep_model (function : Name) (hfunction : function ∈ keepProgram.names)
    (values : List Value)
    (htyped : ∀ d ∈ keepProgram.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((keepCtors.lookup function).getD []) state values) ∧
          closedCall (rt := ghostRC (model Model.prims)) keepProgram.decls Model.prims.call
            Model.enter Model.leave function values state state' result }
      (closedCounted keepCasesProgram.decls Model.prims) function values (values.take 1) [] ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((keepCtors.lookup function).getD []) state values →
      closedCall (rt := ghostRC (model Model.prims)) keepProgram.decls Model.prims.call
        Model.enter Model.leave function values state state' result →
      KindResults { program := keepCasesProgram, witness := {}, entries := [] } (fun _ => none)
        (fun _ => false) (fun _ => true) function values state state' result := by
  refine OwningCall.closedFieldsModelChecked (W := {}) (owned := fun _ values => values.take 1)
    (borrowed := fun _ _ => []) (jumps := fun _ _ _ => True) keep_annotated
    viaKeep_typedModelCheck (fun _ h => nomatch h) (fun _ _ h => nomatch h) ?_ ?_ ?_ function
    hfunction values htyped
  iterate 2
    intro d hd values
    simp only [keepCasesProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases values <;> rfl
  intro R _ d hd body hval _ _ _ _ _
  simp only [keepProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> injection hval with hval <;> subst hval <;>
    exact CasesFit.ofEveryAlt (p := fun _ => false) (fun _ _ _ h => nomatch h) _
      (fun _ _ _ => trivial) (by decide) _

/-- At the source model, a closed call of `viaKeep` from a state of `FieldsObjects` returns an
object, with no premise on the argument, as no constructor is assumed of the parameter of
`viaKeep`. -/
example (values : List Value)
    (htyped : ∀ d ∈ keepProgram.decls, d.name = `viaKeep → ArgsTyped d.params.toList values) :
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model Model.prims)) keepProgram.decls Model.prims.call
        Model.enter Model.leave `viaKeep values state state' result →
      result.IsObject := fun state state' result hstate h =>
  And.left ((viaKeep_model `viaKeep (by decide) values htyped).2 state state' result
      ⟨hstate, by
        have hnone : (keepCtors.lookup `viaKeep).isNone = true := by decide +kernel
        show CtorsAt ((keepCtors.lookup `viaKeep).getD []) state values
        rw [Option.isNone_iff_eq_none.mp hnone]
        exact ctorsAt_nil state values⟩ h (some false) (by decide))

end CertiLeanTest.Ownership.ResultCtorsTyped
