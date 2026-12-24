/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Ownership.TypedContract
import CertiLeanTest.Ownership.Check
import CertiLeanTest.Ownership.TypedRun

/-!
# Typed body runs with a constructor assumed of a parameter and checked at the calls

`OwningCall.closedTyped` at the program `[forward, ctorCaller]`, where
`forward p := let s := g p; return s` (`forwardDecl`) and
`ctorCaller p := let c := ctor C[p]; let s := forward c; return s` (`ctorCallerDecl`), with the
constructor `C` (one object field) assumed of the parameter of `forward` (`forwardCtors`) and
checked at the calls (`Ownership.check P W forwardCtors forwardCtors`, by `decide`): the calls are
those from caller states in which every object field of the heap is an object and whose values
are cells of the constructors assumed of the callee's parameters (`CtorsAt`), so the assumption is
one of the call of `forward` from outside the program only; the call that `ctorCaller` makes gets
it from the checker, through the trees at `fits := fun f => (forwardCtors.lookup f).getD []`
(`ctorCaller_fields`, an instance of `OwningCall.closedFields`, whose premise `hctors` follows from
the call condition and whose body premise is `bodies_fields`). Pinned: the
checker rejects `twice p := let s := forward p; let t := forward s; return t`, which passes
`forward` a value of unknown constructor, with `Rule.argCtorUnknown` when it checks the assumption
at the calls, and accepts it when it does not. At the source model a closed call of `ctorCaller`
from a caller state in which every object field is an object returns an object, with no premise on
its argument (no constructor is assumed of the parameter of `ctorCaller`). The base statement of
`bodies_fields` (base: the tree before this change), which also asked the contract of the calls of
the run from a caller state of `FieldsObjects` without `CtorsAt` (a premise its proof does not use,
and that the call condition of this program does not give), is the current one with that premise
dropped (the last example).
-/

namespace CertiLeanTest.Ownership.TypedCtors

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant CertiLean.Tactic.Ownership
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call
open CertiLeanTest.Ownership.TypedRun

/-- The constructor `C` (index 0, one object field) assumed of the one parameter of `forward`. -/
def forwardCtors : List (Name × List (Option CtorInfo)) :=
  [(`forward, [some (ctorInfo `C 0 1)])]

/-- `let c : obj := ctor C[p]; let s : tobj := forward c; return s`, with `p = _uniq.1`,
`c = _uniq.2` and `s = _uniq.3`: it passes `forward` a cell of `C`. -/
def ctorCallerBody : Code .impure :=
  .let { fvarId := uniqFVarId 2, binderName := `c, type := obj,
         value := .ctor (ctorInfo `C 0 1) #[.fvar (uniqFVarId 1)] }
    (.let { fvarId := uniqFVarId 3, binderName := `s, type := tobj,
            value := .fap `forward #[.fvar (uniqFVarId 2)] }
      (.return (uniqFVarId 3)))

/-- The declaration `ctorCaller p := ctorCallerBody` at `tobj`, with the one owned parameter
`ownedParam` (`p`). -/
def ctorCallerDecl : Decl .impure where
  toSignature := { name := `ctorCaller, levelParams := [], type := tobj, params := #[ownedParam] }
  value := .code ctorCallerBody
  recursive := false
  inlineAttr? := none

/-- The witness that imports `g`, which borrows nothing. -/
def ctorWitness : Witness := { imports := [(`g, [false])] }

/-- The context of the program `[forwardDecl tobj, ctorCallerDecl]` with the witness
`ctorWitness`. -/
def ctorCtx : Ctx :=
  { program := { decls := [forwardDecl tobj, ctorCallerDecl], prims := [] },
    witness := ctorWitness, entries := [] }

/-- With `C` assumed of the parameter of `forward` and checked at the calls, `check` accepts
`[forward, ctorCaller]` and rejects `[forward, twice]`: the body of `twice` passes `forward` its
own parameter, of unknown constructor (`checkDecl`, `Rule.argCtorUnknown`); with the assumption
not checked at the calls it accepts `[forward, twice]`. -/
theorem forward_assumed_calls :
    Ownership.check { decls := [forwardDecl tobj, ctorCallerDecl], prims := [] } ctorWitness
        forwardCtors forwardCtors = true ∧
      Ownership.check { decls := [forwardDecl tobj, twiceDecl tobj], prims := [] } ctorWitness
        forwardCtors forwardCtors = false ∧
      (checkDecl { decls := [forwardDecl tobj, twiceDecl tobj], prims := [] } ctorWitness
        (twiceDecl tobj) [] forwardCtors matches .error .argCtorUnknown) = true ∧
      Ownership.check { decls := [forwardDecl tobj, twiceDecl tobj], prims := [] } ctorWitness
        forwardCtors [] = true := by
  decide +kernel

/-- `OwningCall.closedTyped` at the program `[forwardDecl tobj, ctorCallerDecl]` with the
constructor `C` assumed of the parameter of `forward` and checked at the calls (`forwardCtors`),
from the caller states in which every object field of the heap is an object and at which the values
are cells of the constructors assumed of the callee's parameters (`inv`), at the trees that ask the
contract of a call only at such values (`fits`), at the precondition `pre := fun _ _ => True` and
the result condition `KindResults`, over the calls of `moveLogical`, under primitives that keep the
locals, the kinds and `FieldsObjects`, with the owned parameter `p` pending (it reads an object, so
`ctor C[p]` stores one): `OwningCall.closedFields` at this program, whose premise `hctors` is
`AssumedCtors.ofBind` from the call condition (`CtorsFit.ofCtorsAt`), `hfits` the identity and the
body premise `bodies_fields`, with the call condition `CtorsAt` from the tree. -/
theorem ctorCaller_fields (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    {ok : Value → Prop} (hok : ∀ result, ok result → result.IsObject)
    (function : Name) (values : List Value)
    (htyped : ∀ d ∈ [forwardDecl tobj, ctorCallerDecl], d.name = function →
      ArgsTyped d.params.toList values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((forwardCtors.lookup function).getD []) state values) ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok)))
            [forwardDecl tobj, ctorCallerDecl] (moveLogical primitives ok).call Model.enter
            Model.leave function values state state' result }
      (closedCounted [forwardDecl tobj, ctorCallerDecl] (moveCounted primitives)) function values
      (values.take 1) [] ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((forwardCtors.lookup function).getD []) state values →
      closedCall (rt := ghostRC (model (moveLogical primitives ok)))
        [forwardDecl tobj, ctorCallerDecl] (moveLogical primitives ok).call Model.enter
        Model.leave function values state state' result →
      KindResults ctorCtx (fun _ => none) (fun _ => false) (fun _ => true) function values state
        state' result := by
  have hflags : ∀ function flags, signature ctorCtx function = some flags → flags = [false] := by
    intro function flags hsign
    cases h1 : (forwardDecl tobj).name == function <;>
      cases h2 : ctorCallerDecl.name == function <;>
      simp only [signature, ctorCtx, List.find?, h1, h2] at hsign
    all_goals first
      | exact (Option.some.inj hsign).symm
      | simp only [ctorWitness, List.lookup] at hsign
        split at hsign
        · exact (Option.some.inj hsign).symm
        · cases hsign
  have hnames : ∀ d ∈ [forwardDecl tobj, ctorCallerDecl],
      (d.params.toList.map (·.fvarId.name)).Nodup := by
    intro d hd
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [forwardDecl, ctorCallerDecl]
  refine OwningCall.closedFields (P := { decls := [forwardDecl tobj, ctorCallerDecl], prims := [] })
    (W := ctorWitness) (primitives := moveLogical primitives ok)
    (primitives' := moveCounted primitives) (owned := fun _ values => values.take 1)
    (borrowed := fun _ _ => []) (scalar := fun _ => false) (tagged := fun _ => true)
    (lets := fun _ => false) (calls := fun _ => none) (pending := fun _ => [uniqFVarId 1])
    (pre := fun _ _ => True) (ctors := forwardCtors) (jumps := fun _ _ _ => True)
    forward_assumed_calls.1
    (by simp [Program.names, forwardDecl, ctorCallerDecl])
    hnames ?_
    (fun d hd x hx => by
      obtain rfl := List.mem_singleton.mp hx
      rw [List.mem_cons, List.mem_singleton] at hd
      rcases hd with rfl | rfl <;> decide)
    (fun _ h => (nomatch h)) (fun _ _ => rfl)
    (fun _ _ h => nomatch h) ?_ ?_ ?_ ?_ (moveLogical_keepsLocals primitives hkeeps ok)
    (moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ _ => trivial) ?_ ?_ function values trivial
    htyped
  · intro d hd body hval
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> injection hval with hval <;> subst hval <;> decide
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
      exact ⟨fun _ => [], fun _ => [], by decide⟩
  · intro R _ d hd body hval _ _ _ _ _
    rw [List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl <;> injection hval with hval <;> subst hval <;>
      exact CasesFit.ofEveryAlt (p := fun _ => false) (fun _ _ _ h => nomatch h) _
        (fun _ _ _ => trivial) (by decide) _

/-- The premises of `ctorCaller_fields` hold at the primitives of the source model
(`prims_keepsFields`): a closed call of `ctorCaller` from a state of `FieldsObjects` returns an
object, with no premise on the argument, as no constructor is assumed of the parameter of
`ctorCaller` (`CtorsAt []`, `ctorsAt_nil`). -/
example (values : List Value)
    (htyped : ∀ d ∈ [forwardDecl tobj, ctorCallerDecl], d.name = `ctorCaller →
      ArgsTyped d.params.toList values) :
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (moveLogical Model.prims Value.IsObject)))
        [forwardDecl tobj, ctorCallerDecl] (moveLogical Model.prims Value.IsObject).call
        Model.enter Model.leave `ctorCaller values state state' result →
      result.IsObject := fun state state' result hstate h =>
  And.left ((ctorCaller_fields Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    (fun _ h => h) `ctorCaller values htyped).2 state state' result
      ⟨hstate, by
        have hnone : (forwardCtors.lookup `ctorCaller).isNone = true := by decide +kernel
        show CtorsAt ((forwardCtors.lookup `ctorCaller).getD []) state values
        rw [Option.isNone_iff_eq_none.mp hnone]
        exact ctorsAt_nil state values⟩ h (some false) (by decide))

/-- The call condition of `ctorCaller_fields` at `forward` asks that the argument be a cell of
`C`: the assumed constructor is an assumption of the call of `forward` from outside the
program. -/
example (state : Runtime.State) (values : List Value) :
    CtorsAt ((forwardCtors.lookup `forward).getD []) state values ↔
      CtorsAt [some (ctorInfo `C 0 1)] state values :=
  Iff.rfl

end CertiLeanTest.Ownership.TypedCtors

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

variable {primitives : Primitives}

-- Base CertiLean/Source/Ownership/TypedRun.lean:1205-1263 (`bodies_fields`): with its premise on
-- the calls of the run, which the current statement drops.
example {pre : Name → List Runtime.Value → Prop} {primitives' : Primitives}
    {P : Source.Program} {W : Witness} {scalar tagged : Name → Bool}
    {calls : Name → Option CallClass}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hcases : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps bound body) :
    ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values →
        (∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) →
        FieldsObjects state →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧
          KindResults { program := P, witness := W, entries := [] } calls scalar tagged function
            values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ArgsTyped d.params.toList values → ∀ state bound result final, FieldsObjects state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives)))
          (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          (∀ function values state state' result, R' function values state state' result →
            R function values state state' result ∧ ∀ flags,
              signature { program := P, witness := W, entries := [] } function = some flags →
              calls function = none → pre function values ∧
                (∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) ∧
                FieldsObjects state) ∧
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          KindResults { program := P, witness := W, entries := [] } calls scalar tagged d.name
            values state (Source.Model.leave state final) result :=
  fun R hsub _ => bodies_fields hkeeps hprims hfields hnames hcall hpre hchecked hcases R hsub

end CertiLean.Source.Ownership.Invariant
