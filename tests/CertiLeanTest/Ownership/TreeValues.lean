/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.AssumeCalls
import CertiLean.Source.Ownership.Enter
import CertiLean.Source.Ownership.EnterAssumed
import CertiLean.Source.Ownership.TreeValues
import CertiLeanTest.Ownership.Backed
import CertiLeanTest.Ownership.Generated
import CertiLeanTest.Ownership.ReuseArms

/-!
# Instances of `Tracks.lift_finalTree` and `CasesFit`

The states are those of `tests/CertiLeanTest/Ownership/Invariant.lean`: in `twoCell` the
parameter `p` reads `.heap 0`, where `outerCell` (tag 0, one object field) lies; in `oneCell` it
reads `.heap 0`, where `cell` (tag 0, no field) lies. `C` (`wrapInfo`) has index 0 and one object
field. `casesWrap body` is `cases p | C => body`.

* `twoCell_casesFit`: `CasesFit` with `AltValue` for `casesWrap body` on `twoCell`, for
  every `jumps` and `body` with `CasesFit`: the alternative of `C` that tag 0 selects has the
  layout of `outerCell`.
* `casesWrapDecUnreach_lifted`: `Tracks.lift_finalTree` at `casesWrap decUnreach` from the checker
  state `ownedP` (`p` owned, with no known constructor) on `twoCell`: the checker accepts it, and
  its logical run lifts to a counted one. `Holds.lift_finalTree` gives the same lift; what is new
  is that the run keeps `Values` through `refineAlt` of a record that knows no constructor, which
  needs `CasesFit`.
* `casesWrapReturn_lifted`: `Tracks.lift_finalTree` at `casesWrap (return p)`, a tree without
  jumps, from `ownedP` on `twoCell`: the counted run returns `.heap 0` and keeps its token among
  the tokens at the end (`LiftedOwned true`); the tree has no field set (`FieldSetsFresh []`), so
  the counted run grows `twoCell` and ends with present children (`GrowsTo`).
* `casesWrapReturn_leave`: `LiftedOwned.leave` after `casesWrapReturn_lifted`: back in a caller,
  `Entry` holds with the returned `.heap 0` among the tokens.
* `oneCell_not_casesFit`: on `oneCell` the premise fails: tag 0 selects the alternative of `C`,
  but `cell` has no object field.
* `jump_lifted`: `Tracks.lift_finalTree` at the tree `jmp k p` (`FinalTree.jump`) from `ownedP` on
  `oneCell` in the context `k := oneJoin` with `decJoin_joinsLift`, whose `JumpsReady` premise
  holds: the logical run binds `q := .heap 0` and reaches `unreachable` after `dec q`, and lifts.
* `letCallObjShareDecUnreach_lifted`: `Tracks.lift_finalTree` at `let s := g p; dec s;
  unreachable` (`FinalTree.sharingCall`) on `oneCell`, where `g` returns its argument with one
  more reference (`share_sharing`, an instance of `SharingCall`).
* An `example` of `State.Grows.replaceObject` after `State.grows_allocate`: a state grows to the
  state after allocating an object and storing into it.
* An `example` of `FieldSetsFresh []` at `let s := S; uset s[0] := w; return s`: the field set
  stores into the object that the code allocated.
* An `example` with the statement of `OwningStep.ofTree` from `paramState params`: the default
  start state of `OwningStep.ofTree` (`startsFrom_paramState`); the same for
  `OwningCall.closedTree` (its body premise at `paramState`) and for `OwningCall.closedChecked`,
  `OwningCall.closedShaped`, `OwningCall.closedTyped` and `OwningCall.closedLeaf`
  (`Ownership.check P W`, no assumed constructor).
* An `example` of `OwningCall.closedCheckedCtors` at no assumed constructor from the premises of
  `OwningCall.closedChecked` at `Ownership.check P W`.
* An `example` of the premise `hctors` of `OwningCall.closedChecked` from `CtorsFit`
  (`AssumedCtors.ofBind`), for every program whose parameters have distinct names, and one of
  `CtorsFit` with no assumed constructor (`ctorsFit_nil`).
* An `example` of `CtorAt.of_rel_present` at a newly allocated constructor cell, and ones of
  `Values.ctorAt_logical` at `p` after `cases p` on `twoCell` and of `Values.ctorAt_args` and
  `Values.ctorAt_params` at a call with the argument `p` there, and one of
  `exists_mem_zip_zip_of_length_eq`, `knownCtors_of_args`, `Values.ctorAt_params_of_args` and
  `knownArgs_of_beq` at that call.
* An `example` of `argsHaveCtors_ctorAt` at that call, whose argument the call-site rule
  `argsHaveCtors` accepts, and one where it rejects the argument `p` of `ownedP`, whose record
  knows no constructor.
* An `example` of `letValue_ctorAt` at `let s := g p` in a context that checks `C` at the calls
  of `g` (`ctorCallCtx`), which the walk accepts after `cases p` in the alternative of `C`, and
  one where it rejects that call from `ownedP` with `Rule.argCtorUnknown`.
* Examples of `argsHaveCtors_ctorsAt` and `letValue_ctorsAt` at the same calls: the value `.heap 0`
  of the argument is a cell of `C` by position (`CtorsAt`), the condition of
  `FinalTree.owningCall` at the constructors that `ctorCallCtx` checks at the calls of `g`; and the
  premise of `Tracks.lift_finalTree` on `fits` at those constructors, for every context.
* An `example` of `CtorsFit.ofCtorsAt` at a program of one declaration `g` with `C` assumed of its
  parameter, at the calls whose values meet `CtorsAt`.
-/

namespace CertiLeanTest.Ownership.TreeValues

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant CertiLean.Tactic.Ownership
open CertiLeanTest.Ownership.Invariant

/-- `cases p` with the single alternative `C`, whose code is `body`. -/
def casesWrap (body : Code .impure) : Code .impure :=
  .cases (.mk `T obj (uniqFVarId 1) #[.ctorAlt wrapInfo body])

/-- `CasesFit` with `AltValue` for `casesWrap body` on `twoCell`, for every `jumps` and every
`body` with `CasesFit` on `twoCell`. -/
theorem twoCell_casesFit (primitives : Primitives)
    (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop) {body : Code .impure}
    (hbody : CasesFit (ghostRC (model primitives)) AltValue jumps twoCell body) :
    CasesFit (ghostRC (model primitives)) AltValue jumps twoCell (casesWrap body) := by
  simp only [casesWrap, CasesFit, CasesCasesFit, AltsCasesFit, AltListCasesFit, AltCasesFit,
    List.mem_singleton, and_true]
  refine ⟨fun alt halt value tag hread _ _ _ => ?_, hbody⟩
  subst halt
  have hp : twoCell.read (uniqFVarId 1) = some (.heap 0) := by simp [twoCell, State.read]
  obtain rfl : Runtime.Value.heap 0 = value := Option.some.inj (hp.symm.trans hread)
  exact twoCell_altValue _

/-- The premises of `Invariant.Tracks.lift_finalTree` at `casesWrap decUnreach` from the checker
state `ownedP` on `twoCell`, with the names `[p]` and the variables `[p]`: the checker accepts the
body, and its logical run lifts to a counted run that also reaches `unreachable`. -/
theorem casesWrapDecUnreach_lifted (primitives primitives' : Primitives) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        twoCell (casesWrap decUnreach) resultC ∧
      Lifted (primitives := primitives) [] (.unreachable twoCell) resultC := by
  have hread : twoCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [twoCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty twoCell
      decUnreach (.unreachable twoCell) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty twoCell
      (casesWrap decUnreach) (.unreachable twoCell) :=
    .cases hread (Runtime.Value.readTag?_of_caseTag? rfl fun _ => by decide) rfl hexec
  refine Exists.imp (fun _ => And.imp_right And.left) <|
    Tracks.lift_finalTree (owned := false) (primitives' := primitives') (objects := fun _ => [])
    (jumping := false) (grows := false) (names := [(uniqFVarId 1).name]) (vars := [uniqFVarId 1])
    (signs := fun _ => none) (fits := fun _ => []) (.cases fun alt halt => ?_) (fun _ _ => rfl)
    (by simp) (fun _ _ _ _ => ctorsAt_nil _ _)
    (fun h => nomatch h) hexec
    (by simp [LetsHold, CasesLetsHold, AltsLetsHold, AltListLetsHold, AltLetsHold,
      decUnreach])
    (twoCell_casesFit primitives (fun _ _ _ => True) fun _ _ _ _ => trivial)
    ⟨CertiLeanTest.Ownership.ReuseArms.twoCell_holds, ownedP_values twoCell twoCell⟩
    (fuel := 3) (ctx := emptyCtx) rfl (by simp [ownedP])
    (NoSwitch.of_noFlags (by decide))
    (fun x hx => ?_) (fun x hx => ?_) (fun h => nomatch h) (Backed.ownedP_backed [] twoCell twoCell)
    twoCell_children
  · simp only [Cases.alts, List.mem_singleton] at halt
    subst halt
    exact .final (.decrement (.unreach [] obj)) fun x hx => hx
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨_, hread, trivial, fun _ h => nomatch h⟩

/-- `Invariant.Tracks.lift_finalTree` at `casesWrap (return p)`, a tree without jumps, from the
checker state `ownedP` on `twoCell`: the checker accepts the body, and its logical run, which
returns `.heap 0`, lifts to a counted run that returns it with `.heap 0` among the tokens at the
end (`LiftedOwned true`): the token of `p` goes to the caller with the result. The tree has no
field set (`FieldSetsFresh []`), so the counted run grows `twoCell` and ends with present children
(`GrowsTo`). -/
theorem casesWrapReturn_lifted (primitives primitives' : Primitives) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        twoCell (casesWrap (.return (uniqFVarId 1))) resultC ∧
      Lifted (primitives := primitives) [.heap 0] (.returned (.heap 0) twoCell) resultC ∧
      GrowsTo twoCell resultC := by
  have hread : twoCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [twoCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty twoCell
      (casesWrap (.return (uniqFVarId 1))) (.returned (.heap 0) twoCell) :=
    .cases hread (Runtime.Value.readTag?_of_caseTag? rfl fun _ => by decide) rfl (.return hread)
  refine Exists.imp (fun _ h => ⟨h.1, by exact h.2.1, h.2.2 (.inl rfl) (fresh := [])
      (.cases fun alt halt => by
        simp only [Cases.alts, List.mem_singleton] at halt
        subst halt
        exact .return) twoCell_below (State.Grows.refl _) (fun _ hx => nomatch hx)⟩) <|
    Tracks.lift_finalTree (owned := false) (primitives' := primitives') (objects := fun _ => [])
    (jumping := false) (grows := false) (names := [(uniqFVarId 1).name]) (vars := [uniqFVarId 1])
    (signs := fun _ => none) (fits := fun _ => []) (.cases fun alt halt => ?_) (fun _ _ => rfl)
    (by simp) (fun _ _ _ _ => ctorsAt_nil _ _)
    (fun h => nomatch h) hexec
    (by simp [LetsHold, CasesLetsHold, AltsLetsHold, AltListLetsHold, AltLetsHold])
    (twoCell_casesFit primitives (fun _ _ _ => True) trivial)
    ⟨CertiLeanTest.Ownership.ReuseArms.twoCell_holds, ownedP_values twoCell twoCell⟩
    (fuel := 3) (ctx := emptyCtx) rfl (by simp [ownedP])
    (NoSwitch.of_noFlags (by decide))
    (fun x hx => ?_) (fun x hx => ?_) (fun h => nomatch h) (Backed.ownedP_backed [] twoCell twoCell)
    twoCell_children
  · simp only [Cases.alts, List.mem_singleton] at halt
    subst halt
    exact .final (.return [] _) fun x hx => by cases hx
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨_, hread, trivial, fun _ h => nomatch h⟩

/-- `LiftedOwned.leave` after `casesWrapReturn_lifted`, returning to the caller state `oneCell`:
the counted run returns `.heap 0`, and back in the caller `Entry` holds with `.heap 0` among the
tokens (one example; the theorem holds for every lifted callee run). -/
theorem casesWrapReturn_leave (primitives primitives' : Primitives) :
    ∃ countedEnd, Exec (model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        twoCell (casesWrap (.return (uniqFVarId 1))) (.returned (.heap 0) countedEnd) ∧
      ∃ added, Entry (added ++ [.heap 0]) (Model.leave oneCell twoCell)
        (Model.leave oneCell countedEnd) := by
  obtain ⟨resultC, hrun, hlifted, -⟩ := casesWrapReturn_lifted primitives primitives'
  obtain ⟨countedEnd, rfl, hentry⟩ :=
    LiftedOwned.leave (kept := []) (Rel.refl oneCell) (primitives := primitives) hlifted
  exact ⟨countedEnd, hrun, hentry⟩

/-- On `oneCell`, `CasesFit` with `AltValue` fails for `casesWrap body`: tag 0 selects the
alternative of `C`, but `cell` at `.heap 0` has no object field. -/
theorem oneCell_not_casesFit (primitives : Primitives) (body : Code .impure)
    (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop) :
    ¬ CasesFit (ghostRC (model primitives)) AltValue jumps oneCell (casesWrap body) := by
  intro h
  have hfit := (CasesFit.cases h).1 (.ctorAlt wrapInfo body)
    (List.mem_singleton.mpr rfl) (.heap 0) 0
    (by show oneCell.read (uniqFVarId 1) = some (.heap 0); simp [oneCell, State.read])
    (Runtime.Value.readTag?_of_caseTag? rfl fun _ => by decide) rfl
    (fun _ _ heq => by cases heq; rfl)
  obtain ⟨address, haddress, -, hobject⟩ := hfit
  cases haddress
  obtain ⟨-, objectFields, usizeFields, scalarBytes, hpayload, hlength, -⟩ := hobject cell rfl
  cases hpayload
  cases hlength

/-- `Invariant.Tracks.lift_finalTree` at the tree `jmp k p` (`FinalTree.jump`) from `ownedP` on
`oneCell` in the check-mode context `jumpCtx emptyCtx` (`k := oneJoin`) under the join
environment with `decJoin`, for every two primitive sets of little-endian byte order (that of
`decJoin_joinsLift`): `JumpsReady` holds with the jumps of `p` to `k` from `oneCell`, and the
logical run, which binds `q := .heap 0` and reaches `unreachable` after `dec q`, lifts to a
counted run that also reaches `unreachable`. -/
theorem jump_lifted (primitives primitives' : Primitives)
    (horder : primitives.byteOrder = .little) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects)
        (JoinEnv.empty.insert decJoin) oneCell (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)])
        resultC ∧
      Lifted (primitives := primitives) [] (.unreachable (oneCell.write (uniqFVarId 5) (.heap 0)))
        resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) (JoinEnv.empty.insert decJoin) oneCell
      (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)])
      (.unreachable (oneCell.write (uniqFVarId 5) (.heap 0))) :=
    .jump (show JoinEnv.empty.insert decJoin (uniqFVarId 6) = some decJoin from rfl)
      (.cons (.fvar hread) .nil) rfl
      (.decrement (show (oneCell.write (uniqFVarId 5) (.heap 0)).read (uniqFVarId 5) =
        some (.heap 0) by simp [State.read, State.write]) rfl .unreachable)
  have hjoins := decJoin_joinsLift primitives primitives'
  rw [← horder] at hjoins
  refine Exists.imp (fun _ => And.imp_right And.left) <|
    Tracks.lift_finalTree (owned := false) (primitives' := primitives')
    (objects := fun (join : Join) => join.params.map Param.fvarId) (jumping := true)
    (names := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (vars := []) (.jump rfl)
    (fuel := 1) (ctx := jumpCtx emptyCtx) (out := {}) (grows := false)
    (jumps := fun _ args logical => args = [.fvar (uniqFVarId 1)] ∧ logical = oneCell)
    (signs := fun _ => none) (fits := fun _ => []) (fun _ _ => rfl) (by simp)
    (fun _ _ _ _ => ctorsAt_nil _ _)
    (fun _ => ⟨rfl, fun _ => hjoins, fun target join hjoin => ?_, fun h => nomatch h⟩)
    hexec
    (by simp [LetsHold])
    (by simp [CasesFit]) oneCell_tracks rfl (by simp [ownedP])
    (NoSwitch.of_noFlags (by decide)) (by simp) (by simp)
    (fun _ => oneCell_present.objectsPresent) (Backed.ownedP_backed [] oneCell oneCell)
    oneCell_children
  have hjoin' : join = oneJoin := by
    simp only [jumpCtx, List.lookup] at hjoin
    split at hjoin <;> simp_all
  subst hjoin'
  refine ⟨by simp [oneJoin, joinParam], by simp [ownedP, oneJoin, joinParam, uniqFVarId],
    by simp [oneJoin, ownedP], ?_⟩
  rintro args logical ⟨rfl, rfl⟩
  refine ⟨fun values bound hargs hbind => bindParams_heap hargs hbind (by simp [oneJoin])
    fun x hx => .inr ⟨joinParam, uniqFVarId 1, by simp [oneJoin], by
      rw [List.mem_singleton.mp hx], 0, hread⟩, ?_⟩
  intro param arg hmem htype
  simp [oneJoin] at hmem
  obtain ⟨rfl, -⟩ := hmem
  exact absurd htype (by decide)

/-- `primitives` whose calls of an object argument return it without a change of state: the
logical side of a call that shares its argument. -/
def shareLogical (primitives : Primitives) : Primitives :=
  { primitives with
    call := fun _ values state state' result =>
      state' = state ∧ ∃ address, values = [.heap address] ∧ result = .heap address }

/-- `primitives` whose calls of an object argument return it with one more reference: the counted
side of a call that shares its argument. -/
def shareCounted (primitives : Primitives) : Primitives :=
  { primitives with
    call := fun _ values state state' result =>
      ∃ address, values = [.heap address] ∧ result = .heap address ∧
        Increment result 1 false false state state' }

/-- The calls of `shareLogical` and `shareCounted` meet `SharingCall`. -/
theorem share_sharing (primitives : Primitives) (function : Name) (values : List Value) :
    SharingCall (shareLogical primitives) (shareCounted primitives) function values := by
  rintro logical logical' result ⟨rfl, address, rfl, rfl⟩
  exact ⟨rfl, address, rfl, fun _ _ _ hargs =>
    ⟨hargs _ List.mem_cons_self _ rfl, fun _ hincrement => ⟨address, rfl, rfl, hincrement⟩⟩⟩

/-- `Invariant.Tracks.lift_finalTree` at `let s := g p; dec s; unreachable`
(`FinalTree.sharingCall`) from `ownedP` on `oneCell`, when `g` takes `p` owned (`callCtx false`)
and returns it with one more reference (`shareLogical`, `shareCounted`): the checker accepts the
body, which moves the token of `p` to the callee and gives `s` its own, and the logical run, in
which `s` reads `.heap 0`, lifts to a counted run that also reaches `unreachable`. -/
theorem letCallObjShareDecUnreach_lifted (primitives : Primitives) :
    ∃ resultC,
      Exec (model (shareCounted primitives).withConcreteReferenceEffects) JoinEnv.empty oneCell
        (letCallObj (.dec (uniqFVarId 2) 1 true false none (.unreach obj))) resultC ∧
      Lifted (primitives := shareLogical primitives) []
        (.unreachable (oneCell.write (uniqFVarId 2) (.heap 0))) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  have hreadS : (oneCell.write (uniqFVarId 2) (.heap 0)).read (uniqFVarId 2) = some (.heap 0) := by
    simp [State.read, State.write]
  have hexec : Exec (ghostRC (model (shareLogical primitives))) JoinEnv.empty oneCell
      (letCallObj (.dec (uniqFVarId 2) 1 true false none (.unreach obj)))
      (.unreachable (oneCell.write (uniqFVarId 2) (.heap 0))) :=
    .letStep (.fullApply (.cons (.fvar hread) .nil) ⟨rfl, 0, rfl, rfl⟩)
      (.decrement hreadS rfl .unreachable)
  refine Exists.imp (fun _ => And.imp_right And.left) <|
    Tracks.lift_finalTree (owned := false) (objects := fun _ => []) (jumping := false)
    (names := [(uniqFVarId 1).name]) (vars := [uniqFVarId 1]) (grows := false)
    (.sharingCall rfl rfl rfl rfl (fun values _ => share_sharing primitives `g values)
      (by decide) (.final (.decrement (.unreach [] obj)) fun x hx => ?_))
    (fuel := 3) (ctx := callCtx false) (jumps := fun _ _ _ => False) (signs := fun _ => none)
    (fits := fun _ => [])
    (fun _ _ => rfl) (by simp) (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => nomatch h) hexec
    (by simp only [LetsHold, LetTyped]; simp)
    (by simp [CasesFit])
    oneCell_tracks (by with_unfolding_all rfl) (by simp [ownedP])
    (NoSwitch.of_noFlags (by decide)) (fun x hx => ?_)
    (fun x hx => ?_) (fun h => nomatch h) (Backed.ownedP_backed [] oneCell oneCell)
    oneCell_children
  · rw [List.mem_singleton.mp hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨_, hread, trivial, fun _ h => nomatch h⟩

/-- `State.Grows.replaceObject` after `State.grows_allocate`: a state grows to the state after
allocating an object at its `next` and then storing a replacement into that object, a field set of
an object that the run added. -/
example (state : Runtime.State) (object replacement : HeapObject) :
    state.Grows ((state.allocate object).1.replaceObject state.next replacement) :=
  (state.grows_allocate object).replaceObject (Nat.le_refl _) replacement

/-- `FieldSetsFresh []` at `let s := S; uset s[0] := w; return s`, with `S` the constructor
`slotInfo` of an object with one `USize` field: the `let` makes `s` fresh (`freshAfter`), so the
field set into `s` is allowed (one example; `Tracks.lift_finalTree` takes such stores for every
program). -/
example : FieldSetsFresh []
    (.let { fvarId := uniqFVarId 5, binderName := `s, type := .const `obj [],
            value := .ctor slotInfo #[] }
      (.uset (uniqFVarId 5) 0 (uniqFVarId 3) (.return (uniqFVarId 5)))) :=
  .let (.uset (.head _) .return)

/-- `OwningStep.ofTree` from the records of the parameters with no assumed constructor
(`paramState params`), for every callee body and every caller: the start state of its default
argument (`startsFrom_paramState`). -/
example {primitives primitives' : Primitives}
    {signs : Name → Option (List Bool)} {names : List Name} {vars : List FVarId}
    {function : Name} {params : List (Param .impure)} {body : Code .impure}
    {values : List Runtime.Value} {logical bound final : Runtime.State} {result : Runtime.Value}
    {fuel : Nat} {ctx : Ctx} {out : Out}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (htree : FinalTree primitives primitives' signs (fun _ => []) false names vars body)
    (hno : FieldSetsFresh [] body)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (hcheck : checkCodeWithFuel fuel ctx (paramState params) body = .ok out)
    (hparams : ∀ entry ∈ paramState params, entry.1.name ∈ names)
    (htakes : ∀ x ∈ vars, takesTokenAt (paramState params) x = true)
    (hvars : ∀ x ∈ vars, ∃ value, bound.read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → ((paramState params).get? x).any (!·.definite))
    (htyped : LetsHold LetTyped body)
    (hfit : CasesFit (ghostRC (model primitives)) AltValue jumps bound body)
    (hexec : Exec (ghostRC (model primitives)) .empty bound body (.returned result final))
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values
      (Source.Model.enter logical) = some bound)
    (hscalar : ∀ param value, (param, value) ∈ params.zip values → refType param.type = none →
      ∀ address, value ≠ .heap address)
    (hcall : ∀ counted countedEntry countedFinal : Runtime.State,
      CertiLean.bindParams (model primitives') params values (Source.Model.enter counted) =
        some countedEntry →
      Exec (model primitives'.withConcreteReferenceEffects) .empty countedEntry body
        (.returned result countedFinal) →
      primitives'.call function values counted (Source.Model.leave counted countedFinal) result) :
    OwningStep primitives' function values
      (((params.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
      ((params.zip values).filterMap fun entry => if entry.1.borrow then some entry.2 else none)
      logical (Source.Model.leave logical final) result :=
  OwningStep.ofTree htree hno hsigns hcheck hparams htakes hvars htyped hfit hexec hnames hbind
    hscalar hcall

/-- `OwningCall.closedTree` with the body premise at `paramState` (the start state of
`startsFrom_paramState`) and at `fits = fun _ => []` (its premise on `fits` by `ctorsAt_nil`), for
every program. -/
example {primitives primitives' : Primitives} {P : List (Decl .impure)}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (hdecl : ∀ d ∈ P, ∀ values,
      owned d.name values = ((d.params.toList.map (·.borrow)).zip values).filterMap
          (fun entry => if entry.1 then none else some entry.2) ∧
      borrowed d.name values = (d.params.toList.zip values).filterMap
          (fun entry => if entry.1.borrow then some entry.2 else none))
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P primitives.call Source.Model.enter
          Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values → inv function values state →
        OwningStep (closedCounted P primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ∀ state bound result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives))) (signs : Name → Option (List Bool))
          (names : List Name) (vars : List FVarId) (fuel : Nat) (ctx : Ctx) (out : Out)
          (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          FinalTree { primitives with call := R' } (closedCounted P primitives') signs
            (fun _ => []) false names vars body ∧ FieldSetsFresh [] body ∧
          (∀ function flags, signs function = some flags → signature ctx function = some flags) ∧
          checkCodeWithFuel fuel ctx (paramState d.params.toList) body = .ok out ∧
          (∀ entry ∈ paramState d.params.toList, entry.1.name ∈ names) ∧
          (∀ x ∈ vars, takesTokenAt (paramState d.params.toList) x = true) ∧
          (∀ x ∈ vars, ∃ value, bound.read x = some value ∧ value.IsObject ∧
            ∀ payload, value = .tagged payload →
              ((paramState d.params.toList).get? x).any (!·.definite)) ∧
          LetsHold LetTyped body ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          (d.params.toList.map fun param => param.fvarId.name).Nodup ∧
          (∀ param value, (param, value) ∈ d.params.toList.zip values →
            refType param.type = none → ∀ address, value ≠ .heap address) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P
        primitives.call Source.Model.enter Source.Model.leave function values state state' result →
      Q function values state state' result :=
  OwningCall.closedTree (fits := fun _ => []) hprim hprimQ hdecl
    (fun R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec => by
      obtain ⟨R', signs, names, vars, fuel, ctx, out, jumps, hrun, htree, hno, hsigns, hcheck,
        hrest⟩ := hbody R hsub hR d hd body hval values hpre state bound result final hinv hbind
          hexec
      exact ⟨R', signs, names, vars, fuel, ctx, out, _, jumps, hrun, htree, hno, hsigns,
        fun _ _ _ _ => ctorsAt_nil _ _, hcheck, startsFrom_paramState _ _, hrest⟩)
    function values hpre

/-- `OwningCall.closedChecked` for a program that the checker accepts with no assumed parameter
constructor (`Ownership.check P W`), for every program: the default of `hctors`
(`AssumedCtors.lookup_nil`). -/
example {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W = true)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map fun param => param.fvarId.name).Nodup)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (hdecl : ∀ d ∈ P.decls, ∀ values,
      owned d.name values = ((d.params.toList.map (·.borrow)).zip values).filterMap
          (fun entry => if entry.1 then none else some entry.2) ∧
      borrowed d.name values = (d.params.toList.zip values).filterMap
          (fun entry => if entry.1.borrow then some entry.2 else none))
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values → inv function values state →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ∀ state bound result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives))) (names : List Name)
          (vars : List FVarId) (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          FinalTree { primitives with call := R' } (closedCounted P.decls primitives')
            (signature { program := P, witness := W, entries := [] }) (fun _ => []) false names vars
            body ∧
          FieldSetsFresh [] body ∧
          (∀ entry ∈ paramState d.params.toList, entry.1.name ∈ names) ∧
          (∀ x ∈ vars, takesTokenAt (paramState d.params.toList) x = true) ∧
          (∀ x ∈ vars, ∃ value, bound.read x = some value ∧ value.IsObject ∧
            ∀ payload, value = .tagged payload →
              ((paramState d.params.toList).get? x).any (!·.definite)) ∧
          LetsHold LetTyped body ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          (∀ param value, (param, value) ∈ d.params.toList.zip values →
            refType param.type = none → ∀ address, value ≠ .heap address) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives))
        P.decls primitives.call Source.Model.enter Source.Model.leave function values state state'
        result →
      Q function values state state' result :=
  OwningCall.closedChecked hcheck hnames hprim hprimQ hdecl hbody function values hpre

/-- `OwningCall.closedCheckedCtors` at no assumed constructor, for every program, from the
premises of `OwningCall.closedChecked` at `Ownership.check P W`: there it asks for the trees at
`fits = fun _ => []`, and the condition `CtorsAt []` of the calls always holds. -/
example {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W = true)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map fun param => param.fvarId.name).Nodup)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (hdecl : ∀ d ∈ P.decls, ∀ values,
      owned d.name values = ((d.params.toList.map (·.borrow)).zip values).filterMap
          (fun entry => if entry.1 then none else some entry.2) ∧
      borrowed d.name values = (d.params.toList.zip values).filterMap
          (fun entry => if entry.1.borrow then some entry.2 else none))
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values → inv function values state →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ∀ state bound result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives))) (names : List Name)
          (vars : List FVarId) (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          FinalTree { primitives with call := R' } (closedCounted P.decls primitives')
            (signature { program := P, witness := W, entries := [] }) (fun _ => []) false names vars
            body ∧
          FieldSetsFresh [] body ∧
          (∀ entry ∈ paramState d.params.toList, entry.1.name ∈ names) ∧
          (∀ x ∈ vars, takesTokenAt (paramState d.params.toList) x = true) ∧
          (∀ x ∈ vars, ∃ value, bound.read x = some value ∧ value.IsObject ∧
            ∀ payload, value = .tagged payload →
              ((paramState d.params.toList).get? x).any (!·.definite)) ∧
          LetsHold LetTyped body ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          (∀ param value, (param, value) ∈ d.params.toList.zip values →
            refType param.type = none → ∀ address, value ≠ .heap address) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values) :
    OwningCall { primitives with
        call := fun function values state state' result =>
          (inv function values state ∧ CtorsAt (([].lookup function).getD []) state values) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      inv function values state ∧ CtorsAt (([].lookup function).getD []) state values →
      Source.closedCall (rt := ghostRC (model primitives))
        P.decls primitives.call Source.Model.enter Source.Model.leave function values state state'
        result →
      Q function values state state' result :=
  OwningCall.closedCheckedCtors (ctors := []) hcheck hnames hprim hprimQ hdecl
    (fun R hsub hR d hd body hval values hpre state bound result final hinv _ hbind hexec =>
      hbody R hsub (fun _ _ _ _ _ h hpre hinv => hR _ _ _ _ _ h hpre hinv (ctorsAt_nil _ _)) d hd
        body hval values hpre state bound result final hinv hbind hexec)
    function values hpre

/-- The premise `hctors` of `OwningCall.closedChecked` from `CtorsFit`, for every program whose
parameters have distinct names, every precondition and every primitive set. -/
example {primitives : Primitives} {P : Source.Program}
    {ctors : List (Name × List (Option CtorInfo))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop} (hfit : CtorsFit P ctors inv)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map fun param => param.fvarId.name).Nodup) :
    ∀ d ∈ P.decls, ∀ values state bound, pre d.name values → inv d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      AssumedCtors d.params.toList ((ctors.lookup d.name).getD []) bound bound :=
  fun d hd _ _ _ _ hinv hbind => AssumedCtors.ofBind hfit hd (hnames d hd) hinv hbind

/-- With no assumed constructor `CtorsFit` holds, so `AssumedCtors.ofBind` gives the premise
`hctors` of `OwningCall.closedChecked` at `ctors = []` for every condition `inv`. -/
example (P : Source.Program) (inv : Name → List Runtime.Value → Runtime.State → Prop) :
    CtorsFit P [] inv :=
  ctorsFit_nil P inv

/-- `OwningCall.closedShaped` for a program that the checker accepts with no assumed parameter
constructor (`Ownership.check P W`), for every program: the default of `hctors`
(`AssumedCtors.lookup_nil`), and at `fits = fun _ => []` a call condition without `CtorsAt`. -/
example {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hobject : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values state state' result, Q function values state state' result →
      if scalar function then ∀ address, result ≠ .heap address
      else result.IsObject ∧ ∀ payload, result = .tagged payload → tagged function = true)
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values → inv function values state →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ∀ state bound result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives)))
          (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          (∀ function values state state' result, R' function values state state' result →
            R function values state state' result ∧ ∀ flags,
              signature { program := P, witness := W, entries := [] } function = some flags →
              calls function = none → pre function values ∧ inv function values state) ∧
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          (∀ x ∈ pending d, ∃ value, bound.read x = some value ∧ value.IsObject ∧
            ∀ payload, value = .tagged payload →
              ((paramState d.params.toList).get? x).any (!·.definite)) ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          (∀ param value, (param, value) ∈ d.params.toList.zip values →
            refType param.type = none → ∀ address, value ≠ .heap address) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives))
        P.decls primitives.call Source.Model.enter Source.Model.leave function values state state'
        result →
      Q function values state state' result :=
  OwningCall.closedShaped (fits := fun _ => []) hcheck hnodup hnames hshape htakes hlets hcalls
    hclass hprim hprimQ howned hborrowed hobject
    (fun R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec =>
      (hbody R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec).imp
        fun _ ⟨jumps, hR', hrest⟩ => ⟨jumps, fun _ _ _ _ _ h => ⟨(hR' _ _ _ _ _ h).1,
          fun flags hsign hnone _ => (hR' _ _ _ _ _ h).2 flags hsign hnone⟩, hrest⟩)
    function values hpre

/-- `OwningCall.closedTyped` for a program that the checker accepts with no assumed parameter
constructor (`Ownership.check P W`), for every program: the default of `hctors`
(`AssumedCtors.lookup_nil`), and at `fits = fun _ => []` a call condition without `CtorsAt`. -/
example {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hobject : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values state state' result, Q function values state state' result →
      if scalar function then ∀ address, result ≠ .heap address
      else result.IsObject ∧ ∀ payload, result = .tagged payload → tagged function = true)
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values →
        (∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) →
        inv function values state →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ArgsTyped d.params.toList values → ∀ state bound result final, inv d.name values state →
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
                inv function values state) ∧
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives))
        P.decls primitives.call Source.Model.enter Source.Model.leave function values state state'
        result →
      Q function values state state' result :=
  OwningCall.closedTyped (fits := fun _ => []) hcheck hnodup hnames hshape htakes hlets hcalls
    hclass hprim hprimQ howned hborrowed hobject
    (fun R hsub hR d hd body hval values hpre hargs state bound result final hinv hbind hexec =>
      (hbody R hsub hR d hd body hval values hpre hargs state bound result final hinv hbind
        hexec).imp fun _ ⟨jumps, hR', hrest⟩ => ⟨jumps, fun _ _ _ _ _ h => ⟨(hR' _ _ _ _ _ h).1,
          fun flags hsign hnone _ => (hR' _ _ _ _ _ h).2 flags hsign hnone⟩, hrest⟩)
    function values hpre htyped

/-- `OwningCall.closedLeaf` for a program that the checker accepts with no assumed parameter
constructor (`Ownership.check P W`), for every program: the default of `hctors`
(`AssumedCtors.lookup_nil`). -/
example {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))}
    (hleaf : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      LetsHold (fun l => ∀ f args, l.value = .fap f args → ∀ d ∈ P.decls, d.name ≠ f) body)
    (himports : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → (∀ d ∈ P.decls, d.name ≠ function) → ∀ values, pre function values)
    (hcheck : Ownership.check P W = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hobject : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values state state' result, Q function values state state' result →
      if scalar function then ∀ address, result ≠ .heap address
      else result.IsObject ∧ ∀ payload, result = .tagged payload → tagged function = true)
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values →
        (∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ArgsTyped d.params.toList values → ∀ state bound result final,
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ jumps : FVarId → List (Arg .impure) → Runtime.State → Prop,
          CasesFit (ghostRC (model { primitives with call := R })) AltValue jumps bound body ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, Source.closedCall (rt := ghostRC (model primitives)) P.decls
        primitives.call Source.Model.enter Source.Model.leave function values state state' result →
      Q function values state state' result :=
  OwningCall.closedLeaf hleaf himports hcheck hnodup hnames hshape htakes hlets hcalls hclass hprim
    hprimQ howned hborrowed hobject hbody function values hpre htyped

/-- `CtorAt.of_rel_present` at the cell that `allocateConstructor` allocates for `info`, for every
state, parameter and field list of the constructor's size, with the state related to itself:
the premises hold together. -/
example (state : Runtime.State) (param : Param .impure) (info : CtorInfo)
    (fields : List Runtime.Value) (hsize : fields.length = info.size) (hisRef : info.isRef = true) :
    CtorAt ((state.write param.fvarId (.heap state.next)).allocateConstructor info fields).1 info
      (.heap state.next) := by
  have hctor := AssumedCtors.allocateConstructor_self (param := param) (state := state) hsize
    param info (by simp) hisRef (.heap state.next) (by
      rw [State.read_allocateConstructor, State.read_write, ite_eq_left rfl]
      all_goals rfl)
  exact CtorAt.of_rel_present (Rel.refl _) hctor fun address h => by
    cases h
    exact Option.isSome_iff_exists.mpr ⟨_, State.allocateConstructor_lookup _ _ _⟩

/-- `Values.ctorAt_logical` at `p` after `cases p` in the alternative of `C` from `ownedP` on
`twoCell`, related to itself: the record of `p` knows `C`, so `.heap 0` is a cell of `C`. -/
example (code : Code .impure) : CtorAt twoCell wrapInfo (.heap 0) :=
  Values.ctorAt_logical (byteOrder := .little) (x := uniqFVarId 1)
    (var := { kind := .owned 1, definite := true, ctor? := some wrapInfo })
    (twoCell_values_cases code) (Rel.refl twoCell) (mem_of_get? rfl) rfl rfl
    (by simp [twoCell, State.read]) fun address h => by
      cases h
      simp [twoCell]

/-- `Values.ctorAt_args` at a call, for every primitive set, whose one argument is `p` after
`cases p` in the alternative of `C` from `ownedP` on `twoCell`, related to itself: the argument
value `.heap 0` is a cell of `C`. -/
example (primitives : Primitives) (code : Code .impure) : CtorAt twoCell wrapInfo (.heap 0) :=
  Values.ctorAt_args (primitives := primitives) (byteOrder := .little)
    (args := [.fvar (uniqFVarId 1)]) (values := [.heap 0])
    (twoCell_values_cases code) (Rel.refl twoCell)
    (.cons (.fvar (show twoCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [twoCell, State.read])) .nil)
    (fun value hmem address h => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      cases h
      simp [twoCell])
    (uniqFVarId 1) { kind := .owned 1, definite := true, ctor? := some wrapInfo } wrapInfo
    (.heap 0) (by simp) (mem_of_get? rfl) rfl rfl

/-- `Values.ctorAt_params` at a call, for every primitive set and parameter, that assumes `C` of
its one parameter and passes `p` after `cases p` in the alternative of `C` from `ownedP` on
`twoCell`, related to itself: the parameter's value `.heap 0` is a cell of `C`. -/
example (primitives : Primitives) (param : Param .impure) (code : Code .impure) :
    CtorAt twoCell wrapInfo (.heap 0) :=
  Values.ctorAt_params (primitives := primitives) (byteOrder := .little)
    (args := [.fvar (uniqFVarId 1)]) (values := [.heap 0]) (ctors := [some wrapInfo])
    (twoCell_values_cases code) (Rel.refl twoCell) (params := [param]) (by simp)
    (.cons (.fvar (show twoCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [twoCell, State.read])) .nil)
    (fun value hmem address h => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      cases h
      simp [twoCell])
    (fun param' info hmem _ => by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq,
        Option.some.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨uniqFVarId 1, { kind := .owned 1, definite := true, ctor? := some wrapInfo },
        by simp, mem_of_get? rfl, rfl⟩)
    param wrapInfo (by simp) rfl (.heap 0) (by simp)

/-- `exists_mem_zip_zip_of_length_eq` for every parameter at a call with the one argument `p`
and the one assumed constructor `C`. -/
example (param : Param .impure) :
    ∃ arg : Arg .impure, (param, arg) ∈ [param].zip [.fvar (uniqFVarId 1)] ∧
      (arg, some wrapInfo) ∈ [Arg.fvar (uniqFVarId 1)].zip [some wrapInfo] :=
  exists_mem_zip_zip_of_length_eq rfl (by simp)

/-- `knownCtors_of_args` for every parameter at a call with the one argument `p`, whose record
knows `C`, and the one assumed constructor `C`. -/
example (param : Param .impure) :
    ∃ x var, (param, Arg.fvar x) ∈ [param].zip [(.fvar (uniqFVarId 1) : Arg .impure)] ∧
      (x, var) ∈ ([(uniqFVarId 1, { kind := .owned 1, definite := true, ctor? := some wrapInfo })] :
        Ownership.State) ∧ var.ctor? = some wrapInfo :=
  knownCtors_of_args (ctors := [some wrapInfo]) rfl
    (fun arg info hmem _ => by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq,
        Option.some.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨uniqFVarId 1, _, rfl, List.mem_singleton_self _, rfl⟩)
    param wrapInfo (by simp) rfl

/-- `Values.ctorAt_params_of_args` at a call in `ghostRC`, for every primitive set and parameter,
that assumes `C` of its one parameter and passes `p` after `cases p` in the alternative of `C` from
`ownedP` on `twoCell`, related to itself: the parameter's value `.heap 0` is a cell of `C`. -/
example (primitives : Primitives) (param : Param .impure) (code : Code .impure) :
    CtorAt twoCell wrapInfo (.heap 0) :=
  Values.ctorAt_params_of_args (primitives := primitives) (byteOrder := .little)
    (args := [.fvar (uniqFVarId 1)]) (values := [.heap 0]) (ctors := [some wrapInfo])
    (twoCell_values_cases code) (Rel.refl twoCell) (params := [param]) (by simp) rfl
    (.cons (.fvar (show twoCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [twoCell, State.read])) .nil)
    (fun value hmem address h => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      cases h
      simp [twoCell])
    (fun arg info hmem _ => by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq,
        Option.some.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨uniqFVarId 1, { kind := .owned 1, definite := true, ctor? := some wrapInfo }, rfl,
        mem_of_get? rfl, rfl⟩)
    param wrapInfo (by simp) rfl (.heap 0) (by simp)

/-- `knownArgs_of_beq` at a call with the one argument `p`, whose record in a one-entry checker
state knows `C`, and the one assumed constructor `C`. -/
example : ∃ x var, (Arg.fvar (uniqFVarId 1) : Arg .impure) = .fvar x ∧
    (x, var) ∈ ([(uniqFVarId 1, { kind := .owned 1, definite := true, ctor? := some wrapInfo })] :
      Ownership.State) ∧ var.ctor? = some wrapInfo :=
  knownArgs_of_beq (args := [.fvar (uniqFVarId 1)]) (ctors := [some wrapInfo])
    (state := [(uniqFVarId 1, { kind := .owned 1, definite := true, ctor? := some wrapInfo })])
    (fun arg info hmem _ => by
      rcases List.mem_cons.mp hmem with hsame | hmem
      · obtain ⟨rfl, hinfo⟩ := Prod.mk.inj hsame
        obtain rfl := Option.some.inj hinfo
        haveI := CtorInfo.lawfulBEq
        exact ⟨uniqFVarId 1, _, rfl, rfl, beq_iff_eq.mpr rfl⟩
      · cases hmem)
    (.fvar (uniqFVarId 1)) wrapInfo List.mem_cons_self rfl

/-- `argsHaveCtors_ctorAt` at a call in `ghostRC`, for every primitive set and parameter, that
assumes `C` of its one parameter and passes `p` after `cases p` in the alternative of `C` from
`ownedP` on `twoCell`, related to itself: `argsHaveCtors` accepts the argument, so the
parameter's value `.heap 0` is a cell of `C`. -/
example (primitives : Primitives) (param : Param .impure) (code : Code .impure) :
    CtorAt twoCell wrapInfo (.heap 0) :=
  argsHaveCtors_ctorAt (primitives := primitives) (byteOrder := .little)
    (args := [.fvar (uniqFVarId 1)]) (values := [.heap 0]) (ctors := [some wrapInfo])
    (twoCell_values_cases code) (Rel.refl twoCell) (params := [param]) (by simp) rfl
    (.cons (.fvar (show twoCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [twoCell, State.read])) .nil)
    (fun value hmem address h => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      cases h
      simp [twoCell])
    rfl param wrapInfo (by simp) rfl (.heap 0) (by simp)

/-- `argsHaveCtors` rejects the argument `p` of `ownedP` for a parameter assumed to hold `C`: the
record of `p` knows no constructor. -/
example : argsHaveCtors ownedP [.fvar (uniqFVarId 1)] [some wrapInfo] = false := rfl

/-- A context of a program without declarations whose witness imports `g` with one owned
parameter, checking `C` at the calls of `g`. -/
def ctorCallCtx : Ownership.Ctx :=
  { program := { decls := [], prims := [] }, witness := { imports := [(`g, [false])] },
    entries := [], calls := [(`g, [some wrapInfo])] }

/-- `let s := g p` of type `obj`, with `s = _uniq.3`. -/
def callGP : LetDecl .impure :=
  { fvarId := uniqFVarId 3, binderName := `s, type := .const `obj [],
    value := .fap `g #[.fvar (uniqFVarId 1)] }

/-- `letValue_ctorAt` at `let s := g p` in `ctorCallCtx`, for every primitive set and parameter
of `g`, after `cases p` in the alternative of `C` from `ownedP` on `twoCell`, related to itself:
the walk accepts the call, so the value `.heap 0` of the parameter is a cell of `C`. -/
example (primitives : Primitives) (param : Param .impure) (code : Code .impure) :
    CtorAt twoCell wrapInfo (.heap 0) :=
  letValue_ctorAt (primitives := primitives) (byteOrder := .little) (ctx := ctorCallCtx)
    (state := Ownership.refineAlt ownedP (uniqFVarId 1) (.ctorAlt wrapInfo code))
    (decl := callGP) (values := [.heap 0]) rfl rfl rfl rfl
    (twoCell_values_cases code) (Rel.refl twoCell) (params := [param]) (by simp) rfl
    (.cons (.fvar (show twoCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [twoCell, State.read])) .nil)
    (fun value hmem address h => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      cases h
      simp [twoCell])
    param wrapInfo (by simp [ctorCallCtx]) rfl (.heap 0) (by simp)

/-- The walk rejects `let s := g p` from `ownedP` in `ctorCallCtx` with `Rule.argCtorUnknown`: the
record of `p` knows no constructor. -/
example : letValue ctorCallCtx ownedP callGP = .error .argCtorUnknown := rfl

/-- `argsHaveCtors_ctorsAt` at the call of `argsHaveCtors_ctorAt`'s example, for every primitive
set: the value `.heap 0` of the argument `p` is a cell of `C`, by position. -/
example (primitives : Primitives) (code : Code .impure) :
    CtorsAt [some wrapInfo] twoCell [.heap 0] :=
  argsHaveCtors_ctorsAt (primitives := primitives) (byteOrder := .little)
    (args := [.fvar (uniqFVarId 1)]) (twoCell_values_cases code) (Rel.refl twoCell)
    (.cons (.fvar (show twoCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [twoCell, State.read])) .nil)
    (fun value hmem address h => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      cases h
      simp [twoCell])
    rfl

/-- `letValue_ctorsAt` at `let s := g p` in `ctorCallCtx`, for every primitive set: the walk
accepts the call, so the value `.heap 0` of `p` is a cell of `C`, by position against the
constructors that `ctorCallCtx` checks at the calls of `g`: the condition under which
`FinalTree.owningCall` at `fits := fun f => (ctorCallCtx.calls.lookup f).getD []` asks the contract
of `g`. -/
example (primitives : Primitives) (code : Code .impure) :
    CtorsAt ((ctorCallCtx.calls.lookup `g).getD []) twoCell [.heap 0] :=
  letValue_ctorsAt (primitives := primitives) (byteOrder := .little) (ctx := ctorCallCtx)
    (state := Ownership.refineAlt ownedP (uniqFVarId 1) (.ctorAlt wrapInfo code))
    (decl := callGP) rfl rfl rfl rfl (twoCell_values_cases code) (Rel.refl twoCell)
    (.cons (.fvar (show twoCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [twoCell, State.read])) .nil)
    (fun value hmem address h => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      cases h
      simp [twoCell])

/-- The premise of `Tracks.lift_finalTree` on `fits` holds, for every context, at the constructors
that the context checks at the calls (and at `fits := fun _ => []`, `ctorsAt_nil`). -/
example (ctx : Ownership.Ctx) :
    ∀ function now values, CtorsAt ((ctx.calls.lookup function).getD []) now values →
      CtorsAt ((fun f => (ctx.calls.lookup f).getD []) function) now values :=
  fun _ _ _ h => h

/-- `CtorsFit.ofCtorsAt` at a program of one declaration `g` with one parameter, for every
parameter and body, with `C` assumed of the parameter of `g`: the calls of `g` whose values are
cells of `C` by position (`CtorsAt`, the condition of `FinalTree.owningCall` at these
constructors) fit. -/
example (param : Param .impure) (code : Code .impure) :
    CtorsFit
      { decls :=
          [{ name := `g, levelParams := [], type := .const `obj [], params := #[param],
             value := .code code, inlineAttr? := none }],
        prims := [] }
      [(`g, [some wrapInfo])]
      (fun f values state => CtorsAt (([(`g, [some wrapInfo])].lookup f).getD []) state values) :=
  CtorsFit.ofCtorsAt (by simp) (fun _ _ _ _ h => h)

end CertiLeanTest.Ownership.TreeValues
