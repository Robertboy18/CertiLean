/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Apply
public import CertiLean.Source.Ownership.AssumeCalls
public import CertiLean.Source.Ownership.NoSwitch
public import CertiLean.Source.Ownership.TreeFacts

import all Lean.Compiler.LCNF.Basic

/-!
# The tree lift with the value invariant

`Tracks.lift_finalTree`: for every program, a `FinalTree` code that the checker accepts in check
mode from a state with `Tracks` lifts each logical run to a counted run (`Lifted`), as
`Holds.lift_finalTree` does from `Holds`, and keeps `Values` through every node. For a tree without
jumps whose field sets store into fresh variables (`FieldSetsFresh`), the counted run, when it
returns, grows every state that the counted state grows from and whose `next` the objects of the
fresh variables lie from on (`FreshAbove`), and ends with present children (`GrowsTo`,
`State.Grows.trans` along each step, `State.grows_allocate` and `State.Grows.write` at allocations
and writes, `State.Grows.replaceObject` at field sets). A tree with the flag `jumps = true` may end
in a jump `jmp k args` (`FinalTree.jump`) to a join point of the checker's context and has no `jp`
of its own; such a tree lifts under `JumpsReady` (`JoinsLift` of the context for a lift without
the token, and the facts of each jump that `JoinsLift.lift_jump` takes), which every node keeps
(`JumpsReady.push` at a `let`, with `keys_letValue`, and `JumpsReady.congr` elsewhere), and whose
jump step is `JumpsReady.lift_jump`;
under `JumpsReady true` (`JoinLiftsOwned` for every join point of the context) the jump step
`JumpsReady.lift_jumpOwned` keeps the token of a returned value, and, with `grows = true`
(join points whose bodies grow their start states), the jump step grows its start state too, so a
tree with jumps whose field sets store into fresh variables also grows as above. A tree without
jumps
(`jumps = false`) also keeps the token of the value it returns: its lift is
`LiftedOwned true`, from `Tracks.lift_finalReturned` at the leaves (`LiftedOwned.append` where a
node drops tokens). A tree may also call functions that consume their owned arguments, free objects
or change counts, under the callee's contract from the caller state `OwningCallFrom`
(`FinalTree.owningCall`, with the borrow flags `signs` of the tree); the lift takes the premise
that these are the checker's flags (`signature`), and the call step consumes the owned arguments
as `Tracks.check_owningCall` does.
Such a callee may free an object that a dead local still names, so a tree does not keep the
presence of every local (`ObjectsPresent`, a premise only where `jumps = true` and the jump step is
`JumpsReady.lift_jump`, which needs it, not `JumpsReady.lift_jumpOwned`: there `signs` is `none`, so
the tree has no such call); every node
keeps `Backed` instead (the value of every borrowed variable, token and flag descends from a value
of the frame or a persistent value, or, for a borrowed variable, from the value of one of its
backers: `Backed.letValue` at each `let`, with `Tracks.derivedBacks` for a borrowed `Array` access
under `DerivedCall`), and `Backed.alivePresent` with `ChildrenPresent` gives the presence of the
objects of the alive variables that each step reads. Its other premises beyond those of
`Holds.lift_finalTree` are facts of well-typed code that the checker does not check:

* `LetsHold LetTyped code`: a constructor `let` has as many arguments as fields and an object
  projection has a reference type.
* `CasesFit (ghostRC (model primitives)) AltValue jumps logical code`: at each `cases` the
  logical run reaches, the scrutinee's value has the representation of the alternative its tag
  selects (`AltValue`: a cell with the layout of the constructor, or no heap reference for a
  constructor without fields). The checker's `refineAlt` assumes this; the run alone does not
  give it (`tests/CertiLeanTest/Ownership/CasesKnown.lean` has a cell whose tag selects an
  alternative of another layout).

`checkCodeWithFuel_inc_checked` (`TreeFacts.lean`): an accepted `inc x` is checked unless the
record of `x` is definite. The pending variables `vars` of a tree read objects (`Value.IsObject`): heap references,
or tagged scalars whose record is not definite (a `tobj` variable may hold a boxed scalar), so
every `inc` of one is checked and is the counted step `Increment.taggedChecked`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

variable {rt : RuntimeModel} {fit : rt.State → Alt .impure → rt.Value → Prop}

/-- For every program: a `FinalTree` code that the checker accepts in check mode, from a checker
state with `Tracks` (no reuse cells) in which no flag has its token (`NoSwitch`), lifts each
logical run to a counted run with the concrete reference effects (`Lifted`; for a tree without
jumps, `jumping = false`, with the returned value
among the tokens at the end, `LiftedOwned true`, from `Tracks.lift_finalReturned` at the
leaves), when every `let` of the code is typed (`LetsHold LetTyped`) and the run selects at each
`cases` an alternative whose representation the scrutinee's value has (`CasesFit` with `AltValue`),
and, for a tree with jumps (`jumping = true`), the context of its join points is ready
(`JumpsReady owned`; with `owned = true`, whose join points lift with the token of a returned
value, also the tree's lift keeps that token, `LiftedOwned true`), and the borrow flags `signs`
of the calls under `OwningCallFrom` are the checker's (`signature`), and the constructors
`fits f` of the arguments under which a call of `f` asks its contract follow from those that the
checker checks at the calls of `f` (`Ctx.calls`, by position, `CtorsAt`; this holds for every
context at `fits = fun _ => []`): at the call the checker's `argsHaveCtors` gives them
(`letValue_ctorsAt`). It is `Holds.lift_finalTree` with
`Tracks` for `Holds`, the jump case and the cases of a call under `OwningCallFrom` and of a closure
application under `OwningApply`: the run keeps the
value invariant `Values`, which the jump step `JoinsLift.lift_jump` and the consumption of the owned
arguments of a call need, and `Backed`, which with `ChildrenPresent` gives `AlivePresent`: the
objects of the variables that the checker considers alive are present at every node, also after a
call under `OwningCallFrom` that frees objects. Only a tree with jumps (`jumping = true`) whose join
points lift without the token (`owned = false`), which has no such call (`signs` is `none`, the
premise `hcalls`), needs every local to hold
a present object (`ObjectsPresent`), for the jump step `JumpsReady.lift_jump`. For a tree without
jumps, or with jumps under `JumpsReady true` with `grows = true` (join points whose bodies grow
their start states, `JumpsReady.lift_jumpOwned`), whose field sets store into fresh variables
(`FieldSetsFresh fresh`, which ends a path at a jump), the counted
run, when it returns, grows every state `start` that `counted` grows from, when the variables of
`fresh` have names among `names` and read objects from `start.next` on (`FreshAbove`), and ends with
present children (`GrowsTo`: `Holds.exec_final` and the jump step at the leaves,
`State.Grows.trans` along the steps,
which write locals, allocate, change counts, call under the callee's contract, or store into a new
object, `State.Grows.replaceObject`); at `fresh = []` and `start = counted` it grows `counted`. The
pending variables `vars` take tokens and read objects: a heap reference, or a tagged scalar whose
record is not definite, so that the checker accepts an `inc` of it only checked. -/
theorem Tracks.lift_finalTree {primitives primitives' : Primitives}
    {signs : Name → Option (List Bool)} {fits : Name → List (Option CtorInfo)} {joins : JoinEnv}
    {objects : Join → List FVarId} {jumping owned grows : Bool} {names : List Name}
    {vars : List FVarId} {code : Code .impure}
    (htree : FinalTree primitives primitives' signs fits jumping names vars code)
    (hcalls : jumping = true ∧ owned = false → ∀ function, signs function = none) :
    ∀ {logical : Runtime.State} {result : ExecResult (ghostRC (model primitives))}
      {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {out : Out}
      {frame : List Runtime.Value} {counted : Runtime.State}
      {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ function flags, signs function = some flags → signature ctx function = some flags) →
      (∀ function now values, CtorsAt ((ctx.calls.lookup function).getD []) now values →
        CtorsAt (fits function) now values) →
      (jumping = true →
        JumpsReady owned primitives primitives' objects joins ctx names state jumps grows) →
      Exec (ghostRC (model primitives)) joins logical code result →
      LetsHold LetTyped code →
      CasesFit (ghostRC (model primitives)) AltValue jumps logical code →
      Tracks primitives.byteOrder state frame [] logical counted →
      checkCodeWithFuel fuel ctx state code = .ok out →
      (∀ entry ∈ state, entry.1.name ∈ names) →
      NoSwitch state →
      (∀ x ∈ vars, takesTokenAt state x = true) →
      (∀ x ∈ vars, ∃ value, logical.read x = some value ∧ value.IsObject ∧
        ∀ payload, value = .tagged payload → (state.get? x).any (!·.definite)) →
      (jumping = true ∧ owned = false → ObjectsPresent counted) →
      Backed state frame logical counted →
      ChildrenPresent counted →
      ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted code resultC ∧
        LiftedOwned (!jumping || owned) frame result resultC ∧
        (jumping = false ∨ owned = true ∧ grows = true →
          ∀ {fresh : List FVarId}, FieldSetsFresh fresh code →
          ∀ {start : Runtime.State}, start.HeapBelowNext → start.Grows counted →
          FreshAbove start names logical fresh → GrowsTo start resultC) := by
  induction htree generalizing joins with
  | final hfinal hpending =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits _ hexec htyped hfit h
          hcheck _ _ htakes hvars _ _ hchildren
      obtain ⟨resultC, hrun, hlifted⟩ := Tracks.lift_finalReturned hfinal hexec h hcheck
        (fun x hx => htakes x (hpending x hx))
        (fun x hx => (hvars x (hpending x hx)).elim fun _ h => ⟨_, h.1, h.2.1⟩)
        (fun x hx payload hread => (hvars x (hpending x hx)).elim fun _ h' => by
          rw [h'.1] at hread
          cases hread
          exact h'.2.2 payload rfl) hchildren
      refine ⟨resultC, hrun, hlifted.weaken,
        fun _ _ _ _ hbelow hstart _ value countedFinal hresult => ?_⟩
      subst hresult
      have hgrows := Holds.exec_final hfinal h.toHolds hcheck
        (fun x hx => htakes x (hpending x hx))
        (fun x hx => (hvars x (hpending x hx)).elim fun _ h => ⟨_, h.1, h.2.1⟩) hchildren hrun
      exact ⟨State.Grows.trans hbelow hstart hgrows.1, hgrows.2⟩
  | @objectProjection names vars decl index object next hdecl hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hap := hbacked.alivePresent h hchildren
      obtain ⟨_, value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      rw [hdecl] at hvalue
      obtain ⟨objectValue, hobject, hprojection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp hvalue
      obtain ⟨address, rfl⟩ : ∃ address, objectValue = .heap address := by
        cases hprojection
        exact ⟨_, rfl⟩
      have hcountedObject := (h.rel.read _).trans hobject
      obtain ⟨hcounted, rfl⟩ := h.rel.objectProjection hprojection
        (fun address heq => hap _ (alive_of_letValue_object hlet (.inl ⟨_, hdecl⟩)) _
          (heq ▸ hcountedObject))
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨definite, htype⟩ : ∃ definite, refType decl.type = some definite := by
        simp only [LetsHold] at htyped
        exact Option.isSome_iff_exists.mp (htyped.1.2 _ _ _ hdecl)
      have hv := h.values.objectProjection h.below hdecl htype hlet hfresh' hobject hcounted
      have h' := h.objectProjection hdecl hlet hfresh' value
      obtain ⟨parent, var, -, hget, rfl⟩ := letValue_of_objectProjection_kind hdecl hlet
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', hv⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · refine List.mem_cons_of_mem _ ?_
            rcases mem_set hmem with hmem | rfl
            · exact hnames entry hmem
            · obtain ⟨entry, hfind, -⟩ := Option.map_eq_some_iff.mp hget
              have hb : (entry.1 == object) = true := by
                have := List.find?_some hfind
                simpa using this
              have hkey : entry.1 = object := (fvarId_beq_iff _ _).mp hb
              rw [← hkey]
              exact hnames entry (List.mem_of_find?_eq_some hfind))
        (hflags.letValue hlet)
        (fun x hx => by
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          unfold takesTokenAt
          rw [get?_cons, hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have := takesTokenAt_set (var := parent) (var' := { parent with definite := true }) rfl
            h.nodup
            hget x
          unfold takesTokenAt at this
          rw [this]
          exact htakes x hx)
        (fun x hx => by
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId value).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            by_cases hparent : object = x
            · subst hparent
              cases hobject.symm.trans hread
              cases hv
            · rw [get?_set_of_ne _ hparent]
              exact htagged payload hv)
        (fun hj => ((hpresent hj).write decl.fvarId (by
          cases hcounted with
          | constructor hlookup hpayload hfield =>
              intro address heq
              subst heq
              exact (hpresent hj).fields _ _ _ _ _ hlookup hpayload _ (List.mem_of_getElem? hfield))))
        (Backed.letValue hbacked h.nodup hlet hfresh' rfl (.of_heap rfl rfl)
          (fun _ _ hd _ => by
            rw [hdecl] at hd
            cases hd
            exact ⟨_, hobject, (Descends.objectProjection h.below hcounted).keep (.of_heap rfl rfl)⟩)
          (fun _ _ _ hd => nomatch hdecl.symm.trans hd) (fun _ _ hd => nomatch hdecl.symm.trans hd))
        (hchildren.write decl.fvarId value)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.Grows.refl _).write _ _))
          (hfr.next hfresh rfl fun _ _ h => nomatch hdecl.symm.trans h)⟩
      rw [hdecl]
      exact (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr ⟨_, hcountedObject,
        hcounted⟩
  | @cases names vars cs halts ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨_, _, _, hdiscr, htag, hselect, hbody⟩ := (Exec.cases_iff _ _ _ _ _).mp hexec
      obtain ⟨alt, hmem, rfl, hcidx⟩ := selectAlt?_alt hselect
      obtain ⟨hfitAlt, hfitAlts⟩ := CasesFit.cases hfit
      obtain ⟨out', hcheck'⟩ := checkCodeWithFuel_cases hcheck (hflags.plain hcheck) alt hmem
      have hcode : altCode alt = alt.getCode := by
        cases alt with
        | ctorAlt => rfl
        | default => rfl
        | alt _ _ _ h => nomatch h
      rw [hcode] at hcheck'
      have hap := hbacked.alivePresent h hchildren
      have hcountedDiscr := (h.rel.read _).trans hdiscr
      have htag' := (h.rel.caseTag?_eq (fun address heq =>
        hap _ (alive_of_check_cases hcheck) _ (heq ▸ hcountedDiscr))).trans
          (Runtime.Value.caseTag?_of_readTag? htag)
      obtain ⟨resultC, hrun, hlifted, hgrow⟩ := ih alt hmem hsigns hfits
          (fun hj => (hready hj).congr (keys_refineAlt state cs.discr alt)) hbody
          (LetsHold.cases htyped alt (Array.mem_toList_iff.mp hmem))
        (hfitAlts alt hmem) ⟨h.cases cs.discr alt, h.values.cases cs.discr alt fun value hread => by
          obtain rfl : _ = value := Option.some.inj (hdiscr.symm.trans hread)
          exact AltValue.rel h.rel (hfitAlt alt hmem _ _ hdiscr htag hselect hcidx)⟩ hcheck'
        (fun entry hmem' => by
          have hkey : entry.1 ∈ (refineAlt state cs.discr alt).map (·.1) :=
            List.mem_map.mpr ⟨entry, hmem', rfl⟩
          rw [keys_refineAlt] at hkey
          obtain ⟨entry', hentry', hx⟩ := List.mem_map.mp hkey
          rw [← hx]
          exact hnames entry' hentry')
        (hflags.refineAlt cs.discr alt)
        (takesTokenAt_refineAlt h.nodup cs.discr alt htakes)
        (fun x hx => by
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x (mem_of_mem_keptVars hx)
          refine ⟨found, hread, hfound, fun payload hv => ?_⟩
          by_cases hne : cs.discr = x
          · subst hne
            obtain rfl : _ = found := Option.some.inj (hdiscr.symm.trans hread)
            subst hv
            have hfitv := hfitAlt alt hmem _ _ hdiscr htag hselect hcidx
            cases alt with
            | ctorAlt info code _ =>
                by_cases hisRef : info.isRef = true
                · simp only [AltValue, hisRef, ↓reduceIte] at hfitv
                  obtain ⟨_, hheap, -⟩ := hfitv
                  cases hheap
                · simp [keptVars, hisRef] at hx
            | default => exact htagged _ rfl
            | alt _ _ _ h => nomatch h
          · rw [get?_refineAlt_of_ne alt hne]
            exact htagged payload hv) hpresent
        (hbacked.refineAlt h.nodup cs.discr alt) hchildren
      exact ⟨resultC, .cases hcountedDiscr
        (Runtime.Primitives.withConcreteReferenceEffects_tag htag') hselect hrun, hlifted,
        fun hj _ hfs _ hbelow hstart hfr =>
          hgrow hj (by cases hfs with | cases halts => exact halts alt hmem) hbelow hstart hfr⟩
  | @letScalar names vars decl next hdecl htype hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hap := hbacked.alivePresent h hchildren
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      have hstep : ∀ letValue, decl.value = letValue → ScalarValue primitives primitives' letValue →
          state' = (decl.fvarId, freshVar decl.type) :: state ∧ logical' = logical ∧
            (∀ address, value ≠ .heap address) ∧
            EvalLet (model primitives'.withConcreteReferenceEffects) counted decl.type decl.value
              counted value := by
        intro letValue hletValue hscalar
        rw [hletValue] at hvalue ⊢
        cases hscalar with
        | erased =>
            obtain ⟨rfl, rfl⟩ := (EvalLet.erased_iff _ _ _ _ _).mp hvalue
            exact ⟨letValue_of_lit_or_erased (.inr hletValue) hlet, rfl, (fun _ h => nomatch h),
              .erased⟩
        | literal hlit =>
            obtain ⟨hstate, hheap, hcounted⟩ := hlit _ _ _ hvalue.literal_inv
            exact ⟨letValue_of_lit_or_erased (.inl ⟨_, hletValue⟩) hlet, hstate, hheap,
              .literal (hcounted counted)⟩
        | @unbox object hunbox =>
            obtain ⟨input, hinput, hunboxing⟩ := (EvalLet.unbox_iff _ _ _ _ _ _).mp hvalue
            have hcountedInput := (h.rel.read _).trans hinput
            obtain ⟨hcounted, hstate, hheap⟩ := h.rel.unbox (hunbox.1 _ _ _ _ _ hunboxing)
              (fun address heq => hap _
                (alive_of_letValue_object hlet (.inr (.inr (.inr (.inr hletValue))))) _
                (heq ▸ hcountedInput))
            exact ⟨letValue_of_boxing (.inl hletValue) hlet, hstate, hheap,
              (EvalLet.unbox_iff _ _ _ _ _ _).mpr
                ⟨input, hcountedInput, hunbox.2 _ _ _ _ _ hcounted⟩⟩
      obtain ⟨rfl, rfl, hnotHeap, hstepC⟩ := hstep _ rfl hdecl
      have h' := h.push hfresh' (freshVar_tokens htype) value
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', h.values.push hfresh'
            h.below ⟨fun _ address hv => absurd hv
              (hnotHeap address),
          fun _ _ hfield => by simp [freshVar, htype] at hfield,
          fun _ hctor => by simp [freshVar, htype] at hctor,
          fun _ _ hslot => by simp [freshVar, htype] at hslot⟩⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hnames entry hmem))
        (hflags.letValue hlet)
        (fun x hx => by
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := htakes x hx
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            first
              | exact htagged payload hv
              | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => ((hpresent hj).write decl.fvarId fun address h => absurd h (hnotHeap address)))
        (hbacked.cons hfresh' (.of_heap rfl rfl) (by first | trivial | exact KindBacked.fresh))
        (hchildren.write decl.fvarId _)
      exact ⟨resultC, .letStep hstepC hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.Grows.refl _).write _ _))
          (hfr.next hfresh rfl fun _ _ h => by rw [h] at hdecl; nomatch hdecl)⟩
  | @increment names vars x count check next hx hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨value, logical', hvalue, hinc, hrun⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue hinc
      have hsame : logical' = logical := hinc
      rw [hsame] at hrun hfit'
      obtain ⟨found, hheap, hfound, htagged⟩ := hvars x hx
      have hcountedValue := (h.rel.read x).trans hheap
      obtain ⟨counted', hstep⟩ :
          ∃ counted', Increment found count check false counted counted' := by
        cases found with
        | heap address =>
            exact Increment.exists_of_heap_isSome
              (hbacked.alivePresent h hchildren _ (alive_of_check_increment hcheck (htakes x hx)) _
                hcountedValue) count check
        | tagged payload =>
            obtain ⟨var, hget, -⟩ := checkCodeWithFuel_increment_kind hcheck
            have hdefinite := htagged payload rfl
            rw [hget] at hdefinite
            rcases checkCodeWithFuel_inc_checked hget hcheck with hchecked | hdef
            · subst hchecked
              exact ⟨_, .taggedChecked _ _ _⟩
            · simp [hdef] at hdefinite
        | scalar _ => exact hfound.elim
      have hvalue' : logical.read x = some value := hvalue
      rw [hheap] at hvalue'
      cases Option.some.inj hvalue'
      obtain ⟨var, hget, ⟨kind', -, htake, htokens, hbackers, hcheck'⟩ | hcheck'⟩ :=
        checkCodeWithFuel_increment_kind hcheck
      · have hvar : takesToken var.kind = true := by
          have := htakes x hx
          unfold takesTokenAt at this
          rw [hget] at this
          exact this
        have hkind' : ∀ value, KindBacked (state.map (·.1)) frame logical counted var.kind value →
            KindBacked (state.map (·.1)) frame logical counted kind' value := by
          intro value hold
          cases kind' with
          | borrowed backers tokens =>
              obtain ⟨tokens', hold'⟩ := hbackers backers tokens rfl
              rw [hold'] at hold
              exact hold
          | token flag origin size => simp [takesToken] at htake
          | flag => simp [takesToken] at htake
          | _ => trivial
        obtain ⟨resultC, hrunC, hlifted, hgrow⟩ :=
          ih hsigns hfits (fun hj => (hready hj).congr (keys_set _ _ _)) hrun
            (by simpa only [LetsHold] using htyped) hfit'
            ⟨h.increment hget htokens hheap hstep,
          h.values.increment hget htake hstep⟩ hcheck'
          (fun entry hmem => by
            have hkey : entry.1 ∈ (state.set x { var with kind := kind' }).map (·.1) :=
              List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_set] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact hnames entry' hentry')
          (hflags.set (.inl (switchKind_of_takesToken htake)))
          (fun y hy => (takesTokenAt_set (htake.trans hvar.symm) h.nodup hget y).trans
            (htakes y hy))
          (fun y hy => (hvars y hy).imp fun _ ⟨hread, hfound, htagged⟩ =>
            ⟨hread, hfound, fun payload hv =>
              (definite_set hget (by rfl) y).trans (htagged payload hv)⟩)
          (fun hj => (hpresent hj).increment hstep)
          ((hbacked.set (var' := { var with kind := kind' }) h.nodup hget hkind').keep
            (Keeps.retains hstep.retains))
          (hchildren.increment hstep)
        exact ⟨resultC, .increment hcountedValue hstep hrunC, hlifted,
          fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
            (State.Grows.trans hbelow hstart hstep.retains.grows) hfr⟩
      · obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready hrun
          (by simpa only [LetsHold] using htyped) hfit'
          ⟨h.increment_same hstep, h.values.retains hstep.retains⟩ hcheck' hnames
          hflags htakes hvars (fun hj => (hpresent hj).increment hstep)
          (hbacked.keep (Keeps.retains hstep.retains)) (hchildren.increment hstep)
        exact ⟨resultC, .increment hcountedValue hstep hrunC, hlifted,
          fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
            (State.Grows.trans hbelow hstart hstep.retains.grows) hfr⟩

  | @scalarConstructor names vars decl info args next hdecl hinfo hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨_, value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      rw [hdecl] at hvalue
      obtain ⟨values, hargs, halloc⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp hvalue
      have hscalar : info.isScalar = true := by simp [CtorInfo.isScalar, hinfo]
      have halloc' : ConstructorAllocation info values logical _ value := halloc
      unfold ConstructorAllocation at halloc'
      rw [ite_eq_left hscalar] at halloc'
      obtain ⟨rfl, rfl⟩ := halloc'
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hdecl hlet
      rw [ite_eq_right (by simp [hinfo])] at hcheck' hready'
      have h' := (h.consumeArgs hconsume).push (var := { kind := .scalar, ctor? := some info })
        (fresh_consumeArgs hconsume hfresh') rfl (Runtime.Value.tagged info.cidx)
      have htakesM := takesTokenAt_consumeArgs hconsume h.nodup
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', (h.values.consumeArgs
            hconsume).push
        (fresh_consumeArgs hconsume hfresh') h.below ⟨fun _ address hv => (nomatch hv),
          fun _ _ hfield => (by cases hfield), fun _ hctor hisRef => (by cases hctor; simp [hinfo]
              at hisRef),
          fun _ _ hslot => by cases hslot⟩⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (by have h' := hflags.letValue hlet; rwa [ite_eq_right (by simp [hinfo])] at h')
        (fun x hx => by
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := (htakesM x).trans (htakes x hx)
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            first
              | exact htagged payload hv
              | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => ((hpresent hj).write decl.fvarId fun _ h => nomatch h))
        (((hbacked.consumeArgs h.nodup hconsume).mono fun _ hv => List.mem_append_right _ hv).cons
          (var := { kind := .scalar, ctor? := some info }) (value := .tagged info.cidx)
          (fresh_consumeArgs hconsume hfresh') (.of_heap rfl rfl) trivial) (hchildren.write decl.fvarId (.tagged info.cidx))
      refine ⟨resultC, .letStep ?_ hrunC, LiftedOwned.append hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.Grows.refl _).write _ _))
          (hfr.next hfresh rfl fun _ _ h => by cases hdecl.symm.trans h; exact hinfo)⟩
      rw [hdecl]
      refine (EvalLet.constructor_iff _ _ _ _ _ _ _).mpr ⟨values, h.rel.evalArgs hargs, ?_⟩
      show ConstructorAllocation info values counted counted (.tagged info.cidx)
      unfold ConstructorAllocation
      rw [ite_eq_left hscalar]
      exact ⟨rfl, rfl⟩

  | @constructor names vars decl info args next hdecl hinfo htype hargsVars hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      rw [hdecl] at hvalue
      obtain ⟨fields, hargs, halloc⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp hvalue
      have hscalar : info.isScalar = false := by simp [CtorInfo.isScalar, hinfo]
      have halloc' : ConstructorAllocation info fields logical logical' value := halloc
      unfold ConstructorAllocation at halloc'
      rw [ite_eq_right (by simp [hscalar])] at halloc'
      have h1 : logical' = (logical.allocateConstructor info fields).1 := by rw [halloc']
      have h2 : value = (logical.allocateConstructor info fields).2 := by rw [halloc']
      subst h1 h2
      have h3 : (logical.allocateConstructor info fields).2 = .heap counted.next := by
        rw [h.rel.next]
        rfl
      rw [h3] at hrun hfit'
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hap := hbacked.alivePresent h hchildren
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hdecl hlet
      rw [ite_eq_left hinfo] at hcheck' hready'
      obtain ⟨definite, hdefinite⟩ := Option.isSome_iff_exists.mp htype
      have htakesM := takesTokenAt_consumeArgs hconsume h.nodup
      have hfieldsPresent : ∀ value ∈ fields, PresentValue counted value :=
        hap.evalArgs (alive_of_letValue_args hlet (.inl ⟨info, hdecl⟩))
          (h.rel.evalArgs (primitives' := primitives') hargs) fun x hx => by
          obtain ⟨_, hread, hobject, -⟩ := hvars x (hargsVars x hx)
          exact ⟨_, (h.rel.read x).trans hread, hobject⟩
      have h' := ((h.consumeArgs hconsume).replaceFront (fields := fields)
        (fun address _ _ _ _ => ownedAddressCount_le_argTokens address hargs
          fun x hx => htakes x (hargsVars x hx))
        (fun address hmem => hfieldsPresent _ hmem)).allocateConstructor
        (x := decl.fvarId) (var := { freshVar decl.type with definite := true, ctor? := some info })
        (fresh_consumeArgs hconsume hfresh') (by simp [freshVar, hdefinite, Kind.tokens]) info
        List.not_mem_nil (hchildren.heapOwnedCountExcept_next h.below [])
      have hv := h.values.constructor h.below hdecl hinfo htype hlet hfresh' (fields := fields)
        ((EvalArgs.length_eq hargs).trans (Array.length_toList.trans (by
          simp only [LetsHold] at htyped
          exact htyped.1.1 info args hdecl)))
      rw [ite_eq_left hinfo] at hv
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', hv⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (by have h' := hflags.letValue hlet; rwa [ite_eq_left hinfo] at h')
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · unfold takesTokenAt
            rw [get?_cons]
            simp [freshVar, hdefinite, takesToken]
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := (htakesM x).trans (htakes x hx)
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨.heap counted.next, ?_, trivial, fun _ h => nomatch h⟩
            change (State.write _ decl.fvarId _).read decl.fvarId = _
            simp [State.read, State.write]
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · rw [← State.read_allocateConstructor logical info fields x] at hread
            change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            first
              | exact htagged payload hv
              | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => (((hpresent hj).allocate (object := HeapObject.initialConstructor info fields)
          fun _ _ _ hpayload => by
            simp only [HeapObject.initialConstructor] at hpayload
            obtain ⟨rfl, -, -⟩ := hpayload
            exact hfieldsPresent).write decl.fvarId (by
          intro address heq
          cases heq
          exact Option.isSome_iff_exists.mpr
            ⟨_, State.allocateConstructor_lookup counted info fields⟩)))
        (((hbacked.consumeArgs h.nodup hconsume).locals
          (logical' := (logical.allocateConstructor info fields).1) rfl).cons (var := { freshVar decl.type with definite := true, ctor? := some info })
          (value := .heap counted.next)
          (counted' := (counted.allocate (HeapObject.initialConstructor info fields)).1.write decl.fvarId (.heap counted.next))
          (fresh_consumeArgs hconsume hfresh')
          ((Keeps.allocate h.below (HeapObject.initialConstructor info fields)).trans (.of_heap rfl rfl)) KindBacked.fresh)
        ((hchildren.allocateConstructor hfieldsPresent info).write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.grows_allocate _ _).write _ _))
          (hfr.ctor hfresh rfl hdecl hinfo hstart.next_le)⟩
      rw [hdecl]
      refine (EvalLet.constructor_iff _ _ _ _ _ _ _).mpr ⟨fields, h.rel.evalArgs hargs, ?_⟩
      show ConstructorAllocation info fields counted (counted.allocateConstructor info fields).1
        (.heap counted.next)
      unfold ConstructorAllocation
      rw [ite_eq_right (by simp [hscalar])]
      rfl

  | @usizeProjection names vars decl index object next hdecl htype hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hap := hbacked.alivePresent h hchildren
      obtain ⟨_, value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      rw [hdecl] at hvalue
      obtain ⟨objectValue, hobject, hprojection⟩ :=
        (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mp hvalue
      obtain ⟨address, rfl⟩ : ∃ address, objectValue = .heap address := by
        cases hprojection
        exact ⟨_, rfl⟩
      have hcountedObject := (h.rel.read _).trans hobject
      obtain ⟨hcounted, rfl⟩ := h.rel.usizeProjection hprojection
        (fun address heq => hap _ (alive_of_letValue_object hlet (.inr (.inl ⟨_, hdecl⟩))) _
          (heq ▸ hcountedObject))
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      have hv := h.values.usizeProjection h.below hdecl hlet hfresh' hobject hcounted
      obtain ⟨-, rfl⟩ := letValue_of_usizeProjection hdecl hlet
      have h' := h.push (var := { freshVar decl.type with slot? := some (object, .usize index) })
        hfresh' (freshVar_tokens htype) value
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', hv⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hnames entry hmem))
        (hflags.letValue hlet)
        (fun x hx => by
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := htakes x hx
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            first
              | exact htagged payload hv
              | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => ((hpresent hj).write decl.fvarId (by
          cases hcounted
          exact fun _ h => nomatch h)))
        (hbacked.cons hfresh' (.of_heap rfl rfl) (by first | trivial | exact KindBacked.fresh))
        (hchildren.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.Grows.refl _).write _ _))
          (hfr.next hfresh rfl fun _ _ h => nomatch hdecl.symm.trans h)⟩
      rw [hdecl]
      exact (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mpr ⟨_, hcountedObject,
        hcounted⟩

  | @usizeSet names vars x y index next hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨object, value, logical', hobject, hvalue, hset, hrun⟩ :=
        (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ _ hobject hvalue hset
      have hset' : USizeSet object index value logical logical' := hset
      obtain ⟨address, rfl⟩ : ∃ address, object = .heap address := by
        cases hset'
        exact ⟨_, rfl⟩
      have hobjectC := (h.rel.read x).trans hobject
      have hvalueC := (h.rel.read y).trans hvalue
      obtain ⟨counted', hsetC⟩ := h.rel.usizeSet hset'
        (fun address heq => hbacked.alivePresent h hchildren _
          (alive_of_check_set hcheck (.inl ⟨_, rfl⟩)).1 _ (heq ▸ hobjectC))
      have hstore := SameCellStore.usizeSet h.rel hsetC hset'
      have hv := (h.sameCellStore_forgetSlots hstore).values
      cases hstore with
      | @intro cell replacement _ _ _ _ _ references hlookup hpayload hheader hpayload' _ _ =>
      have hsame : replacement.payload.synchronousChildren? =
          cell.payload.synchronousChildren? := by
        simp only [hpayload, hpayload', Payload.synchronousChildren?]
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ :=
        ih hsigns hfits
          (fun hj => (hready hj).congr (state' := state.forgetSlots) (keys_map fun _ _ => rfl))
        hrun (by simpa only [LetsHold] using htyped) hfit'
        ⟨(h.replaceObject hlookup hheader hsame references).forgetSlots, hv⟩
        (checkCodeWithFuel_usizeSet hcheck)
        (fun entry hmem => by
          obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
          exact hnames entry' hmem')
        hflags.forgetSlots
        (fun x hx => (takesTokenAt_forgetSlots x state).trans (htakes x hx))
        (fun x hx => by simpa [get?_forgetSlots, Option.any_map] using hvars x hx)
        (fun hj => ((hpresent hj).replaceObject hlookup hpayload hpayload'))
        (((hbacked.locals rfl).keep (Keeps.replaceObject hlookup hheader hsame)).forgetSlots)
        (hchildren.replaceObject hlookup hsame)
      exact ⟨resultC, .usizeSet hobjectC hvalueC hsetC hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => by
          cases hfs with
          | uset hx hnext =>
            exact hgrow hj hnext hbelow (hstart.replaceObject ((hfr x hx).2 address hobject) _)
              (hfr.locals rfl)⟩
  | @scalarProjection names vars decl index offset object next hdecl htype horder hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hap := hbacked.alivePresent h hchildren
      obtain ⟨_, value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      rw [hdecl] at hvalue
      obtain ⟨objectValue, hobject, hprojection⟩ :=
        (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp hvalue
      obtain ⟨address, rfl⟩ : ∃ address, objectValue = .heap address := by
        cases hprojection
        exact ⟨_, rfl⟩
      have hcountedObject := (h.rel.read _).trans hobject
      obtain ⟨hcounted, rfl⟩ := h.rel.scalarProjection hprojection
        (fun address heq => hap _ (alive_of_letValue_object hlet (.inr (.inr (.inl ⟨_, _, hdecl⟩)))) _
          (heq ▸ hcountedObject))
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      have hv := h.values.scalarProjection h.below hdecl hlet hfresh' hobject hcounted
      obtain ⟨-, rfl⟩ := letValue_of_scalarProjection hdecl hlet
      have h' := h.push (var := { freshVar decl.type with
        slot? := (scalarTypeName? decl.type).map fun type => (object, .scalar index offset type) })
        hfresh' (freshVar_tokens htype) value
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', hv⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hnames entry hmem))
        (hflags.letValue hlet)
        (fun x hx => by
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := htakes x hx
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            first
              | exact htagged payload hv
              | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => ((hpresent hj).write decl.fvarId (by
          cases hcounted
          exact fun _ h => nomatch h)))
        (hbacked.cons hfresh' (.of_heap rfl rfl) (by first | trivial | exact KindBacked.fresh))
        (hchildren.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.Grows.refl _).write _ _))
          (hfr.next hfresh rfl fun _ _ h => nomatch hdecl.symm.trans h)⟩
      rw [hdecl]
      have hcounted' : ScalarProjection primitives'.byteOrder index offset decl.type (.heap address)
          counted counted value := by
        rw [horder]
        exact hcounted
      exact (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mpr ⟨_, hcountedObject,
        hcounted'⟩
  | @scalarSet names vars x y index offset type next horder hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨object, value, logical', hobject, hvalue, hset, hrun⟩ :=
        (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ _ hobject hvalue hset
      have hset' : ScalarSet primitives.byteOrder object index offset value type logical logical' :=
        hset
      obtain ⟨address, rfl⟩ : ∃ address, object = .heap address := by
        cases hset'
        exact ⟨_, rfl⟩
      have hobjectC := (h.rel.read x).trans hobject
      have hvalueC := (h.rel.read y).trans hvalue
      obtain ⟨counted', hsetC⟩ := h.rel.scalarSet hset'
        (fun address heq => hbacked.alivePresent h hchildren _
          (alive_of_check_set hcheck (.inr ⟨_, _, _, rfl⟩)).1 _ (heq ▸ hobjectC))
      have hstore := SameCellStore.scalarSet h.rel hsetC hset'
      have hv := (h.sameCellStore_forgetSlots hstore).values
      cases hstore with
      | @intro cell replacement _ _ _ _ _ references hlookup hpayload hheader hpayload' _ _ =>
      have hsame : replacement.payload.synchronousChildren? =
          cell.payload.synchronousChildren? := by
        simp only [hpayload, hpayload', Payload.synchronousChildren?]
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ :=
        ih hsigns hfits
          (fun hj => (hready hj).congr (state' := state.forgetSlots) (keys_map fun _ _ => rfl))
        hrun (by simpa only [LetsHold] using htyped) hfit'
        ⟨(h.replaceObject hlookup hheader hsame references).forgetSlots, hv⟩
        (checkCodeWithFuel_scalarSet hcheck)
        (fun entry hmem => by
          obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
          exact hnames entry' hmem')
        hflags.forgetSlots
        (fun x hx => (takesTokenAt_forgetSlots x state).trans (htakes x hx))
        (fun x hx => by simpa [get?_forgetSlots, Option.any_map] using hvars x hx)
        (fun hj => ((hpresent hj).replaceObject hlookup hpayload hpayload'))
        (((hbacked.locals rfl).keep (Keeps.replaceObject hlookup hheader hsame)).forgetSlots)
        (hchildren.replaceObject hlookup hsame)
      have hsetC' : ScalarSet primitives'.byteOrder (.heap address) index offset value type counted
          (counted.replaceObject address replacement) := by
        rw [horder]
        exact hsetC
      exact ⟨resultC, .scalarSet hobjectC hvalueC hsetC' hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => by
          cases hfs with
          | sset hx hnext =>
            exact hgrow hj hnext hbelow (hstart.replaceObject ((hfr x hx).2 address hobject) _)
              (hfr.locals rfl)⟩
  | @box names vars decl type object next hdecl htype hbox hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      rw [hdecl] at hvalue
      obtain ⟨input, hinput, hboxing⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).mp hvalue
      have hcountedInput := (h.rel.read _).trans hinput
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain rfl := letValue_of_boxing (.inr ⟨_, hdecl⟩) hlet
      obtain ⟨definite, hdefinite⟩ := Option.isSome_iff_exists.mp htype
      have htokens : (freshVar decl.type).kind.tokens = 1 := by
        simp [freshVar, hdefinite, Kind.tokens]
      have hnames' : ∀ entry ∈ (decl.fvarId, freshVar decl.type) :: state,
          entry.1.name ∈ decl.fvarId.name :: names := fun entry hmem => by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hnames entry hmem)
      have hflags' : NoSwitch ((decl.fvarId, freshVar decl.type) :: state) := hflags.letValue hlet
      have htakes' : ∀ x ∈ vars, takesTokenAt ((decl.fvarId, freshVar decl.type) :: state) x =
          true := fun x hx => by
        have hne : (decl.fvarId == x) = false := by
          cases hb : (decl.fvarId == x)
          · rfl
          · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
              (hvarName x hx)
        have := htakes x hx
        unfold takesTokenAt at this ⊢
        rw [get?_cons, hne]
        simpa using this
      have hstepC : ∀ {counted' : Runtime.State},
          BoxEvaluation primitives.byteOrder type input counted counted' value →
          EvalLet (model primitives'.withConcreteReferenceEffects) counted decl.type decl.value
            counted' value := fun hboxC => by
        rw [hdecl]
        exact (EvalLet.box_iff _ _ _ _ _ _ _).mpr ⟨input, hcountedInput, hbox.2 _ _ _ _ _ hboxC⟩
      rcases h.rel.box (hbox.1 _ _ _ _ _ hboxing) with ⟨rfl, hnotHeap, hboxC⟩ |
        ⟨cell, hcount, hsynchronous, hfields, rfl, rfl, hboxC⟩
      · have h' := (h.append_persistent (extra := [value]) fun _ hmem address heq => by
            rw [List.mem_singleton.mp hmem] at heq
            exact absurd heq (hnotHeap address)).pushFrame (x := decl.fvarId)
          (var := freshVar decl.type) hfresh' (by rw [htokens]; rfl)
        obtain ⟨resultC, hrunC, hlifted, hgrow⟩ :=
          ih hsigns hfits hready' hrun (by simp only [LetsHold] at htyped; exact
            htyped.2) hfit' ⟨h', h.values.pushFresh h.below hfresh' value (.inl htype)⟩
                hcheck' hnames' hflags' htakes'
          (fun x hx => by
            obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
            refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
            · change (State.write _ decl.fvarId _).read x = _
              simpa [State.read, State.write, hvarName x hx] using hread
            · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
              first
                | exact htagged payload hv
                | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
          (fun hj => ((hpresent hj).write decl.fvarId fun address h => absurd h (hnotHeap address)))
          (hbacked.cons hfresh' (.of_heap rfl rfl) (by first | trivial | exact KindBacked.fresh))
          (hchildren.write decl.fvarId _)
        exact ⟨resultC, .letStep (hstepC hboxC) hrunC, hlifted,
          fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
            (State.Grows.trans hbelow hstart ((State.Grows.refl _).write _ _))
            (hfr.next hfresh rfl fun _ _ h => nomatch hdecl.symm.trans h)⟩
      · have h' := h.allocate (fields := []) (x := decl.fvarId) (var := freshVar decl.type) hfresh'
          htokens hcount hsynchronous List.not_mem_nil
          (hchildren.heapOwnedCountExcept_next h.below [])
        obtain ⟨resultC, hrunC, hlifted, hgrow⟩ :=
          ih hsigns hfits hready' hrun (by simp only [LetsHold] at htyped; exact
            htyped.2) hfit' ⟨h', (h.values.allocate h.below cell).pushFresh h'.below hfresh'
                _ (.inl htype)⟩ hcheck' hnames' hflags' htakes'
          (fun x hx => by
            obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
            refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
            · change (State.write _ decl.fvarId _).read x = _
              simpa [State.read, State.write, State.allocate, hvarName x hx] using hread
            · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
              first
                | exact htagged payload hv
                | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
          (fun hj => (((hpresent hj).allocate fun _ _ _ hpayload value hmem => by
              rw [hfields _ _ _ hpayload] at hmem
              cases hmem).write decl.fvarId fun address heq => by
            cases heq
            exact Option.isSome_iff_exists.mpr ⟨_, State.allocate_lookup counted cell⟩))
          ((hbacked.locals rfl).cons hfresh' ((Keeps.allocate h.below cell).trans (.of_heap rfl rfl))
            (by first | trivial | exact KindBacked.fresh))
          ((hchildren.allocate hsynchronous fun _ hmem => nomatch hmem).write decl.fvarId _)
        exact ⟨resultC, .letStep (hstepC hboxC) hrunC, hlifted,
          fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
            (State.Grows.trans hbelow hstart ((State.grows_allocate _ _).write _ _))
            (hfr.next hfresh rfl fun _ _ h => nomatch hdecl.symm.trans h)⟩
  | @partialApplication names vars decl globals function args next hdecl hpap hargsVars hfresh
      hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      rw [hdecl] at hvalue
      obtain ⟨fields, hargs, happlication⟩ := (EvalLet.partialApply_iff _ _ _ _ _ _ _).mp hvalue
      obtain ⟨arity, harity, hlength, hobjects, rfl, rfl⟩ :=
        closurePartialApply_iff.mp (hpap.1 _ _ _ _ _ happlication)
      have hresult : Value.heap logical.next = .heap counted.next := by rw [h.rel.next]
      rw [hresult] at hrun hfit'
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hap := hbacked.alivePresent h hchildren
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨-, middle, hconsume, rfl⟩ := letValue_of_partialApplication hdecl hlet
      have htakesM := takesTokenAt_consumeArgs hconsume h.nodup
      have hfieldsPresent : ∀ value ∈ fields, PresentValue counted value :=
        hap.evalArgs (alive_of_letValue_args hlet (.inr (.inl ⟨function, hdecl⟩)))
          (h.rel.evalArgs (primitives' := primitives') hargs) fun x hx => by
          obtain ⟨_, hread, hobject, -⟩ := hvars x (hargsVars x hx)
          exact ⟨_, (h.rel.read x).trans hread, hobject⟩
      obtain ⟨hreferences, hsynchronous⟩ := initialClosure_counts function arity fields
      have h' := ((h.consumeArgs hconsume).replaceFront (fields := fields)
        (fun address _ _ _ _ => ownedAddressCount_le_argTokens address hargs
          fun x hx => htakes x (hargsVars x hx))
        (fun address hmem => hfieldsPresent _ hmem)).allocate
        (x := decl.fvarId) (var := { kind := .owned 1, definite := true })
        (fresh_consumeArgs hconsume hfresh') rfl hreferences hsynchronous
        List.not_mem_nil (hchildren.heapOwnedCountExcept_next h.below [])
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', ((h.values.consumeArgs
            hconsume).allocate h.below _).push
          (fresh_consumeArgs hconsume hfresh') h'.below ⟨fun hk => (by rcases hk with hk | hk <;>
              cases hk),
            fun _ _ hfield => (by cases hfield), fun _ hctor _ => (by cases hctor),
            fun _ _ hslot => (by cases hslot)⟩⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (hflags.letValue hlet)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · unfold takesTokenAt
            rw [get?_cons]
            simp [takesToken]
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := (htakesM x).trans (htakes x hx)
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨.heap counted.next, ?_, trivial, fun _ h => nomatch h⟩
            change (State.write _ decl.fvarId _).read decl.fvarId = _
            simp [State.read, State.write]
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, State.allocateClosure, State.allocate, hvarName x hx]
              using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            first
              | exact htagged payload hv
              | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => (((hpresent hj).allocate (object := HeapObject.initialClosure function arity fields)
          fun _ _ _ hpayload => by simp [HeapObject.initialClosure] at hpayload).write
          decl.fvarId fun address heq => by
            cases heq
            exact Option.isSome_iff_exists.mpr ⟨_, State.allocate_lookup counted _⟩))
        (((hbacked.consumeArgs h.nodup hconsume).locals
          (logical' := (logical.allocateClosure function arity fields).1) rfl).cons (var := { kind := .owned 1, definite := true })
          (value := .heap counted.next)
          (counted' := (counted.allocate (HeapObject.initialClosure function arity fields)).1.write decl.fvarId (.heap counted.next))
          (fresh_consumeArgs hconsume hfresh')
          ((Keeps.allocate h.below (HeapObject.initialClosure function arity fields)).trans (.of_heap rfl rfl)) trivial)
        ((hchildren.allocate hsynchronous hfieldsPresent).write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.grows_allocate _ _).write _ _))
          (hfr.next hfresh rfl fun _ _ h => nomatch hdecl.symm.trans h)⟩
      rw [hdecl]
      exact (EvalLet.partialApply_iff _ _ _ _ _ _ _).mpr ⟨fields, h.rel.evalArgs hargs,
        hpap.2 _ _ _ _ _ (closurePartialApply_iff.mpr ⟨arity, harity, hlength, hobjects, rfl, rfl⟩)⟩
  | @call names vars decl function args next hdecl hshape hconcrete hderivedCall hpersistent hfresh
      hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨owned, middle, hconsume, var, htokens, -, hfield, hctor, hslot, hkindShape, rfl⟩
          :=
        letValue_of_fap hdecl hshape hlet
      have htakesM := takesTokenAt_consumeArgs hconsume h.nodup
      have h' := h.consumeArgs hconsume
      have h' : Holds middle frame [] logical counted := h'.mono
        (fun address => by simp only [ownedAddressCount_append]; omega)
        (fun value hvalue => by
          rcases List.mem_append.mp hvalue with hvalue | hvalue
          · exact List.mem_append_left _ hvalue
          · exact List.mem_append_right _ (List.mem_append_right _ hvalue))
        h'.nodup
      rw [hdecl] at hvalue
      have hdata : ∀ {rt : RuntimeModel} {before after : rt.State} {type : Expr}
          {args : Array (Arg .impure)} {value : rt.Value},
          EvalLet rt before type (.fap function args) after value →
            ∃ values, EvalArgs rt before args.toList values ∧
              rt.call function values before after value := fun hvalue => by
        cases hvalue with
        | fullApply hargs hcall => exact ⟨_, hargs, hcall⟩
      obtain ⟨values, hargs, hcall⟩ := hdata hvalue
      obtain ⟨rfl, hcounted⟩ := hconcrete values
        ((EvalArgs.length_eq hargs).trans Array.length_toList) _ _ _ hcall
      obtain ⟨hpresentValue, hcallC⟩ := hcounted counted h.rel
        ((hbacked.alivePresent h hchildren).evalArgs_heap (primitives := primitives')
          (alive_of_letValue_args hlet (.inr (.inr ⟨_, hdecl⟩))) (h.rel.evalArgs hargs))
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit'
        ⟨h'.push (fresh_consumeArgs hconsume hfresh') htokens value,
          (h.values.consumeArgs hconsume).push (fresh_consumeArgs hconsume hfresh') h.below
            ⟨fun hk => (hpersistent (hkindShape hk) _ _ _ _ hcallC :),
              by simp [hfield], by simp [hctor], by simp [hslot]⟩⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (hflags.letValue hlet)
        (fun x hx => by
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := (htakesM x).trans (htakes x hx)
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            first
              | exact htagged payload hv
              | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => ((hpresent hj).write decl.fvarId hpresentValue))
        (Backed.letValue hbacked h.nodup hlet hfresh' rfl (.of_heap rfl rfl)
          (fun _ _ hd _ => nomatch hdecl.symm.trans hd)
          (fun _ _ positions hd hpositions htype' => by
            rw [hdecl] at hd
            cases hd
            exact h.derivedBacks (alive_of_letValue_args hlet (.inr (.inr ⟨_, hdecl⟩))) hargs
              (.of_heap rfl rfl) (hderivedCall positions values hpositions htype'
                ((EvalArgs.length_eq hargs).trans Array.length_toList) _ _ _ hcall counted h.rel)) (fun _ _ hd => nomatch hdecl.symm.trans hd)) (hchildren.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.Grows.refl _).write _ _)) (FreshAbove.fap hdecl)⟩
      rw [hdecl]
      exact .fullApply (h.rel.evalArgs hargs) hcallC
  | @allocatingCall names vars decl function args next hdecl hnonempty hderived htype hconcrete
      hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨flags, middle, -, hcallChecked, rfl⟩ := letValue_of_call hdecl hnonempty hderived hlet
      have hconsume := consumeArgs_of_call hcallChecked
      have htakesM := takesTokenAt_consumeArgs hconsume h.nodup
      rw [hdecl] at hvalue
      have hdata : ∀ {rt : RuntimeModel} {before after : rt.State} {type : Expr}
          {args : Array (Arg .impure)} {value : rt.Value},
          EvalLet rt before type (.fap function args) after value →
            ∃ values, EvalArgs rt before args.toList values ∧
              rt.call function values before after value := fun hvalue => by
        cases hvalue with
        | fullApply hargs hcall => exact ⟨_, hargs, hcall⟩
      obtain ⟨values, hargs, hcall⟩ := hdata hvalue
      obtain ⟨object, hreferences, hsynchronous, rfl, rfl, hcallC⟩ := hconcrete values
        ((EvalArgs.length_eq hargs).trans Array.length_toList) _ _ _ hcall
      have hresult : Value.heap logical.next = .heap counted.next := by rw [h.rel.next]
      rw [hresult] at hrun hfit'
      have htokens : (freshVar decl.type).kind.tokens = 1 := by
        cases hdef : refType decl.type with
        | none => simp [hdef] at htype
        | some definite => simp [freshVar, hdef, Kind.tokens]
      have h' := h.consumeArgs hconsume
      have h' : Holds middle frame [] logical counted := h'.mono
        (fun address => by simp only [ownedAddressCount_append]; omega)
        (fun value hvalue => by
          rcases List.mem_append.mp hvalue with hvalue | hvalue
          · exact List.mem_append_left _ hvalue
          · exact List.mem_append_right _ (List.mem_append_right _ hvalue))
        h'.nodup
      have h' := (show Holds middle ([] ++ frame) [] logical counted from h').allocate
        (x := decl.fvarId) (fresh_consumeArgs hconsume hfresh') htokens
        hreferences hsynchronous List.not_mem_nil (hchildren.heapOwnedCountExcept_next h.below [])
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', ((h.values.consumeArgs
            hconsume).allocate h.below object).pushFresh
          h'.below (fresh_consumeArgs hconsume hfresh') _ (.inl htype)⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (hflags.letValue hlet)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · unfold takesTokenAt
            rw [get?_cons]
            cases hdef : refType decl.type with
            | none => simp [hdef] at htype
            | some definite => simp [freshVar, hdef, takesToken]
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := (htakesM x).trans (htakes x hx)
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨.heap counted.next, ?_, trivial, fun _ h => nomatch h⟩
            change (State.write _ decl.fvarId _).read decl.fvarId = _
            simp [State.read, State.write]
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, State.allocate, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            first
              | exact htagged payload hv
              | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => (((hpresent hj).allocate (object := object) fun fields _ _ hpayload value hmem => by
            rw [hpayload] at hsynchronous
            cases hsynchronous
            cases hmem).write
          decl.fvarId fun address heq => by
            cases heq
            exact Option.isSome_iff_exists.mpr ⟨_, State.allocate_lookup counted _⟩))
        (Backed.letValue hbacked h.nodup hlet hfresh' rfl ((Keeps.allocate h.below object).trans (.of_heap rfl rfl))
          (fun _ _ hd _ => nomatch hdecl.symm.trans hd)
          (fun _ _ _ hd hp _ => by rw [hdecl] at hd; cases hd; simp [hderived] at hp) (fun _ _ hd => nomatch hdecl.symm.trans hd))
        ((hchildren.allocate hsynchronous fun _ hmem => by cases hmem).write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.grows_allocate _ _).write _ _))
          (FreshAbove.fap hdecl)⟩
      rw [hdecl]
      exact .fullApply (h.rel.evalArgs hargs) (hcallC counted)
  | @taggedCall names vars decl function args next hdecl hnonempty hderived htype hconcrete
      htagged hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨flags, middle, -, hcallChecked, rfl⟩ := letValue_of_call hdecl hnonempty hderived hlet
      have hconsume := consumeArgs_of_call hcallChecked
      have htakesM := takesTokenAt_consumeArgs hconsume h.nodup
      rw [hdecl] at hvalue
      have hdata : ∀ {rt : RuntimeModel} {before after : rt.State} {type : Expr}
          {args : Array (Arg .impure)} {value : rt.Value},
          EvalLet rt before type (.fap function args) after value →
            ∃ values, EvalArgs rt before args.toList values ∧
              rt.call function values before after value := fun hvalue => by
        cases hvalue with
        | fullApply hargs hcall => exact ⟨_, hargs, hcall⟩
      obtain ⟨values, hargs, hcall⟩ := hdata hvalue
      have hnotHeap := htagged _ _ _ _ hcall
      obtain ⟨rfl, hcounted⟩ := hconcrete values
        ((EvalArgs.length_eq hargs).trans Array.length_toList) _ _ _ hcall
      obtain ⟨-, hcallC⟩ := hcounted counted h.rel
        ((hbacked.alivePresent h hchildren).evalArgs_heap (primitives := primitives')
          (alive_of_letValue_args hlet (.inr (.inr ⟨_, hdecl⟩))) (h.rel.evalArgs hargs))
      have htokens : (freshVar decl.type).kind.tokens = 1 := by
        cases hdef : refType decl.type with
        | none => simp [hdef] at htype
        | some definite => simp [freshVar, hdef, Kind.tokens]
      have h' := h.consumeArgs hconsume
      have h' : Holds middle frame [] _ counted := h'.mono
        (fun address => by simp only [ownedAddressCount_append]; omega)
        (fun value hvalue => by
          rcases List.mem_append.mp hvalue with hvalue | hvalue
          · exact List.mem_append_left _ hvalue
          · exact List.mem_append_right _ (List.mem_append_right _ hvalue))
        h'.nodup
      have h' := (h'.append_persistent (extra := [value]) fun _ hmem address heq => by
          rw [List.mem_singleton.mp hmem] at heq
          exact absurd heq (hnotHeap address)).pushFrame (x := decl.fvarId)
        (var := freshVar decl.type) (fresh_consumeArgs hconsume hfresh') (by rw [htokens]; rfl)
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', (h.values.consumeArgs
            hconsume).pushFresh h.below
          (fresh_consumeArgs hconsume hfresh') value (.inl htype)⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (hflags.letValue hlet)
        (fun x hx => by
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := (htakesM x).trans (htakes x hx)
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            first
              | exact htagged payload hv
              | simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => ((hpresent hj).write decl.fvarId fun address h => absurd h (hnotHeap address)))
        (Backed.letValue hbacked h.nodup hlet hfresh' rfl (.of_heap rfl rfl)
          (fun _ _ hd _ => nomatch hdecl.symm.trans hd)
          (fun _ _ _ hd hp _ => by rw [hdecl] at hd; cases hd; simp [hderived] at hp) (fun _ _ hd => nomatch hdecl.symm.trans hd))
        (hchildren.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart ((State.Grows.refl _).write _ _)) (FreshAbove.fap hdecl)⟩
      rw [hdecl]
      exact .fullApply (h.rel.evalArgs hargs) hcallC
  | @joinPoint names vars decl next hswitch hnext hjumps ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits _ hexec htyped hfit h
          hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
        obtain ⟨ctx', out', hcheck', hsig, hcalls'⟩ :=
          checkCodeWithFuel_joinPoint (hswitch fuel) hcheck
        obtain ⟨resultC, hrun, hlifted, hgrow⟩ :=
          ih (fun function flags hs => (congrFun hsig function).trans (hsigns function flags hs))
            (hcalls' ▸ hfits) (fun hj => absurd (hjumps.symm.trans hj) Bool.false_ne_true)
            ((Exec.joinPoint_iff _ _ _ _ _ _).1 hexec)
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit h hcheck'
          hnames hflags htakes hvars hpresent hbacked hchildren
        exact ⟨resultC, .joinPoint hrun, hlifted, fun hj _ hfs _ hbelow hstart hfr =>
          hgrow hj (by cases hfs; assumption) hbelow hstart hfr⟩
  | jump hjumps =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec _ hfit h
          hcheck _ _ _
          _ hpresent hbacked hchildren
      subst hjumps
      cases owned with
      | false =>
        obtain ⟨resultC, hrun, hlifted⟩ :=
          (hready rfl).lift_jump h hexec hfit hcheck (hpresent ⟨rfl, rfl⟩) hchildren
        exact ⟨resultC, hrun, .of_lifted hlifted, fun hj => by simp at hj⟩
      | true =>
        obtain ⟨resultC, hrun, hlifted, hgrows⟩ :=
          (hready rfl).lift_jumpOwned h hbacked hexec hfit hcheck hchildren
        refine ⟨resultC, hrun, hlifted, fun hj _ _ _ hbelow hstart _ value final hresult => ?_⟩
        have ⟨hgrow, hpresent'⟩ := hgrows (by simpa using hj) value final hresult
        exact ⟨State.Grows.trans hbelow hstart hgrow, hpresent'⟩
  | @sharingCall names vars decl function args next hdecl hnonempty hderived htype hshare
      hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hap := hbacked.alivePresent h hchildren
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨flags, middle, -, hcallChecked, rfl⟩ := letValue_of_call hdecl hnonempty hderived hlet
      have hconsume := consumeArgs_of_call hcallChecked
      have htakesM := takesTokenAt_consumeArgs hconsume h.nodup
      rw [hdecl] at hvalue
      have hdata : ∀ {rt : RuntimeModel} {before after : rt.State} {type : Expr}
          {args : Array (Arg .impure)} {value : rt.Value},
          EvalLet rt before type (.fap function args) after value →
            ∃ values, EvalArgs rt before args.toList values ∧
              rt.call function values before after value := fun hvalue => by
        cases hvalue with
        | fullApply hargs hcall => exact ⟨_, hargs, hcall⟩
      obtain ⟨values, hargs, hcall⟩ := hdata hvalue
      obtain ⟨hsame, address, rfl, hcounted⟩ := hshare values
        ((EvalArgs.length_eq hargs).trans Array.length_toList) _ _ _ hcall
      rw [hsame] at hrun hfit'
      obtain ⟨hlive, hcallC⟩ := hcounted counted h.rel hchildren
        (hap.evalArgs_heap (primitives := primitives')
          (alive_of_letValue_args hlet (.inr (.inr ⟨_, hdecl⟩))) (h.rel.evalArgs hargs))
      obtain ⟨counted', hstep⟩ := Increment.exists_of_heap_isSome hlive 1 false
      have htokens : (freshVar decl.type).kind.tokens = 1 := by
        cases hdef : refType decl.type with
        | none => simp [hdef] at htype
        | some definite => simp [freshVar, hdef, Kind.tokens]
      have h' := h.consumeArgs hconsume
      have h' : Holds middle frame [] logical counted := h'.mono
        (fun address => by simp only [ownedAddressCount_append]; omega)
        (fun value hvalue => by
          rcases List.mem_append.mp hvalue with hvalue | hvalue
          · exact List.mem_append_left _ hvalue
          · exact List.mem_append_right _ (List.mem_append_right _ hvalue))
        h'.nodup
      have h' := h'.share (x := decl.fvarId) (fresh_consumeArgs hconsume hfresh') htokens hstep
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
          (by simp only [LetsHold] at htyped; exact htyped.2) hfit' ⟨h', (((h.values.consumeArgs
            hconsume).retains hstep.retains).pushFresh
            h'.below (fresh_consumeArgs hconsume hfresh') _ (.inl htype))⟩ hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (hflags.letValue hlet)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · unfold takesTokenAt
            rw [get?_cons]
            cases hdef : refType decl.type with
            | none => simp [hdef] at htype
            | some definite => simp [freshVar, hdef, takesToken]
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := (htakesM x).trans (htakes x hx)
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨.heap address, ?_, trivial, fun _ h => nomatch h⟩
            change (State.write _ decl.fvarId _).read decl.fvarId = _
            simp [State.read, State.write]
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => (((hpresent hj).increment hstep).write decl.fvarId fun found heq => by
          cases heq
          exact hstep.heap_isSome hstep.heap_isSome_self))
        (Backed.letValue hbacked h.nodup hlet hfresh' rfl ((Keeps.retains hstep.retains).trans (.of_heap rfl rfl))
          (fun _ _ hd _ => nomatch hdecl.symm.trans hd)
          (fun _ _ _ hd hp _ => by rw [hdecl] at hd; cases hd; simp [hderived] at hp) (fun _ _ hd => nomatch hdecl.symm.trans hd))
        ((hchildren.increment hstep).write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart (hstep.retains.grows.write _ _)) (FreshAbove.fap hdecl)⟩
      rw [hdecl]
      exact .fullApply (h.rel.evalArgs hargs) (hcallC counted' hstep)
  | @owningCall names vars decl function args next flags hdecl hnonempty hderived hsign hcontract
      hresult hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hap := hbacked.alivePresent h hchildren
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨flags', middle, hsig, hcallChecked, rfl⟩ :=
        letValue_of_call hdecl hnonempty hderived hlet
      obtain rfl : flags = flags' :=
        (Option.some.inj (hsig.symm.trans (hsigns _ _ hsign))).symm
      have hconsume := consumeArgs_of_call hcallChecked
      have htakesM := takesTokenAt_consumeArgs hconsume h.nodup
      rw [hdecl] at hvalue
      have hdata : ∀ {rt : RuntimeModel} {before after : rt.State} {type : Expr}
          {args : Array (Arg .impure)} {value : rt.Value},
          EvalLet rt before type (.fap function args) after value →
            ∃ values, EvalArgs rt before args.toList values ∧
              rt.call function values before after value := fun hvalue => by
        cases hvalue with
        | fullApply hargs hcall => exact ⟨_, hargs, hcall⟩
      obtain ⟨values, hargs, hcall⟩ := hdata hvalue
      have heval := evalArgs_ofGhost hargs
      obtain ⟨owned, howned⟩ : ∃ owned : List Runtime.Value,
          EvalArgs (Runtime.model primitives) logical (callOwnedArgs flags args.toList) owned :=
        exists_evalArgs_callOwnedArgs heval
      obtain ⟨borrowed, hborrowed⟩ : ∃ borrowed : List Runtime.Value,
          EvalArgs (Runtime.model primitives) logical
            (callOwnedArgs (flags.map (!·)) args.toList) borrowed :=
        exists_evalArgs_callOwnedArgs heval
      have hpresentArgs := hap.evalArgs_heap (alive_of_call hcallChecked)
        (heval.ofLocals (primitives' := primitives) h.rel.erasure.locals)
      have hctorsAt := hfits function logical values
        (letValue_ctorsAt hdecl hnonempty hderived hlet h.values h.rel hargs hpresentArgs)
      have hres := hresult logical logical' values value heval hctorsAt hcall
      have hkind : (refType decl.type).isSome = true ∨ ∀ address, value ≠ .heap address := by
        by_cases htype : (refType decl.type).isSome = true
        · exact .inl htype
        · rw [ite_eq_right htype] at hres
          exact .inr hres
      have hmem : ∀ x, x ∈ (if (refType decl.type).isSome then decl.fvarId :: vars else vars) →
          (refType decl.type).isSome = true ∧ x = decl.fvarId ∨ x ∈ vars := fun x hx => by
        split at hx
        · next htype => exact (List.mem_cons.mp hx).imp (⟨htype, ·⟩) id
        · exact .inr hx
      obtain ⟨hlocals, counted', hcallC, h', -, hgrows, hchildren'⟩ :=
        h.consumeCall hconsume hfresh' howned
          (hcontract logical values owned borrowed heval howned hborrowed hctorsAt) hcall hkind
          hchildren hpresentArgs
          ((hbacked.call h.nodup hcallChecked).evalArgs (h.values.consumeArgs hconsume)
            (alive_of_call_borrowed hcallChecked) hborrowed)
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
        (by simp only [LetsHold] at htyped; exact htyped.2) hfit' h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (hflags.letValue hlet)
        (fun x hx => by
          rcases hmem x hx with ⟨htype, rfl⟩ | hx
          · unfold takesTokenAt
            rw [get?_cons]
            cases hdef : refType decl.type with
            | none => simp [hdef] at htype
            | some definite => simp [freshVar, hdef, takesToken]
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := (htakesM x).trans (htakes x hx)
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          rcases hmem x hx with ⟨htype, rfl⟩ | hx
          · rw [ite_eq_left htype] at hres
            refine ⟨value, ?_, hres.1, fun payload hv => ?_⟩
            · change (State.write _ decl.fvarId _).read decl.fvarId = _
              simp [State.read, State.write]
            · rw [get?_cons]
              simp [freshVar, hres.2 payload hv]
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hlocals, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => nomatch (hcalls hj function).symm.trans hsign)
        (((hbacked.call h.nodup hcallChecked).locals hlocals).cons
          (fresh_consumeArgs hconsume hfresh')
          ((Keeps.grows h.below hgrows).trans (.of_heap rfl rfl)) KindBacked.fresh)
        (hchildren'.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart (hgrows.write _ _)) (FreshAbove.fap hdecl)⟩
      rw [hdecl]
      exact .fullApply (h.rel.evalArgs hargs) hcallC
  | @closureApplication names vars decl f args next hdecl hsigned hcontract hresult hfresh hnext
      ih =>
      intro logical result fuel ctx state out frame counted jumps hsigns hfits hready hexec htyped
          hfit h hcheck hnames hflags htakes hvars hpresent hbacked hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfit' := hfit _ _ hvalue
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have hap := hbacked.alivePresent h hchildren
      have hready' := fun hj => (hready hj).push hfresh (keys_letValue hlet)
      obtain ⟨-, middle, hcallChecked, rfl⟩ := letValue_of_closureApplication hdecl hlet
      have hconsume := consumeArgs_of_call hcallChecked
      have htakesM := takesTokenAt_consumeArgs hconsume h.nodup
      rw [hdecl] at hvalue
      have hdata : ∀ {rt : RuntimeModel} {before after : rt.State} {type : Expr}
          {args : Array (Arg .impure)} {value : rt.Value},
          EvalLet rt before type (.fvar f args) after value →
            ∃ closure values, rt.read before f = some closure ∧
              EvalArgs rt before args.toList values ∧
              rt.applyClosure closure values before after value := fun hvalue => by
        cases hvalue with
        | closureApply hfn hargs happly => exact ⟨_, _, hfn, hargs, happly⟩
      obtain ⟨closure, values, hfn, hargs, happly⟩ := hdata hvalue
      have hallG : EvalArgs (ghostRC (model primitives)) logical (.fvar f :: args.toList)
          (closure :: values) := .cons (.fvar hfn) hargs
      have hall := evalArgs_ofGhost hallG
      have heval := evalArgs_ofGhost hargs
      have hclosure : (Runtime.model primitives).read logical f = some closure := hfn
      have howned : EvalArgs (Runtime.model (primitives.applyAt closure)) logical
          (callOwnedArgs (List.replicate (args.size + 1) false) (.fvar f :: args.toList))
          (closure :: values) := by
        have hargs' : callOwnedArgs (List.replicate (args.size + 1) false)
            (.fvar f :: args.toList) = .fvar f :: args.toList := by
          simpa using callOwnedArgs_replicate_false (.fvar f :: args.toList)
        rw [hargs']
        exact hall.ofLocals rfl
      have hres := hresult logical logical' closure values value hclosure heval happly
      have hkind : (refType decl.type).isSome = true ∨ ∀ address, value ≠ .heap address := by
        by_cases htype : (refType decl.type).isSome = true
        · exact .inl htype
        · rw [ite_eq_right htype] at hres
          exact .inr hres
      have hmem : ∀ x, x ∈ (if (refType decl.type).isSome then decl.fvarId :: vars else vars) →
          (refType decl.type).isSome = true ∧ x = decl.fvarId ∨ x ∈ vars := fun x hx => by
        split at hx
        · next htype => exact (List.mem_cons.mp hx).imp (⟨htype, ·⟩) id
        · exact .inr hx
      have hpresentArgs := hap.evalArgs_heap (alive_of_call hcallChecked)
        (hall.ofLocals (primitives' := primitives) h.rel.erasure.locals)
      obtain ⟨hlocals, counted', hcallC, h', -, hgrows, hchildren'⟩ :=
        h.consumeCall (primitives := primitives.applyAt closure)
          (primitives' := primitives'.applyAt closure) (function := .anonymous) hconsume hfresh'
          howned (hcontract logical closure values hclosure heval logical) happly hkind hchildren
          (fun value hmem => hpresentArgs value (List.mem_cons_of_mem _ hmem))
          (fun _ hmem => by cases hmem)
      obtain ⟨resultC, hrunC, hlifted, hgrow⟩ := ih hsigns hfits hready' hrun
        (by simp only [LetsHold] at htyped; exact htyped.2) hfit' h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (hflags.letValue hlet)
        (fun x hx => by
          rcases hmem x hx with ⟨htype, rfl⟩ | hx
          · unfold takesTokenAt
            rw [get?_cons]
            cases hdef : refType decl.type with
            | none => simp [hdef] at htype
            | some definite => simp [freshVar, hdef, takesToken]
          have hne : (decl.fvarId == x) = false := by
            cases hb : (decl.fvarId == x)
            · rfl
            · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm
                (hvarName x hx)
          have := (htakesM x).trans (htakes x hx)
          unfold takesTokenAt at this ⊢
          rw [get?_cons, hne]
          simpa using this)
        (fun x hx => by
          rcases hmem x hx with ⟨htype, rfl⟩ | hx
          · rw [ite_eq_left htype] at hres
            refine ⟨value, ?_, hres.1, fun payload hv => ?_⟩
            · change (State.write _ decl.fvarId _).read decl.fvarId = _
              simp [State.read, State.write]
            · rw [get?_cons]
              simp [freshVar, hres.2 payload hv]
          obtain ⟨found, hread, hfound, htagged⟩ := hvars x hx
          refine ⟨found, ?_, hfound, fun payload hv => ?_⟩
          · change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hlocals, hvarName x hx] using hread
          · rw [get?_cons_of_name_ne _ _ (hvarName x hx)]
            simpa [definite_consumeArgs hconsume x] using htagged payload hv)
        (fun hj => by
          obtain ⟨function, hsign⟩ := hsigned
          simp [hcalls hj function] at hsign)
        (((hbacked.call h.nodup hcallChecked).locals hlocals).cons
          (fresh_consumeArgs hconsume hfresh')
          ((Keeps.grows h.below hgrows).trans (.of_heap rfl rfl)) KindBacked.fresh)
        (hchildren'.write decl.fvarId _)
      have hallC := h.rel.evalArgs (primitives' := primitives'.withConcreteReferenceEffects) hallG
      refine ⟨resultC, .letStep ?_ hrunC, hlifted,
        fun hj _ hfs _ hbelow hstart hfr => hgrow hj (by cases hfs; assumption) hbelow
          (State.Grows.trans hbelow hstart (hgrows.write _ _))
          (by simp only [freshAfter, hdecl]; exact fun _ hx => nomatch hx)⟩
      have hsplit : ∀ {rt : RuntimeModel} {state : rt.State} {fn : rt.Value}
          {rest : List rt.Value}, EvalArgs rt state (.fvar f :: args.toList) (fn :: rest) →
            rt.read state f = some fn ∧ EvalArgs rt state args.toList rest := fun hargs => by
        cases hargs with
        | cons harg hrest => cases harg with
          | fvar hread => exact ⟨hread, hrest⟩
      obtain ⟨hread, hrest⟩ := hsplit hallC
      rw [hdecl]
      exact .closureApply hread hrest hcallC

end CertiLean.Source.Ownership.Invariant
