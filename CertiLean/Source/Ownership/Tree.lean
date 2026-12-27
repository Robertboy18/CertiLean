/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Jump

import all Lean.Compiler.LCNF.Basic

/-!
# The lift of a run of a checked tree body

* `Holds.lift_finalTree`: the lift of `Holds.lift_final` (`Ownership/Final.lean`) for a
  `FinalTree`, a tree of `let x := y.i`, `let x := v` of a
  `ScalarValue` (`◾`, a scalar literal, `unbox y`) at a type that is not a reference,
  `let x := box y` at a reference type under `ConcreteBox` (`Rel.box`: a tagged value, or a new
  cell allocated in both states, `Holds.allocate`),
  `let x := pap f args` under `ConcretePap` (a new closure in both states, whose variable arguments
  are among the variables that hold objects; `x` joins them), `let x := f args` of a call under
  `ConcreteCall` (in both states the same value without a change of state: without arguments the
  read of a constant, with arguments a borrowed `Array` access or a call at a type that is not a
  reference), under `AllocatingCall` (a new object without children in both states; `x` joins
  the variables that hold objects), or under `ConcreteCall` at a reference type when the value is
  never a heap reference (a tagged value),
  `let x := c args` of a constructor `c` (without fields, or with fields at a reference type, whose
  variable arguments are among the variables that hold objects), `let x := uproj[i] y` and
  `let x := sproj[i, offset] y` at a type that is not a reference, `uset x[i] := y`,
  `sset x[i, offset] : type := y` (both of these scalar nodes only when the two primitive sets have
  the same byte order), `inc` that is not persistent, and `cases`, whose leaves are such bodies.
  Along the path of the run, `Holds.objectProjection`, `Holds.push` at a scalar `let`,
  `Holds.consumeArgs` with `Holds.push` or `Holds.replaceFront` and `Holds.allocateConstructor`,
  `Holds.push` at `uproj` and `sproj`, `Holds.replaceObject` with `Holds.forgetSlots` at `uset` and
  `sset` (the same store in both states, `SameCellStore.usizeSet`, `SameCellStore.scalarSet`),
  `Holds.increment` and `Holds.cases` carry `Holds` to the leaf, where `Holds.lift_final` applies;
  the checker state must have no `flag` kind (so that `cases` is not the reuse switch), `vars` drops
  the discriminant in an alternative of a constructor without fields
  (`keptVars`), and in the counted state the objects of the locals and the object fields of the
  cells must be present (`ObjectsPresent`, which `Present` gives, `Present.objectsPresent`, and
  which, unlike `Present`, allows locals that hold scalars, such as the result of `uproj`).

* `FinalTree.bodyLifts`: a `FinalTree` body that the checker accepts from the entry state of a
  join point lifts from it (`BodyLifts`, `Ownership/Jump.lean`).
* `Tracks.lift_joinPoint`: `Tracks.lift_jump` (`Ownership/Jump.lean`) for
  `jp k params := body; jmp k args`, where the checker's acceptance of the join point gives the
  join point of the context, its body's acceptance from the entry state and its parameters'
  entry kinds (`checkCodeWithFuel_joinPoint_entry`), and its domain check gives the variables of
  the entry state, distinct (`mem_of_entryDomain`, `nodup_of_entryDomain`).
* `JoinsLift`: every join point of the checker's context is `JoinReady` (the static premises of
  `Tracks.lift_jump`) and its declaration's body lifts (`BodyLifts`) under every join environment
  in which the older join points lift; `JoinsLift.congr`, `JoinsLift.insert` and
  `JoinsLift.lookup` carry it, and `JoinsLift.lift_jump` is the jump case for every join context:
  a jump to any join point of the context lifts; `JoinsLift.joinPoint` is the join-point case:
  the checker's acceptance of `jp decl next` with a `FinalTree` body extends it to the context of
  `next`; `JoinsLift.lift_joinPoint` composes the two for `jp decl (jmp target args)`, a jump to
  the new join point or to any older one.

So for these bodies the checker's acceptance gives the ownership invariant along the whole run.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- For a `FinalTree primitives primitives' (fun _ => none) (fun _ => []) false names vars code`
(no jumps and no calls under `OwningCall`) that the checker accepts: from
`Holds` with no reuse cells for a checker state whose names are among `names` and that has no
`flag` kind, in which every variable of `vars` has a kind that holds references and holds an
object in the logical state, and a counted state with `ObjectsPresent` and `ChildrenPresent`,
every logical run of the body under `ghostRC (model primitives)` lifts to a counted run under
`Runtime.model primitives'` with the concrete `dec` that returns the same value (or reaches
`unreachable`), with `Entry` at the end for some tokens in front of the frame. Each step of the
run keeps `Holds` (`Holds.objectProjection`, `Holds.push` at a scalar `let`, `Holds.consumeArgs`
with `Holds.push` or with `Holds.replaceFront` and `Holds.allocateConstructor`, `Holds.push` at
`uproj`, `Holds.replaceObject` and `Holds.forgetSlots` at `uset` and `sset`, `Holds.push` at
`sproj`, `Holds.increment`, `Holds.cases`, at `box` `Holds.append_persistent` with `Holds.pushFrame`
for a tagged box or `Holds.allocate` for a new cell, at `pap` `Holds.consumeArgs` with
`Holds.replaceFront` and `Holds.allocate`, at a call `Holds.consumeArgs`, `Holds.mono` and
`Holds.push`, `Holds.allocate`, or `Holds.append_persistent` with `Holds.pushFrame` for a tagged
value; a join point extends the join environment, which the lift takes for every one, and
`checkCodeWithFuel_joinPoint` checks its continuation from the same state); the tokens that the
arguments of a constructor without fields take join the frame (`Lifted.append`), those that a call
consumes stay with the callee, those of a constructor with fields or of a partial application move
into the new cell; the leaf is `Holds.lift_final`. -/
theorem Holds.lift_finalTree {primitives primitives' : Primitives} {joins : JoinEnv}
    {names : List Name} {vars : List FVarId} {code : Code .impure}
    (htree : FinalTree primitives primitives' (fun _ => none) (fun _ => []) false names vars code) :
    ∀ {logical : Runtime.State} {result : ExecResult (ghostRC (model primitives))}
      {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {out : Out}
      {frame : List Runtime.Value} {counted : Runtime.State},
      Exec (ghostRC (model primitives)) joins logical code result →
      Holds state frame [] logical counted →
      checkCodeWithFuel fuel ctx state code = .ok out →
      (∀ entry ∈ state, entry.1.name ∈ names) →
      (∀ entry ∈ state, (entry.2.kind == .flag) = false) →
      (∀ x ∈ vars, takesTokenAt state x = true) →
      (∀ x ∈ vars, ∃ address, logical.read x = some (.heap address)) →
      ObjectsPresent counted → ChildrenPresent counted →
      ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted code resultC ∧
        Lifted frame result resultC := by
  induction htree generalizing joins with
  | final hfinal hpending =>
      intro logical result fuel ctx state out frame counted hexec h hcheck _ _ htakes hvars _
        hchildren
      exact Holds.lift_final hfinal hexec h hcheck (fun x hx => htakes x (hpending x hx))
        (fun x hx => hvars x (hpending x hx)) hchildren
  | @objectProjection names vars decl index object next hdecl hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨_, value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      rw [hdecl] at hvalue
      obtain ⟨objectValue, hobject, hprojection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp hvalue
      have hcountedObject := (h.rel.read _).trans hobject
      obtain ⟨hcounted, rfl⟩ := h.rel.objectProjection hprojection
        (fun address heq => hpresent.locals _ _ (heq ▸ hcountedObject))
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      have h' := h.objectProjection hdecl hlet hfresh' value
      obtain ⟨parent, var, hkind, hget, rfl⟩ := letValue_of_objectProjection_kind hdecl hlet
      have hparent : (parent.kind == .flag) = false := by
        obtain ⟨y, hy⟩ := exists_mem_of_get? hget
        exact hflags _ hy
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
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
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact hkind
          · exact noFlags_set (var' := { parent with definite := true }) hflags hparent entry hmem)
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
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          change (State.write _ decl.fvarId value).read x = _
          simpa [State.read, State.write, hvarName x hx] using hread)
        (hpresent.write decl.fvarId (by
          cases hcounted with
          | constructor hlookup hpayload hfield =>
              intro address heq
              subst heq
              exact hpresent.fields _ _ _ _ _ hlookup hpayload _ (List.mem_of_getElem? hfield)))
        (hchildren.write decl.fvarId value)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted⟩
      rw [hdecl]
      exact (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr ⟨objectValue, hcountedObject,
        hcounted⟩
  | @cases names vars cs halts ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨_, _, _, hdiscr, htag, hselect, hbody⟩ := (Exec.cases_iff _ _ _ _ _).mp hexec
      obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hselect
      obtain ⟨out', hcheck'⟩ := checkCodeWithFuel_cases hcheck
        (fun var hget => by
          obtain ⟨y, hy⟩ := exists_mem_of_get? hget
          exact hflags _ hy) alt hmem
      have hcode : altCode alt = alt.getCode := by
        cases alt with
        | ctorAlt => rfl
        | default => rfl
        | alt _ _ _ h => nomatch h
      rw [hcode] at hcheck'
      have hcountedDiscr := (h.rel.read _).trans hdiscr
      have htag' := (h.rel.caseTag?_eq (fun address heq =>
        hpresent.locals _ _ (heq ▸ hcountedDiscr))).trans
          (Runtime.Value.caseTag?_of_readTag? htag)
      obtain ⟨resultC, hrun, hlifted⟩ := ih alt hmem hbody (h.cases cs.discr alt) hcheck'
        (fun entry hmem' => by
          have hkey : entry.1 ∈ (refineAlt state cs.discr alt).map (·.1) :=
            List.mem_map.mpr ⟨entry, hmem', rfl⟩
          rw [keys_refineAlt] at hkey
          obtain ⟨entry', hentry', hx⟩ := List.mem_map.mp hkey
          rw [← hx]
          exact hnames entry' hentry')
        (noFlags_refineAlt hflags cs.discr alt)
        (takesTokenAt_refineAlt h.nodup cs.discr alt htakes)
        (fun x hx => hvars x (mem_of_mem_keptVars hx)) hpresent hchildren
      exact ⟨resultC, .cases hcountedDiscr
        (Runtime.Primitives.withConcreteReferenceEffects_tag htag') hselect hrun, hlifted⟩
  | @letScalar names vars decl next hdecl htype hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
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
              (fun address heq => hpresent.locals _ _ (heq ▸ hcountedInput))
            exact ⟨letValue_of_boxing (.inl hletValue) hlet, hstate, hheap,
              (EvalLet.unbox_iff _ _ _ _ _ _).mpr
                ⟨input, hcountedInput, hunbox.2 _ _ _ _ _ hcounted⟩⟩
      obtain ⟨rfl, rfl, hnotHeap, hstepC⟩ := hstep _ rfl hdecl
      have h' := h.push hfresh' (freshVar_tokens htype) value
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hnames entry hmem))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp only [freshVar, htype]
            rfl
          · exact hflags entry hmem)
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
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, hvarName x hx] using hread)
        (hpresent.write decl.fvarId fun address h => absurd h (hnotHeap address))
        (hchildren.write decl.fvarId _)
      exact ⟨resultC, .letStep hstepC hrunC, hlifted⟩
  | @increment names vars x count check next hx hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨value, logical', hvalue, hinc, hrun⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp hexec
      have hsame : logical' = logical := hinc
      rw [hsame] at hrun
      obtain ⟨address, hheap⟩ := hvars x hx
      have hvalue' : logical.read x = some value := hvalue
      rw [hheap] at hvalue'
      cases Option.some.inj hvalue'
      have hcountedValue := (h.rel.read x).trans hheap
      obtain ⟨counted', hstep⟩ :=
        Increment.exists_of_heap_isSome (hpresent.locals _ _ hcountedValue) count check
      obtain ⟨var, hget, ⟨var', hkind, htake, htokens, hcheck'⟩ | hcheck'⟩ :=
        checkCodeWithFuel_increment hcheck
      · have hvar : takesToken var.kind = true := by
          have := htakes x hx
          unfold takesTokenAt at this
          rw [hget] at this
          exact this
        obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun (h.increment hget htokens hheap hstep) hcheck'
          (fun entry hmem => by
            have hkey : entry.1 ∈ (state.set x var').map (·.1) :=
              List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_set] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact hnames entry' hentry')
          (noFlags_set hflags hkind)
          (fun y hy => (takesTokenAt_set (htake.trans hvar.symm) h.nodup hget y).trans
            (htakes y hy))
          hvars (hpresent.increment hstep) (hchildren.increment hstep)
        exact ⟨resultC, .increment hcountedValue hstep hrunC, hlifted⟩
      · obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun (h.increment_same hstep) hcheck' hnames
          hflags htakes hvars (hpresent.increment hstep) (hchildren.increment hstep)
        exact ⟨resultC, .increment hcountedValue hstep hrunC, hlifted⟩

  | @scalarConstructor names vars decl info args next hdecl hinfo hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨_, value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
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
      obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hdecl hlet
      rw [ite_eq_right (by simp [hinfo])] at hcheck'
      have h' := (h.consumeArgs hconsume).push (var := { kind := .scalar, ctor? := some info })
        (fresh_consumeArgs hconsume hfresh') rfl (Runtime.Value.tagged info.cidx)
      obtain ⟨hflagsM, htakesM⟩ := consumeArgs_kinds hconsume h.nodup hflags
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · rfl
          · exact hflagsM entry hmem)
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
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, hvarName x hx] using hread)
        (hpresent.write decl.fvarId fun _ h => nomatch h) (hchildren.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted.append⟩
      rw [hdecl]
      refine (EvalLet.constructor_iff _ _ _ _ _ _ _).mpr ⟨values, h.rel.evalArgs hargs, ?_⟩
      show ConstructorAllocation info values counted counted (.tagged info.cidx)
      unfold ConstructorAllocation
      rw [ite_eq_left hscalar]
      exact ⟨rfl, rfl⟩

  | @constructor names vars decl info args next hdecl hinfo htype hargsVars hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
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
      rw [h3] at hrun
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hdecl hlet
      rw [ite_eq_left hinfo] at hcheck'
      obtain ⟨definite, hdefinite⟩ := Option.isSome_iff_exists.mp htype
      obtain ⟨hflagsM, htakesM⟩ := consumeArgs_kinds hconsume h.nodup hflags
      have hfieldsPresent : ∀ value ∈ fields, PresentValue counted value :=
        hpresent.evalArgs (h.rel.evalArgs (primitives' := primitives') hargs) fun x hx => by
          obtain ⟨address, hread⟩ := hvars x (hargsVars x hx)
          exact ⟨address, (h.rel.read x).trans hread⟩
      have h' := ((h.consumeArgs hconsume).replaceFront (fields := fields)
        (fun address _ _ _ _ => ownedAddressCount_le_argTokens address hargs
          fun x hx => htakes x (hargsVars x hx))
        (fun address hmem => hfieldsPresent _ hmem)).allocateConstructor
        (x := decl.fvarId) (var := { freshVar decl.type with definite := true, ctor? := some info })
        (fresh_consumeArgs hconsume hfresh') (by simp [freshVar, hdefinite, Kind.tokens]) info
        List.not_mem_nil (hchildren.heapOwnedCountExcept_next h.below [])
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp only [freshVar, hdefinite]
            rfl
          · exact hflagsM entry hmem)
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
          · refine ⟨counted.next, ?_⟩
            change (State.write _ decl.fvarId _).read decl.fvarId = _
            simp [State.read, State.write]
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          rw [← State.read_allocateConstructor logical info fields x] at hread
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, hvarName x hx] using hread)
        ((hpresent.allocate (object := HeapObject.initialConstructor info fields)
          fun _ _ _ hpayload => by
            simp only [HeapObject.initialConstructor] at hpayload
            obtain ⟨rfl, -, -⟩ := hpayload
            exact hfieldsPresent).write decl.fvarId (by
          intro address heq
          cases heq
          exact Option.isSome_iff_exists.mpr
            ⟨_, State.allocateConstructor_lookup counted info fields⟩))
        ((hchildren.allocateConstructor hfieldsPresent info).write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted⟩
      rw [hdecl]
      refine (EvalLet.constructor_iff _ _ _ _ _ _ _).mpr ⟨fields, h.rel.evalArgs hargs, ?_⟩
      show ConstructorAllocation info fields counted (counted.allocateConstructor info fields).1
        (.heap counted.next)
      unfold ConstructorAllocation
      rw [ite_eq_right (by simp [hscalar])]
      rfl

  | @usizeProjection names vars decl index object next hdecl htype hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨_, value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      rw [hdecl] at hvalue
      obtain ⟨objectValue, hobject, hprojection⟩ :=
        (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mp hvalue
      have hcountedObject := (h.rel.read _).trans hobject
      obtain ⟨hcounted, rfl⟩ := h.rel.usizeProjection hprojection
        (fun address heq => hpresent.locals _ _ (heq ▸ hcountedObject))
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      obtain ⟨-, rfl⟩ := letValue_of_usizeProjection hdecl hlet
      have h' := h.push (var := { freshVar decl.type with slot? := some (object, .usize index) })
        hfresh' (freshVar_tokens htype) value
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hnames entry hmem))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · show ((freshVar decl.type).kind == .flag) = false
            simp only [freshVar, htype]
            rfl
          · exact hflags entry hmem)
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
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, hvarName x hx] using hread)
        (hpresent.write decl.fvarId (by
          cases hcounted
          exact fun _ h => nomatch h))
        (hchildren.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted⟩
      rw [hdecl]
      exact (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mpr ⟨objectValue, hcountedObject,
        hcounted⟩

  | @usizeSet names vars x y index next hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨object, value, logical', hobject, hvalue, hset, hrun⟩ :=
        (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp hexec
      have hset' : USizeSet object index value logical logical' := hset
      obtain ⟨address, rfl⟩ : ∃ address, object = .heap address := by
        cases hset'
        exact ⟨_, rfl⟩
      have hobjectC := (h.rel.read x).trans hobject
      have hvalueC := (h.rel.read y).trans hvalue
      obtain ⟨counted', hsetC⟩ := h.rel.usizeSet hset'
        (fun address heq => hpresent.locals _ _ (heq ▸ hobjectC))
      have hstore := SameCellStore.usizeSet h.rel hsetC hset'
      cases hstore with
      | @intro cell replacement _ _ _ _ _ references hlookup hpayload hheader hpayload' _ _ =>
      have hsame : replacement.payload.synchronousChildren? =
          cell.payload.synchronousChildren? := by
        simp only [hpayload, hpayload', Payload.synchronousChildren?]
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun
        (h.replaceObject hlookup hheader hsame references).forgetSlots
        (checkCodeWithFuel_usizeSet hcheck)
        (fun entry hmem => by
          obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
          exact hnames entry' hmem')
        (fun entry hmem => by
          obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
          exact hflags entry' hmem')
        (fun x hx => (takesTokenAt_forgetSlots x state).trans (htakes x hx))
        (fun x hx => by simpa using hvars x hx)
        (hpresent.replaceObject hlookup hpayload hpayload')
        (hchildren.replaceObject hlookup hsame)
      exact ⟨resultC, .usizeSet hobjectC hvalueC hsetC hrunC, hlifted⟩
  | @scalarProjection names vars decl index offset object next hdecl htype horder hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨_, value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      rw [hdecl] at hvalue
      obtain ⟨objectValue, hobject, hprojection⟩ :=
        (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp hvalue
      have hcountedObject := (h.rel.read _).trans hobject
      obtain ⟨hcounted, rfl⟩ := h.rel.scalarProjection hprojection
        (fun address heq => hpresent.locals _ _ (heq ▸ hcountedObject))
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      obtain ⟨-, rfl⟩ := letValue_of_scalarProjection hdecl hlet
      have h' := h.push (var := { freshVar decl.type with
        slot? := (scalarTypeName? decl.type).map fun type => (object, .scalar index offset type) })
        hfresh' (freshVar_tokens htype) value
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hnames entry hmem))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · show ((freshVar decl.type).kind == .flag) = false
            simp only [freshVar, htype]
            rfl
          · exact hflags entry hmem)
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
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, hvarName x hx] using hread)
        (hpresent.write decl.fvarId (by
          cases hcounted
          exact fun _ h => nomatch h))
        (hchildren.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted⟩
      rw [hdecl]
      have hcounted' : ScalarProjection primitives'.byteOrder index offset decl.type objectValue
          counted counted value := by
        rw [horder]
        exact hcounted
      exact (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mpr ⟨objectValue, hcountedObject,
        hcounted'⟩
  | @scalarSet names vars x y index offset type next horder hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨object, value, logical', hobject, hvalue, hset, hrun⟩ :=
        (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      have hset' : ScalarSet primitives.byteOrder object index offset value type logical logical' :=
        hset
      obtain ⟨address, rfl⟩ : ∃ address, object = .heap address := by
        cases hset'
        exact ⟨_, rfl⟩
      have hobjectC := (h.rel.read x).trans hobject
      have hvalueC := (h.rel.read y).trans hvalue
      obtain ⟨counted', hsetC⟩ := h.rel.scalarSet hset'
        (fun address heq => hpresent.locals _ _ (heq ▸ hobjectC))
      have hstore := SameCellStore.scalarSet h.rel hsetC hset'
      cases hstore with
      | @intro cell replacement _ _ _ _ _ references hlookup hpayload hheader hpayload' _ _ =>
      have hsame : replacement.payload.synchronousChildren? =
          cell.payload.synchronousChildren? := by
        simp only [hpayload, hpayload', Payload.synchronousChildren?]
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun
        (h.replaceObject hlookup hheader hsame references).forgetSlots
        (checkCodeWithFuel_scalarSet hcheck)
        (fun entry hmem => by
          obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
          exact hnames entry' hmem')
        (fun entry hmem => by
          obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
          exact hflags entry' hmem')
        (fun x hx => (takesTokenAt_forgetSlots x state).trans (htakes x hx))
        (fun x hx => by simpa using hvars x hx)
        (hpresent.replaceObject hlookup hpayload hpayload')
        (hchildren.replaceObject hlookup hsame)
      have hsetC' : ScalarSet primitives'.byteOrder (.heap address) index offset value type counted
          (counted.replaceObject address replacement) := by
        rw [horder]
        exact hsetC
      exact ⟨resultC, .scalarSet hobjectC hvalueC hsetC' hrunC, hlifted⟩
  | @box names vars decl type object next hdecl htype hbox hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      rw [hdecl] at hvalue
      obtain ⟨input, hinput, hboxing⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).mp hvalue
      have hcountedInput := (h.rel.read _).trans hinput
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      obtain rfl := letValue_of_boxing (.inr ⟨_, hdecl⟩) hlet
      obtain ⟨definite, hdefinite⟩ := Option.isSome_iff_exists.mp htype
      have htokens : (freshVar decl.type).kind.tokens = 1 := by
        simp [freshVar, hdefinite, Kind.tokens]
      have hnames' : ∀ entry ∈ (decl.fvarId, freshVar decl.type) :: state,
          entry.1.name ∈ decl.fvarId.name :: names := fun entry hmem => by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hnames entry hmem)
      have hflags' : ∀ entry ∈ (decl.fvarId, freshVar decl.type) :: state,
          (entry.2.kind == .flag) = false := fun entry hmem => by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · simp only [freshVar, hdefinite]
          rfl
        · exact hflags entry hmem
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
        obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck' hnames' hflags' htakes'
          (fun x hx => by
            obtain ⟨address, hread⟩ := hvars x hx
            refine ⟨address, ?_⟩
            change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, hvarName x hx] using hread)
          (hpresent.write decl.fvarId fun address h => absurd h (hnotHeap address))
          (hchildren.write decl.fvarId _)
        exact ⟨resultC, .letStep (hstepC hboxC) hrunC, hlifted⟩
      · have h' := h.allocate (fields := []) (x := decl.fvarId) (var := freshVar decl.type) hfresh'
          htokens hcount hsynchronous List.not_mem_nil
          (hchildren.heapOwnedCountExcept_next h.below [])
        obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck' hnames' hflags' htakes'
          (fun x hx => by
            obtain ⟨address, hread⟩ := hvars x hx
            refine ⟨address, ?_⟩
            change (State.write _ decl.fvarId _).read x = _
            simpa [State.read, State.write, State.allocate, hvarName x hx] using hread)
          ((hpresent.allocate fun _ _ _ hpayload value hmem => by
              rw [hfields _ _ _ hpayload] at hmem
              cases hmem).write decl.fvarId fun address heq => by
            cases heq
            exact Option.isSome_iff_exists.mpr ⟨_, State.allocate_lookup counted cell⟩)
          ((hchildren.allocate hsynchronous fun _ hmem => nomatch hmem).write decl.fvarId _)
        exact ⟨resultC, .letStep (hstepC hboxC) hrunC, hlifted⟩
  | @partialApplication names vars decl globals function args next hdecl hpap hargsVars hfresh
      hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      rw [hdecl] at hvalue
      obtain ⟨fields, hargs, happlication⟩ := (EvalLet.partialApply_iff _ _ _ _ _ _ _).mp hvalue
      obtain ⟨arity, harity, hlength, hobjects, rfl, rfl⟩ :=
        closurePartialApply_iff.mp (hpap.1 _ _ _ _ _ happlication)
      have hresult : Value.heap logical.next = .heap counted.next := by rw [h.rel.next]
      rw [hresult] at hrun
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      obtain ⟨-, middle, hconsume, rfl⟩ := letValue_of_partialApplication hdecl hlet
      obtain ⟨hflagsM, htakesM⟩ := consumeArgs_kinds hconsume h.nodup hflags
      have hfieldsPresent : ∀ value ∈ fields, PresentValue counted value :=
        hpresent.evalArgs (h.rel.evalArgs (primitives' := primitives') hargs) fun x hx => by
          obtain ⟨address, hread⟩ := hvars x (hargsVars x hx)
          exact ⟨address, (h.rel.read x).trans hread⟩
      obtain ⟨hreferences, hsynchronous⟩ := initialClosure_counts function arity fields
      have h' := ((h.consumeArgs hconsume).replaceFront (fields := fields)
        (fun address _ _ _ _ => ownedAddressCount_le_argTokens address hargs
          fun x hx => htakes x (hargsVars x hx))
        (fun address hmem => hfieldsPresent _ hmem)).allocate
        (x := decl.fvarId) (var := { kind := .owned 1, definite := true })
        (fresh_consumeArgs hconsume hfresh') rfl hreferences hsynchronous
        List.not_mem_nil (hchildren.heapOwnedCountExcept_next h.below [])
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · rfl
          · exact hflagsM entry hmem)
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
          · refine ⟨counted.next, ?_⟩
            change (State.write _ decl.fvarId _).read decl.fvarId = _
            simp [State.read, State.write]
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, State.allocateClosure, State.allocate, hvarName x hx]
            using hread)
        ((hpresent.allocate (object := HeapObject.initialClosure function arity fields)
          fun _ _ _ hpayload => by simp [HeapObject.initialClosure] at hpayload).write
          decl.fvarId fun address heq => by
            cases heq
            exact Option.isSome_iff_exists.mpr ⟨_, State.allocate_lookup counted _⟩)
        ((hchildren.allocate hsynchronous hfieldsPresent).write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted⟩
      rw [hdecl]
      exact (EvalLet.partialApply_iff _ _ _ _ _ _ _).mpr ⟨fields, h.rel.evalArgs hargs,
        hpap.2 _ _ _ _ _ (closurePartialApply_iff.mpr ⟨arity, harity, hlength, hobjects, rfl, rfl⟩)⟩
  | @call names vars decl function args next hdecl hshape hconcrete _ _ hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      obtain ⟨owned, middle, hconsume, var, htokens, hflag, -, -, -, -, rfl⟩ :=
        letValue_of_fap hdecl hshape hlet
      obtain ⟨hflagsM, htakesM⟩ := consumeArgs_kinds hconsume h.nodup hflags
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
        (hpresent.evalArgs_heap (primitives := primitives') (h.rel.evalArgs hargs))
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun
        (h'.push (fresh_consumeArgs hconsume hfresh') htokens value) hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact hflag
          · exact hflagsM entry hmem)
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
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, hvarName x hx] using hread)
        (hpresent.write decl.fvarId hpresentValue) (hchildren.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted⟩
      rw [hdecl]
      exact .fullApply (h.rel.evalArgs hargs) hcallC
  | @allocatingCall names vars decl function args next hdecl hnonempty hderived htype hconcrete
      hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      obtain ⟨flags, middle, -, hcallChecked, rfl⟩ := letValue_of_call hdecl hnonempty hderived hlet
      have hconsume := consumeArgs_of_call hcallChecked
      obtain ⟨hflagsM, htakesM⟩ := consumeArgs_kinds hconsume h.nodup hflags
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
      rw [hresult] at hrun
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
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · cases hdef : refType decl.type with
            | none => simp [hdef] at htype
            | some definite => simp [freshVar, hdef]; rfl
          · exact hflagsM entry hmem)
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
          · refine ⟨counted.next, ?_⟩
            change (State.write _ decl.fvarId _).read decl.fvarId = _
            simp [State.read, State.write]
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, State.allocate, hvarName x hx] using hread)
        ((hpresent.allocate (object := object) fun fields _ _ hpayload value hmem => by
            rw [hpayload] at hsynchronous
            cases hsynchronous
            cases hmem).write
          decl.fvarId fun address heq => by
            cases heq
            exact Option.isSome_iff_exists.mpr ⟨_, State.allocate_lookup counted _⟩)
        ((hchildren.allocate hsynchronous fun _ hmem => by cases hmem).write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted⟩
      rw [hdecl]
      exact .fullApply (h.rel.evalArgs hargs) (hcallC counted)
  | @taggedCall names vars decl function args next hdecl hnonempty hderived htype hconcrete
      htagged hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      obtain ⟨flags, middle, -, hcallChecked, rfl⟩ := letValue_of_call hdecl hnonempty hderived hlet
      have hconsume := consumeArgs_of_call hcallChecked
      obtain ⟨hflagsM, htakesM⟩ := consumeArgs_kinds hconsume h.nodup hflags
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
        (hpresent.evalArgs_heap (primitives := primitives') (h.rel.evalArgs hargs))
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
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · cases hdef : refType decl.type with
            | none => simp [hdef] at htype
            | some definite => simp [freshVar, hdef]; rfl
          · exact hflagsM entry hmem)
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
          obtain ⟨address, hread⟩ := hvars x hx
          refine ⟨address, ?_⟩
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, hvarName x hx] using hread)
        (hpresent.write decl.fvarId fun address h => absurd h (hnotHeap address))
        (hchildren.write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted⟩
      rw [hdecl]
      exact .fullApply (h.rel.evalArgs hargs) hcallC
  | @joinPoint names vars decl next hswitch hnext _ ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
        obtain ⟨ctx', out', hcheck', -⟩ := checkCodeWithFuel_joinPoint (hswitch fuel) hcheck
        obtain ⟨resultC, hrun, hlifted⟩ := ih ((Exec.joinPoint_iff _ _ _ _ _ _).1 hexec) h hcheck'
          hnames hflags htakes hvars hpresent hchildren
        exact ⟨resultC, .joinPoint hrun, hlifted⟩
  | jump hjumps => exact absurd hjumps Bool.false_ne_true
  | @sharingCall names vars decl function args next hdecl hnonempty hderived htype hshare
      hfresh hnext ih =>
      intro logical result fuel ctx state out frame counted hexec h hcheck hnames hflags htakes
        hvars hpresent hchildren
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨logical', value, hvalue, hrun⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      have hfresh' : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name :=
        fun entry hmem heq => hfresh (heq ▸ hnames entry hmem)
      have hvarName : ∀ x ∈ vars, x.name ≠ decl.fvarId.name := fun x hx =>
        name_ne_of_takesTokenAt hfresh' (htakes x hx)
      obtain ⟨state', hlet, hcheck'⟩ := checkCodeWithFuel_let hcheck
      obtain ⟨flags, middle, -, hcallChecked, rfl⟩ := letValue_of_call hdecl hnonempty hderived hlet
      have hconsume := consumeArgs_of_call hcallChecked
      obtain ⟨hflagsM, htakesM⟩ := consumeArgs_kinds hconsume h.nodup hflags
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
      rw [hsame] at hrun
      obtain ⟨hlive, hcallC⟩ := hcounted counted h.rel hchildren
        (hpresent.evalArgs_heap (primitives := primitives') (h.rel.evalArgs hargs))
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
      obtain ⟨resultC, hrunC, hlifted⟩ := ih hrun h' hcheck'
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact List.mem_cons_self
          · have hkey : entry.1 ∈ middle.map (·.1) := List.mem_map.mpr ⟨entry, hmem, rfl⟩
            rw [keys_consumeArgs hconsume] at hkey
            obtain ⟨entry', hentry', hx'⟩ := List.mem_map.mp hkey
            rw [← hx']
            exact List.mem_cons_of_mem _ (hnames entry' hentry'))
        (fun entry hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · cases hdef : refType decl.type with
            | none => simp [hdef] at htype
            | some definite => simp [freshVar, hdef]; rfl
          · exact hflagsM entry hmem)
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
          · refine ⟨address, ?_⟩
            change (State.write _ decl.fvarId _).read decl.fvarId = _
            simp [State.read, State.write]
          obtain ⟨found, hread⟩ := hvars x hx
          refine ⟨found, ?_⟩
          change (State.write _ decl.fvarId _).read x = _
          simpa [State.read, State.write, hvarName x hx] using hread)
        ((hpresent.increment hstep).write decl.fvarId fun found heq => by
          cases heq
          exact hstep.heap_isSome hstep.heap_isSome_self)
        ((hchildren.increment hstep).write decl.fvarId _)
      refine ⟨resultC, .letStep ?_ hrunC, hlifted⟩
      rw [hdecl]
      exact .fullApply (h.rel.evalArgs hargs) (hcallC counted' hstep)
  | owningCall _ _ _ hsign => simp at hsign
  | closureApplication _ hsigned => obtain ⟨_, hsign⟩ := hsigned; simp at hsign

/-- A `FinalTree` body that the checker accepts from `entry`, whose names are among `names`,
without `flag` kinds, in which the variables `vars` take tokens, lifts (`BodyLifts`, by
`Holds.lift_finalTree`). -/
theorem FinalTree.bodyLifts {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {joins : JoinEnv} {entry : Ownership.State} {names : List Name} {vars : List FVarId}
    {body : Code .impure} {fuel : Nat} {ctx : Ctx} {out : Out}
    (htree : FinalTree primitives primitives' (fun _ => none) (fun _ => []) false names vars body)
    (hbody : checkCodeWithFuel fuel ctx entry body = .ok out)
    (hnames : ∀ pair ∈ entry, pair.1.name ∈ names)
    (hflags : ∀ pair ∈ entry, (pair.2.kind == .flag) = false)
    (htakes : ∀ x ∈ vars, takesTokenAt entry x = true) :
    BodyLifts primitives primitives' byteOrder joins entry vars body :=
  fun _ _ _ _ h hvars hpresent hchildren hrun =>
    Holds.lift_finalTree htree hrun h.toHolds hbody hnames hflags htakes hvars hpresent hchildren

/-- For `jp decl (jmp decl.fvarId args)` that the checker accepts in check mode from a state with
`Tracks` and no reuse cells, whose body is a `FinalTree`, with the entry state `entry` of the
witness: under the premises of `Tracks.lift_jump` on `entry` (which the checker's acceptance
supplies for the join point itself, `checkCodeWithFuel_joinPoint_entry`, and for the variables of
the entry state, `mem_of_entryDomain` and `nodup_of_entryDomain`), every logical run lifts
to a counted run with the concrete `dec` and the same outcome (`Lifted`). -/
theorem Tracks.lift_joinPoint {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {joins : JoinEnv} {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {logical counted : Runtime.State} {decl : FunDecl .impure}
    {args : Array (Arg .impure)} {out : Out} {entry : Ownership.Entry} {names : List Name}
    {vars : List FVarId} {result : ExecResult (ghostRC (model primitives))}
    (h : Tracks byteOrder state frame [] logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jp decl (.jmp decl.fvarId args))
      result)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jp decl (.jmp decl.fvarId args)) = .ok out)
    (hsearch : ctx.search = false)
    (hswitch : resetSwitchOf? fuel decl (.jmp decl.fvarId args) = none)
    (hwitness : ctx.entries.lookup decl.fvarId = some entry)
    (htree : FinalTree primitives primitives' (fun _ => none) (fun _ => []) false names vars
      decl.value)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ decl.params.toList, x.name ≠ param.fvarId.name)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (horigins : EntryOrigins ⟨decl.params.toList, state.map (·.1), entry⟩)
    (hpersistent : ∀ param arg, (param, arg) ∈ decl.params.toList.zip args.toList →
      ((entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .persistent →
      ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
        counted.Persistent value)
    (hnames : ∀ pair ∈ entry, pair.1.name ∈ names)
    (hflags : ∀ pair ∈ entry, (pair.2.kind == .flag) = false)
    (htakes : ∀ x ∈ vars, takesTokenAt entry x = true)
    (hvars : ∀ values bound, EvalArgs (ghostRC (model primitives)) logical args.toList values →
      CertiLean.bindParams (ghostRC (model primitives)) decl.params.toList values logical =
        some bound →
      ∀ x ∈ vars, ∃ address, bound.read x = some (.heap address))
    (hpresent : ObjectsPresent counted) (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jp decl (.jmp decl.fvarId args)) resultC ∧ Lifted frame result resultC := by
  obtain ⟨entry', hwitness', hdomain, hkinds, ⟨outBody, hbody⟩, hnext⟩ :=
    checkCodeWithFuel_joinPoint_entry hswitch hsearch hcheck
  rw [hwitness] at hwitness'
  cases hwitness'
  cases fuel with
  | zero => simp [checkCodeWithFuel] at hnext
  | succ fuel =>
    obtain ⟨resultC, hrun, hlifted⟩ := h.lift_jump (joins := joins.insert decl)
      (join := ⟨decl.params.toList, state.map (·.1), entry⟩)
      ((Exec.joinPoint_iff _ _ _ _ _ _).1 hexec) hnext hsearch (by simp [List.lookup])
      (by simp [JoinEnv.insert]) rfl (htree.bodyLifts hbody hnames hflags htakes) hkinds hfresh
      hnodup (nodup_of_entryDomain hdomain h.nodup hnodup hfresh)
      (mem_of_entryDomain hdomain h.nodup hnodup hfresh) horigins (fun x hx => hx) hpersistent
      hvars hpresent hchildren
    exact ⟨resultC, .joinPoint hrun, hlifted⟩


/-- The facts about a join point `join` of the checker's context that `Tracks.lift_jump` needs
and that the checker's acceptance of its `jp` gives: the entry kinds of its parameters
(`paramEntryKind`), distinct parameter names, distinct entry variables, entry variables in its
domain or among its parameters, and `EntryOrigins`. -/
def JoinReady (join : Join) : Prop :=
  join.params.all (fun param => match join.entry.lookup param.fvarId with
      | some var => paramEntryKind param var
      | none => false) = true ∧
    (join.params.map (·.fvarId.name)).Nodup ∧ (join.entry.map (·.1)).Nodup ∧
    (∀ x ∈ join.entry.map (·.1), x ∈ join.domain ∨ x ∈ join.params.map (·.fvarId)) ∧
    EntryOrigins join

/-- `JoinsLift primitives primitives' byteOrder objects joins cjoins`: every join point `join` of
the checker's context `cjoins` (newest first) is `JoinReady` and has a declaration in `joins`
with its parameters whose body lifts from its entry state when the variables `objects join` hold
objects (`BodyLifts`), under every join environment in which the older join points (those in
scope at its definition) lift. -/
def JoinsLift (primitives primitives' : Primitives) (byteOrder : ByteOrder)
    (objects : Join → List FVarId) : JoinEnv → List (FVarId × Join) → Prop
  | _, [] => True
  | joins, (target, join) :: rest =>
      JoinsLift primitives primitives' byteOrder objects joins rest ∧ JoinReady join ∧
        ∃ decl, joins target = some decl ∧ decl.params.toList = join.params ∧
          ∀ joins', JoinsLift primitives primitives' byteOrder objects joins' rest →
            BodyLifts primitives primitives' byteOrder joins' join.entry (objects join) decl.value

/-- `JoinsLift` passes to a join environment that agrees on the join points of the context. -/
theorem JoinsLift.congr {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {objects : Join → List FVarId} :
    ∀ {cjoins : List (FVarId × Join)} {joins joins' : JoinEnv},
      JoinsLift primitives primitives' byteOrder objects joins cjoins →
      (∀ x ∈ cjoins.map (·.1), joins' x = joins x) →
      JoinsLift primitives primitives' byteOrder objects joins' cjoins
  | [], _, _, _, _ => trivial
  | (target, _) :: _, _, _, ⟨hrest, hready, decl, hdecl, hparams, hlifts⟩, hagree =>
      ⟨JoinsLift.congr hrest fun x hx => hagree x (List.mem_cons_of_mem _ hx), hready,
        decl, (hagree target List.mem_cons_self).trans hdecl, hparams, hlifts⟩

/-- A join point whose variable is not in the context keeps `JoinsLift` of the context. -/
theorem JoinsLift.insert {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {objects : Join → List FVarId} {cjoins : List (FVarId × Join)} {joins : JoinEnv}
    {decl : FunDecl .impure} (h : JoinsLift primitives primitives' byteOrder objects joins cjoins)
    (hfresh : decl.fvarId ∉ cjoins.map (·.1)) :
    JoinsLift primitives primitives' byteOrder objects (joins.insert decl) cjoins :=
  h.congr fun x hx => by
    have hne : (x == decl.fvarId) = false := by
      cases hb : (x == decl.fvarId)
      · rfl
      · exact absurd ((beq_iff_eq.mp hb) ▸ hx) hfresh
    simp [JoinEnv.insert, hne]

/-- The join point that the context gives `target` is `JoinReady` and has a declaration whose
body lifts under `joins` itself. -/
theorem JoinsLift.lookup {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {objects : Join → List FVarId} {joins : JoinEnv} :
    ∀ {cjoins : List (FVarId × Join)} {target : FVarId} {join : Join},
      JoinsLift primitives primitives' byteOrder objects joins cjoins →
      cjoins.lookup target = some join →
      JoinReady join ∧ ∃ decl, joins target = some decl ∧ decl.params.toList = join.params ∧
        BodyLifts primitives primitives' byteOrder joins join.entry (objects join) decl.value
  | [], _, _, _, hlookup => by simp at hlookup
  | (k, _) :: rest, target, join, ⟨hrest, hready, decl, hdecl, hparams, hlifts⟩, hlookup => by
      by_cases hk : target = k
      · subst hk
        simp [List.lookup] at hlookup
        subst hlookup
        exact ⟨hready, decl, hdecl, hparams, hlifts joins hrest⟩
      · have hne : (target == k) = false := by simp [hk]
        simp only [List.lookup, hne] at hlookup
        exact JoinsLift.lookup hrest hlookup

/-- The jump case for every join context: for a jump `jmp target args` that the checker accepts
in check mode from a state with `Tracks` and no reuse cells, under a join environment in which
the join points of the checker's context lift (`JoinsLift`), when the site's variables include the
domain of the join point, the parameter names are fresh, the arguments of scalar or persistent
parameters are persistent and the variables `objects join` hold objects after the binding of the
parameters, every logical run of the jump lifts to a counted run with the concrete `dec` and the
same outcome (`Lifted`, with the frame of the site). -/
theorem JoinsLift.lift_jump {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {objects : Join → List FVarId} {joins : JoinEnv} {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {frame : List Runtime.Value} {logical counted : Runtime.State}
    {target : FVarId} {args : Array (Arg .impure)} {out : Out} {join : Join}
    {result : ExecResult (ghostRC (model primitives))}
    (hjoins : JoinsLift primitives primitives' byteOrder objects joins ctx.joins)
    (h : Tracks byteOrder state frame [] logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jmp target args) result)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ join.params, x.name ≠ param.fvarId.name)
    (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1))
    (hpersistent : ∀ param arg, (param, arg) ∈ join.params.zip args.toList →
      ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .persistent →
      ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
        counted.Persistent value)
    (hvars : ∀ values bound, EvalArgs (ghostRC (model primitives)) logical args.toList values →
      CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
        some bound →
      ∀ x ∈ objects join, ∃ address, bound.read x = some (.heap address))
    (hpresent : ObjectsPresent counted) (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jmp target args) resultC ∧ Lifted frame result resultC :=
  have ⟨⟨hentry, hnodup, hnodupEntry, hentryKeys, horigins⟩, _, hdecl, hparams, hlifts⟩ :=
    hjoins.lookup hjoin
  h.lift_jump hexec hcheck hsearch hjoin hdecl hparams hlifts hentry hfresh hnodup hnodupEntry
    hentryKeys horigins hscope hpersistent hvars hpresent hchildren


/-- The join-point case for every join context: when the checker accepts `jp decl next` that no
`isShared` switch follows with `fuel + 1` in check mode, from a state with distinct variables
whose names differ from the parameter names, under a join environment in which the join points
of the context lift (`JoinsLift`), and `decl.fvarId` is not one of them, with the entry state
`entry` of the witness, a `FinalTree` body over the variables `objects join` that take tokens
there (for the new join point `join`) and `EntryOrigins`, the checker accepts `next` under the
extended context, in which the join points lift under the extended join environment. -/
theorem JoinsLift.joinPoint {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {objects : Join → List FVarId} {joins : JoinEnv} {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {decl : FunDecl .impure} {next : Code .impure} {out : Out}
    {entry : Ownership.Entry} {names : List Name}
    (hjoins : JoinsLift primitives primitives' byteOrder objects joins ctx.joins)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = none)
    (hwitness : ctx.entries.lookup decl.fvarId = some entry)
    (hnew : decl.fvarId ∉ ctx.joins.map (·.1)) (hnodupState : (state.map (·.1)).Nodup)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ decl.params.toList, x.name ≠ param.fvarId.name)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (htree : FinalTree primitives primitives' (fun _ => none) (fun _ => []) false names
      (objects ⟨decl.params.toList, state.map (·.1), entry⟩) decl.value)
    (horigins : EntryOrigins ⟨decl.params.toList, state.map (·.1), entry⟩)
    (hnames : ∀ pair ∈ entry, pair.1.name ∈ names)
    (hflags : ∀ pair ∈ entry, (pair.2.kind == .flag) = false)
    (htakes : ∀ x ∈ objects ⟨decl.params.toList, state.map (·.1), entry⟩,
      takesTokenAt entry x = true) :
    checkCodeWithFuel fuel { ctx with joins := (decl.fvarId,
        ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins } state next = .ok out ∧
      JoinsLift primitives primitives' byteOrder objects (joins.insert decl)
        ((decl.fvarId, ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins) := by
  obtain ⟨entry', hwitness', hdomain, hkinds, ⟨_, hbody⟩, hnext⟩ :=
    checkCodeWithFuel_joinPoint_entry hswitch hsearch hcheck
  rw [hwitness] at hwitness'
  cases hwitness'
  exact ⟨hnext, hjoins.insert hnew, ⟨hkinds, hnodup,
    nodup_of_entryDomain hdomain hnodupState hnodup hfresh,
    mem_of_entryDomain hdomain hnodupState hnodup hfresh, horigins⟩, decl,
    by simp [JoinEnv.insert], rfl, fun _ _ => htree.bodyLifts hbody hnames hflags htakes⟩


/-- `JoinsLift.joinPoint` followed by `JoinsLift.lift_jump`: for `jp decl (jmp target args)` that
the checker accepts in check mode from a state with `Tracks` and no reuse cells, under a join
environment in which the join points of the context lift, with a `FinalTree` body of `decl`, when
`target` is `decl` or any older join point `join` of the context and the premises of
`JoinsLift.lift_jump` hold for `join`, every logical run lifts to a counted run with the concrete
`dec` and the same outcome (`Lifted`). -/
theorem JoinsLift.lift_joinPoint {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {objects : Join → List FVarId} {joins : JoinEnv} {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {frame : List Runtime.Value} {logical counted : Runtime.State}
    {decl : FunDecl .impure} {target : FVarId} {args : Array (Arg .impure)} {out : Out}
    {entry : Ownership.Entry} {names : List Name} {join : Join}
    {result : ExecResult (ghostRC (model primitives))}
    (hjoins : JoinsLift primitives primitives' byteOrder objects joins ctx.joins)
    (h : Tracks byteOrder state frame [] logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jp decl (.jmp target args)) result)
    (hcheck : checkCodeWithFuel (fuel + 2) ctx state (.jp decl (.jmp target args)) = .ok out)
    (hsearch : ctx.search = false)
    (hswitch : resetSwitchOf? (fuel + 1) decl (.jmp target args) = none)
    (hwitness : ctx.entries.lookup decl.fvarId = some entry)
    (hnew : decl.fvarId ∉ ctx.joins.map (·.1))
    (hfreshDecl : ∀ x ∈ state.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (htree : FinalTree primitives primitives' (fun _ => none) (fun _ => []) false names
      (objects ⟨decl.params.toList, state.map (·.1), entry⟩) decl.value)
    (horigins : EntryOrigins ⟨decl.params.toList, state.map (·.1), entry⟩)
    (hnames : ∀ pair ∈ entry, pair.1.name ∈ names)
    (hflags : ∀ pair ∈ entry, (pair.2.kind == .flag) = false)
    (htakes : ∀ x ∈ objects ⟨decl.params.toList, state.map (·.1), entry⟩,
      takesTokenAt entry x = true)
    (hjoin : ((decl.fvarId, ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins).lookup
      target = some join)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ join.params, x.name ≠ param.fvarId.name)
    (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1))
    (hpersistent : ∀ param arg, (param, arg) ∈ join.params.zip args.toList →
      ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .persistent →
      ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
        counted.Persistent value)
    (hvars : ∀ values bound, EvalArgs (ghostRC (model primitives)) logical args.toList values →
      CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
        some bound →
      ∀ x ∈ objects join, ∃ address, bound.read x = some (.heap address))
    (hpresent : ObjectsPresent counted) (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jp decl (.jmp target args)) resultC ∧ Lifted frame result resultC := by
  obtain ⟨hnext, hjoins'⟩ := hjoins.joinPoint hcheck hsearch hswitch hwitness hnew h.nodup
    hfreshDecl hnodup htree horigins hnames hflags htakes
  obtain ⟨resultC, hrun, hlifted⟩ := hjoins'.lift_jump h
    ((Exec.joinPoint_iff _ _ _ _ _ _).1 hexec) hnext hsearch hjoin hfresh hscope hpersistent hvars
    hpresent hchildren
  exact ⟨resultC, .joinPoint hrun, hlifted⟩

end CertiLean.Source.Ownership.Invariant
