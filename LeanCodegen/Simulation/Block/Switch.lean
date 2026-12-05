/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Semantics.Eval
import LeanCodegen.EmitC.Direct
import LeanCodegen.ToClight.Expr

/-!
# Emitted case dispatch and source selection

Equations for how the emitter compiles a `cases` node, and agreement of the emitted code
with source alternative selection. `emitTag_object` and `emitTag_scalar` give the
emitted discriminant tag, and `selectSurfaceSwitch` with its case and default parts is
the Surface-C counterpart of Clight's label search, returning the selected arm suffix so
fallthrough is kept. The `emitSwitchArms` lemmas show that, with explicit labels or with
the final label replaced by `default`, the emitted arm list selects the body chosen by
`selectAlt?`.

`SwitchArmsLowering` certifies the checked lowering of an arm list and shows that case,
default and full switch selection survive it; `selectedSwitchArmLowering` combines both
steps. `caseAlternativesUseSwitch` decides between the general switch and the two
optimized `if` shapes, with `emitCaseAlternatives` and `emitCases` equations for each
route and the source selection facts `selectAlt?_twoConstructors` and
`selectAlt?_constructorDefault`. Finally, every successful `emitCode` result is a code
block.
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
Tag emission for an object-valued discriminant.
-/
theorem emitTag_object
    (context : Direct.Context)
    (discriminant : FVarId)
    (value : Surface.Expr)
    (type : Lean.Expr)
    (hlocal :
      context.local discriminant = .ok value)
    (htype :
      context.localType discriminant = some type)
    (hobject :
      Direct.isObjectType type = true) :
    Direct.emitTag context discriminant =
      .ok
        (Direct.runtimeCall "lean_obj_tag" (.int .unsigned)
          [value]) := by
  simp [Direct.emitTag, hlocal, htype, hobject,
    Functor.map, Except.map]

/--
Tag emission for a scalar-valued discriminant.
-/
theorem emitTag_scalar
    (context : Direct.Context)
    (discriminant : FVarId)
    (value : Surface.Expr)
    (type : Lean.Expr)
    (hlocal :
      context.local discriminant = .ok value)
    (htype :
      context.localType discriminant = some type)
    (hscalar :
      Direct.isObjectType type = false) :
    Direct.emitTag context discriminant = .ok value := by
  simp [Direct.emitTag, hlocal, htype, hscalar]

/--
Surface-C counterpart of Clight's case-label search. The result is the
selected arm suffix, so the definition retains C switch fallthrough exactly.
-/
def selectSurfaceSwitchCase
    (tag : Nat) :
    List (Option Nat × List Surface.Statement) →
      Option (List (Option Nat × List Surface.Statement))
  | [] =>
      none
  | (none, _) :: arms =>
      selectSurfaceSwitchCase tag arms
  | arms@((some candidate, _) :: tail) =>
      if candidate = tag then some arms
      else selectSurfaceSwitchCase tag tail

/-- Surface-C counterpart of Clight's default-label search. -/
def selectSurfaceSwitchDefault :
    List (Option Nat × List Surface.Statement) →
      List (Option Nat × List Surface.Statement)
  | [] =>
      []
  | arms@((none, _) :: _) =>
      arms
  | (some _, _) :: tail =>
      selectSurfaceSwitchDefault tail

/-- Surface-C switch selection, including the selected suffix. -/
def selectSurfaceSwitch
    (tag : Nat)
    (arms : List (Option Nat × List Surface.Statement)) :
    List (Option Nat × List Surface.Statement) :=
  match selectSurfaceSwitchCase tag arms with
  | some selected => selected
  | none => selectSurfaceSwitchDefault arms

/-- A switch arm whose label differs from the tag is skipped by `selectSurfaceSwitch`. -/
theorem selectSurfaceSwitch_cons_case_ne
    (tag candidate : Nat)
    (statements : List Surface.Statement)
    (arms : List (Option Nat × List Surface.Statement))
    (hne : candidate ≠ tag) :
    selectSurfaceSwitch tag
        ((some candidate, statements) :: arms) =
      selectSurfaceSwitch tag arms := by
  simp [selectSurfaceSwitch, selectSurfaceSwitchCase,
    selectSurfaceSwitchDefault, hne]

/--
When the switch emitter keeps every constructor label explicit,
successful source constructor lookup selects the exact emitted `emitCode`
body in the Surface-C arm list.
-/
theorem emitSwitchArms_false_findCtorBody?_some
    {context : Direct.Context}
    {tag : Nat}
    {alternatives : List (Alt .impure)}
    {body : Code .impure}
    {arms : List (Option Nat × List Surface.Statement)}
    (hemitted :
      Direct.emitSwitchArms context false alternatives =
        .ok arms)
    (hfind :
      findCtorBody? tag alternatives = some body) :
    ∃ surfaceBody tail,
      Direct.emitCode context body = .ok surfaceBody ∧
        selectSurfaceSwitchCase tag arms =
          some ((some tag, [surfaceBody]) :: tail) := by
  induction alternatives generalizing body arms with
  | nil =>
      simp [findCtorBody?] at hfind
  | cons alternative alternatives induction =>
      cases alternative with
      | alt _ _ _ impossible =>
          cases impossible
      | ctorAlt info code =>
          cases alternatives with
          | nil =>
              by_cases htag : info.cidx = tag
              · have hsome : some code = some body := by
                  simpa [findCtorBody?, htag] using hfind
                have hbody : code = body :=
                  Option.some.inj hsome
                subst body
                cases hcode : Direct.emitCode context code with
                | error error =>
                    simp only [Direct.emitSwitchArms, hcode] at hemitted
                    cases hemitted
                | ok surfaceBody =>
                    simp only [Direct.emitSwitchArms, hcode] at hemitted
                    injection hemitted with hequal
                    subst arms
                    subst tag
                    exact
                      ⟨surfaceBody, [],
                        rfl,
                        by simp [selectSurfaceSwitchCase]⟩
              · simp [findCtorBody?, htag] at hfind
          | cons next alternatives =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  cases hrest :
                      Direct.emitSwitchArms context false
                        (next :: alternatives) with
                  | error error =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      cases hemitted
                  | ok rest =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      injection hemitted with hequal
                      subst arms
                      by_cases htag : info.cidx = tag
                      · have hsome : some code = some body := by
                          simpa [findCtorBody?, htag] using hfind
                        have hbody : code = body :=
                          Option.some.inj hsome
                        subst body
                        subst tag
                        exact
                          ⟨surfaceBody, rest,
                            hcode,
                            by simp [selectSurfaceSwitchCase]⟩
                      · have htailFind :
                            findCtorBody? tag (next :: alternatives) =
                              some body := by
                          simpa [findCtorBody?, htag] using hfind
                        obtain
                            ⟨selectedBody, tail,
                              hselectedBody, hselection⟩ :=
                          induction hrest htailFind
                        exact
                          ⟨selectedBody, tail, hselectedBody,
                            by
                              simpa [selectSurfaceSwitchCase, htag] using
                                hselection⟩
      | default code =>
          cases alternatives with
          | nil =>
              simp [findCtorBody?] at hfind
          | cons next alternatives =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  cases hrest :
                      Direct.emitSwitchArms context false
                        (next :: alternatives) with
                  | error error =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      cases hemitted
                  | ok rest =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      injection hemitted with hequal
                      subst arms
                      have htailFind :
                          findCtorBody? tag (next :: alternatives) =
                            some body := by
                        simpa [findCtorBody?] using hfind
                      obtain
                          ⟨selectedBody, tail,
                            hselectedBody, hselection⟩ :=
                        induction hrest htailFind
                      exact
                        ⟨selectedBody, tail, hselectedBody,
                          by
                            simpa [selectSurfaceSwitchCase] using
                              hselection⟩

/--
If source constructor lookup fails, the explicit-label Surface-C arm list has
no matching case label either.
-/
theorem emitSwitchArms_false_findCtorBody?_none
    {context : Direct.Context}
    {tag : Nat}
    {alternatives : List (Alt .impure)}
    {arms : List (Option Nat × List Surface.Statement)}
    (hemitted :
      Direct.emitSwitchArms context false alternatives =
        .ok arms)
    (hfind :
      findCtorBody? tag alternatives = none) :
    selectSurfaceSwitchCase tag arms = none := by
  induction alternatives generalizing arms with
  | nil =>
      simp only [Direct.emitSwitchArms] at hemitted
      injection hemitted with hequal
      subst arms
      rfl
  | cons alternative alternatives induction =>
      cases alternative with
      | alt _ _ _ impossible =>
          cases impossible
      | ctorAlt info code =>
          have htag : info.cidx ≠ tag := by
            intro hequal
            simp [findCtorBody?, hequal] at hfind
          cases alternatives with
          | nil =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  injection hemitted with hequal
                  subst arms
                  simp [selectSurfaceSwitchCase, htag]
          | cons next alternatives =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  cases hrest :
                      Direct.emitSwitchArms context false
                        (next :: alternatives) with
                  | error error =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      cases hemitted
                  | ok rest =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      injection hemitted with hequal
                      subst arms
                      have htailFind :
                          findCtorBody? tag (next :: alternatives) =
                            none := by
                        simpa [findCtorBody?, htag] using hfind
                      have htailSelection :=
                        induction hrest htailFind
                      simpa [selectSurfaceSwitchCase, htag] using
                        htailSelection
      | default code =>
          cases alternatives with
          | nil =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  injection hemitted with hequal
                  subst arms
                  rfl
          | cons next alternatives =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  cases hrest :
                      Direct.emitSwitchArms context false
                        (next :: alternatives) with
                  | error error =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      cases hemitted
                  | ok rest =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      injection hemitted with hequal
                      subst arms
                      have htailFind :
                          findCtorBody? tag (next :: alternatives) =
                            none := by
                        simpa [findCtorBody?] using hfind
                      have htailSelection :=
                        induction hrest htailFind
                      simpa [selectSurfaceSwitchCase] using
                        htailSelection

/--
With explicit constructor labels, source default lookup selects the exact
first emitted Surface-C default body.
-/
theorem emitSwitchArms_false_findDefaultBody?_some
    {context : Direct.Context}
    {alternatives : List (Alt .impure)}
    {body : Code .impure}
    {arms : List (Option Nat × List Surface.Statement)}
    (hemitted :
      Direct.emitSwitchArms context false alternatives =
        .ok arms)
    (hfind :
      findDefaultBody? alternatives = some body) :
    ∃ surfaceBody tail,
      Direct.emitCode context body = .ok surfaceBody ∧
        selectSurfaceSwitchDefault arms =
          (none, [surfaceBody]) :: tail := by
  induction alternatives generalizing body arms with
  | nil =>
      simp [findDefaultBody?] at hfind
  | cons alternative alternatives induction =>
      cases alternative with
      | alt _ _ _ impossible =>
          cases impossible
      | ctorAlt info code =>
          cases alternatives with
          | nil =>
              simp [findDefaultBody?] at hfind
          | cons next alternatives =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  cases hrest :
                      Direct.emitSwitchArms context false
                        (next :: alternatives) with
                  | error error =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      cases hemitted
                  | ok rest =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      injection hemitted with hequal
                      subst arms
                      have htailFind :
                          findDefaultBody? (next :: alternatives) =
                            some body := by
                        simpa [findDefaultBody?] using hfind
                      obtain
                          ⟨selectedBody, tail,
                            hselectedBody, hselection⟩ :=
                        induction hrest htailFind
                      exact
                        ⟨selectedBody, tail, hselectedBody,
                          by
                            simpa [selectSurfaceSwitchDefault] using
                              hselection⟩
      | default code =>
          have hsome : some code = some body := by
            simpa [findDefaultBody?] using hfind
          have hbody : code = body :=
            Option.some.inj hsome
          subst body
          cases alternatives with
          | nil =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  injection hemitted with hequal
                  subst arms
                  exact
                    ⟨surfaceBody, [], rfl,
                      by simp [selectSurfaceSwitchDefault]⟩
          | cons next alternatives =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  cases hrest :
                      Direct.emitSwitchArms context false
                        (next :: alternatives) with
                  | error error =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      cases hemitted
                  | ok rest =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      injection hemitted with hequal
                      subst arms
                      exact
                        ⟨surfaceBody, rest, rfl,
                          by simp [selectSurfaceSwitchDefault]⟩

/--
Source selection agrees with a switch arm list when the
emitter retains every constructor label.
-/
theorem emitSwitchArms_false_selectAlt?_some
    {context : Direct.Context}
    {tag : Nat}
    {alternatives : List (Alt .impure)}
    {body : Code .impure}
    {arms : List (Option Nat × List Surface.Statement)}
    (hemitted :
      Direct.emitSwitchArms context false alternatives =
        .ok arms)
    (hselect :
      selectAlt? tag alternatives = some body) :
    ∃ surfaceBody label tail,
      Direct.emitCode context body = .ok surfaceBody ∧
        selectSurfaceSwitch tag arms =
          (label, [surfaceBody]) :: tail := by
  unfold selectAlt? at hselect
  cases hctor :
      findCtorBody? tag alternatives with
  | some selectedBody =>
      rw [hctor] at hselect
      have hbody : selectedBody = body :=
        Option.some.inj hselect
      subst body
      obtain
          ⟨surfaceBody, tail, hbodyEmission, hcase⟩ :=
        emitSwitchArms_false_findCtorBody?_some hemitted hctor
      exact
        ⟨surfaceBody, some tag, tail, hbodyEmission,
          by simp [selectSurfaceSwitch, hcase]⟩
  | none =>
      rw [hctor] at hselect
      have hcase :=
        emitSwitchArms_false_findCtorBody?_none hemitted hctor
      obtain
          ⟨surfaceBody, tail, hbodyEmission, hdefault⟩ :=
        emitSwitchArms_false_findDefaultBody?_some hemitted hselect
      exact
        ⟨surfaceBody, none, tail, hbodyEmission,
          by simp [selectSurfaceSwitch, hcase, hdefault]⟩

/--
Absence of every default alternative is reflected by source default lookup.
-/
theorem findDefaultBody?_eq_none_of_any_default_eq_false
    {alternatives : List (Alt .impure)}
    (hdefault :
      alternatives.any
          (fun alternative =>
            alternative matches .default ..) =
        false) :
    findDefaultBody? alternatives = none := by
  induction alternatives with
  | nil =>
      rfl
  | cons alternative alternatives induction =>
      cases alternative with
      | alt _ _ _ impossible =>
          cases impossible
      | ctorAlt info code =>
          have htailDefault :
              alternatives.any
                  (fun alternative =>
                    alternative matches .default ..) =
                false := by
            simpa using hdefault
          simpa [findDefaultBody?] using induction htailDefault
      | default code =>
          simp at hdefault

/--
When the emitter replaces the final constructor label by C's
`default`, a successful constructor lookup still selects the exact emitted
body. The no-default premise is the condition checked by
`switchReplacesFinal`.
-/
theorem emitSwitchArms_true_findCtorBody?_some
    {context : Direct.Context}
    {tag : Nat}
    {alternatives : List (Alt .impure)}
    {body : Code .impure}
    {arms : List (Option Nat × List Surface.Statement)}
    (hemitted :
      Direct.emitSwitchArms context true alternatives =
        .ok arms)
    (hfind :
      findCtorBody? tag alternatives = some body)
    (hdefault :
      findDefaultBody? alternatives = none) :
    ∃ surfaceBody label tail,
      Direct.emitCode context body = .ok surfaceBody ∧
        selectSurfaceSwitch tag arms =
          (label, [surfaceBody]) :: tail := by
  induction alternatives generalizing body arms with
  | nil =>
      simp [findCtorBody?] at hfind
  | cons alternative alternatives induction =>
      cases alternative with
      | alt _ _ _ impossible =>
          cases impossible
      | default code =>
          simp [findDefaultBody?] at hdefault
      | ctorAlt info code =>
          cases alternatives with
          | nil =>
              by_cases htag : info.cidx = tag
              · have hsome : some code = some body := by
                  simpa [findCtorBody?, htag] using hfind
                have hbody : code = body :=
                  Option.some.inj hsome
                subst body
                cases hcode : Direct.emitCode context code with
                | error error =>
                    simp only [Direct.emitSwitchArms, hcode] at hemitted
                    cases hemitted
                | ok surfaceBody =>
                    simp only [Direct.emitSwitchArms, hcode] at hemitted
                    injection hemitted with hequal
                    subst arms
                    exact
                      ⟨surfaceBody, none, [], rfl,
                        by
                          simp [selectSurfaceSwitch,
                            selectSurfaceSwitchCase,
                            selectSurfaceSwitchDefault]⟩
              · simp [findCtorBody?, htag] at hfind
          | cons next alternatives =>
              cases hcode : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hcode] at hemitted
                  cases hemitted
              | ok surfaceBody =>
                  cases hrest :
                      Direct.emitSwitchArms context true
                        (next :: alternatives) with
                  | error error =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      cases hemitted
                  | ok rest =>
                      simp only [Direct.emitSwitchArms, hcode, hrest]
                        at hemitted
                      injection hemitted with hequal
                      subst arms
                      by_cases htag : info.cidx = tag
                      · have hsome : some code = some body := by
                          simpa [findCtorBody?, htag] using hfind
                        have hbody : code = body :=
                          Option.some.inj hsome
                        subst body
                        subst tag
                        exact
                          ⟨surfaceBody, some info.cidx, rest, hcode,
                            by
                              simp [selectSurfaceSwitch,
                                selectSurfaceSwitchCase]⟩
                      · have htailFind :
                            findCtorBody? tag (next :: alternatives) =
                              some body := by
                          simpa [findCtorBody?, htag] using hfind
                        have htailDefault :
                            findDefaultBody? (next :: alternatives) =
                              none := by
                          simpa [findDefaultBody?] using hdefault
                        obtain
                            ⟨selectedBody, label, tail,
                              hselectedBody, hselection⟩ :=
                          induction hrest htailFind htailDefault
                        exact
                          ⟨selectedBody, label, tail, hselectedBody,
                            by
                              simpa only [
                                selectSurfaceSwitch_cons_case_ne
                                  tag info.cidx [surfaceBody] rest htag]
                                using hselection⟩

/--
The exact switch-arm list produced with `switchReplacesFinal` selects the
same body as LCNF `selectAlt?`.
-/
theorem emitSwitchArms_selectAlt?_some
    {context : Direct.Context}
    {tag : Nat}
    {alternatives : List (Alt .impure)}
    {body : Code .impure}
    {arms : List (Option Nat × List Surface.Statement)}
    (hemitted :
      Direct.emitSwitchArms context
          (Direct.switchReplacesFinal alternatives)
          alternatives =
        .ok arms)
    (hselect :
      selectAlt? tag alternatives = some body) :
    ∃ surfaceBody label tail,
      Direct.emitCode context body = .ok surfaceBody ∧
        selectSurfaceSwitch tag arms =
          (label, [surfaceBody]) :: tail := by
  cases hreplace :
      Direct.switchReplacesFinal alternatives with
  | false =>
      exact
        emitSwitchArms_false_selectAlt?_some
          (by simpa [hreplace] using hemitted) hselect
  | true =>
      have hany :
          alternatives.any
              (fun alternative =>
                alternative matches .default ..) =
            false := by
        have hreplaceReady := hreplace
        simp [Direct.switchReplacesFinal] at hreplaceReady
        rw [List.any_eq_false]
        intro alternative hmember htrue
        have hfalse :=
          hreplaceReady.1 alternative hmember
        have impossible : true = false :=
          htrue.symm.trans hfalse
        cases impossible
      have hdefault :
          findDefaultBody? alternatives = none :=
        findDefaultBody?_eq_none_of_any_default_eq_false hany
      unfold selectAlt? at hselect
      rw [hdefault] at hselect
      cases hctor :
          findCtorBody? tag alternatives with
      | none =>
          rw [hctor] at hselect
          cases hselect
      | some selectedBody =>
          rw [hctor] at hselect
          have hbody : selectedBody = body :=
            Option.some.inj hselect
          subst body
          exact
            emitSwitchArms_true_findCtorBody?_some
              (by simpa [hreplace] using hemitted)
              hctor hdefault

/--
State-indexed certificate for the checked lowering of a Surface-C switch arm
list. Labels use the exact `Nat`-to-`Int` conversion performed by
`ToClight.lowerArms`, and each body retains its intermediate lowering state.
-/
inductive SwitchArmsLowering
    (context : ToClight.Context) :
    ToClight.State →
      List (Option Nat × List Surface.Statement) →
      Clight.LabeledStatements →
      ToClight.State → Prop where
  | nil (state : ToClight.State) :
      SwitchArmsLowering context state [] .nil state
  | cons
      {initialState middleState finalState : ToClight.State}
      {label : Option Nat}
      {body : List Surface.Statement}
      {arms : List (Option Nat × List Surface.Statement)}
      {bodyStatements : List Clight.Statement}
      {tail : Clight.LabeledStatements}
      (hbody :
        (ToClight.lowerStatements context body).run initialState =
          .ok (bodyStatements, middleState))
      (htail :
        SwitchArmsLowering context middleState arms tail finalState) :
      SwitchArmsLowering context initialState
        ((label, body) :: arms)
        (.cons (label.map Int.ofNat)
          (Clight.Statement.sourceSeq bodyStatements) tail)
        finalState

/-- Every successful `lowerArms` call yields the exact certificate. -/
theorem SwitchArmsLowering.of_lowerArms
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (hlowering :
      (ToClight.lowerArms context surfaceArms).run initialState =
        .ok (clightArms, finalState)) :
    SwitchArmsLowering context initialState surfaceArms
      clightArms finalState := by
  induction surfaceArms generalizing
      initialState finalState clightArms with
  | nil =>
      simp only [ToClight.lowerArms, StateT.run_pure] at hlowering
      cases hlowering
      exact .nil initialState
  | cons arm surfaceArms induction =>
      rcases arm with ⟨label, body⟩
      simp only [ToClight.lowerArms, StateT.run_bind] at hlowering
      cases hbody :
          (ToClight.lowerStatements context body).run initialState with
      | error error =>
          rw [hbody] at hlowering
          cases hlowering
      | ok bodyResult =>
          rcases bodyResult with ⟨bodyStatements, middleState⟩
          rw [hbody] at hlowering
          simp only [Bind.bind, Pure.pure, Except.bind] at hlowering
          cases htail :
              (ToClight.lowerArms context surfaceArms).run
                middleState with
          | error error =>
              rw [htail] at hlowering
              cases hlowering
          | ok tailResult =>
              rcases tailResult with ⟨tail, tailState⟩
              rw [htail] at hlowering
              simp at hlowering
              cases hlowering
              exact
                .cons hbody
                  (induction htail)

/--
A successful Surface-C case-label search is preserved by checked Clight arm
lowering, including the selected suffix and its initial lowering state.
-/
theorem SwitchArmsLowering.selectCase_some
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceArms selectedSurfaceArms :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (lowering :
      SwitchArmsLowering context initialState surfaceArms
        clightArms finalState)
    {tag : Nat}
    (hselect :
      selectSurfaceSwitchCase tag surfaceArms =
        some selectedSurfaceArms) :
    ∃ selectedInitialState selectedClightArms,
      ClightSemantics.selectSwitchCase (Int.ofNat tag) clightArms =
          some selectedClightArms ∧
        SwitchArmsLowering context selectedInitialState
          selectedSurfaceArms selectedClightArms finalState := by
  induction lowering with
  | nil =>
      simp [selectSurfaceSwitchCase] at hselect
  | @cons initialState middleState finalState label body
      surfaceArms bodyStatements clightTail hbody htail induction =>
      cases label with
      | none =>
          have htailSelect :
              selectSurfaceSwitchCase tag surfaceArms =
                some selectedSurfaceArms := by
            simpa [selectSurfaceSwitchCase] using hselect
          obtain
              ⟨selectedInitialState, selectedClightArms,
                hclightSelect, hselectedLowering⟩ :=
            induction htailSelect
          exact
            ⟨selectedInitialState, selectedClightArms,
              by
                simpa [ClightSemantics.selectSwitchCase] using
                  hclightSelect,
              hselectedLowering⟩
      | some candidate =>
          by_cases htag : candidate = tag
          · have hselected :
                selectedSurfaceArms =
                  (some candidate, body) :: surfaceArms := by
              have hequal :
                  some ((some candidate, body) :: surfaceArms) =
                    some selectedSurfaceArms := by
                simpa [selectSurfaceSwitchCase, htag] using hselect
              exact (Option.some.inj hequal).symm
            subst selectedSurfaceArms
            subst tag
            exact
              ⟨initialState,
                .cons (some (Int.ofNat candidate))
                  (Clight.Statement.sourceSeq bodyStatements)
                  clightTail,
                by simp [ClightSemantics.selectSwitchCase],
                .cons hbody htail⟩
          · have htailSelect :
                selectSurfaceSwitchCase tag surfaceArms =
                  some selectedSurfaceArms := by
              simpa [selectSurfaceSwitchCase, htag] using hselect
            obtain
                ⟨selectedInitialState, selectedClightArms,
                  hclightSelect, hselectedLowering⟩ :=
              induction htailSelect
            have htagInt :
                Int.ofNat candidate ≠ Int.ofNat tag := by
              intro hequal
              exact htag (Int.ofNat_inj.mp hequal)
            exact
              ⟨selectedInitialState, selectedClightArms,
                by
                  simpa [ClightSemantics.selectSwitchCase,
                    Int.ofNat_inj, htag] using
                    hclightSelect,
                hselectedLowering⟩

/-- Failed Surface-C case-label search is preserved by checked lowering. -/
theorem SwitchArmsLowering.selectCase_none
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (lowering :
      SwitchArmsLowering context initialState surfaceArms
        clightArms finalState)
    {tag : Nat}
    (hselect :
      selectSurfaceSwitchCase tag surfaceArms = none) :
    ClightSemantics.selectSwitchCase (Int.ofNat tag) clightArms =
      none := by
  induction lowering with
  | nil =>
      rfl
  | @cons initialState middleState finalState label body
      surfaceArms bodyStatements clightTail hbody htail induction =>
      cases label with
      | none =>
          have htailSelect :
              selectSurfaceSwitchCase tag surfaceArms = none := by
            simpa [selectSurfaceSwitchCase] using hselect
          simpa [ClightSemantics.selectSwitchCase] using
            induction htailSelect
      | some candidate =>
          have htag : candidate ≠ tag := by
            intro hequal
            simp [selectSurfaceSwitchCase, hequal] at hselect
          have htailSelect :
              selectSurfaceSwitchCase tag surfaceArms = none := by
            simpa [selectSurfaceSwitchCase, htag] using hselect
          have htagInt :
              Int.ofNat candidate ≠ Int.ofNat tag := by
            intro hequal
            exact htag (Int.ofNat_inj.mp hequal)
          simpa [ClightSemantics.selectSwitchCase,
            Int.ofNat_inj, htag] using
            induction htailSelect

/--
Default-label search preserves the selected suffix and the lowering state at
which that suffix begins.
-/
theorem SwitchArmsLowering.selectDefault
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (lowering :
      SwitchArmsLowering context initialState surfaceArms
        clightArms finalState) :
    ∃ selectedInitialState,
      SwitchArmsLowering context selectedInitialState
        (selectSurfaceSwitchDefault surfaceArms)
        (ClightSemantics.selectSwitchDefault clightArms)
        finalState := by
  induction lowering with
  | @nil state =>
      exact ⟨state, .nil state⟩
  | @cons initialState middleState finalState label body
      surfaceArms bodyStatements clightTail hbody htail induction =>
      cases label with
      | none =>
          exact
            ⟨initialState,
              by
                simpa [selectSurfaceSwitchDefault,
                  ClightSemantics.selectSwitchDefault,
                  Option.map] using
                  (SwitchArmsLowering.cons hbody htail)⟩
      | some candidate =>
          obtain ⟨selectedInitialState, hselected⟩ := induction
          exact
            ⟨selectedInitialState,
              by
                simpa [selectSurfaceSwitchDefault,
                  ClightSemantics.selectSwitchDefault] using
                  hselected⟩

/--
Surface-C switch selection is preserved by the actual checked
Clight lowering, with C fallthrough represented by the selected suffix.
-/
theorem SwitchArmsLowering.selectSwitch
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (lowering :
      SwitchArmsLowering context initialState surfaceArms
        clightArms finalState)
    (tag : Nat) :
    ∃ selectedInitialState,
      SwitchArmsLowering context selectedInitialState
        (selectSurfaceSwitch tag surfaceArms)
        (ClightSemantics.selectSwitch (Int.ofNat tag) clightArms)
        finalState := by
  cases hcase :
      selectSurfaceSwitchCase tag surfaceArms with
  | some selectedSurfaceArms =>
      obtain
          ⟨selectedInitialState, selectedClightArms,
            hclightCase, hselected⟩ :=
        lowering.selectCase_some hcase
      have hsurfaceSelection :
          selectSurfaceSwitch tag surfaceArms =
            selectedSurfaceArms := by
        simp [selectSurfaceSwitch, hcase]
      have hclightSelection :
          ClightSemantics.selectSwitch (Int.ofNat tag) clightArms =
            selectedClightArms := by
        unfold ClightSemantics.selectSwitch
        rw [hclightCase]
      exact
        ⟨selectedInitialState,
          by
            rw [hsurfaceSelection, hclightSelection]
            exact hselected⟩
  | none =>
      have hclightCase :=
        lowering.selectCase_none hcase
      obtain ⟨selectedInitialState, hselected⟩ :=
        lowering.selectDefault
      have hsurfaceSelection :
          selectSurfaceSwitch tag surfaceArms =
            selectSurfaceSwitchDefault surfaceArms := by
        simp [selectSurfaceSwitch, hcase]
      have hclightSelection :
          ClightSemantics.selectSwitch (Int.ofNat tag) clightArms =
            ClightSemantics.selectSwitchDefault clightArms := by
        unfold ClightSemantics.selectSwitch
        rw [hclightCase]
      exact
        ⟨selectedInitialState,
          by
            rw [hsurfaceSelection, hclightSelection]
            exact hselected⟩

/--
The head of a nonempty lowering certificate exposes the exact lowered body,
tail certificate, and generated Clight labeled statement.
-/
theorem SwitchArmsLowering.cons_head
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {label : Option Nat}
    {body : List Surface.Statement}
    {surfaceTail :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (lowering :
      SwitchArmsLowering context initialState
        ((label, body) :: surfaceTail) clightArms finalState) :
    ∃ bodyFinalState bodyStatements clightTail,
      (ToClight.lowerStatements context body).run initialState =
          .ok (bodyStatements, bodyFinalState) ∧
        SwitchArmsLowering context bodyFinalState surfaceTail
          clightTail finalState ∧
        clightArms =
          .cons (label.map Int.ofNat)
            (Clight.Statement.sourceSeq bodyStatements) clightTail := by
  cases lowering with
  | cons hbody htail =>
      exact ⟨_, _, _, hbody, htail, rfl⟩

/--
Selected-arm certificate for the LCNF-to-Surface-C switch
emitter followed by the checked Surface-C-to-Clight arm lowerer.
-/
def SelectedSwitchArmLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (tag : Nat)
    (alternatives : List (Alt .impure))
    (body : Code .impure)
    (surfaceArms :
      List (Option Nat × List Surface.Statement))
    (initialState finalState : ToClight.State)
    (clightArms : Clight.LabeledStatements) : Prop :=
  ∃ surfaceBody label surfaceTail selectedInitialState bodyFinalState
      bodyStatements clightTail,
    selectAlt? tag alternatives = some body ∧
      SwitchArmsLowering clightContext initialState surfaceArms
        clightArms finalState ∧
      Direct.emitCode directContext body = .ok surfaceBody ∧
      selectSurfaceSwitch tag surfaceArms =
        (label, [surfaceBody]) :: surfaceTail ∧
      (ToClight.lowerStatements clightContext [surfaceBody]).run
          selectedInitialState =
        .ok (bodyStatements, bodyFinalState) ∧
      SwitchArmsLowering clightContext bodyFinalState
        surfaceTail clightTail finalState ∧
      ClightSemantics.selectSwitch (Int.ofNat tag) clightArms =
        .cons (label.map Int.ofNat)
          (Clight.Statement.sourceSeq bodyStatements) clightTail

/--
The actual emitter and checked lowerer produce an exact selected
Clight arm for every successful source `selectAlt?`.
-/
theorem selectedSwitchArmLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {tag : Nat}
    {alternatives : List (Alt .impure)}
    {body : Code .impure}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {initialState finalState : ToClight.State}
    {clightArms : Clight.LabeledStatements}
    (hemitted :
      Direct.emitSwitchArms directContext
          (Direct.switchReplacesFinal alternatives)
          alternatives =
        .ok surfaceArms)
    (hlowering :
      (ToClight.lowerArms clightContext surfaceArms).run
          initialState =
        .ok (clightArms, finalState))
    (hselect :
      selectAlt? tag alternatives = some body) :
    SelectedSwitchArmLowering directContext clightContext tag
      alternatives body surfaceArms initialState finalState
      clightArms := by
  obtain
      ⟨surfaceBody, label, surfaceTail,
        hbodyEmission, hsurfaceSelection⟩ :=
    emitSwitchArms_selectAlt?_some hemitted hselect
  have hallLowering :=
    SwitchArmsLowering.of_lowerArms hlowering
  obtain ⟨selectedInitialState, hselectedLowering⟩ :=
    hallLowering.selectSwitch tag
  rw [hsurfaceSelection] at hselectedLowering
  obtain
      ⟨bodyFinalState, bodyStatements, clightTail,
        hbodyLowering, htailLowering, hclightSelection⟩ :=
    hselectedLowering.cons_head
  exact
    ⟨surfaceBody, label, surfaceTail, selectedInitialState,
      bodyFinalState, bodyStatements, clightTail,
      hselect, hallLowering, hbodyEmission, hsurfaceSelection, hbodyLowering,
      htailLowering, hclightSelection⟩

/--
Whether the case emitter uses its general switch route. The only
false cases are the two exact two-arm shapes optimized to a C `if`.
-/
def caseAlternativesUseSwitch : List (Alt .impure) → Bool
  | [.ctorAlt _ _, .ctorAlt _ _] => false
  | [.ctorAlt _ _, .default _] => false
  | _ => true

/--
On every non-optimized alternative shape, the case emitter is
exactly the switch produced by `emitSwitchArms`.
-/
theorem emitCaseAlternatives_switch
    (context : Direct.Context)
    (tag : Surface.Expr)
    (alternatives : List (Alt .impure))
    (surfaceArms :
      List (Option Nat × List Surface.Statement))
    (hroute :
      caseAlternativesUseSwitch alternatives = true)
    (harms :
      Direct.emitSwitchArms context
          (Direct.switchReplacesFinal alternatives)
          alternatives =
        .ok surfaceArms) :
    Direct.emitCaseAlternatives context tag alternatives =
      .ok (.switch tag surfaceArms) := by
  cases alternatives with
  | nil =>
      simp [Direct.emitCaseAlternatives, harms,
        Functor.map, Except.map]
  | cons first rest =>
      cases first with
      | alt name parameters code himpure =>
          cases himpure
      | ctorAlt firstInfo firstCode =>
          cases rest with
          | nil =>
              simp [Direct.emitCaseAlternatives, harms,
                Functor.map, Except.map]
          | cons second tail =>
              cases second with
              | alt name parameters code himpure =>
                  cases himpure
              | ctorAlt secondInfo secondCode =>
                  cases tail with
                  | nil =>
                      simp [caseAlternativesUseSwitch] at hroute
                  | cons third tail =>
                      simp [Direct.emitCaseAlternatives, harms,
                        Functor.map, Except.map]
              | default secondCode =>
                  cases tail with
                  | nil =>
                      simp [caseAlternativesUseSwitch] at hroute
                  | cons third tail =>
                      simp [Direct.emitCaseAlternatives, harms,
                        Functor.map, Except.map]
      | default firstCode =>
          simp [Direct.emitCaseAlternatives, harms,
            Functor.map, Except.map]

/--
`emitCases` equation for every alternative list routed
through the general switch emitter, including discriminant-tag emission.
-/
theorem emitCases_switch
    (context : Direct.Context)
    (typeName : Name)
    (resultType : Lean.Expr)
    (discriminant : FVarId)
    (alternatives : List (Alt .impure))
    (tagExpression : Surface.Expr)
    (surfaceArms :
      List (Option Nat × List Surface.Statement))
    (htag :
      Direct.emitTag context discriminant = .ok tagExpression)
    (hroute :
      caseAlternativesUseSwitch alternatives = true)
    (harms :
      Direct.emitSwitchArms context
          (Direct.switchReplacesFinal alternatives)
          alternatives =
        .ok surfaceArms) :
    Direct.emitCases context
        (.mk typeName resultType discriminant ⟨alternatives⟩) =
      .ok (.switch tagExpression surfaceArms) := by
  simp only [Direct.emitCases, htag, Bind.bind, Except.bind]
  exact
    emitCaseAlternatives_switch context tagExpression alternatives
      surfaceArms hroute harms

/--
For the two-constructor optimization, successful source selection
chooses the first body exactly when the first constructor tag matches.
-/
theorem selectAlt?_twoConstructors
    {tag : Nat}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody selectedBody : Code .impure}
    (hselect :
      selectAlt? tag
          [.ctorAlt firstInfo firstBody,
            .ctorAlt secondInfo secondBody] =
        some selectedBody) :
    if firstInfo.cidx = tag then
      selectedBody = firstBody
    else
      selectedBody = secondBody := by
  by_cases hfirst : firstInfo.cidx = tag
  · simp [selectAlt?, findCtorBody?, hfirst] at hselect
    simp [hfirst]
    exact hselect.symm
  · by_cases hsecond : secondInfo.cidx = tag
    · simp [selectAlt?, findCtorBody?, hfirst, hsecond] at hselect
      simp [hfirst]
      exact hselect.symm
    · simp [selectAlt?, findCtorBody?, findDefaultBody?,
        hfirst, hsecond] at hselect

/--
For the constructor/default optimization, successful source
selection chooses the default body exactly when the constructor tag differs.
-/
theorem selectAlt?_constructorDefault
    {tag : Nat}
    {info : CtorInfo}
    {thenBody elseBody selectedBody : Code .impure}
    (hselect :
      selectAlt? tag
          [.ctorAlt info thenBody, .default elseBody] =
        some selectedBody) :
    if info.cidx = tag then
      selectedBody = thenBody
    else
      selectedBody = elseBody := by
  by_cases htag : info.cidx = tag
  · simp [selectAlt?, findCtorBody?, htag] at hselect
    simp [htag]
    exact hselect.symm
  · simp [selectAlt?, findCtorBody?, findDefaultBody?,
      htag] at hselect
    simp [htag]
    exact hselect.symm

/--
Inversion of the emitter's two-constructor `if`
optimization.
-/
theorem emitCaseAlternatives_twoConstructors
    {context : Direct.Context}
    {tag : Surface.Expr}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitCaseAlternatives context tag
          [.ctorAlt firstInfo firstBody,
            .ctorAlt secondInfo secondBody] =
        .ok statement) :
    ∃ thenBranch elseBranch literal,
      Direct.emitCode context firstBody = .ok thenBranch ∧
        Direct.emitCode context secondBody = .ok elseBranch ∧
        Direct.natLiteral context firstInfo.cidx = .ok literal ∧
        statement =
          .ifThenElse .code
            (.binary .equal tag literal (.int .signed))
            thenBranch elseBranch := by
  simp only [Direct.emitCaseAlternatives] at hemitted
  cases hthen : Direct.emitCode context firstBody with
  | error error =>
      rw [hthen] at hemitted
      cases hemitted
  | ok thenBranch =>
      rw [hthen] at hemitted
      cases helse : Direct.emitCode context secondBody with
      | error error =>
          rw [helse] at hemitted
          cases hemitted
      | ok elseBranch =>
          rw [helse] at hemitted
          cases hliteral :
              Direct.natLiteral context firstInfo.cidx with
          | error error =>
              rw [hliteral] at hemitted
              cases hemitted
          | ok literal =>
              rw [hliteral] at hemitted
              cases hemitted
              exact
                ⟨thenBranch, elseBranch, literal,
                  rfl, rfl, rfl, rfl⟩

/--
Inversion of the emitter's constructor/default `if`
optimization.
-/
theorem emitCaseAlternatives_constructorDefault
    {context : Direct.Context}
    {tag : Surface.Expr}
    {info : CtorInfo}
    {thenBody elseBody : Code .impure}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitCaseAlternatives context tag
          [.ctorAlt info thenBody, .default elseBody] =
        .ok statement) :
    ∃ thenBranch elseBranch literal,
      Direct.emitCode context thenBody = .ok thenBranch ∧
        Direct.emitCode context elseBody = .ok elseBranch ∧
        Direct.natLiteral context info.cidx = .ok literal ∧
        statement =
          .ifThenElse .code
            (.binary .equal tag literal (.int .signed))
            thenBranch elseBranch := by
  simp only [Direct.emitCaseAlternatives] at hemitted
  cases hthen : Direct.emitCode context thenBody with
  | error error =>
      rw [hthen] at hemitted
      cases hemitted
  | ok thenBranch =>
      rw [hthen] at hemitted
      cases helse : Direct.emitCode context elseBody with
      | error error =>
          rw [helse] at hemitted
          cases hemitted
      | ok elseBranch =>
          rw [helse] at hemitted
          cases hliteral :
              Direct.natLiteral context info.cidx with
          | error error =>
              rw [hliteral] at hemitted
              cases hemitted
          | ok literal =>
              rw [hliteral] at hemitted
              cases hemitted
              exact
                ⟨thenBranch, elseBranch, literal,
                  rfl, rfl, rfl, rfl⟩

/--
`emitCases` equation for two constructor alternatives,
including discriminant-tag emission.
-/
theorem emitCases_twoConstructors
    (context : Direct.Context)
    (typeName : Name)
    (resultType : Lean.Expr)
    (discriminant : FVarId)
    (firstInfo secondInfo : CtorInfo)
    (firstBody secondBody : Code .impure)
    (tagExpression literal : Surface.Expr)
    (thenBranch elseBranch : Surface.Statement)
    (htag :
      Direct.emitTag context discriminant = .ok tagExpression)
    (hthen :
      Direct.emitCode context firstBody = .ok thenBranch)
    (helse :
      Direct.emitCode context secondBody = .ok elseBranch)
    (hliteral :
      Direct.natLiteral context firstInfo.cidx = .ok literal) :
    Direct.emitCases context
        (.mk typeName resultType discriminant
          #[.ctorAlt firstInfo firstBody,
            .ctorAlt secondInfo secondBody]) =
      .ok
        (.ifThenElse .code
          (.binary .equal tagExpression literal (.int .signed))
          thenBranch elseBranch) := by
  simp only [Direct.emitCases, htag, Bind.bind, Except.bind,
    Direct.emitCaseAlternatives, hthen, helse, hliteral,
    Pure.pure, Except.pure]

/--
`emitCases` equation for one constructor followed by a
default alternative.
-/
theorem emitCases_constructorDefault
    (context : Direct.Context)
    (typeName : Name)
    (resultType : Lean.Expr)
    (discriminant : FVarId)
    (info : CtorInfo)
    (thenCode elseCode : Code .impure)
    (tagExpression literal : Surface.Expr)
    (thenBranch elseBranch : Surface.Statement)
    (htag :
      Direct.emitTag context discriminant = .ok tagExpression)
    (hthen :
      Direct.emitCode context thenCode = .ok thenBranch)
    (helse :
      Direct.emitCode context elseCode = .ok elseBranch)
    (hliteral :
      Direct.natLiteral context info.cidx = .ok literal) :
    Direct.emitCases context
        (.mk typeName resultType discriminant
          #[.ctorAlt info thenCode, .default elseCode]) =
      .ok
        (.ifThenElse .code
          (.binary .equal tagExpression literal (.int .signed))
          thenBranch elseBranch) := by
  simp only [Direct.emitCases, htag, Bind.bind, Except.bind,
    Direct.emitCaseAlternatives, hthen, helse, hliteral,
    Pure.pure, Except.pure]

/-- Every successful `emitCode` result is a Surface-C code block. -/
theorem emitCode_codeBlock
    {context : Direct.Context}
    {code : Code .impure}
    {body : Surface.Statement}
    (hemitted :
      Direct.emitCode context code = .ok body) :
    ∃ statements, body = .codeBlock statements := by
  simp only [Direct.emitCode] at hemitted
  cases hdeclarations :
      Direct.declareVariables context code with
  | error error =>
      rw [hdeclarations] at hemitted
      cases hemitted
  | ok declarations =>
      rw [hdeclarations] at hemitted
      cases hbasic :
          Direct.emitBasicBlock context code with
      | error error =>
          rw [hbasic] at hemitted
          cases hemitted
      | ok basic =>
          rw [hbasic] at hemitted
          cases hjoins :
              Direct.emitJoinPoints context code with
          | error error =>
              rw [hjoins] at hemitted
              cases hemitted
          | ok joins =>
              rw [hjoins] at hemitted
              cases hemitted
              exact ⟨declarations ++ basic ++ joins, rfl⟩

end LeanCodegen.EmitC.SemanticBridge
