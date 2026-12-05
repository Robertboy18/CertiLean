/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.ElimDead.Ready
import Std.Data.TreeSet.Lemmas

/-!
# Primitive facts for dead-local elimination

The local lemmas behind the dead-local simulation. `State.AgreesOn`, agreement of two
runtime states on a live-local predicate, is an equivalence that survives identical
writes, parameter binding and writes to dead names on either side; its protected form
`State.AgreesOnUsedOr` can forget or weaken its components, observes equal case tags and
absorbs fresh dead writes. Liveness (`Arg.LiveIn`, `ArgsLiveIn`,
`LetValue.LiveIn`) is monotone under `UsedLocalDecls.Extends`, argument and let-value
collection only grows the used-local set while making operands live, the same growth
holds along a `DeadCodeTrace`, and arm selection (`findCtorBody?`, `findDefaultBody?`,
`selectAlt?`) recovers the property of the selected body from an alternative trace whose arms
all have it (`DeadAltsTrace.Arms`), closed alternative certificates among them.

On the semantic side, argument and state-neutral let evaluation agree across agreeing
states, projections and `IsShared` transport across identical heaps, and every heap
primitive (field, tag and word updates, increments, deletion, decrements, synchronous
release) preserves agreement. `Primitives.ReferenceEffectObservation` packages the
reference-count laws with its concrete instances, followed by
`ExplicitStateRelation.forgetTargetLocals` and inversions of return, unreachable,
join-point and jump execution.
-/

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

namespace State.AgreesOn

/-- Every runtime state agrees with itself on any local predicate. -/
theorem refl
    {live : FVarId → Prop} (state : State) :
    State.AgreesOn live state state where
  heap_eq := rfl
  next_eq := rfl
  read_eq := by
    intro _ _
    rfl

/-- Live-local state agreement is transitive. -/
theorem trans
    {live : FVarId → Prop} {first second third : State}
    (hfirst : State.AgreesOn live first second)
    (hsecond : State.AgreesOn live second third) :
    State.AgreesOn live first third where
  heap_eq := hfirst.heap_eq.trans hsecond.heap_eq
  next_eq := hfirst.next_eq.trans hsecond.next_eq
  read_eq := by
    intro fvarId hlive
    exact
      (hfirst.read_eq fvarId hlive).trans
        (hsecond.read_eq fvarId hlive)

/-- Writing the same local value in both states preserves agreement. -/
theorem write
    {live : FVarId → Prop} {left right : State}
    (hstates : State.AgreesOn live left right)
    (fvarId : FVarId) (value : Value) :
    State.AgreesOn live
      (left.write fvarId value)
      (right.write fvarId value) where
  heap_eq := hstates.heap_eq
  next_eq := hstates.next_eq
  read_eq := by
    intro candidateId hlive
    by_cases hname : candidateId.name = fvarId.name
    · simp [State.write, State.read, hname]
    · simp only [State.read_write_of_name_ne _ _ _ _ hname]
      exact hstates.read_eq candidateId hlive

/--
Binding the same join arguments on both sides preserves agreement
on every pre-existing live or ambient local.
-/
theorem bindParams
    (primitives : Primitives)
    {live : FVarId → Prop}
    {params : List (Param .impure)}
    {values : List Value}
    {left right leftFinal : State}
    (hstates : State.AgreesOn live left right)
    (hleft :
      LeanCodegen.bindParams
        (model primitives.withConcreteBoxing)
        params values left = some leftFinal) :
    ∃ rightFinal,
      LeanCodegen.bindParams
          (model primitives.withConcreteBoxing)
          params values right = some rightFinal ∧
        State.AgreesOn live leftFinal rightFinal := by
  induction params generalizing values left right leftFinal with
  | nil =>
      cases values with
      | nil =>
          simp only [LeanCodegen.bindParams] at hleft ⊢
          cases Option.some.inj hleft
          exact ⟨right, rfl, hstates⟩
      | cons value values =>
          simp [LeanCodegen.bindParams] at hleft
  | cons param params ih =>
      cases values with
      | nil =>
          simp [LeanCodegen.bindParams] at hleft
      | cons value values =>
          simp only [LeanCodegen.bindParams] at hleft ⊢
          change
            LeanCodegen.bindParams
                (model primitives.withConcreteBoxing)
                params values (left.write param.fvarId value) =
              some leftFinal
            at hleft
          change
            ∃ rightFinal,
              LeanCodegen.bindParams
                  (model primitives.withConcreteBoxing)
                  params values (right.write param.fvarId value) =
                some rightFinal ∧
              State.AgreesOn live leftFinal rightFinal
          exact ih (hstates.write param.fvarId value) hleft

/-- A write excluded from every live name is invisible on the left state. -/
theorem writeLeft
    {live : FVarId → Prop} {left right : State}
    (hstates : State.AgreesOn live left right)
    (writtenId : FVarId) (value : Value)
    (hexcludes :
      ∀ candidateId, live candidateId →
        candidateId.name ≠ writtenId.name) :
    State.AgreesOn live
      (left.write writtenId value) right where
  heap_eq := hstates.heap_eq
  next_eq := hstates.next_eq
  read_eq := by
    intro candidateId hlive
    rw [State.read_write_of_name_ne
      left writtenId candidateId value
      (hexcludes candidateId hlive)]
    exact hstates.read_eq candidateId hlive

end State.AgreesOn

namespace State.AgreesOnUsedOr

/-- Forgetting the protected component recovers ordinary live-set agreement. -/
theorem forgetProtected
    {used : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right : State}
    (hstates :
      State.AgreesOnUsedOr used ambient left right) :
    State.AgreesOnUsed used left right where
  heap_eq := hstates.heap_eq
  next_eq := hstates.next_eq
  read_eq := by
    intro fvarId hlive
    exact hstates.read_eq fvarId (Or.inl hlive)

/-- Forgetting the live set recovers ambient-local agreement. -/
theorem forgetUsed
    {used : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right : State}
    (hstates :
      State.AgreesOnUsedOr used ambient left right) :
    State.AgreesOn ambient left right where
  heap_eq := hstates.heap_eq
  next_eq := hstates.next_eq
  read_eq := by
    intro fvarId hambient
    exact hstates.read_eq fvarId (Or.inr hambient)

/--
Ambient agreement yields agreement on a live set protected by the
ambient predicate.
-/
theorem ofAmbient
    {used : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right : State}
    (hstates : State.AgreesOn ambient left right)
    (hprotected :
      ∀ fvarId, UsedLocalDecls.Live used fvarId →
        ambient fvarId) :
    State.AgreesOnUsedOr used ambient left right where
  heap_eq := hstates.heap_eq
  next_eq := hstates.next_eq
  read_eq := by
    intro fvarId hlive
    exact hlive.elim
      (fun hused => hstates.read_eq fvarId (hprotected fvarId hused))
      (hstates.read_eq fvarId)

/--
Agreement on a larger live set implies agreement on a smaller set
while retaining the same protected locals.
-/
theorem monoUsed
    {before after : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right : State}
    (hstates :
      State.AgreesOnUsedOr after ambient left right)
    (hlive :
      ∀ fvarId, UsedLocalDecls.Live before fvarId →
        UsedLocalDecls.Live after fvarId) :
    State.AgreesOnUsedOr before ambient left right where
  heap_eq := hstates.heap_eq
  next_eq := hstates.next_eq
  read_eq := by
    intro fvarId hprotected
    exact hstates.read_eq fvarId <|
      hprotected.elim
        (fun hliveBefore => Or.inl (hlive fvarId hliveBefore))
        Or.inr

/--
Agreement on one live set covers another when every requested identifier is
either live in the original set or protected by the ambient predicate.
-/
theorem monoCovered
    {before after : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right : State}
    (hstates :
      State.AgreesOnUsedOr after ambient left right)
    (hcovered :
      ∀ fvarId, UsedLocalDecls.Live before fvarId →
        UsedLocalDecls.Live after fvarId ∨ ambient fvarId) :
    State.AgreesOnUsedOr before ambient left right where
  heap_eq := hstates.heap_eq
  next_eq := hstates.next_eq
  read_eq := by
    intro fvarId hprotected
    exact hstates.read_eq fvarId <|
      hprotected.elim
        (hcovered fvarId)
        Or.inr

/--
Case-tag observation is identical in states with equal heaps.

Tagged and scalar values are state-independent; heap values read the same
header tag from the equal heaps.
-/
theorem caseTag?_eq
    {used : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right : State}
    (hstates :
      State.AgreesOnUsedOr used ambient left right)
    (value : Value) :
    value.caseTag? left = value.caseTag? right := by
  cases value with
  | tagged payload =>
      rfl
  | heap address =>
      change
        (left.heap address).map (·.header.tag) =
          (right.heap address).map (·.header.tag)
      rw [hstates.heap_eq]
  | scalar value =>
      rfl

/--
A write excluded from both the live set and the protected-local
predicate is observationally invisible on the left.
-/
theorem writeLeft
    {used : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right : State}
    (hstates :
      State.AgreesOnUsedOr used ambient left right)
    (writtenId : FVarId) (value : Value)
    (hliveExcludes :
      UsedLocalDecls.ExcludesName used writtenId)
    (hprotectedExcludes :
      ∀ candidateId, ambient candidateId →
        candidateId.name ≠ writtenId.name) :
    State.AgreesOnUsedOr used ambient
      (left.write writtenId value) right :=
  State.AgreesOn.writeLeft hstates writtenId value <| by
    intro candidateId hlive
    exact hlive.elim
      (hliveExcludes candidateId)
      (hprotectedExcludes candidateId)

end State.AgreesOnUsedOr

/-- Argument liveness relative to a used-local set. -/
def Arg.LiveIn
    (used : UsedLocalDecls) : Arg .impure → Prop
  | .erased => True
  | .fvar fvarId => UsedLocalDecls.Live used fvarId

/-- Pointwise liveness for an argument list. -/
inductive ArgsLiveIn
    (used : UsedLocalDecls) :
    List (Arg .impure) → Prop where
  | nil : ArgsLiveIn used []
  | cons :
      Arg.LiveIn used arg →
      ArgsLiveIn used args →
      ArgsLiveIn used (arg :: args)

private inductive QuickNameComponent where
  | num (value : Nat)
  | str (value : String)

private def QuickNameComponent.cmp :
    QuickNameComponent → QuickNameComponent → Ordering
  | .num left, .num right => compare (α := Nat) left right
  | .num _, .str _ => .lt
  | .str _, .num _ => .gt
  | .str left, .str right => compare (α := String) left right

private local instance :
    Std.TransCmp QuickNameComponent.cmp where
  eq_swap := by
    intro left right
    cases left with
    | num leftValue =>
        cases right with
        | num rightValue =>
            simpa [QuickNameComponent.cmp] using
              (Std.OrientedOrd.eq_swap
                (α := Nat) (a := leftValue) (b := rightValue))
        | str _ =>
            rfl
    | str leftValue =>
        cases right with
        | num _ =>
            rfl
        | str rightValue =>
            simpa [QuickNameComponent.cmp] using
              (Std.OrientedOrd.eq_swap
                (α := String) (a := leftValue) (b := rightValue))
  isLE_trans := by
    intro left middle right hleft hright
    cases left <;> cases middle <;> cases right <;>
      simp [QuickNameComponent.cmp] at hleft hright ⊢
    · exact Std.TransOrd.isLE_trans hleft hright
    · exact Std.TransOrd.isLE_trans hleft hright

private def quickNameComponents : Name → List QuickNameComponent
  | .anonymous => []
  | .num parent value =>
      .num value :: quickNameComponents parent
  | .str parent value =>
      .str value :: quickNameComponents parent

private theorem quickCmpAux_eq_compareLex :
    ∀ left right : Name,
      left.quickCmpAux right =
        List.compareLex QuickNameComponent.cmp
          (quickNameComponents left) (quickNameComponents right)
  | .anonymous, .anonymous => rfl
  | .anonymous, .num _ _ => rfl
  | .anonymous, .str _ _ => rfl
  | .num _ _, .anonymous => rfl
  | .str _ _, .anonymous => rfl
  | .num _ _, .str _ _ => rfl
  | .str _ _, .num _ _ => rfl
  | .num leftPrefix leftValue,
      .num rightPrefix rightValue => by
      cases h : compare leftValue rightValue <;>
        simp [
          Name.quickCmpAux,
          quickNameComponents,
          List.compareLex,
          QuickNameComponent.cmp,
          h,
          quickCmpAux_eq_compareLex
        ]
  | .str leftPrefix leftValue,
      .str rightPrefix rightValue => by
      cases h : compare leftValue rightValue <;>
        simp [
          Name.quickCmpAux,
          quickNameComponents,
          List.compareLex,
          QuickNameComponent.cmp,
          h,
          quickCmpAux_eq_compareLex
        ]

private local instance : Std.TransCmp Name.quickCmpAux where
  eq_swap := by
    intro left right
    rw [quickCmpAux_eq_compareLex, quickCmpAux_eq_compareLex]
    exact
      Std.OrientedCmp.eq_swap
        (cmp := List.compareLex QuickNameComponent.cmp)
  isLE_trans := by
    intro left middle right hleft hright
    rw [quickCmpAux_eq_compareLex] at hleft hright ⊢
    exact Std.TransCmp.isLE_trans hleft hright

private theorem quickCmp_eq_compareLex
    (left right : Name) :
    left.quickCmp right =
      compareLex (compareOn Name.hash) Name.quickCmpAux left right := by
  unfold Name.quickCmp compareLex compareOn
  cases compare left.hash right.hash <;> rfl

private local instance : Std.TransCmp Name.quickCmp where
  eq_swap := by
    intro left right
    rw [quickCmp_eq_compareLex, quickCmp_eq_compareLex]
    exact
      Std.OrientedCmp.eq_swap
        (cmp :=
          compareLex (compareOn Name.hash) Name.quickCmpAux)
  isLE_trans := by
    intro left middle right hleft hright
    rw [quickCmp_eq_compareLex] at hleft hright ⊢
    exact Std.TransCmp.isLE_trans hleft hright

private local instance :
    Std.TransCmp
      (fun left right : FVarId =>
        left.name.quickCmp right.name) where
  eq_swap := by
    intro left right
    exact Std.OrientedCmp.eq_swap (cmp := Name.quickCmp)
  isLE_trans := by
    intro left middle right hleft hright
    exact
      Std.TransCmp.isLE_trans
        (cmp := Name.quickCmp) hleft hright

/-- Inclusion of used-local sets, stated through live membership. -/
def UsedLocalDecls.Extends
    (before after : UsedLocalDecls) : Prop :=
  ∀ fvarId,
    UsedLocalDecls.Live before fvarId →
      UsedLocalDecls.Live after fvarId

/-- Inserting a free variable makes it live. -/
theorem UsedLocalDecls.live_insert_self
    (used : UsedLocalDecls) (fvarId : FVarId) :
    UsedLocalDecls.Live (used.insert fvarId) fvarId := by
  change
    (Std.TreeSet.insert
      (cmp := fun left right : FVarId =>
        left.name.quickCmp right.name)
      used fvarId).contains fvarId = true
  exact Std.TreeSet.contains_insert_self

/-- Insertion preserves every previously live free variable. -/
theorem UsedLocalDecls.live_insert_of_live
    {used : UsedLocalDecls} {insertedId liveId : FVarId}
    (hlive : UsedLocalDecls.Live used liveId) :
    UsedLocalDecls.Live (used.insert insertedId) liveId := by
  let tree :
      Std.TreeSet FVarId
        (fun left right : FVarId =>
          left.name.quickCmp right.name) :=
    used
  change tree.contains liveId = true at hlive
  change (tree.insert insertedId).contains liveId = true
  rw [Std.TreeSet.contains_insert]
  simp [hlive]

/-- Insertion extends the used-local set. -/
theorem UsedLocalDecls.insert_extends
    (used : UsedLocalDecls) (insertedId : FVarId) :
    UsedLocalDecls.Extends used (used.insert insertedId) := by
  intro liveId hlive
  exact UsedLocalDecls.live_insert_of_live hlive

/-- Used-local extension is reflexive. -/
theorem UsedLocalDecls.Extends.refl
    (used : UsedLocalDecls) :
    UsedLocalDecls.Extends used used := by
  intro _ hlive
  exact hlive

/-- Used-local extension is transitive. -/
theorem UsedLocalDecls.Extends.trans
    {first second third : UsedLocalDecls}
    (hfirst : UsedLocalDecls.Extends first second)
    (hsecond : UsedLocalDecls.Extends second third) :
    UsedLocalDecls.Extends first third := by
  intro fvarId hlive
  exact hsecond fvarId (hfirst fvarId hlive)

/-- One argument collection step preserves all existing live names. -/
theorem deadCollectArg_extends
    (used : UsedLocalDecls) (arg : Arg .impure) :
    UsedLocalDecls.Extends used (deadCollectArg used arg) := by
  cases arg with
  | erased =>
      exact UsedLocalDecls.Extends.refl used
  | fvar fvarId =>
      intro liveId hlive
      exact UsedLocalDecls.live_insert_of_live hlive
  | type _ hpurity =>
      cases hpurity

/-- One collected argument is live in the resulting used-local set. -/
theorem deadCollectArg_live
    (used : UsedLocalDecls) (arg : Arg .impure) :
    Arg.LiveIn (deadCollectArg used arg) arg := by
  cases arg with
  | erased =>
      trivial
  | fvar fvarId =>
      exact UsedLocalDecls.live_insert_self used fvarId
  | type _ hpurity =>
      cases hpurity

/-- Argument liveness is monotone under used-local extension. -/
theorem Arg.LiveIn.mono
    {before after : UsedLocalDecls} {arg : Arg .impure}
    (hextends : UsedLocalDecls.Extends before after)
    (hlive : Arg.LiveIn before arg) :
    Arg.LiveIn after arg := by
  cases arg with
  | erased =>
      trivial
  | fvar fvarId =>
      exact hextends fvarId hlive
  | type _ hpurity =>
      cases hpurity

/-- Folding argument collection preserves all names live at entry. -/
theorem deadCollectArgsList_extends
    (used : UsedLocalDecls) (args : List (Arg .impure)) :
    UsedLocalDecls.Extends used
      (args.foldl deadCollectArg used) := by
  induction args generalizing used with
  | nil =>
      exact UsedLocalDecls.Extends.refl used
  | cons arg args ih =>
      exact
        (deadCollectArg_extends used arg).trans
          (ih (used := deadCollectArg used arg))

/-- Every member of a collected argument list is live in the final set. -/
theorem deadCollectArgsList_arg_live
    {used : UsedLocalDecls} {args : List (Arg .impure)}
    {arg : Arg .impure}
    (hmem : arg ∈ args) :
    Arg.LiveIn (args.foldl deadCollectArg used) arg := by
  induction args generalizing used with
  | nil =>
      simp at hmem
  | cons head tail ih =>
      simp only [List.mem_cons] at hmem
      cases hmem with
      | inl heq =>
          subst arg
          exact
            (deadCollectArg_live used head).mono
              (deadCollectArgsList_extends
                (deadCollectArg used head) tail)
      | inr htail =>
          exact ih (used := deadCollectArg used head) htail

/-- Pointwise liveness follows from liveness of every list member. -/
theorem ArgsLiveIn.of_forall_mem
    {used : UsedLocalDecls} {args : List (Arg .impure)}
    (hlive :
      ∀ arg, arg ∈ args → Arg.LiveIn used arg) :
    ArgsLiveIn used args := by
  induction args with
  | nil =>
      exact ArgsLiveIn.nil
  | cons arg args ih =>
      exact ArgsLiveIn.cons
        (hlive arg (by simp))
        (ih (by
          intro tailArg htail
          exact hlive tailArg (by simp [htail])))

/-- Every argument collected from an array is live in the final set. -/
theorem deadCollectArgs_live
    (used : UsedLocalDecls) (args : Array (Arg .impure)) :
    ArgsLiveIn (deadCollectArgs used args) args.toList := by
  apply ArgsLiveIn.of_forall_mem
  intro arg hmem
  simpa [deadCollectArgs, ← Array.foldl_toList] using
    (deadCollectArgsList_arg_live
      (used := used) (args := args.toList) hmem)

/-- Array argument collection preserves every name live at entry. -/
theorem deadCollectArgs_extends
    (used : UsedLocalDecls) (args : Array (Arg .impure)) :
    UsedLocalDecls.Extends used (deadCollectArgs used args) := by
  simpa [deadCollectArgs, ← Array.foldl_toList] using
    deadCollectArgsList_extends used args.toList

/-- Operand liveness for every impure let value. -/
def LetValue.LiveIn
    (used : UsedLocalDecls) : LetValue .impure → Prop
  | .lit _
  | .erased =>
      True
  | .proj _ _ _ _ =>
      False
  | .const _ _ _ _ =>
      False
  | .fvar fvarId args =>
      UsedLocalDecls.Live used fvarId ∧
        ArgsLiveIn used args.toList
  | .ctor _ args =>
      ArgsLiveIn used args.toList
  | .oproj _ fvarId
  | .uproj _ fvarId
  | .sproj _ _ fvarId
  | .reset _ fvarId
  | .box _ fvarId
  | .unbox fvarId
  | .isShared fvarId =>
      UsedLocalDecls.Live used fvarId
  | .fap _ args
  | .pap _ args =>
      ArgsLiveIn used args.toList
  | .reuse fvarId _ _ args =>
      UsedLocalDecls.Live used fvarId ∧
        ArgsLiveIn used args.toList

/-- Collecting one let value preserves every name live at entry. -/
theorem deadCollectLetValue_extends
    (used : UsedLocalDecls) (value : LetValue .impure) :
    UsedLocalDecls.Extends used
      (deadCollectLetValue used value) := by
  cases value with
  | lit | erased =>
      exact UsedLocalDecls.Extends.refl used
  | proj _ _ _ hpurity
  | const _ _ _ hpurity =>
      cases hpurity
  | fvar fvarId args =>
      exact
        (UsedLocalDecls.insert_extends used fvarId).trans
          (deadCollectArgs_extends (used.insert fvarId) args)
  | ctor _ args
  | fap _ args
  | pap _ args =>
      exact deadCollectArgs_extends used args
  | oproj _ fvarId
  | uproj _ fvarId
  | sproj _ _ fvarId
  | reset _ fvarId
  | box _ fvarId
  | unbox fvarId
  | isShared fvarId =>
      intro liveId hlive
      exact UsedLocalDecls.live_insert_of_live hlive
  | reuse fvarId _ _ args =>
      exact
        (UsedLocalDecls.insert_extends used fvarId).trans
          (deadCollectArgs_extends (used.insert fvarId) args)

mutual

  /--
  Backward liveness only grows while traversing one code trace.
  -/
  theorem DeadCodeTrace.extends
      {start finish : UsedLocalDecls}
      {source target : Code .impure}
      (trace : DeadCodeTrace start source finish target) :
      UsedLocalDecls.Extends start finish := by
    cases trace with
    | keepLet hnext _ =>
        exact hnext.extends.trans
          (deadCollectLetValue_extends _ _)
    | eraseLet hnext _ _ =>
        exact DeadCodeTrace.extends hnext
    | keepJoin hnext _ hbody =>
        exact
          (DeadCodeTrace.extends hnext).trans
            (DeadCodeTrace.extends hbody)
    | eraseJoin hnext _ =>
        exact DeadCodeTrace.extends hnext
    | jump =>
        exact
          (UsedLocalDecls.insert_extends _ _).trans
            (deadCollectArgs_extends _ _)
    | cases halts =>
        exact (DeadAltsTrace.extends halts).trans
          (UsedLocalDecls.insert_extends _ _)
    | «return» =>
        exact UsedLocalDecls.insert_extends _ _
    | unreachable =>
        exact UsedLocalDecls.Extends.refl _
    | keepObjectSet hnext _ =>
        exact (DeadCodeTrace.extends hnext).trans
          (deadCollectArg_extends _ _)
    | eraseObjectSet hnext _ =>
        exact DeadCodeTrace.extends hnext
    | keepUSizeSet hnext _ =>
        exact (DeadCodeTrace.extends hnext).trans
          (UsedLocalDecls.insert_extends _ _)
    | eraseUSizeSet hnext _ =>
        exact DeadCodeTrace.extends hnext
    | keepScalarSet hnext _ =>
        exact (DeadCodeTrace.extends hnext).trans
          (UsedLocalDecls.insert_extends _ _)
    | eraseScalarSet hnext _ =>
        exact DeadCodeTrace.extends hnext
    | setTag hnext
    | increment hnext
    | decrement hnext
    | delete hnext =>
        exact (DeadCodeTrace.extends hnext).trans
          (UsedLocalDecls.insert_extends _ _)

  /--
  Backward liveness only grows through one case alternative.
  -/
  theorem DeadAltTrace.extends
      {start finish : UsedLocalDecls}
      {source target : Alt .impure}
      (trace : DeadAltTrace start source finish target) :
      UsedLocalDecls.Extends start finish := by
    cases trace with
    | constructor hcode
    | default hcode =>
        exact DeadCodeTrace.extends hcode

  /--
  Sequential alternative traversal only grows the live set.
  -/
  theorem DeadAltsTrace.extends
      {start finish : UsedLocalDecls}
      {source target : List (Alt .impure)}
      (trace : DeadAltsTrace start source finish target) :
      UsedLocalDecls.Extends start finish := by
    cases trace with
    | nil =>
        exact UsedLocalDecls.Extends.refl _
    | cons hhead htail =>
        exact
          (DeadAltTrace.extends hhead).trans
            (DeadAltsTrace.extends htail)

end

/--
`DeadAltsTrace.Arms P trace`: the body trace of every arm of the alternative trace `trace` has the
property `P`. Closed, inspectable and protected alternative certificates give it
(`DeadAltsTrace.ClosedCertificate.arms`, `DeadAltsTrace.EnvSafeCertificate.arms`,
`DeadAltsTrace.ProtectedResources.arms`), and arm selection recovers `P` for the selected body.
-/
inductive DeadAltsTrace.Arms
    (P : ∀ {start finish : UsedLocalDecls} {source target : Code .impure},
      DeadCodeTrace start source finish target → Prop) :
    {start finish : UsedLocalDecls} →
      {source target : List (Alt .impure)} →
      DeadAltsTrace start source finish target → Prop where
  | nil {start : UsedLocalDecls} : DeadAltsTrace.Arms @P (DeadAltsTrace.nil (start := start))
  | constructor {start middle finish : UsedLocalDecls} {info : CtorInfo}
      {sourceCode targetCode : Code .impure} {sourceTail targetTail : List (Alt .impure)}
      (codeTrace : DeadCodeTrace start sourceCode middle targetCode)
      (tailTrace : DeadAltsTrace middle sourceTail finish targetTail)
      (code : P codeTrace) (tail : DeadAltsTrace.Arms @P tailTrace) :
      DeadAltsTrace.Arms @P
        (DeadAltsTrace.cons (DeadAltTrace.constructor (info := info) codeTrace) tailTrace)
  | default {start middle finish : UsedLocalDecls}
      {sourceCode targetCode : Code .impure} {sourceTail targetTail : List (Alt .impure)}
      (codeTrace : DeadCodeTrace start sourceCode middle targetCode)
      (tailTrace : DeadAltsTrace middle sourceTail finish targetTail)
      (code : P codeTrace) (tail : DeadAltsTrace.Arms @P tailTrace) :
      DeadAltsTrace.Arms @P (DeadAltsTrace.cons (DeadAltTrace.default codeTrace) tailTrace)

namespace DeadAltsTrace.Arms

variable {P : ∀ {start finish : UsedLocalDecls} {source target : Code .impure},
    DeadCodeTrace start source finish target → Prop}
  {start finish : UsedLocalDecls} {sourceAlts targetAlts : List (Alt .impure)}
  {trace : DeadAltsTrace start sourceAlts finish targetAlts}

/--
Selecting a constructor arm from an alternative trace whose arms have the property `P` recovers
the selected target body, a body trace with `P`, the live-set bounds induced by the surrounding
alternatives, and the identifiers it captures among those of the whole trace.
-/
theorem findCtorBody?_some (arms : DeadAltsTrace.Arms P trace)
    (hfind : findCtorBody? tag sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace : DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        findCtorBody? tag targetAlts = some targetBody ∧ P bodyTrace ∧
          UsedLocalDecls.Extends start bodyStart ∧ UsedLocalDecls.Extends bodyFinish finish ∧
          (∀ candidateId, bodyTrace.Captured candidateId → trace.Captured candidateId) := by
  induction arms with
  | nil => simp [findCtorBody?] at hfind
  | @constructor _ _ _ info _ targetCode _ _ codeTrace tailTrace code _ ih =>
      by_cases htag : info.cidx = tag
      · simp only [findCtorBody?, htag, ite_true, Option.some.injEq] at hfind
        subst sourceBody
        exact ⟨_, _, targetCode, codeTrace, by simp [findCtorBody?, htag], code,
          UsedLocalDecls.Extends.refl _, DeadAltsTrace.extends tailTrace,
          fun _ hcaptured => Or.inl hcaptured⟩
      · obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish,
            hcaptured⟩ := ih (by simpa [findCtorBody?, htag] using hfind)
        exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace,
          by simpa [findCtorBody?, htag] using htarget, hbody,
          (DeadCodeTrace.extends codeTrace).trans hstart, hfinish,
          fun candidateId hbodyCaptured => Or.inr (hcaptured candidateId hbodyCaptured)⟩
  | default codeTrace _ _ _ ih =>
      obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish,
          hcaptured⟩ := ih (by simpa [findCtorBody?] using hfind)
      exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace,
        by simpa [findCtorBody?] using htarget, hbody,
        (DeadCodeTrace.extends codeTrace).trans hstart, hfinish,
        fun candidateId hbodyCaptured => Or.inr (hcaptured candidateId hbodyCaptured)⟩

/--
Selecting the default arm from an alternative trace whose arms have the property `P` recovers its
target body, a body trace with `P`, and the live-set and capture bounds of
`DeadAltsTrace.Arms.findCtorBody?_some`.
-/
theorem findDefaultBody?_some (arms : DeadAltsTrace.Arms P trace)
    (hfind : findDefaultBody? sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace : DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        findDefaultBody? targetAlts = some targetBody ∧ P bodyTrace ∧
          UsedLocalDecls.Extends start bodyStart ∧ UsedLocalDecls.Extends bodyFinish finish ∧
          (∀ candidateId, bodyTrace.Captured candidateId → trace.Captured candidateId) := by
  induction arms with
  | nil => simp [findDefaultBody?] at hfind
  | constructor codeTrace _ _ _ ih =>
      obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish,
          hcaptured⟩ := ih (by simpa [findDefaultBody?] using hfind)
      exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace,
        by simpa [findDefaultBody?] using htarget, hbody,
        (DeadCodeTrace.extends codeTrace).trans hstart, hfinish,
        fun candidateId hbodyCaptured => Or.inr (hcaptured candidateId hbodyCaptured)⟩
  | @default _ _ _ _ targetCode _ _ codeTrace tailTrace code _ _ =>
      simp only [findDefaultBody?, Option.some.injEq] at hfind
      subst sourceBody
      exact ⟨_, _, targetCode, codeTrace, by simp [findDefaultBody?], code,
        UsedLocalDecls.Extends.refl _, DeadAltsTrace.extends tailTrace,
        fun _ hcaptured => Or.inl hcaptured⟩

/--
Complete case selection on an alternative trace whose arms have the property `P` recovers the
selected target body, a body trace with `P`, and the live-set and capture bounds.
-/
theorem selectAlt?_some (arms : DeadAltsTrace.Arms P trace)
    (hselect : selectAlt? tag sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace : DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        selectAlt? tag targetAlts = some targetBody ∧ P bodyTrace ∧
          UsedLocalDecls.Extends start bodyStart ∧ UsedLocalDecls.Extends bodyFinish finish ∧
          (∀ candidateId, bodyTrace.Captured candidateId → trace.Captured candidateId) := by
  unfold selectAlt? at hselect ⊢
  cases hctor : findCtorBody? tag sourceAlts with
  | none =>
      rw [hctor] at hselect
      rw [trace.findCtorBody?_none hctor]
      exact arms.findDefaultBody?_some hselect
  | some body =>
      rw [hctor] at hselect
      cases hselect
      obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish,
          hcaptured⟩ := arms.findCtorBody?_some hctor
      rw [htarget]
      exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, rfl, hbody, hstart, hfinish,
        hcaptured⟩

end DeadAltsTrace.Arms

/-- The arms of a closed alternative certificate with ambient freshness have closed body
certificates with ambient freshness. -/
theorem DeadAltsTrace.ClosedCertificate.arms
    {primitives : Primitives} {globals : GlobalInfo} {limits : RuntimeLimits} {scope : Scope}
    {ambient : FVarId → Prop} {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (certificate :
      DeadAltsTrace.ClosedCertificate primitives globals limits (_scope := scope) trace)
    (fresh : certificate.AmbientFresh ambient) :
    DeadAltsTrace.Arms (fun bodyTrace =>
      ∃ bodyCertificate : DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := scope) bodyTrace,
        bodyCertificate.AmbientFresh ambient) trace := by
  cases certificate with
  | nil => exact .nil
  | cons head tail =>
      cases head with
      | constructor code => exact .constructor _ _ ⟨code, fresh.1⟩ (arms tail fresh.2)
      | default code => exact .default _ _ ⟨code, fresh.1⟩ (arms tail fresh.2)
termination_by sourceAlts.length

namespace DeadAltsTrace.ClosedCertificate

/--
Complete case selection on a closed alternative trace returns the transformed
body together with its exact recursive certificate and inherited invariants.
-/
theorem selectAlt?_some
    {primitives : Primitives}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (certificate :
      DeadAltsTrace.ClosedCertificate primitives globals limits
        (_scope := scope) trace)
    (fresh : certificate.AmbientFresh ambient)
    (hselect :
      selectAlt? tag sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        ∃ bodyCertificate :
            DeadCodeTrace.ClosedCertificate primitives globals limits
              (_scope := scope) bodyTrace,
          selectAlt? tag targetAlts = some targetBody ∧
            bodyCertificate.AmbientFresh ambient ∧
            UsedLocalDecls.Extends start bodyStart ∧
            UsedLocalDecls.Extends bodyFinish finish ∧
            (∀ candidateId,
              bodyTrace.Captured candidateId →
                trace.Captured candidateId) := by
  obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, ⟨bodyCertificate, hbodyFresh⟩,
      hstart, hfinish, hcaptured⟩ := (certificate.arms fresh).selectAlt?_some hselect
  exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, bodyCertificate, htarget, hbodyFresh,
    hstart, hfinish, hcaptured⟩
end DeadAltsTrace.ClosedCertificate

/-- Every operand of one collected let value is live in the resulting set. -/
theorem deadCollectLetValue_live
    (used : UsedLocalDecls) (value : LetValue .impure) :
    LetValue.LiveIn
      (deadCollectLetValue used value) value := by
  cases value with
  | lit | erased =>
      trivial
  | proj _ _ _ hpurity
  | const _ _ _ hpurity =>
      cases hpurity
  | fvar fvarId args =>
      exact
        ⟨deadCollectArgs_extends
            (used.insert fvarId) args fvarId
            (UsedLocalDecls.live_insert_self used fvarId),
          deadCollectArgs_live (used.insert fvarId) args⟩
  | ctor _ args
  | fap _ args
  | pap _ args =>
      exact deadCollectArgs_live used args
  | oproj _ fvarId
  | uproj _ fvarId
  | sproj _ _ fvarId
  | reset _ fvarId
  | box _ fvarId
  | unbox fvarId
  | isShared fvarId =>
      exact UsedLocalDecls.live_insert_self used fvarId
  | reuse fvarId _ _ args =>
      exact
        ⟨deadCollectArgs_extends
            (used.insert fvarId) args fvarId
            (UsedLocalDecls.live_insert_self used fvarId),
          deadCollectArgs_live (used.insert fvarId) args⟩

/-- Invert evaluation of an empty argument list. -/
theorem EvalArgs.nil_values
    {rt : RuntimeModel} {state : rt.State}
    {values : List rt.Value}
    (heval : EvalArgs rt state [] values) :
    values = [] := by
  cases heval
  rfl

/-- Invert evaluation of one argument-list cell. -/
theorem EvalArgs.cons_values
    {rt : RuntimeModel} {state : rt.State}
    {arg : Arg .impure} {args : List (Arg .impure)}
    {values : List rt.Value}
    (heval : EvalArgs rt state (arg :: args) values) :
    ∃ value tail,
      values = value :: tail ∧
      EvalArg rt state arg value ∧
      EvalArgs rt state args tail := by
  cases heval with
  | cons harg htail =>
      exact ⟨_, _, rfl, harg, htail⟩

/--
One live argument evaluates to the same value in agreeing states.
-/
theorem State.AgreesOnUsed.evalArg
    {primitives : Primitives} {used : UsedLocalDecls}
    {left right : State} {arg : Arg .impure} {value : Value}
    (hstates : State.AgreesOnUsed used left right)
    (hlive : Arg.LiveIn used arg)
    (heval : EvalArg (model primitives) left arg value) :
    EvalArg (model primitives) right arg value := by
  cases arg with
  | erased =>
      have hvalue := EvalArg.erased_value heval
      subst value
      exact EvalArg.erased
  | fvar fvarId =>
      have hread := EvalArg.fvar_read heval
      apply EvalArg.fvar
      exact
        (hstates.read_eq fvarId hlive).symm.trans hread
  | type _ hpurity =>
      cases hpurity

/--
A live argument list evaluates to the same values in agreeing
states.
-/
theorem State.AgreesOnUsed.evalArgs
    {primitives : Primitives} {used : UsedLocalDecls}
    {left right : State}
    {args : List (Arg .impure)} {values : List Value}
    (hstates : State.AgreesOnUsed used left right)
    (hlive : ArgsLiveIn used args)
    (heval : EvalArgs (model primitives) left args values) :
    EvalArgs (model primitives) right args values := by
  induction hlive generalizing values with
  | nil =>
      have hvalues := EvalArgs.nil_values heval
      subst values
      exact EvalArgs.nil
  | @cons arg args hliveArg _ ih =>
      obtain ⟨value, tail, rfl, harg, htail⟩ :=
        EvalArgs.cons_values heval
      exact EvalArgs.cons
        (hstates.evalArg hliveArg harg)
        (ih htail)

/-- A concrete object projection transports across an identical heap. -/
theorem ObjectProjection.transportHeap
    {index : Nat} {object result : Value}
    {leftState rightState : State}
    (hheap : leftState.heap = rightState.heap)
    (hprojection :
      ObjectProjection index object leftState leftState result) :
    ObjectProjection index object rightState rightState result := by
  cases hprojection with
  | constructor hlookup hpayload hfield =>
      exact ObjectProjection.constructor
        (by
          rw [← hheap]
          exact hlookup)
        hpayload hfield

/-- A concrete machine-word projection transports across an identical heap. -/
theorem USizeProjection.transportHeap
    {index : Nat} {object result : Value}
    {leftState rightState : State}
    (hheap : leftState.heap = rightState.heap)
    (hprojection :
      USizeProjection index object leftState leftState result) :
    USizeProjection index object rightState rightState result := by
  cases hprojection with
  | constructor hlookup hpayload hindex hfield =>
      exact USizeProjection.constructor
        (by
          rw [← hheap]
          exact hlookup)
        hpayload hindex hfield

/-- A concrete scalar-byte projection transports across an identical heap. -/
theorem ScalarProjection.transportHeap
    {byteOrder : ByteOrder}
    {wordIndex offset : Nat} {resultType : Expr}
    {object result : Value} {leftState rightState : State}
    (hheap : leftState.heap = rightState.heap)
    (hprojection :
      ScalarProjection byteOrder wordIndex offset resultType object
        leftState leftState result) :
    ScalarProjection byteOrder wordIndex offset resultType object
      rightState rightState result := by
  cases hprojection with
  | constructor hlookup hpayload hindex htype hbytes hbound hslice =>
      exact ScalarProjection.constructor
        (by
          rw [← hheap]
          exact hlookup)
        hpayload hindex htype hbytes hbound hslice

/-- A concrete `isShared` observation transports across an identical heap. -/
theorem IsShared.transportHeap
    {value result : Value} {leftState rightState : State}
    (hheap : leftState.heap = rightState.heap)
    (hshared : IsShared value leftState leftState result) :
    IsShared value rightState rightState result := by
  cases hshared with
  | heap hlookup =>
      exact IsShared.heap (by
        rw [← hheap]
        exact hlookup)

/-- Every concrete state-neutral let evaluation leaves the state unchanged. -/
theorem EvalLet.state_eq_of_stateNeutral
    {primitives : Primitives}
    {state state' : State} {resultType : Expr}
    {value : LetValue .impure} {result : Value}
    (hneutral : LetValue.StateNeutral value)
    (heval :
      EvalLet (model primitives.withConcreteBoxing)
        state resultType value state' result) :
    state' = state := by
  cases hneutral with
  | erased =>
      exact
        ((EvalLet.erased_iff
          (model primitives.withConcreteBoxing)
          state state' resultType result).mp heval).1
  | objectProjection index objectId =>
      obtain ⟨object, _, hprojection⟩ :=
        (EvalLet.objectProjection_iff
          (model primitives.withConcreteBoxing)
          state state' resultType index objectId result).mp heval
      change
        ObjectProjection index object state state' result
        at hprojection
      exact ObjectProjection.preservesState hprojection
  | usizeProjection index objectId =>
      obtain ⟨object, _, hprojection⟩ :=
        (EvalLet.usizeProjection_iff
          (model primitives.withConcreteBoxing)
          state state' resultType index objectId result).mp heval
      change
        USizeProjection index object state state' result
        at hprojection
      exact USizeProjection.preservesState hprojection
  | scalarProjection wordIndex offset objectId =>
      obtain ⟨object, _, hprojection⟩ :=
        (EvalLet.scalarProjection_iff
          (model primitives.withConcreteBoxing)
          state state' resultType wordIndex offset objectId result).mp heval
      change
        ScalarProjection primitives.byteOrder wordIndex offset
          resultType object state state' result
        at hprojection
      exact ScalarProjection.preservesState hprojection
  | unbox valueId =>
      obtain ⟨_, _, hunbox⟩ :=
        (EvalLet.unbox_iff
          (model primitives.withConcreteBoxing)
          state state' resultType valueId result).mp heval
      change
        UnboxEvaluation primitives.byteOrder resultType _
          state state' result
        at hunbox
      exact UnboxEvaluation.preservesState hunbox
  | isShared valueId =>
      obtain ⟨sharedValue, _, hshared⟩ :=
        (EvalLet.isShared_iff
          (model primitives.withConcreteBoxing)
          state state' resultType valueId result).mp heval
      change IsShared sharedValue state state' result at hshared
      exact IsShared.preservesState hshared

/--
A state-neutral let value evaluates to the same result in states that agree on
its live operands and have the same heap.
-/
theorem State.AgreesOnUsed.evalLet_stateNeutral
    {primitives : Primitives} {used : UsedLocalDecls}
    {left right left' : State} {resultType : Expr}
    {value : LetValue .impure} {result : Value}
    (hstates : State.AgreesOnUsed used left right)
    (hlive : LetValue.LiveIn used value)
    (hneutral : LetValue.StateNeutral value)
    (heval :
      EvalLet (model primitives.withConcreteBoxing)
        left resultType value left' result) :
    EvalLet (model primitives.withConcreteBoxing)
      right resultType value right result := by
  have hleft := EvalLet.state_eq_of_stateNeutral hneutral heval
  subst left'
  cases hneutral with
  | erased =>
      obtain ⟨_, rfl⟩ :=
        (EvalLet.erased_iff
          (model primitives.withConcreteBoxing)
          left left resultType result).mp heval
      exact EvalLet.erased
  | objectProjection index objectId =>
      obtain ⟨object, hobject, hprojection⟩ :=
        (EvalLet.objectProjection_iff
          (model primitives.withConcreteBoxing)
          left left resultType index objectId result).mp heval
      change
        ObjectProjection index object left left result
        at hprojection
      exact EvalLet.objectProjection
        ((hstates.read_eq objectId hlive).symm.trans hobject)
        (ObjectProjection.transportHeap hstates.heap_eq hprojection)
  | usizeProjection index objectId =>
      obtain ⟨object, hobject, hprojection⟩ :=
        (EvalLet.usizeProjection_iff
          (model primitives.withConcreteBoxing)
          left left resultType index objectId result).mp heval
      change
        USizeProjection index object left left result
        at hprojection
      exact EvalLet.usizeProjection
        ((hstates.read_eq objectId hlive).symm.trans hobject)
        (USizeProjection.transportHeap hstates.heap_eq hprojection)
  | scalarProjection wordIndex offset objectId =>
      obtain ⟨object, hobject, hprojection⟩ :=
        (EvalLet.scalarProjection_iff
          (model primitives.withConcreteBoxing)
          left left resultType wordIndex offset objectId result).mp heval
      change
        ScalarProjection primitives.byteOrder wordIndex offset
          resultType object left left result
        at hprojection
      exact EvalLet.scalarProjection
        ((hstates.read_eq objectId hlive).symm.trans hobject)
        (ScalarProjection.transportHeap hstates.heap_eq hprojection)
  | unbox valueId =>
      obtain ⟨input, hvalue, hunbox⟩ :=
        (EvalLet.unbox_iff
          (model primitives.withConcreteBoxing)
          left left resultType valueId result).mp heval
      change
        UnboxEvaluation primitives.byteOrder resultType input
          left left result
        at hunbox
      have hheap :
          ∀ address object,
            left.heap address = some object →
              right.heap address = some object := by
        intro address object hlookup
        rw [← hstates.heap_eq]
        exact hlookup
      exact EvalLet.unbox
        ((hstates.read_eq valueId hlive).symm.trans hvalue)
        (UnboxEvaluation.transport_heap hunbox hheap)
  | isShared valueId =>
      obtain ⟨sharedValue, hvalue, hshared⟩ :=
        (EvalLet.isShared_iff
          (model primitives.withConcreteBoxing)
          left left resultType valueId result).mp heval
      change IsShared sharedValue left left result at hshared
      exact EvalLet.isShared
        ((hstates.read_eq valueId hlive).symm.trans hvalue)
        (IsShared.transportHeap hstates.heap_eq hshared)

/--
Installing the result of a dead state-neutral let changes none of the
continuation's live observations.
-/
theorem EvalLet.deadWrite_agrees
    {primitives : Primitives} {used : UsedLocalDecls}
    {state state' : State} {resultType : Expr}
    {value : LetValue .impure} {result : Value}
    {resultId : FVarId}
    (hneutral : LetValue.StateNeutral value)
    (hdead : used.contains resultId = false)
    (heval :
      EvalLet (model primitives.withConcreteBoxing)
        state resultType value state' result) :
    State.AgreesOnUsed used
      (state'.write resultId result) state := by
  have hstate := EvalLet.state_eq_of_stateNeutral hneutral heval
  subst state'
  exact
    (State.AgreesOn.refl state).writeLeft resultId result
      (UsedLocalDecls.excludesName_of_not_contains hdead)

/--
Agreement on a larger used-local set implies agreement on every
name from a smaller set.
-/
theorem State.AgreesOnUsed.mono
    {before after : UsedLocalDecls}
    {left right : State}
    (hextends : UsedLocalDecls.Extends before after)
    (hstates : State.AgreesOnUsed after left right) :
    State.AgreesOnUsed before left right where
  heap_eq := hstates.heap_eq
  next_eq := hstates.next_eq
  read_eq := by
    intro fvarId hlive
    exact hstates.read_eq fvarId (hextends fvarId hlive)

/-- Replacing the same heap object in agreeing states preserves agreement. -/
theorem State.AgreesOn.replaceObject
    {live : FVarId → Prop}
    {left right : State}
    (hstates : State.AgreesOn live left right)
    (address : Address) (object : HeapObject) :
    State.AgreesOn live
      (left.replaceObject address object)
      (right.replaceObject address object) where
  heap_eq := by
    simp [State.replaceObject, hstates.heap_eq]
  next_eq := hstates.next_eq
  read_eq := by
    intro fvarId hlive
    change left.read fvarId = right.read fvarId
    exact hstates.read_eq fvarId hlive

/-- Erasing the same heap object in agreeing states preserves agreement. -/
theorem State.AgreesOn.eraseObject
    {live : FVarId → Prop}
    {left right : State}
    (hstates : State.AgreesOn live left right)
    (address : Address) :
    State.AgreesOn live
      (left.eraseObject address)
      (right.eraseObject address) where
  heap_eq := by
    simp [State.eraseObject, hstates.heap_eq]
  next_eq := hstates.next_eq
  read_eq := by
    intro fvarId hlive
    change left.read fvarId = right.read fvarId
    exact hstates.read_eq fvarId hlive

/--
A concrete object-field write transports across agreeing states and preserves
their live-local observation.
-/
theorem State.AgreesOn.objectSet
    {live : FVarId → Prop}
    {left right left' : State}
    {object value : Value} {index : Nat}
    (hstates : State.AgreesOn live left right)
    (hset : ObjectSet object index value left left') :
    ∃ right',
      ObjectSet object index value right right' ∧
        State.AgreesOn live left' right' := by
  cases hset with
  | @constructor heapObject _ address _ _ objectFields usizeFields scalarBytes
      hlookup hpayload hindex hvalue =>
      have hrightLookup :
          right.heap address = some heapObject := by
        rw [← hstates.heap_eq]
        exact hlookup
      exact
        ⟨right.replaceObject address
            (heapObject.withObjectField index value),
          ObjectSet.constructor
            hrightLookup hpayload hindex hvalue,
          hstates.replaceObject address
            (heapObject.withObjectField index value)⟩

/--
A constructor-tag write transports across agreeing states and preserves
their live-local observation.
-/
theorem State.AgreesOn.setTag
    {live : FVarId → Prop}
    {left right left' : State}
    {object : Value} {tag : Nat}
    (hstates : State.AgreesOn live left right)
    (hset : SetTag object tag left left') :
    ∃ right',
      SetTag object tag right right' ∧
        State.AgreesOn live left' right' := by
  cases hset with
  | @constructor heapObject address _ _ objectFields usizeFields scalarBytes
      hlookup hpayload =>
      have hrightLookup :
          right.heap address = some heapObject := by
        rw [← hstates.heap_eq]
        exact hlookup
      exact
        ⟨right.replaceObject address (heapObject.withTag tag),
          SetTag.constructor hrightLookup hpayload,
          hstates.replaceObject address (heapObject.withTag tag)⟩

/--
A machine-word field write transports across agreeing states and preserves
their live-local observation.
-/
theorem State.AgreesOn.usizeSet
    {live : FVarId → Prop}
    {left right left' : State}
    {object value : Value} {index : Nat}
    (hstates : State.AgreesOn live left right)
    (hset : USizeSet object index value left left') :
    ∃ right',
      USizeSet object index value right right' ∧
        State.AgreesOn live left' right' := by
  cases hset with
  | @constructor heapObject _ address word _ objectFields usizeFields
      scalarBytes hlookup hpayload hbase hindex =>
      have hrightLookup :
          right.heap address = some heapObject := by
        rw [← hstates.heap_eq]
        exact hlookup
      exact
        ⟨right.replaceObject address
            (heapObject.withUSizeField
              (index - objectFields.length) word),
          USizeSet.constructor
            hrightLookup hpayload hbase hindex,
          hstates.replaceObject address
            (heapObject.withUSizeField
              (index - objectFields.length) word)⟩

/--
A scalar-byte field write transports across agreeing states and preserves
their live-local observation.
-/
theorem State.AgreesOn.scalarSet
    {live : FVarId → Prop}
    {left right left' : State}
    {byteOrder : ByteOrder}
    {object value : Value} {wordIndex offset : Nat} {type : Expr}
    (hstates : State.AgreesOn live left right)
    (hset :
      ScalarSet byteOrder object wordIndex offset value type left left') :
    ∃ right',
      ScalarSet byteOrder object wordIndex offset value type right right' ∧
        State.AgreesOn live left' right' := by
  cases hset with
  | @constructor heapObject _ bytes _ address scalar _ _
      objectFields usizeFields scalarBytes
      hlookup hpayload hindex htype hbytes hbound =>
      have hrightLookup :
          right.heap address = some heapObject := by
        rw [← hstates.heap_eq]
        exact hlookup
      exact
        ⟨right.replaceObject address
            (heapObject.withScalarBytes offset bytes),
          ScalarSet.constructor
            hrightLookup hpayload hindex htype hbytes hbound,
          hstates.replaceObject address
            (heapObject.withScalarBytes offset bytes)⟩

/--
A concrete reference-count increment transports across agreeing states and
preserves their live-local observation.
-/
theorem State.AgreesOn.increment
    {live : FVarId → Prop}
    {left right left' : State}
    {value : Value} {count : Nat} {check persistent : Bool}
    (hstates : State.AgreesOn live left right)
    (hstep : Increment value count check persistent left left') :
    ∃ right',
      Increment value count check persistent right right' ∧
        State.AgreesOn live left' right' := by
  cases hstep with
  | persistent =>
      exact ⟨right, .persistent _ _ _ _, hstates⟩
  | taggedChecked =>
      exact ⟨right, .taggedChecked _ _ _, hstates⟩
  | @heap heapObject address _ _ _ hlookup =>
      have hrightLookup :
          right.heap address = some heapObject := by
        rw [← hstates.heap_eq]
        exact hlookup
      exact
        ⟨right.replaceObject address
            (heapObject.withReferences
              (heapObject.header.references.increment count)),
          Increment.heap hrightLookup,
          hstates.replaceObject address
            (heapObject.withReferences
              (heapObject.header.references.increment count))⟩

/--
A direct object deletion transports across agreeing states and preserves
their live-local observation.
-/
theorem State.AgreesOn.deleteObject
    {live : FVarId → Prop}
    {left right left' : State}
    {value : Value}
    (hstates : State.AgreesOn live left right)
    (hdelete : DeleteObject value left left') :
    ∃ right',
      DeleteObject value right right' ∧
        State.AgreesOn live left' right' := by
  cases hdelete with
  | tagged =>
      exact ⟨right, .tagged _ _, hstates⟩
  | scalar =>
      exact ⟨right, .scalar _ _, hstates⟩
  | @heap heapObject address _ hlookup =>
      have hrightLookup :
          right.heap address = some heapObject := by
        rw [← hstates.heap_eq]
        exact hlookup
      exact
        ⟨right.eraseObject address, .heap hrightLookup,
          hstates.eraseObject address⟩

/--
One synchronous release step transports across agreeing states, choosing the
same reference-count branch and the same child worklist.
-/
theorem State.AgreesOn.synchronousReleaseStep
    {live : FVarId → Prop}
    {left right left' : State}
    {worklist worklist' : List Value}
    (hstates : State.AgreesOn live left right)
    (hstep :
      SynchronousReleaseStep worklist left worklist' left') :
    ∃ right',
      SynchronousReleaseStep worklist right worklist' right' ∧
        State.AgreesOn live left' right' := by
  cases hstep with
  | tagged =>
      exact ⟨right, .tagged _ _ _, hstates⟩
  | @uncounted heapObject address rest _ hlookup hreferences =>
      have hrightLookup :
          right.heap address = some heapObject := by
        rw [← hstates.heap_eq]
        exact hlookup
      exact
        ⟨right, .uncounted hrightLookup hreferences, hstates⟩
  | @nonfinal heapObject references address rest _ hlookup hdecrement =>
      have hrightLookup :
          right.heap address = some heapObject := by
        rw [← hstates.heap_eq]
        exact hlookup
      exact
        ⟨right.replaceObject address
            (heapObject.withReferences references),
          .nonfinal hrightLookup hdecrement,
          hstates.replaceObject address
            (heapObject.withReferences references)⟩
  | @final heapObject children address rest _ hlookup hfinal hchildren =>
      have hrightLookup :
          right.heap address = some heapObject := by
        rw [← hstates.heap_eq]
        exact hlookup
      exact
        ⟨right.eraseObject address,
          .final hrightLookup hfinal hchildren,
          hstates.eraseObject address⟩

/--
A complete synchronous release transports across agreeing states while
preserving the final live-local observation.
-/
theorem State.AgreesOn.synchronousRelease
    {live : FVarId → Prop}
    {left right left' : State}
    {worklist worklist' : List Value}
    (hstates : State.AgreesOn live left right)
    (hrelease :
      SynchronousRelease worklist left worklist' left') :
    ∃ right',
      SynchronousRelease worklist right worklist' right' ∧
        State.AgreesOn live left' right' := by
  induction hrelease generalizing right with
  | refl =>
      exact ⟨right, .refl _ _, hstates⟩
  | tail hstep hrest ih =>
      rcases hstates.synchronousReleaseStep hstep with
        ⟨middle, hrightStep, hmiddle⟩
      rcases ih hmiddle with
        ⟨right', hrightRest, hfinal⟩
      exact ⟨right', .tail hrightStep hrightRest, hfinal⟩

/--
Releasing one constructor field transports across agreeing states and clears
the same owned slot on both sides.
-/
theorem State.AgreesOn.constructorReleaseField
    {live : FVarId → Prop}
    {left right left' : State}
    {address index : Nat}
    (hstates : State.AgreesOn live left right)
    (hfield :
      ConstructorReleaseField address index left left') :
    ∃ right',
      ConstructorReleaseField address index right right' ∧
        State.AgreesOn live left' right' := by
  cases hfield with
  | @intro object objectFields _ child _ released _
      releasedObject releasedFields releasedUSize releasedScalar
      usizeFields scalarBytes hlookup hpayload hfield hrelease
      hlookupReleased hpayloadReleased hfieldReleased =>
      have hrightLookup :
          right.heap address = some object := by
        rw [← hstates.heap_eq]
        exact hlookup
      rcases hstates.synchronousRelease hrelease with
        ⟨rightReleased, hrightRelease, hreleased⟩
      have hrightReleasedLookup :
          rightReleased.heap address = some releasedObject := by
        rw [← hreleased.heap_eq]
        exact hlookupReleased
      exact
        ⟨rightReleased.replaceObject address <|
            releasedObject.withObjectField index Value.erased,
          .intro hrightLookup hpayload hfield hrightRelease
            hrightReleasedLookup hpayloadReleased hfieldReleased,
          hreleased.replaceObject address <|
            releasedObject.withObjectField index Value.erased⟩

/--
Releasing a constructor-field prefix transports across agreeing states.
-/
theorem State.AgreesOn.constructorReleaseFields
    {live : FVarId → Prop}
    {left right left' : State}
    {address start count : Nat}
    (hstates : State.AgreesOn live left right)
    (hfields :
      ConstructorReleaseFields address start count left left') :
    ∃ right',
      ConstructorReleaseFields address start count right right' ∧
        State.AgreesOn live left' right' := by
  induction hfields generalizing right with
  | zero =>
      exact ⟨right, .zero _ _ _, hstates⟩
  | succ hfield hrest ih =>
      rcases hstates.constructorReleaseField hfield with
        ⟨middle, hrightField, hmiddle⟩
      rcases ih hmiddle with
        ⟨right', hrightRest, hfinal⟩
      exact ⟨right', .succ hrightField hrightRest, hfinal⟩

/--
The concrete reference decrement transports across agreeing states.
-/
theorem State.AgreesOn.referenceDecrement
    {live : FVarId → Prop}
    {left right left' : State}
    {value : Value} {count : Nat} {check isPersistent : Bool}
    {knownObjects : Option Nat}
    (hstates : State.AgreesOn live left right)
    (hdecrement :
      ReferenceDecrement value count check isPersistent knownObjects
        left left') :
    ∃ right',
      ReferenceDecrement value count check isPersistent knownObjects
          right right' ∧
        State.AgreesOn live left' right' := by
  cases hdecrement with
  | persistent =>
      exact ⟨right, .persistent _ _ _ _ _, hstates⟩
  | taggedChecked payload count hcount state =>
      exact
        ⟨right, .taggedChecked payload count hcount right, hstates⟩
  | genericHeap hcount hrelease =>
      rcases hstates.synchronousRelease hrelease with
        ⟨right', hrightRelease, hfinal⟩
      exact
        ⟨right', .genericHeap hcount hrightRelease, hfinal⟩
  | knownShared hcount hlookup hshared hrelease =>
      rename_i object address objectCount
      have hrightLookup :
          right.heap address = some object := by
        rw [← hstates.heap_eq]
        exact hlookup
      rcases hstates.synchronousRelease hrelease with
        ⟨right', hrightRelease, hfinal⟩
      exact
        ⟨right',
          .knownShared hcount hrightLookup hshared hrightRelease,
          hfinal⟩
  | knownExclusive hcount hlookup hpayload hreferences hobjects hrelease =>
      rename_i object objectCount address released objectFields
        usizeFields scalarBytes
      have hrightLookup :
          right.heap address = some object := by
        rw [← hstates.heap_eq]
        exact hlookup
      rcases hstates.constructorReleaseFields hrelease with
        ⟨rightReleased, hrightRelease, hreleased⟩
      refine
        ⟨rightReleased.eraseObject address,
          .knownExclusive hcount hrightLookup hpayload hreferences hobjects
            hrightRelease,
          ?_⟩
      exact hreleased.eraseObject address

/--
Observation laws required from the reference-count and direct-deletion
primitives used by dead-local elimination.

The runtime must discharge these fields from its concrete
persistent, checked-tagged, non-final, final-release, and direct-deletion
relations. Keeping the laws separate from `Primitives` makes the remaining
runtime refinement obligation visible at every validator call.
-/
structure Primitives.ReferenceEffectObservation
    (primitives : Primitives) : Prop where
  decrement :
    ∀ {live : FVarId → Prop}
      {value : Value} {count : Nat} {check persistent : Bool}
      {objects : Option Nat} {left right left' : State},
      State.AgreesOn live left right →
        primitives.decrement value count check persistent objects
            left left' →
          ∃ right',
            primitives.decrement value count check persistent objects
                right right' ∧
              State.AgreesOn live left' right'
  delete :
    ∀ {live : FVarId → Prop}
      {value : Value} {left right left' : State},
      State.AgreesOn live left right →
        primitives.delete value left left' →
          ∃ right',
            primitives.delete value right right' ∧
              State.AgreesOn live left' right'

/--
The concrete reference/deletion overlay satisfies the dead-local observation
laws.
-/
theorem Primitives.withConcreteReferenceEffects_observation
    (primitives : Primitives) :
    ReferenceEffectObservation primitives.withConcreteReferenceEffects where
  decrement := by
    intro live value count check isPersistent knownObjects
      left right left' hstates hdecrement
    exact hstates.referenceDecrement hdecrement
  delete := by
    intro live value left right left' hstates hdelete
    exact hstates.deleteObject hdelete

/--
Forgetting all tracked locals transports the explicit-boxing state invariant
across states with the same heap and allocation frontier.

This theorem deliberately rebuilds the context as empty. Dead-local
elimination does not need to retain proofs about local bindings that the
continuation no longer observes.
-/
def ExplicitStateRelation.forgetTargetLocals
    {primitives : Primitives}
    {source left right : State}
    {context : ExplicitValueContext}
    {live : FVarId → Prop}
    (hpost :
      ExplicitStateRelation primitives source left context)
    (hstates : State.AgreesOn live left right) :
    ExplicitStateRelation primitives source right [] := by
  cases left with
  | mk leftLocals leftHeap leftNext =>
      cases right with
      | mk rightLocals rightHeap rightNext =>
          have hheap : leftHeap = rightHeap :=
            hstates.heap_eq
          have hnext : leftNext = rightNext :=
            hstates.next_eq
          subst rightHeap
          subst rightNext
          exact {
            embedding := hpost.embedding
            sourceHeapBelowNext := hpost.sourceHeapBelowNext
            sourceHeapClosed := hpost.sourceHeapClosed
            targetWellFormed := {
              heapBelowNext := hpost.targetWellFormed.heapBelowNext
              validObjects := hpost.targetWellFormed.validObjects
            }
            sourceValuesBelow := by
              intro binding hmem
              nomatch hmem
            relatedValues :=
              State.RelatedValues.nil primitives.byteOrder source
                {
                  locals := rightLocals
                  heap := leftHeap
                  next := leftNext
                }
                hpost.embedding
            sourceCaseTyping :=
              ExplicitValueContext.SourceCaseTyped.nil source
            heapCorrespondence :=
              hpost.heapCorrespondence.transportTarget
                (AddressEmbedding.Extends.refl hpost.embedding)
                (by
                  intro address object hlookup
                  exact hlookup)
          }

/--
Forgetting target locals leaves every mapped source address unchanged.
-/
theorem ExplicitStateRelation.forgetTargetLocals_extends
    {primitives : Primitives}
    {source left right : State}
    {context : ExplicitValueContext}
    {live : FVarId → Prop}
    (hpost :
      ExplicitStateRelation primitives source left context)
    (hstates : State.AgreesOn live left right) :
    AddressEmbedding.Extends hpost.embedding
      (ExplicitStateRelation.forgetTargetLocals
        hpost hstates).embedding := by
  cases left with
  | mk leftLocals leftHeap leftNext =>
      cases right with
      | mk rightLocals rightHeap rightNext =>
          have hheap : leftHeap = rightHeap :=
            hstates.heap_eq
          have hnext : leftNext = rightNext :=
            hstates.next_eq
          subst rightHeap
          subst rightNext
          exact AddressEmbedding.Extends.refl hpost.embedding

end Runtime

end LeanCodegen
