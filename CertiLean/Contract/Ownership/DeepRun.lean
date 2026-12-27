/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Ownership.FieldTypes

import all CertiLean.Source.Ownership.StepsKeep

/-!
# Runs that keep the field types of the heap

`DeepsHold layouts fields types` (module `FieldTypes`) survives each checked step of the impure
LCNF; here it holds at every state of a run of a checked code, for every program, by the walks of
module `StepsKeep`:

* `DeepsHold.steps`: where every tag of `layouts` is below `ctors`, the steps other than a `let`,
  a `cases` and a `setTag` keep `DeepsHold` at the object stores that `objectSetTyped` accepts
  (`StepsKeep`): the write of a variable without a type (`DeepsHold.writeUntyped`), a checked
  object store (`DeepsHold.objectSetTyped`), and a word store and a byte store, which keep the
  cells and the variables (`DeepsHold.kept`).
* `letDeeps ctors layouts fields types d`: the decidable check of a `let` in such a run:
  `letDeepsTyped`, or the variable of `d` has no type in `types` (`untyped`).
  `DeepsHold.writeDeeps`: the write of a `let` that `letDeeps` accepts keeps `DeepsHold`, under
  primitives that keep the cells and the locals and calls of `R` that keep both
  (`DeepsHold.writeLet`, `DeepsHold.writeUntypedLet`).
* `CasesFit.ofDeeps`: every code that `layoutCheckedLets c (letDeeps ..) types` and
  `osetsChecked (objectSetTyped ..)` accept fits, from a state of `DeepsHold`, a condition `fit` at
  its `cases` when `fit` holds at the alternatives of each `cases` that `c` accepts in a state of
  `DeepsHold`, at jump facts that hold where `DeepsHold` holds (`CasesFit.ofSteps` at
  `DeepsHold.steps`). At `fit` the state condition `DeepsHold`, `DeepsHold` holds at every `cases`
  of the run.
* `exec_deepsRestrict`: a run of such a code whose calls pass `CallsLayoutTyped`, from a state of
  `DeepsHold`, is a run under the calls of `R` at values with `CallLayouts` in the caller state
  (`exec_stepsRestrict` at `DeepsHold.steps`; the arguments by `DeepsHold.layoutsHold` and
  `ArgsLayouts.ofEvalArgs`). `exec_deepsHold`: such a run returns in a state of `DeepsHold`
  (`exec_deepsCall` at no signature).
* `DeepsAbove.steps`: the same steps keep `DeepsAbove` at every base typing; `DeepsHold.steps` is
  its instance (`StepsKeep.ofIff`).
* `letDeepsCall ctors layouts fields types signature d`: `callTyped` at `signature`,
  `letDeepsTyped`, or a variable without a type of a `let` that is not a call of a function with a
  signature (`callSigned`). `DeepsAbove.writeDeepsCall`: its write keeps `DeepsAbove` under the
  contract `CallTyped` at every function with a signature and calls of the other functions that
  keep the cells. `exec_deepsCall`: a run of a code whose `let`s pass it returns in a state of
  `DeepsAbove` at the same base typing; `exec_deepsHold` is its instance at no signature
  (`letDeeps_call`).
* `CellsKept.prim`: the modeled externs of the source model keep the cells (`Model.Prim.keeps`).
  `CellsKept.stepsRel`: `CellsKept` is a relation of `StepsRel` at no object store.
  `closedCall_cellsKept`: every closed call of a program whose bodies have no object store keeps
  the cells (`closedCall_keeps`); with `closedCall_keepsLocals` such calls satisfy the
  premises on the calls above.
* `TagsKnown types known state`: each variable with a type and a known tag in `known` (the tags of
  the alternatives of the enclosing `cases`, module `StepsKeep`: `knownCheckedLets`) holds a value
  of that case tag. `TagsKnown.cons` adds the tag of a `cases`; `TagsKnown.kept` and
  `TagsKnown.write`: the steps that keep the layouts keep it, and so does the write of a variable
  without a type or without a known tag.
* `projectionKnown fields types known d`: an object projection of a variable with a known tag
  whose field type at that tag is the type of the variable of `d`;
  `DeepsHold.writeProjectionKnown`: its write keeps `DeepsHold` in a state of `TagsKnown`.
  `letKnown`: `letDeeps` or `projectionKnown`, at a variable without a type or a known tag.
* `exec_deepsKnown`: a run of a code that `knownCheckedLets c (letKnown ..) types []` and
  `osetsChecked (objectSetTyped ..)` accept, from a state of `DeepsHold`, returns in a state of
  `DeepsHold` (`exec_stepsKnown` at `DeepsHold.stepsKnown` and `DeepsHold.writeKnown`): the
  projections of a field whose type depends on the constructor are checked in the alternative of
  that constructor. The code of a join point is checked with no known tag.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- **`StepsKeep` along an equivalence**: a condition equivalent to a condition that the steps
keep is kept by them. For every condition. -/
theorem StepsKeep.ofIff {primitives : Primitives} {R : Source.CallRel (ghostRC (model primitives))}
    {types : List (FVarId × Name)} {o : FVarId → Nat → Arg .impure → Bool}
    {Inv Inv' : Runtime.State → Prop} (h : StepsKeep primitives R types o Inv)
    (hiff : ∀ state, Inv' state ↔ Inv state) : StepsKeep primitives R types o Inv' :=
  ⟨fun hx hs => (hiff _).2 (h.write hx ((hiff _).1 hs)),
    fun ho ht ha hset hs => (hiff _).2 (h.objectSet ho ht ha hset ((hiff _).1 hs)),
    fun hset hs => (hiff _).2 (h.usizeSet hset ((hiff _).1 hs)),
    fun hset hs => (hiff _).2 (h.scalarSet hset ((hiff _).1 hs))⟩

/-- **The steps other than a `let`, a `cases` and a `setTag` keep `DeepsAbove`** at the object
stores that `objectSetTyped` accepts (`StepsKeep`), where every tag of `layouts` is below `ctors`:
the write of a variable without a type (`DeepsAbove.writeUntyped`), a checked object store
(`DeepsAbove.objectSetTyped`), and a word store (`CellsKept.usizeSet`) and a byte store
(`CellsKept.scalarSet`), which keep the cells and the variables (`DeepsAbove.kept`). For every
program, every calls and every base typing. -/
theorem DeepsAbove.steps {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {ctors : Name → Nat} {above : Address → Option Name}
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName) :
    StepsKeep primitives R types (Invariant.objectSetTyped ctors layouts fields types)
      (DeepsAbove layouts fields types above) :=
  ⟨fun hx h => DeepsAbove.writeUntyped hx (CellsKept.refl _) (fun _ => rfl) h,
    fun ho htarget harg hset h => DeepsAbove.objectSetTyped hctors ho htarget harg hset h,
    fun hset h => DeepsAbove.kept (CellsKept.usizeSet hset)
      (fun x => congrFun (USizeSet.locals hset) x) h,
    fun hset h => DeepsAbove.kept (CellsKept.scalarSet hset)
      (fun x => congrFun (ScalarSet.locals hset) x) h⟩

/-- **The steps other than a `let`, a `cases` and a `setTag` keep `DeepsHold`** at the object
stores that `objectSetTyped` accepts (`StepsKeep`), where every tag of `layouts` is below `ctors`:
the write of a variable without a type (`DeepsHold.writeUntyped`), a checked object store
(`DeepsHold.objectSetTyped`), and a word store (`CellsKept.usizeSet`) and a byte store
(`CellsKept.scalarSet`), which keep the cells and the variables (`DeepsHold.kept`):
`DeepsAbove.steps` at no base typing. For every program and every calls. -/
theorem DeepsHold.steps {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {ctors : Name → Nat}
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName) :
    StepsKeep primitives R types (Invariant.objectSetTyped ctors layouts fields types)
      (DeepsHold layouts fields types) :=
  (DeepsAbove.steps (above := fun _ => none) hctors).ofIff
    fun _ => ⟨DeepsHold.above, DeepsAbove.deepsHold⟩

/-- `letDeeps ctors layouts fields types d`: the decidable check of the write of a `let` in a run
at `DeepsHold`: `d` passes `letDeepsTyped`, or its variable has no type in `types`
(`untyped`). -/
def letDeeps (ctors : Name → Nat) (layouts : Name → Nat → Option CtorInfo)
    (fields : Name → Nat → Nat → Option Name) (types : List (FVarId × Name))
    (d : LetDecl .impure) : Bool :=
  letDeepsTyped ctors layouts fields types d || untyped types d.fvarId

/-- **The write of a checked `let` keeps `DeepsHold`**: where every tag of `layouts` is below
`ctors`, under primitives that keep the cells and the locals and calls of `R` that keep both, the
write of a `let` that `letDeeps` accepts keeps `DeepsHold` (`DeepsHold.writeLet`,
`DeepsHold.writeUntypedLet`). For every `let` and every state. -/
theorem DeepsHold.writeDeeps {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {ctors : Name → Nat} (hprims : primitives.KeepsCells) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → CellsKept s s')
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
    {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hd : letDeeps ctors layouts fields types d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsHold layouts fields types s) :
    DeepsHold layouts fields types (s'.write d.fvarId v) :=
  ((Bool.or_eq_true _ _).mp hd).elim (fun hd => DeepsHold.writeLet hctors hd hv h)
    fun hd => DeepsHold.writeUntypedLet hprims hkeeps hlocals hcall hd hv h

/-- The modeled externs of the source model (`Model.Prim`, the calls of `Model.prims`) keep the
cells: `Model.Prim.keeps` at `CellsKept`; a change of a reference count keeps the tag and the
fields of its cell. -/
theorem CellsKept.prim {function : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {result : Runtime.Value}
    (hcall : Model.Prim function values state state' result) : CellsKept state state' :=
  hcall.keeps CellsKept.refl CellsKept.trans CellsKept.allocate fun _ hlookup =>
    CellsKept.replaceObject hlookup (ShapeKept.refl _) fun _ _ _ hpayload => ⟨_, _, hpayload⟩

/-- `CellsKept` is a relation of `StepsRel` at no object store: the other steps keep the tag and
the object fields of every old cell (an object store changes an object field). -/
theorem CellsKept.stepsRel : StepsRel (fun _ _ _ => false) CellsKept :=
  ⟨CellsKept.trans, fun hheap hnext => CellsKept.ofHeap hheap (Nat.le_of_eq hnext.symm),
    CellsKept.constructorAllocation, fun ho _ _ => (Bool.false_ne_true ho).elim,
    CellsKept.usizeSet, CellsKept.scalarSet⟩

/-- **Every closed call of a program without object stores keeps the cells**: under primitives
whose transitions keep the cells, at every external call relation `prim` whose calls keep them,
when `layoutCheckedLets c l types` accepts every body of `decls` and no body has an object store
(`osetsChecked` at the condition false):
`closedCall_keeps` at `CellsKept` (`CellsKept.stepsRel`). Such calls are calls of `R` as in
`CasesFit.ofDeeps` (with `closedCall_keepsLocals`). For every program. -/
theorem closedCall_cellsKept {primitives : Primitives} {decls : List (Decl .impure)}
    {c : FVarId → List (Alt .impure) → Bool} {l : LetDecl .impure → Bool}
    {types : List (FVarId × Name)} {prim : Source.CallRel (ghostRC (model primitives))}
    (hprims : primitives.KeepsCells)
    (hcall : ∀ f vs (s s' : Runtime.State) v, prim f vs s s' v → CellsKept s s')
    (hbodies : ∀ d ∈ decls, ∀ body, d.value = .code body →
      layoutCheckedLets c l types body = true ∧ osetsChecked (fun _ _ _ => false) body = true)
    {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value}
    (h : Source.closedCall (rt := ghostRC (model primitives)) decls prim
      Source.Model.enter Source.Model.leave function values state state' value) :
    CellsKept state state' :=
  closedCall_keeps CellsKept.stepsRel hprims hcall hbodies h

/-- `TagsKnown types known state`: every variable `x` with a known tag `(x, tag) ∈ known` and a
type in `types` holds in `state` a value whose case tag, where it has one, is `tag`. -/
def TagsKnown (types : List (FVarId × Name)) (known : List (FVarId × Nat))
    (state : Runtime.State) : Prop :=
  ∀ x tag typeName value tag', (x, tag) ∈ known → (x, typeName) ∈ types →
    state.read x = some value → value.caseTag? state = some tag' → tag' = tag

/-- No known tag: `TagsKnown` at the empty list holds in every state. -/
theorem TagsKnown.nil (types : List (FVarId × Name)) (state : Runtime.State) :
    TagsKnown types [] state :=
  fun _ _ _ _ _ hfact => nomatch hfact

/-- **The tag of a `cases` is known in its alternative**: where the scrutinee `discr` reads a
value of case tag `tag`, `TagsKnown` holds at the fact `(discr, tag)` added to `known`. For every
state. -/
theorem TagsKnown.cons {types : List (FVarId × Name)} {known : List (FVarId × Nat)}
    {state : Runtime.State} {discr : FVarId} {value : Runtime.Value} {tag : Nat}
    (hread : state.read discr = some value) (htag : value.caseTag? state = some tag)
    (h : TagsKnown types known state) : TagsKnown types ((discr, tag) :: known) state := by
  intro x t typeName value' tag' hfact hmem hread' htag'
  rcases List.mem_cons.mp hfact with heq | hfact
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [hread, Option.some.injEq] at hread'
    subst hread'
    rw [htag, Option.some.injEq] at htag'
    exact htag'.symm
  · exact h x t typeName value' tag' hfact hmem hread' htag'

/-- **A step that keeps the layouts keeps `TagsKnown`** from a state of `LayoutsHold` where it
keeps the values of the variables with a type and a known tag: the value of such a variable is
below the old next address (`LayoutAt`), so its case tag is that of the old state
(`LayoutsKept.caseTag`). For every step and every state. -/
theorem TagsKnown.kept {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    {known : List (FVarId × Nat)} {state state' : Runtime.State}
    (hkept : LayoutsKept state state')
    (hreads : ∀ x tag typeName, (x, tag) ∈ known → (x, typeName) ∈ types →
      state'.read x = state.read x)
    (hl : LayoutsHold layouts types state) (h : TagsKnown types known state) :
    TagsKnown types known state' :=
  fun x tag typeName value tag' hfact hmem hread htag =>
    have hread := (hreads x tag typeName hfact hmem).symm.trans hread
    h x tag typeName value tag' hfact hmem hread
      (LayoutsKept.caseTag hkept (hl x typeName value hmem hread).1 htag)

/-- **The write of a variable without a type or without a known tag keeps `TagsKnown`** after a
step that keeps the layouts and the values of the variables, from a state of `LayoutsHold`
(`TagsKnown.kept`): the write changes no variable with a type and a known tag. For every step and
every state. -/
theorem TagsKnown.write {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    {known : List (FVarId × Nat)} {state state' : Runtime.State} {x : FVarId}
    {value : Runtime.Value} (hkept : LayoutsKept state state')
    (hreads : ∀ y, state'.read y = state.read y)
    (hx : (untyped types x || known.all fun fact => fact.1.name != x.name) = true)
    (hl : LayoutsHold layouts types state) (h : TagsKnown types known state) :
    TagsKnown types known (state'.write x value) :=
  TagsKnown.kept (hkept.trans (LayoutsKept.ofHeap rfl (Nat.le_refl _)))
    (fun y _ _ hfact hmem => (State.read_write_of_name_ne _ _ _ _ fun hname => by
      rcases (Bool.or_eq_true _ _).mp hx with hx | hx
      · have hy := List.all_eq_true.mp hx _ hmem
        simp [hname] at hy
      · have hy := List.all_eq_true.mp hx _ hfact
        simp [hname] at hy).trans (hreads y)) hl h

/-- An entry of `entries` with the name of `x` that passes `p` is an entry `(x, a)` that passes
`p`: a variable is its name. -/
theorem mem_of_any_name {α : Type} {entries : List (FVarId × α)} {x : FVarId}
    {p : FVarId × α → Bool}
    (h : entries.any (fun entry => entry.1.name == x.name && p entry) = true) :
    ∃ a, (x, a) ∈ entries ∧ p (x, a) = true := by
  obtain ⟨⟨y, a⟩, hmem, hentry⟩ := List.any_eq_true.mp h
  obtain ⟨hname, hp⟩ := Bool.and_eq_true_iff.mp hentry
  obtain rfl : y = x := by
    cases y
    cases x
    cases beq_iff_eq.mp hname
    rfl
  exact ⟨a, hmem, hp⟩

/-- `projectionKnown fields types known d`: `d` is an object projection `oproj index base` of a
variable `base` with a type `baseType` in `types` and a known tag `tag` in `known` at which the
field type `fields baseType tag index` is every type in `types` of a variable with the name of the
variable of `d`. -/
def projectionKnown (fields : Name → Nat → Nat → Option Name) (types : List (FVarId × Name))
    (known : List (FVarId × Nat)) (d : LetDecl .impure) : Bool :=
  match d.value with
  | .oproj index base _ => types.any fun entry => entry.1.name == base.name &&
      known.any fun fact => fact.1.name == base.name && types.all fun entry' =>
        entry'.1.name != d.fvarId.name || fields entry.2 fact.2 index == some entry'.2
  | _ => false

/-- **The write of an object projection at a known tag keeps `DeepsHold`**: in a state of
`TagsKnown` at `known`, the write of a `let` that `projectionKnown` accepts keeps `DeepsHold`
(`DeepsHold.writeProjection`: the case tag of the base is its known tag). For every `let` and
every state. -/
theorem DeepsHold.writeProjectionKnown {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {known : List (FVarId × Nat)} {d : LetDecl .impure} {s s' : Runtime.State}
    {v : Runtime.Value} (hd : projectionKnown fields types known d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (hknown : TagsKnown types known s) (h : DeepsHold layouts fields types s) :
    DeepsHold layouts fields types (s'.write d.fvarId v) := by
  unfold projectionKnown at hd
  generalize hval : d.value = val at hd
  cases val
  case oproj index base _ =>
    obtain ⟨baseType, hmem, hentry⟩ := mem_of_any_name hd
    obtain ⟨tag, hfact, hall⟩ := mem_of_any_name hentry
    refine DeepsHold.writeProjection hval hmem
      (fun value tag' hread htag y typeName hy hname => ?_) hv h
    obtain rfl := hknown base tag baseType value tag' hfact hmem hread htag
    have hy' := List.all_eq_true.mp hall _ hy
    simp only [hname, bne_self_eq_false, Bool.false_or] at hy'
    exact beq_iff_eq.mp hy'
  all_goals simp at hd

/-- `letKnown ctors layouts fields types known d`: the decidable check of the write of a `let` in a
run at `DeepsHold` and `TagsKnown` at the known tags `known`: `d` passes `letDeeps` or
`projectionKnown`, and its variable has no type in `types` or no known tag in `known`. -/
def letKnown (ctors : Name → Nat) (layouts : Name → Nat → Option CtorInfo)
    (fields : Name → Nat → Nat → Option Name) (types : List (FVarId × Name))
    (known : List (FVarId × Nat)) (d : LetDecl .impure) : Bool :=
  (letDeeps ctors layouts fields types d || projectionKnown fields types known d) &&
    (untyped types d.fvarId || known.all fun fact => fact.1.name != d.fvarId.name)

/-- **The steps other than a `let`, a `cases` and a `setTag` keep `DeepsHold` and `TagsKnown`**
at the object stores that `objectSetTyped` accepts, where every tag of `layouts` is below `ctors`:
`DeepsHold.steps`, and `TagsKnown.write` and `TagsKnown.kept` (the stores keep the layouts and the
locals). For every program, every calls and every known tags. -/
theorem DeepsHold.stepsKnown {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {ctors : Name → Nat} (known : List (FVarId × Nat))
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName) :
    StepsKeep primitives R types (Invariant.objectSetTyped ctors layouts fields types)
      (fun state => DeepsHold layouts fields types state ∧ TagsKnown types known state) :=
  have hsteps := DeepsHold.steps (primitives := primitives) (R := R) (fields := fields) hctors
  ⟨fun hx h => ⟨hsteps.write hx h.1, TagsKnown.write (LayoutsKept.refl _) (fun _ => rfl)
      ((Bool.or_eq_true _ _).mpr (.inl hx)) h.1.layoutsHold h.2⟩,
    fun ho htarget harg hset h => ⟨hsteps.objectSet ho htarget harg hset h.1,
      TagsKnown.kept (LayoutsKept.objectSet hset)
        (fun x _ _ _ _ => congrFun (ObjectSet.locals hset) x) h.1.layoutsHold h.2⟩,
    fun hset h => ⟨hsteps.usizeSet hset h.1, TagsKnown.kept (LayoutsKept.usizeSet hset)
      (fun x _ _ _ _ => congrFun (USizeSet.locals hset) x) h.1.layoutsHold h.2⟩,
    fun hset h => ⟨hsteps.scalarSet hset h.1, TagsKnown.kept (LayoutsKept.scalarSet hset)
      (fun x _ _ _ _ => congrFun (ScalarSet.locals hset) x) h.1.layoutsHold h.2⟩⟩

/-- `callSigned signature d`: `d` is a full application of a function with a signature. -/
def callSigned (signature : Name → Option ((Nat → Option Name) × Name)) (d : LetDecl .impure) :
    Bool :=
  match d.value with
  | .fap function _ => (signature function).isSome
  | _ => false

/-- `letDeepsCall ctors layouts fields types signature d`: the decidable check of the write of a
`let` in a run at `DeepsAbove` under calls of typed results: `d` passes `callTyped` at
`signature`, or `letDeepsTyped`, or its variable has no type in `types` (`untyped`) and it is not
a call of a function with a signature (`callSigned`). -/
def letDeepsCall (ctors : Name → Nat) (layouts : Name → Nat → Option CtorInfo)
    (fields : Name → Nat → Nat → Option Name) (types : List (FVarId × Name))
    (signature : Name → Option ((Nat → Option Name) × Name)) (d : LetDecl .impure) : Bool :=
  callTyped layouts types signature d || (letDeepsTyped ctors layouts fields types d ||
    untyped types d.fvarId && !callSigned signature d)

/-- `letDeeps` at no signature is `letDeepsCall`. -/
theorem letDeeps_call {ctors : Name → Nat} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {d : LetDecl .impure} (hd : letDeeps ctors layouts fields types d = true) :
    letDeepsCall ctors layouts fields types (fun _ => none) d = true := by
  have hsigned : callSigned (fun _ => none) d = false := by
    unfold callSigned
    split <;> rfl
  unfold letDeepsCall
  rcases (Bool.or_eq_true _ _).mp hd with hd | hd <;> simp [hd, hsigned]

/-- **The write of a `let` under calls of typed results keeps `DeepsAbove`**: where every tag of
`layouts` is below `ctors`, under primitives that keep the cells and the locals, calls of `R` that
keep the locals, the contract `CallTyped` at every function with a signature and calls of the
other functions that keep the cells, the write of a `let` that `letDeepsCall` accepts keeps
`DeepsAbove` (`DeepsAbove.writeCallTyped`, `DeepsAbove.writeLet`, `DeepsAbove.writeUntyped`). For
every `let`, every base typing and every state. -/
theorem DeepsAbove.writeDeepsCall {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {ctors : Name → Nat} {above : Address → Option Name}
    {signature : Name → Option ((Nat → Option Name) × Name)}
    (hprims : primitives.KeepsCells) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcalls : ∀ function argType resultType, signature function = some (argType, resultType) →
      CallTyped layouts fields R function argType resultType)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → signature f = none →
      CellsKept s s')
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
    {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hd : letDeepsCall ctors layouts fields types signature d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsAbove layouts fields types above s) :
    DeepsAbove layouts fields types above (s'.write d.fvarId v) := by
  unfold letDeepsCall at hd
  rcases (Bool.or_eq_true _ _).mp hd with hd | hd
  · exact DeepsAbove.writeCallTyped hd hcalls hv h
  rcases (Bool.or_eq_true _ _).mp hd with hd | hd
  · exact DeepsAbove.writeLet hctors hd hv h
  obtain ⟨hnone, hsigned⟩ := Bool.and_eq_true_iff.mp hd
  refine DeepsAbove.writeUntyped hnone (evalLet_cellsKept hprims
    (fun f args hf _ _ _ _ hc => hcall _ _ _ _ _ hc ?_) hv)
    (fun y => congrFun (evalLet_locals hkeeps hlocals hv) y) h
  unfold callSigned at hsigned
  rw [hf] at hsigned
  simpa using hsigned

/-- **A run under calls of typed results keeps `DeepsAbove`**: under primitives and calls as in
`DeepsAbove.writeDeepsCall`, a run of a code that `layoutCheckedLets c l types` and
`osetsChecked (objectSetTyped ctors layouts fields types)` accept (also at the code of every join
point of `joins`), where every `let` that `l` accepts passes `letDeepsCall`, from a state of
`DeepsAbove`, returns in a state of `DeepsAbove` at the same base typing: `exec_stepsKeep` at
`DeepsAbove.steps` and `DeepsAbove.writeDeepsCall`. For every program and every such code. -/
theorem exec_deepsCall {primitives : Primitives} {R : Source.CallRel (ghostRC (model primitives))}
    {layouts : Name → Nat → Option CtorInfo} {fields : Name → Nat → Nat → Option Name}
    {types : List (FVarId × Name)} {ctors : Name → Nat} {above : Address → Option Name}
    {signature : Name → Option ((Nat → Option Name) × Name)}
    (hprims : primitives.KeepsCells) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcalls : ∀ function argType resultType, signature function = some (argType, resultType) →
      CallTyped layouts fields R function argType resultType)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → signature f = none →
      CellsKept s s')
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
    {c : FVarId → List (Alt .impure) → Bool} {l : LetDecl .impure → Bool}
    (hl : ∀ d, l d = true → letDeepsCall ctors layouts fields types signature d = true)
    {joins : JoinEnv} {code : Code .impure}
    {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl → funLayoutCheckedLets c l types decl = true ∧
      osetsChecked (objectSetTyped ctors layouts fields types) decl.value = true)
    (hcode : layoutCheckedLets c l types code = true)
    (hosets : osetsChecked (objectSetTyped ctors layouts fields types) code = true)
    (h : DeepsAbove layouts fields types above state) :
    DeepsAbove layouts fields types above final :=
  exec_stepsKeep (P := fun _ => True) (DeepsAbove.steps hctors)
    (fun d _ _ _ hd _ hev h =>
      DeepsAbove.writeDeepsCall hprims hkeeps hlocals hcalls hcall hctors (hl d hd) hev h)
    hexec (fun j decl hj => ⟨(hjoins j decl hj).1, LetsHold.of_forall (fun _ => trivial) _,
      (hjoins j decl hj).2⟩) hcode (LetsHold.of_forall (fun _ => trivial) code) hosets h

section Run
variable {primitives : Primitives} {R : Source.CallRel (ghostRC (model primitives))}
  {layouts : Name → Nat → Option CtorInfo} {fields : Name → Nat → Nat → Option Name}
  {types : List (FVarId × Name)} {ctors : Name → Nat}
  (hprims : primitives.KeepsCells) (hkeeps : primitives.KeepsLocals)
  (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
  (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → CellsKept s s')
  (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
include hprims hkeeps hlocals hcall hctors

/-- **`CasesFit` at `DeepsHold`**: under primitives that keep the cells and the locals and calls
of `R` that keep both, where every tag of `layouts` is below `ctors`, every code that
`layoutCheckedLets c (letDeeps ctors layouts fields types) types` and
`osetsChecked (objectSetTyped ctors layouts fields types)` accept fits a condition `fit` at its
`cases` from a state of `DeepsHold`, at jump facts that hold where `DeepsHold` holds, when `fit`
holds at every alternative of a `cases` that `c` accepts in a state of `DeepsHold` (`hc`):
`CasesFit.ofSteps` at `DeepsHold.steps` and `DeepsHold.writeDeeps`. For every program and every
such code. -/
theorem CasesFit.ofDeeps {fit : Runtime.State → Alt .impure → Runtime.Value → Prop}
    {c : FVarId → List (Alt .impure) → Bool}
    (hc : ∀ state discr alts, DeepsHold layouts fields types state → c discr alts = true →
      ∀ alt ∈ alts, ∀ value tag, state.read discr = some value → value.caseTag? state = some tag →
        selectAlt? tag alts = some alt.getCode →
          (∀ info code, alt = .ctorAlt info code → info.cidx = tag) → fit state alt value)
    (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hj : ∀ j args state, DeepsHold layouts fields types state → jumps j args state)
    (hcheck : layoutCheckedLets c (letDeeps ctors layouts fields types) types code = true)
    (hosets : osetsChecked (objectSetTyped ctors layouts fields types) code = true)
    (state : Runtime.State) (h : DeepsHold layouts fields types state) :
    CasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state code :=
  CasesFit.ofSteps (DeepsHold.steps hctors) hc
    (fun _ _ _ _ hl _ hev h => DeepsHold.writeDeeps hprims hkeeps hlocals hcall hctors hl hev h)
    code hj hcheck (LetsHold.of_forall (fun _ => trivial) code) hosets state h

/-- **A run at `DeepsHold` is a run under calls at arguments with their layouts**: under
primitives and calls as in `CasesFit.ofDeeps`, a run of a code that
`layoutCheckedLets c (letDeeps ctors layouts fields types) types` and
`osetsChecked (objectSetTyped ctors layouts fields types)` accept and whose calls pass
`CallsLayoutTyped` (also at the code of every join point of `joins`), from a state of
`DeepsHold`, is a run under the calls of `R` at values with `CallLayouts` in the caller state:
`exec_stepsRestrict` at `DeepsHold.steps` and `DeepsHold.writeDeeps`, the arguments by
`DeepsHold.layoutsHold` and `ArgsLayouts.ofEvalArgs`. For every program and every such code. -/
theorem exec_deepsRestrict {c : FVarId → List (Alt .impure) → Bool}
    {decls : List (Decl .impure)} {joins : JoinEnv} {code : Code .impure}
    {state : (Source.withCall (ghostRC (model primitives)) R).State}
    {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code res)
    (hjoins : ∀ j decl, joins j = some decl →
      funLayoutCheckedLets c (letDeeps ctors layouts fields types) types decl = true ∧
        LetsHold (CallsLayoutTyped types decls) decl.value ∧
          osetsChecked (objectSetTyped ctors layouts fields types) decl.value = true)
    (hcode : layoutCheckedLets c (letDeeps ctors layouts fields types) types code = true)
    (hlets : LetsHold (CallsLayoutTyped types decls) code)
    (hosets : osetsChecked (objectSetTyped ctors layouts fields types) code = true)
    (h : DeepsHold layouts fields types state) :
    Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
        fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types decls f vs s) joins state
      code (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) :=
  exec_stepsRestrict (Q := CallLayouts layouts types decls) (DeepsHold.steps hctors)
    (fun _ _ _ _ hl _ hev h => DeepsHold.writeDeeps hprims hkeeps hlocals hcall hctors hl hev h)
    (fun _ f args _ _ hp hfap hev h decl hd hname => ArgsLayouts.ofEvalArgs h.layoutsHold
      (hp f args hfap decl hd hname) (EvalArgs.ofWithCall hev))
    hexec hjoins hcode hlets hosets h

/-- **A run at `DeepsHold` returns in a state of `DeepsHold`**: under primitives and calls as in
`CasesFit.ofDeeps`, a run of a code that
`layoutCheckedLets c (letDeeps ctors layouts fields types) types` and
`osetsChecked (objectSetTyped ctors layouts fields types)` accept (also at the code of every join
point of `joins`), from a state of `DeepsHold`, returns in a state of `DeepsHold`:
`exec_deepsCall` at no signature and no base typing (`letDeeps_call`). For every program and
every such code. -/
theorem exec_deepsHold {c : FVarId → List (Alt .impure) → Bool} {joins : JoinEnv}
    {code : Code .impure} {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl →
      funLayoutCheckedLets c (letDeeps ctors layouts fields types) types decl = true ∧
        osetsChecked (objectSetTyped ctors layouts fields types) decl.value = true)
    (hcode : layoutCheckedLets c (letDeeps ctors layouts fields types) types code = true)
    (hosets : osetsChecked (objectSetTyped ctors layouts fields types) code = true)
    (h : DeepsHold layouts fields types state) : DeepsHold layouts fields types final :=
  (exec_deepsCall (signature := fun _ => none) (above := fun _ => none) hprims hkeeps hlocals
    (fun _ _ _ h => by cases h) (fun f vs s s' v hc _ => hcall f vs s s' v hc) hctors
    (fun _ hd => letDeeps_call hd) hexec hjoins hcode hosets h.above).deepsHold

/-- **The write of a `let` at known tags keeps `DeepsHold` and `TagsKnown`**: under primitives
and calls as in `CasesFit.ofDeeps`, the write of a `let` that `letKnown` accepts at `known` keeps
`DeepsHold` (`DeepsHold.writeDeeps`, `DeepsHold.writeProjectionKnown`) and `TagsKnown` at
`known` (`TagsKnown.write`: the `let` keeps the cells and the locals). For every `let` and every
state. -/
theorem DeepsHold.writeKnown {known : List (FVarId × Nat)} {d : LetDecl .impure}
    {s s' : Runtime.State} {v : Runtime.Value}
    (hd : letKnown ctors layouts fields types known d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsHold layouts fields types s ∧ TagsKnown types known s) :
    DeepsHold layouts fields types (s'.write d.fvarId v) ∧
      TagsKnown types known (s'.write d.fvarId v) := by
  unfold letKnown at hd
  obtain ⟨hd, hfresh⟩ := Bool.and_eq_true_iff.mp hd
  exact ⟨((Bool.or_eq_true _ _).mp hd).elim
      (fun hd => DeepsHold.writeDeeps hprims hkeeps hlocals hcall hctors hd hv h.1)
      fun hd => DeepsHold.writeProjectionKnown hd hv h.2 h.1,
    TagsKnown.write (evalLet_cellsKept hprims (fun _ _ _ _ _ _ _ hc => hcall _ _ _ _ _ hc) hv).1
      (fun y => congrFun (evalLet_locals hkeeps hlocals hv) y) hfresh h.1.layoutsHold h.2⟩

/-- **A run at known tags returns in a state of `DeepsHold`**: under primitives and calls as in
`CasesFit.ofDeeps`, a run of a code that `knownCheckedLets c (letKnown ctors layouts fields types)
types []` and `osetsChecked (objectSetTyped ctors layouts fields types)` accept (the code of every
join point of `joins` by `funKnownCheckedLets`), from a state of `DeepsHold`, returns in a state of
`DeepsHold`: `exec_stepsKnown` at `DeepsHold` and `TagsKnown` (`DeepsHold.stepsKnown`,
`DeepsHold.writeKnown`, `TagsKnown.cons` at each `cases`). An object projection in the
alternative of a `cases` reads the field type of the constructor of that alternative. For every
program and every such code. -/
theorem exec_deepsKnown {c : FVarId → List (Alt .impure) → Bool} {joins : JoinEnv}
    {code : Code .impure} {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl →
      funKnownCheckedLets c (letKnown ctors layouts fields types) types decl = true ∧
        osetsChecked (objectSetTyped ctors layouts fields types) decl.value = true)
    (hcode : knownCheckedLets c (letKnown ctors layouts fields types) types [] code = true)
    (hosets : osetsChecked (objectSetTyped ctors layouts fields types) code = true)
    (h : DeepsHold layouts fields types state) : DeepsHold layouts fields types final :=
  ((exec_stepsKnown (P := fun _ => True) (Q := fun _ _ _ => True)
    (Inv := fun known state => DeepsHold layouts fields types state ∧ TagsKnown types known state)
    (fun known => DeepsHold.stepsKnown known hctors)
    (fun _ _ _ _ _ hl _ hev h => DeepsHold.writeKnown hprims hkeeps hlocals hcall hctors hl hev h)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hread htag h => ⟨h.1, h.2.cons hread htag⟩)
    (fun _ _ h => ⟨h.1, TagsKnown.nil _ _⟩) hexec
    (fun j decl hj => ⟨(hjoins j decl hj).1, LetsHold.of_forall (fun _ => trivial) _,
      (hjoins j decl hj).2⟩)
    [] hcode (LetsHold.of_forall (fun _ => trivial) code) hosets ⟨h, TagsKnown.nil _ _⟩).2
    value final rfl).1

end Run

end CertiLean.Source.Ownership.Invariant
