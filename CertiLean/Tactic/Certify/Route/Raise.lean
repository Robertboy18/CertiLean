/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Route.All
import CertiLean.Tactic.Certify.Route.Externs

/-!
# The checks of a module serve every larger tie

Functions that call each other through closures keep one tie, with the switches that any of them
needs. A module is checked at its own switches `need`. This module gives its facts at every
`more` that has all of them (`RouteConfig.Extends`):

* `TablesDefined.raise`: the conditions on the C functions of the tables of standard externs. More
  switches allow more operations. The exception is `lean_task_pure`, which has a refinement only
  without releases (`RouteConfig.dropless`). A file that is checked without releases may not declare it.
* `RouteWitness.wideCheck`: each constructor with a full word of scalar data is followed by the
  setters of all these words. `WideCovered.of_wideCheck`: with this check a body that reads no scalar
  field passes at a tie that relates the scalar fields of the heap, so `RouteBodyReady.mono` applies.

The results hold for every program and module.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Model (ArrayOp CallFamily)
open CertiLean.Tactic.Certify

/-- `more` has every switch of `need`. -/
structure RouteConfig.Extends (more need : RouteConfig) : Prop
    extends RouteNeeds.Extends more.toRouteNeeds need.toRouteNeeds where
  byteWrites : need.byteWrites = true → more.byteWrites = true

/-- Switches extend themselves. -/
theorem RouteConfig.Extends.refl (need : RouteConfig) : need.Extends need :=
  ⟨⟨id, id, id, id, id, id, id, id, id, id, id⟩, id⟩

/-- Extending switches is transitive. -/
theorem RouteConfig.Extends.trans {most more need : RouteConfig} (outer : most.Extends more)
    (inner : more.Extends need) : most.Extends need :=
  ⟨⟨outer.drops ∘ inner.drops, outer.closures ∘ inner.closures, outer.tags ∘ inner.tags,
    outer.scalars ∘ inner.scalars, outer.arrays ∘ inner.arrays, outer.bytes ∘ inner.bytes,
    outer.writes ∘ inner.writes, outer.stringWrites ∘ inner.stringWrites,
    outer.floats ∘ inner.floats, outer.handles ∘ inner.handles, outer.cells ∘ inner.cells⟩,
    outer.byteWrites ∘ inner.byteWrites⟩

/-! ## The tables of standard externs -/

/-- An operation of the `Array` table that has its switches in `need` has them in `more`. -/
theorem RouteConfig.Extends.hasArrayCall {more need : RouteConfig} (le : more.Extends need)
    {op : ArrayOp} (has : need.hasArrayCall op = true) : more.hasArrayCall op = true := by
  simp only [RouteNeeds.hasArrayCall, Bool.and_eq_true, Bool.or_eq_true] at has ⊢
  exact ⟨le.arrays has.1, has.2.imp id fun on => ⟨le.drops on.1, le.writes on.2⟩⟩

/-- The C names of the operations that have a refinement only without releases: `lean_task_pure`, for a tie
with releases has no rule that frees a task. -/
def RouteConfig.dropless : List String := ["lean_task_pure"]

/-- An operation of a runtime table that has its switches in `need` has them in `more`, except those
of `RouteConfig.dropless` when only `more` has releases. -/
theorem RouteConfig.Extends.hasCall {more need : RouteConfig} (le : more.Extends need)
    {kind : CallFamily} {op : kind.Op}
    (other : kind.symbol op ∉ RouteConfig.dropless ∨ need.drops = true)
    (has : (routeTable kind).has need op = true) : (routeTable kind).has more op = true := by
  have drops := le.drops
  have arrays := le.arrays
  have scalars := le.scalars
  have bytes := le.bytes
  have writes := le.stringWrites
  have floats := le.floats
  have byteWrites := le.byteWrites
  rcases kind with kind | row
  · cases kind
    case refs =>
      change RefCall.has need op = true at has
      change RefCall.has more op = true
      rcases op with kind | _ | _ | _ | _
      · cases kind
        case finished =>
          rcases other with other | on
          · exact (other List.mem_cons_self).elim
          · simp [RefCall.has, on] at has
        all_goals rfl
      · exact drops has
      all_goals
        simp only [RefCall.has, Bool.and_eq_true] at has ⊢
        exact ⟨drops has.1, le.cells has.2⟩
    case bytes => exact bytes has
    case floats => exact floats has
    case numbers => rfl
    case scalars => rfl
    case ip => exact arrays has
    case stringTests => exact arrays has
    case arrayMarks => exact arrays has
    case writes =>
      change RouteTable.writes.has need op = true at has
      change RouteTable.writes.has more op = true
      cases op <;> simp_all [RouteTable.writes]
    case names =>
      change RouteTable.names.has need op = true at has
      change RouteTable.names.has more op = true
      cases op <;> simp_all [RouteTable.names]
    case panics =>
      change (need.drops && need.arrays) = true at has
      change (more.drops && more.arrays) = true
      simp_all
    case stringWrites =>
      change (need.drops && need.arrays && need.stringWrites) = true at has
      change (more.drops && more.arrays && more.stringWrites) = true
      simp_all
    case freshBytes =>
      change RouteTie.hasFreshBytes need op = true at has
      change RouteTie.hasFreshBytes more op = true
      cases op <;> simp_all [RouteTie.hasFreshBytes]
  · change ForeignCalls.supports need row.1 = true at has
    change ForeignCalls.supports more row.1 = true
    simp only [ForeignCalls.supports, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      at has ⊢
    obtain ⟨⟨⟨⟨releases, handles⟩, area⟩, objects⟩, data⟩ := has
    exact ⟨⟨⟨⟨releases.imp_right drops,
      handles.imp_right fun on => ⟨le.tags on.1, le.handles on.2⟩⟩, area.imp_right scalars⟩,
      objects.imp_right arrays⟩, data.imp_right bytes⟩

/-- An operation without a refinement at `more` has none at `need`, or it is one of
`RouteConfig.dropless`. -/
theorem RouteConfig.Extends.missing {more need : RouteConfig} (le : more.Extends need)
    {excluded : List Name} {symbol : String} (absent : symbol ∈ more.missing excluded) :
    symbol ∈ need.missing excluded ∨ symbol ∈ RouteConfig.dropless ∧ need.drops = false := by
  rcases List.mem_append.mp absent with array | runtime
  · obtain ⟨op, listed, rfl⟩ := List.mem_map.mp array
    refine .inl (RouteNeeds.mem_missing_array (Bool.eq_false_iff.mpr fun has => ?_))
    have off := (List.mem_filter.mp listed).2
    rw [le.hasArrayCall has] at off
    exact Bool.false_ne_true off
  · obtain ⟨kind, -, found⟩ := List.mem_flatMap.mp runtime
    cases active : excludedFamily excluded kind with
    | true => rw [active] at found; cases found
    | false =>
      rw [active] at found
      obtain ⟨op, listed, rfl⟩ := List.mem_map.mp found
      have off := (List.mem_filter.mp listed).2
      by_cases held : kind.symbol op ∈ RouteConfig.dropless ∧ need.drops = false
      · exact .inr held
      · refine .inl (RouteNeeds.mem_missing active (Bool.eq_false_iff.mpr fun has => ?_))
        rw [le.hasCall (by
          by_cases listed : kind.symbol op ∈ RouteConfig.dropless
          · exact .inr (Bool.not_eq_false _ ▸ fun on => held ⟨listed, on⟩)
          · exact .inl listed) has] at off
        exact Bool.false_ne_true off

/-- **A program that meets the conditions of the tables at the switches `need` meets them at all
larger switches**, when it declares no operation of `RouteConfig.dropless` or `need` has releases. -/
theorem TablesDefined.raise {more need : RouteConfig} {program : CheckedProgram}
    {excluded : List Name} (defined : TablesDefined need program excluded) (le : more.Extends need)
    (dropless : need.drops = false → definesAny RouteConfig.dropless program = false) :
    TablesDefined more program excluded :=
  { defined with
    missing := by
      refine Bool.eq_false_iff.mpr fun hit => ?_
      obtain ⟨entry, member, matched⟩ := List.any_eq_true.mp hit
      obtain ⟨kind, found⟩ := Bool.and_eq_true_iff.mp matched
      obtain ⟨symbol, listed, same⟩ := List.any_eq_true.mp found
      rcases le.missing listed with old | ⟨held, off⟩
      · exact Bool.false_ne_true (defined.missing.symm.trans (List.any_eq_true.mpr
          ⟨entry, member, Bool.and_eq_true_iff.mpr
            ⟨kind, List.any_eq_true.mpr ⟨symbol, old, same⟩⟩⟩))
      · exact Bool.false_ne_true ((dropless off).symm.trans (List.any_eq_true.mpr
          ⟨entry, member, Bool.and_eq_true_iff.mpr
            ⟨kind, List.any_eq_true.mpr ⟨_, held, same⟩⟩⟩)) }

/-! ## Constructors with full words of scalar data -/

namespace RouteWitness

mutual

/-- Whether each constructor of a body with a full word of scalar data is followed by the setters of
all these words (`filled?`). -/
def wideCheck : Code .impure → Bool
  | .let declaration rest =>
      (smallCheck declaration.value || (filled? declaration rest).isSome) && wideCheck rest
  | .jp declaration rest => wideCheckFunDecl declaration && wideCheck rest
  | .cases switch => wideCheckCases switch
  | .oset _ _ _ rest _ | .uset _ _ _ rest _ | .sset _ _ _ _ _ rest _ | .setTag _ _ rest _
  | .inc _ _ _ _ rest _ | .dec _ _ _ _ _ rest _ | .del _ rest _ => wideCheck rest
  | .fun .. | .jmp .. | .return _ | .unreach _ => true
  termination_by structural code => code

/-- `wideCheck` of the body of a join point. -/
def wideCheckFunDecl : FunDecl .impure → Bool
  | .mk _ _ _ _ body => wideCheck body
  termination_by structural declaration => declaration

/-- `wideCheck` of the arms of a `cases`. -/
def wideCheckCases : Cases .impure → Bool
  | .mk _ _ _ alternatives => wideCheckAlts alternatives
  termination_by structural switch => switch

/-- `wideCheck` of an array of arms. -/
def wideCheckAlts : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => wideCheckList alternatives
  termination_by structural alternatives => alternatives

/-- `wideCheck` of a list of arms. -/
def wideCheckList : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives => wideCheckAlt alternative && wideCheckList alternatives
  termination_by structural alternatives => alternatives

/-- `wideCheck` of an arm. -/
def wideCheckAlt : Alt .impure → Bool
  | .alt _ _ body _ | .ctorAlt _ body _ | .default body => wideCheck body
  termination_by structural alternative => alternative

end

/-- The check of an arm is that of its body. -/
theorem wideCheckAlt_eq (alternative : Alt .impure) :
    wideCheckAlt alternative = wideCheck alternative.getCode := by
  cases alternative <;> simp only [wideCheckAlt, Alt.getCode]

/-- Every arm of a list that passes passes. -/
theorem wideCheck_of_mem {alternatives : List (Alt .impure)}
    (checked : wideCheckList alternatives = true) {alternative : Alt .impure}
    (member : alternative ∈ alternatives) : wideCheck alternative.getCode = true := by
  induction alternatives with
  | nil => cases member
  | cons head rest inductionHypothesis =>
    rw [wideCheckList, Bool.and_eq_true] at checked
    rcases List.mem_cons.mp member with rfl | inside
    · exact wideCheckAlt_eq _ ▸ checked.1
    · exact inductionHypothesis checked.2 inside

/-- Every `let` of a body that passes has a small value or the setters of its full words. -/
theorem of_wideCheck {declaration : LetDecl .impure} {rest code : Code .impure}
    (inside : LetIn declaration rest code) (checked : wideCheck code = true) :
    smallCheck declaration.value = true ∨ (filled? declaration rest).isSome = true := by
  induction inside with
  | here =>
    rw [wideCheck, Bool.and_eq_true, Bool.or_eq_true] at checked
    exact checked.1
  | @after code next eq _ inductionHypothesis =>
    apply inductionHypothesis
    cases code <;> simp only [rest?, reduceCtorEq, Option.some.injEq] at eq <;> subst eq <;>
      simp only [wideCheck, Bool.and_eq_true] at checked <;>
        first | exact checked | exact checked.2
  | @body join next _ inductionHypothesis =>
    apply inductionHypothesis
    cases join
    simp only [wideCheck, wideCheckFunDecl, Bool.and_eq_true] at checked
    exact checked.1
  | join _ inductionHypothesis =>
    simp only [wideCheck, Bool.and_eq_true] at checked
    exact inductionHypothesis checked.2
  | arm member _ inductionHypothesis =>
    simp only [wideCheck, wideCheckCases, wideCheckAlts] at checked
    exact inductionHypothesis (wideCheck_of_mem checked member)

/-- Whether the bodies of a list of declarations pass `wideCheck`. -/
def wideChecks (declarations : List (Decl .impure)) : Bool :=
  declarations.all fun declaration =>
    match declaration.value with
    | .code code => wideCheck code
    | .extern _ => true

end RouteWitness

/-- **A body that passes `wideCheck` may be put at a tie with the scalar fields of the heap**, where
the profile has the layers and the headers of the constructors and of the setters. -/
theorem WideCovered.of_wideCheck {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (constructors : profile.constructorLayer.isSome = true)
    (header : profile.setterHeader.isSome = true) (layer : profile.setterLayer.isSome = true)
    (setters : profile.setters.isSome = true) (little : profile.littleEndian.isSome = true)
    {need more : RouteNeeds} {code : Code .impure} (checked : RouteWitness.wideCheck code = true) :
    WideCovered program runtime projectionIds runtimeHeader primitives need more code := by
  intro declaration rest inside _ _ wide
  obtain ⟨⟨constructors⟩, -⟩ := Option.isSome_iff_exists.mp constructors
  obtain ⟨⟨header⟩, -⟩ := Option.isSome_iff_exists.mp header
  obtain ⟨⟨layer⟩, -⟩ := Option.isSome_iff_exists.mp layer
  obtain ⟨setters, -⟩ := Option.isSome_iff_exists.mp setters
  obtain ⟨⟨little⟩, -⟩ := Option.isSome_iff_exists.mp little
  refine ⟨constructors, header, layer, ⟨setters⟩, little, ?_⟩
  exact (RouteWitness.of_wideCheck inside checked).resolve_left (by rw [wide]; exact Bool.false_ne_true)

end CertiLean.CompCert.V318.Concrete.Runtime
