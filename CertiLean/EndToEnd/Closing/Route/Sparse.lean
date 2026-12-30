/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Join.Line
public import CertiLean.Runtime.Ownership.SelectAlt

import all Lean.Compiler.LCNF.Basic

/-!
# Sparse switches after a previous match

A body can mention all the constructors of a type and then use a switch
without a default on just two of them. The counted simulation starts from
an actual source execution. In particular, at each such switch it has the
tag and the selected body. A missing alternative cannot supply this step.

The first check here is the ordinary check at the tags of the whole body.
For the second we give the line checker the tags listed by a switch without
a default. It must verify its usual tag conditions at that table, including
agreement on the constructor family within each switch. Different switches
on that family can use different subsets. We also check each explicit
constructor at the original table. `Selection.runs` records
the source branch and its tag at both tables, or the actual default chosen
after an unsuccessful constructor lookup.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Sparse

open Lean Lean.Compiler.LCNF

/-- An explicit alternative has its original constructor index in the
two tables. A default is permitted only if no explicit arm matched. -/
def Selected (whole active : GlobalInfo) (c : Cases .impure) (tag : Nat)
    (body : Code .impure) : Prop :=
  (∃ info, .ctorAlt info body ∈ c.alts.toList ∧ info.cidx = tag ∧
    tag ∈ whole.constructorTags info.name ∧
    tag ∈ caseTags whole c.alts ∧ tag ∈ caseTags active c.alts) ∨
  (findCtorBody? tag c.alts.toList = none ∧ .default body ∈ c.alts.toList)

/-- No premise on the incoming tag or on the state is added to the source execution. -/
structure Selection (whole active : GlobalInfo) (c : Cases .impure) : Prop where
  original : TagsLegal whole c.alts
  current : TagsLegal active c.alts
  runs : ∀ (rt : RuntimeModel) (joins : JoinEnv) (state : rt.State) (result : ExecResult rt),
    Exec rt joins state (.cases c) result →
      ∃ discr tag body, rt.read state c.discr = some discr ∧ rt.tag discr state = some tag ∧
        selectAlt? tag c.alts.toList = some body ∧ Selected whole active c tag body ∧
        Exec rt joins state body result

/-- Test the common tag list of the explicit constructors, independently
of the presence or absence of a default. -/
def legal (globals : GlobalInfo) (c : Cases .impure) : Bool :=
  (explicitConstructors c.alts).all fun info =>
    decide (globals.tagsAt c.alts info.name = caseTags globals c.alts) &&
      (caseTags globals c.alts).contains info.cidx

theorem tagsLegal_of_legal {globals : GlobalInfo} {c : Cases .impure}
    (checked : legal globals c = true) : TagsLegal globals c.alts := by
  unfold legal at checked
  unfold TagsLegal
  refine every_of_all ?_ checked
  intro info ok
  simp only [Bool.and_eq_true] at ok
  exact ⟨of_decide_eq_true ok.1, List.contains_iff_mem.mp ok.2⟩

/-- The very body selected in a run is an arm of this switch. In particular
a declaration of the same tag in a different switch does not suffice. -/
theorem selection_of_legal {whole active : GlobalInfo} {c : Cases .impure}
    (checked : (legal whole c && legal active c) = true) : Selection whole active c := by
  simp only [Bool.and_eq_true] at checked
  obtain ⟨left, right⟩ := checked
  have original := tagsLegal_of_legal left
  have current := tagsLegal_of_legal right
  refine ⟨original, current, ?_⟩
  intro rt joins state result run
  obtain ⟨discr, tag, body, read, tagged, selected, step⟩ :=
    (Exec.cases_iff rt joins state c result).mp run
  refine ⟨discr, tag, body, read, tagged, selected, ?_, step⟩
  unfold selectAlt? at selected
  split at selected
  · next found hit =>
    cases selected
    obtain ⟨info, mem, same⟩ := Source.Ownership.Invariant.findCtorBody?_cidx hit
    have named : info ∈ explicitConstructors c.alts :=
      List.mem_filterMap.mpr ⟨_, mem, rfl⟩
    subst tag
    obtain ⟨same, hit⟩ := Every.of_mem original named
    have tagInType : info.cidx ∈ whole.constructorTags info.name :=
      GlobalInfo.mem_of_mem_tagsAt (alts := c.alts) (same.symm ▸ hit)
    exact .inl ⟨info, mem, rfl, tagInType, hit, (Every.of_mem current named).2⟩
  · next miss =>
    exact .inr ⟨miss, findDefaultBody?_mem selected⟩

mutual

/-- The switches in a body, including join bodies and all alternatives. -/
def switches : Code .impure → List (Cases .impure)
  | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next
  | .uset _ _ _ next | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next =>
      switches next
  | .jp ⟨_, _, _, _, value⟩ next => switches value ++ switches next
  | .cases (.mk type result discr ⟨alts⟩) =>
      .mk type result discr ⟨alts⟩ :: armSwitches alts
  | _ => []

/-- The switches in a sequence of alternatives. -/
def armSwitches : List (Alt .impure) → List (Cases .impure)
  | [] => []
  | .ctorAlt _ body _ :: rest | .default body :: rest | .alt _ _ body _ :: rest =>
      switches body ++ armSwitches rest

end

/-- Keep every function arity and every constructor tag. At a switch
without a default, look up the tags in the scope of that switch.
This allows two switches with the same first constructor to differ. -/
def activeGlobals (whole : GlobalInfo) : GlobalInfo :=
  { whole with perSwitch := true }

variable (values : List FVarId → Expr → LetValue .impure → Bool)
    (whole : GlobalInfo) (params : List FVarId) (code : Code .impure)

/-- The ordinary check is the first choice, so successful complete
switches still use the whole-body table. -/
def check : Bool :=
  joinLineCheck values whole params params [] code ||
    ((switches code).all (fun c => legal whole c && legal (activeGlobals whole) c) &&
      joinLineCheck values (activeGlobals whole) params params [] code)

/-- The table used by the successful check. Only the scope of the tags can vary. -/
def globals : GlobalInfo where
  functionArity := whole.functionArity
  constructorTags := whole.constructorTags
  perSwitch :=
    if joinLineCheck values whole params params [] code then whole.perSwitch else true

/-- The complete line proof, with a source selection proof at each
switch when a different constructor table was needed. -/
structure Ready : Prop where
  line : JoinLineReady values (globals values whole params code) params params [] code
  selection : joinLineCheck values whole params params [] code = false →
    ∀ c ∈ switches code, Selection whole (globals values whole params code) c

/-- Both checks supply the original line invariant. -/
theorem of_check (checked : check values whole params code = true) :
    Ready values whole params code := by
  cases full : joinLineCheck values whole params params [] code with
  | true =>
    have eq : globals values whole params code = whole := by simp [globals, full]
    constructor
    · rw [eq]
      exact JoinLineReady.of_joinLineCheck full
    · simp [full]
  | false =>
    have eq : globals values whole params code = activeGlobals whole := by
      simp [globals, full, activeGlobals]
    simp only [check, full, Bool.false_or, Bool.and_eq_true] at checked
    constructor
    · rw [eq]
      exact JoinLineReady.of_joinLineCheck checked.2
    · intro _ c mem
      rw [eq]
      exact selection_of_legal (List.all_eq_true.mp checked.1 c mem)

end CertiLean.EndToEnd.Closing.Sparse
