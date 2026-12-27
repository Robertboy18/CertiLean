/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Ownership.SelectAlt
public import CertiLean.Source.Ownership.Call
public import CertiLean.Source.Ownership.JumpBacked
public import CertiLean.Source.Ownership.Tree
public import CertiLean.Source.Ownership.Typed

import all Lean.Compiler.LCNF.Basic

/-!
# Facts for the tree lift with the value invariant

The definitions and the step facts that `Tracks.lift_finalTree` uses, for every program.

`CasesFit rt fit jumps state code` is defined for every runtime model `rt` and every condition
`fit` by structural recursion over the code: each step quantifies over the transitions of `rt`
from the current state, `jmp k args` meets `jumps k` at its arguments, and `jp decl next` extends
`jumps` by the code of `decl` from every state that binds its parameters to the values of the
arguments.
`CasesFit.cases` is its step at `cases`, and `AltValue.rel` moves `AltValue` from the logical
state to a related counted state.

`keys_letValue` and `Backed.letValue`: the keys and `Backed` after the checker's step at a `let`;
`Tracks.derivedBacks`: a borrowed `Array` access under `DerivedCall`. `GrowsTo`, `BodyLiftsOwned`,
`JoinLiftsOwned` and `JumpsReady` (with `JumpsReady.congr`, `JumpsReady.push`,
`JumpsReady.lift_jump` and `JumpsReady.lift_jumpOwned`): the jump steps. `freshAfter`,
`FieldSetsFresh` and `FreshAbove`: the fresh variables of the field sets.

`definite_consume` and `definite_consumeArgs`: the checker's `consume` and `consumeArgs` keep,
for every variable, whether it has a record that is not definite; `definite_set`: so does setting
a record to one with the same `definite`. `get?_refineAlt_of_ne`: `refineAlt` keeps the record of
every variable other than the scrutinee; `get?_cons_of_name_ne`: so does a record pushed for a
variable of another name; `get?_forgetSlots`: `forgetSlots` drops only the slot of each record.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

section Fit
variable (rt : RuntimeModel) (fit : rt.State → Alt .impure → rt.Value → Prop)

mutual
/-- `CasesFit rt fit jumps state code`: every run of `code` from `state` in `rt` meets `fit` at each
`cases` it runs: `fit state alt value` for the alternative `alt` that the tag of the scrutinee's
value `value` selects. Each step quantifies over every transition of `rt` from the current state;
a jump `jmp k args` from `state` meets `jumps k args state` (the condition that the code of the
join point `k` fits from the state after its parameters are bound to the values of `args`);
`jp decl next` extends `jumps` by `decl`; a local function declaration `fun` is not entered. -/
def CasesFit (jumps : FVarId → List (Arg .impure) → rt.State → Prop) (state : rt.State) :
    Code .impure → Prop
  | .let d k => ∀ state' value, EvalLet rt state d.type d.value state' value →
      CasesFit jumps (rt.write state' d.fvarId value) k
  | .fun _ _ _ => True
  | .jp d k => CasesFit (fun j args state' => if j == d.fvarId then
      ∀ values, EvalArgs rt state' args values → FunCasesFit jumps values state' d
    else jumps j args state') state k
  | .jmp j args => jumps j args.toList state
  | .cases cs => CasesCasesFit jumps state cs
  | .return _ => True
  | .unreach _ => True
  | .oset x i a k _ => ∀ object value state', rt.read state x = some object →
      EvalArg rt state a value → rt.objectSet object i value state state' → CasesFit jumps state' k
  | .uset x i y k _ => ∀ object value state', rt.read state x = some object →
      rt.read state y = some value → rt.usizeSet object i value state state' →
        CasesFit jumps state' k
  | .sset x i o y t k _ => ∀ object value state', rt.read state x = some object →
      rt.read state y = some value → rt.scalarSet object i o value t state state' →
        CasesFit jumps state' k
  | .setTag x t k _ => ∀ object state', rt.read state x = some object →
      rt.setTag object t state state' → CasesFit jumps state' k
  | .inc x n c p k _ => ∀ value state', rt.read state x = some value →
      rt.increment value n c p state state' → CasesFit jumps state' k
  | .dec x n c p o k _ => ∀ value state', rt.read state x = some value →
      rt.decrement value n c p o state state' → CasesFit jumps state' k
  | .del x k _ => ∀ value state', rt.read state x = some value → rt.delete value state state' →
      CasesFit jumps state' k
  termination_by structural c => c
/-- `CasesFit` of the code of a join point from every state that binds its parameters to
`values`. -/
def FunCasesFit (jumps : FVarId → List (Arg .impure) → rt.State → Prop) (values : List rt.Value)
    (state : rt.State) : FunDecl .impure → Prop
  | .mk _ _ params _ b => ∀ state', bindParams rt params.toList values state = some state' →
      CasesFit jumps state' b
  termination_by structural d => d
/-- `CasesFit` at `cases cs`: `fit` for the alternative that runs, and `CasesFit` of every
alternative. -/
def CasesCasesFit (jumps : FVarId → List (Arg .impure) → rt.State → Prop) (state : rt.State) :
    Cases .impure → Prop
  | .mk _ _ discr alts => (∀ alt ∈ alts.toList, ∀ value tag, rt.read state discr = some value →
      rt.tag value state = some tag → selectAlt? tag alts.toList = some alt.getCode →
        (∀ info code, alt = .ctorAlt info code → info.cidx = tag) →
        fit state alt value) ∧ AltsCasesFit jumps state alts
  termination_by structural cs => cs
/-- `CasesFit` of every alternative in an array. -/
def AltsCasesFit (jumps : FVarId → List (Arg .impure) → rt.State → Prop) (state : rt.State) :
    Array (Alt .impure) → Prop
  | ⟨alts⟩ => AltListCasesFit jumps state alts
  termination_by structural alts => alts
/-- `CasesFit` of every alternative in a list. -/
def AltListCasesFit (jumps : FVarId → List (Arg .impure) → rt.State → Prop) (state : rt.State) :
    List (Alt .impure) → Prop
  | [] => True
  | a :: alts => AltCasesFit jumps state a ∧ AltListCasesFit jumps state alts
  termination_by structural alts => alts
/-- `CasesFit` of the code of an alternative. -/
def AltCasesFit (jumps : FVarId → List (Arg .impure) → rt.State → Prop) (state : rt.State) :
    Alt .impure → Prop
  | .alt _ _ k _ => CasesFit jumps state k
  | .ctorAlt _ k _ => CasesFit jumps state k
  | .default k => CasesFit jumps state k
  termination_by structural a => a
end

end Fit

variable {rt : RuntimeModel} {fit : rt.State → Alt .impure → rt.Value → Prop}
  {jumps : FVarId → List (Arg .impure) → rt.State → Prop} {state : rt.State}

/-- `AltListCasesFit` gives `CasesFit` of the code of each member. -/
theorem AltListCasesFit.mem : ∀ {alts : List (Alt .impure)},
    AltListCasesFit rt fit jumps state alts → ∀ alt ∈ alts, CasesFit rt fit jumps state alt.getCode
  | [], _, _, h => nomatch h
  | a :: alts, ⟨ha, hrest⟩, alt, hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> simpa [AltCasesFit, Alt.getCode] using ha
      · exact AltListCasesFit.mem hrest alt hmem

/-- `CasesFit` at `cases cs`: `fit` holds for the alternative that the run selects, and every
alternative fits from the same state. -/
theorem CasesFit.cases {cs : Cases .impure} (h : CasesFit rt fit jumps state (.cases cs)) :
    (∀ alt ∈ cs.alts.toList, ∀ value tag, rt.read state cs.discr = some value →
      rt.tag value state = some tag → selectAlt? tag cs.alts.toList = some alt.getCode →
        (∀ info code, alt = .ctorAlt info code → info.cidx = tag) →
        fit state alt value) ∧ ∀ alt ∈ cs.alts.toList, CasesFit rt fit jumps state alt.getCode := by
  obtain ⟨tn, rty, d, ⟨alts⟩⟩ := cs
  simp only [CasesFit, CasesCasesFit, AltsCasesFit] at h
  exact ⟨h.1, AltListCasesFit.mem h.2⟩

/-- `AltValue` of a value in the logical state gives it in a related counted state. -/
theorem AltValue.rel {logical counted : Runtime.State} (hrel : Rel logical counted)
    {alt : Alt .impure} {value : Runtime.Value} (h : AltValue logical alt value) :
    AltValue counted alt value := by
  cases alt with
  | default => trivial
  | alt _ _ _ hpu => nomatch hpu
  | ctorAlt info code hpu =>
      by_cases hisRef : info.isRef = true
      · simp only [AltValue, hisRef, ↓reduceIte] at h ⊢
        obtain ⟨address, rfl, hbelow, hobject⟩ := h
        refine ⟨address, rfl, hrel.next ▸ hbelow, fun object hcounted => ?_⟩
        obtain ⟨references, hlogical⟩ := hrel.erasure.objects _ _ hcounted
        simpa [HeapObject.withReferences] using hobject _ hlogical
      · have hf : info.isRef = false := by simpa using hisRef
        simpa only [AltValue, hf, Bool.false_eq_true, ↓reduceIte] using h


/-- The checker's `let x := v` adds `x` in front of the variables. -/
theorem keys_letValue {ctx : Ctx} {state state' : Ownership.State} {decl : LetDecl .impure}
    (h : letValue ctx state decl = .ok state') :
    state'.map (·.1) = decl.fvarId :: state.map (·.1) := by
  unfold letValue at h
  split at h
  all_goals simp only [bind, Except.bind, pure, Except.pure] at h
  all_goals (repeat' split at h)
  all_goals try (cases h; done)
  all_goals (try cases h)
  all_goals try simp only [List.map_cons, List.cons.injEq, true_and]
  all_goals first
    | rfl
    | exact keys_consumeArgs ‹_›
    | exact keys_set _ _ _
    | exact keys_consume ‹_›
    | exact keys_consumeArgs (consumeArgs_of_call ‹_›)
    | (rw [keys_consumeArgs ‹_›]; exact keys_set _ _ _)

/-- For every `let x := v` that the checker accepts from a state with `Backed`, where no variable
has the name of `x`: `Backed` holds for the new state after a logical step that keeps the locals
writes the value of `x` and a counted step keeps the objects (`Keeps`), when the value of a
projection `y.i` at a reference type descends from the value of `y`, the value of a borrowed
`Array` access at a reference type is backed by the frame or descends from the value of one of
its arguments at the `derivedParents` positions that the checker does not consider a scalar, and
`v` is no `reset` (whose token `Backed` backs by the frame). -/
theorem Backed.letValue {ctx : Ctx} {state state' : Ownership.State} {decl : LetDecl .impure}
    {frame : List Runtime.Value} {logical logical' counted counted' : Runtime.State}
    {value : Runtime.Value} (h : Backed state frame logical counted)
    (hnodup : (state.map (·.1)).Nodup) (hlet : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name)
    (hlocals : logical'.locals = logical.locals) (hkeep : Keeps counted counted')
    (hprojection : ∀ index y, decl.value = .oproj index y → (refType decl.type).isSome = true →
      ∃ parentValue, logical.read y = some parentValue ∧ Descends counted' parentValue value)
    (hderived : ∀ function args positions, decl.value = .fap function args →
      derivedParents function = some positions → (refType decl.type).isSome = true →
      Backs counted' frame value ∨ ∃ y ∈ argsAt args.toList positions,
        (∃ var, state.get? y = some var ∧ (var.kind == .scalar) = false) ∧
        ∃ parentValue, logical.read y = some parentValue ∧ Descends counted' parentValue value)
    (hreset : ∀ size y, decl.value ≠ .reset size y) :
    Backed state' frame (logical'.write decl.fvarId value) counted' := by
  have hkeys := keys_letValue hlet
  obtain ⟨var, rest, rfl, hrest, hvar⟩ : ∃ var rest, state' = (decl.fvarId, var) :: rest ∧
      Backed rest frame logical counted' ∧
      KindBacked (state.map (·.1)) frame logical counted' var.kind value := by
    have hkey : ∀ {y var}, state.get? y = some var → y ∈ state.map (·.1) := fun hget =>
      List.mem_map.mpr ⟨_, mem_of_get? hget, rfl⟩
    have h' := h.keep hkeep
    unfold Ownership.letValue at hlet
    split at hlet
    all_goals simp only [bind, Except.bind, pure, Except.pure] at hlet
    all_goals (repeat' split at hlet)
    all_goals try (cases hlet; done)
    all_goals (try cases hlet)
    all_goals first
      | exact ⟨_, _, rfl, h', KindBacked.fresh⟩
      | exact ⟨_, _, rfl, h', trivial⟩
      | exact ⟨_, _, rfl, h'.consumeArgs hnodup ‹_›, KindBacked.fresh⟩
      | exact ⟨_, _, rfl, h'.consumeArgs hnodup ‹_›, trivial⟩
      | exact ⟨_, _, rfl, h'.call hnodup ‹_›, KindBacked.fresh⟩
      | (have hget := get?_of_requireAlive ‹_›
         exact ⟨_, _, rfl, h'.set hnodup hget fun _ hk => hk, KindBacked.fresh⟩)
      | (have hget := get?_of_requireAlive ‹_›
         refine ⟨_, _, rfl, h'.set hnodup hget fun _ hk => hk, .inr ?_⟩
         obtain ⟨parentValue, hread, hdescends⟩ := hprojection _ _ ‹_› (by simp [‹refType _ = _›])
         exact ⟨_, List.mem_singleton.mpr rfl, hkey hget, parentValue, hread, hdescends⟩)
      | (have hget := get?_of_lookup ‹_›
         refine ⟨_, _, rfl, Backed.consumeArgs ?_ ?_ ‹_›, KindBacked.fresh⟩
         · exact h'.set hnodup hget fun _ _ => trivial
         · rw [keys_set]
           exact hnodup)
      | (rcases hderived _ _ _ ‹_› ‹_› (by simp [‹refType _ = _›]) with hbacks |
            ⟨y, hy, ⟨var, hget, hscalar⟩, parentValue, hread, hdescends⟩
         · exact ⟨_, _, rfl, h', .inl hbacks⟩
         · exact ⟨_, _, rfl, h', .inr ⟨y, List.mem_filter.mpr ⟨hy, by simp [hget, hscalar]⟩,
             hkey hget, parentValue, hread, hdescends⟩⟩)
      | exact absurd ‹decl.value = _› (hreset _ _)
  have hrestKeys : rest.map (·.1) = state.map (·.1) := (List.cons.inj hkeys).2
  have hreads : ∀ y ∈ state.map (·.1), (logical'.write decl.fvarId value).read y = logical.read y := by
    intro y hy
    obtain ⟨entry, hmem, rfl⟩ := List.mem_map.mp hy
    rw [State.read_write_of_name_ne _ _ _ _ (hfresh entry hmem)]
    simp only [State.read, hlocals]
  refine (hrest.locals hlocals).cons (fun entry hmem => ?_) (.refl _)
    (hvar.transfer (fun y hy => by rw [hrestKeys]; exact List.mem_cons_of_mem _ hy) hreads
      (fun _ hv => hv) (.refl _))
  have hkey : entry.1 ∈ state.map (·.1) := hrestKeys ▸ List.mem_map.mpr ⟨entry, hmem, rfl⟩
  obtain ⟨entry', hmem', hx⟩ := List.mem_map.mp hkey
  rw [← hx]
  exact hfresh entry' hmem'

/-- The arguments of a variable that hold objects: the value at a position of the values of
arguments (`EvalArgs`) that is an object is the value of a variable argument at that position. -/
theorem _root_.CertiLean.EvalArgs.fvar_of_heap {primitives : Primitives}
    {state : Runtime.State} :
    ∀ {args : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (ghostRC (model primitives)) state args values →
      ∀ {position : Nat} {address : Address}, values[position]? = some (.heap address) →
        ∃ y, args[position]? = some (.fvar y) ∧ state.read y = some (.heap address)
  | _, _, .nil, _, _, hvalue => by cases hvalue
  | _, _, .cons harg _, 0, _, hvalue => by
      cases harg with
      | erased => cases hvalue
      | fvar hread =>
          cases hvalue
          exact ⟨_, rfl, hread⟩
  | _, _, .cons _ htail, _ + 1, _, hvalue => EvalArgs.fvar_of_heap htail hvalue

/-- For every program: the result `value` of a call on the values `values` of its arguments
`args` in `logical` that is persistent or descends from the object of a value at one of
`positions` (as `DerivedCall` gives at a borrowed `Array` access) meets the premise of
`Backed.letValue` along `Keeps`: from `Tracks`, with the variable arguments alive, it is backed
by the frame or descends from the value of an argument at one of `positions` whose kind is not
`scalar` (an argument of kind `scalar` holds a persistent value, which backs it). -/
theorem Tracks.derivedBacks {byteOrder : ByteOrder} {primitives : Primitives}
    {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted counted' : Runtime.State} {args : List (Arg .impure)}
    {positions : List Nat} {values : List Runtime.Value} {value : Runtime.Value}
    (h : Tracks byteOrder state frame [] logical counted)
    (halive : ∀ y, Arg.fvar y ∈ args → state.alive y = true)
    (hargs : EvalArgs (ghostRC (model primitives)) logical args values)
    (hkeep : Keeps counted counted')
    (hderived : counted.Persistent value ∨ ∃ position ∈ positions, ∃ address,
      values[position]? = some (.heap address) ∧ Descends counted (.heap address) value) :
    Backs counted' frame value ∨ ∃ y ∈ argsAt args positions,
      (∃ var, state.get? y = some var ∧ (var.kind == .scalar) = false) ∧
      ∃ parentValue, logical.read y = some parentValue ∧ Descends counted' parentValue value := by
  rcases hderived with hpersistent | ⟨position, hposition, address, hvalue, hdescends⟩
  · exact .inl ((Backs.persistent hpersistent).keep hkeep)
  obtain ⟨y, hy, hread'⟩ := hargs.fvar_of_heap hvalue
  have hargsAt : y ∈ argsAt args positions :=
    List.mem_filterMap.mpr ⟨position, hposition, by simp [hy]⟩
  obtain ⟨var, hget⟩ : ∃ var, state.get? y = some var := by
    have halive' := halive y (List.mem_of_getElem? hy)
    cases hget : state.get? y with
    | none => simp [State.alive, aliveWithFuel, hget] at halive'
    | some var => exact ⟨var, rfl⟩
  by_cases hscalar : var.kind = .scalar
  · exact .inl (Backs.keep ⟨_, .inr ((h.values _ (mem_of_get? hget) _ hread').noCounted
      (.inl hscalar)), hdescends⟩ hkeep)
  · refine .inr ⟨y, hargsAt, ⟨var, hget, ?_⟩, _, hread', hdescends.keep hkeep⟩
    cases hkind : var.kind with
    | scalar => exact absurd hkind hscalar
    | _ => rfl

/-- `GrowsTo counted resultC`: when the counted run `resultC` returns, its final state grows from
`counted` (`State.Grows`) and the children of its objects are present (`ChildrenPresent`). -/
def GrowsTo {primitives' : Primitives} (counted : Runtime.State)
    (resultC : ExecResult (model primitives')) : Prop :=
  ∀ (value : Runtime.Value) (countedFinal : Runtime.State),
    resultC = .returned value countedFinal →
    counted.Grows countedFinal ∧ ChildrenPresent countedFinal

/-- Binding parameters grows the state: it writes only locals. -/
theorem _root_.CertiLean.Runtime.State.grows_bindParams {primitives : Primitives}
    {params : List (Param .impure)} {values : List Runtime.Value} {state state' : Runtime.State}
    (h : CertiLean.bindParams (model primitives) params values state = some state') :
    state.Grows state' :=
  have ⟨hheap, hnext⟩ := State.heap_next_of_bindParams h
  ⟨state, .refl state, hnext ▸ Nat.le_refl _, fun address _ => by rw [hheap]⟩

/-- `BodyLiftsOwned primitives primitives' joins entry vars body grows`: every logical run of
`body` from a state with `Tracks` and `Backed` for `entry`, in which the variables `vars` hold
objects, that meets `AltValue` at its `cases` (for some jump condition), lifts to a counted run
with the concrete `dec` and the same outcome, with the token of a returned value
(`LiftedOwned true`); with `grows = true`, the counted run, when it returns, also grows its start
state and ends with present children (`GrowsTo`). -/
def BodyLiftsOwned (primitives primitives' : Primitives) (joins : JoinEnv)
    (entry : Ownership.State) (vars : List FVarId) (body : Code .impure)
    (grows : Bool := false) : Prop :=
  ∀ (logical counted : Runtime.State) (frame : List Runtime.Value)
    (result : ExecResult (ghostRC (model primitives)))
    (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
    Tracks primitives.byteOrder entry frame [] logical counted →
    Backed entry frame logical counted →
    (∀ x ∈ vars, ∃ address, logical.read x = some (.heap address)) →
    CasesFit (ghostRC (model primitives)) AltValue jumps logical body →
    ChildrenPresent counted →
    Exec (ghostRC (model primitives)) joins logical body result →
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted body resultC ∧
      LiftedOwned true frame result resultC ∧ (grows = true → GrowsTo counted resultC)

/-- `JoinLiftsOwned primitives primitives' objects joins target join jumps`: the facts that a jump
to the join point `join` of `target` needs to lift with the token of a returned value
(`Tracks.lift_jumpOwned`): `JoinReady`, the domain of `join` among the variables of its entry
state, backers of its borrowed records in its domain (`entryBackers`), and a declaration of
`target` in `joins` with the parameters of `join` whose body lifts with owned results from the
entry state under every join environment (`BodyLiftsOwned`, which with `grows = true` also grows
its start state) and fits its `cases` (`CasesFit` with `AltValue`, for some jump condition) from
each state that binds the parameters to the values of the arguments of a jump to `target` that
`jumps` admits. -/
def JoinLiftsOwned (primitives primitives' : Primitives) (objects : Join → List FVarId)
    (joins : JoinEnv) (target : FVarId) (join : Join)
    (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop) (grows : Bool := false) :
    Prop :=
  JoinReady join ∧ (∀ x ∈ join.domain, x ∈ join.entry.map (·.1)) ∧ entryBackers join = true ∧
    ∃ decl, joins target = some decl ∧ decl.params.toList = join.params ∧
      (∀ joins', BodyLiftsOwned primitives primitives' joins' join.entry (objects join)
        decl.value grows) ∧
      ∀ args logical, jumps target args logical →
        ∀ values bound, EvalArgs (ghostRC (model primitives)) logical args values →
          CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
            some bound →
          ∃ jumps', CasesFit (ghostRC (model primitives)) AltValue jumps' bound decl.value

/-- `JumpsReady owned primitives primitives' objects joins ctx names state jumps`: the facts that a
jump of the code from the checker state `state` to a join point of the checker's context `ctx`
needs in `JoinsLift.lift_jump`: check mode, `JoinsLift` of the context under `joins` when
`owned = false` (with `owned = true` the facts of each join point are in `JoinLiftsOwned`, whose
body lift needs no `ObjectsPresent`, so a body may call under `OwningCall`), and for every
join point `join` of the context, parameter names among `names` that differ from the names of
the variables of `state`, its domain among those variables, and for each jump that `jumps`
admits (the condition of `CasesFit` at a jump), the variables `objects join` hold objects after
the binding of the parameters and the arguments of the parameters of scalar type are not
addresses; with `owned = true`, also `JoinLiftsOwned` for every join point of the context, for
the jump step with the token of a returned value (`JumpsReady.lift_jumpOwned`), with `grows`
passed to `JoinLiftsOwned`. -/
def JumpsReady (owned : Bool) (primitives primitives' : Primitives) (objects : Join → List FVarId)
    (joins : JoinEnv) (ctx : Ctx) (names : List Name) (state : Ownership.State)
    (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop) (grows : Bool := false) :
    Prop :=
  ctx.search = false ∧
    (owned = false →
      JoinsLift primitives primitives' primitives.byteOrder objects joins ctx.joins) ∧
    (∀ target join, ctx.joins.lookup target = some join →
      (∀ param ∈ join.params, param.fvarId.name ∈ names) ∧
      (∀ x ∈ state.map (·.1), ∀ param ∈ join.params, x.name ≠ param.fvarId.name) ∧
      (∀ x ∈ join.domain, x ∈ state.map (·.1)) ∧
      ∀ args logical, jumps target args logical →
        (∀ values bound, EvalArgs (ghostRC (model primitives)) logical args values →
          CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
            some bound → ∀ x ∈ objects join, ∃ address, bound.read x = some (.heap address)) ∧
        ∀ param arg, (param, arg) ∈ join.params.zip args → refType param.type = none →
          ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
            ∀ address, value ≠ .heap address) ∧
    (owned = true → ∀ target join, ctx.joins.lookup target = some join →
      JoinLiftsOwned primitives primitives' objects joins target join jumps grows)

/-- For a jump `jmp target args` that the checker accepts in check mode to the join point `join`
from a state with `Tracks`, `Backed` and no reuse cells, under a join environment that maps
`target` to a declaration `decl` with the parameters of `join` whose body lifts with owned
results from `join.entry` (`BodyLiftsOwned`), when `join` is `JoinReady`: under the other
premises of `Tracks.jump_entry` and `Backed.jump_entry`, when the variables `vars` hold objects
and the body meets `AltValue` after the binding of the parameters, every logical run of the jump
lifts to a counted run with the concrete `dec` and the same outcome, with the token of a returned
value (`LiftedOwned true`, with the frame of the site); when the body also grows its start state
(`BodyLiftsOwned` with `grows = true`), so does the jump's counted run when it returns, since the
binding writes only locals (`State.grows_bindParams`). -/
theorem Tracks.lift_jumpOwned {primitives primitives' : Primitives} {joins : JoinEnv}
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {target : FVarId} {args : Array (Arg .impure)} {out : Out}
    {join : Join} {decl : FunDecl .impure} {vars : List FVarId} {grows : Bool}
    {result : ExecResult (ghostRC (model primitives))}
    (h : Tracks primitives.byteOrder state frame [] logical counted)
    (hbacked : Backed state frame logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jmp target args) result)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hdecl : joins target = some decl) (hparams : decl.params.toList = join.params)
    (hlifts : BodyLiftsOwned primitives primitives' joins join.entry vars decl.value grows)
    (hready : JoinReady join)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ join.params, x.name ≠ param.fvarId.name)
    (hdomain : ∀ x ∈ join.domain, x ∈ join.entry.map (·.1))
    (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1))
    (hbackers : entryBackers join = true)
    (hpersistent : ∀ param arg, (param, arg) ∈ join.params.zip args.toList →
      ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .persistent →
      ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
        counted.Persistent value)
    (hvars : ∀ values bound, EvalArgs (ghostRC (model primitives)) logical args.toList values →
      CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
        some bound →
      ∀ x ∈ vars, ∃ address, bound.read x = some (.heap address))
    (hfit : ∀ values bound, EvalArgs (ghostRC (model primitives)) logical args.toList values →
      CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
        some bound →
      ∃ jumps, CasesFit (ghostRC (model primitives)) AltValue jumps bound decl.value)
    (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jmp target args) resultC ∧ LiftedOwned true frame result resultC ∧
          (grows = true → GrowsTo counted resultC) :=
  have ⟨hentry, hnodup, hnodupEntry, hentryKeys, horigins⟩ := hready
  h.lift_jumpWith (outcome := fun result resultC => LiftedOwned true frame result resultC ∧
      (grows = true → GrowsTo counted resultC)) hexec hcheck hsearch hjoin hdecl hparams hentry
    hfresh hnodup hnodupEntry hentryKeys horigins hscope hpersistent
    fun values bound _ hargs hbind hcounted htracks hrun =>
      (hfit values bound hargs hbind).elim fun jumps hfit' =>
        (hlifts _ _ _ _ jumps htracks
          (hbacked.jump_entry (primitives' := primitives'.withConcreteReferenceEffects) h hcheck
            hsearch hjoin hentry hargs hfresh hnodup hbind hcounted hnodupEntry hentryKeys hdomain
            hscope hbackers)
          (hvars values bound hargs hbind) hfit' (ChildrenPresent.bindParams hchildren hcounted)
          hrun).imp fun _ ⟨hrunC, hlifted, hgrows⟩ => ⟨hrunC, hlifted, fun hg value final hres =>
            have ⟨hgrow, hpresent⟩ := hgrows hg value final hres
            ⟨State.Grows.trans h.below (State.grows_bindParams hcounted) hgrow, hpresent⟩⟩

section Ready
variable {owned : Bool} {primitives primitives' : Primitives} {objects : Join → List FVarId}
  {joins : JoinEnv}
  {ctx : Ctx} {names : List Name} {state state' : Ownership.State}
  {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop} {grows : Bool}

/-- `JumpsReady` passes to a state with the same variables. -/
theorem JumpsReady.congr
    (h : JumpsReady owned primitives primitives' objects joins ctx names state jumps grows)
    (hkeys : state'.map (·.1) = state.map (·.1)) :
    JumpsReady owned primitives primitives' objects joins ctx names state' jumps grows := by
  obtain ⟨hsearch, hjoins, hready, howned⟩ := h
  refine ⟨hsearch, hjoins, fun target join hjoin => ?_, howned⟩
  rw [hkeys]
  exact hready target join hjoin

/-- `JumpsReady` passes to a state with a new variable `x` whose name is not among `names`, with
`x.name` added to `names`. -/
theorem JumpsReady.push
    (h : JumpsReady owned primitives primitives' objects joins ctx names state jumps grows)
    {x : FVarId} (hfresh : x.name ∉ names) (hkeys : state'.map (·.1) = x :: state.map (·.1)) :
    JumpsReady owned primitives primitives' objects joins ctx (x.name :: names) state' jumps
      grows := by
  obtain ⟨hsearch, hjoins, hready, howned⟩ := h
  refine ⟨hsearch, hjoins, fun target join hjoin => ?_, howned⟩
  obtain ⟨hnames, hdistinct, hscope, hjump⟩ := hready target join hjoin
  rw [hkeys]
  refine ⟨fun param hparam => List.mem_cons_of_mem _ (hnames param hparam), ?_,
    fun y hy => List.mem_cons_of_mem _ (hscope y hy), hjump⟩
  intro y hy param hparam
  rcases List.mem_cons.mp hy with rfl | hy
  · exact fun heq => hfresh (heq ▸ hnames param hparam)
  · exact hdistinct y hy param hparam

/-- The jump case of `Tracks.lift_finalTree`, for every program: a jump `jmp target args` that
the checker accepts from a state with `Tracks` and no reuse cells, with `JumpsReady false` and
`CasesFit` at the jump, lifts each logical run to a counted run (`JoinsLift.lift_jump`; the
entry kind of a parameter of scalar type is `scalar` by `JoinReady`, and its argument is not an
address, hence persistent). -/
theorem JumpsReady.lift_jump {fuel : Nat} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {target : FVarId} {args : Array (Arg .impure)} {out : Out}
    {result : ExecResult (ghostRC (model primitives))}
    (hready : JumpsReady false primitives primitives' objects joins ctx names state jumps grows)
    (h : Tracks primitives.byteOrder state frame [] logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jmp target args) result)
    (hfit : CasesFit (ghostRC (model primitives)) AltValue jumps logical (.jmp target args))
    (hcheck : checkCodeWithFuel fuel ctx state (.jmp target args) = .ok out)
    (hpresent : ObjectsPresent counted) (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jmp target args) resultC ∧ Lifted frame result resultC := by
  obtain ⟨hsearch, hjoins, hjumps, -⟩ := hready
  replace hjoins := hjoins rfl
  cases fuel with
  | zero => simp [checkCodeWithFuel] at hcheck
  | succ fuel =>
  obtain ⟨join, -, hjoin, -⟩ := checkCodeWithFuel_jump hcheck hsearch
  obtain ⟨-, hfresh, hscope, hjump⟩ := hjumps target join hjoin
  obtain ⟨hvars, hscalar⟩ := hjump args.toList logical (by simpa only [CasesFit] using hfit)
  obtain ⟨⟨hentry, -⟩, -⟩ := hjoins.lookup hjoin
  refine hjoins.lift_jump h hexec hcheck hsearch hjoin hfresh hscope ?_ hvars hpresent hchildren
  intro param arg hmem hkind value hvalue address hheap
  have hkinds := List.all_eq_true.mp hentry param (List.of_mem_zip hmem).1
  cases hlookup : join.entry.lookup param.fvarId with
  | none => simp [hlookup] at hkinds
  | some var =>
    simp only [hlookup, Option.getD_some] at hkinds hkind
    cases hr : refType param.type with
    | none => exact absurd hheap (hscalar param arg hmem hr value hvalue address)
    | some definite => rcases hkind with hk | hk <;> simp [paramEntryKind, hr, hk] at hkinds

/-- The jump case of `Tracks.lift_finalTree` with the token of a returned value, for every
program: a jump `jmp target args` that the checker accepts from a state with `Tracks`, `Backed`
and no reuse cells, with `JumpsReady` for `owned = true` and `CasesFit` at the jump, lifts each
logical run to a counted run with `LiftedOwned true` (`Tracks.lift_jumpOwned`, with the
declaration and the persistence of the scalar arguments as in `JumpsReady.lift_jump`); when the
join points' bodies grow their start states (`JumpsReady` with `grows = true`), so does the counted
run of the jump when it returns. -/
theorem JumpsReady.lift_jumpOwned {fuel : Nat} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {target : FVarId} {args : Array (Arg .impure)} {out : Out}
    {result : ExecResult (ghostRC (model primitives))}
    (hready : JumpsReady true primitives primitives' objects joins ctx names state jumps grows)
    (h : Tracks primitives.byteOrder state frame [] logical counted)
    (hbacked : Backed state frame logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jmp target args) result)
    (hfit : CasesFit (ghostRC (model primitives)) AltValue jumps logical (.jmp target args))
    (hcheck : checkCodeWithFuel fuel ctx state (.jmp target args) = .ok out)
    (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jmp target args) resultC ∧ LiftedOwned true frame result resultC ∧
          (grows = true → GrowsTo counted resultC) := by
  obtain ⟨hsearch, -, hjumps, howned⟩ := hready
  cases fuel with
  | zero => simp [checkCodeWithFuel] at hcheck
  | succ fuel =>
  obtain ⟨join, -, hjoin, -⟩ := checkCodeWithFuel_jump hcheck hsearch
  obtain ⟨-, hfresh, hscope, hjump⟩ := hjumps target join hjoin
  have hadmits : jumps target args.toList logical := by simpa only [CasesFit] using hfit
  obtain ⟨hvars, hscalar⟩ := hjump args.toList logical hadmits
  obtain ⟨hready, hdomain, hbackers, decl, hdecl, hparams, hlifts, hbodyFit⟩ :=
    howned rfl target join hjoin
  refine h.lift_jumpOwned hbacked hexec hcheck hsearch hjoin hdecl hparams (hlifts joins) hready
    hfresh hdomain hscope hbackers ?_ hvars (fun values bound hargs hbind =>
      hbodyFit args.toList logical hadmits values bound hargs hbind) hchildren
  intro param arg hmem hkind value hvalue address hheap
  have hkinds := List.all_eq_true.mp hready.1 param (List.of_mem_zip hmem).1
  cases hlookup : join.entry.lookup param.fvarId with
  | none => simp [hlookup] at hkinds
  | some var =>
    simp only [hlookup, Option.getD_some] at hkinds hkind
    cases hr : refType param.type with
    | none => exact absurd hheap (hscalar param arg hmem hr value hvalue address)
    | some definite => rcases hkind with hk | hk <;> simp [paramEntryKind, hr, hk] at hkinds

end Ready

/-- The variables that are fresh after `let decl`, from the fresh variables `fresh` before it: the
variable of a constructor object (`info.isRef`) joins them, a call (`.fap`) or a closure
application (`.fvar`) forgets them all. -/
def freshAfter (decl : LetDecl .impure) (fresh : List FVarId) : List FVarId :=
  match decl.value with
  | .ctor info _ => if info.isRef then decl.fvarId :: fresh else fresh
  | .fap .. => []
  | .fvar .. => []
  | _ => fresh

/-- `FieldSetsFresh fresh code`: every `uset x` and `sset x` node on a path of `code` that a run
without jumps takes stores into a fresh variable `x`: one of `fresh`, or one that a
`let x := ctor` of an object binds on the path with no call after it (`freshAfter`). The body of a
join point is entered only by a jump, so `jp` constrains only its continuation, and a jump ends the
path (the field sets of a join point's body are a premise of the join point, `BodyLiftsOwned` with
`grows = true`). A field set
writes into an object; a run grows its start state (`State.Grows`) through such a store when the
object is new (`State.Grows.replaceObject`). -/
inductive FieldSetsFresh : List FVarId → Code .impure → Prop where
  | let {fresh : List FVarId} {decl : LetDecl .impure} {next : Code .impure}
      (hnext : FieldSetsFresh (freshAfter decl fresh) next) : FieldSetsFresh fresh (.let decl next)
  | jp {fresh : List FVarId} {decl : FunDecl .impure} {next : Code .impure}
      (hnext : FieldSetsFresh fresh next) : FieldSetsFresh fresh (.jp decl next)
  | cases {fresh : List FVarId} {cases : Cases .impure}
      (halts : ∀ alt ∈ cases.alts.toList, FieldSetsFresh fresh alt.getCode) :
      FieldSetsFresh fresh (.cases cases)
  | inc {fresh : List FVarId} {x : FVarId} {count : Nat} {check persistent : Bool}
      {next : Code .impure} (hnext : FieldSetsFresh fresh next) :
      FieldSetsFresh fresh (.inc x count check persistent next)
  | dec {fresh : List FVarId} {x : FVarId} {count : Nat} {check persistent : Bool}
      {objects : Option Nat} {next : Code .impure} (hnext : FieldSetsFresh fresh next) :
      FieldSetsFresh fresh (.dec x count check persistent objects next)
  | uset {fresh : List FVarId} {x y : FVarId} {index : Nat} {next : Code .impure}
      (hx : x ∈ fresh) (hnext : FieldSetsFresh fresh next) :
      FieldSetsFresh fresh (.uset x index y next)
  | sset {fresh : List FVarId} {x y : FVarId} {index offset : Nat} {type : Expr}
      {next : Code .impure} (hx : x ∈ fresh) (hnext : FieldSetsFresh fresh next) :
      FieldSetsFresh fresh (.sset x index offset y type next)
  | return {fresh : List FVarId} {x : FVarId} : FieldSetsFresh fresh (.return x)
  | unreach {fresh : List FVarId} {type : Expr} : FieldSetsFresh fresh (.unreach type)
  | jmp {fresh : List FVarId} {target : FVarId} {args : Array (Arg .impure)} :
      FieldSetsFresh fresh (.jmp target args)

/-- `FreshAbove start names logical fresh`: the variables of `fresh` have names among `names` and
read in `logical` heap references only at addresses from `start.next` on, objects that a run from
`start` allocated. -/
def FreshAbove (start : Runtime.State) (names : List Name) (logical : Runtime.State)
    (fresh : List FVarId) : Prop :=
  ∀ x ∈ fresh, x.name ∈ names ∧
    ∀ address, logical.read x = some (.heap address) → start.next ≤ address

/-- `FreshAbove` depends only on the locals. -/
theorem FreshAbove.locals {start logical logical' : Runtime.State} {names : List Name}
    {fresh : List FVarId} (h : FreshAbove start names logical fresh)
    (hlocals : logical'.locals = logical.locals) : FreshAbove start names logical' fresh :=
  fun x hx => ⟨(h x hx).1, fun address hread =>
    (h x hx).2 address ((congrFun hlocals x).symm.trans hread)⟩

/-- A write of a variable whose name is not among `names` keeps `FreshAbove`. -/
theorem FreshAbove.write {start logical logical' : Runtime.State} {names : List Name}
    {fresh : List FVarId} (h : FreshAbove start names logical fresh) {y : FVarId}
    (hname : y.name ∉ names) (hlocals : logical'.locals = logical.locals)
    (value : Runtime.Value) : FreshAbove start (y.name :: names) (logical'.write y value) fresh :=
  fun x hx => ⟨List.mem_cons_of_mem _ (h x hx).1, fun address hread => (h.locals hlocals x hx).2
    address (by
      rwa [Runtime.State.read_write_of_name_ne _ _ _ _ fun he => hname (he ▸ (h x hx).1)]
        at hread)⟩

/-- `FreshAbove` after `let decl` of a value other than a constructor object (`freshAfter`). -/
theorem FreshAbove.next {start logical logical' : Runtime.State} {names : List Name}
    {fresh : List FVarId} (h : FreshAbove start names logical fresh) {decl : LetDecl .impure}
    (hname : decl.fvarId.name ∉ names) (hlocals : logical'.locals = logical.locals)
    (hvalue : ∀ info args, decl.value = .ctor info args → info.isRef = false)
    {value : Runtime.Value} :
    FreshAbove start (decl.fvarId.name :: names) (logical'.write decl.fvarId value)
      (freshAfter decl fresh) := by
  have hsub : ∀ x ∈ freshAfter decl fresh, x ∈ fresh := by
    unfold freshAfter
    split
    · next info args heq => simp [hvalue info args heq]
    · exact fun _ hx => nomatch hx
    · exact fun _ hx => nomatch hx
    · exact fun _ hx => hx
  exact fun x hx => h.write hname hlocals value x (hsub x hx)

/-- `FreshAbove` after `let decl := ctor` of an object at an address from `start.next` on: its
variable joins the fresh ones (`freshAfter`). -/
theorem FreshAbove.ctor {start logical logical' : Runtime.State} {names : List Name}
    {fresh : List FVarId} (h : FreshAbove start names logical fresh) {decl : LetDecl .impure}
    (hname : decl.fvarId.name ∉ names) (hlocals : logical'.locals = logical.locals)
    {info : CtorInfo} {args : Array (Arg .impure)} (hdecl : decl.value = .ctor info args)
    (hinfo : info.isRef = true) {address : Address} (habove : start.next ≤ address) :
    FreshAbove start (decl.fvarId.name :: names) (logical'.write decl.fvarId (.heap address))
      (freshAfter decl fresh) := by
  have hfresh : freshAfter decl fresh = decl.fvarId :: fresh := by
    simp [freshAfter, hdecl, hinfo]
  rw [hfresh]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · refine ⟨List.mem_cons_self, fun address' hread => ?_⟩
    rw [Runtime.State.read_write, ite_eq_left rfl] at hread
    cases hread
    exact habove
  · exact h.write hname hlocals _ x hx

/-- `FreshAbove` after a call `let decl := f args`, which forgets the fresh variables
(`freshAfter`). -/
theorem FreshAbove.fap {start logical : Runtime.State} {names : List Name} {fresh : List FVarId}
    {decl : LetDecl .impure} {function : Name} {args : Array (Arg .impure)}
    (hdecl : decl.value = .fap function args) :
    FreshAbove start names logical (freshAfter decl fresh) := by
  simp only [freshAfter, hdecl]
  exact fun _ hx => nomatch hx

/-- Allocating an object grows the state. -/
theorem _root_.CertiLean.Runtime.State.grows_allocate (state : Runtime.State)
    (object : HeapObject) : state.Grows (state.allocate object).1 :=
  ⟨state, .refl state, Nat.le_succ _, fun address haddress =>
    state.allocate_preserves_lookup object address (Nat.ne_of_lt haddress)⟩

/-- A write of a local keeps the growth of a state. -/
theorem _root_.CertiLean.Runtime.State.Grows.write {state state' : Runtime.State}
    (h : state.Grows state') (x : FVarId) (value : Runtime.Value) :
    state.Grows (state'.write x value) :=
  h

/-- A state that grows from `state` has a `next` from `state.next` on. -/
theorem _root_.CertiLean.Runtime.State.Grows.next_le {state state' : Runtime.State}
    (h : state.Grows state') : state.next ≤ state'.next :=
  let ⟨_, hretains, hnext, _⟩ := h
  hretains.next ▸ hnext

/-- Setting the record of `x` to a record with the same `definite` keeps, for every variable,
whether it has a record that is not definite. -/
theorem definite_set {state : Ownership.State} {x : FVarId} {var var' : Var}
    (hget : state.get? x = some var) (hdef : var'.definite = var.definite) (y : FVarId) :
    ((state.set x var').get? y).any (!·.definite) = (state.get? y).any (!·.definite) := by
  by_cases hxy : x = y
  · subst hxy
    rw [get?_set_self var' hget, hget]
    simp [hdef]
  · rw [get?_set_of_ne var' hxy]

/-- `consume` keeps, for every variable, whether it has a record that is not definite: it sets
the record of the consumed variable to the same record with another kind, or keeps the state. -/
theorem definite_consume {state state' : Ownership.State} {x : FVarId}
    (hconsume : consume state x = .ok state') (y : FVarId) :
    (state'.get? y).any (!·.definite) = (state.get? y).any (!·.definite) := by
  cases hget : state.get? x with
  | none => simp [consume, lookup, hget, bind, Except.bind] at hconsume
  | some var =>
      simp only [consume, lookup, hget, bind, Except.bind] at hconsume
      split at hconsume
      all_goals first
        | (cases hconsume; done)
        | (cases hconsume; rfl)
        | (cases hconsume; exact definite_set hget (by rfl) y)

/-- `consumeArgs` keeps, for every variable, whether it has a record that is not definite
(`definite_consume` at each variable argument). -/
theorem definite_consumeArgs :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State},
      Ownership.consumeArgs state args = .ok state' → ∀ y,
        (state'.get? y).any (!·.definite) = (state.get? y).any (!·.definite)
  | [], _, _, hconsume, _ => by cases hconsume; rfl
  | .fvar x :: args, state, _, hconsume, y => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · rename_i mid hmid
        exact (definite_consumeArgs hconsume y).trans (definite_consume hmid y)
  | .erased :: args, _, _, hconsume, y => definite_consumeArgs (args := args) hconsume y
  | .type _ _ :: args, _, _, hconsume, y => definite_consumeArgs (args := args) hconsume y

/-- `refineAlt` changes only the record of the scrutinee: every other variable keeps its record. -/
theorem get?_refineAlt_of_ne {state : Ownership.State} {discr y : FVarId} (alt : Alt .impure)
    (hne : discr ≠ y) : (refineAlt state discr alt).get? y = state.get? y := by
  cases alt with
  | ctorAlt info code _ =>
      simp only [refineAlt]
      split
      · split
        · exact get?_set_of_ne _ hne state
        · split
          · exact get?_set_of_ne _ hne state
          · exact get?_set_of_ne _ hne state
      · rfl
  | default code => rfl
  | alt _ _ _ h => nomatch h

/-- A record pushed for a variable of another name keeps the record of `x`. -/
theorem get?_cons_of_name_ne {x y : FVarId} (var : Var) (rest : Ownership.State)
    (hne : x.name ≠ y.name) : Ownership.State.get? ((y, var) :: rest) x = rest.get? x := by
  have hb : (y == x) = false := by
    cases hb : (y == x)
    · rfl
    · exact absurd (congrArg FVarId.name ((fvarId_beq_iff _ _).mp hb)).symm hne
  rw [get?_cons, hb]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Forgetting the slot records forgets the slot of the record of every variable. -/
theorem get?_forgetSlots (y : FVarId) :
    ∀ state : Ownership.State,
      state.forgetSlots.get? y = (state.get? y).map ({ · with slot? := none })
  | [] => rfl
  | (z, var) :: rest => by
      have hcons : Ownership.State.forgetSlots ((z, var) :: rest) =
          (z, { var with slot? := none }) :: Ownership.State.forgetSlots rest := rfl
      rw [hcons, get?_cons, get?_cons]
      by_cases hb : (z == y) = true
      · simp only [hb, ↓reduceIte, Option.map_some]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact get?_forgetSlots y rest

/-- An accepted `inc x` is checked (`check = true`) unless the record of `x` is `definite`, an
object of the heap by its type (`rcFlags`). -/
theorem checkCodeWithFuel_inc_checked {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {x : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure} {out : Out}
    {var : Var} (hget : state.get? x = some var)
    (h : checkCodeWithFuel (fuel + 1) ctx state (.inc x count check persistent next) = .ok out) :
    check = true ∨ var.definite = true := by
  simp only [checkCodeWithFuel, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i var0 hreference
    obtain rfl : var0 = var :=
      Option.some.inj ((get?_of_requireCounted hreference).symm.trans hget)
    split at h
    · cases h
    · rename_i hflags
      simp only [rcFlags, require, bind, Except.bind] at hflags
      revert hflags
      cases check <;> cases var0.definite <;> split <;> simp

end CertiLean.Source.Ownership.Invariant
