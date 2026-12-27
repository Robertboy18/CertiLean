/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Assume
public import CertiLean.Source.Ownership.Final
public import CertiLean.Source.Ownership.Initial
public import CertiLean.Source.Ownership.Jump
public import CertiLean.Source.Ownership.TreeValues

import all Lean.Compiler.LCNF.Basic

/-!
# The checker state at the entry and the exit of a callee

A call enters the callee in a fresh frame (`Source.Model.enter`: no locals, the caller's heap) and
binds its parameters to the arguments (`bindParams`). The checker checks the body from
`paramState params` (`walkDecl`): an owned reference parameter holds one token of its argument, a
borrowed one and a scalar none (`boundTokens (params.map paramVar) values`).

* `Tracks.enter`: for every caller state pair with `Entry` for the tokens of the parameters in
  front of the tokens `kept` that the caller keeps, the counted state binds the parameters as
  well, and `Tracks` holds for `paramState params` with the frame `kept` and no reuse cells, when
  the parameters have distinct names and every parameter whose type is not a reference type
  (`refType`) gets a value that is persistent in the counted state.
* `Entry.leave`, `LiftedOwned.leave`: back in the caller (`Source.Model.leave`), `Entry` of the
  callee's end states holds for the caller's locals; a callee run lifted with the token of its
  result (`LiftedOwned true kept`, as `Tracks.lift_finalTree` gives for a body without jumps)
  hands that token to the caller in front of `kept`.
* `State.Grows.leave`: the heap effect that a call may have (`State.Grows`: counts changed,
  objects freed, objects added) passes from a callee's entry state to its caller.
* `OwningStep.closedCall`: the closed calls of a list of declarations at the values that meet a
  precondition `pre`, at the calls whose function, values and caller state meet a condition `inv`,
  meet `OwningCall` and a condition `Q` on the calls when the primitive calls do and every body
  run at such a call, under closed calls that meet both at such calls, meets `OwningStep` and `Q`
  at its caller.
* `OwningStep.ofLift`: a callee body whose counted runs from the entry state that `Tracks.enter`
  gives (with `Backed` for the borrowed parameters, backed by the caller's kept tokens) lift with
  the token of the result, grow the state and keep the children present meets `OwningStep` at
  its caller, at the values of the owned and of the borrowed parameters.
* `OwningStep.ofTree`: every callee body that is a `FinalTree` without jumps whose field sets
  store into objects that it allocated (`FieldSetsFresh []`), accepted by the checker from a start
  state of its parameters (`StartsFrom`: `paramState params`, or the records with constructors
  assumed of the parameters whose values point to cells of them), meets `OwningStep` at its caller
  for every logical run that returns; the body lift is `Tracks.lift_finalTree`, whose premise
  `NoSwitch` holds at such a start state, which has no flag (`paramState_flag`,
  `noFlags_assume`).
* `OwningCall.ofFlags`: the contract that `FinalTree.owningCall` asks of a call of a function, from
  calls of the function that meet `OwningStep` at the arguments whose borrow flag is `false` and
  `true`.
* `OwningStep.mono`, `closedCounted`, `closedCounted_body`, `OwningCall.closedTree`: the closed
  calls of every list of declarations `P` at the values that meet a precondition `pre` meet
  `OwningCall` against the counted calls closed over `P`, and a condition `Q` on the calls, when the
  primitive calls at such values do, the owned and borrowed arguments of a declaration are those of
  its parameters, and every body run at such values under closed calls that meet `OwningStep` and
  `Q` at such values is a run under some calls that meets the premises of `OwningStep.ofTree` and
  `Q`.
* `check_body`, `OwningCall.closedChecked`: the checker's acceptance of a program
  (`Ownership.check`) gives its walk over every body from `paramState`, and with constructors of
  the parameters (`Ownership.check P W ctors`) from `assumedState` (`check_body_assumed`), a start
  state when the values bound to the parameters at every call point to cells of these
  constructors (`AssumedCtors`, a premise of `OwningCall.closedChecked` that holds with none), so
  for an accepted program `OwningCall.closedTree` asks of every body run only the tree, its records
  and `Q`, at the calls that meet a condition `inv` of the function, the values and the caller
  state. The trees may ask the contract of a call only at values that are cells of constructors
  `fits` of the callee (`CtorsAt`) that follow from those that the checker checks at the calls.
* `declArgs_ofFlags`: the owned and the borrowed arguments picked by borrow flags `flagsOf` are
  those of the parameters of every declaration whose flags are those of its parameters, the
  premise `hdecl` of `OwningCall.closedTree`; `OwningCall.ofFlags` at `flagsOf` then takes `rfl`.
* `CallClass`, `CallClass.fits`, `CallClass.joins`, `CallPremise`, `CallPremise.mono`: the classes
  of calls that a tree takes without the callee's ownership contract (persistent results, borrowed
  `Array` accesses, new objects, shared objects, results that are not heap references), their
  side conditions at a call site and their premises on the calls of the function, which pass to
  fewer logical calls and to the same counted calls.
* `finalDecs`, `finalShape`, `FinalTree.ofShape`, `finalShape_typed`: a decidable check of a
  body's shape (projections, constructors, owning calls, calls with a class, scalar `let`s, boxes,
  partial applications, `inc`, field sets of objects that the body allocated, `cases`, leaves of
  `dec`s before `return` or `unreachable`, and with `jumps = true` also leaves `jmp k args`) whose
  acceptance gives the body's `FinalTree` (with jumps when `jumps = true`), under calls that meet
  `OwningCallFrom` from the caller state at their borrow flags where their arguments fit the
  constructors of the callee (`CtorsAt`) and return objects, or values that are not heap
  references at a type that is not a reference, calls with a class that meet `CallPremise`, the
  typing facts of its `let`s (`LetTyped`) and that its field sets store into objects that it
  allocated (`FieldSetsFresh`).
* `LetPremise`, `concreteLet`, `LetPremise.ofConcrete`: the premise of a `let` of a scalar, a box
  or a partial application, and the values that meet it for primitives with the concrete
  literals, boxing, unboxing and partial application and one byte order.
* `ArgsTyped`, `ArgsTyped.bind`: values that fit the types of a callee's parameters, and the
  objects that parameters of distinct names bound to them read where their records take tokens.
* `OwningCall.closedShaped`: `OwningCall.closedChecked` for a program whose bodies `finalShape`
  accepts at the checker's borrow flags from pending parameters that take tokens, with calls with a
  class only of functions that are no declaration of the program, at a precondition `pre` (so the
  primitive calls of functions without borrow flags or with a class need no `OwningCall`); it asks
  of every body run only that its calls of the functions with borrow flags and no class are at
  values that meet `pre` (at calls that meet `inv`), that it reads objects at its pending
  parameters, fits its `cases`, gets no heap reference at a parameter that is not a reference, and
  meets `Q`.
* `OwningCall.closedTyped`: `OwningCall.closedShaped` at a precondition that includes that the
  values fit the parameters' types of a callee that is a declaration of the program (`ArgsTyped`): a
  body run need not show that it reads objects at its pending parameters or gets no heap reference
  at a parameter that is not a reference (`ArgsTyped.bind`), only that its calls of the functions
  with borrow flags and no class are at values that meet the precondition and fit those types
  (at calls that meet `inv`).
* `FunLetsHold.value`, `evalLet_restrict`, `exec_restrict`: a run whose code and join point bodies
  apply (`fap`) only functions that meet a condition `S` is a run under the calls restricted to
  the functions that meet `S`.
* `CasesFit.restrict` (with `FunCasesFit.restrict`, `CasesCasesFit.restrict`,
  `AltsCasesFit.restrict`, `AltListCasesFit.restrict`, `AltCasesFit.restrict`): `CasesFit` under
  a model gives it under calls that answer only as the model does.
* `OwningCall.closedLeaf`: `OwningCall.closedTyped` for a program whose bodies apply no
  declaration of the program, at a precondition that holds at the other functions with borrow
  flags and no class: a body run need not show which calls it makes (`exec_restrict`,
  `CasesFit.restrict`).
* `CallsMeet` (with `CasesCallsMeet`, `AltsCallsMeet`, `AltListCallsMeet`, `AltCallsMeet`),
  `AltListCallsMeet.mem`, `CallsMeet.cases`, `exec_restrictCalls`: code without join points whose
  runs apply functions only at values and states that meet a condition `S`; a run of such code is
  a run under the calls restricted to `S`.
* `CallsMeet.mono` (with `CasesCallsMeet.mono`, `AltsCallsMeet.mono`, `AltListCallsMeet.mono`,
  `AltCallsMeet.mono`): `CallsMeet` at a condition gives it at every weaker one.
* `ArgsTyped.ofEvalArgs`: argument values fit the parameters' types when each argument evaluates
  only to values that fit its parameter's type.
* `ValueFits`, `kindFits`, `ValueFits.weaken`: a value that fits a type of a kind (`refType`),
  and the kinds whose values fit another kind: the same one, or a definite reference read as one
  that is not definite.
* `VarsTyped`, `ArgsTyped.vars`, `VarsTyped.evalArg`, `VarsTyped.write`, `VarsTyped.ofLocals`:
  variables that read values of their types; parameters bound to `ArgsTyped` values are such
  variables, they evaluate only to values that fit every type of a kind that `kindFits` accepts
  for theirs, and a write of a fresh variable at a value of its type keeps them, as does every
  state with the same locals.
* `VarsTyped.constructorAllocation`: a `let` of a fresh variable at a constructor of a type of
  an object kind keeps `VarsTyped` (a scalar constructor only at `tobj`).
* `argsKind`, `argsKind_typed`: a decidable check that each argument is a variable whose type
  has a kind that `kindFits` the kind of its parameter's type; at typed variables it gives
  `ArgsTyped`.
* `exec_restrictFit`: a run that meets `CallsMeet` and `CasesFit` is a run under the calls that
  meet the condition and fits its `cases` under them, as `OwningCall.closedTyped` asks of a body.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- The checker records of the parameters bound with `paramVar` are `paramState`. -/
theorem paramRecords_paramVar (params : List (Param .impure)) :
    paramRecords params (params.map paramVar) = paramState params := by
  have hzip : ∀ params : List (Param .impure), (params.map (·.fvarId)).zip (params.map paramVar) =
      params.map fun param => (param.fvarId, paramVar param) := by
    intro params
    induction params with
    | nil => rfl
    | cons param params ih => simp [ih]
  simp only [paramRecords, paramState, hzip, List.map_reverse]

/-- For every caller: from `Entry` of the caller's states for the tokens of the parameters
(`boundTokens (params.map paramVar) values`) in front of the tokens `kept`, binding the
parameters `params` to `values` in the fresh frame of the logical state (`Source.Model.enter`)
binds them in the fresh frame of the counted state, for every two primitive sets, and `Tracks`
holds for the checker's entry state `paramState params` with the frame `kept` and no reuse
cells, when the parameters have distinct names and every parameter whose type is not a reference
type gets a value that is persistent in the counted state. -/
theorem Tracks.enter {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {params : List (Param .impure)} {values kept : List Runtime.Value}
    {logical counted bound : Runtime.State}
    (hentry : Entry (boundTokens (params.map paramVar) values ++ kept) logical counted)
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values
      (Source.Model.enter logical) = some bound)
    (hscalar : ∀ param value, (param, value) ∈ params.zip values →
      refType param.type = none → counted.Persistent value) :
    ∃ countedBound, CertiLean.bindParams (model primitives') params values
        (Source.Model.enter counted) = some countedBound ∧
      Tracks byteOrder (paramState params) kept [] bound countedBound := by
  have hentry' : Entry (tokensOf (Source.Model.enter logical) [] ++
      (boundTokens (params.map paramVar) values ++ kept))
      (Source.Model.enter logical) (Source.Model.enter counted) :=
    ⟨⟨hentry.rel.erasure.enter, hentry.rel.next⟩, hentry.below, hentry.covers, hentry.live⟩
  obtain ⟨countedBound, hcounted, h⟩ :=
    Holds.bindParams (primitives' := primitives') (records := params.map paramVar)
      (Holds.of_entry hentry' List.nodup_nil) (List.length_map _) (fun _ hmem => by cases hmem)
      hnames hbind
  rw [List.append_nil, paramRecords_paramVar] at h
  refine ⟨countedBound, hcounted, h, ?_⟩
  have hbind' := (bindParams_ghostRC (rt := model primitives) params values _).symm.trans hbind
  have hlength := bindParams_length_eq_of_some hbind'
  obtain ⟨hheap, -⟩ := State.heap_next_of_bindParams hcounted
  intro entry hmem value hvalue
  rw [paramState, List.mem_map] at hmem
  obtain ⟨param, hparam, rfl⟩ := hmem
  obtain ⟨argument, hzip⟩ :=
    CertiLean.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq hlength
      (List.mem_reverse.mp hparam)
  have hsame : value = argument := Option.some.inj (hvalue.symm.trans
    (CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip hnames hbind' hzip))
  subst hsame
  refine ⟨fun hkind => ?_, fun origin index hfield => ?_, fun info hctor _ => ?_,
    fun origin slot hslot => ?_⟩
  · cases htype : refType param.type with
    | some definite =>
        rcases hkind with hkind | hkind <;>
          (simp only [paramVar, htype] at hkind; split at hkind <;> cases hkind)
    | none =>
        intro address haddress
        obtain ⟨object, hlookup, huncounted⟩ := hscalar param value hzip htype address haddress
        exact ⟨object, hheap ▸ hlookup, huncounted⟩
  · simp only [paramVar] at hfield
    split at hfield <;> cases hfield
  · simp only [paramVar] at hctor
    split at hctor <;> cases hctor
  · simp only [paramVar] at hslot
    split at hslot <;> cases hslot

/-- Returning to a related caller (`Source.Model.leave`: the caller's locals, the callee's heap
and `next`) keeps `Entry` of the callee's end states. -/
theorem Entry.leave {tokens : List Runtime.Value}
    {logical counted logicalEnd countedEnd : Runtime.State} (hrel : Rel logical counted)
    (hentry : Entry tokens logicalEnd countedEnd) :
    Entry tokens (Source.Model.leave logical logicalEnd) (Source.Model.leave counted countedEnd) :=
  ⟨⟨hrel.erasure.leave hentry.rel.erasure, hentry.rel.next⟩, hentry.below, hentry.covers,
    hentry.live⟩

/-- `Entry` keeps holding for a sublist of its tokens (`State.Covers` is a `≤` bound, so fewer
owners stay within the counts). -/
theorem Entry.of_sublist {tokens tokens' : List Runtime.Value} {logical counted : Runtime.State}
    (hsublist : tokens'.Sublist tokens) (h : Entry tokens logical counted) :
    Entry tokens' logical counted :=
  ⟨h.rel, h.below, ((h.covers.coversExcept []).of_count
      (ownedAddressCount_le_of_sublist hsublist)).covers_of_nil,
    fun address hmem => h.live address (hsublist.subset hmem)⟩

/-- `Entry` keeps holding when the tokens `added` in front are dropped. -/
theorem Entry.dropFront {added tokens : List Runtime.Value} {logical counted : Runtime.State}
    (h : Entry (added ++ tokens) logical counted) : Entry tokens logical counted :=
  h.of_sublist (List.sublist_append_right _ _)

/-- The tokens that the checker gives the parameters `params` bound to `values`
(`boundTokens (params.map paramVar) values`: one for each owned parameter of a reference type)
are a sublist of the values at the owned positions of the parameters' borrow flags. -/
theorem boundTokens_paramVar_sublist :
    ∀ (params : List (Param .impure)) (values : List Runtime.Value),
      (boundTokens (params.map paramVar) values).Sublist
        (((params.map (·.borrow)).zip values).filterMap fun entry =>
          if entry.1 then none else some entry.2)
  | [], _ => by simp [boundTokens]
  | _ :: _, [] => by simp [boundTokens]
  | param :: params, value :: values => by
      have ih := boundTokens_paramVar_sublist params values
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, boundTokens, paramVar]
      split <;> cases param.borrow <;>
        simp [Kind.tokens, ih, List.Sublist.cons]

/-- A callee run lifted with the token of its returned value (`LiftedOwned true kept`) returns
the same value in the counted run, and back in related callers `Entry` holds for that value in
front of the tokens `kept`. -/
theorem LiftedOwned.leave {primitives primitives' : Primitives} {kept : List Runtime.Value}
    {value : Runtime.Value} {logical counted logicalEnd : Runtime.State}
    {resultC : ExecResult (model primitives')} (hrel : Rel logical counted)
    (hlifted : LiftedOwned true kept
      (.returned value logicalEnd : ExecResult (ghostRC (model primitives))) resultC) :
    ∃ countedEnd, resultC = .returned value countedEnd ∧ ∃ added,
      Entry (added ++ value :: kept) (Source.Model.leave logical logicalEnd)
        (Source.Model.leave counted countedEnd) := by
  match resultC, hlifted with
  | .returned _ countedEnd, ⟨hvalue, added, hentry⟩ =>
      exact ⟨countedEnd, by rw [hvalue], added, hentry.leave hrel⟩

/-- Entering a callee (`Source.Model.enter`: no locals, the same heap) keeps `ObjectsPresent`. -/
theorem ObjectsPresent.enter {state : Runtime.State} (h : ObjectsPresent state) :
    ObjectsPresent (Source.Model.enter state) :=
  ⟨fun _ _ hread => by simp [Source.Model.enter, Runtime.State.read] at hread, h.fields⟩

/-- Back in the caller (`Source.Model.leave`: the caller's locals, the callee's heap),
`ObjectsPresent` holds when it holds at the callee's end and every object that a local of the
caller points to is still present there. -/
theorem ObjectsPresent.leave {caller final : Runtime.State} (h : ObjectsPresent final)
    (hlocals : ∀ fvarId address, caller.read fvarId = some (.heap address) →
      (final.heap address).isSome) :
    ObjectsPresent (Source.Model.leave caller final) :=
  ⟨hlocals, h.fields⟩

/-- `Tracks.enter` with presence: when the objects of the counted caller state keep their fields
and children present and the objects among the arguments `values` are present, the counted entry
state of the callee has its objects' fields and children present as well. -/
theorem Tracks.enter_present {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {params : List (Param .impure)} {values kept : List Runtime.Value}
    {logical counted bound : Runtime.State}
    (hentry : Entry (boundTokens (params.map paramVar) values ++ kept) logical counted)
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values
      (Source.Model.enter logical) = some bound)
    (hscalar : ∀ param value, (param, value) ∈ params.zip values →
      refType param.type = none → counted.Persistent value)
    (hpresent : ObjectsPresent counted) (hchildren : ChildrenPresent counted)
    (hvalues : ∀ value ∈ values, ∀ address, value = .heap address →
      (counted.heap address).isSome) :
    ∃ countedBound, CertiLean.bindParams (model primitives') params values
        (Source.Model.enter counted) = some countedBound ∧
      Tracks byteOrder (paramState params) kept [] bound countedBound ∧
      ObjectsPresent countedBound ∧ ChildrenPresent countedBound := by
  obtain ⟨countedBound, hcounted, h⟩ :=
    Tracks.enter (primitives' := primitives') (byteOrder := byteOrder) hentry hnames hbind hscalar
  exact ⟨countedBound, hcounted, h, hpresent.enter.bindParams hvalues hcounted,
    ChildrenPresent.bindParams (state := Source.Model.enter counted) hchildren hcounted⟩

/-- A callee run that grows its entry state, whose heap and `next` are the caller's (as after
`bindParams` in `Source.Model.enter`), grows the caller's state once it returns
(`Source.Model.leave`): the callee's locals do not count. -/
theorem _root_.CertiLean.Runtime.State.Grows.leave {caller entry final : Runtime.State}
    (hheap : entry.heap = caller.heap) (hnext : entry.next = caller.next)
    (h : entry.Grows final) : caller.Grows (Source.Model.leave caller final) := by
  obtain ⟨mid, hretains, hle, hsame⟩ := h
  refine ⟨{ mid with locals := caller.locals },
    ⟨rfl, hretains.next.trans hnext, fun address object' hlookup => ?_,
      fun address object hlookup hrefs => ?_⟩, hle, hsame⟩
  · rw [← hheap]
    exact hretains.objects address object' hlookup
  · rw [← hheap] at hlookup
    exact hretains.uncounted address object hlookup hrefs

/-- The ownership contract for the closed calls of the declarations `P` (`Source.closedCall`,
entered by `Model.enter` and left by `Model.leave`) at every function and argument list that meet a
precondition `pre` (for example that the values fit the types of the parameters), with every
condition `Q` on the logical calls (for example on their results): when every primitive call at
values that meet `pre` meets `OwningStep` at the owned arguments `owned f vs` and the borrowed
arguments `borrowed f vs` and meets `Q`, and every terminating run of the body of a declaration of
`P` at values that meet `pre`, under a call relation of closed calls whose calls meet `OwningStep`
and `Q` at values that meet `pre`, meets both at the caller, then every closed call at values that
meet `pre` meets `OwningCall` and `Q` (`Source.closedCall_induction`). The premise on the bodies is
the part a lift of the callee bodies discharges; at `pre := fun _ _ => True` the calls at all
values. The calls are those whose function, values and caller state meet a condition `inv` (for
example that every object field of the caller's heap is an object, or that the values have the
layouts of the parameters' types in the caller state): the body runs need meet both only at such
calls, under calls that meet both when they meet `inv`; at `inv := fun _ _ _ => True` the calls from
all states. -/
theorem OwningStep.closedCall {primitives primitives' : Primitives} {P : List (Decl .impure)}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P primitives.call Source.Model.enter
          Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values → inv function values state →
        OwningStep primitives' function values (owned function values) (borrowed function values)
          state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ∀ state entry result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some entry →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty entry body
          (.returned result final) →
        OwningStep primitives' d.name values (owned d.name values) (borrowed d.name values) state
          (Source.Model.leave state final) result ∧
        Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      primitives' function values (owned function values) (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P
        primitives.call Source.Model.enter Source.Model.leave function values state state' result →
      Q function values state state' result :=
  have hT := fun state state' result
      (hcall : Source.closedCall (rt := ghostRC (model primitives)) P primitives.call
        Source.Model.enter Source.Model.leave function values state state' result) =>
    Source.closedCall_induction
      (T := fun function values state state' result => pre function values →
        inv function values state →
        OwningStep primitives' function values (owned function values) (borrowed function values)
          state state' result ∧ Q function values state state' result)
      (fun function values _ _ _ hstep hpre _ =>
        ⟨hprim function values hpre _ _ _ hstep, hprimQ function values _ _ _ hpre hstep⟩)
      (fun R hsub hR d hd body hval values _ _ _ _ hbind hexec hpre hinv =>
        hbody R hsub hR d hd body hval values hpre _ _ _ _ hinv hbind hexec) hcall hpre
  ⟨fun state state' result hcall => (hT state state' result hcall.2 hcall.1).1,
    fun state state' result hinv hcall => (hT state state' result hcall hinv).2⟩

/-- The ownership contract of one callee body, for every callee and every caller: when every run
of the body from a counted entry state for which `Tracks` and `Backed` hold for the checker's
entry state `paramState params` (with the caller's kept tokens `kept` as frame) and whose objects
have their children present lifts with the token of the result (`LiftedOwned true kept`, as
`Tracks.lift_finalTree` gives for a body without jumps), grows the entry state and keeps the
children present, the call that binds `params` to `values` in a fresh frame
(`Source.Model.enter`), runs the body and returns (`Source.Model.leave`) meets `OwningStep` at
the values of the owned parameters and at those of the borrowed ones. The other premises: the
parameters have distinct names, a parameter whose type is not a reference type gets no heap
value, and the counted call `primitives'.call` holds of every
counted run of the body. -/
theorem OwningStep.ofLift {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {function : Name} {params : List (Param .impure)} {body : Code .impure}
    {values : List Runtime.Value} {logical bound final : Runtime.State} {result : Runtime.Value}
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values
      (Source.Model.enter logical) = some bound)
    (hscalar : ∀ param value, (param, value) ∈ params.zip values → refType param.type = none →
      ∀ address, value ≠ .heap address)
    (hlift : ∀ (kept : List Runtime.Value) (countedEntry : Runtime.State),
      Tracks byteOrder (paramState params) kept [] bound countedEntry →
      Backed (paramState params) kept bound countedEntry → ChildrenPresent countedEntry →
      ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) .empty countedEntry body
          resultC ∧
        LiftedOwned true kept (.returned result final : ExecResult (ghostRC (model primitives)))
          resultC ∧
        ∀ countedFinal, resultC = .returned result countedFinal →
          countedEntry.Grows countedFinal ∧ ChildrenPresent countedFinal)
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
      logical (Source.Model.leave logical final) result := by
  refine ⟨rfl, fun kept counted hrel hbelow hchildren hcovers hlive _ hborrowed => ?_⟩
  have hentry : Entry (boundTokens (params.map paramVar) values ++ kept) logical counted :=
    (Entry.mk hrel hbelow hcovers hlive).of_sublist
      ((boundTokens_paramVar_sublist params values).append_right kept)
  obtain ⟨countedEntry, hbindC, htracks⟩ :=
    Tracks.enter (primitives' := primitives') (byteOrder := byteOrder) hentry hnames hbind
      (by
        intro param value hzip htype address haddress
        exact absurd haddress (hscalar param value hzip htype address))
  obtain ⟨hheapE, hnextE⟩ := State.heap_next_of_bindParams hbindC
  have hbind' := (bindParams_ghostRC (rt := model primitives) params values _).symm.trans hbind
  have hlength := bindParams_length_eq_of_some hbind'
  have hbacked : Backed (paramState params) kept bound countedEntry := by
    intro var hmem value hvalue
    rw [paramState, List.mem_map] at hmem
    obtain ⟨param, hparam, rfl⟩ := hmem
    obtain ⟨argument, hzip⟩ :=
      CertiLean.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq hlength
        (List.mem_reverse.mp hparam)
    have hsame : value = argument := Option.some.inj (hvalue.symm.trans
      (CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip hnames hbind' hzip))
    subst hsame
    simp only [paramVar]
    split
    · split
      · next hborrow =>
          exact Or.inl ((hborrowed value
            (List.mem_filterMap.mpr ⟨_, hzip, by simp [hborrow]⟩)).keep
              (Keeps.of_heap hheapE hnextE))
      · trivial
    · trivial
  obtain ⟨resultC, hrun, hlifted, hend⟩ := hlift kept countedEntry htracks hbacked
    (ChildrenPresent.bindParams (state := Source.Model.enter counted) hchildren hbindC)
  obtain ⟨countedFinal, rfl, added, hentryF⟩ := LiftedOwned.leave hrel hlifted
  obtain ⟨hgrows, hchildrenF⟩ := hend countedFinal rfl
  have hentryR := hentryF.dropFront
  exact ⟨Source.Model.leave counted countedFinal,
    hcall counted countedEntry countedFinal hbindC hrun, State.Grows.leave hheapE hnextE hgrows,
    hentryR.rel, hentryR.below, hentryR.covers, hentryR.live, hchildrenF⟩

/-- No record of `paramState params` is a flag (`Kind.flag`, the flag parameter of a `resetjp`):
`paramVar` gives a parameter of a reference type an owned or a borrowed kind and every other
parameter the kind `scalar`. -/
theorem paramState_flag (params : List (Param .impure)) :
    ∀ entry ∈ paramState params, (entry.2.kind == .flag) = false := by
  intro entry hentry
  simp only [paramState, List.mem_map, List.mem_reverse] at hentry
  obtain ⟨param, -, rfl⟩ := hentry
  unfold paramVar
  cases refType param.type with
  | none => rfl
  | some definite => cases param.borrow <;> rfl

/-- `OwningStep.ofLift` with the body lift of `Tracks.lift_finalTree`: for every callee whose body
is a `FinalTree` without jumps whose field sets store into objects that it allocated
(`FieldSetsFresh []`) that the checker accepts from a start state `start` of its parameters
(`StartsFrom`: `paramState params`, the default, or the records with constructors assumed of the
parameters whose values point to cells of them, `assumedState`), every caller and every logical
run of the body from the bound entry state that returns `result`, the call meets `OwningStep` at
the values of the owned and of the borrowed parameters. The premises on the body are those of
`Tracks.lift_finalTree` at the entry state (typed lets with persistent results, fitting cases,
the parameter names among `names`, the pending variables `vars` taking tokens and reading
objects, each a heap reference or a tagged scalar whose entry is not definite; no parameter is a
flag, `paramState_flag`), stated at `paramState params`: the assumed constructors change none of
them (`keys_assume`, `takesTokenAt_assume`, `get?_assume_definite`, `noFlags_assume`); the others
are those of `OwningStep.ofLift`. The tree may ask the contract of a call only at argument values
that are cells of the constructors `fits` of the callee (`CtorsAt`) when these follow from the
constructors that the checker checks at the calls (`hfits`; it holds by `ctorsAt_nil` at `fits =
fun _ => []`, the default, and as the identity at the constructors of `ctx.calls`). -/
theorem OwningStep.ofTree {primitives primitives' : Primitives}
    {signs : Name → Option (List Bool)} {fits : Name → List (Option CtorInfo)} {names : List Name}
    {vars : List FVarId} {function : Name} {params : List (Param .impure)} {body : Code .impure}
    {values : List Runtime.Value} {logical bound final : Runtime.State} {result : Runtime.Value}
    {fuel : Nat} {ctx : Ctx} {start : Ownership.State} {out : Out}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (htree : FinalTree primitives primitives' signs fits false names vars body)
    (hno : FieldSetsFresh [] body)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (hcheck : checkCodeWithFuel fuel ctx start body = .ok out)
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
      primitives'.call function values counted (Source.Model.leave counted countedFinal) result)
    (hstart : StartsFrom params bound start := by exact startsFrom_paramState _ _)
    (hfits : ∀ function now values, CtorsAt ((ctx.calls.lookup function).getD []) now values →
      CtorsAt (fits function) now values := by exact fun _ _ _ _ => ctorsAt_nil _ _) :
    OwningStep primitives' function values
      (((params.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
      ((params.zip values).filterMap fun entry => if entry.1.borrow then some entry.2 else none)
      logical (Source.Model.leave logical final) result := by
  obtain ⟨ctors, rfl, hctors⟩ := hstart
  have hparams' : ∀ entry ∈ assumedState params ctors, entry.1.name ∈ names := by
    intro entry hmem
    unfold assumedState at hmem
    obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
    exact hparams entry' hmem'
  have htakes' : ∀ x ∈ vars, takesTokenAt (assumedState params ctors) x = true := by
    intro x hx
    rw [assumedState, takesTokenAt_assume]
    exact htakes x hx
  have hvars' : ∀ x ∈ vars, ∃ value, bound.read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload →
        ((assumedState params ctors).get? x).any (!·.definite) := by
    intro x hx
    rw [assumedState, get?_assume_definite]
    exact hvars x hx
  exact OwningStep.ofLift (byteOrder := primitives.byteOrder) hnames hbind hscalar
    (fun _ _ htracks hbacked hchildren =>
      (Tracks.lift_finalTree (objects := fun _ => []) (owned := false) (grows := false) htree
        (fun h => nomatch h.1) hsigns hfits
        (fun h => nomatch h) hexec
        htyped hfit (htracks.assumedState (hctors.of_rel htracks.rel)) hcheck hparams'
        (NoSwitch.of_noFlags (noFlags_assume (paramState_flag params) _)) htakes' hvars'
        (fun h => nomatch h.1) (hbacked.assume _)
        hchildren).imp fun _ h => ⟨h.1, h.2.1, fun _ hfinal =>
          h.2.2 (.inl rfl) hno htracks.below (State.Grows.refl _) (fun _ hx => nomatch hx) _ _
            hfinal⟩)
    hcall

/-- `OwningStep` asks of the counted primitives only their calls: it passes to primitives with
more calls. -/
theorem OwningStep.mono {primitives₁ primitives₂ : Primitives}
    (hcall : ∀ function values counted counted' result,
      primitives₁.call function values counted counted' result →
      primitives₂.call function values counted counted' result)
    {function : Name} {values owned borrowed : List Runtime.Value}
    {logical logical' : Runtime.State} {result : Runtime.Value}
    (h : OwningStep primitives₁ function values owned borrowed logical logical' result) :
    OwningStep primitives₂ function values owned borrowed logical logical' result :=
  ⟨h.1, fun kept counted hrel hbelow hchildren hcovers hlive hvalues hborrowed =>
    (h.2 kept counted hrel hbelow hchildren hcovers hlive hvalues hborrowed).imp
      fun _ hstep => ⟨hcall _ _ _ _ _ hstep.1, hstep.2⟩⟩

/-- The counted primitives `primitives'` with their calls closed over the declarations `P`
(`Source.closedCall` in the counted model with the concrete reference effects). -/
def closedCounted (P : List (Decl .impure)) (primitives' : Primitives) : Primitives :=
  { primitives' with
    call := Source.closedCall (rt := model primitives'.withConcreteReferenceEffects) P
      primitives'.call Source.Model.enter Source.Model.leave }

/-- Every counted run of a body of `P` that returns, from the parameters bound in a fresh frame,
is a call of `closedCounted P primitives'`. -/
theorem closedCounted_body {P : List (Decl .impure)} {primitives' : Primitives}
    {d : Decl .impure} (hd : d ∈ P) {body : Code .impure} (hval : d.value = .code body)
    {values : List Runtime.Value} {counted countedEntry countedFinal : Runtime.State}
    {result : Runtime.Value}
    (hbind : CertiLean.bindParams (model (closedCounted P primitives')) d.params.toList values
      (Source.Model.enter counted) = some countedEntry)
    (hrun : Exec (model (closedCounted P primitives').withConcreteReferenceEffects) .empty
      countedEntry body (.returned result countedFinal)) :
    (closedCounted P primitives').call d.name values counted
      (Source.Model.leave counted countedFinal) result :=
  Source.closedCall_body (rt := model primitives'.withConcreteReferenceEffects) hd hval
    ((bindParams_model primitives'.withConcreteReferenceEffects (closedCounted P primitives') _ _
      _).trans hbind) hrun

/-- The contract that `FinalTree.owningCall` asks of a call of `function` with the borrow flags
`flags`, from calls `R` of `function` that meet `OwningStep` at the owned and the borrowed arguments
`owned` and `borrowed` (the step hypothesis of `OwningStep.closedCall` and `OwningCall.closedTree`,
at `function`) when the owned and the borrowed arguments of `function` are the values whose flag is
`false` and `true`: for every state and argument list, the call meets `OwningCall` at the values of
the arguments at the owned and at the borrowed positions of `flags`. -/
theorem OwningCall.ofFlags {primitives primitives' : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value} {function : Name}
    {flags : List Bool}
    (hR : ∀ values state state' result, R function values state state' result →
      OwningStep primitives' function values (owned function values) (borrowed function values)
        state state' result)
    (howned : ∀ values, owned function values =
      (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ values, borrowed function values =
      (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    {args : List (Arg .impure)} (state : Runtime.State)
    (values ownedValues borrowedValues : List Runtime.Value)
    (hvalues : EvalArgs (Runtime.model { primitives with call := R }) state args values)
    (hownedValues : EvalArgs (Runtime.model { primitives with call := R }) state
      (callOwnedArgs flags args) ownedValues)
    (hborrowedValues : EvalArgs (Runtime.model { primitives with call := R }) state
      (callOwnedArgs (flags.map (!·)) args) borrowedValues) :
    OwningCall { primitives with call := R } primitives' function values ownedValues
      borrowedValues := by
  obtain rfl : ownedValues = owned function values :=
    (evalArgs_callOwnedArgs_eq hvalues hownedValues).trans (howned values).symm
  obtain rfl : borrowedValues = borrowed function values :=
    (evalArgs_callBorrowedArgs_eq hvalues hborrowedValues).trans (hborrowed values).symm
  exact fun _ _ _ hstep => hR _ _ _ _ hstep

/-- The ownership contract of every call of a program: for every list of declarations `P`, every
precondition `pre` on the arguments and every condition `Q` on the logical calls (for example
that each returns an object, the condition that a `FinalTree.owningCall` of the trees asks of the
results of its calls), the closed calls of `P` over the primitive calls of `primitives`
(`Source.closedCall`) at values that meet `pre` meet `OwningCall` against the counted calls
closed over `P` (`closedCounted P primitives'`), and `Q`, when
* the primitive calls at values that meet `pre` meet `OwningCall` against `primitives'`, and `Q`;
* the owned and the borrowed arguments of a call of a declaration of `P` are the values of its
  owned and of its borrowed parameters;
* for every call relation `R` of closed calls whose calls at values that meet `pre` meet
  `OwningStep` and `Q`, every run of a body of `P` under `R` at values that meet `pre` that
  returns, from its parameters bound in a fresh frame, is a run under a call relation `R'` (`R`
  itself, or `R` restricted to the calls that the body makes) that meets the premises of
  `OwningStep.ofTree` (a `FinalTree` without jumps under the calls `R'`, whose field sets store
  into objects that it allocated, accepted by the checker from a start state of its parameters,
  `StartsFrom`, e.g. `paramState`) and `Q` at its caller; the tree may ask the contract of a call
  only at argument values that are cells of the constructors `fits` of the callee (`CtorsAt`)
  when these follow from the constructors that the checker checks at the calls (always at `fits =
  fun _ => []`).
The calls are those that meet a condition `inv` of the function, the values and the caller state,
as in `OwningStep.closedCall`: the body runs need the premises only at such calls, under calls that
meet `OwningStep` and `Q` when they meet `inv`. The proof is `OwningStep.closedCall` with
`OwningStep.ofTree` at each body, whose counted calls are `closedCounted_body`; the counted run does
not depend on `R'`. -/
theorem OwningCall.closedTree {primitives primitives' : Primitives} {P : List (Decl .impure)}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop} {fits : Name → List (Option CtorInfo)}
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
          (start : Ownership.State) (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          FinalTree { primitives with call := R' } (closedCounted P primitives') signs fits false
            names vars body ∧ FieldSetsFresh [] body ∧
          (∀ function flags, signs function = some flags → signature ctx function = some flags) ∧
          (∀ function now values, CtorsAt ((ctx.calls.lookup function).getD []) now values →
            CtorsAt (fits function) now values) ∧
          checkCodeWithFuel fuel ctx start body = .ok out ∧ StartsFrom d.params.toList bound start ∧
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
  OwningStep.closedCall
    (fun function values hpre _ _ _ hstep => (hprim function values hpre _ _ _ hstep).mono
      fun _ _ _ _ _ hcall => Source.closedCall_prim hcall)
    hprimQ
    (fun R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec => by
      obtain ⟨R', signs, names, vars, fuel, ctx, out, start, jumps, hrun, htree, hno, hsigns,
        hfits, hcheck, hstart, hparams, htakes, hvars, htyped, hfit, hnames, hscalar, hQ⟩ :=
        hbody R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec
      rw [(hdecl d hd values).1, (hdecl d hd values).2]
      exact ⟨OwningStep.ofTree (primitives := { primitives with call := R' }) htree hno hsigns
        hcheck hparams htakes hvars htyped hfit hrun hnames
        ((bindParams_ghostRC (rt := model { primitives with call := R' }) _ _ _).trans
          ((bindParams_model { primitives with call := R' } primitives _ _ _).trans
            ((bindParams_ghostRC (rt := model primitives) _ _ _).symm.trans hbind)))
        hscalar (fun _ _ _ hbindC hrun => closedCounted_body hd hval hbindC hrun) hstart hfits,
        hQ⟩)
    function values hpre

/-- The checker's acceptance of a program (`Ownership.check`) gives, for every declaration of the
program with a body, the walk over the body from the records of its parameters (`walkDecl`:
`paramState`, the fuel `codeFuel body + 1`, the join point entries of the witness) that
accepts it: `check_body_assumed` with no assumed constructors. -/
theorem check_body {P : Source.Program} {W : Witness} (hcheck : Ownership.check P W = true)
    {d : Decl .impure} (hd : d ∈ P.decls) {body : Code .impure} (hval : d.value = .code body) :
    ∃ out, checkCodeWithFuel (codeFuel body + 1)
      { program := P, witness := W, entries := (W.joins.lookup d.name).getD [] }
      (paramState d.params.toList) body = .ok out := by
  simpa only [List.lookup_nil, Option.getD_none, assumedState_nil] using
    check_body_assumed hcheck hd hval

/-- `OwningCall.closedTree` for a program that the checker accepts (`Ownership.check P W`): the
closed calls of the declarations of `P` at values that meet a precondition `pre` meet `OwningCall`
against the counted calls closed over them, and the condition `Q`, when the primitive calls at such
values do, the owned and the borrowed arguments of a declaration are those of its parameters, its
parameters have distinct names, and every body run at such values under closed calls that meet
`OwningStep` and `Q` at such values is a run under some calls `R'` under which the body is a
`FinalTree` without jumps, at the borrow flags of the checker (`signature`), whose field sets store
into objects that it allocated, whose premises of `OwningStep.ofTree` hold and that meets `Q` at its
caller. The calls are those that meet a condition `inv` of the function, the values and the caller
state, as in `OwningCall.closedTree`. The checker may be given constructors of the parameters
(`Ownership.check P W ctors`; `check P W` is given none); then at every such call the values bound
to the parameters point to cells of these constructors (`hctors`, `AssumedCtors`, which holds
when none is given, the default). It may also check constructors at the calls of the bodies
(`calls`, any; none by default); then the trees may ask the contract of a call only at argument
values that are cells of the constructors `fits` of the callee (`CtorsAt`) when these follow from
those that it checks (`hfits`, which holds at `fits = fun _ => []`, the default, and at `fits =
fun f => (calls.lookup f).getD []`). The checker's runs over the bodies are
`check_body_assumed`. -/
theorem OwningCall.closedChecked {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {ctors calls : List (Name × List (Option CtorInfo))}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop} {fits : Name → List (Option CtorInfo)}
    (hcheck : Ownership.check P W ctors calls = true)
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
            (signature { program := P, witness := W, entries := [] }) fits false names vars body ∧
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
    (function : Name) (values : List Runtime.Value) (hpre : pre function values)
    (hctors : ∀ d ∈ P.decls, ∀ values state bound, pre d.name values → inv d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      AssumedCtors d.params.toList ((ctors.lookup d.name).getD []) bound bound := by
      intros; exact AssumedCtors.lookup_nil _ _ _ _)
    (hfits : ∀ function now values, CtorsAt ((calls.lookup function).getD []) now values →
      CtorsAt (fits function) now values := by exact fun _ _ _ _ => ctorsAt_nil _ _) :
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
  OwningCall.closedTree hprim hprimQ hdecl
    (fun R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec => by
      obtain ⟨R', names, vars, jumps, hexec', htree, hno, hparams, htakes, hvars, htyped, hfit,
        hscalar, hQ⟩ :=
        hbody R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec
      obtain ⟨out, hrun⟩ := check_body_assumed hcheck hd hval
      exact ⟨R', _, names, vars, codeFuel body + 1,
        { program := P, witness := W, entries := (W.joins.lookup d.name).getD [], calls },
        out, _, jumps,
        hexec', htree, hno, fun _ _ h => h, hfits, hrun,
        ⟨_, rfl, hctors d hd values state bound hpre hinv hbind⟩, hparams, htakes,
        hvars, htyped, hfit, hnames d hd, hscalar, hQ⟩)
    function values hpre

/-- The owned and the borrowed arguments picked by borrow flags `flagsOf` (the values at the
`false` and at the `true` flags of `flagsOf function`) meet the premise `hdecl` of
`OwningCall.closedTree` for every list of declarations `P` whose every declaration has as flags
the borrow flags of its parameters. -/
theorem declArgs_ofFlags {P : List (Decl .impure)} {flagsOf : Name → List Bool}
    (hflags : ∀ d ∈ P, flagsOf d.name = d.params.toList.map (·.borrow)) :
    ∀ d ∈ P, ∀ values : List Runtime.Value,
      (((flagsOf d.name).zip values).filterMap fun entry =>
          if entry.1 then none else some entry.2) =
        ((d.params.toList.map (·.borrow)).zip values).filterMap
          (fun entry => if entry.1 then none else some entry.2) ∧
      (((flagsOf d.name).zip values).filterMap fun entry =>
          if entry.1 then some entry.2 else none) =
        (d.params.toList.zip values).filterMap
          (fun entry => if entry.1.borrow then some entry.2 else none) := by
  intro d hd values
  rw [hflags d hd, List.zip_map_left]
  exact ⟨rfl, List.filterMap_map⟩

/-- The variables that the `dec`s of `code` before its `return` or `unreachable` decrement, when
`code` is such a leaf: each `dec` once, not persistent and without an object count (`Final`). -/
def finalDecs : Code .impure → Option (List FVarId)
  | .return _ => some []
  | .unreach _ => some []
  | .dec x n _ persistent objs? next _ =>
      if n = 1 ∧ persistent = false ∧ objs? = none then (finalDecs next).map (x :: ·) else none
  | _ => none

/-- A leaf that `finalDecs` reads is `Final` at the variables it decrements. -/
theorem finalDecs_final : ∀ {code : Code .impure} {pending : List FVarId},
    finalDecs code = some pending → Final pending code
  | .return _, _, h => by
      cases h
      exact .return _ _
  | .unreach _, _, h => by
      cases h
      exact .unreach _ _
  | .dec x n check persistent objs? next _, pending, h => by
      rw [finalDecs] at h
      split at h
      · rename_i hshape
        obtain ⟨rfl, rfl, rfl⟩ := hshape
        cases hnext : finalDecs next with
        | none => simp [hnext] at h
        | some rest =>
            simp only [hnext, Option.map_some, Option.some.injEq] at h
            subst h
            exact .decrement (finalDecs_final hnext)
      · cases h
  | .let .., _, h | .fun .., _, h | .jp .., _, h | .jmp .., _, h | .cases .., _, h
  | .oset .., _, h | .uset .., _, h | .sset .., _, h | .setTag .., _, h | .inc .., _, h
  | .del .., _, h => by simp [finalDecs] at h

/-- `LetPremise primitives primitives' value`: the premise of `FinalTree` at a `let` of `value`,
for a value that is not a projection of an object or `USize` field, a constructor or a call: the
same byte order of both primitive sets at a scalar projection, the concrete boxing at a box
(`ConcreteBox`), a concrete partial application at one (`ConcretePap`) and `ScalarValue` at every
other value. -/
def LetPremise (primitives primitives' : Primitives) : LetValue .impure → Prop
  | .sproj .. => primitives'.byteOrder = primitives.byteOrder
  | .box .. => ConcreteBox primitives primitives'
  | .pap .. => ∃ globals, ConcretePap globals primitives primitives'
  | value => ScalarValue primitives primitives' value

/-- `◾`, a literal other than a string and a natural from `smallNatBound limits` on, a scalar
projection, an unboxing, a box and a partial application: the `let` values that meet `LetPremise`
for primitives with the concrete literals of `limits`, the concrete boxing, unboxing and partial
application and one byte order (`LetPremise.ofConcrete`). -/
def concreteLet (limits : RuntimeLimits) : LetValue .impure → Bool
  | .erased => true
  | .sproj .. => true
  | .box .. => true
  | .pap .. => true
  | .lit (.nat value) => decide (value < smallNatBound limits)
  | .lit (.str _) => false
  | .lit _ => true
  | .unbox _ => true
  | _ => false

/-- A value that `concreteLet limits` accepts meets `LetPremise` for primitives whose literals
refine `LiteralEvaluation limits` (`LiteralRefinement`), counted ones that evaluate literals so,
the concrete unboxing (`ConcreteUnbox`), boxing (`ConcreteBox`) and partial application
(`ConcretePap`) and one byte order. -/
theorem LetPremise.ofConcrete {primitives primitives' : Primitives} {limits : RuntimeLimits}
    {globals : GlobalInfo} (hliteral : LiteralRefinement primitives limits)
    (hcounted : primitives'.literal = LiteralEvaluation limits)
    (hunbox : ConcreteUnbox primitives primitives') (hbox : ConcreteBox primitives primitives')
    (hpap : ConcretePap globals primitives primitives')
    (horder : primitives'.byteOrder = primitives.byteOrder) {value : LetValue .impure}
    (h : concreteLet limits value = true) : LetPremise primitives primitives' value := by
  cases value with
  | erased => exact ScalarValue.erased
  | lit lit =>
      exact ScalarValue.literal (scalarLiteral_of_evaluation hliteral hcounted
        (fun text hlit => by subst hlit; simp [concreteLet] at h)
        (fun value hlit => by subst hlit; simpa [concreteLet] using h))
  | unbox object => exact ScalarValue.unbox hunbox
  | sproj index offset object => exact horder
  | box type object => exact hbox
  | pap function args => exact ⟨globals, hpap⟩
  | _ => simp [concreteLet] at h

/-- The classes of calls that a tree takes without the callee's ownership contract
(`FinalTree.call`, `allocatingCall`, `sharingCall`, `taggedCall`), each with its premise
`CallPremise`. -/
inductive CallClass where
  /-- A call without a change of state whose counted result is persistent (`FinalTree.call` of a
  constant or at a type that is not a reference). -/
  | persistent
  /-- A borrowed `Array` access at a reference type (`FinalTree.call` with `DerivedCall`). -/
  | derived
  /-- A call that allocates a new object without children (`FinalTree.allocatingCall`). -/
  | allocating
  /-- A call that returns an object of the heap with one more reference
  (`FinalTree.sharingCall`). -/
  | sharing
  /-- A call without a change of state that never returns a heap reference, at a reference type
  (`FinalTree.taggedCall`). -/
  | tagged
  deriving DecidableEq

/-- `CallClass.fits kind function args type`: the static side conditions of the tree node of
`let x : type := function args` of the class `kind`: for `persistent`, no arguments or a type that
is not a reference, and not a borrowed `Array` access; for `derived`, a borrowed `Array` access
with arguments at a reference type; for the other classes, arguments, not a borrowed `Array`
access, at a reference type. -/
def CallClass.fits : CallClass → Name → Array (Arg .impure) → Expr → Bool
  | .persistent, function, args, type =>
      (args.isEmpty || refType type == none) && (derivedParents function).isNone
  | .derived, function, args, type =>
      !args.isEmpty && (derivedParents function).isSome && (refType type).isSome
  | _, function, args, type =>
      !args.isEmpty && (derivedParents function).isNone && (refType type).isSome

/-- The classes whose result joins the tree's variables that hold objects: a new object
(`allocating`) and an object with one more reference (`sharing`). -/
def CallClass.joins : CallClass → Bool
  | .allocating | .sharing => true
  | .persistent | .derived | .tagged => false

/-- `CallPremise primitives primitives' function kind`: the premise of the tree node of a call of
`function` of the class `kind` at every list of values: `ConcreteCall` with a persistent counted
result (`persistent`), `ConcreteCall` with `DerivedCall` at the positions of `derivedParents`
(`derived`), `AllocatingCall` (`allocating`), `SharingCall` (`sharing`), and `ConcreteCall` with
logical results that are not heap references (`tagged`). -/
def CallPremise (primitives primitives' : Primitives) (function : Name) : CallClass → Prop
  | .persistent => ∀ values, ConcreteCall primitives primitives' function values ∧
      ∀ before after value, primitives'.call function values before after value →
        after.Persistent value
  | .derived => ∀ values, ConcreteCall primitives primitives' function values ∧
      ∀ positions, derivedParents function = some positions →
        DerivedCall primitives function positions values
  | .allocating => ∀ values, AllocatingCall primitives primitives' function values
  | .sharing => ∀ values, SharingCall primitives primitives' function values
  | .tagged => ∀ values, ConcreteCall primitives primitives' function values ∧
      ∀ logical logical' result, primitives.call function values logical logical' result →
        ∀ address, result ≠ .heap address

/-- `CallPremise` reads only the calls of `function`: it passes to primitive sets `other` whose
calls of `function` are among those of `primitives` and `other'` whose calls of `function` are
those of `primitives'`. -/
theorem CallPremise.mono {primitives primitives' other other' : Primitives} {function : Name}
    {kind : CallClass} (h : CallPremise primitives primitives' function kind)
    (hcall : ∀ values state state' result, other.call function values state state' result →
      primitives.call function values state state' result)
    (hcounted : ∀ values state state' result,
      other'.call function values state state' result ↔
        primitives'.call function values state state' result) :
    CallPremise other other' function kind := by
  have hconcrete : ∀ values, ConcreteCall primitives primitives' function values →
      ConcreteCall other other' function values :=
    fun values hc logical logical' result hrun =>
      (hc logical logical' result (hcall _ _ _ _ hrun)).imp id fun h counted hrel hargs =>
        (h counted hrel hargs).imp id (hcounted _ _ _ _).mpr
  cases kind with
  | persistent =>
      exact fun values => ⟨hconcrete values (h values).1, fun before after value hrun =>
        (h values).2 before after value ((hcounted _ _ _ _).mp hrun)⟩
  | derived =>
      exact fun values => ⟨hconcrete values (h values).1, fun positions hpos logical logical'
        result hrun => (h values).2 positions hpos logical logical' result (hcall _ _ _ _ hrun)⟩
  | allocating =>
      exact fun values logical logical' result hrun =>
        (h values logical logical' result (hcall _ _ _ _ hrun)).imp fun _ h =>
          h.imp id (And.imp id (And.imp id (And.imp id fun h counted =>
            (hcounted _ _ _ _).mpr (h counted))))
  | sharing =>
      exact fun values logical logical' result hrun =>
        (h values logical logical' result (hcall _ _ _ _ hrun)).imp id fun ⟨address, heq, h⟩ =>
          ⟨address, heq, fun counted hrel hchildren hpresent =>
            (h counted hrel hchildren hpresent).imp id fun h counted' hinc =>
              (hcounted _ _ _ _).mpr (h counted' hinc)⟩
  | tagged =>
      exact fun values => ⟨hconcrete values (h values).1, fun logical logical' result hrun =>
        (h values).2 logical logical' result (hcall _ _ _ _ hrun)⟩

/-- `finalShape signs scalar tagged lets calls jumps fuel names vars fresh code`: within `fuel`
nested nodes, `code` is a tree of `let x := y.i` at a reference type, `let x := uproj[i] y` and
`let x := v` for a value `v` with `lets v` at a type that is not a reference, `let x := box y` with
`lets` at a reference type, `let x := pap f args` with `lets` and variable arguments in `vars`,
`let x := c args` with one argument per field, of a constructor without fields or at a reference
type with variable arguments in `vars`, `let x : type := f args` of a function `f` with a class
`calls f = some kind` whose side conditions `kind.fits f args type` hold (then `x` joins `vars` when
`kind.joins`), `let x := f args` of a function `f` without a class with borrow flags in `signs`,
with arguments, not a borrowed `Array` access, at a type that is not a reference when `scalar f` and
otherwise at a reference type (then `x` joins `vars`), `tobj` when `tagged f`, `inc` of a variable
of `vars` that is not persistent, `uset x[i] := y` and `sset x[i, o] := y` of a variable `x` of
`fresh`, which holds the variables of the `let`s of reference constructors since the last call
(`freshAfter`), `sset` only when `lets` picks the scalar projection of its slot
(`lets (.sproj i o x)`, whose premise is the byte order), and `cases`, whose leaves are `dec`s of
variables of `vars` before a `return` or `unreachable` (`finalDecs`) and, when `jumps = true`,
jumps `jmp k args`; no `let` binds a name of `names`. It decides the nodes of `FinalTree` (with
jumps when `jumps = true`, without a `jp`) whose premises `FinalTree.ofShape` asks
once for all nodes (the owning calls, the calls with a class and the values with `lets`), the typing
facts of their `let`s and that the field sets store into variables of `fresh` and objects that the
body allocated (`finalShape_typed`). -/
def finalShape (signs : Name → Option (List Bool)) (scalar tagged : Name → Bool)
    (lets : LetValue .impure → Bool) (calls : Name → Option CallClass) (jumps : Bool) :
    Nat → List Name → List FVarId → List FVarId → Code .impure → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, names, vars, fresh, code =>
    match finalDecs code with
    | some pending => pending.all (vars.contains ·)
    | none =>
      match code with
      | .let decl next =>
          !names.contains decl.fvarId.name &&
            match decl.value with
            | .oproj .. =>
                (refType decl.type).isSome &&
                  finalShape signs scalar tagged lets calls jumps fuel (decl.fvarId.name :: names)
                    vars (freshAfter decl fresh) next
            | .uproj .. =>
                refType decl.type == none &&
                  finalShape signs scalar tagged lets calls jumps fuel (decl.fvarId.name :: names)
                    vars (freshAfter decl fresh) next
            | .ctor info args =>
                args.size == info.size &&
                if info.isRef then
                  (refType decl.type).isSome &&
                    args.toList.all (fun arg => match arg with
                      | .fvar x => vars.contains x
                      | _ => true) &&
                    finalShape signs scalar tagged lets calls jumps fuel (decl.fvarId.name :: names)
                      (decl.fvarId :: vars) (freshAfter decl fresh) next
                else finalShape signs scalar tagged lets calls jumps fuel
                    (decl.fvarId.name :: names) vars (freshAfter decl fresh) next
            | .fap function args =>
                match calls function with
                | some kind =>
                    kind.fits function args decl.type &&
                      finalShape signs scalar tagged lets calls jumps fuel
                        (decl.fvarId.name :: names)
                        (if kind.joins then decl.fvarId :: vars else vars) (freshAfter decl fresh)
                        next
                | none =>
                    (signs function).isSome && !args.isEmpty && (derivedParents function).isNone &&
                      (if scalar function then refType decl.type == none
                        else (refType decl.type).isSome &&
                          (!tagged function || refType decl.type == some false)) &&
                      finalShape signs scalar tagged lets calls jumps fuel
                        (decl.fvarId.name :: names)
                        (if (refType decl.type).isSome then decl.fvarId :: vars else vars)
                        (freshAfter decl fresh) next
            | .box .. =>
                (refType decl.type).isSome && lets decl.value &&
                  finalShape signs scalar tagged lets calls jumps fuel (decl.fvarId.name :: names)
                    vars (freshAfter decl fresh) next
            | .pap _ args =>
                lets decl.value &&
                  args.toList.all (fun arg => match arg with
                    | .fvar x => vars.contains x
                    | _ => true) &&
                  finalShape signs scalar tagged lets calls jumps fuel (decl.fvarId.name :: names)
                    (decl.fvarId :: vars) (freshAfter decl fresh) next
            | value =>
                lets value && refType decl.type == none &&
                  finalShape signs scalar tagged lets calls jumps fuel (decl.fvarId.name :: names)
                    vars (freshAfter decl fresh) next
      | .cases cs => cs.alts.toList.all fun alt =>
          finalShape signs scalar tagged lets calls jumps fuel names (keptVars vars cs.discr alt)
            fresh alt.getCode
      | .inc x _ _ persistent next =>
          !persistent && vars.contains x &&
            finalShape signs scalar tagged lets calls jumps fuel names vars fresh next
      | .uset x _ _ next _ =>
          fresh.contains x &&
            finalShape signs scalar tagged lets calls jumps fuel names vars fresh next
      | .sset x index offset _ _ next _ =>
          fresh.contains x && lets (.sproj index offset x) &&
            finalShape signs scalar tagged lets calls jumps fuel names vars fresh next
      | .jmp _ _ => jumps
      | _ => false

/-- A body that `finalShape` accepts at `jumps` is a `FinalTree` at `jumps` (without jumps for
`jumps = false`; for `jumps = true` its jumps are `FinalTree.jump` leaves), when every call of a
function `f` with borrow flags `flags` in `signs` and no class in `calls` whose argument values fit
the constructors `fits f` at the caller state (`CtorsAt`) meets `OwningCallFrom` from that state at
those values and at the values at the owned and at the borrowed positions of `flags`
(`OwningCall.ofFlags` gives `OwningCall` from calls that meet `OwningStep`) and every such call from
such a state of a function `f` with `scalar f` returns a value that is not a heap reference and
every other such call an object, a tagged value only of a function `f` with `tagged f`, every
function `f` with a class `calls f = some kind` meets `CallPremise` at `kind` (with or without
borrow flags: `finalShape` takes its calls by the class), and every value `v` with `lets v` meets
`LetPremise`. -/
theorem FinalTree.ofShape {primitives primitives' : Primitives}
    {signs : Name → Option (List Bool)} {fits : Name → List (Option CtorInfo)}
    {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass} {jumps : Bool}
    (hcall : ∀ function flags, signs function = some flags → calls function = none →
      ∀ (args : List (Arg .impure)) (state : Runtime.State)
        (values owned borrowed : List Runtime.Value),
        EvalArgs (Runtime.model primitives) state args values →
        EvalArgs (Runtime.model primitives) state (callOwnedArgs flags args) owned →
        EvalArgs (Runtime.model primitives) state (callOwnedArgs (flags.map (!·)) args)
          borrowed →
        CtorsAt (fits function) state values →
        OwningCallFrom primitives primitives' function values owned borrowed state)
    (hresult : ∀ function flags, signs function = some flags → calls function = none →
      ∀ values state state' result, CtorsAt (fits function) state values →
        primitives.call function values state state' result →
        if scalar function then ∀ address, result ≠ .heap address
        else result.IsObject ∧ ∀ payload, result = .tagged payload → tagged function = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind) :
    ∀ {fuel : Nat} {names : List Name} {vars fresh : List FVarId} {code : Code .impure},
      finalShape signs scalar tagged lets calls jumps fuel names vars fresh code = true →
      FinalTree primitives primitives' signs fits jumps names vars code
  | 0, _, _, _, _, h => nomatch h
  | fuel + 1, names, vars, fresh, code, h => by
      unfold finalShape at h
      cases hdecs : finalDecs code with
      | some pending =>
          rw [hdecs] at h
          exact .final (finalDecs_final hdecs) fun x hx => by
            simpa using List.all_eq_true.mp h x hx
      | none =>
          rw [hdecs] at h
          cases code with
          | «let» decl next =>
              simp only [Bool.and_eq_true] at h
              obtain ⟨hfresh, h⟩ := h
              have hfresh : decl.fvarId.name ∉ names := by simpa using hfresh
              cases hvalue : decl.value with
              | oproj index object =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  exact .objectProjection hvalue hfresh
                    (FinalTree.ofShape hcall hresult hlets hclass h.2)
              | uproj index object =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  exact .usizeProjection hvalue (by simpa using h.1) hfresh
                    (FinalTree.ofShape hcall hresult hlets hclass h.2)
              | sproj index offset object =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  exact .scalarProjection hvalue (by simpa using h.1.2) (hlets _ h.1.1) hfresh
                    (FinalTree.ofShape hcall hresult hlets hclass h.2)
              | ctor info args =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  replace h := h.2
                  cases hinfo : info.isRef with
                  | true =>
                      simp only [hinfo, Bool.and_eq_true, ite_true] at h
                      obtain ⟨⟨htype, hargs⟩, hnext⟩ := h
                      exact .constructor hvalue hinfo htype
                        (fun x hx => by simpa using List.all_eq_true.mp hargs _ hx) hfresh
                        (FinalTree.ofShape hcall hresult hlets hclass hnext)
                  | false =>
                      simp only [hinfo] at h
                      exact .scalarConstructor hvalue hinfo hfresh
                        (FinalTree.ofShape hcall hresult hlets hclass h)
              | fap function args =>
                  rw [hvalue] at h
                  cases hkind : calls function with
                  | some kind =>
                    have hpremise := hclass function kind hkind
                    simp only [hkind, Bool.and_eq_true] at h
                    obtain ⟨hfits, hnext⟩ := h
                    cases kind with
                    | persistent =>
                        simp only [CallClass.fits, CallClass.joins, Bool.and_eq_true,
                          Bool.or_eq_true] at hfits hnext
                        have hshape : args.isEmpty = true ∨ refType decl.type = none := by
                          simpa using hfits.1
                        have hderived : derivedParents function = none := by simpa using hfits.2
                        exact .call hvalue (hshape.elim Or.inl (Or.inr ∘ Or.inr))
                          (fun values _ => (hpremise values).1)
                          (fun _ _ hpos => nomatch hderived.symm.trans hpos)
                          (fun _ values => (hpremise values).2) hfresh
                          (FinalTree.ofShape hcall hresult hlets hclass hnext)
                    | derived =>
                        simp only [CallClass.fits, CallClass.joins, Bool.and_eq_true]
                          at hfits hnext
                        obtain ⟨⟨hargs, hderived⟩, htype⟩ := hfits
                        have hargs : args.isEmpty = false := by simpa using hargs
                        exact .call hvalue (Or.inr (Or.inl hderived))
                          (fun values _ => (hpremise values).1)
                          (fun positions values hpos _ _ => (hpremise values).2 positions hpos)
                          (fun hcase => hcase.elim (fun hcase => nomatch hargs.symm.trans hcase)
                            fun hcase => by simp [hcase] at htype)
                          hfresh (FinalTree.ofShape hcall hresult hlets hclass hnext)
                    | allocating =>
                        simp only [CallClass.fits, CallClass.joins, Bool.and_eq_true]
                          at hfits hnext
                        obtain ⟨⟨hargs, hderived⟩, htype⟩ := hfits
                        exact .allocatingCall hvalue (by simpa using hargs)
                          (by simpa using hderived) htype (fun values _ => hpremise values) hfresh
                          (FinalTree.ofShape hcall hresult hlets hclass hnext)
                    | sharing =>
                        simp only [CallClass.fits, CallClass.joins, Bool.and_eq_true]
                          at hfits hnext
                        obtain ⟨⟨hargs, hderived⟩, htype⟩ := hfits
                        exact .sharingCall hvalue (by simpa using hargs) (by simpa using hderived)
                          htype (fun values _ => hpremise values) hfresh
                          (FinalTree.ofShape hcall hresult hlets hclass hnext)
                    | tagged =>
                        simp only [CallClass.fits, CallClass.joins, Bool.and_eq_true]
                          at hfits hnext
                        obtain ⟨⟨hargs, hderived⟩, htype⟩ := hfits
                        exact .taggedCall hvalue (by simpa using hargs) (by simpa using hderived)
                          htype (fun values _ => (hpremise values).1)
                          (fun values => (hpremise values).2) hfresh
                          (FinalTree.ofShape hcall hresult hlets hclass hnext)
                  | none =>
                    simp only [hkind, Bool.and_eq_true] at h
                    obtain ⟨⟨⟨⟨hsign, hargs⟩, hderived⟩, htype⟩, hnext⟩ := h
                    obtain ⟨flags, hflags⟩ := Option.isSome_iff_exists.mp hsign
                    exact .owningCall hvalue (by simpa using hargs) (by simpa using hderived)
                      hflags (fun state values owned borrowed hvalues howned hborrowed hctors =>
                        hcall function flags hflags hkind args.toList state values owned borrowed
                          hvalues howned hborrowed hctors)
                      (fun state state' values result _ hctors hrun => by
                        have hres := hresult function flags hflags hkind values state state' result
                          hctors hrun
                        by_cases hs : scalar function = true
                        · rw [ite_eq_left hs] at htype hres
                          rw [ite_eq_right (by simp [beq_iff_eq.mp htype])]
                          exact hres
                        · rw [ite_eq_right hs] at htype hres
                          simp only [Bool.and_eq_true] at htype
                          obtain ⟨hobject, htagged⟩ := hres
                          rw [ite_eq_left htype.1]
                          refine ⟨hobject, fun payload hpayload => ?_⟩
                          simpa [htagged payload hpayload] using htype.2)
                      hfresh (FinalTree.ofShape hcall hresult hlets hclass hnext)
              | box type object =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  exact .box hvalue h.1.1 (hlets _ h.1.2) hfresh
                    (FinalTree.ofShape hcall hresult hlets hclass h.2)
              | pap function args =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  obtain ⟨globals, hpap⟩ := hlets _ h.1.1
                  exact .partialApplication hvalue hpap
                    (fun x hx => by simpa using List.all_eq_true.mp h.1.2 _ hx) hfresh
                    (FinalTree.ofShape hcall hresult hlets hclass h.2)
              | _ =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  exact .letScalar (by rw [hvalue]; exact hlets _ h.1.1) (by simpa using h.1.2)
                    hfresh (FinalTree.ofShape hcall hresult hlets hclass h.2)
          | cases cs =>
              exact .cases fun alt halt =>
                FinalTree.ofShape hcall hresult hlets hclass (List.all_eq_true.mp h alt halt)
          | inc x n check persistent next =>
              simp only [Bool.and_eq_true] at h
              obtain ⟨⟨hpersistent, hx⟩, hnext⟩ := h
              obtain rfl : persistent = false := by simpa using hpersistent
              exact .increment (by simpa using hx)
                (FinalTree.ofShape hcall hresult hlets hclass hnext)
          | uset x index y next =>
              simp only [Bool.and_eq_true] at h
              exact .usizeSet (FinalTree.ofShape hcall hresult hlets hclass h.2)
          | sset x index offset y type next =>
              simp only [Bool.and_eq_true] at h
              exact .scalarSet (hlets _ h.1.2) (FinalTree.ofShape hcall hresult hlets hclass h.2)
          | jmp target args => exact .jump h
          | _ => cases h

/-- A body that `finalShape` accepts from `fresh` stores fields only into variables of `fresh` and
objects that it allocated (`FieldSetsFresh fresh`), and its `let`s are typed (`LetTyped`). -/
theorem finalShape_typed {signs : Name → Option (List Bool)} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass} {jumps : Bool} :
    ∀ {fuel : Nat} {names : List Name} {vars fresh : List FVarId} {code : Code .impure},
      finalShape signs scalar tagged lets calls jumps fuel names vars fresh code = true →
      FieldSetsFresh fresh code ∧ LetsHold LetTyped code
  | 0, _, _, _, _, h => nomatch h
  | fuel + 1, names, vars, fresh, code, h => by
      unfold finalShape at h
      cases hdecs : finalDecs code with
      | some pending =>
          have hfinal := finalDecs_final hdecs
          clear h hdecs
          induction hfinal with
          | «return» => exact ⟨.return, by simp only [LetsHold]⟩
          | unreach => exact ⟨.unreach, by simp only [LetsHold]⟩
          | decrement _ ih => exact ⟨.dec ih.1, by simpa only [LetsHold] using ih.2⟩
      | none =>
          rw [hdecs] at h
          cases code with
          | «let» decl next =>
              simp only [Bool.and_eq_true] at h
              replace h := h.2
              have hlet : ∀ (typed : LetTyped decl) {vars' : List FVarId},
                  finalShape signs scalar tagged lets calls jumps fuel (decl.fvarId.name :: names)
                      vars'
                      (freshAfter decl fresh) next = true →
                  FieldSetsFresh fresh (.let decl next) ∧ LetsHold LetTyped (.let decl next) :=
                fun typed _ hnext => by
                  have ih := finalShape_typed hnext
                  exact ⟨.let ih.1, by simpa only [LetsHold] using ⟨typed, ih.2⟩⟩
              cases hvalue : decl.value with
              | oproj index object =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  exact hlet ⟨fun _ _ hv => (nomatch hvalue.symm.trans hv), fun _ _ _ _ => h.1⟩
                    h.2
              | ctor info args =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  obtain ⟨hsize, h⟩ := h
                  have typed : LetTyped decl :=
                    ⟨fun _ _ hv => by
                      rw [hvalue] at hv
                      cases hv
                      exact beq_iff_eq.mp hsize,
                    fun _ _ _ hv => (nomatch hvalue.symm.trans hv)⟩
                  cases hinfo : info.isRef with
                  | true =>
                      simp only [hinfo, Bool.and_eq_true, ite_true] at h
                      exact hlet typed h.2
                  | false =>
                      simp only [hinfo] at h
                      exact hlet typed h
              | fap function args =>
                  rw [hvalue] at h
                  cases hkind : calls function <;> simp only [hkind, Bool.and_eq_true] at h <;>
                    exact hlet ⟨fun _ _ hv => (nomatch hvalue.symm.trans hv),
                      fun _ _ _ hv => (nomatch hvalue.symm.trans hv)⟩ h.2
              | pap function args =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  exact hlet ⟨fun _ _ hv => (nomatch hvalue.symm.trans hv),
                    fun _ _ _ hv => (nomatch hvalue.symm.trans hv)⟩ h.2
              | _ =>
                  rw [hvalue] at h
                  simp only [Bool.and_eq_true] at h
                  exact hlet ⟨fun _ _ hv => (nomatch hvalue.symm.trans hv),
                    fun _ _ _ hv => (nomatch hvalue.symm.trans hv)⟩ h.2
          | cases cs =>
              have ih := fun alt halt =>
                finalShape_typed (List.all_eq_true.mp h alt halt)
              exact ⟨.cases fun alt halt => (ih alt halt).1,
                LetsHold.ofCases fun alt halt => (ih alt halt).2⟩
          | inc x n check persistent next =>
              simp only [Bool.and_eq_true] at h
              have ih := finalShape_typed h.2
              exact ⟨.inc ih.1, by simpa only [LetsHold] using ih.2⟩
          | uset x index y next =>
              simp only [Bool.and_eq_true] at h
              have ih := finalShape_typed h.2
              exact ⟨.uset (by simpa using h.1) ih.1, by simpa only [LetsHold] using ih.2⟩
          | sset x index offset y type next =>
              simp only [Bool.and_eq_true] at h
              have ih := finalShape_typed h.2
              exact ⟨.sset (by simpa using h.1.1) ih.1, by simpa only [LetsHold] using ih.2⟩
          | jmp target args => exact ⟨.jmp, by simp only [LetsHold]⟩
          | _ => cases h

/-- The values of a call fit the types of the callee's parameters: as many values as parameters,
none a heap reference at a type that is not a reference, and each an object at a reference type,
a tagged value only at a type whose reference is not definite. -/
def ArgsTyped (params : List (Param .impure)) (values : List Runtime.Value) : Prop :=
  params.length = values.length ∧ ∀ param value, (param, value) ∈ params.zip values →
    match refType param.type with
    | none => ∀ address, value ≠ .heap address
    | some definite => value.IsObject ∧ ∀ payload, value = .tagged payload → definite = false

/-- Parameters of distinct names bound to values that fit their types (`ArgsTyped`) read objects
at every parameter whose record takes tokens, tagged ones only where the record is not
definite. -/
theorem ArgsTyped.bind {primitives : Primitives} {params : List (Param .impure)}
    {values : List Runtime.Value} {state bound : Runtime.State} (h : ArgsTyped params values)
    (hnames : (params.map (·.fvarId.name)).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values state =
      some bound) :
    ∀ x, takesTokenAt (paramState params) x = true → ∃ value, bound.read x = some value ∧
      value.IsObject ∧ ∀ payload, value = .tagged payload →
        ((paramState params).get? x).any (!·.definite) := by
  intro x hx
  have hbind' := (bindParams_ghostRC (rt := model primitives) params values _).symm.trans hbind
  unfold takesTokenAt at hx
  cases hget : (paramState params).get? x with
  | none => rw [hget] at hx; cases hx
  | some var =>
      rw [hget] at hx
      obtain ⟨entry, hfind, rfl⟩ := Option.map_eq_some_iff.mp hget
      have hkey : entry.1 = x := by simpa using List.find?_some hfind
      have hmem := List.mem_of_find?_eq_some hfind
      rw [paramState, List.mem_map] at hmem
      obtain ⟨param, hparam, rfl⟩ := hmem
      subst hkey
      obtain ⟨argument, hzip⟩ :=
        CertiLean.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq
          (bindParams_length_eq_of_some hbind') (List.mem_reverse.mp hparam)
      have htyped := h.2 param argument hzip
      cases htype : refType param.type with
      | none => simp [paramVar, htype, takesToken] at hx
      | some definite =>
          rw [htype] at htyped
          refine ⟨argument, CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip
            hnames hbind' hzip, htyped.1, fun payload hpayload => ?_⟩
          simp [paramVar, htype, htyped.2 payload hpayload]


/-- Argument values fit the types of the parameters (`ArgsTyped`) when there are as many
arguments as parameters and each argument evaluates only to values that fit its parameter's
type. -/
theorem ArgsTyped.ofEvalArgs {primitives : Primitives} {state : Runtime.State} :
    ∀ {params : List (Param .impure)} {args : List (Arg .impure)}
      {values : List (ghostRC (model primitives)).Value}, params.length = args.length →
      (∀ param arg, (param, arg) ∈ params.zip args → ∀ value,
        EvalArg (ghostRC (model primitives)) state arg value →
          match refType param.type with
          | none => ∀ address, value ≠ .heap address
          | some definite => value.IsObject ∧ ∀ payload, value = .tagged payload →
              definite = false) →
      EvalArgs (ghostRC (model primitives)) state args values → ArgsTyped params values := by
  intro params args values hlen h hev
  induction hev generalizing params with
  | nil =>
      cases params with
      | nil => exact ⟨rfl, fun _ _ hmem => by cases hmem⟩
      | cons => simp at hlen
  | cons ha _ ih =>
      cases params with
      | nil => simp at hlen
      | cons p ps =>
          obtain ⟨hl, hrest⟩ := ih (params := ps) (by simpa using hlen)
            (fun param arg hmem => h param arg (by simp [hmem]))
          refine ⟨congrArg Nat.succ hl, fun param value hmem => ?_⟩
          rcases List.mem_cons.mp hmem with heq | hmem
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact h param _ (by simp) _ ha
          · exact hrest param value hmem

/-- `ValueFits kind value`: `value` fits a type of the kind `kind` (`refType`), as `ArgsTyped` asks
of argument values: no heap reference at a type that is not a reference (`none`), an object at a
reference type, a tagged value only where the reference is not definite (`some false`). -/
def ValueFits : Option Bool → Runtime.Value → Prop
  | none, value => ∀ address, value ≠ .heap address
  | some definite, value => value.IsObject ∧ ∀ payload, value = .tagged payload → definite = false

/-- `kindFits kind kind'`: the same kind, or a definite reference (`some true`) read as one that is
not definite (`some false`). -/
def kindFits (kind kind' : Option Bool) : Bool :=
  kind == kind' || (kind == some true && kind' == some false)

/-- A value that fits `kind` fits every kind `kind'` that `kindFits` accepts. -/
theorem ValueFits.weaken {kind kind' : Option Bool} {value : Runtime.Value}
    (h : ValueFits kind value) (hkind : kindFits kind kind' = true) : ValueFits kind' value :=
  match kind, kind', h, hkind with
  | none, none, h, _ => h
  | some false, some false, h, _ => h
  | some true, some true, h, _ => h
  | some true, some false, h, _ => ⟨h.1, fun _ _ => rfl⟩
  | none, some false, _, hkind => absurd hkind (by decide)
  | none, some true, _, hkind => absurd hkind (by decide)
  | some false, none, _, hkind => absurd hkind (by decide)
  | some true, none, _, hkind => absurd hkind (by decide)
  | some false, some true, _, hkind => absurd hkind (by decide)

/-- `VarsTyped vars state`: every variable `x` with a type `ty` in `vars` reads in `state` a
value that fits `ty`, as `ArgsTyped` asks of argument values: an object at a reference type
(tagged only where the type is not definite), no heap reference at another type. -/
def VarsTyped (vars : List (FVarId × Expr)) (state : Runtime.State) : Prop :=
  ∀ x ty, (x, ty) ∈ vars → ∃ value, state.read x = some value ∧
    match refType ty with
    | none => ∀ address, value ≠ .heap address
    | some definite => value.IsObject ∧ ∀ payload, value = .tagged payload → definite = false

/-- Parameters of distinct names bound to values that fit their types (`ArgsTyped`) are typed
variables (`VarsTyped`) of the bound state, at their types. -/
theorem ArgsTyped.vars {primitives : Primitives} {params : List (Param .impure)}
    {values : List Runtime.Value} {state bound : Runtime.State} (h : ArgsTyped params values)
    (hnames : (params.map (·.fvarId.name)).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values state =
      some bound) :
    VarsTyped (params.map fun param => (param.fvarId, param.type)) bound := by
  intro x ty hmem
  obtain ⟨param, hparam, hpx⟩ := List.mem_map.mp hmem
  cases hpx
  have hbind' := (bindParams_ghostRC (rt := model primitives) params values _).symm.trans hbind
  obtain ⟨argument, hzip⟩ :=
    CertiLean.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq
      (bindParams_length_eq_of_some hbind') hparam
  exact ⟨argument, CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip
    hnames hbind' hzip, h.2 param argument hzip⟩

/-- A variable of `VarsTyped` evaluates only to values that fit every type of a kind that
`kindFits` accepts for the kind (`refType`) of its type: the premise of `ArgsTyped.ofEvalArgs` at
an argument `x` of a parameter of such a type. -/
theorem VarsTyped.evalArg {primitives : Primitives} {vars : List (FVarId × Expr)}
    {state : Runtime.State} (h : VarsTyped vars state) {x : FVarId} {ty ty' : Expr}
    (hmem : (x, ty) ∈ vars) (hty : kindFits (refType ty) (refType ty') = true)
    {value : Runtime.Value}
    (hv : EvalArg (ghostRC (model primitives)) state (.fvar x) value) :
    match refType ty' with
    | none => ∀ address, value ≠ .heap address
    | some definite => value.IsObject ∧ ∀ payload, value = .tagged payload → definite = false := by
  obtain ⟨value', hread, htyped⟩ := h x ty hmem
  have hread' := hv.fvar_read
  obtain rfl : value = value' := Option.some.inj (hread'.symm.trans hread)
  have hfit : ValueFits (refType ty) value := by
    revert htyped
    cases refType ty <;> exact id
  have hfit' := hfit.weaken hty
  revert hfit'
  cases refType ty' <;> exact id

/-- Writing a value that fits a type `ty` to a variable `x` whose name no variable of `vars` has
keeps `VarsTyped` and adds `x` at `ty`: the invariant after a `let`. -/
theorem VarsTyped.write {vars : List (FVarId × Expr)} {state : Runtime.State} {x : FVarId}
    {ty : Expr} {value : Runtime.Value} (h : VarsTyped vars state)
    (hfresh : ∀ y ty', (y, ty') ∈ vars → y.name ≠ x.name)
    (hv : match refType ty with
      | none => ∀ address, value ≠ .heap address
      | some definite => value.IsObject ∧ ∀ payload, value = .tagged payload → definite = false) :
    VarsTyped ((x, ty) :: vars) (state.write x value) := by
  intro y ty' hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨value, by simp [State.read_write], hv⟩
  · obtain ⟨value', hread, htyped⟩ := h y ty' hmem
    exact ⟨value', by rw [State.read_write_of_name_ne _ _ _ _ (hfresh y ty' hmem), hread], htyped⟩

/-- `VarsTyped` reads only the locals of the state: it holds in every state with the same locals,
such as the state after a heap operation. -/
theorem VarsTyped.ofLocals {vars : List (FVarId × Expr)} {state state' : Runtime.State}
    (h : VarsTyped vars state) (hlocals : state'.locals = state.locals) :
    VarsTyped vars state' := fun x ty hmem => by
  obtain ⟨value, hread, hv⟩ := h x ty hmem
  exact ⟨value, (congrFun hlocals x).trans hread, hv⟩

/-- A `let x := ctor …` of a variable `x` whose name no variable of `vars` has, at a type `ty` of
an object kind (`refType ty = some definite`), keeps `VarsTyped` and adds `(x, ty)` when a
scalar constructor comes only at `tobj` (`definite = false`): the constructor value is a boxed
scalar or a new object, and the allocation leaves the locals alone. -/
theorem VarsTyped.constructorAllocation {vars : List (FVarId × Expr)} {state : Runtime.State}
    {x : FVarId} {ty : Expr} {definite : Bool} {info : CtorInfo} {fields : List Runtime.Value}
    (h : VarsTyped vars state) (hfresh : ∀ y ty', (y, ty') ∈ vars → y.name ≠ x.name)
    (hty : refType ty = some definite) (hscalar : info.isScalar = true → definite = false) :
    VarsTyped ((x, ty) :: vars) ((state.constructorAllocation info fields).1.write x
      (state.constructorAllocation info fields).2) := by
  refine VarsTyped.write (h.ofLocals ?_) hfresh ?_
  · unfold State.constructorAllocation
    split <;> rfl
  · rw [hty]
    refine And.intro ?_ (fun payload hpayload => ?_)
    · unfold State.constructorAllocation
      split <;> trivial
    · unfold State.constructorAllocation at hpayload
      split at hpayload
      · exact hscalar ‹_›
      · simp [State.allocateConstructor, State.allocate] at hpayload

/-- `argsKind vars params args`: a decidable check that there are as many arguments as
parameters and each argument is a variable of `vars` whose type has a kind (`refType`) that
`kindFits` the kind of its parameter's type: the same kind, or a definite reference passed where
the reference is not definite. -/
def argsKind (vars : List (FVarId × Expr)) (params : List (Param .impure))
    (args : List (Arg .impure)) : Bool :=
  params.length == args.length && (params.zip args).all fun entry =>
    match entry.2 with
    | .fvar x => (vars.find? (·.1 == x)).any fun var =>
        kindFits (refType var.2) (refType entry.1.type)
    | _ => false

/-- Arguments that `argsKind` accepts, evaluated in a state where `vars` are typed variables
(`VarsTyped`), give values that fit the parameters' types (`ArgsTyped`). -/
theorem argsKind_typed {primitives : Primitives} {vars : List (FVarId × Expr)}
    {state : Runtime.State} {params : List (Param .impure)} {args : List (Arg .impure)}
    {values : List (ghostRC (model primitives)).Value} (h : VarsTyped vars state)
    (hcheck : argsKind vars params args = true)
    (hev : EvalArgs (ghostRC (model primitives)) state args values) :
    ArgsTyped params values := by
  simp only [argsKind, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcheck
  refine ArgsTyped.ofEvalArgs hcheck.1 (fun param arg hmem value hv => ?_) hev
  have harg := hcheck.2 (param, arg) hmem
  cases arg
  case fvar x =>
    simp only [Option.any_eq_true] at harg
    obtain ⟨⟨y, ty⟩, hfind, hkind⟩ := harg
    have hkey : y = x := by simpa using List.find?_some hfind
    subst hkey
    exact h.evalArg (List.mem_of_find?_eq_some hfind) hkind hv
  all_goals simp at harg
/-- `OwningCall.closedChecked` for a program that the checker accepts (`Ownership.check P W`) whose
bodies `finalShape` accepts at the checker's borrow flags (`signature`) from the names of their
parameters, the pending variables `pending d`, parameters whose records take tokens, and no fresh
variable, with the fuel `codeFuel body`, where every value `v` with `lets v` meets `LetPremise` and
every function with a class in `calls` is no declaration of `P` and meets `CallPremise`: the closed
calls of the declarations of `P` at values that meet a precondition `pre` meet `OwningCall` against
the counted calls closed over them, and the condition `Q`, when the declarations have distinct names
and each has parameters of distinct names (both are fields of `Program.WF`), the primitive calls at
values that meet `pre` meet `OwningCall` and `Q`, the owned and the borrowed arguments of every
function with borrow flags and no class are the values at its owned and at its borrowed positions,
`Q` asks of every result of such a function `f` with `scalar f` not to be a heap reference and of
every other result of such a function to be an object, a tagged value only of a function `f` with
`tagged f`, and every body run at values that meet `pre` under closed calls that meet `OwningStep`
and `Q` at values that meet `pre` is a run under some of these calls `R'` whose calls of the
functions with borrow flags and no class are at values that meet `pre`, reads objects at its pending
variables (tagged ones only where the record is not definite), fits the `cases` it runs under `R'`
(`CasesFit`), was given no heap reference at a parameter that is not a reference and meets `Q` at
its caller. So a primitive function without borrow flags or with a class needs no `OwningCall`, and
`pre` need hold only at the calls that the bodies make of the functions with borrow flags and no
class; a call with a class is a primitive call (`Source.closedCall_cases`, as no declaration has a
class). The calls are those that meet a condition `inv` of the function, the values and the caller
state, as in `OwningCall.closedTree`: the calls of the body runs that need `OwningStep` meet it. The
trees are `FinalTree.ofShape`, their typing facts `finalShape_typed`. The checker may be given
constructors of the parameters (`Ownership.check P W ctors`), as in `OwningCall.closedChecked`
(`hctors`, which holds when none is given; a caller that proves `hcheck` by `decide` names `ctors`
and `checked`). It may also check constructors at the calls of the bodies (`Ownership.check P W
ctors checked`); then the calls of the body runs need meet `pre` and `inv` only where their argument
values are cells of the constructors `fits f` of the callee `f` at the caller state (`CtorsAt`),
when these follow from those that it checks (`hfits`, which holds at `fits = fun _ => []`, the
default, and at `fits = fun f => (checked.lookup f).getD []`). -/
theorem OwningCall.closedShaped {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {ctors checked : List (Name × List (Option CtorInfo))}
    {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop} {fits : Name → List (Option CtorInfo)}
    (hcheck : Ownership.check P W ctors checked = true) (hnodup : P.names.Nodup)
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
              calls function = none → CtorsAt (fits function) state values →
                pre function values ∧ inv function values state) ∧
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          (∀ x ∈ pending d, ∃ value, bound.read x = some value ∧ value.IsObject ∧
            ∀ payload, value = .tagged payload →
              ((paramState d.params.toList).get? x).any (!·.definite)) ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          (∀ param value, (param, value) ∈ d.params.toList.zip values →
            refType param.type = none → ∀ address, value ≠ .heap address) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values)
    (hctors : ∀ d ∈ P.decls, ∀ values state bound, pre d.name values → inv d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      AssumedCtors d.params.toList ((ctors.lookup d.name).getD []) bound bound := by
      intros; exact AssumedCtors.lookup_nil _ _ _ _)
    (hfits : ∀ function now values, CtorsAt ((checked.lookup function).getD []) now values →
      CtorsAt (fits function) now values := by exact fun _ _ _ _ => ctorsAt_nil _ _) :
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
      Q function values state state' result := by
  have hsig : ∀ d ∈ P.decls, signature { program := P, witness := W, entries := [] } d.name =
      some (d.params.toList.map (·.borrow)) := fun d hd => by
    simp only [signature, Readback.find?_name_of_mem hnodup hd]
  refine OwningCall.closedChecked (fits := fits) hcheck hnames hprim hprimQ
    (fun d hd values => ⟨howned _ _ (hsig d hd) (hcalls d hd) values, by
      rw [hborrowed _ _ (hsig d hd) (hcalls d hd), List.zip_map_left]
      exact List.filterMap_map⟩) ?_ function values hpre hctors hfits
  intro R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec
  obtain ⟨R', jumps, hR', hrun, hvars, hfit, hheap, hQ⟩ :=
    hbody R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec
  have hstep : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values state state' result,
      R' function values state state' result → CtorsAt (fits function) state values →
      OwningStep (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) state state' result ∧ Q function values state state' result :=
    fun _ flags hsign hnone _ _ _ _ h hc =>
      hR _ _ _ _ _ (hR' _ _ _ _ _ h).1 ((hR' _ _ _ _ _ h).2 flags hsign hnone hc).1
        ((hR' _ _ _ _ _ h).2 flags hsign hnone hc).2
  have hshaped := hshape d hd body hval
  have htyped := finalShape_typed hshaped
  exact ⟨R', d.params.toList.map (·.fvarId.name), pending d, jumps, hrun,
    FinalTree.ofShape
      (fun function flags hsign hnone _ state values owned' borrowed' hvalues howned'
          hborrowed' hc => by
        obtain rfl : owned' = owned function values :=
          (evalArgs_callOwnedArgs_eq hvalues howned').trans
            (howned function flags hsign hnone values).symm
        obtain rfl : borrowed' = borrowed function values :=
          (evalArgs_callBorrowedArgs_eq hvalues hborrowed').trans
            (hborrowed function flags hsign hnone values).symm
        exact fun _ _ h => (hstep function flags hsign hnone _ _ _ _ h hc).1)
      (fun _ _ hsign hnone _ _ _ _ hc h =>
        hobject _ _ hsign hnone _ _ _ _ (hstep _ _ hsign hnone _ _ _ _ h hc).2)
      (fun value h => by
        have hlet := hlets value h
        cases value
        case sproj => exact hlet
        case box => exact hlet
        case pap => exact hlet
        all_goals cases hlet <;> first
          | exact ScalarValue.erased
          | exact ScalarValue.literal ‹_›
          | exact ScalarValue.unbox ‹_›)
      (fun function kind hkind => (hclass function kind hkind).mono
        (fun _ _ _ _ h =>
          (Source.closedCall_cases (hsub _ _ _ _ _ (hR' _ _ _ _ _ h).1)).resolve_right
            fun ⟨d, hd, hname, _⟩ =>
              (nomatch (hcalls d hd).symm.trans ((congrArg calls hname).trans hkind)))
        (fun _ _ _ _ => ⟨fun h => (Source.closedCall_cases h).resolve_right
            fun ⟨d, hd, hname, _⟩ =>
              (nomatch (hcalls d hd).symm.trans ((congrArg calls hname).trans hkind)),
          fun h => Source.closedCall_prim (rt := model primitives'.withConcreteReferenceEffects)
            (P := P.decls) (enter := Source.Model.enter) (leave := Source.Model.leave) h⟩))
      hshaped,
    htyped.1,
    fun entry hentry => by
      simp only [paramState, List.mem_map, List.mem_reverse] at hentry
      obtain ⟨param, hparam, rfl⟩ := hentry
      exact List.mem_map.mpr ⟨param, hparam, rfl⟩,
    htakes d hd, hvars, htyped.2, hfit, hheap, hQ⟩

/-- `OwningCall.closedShaped` at a precondition `pre` together with the typing of the arguments
(`ArgsTyped`) of every declaration of `P`: at every function and every list of values that meet
`pre` and fit the parameters' types when the function is a declaration of `P`, the closed calls
meet `OwningCall` against the counted calls closed over the declarations, and `Q`, under the
premises of `OwningCall.closedShaped` on the primitive calls, the borrow flags and the results,
when every body run at such values under closed calls that meet `OwningStep` and `Q` at such
values is a run under some of these calls `R'` whose calls of the functions with borrow flags and
no class are at such values, fits the `cases` it runs under `R'` (`CasesFit`) and meets `Q` at its
caller. The pending parameters read objects (`ArgsTyped.bind`) and the parameters that are not
references get no heap reference (`ArgsTyped`), so the body run need not show either. The calls
are those that meet a condition `inv` of the function, the values and the caller state, as in
`OwningCall.closedShaped`, and so are the constructors that the checker checks at the calls
(`checked`, the call condition under `CtorsAt (fits f)`, `hfits`; the default `fits = fun _ => []`
gives the call condition without `CtorsAt`). -/
theorem OwningCall.closedTyped {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {ctors checked : List (Name × List (Option CtorInfo))}
    {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))}
    {inv : Name → List Runtime.Value → Runtime.State → Prop} {fits : Name → List (Option CtorInfo)}
    (hcheck : Ownership.check P W ctors checked = true) (hnodup : P.names.Nodup)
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
              calls function = none → CtorsAt (fits function) state values → pre function values ∧
                (∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) ∧
                inv function values state) ∧
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values)
    (hctors : ∀ d ∈ P.decls, ∀ values state bound, pre d.name values → inv d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      AssumedCtors d.params.toList ((ctors.lookup d.name).getD []) bound bound := by
      intros; exact AssumedCtors.lookup_nil _ _ _ _)
    (hfits : ∀ function now values, CtorsAt ((checked.lookup function).getD []) now values →
      CtorsAt (fits function) now values := by exact fun _ _ _ _ => ctorsAt_nil _ _) :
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
  OwningCall.closedShaped
    (pre := fun function values =>
      pre function values ∧ ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values)
    hcheck hnodup hnames hshape htakes hlets hcalls hclass
    (fun function values h => hprim function values h.1)
    (fun function values state state' result h => hprimQ function values state state' result h.1)
    howned hborrowed hobject
    (fun R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec => by
      have hargs := hpre.2 d hd rfl
      obtain ⟨R', jumps, hR', hrun, hfit, hQ⟩ :=
        hbody R hsub (fun _ _ _ _ _ h h₁ h₂ h₃ => hR _ _ _ _ _ h ⟨h₁, h₂⟩ h₃) d hd body hval
          values hpre.1 hargs state bound result final hinv hbind hexec
      refine ⟨R', jumps, fun _ _ _ _ _ h => ⟨(hR' _ _ _ _ _ h).1, fun flags hsign hnone hfit =>
        and_assoc.mpr ((hR' _ _ _ _ _ h).2 flags hsign hnone hfit)⟩, hrun,
        fun x hx => ArgsTyped.bind hargs (hnames d hd) hbind x (htakes d hd x hx), hfit,
        fun param value hmem hnone address => ?_, hQ⟩
      have hvalue := hargs.2 param value hmem
      rw [hnone] at hvalue
      exact hvalue address)
    function values ⟨hpre, htyped⟩ (fun d hd values state bound hpre hinv hbind =>
      hctors d hd values state bound hpre.1 hinv hbind) hfits


/-- `FunLetsHold P` of a join point gives `LetsHold P` of its body. -/
theorem FunLetsHold.value {P : LetDecl .impure → Prop} {decl : FunDecl .impure}
    (h : FunLetsHold P decl) : LetsHold P decl.value := by
  cases decl
  simp only [FunLetsHold] at h
  exact h

/-- A `let` value evaluates to the same value and state under a call relation `c` that answers
its full application, if it is one, at the values of its arguments as `rt` does. -/
theorem evalLet_restrict {rt : RuntimeModel} {c : Source.CallRel rt} {s s' : rt.State}
    {ty : Expr} {lv : LetValue .impure} {v : rt.Value}
    (hc : ∀ f args, lv = .fap f args → ∀ vs, EvalArgs rt s args.toList vs →
      rt.call f vs s s' v → c f vs s s' v)
    (h : EvalLet rt s ty lv s' v) : EvalLet (Source.withCall rt c) s ty lv s' v := by
  cases h with
  | literal h => exact .literal h
  | erased => exact .erased
  | closureApply h1 h2 h3 => exact .closureApply h1 (Source.evalArgs_withCall h2) h3
  | constructor h1 h2 => exact .constructor (Source.evalArgs_withCall h1) h2
  | objectProjection h1 h2 => exact .objectProjection h1 h2
  | usizeProjection h1 h2 => exact .usizeProjection h1 h2
  | scalarProjection h1 h2 => exact .scalarProjection h1 h2
  | fullApply h1 h2 => exact .fullApply (Source.evalArgs_withCall h1) (hc _ _ rfl _ h1 h2)
  | partialApply h1 h2 => exact .partialApply (Source.evalArgs_withCall h1) h2
  | reset h1 h2 => exact .reset h1 h2
  | reuse h1 h2 h3 => exact .reuse h1 (Source.evalArgs_withCall h2) h3
  | box h1 h2 => exact .box h1 h2
  | unbox h1 h2 => exact .unbox h1 h2
  | isShared h1 h2 => exact .isShared h1 h2

/-- A run under `rt` whose code and join point bodies in `J` apply (`fap`) only functions that
meet `S` is a run under the calls of `rt` restricted to the functions that meet `S`. -/
theorem exec_restrict {rt : RuntimeModel} {S : Name → Prop} {J : JoinEnv} {s : rt.State}
    {code : Code .impure} {res : ExecResult rt} (h : Exec rt J s code res)
    (hjoins : ∀ x decl, J x = some decl →
      LetsHold (fun d => ∀ f args, d.value = .fap f args → S f) decl.value)
    (hcode : LetsHold (fun d => ∀ f args, d.value = .fap f args → S f) code) :
    Exec (Source.withCall rt fun f vs s s' v => rt.call f vs s s' v ∧ S f) J s code
      (Source.ExecResult.withCall rt _ res) := by
  induction h with
  | letStep hv _ ih =>
      simp only [LetsHold] at hcode
      exact .letStep
        (evalLet_restrict (fun f args hlv _ _ hcall => ⟨hcall, hcode.1 f args hlv⟩) hv)
        (ih hjoins hcode.2)
  | joinPoint _ ih =>
      simp only [LetsHold] at hcode
      refine .joinPoint (ih (fun x decl hx => ?_) hcode.2)
      simp only [JoinEnv.insert] at hx
      split at hx
      · cases hx
        exact hcode.1.value
      · exact hjoins x decl hx
  | jump hj ha hb _ ih =>
      exact .jump hj (Source.evalArgs_withCall ha)
        ((Source.bindParams_withCall _ _ _ _).trans hb) (ih hjoins (hjoins _ _ hj))
  | cases hd ht hs _ ih =>
      obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hs
      exact .cases hd ht hs (ih hjoins (LetsHold.cases hcode alt (Array.mem_toList_iff.mp hmem)))
  | «return» hv => exact .return hv
  | unreachable => exact .unreachable
  | objectSet h1 h2 h3 _ ih =>
      simp only [LetsHold] at hcode
      exact .objectSet h1 (Source.evalArg_withCall h2) h3 (ih hjoins hcode)
  | usizeSet h1 h2 h3 _ ih =>
      simp only [LetsHold] at hcode
      exact .usizeSet h1 h2 h3 (ih hjoins hcode)
  | scalarSet h1 h2 h3 _ ih =>
      simp only [LetsHold] at hcode
      exact .scalarSet h1 h2 h3 (ih hjoins hcode)
  | setTag h1 h2 _ ih =>
      simp only [LetsHold] at hcode
      exact .setTag h1 h2 (ih hjoins hcode)
  | increment h1 h2 _ ih =>
      simp only [LetsHold] at hcode
      exact .increment h1 h2 (ih hjoins hcode)
  | decrement h1 h2 _ ih =>
      simp only [LetsHold] at hcode
      exact .decrement h1 h2 (ih hjoins hcode)
  | delete h1 h2 _ ih =>
      simp only [LetsHold] at hcode
      exact .delete h1 h2 (ih hjoins hcode)

section Restrict
variable {rt : RuntimeModel} {c : Source.CallRel rt}
  {fit : rt.State → Alt .impure → rt.Value → Prop}

mutual
/-- `CasesFit` under `rt` gives `CasesFit` under calls `c` that answer only as `rt` does, at jumps
that follow from those under `rt`: every step under `c` is a step under `rt`. -/
theorem CasesFit.restrict (hc : ∀ f vs s s' v, c f vs s s' v → rt.call f vs s s' v) :
    ∀ (code : Code .impure) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      CasesFit rt fit jumps state code → CasesFit (Source.withCall rt c) fit jumps' state code
  | .let d k, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      intro state' value hv
      exact CasesFit.restrict hc k hj
        (h state' value (Source.evalLet_mono (rt := Source.withCall rt c) (c := rt.call) hc hv))
  | .fun .., _, _, _, _, _ => by simp only [CasesFit]
  | .jp d k, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      refine CasesFit.restrict hc k ?_ h
      intro j args state' hjump
      by_cases hjd : (j == d.fvarId) = true
      · rw [ite_eq_left hjd] at hjump ⊢
        exact fun values hv => FunCasesFit.restrict hc d hj
          (hjump values (Source.evalArgs_withCall (rt := Source.withCall rt c) (c := rt.call) hv))
      · rw [ite_eq_right hjd] at hjump ⊢
        exact hj _ _ _ hjump
  | .jmp .., _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      exact hj _ _ _ h
  | .cases cs, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      exact CasesCasesFit.restrict hc cs hj h
  | .return _, _, _, _, _, _ => by simp only [CasesFit]
  | .unreach _, _, _, _, _, _ => by simp only [CasesFit]
  | .oset _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      exact fun object value state' h1 h2 h3 => CasesFit.restrict hc k hj
        (h object value state' h1 (Source.evalArg_withCall (rt := Source.withCall rt c)
          (c := rt.call) h2) h3)
  | .uset _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      exact fun object value state' h1 h2 h3 =>
        CasesFit.restrict hc k hj (h object value state' h1 h2 h3)
  | .sset _ _ _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      exact fun object value state' h1 h2 h3 =>
        CasesFit.restrict hc k hj (h object value state' h1 h2 h3)
  | .setTag _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      exact fun object state' h1 h2 => CasesFit.restrict hc k hj (h object state' h1 h2)
  | .inc _ _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      exact fun value state' h1 h2 => CasesFit.restrict hc k hj (h value state' h1 h2)
  | .dec _ _ _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      exact fun value state' h1 h2 => CasesFit.restrict hc k hj (h value state' h1 h2)
  | .del _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h ⊢
      exact fun value state' h1 h2 => CasesFit.restrict hc k hj (h value state' h1 h2)
  termination_by structural code => code
/-- `CasesFit.restrict` of the code of a join point. -/
theorem FunCasesFit.restrict (hc : ∀ f vs s s' v, c f vs s s' v → rt.call f vs s s' v) :
    ∀ (decl : FunDecl .impure) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {values : List rt.Value} {state : rt.State},
      (∀ j args state, jumps j args state → jumps' j args state) →
      FunCasesFit rt fit jumps values state decl →
        FunCasesFit (Source.withCall rt c) fit jumps' values state decl
  | .mk _ _ _ _ b, _, _, _, _, hj, h => by
      simp only [FunCasesFit] at h ⊢
      intro state' hb
      exact CasesFit.restrict hc b hj
        (h state' ((Source.bindParams_withCall c _ _ _).symm.trans hb))
  termination_by structural decl => decl
/-- `CasesFit.restrict` at a `cases`. -/
theorem CasesCasesFit.restrict (hc : ∀ f vs s s' v, c f vs s s' v → rt.call f vs s s' v) :
    ∀ (cs : Cases .impure) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      CasesCasesFit rt fit jumps state cs → CasesCasesFit (Source.withCall rt c) fit jumps' state cs
  | .mk _ _ _ alts, _, _, _, hj, h => by
      simp only [CasesCasesFit] at h ⊢
      exact ⟨h.1, AltsCasesFit.restrict hc alts hj h.2⟩
  termination_by structural cs => cs
/-- `CasesFit.restrict` of the alternatives in an array. -/
theorem AltsCasesFit.restrict (hc : ∀ f vs s s' v, c f vs s s' v → rt.call f vs s s' v) :
    ∀ (alts : Array (Alt .impure)) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      AltsCasesFit rt fit jumps state alts →
        AltsCasesFit (Source.withCall rt c) fit jumps' state alts
  | ⟨alts⟩, _, _, _, hj, h => by
      simp only [AltsCasesFit] at h ⊢
      exact AltListCasesFit.restrict hc alts hj h
  termination_by structural alts => alts
/-- `CasesFit.restrict` of the alternatives in a list. -/
theorem AltListCasesFit.restrict (hc : ∀ f vs s s' v, c f vs s s' v → rt.call f vs s s' v) :
    ∀ (alts : List (Alt .impure)) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      AltListCasesFit rt fit jumps state alts →
        AltListCasesFit (Source.withCall rt c) fit jumps' state alts
  | [], _, _, _, _, _ => by simp only [AltListCasesFit]
  | a :: alts, _, _, _, hj, h => by
      simp only [AltListCasesFit] at h ⊢
      exact ⟨AltCasesFit.restrict hc a hj h.1, AltListCasesFit.restrict hc alts hj h.2⟩
  termination_by structural alts => alts
/-- `CasesFit.restrict` of the code of an alternative. -/
theorem AltCasesFit.restrict (hc : ∀ f vs s s' v, c f vs s s' v → rt.call f vs s s' v) :
    ∀ (alt : Alt .impure) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      AltCasesFit rt fit jumps state alt → AltCasesFit (Source.withCall rt c) fit jumps' state alt
  | .alt _ _ k _, _, _, _, hj, h => by
      simp only [AltCasesFit] at h ⊢
      exact CasesFit.restrict hc k hj h
  | .ctorAlt _ k _, _, _, _, hj, h => by
      simp only [AltCasesFit] at h ⊢
      exact CasesFit.restrict hc k hj h
  | .default k, _, _, _, hj, h => by
      simp only [AltCasesFit] at h ⊢
      exact CasesFit.restrict hc k hj h
  termination_by structural alt => alt
end

end Restrict

section Calls
variable (rt : RuntimeModel) (S : Name → List rt.Value → rt.State → Prop)

mutual
/-- `CallsMeet rt S state code`: `code` has no join point, and every run of it from `state` in
`rt` applies (`fap`) a function `f` at values `vs` in a state `s` only where `S f vs s`. Each step
quantifies over every transition of `rt` from the current state, as `CasesFit` does; a local
function declaration `fun` is not entered. -/
def CallsMeet (state : rt.State) : Code .impure → Prop
  | .let d k => (∀ f args, d.value = .fap f args → ∀ values,
      EvalArgs rt state args.toList values → S f values state) ∧
    ∀ state' value, EvalLet rt state d.type d.value state' value →
      CallsMeet (rt.write state' d.fvarId value) k
  | .fun _ _ _ => True
  | .jp _ _ => False
  | .jmp _ _ => False
  | .cases cs => CasesCallsMeet state cs
  | .return _ => True
  | .unreach _ => True
  | .oset x i a k _ => ∀ object value state', rt.read state x = some object →
      EvalArg rt state a value → rt.objectSet object i value state state' → CallsMeet state' k
  | .uset x i y k _ => ∀ object value state', rt.read state x = some object →
      rt.read state y = some value → rt.usizeSet object i value state state' →
        CallsMeet state' k
  | .sset x i o y t k _ => ∀ object value state', rt.read state x = some object →
      rt.read state y = some value → rt.scalarSet object i o value t state state' →
        CallsMeet state' k
  | .setTag x t k _ => ∀ object state', rt.read state x = some object →
      rt.setTag object t state state' → CallsMeet state' k
  | .inc x n c p k _ => ∀ value state', rt.read state x = some value →
      rt.increment value n c p state state' → CallsMeet state' k
  | .dec x n c p o k _ => ∀ value state', rt.read state x = some value →
      rt.decrement value n c p o state state' → CallsMeet state' k
  | .del x k _ => ∀ value state', rt.read state x = some value → rt.delete value state state' →
      CallsMeet state' k
  termination_by structural c => c
/-- `CallsMeet` of every alternative of a `cases`. -/
def CasesCallsMeet (state : rt.State) : Cases .impure → Prop
  | .mk _ _ _ alts => AltsCallsMeet state alts
  termination_by structural cs => cs
/-- `CallsMeet` of every alternative in an array. -/
def AltsCallsMeet (state : rt.State) : Array (Alt .impure) → Prop
  | ⟨alts⟩ => AltListCallsMeet state alts
  termination_by structural alts => alts
/-- `CallsMeet` of every alternative in a list. -/
def AltListCallsMeet (state : rt.State) : List (Alt .impure) → Prop
  | [] => True
  | a :: alts => AltCallsMeet state a ∧ AltListCallsMeet state alts
  termination_by structural alts => alts
/-- `CallsMeet` of the code of an alternative. -/
def AltCallsMeet (state : rt.State) : Alt .impure → Prop
  | .alt _ _ k _ => CallsMeet state k
  | .ctorAlt _ k _ => CallsMeet state k
  | .default k => CallsMeet state k
  termination_by structural a => a
end

end Calls

/-- `AltListCallsMeet` gives `CallsMeet` of the code of each member. -/
theorem AltListCallsMeet.mem {rt : RuntimeModel} {S : Name → List rt.Value → rt.State → Prop}
    {state : rt.State} : ∀ {alts : List (Alt .impure)}, AltListCallsMeet rt S state alts →
      ∀ alt ∈ alts, CallsMeet rt S state alt.getCode
  | [], _, _, h => nomatch h
  | a :: alts, ⟨ha, hrest⟩, alt, hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> simpa [AltCallsMeet, Alt.getCode] using ha
      · exact AltListCallsMeet.mem hrest alt hmem

/-- `CallsMeet` at `cases cs` gives `CallsMeet` of the code of every alternative of `cs`. -/
theorem CallsMeet.cases {rt : RuntimeModel} {S : Name → List rt.Value → rt.State → Prop}
    {state : rt.State} {cs : Cases .impure} (h : CallsMeet rt S state (.cases cs)) :
    ∀ alt ∈ cs.alts.toList, CallsMeet rt S state alt.getCode := by
  obtain ⟨tn, rty, d, ⟨alts⟩⟩ := cs
  simp only [CallsMeet, CasesCallsMeet, AltsCallsMeet] at h
  exact AltListCallsMeet.mem h

section Mono
variable {rt : RuntimeModel} {S S' : Name → List rt.Value → rt.State → Prop}

mutual
/-- `CallsMeet` is monotone in the condition: code that applies functions only where `S` holds
applies them only where every weaker `S'` holds. -/
theorem CallsMeet.mono (hS : ∀ f vs s, S f vs s → S' f vs s) :
    ∀ (code : Code .impure) {state : rt.State}, CallsMeet rt S state code →
      CallsMeet rt S' state code
  | .let d k, _, h => by
      simp only [CallsMeet] at h ⊢
      exact ⟨fun f args hf vs hvs => hS _ _ _ (h.1 f args hf vs hvs),
        fun state' value hv => CallsMeet.mono hS k (h.2 state' value hv)⟩
  | .fun .., _, _ => by simp only [CallsMeet]
  | .jp .., _, h => by simp only [CallsMeet] at h
  | .jmp .., _, h => by simp only [CallsMeet] at h
  | .cases cs, _, h => by
      simp only [CallsMeet] at h ⊢
      exact CasesCallsMeet.mono hS cs h
  | .return _, _, _ => by simp only [CallsMeet]
  | .unreach _, _, _ => by simp only [CallsMeet]
  | .oset _ _ _ k _, _, h | .uset _ _ _ k _, _, h | .sset _ _ _ _ _ k _, _, h => by
      simp only [CallsMeet] at h ⊢
      exact fun _ _ _ h1 h2 h3 => CallsMeet.mono hS k (h _ _ _ h1 h2 h3)
  | .setTag _ _ k _, _, h | .inc _ _ _ _ k _, _, h | .dec _ _ _ _ _ k _, _, h
  | .del _ k _, _, h => by
      simp only [CallsMeet] at h ⊢
      exact fun _ _ h1 h2 => CallsMeet.mono hS k (h _ _ h1 h2)
  termination_by structural code => code
/-- `CallsMeet.mono` at a `cases`. -/
theorem CasesCallsMeet.mono (hS : ∀ f vs s, S f vs s → S' f vs s) :
    ∀ (cs : Cases .impure) {state : rt.State}, CasesCallsMeet rt S state cs →
      CasesCallsMeet rt S' state cs
  | .mk _ _ _ alts, _, h => by
      simp only [CasesCallsMeet] at h ⊢
      exact AltsCallsMeet.mono hS alts h
  termination_by structural cs => cs
/-- `CallsMeet.mono` of the alternatives in an array. -/
theorem AltsCallsMeet.mono (hS : ∀ f vs s, S f vs s → S' f vs s) :
    ∀ (alts : Array (Alt .impure)) {state : rt.State}, AltsCallsMeet rt S state alts →
      AltsCallsMeet rt S' state alts
  | ⟨alts⟩, _, h => by
      simp only [AltsCallsMeet] at h ⊢
      exact AltListCallsMeet.mono hS alts h
  termination_by structural alts => alts
/-- `CallsMeet.mono` of the alternatives in a list. -/
theorem AltListCallsMeet.mono (hS : ∀ f vs s, S f vs s → S' f vs s) :
    ∀ (alts : List (Alt .impure)) {state : rt.State}, AltListCallsMeet rt S state alts →
      AltListCallsMeet rt S' state alts
  | [], _, _ => by simp only [AltListCallsMeet]
  | a :: alts, _, h => by
      simp only [AltListCallsMeet] at h ⊢
      exact ⟨AltCallsMeet.mono hS a h.1, AltListCallsMeet.mono hS alts h.2⟩
  termination_by structural alts => alts
/-- `CallsMeet.mono` of the code of an alternative. -/
theorem AltCallsMeet.mono (hS : ∀ f vs s, S f vs s → S' f vs s) :
    ∀ (alt : Alt .impure) {state : rt.State}, AltCallsMeet rt S state alt →
      AltCallsMeet rt S' state alt
  | .alt _ _ k _, _, h | .ctorAlt _ k _, _, h | .default k, _, h => by
      simp only [AltCallsMeet] at h ⊢
      exact CallsMeet.mono hS k h
  termination_by structural alt => alt
end

end Mono

/-- A run under `rt` of code whose runs apply functions only where `S` holds (`CallsMeet`) is a
run under the calls of `rt` restricted to those where `S` holds. -/
theorem exec_restrictCalls {rt : RuntimeModel} {S : Name → List rt.Value → rt.State → Prop}
    {J : JoinEnv} {s : rt.State} {code : Code .impure} {res : ExecResult rt}
    (h : Exec rt J s code res) (hcalls : CallsMeet rt S s code) :
    Exec (Source.withCall rt fun f vs s s' v => rt.call f vs s s' v ∧ S f vs s) J s code
      (Source.ExecResult.withCall rt _ res) := by
  induction h with
  | letStep hv _ ih =>
      simp only [CallsMeet] at hcalls
      exact .letStep (evalLet_restrict (fun f args hlv vs hargs hcall =>
        ⟨hcall, hcalls.1 f args hlv vs hargs⟩) hv) (ih (hcalls.2 _ _ hv))
  | joinPoint _ _ =>
      simp only [CallsMeet] at hcalls
  | jump _ _ _ _ _ =>
      simp only [CallsMeet] at hcalls
  | cases hd ht hs _ ih =>
      obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hs
      exact .cases hd ht hs (ih (CallsMeet.cases hcalls alt hmem))
  | «return» hv => exact .return hv
  | unreachable => exact .unreachable
  | objectSet h1 h2 h3 _ ih =>
      simp only [CallsMeet] at hcalls
      exact .objectSet h1 (Source.evalArg_withCall h2) h3 (ih (hcalls _ _ _ h1 h2 h3))
  | usizeSet h1 h2 h3 _ ih =>
      simp only [CallsMeet] at hcalls
      exact .usizeSet h1 h2 h3 (ih (hcalls _ _ _ h1 h2 h3))
  | scalarSet h1 h2 h3 _ ih =>
      simp only [CallsMeet] at hcalls
      exact .scalarSet h1 h2 h3 (ih (hcalls _ _ _ h1 h2 h3))
  | setTag h1 h2 _ ih =>
      simp only [CallsMeet] at hcalls
      exact .setTag h1 h2 (ih (hcalls _ _ h1 h2))
  | increment h1 h2 _ ih =>
      simp only [CallsMeet] at hcalls
      exact .increment h1 h2 (ih (hcalls _ _ h1 h2))
  | decrement h1 h2 _ ih =>
      simp only [CallsMeet] at hcalls
      exact .decrement h1 h2 (ih (hcalls _ _ h1 h2))
  | delete h1 h2 _ ih =>
      simp only [CallsMeet] at hcalls
      exact .delete h1 h2 (ih (hcalls _ _ h1 h2))

/-- A run of code that applies functions only where `S` holds (`CallsMeet`) and fits its `cases`
(`CasesFit`) is a run under calls of `rt` that meet `S` (`exec_restrictCalls`) and fits its `cases`
under them (`CasesFit.restrict`): the form of a body run that `OwningCall.closedTyped` asks for. -/
theorem exec_restrictFit {rt : RuntimeModel} {S : Name → List rt.Value → rt.State → Prop}
    {fit : rt.State → Alt .impure → rt.Value → Prop}
    {jumps : FVarId → List (Arg .impure) → rt.State → Prop} {J : JoinEnv} {s : rt.State}
    {code : Code .impure} {res : ExecResult rt} (h : Exec rt J s code res)
    (hcalls : CallsMeet rt S s code) (hfit : CasesFit rt fit jumps s code) :
    ∃ c : Source.CallRel rt, (∀ f vs s s' v, c f vs s s' v → rt.call f vs s s' v ∧ S f vs s) ∧
      Exec (Source.withCall rt c) J s code (Source.ExecResult.withCall rt c res) ∧
      CasesFit (Source.withCall rt c) fit jumps s code :=
  ⟨_, fun _ _ _ _ _ h => h, exec_restrictCalls h hcalls,
    CasesFit.restrict (fun _ _ _ _ _ h => h.1) code (fun _ _ _ h => h) hfit⟩

/-- `OwningCall.closedTyped` for a program whose bodies apply (`fap`) no declaration of `P`, at a
precondition `pre` that holds at every function with borrow flags and no class that is no
declaration of `P`: every body run under closed calls `R` that meet `OwningStep` and `Q` at
values that meet `pre` and fit the parameters' types, that fits the `cases` it runs under `R`
(`CasesFit`) and meets `Q` at its caller, is a run under the calls of `R` of the functions that
are no declaration of `P` (`exec_restrict`) and fits its `cases` under them
(`CasesFit.restrict`), so it need not show which calls it makes. -/
theorem OwningCall.closedLeaf {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))}
    (hleaf : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      LetsHold (fun l => ∀ f args, l.value = .fap f args → ∀ d ∈ P.decls, d.name ≠ f) body)
    (himports : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → (∀ d ∈ P.decls, d.name ≠ function) → ∀ values, pre function values)
    (hcheck : Ownership.check P W ctors = true) (hnodup : P.names.Nodup)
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
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values)
    (hctors : ∀ d ∈ P.decls, ∀ values state bound, pre d.name values →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      AssumedCtors d.params.toList ((ctors.lookup d.name).getD []) bound bound := by
      intros; exact AssumedCtors.lookup_nil _ _ _ _) :
    OwningCall { primitives with
        call := Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, Source.closedCall (rt := ghostRC (model primitives)) P.decls
        primitives.call Source.Model.enter Source.Model.leave function values state state' result →
      Q function values state state' result :=
  have h := OwningCall.closedTyped (inv := fun _ _ _ => True) (fits := fun _ => []) hcheck hnodup
    hnames hshape htakes
    hlets hcalls hclass hprim hprimQ howned hborrowed hobject
    (fun R hsub hR d hd body hval values hpre hargs state bound result final _ hbind hexec => by
      obtain ⟨jumps, hfit, hQ⟩ :=
        hbody R hsub (fun _ _ _ _ _ h hp ha => hR _ _ _ _ _ h hp ha trivial) d hd body hval values
          hpre hargs state bound result final hbind hexec
      exact ⟨fun function values state state' result =>
          R function values state state' result ∧ ∀ d ∈ P.decls, d.name ≠ function, jumps,
        fun _ _ _ _ _ h => ⟨h.1, fun flags hsign hnone _ =>
          ⟨himports _ flags hsign hnone h.2 _, fun d hd hname => absurd hname (h.2 d hd), trivial⟩⟩,
        exec_restrict (S := fun function => ∀ d ∈ P.decls, d.name ≠ function) hexec
          (fun _ _ h => by simp [JoinEnv.empty] at h) (hleaf d hd body hval),
        CasesFit.restrict (rt := ghostRC (model { primitives with call := R }))
          (c := fun function values state state' result =>
            R function values state state' result ∧ ∀ d ∈ P.decls, d.name ≠ function)
          (fun _ _ _ _ _ h => h.1) body (fun _ _ _ h => h) hfit, hQ⟩)
    function values hpre htyped fun d hd values state bound hpre _ hbind =>
      hctors d hd values state bound hpre hbind
  ⟨fun _ _ _ hcall => h.1 _ _ _ ⟨trivial, hcall⟩, fun _ _ _ hcall => h.2 _ _ _ trivial hcall⟩

end CertiLean.Source.Ownership.Invariant
