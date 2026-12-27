/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Backed

/-!
# Assumed constructors of parameters

The checker may assume the constructors of a declaration's parameters (the argument `ctors` of
`Ownership.check`): its walk then starts from `assumedState params ctors`, the records of
`paramState params` where the parameter at the position of `some info` has the constructor
`info` (`State.assume`). This module proves, for every checker state, frame, set of reuse cells
and pair of logical and counted states, that recording these constructors keeps `Tracks` when
the values of these variables point to cells of these constructors (`CtorAt`):

* `Tracks.assume`: for any variables and constructors (`State.assume`);
* `Tracks.assumedState`: for the parameters of a declaration (`assumedState`), under
  `AssumedCtors`, which `AssumedCtors.allocateConstructor` meets for a parameter whose value is
  a newly allocated cell of its constructor (`AssumedCtors.allocateConstructor_self`: of the
  bound state with itself);
* `CtorAt.of_rel`, `AssumedCtors.of_rel`: these cells pass from a logical state to every related
  counted state (`CtorAt.of_rel_present`: back while the counted cell is present), and
  `Backed.assume` keeps `Backed`;
* `AssumedCtors.nil`, `AssumedCtors.lookup_nil`, `assumedState_nil`, `check_body_assumed`:
  without assumed constructors `AssumedCtors` holds and the walk starts from `paramState`; the
  checker's acceptance with assumed constructors gives the walk over every body from
  `assumedState`;
* `StartsFrom`, `startsFrom_paramState`: the start states of a walk over a body, `assumedState`
  under `AssumedCtors`, among them `paramState`.

`OwningStep.ofLiftAssumed` (in `CertiLean.Source.Ownership.EnterAssumed`) joins these facts to
the callee contract `OwningStep.ofLift`, and `OwningStep.ofTree` and the closed-call theorems (in
`CertiLean.Source.Ownership.Enter`) take a walk from a `StartsFrom` state. The callers' side,
that the arguments of the calls of a program meet `AssumedCtors`, is a premise of
`OwningCall.closedChecked` for `Ownership.check P W ctors`, which `AssumedCtors.ofBind` (in
`CertiLean.Source.Ownership.AssumeCalls`) gives from a condition on the arguments and the
caller state of the calls (`CtorsFit`); not proved: `CtorsFit` of the calls of a program.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

variable {byteOrder : ByteOrder}

/-- `State.assume` keeps the variables of a state, in order. -/
theorem keys_assume (state : Ownership.State) (ctors : List (FVarId × CtorInfo)) :
    (Ownership.State.assume state ctors).map (·.1) = state.map (·.1) := by
  induction state with
  | nil => rfl
  | cons entry rest ih => exact congrArg (entry.1 :: ·) ih

/-- `State.assume` keeps the tokens of a state: they depend on the kinds of its variables only. -/
theorem tokensOf_assume (logical : Runtime.State) (ctors : List (FVarId × CtorInfo)) :
    ∀ state : Ownership.State,
      tokensOf logical (Ownership.State.assume state ctors) = tokensOf logical state
  | [] => rfl
  | (x, var) :: rest =>
      congrArg (varTokens logical x var ++ ·) (tokensOf_assume logical ctors rest)

/-- Recording the constructors `ctors` of variables of `state` keeps `Tracks` when the value of
each variable `x` with `ctors.lookup x = some info` at a reference layout points to a cell of
`info` in the counted state. -/
theorem Tracks.assume {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) (ctors : List (FVarId × CtorInfo))
    (hctors : ∀ x info, ctors.lookup x = some info → info.isRef = true → ∀ value,
      logical.read x = some value → CtorAt counted info value) :
    Tracks byteOrder (Ownership.State.assume state ctors) frame cells logical counted := by
  have htokens := tokensOf_assume logical ctors state
  have hkeys := keys_assume state ctors
  refine ⟨⟨h.rel, h.below, ?_, ?_, ?_⟩, ?_⟩
  · rw [htokens]
    exact h.covers
  · rw [htokens]
    exact h.live
  · rw [hkeys]
    exact h.nodup
  · intro entry hmem value hread
    obtain ⟨⟨x, var⟩, hmem', rfl⟩ := List.mem_map.mp hmem
    have hv := h.values (x, var) hmem' value hread
    rw [hkeys]
    refine ⟨hv.noCounted, hv.field, fun info hinfo hisRef => ?_, hv.slot⟩
    cases hlookup : ctors.lookup x with
    | none =>
        simp only [hlookup, Option.none_or] at hinfo
        exact hv.ctor info hinfo hisRef
    | some info' =>
        simp only [hlookup, Option.some_or, Option.some.injEq] at hinfo
        subst hinfo
        exact hctors x _ hlookup hisRef value hread

/-- The values of the parameters `params` in `logical` point to cells of `counted` of the
constructors that `ctors` assumes of them, by position, at a reference layout: the premise under
which the walk may start from `assumedState params ctors`. -/
def AssumedCtors (params : List (Param .impure)) (ctors : List (Option CtorInfo))
    (logical counted : Runtime.State) : Prop :=
  ∀ param info, (param, some info) ∈ params.zip ctors → info.isRef = true → ∀ value,
    logical.read param.fvarId = some value → CtorAt counted info value

/-- The walk over a declaration may start from the records of its parameters with the
constructors that `ctors` assumes (`assumedState`) wherever it may start from `paramState`, when
the parameters' values point to cells of these constructors (`AssumedCtors`). -/
theorem Tracks.assumedState {params : List (Param .impure)} {ctors : List (Option CtorInfo)}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Tracks byteOrder (paramState params) frame cells logical counted)
    (hctors : AssumedCtors params ctors logical counted) :
    Tracks byteOrder (assumedState params ctors) frame cells logical counted :=
  h.assume _ fun x info hlookup hisRef value hread => by
    obtain ⟨front, back, heq, -⟩ := List.lookup_eq_some_iff.mp hlookup
    have hmem : (x, info) ∈ paramCtors params ctors := by
      rw [heq]
      simp
    obtain ⟨⟨param, assumed⟩, hzip, hsome⟩ := List.mem_filterMap.mp hmem
    cases assumed with
    | none => cases hsome
    | some info' =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
        exact hctors _ _ hzip hisRef value hread

/-- `AssumedCtors` holds for one parameter at the constructor `info` when its value is the cell
that `allocateConstructor` allocates for `info` with `info.size` object fields. -/
theorem AssumedCtors.allocateConstructor {param : Param .impure} {info : CtorInfo}
    {logical counted : Runtime.State} {fields : List Runtime.Value}
    (hsize : fields.length = info.size)
    (hread : logical.read param.fvarId = some (.heap counted.next)) :
    AssumedCtors [param] [some info] logical (counted.allocateConstructor info fields).1 := by
  intro param' info' hmem _ value hvalue
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq,
    Option.some.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  obtain rfl := Option.some.inj (hvalue.symm.trans hread)
  refine ⟨counted.next, rfl, ?_, fun object hlookup => ?_⟩
  · simp [State.allocateConstructor, State.allocate]
  · have hcell : object = HeapObject.initialConstructor _ fields :=
      Option.some.inj (hlookup.symm.trans (State.allocateConstructor_lookup counted _ fields))
    subst hcell
    exact ⟨rfl, _, _, _, rfl, hsize, List.length_replicate .., List.length_replicate ..⟩

/-- `AssumedCtors` of a state with itself (the premise of `OwningStep.ofLiftAssumed`) holds for
one parameter bound, in a state `state`, to the cell that `allocateConstructor` then allocates
for `info` with `info.size` object fields. -/
theorem AssumedCtors.allocateConstructor_self {param : Param .impure} {info : CtorInfo}
    {state : Runtime.State} {fields : List Runtime.Value} (hsize : fields.length = info.size) :
    AssumedCtors [param] [some info]
      ((state.write param.fvarId (.heap state.next)).allocateConstructor info fields).1
      ((state.write param.fvarId (.heap state.next)).allocateConstructor info fields).1 :=
  AssumedCtors.allocateConstructor hsize (by
    rw [State.read_allocateConstructor, State.read_write, ite_eq_left rfl]
    all_goals rfl)

/-- `CtorAt` passes from a logical state to every related counted state (`Rel`): a counted object
is the logical object at its address up to its count, and both states allocate at `next`. -/
theorem CtorAt.of_rel {logical counted : Runtime.State} {info : CtorInfo} {value : Runtime.Value}
    (hrel : Rel logical counted) (h : CtorAt logical info value) : CtorAt counted info value := by
  obtain ⟨address, rfl, hbelow, hcell⟩ := h
  refine ⟨address, rfl, ?_, fun object hlookup => ?_⟩
  · rw [hrel.next]
    exact hbelow
  · obtain ⟨references, hlogical⟩ := hrel.erasure.objects address object hlookup
    obtain ⟨htag, hpayload⟩ := hcell _ hlogical
    exact ⟨htag, hpayload⟩

/-- `CtorAt` passes back from a counted state to every logical state it is related to (`Rel`)
while the counted cell is present: the logical object at its address is the counted one up to
its count, and both states allocate at `next`. -/
theorem CtorAt.of_rel_present {logical counted : Runtime.State} {info : CtorInfo}
    {value : Runtime.Value} (hrel : Rel logical counted) (h : CtorAt counted info value)
    (hpresent : ∀ address, value = .heap address → (counted.heap address).isSome) :
    CtorAt logical info value := by
  obtain ⟨address, rfl, hbelow, hcell⟩ := h
  refine ⟨address, rfl, ?_, fun object hlookup => ?_⟩
  · rw [← hrel.next]
    exact hbelow
  · obtain ⟨object', hcounted⟩ := Option.isSome_iff_exists.mp (hpresent address rfl)
    obtain ⟨references, hlogical⟩ := hrel.erasure.objects address object' hcounted
    obtain rfl := Option.some.inj (hlookup.symm.trans hlogical)
    exact hcell object' hcounted

/-- `AssumedCtors` of a logical state with itself gives `AssumedCtors` against every related
counted state (`Rel`). -/
theorem AssumedCtors.of_rel {params : List (Param .impure)} {ctors : List (Option CtorInfo)}
    {logical counted : Runtime.State} (h : AssumedCtors params ctors logical logical)
    (hrel : Rel logical counted) : AssumedCtors params ctors logical counted :=
  fun param info hzip hisRef value hread => (h param info hzip hisRef value hread).of_rel hrel

/-- `State.assume` keeps `Backed`, which depends on the variables and kinds of a state only. -/
theorem Backed.assume {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} (h : Backed state frame logical counted)
    (ctors : List (FVarId × CtorInfo)) :
    Backed (Ownership.State.assume state ctors) frame logical counted := by
  intro entry hmem value hread
  obtain ⟨⟨x, var⟩, hmem', rfl⟩ := List.mem_map.mp hmem
  rw [keys_assume]
  exact h (x, var) hmem' value hread

/-- `State.assume` keeps the kind and the definiteness of the record of every variable. -/
theorem get?_assume (state : Ownership.State) (ctors : List (FVarId × CtorInfo)) (x : FVarId) :
    ((Ownership.State.assume state ctors).get? x).map (fun var => (var.kind, var.definite)) =
      (state.get? x).map fun var => (var.kind, var.definite) := by
  induction state with
  | nil => rfl
  | cons entry rest ih =>
      simp only [Ownership.State.assume, Ownership.State.get?, List.map_cons,
        List.find?_cons] at ih ⊢
      cases entry.1 == x <;> simp only [Option.map_some, ih]

/-- `State.assume` keeps which variables take a token (`takesTokenAt`). -/
theorem takesTokenAt_assume (state : Ownership.State) (ctors : List (FVarId × CtorInfo))
    (x : FVarId) :
    takesTokenAt (Ownership.State.assume state ctors) x = takesTokenAt state x := by
  have h := get?_assume state ctors x
  unfold takesTokenAt
  cases h1 : (Ownership.State.assume state ctors).get? x <;> cases h2 : state.get? x <;>
    simp_all

/-- `State.assume` keeps which variables have a record that is not definite. -/
theorem get?_assume_definite (state : Ownership.State) (ctors : List (FVarId × CtorInfo))
    (x : FVarId) :
    ((Ownership.State.assume state ctors).get? x).any (!·.definite) =
      (state.get? x).any (!·.definite) := by
  have h := get?_assume state ctors x
  cases h1 : (Ownership.State.assume state ctors).get? x <;> cases h2 : state.get? x <;>
    simp_all

/-- `State.assume` keeps a state without flags (the premise of `NoSwitch.of_noFlags`). -/
theorem noFlags_assume {state : Ownership.State}
    (h : ∀ entry ∈ state, (entry.2.kind == .flag) = false) (ctors : List (FVarId × CtorInfo)) :
    ∀ entry ∈ Ownership.State.assume state ctors, (entry.2.kind == .flag) = false := by
  intro entry hmem
  obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
  exact h entry' hmem'

/-- `AssumedCtors` holds when no constructor is assumed. -/
theorem AssumedCtors.nil (params : List (Param .impure)) (logical counted : Runtime.State) :
    AssumedCtors params [] logical counted := by
  intro param info hmem
  simp at hmem

/-- `AssumedCtors` holds for the constructors that the empty list assumes of a declaration
`name` (`List.lookup` in `[]`), the default of the theorems that take `Ownership.check P W ctors`
with this premise; its type fixes `ctors` to `[]` where a caller leaves `ctors` open. -/
theorem AssumedCtors.lookup_nil (params : List (Param .impure)) (name : Name)
    (logical counted : Runtime.State) :
    AssumedCtors params ((([] : List (Name × List (Option CtorInfo))).lookup name).getD [])
      logical counted :=
  AssumedCtors.nil params logical counted

/-- Without assumed constructors, the entry state of the walk over a declaration
(`assumedState`) is the state of its parameters (`paramState`). -/
@[simp] theorem assumedState_nil (params : List (Param .impure)) :
    assumedState params [] = paramState params := by
  have hnil : paramCtors params [] = [] := by simp [paramCtors]
  rw [assumedState, hnil]
  exact List.map_id ..

/-- The walk over a body whose parameters `params` are bound in `bound` may start from `start`:
`start` is the records of the parameters with the constructors that some `ctors` assumes of them
(`assumedState`), and the values of the parameters point to cells of these constructors in
`bound` (`AssumedCtors`). -/
def StartsFrom (params : List (Param .impure)) (bound : Runtime.State)
    (start : Ownership.State) : Prop :=
  ∃ ctors, start = assumedState params ctors ∧ AssumedCtors params ctors bound bound

/-- The records of the parameters with no assumed constructor (`paramState`) are a start of the
walk at every bound state. -/
theorem startsFrom_paramState (params : List (Param .impure)) (bound : Runtime.State) :
    StartsFrom params bound (paramState params) :=
  ⟨[], (assumedState_nil params).symm, AssumedCtors.nil params bound bound⟩

/-- The checker's acceptance of a program with the parameter constructors that `ctors` assumes,
checking at its calls the constructors that `calls` assumes of the callees' parameters
(`Ownership.check P W ctors calls`; none by default), gives, for every declaration of the program
with a body, the walk over the body from the records of its parameters with these constructors
(`walkDecl`: `assumedState`, the fuel `codeFuel body + 1`, the join point entries of the witness,
and `calls`) that accepts it. -/
theorem check_body_assumed {P : Source.Program} {W : Witness}
    {ctors calls : List (Name × List (Option CtorInfo))}
    (hcheck : Ownership.check P W ctors calls = true)
    {d : Decl .impure} (hd : d ∈ P.decls) {body : Code .impure} (hval : d.value = .code body) :
    ∃ out, checkCodeWithFuel (codeFuel body + 1)
      { program := P, witness := W, entries := (W.joins.lookup d.name).getD [], calls }
      (assumedState d.params.toList ((ctors.lookup d.name).getD [])) body = .ok out := by
  have hdecl := List.all_eq_true.mp hcheck d hd
  cases h : checkCodeWithFuel (codeFuel body + 1)
      { program := P, witness := W, entries := (W.joins.lookup d.name).getD [], calls }
      (assumedState d.params.toList ((ctors.lookup d.name).getD [])) body with
  | ok out => exact ⟨out, rfl⟩
  | error rule =>
      exfalso
      revert hdecl
      simp only [checkDecl, walkDecl, hval, h]
      split
      · rename_i heq
        split at heq
        · revert heq
          cases d.params.all fun param => !param.borrow <;> nofun
        · cases heq
      · nofun

end CertiLean.Source.Ownership.Invariant
