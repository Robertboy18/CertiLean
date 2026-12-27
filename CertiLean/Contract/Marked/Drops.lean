/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Drops

/-!
# The call of a body with checked drops at marked positions

The call of a generated function whose body, on the contract route with count steps, drops its
big-number parameters with checked decrements, when only the arguments at marked positions of each
call are big numbers:

* `State.BigAtPositions`: every heap address among a list of values at an index of a list of
  positions (at every index when there is no list) is a big number below the heap frontier;
* `EvalArgs.exists_getElem?`: each value of an evaluated argument list is the value of the
  argument at its index;
* `State.DropsBig.evalArgsAt`: in a state with `State.DropsBig drops`, the values of arguments
  whose locals at the marked indices are in `drops` are big numbers at those indices;
* `countedCallIdsAt`, `mem_countedCallIdsAt`: the locals that the calls of a body pass at the
  positions that a marking of the callees gives;
* `countedBigArgumentsAt P marks`: the precondition of the calls of a module at a marking;
  `MarksClosed P marks`: a body drops or passes at a marked index only parameters at its own
  marked indices; `countedBigArgumentsAt_dropsPre`: at a closed marking,
  `countedBigArgumentsAt P marks` is a precondition of the drops at `countedCallIdsAt marks`
  (`DropsPre`), the premise `dropsPre` of `MpzGhost.Framed.countedDropsBodiesRefineOn`;
  `memberMarks P`: the marking of every index of a call of a declaration of `P`.

They refine the precondition `countedBigArguments` of the calls of a module with checked drops,
which asks a big number of every local that a body passes to a call of a declaration of the module
(`countedCallIds`): with `countedCallIdsAt marks code` in its place, `State.DropsBig.evalArgsAt` and
`mem_countedCallIdsAt` give `State.BigAtPositions (marks name)` at each call of the body, so a
parameter that the body neither drops nor passes at a marked position may be any value (an
accumulator list that a callee only passes on), and `countedBigArgumentsAt P marks` replaces
`countedBigArguments P`.

All results are operational refinement statements (compiler IR → C refinement) for every program.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `state.BigAtPositions positions values`: every heap address among `values` at an index that
`positions` contains (at every index when `positions = none`) is a big number below the heap
frontier of `state` (`State.BigAt`). -/
def State.BigAtPositions (state : State) (positions : Option (List Nat)) (values : List Value) :
    Prop :=
  ∀ ⦃index : Nat⦄ ⦃value : Value⦄, values[index]? = some value →
    (positions.all fun indices => indices.contains index) = true →
      ∀ ⦃address : Address⦄, value = .heap address → state.BigAt address

/-- At no marking (`none`), `State.BigAtPositions` is `State.BigValues`. -/
theorem State.bigAtPositions_none_iff {state : State} {values : List Value} :
    state.BigAtPositions none values ↔ state.BigValues values := by
  constructor
  · intro big value member address heap
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.1 member
    exact big found rfl heap
  · intro big index value found _ address heap
    exact big value (List.mem_of_getElem? found) heap

end CertiLean.Runtime

namespace CertiLean

open Lean Lean.Compiler.LCNF

/-- Each value of an evaluated argument list (`EvalArgs`) is the value (`EvalArg`) of the argument
at its index. -/
theorem EvalArgs.exists_getElem? {rt : RuntimeModel} {state : rt.State} :
    ∀ {arguments : List (Arg .impure)} {values : List rt.Value},
      EvalArgs rt state arguments values →
        ∀ {index : Nat} {value : rt.Value}, values[index]? = some value →
          ∃ argument, arguments[index]? = some argument ∧ EvalArg rt state argument value
  | _, _, .nil, _, _, found => by simp at found
  | _, _, .cons first _, 0, _, found => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact ⟨_, rfl, first⟩
  | _, _, .cons _ rest, _ + 1, _, found => by
      simp only [List.getElem?_cons_succ] at found ⊢
      exact EvalArgs.exists_getElem? rest found

end CertiLean

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- **The arguments of a call at marked positions on the decremented locals are big numbers.** In a
state with `State.DropsBig drops`, the values (`EvalArgs`) of arguments whose locals at the indices
of `positions` are in `drops` are `State.BigAtPositions positions`: an erased argument is no heap
address, and a local of `drops` that reads a heap address reads a big number. -/
theorem State.DropsBig.evalArgsAt {primitives : Primitives} {drops : List FVarId} {state : State}
    (big : state.DropsBig drops) {positions : Option (List Nat)} {arguments : List (Arg .impure)}
    {values : List Value}
    (among :
      ∀ ⦃index : Nat⦄ ⦃fvarId : FVarId⦄, arguments[index]? = some (.fvar fvarId) →
        (positions.all fun indices => indices.contains index) = true → fvarId ∈ drops)
    (evaluated : EvalArgs (model primitives) state arguments values) :
    state.BigAtPositions positions values := by
  intro index value found marked address heap
  obtain ⟨argument, argument_eq, evaluation⟩ := evaluated.exists_getElem? found
  cases argument with
  | erased =>
      rw [evaluation.erased_value] at heap
      cases heap
  | fvar fvarId =>
      have read := evaluation.fvar_read
      subst heap
      exact big (among argument_eq marked) read
  | type _ pure => cases pure

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `countedCallIdsAt marks code`: the locals that the full applications among the `let`
declarations of a body of the contract route with count steps (`ContractLine.countedLets`) pass as
arguments at the indices that `marks` gives for the callee (at every index when `marks` gives
`none`), in order. -/
def countedCallIdsAt (marks : Name → Option (List Nat)) (code : Code .impure) : List FVarId :=
  (ContractLine.countedLets code).flatMap fun declaration =>
    match declaration.value with
    | .fap name arguments =>
        arguments.toList.zipIdx.filterMap fun
          | (.fvar fvarId, index) =>
              if (marks name).all (fun indices => indices.contains index) then some fvarId
              else none
          | _ => none
    | _ => []

/-- Every local argument at a marked index of a full application among the `let` declarations of a
body is in `countedCallIdsAt`. -/
theorem mem_countedCallIdsAt {marks : Name → Option (List Nat)} {code : Code .impure}
    {declaration : LetDecl .impure} (member : declaration ∈ ContractLine.countedLets code)
    {name : Name} {arguments : Array (Arg .impure)}
    (value_eq : declaration.value = .fap name arguments)
    {index : Nat} {fvarId : FVarId} (argument : arguments.toList[index]? = some (.fvar fvarId))
    (marked : ((marks name).all fun indices => indices.contains index) = true) :
    fvarId ∈ countedCallIdsAt marks code := by
  simp only [countedCallIdsAt, List.mem_flatMap]
  refine ⟨declaration, member, ?_⟩
  rw [value_eq]
  exact List.mem_filterMap.2
    ⟨(Arg.fvar fvarId, index), List.mem_zipIdx_iff_getElem?.2 argument, by simpa using marked⟩

/-- `countedBigArgumentsAt P marks name values state`: the precondition of the calls of the module
`P` at the marking `marks`: for every declaration of `P` named `name` with a body `code`, the
arguments `values` are `State.BigParams` in `state` at the locals that `code` drops or passes at a
marked index (`countedDecIds code ++ countedCallIdsAt marks code`). A name that no declaration of
`P` has has no precondition. -/
def countedBigArgumentsAt (P : List (Decl .impure)) (marks : Name → Option (List Nat))
    (name : Name) (values : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) :
    Prop :=
  ∀ d ∈ P, d.name = name → ∀ code, d.value = .code code →
    state.BigParams (countedDecIds code ++ countedCallIdsAt marks code) d.params.toList values

/-- `MarksClosed P marks`: each parameter of a declaration of `P` with a body `code` whose name a
local of `countedDecIds code ++ countedCallIdsAt marks code` has is at an index that `marks` gives
for the declaration (every index at `none`): a body drops or passes at a marked index only the
parameters at its own marked indices. -/
def MarksClosed (P : List (Decl .impure)) (marks : Name → Option (List Nat)) : Prop :=
  ∀ d ∈ P, ∀ code, d.value = .code code →
    ∀ ⦃index : Nat⦄ ⦃parameter : Param .impure⦄, d.params.toList[index]? = some parameter →
      (∃ objectId ∈ countedDecIds code ++ countedCallIdsAt marks code,
          objectId.name = parameter.fvarId.name) →
        ((marks d.name).all fun indices => indices.contains index) = true

/-- At a closed marking (`MarksClosed`), values that are big numbers at the indices that `marks`
gives for `name` (`State.BigAtPositions`) are `countedBigArgumentsAt P marks name`. -/
theorem countedBigArgumentsAt_of_bigAtPositions {P : List (Decl .impure)}
    {marks : Name → Option (List Nat)} (closed : MarksClosed P marks) {name : Name}
    {values : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (big : state.BigAtPositions (marks name) values) :
    countedBigArgumentsAt P marks name values state := by
  intro d member same code value ⟨parameter, argument⟩ found named address heap
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.1 found
  rw [List.getElem?_zip_eq_some] at found
  exact big found.2 (same ▸ closed d member code value found.1 named) heap

/-- **At a closed marking, `countedBigArgumentsAt P marks` is a precondition of the drops at
`countedCallIdsAt marks`** (`DropsPre`). In every state with `State.DropsBig` at the locals that a
body drops or passes at a marked index, the arguments of its calls are big numbers at the marked
indices (`State.DropsBig.evalArgsAt`, `mem_countedCallIdsAt`), so they are
`countedBigArgumentsAt P marks` (`countedBigArgumentsAt_of_bigAtPositions`), and
`countedBigArgumentsAt P marks` asks `State.BigParams` at those locals: a parameter at an index that
`marks` does not give may be any value. -/
theorem countedBigArgumentsAt_dropsPre {P : List (Decl .impure)}
    {marks : Name → Option (List Nat)} (closed : MarksClosed P marks) :
    DropsPre P (countedCallIdsAt marks) (countedBigArgumentsAt P marks) where
  calls _ _ _ _ _ member _ _ value_eq primitives _ _ holds evaluated :=
    countedBigArgumentsAt_of_bigAtPositions closed
      (holds.evalArgsAt (primitives := primitives)
        (fun _ _ argument marked =>
          List.mem_append_right _ (mem_countedCallIdsAt member value_eq argument marked))
        evaluated)
  big _ member _ value _ _ held := held _ member rfl _ value

/-- `memberMarks P`: the marking that gives every index of a call of a declaration of `P` and no
index of a call of another name, so that `countedCallIdsAt (memberMarks P)` takes the locals that
`countedCallIds P` takes. -/
def memberMarks (P : List (Decl .impure)) (name : Name) : Option (List Nat) :=
  if P.any fun d => d.name == name then none else some []

end CertiLean.CompCert.V318.Concrete.Runtime
