/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Big.Results
public import CertiLean.Contract.Marked.Drops

/-!
# The calls whose results are big numbers, at marked call positions

`bigResult_closedCall` asks a big number of every argument of a call of a declaration whose result
a body drops, passes or returns. A callee that only reads the fields of an argument (a structure)
needs no big number there. This module proves the same for every program, state and run (not one
example) at a marking `marks` of the positions of the calls (`countedBigArgumentsAt`):

* `State.BigParams.append_of_fresh`: `State.BigParams` extends to locals whose names no parameter
  has;
* `unreadLets reads drops code`, `unreadLets_sound`: the `let`s with a destination among `drops`
  call no name of `reads`;
* `bigResultBodyAt P names marks reads parameters code`: the shape of
  `ContractLine.checkCountedWith true [] []`, at each `let` a destination that the body neither
  drops, passes at a marked position nor returns, or else a `CertiLean.Runtime.bigLetValue P`
  or a call of a name of `names`, and no call of a name of `reads`; no returned local with the
  name of a parameter;
* `bigResult_closedCallAt`: at a closed marking (`MarksClosed`), when every declaration of `P`
  named in `names` passes `bigResultBodyAt`, every closed call of `P` of a name of `names` from a
  state below its heap frontier under `countedBigArgumentsAt P marks` returns a big number at
  every heap address of its result (`bigResult_closedCallOn` at `countedCallIdsAt marks`);
* `bigResultMembersAt`, `bigResultMembersAt_sound`: the test of the module that the kernel
  decides.

All results are operational refinement statements (compiler IR → C refinement) for every program.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `State.BigParams` at `drops` extends to `drops ++ fresh` when no parameter has the name of a
local of `fresh`. -/
theorem State.BigParams.append_of_fresh {state : State} {drops fresh : List FVarId}
    {parameters : List (Param .impure)} {arguments : List Value}
    (big : state.BigParams drops parameters arguments)
    (unnamed : ∀ objectId ∈ fresh, ∀ parameter ∈ parameters,
      parameter.fvarId.name ≠ objectId.name) :
    state.BigParams (drops ++ fresh) parameters arguments := by
  intro pair member ⟨objectId, found, same⟩
  rcases List.mem_append.1 found with inDrops | inFresh
  · exact big pair member ⟨objectId, inDrops, same⟩
  · exact absurd same.symm (unnamed objectId inFresh pair.1 (List.of_mem_zip member).1)

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF

/-- `unreadLets reads drops code`: each `let` of `code` on the contract route with count steps
(`ContractLine.countedLets`) whose destination has the name of a local of `drops` calls no name of
`reads` (`unreadLets_sound`). -/
def unreadLets (reads : List Name) (drops : List FVarId) (code : Code .impure) : Bool :=
  (ContractLine.countedLets code).all fun declaration =>
    drops.all (fun objectId => decide (objectId.name ≠ declaration.fvarId.name)) ||
      match declaration.value with
      | .fap callee _ => !reads.contains callee
      | _ => true

/-- A body that passes `unreadLets reads drops`: each of its `let`s has a destination with the
name of no local of `drops`, or calls no name of `reads`. -/
theorem unreadLets_sound {reads : List Name} {drops : List FVarId} {code : Code .impure}
    (checked : unreadLets reads drops code = true) :
    ∀ declaration ∈ ContractLine.countedLets code,
      (∀ objectId ∈ drops, objectId.name ≠ declaration.fvarId.name) ∨
        ∀ callee arguments, declaration.value = .fap callee arguments → callee ∉ reads := by
  intro declaration found
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked declaration found) with
    fresh | unread
  · exact Or.inl fun objectId member =>
      of_decide_eq_true (List.all_eq_true.mp fresh objectId member)
  · refine Or.inr fun callee arguments value_eq => ?_
    rw [value_eq] at unread
    simpa using unread

/-- `bigResultBodyAt P names marks reads parameters code`: the test of a body `code` with
parameters `parameters` of a declaration of `names` at the marking `marks`
(`bigResult_closedCallAt`): `code` passes `ContractLine.checkCountedWith true [] []`, each of its
`let`s passes `countedBigLets P names` at the locals that it drops (`countedDecIds`), passes at a
marked position (`countedCallIdsAt marks`) or returns (`countedReturnIds`), each `let` with a
destination among those locals calls no name of `reads` (`unreadLets`), and no returned local
has the name of a parameter. -/
def bigResultBodyAt (P : List (Decl .impure)) (names : List Name)
    (marks : Name → Option (List Nat)) (reads : List Name) (parameters : List (Param .impure))
    (code : Code .impure) : Bool :=
  ContractLine.checkCountedWith true [] [] code &&
    countedBigLets P names
      (countedDecIds code ++ countedCallIdsAt marks code ++ countedReturnIds code) code &&
    unreadLets reads (countedDecIds code ++ countedCallIdsAt marks code ++ countedReturnIds code)
      code &&
    (countedReturnIds code).all fun objectId =>
      parameters.all fun parameter => decide (parameter.fvarId.name ≠ objectId.name)

/--
**The calls of the declarations whose bodies return big numbers return big numbers, at a marking
of the call positions.**

For primitives whose literals are those of the source model (`literal_eq`) and that keep the big
numbers (`primitivesKeep`), a call table `prim` whose calls keep the big numbers (`primKeep`) and
return big numbers from a state below its heap frontier at every name outside `reads`
(`callsBig`; the calls of `reads`, such as the reads of stored values, may return any value), a
module `P` without `del` (`free`), a marking `marks` closed for `P` (`closed`, `MarksClosed`) and
names `names` outside `reads` (`unread`) whose declarations in `P` pass
`bigResultBodyAt P names marks reads` (`bodies`): every closed call of `P` over
`prim` (`Source.closedCall`) of a name of `names` from a state below its heap frontier under
`countedBigArgumentsAt P marks` returns a big number at every heap address of its result. An
argument at a position that `marks` does not give may be any value (a structure whose fields the
callee reads). It is `bigResult_closedCallOn` at `countedCallIdsAt marks`: the calls of a body on a
state with big numbers at its dropped, marked and returned locals are calls of
`countedBigArgumentsAt P marks` (`State.DropsBig.evalArgsAt`, `mem_countedCallIdsAt`,
`countedBigArgumentsAt_of_bigAtPositions`), and its arguments are `State.BigParams` at those locals
since no returned local is a parameter (`State.BigParams.append_of_fresh`). It holds for every
program.
-/
theorem bigResult_closedCallAt {primitives : CertiLean.Runtime.Primitives}
    (literal_eq : primitives.literal = CertiLean.Runtime.LiteralEvaluation
      CertiLean.RuntimeLimits.lean64)
    {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    {reads : List Name}
    (callsBig :
      ∀ ⦃name : Name⦄, name ∉ reads → ∀ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state later : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        prim name values state later result →
          CertiLean.Runtime.State.HeapBelowNext state →
            ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
              CertiLean.Runtime.State.BigAt later address)
    (primKeep :
      ∀ {name arguments} {state state' : CertiLean.Runtime.State} {result},
        prim name arguments state state' result →
          CertiLean.Runtime.State.KeepsBigBelow state state')
    (primitivesKeep : primitives.KeepsBig)
    {P : List (Decl .impure)}
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {marks : Name → Option (List Nat)} (closed : MarksClosed P marks) {names : List Name}
    (unread : ∀ name ∈ names, name ∉ reads)
    (bodies : ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      bigResultBodyAt P names marks reads d.params.toList body = true)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (called :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        Source.Model.enter Source.Model.leave name arguments state finalState result) :
    name ∈ names → CertiLean.Runtime.State.HeapBelowNext state →
      countedBigArgumentsAt P marks name arguments state →
        ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
          CertiLean.Runtime.State.BigAt finalState address :=
  bigResult_closedCallOn (ids := countedCallIdsAt marks) (plain := fun name => name ∉ reads)
    literal_eq callsBig primKeep primitivesKeep free unread
    (fun d member named body value_eq => by
      have checked := bodies d member named body value_eq
      simp only [bigResultBodyAt, Bool.and_eq_true] at checked
      exact checked.1.1)
    (fun d member named body value_eq => by
      have checked := bodies d member named body value_eq
      simp only [bigResultBodyAt, Bool.and_eq_true] at checked
      exact unreadLets_sound checked.1.2)
    (fun _ _ _ _ _ _ found _ _ value_eq _ _ _ holds evaluated =>
      countedBigArgumentsAt_of_bigAtPositions closed
        (holds.evalArgsAt
          (fun _ _ argument marked =>
            List.mem_append_left _
              (List.mem_append_right _ (mem_countedCallIdsAt found value_eq argument marked)))
          evaluated))
    (fun d member named body value_eq _ _ held => by
      have checked := bodies d member named body value_eq
      simp only [bigResultBodyAt, Bool.and_eq_true] at checked
      refine (held d member rfl body value_eq).append_of_fresh fun objectId found parameter
        isParameter => ?_
      have test := List.all_eq_true.mp (List.all_eq_true.mp checked.2 objectId found) parameter
        isParameter
      exact of_decide_eq_true test)
    called

/-- `bigResultMembersAt P names marks reads`: every declaration of `P` named in `names` whose
value is a body has a body that passes `bigResultBodyAt P names marks reads` at its parameters
(`bigResultMembersAt_sound`). -/
def bigResultMembersAt (P : List (Decl .impure)) (names : List Name)
    (marks : Name → Option (List Nat)) (reads : List Name) : Bool :=
  P.all fun d => !names.contains d.name ||
    match d.value with
    | .code body => bigResultBodyAt P names marks reads d.params.toList body
    | _ => true

/-- A module that passes `bigResultMembersAt P names marks reads` satisfies the premise `bodies` of
`bigResult_closedCallAt` at `names`, `marks` and `reads`. -/
theorem bigResultMembersAt_sound {P : List (Decl .impure)} {names : List Name}
    {marks : Name → Option (List Nat)} {reads : List Name}
    (checked : bigResultMembersAt P names marks reads = true) :
    ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      bigResultBodyAt P names marks reads d.params.toList body = true := by
  intro d member named body value_eq
  have test := List.all_eq_true.mp checked d member
  rw [value_eq, List.contains_iff_mem.mpr named] at test
  simpa using test

end CertiLean.CompCert.V318.Concrete.Runtime
