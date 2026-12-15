/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.MarkedModule

/-!
# The test of a module at a marking of its call positions

The module `[push, wrap, cons]`:

* `push x acc := dec x; return acc` drops only its parameter at position 0;
* `wrap x acc := let r := push x acc; return r` passes its parameter `acc` to `push` at
  position 1;
* `cons x acc := let a := List.cons x acc; let r := push x a; return r` passes the constructed
  list `a` to `push` at position 1.

The route of `countedBigArguments` rejects the module: `a` is a local of a call of the module
(`countedCallIds`) and a constructor is no big number, so `countedBigLetsModule` is `false`
(`listModule_unmarked`); and its precondition asks `wrap` for a big number at `acc`
(`listModule_wrapAccumulator`). At the marking of position 0 of each declaration (`listMarks`),
the module passes `countedMarkedModule` (`listModule_marked`), the marked locals are `x` alone
(`consBody_callIdsAt`), the marking is closed (`listModule_closed`) and `countedBigArgumentsAt`
holds at every value of `acc` (`listModule_anyAccumulator`): the premises of
`Closing.Input.CalleeEntryReady.countedMarkedModuleCallRefinesOver_linked` that the kernel
decides. At `memberMarks`, the test is that of the route of `countedBigArguments`, which rejects
the module (`listModule_memberMarks`).

They are examples; the theorems they instantiate hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.MarkedModule

/-- The parameter `x : Nat`. -/
def numberParameter : Param .impure where
  fvarId := ⟨`x⟩
  binderName := `x
  type := .const ``Nat []
  borrow := false

/-- The parameter `acc : List Nat`. -/
def listParameter : Param .impure where
  fvarId := ⟨`acc⟩
  binderName := `acc
  type := .app (.const ``List [.zero]) (.const ``Nat [])
  borrow := false

/-- A declaration of the module with the parameters `x` and `acc`. -/
def listDeclaration (name : Name) (body : Code .impure) : Decl .impure where
  name := name
  levelParams := []
  type := .app (.const ``List [.zero]) (.const ``Nat [])
  params := #[numberParameter, listParameter]
  value := .code body
  inlineAttr? := none

/-- `dec x 1 true false none; return acc`. -/
def pushBody : Code .impure :=
  .dec ⟨`x⟩ 1 true false none (.return ⟨`acc⟩)

/-- `let r := push x acc; return r`. -/
def wrapBody : Code .impure :=
  .let
    { fvarId := ⟨`r⟩, binderName := `r, type := .app (.const ``List [.zero]) (.const ``Nat []),
      value := .fap `push #[.fvar ⟨`x⟩, .fvar ⟨`acc⟩] }
    (.return ⟨`r⟩)

/-- `let a := List.cons x acc; let r := push x a; return r`. -/
def consBody : Code .impure :=
  .let
    { fvarId := ⟨`a⟩, binderName := `a, type := .app (.const ``List [.zero]) (.const ``Nat []),
      value := .ctor { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
        #[.fvar ⟨`x⟩, .fvar ⟨`acc⟩] }
    (.let
      { fvarId := ⟨`r⟩, binderName := `r, type := .app (.const ``List [.zero]) (.const ``Nat []),
        value := .fap `push #[.fvar ⟨`x⟩, .fvar ⟨`a⟩] }
      (.return ⟨`r⟩))

/-- The module `[push, wrap, cons]`. -/
def listModule : List (Decl .impure) :=
  [listDeclaration `push pushBody, listDeclaration `wrap wrapBody,
    listDeclaration `cons consBody]

/-- The marking of position 0 of every call of a declaration of `listModule`, and of no
position of another call. -/
def listMarks (name : Name) : Option (List Nat) :=
  if listModule.any fun d => d.name == name then some [0] else some []

/-- The route of `countedBigArguments` rejects the module: the constructed list `a` of `cons` is
passed to a call of the module and is no big number. -/
theorem listModule_unmarked : countedBigLetsModule listModule [] = false := rfl

/-- At `memberMarks`, the test `countedMarkedModule` is that of the route of `countedBigArguments`
(`countedMarkedModule_memberMarks`), which rejects the module. -/
theorem listModule_memberMarks :
    countedMarkedModule listModule [] (memberMarks listModule) = false :=
  (countedMarkedModule_memberMarks listModule []).trans listModule_unmarked

/-- The locals of the call of `push` in `cons`: `x` and `a` at every position, `x` alone at
`listMarks`. -/
theorem consBody_callIdsAt :
    countedCallIds listModule consBody = [⟨`x⟩, ⟨`a⟩] ∧
      countedCallIdsAt listMarks consBody = [⟨`x⟩] :=
  ⟨rfl, rfl⟩

/-- **The module passes `countedMarkedModule` at `listMarks`**, decided by the kernel. -/
theorem listModule_marked : countedMarkedModule listModule [] listMarks = true := rfl

/-- The marking `listMarks` is closed (`closedMarks_sound`). -/
theorem listModule_closed : MarksClosed listModule listMarks :=
  closedMarks_sound (countedMarkedModule_sound listModule_marked).2.1

/-- At `listMarks`, the precondition of `wrap` holds at every value of `acc`: it asks a big
number at `x` alone (`countedBigArgumentsAt_of_bigAtPositions`). -/
theorem listModule_anyAccumulator {state : State} {number accumulator : Value}
    (big : ∀ ⦃address : Address⦄, number = .heap address → state.BigAt address) :
    countedBigArgumentsAt listModule listMarks `wrap [number, accumulator] state := by
  refine countedBigArgumentsAt_of_bigAtPositions listModule_closed ?_
  intro index value found marked address heap
  have positions : listMarks `wrap = some [0] := rfl
  rw [positions] at marked
  match index, found, marked with
  | 0, found, _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact big heap
  | _ + 1, _, marked => simp at marked

/-- The precondition of the route of `countedBigArguments` asks `wrap` for a big number at `acc`,
which it passes to a call of the module. -/
theorem listModule_wrapAccumulator {state : State} {number accumulator : Value}
    (held : countedBigArguments listModule `wrap [number, accumulator] state)
    {address : Address} (heap : accumulator = .heap address) : state.BigAt address :=
  held (listDeclaration `wrap wrapBody) (by simp [listModule]) rfl wrapBody rfl
    (listParameter, accumulator) (by simp [listDeclaration])
    ⟨⟨`acc⟩, by decide, rfl⟩ heap

end CertiLeanTest.Heap.MarkedModule

#print axioms CertiLeanTest.Heap.MarkedModule.listModule_marked
#print axioms CertiLeanTest.Heap.MarkedModule.listModule_anyAccumulator
#print axioms CertiLeanTest.Heap.MarkedModule.listModule_wrapAccumulator
