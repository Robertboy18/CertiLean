/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.MarkedWarm

/-!
# Calls whose results are big numbers, at a marking of the call positions

The module `[field, step]` over a structure parameter `p` and a number `n`:

* `field p n := let a := proj[0] p; let b := Int.add a n; return b` reads a field of `p`;
* `step p n := let r := field p n; let s := Int.add r n; dec r; return s` drops the result of a
  call of `field` on `p`.

`bigResult_closedCall` asks a big number of every argument, so it says nothing of a call of
`step` on a structure. At the marking of no position (`noMarks`) the module passes
`bigResultMembersAt` (`fieldModule_members`), the marking is closed (`fieldModule_closed`),
`countedBigArgumentsAt` holds at every argument of `step` (`step_anyArguments`), and every closed
call of `step` over the source primitives from a state below its heap frontier, on any
arguments, returns a big number (`step_resultsBig`, `bigResult_closedCallAt`): the shape of a
function that converts a structure to a number by a call and drops the number.

The module `cellModule` adds `cell p n := let c := k; let r := field p c; ...; dec r; return s`,
a call of `field` on the warm read of a stored value `k` (`cellStored`). With `k` among the reads,
it passes `warmBigLetsModuleAt` (`cellModule_warm`) and `bigResultMembersAt` (`cellModule_members`),
and every `let` of its bodies evaluates to a big number at the locals that the body drops, under
every call relation within its closed calls over the warm reads (`cellModule_bigLets`,
`warmBigLetsModuleAt_bigLet`). It passes the combined test `markedWarmModule` of the claim
`CalleeEntryReady.countedMarkedTablesModuleCallRefines_linked` (`cellModule_marked`), and fails it
when the read `k` is also among the names whose results the members may drop
(`cellModule_readNamed`). It passes it too at the marking `marksOf (closingMarks cellModule)` and
the names `markedNames` that certify computes (`cellModule_closingMarks`).

They are examples; the theorems they instantiate hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.MarkedResults

/-- The parameter `p : Int × Int`. -/
def pairParameter : Param .impure where
  fvarId := ⟨`p⟩
  binderName := `p
  type := mkApp2 (.const ``Prod [.zero, .zero]) (.const ``Int []) (.const ``Int [])
  borrow := true

/-- The parameter `n : Int`. -/
def numberParameter : Param .impure where
  fvarId := ⟨`n⟩
  binderName := `n
  type := .const ``Int []
  borrow := true

/-- A declaration of the module with the parameters `p` and `n`. -/
def fieldDeclaration (name : Name) (body : Code .impure) : Decl .impure where
  name := name
  levelParams := []
  type := .const ``Int []
  params := #[pairParameter, numberParameter]
  value := .code body
  inlineAttr? := none

/-- `let a := proj[0] p; let b := Int.add a n; return b`. -/
def fieldBody : Code .impure :=
  .let { fvarId := ⟨`a⟩, binderName := `a, type := .const ``Int [], value := .oproj 0 ⟨`p⟩ }
    (.let
      { fvarId := ⟨`b⟩, binderName := `b, type := .const ``Int [],
        value := .fap ``Int.add #[.fvar ⟨`a⟩, .fvar ⟨`n⟩] }
      (.return ⟨`b⟩))

/-- `let r := field p n; let s := Int.add r n; dec r 1 true false none; return s`. -/
def stepBody : Code .impure :=
  .let
    { fvarId := ⟨`r⟩, binderName := `r, type := .const ``Int [],
      value := .fap `field #[.fvar ⟨`p⟩, .fvar ⟨`n⟩] }
    (.let
      { fvarId := ⟨`s⟩, binderName := `s, type := .const ``Int [],
        value := .fap ``Int.add #[.fvar ⟨`r⟩, .fvar ⟨`n⟩] }
      (.dec ⟨`r⟩ 1 true false none (.return ⟨`s⟩)))

/-- The module `[field, step]`. -/
def fieldModule : List (Decl .impure) :=
  [fieldDeclaration `field fieldBody, fieldDeclaration `step stepBody]

/-- The marking of no position of any call. -/
def noMarks (_ : Name) : Option (List Nat) := some []

/-- **The module passes `bigResultMembersAt` at `[field, step]`, `noMarks` and no reads**,
decided by the kernel. -/
theorem fieldModule_members : bigResultMembersAt fieldModule [`field, `step] noMarks [] = true :=
  rfl

/-- The marking `noMarks` is closed for the module: no body drops, passes or returns a
parameter. -/
theorem fieldModule_closed : MarksClosed fieldModule noMarks := by
  intro d member code value_eq index parameter found ⟨objectId, objectMember, named⟩
  simp only [fieldModule, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> cases value_eq <;>
    simp only [fieldDeclaration, fieldBody, stepBody, countedDecIds, countedCallIdsAt,
      noMarks] at found objectMember <;>
    simp_all [ContractLine.countedLets, pairParameter, numberParameter, List.getElem?_cons]
    <;> (rcases index with _ | _ | _ <;> simp_all)
    <;> (subst found; simp at named)

/-- The body of every declaration of the module has no `del`. -/
theorem fieldModule_free :
    ∀ d ∈ fieldModule, ∀ body, d.value = .code body → CertiLean.DelFree body := by
  intro d member body value_eq
  simp only [fieldModule, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> cases value_eq
  · exact .let (.let .return)
  · exact .let (.let (.dec .return))

/-- At `noMarks`, the precondition of `step` holds at every argument: its body drops only the
local `r`, which is no parameter. -/
theorem step_anyArguments {state : State} {pair number : Value} :
    countedBigArgumentsAt fieldModule noMarks `step [pair, number] state := by
  intro d member same code value_eq binding entry ⟨objectId, objectMember, named⟩ _ _
  simp only [fieldModule, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · simp [fieldDeclaration] at same
  · cases value_eq
    simp [stepBody, countedDecIds, countedCallIdsAt, ContractLine.countedLets, noMarks]
      at objectMember
    subst objectMember
    simp [fieldDeclaration, pairParameter, numberParameter] at entry
    rcases entry with rfl | rfl <;> simp at named

/-- **The closed calls of `step` return big numbers on any arguments** from a state below its
heap frontier, a structure at `p` included (`bigResult_closedCallAt`). -/
theorem step_resultsBig {pair number : Value} {state finalState : State} {result : Value}
    (called :
      Source.closedCall (rt := model Source.Model.prims) fieldModule Source.Model.prims.call
        Source.Model.enter Source.Model.leave `step [pair, number] state finalState result)
    (bounded : state.HeapBelowNext) {address : Address} (heap : result = .heap address) :
    finalState.BigAt address :=
  bigResult_closedCallAt rfl
    (fun _ _ _ _ _ _ primitive bounded _ heap => Source.Model.Prim.bigAt primitive bounded heap)
    (fun called => Source.Model.prims_keepsBig.call called) Source.Model.prims_keepsBig
    fieldModule_free fieldModule_closed (fun _ _ => List.not_mem_nil)
    (bigResultMembersAt_sound fieldModule_members) called
    (by simp) bounded step_anyArguments heap

/-- `let c := k; let r := field p c; let s := Int.add r n; dec r 1 true false none; return s`:
a call of `field` on the warm read `c`. -/
def cellBody : Code .impure :=
  .let { fvarId := ⟨`c⟩, binderName := `c, type := .const ``Int [], value := .fap `k #[] }
    (.let
      { fvarId := ⟨`r⟩, binderName := `r, type := .const ``Int [],
        value := .fap `field #[.fvar ⟨`p⟩, .fvar ⟨`c⟩] }
      (.let
        { fvarId := ⟨`s⟩, binderName := `s, type := .const ``Int [],
          value := .fap ``Int.add #[.fvar ⟨`r⟩, .fvar ⟨`n⟩] }
        (.dec ⟨`r⟩ 1 true false none (.return ⟨`s⟩))))

/-- The module `[field, step, cell]`. -/
def cellModule : List (Decl .impure) :=
  fieldModule ++ [fieldDeclaration `cell cellBody]

/-- The stored value of `k`, the tagged `1`. -/
def cellStored (name : Name) : Option Value :=
  if name = `k then some (.tagged 1) else none

/-- **The module passes `warmBigLetsModuleAt` at the reads `[k]`**, decided by the kernel. -/
theorem cellModule_warm : warmBigLetsModuleAt cellModule [`k] [`field, `step] noMarks = true :=
  rfl

/-- The declarations `field` and `step` of the module pass `bigResultMembersAt` at the reads
`[k]`, decided by the kernel. -/
theorem cellModule_members :
    bigResultMembersAt cellModule [`field, `step] noMarks [`k] = true :=
  rfl

/-- **The module passes `markedWarmModule` at the reads `[k]`**, decided by the kernel. -/
theorem cellModule_marked : markedWarmModule cellModule [`k] [`field, `step] noMarks = true :=
  rfl

/-- **The module passes `markedWarmModule` at the marking and the names that certify computes**
(`closingMarks`, `markedNames`), decided by the kernel. -/
theorem cellModule_closingMarks :
    markedWarmModule cellModule [`k]
      (markedNames cellModule [`k] (marksOf (closingMarks cellModule)))
      (marksOf (closingMarks cellModule)) = true :=
  rfl

/-- The module fails `markedWarmModule` when the read `k` is among the names. -/
theorem cellModule_readNamed :
    markedWarmModule cellModule [`k] [`field, `step, `k] noMarks = false :=
  rfl

/-- The body of every declaration of the module has no `del`. -/
theorem cellModule_free :
    ∀ d ∈ cellModule, ∀ body, d.value = .code body → CertiLean.DelFree body := by
  intro d member body value_eq
  simp only [cellModule, fieldModule, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> cases value_eq
  · exact .let (.let .return)
  · exact .let (.let (.dec .return))
  · exact .let (.let (.let (.dec .return)))

/-- **The `let`s of the module evaluate to big numbers over the warm read of `k`** at the locals
that each body drops, under every call relation within the closed calls of the module
(`warmBigLetsModuleAt_bigLet`). -/
theorem cellModule_bigLets :
    ∀ R : Source.CallRel (model
        ((Source.Model.prims.withWarmCells cellStored).withPartialApply
          (GlobalInfo.ofDecls cellModule))),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := model
            ((Source.Model.prims.withWarmCells cellStored).withPartialApply
              (GlobalInfo.ofDecls cellModule)))
          cellModule
          ((Source.Model.prims.withWarmCells cellStored).withPartialApply
            (GlobalInfo.ofDecls cellModule)).call
          Source.Model.enter Source.Model.leave name arguments state finalState result) →
      ∀ d ∈ cellModule, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          BigLet
            { (Source.Model.prims.withWarmCells cellStored).withPartialApply
                (GlobalInfo.ofDecls cellModule) with call := R }
            (countedDecIds code ++ countedCallIdsAt noMarks code) declaration :=
  warmBigLetsModuleAt_bigLet cellModule_warm cellModule_members (closedMarks_sound rfl)
    (by simp) cellModule_free fun name found => by
      unfold cellStored at found
      split at found <;> simp_all

end CertiLeanTest.Heap.MarkedResults

#print axioms CertiLeanTest.Heap.MarkedResults.fieldModule_members
#print axioms CertiLeanTest.Heap.MarkedResults.step_resultsBig
#print axioms CertiLeanTest.Heap.MarkedResults.cellModule_bigLets
