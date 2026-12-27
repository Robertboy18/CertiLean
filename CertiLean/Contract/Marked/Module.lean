/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.FieldsModule
public import CertiLean.Contract.Marked.Drops

/-!
# The members of a module with checked drops at marked call positions

`CountedMarkedContractModuleCallRefinesOver marks` is `ContractModuleCallRefinesOn` at
`countedBigArgumentsAt P marks`: the arguments are big numbers at the parameters that the body
of the declaration drops or passes to a call at a position that the marking `marks` gives; every
other argument (an accumulator list that a body only passes on at an unmarked position) is any
value. The kernel decides one test of the module, `countedMarkedModule P names marks`, the
conjunction of

* `countedBigLetsModuleAt P names marks`: every `let` of every body has a destination that the
  body neither drops nor passes at a marked position, a `bigLetValue`, or a call of a name of
  `names` (`countedBigLetsModuleAt_sound`);
* `closedMarks P marks`: a body drops or passes at a marked position only parameters at its own
  marked positions (`closedMarks_sound`, the premise `MarksClosed` of
  `countedBigArgumentsAt_dropsPre`);
* `fullMarks P names marks`: every name of `names` that a declaration of `P` has is marked at
  every position, so the arguments of its calls are big numbers (`fullMarks_results`, the premise
  `results` of `MpzGhost.Framed.countedDropsBigBodiesRefineOn`).

`Closing.Input.CalleeEntryReady.countedMarkedModuleCallRefinesOver_linked` proves the claim at
the ghost `MpzGhost.withWord` for every module that passes the test: the bodies are
`MpzGhost.Framed.countedDropsBigBodiesRefineOn` at `countedCallIdsAt marks` and
`countedBigArgumentsAt P marks`, and the members are `Closing.Input.moduleCallRefinesOn`.

At the marking `memberMarks P` of every position of a call of the module, the locals, the
precondition and the `let` test are those of the route of `countedBigArguments`
(`countedCallIdsAt_memberMarks`, `countedBigArgumentsAt_memberMarks`,
`countedBigLetsModuleAt_memberMarks`), and `closedMarks` and `fullMarks` hold, so that the test
`countedMarkedModule` is `countedBigLetsModule` (`countedMarkedModule_memberMarks`) and every module
is closed at it (`closedMarks_sound` of `closedMarks_memberMarks`).

All results are operational refinement statements (compiler IR → C refinement) for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF

/-- `countedBigLetsModuleAt P names marks`: every body of the module `P` passes
`countedBigLets P names` at the locals that it drops or passes at a position that `marks` gives
(`countedBigLetsModuleAt_sound`). -/
def countedBigLetsModuleAt (P : List (Decl .impure)) (names : List Name)
    (marks : Name → Option (List Nat)) : Bool :=
  P.all fun d =>
    match d.value with
    | .code code => countedBigLets P names (countedDecIds code ++ countedCallIdsAt marks code) code
    | _ => true

/-- A module that passes `countedBigLetsModuleAt P names marks` satisfies the premise `bigLets`
of `MpzGhost.Framed.countedDropsBigBodiesRefineOn` at `ids = countedCallIdsAt marks`. -/
theorem countedBigLetsModuleAt_sound {P : List (Decl .impure)} {names : List Name}
    {marks : Name → Option (List Nat)} (checked : countedBigLetsModuleAt P names marks = true) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        (∀ objectId ∈ countedDecIds code ++ countedCallIdsAt marks code,
          objectId.name ≠ declaration.fvarId.name) ∨
          CertiLean.Runtime.bigLetValue P declaration.value = true ∨
          ∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names := by
  intro d member code value_eq
  have test := List.all_eq_true.mp checked d member
  rw [value_eq] at test
  exact countedBigLets_sound test

/-- `closedMarks P marks`: at each declaration of `P` with a body `code`, every parameter whose
name a local of `countedDecIds code ++ countedCallIdsAt marks code` has is at an index that
`marks` gives for the declaration (`closedMarks_sound`). -/
def closedMarks (P : List (Decl .impure)) (marks : Name → Option (List Nat)) : Bool :=
  P.all fun d =>
    match d.value with
    | .code code =>
        d.params.toList.zipIdx.all fun (parameter, index) =>
          !((countedDecIds code ++ countedCallIdsAt marks code).any fun objectId =>
              decide (objectId.name = parameter.fvarId.name)) ||
            (marks d.name).all fun indices => indices.contains index
    | _ => true

/-- A module that passes `closedMarks P marks` is closed at `marks` (`MarksClosed`). -/
theorem closedMarks_sound {P : List (Decl .impure)} {marks : Name → Option (List Nat)}
    (checked : closedMarks P marks = true) : MarksClosed P marks := by
  intro d member code value_eq index parameter found ⟨objectId, objectMember, named⟩
  have test := List.all_eq_true.mp checked d member
  rw [value_eq] at test
  have atIndex := List.all_eq_true.mp test (parameter, index) (List.mem_zipIdx_iff_getElem?.2 found)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at atIndex
  rcases atIndex with outside | marked
  · have inside : ((countedDecIds code ++ countedCallIdsAt marks code).any fun objectId =>
        decide (objectId.name = parameter.fvarId.name)) = true :=
      List.any_eq_true.2 ⟨objectId, objectMember, decide_eq_true named⟩
    rw [inside] at outside
    cases outside
  · exact marked

/-- `fullMarks P names marks`: `marks` gives every position (`none`) for every name of `names`
that a declaration of `P` has (`fullMarks_results`). -/
def fullMarks (P : List (Decl .impure)) (names : List Name)
    (marks : Name → Option (List Nat)) : Bool :=
  names.all fun name => !(P.any fun d => d.name == name) || (marks name).isNone

/-- A module that passes `fullMarks P names marks` satisfies the premise `results` of
`MpzGhost.Framed.countedDropsBigBodiesRefineOn` at `ids = countedCallIdsAt marks`: every local
that a body passes to a call of a name of `names` that a declaration of `P` has is in
`countedCallIdsAt marks` (`mem_countedCallIdsAt`). -/
theorem fullMarks_results {P : List (Decl .impure)} {names : List Name}
    {marks : Name → Option (List Nat)} (checked : fullMarks P names marks = true) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
        declaration.value = .fap name arguments → name ∈ names →
          (P.any fun d => d.name == name) = true →
            ∀ fvarId, Arg.fvar fvarId ∈ arguments.toList →
              fvarId ∈ countedCallIdsAt marks code := by
  intro _ _ code _ declaration found name arguments value_eq named inModule fvarId argument
  have test := List.all_eq_true.mp checked name named
  rw [inModule] at test
  have none_eq : marks name = none := Option.isNone_iff_eq_none.mp (by simpa using test)
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.1 argument
  exact mem_countedCallIdsAt found value_eq atIndex (by rw [none_eq]; rfl)

/-- `countedMarkedModule P names marks`: the test of the members of a module at the marking
`marks` (`countedMarkedModule_sound`): `countedBigLetsModuleAt`, `closedMarks` and `fullMarks`. -/
def countedMarkedModule (P : List (Decl .impure)) (names : List Name)
    (marks : Name → Option (List Nat)) : Bool :=
  countedBigLetsModuleAt P names marks && closedMarks P marks && fullMarks P names marks

/-- A module that passes `countedMarkedModule P names marks` passes its three tests. -/
theorem countedMarkedModule_sound {P : List (Decl .impure)} {names : List Name}
    {marks : Name → Option (List Nat)} (checked : countedMarkedModule P names marks = true) :
    countedBigLetsModuleAt P names marks = true ∧ closedMarks P marks = true ∧
      fullMarks P names marks = true := by
  simp only [countedMarkedModule, Bool.and_eq_true] at checked
  exact ⟨checked.1.1, checked.1.2, checked.2⟩

/-- At `memberMarks P`, the locals of a body at the marked positions are `countedCallIds P`: every
position of a call of a declaration of `P` and no position of another call. -/
theorem countedCallIdsAt_memberMarks (P : List (Decl .impure)) (code : Code .impure) :
    countedCallIdsAt (memberMarks P) code = countedCallIds P code := by
  simp only [countedCallIdsAt, countedCallIds]
  congr 1
  funext declaration
  generalize declaration.value = value
  cases value with
  | fap name arguments _ =>
    dsimp only
    cases inModule : P.any fun d => d.name == name
    · have marks_eq : memberMarks P name = some [] := by simp [memberMarks, inModule]
      rw [marks_eq]
      simp only [Bool.false_eq_true, ite_false]
      exact List.filterMap_eq_nil_iff.2 fun
        | (.fvar _, _), _ => rfl
        | (.erased, _), _ => rfl
        | (.type _ pure, _), _ => by cases pure
    · have marks_eq : memberMarks P name = none := by simp [memberMarks, inModule]
      rw [marks_eq]
      simp only [↓reduceIte]
      conv => rhs; rw [← List.zipIdx_map_fst 0 arguments.toList]
      rw [List.filterMap_map]
      congr 1
      funext entry
      rcases entry with ⟨argument, index⟩
      cases argument <;> rfl
  | _ => rfl

/-- At `memberMarks P`, `countedBigArgumentsAt` is `countedBigArguments P`. -/
theorem countedBigArgumentsAt_memberMarks (P : List (Decl .impure)) :
    countedBigArgumentsAt P (memberMarks P) = countedBigArguments P := by
  funext name values state
  simp only [countedBigArgumentsAt, countedBigArguments, countedCallIdsAt_memberMarks]

/-- At `memberMarks P`, `countedBigLetsModuleAt` is `countedBigLetsModule`. -/
theorem countedBigLetsModuleAt_memberMarks (P : List (Decl .impure)) (names : List Name) :
    countedBigLetsModuleAt P names (memberMarks P) = countedBigLetsModule P names := by
  simp only [countedBigLetsModuleAt, countedBigLetsModule, countedCallIdsAt_memberMarks]
  rfl

/-- Every module passes `fullMarks` at `memberMarks`: it gives every position of a call of a
declaration of the module. -/
theorem fullMarks_memberMarks (P : List (Decl .impure)) (names : List Name) :
    fullMarks P names (memberMarks P) = true := by
  refine List.all_eq_true.2 fun name _ => ?_
  cases inModule : P.any fun d => d.name == name <;> simp [memberMarks, inModule]

/-- Every module passes `closedMarks` at `memberMarks`: it gives every index of a call of a
declaration of the module. -/
theorem closedMarks_memberMarks (P : List (Decl .impure)) :
    closedMarks P (memberMarks P) = true := by
  refine List.all_eq_true.2 fun d member => ?_
  have named : (P.any fun e => e.name == d.name) = true :=
    List.any_eq_true.2 ⟨d, member, beq_self_eq_true _⟩
  split
  · exact List.all_eq_true.2 fun ⟨_, _⟩ _ => by simp [memberMarks, named]
  · rfl

/-- At `memberMarks P`, the test `countedMarkedModule` is `countedBigLetsModule`: every module of
the route of `countedBigArguments` passes it. -/
theorem countedMarkedModule_memberMarks (P : List (Decl .impure)) (names : List Name) :
    countedMarkedModule P names (memberMarks P) = countedBigLetsModule P names := by
  simp only [countedMarkedModule, countedBigLetsModuleAt_memberMarks, closedMarks_memberMarks,
    fullMarks_memberMarks, Bool.and_true]

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `ContractModuleCallRefinesOn` from the calls of `countedBigArgumentsAt P marks`: the arguments
are big numbers at the parameters that the body of the declaration of `P` named
`declaration.name` drops or passes to a call at a position that `marks` gives; every other
argument is any value. -/
def CountedMarkedContractModuleCallRefinesOver (marks : Name → Option (List Nat))
    (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractModuleCallRefinesOn (countedBigArgumentsAt P marks) base ghostOf program projectionIds P
    function declaration code

namespace Closing

namespace Input

variable {input : Input}

/-- **The members of a module with checked drops at marked call positions refine from big
arguments at the marked parameters, at the ghost `MpzGhost.withWord`.** For an input whose
`CalleeEntryReady` holds, the links and selection of
`CalleeEntryReady.countedContractModuleCallRefines_linked`, a base runtime `runtime` whose
`lean_is_scalar` layer is `isScalar`, the callees `callees` (`ModuleCallees`), members none of
whose declarations is named by a modeled extern (`notExtern`), bodies passing
`ContractLine.checkCountedWith drops excluded checked` (`lines`), the bodies of the names `names`
passing `bigResultBody` (`bodies`) and a marking `marks` at which the module passes
`countedMarkedModule` (`marked`, decided by the kernel), the function of a member refines its
body from the calls of `countedBigArgumentsAt P marks`
(`CountedMarkedContractModuleCallRefinesOver`). It is `moduleCallRefinesOn` at the bodies of
`MpzGhost.Framed.countedDropsBigBodiesRefineOn` at `ids = countedCallIdsAt marks`, with the
precondition `countedBigArgumentsAt_dropsPre` at the closed marking (`closedMarks_sound`), the
`let`s of `countedBigLetsModuleAt_sound` and the calls of `fullMarks_results`, whose primitive
calls are `CalleeEntryReady.countedModulePrimitivesRefineAt` at the headed ghost
(`MpzGhost.Framed.headed`) on every precondition (`CallsRefineAt.on`). It holds for every
program. -/
theorem CalleeEntryReady.countedMarkedModuleCallRefinesOver_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    (callees : input.ModuleCallees members links runtime projectionIds selection intIds drops)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    {marks : Name → Option (List Nat)}
    (marked : countedMarkedModule (members.map Input.declaration) names marks = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctions members links selection false intIds declaration.name =
        some function) :
    CountedMarkedContractModuleCallRefinesOver marks (fun _ => runtime) MpzGhost.withWord
      input.program projectionIds (members.map Input.declaration) function declaration code :=
  have sound := countedMarkedModule_sound marked
  moduleCallRefinesOn (base := fun _ => runtime)
    (fun entry entryHeap => (ready.countedModulePrimitivesRefineAt notExtern links linked isScalar
      sliced (MpzGhost.withWord_framed entry entryHeap).headed).on)
    (fun entry entryHeap =>
      (MpzGhost.withWord_framed entry entryHeap).countedDropsBigBodiesRefineOn (entry := entry) rfl
        (callees entry entryHeap) lines bodies (countedBigLetsModuleAt_sound sound.1)
        (fullMarks_results sound.2.2)
        (countedBigArgumentsAt_dropsPre (closedMarks_sound sound.2.1)))
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    (fun d found _ mapped => by
      obtain ⟨callee, rfl, _, functionLookup, _⟩ :=
        callees (BlockAllocation.entry .one) CertiLean.Runtime.Heap.empty d found
      cases Option.some.inj (functionLookup.symm.trans mapped)
      exact callee.parameters_length)
    member value mapped

end Input

end Closing

end CertiLean.EndToEnd
