/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.DropsOnceModule
public import CertiLean.Contract.Marked.Module
public import CertiLean.Contract.Marked.Results

/-!
# The members of a module with warm reads, at marked call positions

`warmBigLetsModule_bigLet` gives the `let`s of a module over the warm reads of stored values
(`Primitives.withWarmCells`) as `BigLet`s at the dropped locals and at every argument of a call of
the module, and admits no call of the module at those locals. A body that converts a structure
argument to a number by a call of the module and drops the number needs both: a call of the
module at a dropped local, and a structure at an argument of the callee. This module proves for
every program, state and run (not one example), at a marking `marks` of the call positions:

* `warmBigLetsModuleAt P reads names marks`: every body of `P` passes `countedBigLets P names` and
  `unreadLets reads` at the locals that it drops or passes at a marked position;
* `warmBigLetsModuleAt_bigLet`: when the declarations of `names` pass
  `bigResultMembersAt P names marks reads` and every name with a stored value is in `reads`, each
  `let` of a body of `P` is a `BigLet` at those locals under every call relation within the closed
  calls of `P` over the warm reads, a call of a name of `names` by `bigResult_closedCallAt`. It
  is the premise `bigLets` of `MpzGhost.Framed.countedDropsBodiesRefineOnWarm` at
  `ids = countedCallIdsAt marks`;
* `markedWarmModule`, `markedWarmModule_sound`: the test of the module that the kernel decides;
  at `memberMarks P` and no names it is `warmBigLetsModule` (`markedWarmModule_memberMarks`);
* `marksOf`, `closingMarks`, `markedNames`: the marking and the names that the contract module
  route takes;
* `Closing.mem_names_of_tablesStored`: the names with a stored value of the tables are theirs;
* `CountedMarkedTablesModuleCallRefines`,
  `Closing.Input.CalleeEntryReady.countedMarkedTablesModuleCallRefines_linked`: the members of a
  module with checked drops, ground statics and once reads that passes `markedWarmModule` refine
  from big arguments at the marked parameters, over the placed statics and the warm cells.

All results are operational refinement statements (compiler IR → C refinement) for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF

/-- `warmBigLetsModuleAt P reads names marks`: every body `code` of the module `P` passes
`countedBigLets P names` (`countedBigLetsModuleAt`) and `unreadLets reads` at the locals that it
drops or passes at a position that `marks` gives
(`countedDecIds code ++ countedCallIdsAt marks code`) (`warmBigLetsModuleAt_bigLet`). -/
def warmBigLetsModuleAt (P : List (Decl .impure)) (reads names : List Name)
    (marks : Name → Option (List Nat)) : Bool :=
  countedBigLetsModuleAt P names marks &&
    P.all fun d =>
      match d.value with
      | .code code => unreadLets reads (countedDecIds code ++ countedCallIdsAt marks code) code
      | _ => true

/-- **The `let`s of a module that passes `warmBigLetsModuleAt` evaluate to big numbers over the
warm reads, at a marking of the call positions.** Over the source primitives whose calls of the
names with a stored value in `stored` answer the warm read (`Primitives.withWarmCells`), with the
partial applications at the arities of `P`, for a module `P` without `del` (`free`) that passes
`warmBigLetsModuleAt P reads names marks` (`checked`), whose declarations named in `names` pass
`bigResultMembersAt P names marks reads` (`members`), at a marking `marks` closed for `P`
(`closed`), names `names` outside `reads` (`unread`) and every name with a stored value in `reads`
(`storedReads`): each `let` of the body of a declaration of `P` is a `BigLet` at the locals that
the body drops or passes at a marked position under every call relation `R` within the closed
calls of `P`. Its destination has the name of none of them (`BigLet.of_fresh`), or it calls no
name of `reads` (`unreadLets_sound`) and is one of `CertiLean.Runtime.bigLetValue P`, a call of
a modeled extern (`Primitives.withWarmCells_call_other`, `Source.Model.Prim.bigAt`;
`BigLet.of_bigCalls`), or a call of a name of `names` from arguments that are big at the marked
positions (`State.DropsBig.evalArgsAt`, `countedBigArgumentsAt_of_bigAtPositions`), whose result is
big (`bigResult_closedCallAt`, `BigLet.of_results`). It holds for every module. -/
theorem warmBigLetsModuleAt_bigLet {P : List (Decl .impure)} {reads names : List Name}
    {marks : Name → Option (List Nat)} (checked : warmBigLetsModuleAt P reads names marks = true)
    (members : bigResultMembersAt P names marks reads = true) (closed : MarksClosed P marks)
    (unread : ∀ name ∈ names, name ∉ reads)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {stored : Name → Option CertiLean.Runtime.Value}
    (storedReads : ∀ name, (stored name).isSome = true → name ∈ reads) :
    ∀ R : Source.CallRel (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P))),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)))
          P ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)).call
          Source.Model.enter Source.Model.leave name arguments state finalState result) →
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          CertiLean.Runtime.BigLet
            { (Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P) with
              call := R }
            (countedDecIds code ++ countedCallIdsAt marks code) declaration := by
  have callsBig :
      ∀ ⦃name : Name⦄, name ∉ reads → ∀ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state later : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        ((Source.Model.prims.withWarmCells stored).withPartialApply
            (GlobalInfo.ofDecls P)).call name values state later result →
          CertiLean.Runtime.State.HeapBelowNext state →
            ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
              CertiLean.Runtime.State.BigAt later address := by
    intro name outside values state later result step bounded address heap
    have other : stored name = none := by
      cases stored_eq : stored name with
      | none => rfl
      | some _ => exact absurd (storedReads name (by rw [stored_eq]; rfl)) outside
    have warmStep :
        (Source.Model.prims.withWarmCells stored).call name values state later result := step
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other other] at warmStep
    exact Source.Model.Prim.bigAt warmStep bounded heap
  have keeps :=
    (Source.Model.prims_keepsBig.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)
  intro R closedR d member code value_eq declaration found
  have test := checked
  simp only [warmBigLetsModuleAt, Bool.and_eq_true] at test
  have lets := countedBigLetsModuleAt_sound test.1 d member code value_eq declaration found
  have noReads := List.all_eq_true.mp test.2 d member
  rw [value_eq] at noReads
  rcases unreadLets_sound noReads declaration found with fresh | outside
  · exact CertiLean.Runtime.BigLet.of_fresh fresh
  rcases lets with fresh | big | ⟨callee, arguments, called, named⟩
  · exact CertiLean.Runtime.BigLet.of_fresh fresh
  · exact CertiLean.Runtime.BigLet.of_bigCalls rfl closedR big
      fun name arguments called => callsBig (outside name arguments called)
  · exact CertiLean.Runtime.BigLet.of_results
      (pre := countedBigArgumentsAt P marks)
      (fun _ _ _ _ _ step named bounded entered _ heap =>
        bigResult_closedCallAt rfl callsBig (fun step => keeps.call step) keeps free closed unread
          (bigResultMembersAt_sound members) (closedR _ _ _ _ _ step) named bounded entered heap)
      called named
      fun _ _ holds evaluated =>
        countedBigArgumentsAt_of_bigAtPositions closed
          (holds.evalArgsAt
            (fun _ _ argument marked =>
              List.mem_append_right _ (mem_countedCallIdsAt found called argument marked))
            evaluated)

/-- `markedWarmModule P reads names marks`: the module `P` passes `warmBigLetsModuleAt P reads
names marks`, its declarations named in `names` pass `bigResultMembersAt P names marks reads`,
`marks` is closed for `P` (`closedMarks`) and no name of `names` is in `reads`
(`markedWarmModule_sound`). -/
def markedWarmModule (P : List (Decl .impure)) (reads names : List Name)
    (marks : Name → Option (List Nat)) : Bool :=
  warmBigLetsModuleAt P reads names marks && bigResultMembersAt P names marks reads &&
    closedMarks P marks && names.all fun name => !reads.contains name

/-- A module that passes `markedWarmModule P reads names marks` passes its four tests. -/
theorem markedWarmModule_sound {P : List (Decl .impure)} {reads names : List Name}
    {marks : Name → Option (List Nat)} (checked : markedWarmModule P reads names marks = true) :
    warmBigLetsModuleAt P reads names marks = true ∧ bigResultMembersAt P names marks reads = true ∧
      MarksClosed P marks ∧ ∀ name ∈ names, name ∉ reads := by
  simp only [markedWarmModule, Bool.and_eq_true] at checked
  refine ⟨checked.1.1.1, checked.1.1.2, closedMarks_sound checked.1.2, fun name named => ?_⟩
  simpa using List.all_eq_true.mp checked.2 name named

/-- At `memberMarks P` and no names, the test `markedWarmModule` is `warmBigLetsModule`: the test
of the route of `countedBigArguments` over the warm reads. -/
theorem markedWarmModule_memberMarks (P : List (Decl .impure)) (reads : List Name) :
    markedWarmModule P reads [] (memberMarks P) = warmBigLetsModule P reads := by
  have members : bigResultMembersAt P [] (memberMarks P) reads = true :=
    List.all_eq_true.2 fun _ _ => rfl
  simp only [markedWarmModule, warmBigLetsModuleAt, countedBigLetsModuleAt_memberMarks,
    countedCallIdsAt_memberMarks, members, closedMarks_memberMarks, List.all_nil, Bool.and_true]
  refine Bool.eq_iff_iff.2 ?_
  simp only [countedBigLetsModule, warmBigLetsModule, Bool.and_eq_true, List.all_eq_true,
    ← forall_and]
  refine forall_congr' fun d => imp_congr_right fun _ => ?_
  cases d.value with
  | code code => exact Bool.and_eq_true_iff.symm
  | extern => exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- `marksOf entries`: the marking that gives the indices `indices` at the name of an entry
`(name, indices)` of `entries` (the first such entry) and no index at any other name. -/
def marksOf (entries : List (Name × List Nat)) (name : Name) : Option (List Nat) :=
  some ((entries.lookup name).getD [])

/-- One round of `closingMarks`: for each declaration of `P` with a body `code`, the indices of
its parameters whose names a local of `countedDecIds code ++ countedCallIdsAt (marksOf entries)
code` has. -/
def closingMarksStep (P : List (Decl .impure)) (entries : List (Name × List Nat)) :
    List (Name × List Nat) :=
  P.filterMap fun d => match d.value with
    | .code code =>
      let ids := countedDecIds code ++ countedCallIdsAt (marksOf entries) code
      some (d.name, (d.params.toList.zipIdx.filter fun entry =>
        ids.any (·.name == entry.1.fvarId.name)).map (·.2))
    | _ => none

/-- `closingMarksFrom P fuel entries`: `closingMarksStep P` from `entries` until a round changes
nothing, in at most `fuel` rounds. -/
def closingMarksFrom (P : List (Decl .impure)) :
    Nat → List (Name × List Nat) → List (Name × List Nat)
  | 0, entries => entries
  | fuel + 1, entries =>
    let next := closingMarksStep P entries
    if next == entries then entries else closingMarksFrom P fuel next

/-- The entries of the marking of the module `P` that the contract module route takes:
`closingMarksFrom` from no index, in two more rounds than the parameters of `P` (each round that
changes the entries adds an index). The kernel decides whether `marksOf (closingMarks P)` passes
`closedMarks P` (a part of `markedWarmModule`). -/
def closingMarks (P : List (Decl .impure)) : List (Name × List Nat) :=
  closingMarksFrom P ((P.map (·.params.size)).sum + 2) []

/-- `markedNamesFrom P reads marks fuel names`: the names of `names` at which the declarations of
`P` with that name pass `bigResultBodyAt P names marks reads`, from `names` until a round removes
no name, in at most `fuel` rounds. -/
def markedNamesFrom (P : List (Decl .impure)) (reads : List Name)
    (marks : Name → Option (List Nat)) : Nat → List Name → List Name
  | 0, names => names
  | fuel + 1, names =>
    let kept := names.filter fun name => P.all fun d =>
      d.name != name ||
        match d.value with
        | .code body => bigResultBodyAt P names marks reads d.params.toList body
        | _ => true
    if kept.length == names.length then names else markedNamesFrom P reads marks fuel kept

/-- The names of the module `P` that the contract module route takes at the reads `reads` and the
marking `marks`: `markedNamesFrom` from the names of `P` not in `reads`, in `P.length + 1` rounds.
The kernel decides whether they pass `bigResultMembersAt P names marks reads` (a part of
`markedWarmModule`). -/
def markedNames (P : List (Decl .impure)) (reads : List Name)
    (marks : Name → Option (List Nat)) : List Name :=
  markedNamesFrom P reads marks (P.length + 1)
    ((P.map (·.name)).filter fun name => !reads.contains name)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `CountedDropsTablesModuleCallRefines` from the calls of `countedBigArgumentsAt P marks`: the
arguments are big numbers at the parameters that the body of the declaration of `P` named
`declaration.name` drops or passes to a call at a position that `marks` gives; every other
argument is any value. -/
def CountedMarkedTablesModuleCallRefines (marks : Name → Option (List Nat))
    (program : CheckedProgram) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsTablesModuleCallRefinesOn (countedBigArgumentsAt P marks) program members pointers
    cells value P function declaration code

/-- A name with a stored value of the tables is a name of the table of statics or of the table
of once cells (`Closing.exists_mem_of_tablesStored`). -/
theorem Closing.mem_names_of_tablesStored {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {name : Name} (found : (Closing.tablesStored pointers cells value name).isSome = true) :
    name ∈ pointers.map (·.1) ++ cells.map (·.1) := by
  rcases Closing.exists_mem_of_tablesStored found with
    ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨pointer, pointerMember, rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨cellEntry, cellMember, rfl⟩))

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

/-- The callees of the members `members` of a module at both tables, for every entry block and
heap: each declaration of a member has a generated callee under the contract layer over the
dispatcher of `input.program` whose function is the one of `contractModuleTableFunctions`, whose
direct context is that of a member, under which no name of the tables is a standard extern, and
whose body is ready at the tables with the drops `drops` (the premise `callees` of
`CalleeEntryReady.countedDropsTablesModuleCallRefines_linked`). -/
def TablesCallees (input : Input) (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intIds : NatToIntClight.Identifiers)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (drops : Bool) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ∀ d ∈ members.map Input.declaration,
      ∃ callee : GeneratedCallee input.program
          (ContractLayer.extend (dispatcher input.program)
            (MpzGhost.withWord entry entryHeap).headed),
        callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
          input.contractModuleTableFunctions members links selection false intIds pointers
              cells d.name = some callee.lowered.function ∧
          (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
          (∀ pointer ∈ pointers, ∀ info cName,
            Direct.requireFunction callee.directContext pointer.1 = .ok info →
              info.callMode ≠ .standardExtern cName) ∧
          (∀ cellEntry ∈ cells, ∀ info cName,
            Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
              info.callMode ≠ .standardExtern cName) ∧
          CalleeBodyReadyWith input.programCertificate input.program
            (ContractLayer.extend (dispatcher input.program)
              (MpzGhost.withWord entry entryHeap).headed) dispatcherIds
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (input.contractModuleTableFunctions members links selection false intIds pointers
              cells)
            callee true pointers cells false drops callee.code

/--
**The members of a module with checked drops, ground statics and once reads refine from big
arguments at the marked parameters, over the placed statics and the warm cells (compiler IR → C refinement
under the contract scope).**

The premises of `CalleeEntryReady.countedDropsTablesModuleCallRefines_linked`, with the test
`warmBigLetsModule` replaced by a marking `marks` and names `names` at which the module passes
`markedWarmModule` at the names of the tables (`marked`, decided by the kernel): every member
refines under the closed calls of the module and the contracts over the stored values of the
tables, from the caller worlds where the statics are placed with the values `value` and the cells
are warm with them, from the calls of `countedBigArgumentsAt P marks`
(`CountedMarkedTablesModuleCallRefines`). An argument at a position that `marks` does not give may
be any value (a structure whose fields the member reads), and a member may drop the result of a
call of a name of `names`. It is `CalleeEntryReady.countedDropsTablesModuleCallRefinesOn_linked`
at `ids = countedCallIdsAt marks` with the precondition `countedBigArgumentsAt_dropsPre` at the
closed marking and the `let`s of `warmBigLetsModuleAt_bigLet` at the names of the entries
(`Closing.mem_names_of_tablesStored`), whose bodies have no `del`
(`ContractLine.checkCountedWith_delFree`). It holds for every program.
-/
theorem CalleeEntryReady.countedMarkedTablesModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees : input.TablesCallees members links selection intIds pointers cells drops)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name} {marks : Name → Option (List Nat)}
    (marked :
      markedWarmModule (members.map Input.declaration) (pointers.map (·.1) ++ cells.map (·.1))
        names marks = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctions members links selection false intIds pointers cells
        declaration.name = some function) :
    CountedMarkedTablesModuleCallRefines marks input.program members pointers cells value
      (members.map Input.declaration) function declaration code :=
  have sound := markedWarmModule_sound marked
  ready.countedDropsTablesModuleCallRefinesOn_linked links linked sliced undeclared callees
    notExtern lines value
    (warmBigLetsModuleAt_bigLet sound.1 sound.2.1 sound.2.2.1 sound.2.2.2
      (fun d dMember body isBody =>
        ContractLine.checkCountedWith_delFree (lines d dMember body isBody))
      fun _ => mem_names_of_tablesStored)
    (countedBigArgumentsAt_dropsPre sound.2.2.1) valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd
