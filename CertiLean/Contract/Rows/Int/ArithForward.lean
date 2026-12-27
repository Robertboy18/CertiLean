/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.ArithMarkedTables

/-!
# Helpers that return a marked parameter in the `Int` arithmetic table route

A helper in `names` may return one of its parameters if that parameter is at a position that
`marks` gives for the helper. At those positions the precondition `countedBigArgumentsAt` makes
the arguments big numbers.

* `unmarkedParams` lists the other parameters.
* `forwardingResult` runs `bigResultBodyAt` on a helper body, which may not return an unmarked
  parameter.
* `forwardingWarm` combines `forwardingResult` with the module checks `warmBigLetsModuleAt` and
  `closedMarks`, and requires that no name of `names` is in `reads`, the names with stored values.
* `forwardingLets` proves from these checks that every counted `let` of each body is a `BigLet` at
  the locals that the body drops or passes at a marked position, for any relation of closed calls.
  It needs a module without `del` and stored values only at names of `reads`.
* `Closing.Input.CalleeEntryReady.forwardingTables` uses `forwardingLets` to prove
  `CountedDropsWarmModuleCallRefinesOn` for a member of the arithmetic table route. The
  precondition is `countedBigArgumentsAt`, over the warm tables of `pointers` and `cells`. This is a
  refinement of the member's terminating runs.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF

/-- Parameters without a numeric guarantee at the call site. The result
validator excludes precisely these parameters from the returned locals. -/
def unmarkedParams (marks : Name → Option (List Nat)) (d : Decl .impure) :
    List (Param .impure) :=
  d.params.toList.zipIdx.filterMap fun (param, i) =>
    if (marks d.name).all (·.contains i) then none else some param

/-- A helper may forward a parameter at a checked numeric position.
Every other result and the accesses to stored values keep their usual checks. -/
def forwardingResult (P : List (Decl .impure)) (names reads : List Name)
    (marks : Name → Option (List Nat)) (d : Decl .impure) : Bool :=
  match d.value with
  | .code body => bigResultBodyAt P names marks reads (unmarkedParams marks d) body
  | _ => true

/-- Check the marked call positions and the result summaries together. -/
def forwardingWarm (P : List (Decl .impure)) (reads names : List Name)
    (marks : Name → Option (List Nat)) : Bool :=
  warmBigLetsModuleAt P reads names marks &&
    (P.all fun d => !names.contains d.name || forwardingResult P names reads marks d) &&
    closedMarks P marks && names.all fun name => !reads.contains name

/-- The marked values at an inner call include all forwarded parameters.
This also works for callers returning an argument without a local binding. -/
theorem forwardingLets {P : List (Decl .impure)} {reads names : List Name}
    {marks : Name → Option (List Nat)} (checked : warmBigLetsModuleAt P reads names marks = true)
    (members : (P.all fun d => !names.contains d.name || forwardingResult P names reads marks d) = true)
    (closed : MarksClosed P marks)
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
  have bodyChecks : ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      bigResultBodyAt P names marks reads (unmarkedParams marks d) body = true := by
    intro d member named body eq
    have ok := List.all_eq_true.mp members d member
    simpa [forwardingResult, eq, named] using ok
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
      (pre := fun name values state => state.BigAtPositions (marks name) values)
      (fun _ _ _ _ _ step named bounded entered _ heap =>
        bigResult_closedCallOn (ids := countedCallIdsAt marks) (plain := fun n => n ∉ reads)
          (pre := fun name values state => state.BigAtPositions (marks name) values)
          rfl callsBig (fun step => keeps.call step) keeps free unread
          (fun d md n b eq => by
            have h := bodyChecks d md n b eq
            simp only [bigResultBodyAt, Bool.and_eq_true] at h
            exact h.1.1)
          (fun d md n b eq => by
            have h := bodyChecks d md n b eq
            simp only [bigResultBodyAt, Bool.and_eq_true] at h
            exact unreadLets_sound h.1.2)
          (fun _ _ _ _ _ _ inBody _ _ eq _ _ _ big args =>
            big.evalArgsAt (fun _ _ arg mark => List.mem_append_left _
              (List.mem_append_right _ (mem_countedCallIdsAt inBody eq arg mark))) args)
          (fun d md n b eq _ _ big => by
            intro ⟨param, arg⟩ pair used addr heap
            obtain ⟨i, pair⟩ := List.mem_iff_getElem?.1 pair
            rw [List.getElem?_zip_eq_some] at pair
            apply big pair.2 _ heap
            obtain ⟨id, mem, same⟩ := used
            rcases List.mem_append.mp mem with inner | returned
            · exact closed d md b eq pair.1 ⟨id, inner, same⟩
            · -- The argument bound to a returned parameter must be marked.
              have h := bodyChecks d md n b eq
              simp only [bigResultBodyAt, Bool.and_eq_true] at h
              apply Classical.byContradiction
              intro unmarked
              have mem : param ∈ unmarkedParams marks d :=
                List.mem_filterMap.mpr ⟨(param, i), List.mem_zipIdx_iff_getElem?.2 pair.1,
                  by simp only [unmarked, ite_false]⟩
              exact of_decide_eq_true (List.all_eq_true.mp
                (List.all_eq_true.mp h.2 id returned) param mem) same.symm)
          (closedR _ _ _ _ _ step) named bounded entered heap)
      called named fun _ _ holds evaluated =>
        holds.evalArgsAt
          (fun _ _ argument marked =>
            List.mem_append_right _ (mem_countedCallIdsAt found called argument marked))
          evaluated

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

namespace Closing.Input
open CertiLean.EmitC.SemanticBridge
variable {input : Input}

/-- The arithmetic table route with checked forwarding summaries. -/
theorem CalleeEntryReady.forwardingTables
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base) {selection : ContractSelection}
    (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind) {drops : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      input.IntArithTablesCallees members links base projectionIds selection intSelected
        intIds arithSelected pointers cells drops)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name} {marks : Name → Option (List Nat)}
    (marked :
      forwardingWarm (members.map Input.declaration) (pointers.map (·.1) ++ cells.map (·.1))
        names marks = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsInt members links selection intSelected intIds arithSelected
        pointers cells declaration.name = some function) :
    CountedDropsWarmModuleCallRefinesOn
      (countedBigArgumentsAt (members.map Input.declaration) marks)
      (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
      (IntArithRun.extend base) MpzGhost.withMalloc input.program projectionIds
      (Closing.TablesWarm members input.program.input pointers cells value)
      (members.map Input.declaration) function declaration code := by
  simp only [forwardingWarm, Bool.and_eq_true] at marked
  have closed := closedMarks_sound marked.1.2
  exact countedDropsTablesWarmOn_of
    (base := IntArithRun.extend base) MpzGhost.withMalloc_framed
    (functions := input.contractModuleTableFunctionsInt members links selection intSelected intIds
      arithSelected pointers cells)
    (fun _ => rfl) undeclared callees notExtern lines value
    (forwardingLets marked.1.1.1 marked.1.1.2 closed
      (fun name mem => by simpa using List.all_eq_true.mp marked.2 name mem)
      (fun d dMember body isBody =>
        ContractLine.checkCountedWith_delFree (lines d dMember body isBody))
      fun _ => mem_names_of_tablesStored)
    (countedBigArgumentsAt_dropsPre closed)
    (fun entry entryHeap =>
      ready.countedIntArithPrimitivesRefineAt links linked
        isScalar sliced intSliced arithSliced notExtern
        (route := MpzGhost.mallocHeaded_route entry entryHeap))
    valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd
