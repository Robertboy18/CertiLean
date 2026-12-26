/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.CallsMeetAt
import CertiLean.Tactic.Axioms
import CertiLean.Contract.Ownership.DeepRun
import CertiLeanTest.Ownership.FieldTypes
import CertiLeanTest.Ownership.CasesFitLayout
import CertiLean.Source.Ownership.JoinCases
import CertiLeanTest.Ownership.JoinTyped

section

/-!
# A call inside a join point meets a condition

The body `jp exit := return x; let y := g; jmp exit` declares a join point, calls `g` without
arguments and jumps to the join point, the shape of a reset block whose call runs before the jump
to its reuse join point. `body_callsMeet`: in every runtime model, every condition `S` that holds
at `g` without arguments in every state meets `CallsMeetAt` at this body, so a run of it is a run
under the calls restricted to `S` (`exec_restrictCallsAt`). The condition true at every call is
an instance. These are single examples; the theorems hold for every runtime model, condition, join
environment, state and code.
-/

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.Source.Ownership.Invariant

namespace CertiLeanTest.Ownership.CallsMeetAt

/-- The join point `exit` without parameters, whose body returns `x`. -/
def exitJoin : FunDecl .impure :=
  .mk ⟨`exit⟩ `exit #[] (.const `Nat []) (.return ⟨`x⟩)

/-- The call `let y := g`. -/
def callLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := .const `Nat [], value := .fap `g #[] }

/-- `jp exit := return x; let y := g; jmp exit`. -/
def body : Code .impure :=
  .jp exitJoin (.let callLet (.jmp ⟨`exit⟩ #[]))

/-- The calls of every run of `body` meet every condition that holds at `g` without arguments. -/
theorem body_callsMeet (rt : RuntimeModel) (S : Name → List rt.Value → rt.State → Prop)
    (holds : ∀ state, S `g [] state) (joins : JoinEnv) (state : rt.State) :
    CallsMeetAt rt S joins state body := by
  refine .joinPoint (.let (fun f args value_eq values arguments => ?_) fun _ _ _ =>
    .jump fun decl _ _ join _ _ => ?_)
  · simp only [callLet, LetValue.fap.injEq] at value_eq
    obtain ⟨rfl, rfl⟩ := value_eq
    cases arguments
    exact holds _
  · have decl_eq : decl = exitJoin := by
      simp only [JoinEnv.insert, exitJoin, FunDecl.fvarId, beq_self_eq_true, ite_true,
        Option.some.injEq] at join
      exact join.symm
    subst decl_eq
    exact .return

/-- So a run of `body` is a run under the calls restricted to such a condition. -/
example (rt : RuntimeModel) (S : Name → List rt.Value → rt.State → Prop)
    (holds : ∀ state, S `g [] state) (joins : JoinEnv) (state : rt.State)
    (result : ExecResult rt) (run : Exec rt joins state body result) :
    Exec (Source.withCall rt fun f vs s s' v => rt.call f vs s s' v ∧ S f vs s) joins
      state body (Source.ExecResult.withCall rt _ result) :=
  exec_restrictCallsAt run (body_callsMeet rt S holds joins state)

/-- The condition true at every call is an instance. -/
example (rt : RuntimeModel) (joins : JoinEnv) (state : rt.State) :
    CallsMeetAt rt (fun _ _ _ => True) joins state body :=
  body_callsMeet rt _ (fun _ => trivial) joins state

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exec_restrictCallsAt

end CertiLeanTest.Ownership.CallsMeetAt

end

section

/-!
# An instance of the runs that keep the field types of the heap

At the type `P` with one constructor `P.mk` of one object field of type `S` (module
`CertiLeanTest.Ownership.FieldTypes`: `pairLayouts`, `pairFields`, `pairCtors`, `projState`), the
code `projCode`, `let y := oproj[0] x; oset x[0] := y; return y` at `x : P`, `y : S`, under the
primitives of the source model and calls without a step (`noCalls`). Each theorem below is one
instance of a general theorem of `CertiLean.Contract.Ownership.DeepRun`, with its premises:

* `projCode_checked`: `layoutCheckedLets` at `letDeeps` and `osetsChecked` at `objectSetTyped`
  accept `projCode`. `storeSelf_rejected`: `osetsChecked` rejects `oset x[0] := x` (`x` has the
  type `P`, the field the type `S`), and `layoutCheckedLets` at `letDeeps` rejects
  `let x := oproj[0] x` (it binds `x : P` to a field of type `S`).
* `projCode_casesFit`: `CasesFit.ofDeeps` at the condition `DeepsHold`, from `proj_deepsHold`.
* `projCode_run`: a run of `projCode` from `projState` that returns `.tagged 0`.
* `projCode_restrict`: `exec_deepsRestrict` at that run, at calls of no declaration.
* `projCode_deeps`: `exec_deepsHold` at that run under the closed calls of the program without
  declarations (`externCalls`), whose premises on the calls hold by `closedCall_cellsKept` and
  `closedCall_keepsLocals`: the run returns in a state of `DeepsHold`.
* `callCode_checked`: `layoutCheckedLets` at `letDeepsCall` accepts `callCode`,
  `let y := f x; return y`, at the signature `callSignature` (module
  `CertiLeanTest.Ownership.FieldTypes`) and rejects it at no signature; `letDeepsCall` rejects
  `let y := f x` at `x : S` (the argument fails the signature, and `y` has no type).
  `callCode_run`: a run of `callCode` under the calls of `constCall`; `callCode_returnRead`:
  `exec_returnRead` at it (the run returns the value of a variable of the type `S`).
  `callCode_deeps`: `exec_deepsCall` at a run of `callCode` under the calls of `constCall`
  (`constCall_typed`): the run returns in a state of `DeepsAbove` above a base typing that types
  the cell `P`.
* `u8_cellsKept`: `closedCall_cellsKept` at a program of one declaration without object stores
  (`u8Program`).
* `projCode_known`: `exec_deepsKnown` at the run `projCode_run` under `externCalls`
  (`knownCheckedLets` at `letKnown` accepts `projCode` with no known tag).
* `proj_writeKnown`: `projectionKnown` accepts `let y := oproj[0] x` at the known tag 0 of `x`,
  and `DeepsHold.writeProjectionKnown` keeps `DeepsHold` from `projState`, where `TagsKnown` holds
  at that tag (`TagsKnown.cons`, `TagsKnown.nil`).
* `twoCode_known`: at a type `T` of two constructors whose field 0 has the type `S` at tag 0 and
  `P` at tag 1, `knownCheckedLets` at `letKnown` accepts `let y := oproj[0] x` at `y : S` in the
  alternative of tag 0 of a `cases` of `x : T`; `layoutCheckedLets` at `letDeeps` rejects that
  code (the field types differ between the tags), and `knownCheckedLets` rejects the projection in
  the alternative of tag 1 and outside the `cases`.
-/

namespace CertiLeanTest.Ownership.DeepRun

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.FieldTypes
open CertiLean (Exec JoinEnv)
open CertiLean.Source (CallRel ghostRC withCall)

/-- `let y := oproj[0] x; oset x[0] := y; return y`. -/
def projCode : Code .impure :=
  .let projLet (.oset ⟨`x⟩ 0 (.fvar ⟨`y⟩) (.return ⟨`y⟩))

/-- Calls without a step, in the source model. -/
abbrev noCalls : CallRel (ghostRC (model CertiLean.Source.Model.prims)) :=
  fun _ _ _ _ _ => False

/-- `layoutCheckedLets` at `letDeeps` (the `let` passes `projectionTyped`) and `osetsChecked` at
`objectSetTyped` (`y` has the type `S` of the field) accept `projCode` at `x : P`, `y : S`. -/
theorem projCode_checked :
    layoutCheckedLets (fun _ _ => true) (letDeeps pairCtors pairLayouts pairFields projTypes)
        projTypes projCode = true ∧
      osetsChecked (objectSetTyped pairCtors pairLayouts pairFields projTypes) projCode = true := by
  decide

/-- `osetsChecked` at `objectSetTyped` rejects `oset x[0] := x; return x`, and
`layoutCheckedLets` at `letDeeps` rejects `let x := oproj[0] x; return x`, at `x : P`, `y : S`. -/
theorem storeSelf_rejected :
    osetsChecked (objectSetTyped pairCtors pairLayouts pairFields projTypes)
        (.oset ⟨`x⟩ 0 (.fvar ⟨`x⟩) (.return ⟨`x⟩)) = false ∧
      layoutCheckedLets (fun _ _ => true) (letDeeps pairCtors pairLayouts pairFields projTypes)
        projTypes (.let { projLet with fvarId := ⟨`x⟩, binderName := `x } (.return ⟨`x⟩)) =
          false := by
  decide

/-- `CasesFit.ofDeeps` at the condition `DeepsHold` of `projCode` from `projState`, under the
primitives of the source model (`prims_keepsCells`, `prims_keepsLocals`) and `noCalls`. -/
theorem projCode_casesFit :
    CasesFit (withCall (ghostRC (model CertiLean.Source.Model.prims)) noCalls)
      (fun state _ _ => DeepsHold pairLayouts pairFields projTypes state) (fun _ _ _ => True)
      projState projCode :=
  CasesFit.ofDeeps prims_keepsCells prims_keepsLocals (fun _ _ _ _ _ h => h.elim)
    (fun _ _ _ _ _ h => h.elim) pair_ctors (c := fun _ _ => true)
    (fun _ _ _ h _ _ _ _ _ _ _ _ _ => h) projCode (fun _ _ _ _ => trivial) projCode_checked.1
    projCode_checked.2 projState proj_deepsHold

/-- A run of `projCode` from `projState`, under every calls `R`: the projection reads `.tagged 0`,
the store writes it back into the cell of `x`, and the run returns it. -/
theorem projCode_run (R : CallRel (ghostRC (model CertiLean.Source.Model.prims))) : ∃ final,
    Exec (withCall (ghostRC (model CertiLean.Source.Model.prims)) R) JoinEnv.empty
      projState projCode (.returned (.tagged 0) final) := by
  have hx : (projState.write projLet.fvarId (.tagged 0)).read ⟨`x⟩ = some (.heap 0) := by
    rw [State.read_write_of_name_ne _ _ _ _ (by decide)]
    simp only [projState, State.read_write, ite_true]
  have hy : (projState.write projLet.fvarId (.tagged 0)).read ⟨`y⟩ = some (.tagged 0) := by
    simp only [projLet, State.read_write, ite_true]
  have hset : ObjectSet (.heap 0) 0 (.tagged 0) (projState.write projLet.fvarId (.tagged 0)) _ :=
    .constructor pairState_heap rfl (by decide) trivial
  exact ⟨_, .letStep (pair_writeProjection _ R).1
    (.objectSet hx (.fvar hy) hset (.return hy))⟩

/-- `exec_deepsRestrict` at the run `projCode_run` under `noCalls`: it is a run under the calls of `noCalls` at
values with `CallLayouts` at no declaration. -/
theorem projCode_restrict : ∃ final,
    Exec (withCall (withCall (ghostRC (model CertiLean.Source.Model.prims)) noCalls)
        fun f vs s s' v => noCalls f vs s s' v ∧ CallLayouts pairLayouts projTypes [] f vs s)
      JoinEnv.empty projState projCode
      (CertiLean.Source.ExecResult.withCall
        (withCall (ghostRC (model CertiLean.Source.Model.prims)) noCalls) _
        (.returned (.tagged 0) final)) :=
  let ⟨final, hexec⟩ := projCode_run noCalls
  ⟨final, exec_deepsRestrict prims_keepsCells prims_keepsLocals (fun _ _ _ _ _ h => h.elim)
    (fun _ _ _ _ _ h => h.elim) pair_ctors hexec (fun _ _ h => by simp [JoinEnv.empty] at h)
    projCode_checked.1 (LetsHold.of_forall (fun _ _ _ _ _ hd => nomatch hd) projCode)
    projCode_checked.2 proj_deepsHold⟩


/-- The closed calls of the program without declarations, in the source model: the modeled
externs. -/
abbrev externCalls : CallRel (ghostRC (model CertiLean.Source.Model.prims)) :=
  CertiLean.Source.closedCall [] CertiLean.Source.Model.prims.call
    CertiLean.Source.Model.enter CertiLean.Source.Model.leave

/-- `exec_deepsHold` at the run `projCode_run` under `externCalls`: they keep the cells
(`closedCall_cellsKept`, from `CellsKept.prim`) and the locals (`closedCall_keepsLocals`), and the
run returns in a state of `DeepsHold`. -/
theorem projCode_deeps : ∃ final,
    Exec (withCall (ghostRC (model CertiLean.Source.Model.prims)) externCalls) JoinEnv.empty
      projState projCode (.returned (.tagged 0) final) ∧
      DeepsHold pairLayouts pairFields projTypes final :=
  let ⟨final, hexec⟩ := projCode_run externCalls
  ⟨final, hexec, exec_deepsHold prims_keepsCells prims_keepsLocals
    (fun _ _ _ _ _ h => closedCall_keepsLocals prims_keepsLocals h)
    (fun _ _ _ _ _ h => closedCall_cellsKept (c := fun _ _ => true) (l := fun _ => true)
      (types := []) prims_keepsCells (fun _ _ _ _ _ h => CellsKept.prim h)
      (fun _ hd => by simp at hd) h)
    pair_ctors hexec (fun _ _ h => by simp [JoinEnv.empty] at h) projCode_checked.1
    projCode_checked.2 proj_deepsHold⟩

/-- `let y := f x; return y`. -/
def callCode : Code .impure :=
  .let callLet (.return ⟨`y⟩)

/-- `layoutCheckedLets` at `letDeepsCall` accepts `callCode` at `x : P`, `y : S` at the signature
`callSignature` (`callTyped`) and rejects it at no signature (`y` has a type); `letDeepsCall`
rejects `let y := f x` at `x : S` (the argument fails the signature, and the variable `y` without a
type is bound by a call of a function with a signature). -/
theorem callCode_checked :
    layoutCheckedLets (fun _ _ => true)
        (letDeepsCall pairCtors pairLayouts pairFields projTypes callSignature) projTypes
        callCode = true ∧
      layoutCheckedLets (fun _ _ => true)
        (letDeepsCall pairCtors pairLayouts pairFields projTypes fun _ => none) projTypes
        callCode = false ∧
      letDeepsCall pairCtors pairLayouts pairFields [(⟨`x⟩, `S)] callSignature callLet =
        false := by
  decide

/-- A run of `callCode` from `projState` under the calls of `constCall`: the call of `f` at `x`
keeps the state and returns `.tagged 0`, and the run returns it. -/
theorem callCode_run :
    Exec (withCall (ghostRC (model CertiLean.Source.Model.prims))
        (constCall CertiLean.Source.Model.prims)) JoinEnv.empty projState callCode
      (.returned (.tagged 0) (projState.write callLet.fvarId (.tagged 0))) := by
  have hread : projState.read ⟨`x⟩ = some (.heap 0) := by
    simp only [projState, State.read_write, ite_true]
  have hy : (projState.write callLet.fvarId (.tagged 0)).read ⟨`y⟩ = some (.tagged 0) := by
    simp only [callLet, State.read_write, ite_true]
  exact .letStep (.fullApply (.cons (.fvar (by exact hread)) .nil) ⟨rfl, rfl⟩) (.return hy)

/-- `exec_returnRead` at the run `callCode_run`: `returnTyped` accepts `callCode` at the type `S`
of `y`, and the run returns the value of a variable of `projTypes` of the type `S`. -/
theorem callCode_returnRead : ∃ x, (x, `S) ∈ projTypes ∧
    (projState.write callLet.fvarId (.tagged 0)).read x = some (.tagged 0) :=
  exec_returnRead callCode_run (fun _ _ h => by simp [JoinEnv.empty] at h) (by decide)

/-- `exec_deepsCall` at a run of `callCode` from `projState` under the primitives of the source
model and the calls of `constCall` at the signature `callSignature` (`constCall_typed`; no function
lacks a signature): the run returns `.tagged 0` in a state of `DeepsAbove` above the typing of
`proj_deepsHold`, which types the cell `P`. -/
theorem callCode_deeps : ∃ above : Address → Option Name, above 0 = some `P ∧ ∃ final,
    Exec (withCall (ghostRC (model CertiLean.Source.Model.prims))
        (constCall CertiLean.Source.Model.prims)) JoinEnv.empty projState callCode
      (.returned (.tagged 0) final) ∧
      DeepsAbove pairLayouts pairFields projTypes above final := by
  obtain ⟨typed, hheap, hvars⟩ := proj_deepsHold
  have hread : projState.read ⟨`x⟩ = some (.heap 0) := by
    simp only [projState, State.read_write, ite_true]
  have hexec := callCode_run
  refine ⟨typed, (hvars ⟨`x⟩ `P _ (by simp [projTypes]) hread).2 0 rfl, _, hexec,
    exec_deepsCall (signature := callSignature) prims_keepsCells prims_keepsLocals
      (fun _ _ _ _ _ h => by obtain ⟨rfl, -⟩ := h; rfl) (fun _ _ _ hsig => ?_)
      (fun _ _ _ _ _ _ h => by simp [callSignature] at h) pair_ctors (fun _ h => h) hexec
      (fun _ _ h => by simp [JoinEnv.empty] at h) callCode_checked.1 (by decide)
      ⟨typed, fun _ _ h => h, hheap, hvars⟩⟩
  simp only [callSignature, Option.some.injEq, Prod.mk.injEq] at hsig
  obtain ⟨rfl, rfl⟩ := hsig
  exact constCall_typed _ _

/-- `closedCall_cellsKept` at the program `u8Program` (module
`CertiLeanTest.Ownership.CasesFitLayout`), whose body `u8Cases` has no object store: every
closed call of it in the source model keeps the cells. -/
theorem u8_cellsKept {function : Name} {values : List Value} {state state' : State}
    {value : Value}
    (h : CertiLean.Source.closedCall (rt := ghostRC (model CertiLean.Source.Model.prims))
      CasesFitLayout.u8Program.decls CertiLean.Source.Model.prims.call
      CertiLean.Source.Model.enter CertiLean.Source.Model.leave function values state state'
      value) :
    CellsKept state state' :=
  closedCall_cellsKept (c := fun _ _ => true) (l := fun _ => true) (types := []) prims_keepsCells
    (fun _ _ _ _ _ h => CellsKept.prim h)
    (fun d hd body hval => by
      simp only [CasesFitLayout.u8Program, List.mem_singleton] at hd
      subst hd
      simp only [CasesFitLayout.u8Decl] at hval
      cases hval
      decide) h

/-- `exec_deepsKnown` at the run `projCode_run` under `externCalls`: `knownCheckedLets` at
`letKnown` accepts `projCode` with no known tag (its projection passes `letDeeps`), the calls keep
the cells and the locals as in `projCode_deeps`, and the run returns in a state of `DeepsHold`. -/
theorem projCode_known : ∃ final,
    Exec (withCall (ghostRC (model CertiLean.Source.Model.prims)) externCalls) JoinEnv.empty
      projState projCode (.returned (.tagged 0) final) ∧
      DeepsHold pairLayouts pairFields projTypes final :=
  let ⟨final, hexec⟩ := projCode_run externCalls
  ⟨final, hexec, exec_deepsKnown prims_keepsCells prims_keepsLocals
    (fun _ _ _ _ _ h => closedCall_keepsLocals prims_keepsLocals h)
    (fun _ _ _ _ _ h => closedCall_cellsKept (c := fun _ _ => true) (l := fun _ => true)
      (types := []) prims_keepsCells (fun _ _ _ _ _ h => CellsKept.prim h)
      (fun _ hd => by simp at hd) h)
    pair_ctors (c := fun _ _ => true) hexec (fun _ _ h => by simp [JoinEnv.empty] at h)
    (by decide) projCode_checked.2 proj_deepsHold⟩

/-- `DeepsHold.writeProjectionKnown` at `let y := oproj[0] x` in `projState` at the known tag 0 of
`x`, under every primitives and every calls: `projectionKnown` accepts the projection there, and
`TagsKnown` holds at that tag (`TagsKnown.cons`: `x` reads the cell of tag 0). -/
theorem proj_writeKnown (primitives : Primitives) (R : CallRel (ghostRC (model primitives))) :
    projectionKnown pairFields projTypes [(⟨`x⟩, 0)] projLet = true ∧
      DeepsHold pairLayouts pairFields projTypes (projState.write projLet.fvarId (.tagged 0)) := by
  have hread : projState.read ⟨`x⟩ = some (.heap 0) := by
    simp only [projState, State.read_write, ite_true]
  have htag : (Value.heap 0).caseTag? projState = some 0 := by
    first | rfl | (simp only [Value.caseTag?, projState]; rfl)
  exact ⟨by decide, DeepsHold.writeProjectionKnown (by decide) (pair_writeProjection primitives R).1
    (TagsKnown.cons hread htag (TagsKnown.nil _ _)) proj_deepsHold⟩

/-- `T.a`: tag 0, one object field. -/
def taInfo : CtorInfo := { name := `T.a, cidx := 0, size := 1, usize := 0, ssize := 0 }

/-- `T.b`: tag 1, one object field. -/
def tbInfo : CtorInfo := { name := `T.b, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- The field types of `pairFields` and of `T`: field 0 of `T.a` has the type `S`, field 0 of
`T.b` the type `P`. -/
def twoFields (typeName : Name) (tag index : Nat) : Option Name :=
  if typeName == `T && tag == 0 && index == 0 then some `S
  else if typeName == `T && tag == 1 && index == 0 then some `P
  else pairFields typeName tag index

/-- `T` has two constructors, the others those of `pairCtors`. -/
def twoCtors (typeName : Name) : Nat := if typeName == `T then 2 else pairCtors typeName

/-- `x : T` and `y : S`. -/
def twoTypes : List (FVarId × Name) := [(⟨`x⟩, `T), (⟨`y⟩, `S)]

/-- `cases x | T.a => let y := oproj[0] x; return y | T.b => other`. -/
def twoCode (other : Code .impure) : Code .impure :=
  .cases (.mk `T (.const `T []) ⟨`x⟩
    #[.ctorAlt taInfo (.let projLet (.return ⟨`y⟩)), .ctorAlt tbInfo other])

/-- `knownCheckedLets` at `letKnown` accepts `twoCode (return x)`: the projection of field 0 of
`x` in the alternative of `T.a` reads the type `S` of `y`. `layoutCheckedLets` at `letDeeps`
rejects it (`projectionTyped` needs the type `S` at both tags), and `knownCheckedLets` rejects the
projection in the alternative of `T.b` (field type `P`) and outside the `cases` (no known tag). -/
theorem twoCode_known :
    knownCheckedLets (fun _ _ => true) (letKnown twoCtors pairLayouts twoFields twoTypes)
        twoTypes [] (twoCode (.return ⟨`x⟩)) = true ∧
      layoutCheckedLets (fun _ _ => true) (letDeeps twoCtors pairLayouts twoFields twoTypes)
        twoTypes (twoCode (.return ⟨`x⟩)) = false ∧
      knownCheckedLets (fun _ _ => true) (letKnown twoCtors pairLayouts twoFields twoTypes)
        twoTypes [] (twoCode (.let projLet (.return ⟨`y⟩))) = false ∧
      knownCheckedLets (fun _ _ => true) (letKnown twoCtors pairLayouts twoFields twoTypes)
        twoTypes [] (.let projLet (.return ⟨`y⟩)) = false := by
  decide

end CertiLeanTest.Ownership.DeepRun

end

section

/-!
# Checked jumps of a program with join points

* `outer_joinChecked`: `OwningCall.closedJoinChecked` at `outerProgram`, the one declaration
  `outer p := jp k (q) := return q; jp k₂ (q) := return q; jmp k p`, which the checker accepts
  with `outerWitness`, at the conclusion of `outer_joinFields`: `joinShape`, `checkedCalls` at
  the tables `joinParamsOf` and `joinVarsOf` of the body, and `everyAlt` at no alternative
  accept the body (by `decide`), and no join point takes objects. Unlike `outer_joinFields`, the
  jump facts of `k` and `k₂` and the `cases` after them are not proved by hand: they come from
  the checks.
* An `example` of it at the primitives of the source model, as for `outer_joinFields`.
-/

namespace CertiLeanTest.Ownership.JoinCases

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call
open CertiLeanTest.Ownership.JumpOwned CertiLeanTest.Ownership.JoinTree
open CertiLeanTest.Ownership.EnterJoin

/-- `OwningCall.closedJoinChecked` at `outerProgram` with `outerWitness`, over the calls of
`moveLogical` that return the one argument they own (an object), under primitives that keep
the locals, the kinds and `FieldsObjects`, at the precondition `ArgsFit`: every closed call of the
program from a caller state of `FieldsObjects` meets `OwningCall` against the counted calls of
`moveCounted` closed over it and returns a value of the kind of its function (`KindResults`).
The checks accept the body `outerJump` (by `decide`): `checkedCalls` at the tables of the program
(`programJoinParams`, `programJoinVars`), `everyAlt` at `fun _ => false` (the body has no
`cases`); the objects of each join point are its parameters of type `obj` (`refParams`, none
here: `refParams_bodyVars` for every program). -/
theorem outer_joinChecked (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields) (ok : Value → Prop)
    (hok : ∀ value, ok value → value.IsObject) (function : Name)
    (values : List Value) (htyped : ArgsFit outerProgram.decls function values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => FieldsObjects state ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) outerProgram.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted outerProgram.decls (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok))) outerProgram.decls
        (moveLogical primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults { program := outerProgram, witness := outerWitness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true) function values state state' result := by
  refine OwningCall.closedJoinChecked (P := outerProgram) (W := outerWitness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => false) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (objects := fun _ => refParams) (pending := fun _ => [])
    (joinParams := programJoinParams
      (callKinds { program := outerProgram, witness := outerWitness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true)) outerProgram.decls)
    (joinVars := programJoinVars
      (callKinds { program := outerProgram, witness := outerWitness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true)) outerProgram.decls)
    (p := fun _ => false) (pre := ArgsFit outerProgram.decls) outer_check
    (by simp [Program.names, outerProgram]) (by simp [outerProgram, outerDecl])
    (names := fun _ => [(uniqFVarId 5).name, (uniqFVarId 1).name]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_
    (fun _ _ _ h => absurd h Bool.false_ne_true) ?_
    (fun _ _ _ _ _ _ _ _ hx => refParams_bodyVars _ hx)
    function values htyped htyped
  · intro d hd param hparam
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : param = ownedParam := by simpa [outerDecl] using hparam
    decide
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function _ _ _ result _ hcall kind hkind
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hcall.2.2, fun _ _ => rfl⟩
    · cases hkind
  · intro function flags hsign _ values
    obtain rfl := outer_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := outer_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ hcall _
    obtain ⟨rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hresult, fun _ _ => rfl⟩
    · cases hkind
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    decide
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    decide

/-- The premises of `outer_joinChecked` hold at the primitives of the source model: a closed call
of `outer` at one heap reference from a state of `FieldsObjects` returns an object. -/
example (address : Address) (state state' : Runtime.State) (result : Value)
    (hstate : FieldsObjects state)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims Value.IsObject)))
      outerProgram.decls (moveLogical Model.prims Value.IsObject).call Model.enter Model.leave
      `outer [.heap address] state state' result) :
    result.IsObject :=
  ((outer_joinChecked Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields _
    (fun _ h => h) `outer [.heap address] (fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      refine ⟨rfl, fun param value hmem => ?_⟩
      obtain ⟨rfl, rfl⟩ : param = ownedParam ∧ value = .heap address := by
        simpa [outerDecl] using hmem
      exact ⟨trivial, fun _ h => nomatch h⟩)).2 state state' result hstate h (some false)
    (by decide)).1

end CertiLeanTest.Ownership.JoinCases

end
