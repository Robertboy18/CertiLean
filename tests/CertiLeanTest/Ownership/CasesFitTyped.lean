/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Ownership.CasesFitTyped
import CertiLeanTest.Ownership.CasesFitLayout

/-!
# Instances of the fit of `cases` on typed scalar variables

* `u8Cases_typed`: `typedCases` accepts `u8Cases` (`cases b | false => return b | true =>
  return b` on the parameter `b : UInt8`) from `b` typed `UInt8`.
* `sharedCases`: `let y : UInt8 := isShared x; cases y | false => return y | true => return y`
  from `x : obj`. `typedCases` accepts it (`sharedCases_typed`: the `let` of `isShared` gives a
  typed variable), and `layoutChecked` rejects it (`sharedCases_unlayout`: `y` has no layout type).
* `tagCases`: a `setTag` of `x` before `u8Cases`, which `typedCases` accepts (`tagCases_typed`) and
  `layoutChecked` rejects (`tagCases_unlayout`).
* Codes outside the check stay rejected: a `cases` on a variable of a reference type
  (`objCases_untyped`), an alternative of a constructor with `isRef` (`refCases_untyped`) and a
  scrutinee without an entry (`u8Cases_unbound`).
* `u8_fieldsTyped`: `OwningCall.closedFieldsTyped` at `u8Program` with no constructor assumed:
  the `cases` on the scalar parameter fits by its type, with no premise on the `cases` and no
  layouts. An `example` of it at the primitives of the source model: a closed call of `pick` at a
  scalar `u8` from a state of `FieldsObjects` returns no heap reference.
* `u8_fieldsTypedVerdict`: `OwningCall.closedFieldsTypedVerdict` at `u8Program` from the one
  `Bool` `u8_typedCasesVerdict`.
* `probeProgram`: `probe x := let y : UInt8 := sproj[1, 0] x; cases y | false => return y |
  true => return y` on a borrowed `x : obj` (`projCases`), which `layoutChecked` rejects
  (`projCases_unlayout`). `probe_fieldsTypedVerdict`: `OwningCall.closedFieldsTypedVerdict` at it
  from `probe_typedCasesVerdict`, at the `let`s of scalar projections (`sprojLets`, whose premise
  the source model meets, `sprojLets_premise`).
* `mixedCases`: `let y : UInt8 := isShared x; cases y | false => optionCases | true => return y`
  on `x : tobj` typed `Option`, which neither `layoutChecked` (`mixedCases_unlayout`) nor
  `typedCases` (`mixedCases_untyped`) accepts. `mixedCases_fit`: `CasesFit.ofMixed` at it under
  the primitives of the source model and no call, from the state where `x` holds `box(0)`
  (`tagged_varsTyped`, `tagged_fieldsObjects`), its checks decided (`mixedCases_typedWith`,
  `mixedCases_layoutWith`, `mixedCases_checkedCalls`).
* `u8_fieldsMixed`: `OwningCall.closedFieldsMixed` at `u8Program` with no constructor assumed:
  the `cases` on the scalar parameter passes `typedCasesWith` at `casesLayout boolLayouts` by its
  type, with the layouts of `boolLayouts` at the calls. An `example` of it at the primitives of
  the source model.
* `u8_fieldsMixedModel`: `OwningCall.closedFieldsMixedModel` at `u8Program` under the source model
  itself, with the per-program premises from `u8_typedModelCheck`.
* `mix_fieldsMixedModel`: `OwningCall.closedFieldsMixedModel` at `mixProgram` (the one
  declaration `mix x := mixCases` on a borrowed `x : obj` typed `S` at `byteLayouts`, where
  `mixCases` is `let y := sproj[1, 0] x; cases y | false => (cases x | S.mk => return y) | true =>
  return y`), with the per-program premises from `mix_typedModelCheck`: neither `layoutChecked`
  (`mixCases_unlayout`) nor `typedCases` (`mixCases_untyped`) accepts `mixCases`. An `example` of
  it at the source model: a closed call of `mix` at `.heap 0` from `byteState`, whose one cell is
  a cell of `S.mk` (`byteState_fieldsObjects`, `byteState_callLayouts`), returns no heap
  reference.
* `mix_fieldsMixedVerdict`: `OwningCall.closedFieldsMixedVerdict` at `mixProgram` from the one
  `Bool` `mix_mixedModelVerdict`.
* `mkSLet_resultTyped`: `letResultTyped` accepts the `let` `y := mkS` of a variable `y` typed `S`
  when `mkS` has the result type `S` (`mkSResults`), where `untyped` rejects it.
  `byteState_resultLayouts`: `ResultLayouts` at a call relation whose calls of `mkS` return the
  cell of `S.mk` of `byteState`; `byteState_callResultLayouts`: `CallResultLayouts` at it.
* `mkSBody_resultChecked`: the body `let y := mkS; return y` passes `layoutCheckedLets` at
  `letResultTyped` and `returnTyped` at `y` typed `S`: the code checks of
  `closedCall_resultLayouts` at a body that binds a typed call result and returns it.
* `useProgram`: `idS x := return x` and `use x := let y := idS x; cases y | S.mk => return y` on
  an owned `x : obj` (`ownedDecl`, `useCases`), with `x` and `y` typed `S` (`useTypes`) and the
  result type `S` of `idS` (`sResults`). `mixedModelVerdict` rejects it (`use_mixedModelVerdict`:
  no `let` of a typed variable) and `mixedResultsVerdict` accepts it (`use_mixedResultsVerdict`);
  `use_fieldsResultsVerdict`: `OwningCall.closedFieldsResultsVerdict` at it, whose conclusion
  `ResultsContract` names.
* `wrapProgram c`: `wrap x := let r := c x; return r` and `use x := let y := wrap x; cases y |
  S.mk => return y`, with `y` and `r` typed `S` (`wrapTypes`) and the result type `S` of `wrap`.
  `wrapLet_ctorTyped`: the `let` of `r` passes `ctorTyped` at the constructor `S.mk` of
  `byteLayouts`, not at `{ byteInfo with ssize := 0 }`, and `letResultTyped` rejects it.
  `mixedResultsVerdict` accepts `wrapProgram byteInfo` (`wrap_mixedResultsVerdict`: the body of
  `wrap` returns a constructor of the layout of `S`) and rejects the constructor
  `{ byteInfo with ssize := 0 }`, whose layout is not that of `S.mk` (`wrap_otherResultsVerdict`);
  `wrap_fieldsResultsVerdict`: `OwningCall.closedFieldsResultsVerdict` at `wrapProgram byteInfo`.
-/

namespace CertiLeanTest.Ownership.CasesFitTyped

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call
open CertiLeanTest.Ownership.CasesFitLayout CertiLeanTest.Ownership.CasesLayout

/-- `typedCases` accepts `u8Cases` with `b` typed `UInt8`. -/
theorem u8Cases_typed :
    typedCases (fun _ => none) (fun _ => []) [(⟨`b⟩, .const ``UInt8 [])] u8Cases = true := by
  decide

/-- `let y : UInt8 := isShared x; cases y | false => return y | true => return y`. -/
def sharedCases : Code .impure :=
  .let { fvarId := ⟨`y⟩, binderName := `y, type := .const ``UInt8 [], value := .isShared ⟨`x⟩ }
    (.cases (.mk ``Bool (.const ``UInt8 []) ⟨`y⟩
      #[.ctorAlt falseInfo (.return ⟨`y⟩), .ctorAlt trueInfo (.return ⟨`y⟩)]))

/-- `typedCases` accepts `sharedCases` from `x : obj`: `y` is typed by its `let`. -/
theorem sharedCases_typed :
    typedCases (fun _ => none) (fun _ => []) [(⟨`x⟩, .const `obj [])] sharedCases = true := by
  decide

/-- `layoutChecked` rejects `sharedCases`: the scrutinee `y` has no layout type. -/
theorem sharedCases_unlayout :
    layoutChecked boolLayouts [(⟨`x⟩, ``Bool)] sharedCases = false := by
  decide

/-- A `setTag` of `x` before `u8Cases`. -/
def tagCases : Code .impure :=
  .setTag ⟨`x⟩ 1 u8Cases

/-- `typedCases` accepts `tagCases` with `b` typed `UInt8`. -/
theorem tagCases_typed :
    typedCases (fun _ => none) (fun _ => []) [(⟨`b⟩, .const ``UInt8 [])] tagCases = true := by
  decide

/-- `layoutChecked` rejects `tagCases`, for its `setTag`. -/
theorem tagCases_unlayout :
    layoutChecked boolLayouts [(⟨`b⟩, ``Bool)] tagCases = false := by
  decide

/-- `typedCases` rejects `u8Cases` with `b` typed `obj`, a reference type. -/
theorem objCases_untyped :
    typedCases (fun _ => none) (fun _ => []) [(⟨`b⟩, .const `obj [])] u8Cases = false := by
  decide

/-- `cases b | some => return b` at a constructor with a field (`isRef`). -/
def refCases : Code .impure :=
  .cases (.mk ``Option (.const ``UInt8 []) ⟨`b⟩
    #[.ctorAlt { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }
      (.return ⟨`b⟩)])

/-- `typedCases` rejects `refCases`: its alternative is of a constructor with `isRef`. -/
theorem refCases_untyped :
    typedCases (fun _ => none) (fun _ => []) [(⟨`b⟩, .const ``UInt8 [])] refCases = false := by
  decide

/-- `typedCases` rejects `u8Cases` without an entry for `b`. -/
theorem u8Cases_unbound : typedCases (fun _ => none) (fun _ => []) [] u8Cases = false := by
  decide

/-- `OwningCall.closedFieldsTyped` at `u8Program` with no constructor assumed: the `cases` on the
scalar parameter fits by its type `UInt8`, with no premise on the `cases` and no layouts. -/
theorem u8_fieldsTyped (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∀ address, value ≠ .heap address) (function : Name)
    (values : List Value) (htyped : ArgsFit u8Program.decls function values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧ ArgsFit u8Program.decls function values) ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted u8Program.decls (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      ArgsFit u8Program.decls function values →
      closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
        (moveLogical primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result := by
  refine OwningCall.closedFieldsTyped (P := u8Program) (W := u8Witness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => true) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (pending := fun _ => []) (ctors := [])
    (pre := ArgsFit u8Program.decls) u8_check
    (by simp [Program.names, u8Program]) (by simp [u8Program, u8Decl]) ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_ function values htyped htyped
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function _ _ _ result _ hcall kind hkind
    unfold callKinds at hkind
    split at hkind
    · simp at hkind
      subst hkind
      exact hok _ hcall.2.2
    · cases hkind
  · intro function flags hsign _ values
    obtain rfl := u8_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := u8_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ hcall _
    obtain ⟨rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold callKinds at hkind
    split at hkind
    · simp at hkind
      subst hkind
      exact hok _ hresult
    · cases hkind
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact ⟨programJoinParams
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls, programJoinVars
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls, by decide, by decide⟩

/-- At the primitives of the source model: a closed call of `pick` at a scalar `u8` from a state
of `FieldsObjects` returns no heap reference, with no layout premise. -/
example (n : UInt8) (state state' : Runtime.State) (result : Value)
    (hstate : FieldsObjects state)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims
        fun value => ∀ address, value ≠ .heap address)))
      u8Program.decls (moveLogical Model.prims fun value => ∀ address, value ≠ .heap address).call
      Model.enter Model.leave `pick [.scalar (.uint8 n)] state state' result) :
    ∀ address, result ≠ .heap address := by
  have hargs : ArgsFit u8Program.decls `pick [.scalar (.uint8 n)] := fun d hd _ => by
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨rfl, fun param value hmem => ?_⟩
    obtain ⟨rfl, rfl⟩ : param = u8Param ∧ value = .scalar (.uint8 n) := by
      simpa [u8Decl] using hmem
    exact fun _ h => nomatch h
  exact (u8_fieldsTyped Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    (fun value => ∀ address, value ≠ .heap address) (fun _ h => h) `pick
    [.scalar (.uint8 n)] hargs).2 state state' result ⟨hstate, ctorsAt_nil _ _, hargs⟩ h none
    (by decide)

/-- The per-program verdict of the typed contract without layouts at `u8Program`, as one `Bool`,
with no constructor assumed, every variable scalar and tagged, and no class. -/
theorem u8_typedCasesVerdict : typedCasesVerdict u8Program u8Witness [] (fun _ => true)
    (fun _ => true) (fun _ => false) (fun _ => none) (fun _ => []) = true := by
  decide +kernel

/-- `OwningCall.closedFieldsTypedVerdict` at `u8Program` from `u8_typedCasesVerdict`: the typed
contract under the source model with the owned and the borrowed arguments of the parameter of
`pick`, from the one `Bool`, with no layouts and no other premise on the program. -/
theorem u8_fieldsTypedVerdict (function : Name) (hfunction : function ∈ u8Program.names)
    (values : List Value)
    (htyped : ∀ d ∈ u8Program.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Model.prims with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧ ArgsFit u8Program.decls function values) ∧
          closedCall (rt := ghostRC (model Model.prims)) u8Program.decls Model.prims.call
            Model.enter Model.leave function values state state' result }
      (closedCounted u8Program.decls Model.prims) function values
        (paramValues (fun entry => if entry.1 then none else some entry.2) u8Program.decls
          function values)
        (paramValues (fun entry => if entry.1 then some entry.2 else none) u8Program.decls
          function values) ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      ArgsFit u8Program.decls function values →
      closedCall (rt := ghostRC (model Model.prims)) u8Program.decls Model.prims.call
        Model.enter Model.leave function values state state' result →
      KindResults { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result :=
  OwningCall.closedFieldsTypedVerdict (P := u8Program) (ctors := []) rfl u8_typedCasesVerdict
    (fun _ h => absurd h Bool.false_ne_true) (fun _ _ h => nomatch h) function hfunction values
    htyped

/-- `let y : UInt8 := sproj[1, 0] x; cases y | false => return y | true => return y`. -/
def projCases : Code .impure :=
  .let { fvarId := ⟨`y⟩, binderName := `y, type := .const ``UInt8 [], value := .sproj 1 0 ⟨`x⟩ }
    (.cases (.mk ``Bool (.const ``UInt8 []) ⟨`y⟩
      #[.ctorAlt falseInfo (.return ⟨`y⟩), .ctorAlt trueInfo (.return ⟨`y⟩)]))

/-- `layoutChecked` rejects `projCases`, at the table where `y` has a layout type (for its `let`)
and at the one where it has none (for its `cases`). -/
theorem projCases_unlayout :
    layoutChecked boolLayouts [(⟨`y⟩, ``Bool)] projCases = false ∧
      layoutChecked boolLayouts [(⟨`x⟩, ``Bool)] projCases = false := by
  decide

/-- The borrowed parameter `x : obj`. -/
def objParam : Param .impure :=
  { fvarId := ⟨`x⟩, binderName := `x, type := .const `obj [], borrow := true }

/-- `probe x := projCases`: the `cases` on a byte read from the borrowed object `x`. -/
def probeDecl : Decl .impure where
  toSignature :=
    { name := `probe, levelParams := [], type := .const ``UInt8 [], params := #[objParam] }
  value := .code projCases
  recursive := false
  inlineAttr? := none

/-- The program of the one declaration `probeDecl`. -/
def probeProgram : Source.Program := { decls := [probeDecl], prims := [] }

/-- The `let`s of scalar projections, the only ones that `probeProgram` has. -/
def sprojLets : LetValue .impure → Bool
  | .sproj .. => true
  | _ => false

/-- The source model meets `LetPremise` at every scalar projection: one byte order. -/
theorem sprojLets_premise (value : LetValue .impure) (h : sprojLets value = true) :
    LetPremise Model.prims Model.prims value := by
  cases value <;> first | rfl | exact absurd h Bool.false_ne_true

/-- The per-program verdict of the typed contract without layouts at `probeProgram`: the `cases`
on the variable of the `let` of a scalar projection passes, which `layoutChecked` rejects
(`projCases_unlayout`). -/
theorem probe_typedCasesVerdict : typedCasesVerdict probeProgram u8Witness [] (fun _ => true)
    (fun _ => true) sprojLets (fun _ => none) (fun _ => []) = true := by
  decide +kernel

/-- `OwningCall.closedFieldsTypedVerdict` at `probeProgram` from `probe_typedCasesVerdict`: the
typed contract under the source model at a body whose `cases` is on a projected byte, with no
premise on the `cases` and no layouts. -/
theorem probe_fieldsTypedVerdict (function : Name) (hfunction : function ∈ probeProgram.names)
    (values : List Value)
    (htyped : ∀ d ∈ probeProgram.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Model.prims with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧ ArgsFit probeProgram.decls function values) ∧
          closedCall (rt := ghostRC (model Model.prims)) probeProgram.decls Model.prims.call
            Model.enter Model.leave function values state state' result }
      (closedCounted probeProgram.decls Model.prims) function values
        (paramValues (fun entry => if entry.1 then none else some entry.2) probeProgram.decls
          function values)
        (paramValues (fun entry => if entry.1 then some entry.2 else none) probeProgram.decls
          function values) ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      ArgsFit probeProgram.decls function values →
      closedCall (rt := ghostRC (model Model.prims)) probeProgram.decls Model.prims.call
        Model.enter Model.leave function values state state' result →
      KindResults { program := probeProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result :=
  OwningCall.closedFieldsTypedVerdict (P := probeProgram) (ctors := []) rfl
    probe_typedCasesVerdict sprojLets_premise (fun _ _ h => nomatch h) function hfunction values
    htyped

/-- `let y : UInt8 := isShared x; cases y | false => optionCases | true => return y`: a `cases` on
the typed byte `y` around a `cases` on the object `x` (`optionCases`). -/
def mixedCases : Code .impure :=
  .let { fvarId := ⟨`y⟩, binderName := `y, type := .const ``UInt8 [], value := .isShared ⟨`x⟩ }
    (.cases (.mk ``Bool (.const ``UInt8 []) ⟨`y⟩
      #[.ctorAlt falseInfo optionCases, .ctorAlt trueInfo (.return ⟨`y⟩)]))

/-- `layoutChecked` rejects `mixedCases`: the scrutinee `y` has no layout type. -/
theorem mixedCases_unlayout :
    layoutChecked optionLayouts [(⟨`x⟩, ``Option)] mixedCases = false := by
  decide

/-- `typedCases` rejects `mixedCases`: the scrutinee `x` has a reference type. -/
theorem mixedCases_untyped :
    typedCases (fun _ => none) (fun _ => []) [(⟨`x⟩, .const `tobj [])] mixedCases = false := by
  decide

/-- `typedCasesWith` at the layouts of `optionLayouts` accepts `mixedCases`: `y` by its type, `x`
by `casesLayout`. -/
theorem mixedCases_typedWith :
    typedCasesWith (casesLayout optionLayouts [(⟨`x⟩, ``Option)]) (fun _ => none) (fun _ => [])
      [(⟨`x⟩, .const `tobj [])] mixedCases = true := by
  decide

/-- `layoutCheckedWith` at the condition true accepts `mixedCases`: no `setTag`, and no `let` of
`x`. -/
theorem mixedCases_layoutWith :
    layoutCheckedWith (fun _ _ => true) [(⟨`x⟩, ``Option)] mixedCases = true := by
  decide

/-- `checkedCalls` accepts `mixedCases` from `x : tobj`: it makes no call and returns at no kind. -/
theorem mixedCases_checkedCalls :
    checkedCalls (fun _ => []) (fun _ => []) [] (fun _ => none) none [(⟨`x⟩, .const `tobj [])]
      mixedCases = true := by
  decide

/-- The state where `x` holds `box(0)` has `x` typed `tobj`. -/
theorem tagged_varsTyped :
    VarsTyped [(⟨`x⟩, .const `tobj [])] (Runtime.State.empty.write ⟨`x⟩ (.tagged 0)) := by
  intro y ty hmem
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  refine ⟨.tagged 0, by simp [Runtime.State.read_write], ?_⟩
  show Value.IsObject (.tagged 0) ∧ ∀ payload, Value.tagged 0 = .tagged payload → false = false
  exact ⟨trivial, fun _ _ => rfl⟩

/-- The state where `x` holds `box(0)` has an empty heap: `FieldsObjects`. -/
theorem tagged_fieldsObjects : FieldsObjects (Runtime.State.empty.write ⟨`x⟩ (.tagged 0)) := by
  intro _ _ _ _ _ h
  simp [Runtime.State.write, Runtime.State.empty, Heap.empty] at h

/-- `CasesFit.ofMixed` at `mixedCases`, under the primitives of the source model and no call,
from the state where `x` holds `box(0)`: both `cases` fit `AltValue`, which neither
`CasesFit.ofLayouts` (`mixedCases_unlayout`) nor `CasesFit.ofTyped` (`mixedCases_untyped`)
gives. -/
theorem mixedCases_fit :
    CasesFit (withCall (ghostRC (model Model.prims)) (fun _ _ _ _ _ => False)) AltValue
      (fun _ _ _ => True) (Runtime.State.empty.write ⟨`x⟩ (.tagged 0)) mixedCases :=
  CasesFit.ofMixed (R := fun _ _ _ _ _ => False) (decls := []) (kinds := fun _ => none)
    (returns := none) (joinParams := fun _ => []) (joinVars := fun _ => []) prims_keepsLocals
    prims_fitsKinds prims_keepsFields (fun _ _ _ _ _ h => h.elim)
    (fun _ _ _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ h => h.elim) prims_keepsLayouts
    (fun _ _ _ _ _ h => h.elim) mixedCases (fun _ _ _ _ _ _ _ _ _ => trivial)
    mixedCases_checkedCalls mixedCases_typedWith mixedCases_layoutWith _ tagged_varsTyped
    tagged_fieldsObjects (tagged_layoutsHold ⟨`x⟩)

/-- `OwningCall.closedFieldsMixed` at `u8Program` with no constructor assumed: the `cases` on the
scalar parameter passes `typedCasesWith` at `casesLayout boolLayouts` by its type `UInt8`, and
the layouts of `boolLayouts` hold at the calls. -/
theorem u8_fieldsMixed (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    (hlayouts : primitives.KeepsLayouts) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∀ address, value ≠ .heap address) (function : Name)
    (values : List Value) (htyped : ArgsFit u8Program.decls function values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧ ArgsFit u8Program.decls function values ∧
          CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state) ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted u8Program.decls (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      ArgsFit u8Program.decls function values ∧
      CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
        (moveLogical primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result := by
  refine OwningCall.closedFieldsMixed (P := u8Program) (W := u8Witness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => true) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (pending := fun _ => []) (ctors := [])
    (layouts := boolLayouts) (types := [(⟨`b⟩, ``Bool)])
    (pre := ArgsFit u8Program.decls) u8_check
    (by simp [Program.names, u8Program]) (by simp [u8Program, u8Decl]) ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩
    ⟨hlayouts.literal, hlayouts.partialApply, hlayouts.applyClosure, hlayouts.reset,
      hlayouts.reuse, hlayouts.box, hlayouts.unbox⟩
    (fun _ _ _ _ _ h => by obtain ⟨rfl, -⟩ := h; exact LayoutsKept.refl _) ?_
    (fun _ _ _ _ _ h => h) ?_ function values htyped htyped
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function _ _ _ result _ hcall kind hkind
    unfold callKinds at hkind
    split at hkind
    · simp at hkind
      subst hkind
      exact hok _ hcall.2.2
    · cases hkind
  · intro function flags hsign _ values
    obtain rfl := u8_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := u8_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ hcall _
    obtain ⟨rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold callKinds at hkind
    split at hkind
    · simp at hkind
      subst hkind
      exact hok _ hresult
    · cases hkind
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact ⟨programJoinParams
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls, programJoinVars
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls, by decide, by decide,
      by decide, u8Cases_callsTyped⟩

/-- At the primitives of the source model: a closed call of `pick` at a scalar `u8` from a state
of `FieldsObjects` returns no heap reference, by `u8_fieldsMixed`. -/
example (n : UInt8) (state state' : Runtime.State) (result : Value)
    (hstate : FieldsObjects state)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims
        fun value => ∀ address, value ≠ .heap address)))
      u8Program.decls (moveLogical Model.prims fun value => ∀ address, value ≠ .heap address).call
      Model.enter Model.leave `pick [.scalar (.uint8 n)] state state' result) :
    ∀ address, result ≠ .heap address := by
  have hargs : ArgsFit u8Program.decls `pick [.scalar (.uint8 n)] := fun d hd _ => by
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨rfl, fun param value hmem => ?_⟩
    obtain ⟨rfl, rfl⟩ : param = u8Param ∧ value = .scalar (.uint8 n) := by
      simpa [u8Decl] using hmem
    exact fun _ h => nomatch h
  exact (u8_fieldsMixed Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    prims_keepsLayouts (fun value => ∀ address, value ≠ .heap address) (fun _ h => h) `pick
    [.scalar (.uint8 n)] hargs).2 state state' result
    ⟨hstate, ctorsAt_nil _ _, hargs, fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      exact ArgsLayouts.ofScalar (fun _ _ _ _ => ⟨_, rfl, rfl⟩)
        (fun _ _ _ param hparam _ => by
          obtain rfl : param = u8Param := by simpa [u8Decl] using hparam
          rfl)
        (hargs _ (List.mem_singleton.mpr rfl) rfl)⟩ h none (by decide)

/-- `OwningCall.closedFieldsMixedModel` at `u8Program`, under the source model itself, with no
constructor assumed: the per-program premises from `u8_typedModelCheck`; the `cases` on the scalar
parameter passes `typedCasesWith` at `casesLayout boolLayouts` by its type, before and after the
annotation with `resultCtors`, which is `u8Program`. -/
theorem u8_fieldsMixedModel (function : Name) (hfunction : function ∈ u8Program.names)
    (values : List Value)
    (htyped : ∀ d ∈ u8Program.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Model.prims with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧ ArgsFit u8Program.decls function values ∧
          CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state) ∧
          closedCall (rt := ghostRC (model Model.prims)) u8Program.decls Model.prims.call
            Model.enter Model.leave function values state state' result }
      (closedCounted u8Program.decls Model.prims) function values (values.take 1) [] ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      ArgsFit u8Program.decls function values ∧
      CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state →
      closedCall (rt := ghostRC (model Model.prims)) u8Program.decls Model.prims.call
        Model.enter Model.leave function values state state' result →
      KindResults { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result := by
  obtain ⟨hnodup, hprims, himports, hcheck, hdecls⟩ :=
    typedModelCheck_sound (P' := u8Program) rfl u8_typedModelCheck
  refine OwningCall.closedFieldsMixedModel (P := u8Program) (P' := u8Program) (W := u8Witness)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (lets := fun _ => false) (pending := fun _ => []) (ctors := [])
    (layouts := boolLayouts) (types := [(⟨`b⟩, ``Bool)]) rfl hnodup hprims hcheck
    (fun d hd => (hdecls d hd).1) (fun d hd body hval => ((hdecls d hd).2.2.2 body hval).1)
    (fun d hd => (hdecls d hd).2.2.1) (fun _ h => absurd h Bool.false_ne_true)
    (fun d hd => (hdecls d hd).2.1) (fun _ _ h => nomatch h) himports ?_ ?_ ?_ ?_ function
    hfunction values htyped
  iterate 2
    · intro d hd values
      obtain rfl := List.mem_singleton.mp hd
      cases values <;> rfl
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact ⟨programJoinParams
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls, programJoinVars
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls, by decide, by decide,
      by decide, u8Cases_callsTyped⟩
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact ⟨programJoinParams
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls, programJoinVars
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls, by decide, by decide,
      by decide⟩

/-- The constructor `S.mk` of a structure `S` with one object field and one byte (tag 0). -/
def byteInfo : CtorInfo := { name := `S.mk, cidx := 0, size := 1, usize := 0, ssize := 1 }

/-- The constructor `S.mk` of `byteInfo` at tag 0 of every type. -/
def byteLayouts : Name → Nat → Option CtorInfo
  | _, 0 => some byteInfo
  | _, _ => none

/-- `x` typed `S`. -/
def byteTypes : List (FVarId × Name) := [(⟨`x⟩, `S)]

/-- `let y : UInt8 := sproj[1, 0] x; cases y | false => (cases x | S.mk => return y) | true =>
return y`: a `cases` on the byte `y` read from `x` around a `cases` on the object `x`. -/
def mixCases : Code .impure :=
  .let { fvarId := ⟨`y⟩, binderName := `y, type := .const ``UInt8 [], value := .sproj 1 0 ⟨`x⟩ }
    (.cases (.mk ``Bool (.const ``UInt8 []) ⟨`y⟩
      #[.ctorAlt falseInfo
          (.cases (.mk `S (.const `obj []) ⟨`x⟩ #[.ctorAlt byteInfo (.return ⟨`y⟩)])),
        .ctorAlt trueInfo (.return ⟨`y⟩)]))

/-- The declaration `mix x := mixCases` with the one borrowed parameter `objParam` (`x : obj`),
returning a `UInt8`. -/
def mixDecl : Decl .impure where
  toSignature :=
    { name := `mix, levelParams := [], type := .const ``UInt8 [], params := #[objParam] }
  value := .code mixCases
  recursive := false
  inlineAttr? := none

/-- The program of the one declaration `mixDecl`. -/
def mixProgram : Source.Program := { decls := [mixDecl], prims := [] }

/-- The per-program checks of the typed contract accept `mixProgram`, at the `let`s of scalar
projections. -/
theorem mix_typedModelCheck : typedModelCheck mixProgram u8Witness [] (fun _ => true)
    (fun _ => true) sprojLets (fun _ => none) (fun _ => []) = true := by
  decide +kernel

/-- `layoutChecked` rejects `mixCases`, at the table where `y` has no layout type (for its
`cases`) and at the one where it has one (for its `let`). -/
theorem mixCases_unlayout :
    layoutChecked byteLayouts byteTypes mixCases = false ∧
      layoutChecked byteLayouts ((⟨`y⟩, ``Bool) :: byteTypes) mixCases = false := by
  decide

/-- `typedCases` rejects `mixCases`: the scrutinee `x` has a reference type. -/
theorem mixCases_untyped :
    typedCases (fun _ => none) (fun _ => []) [(⟨`x⟩, .const `obj [])] mixCases = false := by
  decide

/-- `mixCases` makes no call. -/
theorem mixCases_callsTyped : LetsHold (CallsLayoutTyped byteTypes mixProgram.decls) mixCases :=
  LetsHold.imp (fun _ => callLayoutTypedCheck_sound) mixCases (letsAll_sound mixCases (by decide))

/-- `OwningCall.closedFieldsMixedModel` at `mixProgram`, under the source model itself, with no
constructor assumed and `x` typed `S` at `byteLayouts`: the `cases` on `y` passes
`typedCasesWith` by its type and the `cases` on `x` by `casesLayout`, which neither
`OwningCall.closedFieldsTypedModel` (`mixCases_untyped`) nor the contract of the layouts
(`mixCases_unlayout`) accepts. The annotation of `mixProgram` with `resultCtors` is
`mixProgram`. -/
theorem mix_fieldsMixedModel (function : Name) (hfunction : function ∈ mixProgram.names)
    (values : List Value)
    (htyped : ∀ d ∈ mixProgram.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Model.prims with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧ ArgsFit mixProgram.decls function values ∧
          CallLayouts byteLayouts byteTypes mixProgram.decls function values state) ∧
          closedCall (rt := ghostRC (model Model.prims)) mixProgram.decls Model.prims.call
            Model.enter Model.leave function values state state' result }
      (closedCounted mixProgram.decls Model.prims) function values [] (values.take 1) ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      ArgsFit mixProgram.decls function values ∧
      CallLayouts byteLayouts byteTypes mixProgram.decls function values state →
      closedCall (rt := ghostRC (model Model.prims)) mixProgram.decls Model.prims.call
        Model.enter Model.leave function values state state' result →
      KindResults { program := mixProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result := by
  obtain ⟨hnodup, hprims, himports, hcheck, hdecls⟩ :=
    typedModelCheck_sound (P' := mixProgram) rfl mix_typedModelCheck
  refine OwningCall.closedFieldsMixedModel (P := mixProgram) (P' := mixProgram) (W := u8Witness)
    (owned := fun _ _ => []) (borrowed := fun _ values => values.take 1)
    (lets := sprojLets) (pending := fun _ => []) (ctors := [])
    (layouts := byteLayouts) (types := byteTypes) rfl hnodup hprims hcheck
    (fun d hd => (hdecls d hd).1) (fun d hd body hval => ((hdecls d hd).2.2.2 body hval).1)
    (fun d hd => (hdecls d hd).2.2.1) sprojLets_premise
    (fun d hd => (hdecls d hd).2.1) (fun _ _ h => nomatch h) himports ?_ ?_ ?_ ?_ function
    hfunction values htyped
  iterate 2
    · intro d hd values
      obtain rfl := List.mem_singleton.mp hd
      cases values <;> rfl
  all_goals
    intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = mixCases := by
      injection hval with h
      exact h.symm
  · exact ⟨programJoinParams
      (callKinds { program := mixProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) mixProgram.decls, programJoinVars
      (callKinds { program := mixProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) mixProgram.decls, by decide, by decide,
      by decide, mixCases_callsTyped⟩
  · exact ⟨programJoinParams
      (callKinds { program := mixProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) mixProgram.decls, programJoinVars
      (callKinds { program := mixProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) mixProgram.decls, by decide, by decide,
      by decide⟩

/-- A cell of `S.mk` with the object field `box(0)` and the byte 0. -/
def byteCell : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [.tagged 0] [] [0]

/-- `byteCell` at address 0, the only cell. -/
def byteState : Runtime.State where
  locals := fun _ => none
  heap := fun address => if address = 0 then some byteCell else none
  next := 1

/-- The field of `byteCell` is an object: `FieldsObjects`. -/
theorem byteState_fieldsObjects : FieldsObjects byteState := by
  intro address object objectFields usizeFields scalarBytes hheap hpayload value hvalue
  simp only [byteState] at hheap
  split at hheap
  · obtain rfl := Option.some.inj hheap
    obtain ⟨rfl, rfl, rfl⟩ : objectFields = [.tagged 0] ∧ usizeFields = [] ∧ scalarBytes = [0] := by
      simpa [byteCell] using hpayload.symm
    obtain rfl := List.mem_singleton.mp hvalue
    trivial
  · cases hheap

/-- `.heap 0` has the layout of `byteLayouts` in `byteState`: `byteCell` is a cell of `S.mk`. -/
theorem byteState_layoutAt : LayoutAt byteLayouts `S byteState (.heap 0) := by
  have hctor : CtorAt byteState byteInfo (.heap 0) := by
    refine ⟨0, rfl, by decide, fun object h => ?_⟩
    simp [byteState] at h
    subst h
    exact ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩
  refine ⟨fun address h => ?_, fun tag htag => ⟨byteInfo, ?_, hctor⟩⟩
  · cases h
    decide
  · rw [hctor.caseTag?_eq htag]
    rfl

/-- The caller's argument `.heap 0` gives `x` the layout of `S` at the entry of `mix`. -/
theorem byteState_callLayouts :
    CallLayouts byteLayouts byteTypes mixProgram.decls `mix [.heap 0] byteState := by
  intro d hd _ x typeName hmem param value hzip _
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
  have hzip' : (param, value) ∈ [(objParam, Value.heap 0)] := hzip
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hzip')
  exact byteState_layoutAt

/-- At the source model itself: a closed call of `mix` at `.heap 0` from `byteState` returns no
heap reference. -/
example (state' : Runtime.State) (result : Value)
    (h : closedCall (rt := ghostRC (model Model.prims)) mixProgram.decls Model.prims.call
      Model.enter Model.leave `mix [.heap 0] byteState state' result) :
    ∀ address, result ≠ .heap address := by
  have hargs : ArgsFit mixProgram.decls `mix [.heap 0] := fun d hd _ => by
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨rfl, fun param value hmem => ?_⟩
    obtain ⟨rfl, rfl⟩ : param = objParam ∧ value = .heap 0 := by
      simpa [mixDecl] using hmem
    exact ⟨trivial, fun _ h => nomatch h⟩
  exact (mix_fieldsMixedModel `mix (by simp [Program.names, mixProgram, mixDecl]) [.heap 0]
    hargs).2 byteState state' result
    ⟨byteState_fieldsObjects, ctorsAt_nil _ _, hargs, byteState_callLayouts⟩ h none (by decide)

/-- The verdict of the typed contract at `mixProgram` with the layouts of `byteLayouts`, `x` typed
`S`, no constructor assumed, every variable scalar and tagged, the `let`s of scalar projections
and no class. -/
theorem mix_mixedModelVerdict : mixedModelVerdict mixProgram u8Witness [] (fun _ => true)
    (fun _ => true) sprojLets (fun _ => none) (fun _ => []) byteLayouts byteTypes = true := by
  decide +kernel

/-- `OwningCall.closedFieldsMixedVerdict` at `mixProgram` from the one `Bool`
`mix_mixedModelVerdict`, with the owned and the borrowed arguments read off the parameter of `mix`
(`paramValues`). -/
theorem mix_fieldsMixedVerdict (function : Name) (hfunction : function ∈ mixProgram.names)
    (values : List Value)
    (htyped : ∀ d ∈ mixProgram.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Model.prims with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧ ArgsFit mixProgram.decls function values ∧
          CallLayouts byteLayouts byteTypes mixProgram.decls function values state) ∧
          closedCall (rt := ghostRC (model Model.prims)) mixProgram.decls Model.prims.call
            Model.enter Model.leave function values state state' result }
      (closedCounted mixProgram.decls Model.prims) function values
        (paramValues (fun entry => if entry.1 then none else some entry.2) mixProgram.decls
          function values)
        (paramValues (fun entry => if entry.1 then some entry.2 else none) mixProgram.decls
          function values) ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      ArgsFit mixProgram.decls function values ∧
      CallLayouts byteLayouts byteTypes mixProgram.decls function values state →
      closedCall (rt := ghostRC (model Model.prims)) mixProgram.decls Model.prims.call
        Model.enter Model.leave function values state state' result →
      KindResults { program := mixProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result :=
  OwningCall.closedFieldsMixedVerdict (P := mixProgram) (ctors := []) rfl mix_mixedModelVerdict
    sprojLets_premise (fun _ _ h => nomatch h) function hfunction values htyped

/-- The `let` `y := mkS` of the variable `y`, a full application of `mkS`. -/
def mkSLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := .const `obj [], value := .fap `mkS #[] }

/-- The result type `S` of `mkS`, and no result type of any other function. -/
def mkSResults (f : Name) : Option Name := if f = `mkS then some `S else none

/-- `letResultTyped` accepts `mkSLet` at `y` typed `S`, which `untyped` rejects. -/
theorem mkSLet_resultTyped : letResultTyped mkSResults [(⟨`y⟩, `S)] mkSLet = true ∧
    untyped [(⟨`y⟩, `S)] mkSLet.fvarId = false := by decide

/-- `ResultLayouts` at a call relation whose calls of `mkS` return the cell at address 0 of
`byteState`: the results of the type `S` have the layout of `byteLayouts`. -/
theorem byteState_resultLayouts :
    ResultLayouts (primitives := Model.prims) byteLayouts mkSResults
      fun f _ _ state' result => f = `mkS ∧ state' = byteState ∧ result = .heap 0 := by
  rintro f _ _ _ _ ⟨rfl, rfl, rfl⟩ typeName hresult
  simp only [mkSResults, ↓reduceIte, Option.some.injEq] at hresult
  exact hresult ▸ byteState_layoutAt

/-- `CallResultLayouts` at the call relation of `byteState_resultLayouts`, at every argument. -/
theorem byteState_callResultLayouts :
    CallResultLayouts (primitives := Model.prims) byteLayouts [] [] mkSResults
      fun f _ _ state' result => f = `mkS ∧ state' = byteState ∧ result = .heap 0 :=
  fun f vs s s' v h _ => byteState_resultLayouts f vs s s' v h

/-- The body `let y := mkS; return y` passes `layoutCheckedLets` at `letResultTyped` and
`returnTyped` at `y` typed `S`: the code checks of `closedCall_resultLayouts`, at a function of
the result type `S`. -/
theorem mkSBody_resultChecked :
    layoutCheckedLets (fun _ _ => true) (letResultTyped mkSResults [(⟨`y⟩, `S)])
        [(⟨`y⟩, `S)] (.let mkSLet (.return ⟨`y⟩)) = true ∧
      returnTyped [(⟨`y⟩, `S)] `S (.let mkSLet (.return ⟨`y⟩)) = true := by decide

/-- The owned parameter `x : obj`. -/
def ownedObj : Param .impure := { objParam with borrow := false }

/-- `f x := code` of the type `obj` on the owned parameter `ownedObj`. -/
def ownedDecl (f : Name) (code : Code .impure) : Decl .impure where
  toSignature :=
    { name := f, levelParams := [], type := .const `obj [], params := #[ownedObj] }
  value := .code code
  recursive := false
  inlineAttr? := none

/-- The result type `S` of `g`, and no result type of any other function. -/
def sResults (g f : Name) : Option Name := if f = g then some `S else none

/-- `let y := g x; cases y | S.mk => return y`: a `cases` on the result of a call of `g`. -/
def useCases (g : Name) : Code .impure :=
  .let { fvarId := ⟨`y⟩, binderName := `y, type := .const `obj [],
         value := .fap g #[.fvar ⟨`x⟩] }
    (.cases (.mk `S (.const `obj []) ⟨`y⟩ #[.ctorAlt byteInfo (.return ⟨`y⟩)]))

/-- `idS x := return x` and `use x := useCases idS`. -/
def useProgram : Source.Program :=
  { decls := [ownedDecl `idS (.return ⟨`x⟩), ownedDecl `use (useCases `idS)], prims := [] }

/-- `x` and `y` typed `S`. -/
def useTypes : List (FVarId × Name) := [(⟨`x⟩, `S), (⟨`y⟩, `S)]

/-- `mixedModelVerdict` rejects `useProgram` at `useTypes`: `layoutCheckedWith` takes no `let` of
the typed variable `y`. -/
theorem use_mixedModelVerdict : mixedModelVerdict useProgram u8Witness [] (fun _ => false)
    (fun _ => false) sprojLets (fun _ => none) (fun _ => []) byteLayouts useTypes = false := by
  decide +kernel

/-- `mixedResultsVerdict` accepts `useProgram` at `useTypes` and the result type `S` of `idS`:
the `let` of `y` binds the result of `idS`, and `idS` returns `x`, typed `S`; both functions
return objects (`scalar` and `tagged` false). -/
theorem use_mixedResultsVerdict : mixedResultsVerdict useProgram u8Witness [] (fun _ => false)
    (fun _ => false) sprojLets (fun _ => none) (fun _ => []) byteLayouts useTypes
      (sResults `idS) = true := by
  decide +kernel

/-- The conclusion of `OwningCall.closedFieldsResultsVerdict` at a program `P`, the types
`types` and the layouts `byteLayouts`, with no constructor assumed and calls that return
objects, at the annotation of `P` with `resultCtors`. -/
def ResultsContract (P : Source.Program) (types : List (FVarId × Name)) (function : Name)
    (values : List Value) : Prop :=
  let P' := P.annotateResults (resultCtors P.decls)
  OwningCall { Model.prims with
      call := fun function values state state' result =>
        MixedArgs [] byteLayouts types P'.decls function values state ∧
        closedCall (rt := ghostRC (model Model.prims)) P.decls Model.prims.call
          Model.enter Model.leave function values state state' result }
    (closedCounted P'.decls Model.prims) function values
      (paramValues (fun entry => if entry.1 then none else some entry.2) P'.decls function values)
      (paramValues (fun entry => if entry.1 then some entry.2 else none) P'.decls function
        values) ∧
  ∀ state state' result, MixedArgs [] byteLayouts types P'.decls function values state →
    closedCall (rt := ghostRC (model Model.prims)) P.decls Model.prims.call Model.enter
      Model.leave function values state state' result →
    KindResults { program := P', witness := u8Witness, entries := [] } (fun _ => none)
      (fun _ => false) (fun _ => false) function values state state' result

/-- `OwningCall.closedFieldsResultsVerdict` at `useProgram` from the one `Bool`
`use_mixedResultsVerdict`: the `cases` on the result of the call of `idS` fits by the layout of
`S`. -/
theorem use_fieldsResultsVerdict (function : Name) (hfunction : function ∈ useProgram.names)
    (values : List Value)
    (htyped : ∀ d ∈ useProgram.decls, d.name = function → ArgsTyped d.params.toList values) :
    ResultsContract useProgram useTypes function values :=
  OwningCall.closedFieldsResultsVerdict rfl use_mixedResultsVerdict sprojLets_premise
    (fun _ _ h => nomatch h) function hfunction values htyped

/-- The `let` `r := c x` of the constructor `c` applied to the parameter. -/
def wrapLet (c : CtorInfo) : LetDecl .impure :=
  { fvarId := ⟨`r⟩, binderName := `r, type := .const `obj [], value := .ctor c #[.fvar ⟨`x⟩] }

/-- `wrap x := let r := c x; return r` and `use x := useCases wrap`. -/
def wrapProgram (c : CtorInfo) : Source.Program :=
  { decls := [ownedDecl `wrap (.let (wrapLet c) (.return ⟨`r⟩)), ownedDecl `use (useCases `wrap)],
    prims := [] }

/-- `y` and `r` typed `S`. -/
def wrapTypes : List (FVarId × Name) := [(⟨`y⟩, `S), (⟨`r⟩, `S)]

/-- `ctorTyped` accepts the `let` of `r` at `S.mk`, the constructor of `byteLayouts` of its tag,
and rejects it at a constructor with no scalar byte; `letResultTyped` rejects it. -/
theorem wrapLet_ctorTyped : ctorTyped byteLayouts wrapTypes (wrapLet byteInfo) = true ∧
    ctorTyped byteLayouts wrapTypes (wrapLet { byteInfo with ssize := 0 }) = false ∧
    letResultTyped (sResults `wrap) wrapTypes (wrapLet byteInfo) = false := by decide

/-- `mixedResultsVerdict` accepts `wrapProgram byteInfo` at `wrapTypes` and the result type `S`
of `wrap`: the `let` of `r` binds a constructor of the layout of `S` (`ctorTyped`), `wrap`
returns `r`, and the `let` of `y` binds the result of `wrap`; `x` is pending in every body. -/
theorem wrap_mixedResultsVerdict : mixedResultsVerdict (wrapProgram byteInfo) u8Witness []
    (fun _ => false) (fun _ => false) sprojLets (fun _ => none)
    (fun d => d.params.toList.map (·.fvarId)) byteLayouts wrapTypes (sResults `wrap) = true := by
  decide +kernel

/-- `mixedResultsVerdict` rejects `wrapProgram` at a constructor without the scalar byte of
`S.mk`: its layout is not that of `S` in `byteLayouts`. -/
theorem wrap_otherResultsVerdict : mixedResultsVerdict (wrapProgram { byteInfo with ssize := 0 })
    u8Witness [] (fun _ => false) (fun _ => false) sprojLets (fun _ => none)
    (fun d => d.params.toList.map (·.fvarId)) byteLayouts wrapTypes (sResults `wrap) = false := by
  decide +kernel

/-- `OwningCall.closedFieldsResultsVerdict` at `wrapProgram byteInfo` from the one `Bool`
`wrap_mixedResultsVerdict`: the `cases` on the result of the call of `wrap` fits by the layout of
`S`, which the constructor that `wrap` returns has. -/
theorem wrap_fieldsResultsVerdict (function : Name)
    (hfunction : function ∈ (wrapProgram byteInfo).names) (values : List Value)
    (htyped : ∀ d ∈ (wrapProgram byteInfo).decls, d.name = function →
      ArgsTyped d.params.toList values) :
    ResultsContract (wrapProgram byteInfo) wrapTypes function values :=
  OwningCall.closedFieldsResultsVerdict rfl wrap_mixedResultsVerdict sprojLets_premise
    (fun _ _ h => nomatch h) function hfunction values htyped

end CertiLeanTest.Ownership.CasesFitTyped
