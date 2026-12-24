/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Ownership.TypedContract
import CertiLean.Contract.Ownership.TypedVerdict
import CertiLeanTest.Ownership.CasesLayout
import CertiLeanTest.Ownership.JoinTyped

/-!
# Instances of the fit of `cases` from the layouts

* `optionCases`: `cases x | none => return y | _ => return z` on `x : Option`, which
  `layoutChecked` accepts at `optionLayouts` with `x` typed `Option` (`optionCases_checked`, by
  `decide`), and `optionCases_fit`: `CasesFit.ofLayouts` at the primitives of the source model
  from the state where `x` holds `box(0)`, the fit at its constructor alternative.
* Codes outside the check stay rejected: a `setTag`, a constructor alternative on a scrutinee
  without a type, a `let` that binds the typed variable, and an alternative whose layout is not
  the layout of its tag.
* `outer_joinLayouts`: `OwningCall.closedJoinLayouts` at `outerProgram` (as `outer_joinChecked`
  for `OwningCall.closedJoinChecked`) with no typed variable, and an `example` of it at the
  primitives of the source model.
* `u8Cases`: `cases b | false => return b | true => return b` on a parameter `b : UInt8`, which
  `layoutChecked` accepts at `boolLayouts` (`u8Cases_checked`). `scalar_layoutsHold`:
  `LayoutsHold.ofArgsLayouts` with `ArgsLayouts.ofScalar` gives `LayoutsHold` after the binding
  of `b` to every scalar `u8` (`scalar_bind`: the binding exists), and `u8Cases_fit`:
  `CasesFit.ofLayouts` from it.
  `scalar_altValue`: a scalar meets `AltValue` at a constructor without fields;
  `heap_not_altValue`: a heap reference does not.
* `u8_joinLayouts`: `OwningCall.closedJoinLayouts` at `u8Program` (the one declaration
  `pick b := u8Cases`) with `b` typed `Bool` (`hentry` by `LayoutsHold.ofArgsLayouts` and
  `ArgsLayouts.ofScalar`), and an `example` of it at the primitives of the source model: a closed
  call of `pick` at a scalar `u8` returns no heap reference.
* `twoCell_layoutAt`, `twoCell_layoutsHold`: at a parameter of a reference type, the cell of `C`
  at address 0 of `twoCell` has the layout of `wrapLayouts`, so `LayoutsHold.ofArgsLayouts`
  gives `LayoutsHold` after the binding of `p` to it, entered from `twoCell` (`twoCell_bind`: the
  binding exists). Outside: the cell without fields at address 1 and an address past the cells
  have no layout there (`twoCell_cell_not_layoutAt`, `twoCell_next_not_layoutAt`).
* `twoCell_call_layoutsHold`: the call site `f _uniq.1` from `twoCell`, where `_uniq.1` is typed
  `W` (`twoCell_callerLayouts`, `twoCell_args_checked`): `ArgsLayouts.ofEvalArgs` and
  `LayoutsHold.ofArgsLayouts` give `LayoutsHold` at `p` after the binding. Outside the check: an
  erased argument and a variable of another type (`erased_args_unchecked`,
  `otherType_args_unchecked`).
* `callCode_restrict`: `exec_layoutsRestrict` at the run of `let y := f _uniq.1; return y` from
  `twoCell` under a call relation `heapCall` (`callCode_exec`), with `f p := return p` and
  `_uniq.1` typed `W` (the variable of `p` is `_uniq.1` as well); an `example` of
  `exec_bodyLayouts`. Outside: a call at an erased
  argument (`erasedCall_not_callsTyped`).
* `u8_joinCallLayouts`: `OwningCall.closedJoinCallLayouts` at `u8Program`, with no `hentry`
  premise (`u8Cases_callsTyped`: `u8Cases` makes no call).
* `unwrap_joinCallLayouts`: `OwningCall.closedJoinCallLayouts` at `unwrapProgram` (the one
  declaration `unwrap p := wrapCases`, `wrapCases` = `cases p | C => return p`) with the reference
  parameter `p : tobj` typed `W` at `wrapLayouts`: the layout of `p` at the entry comes from the
  caller's argument (`CallLayouts`). An `example` of it at the primitives of the source model: a
  closed call of `unwrap` at `.heap 0` from `twoCell` (`twoCell_fieldsObjects`,
  `twoCell_callLayouts`) returns an object. Outside: the cell without fields at address 1
  (`twoCell_cell_not_callLayouts`), and `unwrap_entry_fails`: the entry premise of
  `OwningCall.closedJoinLayouts` at `FieldsObjects` fails at `unwrapProgram`, so only
  `closedJoinCallLayouts` applies there.
* `caller_joinCallLayouts`: `OwningCall.closedJoinCallLayouts` at `callerProgram`, where
  `caller p := let y := unwrap p; return y` calls `unwrap` at its parameter, typed `W` in both
  (`unwrapCall_callsTyped`): the layout of the argument of the inner call comes from the caller's
  state. An `example` of it at the primitives of the source model: a closed call of `caller` at
  `.heap 0` from `twoCell` returns an object.
* `u8_fieldsLayouts`: `OwningCall.closedFieldsLayouts` at `u8Program`, with no premise on the
  `cases`, and an `example` of it at the primitives of the source model.
* `u8_fieldsLayoutsModel`: `OwningCall.closedFieldsLayoutsModelChecked` at `u8Program`, the
  source model itself on both sides, with no premise on the `cases` and none on the primitives,
  its per-program premises decided as two `Bool`s (`u8_typedModelCheck`, `u8_layoutsCheck`): the
  annotation of `u8Program` with `resultCtors` is `u8Program` (`pick` returns its parameter); an
  `example` of it at a scalar `u8`.
* `u8_fieldsLayoutsVerdict`: `OwningCall.closedFieldsLayoutsVerdict` at `u8Program` from the one
  `Bool` `u8_layoutsModelVerdict`, with the owned and the borrowed arguments read off the
  parameter of `pick` (`paramValues`).
-/

namespace CertiLeanTest.Ownership.CasesFitLayout

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call
open CertiLeanTest.Ownership.JumpOwned CertiLeanTest.Ownership.JoinTree
open CertiLeanTest.Ownership.EnterJoin CertiLeanTest.Ownership.CasesLayout

/-- `cases x | none => return y | _ => return z` on `x : Option`. -/
def optionCases : Code .impure :=
  .cases (.mk ``Option (.const `obj []) ⟨`x⟩
    #[.ctorAlt CasesLayout.noneInfo (.return ⟨`y⟩), .default (.return ⟨`z⟩)])

/-- `layoutChecked` accepts `optionCases` with `x` typed `Option`: the alternative `none` has the
layout of tag 0 of `optionLayouts`. -/
theorem optionCases_checked :
    layoutChecked optionLayouts [(⟨`x⟩, ``Option)] optionCases = true := by
  decide

/-- `CasesFit.ofLayouts` at `optionCases`, under the primitives of the source model and no call,
from the state where `x` holds `box(0)` (`tagged_layoutsHold`): the `cases` fits `AltValue`. -/
theorem optionCases_fit :
    CasesFit (withCall (ghostRC (model Model.prims)) (fun _ _ _ _ _ => False)) AltValue
      (fun _ _ _ => True) (Runtime.State.empty.write ⟨`x⟩ (.tagged 0)) optionCases :=
  CasesFit.ofLayouts (R := fun _ _ _ _ _ => False) prims_keepsLayouts prims_keepsLocals
    (fun _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ h => h.elim) optionCases
    (fun _ _ _ _ => trivial) optionCases_checked _ (tagged_layoutsHold ⟨`x⟩)

/-- `layoutChecked` rejects a `setTag`, which changes the tag of a cell. -/
theorem setTag_unchecked :
    layoutChecked optionLayouts [(⟨`x⟩, ``Option)] (.setTag ⟨`x⟩ 1 (.return ⟨`x⟩)) = false :=
  rfl

/-- `layoutChecked` rejects a constructor alternative on a scrutinee without a type. -/
theorem optionCases_untyped : layoutChecked optionLayouts [] optionCases = false := by
  decide

/-- `layoutChecked` rejects a `let` that binds the typed variable `x`. -/
theorem let_typed_unchecked :
    layoutChecked optionLayouts [(⟨`x⟩, ``Option)]
      (.let { fvarId := ⟨`x⟩, binderName := `x, type := .const `obj [], value := .erased }
        (.return ⟨`x⟩)) = false := by
  decide

/-- `layoutChecked` rejects an alternative of tag 1 whose layout has two fields, which is not the
layout of `Option.some`. -/
theorem wrongLayout_unchecked :
    layoutChecked optionLayouts [(⟨`x⟩, ``Option)]
      (.cases (.mk ``Option (.const `obj []) ⟨`x⟩
        #[.ctorAlt { CasesLayout.someInfo with size := 2 } (.return ⟨`y⟩)])) = false := by
  decide

/-- `OwningCall.closedJoinLayouts` at `outerProgram` with `outerWitness`, over the calls of
`moveLogical` as in `outer_joinChecked`, under primitives that keep the locals, the kinds,
`FieldsObjects` and the layouts, with no typed variable (`types := []`, where `LayoutsHold`
holds in every state): every closed call of the program from a caller state of `FieldsObjects`
meets `OwningCall` against the counted calls of `moveCounted` closed over it and returns a value
of the kind of its function. The checks accept the body `outerJump` (by `decide`), the calls of
`moveLogical` keep the state. -/
theorem outer_joinLayouts (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    (hlayouts : primitives.KeepsLayouts) (ok : Value → Prop)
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
  refine OwningCall.closedJoinLayouts (P := outerProgram) (W := outerWitness)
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
    (layouts := optionLayouts) (types := []) (inv := fun _ _ => FieldsObjects)
    (pre := ArgsFit outerProgram.decls) outer_check
    (by simp [Program.names, outerProgram]) (by simp [outerProgram, outerDecl])
    (names := fun _ => [(uniqFVarId 5).name, (uniqFVarId 1).name]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_
    (fun _ _ _ _ _ _ _ _ hx => refParams_bodyVars _ hx)
    ⟨hlayouts.literal, hlayouts.partialApply, hlayouts.applyClosure, hlayouts.reset,
      hlayouts.reuse, hlayouts.box, hlayouts.unbox⟩
    (fun _ _ _ _ _ h => by obtain ⟨rfl, -⟩ := h; exact LayoutsKept.refl _) ?_
    (fun _ _ _ _ _ _ _ _ _ _ _ hmem _ => nomatch hmem)
    (fun _ _ _ h => h) (fun R _ _ _ _ _ _ _ _ _ _ _ _ _ hexec => exec_mono
      (rt := withCall (ghostRC (model (moveLogical primitives ok))) R)
      (fun _ _ _ _ _ h => ⟨h, id⟩) hexec)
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

/-- The premises of `outer_joinLayouts` hold at the primitives of the source model: a closed call
of `outer` at one heap reference from a state of `FieldsObjects` returns an object. -/
example (address : Address) (state state' : Runtime.State) (result : Value)
    (hstate : FieldsObjects state)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims Value.IsObject)))
      outerProgram.decls (moveLogical Model.prims Value.IsObject).call Model.enter Model.leave
      `outer [.heap address] state state' result) :
    result.IsObject :=
  ((outer_joinLayouts Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    prims_keepsLayouts _ (fun _ h => h) `outer [.heap address] (fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      refine ⟨rfl, fun param value hmem => ?_⟩
      obtain ⟨rfl, rfl⟩ : param = ownedParam ∧ value = .heap address := by
        simpa [outerDecl] using hmem
      exact ⟨trivial, fun _ h => nomatch h⟩)).2 state state' result hstate h (some false)
    (by decide)).1

/-- The constructors of `Bool` by tag: at every tag a constructor without fields. -/
def boolLayouts : Name → Nat → Option CtorInfo
  | _, tag => some { name := ``Bool.false, cidx := tag, size := 0, usize := 0, ssize := 0 }

/-- `Bool.false`, tag 0 without fields. -/
def falseInfo : CtorInfo := { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- `Bool.true`, tag 1 without fields. -/
def trueInfo : CtorInfo := { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }

/-- `cases b | false => return b | true => return b` on `b : UInt8`. -/
def u8Cases : Code .impure :=
  .cases (.mk ``Bool (.const ``UInt8 []) ⟨`b⟩
    #[.ctorAlt falseInfo (.return ⟨`b⟩), .ctorAlt trueInfo (.return ⟨`b⟩)])

/-- `layoutChecked` accepts `u8Cases` with `b` typed `Bool`. -/
theorem u8Cases_checked :
    layoutChecked boolLayouts [(⟨`b⟩, ``Bool)] u8Cases = true := by
  decide

/-- The parameter `b : UInt8`. -/
def u8Param : Param .impure :=
  { fvarId := ⟨`b⟩, binderName := `b, type := .const ``UInt8 [], borrow := false }

/-- The binding of `b` to a scalar `u8` exists in every entered state. -/
theorem scalar_bind (n : UInt8) (state : Runtime.State) :
    ∃ bound, CertiLean.bindParams (ghostRC (model Model.prims)) [u8Param]
      [.scalar (.uint8 n)] (Model.enter state) = some bound :=
  ⟨_, rfl⟩

/-- `LayoutsHold.ofArgsLayouts` with `ArgsLayouts.ofScalar` at `u8Param`: after the binding of
`b` to a scalar `u8`, `b` has the layout of `Bool`. -/
theorem scalar_layoutsHold (n : UInt8) (state bound : Runtime.State)
    (hbind : CertiLean.bindParams (ghostRC (model Model.prims)) [u8Param]
      [.scalar (.uint8 n)] (Model.enter state) = some bound) :
    LayoutsHold boolLayouts [(⟨`b⟩, ``Bool)] bound :=
  LayoutsHold.ofArgsLayouts (by decide) (ArgsLayouts.ofScalar (fun _ _ _ _ => ⟨_, rfl, rfl⟩)
    (fun _ _ _ param hparam _ => by
      obtain rfl := List.mem_singleton.mp hparam
      rfl)
    ⟨rfl, fun param value hmem => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
      exact fun _ h => nomatch h⟩) hbind

/-- `CasesFit.ofLayouts` at `u8Cases`, under the primitives of the source model and no call,
after the binding of `b` to a scalar `u8`: the `cases` fits `AltValue`. -/
theorem u8Cases_fit (n : UInt8) (state bound : Runtime.State)
    (hbind : CertiLean.bindParams (ghostRC (model Model.prims)) [u8Param]
      [.scalar (.uint8 n)] (Model.enter state) = some bound) :
    CasesFit (withCall (ghostRC (model Model.prims)) (fun _ _ _ _ _ => False)) AltValue
      (fun _ _ _ => True) bound u8Cases :=
  CasesFit.ofLayouts (R := fun _ _ _ _ _ => False) prims_keepsLayouts prims_keepsLocals
    (fun _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ h => h.elim) u8Cases
    (fun _ _ _ _ => trivial) u8Cases_checked _ (scalar_layoutsHold n state bound hbind)

/-- A scalar `u8` meets `AltValue` at the constructor `Bool.true`, which has no fields. -/
theorem scalar_altValue (counted : Runtime.State) (n : UInt8) (code : Code .impure) :
    AltValue counted (.ctorAlt trueInfo code) (.scalar (.uint8 n)) := by
  show ∀ address, Value.scalar (.uint8 n) ≠ .heap address
  exact fun _ h => nomatch h

/-- A heap reference does not meet `AltValue` at a constructor without fields. -/
theorem heap_not_altValue (counted : Runtime.State) (address : Address) (code : Code .impure) :
    ¬ AltValue counted (.ctorAlt trueInfo code) (.heap address) := by
  show ¬ ∀ address', Value.heap address ≠ .heap address'
  exact fun h => h address rfl

/-- The declaration `pick b := u8Cases` with the one owned parameter `u8Param` (`b : UInt8`),
returning a `UInt8`. -/
def u8Decl : Decl .impure where
  toSignature :=
    { name := `pick, levelParams := [], type := .const ``UInt8 [], params := #[u8Param] }
  value := .code u8Cases
  recursive := false
  inlineAttr? := none

/-- The program of the one declaration `u8Decl`. -/
def u8Program : Source.Program := { decls := [u8Decl], prims := [] }

/-- The witness without join point entries. -/
def u8Witness : Witness := { joins := [] }

/-- The checker accepts `u8Program` with `u8Witness`. -/
theorem u8_check : Ownership.check u8Program u8Witness = true := by decide

/-- The checker's signatures at `u8Program` with `u8Witness`: `pick` has one owned parameter, and
no other function is signed. -/
theorem u8_flags (function : Name) (flags : List Bool) (hsign : signature
    { program := u8Program, witness := u8Witness, entries := [] } function = some flags) :
    flags = [false] := by
  cases h : u8Decl.name == function <;>
    simp only [signature, u8Program, List.find?, h] at hsign
  · simp [u8Witness] at hsign
  · exact (Option.some.inj hsign).symm

/-- `OwningCall.closedJoinLayouts` at `u8Program` with `u8Witness`, over the calls of
`moveLogical` that return no heap reference, with `b` typed `Bool` at `boolLayouts`: the
`cases` on the scalar parameter fits by `CasesFit.ofLayouts`, and `hentry` is
`LayoutsHold.ofArgsLayouts` with `ArgsLayouts.ofScalar`. Every closed call of the program from a
caller state of `FieldsObjects` meets `OwningCall` against the counted calls of `moveCounted`
closed over it and returns a value of the kind of its function. -/
theorem u8_joinLayouts (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    (hlayouts : primitives.KeepsLayouts) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∀ address, value ≠ .heap address) (function : Name)
    (values : List Value) (htyped : ArgsFit u8Program.decls function values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => FieldsObjects state ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted u8Program.decls (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
        (moveLogical primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result := by
  refine OwningCall.closedJoinLayouts (P := u8Program) (W := u8Witness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => true) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (objects := fun _ _ => []) (pending := fun _ => [])
    (joinParams := programJoinParams
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls)
    (joinVars := programJoinVars
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls)
    (layouts := boolLayouts) (types := [(⟨`b⟩, ``Bool)]) (inv := fun _ _ => FieldsObjects)
    (pre := ArgsFit u8Program.decls) u8_check
    (by simp [Program.names, u8Program]) (by simp [u8Program, u8Decl])
    (names := fun _ => [`b]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_
    (fun _ _ _ _ _ _ _ _ hx => nomatch hx)
    ⟨hlayouts.literal, hlayouts.partialApply, hlayouts.applyClosure, hlayouts.reset,
      hlayouts.reuse, hlayouts.box, hlayouts.unbox⟩
    (fun _ _ _ _ _ h => by obtain ⟨rfl, -⟩ := h; exact LayoutsKept.refl _) ?_ ?_
    (fun _ _ _ h => h) (fun R _ _ _ _ _ _ _ _ _ _ _ _ _ hexec => exec_mono
      (rt := withCall (ghostRC (model (moveLogical primitives ok))) R)
      (fun _ _ _ _ _ h => ⟨h, id⟩) hexec)
    function values htyped htyped
  · intro d hd param hparam
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : param = u8Param := by simpa [u8Decl] using hparam
    decide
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
    decide
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact u8Cases_checked
  · intro d hd _ hargs _ _ _ hbind
    obtain rfl := List.mem_singleton.mp hd
    exact LayoutsHold.ofArgsLayouts (by decide)
      (ArgsLayouts.ofScalar (fun _ _ _ _ => ⟨_, rfl, rfl⟩)
        (fun _ _ _ param hparam _ => by
          obtain rfl : param = u8Param := by simpa [u8Decl] using hparam
          rfl) hargs) hbind

/-- `u8Cases` makes no call: `LetsHold (CallsLayoutTyped ..)` holds of it. -/
theorem u8Cases_callsTyped :
    LetsHold (CallsLayoutTyped [(⟨`b⟩, ``Bool)] u8Program.decls) u8Cases :=
  LetsHold.ofCases fun alt halt => by
    have h : alt ∈ [Alt.ctorAlt falseInfo (.return ⟨`b⟩), .ctorAlt trueInfo (.return ⟨`b⟩)] :=
      halt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> trivial

/-- `OwningCall.closedJoinCallLayouts` at `u8Program`, with the premises of `u8_joinLayouts`
except `hentry` and with `u8Cases_callsTyped`: every closed call of `pick` from a caller state of
`FieldsObjects` at arguments with the layouts of `boolLayouts` (`CallLayouts`) meets `OwningCall`
and returns a value of the kind of its function. -/
theorem u8_joinCallLayouts (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    (hlayouts : primitives.KeepsLayouts) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∀ address, value ≠ .heap address) (function : Name)
    (values : List Value) (htyped : ArgsFit u8Program.decls function values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => (FieldsObjects state ∧
          CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state) ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted u8Program.decls (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, FieldsObjects state ∧
      CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
        (moveLogical primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result := by
  refine OwningCall.closedJoinCallLayouts (P := u8Program) (W := u8Witness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => true) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (objects := fun _ _ => []) (pending := fun _ => [])
    (joinParams := programJoinParams
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls)
    (joinVars := programJoinVars
      (callKinds { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls)
    (layouts := boolLayouts) (types := [(⟨`b⟩, ``Bool)])
    (pre := ArgsFit u8Program.decls) u8_check
    (by simp [Program.names, u8Program]) (by simp [u8Program, u8Decl])
    (names := fun _ => [`b]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_
    (fun _ _ _ _ _ _ _ _ hx => nomatch hx)
    ⟨hlayouts.literal, hlayouts.partialApply, hlayouts.applyClosure, hlayouts.reset,
      hlayouts.reuse, hlayouts.box, hlayouts.unbox⟩
    (fun _ _ _ _ _ h => by obtain ⟨rfl, -⟩ := h; exact LayoutsKept.refl _) ?_ ?_
    function values htyped htyped
  · intro d hd param hparam
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : param = u8Param := by simpa [u8Decl] using hparam
    decide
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
    decide
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact u8Cases_checked
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact u8Cases_callsTyped

/-- The premises of `u8_joinLayouts` hold at the primitives of the source model: a closed call
of `pick` at a scalar `u8` from a state of `FieldsObjects` returns no heap reference. -/
example (n : UInt8) (state state' : Runtime.State) (result : Value)
    (hstate : FieldsObjects state)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims
        fun value => ∀ address, value ≠ .heap address)))
      u8Program.decls (moveLogical Model.prims fun value => ∀ address, value ≠ .heap address).call
      Model.enter Model.leave `pick [.scalar (.uint8 n)] state state' result) :
    ∀ address, result ≠ .heap address :=
  (u8_joinLayouts Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    prims_keepsLayouts (fun value => ∀ address, value ≠ .heap address) (fun _ h => h)
    `pick [.scalar (.uint8 n)] (fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      refine ⟨rfl, fun param value hmem => ?_⟩
      obtain ⟨rfl, rfl⟩ : param = u8Param ∧ value = .scalar (.uint8 n) := by
        simpa [u8Decl] using hmem
      exact fun _ h => nomatch h)).2 state state' result hstate h none (by decide)

/-- The constructor `C` of `wrapInfo` (tag 0, one object field) at tag 0 of every type. -/
def wrapLayouts : Name → Nat → Option CtorInfo
  | _, 0 => some wrapInfo
  | _, _ => none

/-- `.heap 0` has the layout of `wrapLayouts` in `twoCell`: `outerCell` at address 0 is a cell of
`C` (`twoCell_altValue`). -/
theorem twoCell_layoutAt : LayoutAt wrapLayouts `W twoCell (.heap 0) := by
  have hctor : CtorAt twoCell wrapInfo (.heap 0) := twoCell_altValue (.return (uniqFVarId 1))
  refine ⟨fun address h => ?_, fun tag htag => ⟨wrapInfo, ?_, hctor⟩⟩
  · cases h
    decide
  · rw [hctor.caseTag?_eq htag]
    rfl

/-- The binding of `p` to `.heap 0` exists in the state entered from `twoCell`. -/
theorem twoCell_bind : ∃ bound, CertiLean.bindParams (ghostRC (model Model.prims))
    [ownedParam] [.heap 0] (Model.enter twoCell) = some bound :=
  ⟨_, rfl⟩

/-- `LayoutsHold.ofArgsLayouts` at a parameter of a reference type: after the binding of `p` to
`.heap 0`, entered from `twoCell`, `p` has the layout of `wrapLayouts`. -/
theorem twoCell_layoutsHold (bound : Runtime.State)
    (hbind : CertiLean.bindParams (ghostRC (model Model.prims)) [ownedParam] [.heap 0]
      (Model.enter twoCell) = some bound) :
    LayoutsHold wrapLayouts [(ownedParam.fvarId, `W)] bound :=
  LayoutsHold.ofArgsLayouts (by simp) (fun _ _ hmem _ _ hzip _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hzip)
    exact twoCell_layoutAt) hbind

/-- The cell without fields at address 1 of `twoCell` does not have the layout of
`wrapLayouts`, whose constructor at its tag has one object field. -/
theorem twoCell_cell_not_layoutAt : ¬ LayoutAt wrapLayouts `W twoCell (.heap 1) := by
  intro h
  obtain ⟨info, hinfo, hrep⟩ := h.2 0 rfl
  obtain rfl : info = wrapInfo := (Option.some.inj hinfo).symm
  have hctor : CtorAt twoCell wrapInfo (.heap 1) := hrep
  obtain ⟨address, heq, -, hobject⟩ := hctor
  cases heq
  obtain ⟨-, objectFields, _, _, hpayload, hlen, -⟩ := hobject cell rfl
  cases hpayload
  exact absurd hlen (by decide)

/-- An address past the cells of `twoCell` has no layout there. -/
theorem twoCell_next_not_layoutAt : ¬ LayoutAt wrapLayouts `W twoCell (.heap 2) :=
  fun h => absurd (h.1 2 rfl) (by decide)

/-- In `twoCell` the variable `_uniq.1`, typed `W`, has the layout of `wrapLayouts`. -/
theorem twoCell_callerLayouts : LayoutsHold wrapLayouts [(uniqFVarId 1, `W)] twoCell := by
  intro x typeName value hmem hread
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
  obtain rfl : value = .heap 0 := (Option.some.inj hread).symm
  exact twoCell_layoutAt

/-- The call `f _uniq.1` at the parameter `p` typed `W` passes the type of `_uniq.1`. -/
theorem twoCell_args_checked : argsLayoutTyped [(uniqFVarId 1, `W)] [(ownedParam.fvarId, `W)]
    [ownedParam] [.fvar (uniqFVarId 1)] = true := by decide

/-- The argument `_uniq.1` evaluates to `.heap 0` in `twoCell`. -/
theorem twoCell_evalArgs : EvalArgs (ghostRC (model Model.prims)) twoCell
    [.fvar (uniqFVarId 1)] [.heap 0] :=
  .cons (.fvar rfl) .nil

/-- The call site of `f _uniq.1` from `twoCell`: every evaluation of the arguments and binding of
`p` gives `LayoutsHold` at `p` typed `W` (`ArgsLayouts.ofEvalArgs`, then
`LayoutsHold.ofArgsLayouts`); `twoCell_evalArgs` and `twoCell_bind` meet the premises. -/
theorem twoCell_call_layoutsHold {values : List (ghostRC (model Model.prims)).Value}
    {bound : Runtime.State}
    (hev : EvalArgs (ghostRC (model Model.prims)) twoCell [.fvar (uniqFVarId 1)] values)
    (hbind : CertiLean.bindParams (ghostRC (model Model.prims)) [ownedParam] values
      (Model.enter twoCell) = some bound) :
    LayoutsHold wrapLayouts [(ownedParam.fvarId, `W)] bound :=
  LayoutsHold.ofArgsLayouts (by simp)
    (ArgsLayouts.ofEvalArgs twoCell_callerLayouts twoCell_args_checked hev) hbind

/-- An erased argument at the typed parameter is outside the check. -/
theorem erased_args_unchecked : argsLayoutTyped [(uniqFVarId 1, `W)] [(ownedParam.fvarId, `W)]
    [ownedParam] [.erased] = false := by decide

/-- A variable of another type at the typed parameter is outside the check. -/
theorem otherType_args_unchecked : argsLayoutTyped [(uniqFVarId 1, `V)]
    [(ownedParam.fvarId, `W)] [ownedParam] [.fvar (uniqFVarId 1)] = false := by decide

/-- A call relation that returns `.heap 0` and keeps the state. -/
def heapCall : Source.CallRel (ghostRC (model Model.prims)) :=
  fun _ _ state state' value => state' = state ∧ value = .heap 0

/-- `f p := return p`. -/
def fDecl : Decl .impure where
  toSignature :=
    { name := `f, levelParams := [], type := .const `tobj [], params := #[ownedParam] }
  value := .code (.return ownedParam.fvarId)
  recursive := false
  inlineAttr? := none

/-- The variable `_uniq.1` typed `W`; it is also the variable of the parameter `p` of `f`. -/
def wTypes : List (FVarId × Name) := [(uniqFVarId 1, `W)]

/-- `let y := f arg; return y` with `y = _uniq.3`. -/
def callCode (arg : Arg .impure) : Code .impure :=
  let value : LetValue .impure := .fap `f #[arg]
  .let { fvarId := uniqFVarId 3, binderName := `y, type := .const `tobj [], value }
    (.return (uniqFVarId 3))

/-- `callCode (.fvar _uniq.1)` passes `layoutChecked`. -/
theorem callCode_checked :
    layoutChecked wrapLayouts wTypes (callCode (.fvar (uniqFVarId 1))) = true := by decide

/-- The call of `f` in `callCode (.fvar _uniq.1)` passes `argsLayoutTyped` at `f`. -/
theorem callCode_callsTyped :
    LetsHold (CallsLayoutTyped wTypes [fDecl]) (callCode (.fvar (uniqFVarId 1))) := by
  refine (⟨fun f args hval decl hdecl _ => ?_, trivial⟩ : _ ∧ True)
  obtain ⟨rfl, rfl⟩ : f = `f ∧ args = #[.fvar (uniqFVarId 1)] := by
    simpa [callCode] using hval.symm
  obtain rfl := List.mem_singleton.mp hdecl
  decide

/-- The run of `callCode (.fvar _uniq.1)` from `twoCell` under `heapCall`. -/
theorem callCode_exec : Exec (Source.withCall (ghostRC (model Model.prims)) heapCall) .empty twoCell
    (callCode (.fvar (uniqFVarId 1)))
    (.returned (.heap 0) (twoCell.write (uniqFVarId 3) (.heap 0))) :=
  .letStep (.fullApply (.cons (.fvar rfl) .nil) ⟨rfl, rfl⟩) (.return rfl)

/-- The restricted call relation: `heapCall` at arguments with the layouts of `f`'s parameters. -/
def heapCallLayouts : Source.CallRel (Source.withCall (ghostRC (model Model.prims)) heapCall) :=
  fun f vs s s' v => heapCall f vs s s' v ∧ CallLayouts wrapLayouts wTypes [fDecl] f vs s

/-- `exec_layoutsRestrict` at `callCode_exec`: the same run under `heapCallLayouts`, whose calls
have arguments with, in the caller state, the layouts of the parameters of `f`. -/
theorem callCode_restrict :
    Exec (Source.withCall (Source.withCall (ghostRC (model Model.prims)) heapCall) heapCallLayouts)
      .empty twoCell (callCode (.fvar (uniqFVarId 1)))
      (Source.ExecResult.withCall (Source.withCall (ghostRC (model Model.prims)) heapCall) _
        (.returned (.heap 0) (twoCell.write (uniqFVarId 3) (.heap 0)))) :=
  exec_layoutsRestrict (R := heapCall) (layouts := wrapLayouts) (types := wTypes)
    (decls := [fDecl]) prims_keepsLayouts prims_keepsLocals (fun _ _ _ _ _ h => by rw [h.1])
    (fun _ _ _ _ _ h => h.1 ▸ LayoutsKept.refl _) callCode_exec
    (fun _ _ h => by simp [JoinEnv.empty] at h) callCode_checked callCode_callsTyped
    twoCell_callerLayouts

/-- `exec_bodyLayouts` at the body `unreach` of a declaration with the parameter `p`, entered from
`twoCell` at the value of `_uniq.1` (`twoCell_bind`). -/
example (bound : Runtime.State)
    (hbind : CertiLean.bindParams (ghostRC (model Model.prims)) [ownedParam] [.heap 0]
      (Model.enter twoCell) = some bound) :
    Exec (Source.withCall (Source.withCall (ghostRC (model Model.prims)) heapCall) heapCallLayouts)
      .empty bound (.unreach (.const `tobj []))
      (Source.ExecResult.withCall (Source.withCall (ghostRC (model Model.prims)) heapCall) _
        (.unreachable bound)) :=
  exec_bodyLayouts (R := heapCall) (layouts := wrapLayouts) (types := wTypes)
    (decls := [fDecl]) prims_keepsLayouts prims_keepsLocals (fun _ _ _ _ _ h => by rw [h.1])
    (fun _ _ _ _ _ h => h.1 ▸ LayoutsKept.refl _) (by simp)
    (ArgsLayouts.ofEvalArgs twoCell_callerLayouts (by decide) twoCell_evalArgs) hbind (by decide)
    trivial .unreachable

/-- A call of `f` at an erased argument is outside `CallsLayoutTyped`. -/
theorem erasedCall_not_callsTyped :
    ¬ LetsHold (CallsLayoutTyped wTypes [fDecl]) (callCode .erased) :=
  fun h => absurd (h.1 `f #[.erased] rfl fDecl (List.mem_singleton_self _) rfl) (by decide)

/-- `cases p | C => return p` on the parameter `p : tobj` of type `W`. -/
def wrapCases : Code .impure :=
  .cases (.mk `W (.const `tobj []) ownedParam.fvarId
    #[.ctorAlt wrapInfo (.return ownedParam.fvarId)])

/-- `p` typed `W`. -/
def unwrapTypes : List (FVarId × Name) := [(ownedParam.fvarId, `W)]

/-- `layoutChecked` accepts `wrapCases` with `p` typed `W`. -/
theorem wrapCases_checked : layoutChecked wrapLayouts unwrapTypes wrapCases = true := by
  decide

/-- The declaration `unwrap p := wrapCases` with the one owned parameter `ownedParam`
(`p : tobj`), returning a `tobj`. -/
def unwrapDecl : Decl .impure where
  toSignature :=
    { name := `unwrap, levelParams := [], type := .const `tobj [], params := #[ownedParam] }
  value := .code wrapCases
  recursive := false
  inlineAttr? := none

/-- The program of the one declaration `unwrapDecl`. -/
def unwrapProgram : Source.Program := { decls := [unwrapDecl], prims := [] }

/-- The checker accepts `unwrapProgram` with the witness without join point entries. -/
theorem unwrap_check : Ownership.check unwrapProgram u8Witness = true := by decide
/-- `wrapCases` makes no call. -/
theorem wrapCases_callsTyped : LetsHold (CallsLayoutTyped unwrapTypes unwrapProgram.decls) wrapCases :=
  LetsHold.ofCases fun alt halt => by
    obtain rfl : alt = .ctorAlt wrapInfo (.return ownedParam.fvarId) := List.mem_singleton.mp halt
    trivial

/-- The checker's signatures at `unwrapProgram`: `unwrap` has one owned parameter, and no other
function is signed. -/
theorem unwrap_flags (function : Name) (flags : List Bool) (hsign : signature
    { program := unwrapProgram, witness := u8Witness, entries := [] } function = some flags) :
    flags = [false] := by
  cases h : unwrapDecl.name == function <;>
    simp only [signature, unwrapProgram, List.find?, h] at hsign
  · simp [u8Witness] at hsign
  · exact (Option.some.inj hsign).symm

/-- `OwningCall.closedJoinCallLayouts` at `unwrapProgram`, over the calls of `moveLogical` that
return objects, with the REFERENCE parameter `p` typed `W` at `wrapLayouts`: the `cases` on `p`
fits by the layout of the argument in the caller state (`CallLayouts`), with no premise on the
binding of `p`. Every closed call of `unwrap` from a caller state of `FieldsObjects` at an
argument with the layout of `W` meets `OwningCall` and returns an object. -/
theorem unwrap_joinCallLayouts (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    (hlayouts : primitives.KeepsLayouts) (ok : Value → Prop)
    (hok : ∀ value, ok value → value.IsObject) (function : Name)
    (values : List Value) (htyped : ArgsFit unwrapProgram.decls function values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => (FieldsObjects state ∧
          CallLayouts wrapLayouts unwrapTypes unwrapProgram.decls function values state) ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) unwrapProgram.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted unwrapProgram.decls (moveCounted primitives)) function values
      (values.take 1) [] ∧
    ∀ state state' result, FieldsObjects state ∧
      CallLayouts wrapLayouts unwrapTypes unwrapProgram.decls function values state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok))) unwrapProgram.decls
        (moveLogical primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults { program := unwrapProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true) function values state state' result := by
  refine OwningCall.closedJoinCallLayouts (P := unwrapProgram) (W := u8Witness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => false) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (objects := fun _ _ => []) (pending := fun _ => [])
    (joinParams := programJoinParams
      (callKinds { program := unwrapProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true)) unwrapProgram.decls)
    (joinVars := programJoinVars
      (callKinds { program := unwrapProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true)) unwrapProgram.decls)
    (layouts := wrapLayouts) (types := unwrapTypes)
    (pre := ArgsFit unwrapProgram.decls) unwrap_check
    (by simp [Program.names, unwrapProgram]) (by simp [unwrapProgram, unwrapDecl])
    (names := fun _ => [ownedParam.fvarId.name]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_
    (fun _ _ _ _ _ _ _ _ hx => nomatch hx)
    ⟨hlayouts.literal, hlayouts.partialApply, hlayouts.applyClosure, hlayouts.reset,
      hlayouts.reuse, hlayouts.box, hlayouts.unbox⟩
    (fun _ _ _ _ _ h => by obtain ⟨rfl, -⟩ := h; exact LayoutsKept.refl _) ?_ ?_
    function values htyped htyped
  · intro d hd param hparam
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : param = ownedParam := by simpa [unwrapDecl] using hparam
    exact List.mem_singleton_self _
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = wrapCases := by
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
      exact ⟨hok _ hcall.2.2, fun _ _ => rfl⟩
    · cases hkind
  · intro function flags hsign _ values
    obtain rfl := unwrap_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := unwrap_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ hcall _
    obtain ⟨rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold callKinds at hkind
    split at hkind
    · simp at hkind
      subst hkind
      exact ⟨hok _ hresult, fun _ _ => rfl⟩
    · cases hkind
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = wrapCases := by
      injection hval with h
      exact h.symm
    decide
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = wrapCases := by
      injection hval with h
      exact h.symm
    exact wrapCases_checked
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = wrapCases := by
      injection hval with h
      exact h.symm
    exact wrapCases_callsTyped

/-- Every object field of `twoCell` is an object: `outerCell` holds `.heap 1`, `cell` no
field. -/
theorem twoCell_fieldsObjects : FieldsObjects twoCell := by
  intro address object objectFields usizeFields scalarBytes hheap hpayload value hvalue
  simp only [twoCell] at hheap
  split at hheap
  · obtain rfl := Option.some.inj hheap
    obtain ⟨rfl, rfl, rfl⟩ : objectFields = [.heap 1] ∧ usizeFields = [] ∧ scalarBytes = [] := by
      simpa [outerCell] using hpayload.symm
    obtain rfl := List.mem_singleton.mp hvalue
    trivial
  · split at hheap
    · obtain rfl := Option.some.inj hheap
      obtain ⟨rfl, rfl, rfl⟩ : objectFields = [] ∧ usizeFields = [] ∧ scalarBytes = [] := by
        simpa [cell] using hpayload.symm
      cases hvalue
    · cases hheap

/-- `.heap 0` has, in `twoCell`, the layout of the type `W` of the parameter of `unwrap`. -/
theorem twoCell_callLayouts :
    CallLayouts wrapLayouts unwrapTypes unwrapProgram.decls `unwrap [.heap 0] twoCell := by
  intro d hd _ x typeName hmem param value hzip _
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
  have hzip' : (param, value) ∈ [(ownedParam, Value.heap 0)] := hzip
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hzip')
  exact twoCell_layoutAt

/-- The premises of `unwrap_joinCallLayouts` hold at the primitives of the source model: a closed
call of `unwrap` at `.heap 0` from `twoCell` returns an object. -/
example (state' : Runtime.State) (result : Value)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims Value.IsObject)))
      unwrapProgram.decls (moveLogical Model.prims Value.IsObject).call
      Model.enter Model.leave `unwrap [.heap 0] twoCell state' result) :
    result.IsObject :=
  ((unwrap_joinCallLayouts Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    prims_keepsLayouts Value.IsObject (fun _ h => h) `unwrap [.heap 0] (fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      refine ⟨rfl, fun param value hmem => ?_⟩
      have hmem' : (param, value) ∈ [(ownedParam, Value.heap 0)] := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem')
      exact ⟨trivial, fun _ h => nomatch h⟩)).2 twoCell state' result
    ⟨twoCell_fieldsObjects, twoCell_callLayouts⟩ h (some false) (by decide)).1

/-- The cell without fields at address 1 of `twoCell` is outside `CallLayouts` at `unwrap`. -/
theorem twoCell_cell_not_callLayouts :
    ¬ CallLayouts wrapLayouts unwrapTypes unwrapProgram.decls `unwrap [.heap 1] twoCell :=
  fun h => twoCell_cell_not_layoutAt (h unwrapDecl (List.mem_singleton_self _) rfl
    ownedParam.fvarId `W (List.mem_singleton_self _) ownedParam (.heap 1)
    (List.mem_singleton_self _) rfl)

/-- The entry premise `hentry` of `OwningCall.closedJoinLayouts` at `inv := FieldsObjects` fails
at `unwrapProgram`: binding `p` to `.heap 2`, an object past the cells of `twoCell`, from
`twoCell` (a state of `FieldsObjects`) does not give `p` the layout of `W`. So that theorem does
not apply here, and `unwrap_joinCallLayouts` does. -/
theorem unwrap_entry_fails (primitives : Primitives) :
    ¬ ∀ d ∈ unwrapProgram.decls, ∀ values, ArgsTyped d.params.toList values → ∀ state bound,
      FieldsObjects state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Model.enter state) = some bound → LayoutsHold wrapLayouts unwrapTypes bound := by
  intro h
  have hheld := h unwrapDecl (List.mem_singleton_self _) [.heap 2]
    ⟨rfl, fun param value hmem => by
      have hmem' : (param, value) ∈ [(ownedParam, Value.heap 2)] := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem')
      exact ⟨trivial, fun _ h => nomatch h⟩⟩ twoCell _ twoCell_fieldsObjects rfl
  exact Nat.lt_irrefl 2
    ((hheld ownedParam.fvarId `W (.heap 2) (List.mem_singleton_self _) rfl).1 2 rfl)

/-- `let y := unwrap p; return y` with `y = _uniq.3`. -/
def unwrapCall : Code .impure :=
  let value : LetValue .impure := .fap `unwrap #[.fvar ownedParam.fvarId]
  .let { fvarId := uniqFVarId 3, binderName := `y, type := .const `tobj [], value }
    (.return (uniqFVarId 3))

/-- The declaration `caller p := unwrapCall` with the one owned parameter `ownedParam`. -/
def callerDecl : Decl .impure where
  toSignature :=
    { name := `caller, levelParams := [], type := .const `tobj [], params := #[ownedParam] }
  value := .code unwrapCall
  recursive := false
  inlineAttr? := none

/-- The program of `unwrapDecl` and `callerDecl`: `caller` calls `unwrap` at its parameter. -/
def callerProgram : Source.Program := { decls := [unwrapDecl, callerDecl], prims := [] }

/-- The checker accepts `callerProgram` with the witness without join point entries. -/
theorem caller_check : Ownership.check callerProgram u8Witness = true := by decide

/-- `layoutChecked` accepts `unwrapCall` with `p` typed `W`. -/
theorem unwrapCall_checked : layoutChecked wrapLayouts unwrapTypes unwrapCall = true := by
  decide

/-- The call of `unwrap` in `unwrapCall` passes `argsLayoutTyped`: `p` is typed `W` in the
caller as in `unwrap`. -/
theorem unwrapCall_callsTyped :
    LetsHold (CallsLayoutTyped unwrapTypes callerProgram.decls) unwrapCall := by
  refine (⟨fun f args hval decl hdecl hname => ?_, trivial⟩ : _ ∧ True)
  obtain ⟨rfl, rfl⟩ : f = `unwrap ∧ args = #[.fvar ownedParam.fvarId] := by
    simpa [unwrapCall] using hval.symm
  simp only [callerProgram, List.mem_cons, List.not_mem_nil, or_false] at hdecl
  rcases hdecl with rfl | rfl
  · decide
  · exact absurd hname (by decide)

/-- The checker's signatures at `callerProgram`: `unwrap` and `caller` have one owned parameter
each, and no other function is signed. -/
theorem caller_flags (function : Name) (flags : List Bool) (hsign : signature
    { program := callerProgram, witness := u8Witness, entries := [] } function = some flags) :
    flags = [false] := by
  cases h : unwrapDecl.name == function <;> cases h' : callerDecl.name == function <;>
    simp only [signature, callerProgram, List.find?, h, h'] at hsign
  · simp [u8Witness] at hsign
  all_goals exact (Option.some.inj hsign).symm

/-- `OwningCall.closedJoinCallLayouts` at `callerProgram`, over the calls of `moveLogical` that
return objects, with `p` typed `W` at `wrapLayouts` in both declarations: the call of `unwrap` in
`caller` passes the layout of `p` on (`unwrapCall_callsTyped`), so every closed call of `caller`
or `unwrap` from a caller state of `FieldsObjects` at an argument with the layout of `W` meets
`OwningCall` and returns an object. -/
theorem caller_joinCallLayouts (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    (hlayouts : primitives.KeepsLayouts) (ok : Value → Prop)
    (hok : ∀ value, ok value → value.IsObject) (function : Name)
    (values : List Value) (htyped : ArgsFit callerProgram.decls function values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => (FieldsObjects state ∧
          CallLayouts wrapLayouts unwrapTypes callerProgram.decls function values state) ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) callerProgram.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted callerProgram.decls (moveCounted primitives)) function values
      (values.take 1) [] ∧
    ∀ state state' result, FieldsObjects state ∧
      CallLayouts wrapLayouts unwrapTypes callerProgram.decls function values state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok))) callerProgram.decls
        (moveLogical primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults { program := callerProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true) function values state state' result := by
  have hbody : ∀ d ∈ callerProgram.decls, ∀ body, d.value = .code body →
      (d = unwrapDecl ∧ body = wrapCases) ∨ (d = callerDecl ∧ body = unwrapCall) := by
    intro d hd body hval
    simp only [callerProgram, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · injection hval with h
      exact .inl ⟨rfl, h.symm⟩
    · injection hval with h
      exact .inr ⟨rfl, h.symm⟩
  refine OwningCall.closedJoinCallLayouts (P := callerProgram) (W := u8Witness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => false) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (objects := fun _ _ => []) (pending := fun _ => [])
    (joinParams := programJoinParams
      (callKinds { program := callerProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true)) callerProgram.decls)
    (joinVars := programJoinVars
      (callKinds { program := callerProgram, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true)) callerProgram.decls)
    (layouts := wrapLayouts) (types := unwrapTypes)
    (pre := ArgsFit callerProgram.decls) caller_check
    (by decide) (by simp [callerProgram, unwrapDecl, callerDecl])
    (names := fun _ => [ownedParam.fvarId.name]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_
    (fun _ _ _ _ _ _ _ _ hx => nomatch hx)
    ⟨hlayouts.literal, hlayouts.partialApply, hlayouts.applyClosure, hlayouts.reset,
      hlayouts.reuse, hlayouts.box, hlayouts.unbox⟩
    (fun _ _ _ _ _ h => by obtain ⟨rfl, -⟩ := h; exact LayoutsKept.refl _) ?_ ?_
    function values htyped htyped
  · intro d hd param hparam
    simp only [callerProgram, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
    · obtain rfl : param = ownedParam := by simpa [unwrapDecl, callerDecl] using hparam
      exact List.mem_singleton_self _
  · intro d hd body hval
    rcases hbody d hd body hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function _ _ _ result _ hcall kind hkind
    unfold callKinds at hkind
    split at hkind
    · simp at hkind
      subst hkind
      exact ⟨hok _ hcall.2.2, fun _ _ => rfl⟩
    · cases hkind
  · intro function flags hsign _ values
    obtain rfl := caller_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := caller_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ hcall _
    obtain ⟨rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold callKinds at hkind
    split at hkind
    · simp at hkind
      subst hkind
      exact ⟨hok _ hresult, fun _ _ => rfl⟩
    · cases hkind
  · intro d hd body hval
    rcases hbody d hd body hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro d hd body hval
    rcases hbody d hd body hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact wrapCases_checked
    · exact unwrapCall_checked
  · intro d hd body hval
    rcases hbody d hd body hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact LetsHold.ofCases fun alt halt => by
        obtain rfl : alt = .ctorAlt wrapInfo (.return ownedParam.fvarId) :=
          List.mem_singleton.mp halt
        trivial
    · exact unwrapCall_callsTyped

/-- `.heap 0` has, in `twoCell`, the layout of the type `W` of the parameter of `caller`. -/
theorem twoCell_callerCallLayouts :
    CallLayouts wrapLayouts unwrapTypes callerProgram.decls `caller [.heap 0] twoCell := by
  intro d hd hname x typeName hmem param value hzip _
  simp only [callerProgram, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact absurd hname (by decide)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
    have hzip' : (param, value) ∈ [(ownedParam, Value.heap 0)] := hzip
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hzip')
    exact twoCell_layoutAt

/-- The premises of `caller_joinCallLayouts` hold at the primitives of the source model: a closed
call of `caller` at `.heap 0` from `twoCell` returns an object. -/
example (state' : Runtime.State) (result : Value)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims Value.IsObject)))
      callerProgram.decls (moveLogical Model.prims Value.IsObject).call
      Model.enter Model.leave `caller [.heap 0] twoCell state' result) :
    result.IsObject :=
  ((caller_joinCallLayouts Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    prims_keepsLayouts Value.IsObject (fun _ h => h) `caller [.heap 0] (fun d hd hname => by
      simp only [callerProgram, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact absurd hname (by decide)
      refine ⟨rfl, fun param value hmem => ?_⟩
      have hmem' : (param, value) ∈ [(ownedParam, Value.heap 0)] := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem')
      exact ⟨trivial, fun _ h => nomatch h⟩)).2 twoCell state' result
    ⟨twoCell_fieldsObjects, twoCell_callerCallLayouts⟩ h (some false) (by decide)).1

/-- `OwningCall.closedFieldsLayouts` at `u8Program` with no constructor assumed: the `cases` on
the scalar parameter fits by the layouts of `boolLayouts`, with no premise on the `cases`. -/
theorem u8_fieldsLayouts (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields)
    (hlayouts : primitives.KeepsLayouts) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∀ address, value ≠ .heap address) (function : Name)
    (values : List Value) (htyped : ArgsFit u8Program.decls function values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧
          CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state) ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted u8Program.decls (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok))) u8Program.decls
        (moveLogical primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result := by
  refine OwningCall.closedFieldsLayouts (P := u8Program) (W := u8Witness)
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
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_
    ⟨hlayouts.literal, hlayouts.partialApply, hlayouts.applyClosure, hlayouts.reset,
      hlayouts.reuse, hlayouts.box, hlayouts.unbox⟩
    (fun _ _ _ _ _ h => by obtain ⟨rfl, -⟩ := h; exact LayoutsKept.refl _) ?_ ?_
    function values htyped htyped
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
        (fun _ => none) (fun _ => true) (fun _ => true)) u8Program.decls, by decide⟩
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact u8Cases_checked
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact u8Cases_callsTyped

/-- At the primitives of the source model: a closed call of `pick` at a scalar `u8` from a state
of `FieldsObjects` returns no heap reference. -/
example (n : UInt8) (state state' : Runtime.State) (result : Value)
    (hstate : FieldsObjects state)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims
        fun value => ∀ address, value ≠ .heap address)))
      u8Program.decls (moveLogical Model.prims fun value => ∀ address, value ≠ .heap address).call
      Model.enter Model.leave `pick [.scalar (.uint8 n)] state state' result) :
    ∀ address, result ≠ .heap address :=
  (u8_fieldsLayouts Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields
    prims_keepsLayouts (fun value => ∀ address, value ≠ .heap address) (fun _ h => h)
    `pick [.scalar (.uint8 n)] (fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      refine ⟨rfl, fun param value hmem => ?_⟩
      obtain ⟨rfl, rfl⟩ : param = u8Param ∧ value = .scalar (.uint8 n) := by
        simpa [u8Decl] using hmem
      exact fun _ h => nomatch h)).2 state state' result
    ⟨hstate, ctorsAt_nil _ _, fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      exact ArgsLayouts.ofScalar (fun _ _ _ _ => ⟨_, rfl, rfl⟩)
        (fun _ _ _ param hparam _ => by
          obtain rfl : param = u8Param := by simpa [u8Decl] using hparam
          rfl)
        ⟨rfl, fun param value hmem => by
          obtain ⟨rfl, rfl⟩ : param = u8Param ∧ value = .scalar (.uint8 n) := by
            simpa [u8Decl] using hmem
          exact fun _ h => nomatch h⟩⟩ h none (by decide)

/-- The per-program checks of the typed contract at `u8Program`, as one `Bool`, with no
constructor assumed, every variable scalar and tagged, and no class. -/
theorem u8_typedModelCheck : typedModelCheck u8Program u8Witness [] (fun _ => true)
    (fun _ => true) (fun _ => false) (fun _ => none) (fun _ => []) = true := by
  decide +kernel

/-- The body of `u8Program` passes `layoutChecked` at `boolLayouts` with `b` typed `Bool`. -/
theorem u8_layoutsCheck :
    bodiesAll (layoutChecked boolLayouts [(⟨`b⟩, ``Bool)]) u8Program.decls = true := by
  decide +kernel

/-- `OwningCall.closedFieldsLayoutsModelChecked` at `u8Program`, under the source model itself
(`Model.prims` on both sides), with no constructor assumed: the per-program premises from
`u8_typedModelCheck` and `u8_layoutsCheck`; the `cases` on the scalar parameter fits by the layouts
of `boolLayouts`, with no premise on the `cases` and none on the primitives. The annotation of
`u8Program` with `resultCtors` is `u8Program`. -/
theorem u8_fieldsLayoutsModel (function : Name) (hfunction : function ∈ u8Program.names)
    (values : List Value)
    (htyped : ∀ d ∈ u8Program.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Model.prims with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧
          CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state) ∧
          closedCall (rt := ghostRC (model Model.prims)) u8Program.decls Model.prims.call
            Model.enter Model.leave function values state state' result }
      (closedCounted u8Program.decls Model.prims) function values (values.take 1) [] ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state →
      closedCall (rt := ghostRC (model Model.prims)) u8Program.decls Model.prims.call
        Model.enter Model.leave function values state state' result →
      KindResults { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result := by
  refine OwningCall.closedFieldsLayoutsModelChecked (P := u8Program) (W := u8Witness)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (lets := fun _ => false) (pending := fun _ => []) (ctors := []) rfl u8_typedModelCheck
    u8_layoutsCheck ?_ (fun _ h => absurd h Bool.false_ne_true) (fun _ _ h => nomatch h) ?_ ?_
    function hfunction values htyped
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = u8Cases := by
      injection hval with h
      exact h.symm
    exact u8Cases_callsTyped
  all_goals
    intro d hd values
    obtain rfl := List.mem_singleton.mp hd
    cases values <;> rfl

/-- At the source model itself: a closed call of `pick` at a scalar `u8` from a state of
`FieldsObjects` returns no heap reference. -/
example (n : UInt8) (state state' : Runtime.State) (result : Value)
    (hstate : FieldsObjects state)
    (h : closedCall (rt := ghostRC (model Model.prims)) u8Program.decls Model.prims.call
      Model.enter Model.leave `pick [.scalar (.uint8 n)] state state' result) :
    ∀ address, result ≠ .heap address :=
  (u8_fieldsLayoutsModel `pick (by simp [Program.names, u8Program, u8Decl]) [.scalar (.uint8 n)]
    (fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      refine ⟨rfl, fun param value hmem => ?_⟩
      obtain ⟨rfl, rfl⟩ : param = u8Param ∧ value = .scalar (.uint8 n) := by
        simpa [u8Decl] using hmem
      exact fun _ h => nomatch h)).2 state state' result
    ⟨hstate, ctorsAt_nil _ _, fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      exact ArgsLayouts.ofScalar (fun _ _ _ _ => ⟨_, rfl, rfl⟩)
        (fun _ _ _ param hparam _ => by
          obtain rfl : param = u8Param := by simpa [u8Decl] using hparam
          rfl)
        ⟨rfl, fun param value hmem => by
          obtain ⟨rfl, rfl⟩ : param = u8Param ∧ value = .scalar (.uint8 n) := by
            simpa [u8Decl] using hmem
          exact fun _ h => nomatch h⟩⟩ h none (by decide)

/-- The verdict of the typed contract at `u8Program` with the layouts of `boolLayouts`, `b` typed
`Bool`, no constructor assumed, every variable scalar and tagged, and no class. -/
theorem u8_layoutsModelVerdict : layoutsModelVerdict u8Program u8Witness [] (fun _ => true)
    (fun _ => true) (fun _ => false) (fun _ => none) (fun _ => []) boolLayouts
    [(⟨`b⟩, ``Bool)] = true := by
  decide +kernel

/-- `OwningCall.closedFieldsLayoutsVerdict` at `u8Program` from `u8_layoutsModelVerdict`: the
typed contract under the source model with the owned and the borrowed arguments of the parameter
of `pick`, from the one `Bool` and no other premise on the program. -/
theorem u8_fieldsLayoutsVerdict (function : Name) (hfunction : function ∈ u8Program.names)
    (values : List Value)
    (htyped : ∀ d ∈ u8Program.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Model.prims with
        call := fun function values state state' result => (FieldsObjects state ∧
          CtorsAt [] state values ∧
          CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state) ∧
          closedCall (rt := ghostRC (model Model.prims)) u8Program.decls Model.prims.call
            Model.enter Model.leave function values state state' result }
      (closedCounted u8Program.decls Model.prims) function values
        (paramValues (fun entry => if entry.1 then none else some entry.2) u8Program.decls
          function values)
        (paramValues (fun entry => if entry.1 then some entry.2 else none) u8Program.decls
          function values) ∧
    ∀ state state' result, FieldsObjects state ∧ CtorsAt [] state values ∧
      CallLayouts boolLayouts [(⟨`b⟩, ``Bool)] u8Program.decls function values state →
      closedCall (rt := ghostRC (model Model.prims)) u8Program.decls Model.prims.call
        Model.enter Model.leave function values state state' result →
      KindResults { program := u8Program, witness := u8Witness, entries := [] }
        (fun _ => none) (fun _ => true) (fun _ => true) function values state state' result :=
  OwningCall.closedFieldsLayoutsVerdict (P := u8Program) (ctors := []) rfl
    u8_layoutsModelVerdict (fun _ h => absurd h Bool.false_ne_true) (fun _ _ h => nomatch h)
    function hfunction values htyped

end CertiLeanTest.Ownership.CasesFitLayout
