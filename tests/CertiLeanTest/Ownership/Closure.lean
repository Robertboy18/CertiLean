/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.Closure
import CertiLeanTest.Ownership.Check
import CertiLeanTest.Ownership.Invariant

/-!
# The ownership rule of partial applications

* `shiftBy_startsWithPap`, `shiftBy_accepted`, `shiftBy_recording_accepted`: the recorded
  Lean 4.35 body of `shiftBy` starts with a partial application (of its lifted lambda to its
  owned list), and `checkDecl`, with the searched witness, accepts it and every declaration of
  the recording;
* `applyTo_accepted`: `checkDecl`, with the searched witness, accepts `applyTo`, whose body
  applies the closure `f`: a closure application at a reference type consumes the closure and
  every argument;
* `scalarApply_rejected`: a hand-built closure application bound at the scalar type `UInt8` stays
  rejected (`Rule.closureApplication`);
* `scalarPap_rejected`: a hand-built partial application bound at the scalar type `UInt8` is
  rejected (`Rule.partialApplication`);
* `oneCell_tracks_partialApplication`: `Tracks.check_partialApplication` on `oneCell_tracks`
  (`tests/CertiLeanTest/Ownership/Invariant.lean`) for `let z := pap f p; unreachable`: the
  checker accepts the `let`, and `Tracks` holds after both states allocate the closure of `f`
  with the fixed argument `.heap 0`, the value of `p`, at every arity;
* `oneCell_tracks_partialApplication_of_evalLet`: `Tracks.check_partialApplication_of_evalLet`
  on the same `let`, evaluated in the runtime model with the concrete partial application at the
  arity 2 of every function.
-/

namespace CertiLeanTest.Ownership

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant (oneCell ownedP oneCell_tracks oneCell_children
  oneCell_holds)

variable {byteOrder : ByteOrder}

/-- A function from `Nat` to `Nat` in a structure, which keeps the compiler from adding the
function's parameter to the definitions that return one. -/
structure Shift where
  /-- The function. -/
  apply : Nat → Nat

/-- Add the length of `xs`. -/
def shiftBy (xs : List Nat) : Shift := ⟨fun n => xs.length + n⟩

/-- Apply `f` to `x`. -/
def applyTo (f : Nat → Nat) (x : Nat) : Nat := f x

certilean_record shiftBy
certilean_record applyTo

/-- Whether the declaration `name` of a recording has a body that starts with a partial
application. -/
def startsWithPap (r : EndToEnd.Recording) (name : Name) : Bool :=
  match (programOf r).decls.find? (·.name == name) with
  | some decl =>
      match decl.value with
      | .code (.let decl _) => match decl.value with
        | .pap .. => true
        | _ => false
      | _ => false
  | none => false

/-- The recorded body of `shiftBy` starts with a partial application. -/
theorem shiftBy_startsWithPap : startsWithPap shiftBy.certified.record ``shiftBy = true := by
  decide +kernel

/-- `checkDecl` accepts `shiftBy` with the searched witness. -/
theorem shiftBy_accepted :
    ruleOfRecording shiftBy.certified.record ``shiftBy = none := by
  decide +kernel

/-- `checkDecl` accepts every declaration of the recording of `shiftBy`. -/
theorem shiftBy_recording_accepted :
    firstRejectionOf shiftBy.certified.record = none := by
  decide +kernel

/-- `checkDecl` accepts `applyTo`, whose body applies the closure `f`, with the searched
witness. -/
theorem applyTo_accepted :
    ruleOfRecording applyTo.certified.record ``applyTo = none := by
  decide +kernel

/-- `let z := p p` of type `UInt8`, the application of the closure `p` to itself. -/
def scalarApply : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `z, type := .const ``UInt8 [],
    value := .fvar (uniqFVarId 1) #[.fvar (uniqFVarId 1)] }

/-- The checker rejects `let z := p p; unreachable` at the scalar type `UInt8`. -/
theorem scalarApply_rejected (ctx : Ownership.Ctx) :
    Ownership.checkCodeWithFuel 2 ctx ownedP (.let scalarApply (.unreach (.const `obj []))) =
      .error .closureApplication := rfl

/-- `let z := pap f p` of type `UInt8`. -/
def scalarPap : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `z, type := .const ``UInt8 [],
    value := .pap `f #[.fvar (uniqFVarId 1)] }

/-- The checker rejects `let z := pap f p; unreachable` at the scalar type `UInt8`. -/
theorem scalarPap_rejected (ctx : Ownership.Ctx) :
    Ownership.checkCodeWithFuel 2 ctx ownedP (.let scalarPap (.unreach (.const `obj []))) =
      .error .partialApplication := rfl

/-- `let z := pap f p` of type `obj`. -/
def papP : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `z, type := .const `obj [],
    value := .pap `f #[.fvar (uniqFVarId 1)] }

/-- `let z := pap f p; unreachable` from `ownedP` in any context and at every arity:
`Tracks.check_partialApplication` on `oneCell_tracks` gives `Tracks` for the state after the
`let`, with no frame, after both copies of `oneCell` allocate the closure of `f` with the fixed
argument `.heap 0` (the value of `p`) and write it to `z`. -/
theorem oneCell_tracks_partialApplication (primitives : Primitives) (ctx : Ownership.Ctx)
    (arity : Nat) :
    ∃ state', Ownership.checkCodeWithFuel 1 ctx state' (.unreach (.const `obj [])) = .ok {} ∧
      Tracks byteOrder state' [] []
        ((oneCell.allocateClosure `f arity [.heap 0]).1.write (uniqFVarId 2) (.heap oneCell.next))
        ((oneCell.allocateClosure `f arity [.heap 0]).1.write (uniqFVarId 2)
          (.heap oneCell.next)) := by
  have hcheck : Ownership.checkCodeWithFuel 2 ctx ownedP
      (.let papP (.unreach (.const `obj []))) = .ok {} := rfl
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ papP.fvarId.name := by
    simp [ownedP, papP, uniqFVarId]
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hargs : EvalArgs (Runtime.model primitives) oneCell [.fvar (uniqFVarId 1)] [Value.heap 0] :=
    .cons (.fvar hread) .nil
  exact oneCell_tracks.check_partialApplication (decl := papP) rfl hcheck hfresh hargs arity
    List.not_mem_nil
    (ChildrenPresent.heapOwnedCountExcept_next oneCell_children oneCell_holds.below [])

/-- The arity 2 for every function, and no constructor tags. -/
def arityTwo : GlobalInfo where
  functionArity _ := some 2
  constructorTags _ := []

/-- `let z := pap f p; unreachable` from `ownedP` in any context, evaluated in the runtime model
with the concrete partial application at `arityTwo`: the `pap` allocates the closure of `f` at
the arity 2 with the fixed argument `.heap 0`, and `Tracks.check_partialApplication_of_evalLet`
on `oneCell_tracks` gives `Tracks` for the state after the `let`, with no frame. -/
theorem oneCell_tracks_partialApplication_of_evalLet (primitives : Primitives)
    (ctx : Ownership.Ctx) :
    ∃ (state' : Ownership.State) (counted' : Runtime.State),
      Ownership.checkCodeWithFuel 1 ctx state' (.unreach (.const `obj [])) = .ok {} ∧
      Tracks byteOrder state' [] []
        ((oneCell.allocateClosure `f 2 [.heap 0]).1.write (uniqFVarId 2) (.heap oneCell.next))
        (counted'.write (uniqFVarId 2) (.heap oneCell.next)) := by
  have hcheck : Ownership.checkCodeWithFuel 2 ctx ownedP
      (.let papP (.unreach (.const `obj []))) = .ok {} := rfl
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ papP.fvarId.name := by
    simp [ownedP, papP, uniqFVarId]
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hargs : EvalArgs (Runtime.model (primitives.withPartialApply arityTwo)) oneCell
      [.fvar (uniqFVarId 1)] [Value.heap 0] :=
    .cons (.fvar hread) .nil
  have heval : EvalLet (Runtime.model (primitives.withPartialApply arityTwo)) oneCell
      (.const `obj []) (.pap `f #[.fvar (uniqFVarId 1)])
      (oneCell.allocateClosure `f 2 [.heap 0]).1 (.heap oneCell.next) :=
    (EvalLet.partialApply_iff _ _ _ _ _ _ _).mpr ⟨_, hargs, closurePartialApply_iff.mpr
      ⟨2, rfl, Nat.one_lt_two, fun value hvalue => by
        rw [List.mem_singleton.mp hvalue]; trivial, rfl, rfl⟩⟩
  exact oneCell_tracks.check_partialApplication_of_evalLet (decl := papP) rfl hcheck hfresh heval
    List.not_mem_nil
    (ChildrenPresent.heapOwnedCountExcept_next oneCell_children oneCell_holds.below [])

end CertiLeanTest.Ownership
