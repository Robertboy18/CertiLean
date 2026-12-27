/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.HeapBelow
public import CertiLean.Simulation.Contract.Increment
public import CertiLean.Source.Ownership.Typed

import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Compiler.LCNF.Basic

/-!
# Source runs that allocate no scalar area

The scalar heap relation `ScalarHeapReady` relates the `size_t` and scalar areas of every source
constructor object to its block, so it holds after a call only when the objects that the call
allocated have no such area (`ScalarHeapSince.ready`, Body/ScalarHeapPost.lean). This module
derives that fact from the source run alone, for every program, state and run (not one example):

* `ScalarFree object`: a constructor object has no `size_t` and no scalar area;
  `FreshScalarFree base heap`: every object of `heap` at an address outside `base` is
  `ScalarFree`; `ScalarFreeKept state later`: the step from `state` to `later` keeps
  `FreshScalarFree base` of the heap at every `base` (`ScalarFreeKept.refl`,
  `ScalarFreeKept.trans`).
* The steps that keep it: a step that keeps every payload (`ScalarFreeKept.of_payloads`: a
  release, an increment), the replacement of an object by one that is `ScalarFree` when the old
  one is (`ScalarFreeKept.replaceObject`: the object, `size_t`, scalar and tag writes, which keep
  the areas of a constructor or need a nonempty one), an erasure (`ScalarFreeKept.eraseObject`),
  the allocation of a `ScalarFree` object (`ScalarFreeKept.allocate`: a constructor without
  `size_t` and scalar fields, a big number, a string), every reference decrement and every
  deletion.
* `letsAll p`: the Boolean form of `LetsHold` (`letsAll_sound`).
* `Exec.invariant_of_letsHold`: a state predicate that every write, store, count step, deletion
  and evaluation of a `let` that passes `P` keeps holds after every terminating run of code whose
  `let`s pass `P` (`LetsHold P`), under join points whose bodies' `let`s do (`JoinsLetsHold P`).
* `scalarFreeValue`: a `let` value that is neither a constructor with a `size_t` or scalar field
  nor a box that allocates (`immediateBox`: a box of `UInt8`, `UInt16` or `UInt32` is a tagged
  immediate; one of a `UInt64`, `USize` or floating-point scalar allocates a constructor object
  with a `size_t` or scalar area, `HeapObject.initialBoxedScalar`). `Primitives.KeepsScalarFree`: the primitive
  steps keep `ScalarFreeKept`. `Exec.scalarFreeKept`: every terminating run of the runtime model
  over such primitives, of code whose `let` values pass `scalarFreeValue`, keeps it, so the objects
  it allocates have no scalar area.
* `Source.Model.prims_keepsScalarFree`: the primitives of the source model keep it at every call
  relation whose calls keep it. `Runtime.LiteralEvaluation.scalarFreeKept`: every literal keeps it.
  `Source.Model.Prim.scalarFreeKept`: every modeled extern keeps it, so the source model keeps it
  (`Source.Model.keepsScalarFree`).
* `Source.closedCall_scalarFreeKept`: every closed call of a module whose bodies' `let` values pass
  `scalarFreeValue` keeps it, over primitives that keep it (`Source.closedCall_induction`);
  `Runtime.Primitives.KeepsScalarFree.closed`: so do the primitives with a call relation contained
  in those closed calls. `scalarFreeModule P`: the Boolean check of that premise on the bodies
  (`scalarFreeModule_sound`).
-/

@[expose] public section

namespace CertiLean

open Lean Lean.Compiler.LCNF
open CertiLean.Source.Ownership.Invariant
  (LetsHold FunLetsHold AltsLetsHold AltListLetsHold AltLetsHold)

/-- `JoinsLetsHold P joins`: every `let` of the body of every join point of `joins` passes `P`. -/
def JoinsLetsHold (P : LetDecl .impure → Prop) (joins : JoinEnv) : Prop :=
  ∀ ⦃fvarId : FVarId⦄ ⦃decl : FunDecl .impure⦄, joins fvarId = some decl → LetsHold P decl.value

/-- The empty join environment has no join point. -/
theorem JoinsLetsHold.empty (P : LetDecl .impure → Prop) : JoinsLetsHold P .empty :=
  fun _ _ found => nomatch found

/-- A join point whose body's `let`s pass `P` keeps `JoinsLetsHold P`. -/
theorem JoinsLetsHold.insert {P : LetDecl .impure → Prop} {joins : JoinEnv}
    (held : JoinsLetsHold P joins) {decl : FunDecl .impure} (body : FunLetsHold P decl) :
    JoinsLetsHold P (joins.insert decl) := by
  intro fvarId found lookup
  simp only [JoinEnv.insert] at lookup
  split at lookup
  · cases lookup
    cases decl
    exact body
  · exact held lookup

mutual
/-- `letsAll p code`: `p` holds for every `let` of `code`, through join point bodies and the
alternatives of `cases`; a local function declaration `fun` is not entered. The Boolean form of
`LetsHold` (`letsAll_sound`). -/
def letsAll (p : LetDecl .impure → Bool) : Code .impure → Bool
  | .let d k => p d && letsAll p k
  | .fun _ _ _ => true
  | .jp d k => letsAllFunDecl p d && letsAll p k
  | .jmp _ _ => true
  | .cases cs => letsAllCases p cs
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ k _ => letsAll p k
  | .uset _ _ _ k _ => letsAll p k
  | .sset _ _ _ _ _ k _ => letsAll p k
  | .setTag _ _ k _ => letsAll p k
  | .inc _ _ _ _ k _ => letsAll p k
  | .dec _ _ _ _ _ k _ => letsAll p k
  | .del _ k _ => letsAll p k
  termination_by structural c => c
/-- `letsAll p` of the body of a join point. -/
def letsAllFunDecl (p : LetDecl .impure → Bool) : FunDecl .impure → Bool
  | .mk _ _ _ _ b => letsAll p b
  termination_by structural d => d
/-- `letsAll p` of every alternative of a `cases`. -/
def letsAllCases (p : LetDecl .impure → Bool) : Cases .impure → Bool
  | .mk _ _ _ alts => letsAllAlts p alts
  termination_by structural cs => cs
/-- `letsAll p` of every alternative in an array. -/
def letsAllAlts (p : LetDecl .impure → Bool) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => letsAllAltList p alts
  termination_by structural alts => alts
/-- `letsAll p` of every alternative in a list. -/
def letsAllAltList (p : LetDecl .impure → Bool) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => letsAllAlt p a && letsAllAltList p alts
  termination_by structural alts => alts
/-- `letsAll p` of the code of an alternative. -/
def letsAllAlt (p : LetDecl .impure → Bool) : Alt .impure → Bool
  | .alt _ _ k _ => letsAll p k
  | .ctorAlt _ k _ => letsAll p k
  | .default k => letsAll p k
  termination_by structural a => a
end

mutual
/-- **The Boolean check of the `let`s is sound**: code that `letsAll p` accepts has `LetsHold`
of `p`, for every predicate `p` and code. -/
theorem letsAll_sound
    {p : LetDecl .impure → Bool} :
    ∀ code : Code .impure, letsAll p code = true → LetsHold (fun decl => p decl = true) code
  | .let _ k, checked => by
      simp only [letsAll, Bool.and_eq_true] at checked
      exact And.intro checked.1 (letsAll_sound k checked.2)
  | .fun .., _ => trivial
  | .jp (.mk _ _ _ _ b) k, checked => by
      simp only [letsAll, letsAllFunDecl, Bool.and_eq_true] at checked
      exact And.intro (letsAll_sound b checked.1) (letsAll_sound k checked.2)
  | .jmp .., _ => trivial
  | .cases ⟨_, _, _, alts⟩, checked => letsAllAlts_sound alts checked
  | .return _, _ => trivial
  | .unreach _, _ => trivial
  | .oset _ _ _ k _, checked => letsAll_sound k checked
  | .uset _ _ _ k _, checked => letsAll_sound k checked
  | .sset _ _ _ _ _ k _, checked => letsAll_sound k checked
  | .setTag _ _ k _, checked => letsAll_sound k checked
  | .inc _ _ _ _ k _, checked => letsAll_sound k checked
  | .dec _ _ _ _ _ k _, checked => letsAll_sound k checked
  | .del _ k _, checked => letsAll_sound k checked
  termination_by structural code _ => code
/-- `letsAll_sound` for the alternatives of an array. -/
theorem letsAllAlts_sound
    {p : LetDecl .impure → Bool} :
    ∀ alts : Array (Alt .impure), letsAllAlts p alts = true →
      AltsLetsHold (fun decl => p decl = true) alts
  | ⟨alts⟩, checked => letsAllAltList_sound alts checked
  termination_by structural alts _ => alts
/-- `letsAll_sound` for the alternatives of a list. -/
theorem letsAllAltList_sound
    {p : LetDecl .impure → Bool} :
    ∀ alts : List (Alt .impure), letsAllAltList p alts = true →
      AltListLetsHold (fun decl => p decl = true) alts
  | [], _ => trivial
  | a :: alts, checked => by
      simp only [letsAllAltList, Bool.and_eq_true] at checked
      exact And.intro (letsAllAlt_sound a checked.1)
        (letsAllAltList_sound alts checked.2)
  termination_by structural alts _ => alts
/-- `letsAll_sound` for an alternative. -/
theorem letsAllAlt_sound
    {p : LetDecl .impure → Bool} :
    ∀ alt : Alt .impure, letsAllAlt p alt = true → AltLetsHold (fun decl => p decl = true) alt
  | .alt _ _ k _, checked => letsAll_sound k checked
  | .ctorAlt _ k _, checked => letsAll_sound k checked
  | .default k, checked => letsAll_sound k checked
  termination_by structural alt _ => alt
end

/-- **A state predicate that the steps of the `let`s of a code keep holds after its runs.** For a
predicate `P` of `let` declarations and a state predicate `Q` that every write, evaluation of a
`let` that passes `P`, store, count step and deletion of the runtime model keeps, every terminating
run of code whose `let`s pass `P` (`LetsHold P`), under join points whose bodies' `let`s pass `P`,
from a state where `Q` holds ends in a state where `Q` holds. Join points enter their bodies after
the binding of their parameters (`bindParams_invariant`), and case splits enter the selected
alternative (`LetsHold.cases`). It holds for every runtime model, code and run. -/
theorem Exec.invariant_of_letsHold {rt : RuntimeModel} (P : LetDecl .impure → Prop)
    (Q : rt.State → Prop)
    (write : ∀ state fvarId value, Q state → Q (rt.write state fvarId value))
    (evalLet : ∀ {decl : LetDecl .impure} {state state' result}, P decl →
      EvalLet rt state decl.type decl.value state' result → Q state → Q state')
    (objectSet : ∀ {object index value state state'},
      rt.objectSet object index value state state' → Q state → Q state')
    (usizeSet : ∀ {object index value state state'},
      rt.usizeSet object index value state state' → Q state → Q state')
    (scalarSet : ∀ {object index offset value type state state'},
      rt.scalarSet object index offset value type state state' → Q state → Q state')
    (setTag : ∀ {object tag state state'}, rt.setTag object tag state state' → Q state → Q state')
    (increment : ∀ {value count check persistent state state'},
      rt.increment value count check persistent state state' → Q state → Q state')
    (decrement : ∀ {value count check persistent objects state state'},
      rt.decrement value count check persistent objects state state' → Q state → Q state')
    (delete : ∀ {value state state'}, rt.delete value state state' → Q state → Q state')
    {joins : JoinEnv} {state finalState : rt.State} {code : Code .impure} {result : rt.Value}
    (execution : Exec rt joins state code (.returned result finalState))
    (checked : LetsHold P code) (joinsChecked : JoinsLetsHold P joins) (holds : Q state) :
    Q finalState := by
  suffices ∀ {joins state code outcome}, Exec rt joins state code outcome → LetsHold P code →
      JoinsLetsHold P joins → Q state → outcome = .returned result finalState → Q finalState from
    this execution checked joinsChecked holds rfl
  intro _ _ _ _ execution
  induction execution with
  | letStep evaluation _ induction =>
    intro checked joinsChecked holds
    simp only [LetsHold] at checked
    exact induction checked.2 joinsChecked (write _ _ _ (evalLet checked.1 evaluation holds))
  | joinPoint _ induction =>
    intro checked joinsChecked
    simp only [LetsHold] at checked
    exact induction checked.2 (joinsChecked.insert checked.1)
  | jump found _ bound _ induction =>
    exact fun _ joinsChecked holds =>
      induction (joinsChecked found) joinsChecked (bindParams_invariant Q write bound holds)
  | cases _ _ selected _ induction =>
    intro checked
    obtain ⟨alt, member, rfl⟩ := selectAlt?_mem selected
    exact induction (LetsHold.cases checked alt (Array.mem_toList_iff.mp member))
  | «return» => intro _ _ holds outcome_eq; cases outcome_eq; exact holds
  | unreachable => intro _ _ _ outcome_eq; cases outcome_eq
  | objectSet _ _ step _ induction =>
    exact fun checked joinsChecked holds =>
      induction (by simpa only [LetsHold] using checked) joinsChecked (objectSet step holds)
  | usizeSet _ _ step _ induction =>
    exact fun checked joinsChecked holds =>
      induction (by simpa only [LetsHold] using checked) joinsChecked (usizeSet step holds)
  | scalarSet _ _ step _ induction =>
    exact fun checked joinsChecked holds =>
      induction (by simpa only [LetsHold] using checked) joinsChecked (scalarSet step holds)
  | setTag _ step _ induction =>
    exact fun checked joinsChecked holds =>
      induction (by simpa only [LetsHold] using checked) joinsChecked (setTag step holds)
  | increment _ step _ induction =>
    exact fun checked joinsChecked holds =>
      induction (by simpa only [LetsHold] using checked) joinsChecked (increment step holds)
  | decrement _ step _ induction =>
    exact fun checked joinsChecked holds =>
      induction (by simpa only [LetsHold] using checked) joinsChecked (decrement step holds)
  | delete _ step _ induction =>
    exact fun checked joinsChecked holds =>
      induction (by simpa only [LetsHold] using checked) joinsChecked (delete step holds)

end CertiLean

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.Source.Ownership.Invariant (LetsHold)

/-- `ScalarFree object`: a constructor object `object` has no `size_t` and no scalar area. -/
def ScalarFree (object : CertiLean.Runtime.HeapObject) : Prop :=
  ∀ objectFields usizeFields scalarBytes,
    object.payload = .constructor objectFields usizeFields scalarBytes →
      usizeFields = [] ∧ scalarBytes = []

/-- `FreshScalarFree base heap`: every object of `heap` at an address outside `base` is
`ScalarFree`. -/
def FreshScalarFree (base heap : CertiLean.Runtime.Heap) : Prop :=
  ∀ address object, heap address = some object → base address = none → ScalarFree object

/-- A heap has no fresh object over itself. -/
theorem FreshScalarFree.refl (heap : CertiLean.Runtime.Heap) : FreshScalarFree heap heap :=
  fun _ _ found missing => by simp [found] at missing

/-- `ScalarFreeKept state later`: the source step from `state` to `later` keeps every object
outside a heap `base` `ScalarFree`: `FreshScalarFree base` of the heap of `state` gives it of the
heap of `later`, at every `base`. -/
def ScalarFreeKept (state later : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃base : CertiLean.Runtime.Heap⦄, FreshScalarFree base state.heap →
    FreshScalarFree base later.heap

/-- Every state is `ScalarFreeKept` over itself. -/
theorem ScalarFreeKept.refl (state : CertiLean.Runtime.State) : ScalarFreeKept state state :=
  fun _ fresh => fresh

/-- Two steps that keep `ScalarFreeKept`, one after the other, keep it. -/
theorem ScalarFreeKept.trans {state middle later : CertiLean.Runtime.State}
    (first : ScalarFreeKept state middle) (second : ScalarFreeKept middle later) :
    ScalarFreeKept state later :=
  fun _ fresh => second (first fresh)

/-- A step after which each heap object has the payload of the object at its address before keeps
`ScalarFreeKept`. -/
theorem ScalarFreeKept.of_payloads {state later : CertiLean.Runtime.State}
    (payloads :
      ∀ ⦃candidate : CertiLean.Runtime.Address⦄ ⦃found : CertiLean.Runtime.HeapObject⦄,
        later.heap candidate = some found →
          ∃ before, state.heap candidate = some before ∧ before.payload = found.payload) :
    ScalarFreeKept state later :=
  fun _ fresh candidate _ lookup missing objectFields usizeFields scalarBytes payload =>
    let ⟨before, beforeLookup, samePayload⟩ := payloads lookup
    fresh candidate before beforeLookup missing objectFields usizeFields scalarBytes
      (samePayload.trans payload)

/-- The replacement of the object at `address` by an object that is `ScalarFree` when the old
one is keeps `ScalarFreeKept`. -/
theorem ScalarFreeKept.replaceObject {state : CertiLean.Runtime.State}
    {address : CertiLean.Runtime.Address} {object replacement : CertiLean.Runtime.HeapObject}
    (lookup : state.heap address = some object)
    (keeps : ScalarFree object → ScalarFree replacement) :
    ScalarFreeKept state (state.replaceObject address replacement) := by
  intro _ fresh candidate found later missing
  by_cases same : candidate = address
  · subst same
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
      ↓reduceIte, Option.some.injEq] at later
    subst later
    exact keeps (fresh candidate object lookup missing)
  · exact fresh candidate found (by
      simpa only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
        ↓reduceIte] using later) missing

/-- The erasure of an object keeps `ScalarFreeKept`. -/
theorem ScalarFreeKept.eraseObject (state : CertiLean.Runtime.State)
    (address : CertiLean.Runtime.Address) : ScalarFreeKept state (state.eraseObject address) := by
  intro _ fresh candidate found lookup missing
  by_cases same : candidate = address
  · subst same
    simp [CertiLean.Runtime.State.eraseObject] at lookup
  · exact fresh candidate found (by
      simpa only [CertiLean.Runtime.State.eraseObject,
        CertiLean.Runtime.Heap.erase_other _ _ _ same] using lookup) missing

/-- The allocation of a `ScalarFree` object keeps `ScalarFreeKept`. -/
theorem ScalarFreeKept.allocate (state : CertiLean.Runtime.State)
    {object : CertiLean.Runtime.HeapObject} (free : ScalarFree object) :
    ScalarFreeKept state (state.allocate object).1 := by
  intro _ fresh candidate found lookup missing
  by_cases same : candidate = state.next
  · subst same
    simp only [CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert, ↓reduceIte,
      Option.some.injEq] at lookup
    exact lookup ▸ free
  · exact fresh candidate found
      ((state.allocate_preserves_lookup object candidate same).symm.trans lookup) missing

/-- An object field write (`oset`) keeps `ScalarFreeKept`: it keeps the areas of a constructor. -/
theorem _root_.CertiLean.Runtime.ObjectSet.scalarFreeKept {target value : CertiLean.Runtime.Value}
    {index : Nat} {state later : CertiLean.Runtime.State}
    (set : CertiLean.Runtime.ObjectSet target index value state later) :
    ScalarFreeKept state later := by
  cases set with
  | constructor lookup payload =>
      refine ScalarFreeKept.replaceObject lookup fun free _ _ _ found => ?_
      simp only [CertiLean.Runtime.HeapObject.withObjectField, payload,
        CertiLean.Runtime.Payload.constructor.injEq] at found
      obtain ⟨-, rfl, rfl⟩ := found
      exact free _ _ _ payload

/-- A tag write (`setTag`) keeps `ScalarFreeKept`: it keeps the payload. -/
theorem _root_.CertiLean.Runtime.SetTag.scalarFreeKept {target : CertiLean.Runtime.Value}
    {tag : Nat} {state later : CertiLean.Runtime.State}
    (set : CertiLean.Runtime.SetTag target tag state later) : ScalarFreeKept state later := by
  cases set with
  | constructor lookup => exact ScalarFreeKept.replaceObject lookup id

/-- A `size_t` field write (`uset`) keeps `ScalarFreeKept`: it needs a `size_t` area. -/
theorem _root_.CertiLean.Runtime.USizeSet.scalarFreeKept {target value : CertiLean.Runtime.Value}
    {index : Nat} {state later : CertiLean.Runtime.State}
    (set : CertiLean.Runtime.USizeSet target index value state later) :
    ScalarFreeKept state later := by
  cases set with
  | constructor lookup payload _ inRange =>
      refine ScalarFreeKept.replaceObject lookup fun free => ?_
      simp [(free _ _ _ payload).1] at inRange

/-- A scalar field write (`sset`) keeps `ScalarFreeKept`: on an object without a scalar area it
writes no byte. -/
theorem _root_.CertiLean.Runtime.ScalarSet.scalarFreeKept
    {byteOrder : CertiLean.Runtime.ByteOrder} {target value : CertiLean.Runtime.Value}
    {wordIndex offset : Nat} {type : Expr} {state later : CertiLean.Runtime.State}
    (set : CertiLean.Runtime.ScalarSet byteOrder target wordIndex offset value type state later) :
    ScalarFreeKept state later := by
  cases set with
  | constructor lookup payload _ _ _ bound =>
      refine ScalarFreeKept.replaceObject lookup fun free _ _ _ found => ?_
      obtain ⟨usizeEmpty, bytesEmpty⟩ := free _ _ _ payload
      simp only [CertiLean.Runtime.HeapObject.withScalarBytes, payload,
        CertiLean.Runtime.Payload.constructor.injEq] at found
      obtain ⟨-, rfl, rfl⟩ := found
      subst usizeEmpty bytesEmpty
      simp only [List.length_nil, Nat.le_zero, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at bound
      simp [CertiLean.Runtime.replaceRange, bound.2]

/-- The release of one constructor field keeps `ScalarFreeKept`: the release of the child keeps
every payload, and the field write keeps the areas. -/
theorem _root_.CertiLean.Runtime.ConstructorReleaseField.scalarFreeKept
    {address : CertiLean.Runtime.Address} {index : Nat} {state later : CertiLean.Runtime.State}
    (field : CertiLean.Runtime.ConstructorReleaseField address index state later) :
    ScalarFreeKept state later := by
  cases field with
  | intro _ _ _ release releasedLookup releasedPayload _ =>
      refine (ScalarFreeKept.of_payloads release.payloads).trans
        (ScalarFreeKept.replaceObject releasedLookup fun free _ _ _ found => ?_)
      simp only [CertiLean.Runtime.HeapObject.withObjectField, releasedPayload,
        CertiLean.Runtime.Payload.constructor.injEq] at found
      obtain ⟨-, rfl, rfl⟩ := found
      exact free _ _ _ releasedPayload

/-- **Every reference decrement keeps `ScalarFreeKept`**, persistent or not and of every known
layout: a persistent or tagged decrement keeps the state, a release keeps every payload, and the
decrement of an exclusive constructor releases its fields and erases it. -/
theorem _root_.CertiLean.Runtime.ReferenceDecrement.scalarFreeKept
    {value : CertiLean.Runtime.Value} {count : Nat} {check persistent : Bool}
    {objects : Option Nat} {state later : CertiLean.Runtime.State}
    (decrement :
      CertiLean.Runtime.ReferenceDecrement value count check persistent objects state later) :
    ScalarFreeKept state later := by
  cases decrement with
  | persistent | taggedChecked => exact ScalarFreeKept.refl _
  | genericHeap _ release | knownShared _ _ _ release =>
      exact ScalarFreeKept.of_payloads release.payloads
  | knownExclusive _ _ _ _ _ fields =>
      have released : ∀ {address start count} {state later : CertiLean.Runtime.State},
          CertiLean.Runtime.ConstructorReleaseFields address start count state later →
            ScalarFreeKept state later := by
        intro _ _ _ _ _ fields
        induction fields with
        | zero => exact ScalarFreeKept.refl _
        | succ field _ next => exact field.scalarFreeKept.trans next
      exact (released fields).trans (ScalarFreeKept.eraseObject _ _)

/-- Every deletion (`del`) keeps `ScalarFreeKept`: it erases one object or keeps the state. -/
theorem _root_.CertiLean.Runtime.DeleteObject.scalarFreeKept {value : CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State}
    (delete : CertiLean.Runtime.DeleteObject value state later) : ScalarFreeKept state later := by
  cases delete with
  | tagged | scalar => exact ScalarFreeKept.refl _
  | heap => exact ScalarFreeKept.eraseObject _ _

/-- A literal evaluation allocates a big number, a string or nothing, so it keeps
`ScalarFreeKept`. -/
theorem _root_.CertiLean.Runtime.LiteralEvaluation.scalarFreeKept {limits literal}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (step : CertiLean.Runtime.LiteralEvaluation limits literal state later value) :
    ScalarFreeKept state later := by
  cases step with
  | natMPZ | string => exact ScalarFreeKept.allocate _ fun _ _ _ payload => nomatch payload
  | _ => exact ScalarFreeKept.refl _

/-- `immediateBox type`: a box of a scalar of type `type` is a tagged immediate and allocates
nothing (`UInt8`, `UInt16` and `UInt32`, `Runtime.BoxEvaluation`). -/
def immediateBox : Expr → Bool
  | .const name [] => name == ``UInt8 || name == ``UInt16 || name == ``UInt32
  | _ => false

/-- `scalarFreeValue value`: the `let` value `value` is neither a constructor with a `size_t` or
scalar field nor a box that allocates (`immediateBox`). -/
def scalarFreeValue : LetValue .impure → Bool
  | .ctor info _ _ => info.usize == 0 && info.ssize == 0
  | .box type _ _ => immediateBox type
  | _ => true

/-- `primitives.KeepsScalarFree`: every step of the primitives `primitives` keeps
`ScalarFreeKept`, a box at the types of tagged immediates (`immediateBox`). -/
structure _root_.CertiLean.Runtime.Primitives.KeepsScalarFree
    (primitives : CertiLean.Runtime.Primitives) : Prop where
  /-- Literals keep it. -/
  literal : ∀ {literal state state' value}, primitives.literal literal state state' value →
    ScalarFreeKept state state'
  /-- Calls keep it. -/
  call : ∀ {name arguments state state' result},
    primitives.call name arguments state state' result → ScalarFreeKept state state'
  /-- Partial applications keep it. -/
  partialApply : ∀ {name arguments state state' result},
    primitives.partialApply name arguments state state' result → ScalarFreeKept state state'
  /-- Closure applications keep it. -/
  applyClosure : ∀ {closure arguments state state' result},
    primitives.applyClosure closure arguments state state' result → ScalarFreeKept state state'
  /-- Resets keep it. -/
  reset : ∀ {fields object state state' result},
    primitives.reset fields object state state' result → ScalarFreeKept state state'
  /-- Reuses keep it. -/
  reuse : ∀ {object info updateHeader arguments state state' result},
    primitives.reuse object info updateHeader arguments state state' result →
      ScalarFreeKept state state'
  /-- Unboxing keeps it. -/
  unbox : ∀ {type value state state' result}, primitives.unbox type value state state' result →
    ScalarFreeKept state state'
  /-- Decrements keep it. -/
  decrement : ∀ {value count check persistent objects state state'},
    primitives.decrement value count check persistent objects state state' →
      ScalarFreeKept state state'
  /-- Deletions keep it. -/
  delete : ∀ {value state state'}, primitives.delete value state state' →
    ScalarFreeKept state state'
  /-- Boxes of tagged immediates keep it. -/
  box : ∀ {type value state state' result}, primitives.box type value state state' result →
    immediateBox type = true → ScalarFreeKept state state'

/-- **A run whose `let` values allocate no scalar area keeps `ScalarFreeKept`.** Every
terminating run of the runtime model over primitives that keep it (`Primitives.KeepsScalarFree`),
of code whose `let` values pass `scalarFreeValue`, under join points whose bodies' `let` values
do, keeps it from its first state to its last: writes and projections keep the heap, a constructor
without `size_t` and scalar fields allocates a `ScalarFree` object or none, field and tag writes
keep the areas, an increment keeps every payload (`Exec.invariant_of_letsHold`). So every object
at an address that is free in the first heap is `ScalarFree` in the last one. It holds for every
program and run. -/
theorem _root_.CertiLean.Exec.scalarFreeKept {primitives : CertiLean.Runtime.Primitives}
    (primitivesKeep : primitives.KeepsScalarFree) {joins : JoinEnv}
    {state finalState : CertiLean.Runtime.State} {code : Code .impure}
    {result : CertiLean.Runtime.Value}
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state code (.returned result finalState))
    (checked : LetsHold (fun decl => scalarFreeValue decl.value = true) code)
    (joinsChecked : JoinsLetsHold (fun decl => scalarFreeValue decl.value = true) joins) :
    ScalarFreeKept state finalState := by
  refine Exec.invariant_of_letsHold (rt := CertiLean.Runtime.model primitives) _
    (fun later => ScalarFreeKept state later)
    (fun (later : CertiLean.Runtime.State) fvarId (value : CertiLean.Runtime.Value) kept _
        fresh => by
      show FreshScalarFree _ (later.write fvarId value).heap
      rw [CertiLean.Runtime.State.write_heap]
      exact kept fresh)
    ?_ (fun set kept => kept.trans set.scalarFreeKept) (fun set kept => kept.trans set.scalarFreeKept)
    (fun set kept => kept.trans set.scalarFreeKept) (fun set kept => kept.trans set.scalarFreeKept)
    (fun step kept => kept.trans (ScalarFreeKept.of_payloads step.payloads))
    (fun step kept => kept.trans (primitivesKeep.decrement step))
    (fun step kept => kept.trans (primitivesKeep.delete step))
    execution checked joinsChecked (ScalarFreeKept.refl state)
  intro decl before after _ free evaluated kept
  refine kept.trans ?_
  rcases decl with ⟨_, _, _, value⟩
  cases evaluated with
  | literal step => exact primitivesKeep.literal step
  | erased => exact ScalarFreeKept.refl _
  | closureApply _ _ step => exact primitivesKeep.applyClosure step
  | constructor _ allocation =>
      simp only [scalarFreeValue, Bool.and_eq_true, beq_iff_eq] at free
      change CertiLean.Runtime.ConstructorAllocation _ _ _ _ _ at allocation
      unfold CertiLean.Runtime.ConstructorAllocation at allocation
      split at allocation
      · rw [allocation.1]
        exact ScalarFreeKept.refl _
      · have equal : (CertiLean.Runtime.State.allocateConstructor before _ _).1 = after :=
          congrArg Prod.fst allocation
        subst equal
        exact ScalarFreeKept.allocate _ fun _ _ _ payload => by
          simp only [CertiLean.Runtime.HeapObject.initialConstructor, free.1, free.2,
            List.replicate_zero] at payload
          cases payload
          exact ⟨rfl, rfl⟩
  | objectProjection _ projection =>
      rw [CertiLean.Runtime.ObjectProjection.preservesState projection]
      exact ScalarFreeKept.refl _
  | usizeProjection _ projection =>
      rw [CertiLean.Runtime.USizeProjection.preservesState projection]
      exact ScalarFreeKept.refl _
  | scalarProjection _ projection =>
      rw [CertiLean.Runtime.ScalarProjection.preservesState projection]
      exact ScalarFreeKept.refl _
  | fullApply _ step => exact primitivesKeep.call step
  | partialApply _ step => exact primitivesKeep.partialApply step
  | reset _ step => exact primitivesKeep.reset step
  | reuse _ _ step => exact primitivesKeep.reuse step
  | box _ step => exact primitivesKeep.box step free
  | unbox _ step => exact primitivesKeep.unbox step
  | isShared _ step =>
      rw [CertiLean.Runtime.IsShared.preservesState step]
      exact ScalarFreeKept.refl _

/-- **The primitives of the source model keep `ScalarFreeKept`** at every call relation `calls`
whose calls keep it: a literal allocates a big number or a string or keeps the state, an unbox
and a box of a tagged immediate keep the state, a decrement is a `ReferenceDecrement` and a deletion a `DeleteObject`; the partial
applications, closure applications, resets and reuses are empty. At the empty call relation it is
a concrete instance. -/
theorem _root_.CertiLean.Source.Model.prims_keepsScalarFree
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (called : ∀ {name arguments state state' result}, calls name arguments state state' result →
      ScalarFreeKept state state') :
    ({ Source.Model.prims with call := calls } : CertiLean.Runtime.Primitives).KeepsScalarFree where
  literal step := CertiLean.Runtime.LiteralEvaluation.scalarFreeKept step
  call step := called step
  partialApply step := False.elim step
  applyClosure step := False.elim step
  reset step := False.elim step
  reuse step := False.elim step
  unbox step := by
    rw [CertiLean.Runtime.UnboxEvaluation.preservesState step]
    exact ScalarFreeKept.refl _
  decrement step := CertiLean.Runtime.ReferenceDecrement.scalarFreeKept step
  delete step := CertiLean.Runtime.DeleteObject.scalarFreeKept step
  box step immediate := by
    change CertiLean.Runtime.BoxEvaluation .little _ _ _ _ _ at step
    cases step with
    | uint8 | uint16 | uint32 => exact ScalarFreeKept.refl _
    | _ => exact absurd immediate (by decide)

/-- **Every modeled extern keeps `ScalarFreeKept`**: a `Nat` or `Int` step allocates a big number
or nothing, or increments its retained argument, and every other extern keeps the state. -/
theorem _root_.CertiLean.Source.Model.Prim.scalarFreeKept {name : Name}
    {arguments : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (step : Source.Model.Prim name arguments state later value) : ScalarFreeKept state later := by
  induction step with
  | natAdd _ _ built | natSub _ _ built | natMul _ _ built | natDiv _ _ built
    | natLand _ _ built | natLor _ _ built | natXor _ _ built | natShiftRight _ _ _ built =>
      exact built.scalarFreeKept
  | intNatAbs _ kept built =>
      refine ScalarFreeKept.trans ?_ built.scalarFreeKept
      unfold Source.Model.NatAbsKept at kept
      split at kept
      · split at kept
        · obtain ⟨_, increment, drop⟩ := kept
          refine (ScalarFreeKept.of_payloads increment.payloads).trans (ScalarFreeKept.of_payloads ?_)
          cases drop with
          | heap lookup _ => exact CertiLean.Runtime.State.payloads_replaceObject lookup _
        · subst kept
          exact ScalarFreeKept.refl _
      · subst kept
        exact ScalarFreeKept.refl _
  | intOfNat _ built =>
      rcases built with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
      · exact ScalarFreeKept.refl _
      · exact ScalarFreeKept.allocate _ fun _ _ _ payload => nomatch payload
  | intArith _ _ built =>
      unfold Source.Model.IntOp.Result at built
      split at built
      · exact ScalarFreeKept.of_payloads built.2.payloads
      · rcases built with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact ScalarFreeKept.refl _
        · exact ScalarFreeKept.allocate _ fun _ _ _ payload => nomatch payload
  | natMod _ _ built =>
      unfold Source.Model.NatModResult at built
      split at built
      · exact ScalarFreeKept.of_payloads built.2.payloads
      · exact built.scalarFreeKept
  | cAlias _ _ _ kept => exact kept
  | _ => exact ScalarFreeKept.refl _

/-- The primitives of the source model, whose calls are the modeled externs, keep
`ScalarFreeKept` (`Source.Model.prims_keepsScalarFree` at `Source.Model.Prim.scalarFreeKept`). -/
theorem _root_.CertiLean.Source.Model.keepsScalarFree :
    Source.Model.prims.KeepsScalarFree :=
  Source.Model.prims_keepsScalarFree fun step => Source.Model.Prim.scalarFreeKept step

/-- **Every closed call of a module keeps `ScalarFreeKept`** when the primitives keep it and the
`let` values of every body of the module `P` pass `scalarFreeValue` (`bodies`): a primitive call
by `primitivesKeep`, the run of a body by `Exec.scalarFreeKept` under calls that keep it
(`Source.closedCall_induction`), as binding the parameters and leaving the frame keep the heap. It
holds for every module and call. -/
theorem _root_.CertiLean.Source.closedCall_scalarFreeKept
    {primitives : CertiLean.Runtime.Primitives} (primitivesKeep : primitives.KeepsScalarFree)
    {P : List (Decl .impure)}
    (bodies :
      ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
        LetsHold (fun decl => scalarFreeValue decl.value = true) body)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (called :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state later value) :
    ScalarFreeKept state later := by
  refine Source.closedCall_induction (rt := CertiLean.Runtime.model primitives) (P := P)
    (prim := primitives.call) (enter := Source.Model.enter) (leave := Source.Model.leave)
    (T := fun _ _ state later _ => ScalarFreeKept state later)
    (fun _ _ _ _ _ step => primitivesKeep.call step) ?_ called
  intro calls _ keeps declaration member body code _ caller entryState _ bodyState bound execution
  have run : ScalarFreeKept entryState bodyState :=
    Exec.scalarFreeKept (primitives := { primitives with call := calls })
      { primitivesKeep with call := fun step => keeps _ _ _ _ _ step } execution
      (bodies declaration member body code) (JoinsLetsHold.empty _)
  have entered : ScalarFreeKept caller entryState := fun base fresh =>
    bindParams_invariant (rt := CertiLean.Runtime.model primitives)
      (fun current : CertiLean.Runtime.State => FreshScalarFree base current.heap)
      (fun (current : CertiLean.Runtime.State) fvarId (value : CertiLean.Runtime.Value) kept => by
        show FreshScalarFree base (current.write fvarId value).heap
        rw [CertiLean.Runtime.State.write_heap]
        exact kept)
      bound fresh
  exact entered.trans run

/-- The primitives with a call relation `R` contained in the closed calls of a module `P` keep
`ScalarFreeKept` when the primitives keep it and the `let` values of every body of `P` pass
`scalarFreeValue` (`Source.closedCall_scalarFreeKept`). At the source model the premise
`primitivesKeep` is `Source.Model.keepsScalarFree`. -/
theorem _root_.CertiLean.Runtime.Primitives.KeepsScalarFree.closed
    {primitives : CertiLean.Runtime.Primitives} (primitivesKeep : primitives.KeepsScalarFree)
    {P : List (Decl .impure)}
    (bodies :
      ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
        LetsHold (fun decl => scalarFreeValue decl.value = true) body)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result) :
    ({ primitives with call := R } : CertiLean.Runtime.Primitives).KeepsScalarFree :=
  { primitivesKeep with
    call := fun step =>
      Source.closedCall_scalarFreeKept primitivesKeep bodies (closed _ _ _ _ _ step) }

/-- `scalarFreeModule P`: the `let` values of every body of the module `P` pass `scalarFreeValue`
(`letsAll`): the Boolean form of the premise `bodies` of `Source.closedCall_scalarFreeKept`. -/
def scalarFreeModule (P : List (Decl .impure)) : Bool :=
  P.all fun declaration =>
    match declaration.value with
    | .code body => letsAll (fun decl => scalarFreeValue decl.value) body
    | .extern _ => true

/-- **The Boolean check of a module is sound**: the `let` values of every body of a module that
`scalarFreeModule` accepts pass `scalarFreeValue`, for every module. -/
theorem scalarFreeModule_sound {P : List (Decl .impure)} (checked : scalarFreeModule P = true) :
    ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      LetsHold (fun decl => scalarFreeValue decl.value = true) body := by
  intro declaration member body code
  have accepted := List.all_eq_true.1 checked declaration member
  simp only [code] at accepted
  exact letsAll_sound body accepted

end CertiLean.CompCert.V318.Concrete.Runtime
