/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.ArrayHeader.Projections
import CertiLeanTest.Certify.WrapperTyped
import CertiLeanTest.Header.ObjectRepresented

/-!
# Tests for the array claims under the assumption on the arguments

Certify states each claim of the array route whose only premises are the ties and the counts of
the caller's heap also under the assumption `EndToEnd.ArgumentObjectsRepresented`, that every
object that the arguments reach is the C object of `lean.h` of the source object, as
`f.certified.refines_assumed` (`EndToEnd.ArgumentsArrayRuns`), beside the claim under the ties.

* `countStrings_runs` instantiates one such claim end to end: the generated function of
  `countStrings`, the size of an array of strings, on the array `#["Lean"]` of
  `ObjectRepresented.arrayOfString_represented`, returns the C word of 1. No premise is left.
* What the report reads of `ArrayHeader.Cursor.curr` (a projected string), `ArrayHeader.Table.width`
  (a projected array) and `countStrings`, and which functions take strings, arrays or thunks.
-/

namespace CertiLeanTest.Certify.ArgumentsArray

open Lean Lean.Compiler.LCNF CertiLeanCertify
open CertiLean CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EndToEnd CertiLean.Simulation.Concrete.Heap
open CertiLean.Tactic.WrapperTypedTests (assumedText)
open CertiLeanTest.Header.ObjectRepresented

/-- The number of strings of an array. -/
def countStrings (xs : Array String) : Nat := xs.size

certilean countStrings

/-- The two-call certificate covers every caller of the original claim,
including arrays in read-only storage. -/
example : type_of% @countStrings.certified.refines_assumed :=
  ArraySteps.original countStrings.certified.refines_array_steps

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms countStrings.certified.refines_array_steps

/-- The string and its enclosing array are placed from their source data. -/
theorem pairGraph (text : String) (fit : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size)
    (pointers : Name → Value) : ArgumentGraph pointers (pairState text) := by
  refine .array (.string .empty text fit) (by unfold Source.Model.CapacityFits; decide)
    (by decide) ?_
  intro v mem
  obtain rfl := List.mem_singleton.mp mem
  exact Nat.zero_lt_one

/-- **A caller's heap can hold a big number at every table of digits**: beside every memory there is a held heap
of the array `[2 ^ 64]`, in a world with the given table. So the condition of a held heap on its big numbers
(`ObjectHeld`) and the one of the tie of the caller (`MpzTied`) can be met, whatever the table of the runtime is. -/
theorem numberPlaced (digits : DigitTable) (pointers : Name → Value) (initial : Memory.State) :
    ∃ world memory, world.digits = digits ∧ initial.PreservesExistingBlocks memory ∧
      HeapHeld .all pointers True initial.validBlock world
        ((CertiLean.Runtime.State.empty.allocate (Source.Model.intObject (2 ^ 64))).1.allocate
          (Source.Model.arrayObject 1 [.heap 0])).1 memory :=
  ArgumentGraph.place (.array (.big .empty _) (by unfold Source.Model.CapacityFits; decide) (Nat.le_refl _)
    (List.forall_mem_singleton.mpr Nat.zero_lt_one)) digits initial

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pairGraph numberPlaced countStrings.certified.refines_array_image

/-- **The claim of `countStrings` under the assumption.** Certify states it although
`countStrings.certified.refines_reached` exists, since the memories of that claim hold no array and
`countStrings` takes one (`Tactic.Certify.Assumed.source`). -/
theorem countStrings_assumed :
    ArgumentsArrayRuns
      (@CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie .constant
        (CertiLean.Tactic.Certify.ArrayCall.StringsDefined countStrings.certified.program)
        (CertiLean.Tactic.Certify.ArrayCall.ThunksDefined countStrings.certified.program))
      countStrings.certified.program (arrayRuntime countStrings.certified.program) dispatcherIds
      (Source.Model.prims.withArrayCalls.closeCalls [countStrings.certified.declaration])
      countStrings.certified.function countStrings.certified.declaration
      countStrings.certified.code :=
  countStrings.certified.refines_assumed

/-- The body of `countStrings` is one call of `Array.size` on its parameter. -/
theorem countStrings_body : ∃ (parameter : Param .impure) (size : LetDecl .impure),
    countStrings.certified.declaration.params.toList = [parameter] ∧
      countStrings.certified.code = .let size (.return size.fvarId) ∧
      size.value = .fap ``Array.size #[.erased, .fvar parameter.fvarId] :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- `countStrings` runs in the source model on the array of `pairState "Lean"`, and returns 1. -/
theorem countStrings_exec (P : List (Decl .impure)) (state : CertiLean.Runtime.State)
    (heap : state.heap 1 = some (Source.Model.arrayObject 1 [.heap 0])) :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          countStrings.certified.declaration.params.toList [.heap 1]
          (Source.Model.enter state) = some entryState ∧
        Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P)) .empty
          entryState countStrings.certified.code (.returned (.tagged 1) bodyState) := by
  obtain ⟨parameter, size, params, body, call⟩ := countStrings_body
  rw [params, body]
  refine ⟨(Source.Model.enter state).write parameter.fvarId (.heap 1), _, rfl,
    .letStep (state' := (Source.Model.enter state).write parameter.fvarId (.heap 1))
      (value := CertiLean.Runtime.Value.tagged 1) ?_
      (.return (by simp [CertiLean.Runtime.model, CertiLean.Runtime.State.read_write]))⟩
  rw [call]
  refine .fullApply (values := [CertiLean.Runtime.Value.tagged 0, CertiLean.Runtime.Value.heap 1])
    (.cons .erased (.cons (.fvar (by
      simp [CertiLean.Runtime.model, CertiLean.Runtime.State.read_write])) .nil))
    (Source.closedCall_prim
      ((Source.Model.call_withArrayCalls_prims .size).mpr ?_))
  exact ⟨.tagged 0, 1, _, 1, 1, [.heap 0], rfl, heap, rfl, by decide, rfl, rfl⟩

/-- **A claim of the array route under the assumption, end to end.** For every ghost there are a
memory and a world in which the state `pairState "Lean"` is represented: the array `#["Lean"]` and
its string, each with the count 1. The call of the generated function of `countStrings` with the
pointer to that array runs, from every caller, to the C word `lean_box(1)`. -/
theorem countStrings_runs (ghost : MpzGhost) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      AllocationStateRelation dispatcherIds (fun _ => False) allocation (pairState "Lean")
          memory ∧
        ∀ (caller : Clight.Function)
          (locals : ClightSemantics.LocalEnvironment (clightModel countStrings.certified.program
            (arrayRuntime countStrings.certified.program ghost)))
          (temps : ClightSemantics.TempEnvironment (clightModel countStrings.certified.program
            (arrayRuntime countStrings.certified.program ghost)))
          (continuation : ClightSemantics.Continuation (clightModel countStrings.certified.program
            (arrayRuntime countStrings.certified.program ghost)))
          (temporary : Clight.Ident),
          ∃ finalMemory traces,
            ClightSemantics.Steps (clightModel countStrings.certified.program
                (arrayRuntime countStrings.certified.program ghost))
              (Clight1FunctionEntry countStrings.certified.program
                (arrayRuntime countStrings.certified.program ghost))
              (.calling (.internal countStrings.certified.function)
                [.pointer (allocation.embedding 1) Offset.zero]
                (.call (some temporary) caller locals temps continuation) memory)
              traces
              (.executing caller .skip continuation locals
                (temps.set temporary (.long (taggedWord 1))) finalMemory) := by
  obtain ⟨allocation, memory, relation, represents, arguments⟩ :=
    arrayOfString_represented dispatcherIds "Lean" (by decide)
  refine ⟨allocation, memory, relation, fun caller locals temps continuation temporary => ?_⟩
  have reached : (pairState "Lean").reachedBy [.heap 1] = pairState "Lean" :=
    CertiLean.Runtime.State.reachedBy_eq fun address object found => by
      rcases pairState_heap found with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .child (.root (List.mem_singleton_self _)) (object :=
          Source.Model.arrayObject 1 [.heap 0]) rfl rfl (List.mem_singleton_self _)
      · exact .root (List.mem_singleton_self _)
  obtain ⟨entryState, bodyState, bound, execution⟩ :=
    countStrings_exec [countStrings.certified.declaration]
      ((pairState "Lean").reachedBy [.heap 1]) (by rw [reached]; rfl)
  obtain ⟨value, finalMemory, finalAllocation, traces, steps, -, -, -, -, related, -⟩ :=
    countStrings_assumed ghost [.heap 1] (pairState "Lean") entryState
      (.tagged 1) bodyState (.cons (.heap _ _ rfl) .nil) bound execution (fun _ => False)
      allocation memory [.pointer (allocation.embedding 1) Offset.zero] caller locals temps
      continuation temporary relation represents (fun _ reserved => reserved.elim) arguments
      (.cons rfl .nil)
  obtain ⟨related, -⟩ := related
  cases related
  exact ⟨finalMemory, traces, steps⟩

/-! What the report reads: the claim, its premises, the assumptions of the strict claim alone, and
those of the strict claim with the claim that the report reads. -/

/--
info: "CertiLeanTest.Certify.ArrayHeader.Cursor.curr.certified.refines_assumed | (some #[]) | #[] | #[CertiLean.EndToEnd.ArgumentObjectsRepresented]"
-/
#guard_msgs in
#eval assumedText ``ArrayHeader.Cursor.curr.certified.refines

/--
info: "CertiLeanTest.Certify.ArrayHeader.Table.width.certified.refines_assumed | (some #[]) | #[] | #[CertiLean.EndToEnd.ArgumentObjectsRepresented]"
-/
#guard_msgs in
#eval assumedText ``ArrayHeader.Table.width.certified.refines

/--
info: "CertiLeanTest.Certify.ArgumentsArray.countStrings.certified.refines_assumed | (some #[]) | #[] | #[CertiLean.EndToEnd.ArgumentObjectsRepresented]"
-/
#guard_msgs in
#eval assumedText ``countStrings.certified.refines

-- The scope says which objects the claim speaks of.
/--
info: "generated-main data runtime with the assumed Array, String and Thunk contracts, from the objects that the arguments reach, at in-place pushes only"
-/
#guard_msgs in
#eval show CoreM String from do
  let env ← getEnv
  return s!"{claimScope env (claimTheorem env ``ArrayHeader.Cursor.curr.certified.refines)}"

-- The docstring of a generated claim names its assumption and its reading, of a claim of the array
-- route the assumption on objects, not the one on the types of the arguments.
/-- info: [true, true, true, false] -/
#guard_msgs in
#eval show CoreM (List Bool) from do
  let some text ← findDocString? (← getEnv) ``countStrings.certified.refines_assumed
    | throwError "no docstring"
  return ["`EndToEnd.ArgumentObjectsRepresented`", "`ObjectReading.constant`",
    "a string may have any `m_cs_sz`", "ArgumentsRepresent`"].map fun part =>
      (text.splitOn part).length > 1

/-- A string two options down: `Option` occurs in itself, at another argument. -/
def nestedLength (x : Option (Option String)) : Nat := ((x.getD none).getD "").length

-- `takesArrays`: an array of strings, a string in a field, a thunk, a string two options down, a task
-- and a mutable reference; not a number or a list.
/-- info: [true, true, true, true, true, true, false, false] -/
#guard_msgs in
#eval show MetaM (List Bool) from
  [``countStrings, ``ArrayHeader.Cursor.curr, ``Thunk.get, ``nestedLength, ``Task.get, ``ST.Ref.get,
    ``Nat.add, ``List.isEmpty].mapM
    CertiLean.Tactic.Certify.Assumed.takesArrays

/-- A type and a value of it. -/
structure Packed where
  /-- The type. -/
  Carrier : Type
  /-- The value. -/
  value : Carrier

/-- A family over types: the type of a field is an index. -/
inductive Perfect : Type → Type 1 where
  /-- One value. -/
  | leaf {α : Type} (value : α) : Perfect α
  /-- A tree of pairs. -/
  | node {α : Type} (pairs : Perfect (α × α)) : Perfect α

/-- As many different types as the number says. -/
def Wide : Nat → Type
  | 0 => Nat
  | n + 1 => Fin n × Wide n

/-- A type that depends on a value. -/
def Cell : Bool → Type
  | true => Nat
  | false => Array Nat

/-- An opaque type. -/
opaque Handle : Type

/-- Its C type is a pointer to an object, which its type does not show. -/
def takesPacked (_ : Packed) : Nat := 0

/-- The type of the second argument is a field of the first one, so it can be any type, as a type variable. -/
def takesCarrier (packed : Packed) (_ : packed.Carrier) : Nat := 0

/-- The type of the second argument does not reduce. -/
def takesCell (flag : Bool) (_ : Cell flag) : Bool := flag

/-- A value of an opaque type. -/
def takesHandle (_ : Handle) : Nat := 0

/-- An array in an index. -/
def takesPerfect (_ : Perfect (Array Nat)) : Nat := 0

/-- More types than the search visits. -/
def takesWide (_ : Wide 300) : Nat := 0

/-- An array eight types down. -/
def takesDeep (_ : Option (Option (Option (Option (Option (Option (Option (Array Nat)))))))) : Nat := 0

/-- An array in a quotient. -/
def takesQuotient (_ : Quot fun (_ _ : Array Nat) => True) : Nat := 0

/-- A value of a type variable. -/
def takesVariable {α : Type} (_ : List α) : Nat := 0

/-- A function value and a number. -/
def takesFunction (_ : Nat → Nat) (n : Nat) : Nat := n

/-- Scalars of C and the token of the state. -/
def takesScalars (_ : UInt64) (_ : Float) (_ : Char) (_ : Bool) : BaseIO Bool := pure true

/-- A borrowed number. -/
def takesBorrowed (_ : @& Nat) : Nat := 0

-- What `takes` answers at the arrays and at the numbers. A family is one type at all its indices: a
-- `BVExpr` holds others at other widths, and the search visits the type once. A type that depends on
-- a value is searched at every constructor of the value. The answer is `something` for a type that
-- shows an array, at any depth, in a quotient and in an index, and where the search cannot tell: at an
-- opaque type and after too many types. It is `hidden` at a value of a type variable, at a function
-- value and at a value of a type that is a field of another value.
/--
info: ctorIdx: nothing, something
takesDeep: something, something
takesQuotient: something, something
takesPerfect: something, something
takesHandle: something, something
takesCarrier: hidden, hidden
takesCell: something, something
takesWide: something, something
takesPacked: hidden, hidden
takesVariable: hidden, hidden
takesFunction: hidden, something
takesScalars: nothing, nothing
takesBorrowed: nothing, something
-/
#guard_msgs in
#eval show MetaM Unit from open CertiLean.Tactic.Certify.Assumed in do
  let word : Holds → String
    | .nothing => "nothing" | .hidden => "hidden" | .something => "something"
  for function in [``Std.Tactic.BVDecide.BVExpr.ctorIdx, ``takesDeep, ``takesQuotient,
      ``takesPerfect, ``takesHandle, ``takesCarrier, ``takesCell, ``takesWide, ``takesPacked,
      ``takesVariable, ``takesFunction, ``takesScalars, ``takesBorrowed] do
    IO.println s!"{function.componentsRev.head!}: {word (← takes unreachedTypes function)}, \
      {word (← takes numberTypes function)}"

-- What the report says that a function takes (`takenBy`): a borrowed number is no object, and an
-- object says whether a value hides in it what its type does not show.
/-- info: [numbers, numbers, numbers, numbers, objects, objects hidden, objects hidden, arrays] -/
#guard_msgs in
#eval show MetaM Unit from do
  let word : CertiLeanCertify.Takes → String
    | .numbers => "numbers" | .objects false => "objects" | .objects true => "objects hidden"
    | .arrays => "arrays"
  let taken ← [``Nat.add, ``Int.natAbs, ``takesBorrowed, ``takesScalars,
    ``Std.Tactic.BVDecide.BVExpr.ctorIdx, ``takesVariable, ``takesFunction, ``takesCell].mapM
    CertiLeanCertify.takenBy
  IO.println s!"{taken.map word}"

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms countStrings_assumed countStrings_runs

end CertiLeanTest.Certify.ArgumentsArray
