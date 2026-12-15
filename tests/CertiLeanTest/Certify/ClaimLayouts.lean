/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Heap.CoveredResetScalar
import CertiLeanTest.Heap.OwnedCall.Certify

/-!
# The layouts of the claims of the covered route with reset blocks, as certify reports them

certify reads the layouts of the claimed locals of a claim at `CoveredJoinsEntryRefines` or
`CoveredScalarJoinsEntryRefines` off the term `layoutsOf` of its statement (`CertiLeanCertify.claimLayouts`) and reports them
(`layoutLines`, `layoutFields`). The heap image of the claim places constructor objects with no
`size_t` field and no scalar byte, so at a local whose every layout with a field has a scalar area
it holds no constructor cell that Lean allocates (`noCellLocals`): the claim covers no call on a
constructor object of that type there, and its runtime scope says so (`noCellScope`).
* `markDone` resets a `Reader` (one layout: two object fields and one scalar byte) and `clearSent`
  a `Writer` (one object field and eight scalar bytes): each claim has a local without a cell;
* `setText` reads the scalar field of its `Reader` before the reset block, so its claim is
  `CoveredScalarJoinsEntryRefines`: the same layouts, local without a cell and scope as `markDone`;
* `listTail` reads a `List` (`nil` without fields, `cons` with two object fields): its claim has
  the cell of `cons` and keeps `coveredScope`.
`imageHoldsCell` takes a layout with an object field and no scalar area, not a layout without
fields, which Lean boxes.

certify also reports, for every claim that places its arguments by a heap image (`imageClaim`),
the layouts of the parameters of the function from the compiler's mono phase
(`parameterLayouts`, `parameterLines`, `parameterFields`) and adds the parameters without a cell
to the runtime scope (`parameterScope`): `markDone`'s `Reader` parameter has none (its scope
already names the claimed local), `fieldOfOwned`'s pair (the claim `CoveredEntryRefines`) has one.
A claim whose image places its new objects after the objects of a caller state
(`coveredFromScope`, `fromCallerClaim`) restricts only the new objects: an argument may name an
uncounted caller object with scalar fields (the example at the end), so at such a parameter the
report says that the image places no new cell there (`noNewCellParameters`), not that the claim
covers no constructor object there.
-/

open Lean CertiLeanCertify
open CertiLean.Simulation.Concrete.Heap (ConstructorLayout)

namespace CertiLeanTest.Certify.ClaimLayouts

/-- The plain report lines of the layouts of the claim `refines` (`layoutLines`), its JSON fields
(`layoutFields`) and its runtime scope (`claimScope`). -/
def layoutReport (refines : Name) : CoreM (Array String × String × String) := do
  let env ← getEnv
  let layouts := claimLayouts env refines
  return (layoutLines layouts, (Json.mkObj (layoutFields layouts)).compress,
    claimScope env refines)

/--
info: (#["  layouts: _uniq.1: tag 0 (objects 2, size_t 0, scalar bytes 1)",
    "  no cell: _uniq.1 (the heap image holds no constructor cell that Lean allocates there: no heap-allocated constructor argument; tagged (nullary) arguments may remain)"],
  "{\"layouts\":[\"_uniq.1: tag 0 (objects 2, size_t 0, scalar bytes 1)\"],\"noCellLocals\":[\"_uniq.1\"]}",
  "the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread; at _uniq.1 the heap image holds no constructor cell that Lean allocates (every layout with a field has a scalar area there): the claim covers no call on a constructor object there")
-/
#guard_msgs in
#eval layoutReport ``CertiLeanTest.Heap.CoveredResetScalar.markDone.certified.refines

/--
info: (#["  layouts: _uniq.1: tag 0 (objects 2, size_t 0, scalar bytes 1)",
    "  no cell: _uniq.1 (the heap image holds no constructor cell that Lean allocates there: no heap-allocated constructor argument; tagged (nullary) arguments may remain)"],
  "{\"layouts\":[\"_uniq.1: tag 0 (objects 2, size_t 0, scalar bytes 1)\"],\"noCellLocals\":[\"_uniq.1\"]}",
  "the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread; at _uniq.1 the heap image holds no constructor cell that Lean allocates (every layout with a field has a scalar area there): the claim covers no call on a constructor object there")
-/
#guard_msgs in
#eval layoutReport ``CertiLeanTest.Heap.CoveredResetScalar.setText.certified.refines

/--
info: (#["  layouts: _uniq.1: tag 0 (objects 1, size_t 0, scalar bytes 8)",
    "  no cell: _uniq.1 (the heap image holds no constructor cell that Lean allocates there: no heap-allocated constructor argument; tagged (nullary) arguments may remain)"],
  "{\"layouts\":[\"_uniq.1: tag 0 (objects 1, size_t 0, scalar bytes 8)\"],\"noCellLocals\":[\"_uniq.1\"]}",
  "the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread; at _uniq.1 the heap image holds no constructor cell that Lean allocates (every layout with a field has a scalar area there): the claim covers no call on a constructor object there")
-/
#guard_msgs in
#eval layoutReport ``CertiLeanTest.Heap.CoveredResetScalar.clearSent.certified.refines

/--
info: (#["  layouts: _uniq.1: tag 0 (objects 0, size_t 0, scalar bytes 0), tag 1 (objects 2, size_t 0, scalar bytes 0)"],
  "{\"layouts\":[\"_uniq.1: tag 0 (objects 0, size_t 0, scalar bytes 0), tag 1 (objects 2, size_t 0, scalar bytes 0)\"]}",
  "the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread")
-/
#guard_msgs in
#eval layoutReport ``CertiLeanTest.Heap.CoveredJoinsCheck.listTail.certified.refines

/-- Whether the claim `refines` of `f` places its arguments by a heap image (`imageClaim`), the
plain report lines and the JSON fields of the layouts of the parameters of `f`
(`parameterLayouts`, `parameterLines`, `parameterFields`), and whether its runtime scope is the
same with them (`parameterScope`). -/
def parameterReport (f refines : Name) : CoreM (Bool × Array String × String × Bool) := do
  let env ← getEnv
  let parameters ← parameterLayouts f
  return (imageClaim env refines, parameterLines (fromCallerClaim env refines) parameters,
    (Json.mkObj (parameterFields (fromCallerClaim env refines) parameters)).compress,
    parameterScope (claimScope env refines) parameters == claimScope env refines)

/--
info: (true,
  #["  parameter layouts: r: tag 0 (objects 2, size_t 0, scalar bytes 1)",
    "  no cell at the parameter r (the heap image holds no constructor cell that Lean allocates there: the claim covers no call with a heap-allocated constructor argument there; tagged (nullary) arguments may remain)"],
  "{\"noCellParameters\":[\"r\"],\"parameterLayouts\":[\"r: tag 0 (objects 2, size_t 0, scalar bytes 1)\"]}", true)
-/
#guard_msgs in
#eval parameterReport ``CertiLeanTest.Heap.CoveredResetScalar.markDone
  ``CertiLeanTest.Heap.CoveredResetScalar.markDone.certified.refines

/--
info: (true, #["  parameter layouts: p: tag 0 (objects 2, size_t 0, scalar bytes 0)"],
  "{\"parameterLayouts\":[\"p: tag 0 (objects 2, size_t 0, scalar bytes 0)\"]}", true)
-/
#guard_msgs in
#eval parameterReport ``CertiLeanTest.Heap.OwnedCall.Certify.fieldOfOwned
  ``CertiLeanTest.Heap.OwnedCall.Certify.fieldOfOwned.certified.refines

/-- info: false -/
#guard_msgs in
#eval return imageClaim (← getEnv) ``Nat.add

#guard parameterScope readScope #[(`r, [⟨0, 2, 0, 1⟩])] == readScope

#guard parameterScope coveredScope #[(`r, [⟨0, 2, 0, 0⟩])] == coveredScope

#guard parameterScope coveredFromScope #[(`r, [⟨0, 2, 0, 1⟩])] == coveredFromScope ++
  "; at the parameters r the heap image places no new constructor cell that Lean allocates \
    (every layout with a field has a scalar area there): a heap-allocated constructor argument \
    there is an uncounted object of the caller state"

#guard parameterLines true #[(`r, [⟨0, 2, 0, 1⟩])] ==
  #["  parameter layouts: r: tag 0 (objects 2, size_t 0, scalar bytes 1)",
    "  no new cell at the parameter r (the heap image places no new constructor cell that Lean \
      allocates there: a heap-allocated constructor argument there is an uncounted object of the \
      caller state; tagged (nullary) arguments may remain)"]

#guard (Json.mkObj (parameterFields true #[(`r, [⟨0, 2, 0, 1⟩])])).compress ==
  "{\"noNewCellParameters\":[\"r\"],\"parameterLayouts\":[\"r: tag 0 (objects 2, size_t 0, scalar bytes 1)\"]}"

/-- info: false -/
#guard_msgs in
#eval return fromCallerClaim (← getEnv) <|
  ``CertiLeanTest.Heap.OwnedCall.Certify.fieldOfOwned.certified.refines

#guard noCellLocals #[(`b, [⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩]), (`r, [⟨0, 2, 0, 1⟩])] == #[`r]

#guard imageHoldsCell [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩]

#guard !imageHoldsCell [⟨0, 0, 0, 0⟩, ⟨1, 1, 0, 1⟩]

#guard !imageHoldsCell [⟨0, 2, 1, 0⟩]

#guard !imageHoldsCell ([] : List ConstructorLayout)

/-- A caller state whose one object, at address 0, is an uncounted constructor object with one
object field and one scalar byte (the layout `⟨0, 1, 0, 1⟩`, which has no cell in a heap image). -/
def callerState : CertiLean.Runtime.State where
  locals := fun _ => none
  heap := fun address =>
    if address = 0 then some ⟨⟨.uncounted, 0, 0⟩, .constructor [.tagged 0] [] [1]⟩ else none
  next := 1

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- The premises of `CoveredEntryRefinesWarmFrom` on the objects of the caller state and on the
arguments hold at `callerState` with no new image object and the argument `ImageValue.ref 0`,
which names its scalar-field object. -/
example :
    (∀ address, address < callerState.next → (callerState.heap address).isSome) ∧
      (∀ address object, callerState.heap address = some object →
        object.header.references = .uncounted ∧
          ∃ fields : List ImageValue,
            object.payload.synchronousChildren? = some (fields.map ImageValue.source) ∧
              ∀ value ∈ fields, value.WellFormed callerState.next) ∧
      (∀ target, callerState.next ≤ target → callerState.heapOwnedCount target = 0) ∧
      HeapImage.WellFormedFrom 1 [] ∧
      ∀ value ∈ [ImageValue.ref 0], value.WellFormed (1 + ([] : HeapImage).length) := by
  refine ⟨?_, ?_, fun _ _ => rfl, trivial, ?_⟩
  · intro address below
    obtain rfl : address = 0 := Nat.lt_one_iff.mp below
    rfl
  · intro address object found
    by_cases zero : address = 0
    · subst zero
      obtain rfl : ⟨⟨.uncounted, 0, 0⟩, .constructor [.tagged 0] [] [1]⟩ = object :=
        Option.some.inj found
      exact ⟨rfl, [.tagged 0], rfl, by
        simp [ImageValue.WellFormed, CertiLean.Runtime.smallNatBound_lean64]⟩
    · simp [callerState, zero] at found
  · simp [ImageValue.WellFormed]

end CertiLeanTest.Certify.ClaimLayouts
