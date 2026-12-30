/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Verdict

/-!
# Calls of array externs on the array route of `certilean`

The source model `Source.Model.prims` has no rule for an array extern, so the body validator
under the profile of the callee route (`BodyProfile.dispatcher`) keeps a hole at a call of one.
The array route takes a body whose holes all call `Array.mkEmpty`, `Array.emptyWithCapacity`,
`Array.push` or `Array.size`: it searches the body again under `BodyProfile.array`, whose
`arrayCall` node checks the calls of the table against the definitions of the program at their C
names (`ArrayCallees.ofNodup`), and `refines` states `ArrayCallRefines`, the claim at the source
model with the `Array` calls (`Source.Model.prims.withArrayCalls`) under the array tie
(`Closing.Input.CalleeEntryReady.arrayCallRefines`), where the call of an operation is its step:
`Array.mkEmpty` allocates an empty array at a fresh address, `Array.push` appends to it and
`Array.size` returns its size; the C function of every operation is an `EF_external` call under
its contract (`lean_array_get_size` for `Array.size`).

These pins record the verdict of the literals `#[a]` and `#[a, b]`, of a call of `Array.size`, of
a read of an element that the body only reads (`Array.getInternalBorrowed`, whose erased proof
argument is its last) and of the unboxed size `Array.usize` (a `USize` result), which the array
route certifies. A body that
reads an element by `Array.getInternalBorrowed` and returns it increments it (`inc`): the array
route certifies it at `counted = true` and `refines` states
`CountedArrayCallRefines` (`getAt`), and the same at a `USize` index, read by
`Array.ugetBorrowed` (`ugetAt`).

`ArrayCall.Updates` has the operations that write an array in place, `ArrayCall.OwnedReads` the
reads that return an element with one more reference, and `ArrayCall.Counted` the bodies that
compare, release or copy beside the calls.

The examples at the end check, by kernel evaluation, that the name lookup of the node finds
`Array.mkEmpty`, `Array.push`, `Array.size`, `Array.getInternalBorrowed`, `Array.set`,
`Array.usize`, `Array.ugetBorrowed`, `Array.uset`, `Array.get!InternalBorrowed`, `Array.pop` and
`Array.swap`, `Thunk.get`, `Array.swapIfInBounds` and `Array.get!Internal` and not `Array.set!`,
and that the profile of the callee route has no callees of the table, so its node rejects every
`let`.
-/

namespace CertiLeanTest.Certify.ArrayCall

/-- The literal `#[a]`. -/
def single (a : Nat) : Array Nat := #[a]

/-- The literal `#[a, b]`. -/
def pair (a b : Nat) : Array Nat := #[a, b]

/-- The size of an array: one call of `Array.size`. -/
def count (xs : Array Nat) : Nat := xs.size

/-- The size of an element of an array of arrays: the body only reads the element, so the
compiler reads it by `Array.getInternalBorrowed` (no count changes), then one call of
`Array.size`. -/
def innerSize (xs : Array (Array Nat)) (i : Fin xs.size) : Nat := xs[i].size

/-- The unboxed size of an array: one call of `Array.usize`, whose result is a `USize`. -/
def sizeU (xs : Array Nat) : USize := xs.usize

/--
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.pair.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``pair

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.single.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? single

/-- The claim of `#[a]`: the generated function refines its body at the source model with the
`Array` calls under the array tie, at every ghost. -/
example : CertiLean.EndToEnd.ArrayCallRefines single.certified.program single.certified.function
    single.certified.declaration single.certified.code :=
  single.certified.refines

/--
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
---
info: array: a total over generated runtime with selected MPZ contract outcomes
-/
#guard_msgs (drop warning, all) in
certilean? count

/-- The claim of `count`: the generated function, which calls the external `lean_array_get_size`,
refines its body at the source model with the `Array` calls under the array tie, at every
ghost. -/
example : CertiLean.EndToEnd.ArrayCallRefines count.certified.program count.certified.function
    count.certified.declaration count.certified.code :=
  count.certified.refines

open CertiLean.EmitC in
example (xs : Array Nat) :
    ObjectMeasure.Returned.Computes count.certified.input ⟨1, [0], rfl, by decide, rfl⟩
      ((ObjectMeasure.Returned.inspect count.certified.function 0 []).get (by decide +kernel))
      .array xs.size id Function.injective_id (count xs) :=
  count.certified.total xs

-- The element count itself fits a tagged word in both cases. At the
-- second size the pointer array with its header no longer fits LP64.
example : CertiLean.EmitC.ObjectMeasure.Kind.array.Fits (2 ^ 61 - 4) := by
  change 24 + 8 * (2 ^ 61 - 4) < 2 ^ 64
  decide +kernel
example : ¬ CertiLean.EmitC.ObjectMeasure.Kind.array.Fits (2 ^ 61 - 3) := by
  change ¬ 24 + 8 * (2 ^ 61 - 3) < 2 ^ 64
  decide +kernel

-- Two successive getters in an arity-reduced worker.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Compiler.LCNF.Decl.getArity

example {pu} (d : Lean.Compiler.LCNF.Decl pu) := Lean.Compiler.LCNF.Decl.getArity.certified.total d

-- Only the node constructor can supply the field. The predicate on the
-- source subtype rules out all the other constructors.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.SyntaxNode.getNumArgs

example (n : Lean.SyntaxNode) := Lean.SyntaxNode.getNumArgs.certified.total n

-- The claims of the counted route come from a second decision, under `Config.lp64InlineClosure`. The kernel
-- evaluated the pipeline once for both: the second equation uses the check of the first.
run_meta
  let env ← Lean.getEnv
  let equation := ``count ++ `certified.again.evaluation_eq
  let some info := env.find? equation | throwError "no second decision"
  let proof := info.value! (allowOpaque := true)
  unless info.type.getUsedConstants.contains ``CertiLean.EndToEnd.Config.lp64InlineClosure &&
      proof.getUsedConstants.contains (``count ++ `certified.evaluation_eq._proof_1) &&
      !env.contains (equation ++ `_proof_1) do
    throwError "another evaluation: {proof}"

/-- The program of `count` defines the C function of no operation on strings
(`ArrayCall.definesOps` at `stringOp`, evaluated by the kernel). -/
theorem countDefinesNoStrings :
    ¬ CertiLean.Tactic.Certify.ArrayCall.StringsDefined count.certified.program := by
  rw [CertiLean.Tactic.Certify.ArrayCall.StringsDefined,
    CertiLean.Tactic.Certify.ArrayCall.definesOps_iff]
  decide +kernel

open Lean.Compiler.LCNF CertiLean CertiLean.EmitC.Simulation
  CertiLean.CompCert.V318.Concrete.Runtime CertiLean.Tactic.Certify.ArrayCall in
/-- The claim of `count` needs the array tie alone: the generated function runs from every caller
world whose array objects are tied to memory, whatever its strings, to such a world
(`ArrayCallRefinesAt.arrays`), at every ghost. -/
example (ghost : MpzGhost) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped count.certified.declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            (Source.Model.prims.withArrayCalls.closeCalls [count.certified.declaration]))
          count.certified.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec
          (CertiLean.Runtime.model
            (Source.Model.prims.withArrayCalls.closeCalls [count.certified.declaration]))
          .empty entryState count.certified.code (.returned result bodyState) →
      ClightCallRunAt ArrayTie count.certified.program
        (EndToEnd.arrayRuntime count.certified.program ghost) EndToEnd.dispatcherIds
        count.certified.function (GeneratedValueType · count.certified.declaration.type)
        (nonvoidEntries count.certified.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
  (count.certified.refines ghost).arrays countDefinesNoStrings

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.innerSize.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? innerSize

/-- The claim of `innerSize`: the generated function, which calls the externals
`lean_array_fget_borrowed` and `lean_array_get_size`, refines its body at the source model with
the `Array` calls under the array tie, at every ghost. -/
example : CertiLean.EndToEnd.ArrayCallRefines innerSize.certified.program
    innerSize.certified.function innerSize.certified.declaration innerSize.certified.code :=
  innerSize.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.sizeU.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? sizeU

/-- The claim of `sizeU`: the generated function, which calls the external `lean_array_size`,
refines its body at the source model with the `Array` calls under the array tie, at every
ghost. -/
example : CertiLean.EndToEnd.ArrayCallRefines sizeU.certified.program
    sizeU.certified.function sizeU.certified.declaration sizeU.certified.code :=
  sizeU.certified.refines

/-- An element of an array, returned: the compiler reads it by `Array.getInternalBorrowed`, then
increments it (`inc`), so the body has a count step. -/
def getAt (xs : Array Nat) (i : Fin xs.size) : Nat := xs[i]

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.getAt.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? getAt

/-- The claim of `getAt`: the generated function, which calls the external
`lean_array_fget_borrowed` and increments the element it returns, refines its body at the source
model with the `Array` calls under the array tie and the counts, at every ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines getAt.certified.program
    getAt.certified.function getAt.certified.declaration getAt.certified.code :=
  getAt.certified.refines

/-- An element of an array at a `USize` index, returned: the compiler reads it by
`Array.ugetBorrowed`, then increments it (`inc`), so the body has a count step. -/
def ugetAt (xs : Array Nat) (i : USize) (h : i.toNat < xs.size) : Nat := xs.uget i h

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.ugetAt.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? ugetAt

/-- The claim of `ugetAt`: the generated function, which calls the external
`lean_array_uget_borrowed` on the `size_t` index and increments the element it returns, refines
its body at the source model with the `Array` calls under the array tie and the counts, at every
ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines ugetAt.certified.program
    ugetAt.certified.function ugetAt.certified.declaration ugetAt.certified.code :=
  ugetAt.certified.refines

section Validator

open CertiLean.CompCert.V318.Concrete.Runtime

/-- The name lookup of the `arrayCall` node finds the operation of `Array.mkEmpty`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.mkEmpty = some .mkEmpty := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.push`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.push = some .push := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.size`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.size = some .size := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.getInternalBorrowed`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.getInternalBorrowed =
    some .getBorrowed := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.set`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.set = some .set := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.usize`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.usize = some .usize := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.ugetBorrowed`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.ugetBorrowed = some .ugetBorrowed := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.uset`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.uset = some .uset := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.get!InternalBorrowed`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.get!InternalBorrowed =
    some .getBangBorrowed := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.pop`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.pop = some .pop := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.swap`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.swap = some .swap := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Thunk.get`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Thunk.get = some .thunkGet := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.swapIfInBounds`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.swapIfInBounds = some .swapIfInBounds := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.get!Internal`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.get!Internal = some .getBang := by
  decide +kernel

/-- `Array.set!` is outside the table: the `arrayCall` node finds no operation for it. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.set! = none := by
  decide +kernel

/-- The name of `single` is no name of an operation of the table: the premise `notArray` of
`CalleeEntryReady.arrayCallRunAt` at `single`. -/
example : ``single ∉
    CertiLean.Source.Model.ArrayOp.all.map CertiLean.Source.Model.ArrayOp.name := by
  decide +kernel

/-- The profile of the callee route has no callees of the table: its `arrayCall` node rejects
every `let`. -/
example (program : CertiLean.CompCert.V318.Concrete.CheckedProgram)
    (globals : CertiLean.GlobalInfo)
    (callee : GeneratedCallee program (CertiLean.EndToEnd.dispatcher program))
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    (declaration : Lean.Compiler.LCNF.LetDecl .impure) (next : Lean.Compiler.LCNF.Code .impure) :
    (BodyProfile.dispatcher program globals).checkArrayCall callee P declaration next = false :=
  rfl

end Validator

end CertiLeanTest.Certify.ArrayCall
