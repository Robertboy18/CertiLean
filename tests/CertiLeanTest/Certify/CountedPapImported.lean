/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Tests for partial applications of functions of other modules on the counted route

EmitC emits a partial application `pap g ys` as `lean_alloc_closure` of the C function of `g`
in the function table of the C file, which has the functions of other modules that the C file
declares, such as the boxed wrappers `List.beq._boxed` and `Nat.add._boxed`. The counted route
states its claims at the arities of the declaration and of these entries
(`Evaluation.tableDeclarations`), and `BodyProfile.checkPap` checks, in the kernel, that the
arity of the claim is the number of parameters of the entry.

The body of `listBEq`, the `BEq` instance of lists from an instance on the elements, is
`let _x.1 := pap List.beq._boxed ◾ inst; return _x.1`: the partial application of the boxed
wrapper of `List.beq` of another module to the erased element type, which EmitC passes as
`lean_box(0)`, and to the instance. The counted route certifies it. The body of
`addBoxedCaller` calls `addBoxedCallee`, whose body partially applies `Nat.add._boxed`: the module
route of the counted route certifies the two bodies at the arities of their declarations and of
that entry, and `addBoxedCaller.certified.refines` is `ModuleEntryCountedRefinesWith` at them.
-/

namespace CertiLean.Tactic.CountedPapImportedTests

/-- The `BEq` instance of lists from an instance on the elements: the compiler partially applies
the boxed wrapper `List.beq._boxed` of another module to the erased element type and to the
instance. -/
@[instance_reducible]
def listBEq {α : Type} (inst : BEq α) : BEq (List α) := ⟨@List.beq α inst⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean listBEq

/-- `listBEq` compares the lists elementwise. -/
example : (listBEq (α := Nat) inferInstance).beq [1, 2] [1, 2] = true := rfl

/-- A structure with one function field, which the compiler represents by the field. -/
structure Adder where
  /-- The function. -/
  run : Nat → Nat

/-- `Nat.add` partially applied to `n`, kept out of line, so that its callers call it. -/
@[noinline] def addBoxedCallee (n : Nat) : Adder := ⟨Nat.add n⟩

/-- A caller of `addBoxedCallee`, whose body partially applies `Nat.add._boxed` of another
module: the module route takes the body of the caller with the body of the callee. -/
def addBoxedCaller (n : Nat) : Adder := addBoxedCallee n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addBoxedCaller

/-- `addBoxedCaller` adds its number. -/
example : (addBoxedCaller 3).run 4 = 7 := rfl

section Statements

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

/-- `listBEq.certified.refines` is the refinement at the arities of the declaration of `listBEq`
and of the entry `List.beq._boxed` of the function table. -/
example :
    EntryCountedRefines listBEq.certified.program listBEq.certified.function
      listBEq.certified.declaration listBEq.certified.code 0
      (GlobalInfo.ofDecls (listBEq.certified.declaration ::
        listBEq.certified.evaluation.tableDeclarations [`List.beq._boxed])) :=
  listBEq.certified.refines

/-- The arities of the counted route for `listBEq` give `List.beq._boxed` the four parameters of
its entry in the function table: the element type, the instance and the two lists. -/
theorem listBEq_arity :
    (GlobalInfo.ofDecls (listBEq.certified.declaration ::
      listBEq.certified.evaluation.tableDeclarations [`List.beq._boxed])).functionArity
        `List.beq._boxed = some 4 := by
  decide +kernel

/-- The input of `addBoxedCallee`, the member of the module of `addBoxedCaller`. -/
noncomputable abbrev calleeInput : Closing.Input :=
  addBoxedCaller.certified.callee.CertiLean.Tactic.CountedPapImportedTests.addBoxedCallee.input

/-- `addBoxedCaller.certified.refines` is the refinement with the call of `addBoxedCallee` closed, at
the arities of the two declarations and of the entry `Nat.add._boxed` of the function table. -/
example :
    ModuleEntryCountedRefinesWith addBoxedCaller.certified.program
      (dispatcher addBoxedCaller.certified.program) dispatcherIds
      (GlobalInfo.ofDecls
        ((List.map Closing.Input.declaration [addBoxedCaller.certified.input, calleeInput]).append
          (addBoxedCaller.certified.evaluation.tableDeclarations [`Nat.add._boxed])))
      (List.map Closing.Input.declaration [addBoxedCaller.certified.input, calleeInput])
      addBoxedCaller.certified.function addBoxedCaller.certified.declaration
      addBoxedCaller.certified.code 0 :=
  addBoxedCaller.certified.refines

end Statements

end CertiLean.Tactic.CountedPapImportedTests
