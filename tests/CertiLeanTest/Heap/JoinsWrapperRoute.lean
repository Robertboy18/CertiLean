/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision
import Std.Data.DTreeMap.Internal.Cell

/-!
# Wrappers of a member with reset blocks or join points

Lean 4.35 compiles a function with erased type arguments, such as `Sum.getRight?`,
`Std.DTreeMap.Internal.Cell.getKey?` or `Prod.swap`, to a wrapper `let y := f._redArg x; return y`
and its member `f._redArg`, whose body is an object `cases` on `x` with reset blocks or join
points. The search before the kernel evaluation leaves a hole at the call of `f._redArg`, so
certify rejected each wrapper with that hole. certify now takes such a wrapper by the covered
route for a wrapper of a joins member (`CoveredJoinsWrapperRoute.certify?`): `f.certified.refines`
is `CoveredJoinsEntryRefines` in the module of `f._redArg` and `f`, at the budget of the member
and the layouts `f.certified.layoutsTop` of the wrapper's argument, from
`Closing.Input.coveredJoinsWrapperPresentRefines`, which holds for every program; the three
functions here are examples of it. The negation `neg` of a quotient of pairs, as
`Lean.Grind.IntModule.OfNatModule.neg`, is another: its mono type is `lcAny`, and the claim of its
argument is at the layouts of `Prod`, the type of the constructor that its reset block reuses.
The cast `Ref.cast` of a gate reference, as `Std.Sat.AIG.Ref.cast`, has a member that reads the
scalar field `invert` before its reset block: the member passes `checkScalarJoinsWith … true`
(`checkJoinsMember true`), and the wrapper's claim is the same, from the scalar heap fact of the
caller state. The flip `Ref.flip`, as `Std.Sat.AIG.Ref.flip`, has a member that computes a
scalar before a reset block with two local join points, the fast and the slow release of the
reference: the member passes `checkScalarJoinsWith … true` through `checkResetArmsBlock`, and the
wrapper is certified by the same route. The cast `Wire.cast` of a holder of one reference, as the
nested record updates of `Std.Http.Protocol.H1.Machine`, has a member that reads the scalar field
`invert` of the held reference before the reset block of that field: the member passes
`checkScalarJoinsOn … true` at the field layouts of the reset block of the field of its parameter,
and the wrapper's claim is at the field layouts of its argument. The cast `Pair.cast` of a holder
of two references, both updated, fails the covered check. The counted route certifies the
wrapper together with its member and requires scalar field reads. The
updates `Box.setItems` and `Box.setFlag` of a field of a held record, one from a parameter and one
from an unboxed literal, are certified by the same route at the field layouts of the held record.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open Std.DTreeMap.Internal

namespace CertiLeanTest.Heap.JoinsWrapperRoute

/-- The right value of a sum, as `Sum.getRight?`. -/
def getRight? {α β : Type} : α ⊕ β → Option β
  | .inr b => some b
  | .inl _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getRight?

/-- `refines` of `getRight?` is the claim of the covered route for a wrapper of a joins member, at
budget 1. -/
example : CoveredJoinsEntryRefines
    (getRight?.certified.input.headerProgram getRight?.certified.inline_closure)
    (getRight?.certified.input.headerRuntime getRight?.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [getRight?.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.getRight?._redArg.input,
          getRight?.certified.input])))
    (List.map Closing.Input.declaration
      [getRight?.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.getRight?._redArg.input,
        getRight?.certified.input])
    getRight?.certified.input.declaration getRight?.certified.input.function 1
    getRight?.certified.layoutsTop :=
  getRight?.certified.refines

/-- The key of a cell, as `Std.DTreeMap.Internal.Cell.getKey?`. -/
def getKey? {α : Type} {β : α → Type} [Ord α] {k : α} (c : Cell α β (compare k)) : Option α :=
  match c.inner with
  | none => none
  | some p => some p.1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getKey?

/-- `refines` of `getKey?`, at budget 2. -/
example : CoveredJoinsEntryRefines
    (getKey?.certified.input.headerProgram getKey?.certified.inline_closure)
    (getKey?.certified.input.headerRuntime getKey?.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [getKey?.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.getKey?._redArg.input,
          getKey?.certified.input])))
    (List.map Closing.Input.declaration
      [getKey?.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.getKey?._redArg.input,
        getKey?.certified.input])
    getKey?.certified.input.declaration getKey?.certified.input.function 2
    getKey?.certified.layoutsTop :=
  getKey?.certified.refines

/-- The swapped pair, as `Prod.swap`. -/
def swap {α β : Type} (p : α × β) : β × α := (p.2, p.1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean swap

/-- `refines` of `swap`, at budget 2. -/
example : CoveredJoinsEntryRefines
    (swap.certified.input.headerProgram swap.certified.inline_closure)
    (swap.certified.input.headerRuntime swap.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [swap.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.swap._redArg.input,
          swap.certified.input])))
    (List.map Closing.Input.declaration
      [swap.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.swap._redArg.input,
        swap.certified.input])
    swap.certified.input.declaration swap.certified.input.function 2
    swap.certified.layoutsTop :=
  swap.certified.refines

/-- Pairs related when their components are swapped equal. -/
def swapped {α : Type} (p q : α × α) : Prop := p.1 = q.2 ∧ p.2 = q.1

/-- The negation of a quotient of pairs, as `Lean.Grind.IntModule.OfNatModule.neg`. -/
def neg {α : Type} (q : Quot (@swapped α)) : Quot (@swapped α) :=
  Quot.liftOn q (fun p => Quot.mk _ (p.2, p.1)) fun _ _ h => Quot.sound ⟨h.2, h.1⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean neg

/-- A graph of gates, as `Std.Sat.AIG`. -/
structure G (α : Type) where
  decls : Array α

/-- A reference to a gate of `aig`, as `Std.Sat.AIG.Ref`. -/
structure Ref {α : Type} (aig : G α) where
  gate : Nat
  invert : Bool
  hgate : gate < aig.decls.size

/-- The reference in a larger graph, as `Std.Sat.AIG.Ref.cast`. -/
def Ref.cast {α : Type} {aig1 aig2 : G α} (ref : Ref aig1)
    (h : aig1.decls.size ≤ aig2.decls.size) : Ref aig2 :=
  { ref with hgate := by have := ref.hgate; omega }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Ref.cast

/-- The reference with its inversion flipped by `inv`. -/
def Ref.flip {α : Type} {aig : G α} (ref : Ref aig) (inv : Bool) : Ref aig :=
  { ref with invert := inv ^^ ref.invert }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Ref.flip

/-- A reference whose cast is inlined into its holders. -/
structure Tap (n : Nat) where
  gate : Nat
  invert : Bool
  hgate : gate < n

/-- The reference at a larger bound. -/
@[inline] def Tap.cast {n m : Nat} (tap : Tap n) (h : n ≤ m) : Tap m :=
  { tap with hgate := Nat.lt_of_lt_of_le tap.hgate h }

/-- A holder of one reference and a list. -/
structure Wire (n : Nat) where
  lhs : Tap n
  other : List Nat

/-- The holder with its reference at a larger bound, a nested record update. -/
def Wire.cast {n m : Nat} (input : Wire n) (h : n ≤ m) : Wire m :=
  { input with lhs := input.lhs.cast h }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Wire.cast

/-- A holder of two references. -/
structure Pair (n : Nat) where
  lhs : Tap n
  rhs : Tap n

/-- The holder with both references at a larger bound. -/
def Pair.cast {n m : Nat} (input : Pair n) (h : n ≤ m) : Pair m :=
  { input with lhs := input.lhs.cast h, rhs := input.rhs.cast h }

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Heap.JoinsWrapperRoute.Pair.cast (witness hole, without node checks): let _x.33 := CertiLeanTest.Heap.JoinsWrapperRoute.Pair.cast._redArg input.31; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes Pair.cast

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Pair.cast

/-- The counted module includes the worker that updates both fields. -/
example : HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := true, arrays := false }
    Pair.cast.certified.program
    (List.map Closing.Input.declaration
      [Pair.cast.certified.input,
        Pair.cast.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.Pair.cast._redArg.input])
    Pair.cast.certified.function Pair.cast.certified.declaration Pair.cast.certified.code
    (asked := []) :=
  Pair.cast.certified.refines

/-- A holder of a record of two lists and a flag, at an index that the code does not use. -/
structure Cell (n : Nat) where
  items : List Nat
  extra : List Nat
  flag : Bool

/-- A holder of a `Cell` and a list. -/
structure Box (n : Nat) where
  cell : Cell n
  rest : List Nat

/-- The box with the first list of its cell replaced by a parameter, a nested record update. -/
def Box.setItems {n : Nat} (b : Box n) (xs : List Nat) : Box n :=
  { b with cell := { b.cell with items := xs } }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Box.setItems

/-- The box with the flag of its cell set, a nested record update with an unboxed literal. -/
def Box.setFlag {n : Nat} (b : Box n) : Box n :=
  { b with cell := { b.cell with flag := true } }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Box.setFlag

end CertiLeanTest.Heap.JoinsWrapperRoute
