/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `certilean` on object `cases` whose arms release owned arguments

`pickBoth o q xs ys` is exported, so its four parameters are owned. Lean 4.35 compiles its body
to `cases o; none → (cases q; none → dec ys; return xs | _ → dec xs; dec q; return ys) | _ → dec
xs; dec q; dec o; return ys`: nested object `cases` on parameters, with default alternatives,
whose arms release owned arguments of unknown layout with `lean_dec_ref`. The run-check route
takes it as a candidate and its kernel check rejects it, the covered check `checkCoveredBody`
takes no `cases`, so certify rejected it with a hole at the `cases`. The covered route certifies
it with the claim `CoveredCasesEntryRefines`, from `Closing.Input.coveredCasesEntryRefines` and one
kernel evaluation of `checkCoveredCases`, with the premises `ImageUnshared` of the owned arguments
and boxed scalars below `2 ^ 32` among the arguments and the object fields of their image. The
route states no total.

The route is general: it takes every module whose first body, the claimed one, is a tree of
object `cases` on parameters with arms that pass `checkCoveredBody`, and whose other members pass
`checkCoveredBody`, when the routes before it do not take the body; `pickBoth` is an example of
one member and `pickVia`, whose arms call `secondOf`, of two (from
`Closing.Input.coveredCasesMembersRefines`). An arm may release an owned local whose object count
is known, by `lean_dec_ref_known`: `someVia` releases the scrutinee in its `some` arm with the
object count of the cell and is certified by the same route (the node
`CoveredRunReady.decKnownCall`). `tailOf`, exported, so its list is owned, copies the tail and
releases the list in its `cons` arm by `lean_dec_ref_known`, a module of one member: the shaped
route, whose body validator takes persistent decrements only, leaves it to the covered route
(`CoveredRoute.takesKnownCases`), which certifies it.

The route also takes bodies with increments and no decrement, whose object `cases` the body
validator leaves as a hole. `pickBorrowed`, whose parameters are borrowed, increments and returns
a parameter in each arm; `pickOrNil` returns `[]` in its default arms, a `let` of a nullary
constructor that lowers to `lean_box(0)` (`CoveredRunReady.boxedScalar`). Both are certified at
cost 1. `reverseOrNil`, whose arm calls `List.reverse` of another module, stays rejected.
`firstOfBoth` projects the list out of a borrowed parameter in its arms: the counted route at the
inline-closure header, a candidate since a body projects a field, does not take it, and the covered
route certifies it at cost 1. `secondOrNil`, whose inner `cases` is on a tail projected out of a
parameter, is certified at cost 1 (`CoveredCasesReady.projection`); `secondReversed`, of the same
shape with an arm that calls `List.reverse`, stays rejected. `isAtomicName` has no reference
counts at all; the route takes it since it has a `cases` on a field it reads
(`CoveredRoute.projectedCases`) and certifies it at cost 0. `headOfHead`, whose arm allocates
`some x` of the projected head, is certified at cost 1 (`CoveredRunReady.reference`: the new
object takes the copy of `x`); `tagHeadOfHead`, whose arm allocates a structure with a `UInt8`
field and stores it with `sset`, is certified at cost 1 (`CoveredRunReady.reference` with the
store into the new object after it, which keeps the covered facts); `sizeHeadOfHead`, of the same
shape with a `USize` field, which the compiler stores with `uset`, is certified at cost 1 (the
same node with a `uset`).

`pairVia` calls `listPair` of its module in one arm and builds `(b, b)` in the other: the shaped
route is a candidate for it and finds no witness, and returns with the environment it started
from, so the covered route certifies it at cost 1.
-/

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Heap.CoveredCases

/-- `xs` when `o` and `q` are `none`, else `ys`, exported. -/
@[export certilean_test_covered_cases_pick_both]
def pickBoth (o q : Option Nat) (xs ys : List Nat) : List Nat := match o, q with
  | none, none => xs
  | _, _ => ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickBoth

/-- `refines` of `pickBoth` is the claim of the covered route for object `cases` at cost 0. -/
example : CoveredCasesEntryRefines
    (pickBoth.certified.input.headerProgram pickBoth.certified.inline_closure)
    (pickBoth.certified.input.headerRuntime pickBoth.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [pickBoth.certified.input.declaration]))
    [pickBoth.certified.input.declaration] pickBoth.certified.input.declaration
    pickBoth.certified.input.function 0 :=
  pickBoth.certified.refines

/-- The tail of a list, exported, so the list is owned and released in the `cons` arm. -/
@[export certilean_test_covered_cases_tail_of]
def tailOf (xs : List Nat) : List Nat := match xs with
  | [] => []
  | _ :: t => t

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tailOf

/-- `refines` of `tailOf` is the claim of the covered route for object `cases` in the module of
`tailOf` alone, at cost 1, the increment of the tail; its `cons` arm is the node `CoveredRunReady.decKnownCall`. -/
example : CoveredCasesEntryRefines
    (tailOf.certified.input.headerProgram tailOf.certified.inline_closure)
    (tailOf.certified.input.headerRuntime tailOf.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [tailOf.certified.input.declaration]))
    [tailOf.certified.input.declaration] tailOf.certified.input.declaration
    tailOf.certified.input.function 1 :=
  tailOf.certified.refines

/-- The list `ys`, not exported. -/
@[noinline]
def secondOf (ys : List Nat) : List Nat := ys

/-- `xs` when `o` and `q` are `none`, else `secondOf ys`, exported: object `cases` on owned
parameters whose arms release them and call another member of the module. -/
@[export certilean_test_covered_cases_pick_via]
def pickVia (o q : Option Nat) (xs ys : List Nat) : List Nat := match o, q with
  | none, none => xs
  | _, _ => secondOf ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickVia

/-- `refines` of `pickVia` is the claim of the covered route for object `cases` in the module of
`pickVia` and `secondOf`, at cost 1, the call of `secondOf`. -/
example : CoveredCasesEntryRefines
    (pickVia.certified.input.headerProgram pickVia.certified.inline_closure)
    (pickVia.certified.input.headerRuntime pickVia.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [pickVia.certified.input.declaration,
        pickVia.certified.callee.CertiLeanTest.Heap.CoveredCases.secondOf.input.declaration]))
    [pickVia.certified.input.declaration,
      pickVia.certified.callee.CertiLeanTest.Heap.CoveredCases.secondOf.input.declaration]
    pickVia.certified.input.declaration pickVia.certified.input.function 1 :=
  pickVia.certified.refines

/-- `secondOf ys` when `o` is a `some`, else `xs`, exported: its `some` arm releases `o` by
`lean_dec_ref_known` with the object count of the cell. -/
@[export certilean_test_covered_cases_some_via]
def someVia (o : Option Nat) (xs ys : List Nat) : List Nat := match o with
  | none => xs
  | some _ => secondOf ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someVia

/-- `refines` of `someVia` is the claim of the covered route for object `cases` in the module of
`someVia` and `secondOf`, at cost 1, the call of `secondOf`; its `some` arm is the node
`CoveredRunReady.decKnownCall`. -/
example : CoveredCasesEntryRefines
    (someVia.certified.input.headerProgram someVia.certified.inline_closure)
    (someVia.certified.input.headerRuntime someVia.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [someVia.certified.input.declaration,
        someVia.certified.callee.CertiLeanTest.Heap.CoveredCases.secondOf.input.declaration]))
    [someVia.certified.input.declaration,
      someVia.certified.callee.CertiLeanTest.Heap.CoveredCases.secondOf.input.declaration]
    someVia.certified.input.declaration someVia.certified.input.function 1 :=
  someVia.certified.refines

/-- `xs` when `o` and `q` are `none`, else `ys`, all four parameters borrowed: Lean compiles its
body to nested object `cases` whose arms increment and return a parameter, with no decrement. -/
def pickBorrowed (o q : @& Option Nat) (xs ys : @& List Nat) : List Nat := match o, q with
  | none, none => xs
  | _, _ => ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickBorrowed

/-- `refines` of `pickBorrowed` is the claim of the covered route for object `cases` at cost 1,
the increment of the returned parameter. -/
example : CoveredCasesEntryRefines
    (pickBorrowed.certified.input.headerProgram pickBorrowed.certified.inline_closure)
    (pickBorrowed.certified.input.headerRuntime pickBorrowed.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [pickBorrowed.certified.input.declaration]))
    [pickBorrowed.certified.input.declaration] pickBorrowed.certified.input.declaration
    pickBorrowed.certified.input.function 1 :=
  pickBorrowed.certified.refines

/-- `xs` when `o` and `q` are `none`, else `[]`, all three parameters borrowed: the default arms
return the nullary constructor `[]`, which Lean lowers to `lean_box(0)` (the node
`CoveredRunReady.boxedScalar`). -/
def pickOrNil (o q : @& Option Nat) (xs : @& List Nat) : List Nat := match o, q with
  | none, none => xs
  | _, _ => []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickOrNil

/-- `refines` of `pickOrNil` is the claim of the covered route for object `cases` at cost 1. -/
example : CoveredCasesEntryRefines
    (pickOrNil.certified.input.headerProgram pickOrNil.certified.inline_closure)
    (pickOrNil.certified.input.headerRuntime pickOrNil.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [pickOrNil.certified.input.declaration]))
    [pickOrNil.certified.input.declaration] pickOrNil.certified.input.declaration
    pickOrNil.certified.input.function 1 :=
  pickOrNil.certified.refines

/-- The reverse of `ys` when `o` is a `some`, else `[]`, both parameters borrowed: its `some` arm
calls `List.reverse`, a function of another module, which the covered check does not take, so it
stays rejected. -/
def reverseOrNil (o : @& Option Nat) (ys : @& List Nat) : List Nat := match o with
  | some _ => ys.reverse
  | none => []

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Heap.CoveredCases.reverseOrNil (witness cases [value (leaf), rc (hole)], without node checks): let _x.4 := List.reverse._redArg ys.2; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean reverseOrNil

/-- The list of `o` when `o` and `q` are `some`s, else the list of `q` or `[]`, both parameters
borrowed: its arms project the list out of a parameter and increment it. The counted route at the
inline-closure header takes the module as a candidate, since a body projects a field, and does not
take it; the covered route certifies it. -/
def firstOfBoth (o q : @& Option (List Nat)) : List Nat := match o, q with
  | some a, some _ => a
  | _, some b => b
  | _, _ => []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstOfBoth

/-- `refines` of `firstOfBoth` is the claim of the covered route for object `cases` at cost 1,
the increment of the projected list. -/
example : CoveredCasesEntryRefines
    (firstOfBoth.certified.input.headerProgram firstOfBoth.certified.inline_closure)
    (firstOfBoth.certified.input.headerRuntime firstOfBoth.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [firstOfBoth.certified.input.declaration]))
    [firstOfBoth.certified.input.declaration] firstOfBoth.certified.input.declaration
    firstOfBoth.certified.input.function 1 :=
  firstOfBoth.certified.refines

/-- The second element of `xss`, else `[]`, its parameter borrowed: the inner `cases` is on the
tail projected out of the parameter (`CoveredCasesReady.projection`), whose fields hold constructor
values when the boxed scalars of the image are below `2 ^ 32`; the covered route certifies it. -/
def secondOrNil (xss : @& List (List Nat)) : List Nat := match xss with
  | _ :: b :: _ => b
  | _ => []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean secondOrNil

/-- `refines` of `secondOrNil` is the claim of the covered route for object `cases` at cost 1,
the increment of the projected list. -/
example : CoveredCasesEntryRefines
    (secondOrNil.certified.input.headerProgram secondOrNil.certified.inline_closure)
    (secondOrNil.certified.input.headerRuntime secondOrNil.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [secondOrNil.certified.input.declaration]))
    [secondOrNil.certified.input.declaration] secondOrNil.certified.input.declaration
    secondOrNil.certified.input.function 1 :=
  secondOrNil.certified.refines

/-- The second element of `xss` reversed, else `[]`: the inner `cases` is on a projected tail as
in `secondOrNil`, but its arm calls `List.reverse` of another module, so it stays rejected. -/
def secondReversed (xss : @& List (List Nat)) : List Nat := match xss with
  | _ :: b :: _ => b.reverse
  | _ => []

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Heap.CoveredCases.secondReversed (witness cases [value (cases [value (rc (hole)), value (leaf)]), value (leaf)], without node checks): let _x.4 := List.reverse._redArg _uniq.3; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean secondReversed

/-- Whether `n` has one component, its parameter borrowed: its inner `cases` is on the prefix
projected out of the parameter and its arms return literals, with no reference counts at all; the
covered route takes it since it has a `cases` on a field it reads, and certifies it. -/
def isAtomicName : Lean.Name → Bool
  | .anonymous => true
  | .str .anonymous _ => true
  | .num .anonymous _ => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isAtomicName
#assert_axioms isAtomicName.certified.refines isAtomicName.certified.total

/-- `refines` of `isAtomicName` is the claim of the covered route for object `cases` at cost 0. -/
example : CoveredCasesEntryRefines
    (isAtomicName.certified.input.headerProgram isAtomicName.certified.inline_closure)
    (isAtomicName.certified.input.headerRuntime isAtomicName.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [isAtomicName.certified.input.declaration]))
    [isAtomicName.certified.input.declaration] isAtomicName.certified.input.declaration
    isAtomicName.certified.input.function 0 :=
  isAtomicName.certified.refines

/-- The head of the head of `xss`, else `none`: the inner `cases` is on a projected head as in
`secondOrNil`, and its arm allocates `some x`, a constructor whose field takes the incremented
head; the covered route certifies it. -/
def headOfHead (xss : @& List (List Nat)) : Option Nat := match xss with
  | (x :: _) :: _ => some x
  | _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean headOfHead

/-- `refines` of `headOfHead` is the claim of the covered route for object `cases` at cost 1, the
increment of the projected head that the new object takes. -/
example : CoveredCasesEntryRefines
    (headOfHead.certified.input.headerProgram headOfHead.certified.inline_closure)
    (headOfHead.certified.input.headerRuntime headOfHead.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [headOfHead.certified.input.declaration]))
    [headOfHead.certified.input.declaration] headOfHead.certified.input.declaration
    headOfHead.certified.input.function 1 :=
  headOfHead.certified.refines

/-- A head with a `UInt8` tag. -/
structure HeadTag where
  /-- The head. -/
  head : Nat
  /-- The tag. -/
  tag : UInt8

/-- The head of the head of `xss` with the tag `7`, else `none`: of the shape of `headOfHead`, and
its arm allocates a structure with a `UInt8` field, which the arm stores with `sset`; the covered
route certifies it. -/
def tagHeadOfHead (xss : @& List (List Nat)) : Option HeadTag := match xss with
  | (x :: _) :: _ => some ⟨x, 7⟩
  | _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tagHeadOfHead

/-- `refines` of `tagHeadOfHead` is the claim of the covered route for object `cases` at cost 1, the
increment of the projected head that the new object takes; the store of the tag costs nothing. -/
example : CoveredCasesEntryRefines
    (tagHeadOfHead.certified.input.headerProgram tagHeadOfHead.certified.inline_closure)
    (tagHeadOfHead.certified.input.headerRuntime tagHeadOfHead.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [tagHeadOfHead.certified.input.declaration]))
    [tagHeadOfHead.certified.input.declaration] tagHeadOfHead.certified.input.declaration
    tagHeadOfHead.certified.input.function 1 :=
  tagHeadOfHead.certified.refines

/-- A head with a `USize` size. -/
structure HeadSize where
  /-- The head. -/
  head : Nat
  /-- The size. -/
  size : USize

/-- The head of the head of `xss` with the size `7`, else `none`: of the shape of `tagHeadOfHead`,
but the field is a `USize`, which the arm stores with `uset`; the line route takes the store
(`LineReady.usizeSet`) and the covered route certifies it. -/
def sizeHeadOfHead (xss : @& List (List Nat)) : Option HeadSize := match xss with
  | (x :: _) :: _ => some ⟨x, 7⟩
  | _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeHeadOfHead

/-- The pair of two lists, not exported. -/
@[noinline]
def listPair (a b : List Nat) : List Nat × List Nat := (a, b)

/-- `listPair a b` when `s` is a left value, else `(b, b)`: object `cases` on a parameter whose
arms call another member of the module or store an owned parameter twice. -/
def pairVia (s : Sum Nat Nat) (a b : List Nat) : List Nat × List Nat := match s with
  | .inl _ => listPair a b
  | .inr _ => (b, b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairVia

/-- `refines` of `pairVia` is the claim of the covered route for object `cases` in the module of
`pairVia` and `listPair`, at cost 1. -/
example : CoveredCasesEntryRefines
    (pairVia.certified.input.headerProgram pairVia.certified.inline_closure)
    (pairVia.certified.input.headerRuntime pairVia.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [pairVia.certified.input.declaration,
        pairVia.certified.callee.CertiLeanTest.Heap.CoveredCases.listPair.input.declaration]))
    [pairVia.certified.input.declaration,
      pairVia.certified.callee.CertiLeanTest.Heap.CoveredCases.listPair.input.declaration]
    pairVia.certified.input.declaration pairVia.certified.input.function 1 :=
  pairVia.certified.refines

/-- `refines` of `sizeHeadOfHead` is the claim of the covered route for object `cases` at cost 1,
the increment of the projected head that the new object takes; the store of the size costs
nothing. -/
example : CoveredCasesEntryRefines
    (sizeHeadOfHead.certified.input.headerProgram sizeHeadOfHead.certified.inline_closure)
    (sizeHeadOfHead.certified.input.headerRuntime sizeHeadOfHead.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [sizeHeadOfHead.certified.input.declaration]))
    [sizeHeadOfHead.certified.input.declaration] sizeHeadOfHead.certified.input.declaration
    sizeHeadOfHead.certified.input.function 1 :=
  sizeHeadOfHead.certified.refines

end CertiLeanTest.Heap.CoveredCases
