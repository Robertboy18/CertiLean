/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Header.Blockers

/-!
# Tests of the self calls in `certify --blockers`

The walk of `CertiLeanCertify.Blockers.blockers?` gives the class `selfCall` to no self call
whose arguments are variables: the module route takes those outside tail position, and the self
tail module route those in tail position in every member of the module, in place or through
temporaries when the arguments overwrite a later parameter
(`EmitC.Direct.overwritesLaterParameter`). An erased argument of a parameter of type `lcErased`
or `lcVoid`, one argument per parameter, is no `selfCall` either: the line route that the members
of the module take checks such a call (`EndToEnd.Closing.callArgumentsCheck`), and the walk reports
a self call of a declaration with a parameter of type `lcVoid` as `voidParameter` unless it is a
self tail call with the erased argument at every such parameter (`selfTailVoidCovered`), and no
body for its parameters alone. The bodies are compiled at their definitions
(`compiler.postponeCompile false`). These are examples of the rule, which `blockers?`
applies to every body.

- `countUp` calls itself in tail position with arguments that overwrite no later parameter, in a
  module of one member: no blocker.
- `swapDown` calls itself in tail position with its first two arguments swapped, which the emitter
  assigns through temporaries, in a module of one member: no blocker.
- `bumpUp` calls itself in tail position like `countUp`, and its module also has `bump`: no
  blocker.
- `countTwice` calls itself in tail position, and its module also has `countUp`, which calls
  itself in tail position: no blocker.
- `tickUp` calls itself in tail position in `BaseIO` and passes the erased world token for its
  parameter of type `lcVoid`, which the emitter leaves out of the C call: no blocker, since the
  self tail module route takes a self tail call with the erased argument at every void parameter
  (`SelfTailVoidErased`).
- `keepB` calls itself in tail position and increments its borrowed list in the arm that returns
  it, a nonpersistent increment, which the self tail module route rejects: no blocker, since the
  shaped route takes a self tail body with such counts that does not start with an object `cases`
  (`Tactic.Certify.Shaped.bodyTailCandidate?`).
- `tickMore` calls itself outside tail position in `BaseIO`: the class is `voidParameter` for that
  call, which no route takes, and no `selfCall`.
- `nowByte` is a `BaseIO` function without a call: no blocker, as for every body with a parameter
  of type `lcVoid` that calls no declaration of the module with one.
- `nowCall` calls `nowKept`, a `BaseIO` function of the module, and passes it the erased world
  token, with a variable at its other parameter: no blocker, since the body validator takes the call
  of a member at its void parameters in the body of another member
  (`BodyModule.checkPresentCallAt`). `memberDecl` is a declaration made by hand with a parameter of
  type `obj` and one of type `lcVoid`: `memberArgumentsCovered` takes a call with a variable at the
  first and any argument at the second, and no call with an erased argument at the first or with
  one argument fewer.
- `selfScope` is a module with one declaration `f` of one parameter, made by hand: a compiled self
  call rarely passes an erased argument, since the compiler's `reduceArity` pass moves a body whose
  parameters are not all used (a type parameter never is) into a `_redArg` declaration without
  them, whose self calls pass variables. `selfArgumentsCovered` takes an erased argument at a
  parameter of type `lcErased` or `lcVoid`, one argument per parameter, and no other erased
  argument. With a parameter of type `lcVoid`, the walk reports no blocker for the self tail call
  `let r := f ◾; return r` (`selfTailVoidCovered`), and `voidParameter` for the one with a
  variable at it and for `let r := f ◾; return x`, which is no tail call.

The checks are `#guard_msgs` of `#eval`s and `#guard`s, evaluated when this module is elaborated.
-/

namespace CertiLeanTest.Header.BlockersSelf

open Lean CertiLeanCertify.Blockers CertiLeanTest.Header.Blockers

set_option compiler.postponeCompile false in
/-- A byte counted up `n` times. -/
partial def countUp (x n : UInt8) : UInt8 := if n == 0 then x else countUp (x + 1) (n - 1)

set_option compiler.postponeCompile false in
/-- One of two bytes, swapped `n` times. -/
partial def swapDown (x y n : UInt8) : UInt8 := if n == 0 then x else swapDown y x (n - 1)

set_option compiler.postponeCompile false in
/-- A byte incremented. -/
def bump (x : UInt8) : UInt8 := x + 1

set_option compiler.postponeCompile false in
/-- A byte counted up `n` times through `bump`. -/
partial def bumpUp (x n : UInt8) : UInt8 := if n == 0 then x else bumpUp (bump x) (n - 1)

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``countUp

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``swapDown

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``bumpUp

set_option compiler.postponeCompile false in
/-- A byte counted up through `countUp` `n` times, then three more. -/
partial def countTwice (x n : UInt8) : UInt8 :=
  if n == 0 then countUp x 3 else countTwice (countUp x 1) (n - 1)

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``countTwice

set_option compiler.postponeCompile false in
/-- A byte counted up `n` times in `BaseIO`. -/
partial def tickUp (x n : UInt8) : BaseIO UInt8 := if n == 0 then pure x else tickUp (x + 1) (n - 1)

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``tickUp

set_option compiler.postponeCompile false in
/-- The borrowed list `x` after `n` rounds of a self call in tail position. -/
partial def keepB (x : @& List UInt32) (n : UInt32) : List UInt32 :=
  if n == 0 then x else keepB x (n - 1)

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``keepB

set_option compiler.postponeCompile false in
/-- The byte, or one more by a call of itself that is not a tail call, in `BaseIO`. -/
partial def tickMore (more : Bool) (x : UInt8) : BaseIO UInt8 := do
  match more with
  | false => pure x
  | true =>
    let y ← tickMore false x
    pure (y + 1)

/-- info: some [("voidParameter", "let _x.3 := CertiLeanTest.Header.BlockersSelf.tickMore _x.2 x ◾")] -/
#guard_msgs in
#eval blockersOf ``tickMore

set_option compiler.postponeCompile false in
/-- A byte in `BaseIO`. -/
def nowByte (x : UInt8) : BaseIO UInt8 := pure x

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``nowByte

set_option compiler.postponeCompile false in
/-- A byte in `BaseIO`, never inlined into its callers. -/
@[noinline] def nowKept (x : UInt8) : BaseIO UInt8 := pure x

set_option compiler.postponeCompile false in
/-- One more than the byte of `nowKept`, in `BaseIO`. -/
def nowCall (x : UInt8) : BaseIO UInt8 := do
  let y ← nowKept x
  pure (y + 1)

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``nowCall

/-- A declaration `g` with the parameter `a` of type `obj` and the parameter `w` of type
`lcVoid`. -/
def memberDecl : Compiler.LCNF.Decl .impure :=
  { name := `g, levelParams := [], type := Compiler.LCNF.ImpureType.object
    params := #[⟨⟨`a⟩, `a, Compiler.LCNF.ImpureType.object, false⟩,
      ⟨⟨`w⟩, `w, Compiler.LCNF.ImpureType.void, false⟩]
    value := .code (.return ⟨`a⟩), inlineAttr? := none }

#guard memberArgumentsCovered memberDecl #[.fvar ⟨`x⟩, .erased]
#guard memberArgumentsCovered memberDecl #[.fvar ⟨`x⟩, .fvar ⟨`y⟩]
#guard !memberArgumentsCovered memberDecl #[.erased, .erased]
#guard !memberArgumentsCovered memberDecl #[.fvar ⟨`x⟩]

/-- The scope of a module with the one declaration `f`, whose one parameter `a` has the type
`type`. -/
def selfScope (type : Expr) : Scope where
  declarations := ({} : PersistentHashMap Name (Compiler.LCNF.Decl .impure)).insert `f
    { name := `f, levelParams := [], type := Compiler.LCNF.ImpureType.object
      params := #[⟨⟨`a⟩, `a, type, false⟩], value := .code (.return ⟨`a⟩), inlineAttr? := none }
  imported _ := false
  importedArity? _ := none
  external _ := false
  headerFunctions := {}

-- An erased argument at a parameter of type `lcErased` or `lcVoid` is covered; one at a parameter
-- of type `obj` is not, and neither is a call with more arguments than parameters.
#guard selfArgumentsCovered (selfScope Compiler.LCNF.ImpureType.erased) `f #[.erased]
#guard selfArgumentsCovered (selfScope Compiler.LCNF.ImpureType.void) `f #[.erased]
#guard !selfArgumentsCovered (selfScope Compiler.LCNF.ImpureType.object) `f #[.erased]
#guard !selfArgumentsCovered (selfScope Compiler.LCNF.ImpureType.erased) `f #[.erased, .erased]

/-- The self call `let r := f argument` of the declaration `f` of `selfScope`. -/
def selfLet (argument : Compiler.LCNF.Arg .impure) : Compiler.LCNF.LetDecl .impure :=
  { fvarId := ⟨`r⟩, binderName := `r, type := Compiler.LCNF.ImpureType.object
    value := .fap `f #[argument] }

/-- The classes of the blockers that the walk gives the body `let r := f argument; next` of the
declaration `f` of `selfScope type`. -/
def selfClasses (type : Expr) (argument : Compiler.LCNF.Arg .impure)
    (next : Compiler.LCNF.Code .impure) : Array String :=
  ((CertiLeanCertify.Blockers.walk (selfScope type) `f [] []
    (.let (selfLet argument) next)).run (#[], #[])).2.1.map (·.kind.text)

-- At a parameter of type `lcVoid`, a self tail call with the erased argument is covered; one with
-- a variable is not, and neither is the call followed by the return of another variable.
#guard selfTailVoidCovered (selfScope Compiler.LCNF.ImpureType.void) `f (selfLet .erased)
  (.return ⟨`r⟩)
#guard selfClasses Compiler.LCNF.ImpureType.void .erased (.return ⟨`r⟩) == #[]
#guard selfClasses Compiler.LCNF.ImpureType.void (.fvar ⟨`x⟩) (.return ⟨`r⟩) == #["voidParameter"]
#guard selfClasses Compiler.LCNF.ImpureType.void .erased (.return ⟨`x⟩) == #["voidParameter"]
#guard selfClasses Compiler.LCNF.ImpureType.object (.fvar ⟨`x⟩) (.return ⟨`r⟩) == #[]

end CertiLeanTest.Header.BlockersSelf
