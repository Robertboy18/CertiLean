/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Counted.Route

/-!
# The functions of the closures in the closed terms of a module

A closed term that a module reads can hold closures of functions that the module does not have, as
an instance holds its methods. This module computes from a recording which functions these are, and
which module of the counted route has them:

* `originOf`: where the closed terms of a module come from: the static objects of the C file
  (`StaticInitial.plan`), the initializers in the order of their reads
  (`CountedRoute.initializationOrder`), and the functions of the closures that these can make. An
  initializer that applies a closure is an error, for the source model of these runs has no
  application, so there would be no such state;
* `completed`: the functions that a module gets beside `f` to certify the functions of these closures,
  until no other one is found or the route takes no further one;
* `further`: these functions when the certificate of `f` can have them at no cost for its claims. Then
  the claims of `f` over all worlds need no certificate of their own (`RouteEverywhere.addBeside`).

It computes data only and states no theorem.
-/

public meta section

namespace CertiLean.Tactic.Certify.RouteClosedTerms

open Lean Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- Where the closed terms of a module come from (`EndToEnd.ClosedTerms`). -/
structure Origin where
  /-- The static objects of the C file that they reach. -/
  tables : StaticInitial.Tables
  /-- The closed terms that are static objects, each with its C name. -/
  statics : Array (Name × String)
  /-- The modules of the initializers, each after those of the closed terms that it reads. -/
  cells : Array CountedRoute.CellModule
  /-- The functions of the closures that they can hold. -/
  held : List Name
  /-- Whether the check of the deletions of the initializers uses the facts from reads of scalar fields
  (`Runtime.declsInPlaceWith`). -/
  fieldReads : Bool

/-- The declarations of the modules of the initializers `cells`, each once. -/
def initializersOf (evaluation : Evaluation) (cells : Array CountedRoute.CellModule) :
    List (Decl .impure) :=
  CountedRoute.declarationsOf evaluation (cells.toList.flatMap (·.members)).eraseDups

/-- Where the closed terms come from that the definitions `members` of `evaluation` read, or why the
claim with these closed terms cannot be stated: a static object that the C file does not lay out, an
initializer that the counted route does not take, one that applies a closure, or one with a setter
or a deletion that the checks do not find exclusive. `CountedRoute.checkModule` has made this last
check for each module of an initializer on its own. -/
def originOf (recording : Recording) (evaluation : Evaluation) (members : List Nat) :
    Except String Origin := do
  let reads := CountedRoute.readsOf recording evaluation members
  let cells ← CountedRoute.initializationOrder recording evaluation reads fun _ => 0
  let bodies (cell : CountedRoute.CellModule) :=
    bodiesOf (CountedRoute.declarationsOf evaluation cell.members)
  if let some cell := cells.find? fun cell => CountedRoute.closureUse (bodies cell) == .applies then
    throw s!"the initializer of {cell.read.name} applies a closure"
  let some fieldReads := [false, true].find? fun fieldReads =>
      CertiLean.Runtime.declsInPlaceWith (.fields fieldReads) (initializersOf evaluation cells)
    | throw "an initializer stores a scalar field of an object, or deletes an object, that the checks \
        of its module do not find exclusive"
  let statics := CountedRoute.groundOf reads cells
  let tables ← StaticInitial.plan evaluation recording statics
  let built := cells.toList.flatMap fun cell => CountedRoute.partiallyApplied (bodies cell)
  let held := (tables.functions.map (·.2) ++ built).eraseDups
  return { tables, statics, cells, held, fieldReads }

/-- The functions that the module of the definition `f` and of the functions `roots` partially applies
and that the counted route cannot take with the functions that they call
(`CountedRoute.checkModule`). A module that leaves them out (`CountedRoute.membersOf`) builds
closures of functions that it does not certify, as it does for the functions of other C files. -/
def outsideOf (f : Name) (recording : Recording) (evaluation : Evaluation) (roots : List Name) :
    List Name :=
  let members := (evaluation.definitions.findIdx? (·.declaration.name == f)).toList.flatMap
    (CountedRoute.membersOf evaluation · roots)
  (members.flatMap (Module.papTargets evaluation)).eraseDups.filterMap fun j => do
    let definition ← evaluation.definitions[j]?
    let .code _ := definition.declaration.value | none
    let called := (Module.members? evaluation j true).getD [j]
    guard !(CountedRoute.checkModule recording evaluation called (applies := true)).isOk
    some definition.declaration.name

/-- The functions `roots` with those that the module of the definition `f` of `evaluation` gets too, so
that it has the functions of the closures that its closed terms can hold (`Origin.held`): with more
functions the module reads more closed terms, so this goes on until there is no other one. The module
is one that applies closures, and it leaves out the functions that it only partially applies and that
the counted route does not take (`outsideOf`). It also leaves out a function of a closure in a closed
term when the route does not take the module with it, when that module reads a closed term without an
origin (`originOf`), or when `accept` does not hold for the functions with it. The claims name what the
module leaves out, and a world has these functions from other certificates
(`EndToEnd.RouteFunction.Certifies`). An error, with the reason, when the route does not take the
module with `roots` alone or a closed term of it has no origin. -/
def completed (f : Name) (recording : Recording) (evaluation : Evaluation) (roots : List Name)
    (accept : List Name → Bool := fun _ => true) : Except String (List Name) := do
  let membersAt (roots : List Name) :=
    CountedRoute.candidate f recording evaluation roots (applies := true)
      (outside := outsideOf f recording evaluation roots)
  -- With a fixed recording and evaluation, `originOf` only uses the members through
  -- their ordered reads. Reuse the initial closure list when adding functions leaves
  -- these reads unchanged. A different order gets its own initialization plan.
  let key (members : List Nat) :=
    let reads := CountedRoute.readsOf recording evaluation members
    (reads.statics, reads.cells.map fun r => (r.name, r.cName, r.initName, r.typeName))
  let missingFrom (members : List Nat) (held : List Name) :=
    let declarations := CountedRoute.declarationsOf evaluation members
    held.filter fun name => !declarations.any (·.name == name)
  let first ← membersAt roots
  let held := (← originOf recording evaluation first).held
  let missing := missingFrom first held
  if missing.isEmpty then return roots
  let initial := key first
  let missingAt (roots : List Name) : Except String (List Name) := do
    let members ← membersAt roots
    if key members == initial then return missingFrom members held
    return missingFrom members (← originOf recording evaluation members).held
  let mut roots := roots
  let mut missing := missing
  let mut left : List Name := []
  -- All that are missing go in together, and one at a time after the first time that they cannot.
  let mut single := false
  for _ in [:recording.internalized.declarations.size + 1] do
    let names := missing.filter (!left.contains ·)
    let names := if single then names.take 1 else names
    if names.isEmpty then break
    let next := roots ++ names
    if accept next then
      if let .ok others := missingAt next then
        roots := next
        missing := others
        continue
    if names.length == 1 then left := names ++ left
    single := true
  return roots

/-- The functions of the closures in the closed terms of `f` (`completed`) that its module does not
have, when it applies closures, and with which its claims ask the same of a caller: the tie has the
same switches, the tables of standard externs are there or not as before, a `cases` with a default arm
bounds the tags or not as before, and the module reads no other closed term. With them the claims of
`f` over all worlds, which come from the same certificate (`RouteEverywhere.addBeside`), do not ask
that a world has these functions. -/
def further (f : Name) (recording : Recording) : List Name := Option.getD (dflt := []) do
  let evaluation ← (evaluate Config.lp64InlineClosure recording).toOption
  let module (roots : List Name) :=
    (CountedRoute.candidate f recording evaluation roots).toOption
  let members ← module []
  guard (CountedRoute.closureUse (bodiesOf (CountedRoute.declarationsOf evaluation members)) ==
    .applies)
  let switches (members : List Nat) :=
    let declarations := CountedRoute.declarationsOf evaluation members
    let bodies := bodiesOf declarations
    (CountedRoute.needsOf evaluation bodies, CountedRoute.takesTables bodies,
      CountedRoute.takesDefaults declarations)
  let terms (members : List Nat) :=
    let reads := CountedRoute.readsOf recording evaluation members
    reads.statics.toList.map (·.1) ++ reads.cells.map (·.name)
  (completed f recording evaluation [] fun roots => (module roots).any fun larger =>
    switches members == switches larger && (terms larger).all (terms members).contains).toOption

end CertiLean.Tactic.Certify.RouteClosedTerms
