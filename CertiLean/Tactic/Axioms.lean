/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Elab.Command

/-!
# Asserting the axioms of declarations

`#assert_axioms c₁ … cₙ` fails unless every `cᵢ` exists and depends on no
axiom outside `propext`, `Classical.choice` and `Quot.sound`: it is a check
that fails on every other axiom. A clause `only [a₁, …, aₖ]` narrows the check
to some of these three and cannot widen it: naming any other constant is an
elaboration error. `#assert_axioms prefix P` checks every constant whose name
(with the private prefix removed) lies under `P`, internal ones too. `#assert_axioms named c₁ … cₙ`
checks as `#assert_axioms c₁ … cₙ` does and its report also gives the full name
that name resolution gave each `cᵢ`, so that a reader of the build log credits
the check to those declarations and not to the names as written (a namespace or
an `open` before the command can resolve a written name to another
declaration). The library's axiom audit (audit/Axioms.lean) runs `offenders`
on its list of targets; examples end with `#assert_axioms` on their top
theorems.

The check reads the types and proofs of all constants that a target reaches,
those of imported modules too (`Known.extend`). Lean's `collectAxioms` takes the
axioms of an imported constant from a table in the module's olean. In Lean
4.37.0 that table can miss some: an inductive type and its constructors name
each other, and while Lean reads a constructor, its entry is empty. When it then
finishes the type, it stores what it has so far. A later use of the type alone
gets that answer. The test `CertiLeanTest.Tactic.AxiomCycles` has such types.
Here constants that reach each other get their answer together, when all of
them are read. The answers for imported constants are kept for the process
(`imported`), so it reads each of them once.
-/

namespace CertiLean.Tactic.Axioms

open Lean Elab Command

/--
The axioms `#assert_axioms` accepts, `propext`, `Classical.choice` and
`Quot.sound`; the check fails on every other axiom. An `only` clause names a
sublist of these.
-/
def defaultAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants that a declaration names: those of its type and its value, the constructors of an inductive
type, and the inductive types of a recursor. A literal names none, as for `#print axioms`. -/
private def named (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++ match info with
    | .defnInfo { value, .. } | .thmInfo { value, .. } | .opaqueInfo { value, .. } =>
      value.getUsedConstants
    | .inductInfo { ctors, .. } => ctors.toArray
    | .recInfo { all, .. } => all.toArray
    | _ => #[]

/-- The answers of a search: `axioms` are the axioms that it met, and a constant with the entry `bits` in
`answers` depends on `axioms[i]` if and only if bit `i` of `bits` is set. -/
private structure Known where
  axioms : Array Name := #[]
  answers : NameMap Nat := {}

/-- The axioms of the answer `bits`, sorted by name. -/
private def Known.names (known : Known) (bits : Nat) : Array Name :=
  (known.axioms.zipIdx.filterMap fun (name, i) => if bits.testBit i then some name else none).qsort Name.lt

/-- A constant that a search has entered and not left: its place among the open constants, the constants that
it names, how many of them are read, the first open constant that it reaches so far, and its axioms so far. -/
private structure Visit where
  place : Nat
  named : Array Name
  read : Nat := 0
  first : Nat
  bits : Nat

/-- Find the axioms of `roots` and of every constant that they reach in the kernel's environment. The result has
the answers for the imported constants, those of `known` among them, and apart from them the answers for the
constants of the current file.

This is Tarjan's search for the strongly connected components of the graph of names. A constant stays open while
one that was open before it can still be reached from it. So constants that reach each other are closed
together, after all that they name is read, and get the same answer: no answer is used before it is complete,
whatever the cycles are. The search has a stack of its own (`path`), as a chain of names can be long. A name without a
declaration counts as an axiom. So does an imported declaration that shows only its type, which is so in a file with
`module`. -/
private def Known.extend (known : Known) (env : Environment) (roots : Array Name) : Known × NameMap Nat := Id.run do
  let kernel := env.checked.get
  let mut known := known
  let mut here : NameMap Nat := {}
  let mut opened : Array Name := #[]
  let mut places : NameMap Nat := {}
  let mut path : Array Visit := #[]
  for root in roots do
    let mut next? := if known.answers.contains root || here.contains root then none else some root
    repeat
      if let some name := next? then
        let info? := kernel.find? name
        let mut bits := 0
        if info?.all (·.isAxiom) then
          let i := (known.axioms.idxOf? name).getD known.axioms.size
          if i == known.axioms.size then known := { known with axioms := known.axioms.push name }
          bits := 1 <<< i
        places := places.insert name opened.size
        path := path.push { place := opened.size, named := (info?.map named).getD #[], first := opened.size, bits }
        opened := opened.push name
      let some visit := path.back? | break
      let mut read := visit.read
      let mut first := visit.first
      let mut bits := visit.bits
      next? := none
      while read < visit.named.size do
        let name := visit.named[read]!
        if let some more := known.answers.find? name then bits := bits ||| more
        else if let some more := here.find? name then bits := bits ||| more
        else if let some place := places.find? name then first := min first place
        else
          -- It is read again when this visit goes on: then it has an answer, or it is open and has told what it found.
          next? := some name
          break
        read := read + 1
      path := path.pop
      if next?.isSome then
        path := path.push { visit with read, first, bits }
      else if first == visit.place then
        for name in opened[visit.place:] do
          if (env.getModuleIdxFor? name).isSome then
            known := { known with answers := known.answers.insert name bits }
          else here := here.insert name bits
        opened := opened.shrink visit.place
      else
        path := path.modify (path.size - 1) fun above =>
          { above with first := min above.first first, bits := above.bits ||| bits }
  return (known, here)

/-- The answers for imported constants, kept for the process: for each array of modules that it has imported. They
hold for every environment with this very array, whatever its file adds. -/
private initialize imported : IO.Ref (List (Array ModuleData × Known)) ← IO.mkRef []

/-- The answer for each of `consts`, with the axioms that the answers number. A constant that the kernel has not
checked is an error. The search does not count toward the limit of heartbeats: which constants are left to read
depends on what the process has read before. -/
private def search (consts : Array Name) : CoreM (Known × Array Nat) := do
  let env ← getEnv
  let kernel := env.checked.get
  for name in consts do
    unless (kernel.find? name).isSome do throwError "axiom audit: no checked declaration {name}"
  let heartbeats ← IO.getNumHeartbeats
  let modules := env.header.moduleData
  let kept : List (Array ModuleData × Known) ← imported.get
  let same (entry : Array ModuleData × Known) : Bool := unsafe ptrEq entry.1 modules
  let known : Known := ((kept.find? same).map Prod.snd).getD {}
  let (known, here) := known.extend env consts
  imported.set ((modules, known) :: kept.filter (!same ·))
  IO.setNumHeartbeats heartbeats
  return (known, ← consts.mapM fun name => do
    let some bits := known.answers.find? name <|> here.find? name
      | throwError "axiom audit: no answer for {name}"
    return bits)

/-- All axioms that `name` depends on, sorted by name. In place of `collectAxioms`, which can miss some (see the
text of this module). -/
def of (name : Name) : CoreM (Array Name) := do
  let (known, answers) ← search #[name]
  return known.names answers[0]!

/-- Each of `consts` that depends on an axiom not in `within`, with those axioms, and the axioms used
by all of them, in first-seen order. A constant that the kernel has not checked is an error. -/
def audit (consts : Array Name) (within : List Name) :
    CoreM (Array (Name × Array Name) × Array Name) := do
  let (known, answers) ← search consts
  let mut others := 0
  for (name, i) in known.axioms.zipIdx do
    unless within.contains name do others := others ||| 1 <<< i
  let mut found := #[]
  let mut seen := 0
  let mut used := #[]
  for (name, bits) in consts.zip answers do
    unless bits &&& others == 0 do found := found.push (name, known.names (bits &&& others))
    unless bits ||| seen == seen do
      used := used ++ known.names (bits ^^^ (bits &&& seen))
      seen := seen ||| bits
  return (found, used)

/-- Each of `consts` that depends on an axiom not in `within`, with those axioms. -/
def offenders (consts : Array Name) (within : List Name) :
    CoreM (Array (Name × Array Name)) := do
  return (← audit consts within).1

/-- The constants whose name, without its private prefix, lies under `pre`: the private ones too, those that
Lean generated, and those with a name that Lean takes for an internal one, such as `f._aux`. A declaration
written by hand can have such a name. -/
def constantsUnder (env : Environment) (pre : Name) : Array Name :=
  env.constants.fold (init := #[]) fun acc name _ =>
    if pre.isPrefixOf (privateToUserName name) then acc.push name else acc

/--
Fail with every offender of `consts` against `within`, one per line with its
axioms; otherwise report how many declarations were checked.
-/
def assertAxioms (consts : Array Name) (within : List Name) : CommandElabM Unit := do
  let found ← liftCoreM (offenders consts within)
  unless found.isEmpty do
    throwError m!"#assert_axioms: axioms outside {within}{indentD
      (MessageData.joinSep (found.toList.map fun (name, axioms) =>
        m!"{name}: {axioms.toList}") Format.line)}"
  logInfo m!"#assert_axioms: checked {consts.size}, all within {within}"

/--
`assertAxioms consts within`, whose report on success also gives the full name
of each of `consts` in order:
`#assert_axioms: checked n, all within [a₁, …, aₖ]: [c₁, …, cₙ]`. The report is
one string, so the message printer never breaks it across lines.
-/
def assertAxiomsNamed (consts : Array Name) (within : List Name) : CommandElabM Unit := do
  unless (← liftCoreM (offenders consts within)).isEmpty do assertAxioms consts within
  logInfo s!"#assert_axioms: checked {consts.size}, all within {within}: {consts.toList}"

/--
The optional ` only [a₁, …, aₖ]` clause of `#assert_axioms`, which narrows the
check to `a₁, …, aₖ`, each one of `defaultAllowed`.
-/
syntax axiomsOnly := " only " "[" ident,* "]"

/--
The axioms a check accepts: `defaultAllowed` without a clause, or the names of
an `only` clause. A name of the clause that is not one of `defaultAllowed` is an
error, so a clause never widens the check.
-/
def acceptedAxioms (only? : Option (TSyntax ``axiomsOnly)) :
    CommandElabM (List Name) :=
  match only? with
  | some clause => match clause with
    | `(axiomsOnly| only [$names,*]) =>
        names.getElems.toList.mapM fun (name : Ident) => do
          let axiomName ← liftCoreM <| realizeGlobalConstNoOverload name
          unless defaultAllowed.contains axiomName do
            throwErrorAt name m!"#assert_axioms: {axiomName} is outside {defaultAllowed}"
          pure axiomName
    | _ => throwUnsupportedSyntax
  | none => pure defaultAllowed

/--
`#assert_axioms c₁ … cₙ` checks that every `cᵢ` exists and depends on no
axiom outside `propext`, `Classical.choice` and `Quot.sound`; the clause
`only [a₁, …, aₖ]` narrows the check to `a₁, …, aₖ`, which must be among those
three. The command fails, naming each
offending constant with its axioms, or a constant that does not exist; on
success it reports the number of constants checked. It adds no declaration.
-/
syntax (name := assertAxiomsCmd) "#assert_axioms " ident+ (axiomsOnly)? : command

/--
`#assert_axioms prefix P` checks, as `#assert_axioms` does, every constant
whose name, with the private prefix removed, lies under the namespace `P`, with
the private and internal ones. It fails when there is no such constant.
-/
syntax (name := assertAxiomsPrefix)
  "#assert_axioms " &"prefix " ident (axiomsOnly)? : command

/--
`#assert_axioms named c₁ … cₙ` checks as `#assert_axioms c₁ … cₙ` does; on
success its report also names the full name that name resolution gave each
`cᵢ`. Its priority makes `named` the clause, not the name of a constant.
-/
syntax (name := assertAxiomsNamedCmd) (priority := high)
  "#assert_axioms " &"named " ident+ (axiomsOnly)? : command

/-- Elaborates `#assert_axioms c₁ … cₙ`: resolves each name to one constant and runs `assertAxioms` on them with the
axioms of the `only` clause, or `defaultAllowed` without one. -/
@[command_elab assertAxiomsCmd]
def elabAssertAxioms : CommandElab := fun stx => do
  match stx with
  | `(#assert_axioms $names* $[$only?]?) =>
      let within ← acceptedAxioms only?
      let consts ← names.mapM fun (name : Ident) =>
        liftCoreM <| realizeGlobalConstNoOverload name
      assertAxioms consts within
  | _ => throwUnsupportedSyntax

/-- Elaborates `#assert_axioms named c₁ … cₙ`: resolves each name to one constant and runs `assertAxiomsNamed` on
them with the accepted axioms (`acceptedAxioms`). -/
@[command_elab assertAxiomsNamedCmd]
def elabAssertAxiomsNamed : CommandElab := fun stx => do
  match stx with
  | `(#assert_axioms named $names* $[$only?]?) =>
      let within ← acceptedAxioms only?
      let consts ← names.mapM fun (name : Ident) =>
        liftCoreM <| realizeGlobalConstNoOverload name
      assertAxiomsNamed consts within
  | _ => throwUnsupportedSyntax

/-- Elaborates `#assert_axioms prefix P`: runs `assertAxioms` with the accepted axioms (`acceptedAxioms`) on the
constants under `P` (`constantsUnder`), and fails when there is none. -/
@[command_elab assertAxiomsPrefix]
def elabAssertAxiomsPrefix : CommandElab := fun stx => do
  match stx with
  | `(#assert_axioms prefix $pre $[$only?]?) =>
      let within ← acceptedAxioms only?
      let consts := constantsUnder (← getEnv) pre.getId
      if consts.isEmpty then
        throwError "#assert_axioms: no constant under {pre.getId}"
      assertAxioms consts within
  | _ => throwUnsupportedSyntax

end CertiLean.Tactic.Axioms
