/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Elab.Command

public import Lean.Elab.Command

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
(`imported`). A module may see only the type of a theorem. In that case `Bodies.load`
reads the proof from its compiled module for the audit, without adding declarations to
the client's environment. If a body is unavailable the audit rejects the dependency.

For a decision requiring only the default bound, `standardOnly` can check all roots
together. It caches successful checks on imports only. A rejection still uses the
exact dependency sets to name the offending declarations.
-/

public meta section

namespace CertiLean.Tactic.Axioms

open Lean Elab Command

/--
The axioms `#assert_axioms` accepts, `propext`, `Classical.choice` and
`Quot.sound`; the check fails on every other axiom. An `only` clause names a
sublist of these.
-/
def defaultAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Dependencies outside a declaration's type and value. An inductive names its constructors,
and a recursor names the inductives of its family. -/
private def family (info : ConstantInfo) : List Name :=
  match info with
  | .inductInfo { ctors, .. } => ctors
  | .recInfo { all, .. } => all
  | _ => []

/-- The constants of a declaration, including its proof or opaque body. As for
`#print axioms`, a literal names none. -/
private def named (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++ match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstants
    | none => (family info).toArray

/-- Extra data for a client that uses Lean's module system. Lean represents imported
theorems by axioms of the same type in the public part of an olean. Keep their bodies
separate from the elaborator's environment. -/
private structure Bodies where
  files : Array (Option System.FilePath) := #[]
  nextRegion : Nat := 0
  read : NameSet := {}
  byModule : NameMap (ConstTrie ConstantInfo) := {}
  loaded : List (ConstTrie ConstantInfo) := []

/-- Locate an import using Lean's module index. Lean 4.37 records the module
parts in import order, followed by IR. The public part of each data import
precedes its optional server and private parts. An IR-only import consumes
no module part. Stop at an unexpected path, leaving the body unavailable.

Most short proofs need only early imports. Cache the prefix through `idx` and
resume from the next region on a later lookup. `Bodies.load` still checks the
published declarations against the module in the kernel environment. -/
private def Bodies.indexThrough (s : Bodies) (env : Environment) (idx : ModuleIdx) : Bodies := Id.run do
  if idx.toNat < s.files.size then return s
  let header := env.checked.get.header
  let mut paths := s.files
  let mut next := s.nextRegion
  for i in [paths.size:idx.toNat + 1] do
    let some mod := header.modules[i]? | break
    unless mod.hasData do
      paths := paths.push none
      continue
    while header.regions[next]?.any (fun region =>
        region.filePath.toString.endsWith ".olean.server" ||
        region.filePath.toString.endsWith ".olean.private") do
      next := next + 1
    let some region := header.regions[next]? | break
    unless region.filePath.extension == some "olean" do break
    paths := paths.push (some region.filePath)
    next := next + 1
  return { s with files := paths, nextRegion := next }

/-- Load the matching private part once, only when a hidden proof is reached. An incomplete
installation leaves the axiom visible to the audit. No environment extensions are run. -/
private def Bodies.load (s : Bodies) (env : Environment) (idx : ModuleIdx) : IO Bodies := do
  let mod := env.header.moduleNames[idx]!
  if s.read.contains mod then return s
  let s := if env.header.modules[idx]!.hasData then s.indexThrough env idx else s
  let s := { s with read := s.read.insert mod }
  -- Some proof dependencies are IR-only imports in a module. Lean still records
  -- the owning module, but does not put its declarations in the kernel environment.
  let path ← if env.header.modules[idx]!.hasData then
      let some (some path) := s.files[idx.toNat]? | return s
      pure path
    else findOLean mod
  let files := #[path, path.addExtension "server", path.addExtension "private"]
  unless ← files.allM (·.pathExists) do return s
  let parts ← readModuleDataParts files
  let some (pub, _) := parts[0]? | return s
  let some (full, _) := parts[2]? | return s
  let some actual := env.header.moduleData[idx]? | return s
  unless pub.isModule do return s
  if env.header.modules[idx]!.hasData && pub.constNames != actual.constNames then return s
  -- The private olean already indexes every declaration. Keep its tree intact.
  -- Names without a public index are looked up in load order, newest first.
  let tree := match full.constTrie? with
    | some tree => tree
    | none => ConstTrie.ofArrays full.constNames full.constants
  return { s with byModule := s.byModule.insert mod tree, loaded := tree :: s.loaded }

/-- A generated lemma can refer to a private helper that has no public index. Look up the
owner from the private prefix, restricting recovery to modules already imported. -/
private def privateOwner? (env : Environment) (name : Name) : Option ModuleIdx := do
  let .num owner 0 ← privatePrefix? name | none
  env.getModuleIdx? (owner.replacePrefix privateHeader .anonymous)

/-- Follow an import without consulting the file's declarations. Replace a stub only at its
own module, name, universe parameters and type. Private dependencies are reachable only from
a loaded body. -/
private def declaration? (env : Environment) (name : Name) :
    StateRefT Bodies IO (Option ConstantInfo) := do
  let info := env.checked.get.constants.map₁.findConstCached? name
  if info.any (!·.isAxiom) || defaultAllowed.contains name then
    return info
  let idx ← if let some idx := env.getModuleIdxFor? name then
      pure idx
    else
      if info.isSome then return info
      if let some decl := (← get).loaded.findSome? (·.find? name) then
        if decl.name == name then return some decl
      let some idx := privateOwner? env name | return none
      pure idx
  if env.header.modules[idx]!.importAll then return info
  let s ← (← get).load env idx
  set s
  -- Different modules may generate a lemma with the same name. Consult only
  -- the private part of the module that owns the declaration in this environment.
  let some tree := s.byModule.find? env.header.moduleNames[idx]! | return info
  let some full := tree.find? name | return info
  unless full.name == name do return info
  if let some stub := info then
    unless stub.levelParams == full.levelParams && stub.type == full.type do return info
  return some full

/-- Only declarations in the kernel's import table have stable answers across
elaboration branches. A module index alone can also refer to compiler output. -/
private def importedDecl (kernel : Kernel.Environment) (name : Name) : Bool :=
  (kernel.constants.map₁.findConstCached? name).isSome

/-- Follow declarations of this file up to their first imported dependencies. Record
whether all local axioms are within the standard bound. In a module the file can declare
a name also used by a hidden dependency of an import. The two have separate searches. -/
private def directImports (kernel : Kernel.Environment) (roots : Array Name) :
    Array Name × Bool := Id.run do
  let mut imports := #[]
  let mut standard := true
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some decl := kernel.constants.map₂.find? name
      | imports := imports.push name
        continue
    if decl.isAxiom && !defaultAllowed.contains name then standard := false
    todo := todo ++ named decl
  return (imports, standard)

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
declaration, or an imported declaration whose body cannot be recovered, counts as an axiom. -/
private def Known.extend (known : Known) (env : Environment) (roots : Array Name) (importsOnly : Bool) :
    StateRefT Bodies IO (Known × NameMap Nat) := do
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
        let info? ← if importsOnly then declaration? env name
          else pure (kernel.find? name)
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
          if importedDecl kernel name then
            known := { known with answers := known.answers.insert name bits }
          else here := here.insert name bits
        opened := opened.shrink visit.place
      else
        path := path.modify (path.size - 1) fun above =>
          { above with first := min above.first first, bits := above.bits ||| bits }
  return (known, here)

/-- Shared across environments with the same imports. Only the exact search computes sets
of axioms for individual declarations. A check of a union records just the names that passed.
Both use the same copies of hidden proof bodies. -/
private structure Imports where
  known : Known := {}
  standard : NameSet := {}
  bodies : Bodies := {}

private initialize imported : IO.Ref (List (Array ModuleData × Imports)) ← IO.mkRef []

/-- A traversal can reuse the answers for this very array of modules. The file's own
declarations are never cached. Its budget must be independent of earlier traversals. -/
private def withImports (env : Environment) (f : Imports → IO (α × Imports)) : CoreM α := do
  let before ← IO.getNumHeartbeats
  let modules := env.header.moduleData
  let same (entry : Array ModuleData × Imports) : Bool := unsafe ptrEq entry.1 modules
  let cache := (((← imported.get).find? same).map Prod.snd).getD {}
  try
    let (a, cache) ← f cache
    imported.modify fun saved => (modules, cache) :: saved.filter (!same ·)
    return a
  finally IO.setNumHeartbeats before

/-- Roots must be visible to the kernel. Hidden declarations may be reached only as
dependencies of a visible root. -/
private def requireChecked (env : Environment) (consts : Array Name) : CoreM Unit := do
  let kernel := env.checked.get
  for name in consts do
    unless (kernel.find? name).isSome do throwError "axiom audit: no checked declaration {name}"

/-- The answer for each of `consts`, with the axioms that the answers number. A constant that the kernel has not
checked is an error. The search does not count toward the limit of heartbeats: which constants are left to read
depends on what the process has read before. -/
private def search (consts : Array Name) : CoreM (Known × Array Nat) := do
  let env ← getEnv
  requireChecked env consts
  let (known, here) ← withImports env fun cache => do
    -- Imported declarations cannot depend on this file. Solve their components first,
    -- retaining only answers for names visible to the kernel. The remaining components
    -- are local, so a namesake in a hidden proof cannot answer a query about this file.
    let (known, bodies) ← if env.header.isModule then do
        let (roots, _) := directImports env.checked.get consts
        let ((known, _), bodies) ← (cache.known.extend env roots true).run cache.bodies
        pure (known, bodies)
      else pure (cache.known, cache.bodies)
    let ((known, here), bodies) ← (known.extend env consts false).run bodies
    return ((known, here), { cache with known, bodies })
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

/-- Check the union of the dependencies of `consts`. For each group of declarations,
`Expr.getUsedConstants` visits shared subterms only once and returns each name only once.
The binders of `block` just group the same types and values that `named` reads separately.
The block is never elaborated or added to the environment. Limiting its size bounds the
extra depth of the traversal.

An edge back into a cycle adds no work. A failure records no new answers and the full
audit reports exactly which root reaches each axiom. -/
private def checkStandard (env : Environment) (consts : Array Name) (known : NameSet) :
    StateRefT Bodies IO (Option NameSet) := do
  let kernel := env.checked.get
  let mut known := known
  let mut here : NameSet := {}
  let (roots, ok) := if env.header.isModule then directImports kernel consts else (consts, true)
  unless ok do return none
  let mut todo := roots
  while !todo.isEmpty do
    let mut next := #[]
    let mut block := mkSort Level.zero
    let mut size := 0
    for n in todo do
      if known.contains n || here.contains n then continue
      let info? ← if env.header.isModule then declaration? env n else pure (kernel.find? n)
      let some decl := info? | return none
      if decl.isAxiom && !defaultAllowed.contains n then return none
      if importedDecl kernel n then known := known.insert n
      else here := here.insert n
      match decl.value? (allowOpaque := true) with
      | some value => block := mkLet .anonymous decl.type value block
      | none =>
        block := mkForall .anonymous .default decl.type block
        next := next ++ (family decl).toArray
      size := size + 1
      if size == 256 then
        next := next ++ block.getUsedConstants
        block := mkSort Level.zero
        size := 0
    todo := if size == 0 then next else next ++ block.getUsedConstants
  return some known

/-- Check the union of the dependencies when the exact set of axioms is immaterial.
In a module, recover hidden bodies as in `search`. On failure let the exact search
revisit the roots, in the same order as `#assert_axioms`. -/
def standardOnly (consts : Array Name) : CoreM Bool := do
  let env ← getEnv
  if env.header.isModule then requireChecked env consts
  let ok ← withImports env fun cache => do
    let (result, bodies) ← (checkStandard env consts cache.standard).run cache.bodies
    let some standard := result | return (false, cache)
    return (true, { cache with bodies, standard })
  if !ok && env.header.isModule then
    return (← offenders consts defaultAllowed).isEmpty
  return ok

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
