/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide.Link

/-!
# Linking a function whose module keeps its closed terms private

`Std.DTreeMap.Internal.Impl.Const.get!._redArg` panics with a message that its module,
`Std.Data.DTreeMap.Internal.Queries`, builds from closed terms: two of its own and two of
`Std.DTreeMap.Internal.Impl.get!._redArg` (the module name and the message text, which the two
functions share). The module is a module of the module system and keeps these closed terms
private, so an environment that imports it at the exported level cannot call them, and a
compilation of the function there would extract them again, with other variables than the stored
declarations. `Tactic.Decide.linkCallee` with closed terms links them first, from the
declarations that the module stores at the private level, each after the closed terms that it
reads, and then the function, whose compilation reads them by name, as in its module's IR.
`Tactic.Decide.unlinkCallees` removes them again, from the environment and from the closed-term
cache, whose map, names and history are restored to those before linking, with the entries that
other work inserted after linking. The test links the function with the stored declarations of
the private level into the environment of the exported level and checks both steps: the closed
terms linked and read, that every expression of the cache's history has a binding after linking
and after unlinking (the replay of `Lean.closedTermCacheExt` looks each one up with `find!`), that
the cache after unlinking is the cache before linking (history in order, bindings and names), and
that the replay of the unlinking onto the cache before linking gives its bindings. It does so once
with the cache of that environment, once with the expression of the first closed term bound to
another name before linking, once with two unrelated expressions inserted after linking, which
unlinking keeps in their order, and once with two functions linked one after the other (the second
reads closed terms of the first's module text), with two unrelated expressions inserted after each
link, unlinked together.

The last tests are about the names that `Tactic.Decide.storedClosedTerms` follows: a closed term of
a scalar type that a function reads only through a boxed constant (`f._boxed_const_<n>`), and the
closed terms of a function whose name has macro scopes, which stay at the end of the name of the
closed term. A closed term that is not found is extracted again under other variables, and the link
is refused.
-/

namespace CertiLean.Tactic.DecideTests.LinkedClosedTerms

open Lean

/-- Whether every expression of the history of `cache` has a binding, so that the replay of
`Lean.closedTermCacheExt` (`newState.map.find! e` for each new entry `e`) does not panic. -/
def historyBound (cache : ClosedTermCache) : Bool :=
  cache.revExprs.all cache.map.contains

/-- Whether `cache` is `expected`: the same history, the same bindings and the same names. -/
def sameCache (cache expected : ClosedTermCache) : Bool :=
  cache.revExprs == expected.revExprs &&
    cache.map.toList.length == expected.map.toList.length &&
    expected.map.toList.all (fun (e, n) => cache.map.find? e == some n) &&
    cache.constNames.toList == expected.constNames.toList

/-- Whether `cache` has the bindings and names of `expected`, in any order of history. -/
def sameBindings (cache expected : ClosedTermCache) : Bool :=
  cache.map.toList.length == expected.map.toList.length &&
    expected.map.toList.all (fun (e, n) => cache.map.find? e == some n) &&
    cache.constNames.toList == expected.constNames.toList

/-- The `i`-th expression that no closed term of the test has, with the name that it is bound to. -/
def unrelatedEntry (i : Nat) : Expr × Name :=
  (mkNatLit (271828 + i), .num `CertiLean.Tactic.DecideTests.LinkedClosedTerms.unrelated i)

/-- `env` with the unrelated entries `i` for `start ≤ i < start + count` inserted in that order. -/
def insertUnrelated (env : Environment) (start count : Nat) : Environment :=
  (List.range count).foldl (init := env) fun env i =>
    cacheClosedTermName env (unrelatedEntry (start + i)).1 (unrelatedEntry (start + i)).2

/-- Links the functions `gs` one after the other from the declarations of the module `m`
(`Std.Data.DTreeMap.Internal.Queries`) at the private level into the environment that imports it at
the exported level, and reports for each the linked declarations and the closed terms that its
linked IR reads, the history of the closed-term cache after linking, and what is left after
unlinking them all: of the declarations, of the bindings of the cache for the linked expressions,
and of the cache itself, which must be the cache before linking with the `unrelated` entries
inserted after each link (`unrelatedEntry`), in their order, also through the replay of
`Lean.closedTermCacheExt` (whose history order differs). With `prior`, the expression of the first
closed term of the first function that the environment cannot call is bound to the name `prior`
in the cache before linking. -/
def linkPrivate (gs : Array Name) (prior : Option Name := none) (unrelated := 0)
    (m := `Std.Data.DTreeMap.Internal.Queries) : IO Unit := do
  let imports := #[{ module := m : Import }]
  let exported ← importModules imports {} (level := .exported)
  let source ← importModules imports {} (level := .private)
  let exported := Id.run do
    let some prior := prior | return exported
    let some g := gs[0]? | return exported
    let some c := (Tactic.Decide.storedClosedTerms source g).find?
        (!Tactic.Decide.callable exported ·) | return exported
    let some code := Tactic.Decide.storedClosedCode? source c | return exported
    return cacheClosedTermName exported code.toExpr prior
  let context : Core.Context := { fileName := "", fileMap := default }
  let mut env := exported
  let mut links : Array Tactic.Decide.Linked := #[]
  for g in gs do
    let (result, state) ←
      (Tactic.Decide.linkCallee g (some source) (closedTerms := true)).toIO context { env }
    let linked ← match result with
      | .ok linked => pure linked
      | .error reason => IO.println s!"{g} is not linked: {reason}"; return
    env := state.env
    -- The local IR declarations: the environment also has the exported IR of `g`.
    let reads := match (IR.declMapExt.getState env).find? g with
      | some (.fdecl (body := body) ..) =>
          (Tactic.Decide.irConstants body).filter Tactic.Decide.closedTermForm
      | _ => #[]
    IO.println s!"linked closed terms: {linked.closedTerms.size}"
    IO.println s!"reads: {reads}"
    IO.println s!"every read closed term is linked and cached: {reads.all fun c =>
      linked.declarations.contains c && isClosedTermName env c &&
        ((Compiler.LCNF.monoExt.getState env).find? c).isSome}"
    IO.println s!"every history entry is bound after linking: \
      {historyBound (closedTermCacheExt.getState env)}"
    env := insertUnrelated env (links.size * unrelated) unrelated
    links := links.push linked
  let (_, state) ← (Tactic.Decide.unlinkCallees links).toIO context { env }
  let declarations := links.foldl (· ++ ·.declarations) #[]
  IO.println s!"left after unlinking: {declarations.filter fun name =>
    isClosedTermName state.env name ||
      ((Compiler.LCNF.monoExt.getState state.env).find? name).isSome ||
      ((IR.declMapExt.getState state.env).find? name).isSome}"
  IO.println s!"bound in the cache after unlinking: {(links.foldl (· ++ ·.closedTerms) #[]).filterMap
    (getClosedTermName? state.env ·)}"
  let before := closedTermCacheExt.getState exported
  let expected := closedTermCacheExt.getState (insertUnrelated exported 0 (gs.size * unrelated))
  let after := closedTermCacheExt.getState state.env
  IO.println s!"every history entry is bound after unlinking: {historyBound after}"
  IO.println s!"the cache after unlinking is the cache before linking: {sameCache after expected}"
  let some replay := closedTermCacheExt.replay? | IO.println "no replay"
  IO.println s!"the replay of the unlinking onto the cache before linking gives its bindings: \
    {sameBindings (replay before after [] before) expected}"

/--
info: linked closed terms: 4
reads: #[Std.DTreeMap.Internal.Impl.Const.get!._redArg._closed_1]
every read closed term is linked and cached: true
every history entry is bound after linking: true
left after unlinking: #[]
bound in the cache after unlinking: #[]
every history entry is bound after unlinking: true
the cache after unlinking is the cache before linking: true
the replay of the unlinking onto the cache before linking gives its bindings: true
-/
#guard_msgs in
#eval linkPrivate #[`Std.DTreeMap.Internal.Impl.Const.get!._redArg]

/--
info: linked closed terms: 4
reads: #[Std.DTreeMap.Internal.Impl.Const.get!._redArg._closed_1]
every read closed term is linked and cached: true
every history entry is bound after linking: true
left after unlinking: #[]
bound in the cache after unlinking: #[CertiLean.Tactic.DecideTests.LinkedClosedTerms.prior]
every history entry is bound after unlinking: true
the cache after unlinking is the cache before linking: true
the replay of the unlinking onto the cache before linking gives its bindings: true
-/
#guard_msgs in
#eval linkPrivate #[`Std.DTreeMap.Internal.Impl.Const.get!._redArg]
  (prior := `CertiLean.Tactic.DecideTests.LinkedClosedTerms.prior)

/--
info: linked closed terms: 4
reads: #[Std.DTreeMap.Internal.Impl.Const.get!._redArg._closed_1]
every read closed term is linked and cached: true
every history entry is bound after linking: true
left after unlinking: #[]
bound in the cache after unlinking: #[]
every history entry is bound after unlinking: true
the cache after unlinking is the cache before linking: true
the replay of the unlinking onto the cache before linking gives its bindings: true
-/
#guard_msgs in
#eval linkPrivate #[`Std.DTreeMap.Internal.Impl.Const.get!._redArg] (unrelated := 2)

/--
info: linked closed terms: 4
reads: #[Std.DTreeMap.Internal.Impl.Const.get!._redArg._closed_1]
every read closed term is linked and cached: true
every history entry is bound after linking: true
linked closed terms: 2
reads: #[Std.DTreeMap.Internal.Impl.get!._redArg._closed_3]
every read closed term is linked and cached: true
every history entry is bound after linking: true
left after unlinking: #[]
bound in the cache after unlinking: #[]
every history entry is bound after unlinking: true
the cache after unlinking is the cache before linking: true
the replay of the unlinking onto the cache before linking gives its bindings: true
-/
#guard_msgs in
#eval linkPrivate #[`Std.DTreeMap.Internal.Impl.Const.get!._redArg,
  `Std.DTreeMap.Internal.Impl.get!._redArg] (unrelated := 2)

/-- The closed terms that the stored IR of `c` reads itself or through a boxed constant. -/
def directReads (env : Environment) (c : Name) : Array Name :=
  let constants (c : Name) : Array Name := match IR.findEnvDecl env c with
    | some (.fdecl (body := body) ..) => Tactic.Decide.irConstants body
    | _ => #[]
  (constants c).flatMap fun n =>
    if Tactic.Decide.boxedConstantForm n then
      (constants n).filter Tactic.Decide.closedTermForm
    else if Tactic.Decide.closedTermForm n then #[n] else #[]

/-- The number of closed terms that `g` of the module `m` reads, directly or through others, and
whether each one is there once and after all those that it reads (`directReads`). -/
def closedTermOrder (m g : Name) : IO (Nat × Bool) := do
  let env ← importModules #[{ module := m }] {} (level := .private)
  let terms := Tactic.Decide.storedClosedTerms env g
  let mut before : NameSet := {}
  for c in terms do
    if before.contains c || !(directReads env c).all before.contains then
      return (terms.size, false)
    before := before.insert c
  return (terms.size, (directReads env g).all before.contains)

-- A chain of any length is found whole: `Std.Time.parseModifier` reads 143 closed terms.
/-- info: (143, true) -/
#guard_msgs in
#eval closedTermOrder `Std.Time.Format.Modifier `Std.Time.parseModifier

-- The 23 elements of this array literal are closed terms of type `Float`. The array reads each one
-- through a boxed constant (`f._closed_23._boxed_const_<n>`) and in no other way.
/-- info: (24, true) -/
#guard_msgs in
#eval closedTermOrder `Init.Data.OfScientific `Float.exactlyRepresentablePowersOfTen

/-- The functions of the module `m` whose name is `f` without macro scopes. -/
def withScopes (env : Environment) (m f : Name) : Array Name :=
  match env.getModuleIdx? m with
  | some index => (Compiler.LCNF.monoExt.getModuleEntries env index).filterMap fun decl =>
      if decl.name != f && decl.name.eraseMacroScopes == f then some decl.name else none
  | none => #[]

/-- Links each function of the module `m` that is `f` up to macro scopes from its stored
declaration at the private level into the environment that imports `m` at the exported level: the
number of functions, of those with a closed term, and the reasons for those that are not linked. -/
def linkScoped (m f : Name) : IO (Nat × Nat × Array String) := do
  let exported ← importModules #[{ module := m }] {} (level := .exported)
  let source ← importModules #[{ module := m }] {} (level := .private)
  let context : Core.Context := { fileName := "", fileMap := default }
  let functions := withScopes source m f
  let mut refused := #[]
  for g in functions do
    let (result, _) ← (Tactic.Decide.linkCallee g (some source) (closedTerms := true)).toIO context
      { env := exported }
    if let .error reason := result then refused := refused.push reason
  return (functions.size,
    (functions.filter fun g => !(Tactic.Decide.storedClosedTerms source g).isEmpty).size, refused)

-- The name of a closed term keeps the macro scopes of its function at the end, after `_closed_<n>`.
/-- info: true -/
#guard_msgs in
#eval Tactic.Decide.closedTermForm
  (addMacroScope `Main `f 1 ++ (`_closed).appendIndexAfter 3)

-- `declare_simp_like_tactic` declares three functions `expandSimp`, whose names have macro scopes.
/-- info: (3, 3, #[]) -/
#guard_msgs in
#eval linkScoped `Init.Meta `Lean.Parser.Tactic.expandSimp

-- The table that `Float.ofScientific` reads is linked with all its closed terms.
/--
info: linked closed terms: 24
reads: #[Float.exactlyRepresentablePowersOfTen._closed_23]
every read closed term is linked and cached: true
every history entry is bound after linking: true
left after unlinking: #[]
bound in the cache after unlinking: #[]
every history entry is bound after unlinking: true
the cache after unlinking is the cache before linking: true
the replay of the unlinking onto the cache before linking gives its bindings: true
-/
#guard_msgs in
#eval linkPrivate #[`Float.exactlyRepresentablePowersOfTen] (m := `Init.Data.OfScientific)

end CertiLean.Tactic.DecideTests.LinkedClosedTerms
