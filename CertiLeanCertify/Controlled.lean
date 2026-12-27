/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLeanCertify.CompilerData
public meta import Lean.Compiler.CSimpAttr
public meta import Lean.Elab.ComputedFields

public import CertiLeanCertify.Builtin
public import CertiLeanCertify.CompilerData
public import Lean.Elab.ComputedFields

/-!
# The controlled compilation

certify accepts compiler data only from its own compilation of the module. `compileControlled`
compiles again, in order, the
declarations that each call of Lean's compiler of the module received, with Lean's compiler of
certify's binary and its built-in passes and constant folders (`builtinCompile`), in the
environment after the module's last command, whose constants and attributes are the module's final
ones, with the compiler data of the module's imports alone (`withImportedCompilerData`); each call
keeps of the final `@[csimp]` entries, reducibility statuses and specialization tags, and of the
entries of this compilation's caches, those that the environment where the module's call began had
(`callEnvironment`). The data of each declaration it compiles is computed from the final
definitions, from the compiler data of the imports and from the data that this compilation
computed for the declarations it compiled before; data that the module wrote, or that a
compilation in another environment or of other definitions computed, is not read.

certify records each function of the module in the environment after this compilation, and
certifies a function only when the module's impure LCNF declarations of its recording are those of
this compilation (`moduleDifference?`); the bridge then compares the rest of the recording,
the real emitter's C included, with the module's. Each name under which this compilation stores a
declaration gets the call it comes from (`Origin`), by which certify tells the compilation of a
definition from a declaration that Lean's compiler generated under the name of a constant
(`Provenance.rejection?`).
-/

public meta section

namespace CertiLeanCertify

open Lean

/-- A call of Lean's compiler that a module made through `Lean.compileDeclsRef` while certify
elaborated it, as `compileControlled` compiles it again. -/
structure RecordedCall where
  /-- The declarations the call received. -/
  received : Array Name
  /-- The options the call received. -/
  options : Options
  /-- The context where the call began. -/
  context : Core.Context
  /-- The state where the call began, of which `compileControlled` replaces the environment, the
  cache and the messages. -/
  state : Core.State

/--
Where the impure LCNF declaration that certify's compilation of a module leaves under a name comes
from: the last call of Lean's compiler of that compilation that stored a declaration under the
name, as the order of the declarations that the compiler stores at the end of each call records it
(`Lean.Compiler.LCNF.declOrderExt`, `Lean.Compiler.LCNF.recordFinalImpureDecl`).
-/
structure Origin where
  /-- The declarations that the call received. -/
  received : Array Name
  /-- The number of declarations that the call stored under the name. -/
  stores : Nat
  /-- Whether the call received the declaration under the name, in LCNF (`f` for
  `f._unsafe_rec`), generated code for it (`Lean.Compiler.LCNF.shouldGenerateCode`, false for a
  `@[macro_inline]` definition, among others) and stored one declaration under the name, which is
  then the compilation of that declaration's definition. Otherwise the declaration is one that
  Lean's compiler generated while compiling the declarations it received and named after one of
  them, whatever constant has that name, as `Lean.Compiler.LCNF.Decl.reduceArity` names the
  declaration with the used parameters of `f` `f._redArg`, or one of several declarations that the
  call stored under the name. -/
  own : Bool
  /-- The declarations that each earlier call that stored a declaration under the name received,
  in order. -/
  replaced : Array (Array Name) := #[]

/--
The `@[csimp]` entries under which certify's compilation of a module whose environment after its
last command is `final` compiles a recorded call of Lean's compiler that began in the environment
`call`: the entries of `final` that `call` has too, the same theorem replacing the same constant.
Lean's compiler applies an entry only in the calls that begin after the command that adds it
(`Lean.Compiler.CSimp.replaceConstant?`): a definition compiled before `@[csimp] foldl_eq_foldlTR`
calls `foldl`, not `foldlTR`. With them, the theorems of those entries.
-/
def csimpAtCall (final call : Environment) : Compiler.CSimp.State × Array Name :=
  let entries := Compiler.CSimp.ext.getState final
  let inCall := (Compiler.CSimp.ext.getState call).map
  let kept (entry : Compiler.CSimp.Entry) : Bool := match inCall.find? entry.fromDeclName with
    | some other => other.toDeclName == entry.toDeclName && other.thmName == entry.thmName
    | none => false
  let (applied, dropped) := entries.map.fold (fun (applied, dropped) _ entry =>
    if kept entry then (applied.push entry.thmName, dropped) else (applied, dropped + 1)) (#[], 0)
  if dropped == 0 then (entries, applied) else
    let map := { entries.map with
      map₁ := entries.map.map₁.filter fun _ entry => kept entry
      map₂ := entries.map.map₂.foldl (fun map name entry =>
        if kept entry then map else map.erase name) entries.map.map₂ }
    ({ entries with map }, applied)

/--
The final reducibility statuses that a recorded call may have seen differently. An explicit
reset to the default counts too. `callEnvironment` separately checks the call's local overrides:
a section containing one may already have ended by the time the module finishes.
-/
def reducibilityStatuses (final : Environment) : Array (Name × ReducibilityStatus) :=
  let localExtra := (reducibilityExtraExt.getState final).map₂
  let statuses := final.constants.map₂.foldl (init := #[]) fun statuses name _ =>
    let status := getReducibilityStatusCore final name
    if status != .semireducible || localExtra.contains name ||
        (reducibilityCoreExt.getState (asyncDecl := name) final).contains name then
      statuses.push (name, status)
    else statuses
  localExtra.foldl (init := statuses) fun statuses name status =>
    if (final.getModuleIdxFor? name).isSome then statuses.push (name, status) else statuses

/--
Whether `@[implemented_by implementation]` on `name` is an entry that the setup of a computed field
(`Lean.Elab.ComputedFields`) gives in the environment `env`: `implementation` is
`name ++ _override`, the prefix `T` of `name` is an inductive type of which a declaration `T.f`
carries `@[computed_field]` (an attribute that only the elaboration of the `with` block of an
inductive type sets), `T._impl` is an inductive type, and `name` is `T.casesOn`, a constructor of
`T` or a declaration with `@[computed_field]`. The names alone do not decide it: a module may
declare `N._impl` and `N.f._override` itself.
-/
def computedFieldOverride (env : Environment) (name implementation : Name) : Bool :=
  let type := name.getPrefix
  let computed := Elab.ComputedFields.computedFieldAttr
  let field (candidate : Name) : Bool := candidate.getPrefix == type
  let fields : Bool := match env.getModuleIdxFor? type with
    | some module => (computed.ext.getModuleEntries env module).any field
    | none => Std.TreeSet.any (computed.ext.getState env) field
  implementation == name ++ `_override && fields &&
    match env.find? type, env.find? (type ++ `_impl) with
    | some (.inductInfo info), some (.inductInfo _) =>
      name == mkCasesOnName type || info.ctors.contains name || computed.hasTag env name
    | _, _ => false

/-- Change one module-local override on the current scope, logging its name for Lean's caches.
The imported table and the other scopes are shared by the replay and its caller. -/
private def setReplayReducibility (env : Environment) (name : Name)
    (status : Option ReducibilityStatus) : Environment :=
  reducibilityExtraExt.ext.modifyState (asyncMode := .local) (log := .decl name) env fun scopes =>
    match scopes.stateStack with
    | top :: rest =>
      let entries := match status with
        | some value => top.state.map₂.insert name value
        | none => top.state.map₂.erase name
      let top := reducibilityExtraExt.descr.noteScopeChange
        { top with state := { top.state.switch with map₂ := entries } }
        (name, status.getD .semireducible)
      { scopes with stateStack := top :: rest }
    | [] => scopes

private def restoreReplayReducibility (saved after : Environment) : Environment :=
  let before := (reducibilityExtraExt.getState saved).map₂
  let current := (reducibilityExtraExt.getState after).map₂
  let after := current.foldl (init := after) fun env name _ =>
    if before.contains name then env else setReplayReducibility env name none
  before.foldl (init := after) fun env name value =>
    if current.find? name == some value then env else setReplayReducibility env name (some value)

/--
The environment from which certify's compilation of a module compiles a recorded call of Lean's
compiler that began in the environment `call`, when the compilation so far left the environment
`env` (whose attributes are those of the environment after the module's last command): `env` with,
of the following data, those that `call` has too, and none that it lacks. The `@[csimp]` entries
`entries` (`csimpAtCall`); the reducibility statuses of `statuses` (`reducibilityStatuses`), each
constant whose status differs getting its status at the call; the constants tagged
`@[weak_specialize]` or `@[nospecialize]`; the `@[implemented_by T._override]` entries that the
setup of a computed field (`Lean.Elab.ComputedFields`) gives the `casesOn`, the constructors and the
computed fields of a type `T` with `T._impl` (`computedFieldOverride`); the entries of the caches
of closed terms and of
auxiliary declarations (`Lean.closedTermCacheExt`, `Lean.Compiler.LCNF.auxDeclCacheExt`) of `env`
whose name the cache of `call` has. Lean's compiler of the module compiled the call under the data
of `call`: an instance is `@[instance_reducible]` only after the `instance` command or `deriving`
compiled it, and the simplifier inlines no partial application in such a definition
(`Lean.Compiler.LCNF.Decl.isTemplateLike`); `attribute [weak_specialize] Inhabited` follows `panic`
in `Init.Prelude`; that setup comes only after Lean compiled `T.ctorElim`; a call that
`Lean.realizeConst` makes (a splitter's) begins in the environment of the constant it realizes,
whose caches lack the later entries. These data change which optimizations Lean's compiler makes and
which names its code uses, not what it compiles: each entry of a cache names a declaration of this
compilation, and the overrides of a computed field implement the same `casesOn` and constructors on
the layout `T._impl`. Every other `@[implemented_by]` entry of the module stays, so that a call
compiled before an entry the module added later compiles under the entry, unlike in the module
(`moduleDifference?`).
-/
def callEnvironment (call env : Environment) (entries : Compiler.CSimp.State)
    (statuses : Array (Name × ReducibilityStatus)) : Environment :=
  let env := Compiler.CSimp.ext.modifyState env fun _ => entries
  let env := statuses.foldl (init := env) fun env (name, status) =>
    let atCall := getReducibilityStatusCore call name
    if atCall == status then env else setReplayReducibility env name (some atCall)
  let env := (reducibilityExtraExt.getState call).map₂.foldl (init := env) fun env name atCall =>
    if getReducibilityStatusCore env name == atCall then env
    else setReplayReducibility env name (some atCall)
  let env := Compiler.weakSpecializeAttr.ext.modifyState env fun tags =>
    tags.filter (Compiler.weakSpecializeAttr.ext.getState call).contains
  let env := Compiler.nospecializeAttr.ext.modifyState env fun tags =>
    tags.filter (Compiler.nospecializeAttr.ext.getState call).contains
  let implemented := (Compiler.implementedByAttr.ext.getState call).2
  let kept (map : NameMap Name) (name : Name) : Bool := implemented.contains name ||
    match map.find? name with
    | some implementation => !computedFieldOverride env name implementation
    | none => true
  let env := Compiler.implementedByAttr.ext.modifyState env fun (names, map) =>
    (names.filter (kept map), map.filter fun name _ => kept map name)
  let closed := (closedTermCacheExt.getState call).constNames
  let env := closedTermCacheExt.modifyState env fun cache =>
    { cache with map := cache.map.foldl (init := cache.map) fun map term name =>
        if closed.contains name then map else map.erase term }
  let auxiliary := (Compiler.LCNF.auxDeclCacheExt.toEnvExtension.getState call).2.foldl
    (init := (∅ : NameSet)) fun names _ name => names.insert name
  Compiler.LCNF.auxDeclCacheExt.toEnvExtension.modifyState env fun (keys, map) =>
    (keys, map.foldl (init := map) fun map key name =>
      if auxiliary.contains name then map else map.erase key)

/--
The environment after a call of certify's compilation from `callEnvironment call env`,
which left the environment `after`: `after` with the `@[csimp]` entries, the reducibility statuses,
the specialization tags and the `@[implemented_by]` entries of `env`, and with the caches of closed
terms and of auxiliary declarations of `env` to which the entries that the call added are added,
each replacing an entry of `env` for the same term or declaration, as Lean adds the entries of a
call that ran in another environment (the `replay?` of `Lean.closedTermCacheExt` and of
`Lean.Compiler.LCNF.CacheExtension`).
-/
def afterCall (env after : Environment) : Environment :=
  let after := Compiler.CSimp.ext.modifyState after fun _ => Compiler.CSimp.ext.getState env
  let after := restoreReplayReducibility env after
  let after := Compiler.weakSpecializeAttr.ext.modifyState after fun _ =>
    Compiler.weakSpecializeAttr.ext.getState env
  let after := Compiler.nospecializeAttr.ext.modifyState after fun _ =>
    Compiler.nospecializeAttr.ext.getState env
  let after := Compiler.implementedByAttr.ext.modifyState after fun _ =>
    Compiler.implementedByAttr.ext.getState env
  let closed := closedTermCacheExt.getState env
  let closedAfter := closedTermCacheExt.getState after
  let added := closedAfter.revExprs.take (closedAfter.revExprs.length - closed.revExprs.length)
  let after := closedTermCacheExt.modifyState after fun _ =>
    added.foldr (init := closed) fun term cache =>
      match closedAfter.map.find? term with
      | some name =>
        { cache with
          map := cache.map.insert term name
          constNames := cache.constNames.insert name
          revExprs := term :: cache.revExprs }
      | none => cache
  let auxiliary := Compiler.LCNF.auxDeclCacheExt.toEnvExtension.getState env
  let auxiliaryAfter := Compiler.LCNF.auxDeclCacheExt.toEnvExtension.getState after
  let added := auxiliaryAfter.1.take (auxiliaryAfter.1.length - auxiliary.1.length)
  Compiler.LCNF.auxDeclCacheExt.toEnvExtension.modifyState after fun _ =>
    added.foldr (init := auxiliary) fun key (keys, map) => match auxiliaryAfter.2.find? key with
      | some name => (key :: keys, map.insert key name)
      | none => (keys, map)

/-- What `compileControlled` computed. -/
structure ControlledCompilation where
  /-- The environment after the compilation. -/
  env : Environment
  /-- For each declaration, under its name in LCNF, that a compiled call received and on which
  Lean's compiler of certify's binary failed, with no later call compiling it, the error. -/
  failures : Std.HashMap Name String := {}
  /-- For each name under which the environment after the compilation has an impure LCNF
  declaration that the last call to store a declaration under that name stored, where it comes
  from. A name under which a later call changed the declaration without storing one at its end
  has none. -/
  origins : Std.HashMap Name Origin := {}
  /-- For each declaration, under its name in LCNF, that a call compiled, the theorems of the
  `@[csimp]` entries of that call (`csimpAtCall`). -/
  csimp : Std.HashMap Name (Array Name) := {}
  /-- The wall-clock milliseconds of the compilation. -/
  milliseconds : Nat := 0

/--
The controlled compilation of a module whose imports give the environment `imports` and whose
last command leaves the environment `final`: in `final` with the compiler data of `imports`
(`withImportedCompilerData`) and Lean's built-in passes and constant folders
(`withBuiltinCompiler`), Lean's compiler of certify's binary compiles, for each call of `calls` in
order, the declarations it received that `final` has and that no earlier compiled call received
and the environment so far has no impure LCNF declaration of, with its options, from its context and
from its state with the environment so far, an empty cache (`Core.State.cache`, whose instantiated
types and values are those of the environment where the call ran) and no messages
(`builtinCompile`), from the environment so far with the optimization data and cache entries that
the call's environment had (`callEnvironment`, `afterCall`; `csimpAtCall`,
`ControlledCompilation.csimp`). Constructor eliminators compiled before Lean marked them as
sparse are replayed before that mark as well (`withoutLaterConstructorElimTags`). A failed call
leaves the environment as it was and its declarations in `ControlledCompilation.failures`. Each name under
which a call stores declarations at its end gets its origin (`ControlledCompilation.origins`).
-/
def compileControlled (imports final : Environment) (calls : Array RecordedCall) :
    IO ControlledCompilation := do
  let mut env := withBuiltinCompiler (withImportedCompilerData imports final)
  let mut failures : Std.HashMap Name String := {}
  let mut milliseconds := 0
  let mut origins : Std.HashMap Name Origin := {}
  -- For each name of `origins`, the impure LCNF declaration under it after the call of its origin.
  let mut stored : Std.HashMap Name (Compiler.LCNF.Decl .impure) := {}
  let mut recordedCount := (Compiler.LCNF.declOrderExt.getState env).1.length
  let mut compiled : NameSet := {}
  let mut csimp : Std.HashMap Name (Array Name) := {}
  let statuses := reducibilityStatuses final
  for call in calls do
    let before := Compiler.LCNF.impureExt.getState env
    let lcnfName name := (Compiler.isUnsafeRecName? name).getD name
    let received := call.received.filter fun name =>
      final.contains name && !compiled.contains name && !before.contains (lcnfName name)
    if received.isEmpty then continue
    let declarations := received.map lcnfName
    let started ← IO.monoMsNow
    let context := { call.context with initHeartbeats := ← IO.getNumHeartbeats }
    let (entries, applied) := csimpAtCall final call.state.env
    let (atCall, restoreTags) := withoutLaterConstructorElimTags call.state.env
      (callEnvironment call.state.env env entries statuses) received
    let result ← builtinCompile context { call.state with
        env := atCall, cache := {}, messages := {} }
      received call.options
    milliseconds := milliseconds + ((← IO.monoMsNow) - started)
    match result with
    | .error error =>
        failures := declarations.foldl (fun failures name => failures.insert name error) failures
    | .ok (after, generated) =>
        env := afterCall env (restoreTags after)
        compiled := received.foldl (·.insert ·) compiled
        csimp := declarations.foldl (·.insert · applied) csimp
        let generated := generated.map lcnfName
        failures := declarations.foldl (·.erase ·) failures
        let impure := Compiler.LCNF.impureExt.getState after
        -- The names of the declarations that the call stored at its end, the last first.
        let order := (Compiler.LCNF.declOrderExt.getState after).1
        let recorded := order.take (order.length - recordedCount)
        recordedCount := order.length
        let counts := recorded.foldl (init := (∅ : Std.HashMap Name Nat)) fun counts name =>
          counts.insert name (counts.getD name 0 + 1)
        for (name, stores) in counts do
          let replaced := match origins.get? name with
            | some origin => origin.replaced.push origin.received
            | none => #[]
          origins := origins.insert name
            { received, stores, own := stores == 1 && generated.contains name, replaced }
          stored := match impure.find? name with
            | some declaration => stored.insert name declaration
            | none => stored.erase name
  let impure := Compiler.LCNF.impureExt.getState env
  origins := origins.filter fun name _ =>
    match impure.find? name, stored.get? name with
    | some declaration, some recorded => declaration == recorded
    | _, _ => false
  return { env, failures, origins, csimp, milliseconds }

/--
Why the function `name` of the module whose environment after its last command is `moduleEnv` is
not certified when one of `declarations`, the impure LCNF declarations of its recording after the
controlled compilation (`Recording.localDeclarations`), is not the impure LCNF declaration that
`moduleEnv` has under its name (`Lean.Compiler.LCNF.impureExt`, compared by `==`, structurally),
the first such one named: the module's code of `name`, or of a declaration of the module that
it uses, is then not the compilation of the module's final definitions with the compiler data of
the imports alone and Lean's built-in passes.
-/
def moduleDifference? (moduleEnv : Environment) (name : Name)
    (declarations : Array (Compiler.LCNF.Decl .impure)) : Option String := do
  let impure := Compiler.LCNF.impureExt.getState moduleEnv
  let declaration ← declarations.find? fun declaration =>
    impure.find? declaration.name != some declaration
  let subject := match impure.find? declaration.name, declaration.name == name with
    | some _, true => s!"the module's impure LCNF declaration of {name} is not"
    | some _, false => s!"{name} uses {declaration.name}, whose impure LCNF declaration in the \
        module is not"
    | none, true => s!"the module has no impure LCNF declaration of {name}, unlike"
    | none, false => s!"{name} uses {declaration.name}, of which the module has no impure LCNF \
        declaration, unlike"
  return s!"{subject} the one that certify compiles from the module's final definitions, with the \
    compiler data of its imports alone and Lean's built-in passes, so its code is not the \
    compilation of its definition"

/--
Why the function `name` of the module is not certified when its recording after the controlled
compilation `controlled` fails with `rejection` and its recording in the module's environment does
not: Lean's compiler of certify's binary failed on it (`ControlledCompilation.failures`), or no
compiled call gave it the declarations its recording needs.
-/
def ControlledCompilation.failure (controlled : ControlledCompilation) (name : Name)
    (rejection : String) : String :=
  let lcnf := (Compiler.isUnsafeRecName? name).getD name
  match controlled.failures.get? lcnf with
  | some error => s!"Lean's compiler of certify's binary fails on {name} when certify compiles the \
      module's final definitions with the compiler data of its imports alone and Lean's built-in \
      passes, so the module's code of {name} is not known to be the compilation of its \
      definition: {error}"
  | none => s!"certify's compilation of the module's final definitions, with the compiler data of \
      its imports alone and Lean's built-in passes, gives no recording of {name}, so the module's \
      code of {name} is not known to be the compilation of its definition: {rejection}"

end CertiLeanCertify
