/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Environment

import Lean.Meta.Constructions.CtorElim

import all Lean.AuxRecursor
import all Lean.Compiler.LCNF.Main
import all Lean.Compiler.LCNF.MonoTypes
import all Lean.Compiler.LCNF.PhaseExt
import all Lean.Compiler.LCNF.PublicDeclsExt
import all Lean.Compiler.LCNF.SimpleGroundExpr
import all Lean.Compiler.LCNF.Specialize
import all Lean.Compiler.LCNF.ToImpureType

/-!
# The compiler data of the imports

Lean's compiler keeps, in environment extensions, data that it computed when it compiled earlier
declarations and that it reads when it compiles later ones: their LCNF declarations, which it
inlines and specializes, their signatures, the summaries of the values they return, their types in
each phase, and caches. A command of a module can write any of it, or compile a definition in
another environment and copy what it computed.

`withImportedCompilerData` sets the state of these extensions of Lean 4.37 in an environment
to its state in the environment of the module's imports, so that a compilation in the result reads
only the compiler data of the imports and the data that it computes itself. Several of these
extensions are private to their modules of Lean; this module imports those modules with
`import all`, so that each is named by its declaration and checked by its type. The public ones
are reached through the imports of `Lean.Compiler.LCNF.Main`.
-/

public section

namespace CertiLeanCertify

open Lean Compiler.LCNF

/-- `env` with the state of the extension `ext` set to its state in `imports`. -/
def withStateOf {σ : Type} [Inhabited σ] (imports : Environment) (ext : EnvExtension σ)
    (env : Environment) : Environment :=
  ext.setState env (ext.getState imports)

/--
`env` with the state of the following environment extensions of Lean 4.37's compiler that hold data
computed by compilations set to its state in `imports`: the base, mono and impure LCNF declarations
and their order (`baseExt`, `monoExt`, `impureExt`, `declOrderExt`), the impure signatures
(`impureSigExt`), the declarations marked public and those whose bodies a module exports
(`publicDeclsExt`, `baseTransparentDeclsExt`, `monoTransparentDeclsExt`,
`impureTransparentDeclsExt`), the postponed compilations (`postponedCompileDeclsExt`), the
specialization information and cache (`specExtension`, `Specialize.specCacheExt`), the summaries of
the values functions return (`UnreachableBranches.functionSummariesExt`), the types of the
phases, the trivial structures and the constructor layouts (`baseTypeExt`, `monoTypeExt`,
`trivialStructureInfoExt`, `impureTypeExt`, `impureTrivialStructureInfoExt`, `ctorLayoutExt`), the
caches of auxiliary declarations and closed terms (`auxDeclCacheExt`, `closedTermCacheExt`), the
simple ground declarations (`simpleGroundDeclExt`) and the IR declarations (`IR.declMapExt`). The
constants of `env`, their attributes (`@[csimp]`, `@[inline]`, `@[specialize]`, `@[extern]`,
`@[implemented_by]` and the others) and every other extension stay those of `env`; the two
extensions of the compiler that hold code, its passes and its constant folders, are not set here
(`CertiLeanCertify.withBuiltinCompiler` sets them).
-/
def withImportedCompilerData (imports env : Environment) : Environment :=
  env
  |> withStateOf imports baseExt.toEnvExtension
  |> withStateOf imports monoExt.toEnvExtension
  |> withStateOf imports impureExt
  |> withStateOf imports declOrderExt
  |> withStateOf imports impureSigExt.toEnvExtension
  |> withStateOf imports publicDeclsExt
  |> withStateOf imports baseTransparentDeclsExt
  |> withStateOf imports monoTransparentDeclsExt
  |> withStateOf imports impureTransparentDeclsExt
  |> withStateOf imports postponedCompileDeclsExt.toEnvExtension
  |> withStateOf imports specExtension.toEnvExtension
  |> withStateOf imports Specialize.specCacheExt.toEnvExtension
  |> withStateOf imports UnreachableBranches.functionSummariesExt.toEnvExtension
  |> withStateOf imports baseTypeExt.toEnvExtension
  |> withStateOf imports monoTypeExt.toEnvExtension
  |> withStateOf imports trivialStructureInfoExt.toEnvExtension
  |> withStateOf imports impureTypeExt.toEnvExtension
  |> withStateOf imports impureTrivialStructureInfoExt.toEnvExtension
  |> withStateOf imports ctorLayoutExt.toEnvExtension
  |> withStateOf imports auxDeclCacheExt.toEnvExtension
  |> withStateOf imports closedTermCacheExt
  |> withStateOf imports simpleGroundDeclExt
  |> withStateOf imports IR.declMapExt.toEnvExtension

/-- Copy a single compilation result for a local declaration. Preserve the
imported entries and anything the checking environment already knows. -/
private def withEntry {α : Type} [Inhabited α] (compiled : Environment) (name : Name)
    (ext : MapDeclarationExtension α) (env : Environment) : Environment :=
  match env.getModuleIdxFor? name, ext.find? compiled name, ext.find? env name with
  | none, some value, none => ext.insert env name value
  | _, _, _ => env

/-- Restore the representation of a kernel-checked inductive from its
controlled compilation. Lean caches whether a wrapper disappears separately
from the offsets of its fields. Both are needed to read projections. -/
def withCtorLayouts (compiled env : Environment) (type : InductiveVal) : Environment :=
  let env := env
    |> withEntry compiled type.name trivialStructureInfoExt
    |> withEntry compiled type.name impureTrivialStructureInfoExt
    |> withEntry compiled type.name impureTypeExt
  type.ctors.foldl (init := env) fun env ctor => withEntry compiled ctor ctorLayoutExt env

/-- Lean compiles a constructor's elimination function *before* tagging it as a sparse `casesOn`.
Remove such later tags on the declarations being compiled and return the operation restoring just
those tags afterwards. Neither the extension's export entries nor any other tag changes. -/
def withoutLaterConstructorElimTags (call env : Environment) (received : Array Name) :
    Environment × (Environment → Environment) :=
  let later := received.filter fun name =>
    match env.find? name.getPrefix with
    | some (.ctorInfo ctor) => mkConstructorElimName ctor.induct ctor.name == name &&
        isSparseCasesOn env name && !isSparseCasesOn call name
    | _ => false
  let setTags (tagged : Bool) (env : Environment) := later.foldl (init := env) fun env name =>
    PersistentEnvExtension.modifyState sparseCasesOnExt env (asyncDecl := name)
      (log := .decl name) fun (entries, tags) =>
        (entries, if tagged then tags.insert name else tags.erase name)
  (setTags false env, setTags true)

end CertiLeanCertify
