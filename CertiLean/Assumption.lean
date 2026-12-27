/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean

/-!
# Stated assumptions

An *assumption* is a proposition, or a family of propositions, that a certificate takes as a
hypothesis while no general proof of it exists. It is never an axiom: the axiom audit does not
change, and a theorem that relies on an assumption states it among its hypotheses, where a reader
sees it.

`@[certilean_assumption witness]` registers a definition as an assumption. The attribute checks
that:

* the declaration is a definition whose type ends in `Prop`;
* it has a docstring, which says what is assumed and why;
* `witness` is a theorem that proves the assumption at some closed arguments, so the assumption
  is satisfiable: its statement, with no binder introduced and unfolded at its head only
  (`unfoldHead`), is an application of the assumption. A statement with a leading `∀` or `→`, a
  hypothesis or a data binder, is rejected, since it proves the assumption only where its binders
  are inhabited (`∀ h : A 0, A 0` holds of every `A`).

`assumptionsIn env statements` lists the registered assumptions that occur in the statements, directly
or inside the definitions that they name (a claim predicate that states an assumption in its
definition), transitively. certify
reports them for every certified function (the JSON field `assumptions`, the report line
`assumption:`), and the census counts a function whose claim has no other premise but uses
assumptions as green under those assumptions, apart from the unconditional green.

Each assumption covers a whole class of constructs, so proving one later removes it from every
certificate that uses it. An assumption must be true. Fixpoint equations of `partial`
definitions, the purity of pointer equality and the determinism of concurrent code are never
assumed.
-/

@[expose] public section

namespace CertiLean.Assumption

open Lean Elab Meta

/-- A registered assumption: the definition and the theorem that proves an instance of it. -/
structure Entry where
  /-- The definition of the assumption. -/
  name : Name
  /-- The theorem that proves the assumption at some closed arguments. -/
  witness : Name
  deriving Inhabited, Repr

/-- The assumptions registered by `@[certilean_assumption]`, in the order of registration. -/
initialize extension : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-- `type` unfolded at its head only, until it is an application of `decl`, a `∀` or a term that
does not unfold: `whnfCore` steps (beta, `let`, projections, matchers) and the unfolding of its
head constant (`unfoldDefinition?`). No binder is introduced, so a `∀` stops it. -/
partial def unfoldHead (decl : Name) (type : Expr) : MetaM Expr := do
  let type := type.consumeMData
  if type.getAppFn.isConstOf decl || type.isForall then return type
  let reduced ← whnfCore type
  if reduced != type then return ← unfoldHead decl reduced
  match ← unfoldDefinition? type with
  | some unfolded => unfoldHead decl unfolded
  | none => return type

/-- `@[certilean_assumption witness]` registers a documented definition whose type ends in `Prop`
as an assumption of certificates, with `witness`, a theorem that proves it at some closed
arguments (`unfoldHead`). -/
syntax (name := certileanAssumption) "certilean_assumption " ident : attr

initialize registerBuiltinAttribute {
  name := `certileanAssumption
  descr := "register a documented Prop definition as a stated assumption, with a proved instance"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "`certilean_assumption` must be global"
    let `(attr| certilean_assumption $witness:ident) := stx
      | throwUnsupportedSyntax
    let witness ← realizeGlobalConstNoOverloadWithInfo witness
    -- Inspect the original witness. The exported interface can hide a theorem as an axiom.
    let env := (← getEnv).setExporting false
    let some info := env.find? decl
      | throwError "{decl} is not a declaration"
    unless info matches .defnInfo _ do
      throwError "the assumption {decl} must be a definition"
    let isProp ← MetaM.run' (forallTelescopeReducing info.type fun _ body =>
      (pure body.isProp : MetaM Bool))
    unless isProp do
      throwError "the assumption {decl} is not a proposition or a family of propositions"
    unless (← findDocString? env decl).isSome do
      throwError "the assumption {decl} has no docstring"
    let some witnessInfo := env.find? witness
      | throwError "{witness} is not a declaration"
    unless witnessInfo matches .thmInfo _ do
      throwError "the witness {witness} of {decl} is not a theorem"
    -- The statement itself, unfolded at its head only: it stops at the head of an assumption
    -- whose definition is itself a `∀`, and at a binder of the statement.
    let statement ← MetaM.run' (unfoldHead decl witnessInfo.type)
    if statement.isForall then
      throwError "the witness {witness} of {decl} has a hypothesis or a binder: its statement must \
        be {decl} at closed arguments"
    unless statement.getAppFn.isConstOf decl do
      throwError "the witness {witness} does not prove an instance of {decl}: its statement is \
        not an application of {decl}"
    modifyEnv (extension.addEntry · { name := decl, witness }) }

/-- The registered assumptions of `env`. -/
def entries (env : Environment) : Array Entry :=
  extension.getState env

/-- For each module of `env`, by its index, whether it is the module of one of the declarations
`names` or imports one, directly or not: only the declarations of these modules and of the current
one can name them. `importModules` lists every module after the modules that it imports. -/
def importing (env : Environment) (names : Array Name) : Array Bool := Id.run do
  let modules := env.header.moduleData
  let mut reaches := Array.replicate modules.size false
  for name in names do
    if let some idx := env.getModuleIdxFor? name then reaches := reaches.set! idx.toNat true
  for i in [0:modules.size] do
    if modules[i]!.imports.any fun i => (env.getModuleIdx? i.module).any (reaches[·.toNat]!) then
      reaches := reaches.set! i true
  return reaches

/-- The constants that the declaration `name` names (`Lean.ConstantInfo.getUsedConstantsAsSet`: in
its type and its value, the constructors of an inductive type, the types of a recursor); none for a
theorem (its proof is not part of its statement). -/
def named (env : Environment) (name : Name) : Array Name :=
  match env.find? name with
  | none | some (.thmInfo _) => #[]
  | some info => Id.run do
    let mut names := #[]
    for name in info.getUsedConstantsAsSet do names := names.push name
    return names

/-- The registered assumptions that occur in the statements `types`, or in a declaration that one of
them names, transitively (`named`): an assumption that a claim predicate states inside its definition
is an assumption of the claim. They are in the order of the statements, and those that one statement
adds in the order of registration. Only the declarations that can name an assumption are followed,
those of the current module and of the modules that import the module of one (`importing`). Each is
followed once for all the statements: the theorems of one certificate name the same definitions, the
recorded program among them. -/
def assumptionsIn (env : Environment) (types : List Expr) : Array Name := Id.run do
  let registered := entries env
  if registered.isEmpty then return #[]
  let follow := importing env (registered.map (·.name))
  let mut seen : NameHashSet := {}
  let mut found := #[]
  for type in types do
    let mut pending := type.getUsedConstants
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      if seen.contains name then continue
      seen := seen.insert name
      if (env.getModuleIdxFor? name).all (follow[·.toNat]!) then
        pending := pending ++ named env name
    for { name, .. } in registered do
      if seen.contains name && !found.contains name then found := found.push name
  return found

end CertiLean.Assumption
