/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Base.Kernel

/-!
# Adding checked declarations

The helpers with which `certify` adds its constants. `addDefinition` adds a noncomputable definition
with its docstring; `addTheorem` has the kernel check a theorem synchronously, restores the
environment when the check fails, and returns its cost (`KernelCost`: the heartbeats of
`addDeclHeartbeats` and the elapsed milliseconds); `elabClosed` elaborates a term synchronously
with no error recovery and rejects a result with a metavariable left, and `addElabDefinition` and
`addElabTheorem` combine the two. `graft` copies a constant of another environment, after the
constants it uses that a common base environment lacks. Each constant that `graft` copies is
reused when the current environment already has it with the same statement, and otherwise added
and checked again by the kernel, renamed (`again`) where the current environment has another
constant of the same name.
-/

namespace CertiLean.Tactic.Certify

open Lean CertiLean.EndToEnd

/-- The kernel's check of one theorem: heartbeats, in thousands, and milliseconds. -/
structure KernelCost where
  heartbeats : Nat := 0
  milliseconds : Nat := 0

/-- Add a noncomputable definition whose equation lemmas can be realized. -/
def addDefinition (name : Name) (type value : Expr) (doc : String) : CoreM Unit := do
  let env ← getEnv
  addDeclSync <| .defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight env value + 1), safety := .safe }
  modifyEnv (addNoncomputable · name)
  enableRealizationsForConst name
  addDocStringCore name doc

/-- Check the theorem synchronously. On failure restore the environment so `addDecl`'s
error recovery cannot leave a replacement constant behind. -/
def addTheorem (name : Name) (type value : Expr) (doc : String) : CoreM KernelCost := do
  let start ← IO.monoMsNow
  let env ← getEnv
  let levelParams := (collectLevelParams (collectLevelParams {} type) value).params.toList
  let heartbeats ← try addDeclHeartbeats <| .thmDecl { name, levelParams, type, value }
    catch error =>
      setEnv env
      throw error
  let milliseconds := (← IO.monoMsNow) - start
  addDocStringCore name doc
  return { heartbeats, milliseconds }

/-- Elaborate `term` for the declaration `name` (against `expected` when given), synchronously and
without error recovery; an error is raised when the result keeps a metavariable. -/
def elabClosed (name : Name) (term : Term) (expected : Option Expr := none) :
    Elab.TermElabM Expr :=
  Elab.Term.withDeclName name <| withOptions (Elab.async.set · false) <|
    Elab.Term.withoutErrToSorry do
      let value ← Elab.Term.elabTermEnsuringType term expected
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      if value.hasMVar then throwError "unresolved metavariables in {name}"
      return value

/-- `addDefinition` of the elaborated `term` (`elabClosed`), at its inferred type. -/
def addElabDefinition (name : Name) (term : Term) (doc : String) : Elab.TermElabM Unit := do
  let value ← elabClosed name term
  addDefinition name (← Meta.inferType value) value doc

/-- `addTheorem` of the elaborated statement `type` and of `proof` elaborated against it. -/
def addElabTheorem (name : Name) (type proof : Term) (doc : String) :
    Elab.TermElabM KernelCost := do
  let type ← elabClosed name type
  addTheorem name type (← elabClosed name proof type) doc

/-- `graft`, with `names` mapping the constants of `source` met so far to their names in the
current environment. `preferred` reserves distinct names for claims even when another
claim uses them as dependencies before they are grafted directly. -/
partial def graftConstant (source base : Environment) (again : Name → Name) (name : Name)
    (preferred : Name → Name := id) :
    StateT (NameMap Name) CoreM Name := do
  if base.contains name then return name
  if let some known := (← get).find? name then return known
  let some info := source.find? name | throwError "{name} is not in the environment of the graft"
  let some value := info.value? (allowOpaque := true)
    | throwError "{name} is not a theorem, a definition or an opaque constant"
  for used in info.type.getUsedConstants ++ value.getUsedConstants do
    discard <| graftConstant source base again used preferred
  let names ← get
  let rename : Expr → Expr := Expr.replace fun
    | .const used levels => (names.find? used).map (mkConst · levels)
    | _ => none
  let type := rename info.type
  let value := rename value
  let same (current : ConstantInfo) : Bool :=
    ConstantKind.ofConstantInfo current == .ofConstantInfo info &&
      current.levelParams == info.levelParams && current.type == type &&
      (current.isTheorem || current.value? (allowOpaque := true) == some value)
  for target in [preferred name, again name] do
    match (← getEnv).find? target with
    | some current =>
      if same current then
        modify (·.insert name target)
        return target
    | none =>
      let decl : Declaration := match info with
        | .thmInfo t => .thmDecl { t with name := target, type, value }
        | .defnInfo d => .defnDecl { d with name := target, type, value }
        | .opaqueInfo o => .opaqueDecl { o with name := target, type, value }
        | _ => unreachable!
      addDeclSync decl
      if isNoncomputable source name then modifyEnv (addNoncomputable · target)
      if info matches .defnInfo _ then enableRealizationsForConst target
      if let some doc ← findDocString? source name then addDocStringCore target doc
      modify (·.insert name target)
      return target
  throwError "{name} and {again name} are other constants in the current environment"

/--
`graft source base claim again` adds to the current environment the constant `claim` of the
environment `source` after every constant of `source` that it uses, directly or not, and that the
environment `base` lacks, each checked again by the kernel, and returns the name it has in the
current environment. `base` is one that both `source` and the current environment extend, so that
its constants are the same in both. Each constant of `source` is renamed to its name in the
current environment where the constants after it use it: it is the constant of its own name there
when that one has its statement after the renaming (the same kind, universe parameters and type,
and for a definition or an opaque constant the same value); else it is added under its own name
when the current environment lacks that one, and else it is the constant `again n` of its name `n`
(added when the current environment lacks it, and an error when that one has another statement).
Only theorems, definitions and opaque constants are added; any other kind is an error.
-/
def graft (source base : Environment) (claim : Name) (again : Name → Name) : CoreM Name :=
  (graftConstant source base again claim).run' {}

end CertiLean.Tactic.Certify
