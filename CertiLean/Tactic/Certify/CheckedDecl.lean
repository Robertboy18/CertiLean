/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Base.Dropped
public meta import Lean

public import CertiLean.Base.Dropped
public import CertiLean.Base.Kernel.Evaluation

/-!
# Adding checked declarations

The helpers with which `certify` adds its constants. `addDefinition` adds a noncomputable definition
with its docstring; `addTheorem` has the kernel check a theorem synchronously, restores the
environment when the check fails, and returns its cost (`KernelCost`: the heartbeats of
`addDeclHeartbeats` and the elapsed milliseconds). When the kernel stops at its limit of steps, the
error of both names the constant and the limit (`naming`), and `timedOut` recognizes it as well as
the limit of heartbeats of the elaboration. `checkTrue` is a check of the same kind that adds
nothing. `noteStopped` records an optional claim that a limit stopped, and `claimFails` does so for
an attempt that failed at one and puts the error into the report (`CertiLean.Base.Dropped`).
`elabClosed` elaborates a term synchronously with no error recovery and rejects a result with a
metavariable left, and `addElabDefinition` and `addElabTheorem` combine the two. `graft` copies a
constant of another environment, after the constants it uses that a common base environment lacks.
Each constant that `graft` copies is reused when the current environment already has it with the
same statement, and otherwise added and checked again by the kernel, renamed (`again`) where the
current environment has another constant of the same name.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean CertiLean.EndToEnd

/-- The kernel's check of one theorem: heartbeats, in thousands, and milliseconds. -/
structure KernelCost where
  heartbeats : Nat := 0
  milliseconds : Nat := 0

/-- The tag of an error of `naming`. -/
private def timeoutTag : Name := `certified.timeout

/-- The options of the check whose error in `message` is `text`, those of the innermost context around that
text, or `options` without a context; `none` when `text` is no part of `message`. The error of an
evaluation (`kernel_eval`) quotes the kernel's between the equation and what the kernel does not unfold. -/
private partial def optionsOfPart? (text : String) (options : Options) : MessageData → Option Options
  | .withContext context message => optionsOfPart? text context.opts message
  | .withNamingContext _ message | .tagged _ message | .nest _ message | .group message =>
    optionsOfPart? text options message
  | .compose first second => optionsOfPart? text options first <|> optionsOfPart? text options second
  | .ofFormatWithInfos { fmt := .text part, .. } => if part == text then some options else none
  | _ => none

/-- What follows the kernel's message that a check stopped at its limit of steps, when that limit was
the ceiling `steps`, in thousands: `ceiling` says where the ceiling comes from. -/
def stoppedAtOption (steps : Nat) (ceiling : String := "the option maxHeartbeats") : String :=
  s!" after {steps} thousand steps, the most for one check ({ceiling})"

/-- What follows the kernel's message that a check stopped at its limit of steps. `options` are those of the
work around the check, and `own` those of the check itself, with the limit that it had: under a limit of
heartbeats it can have had fewer steps than the option `maxHeartbeats` gives it, a share of what was left
(`kernelStepLimit`), and then a larger option does not help. -/
private def stoppedAt (options own : Options) : String :=
  let steps := maxHeartbeats.get own
  if steps == maxHeartbeats.get options then stoppedAtOption steps
  else s!" after {steps} thousand steps, its share of what was left of the limit of heartbeats"

/-- Whether a limit of heartbeats stopped the work that threw `error`: the elaboration's, or the
kernel's limit of steps in a check under `naming`. A larger limit can help then. It does not help
against the recursion depth, the other limit of both. -/
def timedOut (error : Exception) : Bool :=
  error.toMessageData.hasTag fun tag => tag == timeoutTag || tag == `runtime.maxHeartbeats

/-- Throw `message` as the error of a limit of heartbeats (`timedOut`): that of an attempt which does not
start because the heartbeats left are not enough for it. -/
def throwLimit {α : Type} (message : MessageData) : CoreM α :=
  throwError (.tagged timeoutTag message)

/-- Whether a text in `message` quotes a limit of heartbeats, the kernel's or the elaboration's. The reason of
a rejection is a text, so an error made from it has no tag (`timedOut`). Terms are not rendered for this. -/
private partial def quotesLimit : MessageData → Bool
  | .withContext _ message | .withNamingContext _ message | .tagged _ message | .nest _ message
  | .group message => quotesLimit message
  | .compose first second => quotesLimit first || quotesLimit second
  | .ofFormatWithInfos { fmt := .text part, .. } =>
    part.contains "(kernel) deterministic timeout" || part.contains "(deterministic) timeout at"
  | _ => false

/-- `check`, in which the kernel checks the constant `name`, with `name` in front of the error of a
limit of heartbeats, which does not say what was checked: the kernel's limit of steps, an ordinary
error, with the limit that the check had (`stoppedAt`), also where the error quotes it
(`optionsOfPart?`), or the limit of the elaboration, which `withinLimit` checks around it, a runtime
exception that stays one. -/
def naming {m : Type → Type} {α : Type} [Monad m] [MonadControlT CoreM m] (name : Name)
    (check : m α) : m α :=
  controlAt CoreM fun runInBase => tryCatchRuntimeEx (runInBase check) fun error => do
    let named (tag : Name) (message : MessageData) : Exception :=
      .error error.getRef (.tagged tag m!"`{name}`: {message}")
    if error.isMaxHeartbeat then throw (named `runtime.maxHeartbeats error.toMessageData)
    if timedOut error then throw error
    let options ← getOptions
    let steps ← (Kernel.Exception.deterministicTimeout.toMessageData {}).toString
    let some own := optionsOfPart? steps options error.toMessageData | throw error
    throw (named timeoutTag m!"{steps}{stoppedAt options own}")

/-- The optional claims that a limit stopped in the decision of each thread (`IO.getTID`), with the
reason. The verdict stands without such a claim, so a decision puts them among its costs
(`withStopped`). -/
initialize stoppedClaims : IO.Ref (Std.HashMap UInt64 (Array (Name × String))) ← IO.mkRef {}

/-- Record that the optional claim `name`, or the step of that name, stopped for the reason `reason`. The
name is that of the theorem that the work was for: a decision that has the theorem in the end, from another
attempt, does not mention the stop. -/
def noteStopped (name : Name) (reason : String) : BaseIO Unit := do
  let thread ← IO.getTID
  stoppedClaims.modify fun all => all.insert thread ((all.getD thread #[]).push (name, reason))

/-- Whether a limit of heartbeats stopped the work that threw `error` (`timedOut`), or the work whose reason
`error` quotes (`quotesLimit`). -/
private def stoppedByLimit (error : Exception) : Bool :=
  timedOut error || quotesLimit error.toMessageData

/-- What a decision does when the attempt at the optional claim `name` fails with `error`: the report gets
the error (`noteDropped`). Mostly it says that the claim is not one for this function, but it can also be a
fault of certify. A limit (`stoppedByLimit`) is recorded with `noteStopped` too, since a larger one can
give the claim. -/
def claimFails (name : Name) (error : Exception) : CoreM Unit := do
  trace[CertiLean.kernel] "no {name}: {error.toMessageData}"
  noteError name error
  if stoppedByLimit error then noteStopped name (← error.toMessageData.toString)

/-- Add a noncomputable definition whose equation lemmas can be realized. -/
def addDefinition (name : Name) (type value : Expr) (doc : String) : CoreM Unit := do
  let env ← getEnv
  naming name <| addDeclSync <| .defnDecl {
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
  let heartbeats ← try
      naming name <| addDeclHeartbeats <| .thmDecl { name, levelParams, type, value }
    catch error =>
      setEnv env
      throw error
  let milliseconds := (← IO.monoMsNow) - start
  addDocStringCore name doc
  return { heartbeats, milliseconds }

/-- Whether the kernel evaluates `check` to `true` for all values of the local variables in it, in a
theorem `name` that is not kept. The evaluation has the limits of every other theorem
(`addDeclHeartbeats`), which a bare reduction (`Kernel.whnf`) has not. When it stops at one, or when the
kernel does not accept `check` as a term of type `Bool`, the result is an error, not `false`. -/
def checkTrue (name : Name) (check : Expr) : MetaM Bool := do
  let env ← getEnv
  let variables := (← getLCtx).getFVars
  let bool := mkConst ``Bool
  let yes := mkConst ``Bool.true
  let statement := mkApp3 (mkConst ``Eq [1]) bool (← instantiateMVars check) yes
  let proof ← Meta.mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) bool yes) statement
  let type ← Meta.mkForallFVars variables statement (usedOnly := true)
  let value ← Meta.mkLambdaFVars variables proof (usedOnly := true)
  let accept (type value : Expr) : MetaM Unit := do
    try discard <| naming name <| addDeclHeartbeats <| .thmDecl { name, levelParams := [], type, value }
    finally setEnv env
  try
    accept type value
    return true
  catch error =>
    if timedOut error || (← isKernelLimit error) then throw error
    -- The kernel refuses an ill-typed `check` too. Then it also refuses that the statement implies itself.
    accept (.forallE `h type type .default) (.lam `h type (.bvar 0) .default)
    return false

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
