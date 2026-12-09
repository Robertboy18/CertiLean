/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Body.RunValidate
import LeanCodegen.Tactic.Codegen.Counted

/-!
# The run-check route of `certify_codegen`

A body of the line route (`Closing.Input.LineCalleeReady`) with a nonpersistent decrement
`dec x 1 false false` (`lean_dec_ref`), which the counted route rejects (its claim knows only
`CountsReady 0` at the caller, so no decrement there may be final), is certified when it passes the
run check `BodyProfile.checkRun` on its parameters, all owned: projections, constructors with
fields, scalar literals, increments, decrements of owned locals that may free their object, byte
`cases` and returns, and no call, and every object it releases is a constructor (`candidate`). The
input is evaluated under `Config.lp64InlineClosure`, whose header declares `lean_dec_ref` as an
external function, so the release facts of the check hold (`ReleaseFacts.of_inlineBuild`).
`certify?` adds

* `f.codegen.inline_closure`: the input is evaluated with the inline-closure header;
* `f.codegen.run_ready`: `BodyProfile.checkRun … = true` of the body under the profile
  `BodyProfile.header` of the program certificate, over the generated callee
  `Closing.Input.LineCalleeReady.callee` at `Closing.Input.headerProgram` and
  `Closing.Input.headerRuntime`, from the headroom `plan` computes to `0`, by one kernel
  evaluation;
* `f.codegen.refines`: `ArgumentsCountedRefines` at the header program, runtime and projection
  identifiers, from `BodyProfile.checkRun_argumentsCountedRefines`, with the premise `premise`
  (`Runtime.ArgumentsReady` of the arguments) and the caller's `CountsReady` at that headroom.

The claim holds for every caller whose arguments are `ArgumentsReady`; the route states no total.
Not covered: calls, partial applications, `lean_dec` (`dec x 1 true false`, on `tobj`), scalar
constructors and boxes (`BodyProfile.runLet`).
-/

namespace LeanCodegen.Tactic.Codegen.RunCheck

open Lean Meta Elab
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- The premise of the claim of the route (`Runtime.ArgumentsReady` of the arguments, and
`CountsReady` of the caller's memory at the headroom), as the report states it. -/
def premise (headroom : Nat) : String :=
  s!"ArgumentsReady of the arguments in the caller's source state: every object the arguments \
    reach through the object fields of single-threaded constructors is allocated and is \
    uncounted or a single-threaded constructor whose count is at least the number of times the \
    arguments and the object fields of the heap name it, and every object of the heap is \
    single-threaded, below the allocation frontier and names only addresses below it (no \
    thread-shared counts, closures, arrays, strings, big numbers, thunks, references or tasks \
    reachable as owned objects); and CountsReady {headroom} of the caller's memory: every count \
    of the source heap is encoded in the m_rc word at byte 0 of its block, a writable int32 \
    location, with room for {headroom} increment(s). The claim is about one thread: the \
    semantics has no interleaving"

/-- The witness of `BodyProfile.checkRun` for an impure body and the headroom it needs (the most
nonpersistent increments along a path), when every node is one that the check takes: a `let` of
a projection, a constructor with fields or a literal, an increment, a persistent decrement or
`dec x 1 false false none`, a `cases` and a `return`. -/
partial def plan : Code .impure → Option (BodyWitness × Nat)
  | .return _ => some (.leaf, 0)
  | .let declaration next =>
      match declaration.value with
      | .oproj .. | .lit .. => (plan next).map fun (witness, headroom) => (.value witness, headroom)
      | .ctor info _ =>
          if info.size = 0 && info.usize = 0 && info.ssize = 0 then none
          else (plan next).map fun (witness, headroom) => (.value witness, headroom)
      | _ => none
  | .inc _ count _ persistent next _ =>
      (plan next).map fun (witness, headroom) =>
        (.rc witness, if persistent then headroom else headroom + count)
  | .dec _ count check persistent objects next _ =>
      if persistent || (count == 1 && !check && objects.isNone) then
        (plan next).map fun (witness, headroom) => (.rc witness, headroom)
      else none
  | .cases cases => do
      let arms ← cases.alts.toList.mapM (plan ·.getCode)
      return (.cases (arms.map (·.1)), arms.foldl (fun most arm => max most arm.2) 0)
  | _ => none

/-- The locals that the impure body `code` releases with a nonpersistent decrement. -/
partial def releases : Code .impure → List FVarId
  | .dec fvarId _ _ persistent _ next _ =>
      if persistent then releases next else fvarId :: releases next
  | .let _ next | .inc _ _ _ _ next _ => releases next
  | .cases cases => cases.alts.toList.flatMap (releases ·.getCode)
  | _ => []

/-- The locals that the impure body `code` binds to a constructor application. -/
partial def constructed : Code .impure → List FVarId
  | .let declaration next =>
      match declaration.value with
      | .ctor .. => declaration.fvarId :: constructed next
      | _ => constructed next
  | .dec _ _ _ _ _ next _ | .inc _ _ _ _ next _ => constructed next
  | .cases cases => cases.alts.toList.flatMap (constructed ·.getCode)
  | _ => []

/-- Whether objects of the LCNF mono type `type` are constructors: its head is an inductive type
without builtin runtime support (`isRuntimeBuiltinType`: strings, arrays, thunks, tasks, big
numbers and the scalar types). Closures, `lcAny` and opaque types (references, promises and
other external objects, which the mono type shows through their trivial structure) are not. -/
def constructorType (type : Expr) : CoreM Bool := do
  let .const name _ := type.getAppFn | return false
  return !isRuntimeBuiltinType name && (← getEnv).find? name matches some (.inductInfo _)

/-- Whether the route may take the declaration: its body has a nonpersistent decrement
(`Counted.persistentDecs` fails, so the counted route does not take it), `plan` covers it, and every
local that a nonpersistent decrement releases is bound by a constructor application of the body or
is a parameter, the only one of its name (`source`) in the LCNF mono type of the declaration, of a
`constructorType`. The run check holds at every type; the claim at a closure, a string or another
object that is not a constructor holds only when the object is persistent, since `ArgumentsReady`
names no other, and the route leaves such a body rejected. -/
def candidate (declaration : Decl .impure) : CoreM Bool := do
  let .code code := declaration.value | return false
  if Counted.persistentDecs code || (plan code).isNone then return false
  let some type ← tryCatch (some <$> (toMonoType =<< getOtherDeclBaseType declaration.name []))
      fun _ => pure none
    | return false
  let built := constructed code
  (releases code).allM fun fvarId => do
    if built.contains fvarId then return true
    let some param := declaration.params.find? (·.fvarId == fvarId) | return false
    let [(_, domain)] := (binders type).filter (·.1 == source param.binderName) | return false
    constructorType domain
where
  /-- A binder name without its macro scopes and the numeric suffix of the compiler's copy. -/
  source (name : Name) : Name :=
    match name.eraseMacroScopes with
    | .num stem _ => stem
    | name => name
  /-- The binder names and domains of the leading `∀`s of a type. -/
  binders : Expr → List (Name × Expr)
    | .forallE name domain body _ => (source name, domain) :: binders body
    | _ => []

/-- The data of the route for `f`. The constants `input`, `ready`, `function`, `declaration` and
`code` under `f.codegen` exist, and `ready` is the `LineCalleeReady` of `input`. -/
structure Context where
  /-- The declaration. -/
  f : Name
  /-- `f.codegen.input`. -/
  inputE : Expr
  /-- `f.codegen.function`. -/
  functionE : Expr
  /-- `f.codegen.declaration`. -/
  declarationE : Expr
  /-- `f.codegen.code`. -/
  codeE : Expr
  /-- The impure body. -/
  code : Code .impure
  /-- `f.codegen.ready`. -/
  readyName : Name
  /-- `f.codegen.refines`. -/
  refinesName : Name

/-- The theorems of the route and the kernel's heartbeats of each. -/
structure Outcome where
  /-- The headroom of the claim. -/
  headroom : Nat
  /-- The theorems the route adds and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat)

/-- The constant `const` applied to its arguments: the implicit and instance ones named in
`named`, by their binder names, the others fresh metavariables that the types of the named ones
determine, and the explicit ones `explicit`, in order. -/
def appNamed (const : Name) (named : List (Name × Expr)) (explicit : List Expr) :
    MetaM Expr := do
  let info ← getConstInfo const
  let levels ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut value := mkConst const levels
  let mut type := info.type.instantiateLevelParams info.levelParams levels
  let mut rest := explicit
  while true do
    let .forallE name domain body binder := type | break
    let argument ← if binder.isExplicit then
        match rest with
        | argument :: others => rest := others; pure argument
        | [] => break
      else match named.lookup name with
        | some argument => do
          unless ← isDefEq (← inferType argument) domain do
            throwError "run check: the argument {name} of {const} has an unexpected type"
          pure argument
        | none => mkFreshExprMVar domain
    value := mkApp value argument
    type := body.instantiate1 argument
  instantiateMVars value

/-- The run-check route for `f` (see the module documentation): `some` with the theorems it adds,
or `none`, with the environment restored, when `plan` does not cover the body or the kernel
rejects the check. -/
def certify? (hooks : Module.Hooks) (context : Context) : TermElabM (Option Outcome) := do
  let env ← getEnv
  let some (witness, headroom) := plan context.code | return none
  try
    let ns := context.f ++ `codegen
    let inlineName := ns ++ `inline_closure
    let inlineHeartbeats ← hooks.addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) context.inputE)
        (mkConst ``Bool.true))
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let inlineE := mkConst inlineName
    let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) context.inputE
    let declarationsE ← mkListLit (← inferType context.declarationE) [context.declarationE]
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
    let headerBuiltE ← mkAppM ``inlineHeader_eq #[inlineE]
    let profileE ← mkAppM ``BodyProfile.header
      #[certificateE, ← mkListLit (mkConst ``String) [], headerBuiltE, globalsE]
    let arguments := (← inferType profileE).getAppArgs
    unless arguments.size == 5 do throwError "run check: unexpected type of BodyProfile.header"
    let idsE := arguments[2]!
    let programE := mkApp2 (mkConst ``Closing.Input.headerProgram) context.inputE inlineE
    let runtimeE := mkApp2 (mkConst ``Closing.Input.headerRuntime) context.inputE inlineE
    let primitivesE := arguments[4]!
    let calleeE ← Module.generatedCalleeE true context.inputE (mkConst context.readyName)
      programE runtimeE
    let factsE ← mkAppOptM ``ReleaseFacts.of_inlineBuild
      #[arguments[0]!, idsE, none, none, headerBuiltE]
    let releaseE ← mkAppM ``Option.some #[← mkAppM ``PLift.up #[factsE]]
    let witnessE ← Body.witnessExpr witness
    let theorem_ ← appNamed ``BodyProfile.checkRun_argumentsCountedRefines
      [(`certified, certificateE), (`callee, calleeE), (`finalHeadroom, mkNatLit 0),
        (`profile, profileE), (`release, releaseE), (`witness, witnessE),
        (`headroom, mkNatLit headroom)] []
    let .forallE _ runType
        (.forallE _ inputType (.forallE _ contextType (.forallE _ nodupType _ _) _) _) _ ←
        whnfR (← instantiateMVars (← inferType theorem_))
      | throwError "run check: unexpected statement of checkRun_argumentsCountedRefines"
    let runName := ns ++ `run_ready
    let witnessText := toString (Body.witnessFormat witness)
    let runHeartbeats ← hooks.addTheorem runName runType
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The body `{ns ++ `code}` of `{context.f}` passes the run check `BodyProfile.checkRun` \
        on its parameters, all owned, from headroom {headroom} to 0, under the profile \
        `BodyProfile.header` of the program certificate, with the release facts of the external \
        decrement header (`ReleaseFacts.of_inlineBuild`), over the generated callee of its line \
        readiness at the header program and runtime, on the witness `{witnessText}`: one kernel \
        evaluation."
    let reflOf (equation : Expr) : MetaM Expr := do
      let some (sort, _, right) := equation.eq?
        | throwError "run check: unexpected statement {equation}"
      return mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right
    let nodupE ← mkDecideProof nodupType
    let refinesValue := mkApp4 theorem_ (mkConst runName) (← reflOf inputType)
      (← reflOf contextType) nodupE
    let refinesType := mkAppN (mkConst ``ArgumentsCountedRefines)
      #[programE, runtimeE, idsE, primitivesE, context.functionE, context.declarationE,
        context.codeE, mkNatLit headroom, mkNatLit 0]
    let refinesHeartbeats ← hooks.addTheorem context.refinesName refinesType refinesValue
      s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
        checked against the inline-closure header refines the impure LCNF body `{ns ++ `code}` of \
        the declaration of `{context.f}` from every caller whose arguments are ArgumentsReady \
        (`ArgumentsCountedRefines` from headroom {headroom} to 0, claim level 1, from \
        `{runName}` by `BodyProfile.checkRun_argumentsCountedRefines`), with the premise \
        {premise headroom}: in the model of the top-half primitives, every terminating run of the \
        body entered with arguments of the parameter types is a `CountedClightCallReturn` of the \
        function in `clightModel (Closing.Input.headerProgram {ns ++ `input} {inlineName}) \
        (Closing.Input.headerRuntime {ns ++ `input} {inlineName})` at the generated-main \
        projection identifiers, whose result has the generated type of the declaration's result \
        type, and whose releases of owned objects, final ones included, are the external \
        lean_dec_ref with its cold release."
    return some { headroom,
                  theorems := #[(inlineName, inlineHeartbeats), (runName, runHeartbeats),
                    (context.refinesName, refinesHeartbeats)] }
  catch _ =>
    setEnv env
    return none

end LeanCodegen.Tactic.Codegen.RunCheck
