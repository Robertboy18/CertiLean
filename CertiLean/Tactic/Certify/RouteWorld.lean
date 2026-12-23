/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureWorld
import CertiLean.Tactic.Certify.Declaration
import CertiLean.Tactic.Names

/-!
# The world of a certified module

`certilean f` states for a function whose module applies closures the claim
`f.certified.refines : HeaderRouteClosuresModuleCallRefines …`, which has a premise on the closures
of functions that the module does not build (`RouteForeignClosuresAt`). The command
`certilean_world f` adds the claim over the closures of the functions of the module itself, where
this premise is a theorem (`EndToEnd.World.closuresRun`):

* `f.certified.members_refine`: the claim of every function of the module of `f`;
* `f.certified.world`: the world (`EndToEnd.HeaderWorld`) of the functions of the module that
  `lean_apply_n` may call for their closures (`callable`);
* `f.certified.refines_world`: the claim of `f` over the closures of this world, with no premise on
  closures (`EndToEnd.World.refines_ofModule`);
* `f.certified.refines_world_reached`, beside `f.certified.refines_reached`: the same at every memory
  reached from the initial memory of the program, with no premise on the arguments, and
  `f.certified.refines_world_reached_complete` beside `f.certified.refines_reached_complete`.

It reads the certificate only: the claim of every member is the proof of `f.certified.refines`
without its last arguments, which name `f`. The functions of the world are those of the module of
the certificate: the ones that `f` reaches by calls, those of the closures that these build, and the
requested ones. The closures of other functions stay outside. The command works for every function
with such a certificate when `lean_apply_n` may call a function of its module, and fails otherwise.

Lean's compiler makes a boxed version `g._boxed` of a function `g` with a scalar result or with a
parameter that is a scalar, borrowed or void, and every closure of `g` then has this version, which
takes and returns objects and releases the borrowed arguments. So a world with `g` alone says
nothing about the closures of `g` in a program: it needs `g._boxed`. A module has the boxed version
of a function when a body of the module partially applies this function.

The older closure routes come before the counted route in `certilean f`, and their claims ask for the
runs of closures in one fixed runtime, where no closure applies another one. So the command decides
a function without a certificate itself, by the counted route alone (`certifyCounted`):
`certilean_world f` in place of `certilean f` gives the claim over a world to the functions that
this route takes. `certilean_world f with_members [g, …]` takes the module of `f` and the functions
`g, …` of the file, also when no body of the module calls them, and in both forms the module has the
boxed versions of `f` and of the functions `g, …` (`boxedVersions`). So the world of `f` can hold
the closures of every function of the file whose module the route takes.
-/

namespace CertiLean.Tactic.Certify.RouteWorld

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The boxed versions that Lean's compiler made for the functions `names` of the current file
(`Lean.Compiler.LCNF.requiresBoxedVersion`). The closures of a function with a boxed version have
this version. -/
def boxedVersions (names : List Name) : CoreM (List Name) :=
  (names.map mkBoxedName).filterM fun name => return (← getLocalImpureDecl? name).isSome

/-- The certificates of `f` by the counted route at the recording `recording` (`CountedRoute.build`),
in one module with the functions `requested` and the boxed versions `boxed`. A boxed version that
the route rejects is left out, and a message says why: the ones that the reason of a rejection
names, or all of them when it names none. -/
def buildWith (f : Name) (recording : Recording) (requested boxed : List Name) :
    DecisionM Certified := do
  let prepared ← getEnv
  let mut kept := boxed
  let mut left : Array MessageData := #[]
  while !kept.isEmpty do
    match ← ExceptT.lift (CountedRoute.build f recording (requested ++ kept)).run with
    | .ok certified =>
      left.forM (logInfo ·)
      return certified
    | .error { reason, .. } =>
      setEnv prepared
      let named := kept.filter fun name => (reason.splitOn name.toString).length > 1
      let dropped := if named.isEmpty then kept else named
      left := left.push
        m!"certilean_world: the closures of {dropped} stay outside the world: {reason}"
      kept := kept.filter (!dropped.contains ·)
  let certified ← CountedRoute.build f recording requested
  left.forM (logInfo ·)
  return certified

/-- The certificates of `f` by the counted route alone, in one module with the functions `members`
of the current file and the boxed versions of `f` and of these functions that the route takes
(`boxedVersions`, `buildWith`): the recording and the bridge of `certifyDeclaration`, without the
routes that it tries before. -/
def certifyCounted (f : Name) (members : List Name := []) : DecisionM Certified := do
  let env ← getEnv
  let requested := (members.map (codeName env)).eraseDups.filter (· != codeName env f)
  let boxed ← boxedVersions (codeName env f :: requested)
  let (_, recording, _) ← prepareDeclaration f none (members ++ boxed)
  let f := codeName env f
  voidParameterCheck f recording (← buildWith f recording requested boxed)

/-- The theorem whose application is the claim of a module that applies closures. -/
def claimTheorem : Name :=
  ``Closing.Input.CalleeEntryReady.routeClosuresModuleCallRefines_linked

/-- The arguments of `claimTheorem` that name one function of the module: the declaration, its
membership, its body with the equation, its C function and the lookup. -/
def memberArguments : Nat := 6

/-- The argument of `e`, an application of a constant, at the binder `name` of its type. -/
def argumentAt (e : Expr) (name : Name) : MetaM Expr := do
  let names ← forallTelescope (← inferType e.getAppFn) fun binders _ =>
    binders.mapM fun binder => return (← binder.fvarId!.getDecl).userName
  let some index := names.findIdx? (·.eraseMacroScopes == name)
    | throwError "no argument {name} of{indentExpr e.getAppFn}"
  let some argument := e.getAppArgs[index]? | throwError "no argument {name} in{indentExpr e}"
  return argument

/-- The theorem whose application is the claim at the reached memories of such a module. -/
def reachedTheorem : Name := ``HeaderRouteClosuresModuleCallRefines.reachedRuns

/-- Whether `lean_apply_n` may call the C function of the member `inputE` of a module with the
function table `contextE` for a closure, by the checks of `Closing.ClosureCode.of_check`: the
kernel's evaluation of `Closing.builtCheck`, and the comparison of the C type of the function with
the type of the call. A function that takes or returns a scalar has another type. -/
def callable (contextE inputE : Expr) : MetaM Bool := do
  let declarationE := mkApp (mkConst ``Closing.Input.declaration) inputE
  unless ← Body.kernelTrue (mkApp3 (mkConst ``Closing.builtCheck) contextE declarationE
      (mkApp (mkConst ``Closing.Input.identifier) inputE)) do return false
  let parametersE ← mkAppM ``Array.toList #[← mkProjection declarationE `params]
  Body.kernelTrue <| mkApp2 (mkConst ``Source.Claim.typeBeq)
    (mkApp (mkConst ``ClightSemantics.functionType)
      (mkApp (mkConst ``Closing.Input.function) inputE))
    (mkApp (mkConst ``ClosureApplicationRuntimeLayer.calleeFunctionType)
      (← mkAppM ``List.length #[parametersE]))

/-- Adds `f.certified.members_refine`, `f.certified.world` and `f.certified.refines_world` from the
certificate `f.certified.refines` of a module that applies closures, and the claims at the reached
memories. It throws when `f` has no such certificate or `lean_apply_n` may call no function of the
module. -/
def addWorld (f : Name) : MetaM Unit := do
  let ns := certileanNamespace (← getEnv) f
  let refines := ns ++ `refines
  let some info := (← getEnv).find? refines | throwError "certilean_world: {f} has no certificate"
  let some value := info.value? (allowOpaque := true)
    | throwError "certilean_world: {refines} has no proof term"
  lambdaTelescope value fun binders proof => do
    let claim ← Meta.instantiateForall info.type binders
    unless claim.isAppOf ``HeaderRouteClosuresModuleCallRefines && proof.isAppOf claimTheorem do
      throwError "certilean_world: {refines} is not the claim of the counted route for a module that \
        applies closures"
    let #[needE, programE, contextE, membersE, staticsE, cellsE, valueE, globalsE, builtE,
        declarationsE, functionE, declarationE, codeE, externsE, smallTagsE] := claim.getAppArgs
      | throwError "unexpected claim{indentExpr claim}"
    let arguments := proof.getAppArgs
    let mappedE ← ContractModule.binderAt (← inferType proof.getAppFn) arguments.pop
    let some (_, lookup, _) := mappedE.eq? | throwError "unexpected premise{indentExpr mappedE}"
    let functionsE := lookup.appFn!
    let atBinders (name : Name) : Expr := mkAppN (mkConst name) binders
    let add (name : Name) (type proof : Expr) (doc : String) : MetaM Unit := do
      discard <| addTheorem name (← mkForallFVars binders type) (← mkLambdaFVars binders proof) doc
    -- The claim of every member: the proof without the arguments that name `f`.
    let worldType ← inferType (mkConst ``World.ofModule)
    let baseE := mkApp2 (mkConst ``externBase) externsE (mkApp (mkConst ``routeBase) programE)
    let data := #[needE, baseE, programE,
      ← argumentAt proof `projectionIds, ← argumentAt proof `tied, ← argumentAt proof `silent,
      contextE, membersE, staticsE, cellsE, valueE, globalsE, builtE, declarationsE, externsE,
      smallTagsE, functionsE]
    let membersRefine := ns ++ `members_refine
    add membersRefine (← ContractModule.binderAt worldType data)
      (mkAppN proof.getAppFn (arguments.extract 0 (arguments.size - memberArguments)))
      s!"Every function of the module of `{f}` has the claim of the counted route for a module that \
        applies closures, that of `{refines}`."
    -- The members that `lean_apply_n` may call for their closures.
    let some (_, inputs) := membersE.listLit? | throwError "unexpected module{indentExpr membersE}"
    let members ← inputs.mapM fun input => do
      let nameE ← mkProjection (mkApp (mkConst ``Closing.Input.declaration) input) `name
      let some name ← Body.decodeName nameE | throwError "no name for the member{indentExpr input}"
      return { (default : Module.Member) with name, input }
    let names ← members.filterMapM fun { name, input, .. } => do
      return if ← callable contextE input then some name else none
    if names.isEmpty then
      throwError "certilean_world: `lean_apply_n` may call no function of the module of {f}"
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputs.head!]
    let targets ← Module.memberTargets members.toArray functionsE namesNodupE
    let data := data ++ #[atBinders membersRefine, ← mkListLit (mkConst ``Name) (names.map toExpr)]
    let data := data.push (← CountedRoute.builtCode (← ContractModule.binderAt worldType data) names
      members (targets programE))
    -- The world, and the claim of `f` over it.
    let world := ns ++ `world
    let worldE := mkAppN (mkConst ``World.ofModule) data
    addDefinition world
      (← mkForallFVars binders (← mkAppM ``HeaderWorld #[needE, programE, externsE]))
      (← mkLambdaFVars binders worldE)
      s!"The world of the functions {names} of the module of `{f}`: those whose closures \
        `lean_apply_n` may call (`EndToEnd.World.ofModule`)."
    let proof := mkAppN (mkConst ``World.refines_ofModule)
      (data ++ #[functionE, declarationE, codeE, atBinders refines])
    let type := (← inferType proof).replace fun e =>
      if e == worldE then some (atBinders world) else none
    let refinesWorld := ns ++ `refines_world
    add refinesWorld type proof
      s!"The claim `{refines}` over the closures of the functions {names} of the module itself \
        (`{world}`), with no premise on closures (`EndToEnd.World.refines_ofModule`)."
    -- The claims at the reached memories, by the premises of those of `f`.
    for suffix in ["_reached", "_reached_complete"] do
      let some info := (← getEnv).find? (refines.appendAfter suffix) | continue
      let some value := info.value? (allowOpaque := true) | continue
      let proof := value.beta binders
      unless proof.isAppOf reachedTheorem do continue
      let premiseE ← argumentAt proof `premise
      let claimE := atBinders refinesWorld
      forallTelescope (← inferType claimE) fun atDepth _ => do
        let reached ← mkAppM ``RouteWarmModuleCallRefinesAt.reachedRuns
          #[mkApp premiseE atDepth[0]!, mkAppN claimE atDepth]
        add (refinesWorld.appendAfter suffix) (← mkForallFVars atDepth (← inferType reached))
          (← mkLambdaFVars atDepth reached)
          s!"The claim `{refines.appendAfter suffix}` over the closures of the functions {names} of \
            the module itself (`{world}`), with no premise on closures and none on the arguments: \
            `{refinesWorld}` at the reached memories (`EndToEnd.CountedStaticReachedRunsAt`)."

/-- `certilean_world f`, for a function whose module applies closures, adds
`f.certified.members_refine`, the world `f.certified.world` of the functions of the module and
`f.certified.refines_world`, the claim of `f` over the closures of this world, with no premise on
closures, also at the reached memories (`addWorld`), and runs `#assert_axioms` on the claim.

After `certilean f` it reads that certificate, which has to be one of the counted route. Without a
certificate it decides `f` by the counted route alone, in one module with the functions `g, …` of
the current file with `certilean_world f with_members [g, …]`, and with the boxed versions of all of
them, which their closures have (`certifyCounted`). When it fails it adds nothing. -/
syntax (name := certileanWorld) "certilean_world " ident (" with_members " "[" ident,* "]")? : command

elab_rules : command
  | `(certilean_world $id $[with_members [$members,*]]?) => do
    let f ← Command.liftCoreM <| resolveConst id
    let members ← ((members.map (·.getElems)).getD #[]).toList.mapM fun member =>
      Command.liftCoreM (resolveConst member)
    let saved ← getEnv
    let refines := certileanNamespace saved f ++ `refines
    try
      if saved.contains refines then
        unless members.isEmpty do
          throwError "certilean_world: with_members asks for a new certificate, and {refines} exists"
      else if let .error rejection ← Command.liftTermElabM (certifyCounted f members).run then
        throwError "certilean_world: {rejection.phase}: {rejection.reason}"
      Command.liftTermElabM <| addWorld f
    catch error =>
      setEnv saved
      throw error
    Axioms.assertAxioms #[refines.appendAfter "_world"] Axioms.defaultAllowed

end CertiLean.Tactic.Certify.RouteWorld
