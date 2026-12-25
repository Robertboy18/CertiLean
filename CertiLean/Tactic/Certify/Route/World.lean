/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.World
import CertiLean.Tactic.Certify.Declaration
import CertiLean.Base.Names

/-!
# The world of a certified module

`certilean f` states for a function whose module applies closures the claim
`f.certified.refines : HeaderRouteClosuresModuleCallRefines …`, which has a premise on the closures
of functions that the module does not build (`RouteForeignClosuresAt`). The command
`certilean_world f` adds the claim over the closures of the functions of the module itself, where
this premise is a theorem (`EndToEnd.World.closuresRun`):

* `f.certified.members_refine`: the claim of every function of the module of `f`;
* `f.certified.world`: the world (`EndToEnd.HeaderWorld`) of the model-callable members of the module
  (`callable`);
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
  ``Closing.Input.routeClosuresModuleCallRefines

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

/-- Whether the model of `lean_apply_n` may call the C function of the member `inputE` of a module with the
function table `contextE` for a closure, by the checks of `Closing.ClosureCode.of_check`: the
kernel's evaluation of `Closing.builtCheck`, and the comparison of the C type of the function with
the type of the call. A function that takes or returns a scalar has another type.
A borrowed object parameter can pass this check even though Lean selects the boxed version
for partial application. Membership does not establish which code pointers the compiler stores. -/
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

/-- Specialize a world member to complete caller placements, keeping the
table values and their typing proofs before the code map and nesting depth. -/
private def programClaim (claim name : Name) (arity : Nat) : MetaM Unit := do
  let proof := mkConst claim
  forallBoundedTelescope (← inferType proof) (some arity) fun outer type => do
    forallBoundedTelescope type (some 3) fun args _ => do
      let #[codes, pointers, depth] := args | throwError "unexpected world claim"
      let atMap ← mkLambdaFVars #[codes, pointers] (mkAppN proof (outer ++ args))
      let run ← mkAppM ``RouteWarmModuleCallRefinesAt.programRuns #[atMap]
      let value ← mkLambdaFVars (outer.push depth) run
      discard <| addTheorem name (← inferType value) value
        s!"The claim `{claim}` at complete placements, with pointers from the program."

/-- A supplemental claim can share a whole checked proof with its second
recording. Read the body at that name for the constructor arguments, but
only for a single theorem reference with exactly the same statement. -/
private def claimBody? (info : ConstantInfo) : MetaM (Option (Name × Expr)) := do
  let some body := info.value? (allowOpaque := true) | return none
  if let .const proof [] := body then
    if let some (.thmInfo shared) := (← getEnv).find? proof then
      if shared.type == info.type then return some (proof, shared.value)
  return some (info.name, body)

/-- Adds `members_refine`, `world` and `refines_world` under `ns` from the
certificate `refines` of a module that applies closures, and the claims at the reached
memories. It throws when `f` has no such certificate or `lean_apply_n` may call no function of the
module (in local mode, returns empty lists for the latter). Returns the callable names and the
claims by member. With `specialize`, instantiate
`members_refine` once per remaining member, using the same world and checked call table. -/
private def claimsFrom (f ns refines : Name) (specialize : Bool) (localOnly := false) :
    MetaM (List Name × List (Name × Name)) := do
  let some info := (← getEnv).find? refines | throwError "certilean_world: {f} has no certificate"
  let some (_, value) ← claimBody? info
    | throwError "certilean_world: {refines} has no proof term"
  lambdaTelescope value fun binders proof => do
    let claim ← Meta.instantiateForall info.type binders
    unless claim.isAppOf ``HeaderRouteClosuresModuleCallRefines && proof.isAppOf claimTheorem do
      throwError "certilean_world: {refines} is not the claim of the counted route for a module that \
        applies closures"
    let #[needE, programE, contextE, membersE, staticsE, cellsE, valueE, globalsE, builtE,
        declarationsE, functionE, declarationE, codeE, externsE, smallTagsE] := claim.getAppArgs
      | throwError "unexpected claim{indentExpr claim}"
    -- The model-callable members, including any compatible borrowed signatures.
    let some (_, inputs) := membersE.listLit? | throwError "unexpected module{indentExpr membersE}"
    let members ← inputs.mapM fun input => do
      let nameE ← mkProjection (mkApp (mkConst ``Closing.Input.declaration) input) `name
      let some name ← Body.decodeName nameE | throwError "no name for the member{indentExpr input}"
      return { (default : Module.Member) with name, input }
    let names ← members.filterMapM fun { name, input, .. } => do
      return if ← callable contextE input then some name else none
    if names.isEmpty then
      if localOnly then return ([], [])
      throwError "certilean_world: `lean_apply_n` may call no function of the module of {f}"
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
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputs.head!]
    let targets ← Module.memberTargets members.toArray functionsE namesNodupE
    let data := data ++ #[atBinders membersRefine, ← mkListLit (mkConst ``Name) (names.map toExpr)]
    let codeType ← ContractModule.binderAt worldType data
    let codeProof ← CountedRoute.builtCode codeType names members (targets programE)
    let codeProof ← if specialize then do
        let name := ns ++ `world_code
        add name codeType codeProof
          s!"The model-callable members of the module of `{f}` at every code map of its program."
        pure (atBinders name)
      else pure codeProof
    let data := data.push codeProof
    -- The world, and the claim of `f` over it.
    let world := ns ++ `world
    let worldE := mkAppN (mkConst ``World.ofModule) data
    addDefinition world
      (← mkForallFVars binders (← mkAppM ``HeaderWorld #[needE, programE, externsE]))
      (← mkLambdaFVars binders worldE)
      s!"The world of the model-callable members {names} of the module of `{f}` \
        (`EndToEnd.World.ofModule`)."
    let addClaim (name : Name) (fn decl code claim : Expr) (doc : String) : MetaM Unit := do
      let proof := mkAppN (mkConst ``World.refines_ofModule) (data ++ #[fn, decl, code, claim])
      let type := (← inferType proof).replace fun e =>
        if e == worldE then some (atBinders world) else none
      add name type proof doc
    let refinesWorld := ns ++ `refines_world
    addClaim refinesWorld functionE declarationE codeE (atBinders refines)
      s!"The claim `{refines}` over the closures of the functions {names} of the module itself \
        (`{world}`), with no premise on closures (`EndToEnd.World.refines_ofModule`)."
    -- A grafted certificate can lack the original reached claims. Derive the run
    -- directly at the program's symbols using the checked world at each depth.
    if localOnly then
      programClaim refinesWorld (ns ++ `program_runs) binders.size
      return (names, [(f, refinesWorld)])
    -- The claims at the reached memories, by the premises of those of `f`.
    for suffix in ["_reached", "_reached_complete"] do
      let some info := (← getEnv).find? (refines.appendAfter suffix) | continue
      let some (_, value) ← claimBody? info | continue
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
    let mut claims := [(f, refinesWorld)]
    if specialize then
      let decls := inputs.map (mkApp (mkConst ``Closing.Input.declaration))
      for member in members.tail, i in [1:members.length] do
        let input := member.input
        let decl := decls[i]!
        let code := mkApp (mkConst ``Closing.Input.code) input
        let fn := mkApp (mkConst ``Closing.Input.function) input
        let ready := mkConst (ns ++ `callee ++ member.name ++ `ready)
        let entry := mkApp2 (mkConst ``Closing.Input.RouteCalleeReady.toCalleeEntryReady) input ready
        let value := mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.value) input entry
        let mem ← Module.memAt (← inferType decl) decls i
        let claim := mkAppN (atBinders membersRefine)
          #[decl, mem, code, value, fn, Module.lookupOf member]
        let name := ns ++ `callee ++ member.name ++ `refines_world
        addClaim name fn decl code claim
          s!"The claim for `{member.name}` over the closures of `{world}` by `{membersRefine}`."
        claims := (member.name, name) :: claims
    return (names, claims.reverse)

/-- Reuse a counted claim, including one grafted beside an earlier verdict, for the
module's own callable functions. Audit both the general and complete placement claims. -/
def localClaims (f ns refines : Name) : Term.TermElabM (List Name) := do
  let (names, _) ← claimsFrom f ns refines false true
  if names.isEmpty then return []
  let claims := [ns ++ `refines_world, ns ++ `program_runs]
  let .ok _ ← (auditedAxioms claims).run
    | throwError "certilean_world: the local claims of {f} failed the axiom audit"
  return names

/-- Specialize a graph or held-heap claim using the very same world as the entry.
The static graph proof supplies the two table arguments of its held-heap claim. -/
def callerClaim (ns source : Name) (graph : Bool) : Term.TermElabM Unit := do
  let some world := (← getConstInfo (ns ++ `world)).value?
    | throwError "missing local world"
  let info ← getConstInfo source
  let name := ns ++ (if graph then `graph_runs else `held_runs)
  let arity := world.getNumHeadLambdas
  forallBoundedTelescope info.type (some (if graph then 0 else arity)) fun outer _ => do
    let args ← if graph && arity != 0 then do
        let some (origin, proof) ← claimBody? info | throwError "missing graph proof"
        let some held := proof.find? (·.isAppOfArity (origin.getPrefix ++ `refines_built) arity)
          | throwError "missing table values"
        pure held.getAppArgs
      else pure outer
    let module := world.beta args
    unless module.isAppOf ``World.ofModule do throwError "unexpected local world"
    let calls ← mkAppM ``World.calls #[mkAppN (mkConst (ns ++ `world)) args]
    let claim := mkAppN (mkConst source) outer
    forallBoundedTelescope (← inferType claim) (some 1) fun codes _ => do
      let other := codes[0]!
      let run ← if graph then pure (mkApp claim other) else do
        let program ← argumentAt module `program
        let context ← argumentAt module `context
        pure (mkApp2 claim (mkApp3 (mkConst ``codePointerMap) program context other)
          (mkApp3 (mkConst ``codePointers_codePointerMap) program context other))
      let run := mkApp run calls
      forallBoundedTelescope (← inferType run) (some 1) fun depth _ => do
        let callbacks := mkAppN (mkConst ``World.moduleCallbacks)
          (module.getAppArgs ++ codes ++ depth)
        let value ← mkLambdaFVars (outer ++ codes ++ depth) (mkApp2 run depth[0]! callbacks)
        discard <| addTheorem name (← inferType value) value
          s!"The caller claim `{source}` with callbacks proved by the local world."
  let .ok _ ← (auditedAxioms [name]).run | throwError "failed caller world audit"

/-- Instantiate any member of a table-free world on every graph over its empty
initial heap. A second root can supply the callback, even if the member never
constructs it. The pointer map resolves symbols in the same checked program. -/
def graphOfWorld (ns claim name : Name) : Term.TermElabM Bool := do
  let some world := (← getConstInfo (ns ++ `world)).value? | throwError "missing world"
  unless world.isAppOf ``World.ofModule do return false
  let members ← argumentAt world `members
  let some (_, input :: _) := members.listLit? | throwError "no module inputs"
  let context ← argumentAt world `context
  let program := mkApp (mkConst ``Closing.Input.program) input
  let empty := mkApp3 (mkConst ``Closing.emptyTables) members
    (mkApp (mkConst ``Concrete.CheckedProgram.input) program) (← argumentAt world `value)
  let found := mkApp (mkConst ``Closing.Input.emptyInitialWorld) input
  forallBoundedTelescope (← inferType (mkConst claim)) (some 3) fun args _ => do
    let #[other, _, depth] := args | throwError "unexpected world claim"
    let resolved := mkApp3 (mkConst ``codePointerMap) program context other
    let pointers := mkApp3 (mkConst ``codePointers_codePointerMap) program context other
    let run := mkApp3 (mkConst claim) resolved pointers depth
    let graph ← mkAppM ``RouteWarmModuleCallRefinesAt.graphRuns #[run, empty, found]
    let value ← mkLambdaFVars #[other, depth] (← instantiateMVars graph)
    discard <| addTheorem name (← inferType value) value
      s!"Every caller graph over the empty initial world with callbacks of `{ns ++ `world}`."
  let .ok _ ← (auditedAxioms [name]).run | throwError "failed graph world audit"
  return true

/-- Prove the shared member's graph claim when there are no tables. Otherwise
keep the typed table parameters and prove its runs at complete placements. -/
def sharedCaller (ns claim : Name) : Term.TermElabM (String × Name) := do
  let graph := claim.appendAfter "_graph"
  if ← graphOfWorld ns claim graph then return ("closureWorldGraph", graph)
  let some world := (← getConstInfo (ns ++ `world)).value? | throwError "missing world"
  let reached := claim.appendAfter "_program_runs"
  programClaim claim reached world.getNumHeadLambdas
  let .ok _ ← (auditedAxioms [reached]).run | throwError "failed shared world audit"
  return ("closureWorldReached", reached)

/-- Instantiate any member of the world at a checked static plan. Reuse the proof arguments of
the ordinary static claim and check them against this same program and its resolved map. -/
private def staticMember (member name statics : Name) : Term.TermElabM Unit := do
  let some (_, proof) ← claimBody? (← getConstInfo statics)
    | throwError "no proof for {statics}"
  unless proof.isAppOf ``HeaderRouteClosuresModuleCallRefines.staticRuns do
    throwError "expected a static claim for a module applying closures"
  let arg := argumentAt proof
  let source ← arg `refines
  let #[values, typed] := source.getAppArgs | throwError "expected closed terms and their types"
  let claim := mkApp2 (mkConst member) values typed
  forallBoundedTelescope (← inferType claim) (some 3) fun args _ => do
    let #[codes, _, depth] := args | throwError "unexpected world claim"
    let input ← arg `input
    let program := mkApp (mkConst ``Closing.Input.program) input
    let context ← arg `context
    let resolved := mkApp3 (mkConst ``codePointerMap) program context codes
    let pointers := mkApp3 (mkConst ``codePointers_codePointerMap) program context codes
    let coded ← mkAppM ``StaticPlan.Named.codesAt #[← arg `named, pointers]
    let run := mkApp3 claim resolved pointers depth
    let rule := ``RouteWarmModuleCallRefinesAt.staticRuns
    let chosen := [(`input, input), (`plan, ← arg `plan), (`names, ← arg `names),
      (`members, ← arg `members), (`sound, ← arg `sound), (`coded, coded),
      (`reads, ← arg `reads), (`objects, ← arg `objects), (`refines, run)]
    let arguments ← StaticInitial.argumentNames rule
    let application ← mkAppOptM rule (arguments.map (List.lookup · chosen))
    let value ← mkLambdaFVars #[codes, depth] (← instantiateMVars application)
    discard <| addTheorem name (← inferType value) value
      s!"The calls of `{member}` from the checked statics of `{statics}`."
  let .ok _ ← (auditedAxioms [name]).run | throwError "failed static world audit"

/-- Specialize the local entry at its checked static plan. -/
def staticClaim (ns statics : Name) : Term.TermElabM Unit :=
  staticMember (ns ++ `refines_world) (ns ++ `static_runs) statics

/-- The shared program has one plan for every member's tables, including
callees whose own entry certificate has a different set of statics. -/
def sharedStatic (ns claim : Name) : Term.TermElabM (Option (String × Name)) := do
  let statics := ns ++ `refines_initial_statics
  unless (← getEnv).contains statics do return none
  let name := claim.appendAfter "_static"
  staticMember claim name statics
  return some ("closureWorldStatic", name)

/-- Build a world from the ordinary counted certificate of the entry. -/
def addClaims (f : Name) (specialize : Bool) :
    MetaM (List Name × List (Name × Name)) := do
  let ns := certileanNamespace (← getEnv) f
  claimsFrom f ns (ns ++ `refines) specialize

/-- Add the claims for the primary function alone. -/
def addWorld (f : Name) : MetaM Unit :=
  discard <| addClaims f false

/-- Select members on one evaluation, including compiler helpers and boxed entries. The
application must be in the module, even when the primary function calls it indirectly. -/
def select (recording : Recording) (roots : List Name) : DecisionM (Name × List Name) := do
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | reject "K (kernel evaluation)" "cannot evaluate the closure program"
  let candidates := roots.filterMap fun root => do
    let members ← (CountedRoute.candidate root recording evaluation).toOption
    let bodies := CertiLean.bodiesOf (CountedRoute.declarationsOf evaluation members)
    return (root, CountedRoute.closureUse bodies == .applies)
  let some (first, _) := candidates.find? (·.2)
    | reject "S (selection)" "no counted member applies a closure"
  let others := (candidates.map Prod.fst).erase first
  if (CountedRoute.candidate first recording evaluation others).isOk then return (first, others)
  -- Some individually supported functions require incompatible switches.
  let mut kept := []
  for root in others do
    if (CountedRoute.candidate first recording evaluation (root :: kept)).isOk then
      kept := root :: kept
  return (first, kept.reverse)

/-- Certify one module and audit the specializations of its single proof for all members. -/
def certifyWorld (f : Name) (recording : Recording) (roots : List Name) :
    DecisionM (List Name × List (Name × Name)) := do
  discard <| voidParameterCheck f recording (← CountedRoute.build f recording roots)
  let result ← inPhase "G (closure world)" (addClaims f true)
  discard <| auditedAxioms (result.2.map Prod.snd)
  return result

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
