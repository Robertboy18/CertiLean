/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Names
public import CertiLean.EndToEnd.Closing.Closure.World
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Declaration
public import CertiLean.Tactic.Certify.Route.Callable

/-!
# The world of a certified module

`certilean f` states for a function whose module applies closures the claim
`f.certified.refines : HeaderRouteClosuresModuleCallRefines …`, which has a premise on the closures
of functions that the module does not build (`RouteForeignClosuresAt`). The command
`certilean_world f` adds the claim over the closures of the functions of the module itself, where
this premise is a theorem (`EndToEnd.World.closuresRun`):

* `f.certified.members_refine`: the claim of every function of the module of `f`;
* `f.certified.world_code`: the C functions of the model-callable members of the module (`callable`)
  at every code map of its program. The kernel evaluates their checks here, once for all claims
  below;
* `f.certified.world`: the world (`EndToEnd.HeaderWorld`) of these members;
* `f.certified.refines_world`: the claim of `f` over the closures of this world, with no premise on
  closures (`EndToEnd.World.refines_ofModule`);
* `f.certified.refines_world_reached`, beside `f.certified.refines_reached`: the same at every memory
  reached from the initial memory of the program, with no premise on the arguments, and
  `f.certified.refines_world_reached_complete` beside `f.certified.refines_reached_complete`.

It reads the certificate only: the claim of every member is the proof of `f.certified.refines`
without its last arguments, which name `f`. Each claim of the world has the leading binders of that
certificate: the relation of answers of a module with calls of the tables of standard externs
(`Answers`), and the values of its closed terms with their types. The functions of the world are those of the module of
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

public meta section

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

/-- What `build` certifies for a module with the boxed versions `boxed`, for example by the counted
route (`CountedRoute.build`). A boxed version that `build` rejects is left out, and a message says
why: the ones that the reason of a rejection names, or all of them when it names none. -/
def buildWith {α : Type} (build : List Name → DecisionM α) (boxed : List Name) : DecisionM α := do
  let prepared ← getEnv
  let mut kept := boxed
  let mut left : Array MessageData := #[]
  while !kept.isEmpty do
    match ← ExceptT.lift (build kept).run with
    | .ok certified =>
      left.forM (logInfo ·)
      return certified
    | .error { reason, .. } =>
      setEnv prepared
      let named := kept.filter fun name => (reason.splitOn name.toString).length > 1
      let dropped := if named.isEmpty then kept else named
      left := left.push
        m!"the closures of {dropped} stay outside the world: {reason}"
      kept := kept.filter (!dropped.contains ·)
  let certified ← build []
  left.forM (logInfo ·)
  return certified

/-- What `build` certifies for `f` in one module with the functions `members` of the current file and
the boxed versions of `f` and of these functions that it takes (`boxedVersions`, `buildWith`). It
gets the name of the code of `f`, the recording and the other functions of the module. The recording
and its bridge are those of `certifyDeclaration`. -/
def certifyWith {α : Type} (build : Name → Recording → List Name → DecisionM α) (f : Name)
    (members : List Name := []) : DecisionM α := do
  let env ← getEnv
  let requested := (members.map (codeName env)).eraseDups.filter (· != codeName env f)
  let boxed ← boxedVersions (codeName env f :: requested)
  let (_, recording, _) ← prepareDeclaration f none (members ++ boxed)
  buildWith (fun boxed => build (codeName env f) recording (requested ++ boxed)) boxed

/-- The certificates of `f` by the counted route alone, in one module with the functions `members`
(`certifyWith`), without the routes that `certifyDeclaration` tries before. -/
def certifyCounted (f : Name) (members : List Name := []) : DecisionM Certified :=
  certifyWith (fun f recording roots => do
    voidParameterCheck f recording (← CountedRoute.build f recording roots)) f members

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

/-- The value of the Boolean check `check` in the kernel. A check that the kernel does not reduce to
`true` or `false` is an error: it has a constant that the environment does not have, or it is no
closed term, and says nothing about the claim that depends on it. -/
def kernelDecides (check : Expr) : MetaM Bool := do
  match (← Body.kernelWhnf check).constName? with
  | some ``Bool.true => return true
  | some ``Bool.false => return false
  | _ => throwError "the kernel does not decide the check{indentExpr check}"

/-- Whether the model of `lean_apply_n` may call the C function of the member `inputE` of a module with the
function table `contextE` for a closure, by the checks of `Closing.ClosureCode.of_check`: the
kernel's evaluation of `Closing.builtCheck`, and the comparison of the C type of the function with
the type of the call. A function that takes or returns a scalar has another type.
A borrowed object parameter can pass this check even though Lean selects the boxed version
for partial application. Membership does not establish which code pointers the compiler stores. -/
def callable (contextE inputE : Expr) : MetaM Bool :=
  kernelDecides (mkApp2 (mkConst ``callableCheck) contextE inputE)

/-- Specialize a world member to complete caller placements, keeping the relation of answers, the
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
def claimBody? (info : ConstantInfo) : MetaM (Option (Name × Expr)) := do
  let some body := info.value? (allowOpaque := true) | return none
  if let .const proof [] := body then
    if let some (.thmInfo shared) := (← getEnv).find? proof then
      if shared.type == info.type then return some (proof, shared.value)
  return some (info.name, body)

/-- The claims of a certificate at the reached memories, by the end of their names. -/
def reachedSuffixes : List String := ["_reached", "_reached_complete"]

/-- The claim `claim` over a world, and beside it those at the reached memories that `env` has
(`claimsFrom`). None of them uses another one. -/
def withReached (env : Environment) (claim : Name) : List Name :=
  claim :: (reachedSuffixes.map claim.appendAfter).filter env.contains

/-- Adds `members_refine`, `world_code`, `world` and `refines_world` under `ns` from the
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
  lambdaTelescope value fun given proof => do
    -- The last two are a base runtime and its premise. In the theorems below they come before the values of the closed
    -- terms, after the relation of answers.
    unless proof.isAppOf claimTheorem && given.size ≥ 2 do
      throwError "certilean_world: {refines} is not the claim of the counted route for a module that \
        applies closures"
    let (values, runtime) := (given.pop.pop, given.extract (given.size - 2) given.size)
    let answers := if Answers.quantified info.type then 1 else 0
    let binders := values.extract 0 answers ++ runtime ++ values.extract answers values.size
    let claim ← Meta.instantiateForall info.type values
    unless claim.isAppOf ``HeaderRouteClosuresModuleCallRefines do
      throwError "certilean_world: {refines} is not the claim of the counted route for a module that \
        applies closures"
    let #[needE, programE, contextE, membersE, staticsE, cellsE, valueE, globalsE, builtE,
        declarationsE, functionE, declarationE, codeE, externsE, smallTagsE, _] := claim.getAppArgs
      | throwError "unexpected claim{indentExpr claim}"
    -- The model-callable members, including any compatible borrowed signatures.
    let some (_, inputs) := membersE.listLit? | throwError "unexpected module{indentExpr membersE}"
    let members ← inputs.mapM fun input => do
      let nameE ← mkProjection (mkApp (mkConst ``Closing.Input.declaration) input) `name
      let some name ← Body.decodeName nameE | throwError "no name for the member{indentExpr input}"
      return { (default : Module.Member) with name, input }
    let names ← callableNames contextE membersE members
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
    let baseE := runtime[0]!
    let data := #[needE, baseE, programE,
      ← argumentAt proof `projectionIds, ← argumentAt proof `tied, ← argumentAt proof `silent,
      contextE, membersE, staticsE, cellsE, valueE, globalsE, builtE, declarationsE, externsE,
      smallTagsE, functionsE, ← argumentAt proof `inPlace]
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
    let code := ns ++ `world_code
    add code codeType (← CountedRoute.builtCode codeType names members (targets programE))
      s!"The C functions of the model-callable members {names} of the module of `{f}` at every code \
        map of its program (`EndToEnd.Closing.BuiltCode`)."
    let data := data.push (atBinders code)
    -- The world, and the claim of `f` over it.
    let world := ns ++ `world
    let worldE := mkAppN (mkConst ``World.ofModule) data
    addDefinition world
      (← mkForallFVars binders (← mkAppM ``HeaderWorld #[needE, programE, baseE]))
      (← mkLambdaFVars binders worldE)
      s!"The world of the model-callable members {names} of the module of `{f}` \
        (`EndToEnd.World.ofModule`)."
    let addClaim (name : Name) (fn decl code claim : Expr) (doc : String) : MetaM Unit := do
      let proof := mkAppN (mkConst ``World.refines_ofModule) (data ++ #[fn, decl, code, claim])
      let type := (← inferType proof).replace fun e =>
        if e == worldE then some (atBinders world) else none
      add name type proof doc
    let refinesWorld := ns ++ `refines_world
    addClaim refinesWorld functionE declarationE codeE (mkAppN (mkConst refines) given)
      s!"The claim `{refines}` over the closures of the functions {names} of the module itself \
        (`{world}`), with no premise on closures (`EndToEnd.World.refines_ofModule`)."
    -- A grafted certificate can lack the original reached claims. Derive the run
    -- directly at the program's symbols using the checked world at each depth.
    if localOnly then
      programClaim refinesWorld (ns ++ `program_runs) binders.size
      return (names, [(f, refinesWorld)])
    -- The claims at the reached memories, by the premises of those of `f`.
    for suffix in reachedSuffixes do
      let some info := (← getEnv).find? (refines.appendAfter suffix) | continue
      let some (_, value) ← claimBody? info
        | throwError "certilean_world: {info.name} has no proof term"
      let proof := value.beta binders
      unless proof.isAppOf reachedTheorem do
        noteOtherForm (refinesWorld.appendAfter suffix) s!"the proof of {refines.appendAfter suffix}" proof
        continue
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
  -- A graph claim fixes the values of the tables and keeps the relation of answers and the base runtime.
  let kept := if !graph then arity else Answers.leading info.type
  forallBoundedTelescope info.type (some kept) fun outer _ => do
    let args ← if graph && arity != kept then do
        let some (origin, proof) ← claimBody? info | throwError "missing graph proof"
        let built := origin.modifyBase Name.getPrefix ++ `refines_built
        let some held := (proof.beta outer).find?
            (·.isAppOfArity built arity)
          | throwError "the proof of {source} does not use {built}, \
              which fixes its tables"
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
def graphOfWorld (ns claim name : Name) : Term.TermElabM Bool := Answers.scopeOf (ns ++ `world) do
  let info ← getConstInfo (ns ++ `world)
  let some value := info.value? | throwError "missing world"
  let world := value.beta (← Answers.argumentsOf info.type).1
  unless world.isAppOf ``World.ofModule do return false
  let members ← argumentAt world `members
  let some (_, input :: _) := members.listLit? | throwError "no module inputs"
  let context ← argumentAt world `context
  let program := mkApp (mkConst ``Closing.Input.program) input
  let empty := mkApp3 (mkConst ``Closing.emptyTables) members
    (mkApp (mkConst ``Concrete.CheckedProgram.input) program) (← argumentAt world `value)
  let found := mkApp (mkConst ``Closing.Input.emptyInitialWorld) input
  let claimE ← Answers.constE claim
  forallBoundedTelescope (← inferType claimE) (some 3) fun args _ => do
    let #[other, _, depth] := args | throwError "unexpected world claim"
    let resolved := mkApp3 (mkConst ``codePointerMap) program context other
    let pointers := mkApp3 (mkConst ``codePointers_codePointerMap) program context other
    let run := mkApp3 claimE resolved pointers depth
    let graph ← mkAppM ``RouteWarmModuleCallRefinesAt.graphRuns #[run, empty, found]
    let value ← mkLambdaFVars #[other, depth] (← instantiateMVars graph)
    discard <| Answers.addTheorem name (← inferType value) value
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
private def staticMember (member name statics : Name) : Term.TermElabM Unit := Answers.scopeOf statics do
  let info ← getConstInfo statics
  let some (_, value) ← claimBody? info | throwError "no proof for {statics}"
  let proof := value.beta (← Answers.argumentsOf info.type).1
  unless proof.isAppOf ``HeaderRouteClosuresModuleCallRefines.staticRuns do
    throwError "expected a static claim for a module applying closures"
  let arg := argumentAt proof
  let source ← arg `refines
  -- The closed terms and their types come after the relation of answers.
  let values := source.getAppArgs.toSubarray (if Answers.quantified info.type then 1 else 0)
  let claim := mkAppN (← Answers.constE member) values.toArray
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
    let application ← StaticInitial.atChosen rule chosen
    let value ← mkLambdaFVars #[codes, depth] (← instantiateMVars application)
    discard <| Answers.addTheorem name (← inferType value) value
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
  let env ← getEnv
  discard <| auditedAxioms (result.2.flatMap fun (_, claim) => withReached env claim)
  return result

/-- `certilean_world f`, for a function whose module applies closures, adds
`f.certified.members_refine`, the world `f.certified.world` of the functions of the module and
`f.certified.refines_world`, the claim of `f` over the closures of this world, with no premise on
closures, also at the reached memories (`addWorld`), and runs `#assert_axioms` on these claims
(`withReached`).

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
      let claims := withReached (← getEnv) (refines.appendAfter "_world")
      Axioms.assertAxioms claims.toArray Axioms.defaultAllowed
    catch error =>
      setEnv saved
      throw error

end CertiLean.Tactic.Certify.RouteWorld
