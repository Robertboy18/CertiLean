/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Run.Cases
public import CertiLean.Simulation.Concrete.Body.RunClosed
public import CertiLean.Simulation.Concrete.Body.RunValidate
public import CertiLean.Simulation.Concrete.Body.StaticsRunCases
public import CertiLean.Tactic.Body.ProfileClosed
public import CertiLean.Tactic.Certify.Counted
public import CertiLean.Tactic.Certify.Once
public import CertiLean.Tactic.Certify.Statics

/-!
# The run-check route of `certilean`

A body of the line route (`Closing.Input.LineCalleeReady`) with a nonpersistent decrement
`dec x 1 c false` (`lean_dec` when `c`, `lean_dec_ref` otherwise), which the counted route rejects
(its claim knows only `CountsReady 0` at the caller, so no decrement there may be final), is
certified when it passes the run check `BodyProfile.checkRun` on its parameters, all owned:
projections, constructors with fields, scalar literals, increments, decrements of owned locals
that may free their object, byte `cases`, returns and full applications of the other functions
of its module (`memberCalls`), and every object it releases is a constructor (`candidate`). The
input is evaluated under `Config.lp64InlineClosure`, whose header declares `lean_dec` and
`lean_dec_ref` as external functions, so the release facts of the check hold
(`ReleaseFacts.of_inlineBuild`) and so does its header certificate of the external
decrement declarations (`EndToEnd.inlineDecrementHeader`), which takes `lean_dec`.
`certify?` adds

* `f.certified.inline_closure`: the input is evaluated with the inline-closure header;
* `f.certified.run_ready`: `BodyProfile.checkRun … = true` of the body under the profile
  `BodyProfile.header` of the program certificate, over the generated callee
  `Closing.Input.LineCalleeReady.callee` at `Closing.Input.headerProgram` and
  `Closing.Input.headerRuntime`, from the headroom `plan` computes to `0`, by one kernel
  evaluation;
* `f.certified.refines`: `ArgumentsCountedRefines` at the header program, runtime and projection
  identifiers, from `BodyProfile.checkRun_argumentsCountedRefines`, with the premise `premise`
  (`Runtime.ArgumentsReady` of the arguments) and the caller's `CountsReady` at that headroom;
  its check `globalsAbsent` (no identifier of a definition of the program is a local of the
  function) is one more kernel evaluation inside this theorem.

A body that calls the other functions of its module is checked under the profile
`BodyProfile.headerClosed` in the closed model of the declarations of the module
(`Source.Model.prims.closeCallsAt`), at its call table of run call targets: for each call site,
the function and the headroom of the call, `RunCallTarget.ofClosed` of its generated callee from
the strict run check `f.certified.callee.g.run_ready_h` of its body from that headroom back to it
(`addTarget`), after the inputs and line readiness of the members (`Module.addMembers`). Its
claim is at that closed model.

A body that begins with `cases` on an object local, that the run check rejects (its `cases` is not
on a byte) and that no other route takes (the verdict tries `certify? (cases := true)` after every
other attempt) is certified when it passes `BodyProfile.checkRunCases` instead: a tree of object
`cases` whose arms emit no join points and pass the run check at the same headroom. Then
`f.certified.run_ready` is that check and `f.certified.refines` is `TaggedArgumentsCountedRefines` from
`Closing.Input.checkRunCases_taggedArgumentsCountedRefines`, whose premise adds that the caller's
entry frame is `ConstructorsTagged` and every argument is a constructor value
(`ObjectTagDiscriminant`). Beside ground statics or once cells (`staticsRoute`), the check is at
their table and once targets, and `f.certified.refines` is `TaggedStaticsCountedRefines` from
`BodyProfile.checkRunCases_taggedStaticsCountedRefines` at `Closing.Input.headerObjectTagLayer`.

The claim holds for every caller whose arguments are `ArgumentsReady` (and, for a body of object
`cases`, constructor values in a `ConstructorsTagged` entry frame); the route states no total.
Not covered: calls outside the module, calls of a function whose body increments a count that it
does not release, partial applications and boxes of scalars (`BodyProfile.runLet`).
-/

public meta section

namespace CertiLean.Tactic.Certify.RunCheck

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The premise of the claim of the route (`Runtime.ArgumentsReady` of the arguments, and
`CountsReady` of the caller's memory at the headroom), as the report states it; for a body that
reads ground statics (`statics`), `Runtime.CountedArgumentsReady` and the statics' clause; for a
body of object `cases` (`tagged`), the clause of `TaggedArgumentsCountedRefines` (and of
`TaggedStaticsCountedRefines`). -/
def premise (headroom : Nat) (statics : Bool := false) (onces : Bool := false)
    (tagged : Bool := false) : String :=
  let taggedText := if tagged then "; the frame that the call enters \
    (Source.Model.enter) is ConstructorsTagged: every local and every object field of a \
    constructor object of its heap holds a constructor value (ObjectTagDiscriminant: a tagged \
    scalar below 2^32 or a constructor object of the heap), and so does every argument" else ""
  if statics then
    s!"CountedArgumentsReady of the arguments in the caller's source state: every object the \
      arguments reach through object fields and fixed arguments is allocated and is saturated or \
      a single-threaded constructor whose count is at least the number of times the arguments, \
      the object fields and the fixed arguments of the heap name it, every object of the heap \
      is uncounted, single-threaded or saturated, below the allocation frontier and names only \
      addresses below it; the value of every \
      ground static that the body reads is persistent in that state, and the caller's memory \
      places it at the global of the static (StaticValues.PlacedAt), for every choice of these \
      values{if onces then "; the value of every once cell that the body reads has the IR type \
      of its closed term and is persistent in that state, and the caller's memory has the cell \
      warm (OnceStatics.Warm: its state word is 1 and its slot holds the value)" else ""}\
      {taggedText}; and CountsReady {headroom} of the caller's memory, as for a body without \
      reads. The claim is about one thread: the semantics has no interleaving"
  else
  s!"ArgumentsReady of the arguments in the caller's source state: every object the arguments \
    reach through object fields and fixed arguments is allocated and is saturated or a \
    single-threaded constructor whose count is at least the number of times the arguments, the \
    object fields and the fixed arguments of the heap name it, and every object of the heap is \
    single-threaded or saturated, below the allocation frontier and names only addresses below \
    it (no uncounted or thread-shared counts, and no closures, arrays, strings, big numbers, \
    thunks, references or tasks reached as single-threaded objects){taggedText}; \
    and CountsReady {headroom} of the caller's memory: every count \
    of the source heap is encoded in the m_rc word at byte 0 of its block, a writable int32 \
    location, with room for {headroom} increment(s). The claim is about one thread: the \
    semantics has no interleaving"

/-- The witness of `BodyProfile.checkRun` for an impure body and the headroom it needs (the most
nonpersistent increments along a path), when every node is one that the check takes: a `let` of a
projection, a constructor with fields, a literal or a value that lowers to `lean_box(index)`
(`boxedScalarLet`), an increment, a persistent decrement or `dec x 1 c false objects` at either
check flag `c` and any known object count `objects`, a `cases` and a `return`, and a `let` of a read
of one of the ground statics `statics` without arguments (`Statics.staticReads`), a `let` of a once
read of the closed term at position `i` of `onces` (`Once.onceReadsWithin`), as `.once i`, and a
`let` of a full application with arguments of one of the functions of the module in `calls`, as
`.call 0` (`indexCalls` sets the index), which needs the headroom that `calls` gives the function
(the headroom `plan` gives its body). -/
partial def plan (statics : Array Name := #[]) (onces : Array Name := #[])
    (calls : Array (Name × Nat) := #[]) : Code .impure → Option (BodyWitness × Nat)
  | .return _ => some (.leaf, 0)
  | .let declaration next =>
      if boxedScalarLet declaration then
        (plan statics onces calls next).map fun (witness, headroom) => (.value witness, headroom)
      else
      match declaration.value with
      | .oproj .. | .lit .. =>
          (plan statics onces calls next).map fun (witness, headroom) => (.value witness, headroom)
      | .ctor info _ =>
          if info.size = 0 && info.usize = 0 && info.ssize = 0 then none
          else
            (plan statics onces calls next).map fun (witness, headroom) =>
              (.value witness, headroom)
      | .fap name arguments =>
          if arguments.isEmpty && statics.contains name then
            (plan statics onces calls next).map fun (witness, headroom) =>
              (.read witness, headroom)
          else if arguments.isEmpty then
            (onces.findIdx? (· == name)).bind fun index =>
              (plan statics onces calls next).map fun (witness, headroom) =>
                (.once index witness, headroom)
          else match calls.find? (·.1 == name) with
            | some (_, cost) =>
              (plan statics onces calls next).map fun (witness, headroom) =>
                (.call 0 witness, headroom + cost)
            | none => none
      | _ => none
  | .inc _ count _ persistent next _ =>
      (plan statics onces calls next).map fun (witness, headroom) =>
        (.rc witness, if persistent then headroom else headroom + count)
  | .dec _ count _ persistent _ next _ =>
      if persistent || count == 1 then
        (plan statics onces calls next).map fun (witness, headroom) => (.rc witness, headroom)
      else none
  | .cases cases => do
      let arms ← cases.alts.toList.mapM (plan statics onces calls ·.getCode)
      return (.cases (arms.map (·.1)), arms.foldl (fun most arm => max most arm.2) 0)
  | _ => none

/-- The witness `witness` of `plan` for the body `code` run from `headroom`, with the index of each
`call` node set to the position of its call site in the state: the name of the function of `calls`
it calls and the headroom of the call, which is `headroom` less the nonpersistent increments and
the headrooms of the calls before it on its path (a call from `h` of a function that `calls` gives
the headroom `c` returns at `h - c`). A call site that the state does not have yet is added at its
end, so the state is the run call targets that the body needs, in the order of its first calls. -/
partial def indexCalls (calls : Array (Name × Nat)) :
    Nat → BodyWitness → Code .impure → StateT (Array (Name × Nat)) Option BodyWitness
  | headroom, .call _ next, .let declaration rest => do
      let .fap name _ := declaration.value | failure
      let some (_, cost) := calls.find? (·.1 == name) | failure
      let sites ← get
      let index ← match sites.findIdx? (· == (name, headroom)) with
        | some index => pure index
        | none => do set (sites.push (name, headroom)); pure sites.size
      return .call index (← indexCalls calls (headroom - cost) next rest)
  | headroom, .value next, .let _ rest => BodyWitness.value <$> indexCalls calls headroom next rest
  | headroom, .read next, .let _ rest => BodyWitness.read <$> indexCalls calls headroom next rest
  | headroom, .once index next, .let _ rest =>
      BodyWitness.once index <$> indexCalls calls headroom next rest
  | headroom, .rc next, .inc _ count _ persistent rest _ =>
      BodyWitness.rc <$>
        indexCalls calls (if persistent then headroom else headroom - count) next rest
  | headroom, .rc next, .dec _ _ _ _ _ rest _ =>
      BodyWitness.rc <$> indexCalls calls headroom next rest
  | headroom, .cases arms, .cases cases =>
      BodyWitness.cases <$> (arms.zip cases.alts.toList).mapM fun (arm, alternative) =>
        indexCalls calls headroom arm alternative.getCode
  | _, .leaf, _ => pure .leaf
  | _, _, _ => failure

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

/-- Whether the route may take the declaration: its body has a nonpersistent decrement
(`Counted.persistentDecs` fails, so the counted route does not take it), `plan` covers it, and every
local that a nonpersistent decrement releases is bound by a constructor application of the body or
is a parameter, the only one of its name in the LCNF mono type of the declaration, of a
`Counted.constructorType` (`Counted.constructorParam`). The body may read the ground statics
`statics` (`plan`). The run check holds at every type; the claim at a closure, a string or another
object that is not a constructor holds only when the object is persistent, since `ArgumentsReady`
names no other, and the route leaves such a body rejected. The body may read the once cells of
the closed terms `onces` too, and call the functions `calls` of its module (`memberCalls`); the
headrooms of their bodies do not change whether `plan` takes the body, so they are 0 here. With
`cases` (the route with `cases`, which the verdict tries after every other route, the counted
route among them), the body need not have a nonpersistent decrement. -/
def candidate (declaration : Decl .impure) (statics : Array Name := #[])
    (onces : Array Name := #[]) (calls : Array Name := #[]) (cases : Bool := false) :
    CoreM Bool := do
  let .code code := declaration.value | return false
  if (!cases && Counted.persistentDecs code) ||
      (plan statics onces (calls.map (·, 0)) code).isNone then
    return false
  let some type ← Counted.monoType? declaration.name | return false
  let built := constructed code
  (releases code).allM fun fvarId => do
    if built.contains fvarId then return true
    let some param := declaration.params.find? (·.fvarId == fvarId) | return false
    Counted.constructorParam type param.binderName

/-- The data of the route for `f`. The constants `input`, `ready`, `function`, `declaration` and
`code` under `f.certified` exist, and `ready` is the `LineCalleeReady` of `input`. -/
structure Context where
  /-- The declaration. -/
  f : Name
  /-- `f.certified.input`. -/
  inputE : Expr
  /-- `f.certified.function`. -/
  functionE : Expr
  /-- `f.certified.declaration`. -/
  declarationE : Expr
  /-- `f.certified.code`. -/
  codeE : Expr
  /-- The impure body. -/
  code : Code .impure
  /-- `f.certified.ready`. -/
  readyName : Name
  /-- `f.certified.refines`. -/
  refinesName : Name
  /-- The ground statics that the body reads, each with the C name of its global
  (`Statics.staticReads`). -/
  statics : Array (Name × String) := #[]
  /-- The once reads of the body, the first of each closed term (`Once.onceReadsWithin`). -/
  reads : List Once.Read := []
  /-- The module of `f` (`Module.members?`, `f`'s definition first), for a body that calls the
  other members (`memberCalls`). -/
  module? : Option Module.Context := none
  /-- The functions of the module whose calls the route takes (`memberCalls`), with `module?`. -/
  calls : Array Name := #[]

/-- The theorems of the route and the kernel's heartbeats of each. -/
structure Outcome where
  /-- The headroom of the claim. -/
  headroom : Nat
  /-- Whether the body reads ground statics or once cells. -/
  statics : Bool := false
  /-- Whether the body reads once cells. -/
  onces : Bool := false
  /-- The theorems the route adds and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat)
  /-- Whether the claim is `TaggedArgumentsCountedRefines`, for a body of object `cases`. -/
  tagged : Bool := false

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

/-- `Eq.refl true`: the proof of a Bool check that the kernel evaluates to `true`. -/
def trueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- `e` with every projection `StaticValues.pointers ⟨pointers, value⟩` replaced by `pointers`. -/
def pointersOf (e : Expr) : Expr :=
  e.replace fun e =>
    if e.isAppOfArity ``StaticValues.pointers 1 && e.appArg!.isAppOfArity ``StaticValues.mk 2 then
      some e.appArg!.appFn!.appArg!
    else none

/-- The theorems `f.certified.run_ready` and `f.certified.refines` of `certify?` for a body that reads
the ground statics `context.statics` and the once cells of `context.reads`: the run check at the
table of the statics and at the once targets of the reads (`Once.targetE`, carried to the header
program by `OnceTarget.cast` at `Closing.Input.program_eq_headerProgram`), and
`StaticsCountedRefines` beside the once cells of the targets (`OnceTarget.statics`) at every value
of the tables whose value at each once target has its IR type, from
`BodyProfile.checkRun_staticsCountedRefines` with the identifiers of the table and of the targets
off the locals of the function, by `decide`, and those of the definitions of the program off them,
by the kernel's evaluation of `globalsAbsent`. `named` are the arguments of `certify?` for the
theorem. With the object-tag layer `layerE?` of the header program, for a body that begins with
object `cases`: the run check `BodyProfile.checkRunCases` and `TaggedStaticsCountedRefines`, from
`BodyProfile.checkRunCases_taggedStaticsCountedRefines`. -/
def staticsRoute (context : Context) (hooks : Module.Hooks) (ns inlineName : Name)
    (inlineHeartbeats : Nat) (named : List (Name × Expr))
    (programE runtimeE idsE primitivesE : Expr) (witness : BodyWitness) (headroom : Nat)
    (reflOf : Expr → MetaM Expr) (layerE? : Option Expr := none) : TermElabM Outcome := do
  let tagged := layerE?.isSome
  let theoremName := if tagged then ``BodyProfile.checkRunCases_taggedStaticsCountedRefines
    else ``BodyProfile.checkRun_staticsCountedRefines
  let theoremText := if tagged then "BodyProfile.checkRunCases_taggedStaticsCountedRefines"
    else "BodyProfile.checkRun_staticsCountedRefines"
  let claimText := if tagged then "TaggedStaticsCountedRefines" else "StaticsCountedRefines"
  let checkText := if tagged then "`BodyProfile.checkRunCases` (object `cases` whose arms pass \
      `BodyProfile.checkRun` at the same headroom)" else "`BodyProfile.checkRun`"
  let pointersE ← Statics.staticsExpr context.statics
  let runName := ns ++ `run_ready
  let witnessText := toString (Body.witnessFormat witness)
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
  let sameE := mkApp2 (mkConst ``Closing.Input.program_eq_headerProgram) context.inputE
    (mkConst inlineName)
  let oncesE ← mkListLit (mkApp (mkConst ``OnceTarget) programE)
    (← context.reads.mapM fun read => do
      mkAppM ``OnceTarget.cast #[sameE, ← Once.targetE context.inputE read])
  let names := context.statics.toList.map (·.1) ++ context.reads.map (·.name)
  let (runHeartbeats, refinesType, refinesValue) ←
    withLocalDeclD `value valueType fun value => do
      let staticsE := mkApp2 (mkConst ``StaticValues.mk) pointersE value
      let theorem_ ← appNamed theoremName
        ((`statics, staticsE) :: (`onces, oncesE) :: named) layerE?.toList
      let .forallE _ runType (.forallE _ inputType (.forallE _ contextType
          (.forallE _ nodupType (.forallE _ notLocalType (.forallE _ cellsNotLocalType
            (.forallE _ _ (.forallE _ cellsTypedType _ _) _) _) _) _) _) _) _ ←
          whnfR (← instantiateMVars (← inferType theorem_))
        | throwError "run check: unexpected statement of {theoremName}"
      let runType := pointersOf runType
      let runHeartbeats ← hooks.addTheorem runName runType
        trueRefl
        s!"The body `{ns ++ `code}` of `{context.f}` passes the run check {checkText} \
          on its parameters, all owned, from headroom {headroom} to 0, beside the ground statics \
          {context.statics.map (·.1)} and the once cells {context.reads.map (·.name)} that it \
          reads, under the profile `BodyProfile.header` of the program certificate, with the \
          release facts of the external decrement header (`ReleaseFacts.of_inlineBuild`) and its \
          header certificate (`EndToEnd.inlineDecrementHeader`), over the generated callee of its \
          line readiness at the header program and runtime, on the witness `{witnessText}`: one \
          kernel evaluation."
      let type_ := mkAppN (mkConst (if tagged then ``TaggedStaticsCountedRefines
          else ``StaticsCountedRefines))
        #[programE, runtimeE, idsE, primitivesE,
          ← mkAppM ``JoinedCallee.directContext
            #[← Body.joinedCallee (named.lookup `callee).get!], staticsE,
          mkApp3 (mkConst ``OnceTarget.statics) programE oncesE value, context.functionE,
          context.declarationE, context.codeE, mkNatLit headroom, mkNatLit 0]
      let value_ := mkAppN theorem_ #[mkConst runName, ← reflOf inputType, ← reflOf contextType,
        ← mkDecideProof nodupType, ← mkDecideProof (pointersOf notLocalType),
        ← mkDecideProof cellsNotLocalType, trueRefl]
      if context.reads.isEmpty then
        let typedE ← Term.elabTermEnsuringType (← `(fun _ member => nomatch member))
          (some cellsTypedType)
        Term.synthesizeSyntheticMVarsNoPostponing
        let value_ := mkApp value_ (← instantiateMVars typedE)
        return (runHeartbeats, ← mkForallFVars #[value] type_, ← mkLambdaFVars #[value] value_)
      withLocalDeclD `typed cellsTypedType fun typed => do
        return (runHeartbeats, ← mkForallFVars #[value, typed] type_,
          ← mkLambdaFVars #[value, typed] (mkApp value_ typed))
  let onces := !context.reads.isEmpty
  let refinesHeartbeats ← hooks.addTheorem context.refinesName refinesType refinesValue
    s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
      checked against the inline-closure header refines the impure LCNF body `{ns ++ `code}` of \
      the declaration of `{context.f}` beside the ground statics {context.statics.map (·.1)} \
      and the once cells {context.reads.map (·.name)} (`{claimText}` from headroom \
      {headroom} to 0 at every value of {names} that has the IR type of each once cell, claim \
      compiler IR → C refinement, from `{runName}` by `{theoremText}`), with the \
      premise {premise headroom true onces tagged}: in the model of the top-half primitives whose \
      reads of the statics and the once cells return their values, every terminating run of \
      the body entered with arguments of the parameter types is a `CountedClightCallReturnAt` \
      of the function in `clightModel (Closing.Input.headerProgram {ns ++ `input} \
      {inlineName}) (Closing.Input.headerRuntime {ns ++ `input} {inlineName})` at the \
      generated-main projection identifiers, whose result has the generated type of the \
      declaration's result type, and whose releases of owned objects, final ones included, are \
      the external lean_dec or lean_dec_ref with its cold release."
  return { headroom, statics := true, onces, tagged,
           theorems := #[(inlineName, inlineHeartbeats), (runName, runHeartbeats),
             (context.refinesName, refinesHeartbeats)] }

/-- The members `members` of a module of `evaluation` (`Module.members?`) other than the first,
each with the headroom that `plan` gives its body at the calls of the members before it, when
`plan` takes every one in some order, callees first (so no member calls itself through the
others); else none. -/
def memberCosts (evaluation : Evaluation) (members : List Nat) : Array (Name × Nat) := Id.run do
  let definitions := members.tail.filterMap (evaluation.definitions[·]?)
  let mut costed : Array (Name × Nat) := #[]
  for _ in definitions do
    for definition in definitions do
      let name := definition.declaration.name
      unless costed.any (·.1 == name) do
        if let .code code := definition.declaration.value then
          if let some (_, cost) := plan #[] #[] costed code then
            costed := costed.push (name, cost)
  if costed.size == definitions.length then costed else #[]

/-- The names of the members of the module of the definition `index` of `evaluation` other than
itself, when `memberCosts` costs every one: the functions whose calls the route takes
(`addTarget`); else none. -/
def memberCalls (evaluation : Evaluation) (index : Nat) : Array Name :=
  match Module.members? evaluation index with
  | some members => (memberCosts evaluation members).map (·.1)
  | none => #[]

/-- The data that the run call targets of `certify?` share. -/
structure TargetData where
  /-- `f.certified`. -/
  ns : Name
  /-- The members other than `f`, each with the headroom of its body (`memberCosts`). -/
  calls : Array (Name × Nat)
  /-- The members other than `f` (`Module.addMembers`), each with its impure body. -/
  members : Array (Module.Member × Code .impure)
  /-- The list of the declarations of the module, `f`'s first. -/
  declarationsE : Expr
  /-- The program and the runtime interface of the inline-closure header. -/
  programE : Expr
  runtimeE : Expr
  /-- `RunCallTarget` at the program, the runtime, the identifiers and the closed model. -/
  targetType : Expr
  /-- The arguments of `RunCallTarget.ofClosed` that every target takes, by binder name. -/
  named : List (Name × Expr)

/-- The type of the first premise of `e`. -/
def premiseType (e : Expr) : MetaM Expr := do
  let .forallE _ domain _ _ ← whnfR (← inferType e)
    | throwError "run check: {e} has no premise"
  return domain

/-- `Eq.refl` of the right side of `equation`, a proof of `equation` when the kernel unfolds its
left side to its right side. -/
def reflOf (equation : Expr) : MetaM Expr := do
  let some (sort, _, right) := equation.eq?
    | throwError "run check: unexpected statement {equation}"
  return mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right

/-- The run call target `RunCallTarget.ofClosed` of the call site `site`, a member `g` of the
module and the headroom of the call, with the theorem `f.certified.callee.g.run_ready_h` of the strict
run check of the body of `g` from that headroom `h` to `h - c`, where `c` is the headroom that
`plan` gives the body, at the targets of the call sites of the body (`indexCalls`), which come
first; `cache` keeps the targets and `costs` the kernel's heartbeats of the theorems. It throws
when `plan` does not take the body or the body calls back into `stack`. -/
partial def addTarget (hooks : Module.Hooks) (data : TargetData)
    (cache : IO.Ref (Array ((Name × Nat) × Expr))) (costs : IO.Ref (Array (Name × Nat)))
    (stack : List (Name × Nat)) (site : Name × Nat) : TermElabM Expr := do
  if let some (_, target) := (← cache.get).find? (·.1 == site) then return target
  if stack.contains site then throwError "run check: {site.1} calls itself"
  let (name, headroom) := site
  let some position := data.members.findIdx? (·.1.name == name)
    | throwError "run check: {name} is not a member"
  let (member, code) := data.members[position]!
  let some (planned, cost) := plan #[] #[] data.calls code
    | throwError "run check: plan does not take the body of {name}"
  let finalHeadroom := headroom - cost
  let some (witness, sites) := (indexCalls data.calls headroom planned code).run #[]
    | throwError "run check: the calls of {name}"
  let targets ← sites.toList.mapM (addTarget hooks data cache costs (site :: stack))
  let calleeE ← Module.generatedCalleeE true member.input member.ready data.programE data.runtimeE
  let mut value ← appNamed ``RunCallTarget.ofClosed
    (data.named ++ [(`callee, calleeE), (`runCalls, ← mkListLit data.targetType targets),
      (`witness, ← Body.witnessExpr witness), (`headroom, mkNatLit headroom),
      (`finalHeadroom, mkNatLit finalHeadroom)]) []
  let runName := data.ns ++ `callee ++ name ++ Name.mkSimple s!"run_ready_{headroom}"
  let heartbeats ← hooks.addTheorem runName (← premiseType value) trueRefl
    s!"The body of `{name}`, a callee of `{data.ns}`, passes the strict run check \
      `BodyProfile.checkRun` on its parameters, all owned, from headroom {headroom} to \
      {finalHeadroom}, under the profile `BodyProfile.headerClosed` of the program certificate \
      in the closed model of the module, at the run call targets of its calls, on the witness \
      `{Body.witnessFormat witness}`: one kernel evaluation."
  costs.modify (·.push (runName, heartbeats))
  value := mkApp value (mkConst runName)
  value := mkApp value (← reflOf (← premiseType value))
  value := mkApp value (← reflOf (← premiseType value))
  value := mkApp value (← mkDecideProof (← premiseType value))
  value := mkApp2 value trueRefl (mkApp (mkConst ``Closing.Input.identifier) member.input)
  let lookupType ← premiseType (mkApp (mkConst ``Closing.Input.function_mem) member.input)
  let some (_, _, lookupRight) := lookupType.eq?
    | throwError "run check: unexpected statement {lookupType}"
  value := mkApp value
    (mkApp2 (mkConst ``Closing.Input.function_mem) member.input (← mkEqRefl lookupRight))
  value := mkApp value (← Module.memOf data.declarationsE (position + 1))
  value := mkApp value (← mkDecideProof (← premiseType value))
  let primitiveType ← premiseType value
  value := mkApp value (← forallTelescope primitiveType fun binders conclusion => do
    let some called := binders.back? | throwError "run check: unexpected {primitiveType}"
    let notMember := mkApp (mkConst ``Source.Model.Prim.not_of_not_mem) (toExpr name)
    let notCalled := mkAppN notMember
      ((#[← mkDecideProof (← premiseType notMember)] ++ binders.pop))
    mkLambdaFVars binders
      (mkApp4 (mkConst ``absurd [0]) (← inferType called) conclusion called notCalled))
  cache.modify (·.push (site, value))
  return value

/-- The run-check route for `f` (see the module documentation): `some` with the theorems it adds,
or `none`, with the environment restored, when `plan` does not cover the body or the kernel
rejects the check. A body that calls the functions `context.calls` of its module `context.module?`
is checked in the closed model of the module (`BodyProfile.headerClosed`) at the run call targets
of its call sites (`addTarget`), each call at the headroom of its callee's body (`memberCosts`).
With `cases`, it takes only a body that begins with `cases`, by the object-cases run check
`BodyProfile.checkRunCases` (`TaggedArgumentsCountedRefines`, or `TaggedStaticsCountedRefines`
beside statics or once cells). -/
def certify? (hooks : Module.Hooks) (context : Context) (cases : Bool := false) :
    TermElabM (Option Outcome) := do
  if cases && !(context.code matches .cases ..) then return none
  let statics := context.statics.map (·.1)
  let onces := (context.reads.map (·.name)).toArray
  let costs := match context.module? with
    | some module =>
      (memberCosts module.evaluation module.members).filter (context.calls.contains ·.1)
    | none => #[]
  let sites? : Option (BodyWitness × Nat × Array (Name × Nat)) := do
    guard (!costs.isEmpty && statics.isEmpty && onces.isEmpty)
    let (planned, headroom) ← plan #[] #[] costs context.code
    let (witness, sites) ← (indexCalls costs headroom planned context.code).run #[]
    guard !sites.isEmpty
    pure (witness, headroom, sites)
  let some (witness, headroom) := match sites? with
      | some (witness, headroom, _) => some (witness, headroom)
      | none => plan statics onces #[] context.code
    | return none
  attemptOr (limits := false) (do
    let ns := certileanNamespace (← getEnv) context.f
    let inlineName := ns ++ `inline_closure
    let inlineHeartbeats ← hooks.addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) context.inputE)
        (mkConst ``Bool.true))
      trueRefl
      s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let inlineE := mkConst inlineName
    let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) context.inputE
    let declarationType ← inferType context.declarationE
    let mut members : Array (Module.Member × Code .impure) := #[]
    let mut memberHeartbeats : Array (Name × Nat) := #[]
    if let some module := if sites?.isSome then context.module? else none then
      let (added, costs) ← Module.addMembers hooks module true
      memberHeartbeats := costs
      for member in added do
        let some definition := module.evaluation.definitions.find?
            fun (definition : FunctionEvaluation) => definition.declaration.name == member.name
          | throwError "run check: no definition of {member.name}"
        let .code code := definition.declaration.value
          | throwError "run check: {member.name} has no body"
        members := members.push (member, code)
    let declarations := context.declarationE :: (members.map fun (member, _) =>
      mkApp (mkConst ``Closing.Input.declaration) (Module.Member.input member)).toList
    let declarationsE ← mkListLit declarationType declarations
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
    let headerBuiltE ← mkAppM ``inlineHeader_eq #[inlineE]
    let closed := sites?.isSome
    let profileE ← if closed then
        mkAppM ``BodyProfile.headerClosed
          #[certificateE, ← mkListLit (mkConst ``String) [], headerBuiltE, globalsE, declarationsE]
      else
        mkAppM ``BodyProfile.header
          #[certificateE, ← mkListLit (mkConst ``String) [], headerBuiltE, globalsE]
    let arguments := (← inferType profileE).getAppArgs
    unless arguments.size == 5 do throwError "run check: unexpected type of the profile"
    let idsE := arguments[2]!
    let programE := mkApp2 (mkConst ``Closing.Input.headerProgram) context.inputE inlineE
    let runtimeE := mkApp2 (mkConst ``Closing.Input.headerRuntime) context.inputE inlineE
    let primitivesE := arguments[4]!
    let calleeE ← Module.generatedCalleeE true context.inputE (mkConst context.readyName)
      programE runtimeE
    let factsE ← mkAppOptM ``ReleaseFacts.of_inlineBuild
      #[arguments[0]!, idsE, none, none, headerBuiltE]
    let releaseE ← mkAppM ``Option.some #[← mkAppM ``PLift.up #[factsE]]
    let decHeaderE ← mkAppM ``Option.some
      #[← mkAppM ``PLift.up #[← mkAppM ``EndToEnd.inlineDecrementHeader #[headerBuiltE]]]
    let witnessE ← Body.witnessExpr witness
    let targetType := mkApp4 (mkConst ``RunCallTarget) programE runtimeE idsE primitivesE
    let targetCosts ← IO.mkRef (#[] : Array (Name × Nat))
    let runCallsE ← match sites? with
      | some (_, _, sites) => do
        let data : TargetData :=
          { ns, calls := costs, members, declarationsE, programE, runtimeE, targetType,
            named := [(`certified, certificateE), (`profile, profileE), (`release, releaseE),
              (`decHeader, decHeaderE), (`globals, globalsE), (`P, declarationsE)] }
        let cache ← IO.mkRef #[]
        mkListLit targetType (← sites.toList.mapM (addTarget hooks data cache targetCosts []))
      | none => mkAppOptM ``List.nil #[some targetType]
    if !context.statics.isEmpty || !context.reads.isEmpty then
      return some (← staticsRoute context hooks ns inlineName inlineHeartbeats
        [(`certified, certificateE), (`callee, calleeE), (`finalHeadroom, mkNatLit 0),
          (`profile, profileE), (`release, releaseE), (`decHeader, decHeaderE),
          (`runCalls, runCallsE), (`strict, mkConst ``Bool.false), (`witness, witnessE),
          (`headroom, mkNatLit headroom)]
        programE runtimeE idsE primitivesE witness headroom reflOf
        (if cases then
          some (mkApp2 (mkConst ``Closing.Input.headerObjectTagLayer) context.inputE inlineE)
        else none))
    let runName := ns ++ `run_ready
    let witnessText := toString (Body.witnessFormat witness)
    let profileText := if closed then
        "`BodyProfile.headerClosed` of the program certificate in the closed model of the \
          declarations of its module, at the run call targets `RunCallTarget.ofClosed` of its \
          calls"
      else "`BodyProfile.header` of the program certificate"
    let modelText := if closed then
        "the closed model of the top-half primitives and the declarations of its module \
          (`Source.Model.prims.closeCallsAt`), whose calls of them are their body runs"
      else "the model of the top-half primitives"
    let checkText (check : String) :=
      s!"The body `{ns ++ `code}` of `{context.f}` passes the run check {check} \
        on its parameters, all owned, from headroom {headroom} to 0, under the profile \
        {profileText}, with the release facts of the external \
        decrement header (`ReleaseFacts.of_inlineBuild`) and its header certificate \
        (`EndToEnd.inlineDecrementHeader`), over the generated callee of its line \
        readiness at the header program and runtime, on the witness `{witnessText}`: one kernel \
        evaluation."
    let refinesArguments := #[programE, runtimeE, idsE, primitivesE, context.functionE,
      context.declarationE, context.codeE, mkNatLit headroom, mkNatLit 0]
    let plain? : Option (Nat × Expr × Expr) ← if cases then pure none else do
        let theorem_ ← appNamed ``BodyProfile.checkRun_argumentsCountedRefines
          [(`certified, certificateE), (`callee, calleeE), (`finalHeadroom, mkNatLit 0),
            (`profile, profileE), (`release, releaseE), (`decHeader, decHeaderE),
            (`runCalls, runCallsE), (`strict, mkConst ``Bool.false), (`witness, witnessE),
            (`headroom, mkNatLit headroom)] []
        let .forallE _ runType (.forallE _ inputType (.forallE _ contextType
            (.forallE _ nodupType (.forallE _ _ _ _) _) _) _) _ ←
            whnfR (← instantiateMVars (← inferType theorem_))
          | throwError "run check: unexpected statement of checkRun_argumentsCountedRefines"
        let runHeartbeats ← hooks.addTheorem runName runType trueRefl
          (checkText "`BodyProfile.checkRun`")
        let nodupE ← mkDecideProof nodupType
        pure (some (runHeartbeats,
          mkAppN (mkConst ``ArgumentsCountedRefines) refinesArguments,
          mkApp5 theorem_ (mkConst runName) (← reflOf inputType) (← reflOf contextType) nodupE
            trueRefl))
    -- With `cases`: `BodyProfile.checkRunCases`.
    let tagged := plain?.isNone
    let (runHeartbeats, refinesType, refinesValue) ← match plain? with
      | some plain => pure plain
      | none => do
        let theorem_ ← appNamed ``Closing.Input.checkRunCases_taggedArgumentsCountedRefines
          [(`profile, profileE), (`release, releaseE), (`decHeader, decHeaderE),
            (`runCalls, runCallsE), (`strict, mkConst ``Bool.false), (`finalHeadroom, mkNatLit 0),
            (`headroom, mkNatLit headroom), (`witness, witnessE)]
          [context.inputE, inlineE, calleeE]
        let .forallE _ runType (.forallE _ contextType (.forallE _ nodupType _ _) _) _ ←
            whnfR (← instantiateMVars (← inferType theorem_))
          | throwError
              "run check: unexpected statement of checkRunCases_taggedArgumentsCountedRefines"
        let runHeartbeats ← hooks.addTheorem runName runType trueRefl
          (checkText "`BodyProfile.checkRunCases` (object `cases` whose arms pass \
            `BodyProfile.checkRun` at the same headroom)")
        pure (runHeartbeats, mkAppN (mkConst ``TaggedArgumentsCountedRefines) refinesArguments,
          mkApp4 theorem_ (mkConst runName) (← reflOf contextType)
            (← mkDecideProof nodupType) trueRefl)
    let claimText := if tagged then
        s!"from every caller whose arguments are ArgumentsReady constructor values in a \
          ConstructorsTagged entry frame (`TaggedArgumentsCountedRefines` from headroom \
          {headroom} to 0, compiler IR → C refinement, from `{runName}` by \
          `Closing.Input.checkRunCases_taggedArgumentsCountedRefines`)"
      else
        s!"from every caller whose arguments are ArgumentsReady \
          (`ArgumentsCountedRefines` from headroom {headroom} to 0, compiler IR → C refinement, from \
          `{runName}` by `BodyProfile.checkRun_argumentsCountedRefines`)"
    let refinesHeartbeats ← hooks.addTheorem context.refinesName refinesType refinesValue
      s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
        checked against the inline-closure header refines the impure LCNF body `{ns ++ `code}` of \
        the declaration of `{context.f}` {claimText}, with the premise \
        {premise headroom (tagged := tagged)}: in {modelText}, every terminating run of the \
        body entered with arguments of the parameter types is a `CountedClightCallReturn` of the \
        function in `clightModel (Closing.Input.headerProgram {ns ++ `input} {inlineName}) \
        (Closing.Input.headerRuntime {ns ++ `input} {inlineName})` at the generated-main \
        projection identifiers, whose result has the generated type of the declaration's result \
        type, and whose releases of owned objects, final ones included, are the external \
        lean_dec or lean_dec_ref with its cold release."
    return some { headroom, tagged,
                  theorems := #[(inlineName, inlineHeartbeats)] ++ memberHeartbeats ++
                    (← targetCosts.get) ++
                    #[(runName, runHeartbeats), (context.refinesName, refinesHeartbeats)] })
    fun error => do
      stepFails ((certileanNamespace (← getEnv) context.f).str "run check route") error
      return none

end CertiLean.Tactic.Certify.RunCheck
