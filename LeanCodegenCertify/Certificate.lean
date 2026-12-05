/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenCertify.Bridge

/-!
# `lake exe certify --emit-certificate <Directory>`

The certificate data of the kernel checks of certify's routes, written by certify itself: for each
`--bridge` request `<f>`, the file `<Directory>/<tag>.lean` (`Bridge.tagOf f`) holds each equation
`lhs = rhs` that the certificates of `f` this run generated prove by `Eq.refl`, the kernel's
reduction of `lhs` to `rhs` (`checksOf`: in the values of the constants of the certifying
environment that `f.codegen.*` depend on and this run added, the closure that `--bridge` replays,
each argument `Eq.refl` of an application at a binder whose type is such an equation, and each
theorem whose value is `Eq.refl`). Among them is the readiness check of the route: on the
fragment routes (`return`, `straightLine`, `casesLine`), `Closing.Input.check
(input.withEvaluation evaluation evaluation_eq) fragment = true`
(LeanCodegen/EndToEnd/Closing.lean, consumed by `Closing.Input.of_check_of_evaluation_eq`), on the
validator routes `BodyModule.validate profile module P callee witness code = true`
(`BodyModule.validate_sound`), and the other checks of the route (`Evaluation.globalsCheck`, the
bound of the index, `Statement.callFree`, `Guard.scopedOk`, ...).

For each equation `c<i>` the file defines, under `LeanCodegenCertificate.<f>.c<i>`, the arguments
of the head constant of `lhs` as closed terms, named by the binders of the head (`a<j>` for an
inaccessible one), and the theorem `valid`, `lhs = rhs` at those definitions, proved by
`validate_rfl`, one kernel check of `Eq.refl`, as certify's routes do; so a file that elaborates
is the data that passes the checks. The subterms that occur more than once are definitions
`LeanCodegenCertificate.<f>.s<k>` before them (`sharedOf`), so the file is as large as the terms
with their sharing.

The terms are printed by `sourceWith`: every constant as `@_root_.«…»` with its universe levels,
every argument explicit, an argument `Eq.refl` as `(by validate_rfl)`, natural literals as
`nat_lit`, string literals quoted, binders with their binder kinds; a term with a free variable, a metavariable, a universe parameter, a private
constant or a name that does not round trip is refused with the reason. The file imports
`LeanCodegen.Tactic.Codegen.Certify` and the module itself, and nothing else: a
constant that this run generated and the module does not have (the certificates of a module that
does not run `certify_codegen f`, or those of another function that the checks name, such as
`Color.ctorIdx.codegen.record` in the checks of `classify`), and a private constant, is replaced by
its value, again until none is left (`inlineRun`), and a constant that is then in neither import
makes the file refused with the reason (`closureMissing`).

The file is published only by a run that exits 0, with a manifest:
certify's `main` first removes, under the lock below, the file, the entry certificate and the
manifest of each request that an earlier run left at the paths of this run (`invalidate`; a failure
of the removal or of the lock stops the run before any check with exit 1); `emit` writes each
file, read-only, to the run's own staging directory `<Directory>/.staging/<run>/<tag>.lean`
(`stagedPath`, `runDirectory`; `<run>` is `Bridge.runId`, the process id and a random nonce, and
`emit` creates the directory, so that no other run writes or removes it); when the run's exit code
is 0, `publish` elaborates each staged file in a fresh consumer, the toolchain's `lean` in a new
process on certify's search path, whose environment is the file's two imports alone (`consume`), and
records its result with the sha256 of the exact bytes it checked and of the run's part of the
manifest (`consumeStaged`, `Consumption`, `<tag>.consumer` in the run's directory). Only when each
elaborates, and under the exclusive `flock` of `<Directory>/.lock` that every update of the
certificates and manifests of `<Directory>` holds (`Bridge.withLock`: `invalidate`, `retract` and
`publish`, released on every exit path), does it check that the bytes to be moved still have the
sha256 that the consumer checked (else the publication is refused), rename each file to
`<Directory>/<tag>.lean` (`outputPath`) and write the manifest `<Directory>/<tag>.json`
(`manifestPath`), which binds the file (its sha256) to the run: its `run`, the module with the
sha256 of its source and `.olean`, the function, its constant and the arguments, the route, the
fragment line and the imports (with the sha256 of that part), the tool (its path and sha256, the git
revision of its tree and whether the tree has changes) and the consumer's result with the sha256 it
checked. A run that exits non-zero, a staged file that does not elaborate, bytes that differ from
those checked and an error of the publication leave no certificate or manifest of this run
(`retract`; the publication of another run at the same paths stays), and the run's staging directory
is removed at its end (`discard`); a consumer reads a certificate only with its manifest.

At a row of the fragment of `EntryCheck.check` (no reason of `rowReasons` and a route that is a
constructor of `Fragment`), the run also writes the row's entry certificate
`<Directory>/<tag>.entry.lean` (`entryPath`), after the bridge: the plain-data
`EntryCheck.Certificate` of the row, the recording of `f.codegen.input` (`inlineRun`, as above),
its flags and index (`inputField`) and the fragment of the route, with the bridge's entry at its
point (`Bridge.EntryPoint`), `checked`, the Boolean `EntryCheck.check` at them (the term of the
Rocq consumer's `vm_compute`), `checked_eq` (`decide +kernel`) and `runs` (`EntryCheck.check_sound`
at it) (`entryFormText`, `emitEntries`). It is staged next to the certificate
(`stagedPath ... "entry.lean"`), elaborated by the same fresh consumer, published by the same
rename under the same lock with the same check of its sha256, bound by the manifest (`entry`: its
path, sha256 and consumer record; `null` at a row without one) and retracted with the
certificate; a run whose entry certificate does not elaborate publishes nothing. At a row outside
that fragment whose parameter and result types are those of the fragment (no `typeReasons`; for
example the row `Certify4_addOne`, route `calls`), the entry certificate has the calls
form: `EntryCheck.Calls.Certificate` with the fuel `callsFuel` in place of the fragment,
`EntryCheck.Calls.check` and `EntryCheck.Calls.check_sound`, which run the C body with its calls
of the lowered file's internal functions; it is staged only when a fresh consumer elaborates it
there (`consume`), and otherwise the line says why the row has none, which is not a failure.

The header names the route of `f` (the fragment of certify's verdict) and marks the row of the
scalar fragment of `Entry.check`: the scalar, no-runtime, no-call bodies, those of
the routes `return`, `straightLine` and `casesLine` whose function takes C scalars (`UInt8`,
`UInt16`, `UInt32`, `UInt64`, `USize`, `Bool`, enumerations and structures over one of them such
as `Char`, `isScalarType`) and returns one of the result types (`resultTypes`, as
`EntryCheck.wordCheck` takes them: the same types, with `UInt64` and `USize` at the C type `long`
by the cast of the entry's `return`; the two lists are kept apart); for a validator
check, the bodies whose witness has no
`call`, `once` or `pap` node and no `rc`, `setters` or `read` node and whose call table has no
call target, static or once cell; otherwise the reasons (`fragmentReasons`).
-/

namespace LeanCodegenCertify.Certificate

open Lean Meta
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- `name` as an identifier of a source file that names the constant `name` from any namespace:
`_root_.` and each component between `«` and `»`; an error for a private name, a name with macro
scopes, an inaccessible name, a numeric component or a component with `»`. -/
def nameText (name : Name) : Except String String := do
  if isPrivateName name then
    throw s!"the private constant {name} has no name in a source file"
  if name.hasMacroScopes || name.isInaccessibleUserName || name.isAnonymous then
    throw s!"the name {name} does not round trip through a source file"
  let parts ← name.components.mapM fun
    | .str .anonymous part =>
        if part.any (· == '»') then throw s!"the name {name} has a component with »"
        else pure s!"«{part}»"
    | _ => throw s!"the name {name} has a numeric component"
  return "_root_." ++ ".".intercalate parts

/-- The universe level `level` in source syntax; an error for a parameter or a metavariable. -/
def levelText (level : Level) : Except String String :=
  if level.hasParam || level.hasMVar then
    .error s!"the universe level {level} is not closed"
  else .ok s!"{level}"

/-- The constant `name` at the levels `levels`, with every argument explicit: `@name.{levels}`. -/
def constantText (name : Name) (levels : List Level) : Except String String := do
  let text ← nameText name
  if levels.isEmpty then return s!"@{text}"
  return s!"@{text}.\{{", ".intercalate (← levels.mapM levelText)}}"

/-- The binder of the name `name` and type `type` in the brackets of its kind `info`. -/
def binderText (info : BinderInfo) (name type : String) : String :=
  match info with
  | .default => s!"({name} : {type})"
  | .implicit => s!"\{{name} : {type}}"
  | .strictImplicit => s!"⦃{name} : {type}⦄"
  | .instImplicit => s!"[{name} : {type}]"

/-- `e` with the binders of its first `n` nested `fun`s explicit (through metadata), the same term:
the head of a β-redex `(fun {x : α} … => b) a …`, so that its text takes the argument printed for
each binder, as `@` makes a constant take it. -/
def explicitBinders : Nat → Expr → Expr
  | n + 1, .lam name type body _ => .lam name type (explicitBinders n body) .default
  | n + 1, .mdata _ e => explicitBinders (n + 1) e
  | _, e => e

/-- The closed term `e` as source text that elaborates to it (`binders`: the names of the bound
variables in scope, innermost last, `_b<depth>`), with each subterm of `shared` printed as the
constant (its source text) it maps to: applications `(@f a₁ … aₙ)` with the head of an
application or a variable always under `@`, and an applied `fun` with explicit binders
(`explicitBinders`), so that no implicit argument is inserted; an argument `Eq.refl` as
`(by validate_rfl)`, the kernel's check at the type of its binder (the elaborator does not see
`evaluate_valid (Eq.refl s)` of an inlined value as an instance of `a = a`). -/
partial def sourceWith (shared : Std.HashMap Expr String) (binders : Array String) (e : Expr) :
    Except String String :=
  match shared.get? e with
  | some text => .ok text
  | none =>
  match e with
  | .bvar index =>
      if index < binders.size then .ok s!"@{binders[binders.size - 1 - index]!}"
      else .error "the term has a loose bound variable"
  | .fvar _ => .error "the term has a free variable"
  | .mvar _ => .error "the term has a metavariable"
  | .sort level => do return s!"(Sort ({← levelText level}))"
  | .const name levels => constantText name levels
  | e@(.app ..) => do
      let head := e.getAppFn
      let arguments := e.getAppArgs
      let headText ← match shared.get? head, head with
        | some text, _ => pure text
        | none, .const name levels => constantText name levels
        | none, .bvar _ => sourceWith shared binders head
        | none, _ =>
            pure s!"({← sourceWith shared binders (explicitBinders arguments.size head)})"
      -- an argument `Eq.refl` is proved again by `validate_rfl` at the binder's type (an
      -- inlined value's `evaluate_valid (Eq.refl s)` needs the kernel, not the elaborator)
      let arguments ← arguments.toList.mapM fun argument =>
        if argument.consumeMData.isAppOfArity ``Eq.refl 2 then pure "(by validate_rfl)"
        else sourceWith shared binders argument
      return s!"({" ".intercalate (headText :: arguments)})"
  | .lam _ type body info => do
      let name := s!"_b{binders.size}"
      return s!"(fun {binderText info name (← sourceWith shared binders type)} => \
        {← sourceWith shared (binders.push name) body})"
  | .forallE _ type body info => do
      let name := s!"_b{binders.size}"
      return s!"(∀ {binderText info name (← sourceWith shared binders type)}, \
        {← sourceWith shared (binders.push name) body})"
  | .letE _ type value body _ => do
      let name := s!"_b{binders.size}"
      return s!"(let {name} : {← sourceWith shared binders type} := \
        {← sourceWith shared binders value}; {← sourceWith shared (binders.push name) body})"
  | .lit (.natVal n) => .ok s!"(nat_lit {n})"
  | .lit (.strVal s) => .ok s.quote
  | .mdata _ e => sourceWith shared binders e
  | .proj _ index e => do return s!"(({← sourceWith shared binders e}).{index + 1})"

/-- The subterms of `e` that `sourceWith` prints: the head of an application that is not a
constant or a variable and its arguments, the binder type and body of a binder, the parts of a
`let`, the term under metadata or a projection. -/
def printedChildren : Expr → Array Expr
  | e@(.app ..) =>
      let head := e.getAppFn
      (if head.isConst || head.isBVar then #[] else #[head]) ++ e.getAppArgs
  | .lam _ type body _ | .forallE _ type body _ => #[type, body]
  | .letE _ type value body _ => #[type, value, body]
  | .mdata _ e | .proj _ _ e => #[e]
  | _ => #[]

/-- The number of references to each printed subterm (`printedChildren`) in the graph of `e`,
each subterm followed once. -/
partial def countReferences (e : Expr) : StateM (Std.HashMap Expr Nat) Unit := do
  let count := (← get).getD e 0
  modify (·.insert e (count + 1))
  if count == 0 then
    for child in printedChildren e do countReferences child

/-- Whether the subterm `e`, referenced `count` times, is printed once as a definition: it is
closed, referenced more than once and not an atom (a constant, a literal, a sort or a variable)
or a shallow term (`Expr.approxDepth` below 3). -/
def isShared (e : Expr) (count : Nat) : Bool :=
  count ≥ 2 && !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && e.approxDepth ≥ 3 &&
    match e with
    | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => true
    | _ => false

/-- Visit `e` after `seen` in the post-order of `sharedOf`, adding the shared subterms (by the
reference counts `counts`) to `order`. -/
partial def sharedVisit (counts : Std.HashMap Expr Nat) (e : Expr) :
    StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, order) => (seen.insert e, order)
  for child in printedChildren e do sharedVisit counts child
  if isShared e (counts.getD e 0) then
    modify fun (seen, order) => (seen, order.push e)

/-- The shared subterms (`isShared`) of `roots` in an order in which each comes after the shared
subterms it contains (a post-order traversal). -/
def sharedOf (roots : Array Expr) : Array Expr :=
  let ((), counts) := (roots.forM countReferences).run {}
  let ((), (_, order)) := (roots.forM (sharedVisit counts)).run ({}, #[])
  order

/-- One equation of the certificates of a function that a proof of them closes by `Eq.refl`:
the constant whose value has the proof, and the equation `@Eq α lhs rhs`. -/
structure Check where
  owner : Name
  equation : Expr
  deriving Inhabited

/-- Whether `e` is `@Eq.refl α a`, up to metadata. -/
def isRefl (e : Expr) : Bool :=
  e.consumeMData.isAppOfArity ``Eq.refl 2

/-- The closed applications in `e` with an argument `Eq.refl` (`isRefl`), each once, added to
`found` in the order of a traversal; `seen` holds the subterms visited. -/
partial def reflApplications (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, found) => (seen.insert e, found)
  if e.isApp && !e.hasLooseBVars && e.getAppArgs.any isRefl then
    modify fun (seen, found) => (seen, found.push e)
  match e with
  | .app f a => reflApplications f; reflApplications a
  | .lam _ t b _ | .forallE _ t b _ => reflApplications t; reflApplications b
  | .letE _ t v b _ => reflApplications t; reflApplications v; reflApplications b
  | .mdata _ b | .proj _ _ b => reflApplications b
  | _ => pure ()

/-- The equations of the certificates proved by `Eq.refl` in the constants `closure`, constant by
constant in the order of their names, each equation once: the type of a theorem whose value is
`Eq.refl`, and in the value of each constant (the definitions and the proofs of the theorems),
the type of the binder of each argument `Eq.refl` of an application; equations whose sides are
the same term, or that have a free variable or a metavariable, are left out. -/
def checksOf (closure : Std.HashMap Name ConstantInfo) : MetaM (Array Check) := do
  let names := closure.keys.toArray.qsort Name.lt
  let mut checks : Array Check := #[]
  for name in names do
    let some info := closure.get? name | continue
    let some value := info.value? (allowOpaque := true) | continue
    let mut equations : Array Expr := #[]
    if isRefl value then equations := equations.push info.type
    let ((), (_, found)) := (reflApplications value).run ({}, #[])
    for application in found do
      let arguments := application.getAppArgs
      for i in [0:arguments.size] do
        unless isRefl arguments[i]! do continue
        let type ← whnf (← inferType (mkAppN application.getAppFn arguments[:i]))
        if let .forallE _ domain _ _ := type then
          equations := equations.push (← instantiateMVars domain)
    for equation in equations do
      let equation := equation.consumeMData
      let some (_, lhs, rhs) := equation.eq? | continue
      if lhs == rhs || equation.hasLooseBVars || equation.hasFVar || equation.hasMVar then continue
      unless checks.any (·.equation == equation) do
        checks := checks.push { owner := name, equation }
  return checks

/-- Whether the file of a certificate replaces the constant `name` by its value (`inlineRun`): a
private constant (no source names it), or a constant in no module that the certifying environment
imports and not in the module's own environment `moduleEnv` (a certificate of certify's own run,
such as `Color.ctorIdx.codegen.record` in the checks of `classify`, which certify certifies but no
module defines). -/
def inlined (moduleEnv : Environment) (name : Name) : MetaM Bool := do
  return isPrivateName name ||
    ((← getEnv).getModuleIdxFor? name).isNone && !moduleEnv.contains name

/-- `e` with each constant that the file replaces by its value (`inlined`) replaced by the value of
its definition or theorem at its universe levels, applied to the constant's arguments by
β-reduction (`Expr.beta`: an applied `fun` with an implicit binder, the value of a constant with
implicit or instance parameters, does not elaborate from its text, and fails with `Application
type mismatch`), again in the result until none is left; a
constant without such a value is kept (`closureMissing` reports it). -/
def inlineRun (moduleEnv : Environment) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Core.transform e (pre := fun e => do
    if let .const name levels := e.getAppFn then
      if ← inlined moduleEnv name then
        let value? := match env.find? name with
          | some (.defnInfo info) => some (info.value, info.levelParams)
          | some (.thmInfo info) => some (info.value, info.levelParams)
          | _ => none
        if let some (value, params) := value? then
          return .visit ((value.instantiateLevelParams params levels).beta e.getAppArgs)
    return .continue)

/-- The constants of `used` that the file's imports, `LeanCodegen.Tactic.Codegen.Certify` and the
module, do not have after `inlineRun`: those still `inlined`, each with its kind. -/
def closureMissing (moduleEnv : Environment) (used : NameSet) : MetaM (List String) := do
  let env ← getEnv
  let mut missing := #[]
  for name in used.toList do
    if ← inlined moduleEnv name then
      let kind := match env.find? name with
        | some (.opaqueInfo _) => "an opaque constant"
        | some (.axiomInfo _) => "an axiom"
        | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) => "an inductive type"
        | some (.quotInfo _) => "a quotient constant"
        | some _ => "a constant"
        | none => "no constant of the environment"
      missing := missing.push s!"{name} ({kind}{if isPrivateName name then ", private" else ""})"
  return missing.toList

/-- The scalar types of the fragment: the Lean types that the IR passes as C scalars, the types of
the arguments of the fragment (`EntryCheck.typedCheck` takes each of them). -/
def scalarTypes : List Name := [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Bool]

/-- The result types of the fragment, apart from the argument types: the types whose
result `EntryCheck.wordCheck` takes. It decides the cast of the result from
the C return type to `int` (`cast_toInt_eq`), so a `UInt64` or `USize` result, a Clight `long`,
is taken at its low 32 bits, and the result types are the scalar types. -/
def resultTypes : List Name := scalarTypes

/-- Whether `type` is passed as a C scalar of one of the types `types`: one of `types`; an
enumeration, an inductive type without parameters or indices with at least two constructors, none
with a field (the IR passes it as a `UInt8`, `UInt16` or `UInt32`); or a structure without
parameters or indices whose one constructor has exactly one field that is not a proof, of such a
type (the IR passes the field: `Char` is its `UInt32`). `Float` and `Float32` are not (the
fragment's scalars are integers; their models are structures over integers, but the IR passes a C
`double` or `float`). `depth` bounds the structures unfolded. -/
def isCScalar (types : List Name) (type : Expr) (depth : Nat := 8) : MetaM Bool := do
  let type ← whnfR type
  if types.any type.isConstOf then return true
  if [``Float, ``Float32].any type.isConstOf then return false
  let .const name _ := type | return false
  let some (.inductInfo info) := (← getEnv).find? name | return false
  if info.numParams != 0 || info.numIndices != 0 || info.ctors.isEmpty then return false
  if info.ctors.length >= 2 then
    return ← info.ctors.allM fun ctor => do
      let some (.ctorInfo constructor) := (← getEnv).find? ctor | return false
      return constructor.numFields == 0
  let [ctor] := info.ctors | return false
  let some (.ctorInfo constructor) := (← getEnv).find? ctor | return false
  match depth with
  | 0 => return false
  | depth + 1 =>
    forallTelescopeReducing constructor.type fun fields _ => do
      let mut relevant := #[]
      for field in fields do
        unless ← isProp (← inferType field) do relevant := relevant.push field
      let #[field] := relevant | return false
      isCScalar types (← inferType field) depth

/-- Whether `type` is passed as a C scalar (`isCScalar` at `scalarTypes`), the parameter types of
the fragment. -/
def isScalarType (type : Expr) (depth : Nat := 8) : MetaM Bool :=
  isCScalar scalarTypes type depth

/-- Why the parameter and result types of the function `f` are not those of the fragment (none
when they are): a parameter type that is not a C scalar (`isScalarType`), and a result type that
is not one of `resultTypes` (`isCScalar`). -/
def typeReasons (f : Name) : MetaM (List String) := do
  let info ← getConstInfo f
  forallTelescopeReducing info.type fun parameters result => do
    let mut found := #[]
    for parameter in parameters do
      let type ← inferType parameter
      unless ← isScalarType type do found := found.push s!"the parameter type {← ppExpr type}"
    unless ← isCScalar resultTypes result do
      found := found.push s!"the result type {← ppExpr result}"
    return found.toList

/-- The witness nodes outside the fragment: calls (`call`, `once`, `pap`) and the runtime (`rc`,
`setters`, `read`), and `hole`. -/
def outsideNodes : List String := ["call", "once", "pap", "rc", "setters", "read", "hole"]

/-- Why the check with the profile, call table and witness `module` and `witness` of the function
`f` is not in the fragment (none when it is): the witness nodes outside it, a call table with a
call target, a static or a once cell, and the parameter and result types of `f` outside it
(`typeReasons`). -/
def fragmentReasons (f : Name) (module witness : Expr) : MetaM (List String) := do
  let nodes := (witness.getUsedConstants.toList.filterMap fun
      | .str parent node => if parent == ``BodyWitness then some node else none
      | _ => none).eraseDups
  let mut reasons := (nodes.filter outsideNodes.contains).map (s!"a {·} node")
  let module ← whnfD module
  match module.getAppFnArgs with
  | (``BodyModule.mk, #[_, _, targets, statics, onces]) =>
      for (field, value) in [("call target", targets), ("static", statics),
          ("once cell", onces)] do
        unless (← whnfD value).isAppOf ``List.nil do
          reasons := reasons ++ [s!"a {field}"]
  | _ => reasons := reasons ++ ["a call table that does not reduce to BodyModule.mk"]
  return reasons ++ (← typeReasons f)

/-- The routes of the scalar fragment of `Entry.check`: the scalar, no-runtime, no-call
fragment routes of `Closing.Input.check` (certify's verdict names the route by
`Fragment.text`). -/
def fragmentRoutes : List String := ["return", "straightLine", "casesLine"]

/-- The fuel of `EntryCheck.Calls.check` in an entry certificate of the calls form
(`EntryForm.calls`): the bound on the recursion depth of `EntryCheck.Calls.runStmt`, not on the
number of steps (every recursive call of `runStmt` takes one unit, and at a call the body of the
callee and the rest of the caller each get the remaining fuel); a run that needs more gives
`none`, the check is `false`, and the row has no entry certificate. It is also the fuel `depth`
of the module certificates of the module form (`EntryForm.module`,
`EntryCheck.ModuleCertificate.depth`): the fuel of the readback denotation of the input's
declaration (`EntryCheck.Calls.readbackCheck`, `Source.closedSummaries`), which a call of a member
takes one unit of and nothing else does, so a run whose calls nest deeper gives no answer, the
check is `false`, and the row has no entry certificate of the module form. -/
def callsFuel : Nat := 4096

/-- The form of an entry certificate (`entryFormText`): `EntryCheck.check` at the fragment
`constructor` (a constructor of `Fragment`), `EntryCheck.Calls.check` with the fuel `fuel`, or
`EntryCheck.check` at the module route with the module certificate `⟨entries, depth, links⟩`
(`EntryCheck.Route.module`, with the links of `lean.h` functions). -/
inductive EntryForm where
  /-- `EntryCheck.Certificate` at the fragment `constructor`. -/
  | fragment (constructor : Name)
  /-- `EntryCheck.Calls.Certificate` with the fuel `fuel`. -/
  | calls (fuel : Nat)
  /-- `EntryCheck.Certificate` at the module route, with the module certificate whose entries are
  `entries`, whose fuel is `depth` and whose links are the header-row externs `links`
  (`EntryCheck.ModuleCertificate`). -/
  | module (entries : List (Nat × BodyWitness)) (depth : Nat) (links : List Name)

/-- The module, and namespace, of the check of the form `form`: `LeanCodegen.EndToEnd.EntryCheck`
(the fragment and the module form) or `LeanCodegen.EndToEnd.EntryCheck.Calls`. -/
def EntryForm.checkModule : EntryForm → Name
  | .fragment _ => `LeanCodegen.EndToEnd.EntryCheck
  | .calls _ => `LeanCodegen.EndToEnd.EntryCheck.Calls
  | .module .. => `LeanCodegen.EndToEnd.EntryCheck

/-- The text of the form `form` in the lines and headers: `fragment <route>`,
`calls form, fuel <fuel>` or `module form, <n> functions, fuel <depth>` (`n` the number of
entries), followed by `, <k> lean.h links` when the module certificate has `k > 0` links. -/
def EntryForm.text : EntryForm → String
  | .fragment (.str _ route) => s!"fragment {route}"
  | .fragment constructor => s!"fragment {constructor}"
  | .calls fuel => s!"calls form, fuel {fuel}"
  | .module entries depth links =>
      s!"module form, {entries.length} functions, fuel {depth}" ++
        if links.isEmpty then "" else s!", {links.length} lean.h links"

/-- Why the function `f`, whose certificates take the route `route?` and have the checks
`checks`, is not in the scalar fragment of `Entry.check` (none when it is): a route that is
not one of `fragmentRoutes` and has no `BodyModule.validate` check, the reasons of
`fragmentReasons` for each `BodyModule.validate` check, and the parameter and result types of `f`
outside the fragment (`typeReasons`: a parameter that is not a C scalar, a result that is not one
of `resultTypes`). -/
def rowReasons (f : Name) (route? : Option String) (checks : Array Check) :
    MetaM (List String) := do
  let validations := checks.filterMap fun check =>
    let lhs := check.equation.appFn!.appArg!
    if lhs.isAppOfArity ``BodyModule.validate 12 then some lhs.getAppArgs else none
  let mut reasons := []
  if validations.isEmpty then
    match route? with
    | some route => unless fragmentRoutes.contains route do reasons := [s!"the route {route}"]
    | none => reasons := ["no route of certify's verdict"]
  else
    let binders ← forallTelescope (← getConstInfo ``BodyModule.validate).type fun xs _ =>
      xs.mapM fun x => x.fvarId!.getUserName
    let at_ (arguments : Array Expr) (binder : Name) :=
      arguments[binders.findIdx? (· == binder) |>.getD 0]!
    for arguments in validations do
      let witnessReasons ← fragmentReasons f (at_ arguments `module) (at_ arguments `witness)
      reasons := reasons ++ witnessReasons.filter (!reasons.contains ·)
  return reasons ++ (← typeReasons f).filter (!reasons.contains ·)

/-- `text` as an error of `MetaM`. -/
def liftExcept {α : Type} : Except String α → MetaM α
  | .ok value => pure value
  | .error error => throwError m!"{error}"

/-- The binder names of the first `count` binders of `type`, as names of definitions: `a<j>` for
an inaccessible one or one that comes again. -/
def argumentNames (type : Expr) (count : Nat) : MetaM (Array Name) := do
  let names ← forallBoundedTelescope type (some count) fun xs _ =>
    xs.mapM fun x => x.fvarId!.getUserName
  let mut result := #[]
  for j in [0:count] do
    let name := names[j]?.getD .anonymous
    let usable := match name with
      | .str .anonymous part => !name.hasMacroScopes && !name.isInaccessibleUserName &&
          !part.any (· == '»') && !result.contains name && part != "valid"
      | _ => false
    result := result.push (if usable then name else .mkSimple s!"a{j}")
  return result

/-- A definition `name : type := value` of the file, a theorem when `type` is a proposition. -/
def declarationText (doc name type value : String) (proposition : Bool) : String :=
  if proposition then s!"/-- {doc} -/\ntheorem {name} :\n    {type} :=\n  {value}\n\n"
  else s!"/-- {doc} -/\nnoncomputable def {name} :\n    {type} :=\n  {value}\n\n"

/-- The text of the check `check` under `ns`: the definitions of the arguments of the head
constant of its left side and the theorem `ns.valid`, with the shared subterms `shared` printed as
their definitions. -/
def checkText (ns : Name) (shared : Std.HashMap Expr String) (check : Check) :
    MetaM String := do
  let some (_, lhs, rhs) := check.equation.eq? | throwError "not an equation"
  let .const eqName eqLevels := check.equation.getAppFn | throwError "not an equation"
  let print (e : Expr) := liftExcept (sourceWith shared #[] e)
  let lhsText ← match lhs.getAppFn with
    | .const head levels => do
        let arguments := lhs.getAppArgs
        let binders ← argumentNames ((← getConstInfo head).instantiateTypeLevelParams levels)
          arguments.size
        let mut texts := #[]
        let mut defs := ""
        for j in [0:arguments.size] do
          let argument := arguments[j]!
          let type ← instantiateMVars (← inferType argument)
          let defName ← liftExcept (nameText (ns ++ binders[j]!))
          texts := texts.push s!"@{defName}"
          defs := defs ++ declarationText s!"The argument `{binders[j]!}` of `{head}` in \
            `{check.owner}`." defName (← print type) (← print argument) (← isProp type)
        pure (defs, s!"({← liftExcept (constantText head levels)} {" ".intercalate texts.toList})")
    | _ => pure ("", ← print lhs)
  let (defs, application) := lhsText
  let validName ← liftExcept (nameText (ns ++ `valid))
  return defs ++ s!"/-- The equation of `{check.owner}` proved by `Eq.refl`: one kernel check \
    (`validate_rfl`). -/\ntheorem {validName} :\n    ({← liftExcept (constantText eqName eqLevels)} \
    {← print (check.equation.getArg! 0)} {application} {← print rhs}) := by\n  validate_rfl\n\n"

/-- The head constant of the left side of the equation of `check`, for the lines of the file. -/
def headOf (check : Check) : Name :=
  match check.equation.eq? with
  | some (_, lhs, _) => lhs.getAppFn.constName?.getD .anonymous
  | none => .anonymous

/-- The checks of the closure `closure` (`checksOf`) with the constants that the file of a
certificate cannot import replaced by their values (`inlineRun`, at the module's elaborated
environment `moduleEnv`): the equations of the file (`fileText`) and the checks whose reasons
`rowReasons` gives (`fileText`, `emitEntries`). -/
def rowChecks (moduleEnv : Environment) (closure : Std.HashMap Name ConstantInfo) :
    MetaM (Array Check) := do
  (← checksOf closure).mapM fun check => do
    return { check with equation := ← inlineRun moduleEnv check.equation }

/-- The definitions `ns.s<k>` of the subterms that occur more than once in `roots` (`sharedOf`),
each after those it names, as the text of a file: the text, the map from each such subterm to the
name that `sourceWith` prints for it, and their number. -/
def sharedDeclarations (ns : Name) (roots : Array Expr) :
    MetaM (String × Std.HashMap Expr String × Nat) := do
  let order := sharedOf roots
  let mut shared : Std.HashMap Expr String := {}
  let mut body := ""
  for k in [0:order.size] do
    let e := order[k]!
    let name ← liftExcept (nameText (ns ++ .mkSimple s!"s{k}"))
    let type ← instantiateMVars (← inferType e)
    body := body ++ declarationText "A shared subterm." name
      (← liftExcept (sourceWith shared #[] type)) (← liftExcept (sourceWith shared #[] e))
      (← isProp type)
    shared := shared.insert e s!"@{name}"
  return (body, shared, order.size)

/-- The file of the certificate data of the request `request` of the module `module` (whose
elaborated environment is `moduleEnv`) in the certifying environment, the checks in the values of
`closure`, the route `route?` of certify's verdict; with the line that certify prints for it. The
equations are those of `checksOf` with the constants that the file cannot import replaced by their
values (`inlineRun`), so that the file imports `LeanCodegen.Tactic.Codegen.Certify` and `module`
alone; an error when a constant is left that neither has (`closureMissing`). -/
def fileText (moduleEnv : Environment) (module : Name) (request : Bridge.Request)
    (route? : Option String) (closure : Std.HashMap Name ConstantInfo) :
    MetaM (String × String) := do
  let f := request.constant
  let checks ← rowChecks moduleEnv closure
  let used := checks.foldl (init := NameSet.empty) fun used check =>
    check.equation.getUsedConstants.foldl (·.insert ·) used
  let missing ← closureMissing moduleEnv used
  unless missing.isEmpty do
    throwError m!"the checks use constants that neither {`LeanCodegen.Tactic.Codegen.Certify} \
      nor {module} has and that have no value to replace them: {", ".intercalate missing}"
  let imports := [`LeanCodegen.Tactic.Codegen.Certify, module]
  let ns := `LeanCodegenCertificate ++ privateToUserName f
  let roots := checks.foldl (init := #[]) fun roots check =>
    roots ++ check.equation.getAppArgs
  let (sharedText, shared, sharedCount) ← sharedDeclarations ns roots
  let mut body := sharedText
  let mut marks := #[]
  for i in [0:checks.size] do
    let check := checks[i]!
    marks := marks.push s!"c{i} ({check.owner}): {headOf check}"
    body := body ++ (← checkText (ns ++ .mkSimple s!"c{i}") shared check)
  let reasons ← rowReasons f route? checks
  let routeText := route?.getD "none"
  let fragment := if reasons.isEmpty then "in the fragment: scalar, no runtime, no call"
    else s!"not in the fragment: {", ".intercalate reasons}"
  let importText := "\n".intercalate (imports.map (s!"import {·}"))
  let header := s!"/-\nGenerated by `lake exe certify --emit-certificate` \
    (LeanCodegenCertify.Certificate) for `{f}` of `{module}`: the arguments of the \
    {checks.size} equation(s) that its certificates prove by `Eq.refl`, and `valid` for \
    each.\nroute {routeText}; {fragment}.\n{"\n".intercalate marks.toList}\n-/\n\n"
  let text := header ++ importText ++ "\n\nset_option autoImplicit false\n\
    set_option maxRecDepth 100000\nset_option maxHeartbeats 10000000\n\n" ++ body
  let line := s!"route {routeText}; {fragment}; {checks.size} equation(s) by Eq.refl \
    ({", ".intercalate (checks.toList.map (toString ∘ headOf)).eraseDups}), {sharedCount} shared \
    subterm(s), {text.length} characters; imports {", ".intercalate (imports.map toString)}"
  return (text, line)

/-- The field `field` of the closed `Closing.Input` term `input` as it is written: the argument of
`Closing.Input.mk` at the field's position, after the head of `input` is unfolded
(`unfoldDefinition?`, with `whnfCore` between) until it is that constructor, so that a constant
there, such as `f.codegen.record`, stays the constant; an error when it does not unfold to it. -/
def inputField (input : Expr) (field : Name) : MetaM Expr := do
  let fields := getStructureFields (← getEnv) ``LeanCodegen.EndToEnd.Closing.Input
  let some index := fields.findIdx? (· == field)
    | throwError m!"{``LeanCodegen.EndToEnd.Closing.Input} has no field {field}"
  let mut term := input
  for _ in [0:1024] do
    term ← whnfCore term
    if term.isAppOfArity ``LeanCodegen.EndToEnd.Closing.Input.mk fields.size then
      return term.getArg! index
    let some next ← unfoldDefinition? term
      | throwError m!"the input {input} does not unfold to \
          {``LeanCodegen.EndToEnd.Closing.Input.mk}:{indentExpr term}"
    term := next
  throwError m!"the input {input} does not unfold to {``LeanCodegen.EndToEnd.Closing.Input.mk} \
    in 1024 steps"

/-- The value of the closed Boolean `e` (`whnfD`: `Bool.true` or `Bool.false`); an error
otherwise. -/
def inputBool (e : Expr) : MetaM Bool := do
  let value ← whnfD e
  if value.isConstOf ``Bool.true then return true
  if value.isConstOf ``Bool.false then return false
  throwError m!"the Boolean{indentExpr e}\ndoes not reduce to true or false"

/-- The first node of the body `code` under which the witness search leaves a hole, as text: the
call of the function that it names, or the kind of the node. -/
def holeText (code : Lean.Compiler.LCNF.Code .impure) : String :=
  match code with
  | .let declaration _ => match declaration.value with
    | .fap name _ => s!"the call of {name}"
    | .pap name _ => s!"the partial application of {name}"
    | _ => "a let value that the search does not take"
  | .inc .. | .dec .. => "a reference count instruction"
  | _ => "a node that the search does not take"

/-- **The links of the module certificate of a function**: the names that the impure
bodies of the members `Tactic.Codegen.Calls.reach evaluation index` call
(`Tactic.Codegen.Module.codeCalls`) that are no member and have a header row (`Header.rowBodyOf?`:
the `lean.h` functions of `UIntHeaderClight.definitions`, such as `UInt32.add`), in the order of
their first call, without repetitions. Untrusted data: `EntryCheck.moduleCheck` decides the call
table of the links. -/
def moduleLinkNames (evaluation : LeanCodegen.EndToEnd.Evaluation) (index : Nat) : List Name :=
  let definitions :=
    (LeanCodegen.Tactic.Codegen.Calls.reach evaluation index).filterMap (evaluation.definitions[·]?)
  let names := definitions.map (·.declaration.name)
  (definitions.flatMap fun definition => match definition.declaration.value with
      | .code code => LeanCodegen.Tactic.Codegen.Module.codeCalls code
      | _ => []).eraseDups.filter fun name =>
    !names.contains name &&
      (LeanCodegen.CompCert.V318.Concrete.Runtime.Header.rowBodyOf? name).isSome

/-- **The entries of the module certificate of a function, from its compiled module** (with the
links of `lean.h` functions): the members of the module route of
the definition at `index` of `evaluation` (`Tactic.Codegen.Calls.reach`), each with the witness of
the body validator for its body that the search without node checks finds (`Body.search` with
`checkNodes := false`) with one call target per link (`moduleLinkNames`) and then per member, in
that order (the order of `EntryCheck.moduleTargets`, so that the witness's `call i` is the call of
the `i`-th link, or of a member after the links). An error when `index` reaches no other definition
and calls no function of `lean.h`, when a member is not a definition with an impure body, when a
body does not quote (`Quote.quoteCode`), or when a witness has a hole (`BodyWitness.holes`: a call
of a function that is neither a member nor a link, such as a conversion `UInt32.toNat`, which
`EntryCheck.moduleCheck` does not take). Untrusted data: the consumer's kernel decides
`EntryCheck.moduleCheck` at the entries and the links. -/
def moduleEntries (evaluation : LeanCodegen.EndToEnd.Evaluation) (index : Nat) :
    MetaM (List (Nat × BodyWitness)) := do
  let members := LeanCodegen.Tactic.Codegen.Calls.reach evaluation index
  let definitions ← members.mapM fun i => do
    let some definition := evaluation.definitions[i]?
      | throwError m!"no definition {i} in the evaluation"
    return definition
  let links := moduleLinkNames evaluation index
  if members.length ≤ 1 && links.isEmpty then
    throwError "the body calls no other function of its module and no function of lean.h \
      (Tactic.Codegen.Module.members?, Header.rowBodyOf?)"
  let unused := mkConst ``Unit.unit
  let context : LeanCodegen.Tactic.Body.SearchContext :=
    { profile := unused, module := unused, P := unused, callee := unused,
      targetNames := (links ++ definitions.map (·.declaration.name)).toArray.map some,
      checkNodes := false }
  (members.zip definitions).mapM fun (i, definition) => do
    let name := definition.declaration.name
    let .code code := definition.declaration.value
      | throwError m!"the member {name} is an extern, not a definition with an impure body"
    let codeE ← liftExcept (LeanCodegen.Tactic.Quote.quoteCode code)
    let (witness, _) ← (LeanCodegen.Tactic.Body.search context codeE).run #[]
    if let hole :: _ := witness.holes code then
      throwError m!"the witness of the member {name} has {(witness.holes code).length} hole(s), \
        the first at {holeText hole}, which is not a call of a member or of a function of lean.h"
    return (i, witness)

/-- The module form of the entry certificate of the function whose pipeline input is `input`
(`f.codegen.input`), generated from its compiled module: `moduleEntries` at the
evaluation of the input's recording under `Config.lp64With false` (the evaluation of
`EntryCheck.inputOf` at an input that is neither inlined nor filtered) and the input's index, with
the fuel `callsFuel`. The recording is the value that the interpreter computes for the constant
of the input's `recording` field (`Tactic.Codegen.evalRecording`, the constant
`g.codegen.record` that `certify_codegen` added and compiled), and the links `moduleLinkNames`
there. An error when the input is inlined or filtered (`EntryCheck.Calls.calleesCheck` takes
neither), when the recording is not a constant, when the evaluation fails, and the errors of
`moduleEntries`. -/
def moduleForm (input : Expr) : MetaM EntryForm := do
  let inlineClosure ← inputBool (← inputField input `inlineClosure)
  let filtered ← inputBool (← inputField input `filtered)
  if inlineClosure || filtered then
    throwError m!"the input is inlined or filtered (inlineClosure {inlineClosure}, filtered \
      {filtered}), which the module route does not take"
  let recordingE ← inputField input `recording
  let some recordName := recordingE.constName?
    | throwError m!"the recording{indentExpr recordingE}\nis not a constant"
  let recording ← LeanCodegen.Tactic.Codegen.evalRecording recordName
  let (index, _) ← Bridge.natValue (← inputField input `index)
  match LeanCodegen.EndToEnd.evaluate (LeanCodegen.EndToEnd.Config.lp64With false) recording with
  | .error error =>
      throwError m!"the evaluation of {recordName} under Config.lp64With false fails: \
        {(repr error).pretty 100}"
  | .ok evaluation =>
      return .module (← moduleEntries evaluation index) callsFuel (moduleLinkNames evaluation index)

/-- The entry certificate of the row `request` of the module `module` (whose elaborated environment
is `moduleEnv`) of the form `form` and the bridge's entry at its point `point`, in the certifying
environment, with the line that certify prints for it (the fragment form is that of
audit/bridge/certify/entry/mkentry.py, with every name printed in full by `nameText`; there are also
the calls form and the module form). Below, `C` is the check's
module `form.checkModule` (`EntryCheck`, or `EntryCheck.Calls` for the calls form). Under
`LeanCodegenEntryCertificate.<f>`: `recording`, the recording of `f.codegen.input` with the
constants that the file cannot import replaced by their values (`inputField`, `inlineRun`; an
error when one is left that no import has, `closureMissing`); `certificate`, the plain-data
`C.Certificate` ⟨recording, inlineClosure, filtered, index, fragment⟩ (the fuel in place of the
fragment for the calls form, the route `EntryCheck.Route.module` at the module certificate of the
form for the module form, its entries printed as a shared term) with the flags and the index of
`f.codegen.input`;
`certificate_input` (`decide +kernel`) and `pipelineInput`; the bridge's `entryIdentifier`
(`lean_codegen_entry`, as `Bridge.add` states the entry), `entryArguments`, `entryResult` and
`entryWord` (the values of `f.codegen.bridge.pointArguments`, `pointResult` and `pointWord`);
`checked`, `C.check` at them, the term of the Rocq consumer's `vm_compute` (the fragment form; no
Rocq consumer evaluates the calls form or the module form yet); `checked_eq :
checked = true` (`decide +kernel`); and `runs`, `C.check_sound checked_eq`. The subterms that
occur more than once are definitions (`sharedDeclarations`). The file imports
`LeanCodegen.Tactic.Codegen.Certify` (with the module, the imports at which `closureMissing`
checks the constants), `C` and `module`. -/
def entryFormText (moduleEnv : Environment) (module : Name) (request : Bridge.Request)
    (form : EntryForm) (point : Bridge.EntryPoint) : MetaM (String × String) := do
  let f := request.constant
  let inputName := f ++ `codegen ++ `input
  unless (← getEnv).contains inputName do
    throwError m!"no {inputName} in the certifying environment"
  let input := mkConst inputName
  let recording ← inlineRun moduleEnv (← inputField input `recording)
  let inlineClosure ← inputBool (← inputField input `inlineClosure)
  let filtered ← inputBool (← inputField input `filtered)
  let (index, _) ← Bridge.natValue (← inputField input `index)
  let entries? ← match form with
    | .module entries _ _ => do
        let pairs ← entries.mapM fun (i, witness) => do
          return mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero])
            #[mkConst ``Nat, mkConst ``BodyWitness, mkRawNatLit i,
              ← LeanCodegen.Tactic.Body.witnessExpr witness]
        pure (some (← mkListLit (← mkAppM ``Prod #[mkConst ``Nat, mkConst ``BodyWitness]) pairs))
    | _ => pure none
  let roots := #[recording, point.arguments, point.result, point.word] ++ entries?.toArray
  let used := roots.foldl (init := NameSet.empty) fun used e =>
    e.getUsedConstants.foldl (·.insert ·) used
  let missing ← closureMissing moduleEnv used
  unless missing.isEmpty do
    throwError m!"the recording or the entry uses constants that neither \
      {`LeanCodegen.Tactic.Codegen.Certify} nor {module} has and that have no value to replace \
      them: {", ".intercalate missing}"
  let imports := [`LeanCodegen.Tactic.Codegen.Certify, form.checkModule, module]
  let ns := `LeanCodegenEntryCertificate ++ privateToUserName f
  let (sharedText, shared, sharedCount) ← sharedDeclarations ns roots
  let print (e : Expr) := liftExcept (sourceWith shared #[] e)
  let own (suffix : Name) := liftExcept (nameText (ns ++ suffix))
  let full (name : Name) := liftExcept (nameText name)
  let bool (value : Bool) := full (if value then ``Bool.true else ``Bool.false)
  let recordingName ← own `recording
  let certificateName ← own `certificate
  let certificateInputName ← own `certificate_input
  let pipelineName ← own `pipelineInput
  let identifierName ← own `entryIdentifier
  let argumentsName ← own `entryArguments
  let resultName ← own `entryResult
  let wordName ← own `entryWord
  let checkedName ← own `checked
  let checkedEqName ← own `checked_eq
  let runsName ← own `runs
  let entryCheck (suffix : Name) := full (form.checkModule ++ suffix)
  let checkText := (form.checkModule.replacePrefix `LeanCodegen.EndToEnd .anonymous).toString
  let closing (suffix : Name) := full (``LeanCodegen.EndToEnd.Closing.Input ++ suffix)
  let scalar ← full `LeanCodegen.Runtime.Scalar
  let checkedProgram ← full `LeanCodegen.CompCert.V318.Concrete.CheckedProgram
  let programInput ← full `LeanCodegen.CompCert.V318.Concrete.CheckedProgram.input
  let clightModel ← full `LeanCodegen.CompCert.V318.Concrete.clightModel
  let pipelineProgram := s!"({programInput} ({← closing `program} {pipelineName}))"
  let pipelineIdentifier := s!"({← closing `identifier} {pipelineName})"
  let pipelineFunction := s!"({← closing `function} {pipelineName})"
  let (last, lastLine) ← match form with
    | .fragment constructor => do
        let route := match constructor with
          | .str _ route => route
          | _ => toString constructor
        pure (← full constructor, s!".{route}")
    | .calls fuel => pure (toString fuel, toString fuel)
    | .module entries depth links => do
        let some entriesE := entries? | throwError "no entries of the module form"
        pure (s!"({← full `LeanCodegen.EndToEnd.EntryCheck.Route.module}\n      \
            ({← full `LeanCodegen.EndToEnd.EntryCheck.ModuleCertificate.mk} {← print entriesE} \
            {depth} {← print (toExpr links)}))",
          s!".module ⟨{entries.map Prod.fst}, {depth}" ++
            (if links.isEmpty then "" else s!", {links}") ++ "⟩")
  let consumerText := match form with
    | .fragment _ => "`checked` is the term of the Rocq consumer's `vm_compute`"
    | .calls _ => "no Rocq consumer evaluates the calls form yet"
    | .module .. => "no Rocq consumer evaluates the module form yet"
  let header := s!"/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-
Generated by `lake exe certify --emit-certificate` \
(LeanCodegenCertify.Certificate.entryFormText) for \
`{f}` of `{module}`: the plain-data certificate of `{form.checkModule}.check` at the \
row ({form.text}, `inlineClosure := {inlineClosure}`, `filtered := {filtered}`, \
`index := {index}`, the recording of `{inputName}`) and the bridge's entry at its point \
(`{request.function}.codegen.bridge.pointArguments`, `pointResult` and `pointWord`). The kernel \
evaluates `checked` to `true` (`checked_eq`, `decide +kernel`), and `runs` is \
`{checkText}.check_sound` at it; {consumerText}.
-/

"
  let importText := "\n".intercalate (imports.map (s!"import {·}"))
  let options := "\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\
    set_option maxHeartbeats 10000000\n\n"
  let body := s!"/-- The recording of the module. -/
noncomputable def {recordingName} :
    {← full `LeanCodegen.EndToEnd.Recording} :=
  {← print recording}

/-- The certificate of the check, plain data. -/
noncomputable def {certificateName} :
    {← entryCheck `Certificate} :=
  {← entryCheck `Certificate.mk} {recordingName} {← bool inlineClosure} {← bool filtered} {index}
    {last}

/-- The pipeline evaluates on the recording and its checks pass. -/
theorem {certificateInputName} :
    {← full ``Option.isSome} ({← entryCheck `Certificate.input?} {certificateName}) = \
      {← bool true} := by
  decide +kernel

/-- The pipeline input of the certificate. -/
noncomputable def {pipelineName} :
    {← full ``LeanCodegen.EndToEnd.Closing.Input} :=
  {← full ``Option.get} ({← entryCheck `Certificate.input?} {certificateName}) \
    {certificateInputName}

/-- The entry identifier of the bridge. -/
noncomputable def {identifierName} :
    {← full `LeanCodegen.CompCert.V318.Clight.Ident} :=
  {← full `LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier} \"lean_codegen_entry\"

/-- The arguments of the entry. -/
noncomputable def {argumentsName} :
    {← full ``List} {scalar} :=
  {← print point.arguments}

/-- The result of the function at the arguments. -/
noncomputable def {resultName} :
    {scalar} :=
  {← print point.result}

/-- The word that the entry returns. -/
noncomputable def {wordName} :
    {← full ``UInt32} :=
  {← print point.word}

/-- `{checkText}.check` at the row: the Bool that the consumer evaluates. -/
noncomputable def {checkedName} :
    {← full ``Bool} :=
  {← entryCheck `check} {pipelineProgram} {pipelineIdentifier} {identifierName}
    {pipelineFunction} {argumentsName} {resultName} {wordName} {certificateName}

/-- The check holds at the row. -/
theorem {checkedEqName} :
    {checkedName} = {← bool true} := by
  decide +kernel

/-- The entry program of the row runs to `entryWord` (`{checkText}.check_sound` at `checked_eq`). -/
theorem {runsName} :
    ∀ program : {checkedProgram},
      {programInput} program =
        {← full `LeanCodegen.EmitC.EntryPointClight.zeroParameterProgram} {pipelineProgram}
          {identifierName}
          ({← full `LeanCodegen.EmitC.EntryPointClight.callEntry} {pipelineIdentifier}
            ({← full `LeanCodegen.EmitC.LP64ClightContext.freshIdentifier} 0) {pipelineFunction}
            {argumentsName}) →
      ∀ (runtime : {← full `LeanCodegen.CompCert.V318.Concrete.Runtime.Interface})
        (state : {← full `LeanCodegen.CompCert.V318.ClightSemantics.State}
          ({clightModel} program runtime)),
        {← full `LeanCodegen.CompCert.V318.ClightSemantics.InitialState}
            ({clightModel} program runtime) ({programInput} program) state →
          {← full `LeanCodegen.EndToEnd.RunsToFinal} program runtime state {wordName} :=
  {← entryCheck `check_sound} {checkedEqName}
"
  let text := header ++ importText ++ options ++ sharedText ++ body
  let line := s!"{form.text}; certificate ⟨recording, {inlineClosure}, {filtered}, {index}, \
    {lastLine}⟩, the entry at the point; {sharedCount} shared subterm(s), \
    {text.length} characters; imports {", ".intercalate (imports.map toString)}"
  return (text, line)

/-- The entry certificate of the row `request` of the module `module` (whose elaborated environment
is `moduleEnv`) at the fragment `fragment` (a constructor of `Fragment`) and the bridge's entry at
its point `point`, in the certifying environment, with the line that certify prints for it:
`entryFormText` at the fragment form `.fragment fragment`. -/
def entryText (moduleEnv : Environment) (module : Name) (request : Bridge.Request)
    (fragment : Name) (point : Bridge.EntryPoint) : MetaM (String × String) :=
  entryFormText moduleEnv module request (.fragment fragment) point

/-- An argument of a request as `--bridge` reads it (`Bridge.Request.parse?`): `<row>:<value>`. -/
def argumentText : LeanCodegen.EndToEnd.ScalarRow × Nat → String
  | (.uint8, value) => s!"uint8:{value}"
  | (.uint16, value) => s!"uint16:{value}"
  | (.uint32, value) => s!"uint32:{value}"
  | (.uint64, value) => s!"uint64:{value}"
  | (.usize, value) => s!"usize:{value}"

/-- The tag of the files of the certificate of `request`: `Bridge.tagOf` of its function's name
without a `_private` prefix (the same before and after certify's `main` sets the constant of a
private function). -/
def requestTag (request : Bridge.Request) : String :=
  Bridge.tagOf (privateToUserName request.constant)

/-- The certificate of `request` in `directory`: `<directory>/<tag>.lean`. -/
def outputPath (directory : System.FilePath) (request : Bridge.Request) : System.FilePath :=
  directory / s!"{requestTag request}.lean"

/-- The manifest of the certificate of `request` in `directory`: `<directory>/<tag>.json`. -/
def manifestPath (directory : System.FilePath) (request : Bridge.Request) : System.FilePath :=
  directory / s!"{requestTag request}.json"

/-- The entry certificate of `request` in `directory` (`entryFormText`):
`<directory>/<tag>.entry.lean`, the module `<tag>.entry` of no package, which no import of a
certificate names. -/
def entryPath (directory : System.FilePath) (request : Bridge.Request) : System.FilePath :=
  directory / s!"{requestTag request}.entry.lean"

/-- The staging directory of this run in `directory`: `<directory>/.staging/<runId>`
(`Bridge.runId`), which `emit` creates (`IO.FS.createDir`, an error when it exists) and `discard`
removes at the end of the run; no other run writes to it or removes it. -/
def runDirectory (directory : System.FilePath) : System.FilePath :=
  directory / ".staging" / Bridge.runId

/-- A file of this run before publication, `<directory>/.staging/<runId>/<tag>.<extension>`
(`runDirectory`): the certificate (`lean`), the run's part of its manifest (`json`), the fresh
consumer's record (`consumer`, `Consumption.record`), the manifest before its rename
(`manifest`) and the entry certificate (`entry.lean`, `emitEntries`). -/
def stagedPath (directory : System.FilePath) (request : Bridge.Request) (extension : String) :
    System.FilePath :=
  runDirectory directory / s!"{requestTag request}.{extension}"

/-- Remove the files of this run of `requests` (`stagedPath`) and its staging directory
(`runDirectory`). -/
def discard (directory : System.FilePath) (requests : Array Bridge.Request) : IO Unit := do
  for request in requests do
    for extension in ["lean", "json", "consumer", "manifest", "entry.lean"] do
      let file := stagedPath directory request extension
      if ← file.pathExists then IO.FS.removeFile file
  let run := runDirectory directory
  if ← run.pathExists then IO.FS.removeDirAll run

/-- Remove the manifests, certificates and entry certificates of `requests` in `directory`
(`manifestPath`, `outputPath`, `entryPath`) that earlier runs published, under the lock
(`Bridge.withLock`), and this run's staged files (`discard`), so that no failure of this run leaves
an earlier certificate at its paths: certify's `main` calls it before anything else with
`--emit-certificate` and a `--bridge` request, beside `Bridge.invalidate`. An error (the lock that
`Bridge.withLock` cannot take, as in a read-only directory without `.lock`, or a file that cannot be
removed) is thrown; certify's `main` prints it as the one line
`certify --bridge: <error>; BridgeCertify.<tag> is not written` and exits with 1 before any check
(`Bridge.notWritten`). -/
def invalidate (directory : System.FilePath) (requests : Array Bridge.Request) : IO Unit := do
  Bridge.withLock directory do
    for request in requests do
      for file in [manifestPath directory request, outputPath directory request,
          entryPath directory request] do
        if ← file.pathExists then IO.FS.removeFile file
  discard directory requests

/-- The run that published the certificate of `request` in `directory`: the `run` of its manifest
(`manifestPath`); `none` when there is no manifest or it names no run. -/
def publishedRun? (directory : System.FilePath) (request : Bridge.Request) :
    IO (Option String) := do
  let manifest := manifestPath directory request
  unless ← manifest.pathExists do return none
  let .ok json := Json.parse (← IO.FS.readFile manifest) | return none
  return (json.getObjValAs? String "run").toOption

/-- Remove what this run published of `requests` in `directory`, in the lock that the caller holds
(`retract`, `publish`): the certificate, the entry certificate and the manifest of a request whose
manifest names this run (`publishedRun?`, `Bridge.runId`), and a certificate or an entry
certificate without a manifest (left by a publication that stopped between its renames). The
files of another run stay. -/
def retractLocked (directory : System.FilePath) (requests : Array Bridge.Request) : IO Unit := do
  for request in requests do
    let paths := [outputPath directory request, entryPath directory request]
    let manifest := manifestPath directory request
    match ← publishedRun? directory request with
    | some run =>
        if run == Bridge.runId then
          IO.FS.removeFile manifest
          for path in paths do
            if ← path.pathExists then IO.FS.removeFile path
    | none =>
        unless ← manifest.pathExists do
          for path in paths do
            if ← path.pathExists then IO.FS.removeFile path

/-- Retract this run's publications of `requests` in `directory` (`retractLocked`) under the lock
(`Bridge.withLock`) and remove its staged files (`discard`): certify's `main` and `publish` call it
when the run fails, in place of `invalidate`, which would also remove the publication of another run
at the same paths. An error is thrown. -/
def retract (directory : System.FilePath) (requests : Array Bridge.Request) : IO Unit := do
  Bridge.withLock directory (retractLocked directory requests)
  discard directory requests

/-- Write the certificate data of each request of `requests` (`fileText`) to the staged file
`stagedPath directory request "lean"` and the run's part of its manifest (the module, the function,
its constant, the arguments, the route, the line and the imports) to `stagedPath directory request
"json"`, both read-only, in the run's staging directory (`runDirectory`, created by the first file),
in the certifying environment `env`, with `routeOf` the route of certify's verdict of a
request and `closureOf` the closure of the constants of `env` that the certificates of a request
depend on; print a line for each, and return the number of requests whose file could not be
written (a term that does not print, a constant that the imports do not have, an error of the file
system). `publish` publishes the staged files of a run that exits 0. -/
def emit (context : LeanCodegenCertify.Context) (env moduleEnv : Environment) (module : Name)
    (requests : Array Bridge.Request) (routeOf : Bridge.Request → Option String)
    (closureOf : Bridge.Request → Std.HashMap Name ConstantInfo)
    (directory : System.FilePath) : IO Nat := do
  let mut failed := 0
  for request in requests do
    let path := stagedPath directory request "lean"
    try
      let ((text, line), _) ← context.run env do
        let result ← fileText moduleEnv module request (routeOf request) (closureOf request)
        return result
      let run := runDirectory directory
      unless ← run.pathExists do
        IO.FS.createDirAll (directory / ".staging")
        IO.FS.createDir run
        IO.setAccessRights run { user := { read := true, write := true, execution := true } }
      let part := stagedPath directory request "json"
      for file in [path, part] do
        if ← file.pathExists then IO.FS.removeFile file
      IO.FS.writeFile path text
      IO.FS.writeFile part <| Json.pretty <| Json.mkObj
        [("module", toJson module.toString), ("function", toJson request.function.toString),
          ("constant", toJson request.constant.toString),
          ("arguments", toJson (request.arguments.map argumentText)),
          ("route", match routeOf request with | some route => toJson route | none => Json.null),
          ("line", toJson line),
          ("imports", toJson [toString `LeanCodegen.Tactic.Codegen.Certify, module.toString])]
      for file in [path, part] do
        IO.setAccessRights file { user := { read := true }, group := { read := true } }
      IO.println s!"certificate {request.function}: staged {path}: {line}"
    catch error =>
      IO.println s!"certificate {request.function}: not written: {Bridge.oneLine (toString error)}"
      failed := failed + 1
  return failed

/-- The sha256 of the file `path`, by `sha256sum`; an error when it fails. -/
def sha256 (path : System.FilePath) : IO String := do
  let output ← IO.Process.output { cmd := "sha256sum", args := #["--", path.toString] }
  let digest := (output.stdout.splitOn " ").headD ""
  unless output.exitCode == 0 && digest.length == 64 do
    throw <| IO.userError s!"sha256sum {path}: exit {output.exitCode}: {output.stderr.trimAscii}"
  return digest

/-- The result of the elaboration of a certificate in a fresh consumer (`consume`). -/
structure Consumed where
  /-- The exit code of `lean`. -/
  exitCode : UInt32
  /-- The lines of its output with `: error`. -/
  errors : List String
  /-- Its output from the first error line on, at most 40 lines (empty when there is none). -/
  report : List String
  /-- The wall time in milliseconds. -/
  milliseconds : Nat

/-- Whether the consumer elaborated the file: exit 0 and no error line. -/
def Consumed.ok (consumed : Consumed) : Bool :=
  consumed.exitCode == 0 && consumed.errors.isEmpty

/-- Elaborate the file `path` in a fresh consumer: the toolchain's `lean` (`findSysroot`) in a new
process, with `LEAN_PATH` certify's search path, so that its environment is that of the file's
imports alone, with nothing of this run. -/
def consume (path : System.FilePath) : IO Consumed := do
  let binary := (← findSysroot) / "bin" / "lean"
  let searchPath := (toString System.SearchPath.separator).intercalate
    ((← searchPathRef.get).map toString)
  let started ← IO.monoMsNow
  let output ← IO.Process.output
    { cmd := binary.toString, args := #["-DElab.async=false", path.toString],
      env := #[("LEAN_PATH", some searchPath)] }
  let lines := (output.stdout ++ "\n" ++ output.stderr).splitOn "\n"
  let isError (line : String) := (line.splitOn ": error").length > 1
  let milliseconds := (← IO.monoMsNow) - started
  return { exitCode := output.exitCode, errors := lines.filter isError,
           report := (lines.dropWhile (!isError ·)).take 40, milliseconds }

/-- Write the entry certificate of each request of `requests` that is a row of the fragment of
`EntryCheck.check`, of the module form of `EntryCheck.check` or of the calls form of
`EntryCheck.Calls.check` (`entryFormText`), to the staged file
`stagedPath directory request "entry.lean"`, read-only, in the run's staging directory, after the
bridge, in the certifying environment `env`, with `routeOf`, `closureOf` as for `emit` and `points`
the entries of the bridged requests at their points (`Bridge.entryPoints`). A request is a row of
the fragment when `rowReasons` gives no reason for its checks (`rowChecks`) and its route is a
constructor of `Fragment`. Another request whose parameter and result types are those of the
fragment (no `typeReasons`) gets the module form, at the module certificate that `moduleForm`
generates from its compiled module, and else the calls form with the fuel `callsFuel`: each form is
staged only when a fresh consumer elaborates it there (`consume`: the kernel evaluates
`EntryCheck.check`, or `EntryCheck.Calls.check`, to `true` at the row), and its file is removed
otherwise, before the next form is tried. For a row without an entry certificate the line says why,
which is not a failure (the reasons of `rowReasons`, and for each form why it was not staged: the
consumer's first error, or the error of `moduleForm` or `entryFormText`); the line of a row of the
calls form says why the module form was not staged. Print a line for each, and return the
number of rows of the fragment whose file could not be written (no entry at the point, no
`f.codegen.input` that unfolds to `Closing.Input.mk`, a term that does not print, a constant that
the imports do not have) and of rows whose file the file system did not take. `publish` publishes
the staged files of a run that exits 0. -/
def emitEntries (context : LeanCodegenCertify.Context) (env moduleEnv : Environment)
    (module : Name) (requests : Array Bridge.Request) (routeOf : Bridge.Request → Option String)
    (closureOf : Bridge.Request → Std.HashMap Name ConstantInfo)
    (points : Array Bridge.EntryPoint) (directory : System.FilePath) : IO Nat := do
  let mut failed := 0
  for request in requests do
    let path := stagedPath directory request "entry.lean"
    try
      let pointOf : MetaM Bridge.EntryPoint := do
        let some point := points.find? (·.function == request.function)
          | throwError m!"no entry of the bridge at its point \
              ({request.function ++ `codegen ++ `bridge ++ `pointArguments}, pointResult and \
              pointWord)"
        return point
      -- `.inl reason`: none; `.inr ([(text, line, _)], none)`: the fragment; `.inr (forms, some
      -- (reason, notes))`: the forms `(text, line, form)` to try in order, the module form and the
      -- calls form, for a row outside the fragment for `reason`, with why a form is not written
      let (entry, _) ← context.run
          (α := Sum String (List (String × String × String) × Option (String × List String)))
          env do
        let checks ← rowChecks moduleEnv (closureOf request)
        let reasons ← rowReasons request.constant (routeOf request) checks
        unless reasons.isEmpty do
          let outside := s!"not in the fragment: {", ".intercalate reasons}"
          unless (← typeReasons request.constant).isEmpty do return Sum.inl outside
          let mut forms : Array (String × String × String) := #[]
          let mut notes : Array String := #[]
          try
            let form ← moduleForm (mkConst (request.constant ++ `codegen ++ `input))
            let (text, line) ← entryFormText moduleEnv module request form (← pointOf)
            forms := forms.push (text, line, "module form")
          catch error =>
            notes := notes.push s!"the module form is not written: \
              {Bridge.oneLine (← error.toMessageData.toString)}"
          try
            let (text, line) ← entryFormText moduleEnv module request (.calls callsFuel) (← pointOf)
            forms := forms.push (text, line, "calls form")
          catch error =>
            notes := notes.push s!"the calls form is not written: \
              {Bridge.oneLine (← error.toMessageData.toString)}"
          if forms.isEmpty then return Sum.inl s!"{outside}; {"; ".intercalate notes.toList}"
          return Sum.inr (forms.toList, some (outside, notes.toList))
        let some route := routeOf request | return Sum.inl "no route of certify's verdict"
        let fragment := Name.str ``LeanCodegen.EndToEnd.Fragment route
        unless ((← getEnv).find? fragment matches some (.ctorInfo _)) do
          return Sum.inl s!"the route {route} is not a fragment of EntryCheck.Certificate (no \
            constructor {fragment})"
        let (text, line) ← entryText moduleEnv module request fragment (← pointOf)
        return Sum.inr ([(text, line, "fragment")], none)
      match entry with
      | .inl reason =>
          IO.println s!"entry certificate {request.function}: none: {reason}"
      | .inr (forms, outside?) =>
          unless ← (runDirectory directory).pathExists do
            throw <| IO.userError s!"no staging directory {runDirectory directory} of this run"
          let stage (text : String) : IO Unit := do
            if ← path.pathExists then IO.FS.removeFile path
            IO.FS.writeFile path text
            IO.setAccessRights path { user := { read := true }, group := { read := true } }
          match outside? with
          | none =>
              for (text, line, _) in forms.take 1 do
                stage text
                IO.println s!"entry certificate {request.function}: staged {path}: {line}"
          | some (outside, notes) =>
              let mut notes := notes
              let mut staged := false
              for (text, line, form) in forms do
                if staged then break
                stage text
                let trial ← consume path
                if trial.ok then
                  let later := notes.foldl (fun text note => s!"{text}; {note}") ""
                  IO.println s!"entry certificate {request.function}: staged {path}: {line}; \
                    {outside}; a fresh consumer elaborates the {form} ({trial.milliseconds} ms)\
                    {later}"
                  staged := true
                else
                  IO.FS.removeFile path
                  notes := notes ++ [s!"a fresh consumer does not elaborate the {form} (exit \
                    {trial.exitCode}, {trial.milliseconds} ms): \
                    {Bridge.oneLine ("; ".intercalate (trial.errors.take 1))}"]
              unless staged do
                IO.println s!"entry certificate {request.function}: none: {outside}; \
                  {"; ".intercalate notes}"
    catch error =>
      IO.println s!"entry certificate {request.function}: not written: \
        {Bridge.oneLine (toString error)}"
      failed := failed + 1
  return failed

/-- The tool of a run for the manifests: the path and sha256 of the certify executable
(`IO.appPath`), the git revision of the tree it is in and whether that tree has changes of
tracked files (`null` when git does not say). -/
def toolJson : IO Json := do
  let app ← IO.appPath
  let git (args : Array String) : IO (Option String) := do
    let some directory := app.parent | return none
    try
      let output ← IO.Process.output { cmd := "git", args := #["-C", directory.toString] ++ args }
      return if output.exitCode == 0 then some output.stdout.trimAscii.toString else none
    catch _ => return none
  let revision ← git #["rev-parse", "HEAD"]
  let status ← git #["status", "--porcelain", "--untracked-files=no"]
  return Json.mkObj [("path", toJson app.toString), ("sha256", toJson (← sha256 app)),
    ("tree", match revision with | some revision => toJson revision | none => Json.null),
    ("treeChanged", match status with | some status => toJson !status.isEmpty | none => Json.null)]

/-- The module `module` for the manifests: the path and sha256 of its source (`sourceOf`, `null`
when there is none) and of its `.olean` on the search path (`findOLean`), which the certificate
imports. -/
def moduleJson (module : Name) : IO Json := do
  let source ← match ← sourceOf module with
    | some path => pure <| Json.mkObj [("path", toJson (← IO.FS.realPath path).toString),
        ("sha256", toJson (← sha256 path))]
    | none => pure Json.null
  let olean ← findOLean module
  return Json.mkObj [("name", toJson module.toString), ("source", source),
    ("olean", Json.mkObj [("path", toJson olean.toString), ("sha256", toJson (← sha256 olean))])]

/-- What the fresh consumer checked of a staged certificate: its result (`Consumed`), the
sha256 of the bytes of the certificate it elaborated and of the run's part of the manifest
(`stagedPath ... "json"`), that part as read, and its result and the sha256 for the staged entry
certificate (`emitEntries`), if any. `publish` moves a certificate and an entry certificate only
when their bytes still have these sha256, and writes this part to the manifest. -/
structure Consumption where
  /-- The consumer's result. -/
  consumed : Consumed
  /-- The sha256 of the certificate that the consumer elaborated. -/
  certificateSha256 : String
  /-- The sha256 of the run's part of the manifest. -/
  requestSha256 : String
  /-- The run's part of the manifest. -/
  request : Json
  /-- The consumer's result for the staged entry certificate and the sha256 of the bytes it
  checked; `none` when the run staged none for the request. -/
  entry? : Option (Consumed × String) := none

/-- The fields of the record of a fresh consumer's result `consumed` of the bytes whose sha256 is
`sha256`: its `lean`, exit code, number of errors, wall time and that sha256. -/
def consumedFields (consumed : Consumed) (sha256 : String) : IO (List (String × Json)) := do
  return [("lean", toJson ((← findSysroot) / "bin" / "lean").toString),
    ("exitCode", toJson consumed.exitCode.toNat), ("errors", toJson consumed.errors.length),
    ("milliseconds", toJson consumed.milliseconds), ("sha256", toJson sha256)]

/-- The consumer's record (the run's `<tag>.consumer` and the manifest's `consumer`): its `lean`,
exit code, number of errors and wall time, and the sha256 of the certificate it checked and of the
run's part of the manifest. -/
def Consumption.record (consumption : Consumption) : IO Json := do
  return Json.mkObj ((← consumedFields consumption.consumed consumption.certificateSha256) ++
    [("requestSha256", toJson consumption.requestSha256)])

/-- Elaborate the staged certificate of `request` in a fresh consumer (`consume`) and record what it
checked (`Consumption`): the sha256 of the certificate and of the run's part of the manifest, the
same before the part is read and after the consumer ends (an error when one differs: a file that
changed while it was checked); then the same for the staged entry certificate, when there is one
(`stagedPath ... "entry.lean"`). -/
def consumeStaged (directory : System.FilePath) (request : Bridge.Request) : IO Consumption := do
  let staged := stagedPath directory request "lean"
  let part := stagedPath directory request "json"
  for file in [staged, part] do
    unless ← file.pathExists do
      throw <| IO.userError s!"certificate {request.function}: no staged file {file}"
  let certificateSha256 ← sha256 staged
  let requestSha256 ← sha256 part
  let text ← IO.FS.readFile part
  let requestJson ← match Json.parse text with
    | .ok json => pure json
    | .error error => throw <| IO.userError s!"{part}: {error}"
  let consumed ← consume staged
  unless (← sha256 staged) == certificateSha256 && (← sha256 part) == requestSha256 do
    throw <| IO.userError s!"certificate {request.function}: {staged} or {part} changed while the \
      fresh consumer checked it"
  let entryFile := stagedPath directory request "entry.lean"
  let entry? ← if ← entryFile.pathExists then do
      let entrySha256 ← sha256 entryFile
      let entryConsumed ← consume entryFile
      unless (← sha256 entryFile) == entrySha256 do
        throw <| IO.userError s!"entry certificate {request.function}: {entryFile} changed while \
          the fresh consumer checked it"
      pure (some (entryConsumed, entrySha256))
    else pure none
  return { consumed, certificateSha256, requestSha256, request := requestJson, entry? }

/-- Publish the staged certificates of `requests` of the module `module` when the run's exit code
`code` is 0. First, outside the lock, each is elaborated in a fresh consumer
(`consumeStaged`), whose record (`Consumption.record`, with the sha256 of the bytes it checked) is
written to the run's directory (`stagedPath ... "consumer"`), and so is the staged entry certificate
of a row (`emitEntries`). Only when each elaborates, under the lock of `directory`
(`Bridge.withLock`), for each request: the bytes to be moved must still have the sha256 that the
consumer checked, and the run's part of the manifest its sha256 (else the publication is refused);
an earlier manifest at `manifestPath` is removed, the certificate renamed to `outputPath` and the
entry certificate to `entryPath` (an earlier one there is removed when the run has none), the sha256
of each checked again there, and the manifest written to the run's directory and renamed to
`manifestPath`: the certificate and its sha256, this run (`Bridge.runId`), the exit code 0, the
run's part that the consumer's sha256 binds (`request`, `requestSha256`), the module (`moduleJson`),
the tool (`toolJson`), the consumer's record and the entry certificate (`entry`: its path, sha256
and consumer record, or `null`). A line is printed for each, with the consumer's errors
(`Consumed.report`) for a file it does not elaborate. With another code, a file that the consumer
does not elaborate, bytes that differ and an error of the publication, this run's publications of
`requests` are removed (`retractLocked` in the lock, `retract`) and a publication of another run
stays. The run's staging directory is removed (`discard`). The exit code of the run: `code`, or 1
when the publication fails. -/
def publish (directory : System.FilePath) (module : Name) (requests : Array Bridge.Request)
    (code : UInt32) : IO UInt32 := do
  if requests.isEmpty then return code
  if code != 0 then
    retract directory requests
    IO.println s!"certificates: none published: the run exits {code}"
    return code
  try
    let mut consumptions : Array Consumption := #[]
    let mut refused : Array String := #[]
    for request in requests do
      let consumption ← consumeStaged directory request
      let result := consumption.consumed
      IO.println s!"certificate {request.function}: fresh consumer: lean \
        {stagedPath directory request "lean"}: exit {result.exitCode}, {result.errors.length} \
        error(s), {result.milliseconds} ms, sha256 {consumption.certificateSha256}"
      unless result.ok do
        IO.println ("\n".intercalate (result.report.map ("  " ++ ·)))
        refused := refused.push s!"{request.function}: \
          {Bridge.oneLine ("; ".intercalate (result.errors.take 3))}"
      if let some (entry, entrySha256) := consumption.entry? then
        IO.println s!"entry certificate {request.function}: fresh consumer: lean \
          {stagedPath directory request "entry.lean"}: exit {entry.exitCode}, \
          {entry.errors.length} error(s), {entry.milliseconds} ms, sha256 {entrySha256}"
        unless entry.ok do
          IO.println ("\n".intercalate (entry.report.map ("  " ++ ·)))
          refused := refused.push s!"{request.function} (its entry certificate): \
            {Bridge.oneLine ("; ".intercalate (entry.errors.take 3))}"
      IO.FS.writeFile (stagedPath directory request "consumer") (← consumption.record).pretty
      consumptions := consumptions.push consumption
    unless refused.isEmpty do
      throw <| IO.userError s!"the fresh consumer does not elaborate the file of \
        {"; ".intercalate refused.toList}"
    let tool ← toolJson
    let moduleInfo ← moduleJson module
    Bridge.withLock directory do
      try
        for (request, consumption) in requests.zip consumptions do
          let staged := stagedPath directory request "lean"
          let moved ← sha256 staged
          unless moved == consumption.certificateSha256 do
            throw <| IO.userError s!"certificate {request.function}: the bytes of {staged} \
              (sha256 {moved}) differ from those the fresh consumer checked (sha256 \
              {consumption.certificateSha256})"
          let part := stagedPath directory request "json"
          let partSha256 ← sha256 part
          unless partSha256 == consumption.requestSha256 do
            throw <| IO.userError s!"certificate {request.function}: the bytes of {part} \
              (sha256 {partSha256}) differ from those read with the consumer's check (sha256 \
              {consumption.requestSha256})"
          let entryStaged := stagedPath directory request "entry.lean"
          let entryFile := entryPath directory request
          if let some (_, entrySha256) := consumption.entry? then
            let movedEntry ← sha256 entryStaged
            unless movedEntry == entrySha256 do
              throw <| IO.userError s!"entry certificate {request.function}: the bytes of \
                {entryStaged} (sha256 {movedEntry}) differ from those the fresh consumer checked \
                (sha256 {entrySha256})"
          let path := outputPath directory request
          let manifestFile := manifestPath directory request
          if ← manifestFile.pathExists then IO.FS.removeFile manifestFile
          IO.FS.rename staged path
          let published ← sha256 path
          unless published == consumption.certificateSha256 do
            IO.FS.removeFile path
            throw <| IO.userError s!"certificate {request.function}: the bytes of {path} \
              (sha256 {published}) differ from those the fresh consumer checked (sha256 \
              {consumption.certificateSha256})"
          let entryJson ← match consumption.entry? with
            | some (entry, entrySha256) => do
                IO.FS.rename entryStaged entryFile
                let publishedEntry ← sha256 entryFile
                unless publishedEntry == entrySha256 do
                  IO.FS.removeFile entryFile
                  throw <| IO.userError s!"entry certificate {request.function}: the bytes of \
                    {entryFile} (sha256 {publishedEntry}) differ from those the fresh consumer \
                    checked (sha256 {entrySha256})"
                pure <| Json.mkObj [("certificate", toJson entryFile.toString),
                  ("sha256", toJson publishedEntry),
                  ("consumer", Json.mkObj (← consumedFields entry entrySha256))]
            | none => do
                if ← entryFile.pathExists then IO.FS.removeFile entryFile
                pure Json.null
          let manifest := Json.mkObj [("certificate", toJson path.toString),
            ("sha256", toJson published), ("run", toJson Bridge.runId),
            ("exitCode", toJson (0 : Nat)), ("request", consumption.request),
            ("requestSha256", toJson consumption.requestSha256), ("module", moduleInfo),
            ("tool", tool), ("consumer", ← consumption.record), ("entry", entryJson)]
          let pending := stagedPath directory request "manifest"
          IO.FS.writeFile pending manifest.pretty
          IO.FS.rename pending manifestFile
          IO.println s!"certificate {request.function}: published {path} with the manifest \
            {manifestFile} (run {Bridge.runId}, sha256 {published})"
          if let some (_, entrySha256) := consumption.entry? then
            IO.println s!"entry certificate {request.function}: published {entryFile} with the \
              manifest {manifestFile} (sha256 {entrySha256})"
      catch error =>
        retractLocked directory requests
        throw error
    discard directory requests
    return 0
  catch error =>
    IO.println s!"certificates: none published: {Bridge.oneLine (toString error)}"
    try retract directory requests catch _ => pure ()
    return 1

end LeanCodegenCertify.Certificate
