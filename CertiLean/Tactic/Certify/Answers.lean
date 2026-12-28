/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.AllTables
public import CertiLean.Tactic.Certify.CheckedDecl
public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.Route.Claim

/-!
# Theorems for every relation of answers and every base runtime

The foreign calls of a claim have the answers of a relation, which `gives` holds together with the changes of other
threads around a call (`Source.Model.ForeignAnswers`), and the claim holds for each `gives`. It also holds for every
base runtime `base` that meets the premise `RouteRuntime`: the layers of the route and the contracts that the module
asks for. So the counted route states every theorem about a module as
`∀ gives, ∀ base, RouteRuntime program base externs asked → …`, without the first quantifier when there are no calls of
the tables. It builds these theorems around local variables:

* `scope body` runs `body` with a variable `gives`, and `withRuntime program externs asked body` runs it with a base
  runtime and its premise. `closed` quantifies a declaration over the variables that it names. A theorem that does not
  name the base runtime gets the proof at the runtime with the contracts `asked` and no other ones
  (`EndToEnd.RouteRuntime.least`).
* `within hooks body` is `scope body` with hooks that close each declaration.
* `later action` and `deferred optional` make steps that run later see the same variables.
* `constE name` is the constant `name`, applied to the variables when its type starts with these quantifiers, and
  `atRuntime claim` is a claim whose definition has the quantifier over the base runtimes, such as
  `EndToEnd.HeaderRouteModuleCallRefines`, at the variables. The contracts of the scope may be more than those of the
  theorem (`Runtime.asking`). Without a variable they throw, so no theorem is used at one relation or at one runtime by
  mistake. `scopeOf name` is a scope with the variables of the theorem `name`.
* `externsE on` is the switch of a claim at the variable (`Source.Model.Externs`).
* `opened type` is the statement `type` without these quantifiers, to read the form of a claim. `atLeast` is a theorem
  at the runtime with the contracts that it asks for and no other ones.
* `fixed env type` says whether the statement `type` is about one relation of answers and not about every
  one. The report lists that as a premise.

It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Answers

open Lean Meta Elab
open CertiLean.EndToEnd
open CertiLean.Source.Model

/-- The type of the relations of answers. -/
def typeE : Expr := mkConst ``ForeignAnswers

/-- No answer (`ForeignAnswers.none`). It fills the place of the variable where a statement does not name
it. -/
def emptyE : Expr := mkConst ``ForeignAnswers.none

/-- Whether the statement `type` starts with a relation of answers. -/
def quantified (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE _ domain _ _ => domain.isConstOf ``ForeignAnswers
  | _ => false

/-- The type of the base runtimes: a runtime for each ghost. -/
def baseTypeE : Expr :=
  .forallE `ghost (mkConst ``CompCert.V318.Concrete.Runtime.MpzGhost)
    (mkConst ``CompCert.V318.Concrete.Runtime.Interface) .default

/-- The arguments `program`, `externs` and `asked` of the premise on the base runtimes, when the statement `type` starts
with the quantifier over them, and the statement below the two binders. -/
def overRuntimes? (type : Expr) : Option (Expr × Expr × Expr × Expr) := do
  let .forallE _ domain body _ := type.consumeMData | none
  let .forallE _ premise body _ := body.consumeMData | none
  unless domain == baseTypeE && premise.isAppOfArity ``RouteRuntime 4 do none
  return (premise.getArg! 0, premise.getArg! 2, premise.getArg! 3, body)

/-- The arguments for the quantifiers at the start of the statement `type`: `gives`, and the base runtime with the
contracts that the statement asks for and no other ones (`RouteRuntime.least`). With them the statement at these
arguments. -/
def leastArguments (gives type : Expr) : Array Expr × Expr := Id.run do
  let mut (arguments, type) := (#[], type)
  if quantified type then
    (arguments, type) := (#[gives], type.consumeMData.bindingBody!.instantiate1 gives)
  if let some (program, externs, asked, body) := overRuntimes? type then
    let own := #[mkApp3 (mkConst ``headerRouteBaseAt) asked externs program,
      mkApp3 (mkConst ``RouteRuntime.least) asked externs program]
    (arguments, type) := (arguments ++ own, body.instantiateRev own)
  return (arguments, type)

/-- The statement `type` without its quantifiers over the relations of answers and the base runtimes. The result is only
for reading the form of a claim: at `emptyE` a claim says nothing about a run with a foreign call. -/
def opened (type : Expr) : Expr :=
  (leastArguments emptyE type).2

/-- The variable of `scope`. -/
def current? : MetaM (Option Expr) := do
  return (← getLCtx).findDecl? fun declaration =>
    if declaration.type.isConstOf ``ForeignAnswers then some declaration.toExpr else none

/-- The variable of `scope`. -/
def current : MetaM Expr := do
  let some gives ← current?
    | throwError "a theorem for every relation of answers is used without a relation"
  return gives

/-- The base runtime of a scope and its premise `proof : RouteRuntime program base externs asked`. -/
structure Runtime where
  base : Expr
  proof : Expr
  program : Expr
  externs : Expr
  asked : Expr

/-- The base runtime of the innermost `withRuntime`. -/
def runtime? : MetaM (Option Runtime) := do
  let some premise := (← getLCtx).findDeclRev? fun declaration =>
    if declaration.type.isAppOfArity ``RouteRuntime 4 then some declaration else none | return none
  let #[program, base, externs, asked] := premise.type.getAppArgs | return none
  return some { base, proof := premise.toExpr, program, externs, asked }

/-- The base runtime of the innermost `withRuntime`. -/
def runtime : MetaM Runtime := do
  let some runtime ← runtime? | throwError "a theorem for every base runtime is used without a base runtime"
  return runtime

/-- The field or the consequence `name` of the premise on the base runtime, such as `RouteRuntime.isScalar`. -/
def Runtime.fact (runtime : Runtime) (name : Name) : Expr :=
  mkApp5 (mkConst name) runtime.program runtime.base runtime.externs runtime.asked runtime.proof

/-- The proof that every contract of `part` is one of `whole`, when `part` is empty or one of the lists that `whole`
appends. -/
partial def subset? (part whole : Expr) : MetaM (Option Expr) := do
  let type := mkConst ``CompCert.V318.Concrete.Runtime.Contract.Entry
  if part.isAppOfArity ``List.nil 1 then
    return some (mkApp2 (mkConst ``List.nil_subset [.zero]) type whole)
  if part.isAppOfArity ``HAppend.hAppend 6 then
    let some first ← subset? (part.getArg! 4) whole | return none
    let some second ← subset? (part.getArg! 5) whole | return none
    let both ← mkAppOptM ``List.append_subset #[none, some (part.getArg! 4), some (part.getArg! 5), some whole]
    return some (← mkAppM ``Iff.mpr #[both, ← mkAppM ``And.intro #[first, second]])
  if part == whole then return some (mkApp2 (mkConst ``List.Subset.refl [.zero]) type whole)
  unless whole.isAppOfArity ``HAppend.hAppend 6 do return none
  let (left, right) := (whole.getArg! 4, whole.getArg! 5)
  if let some proof ← subset? part left then
    return some (← mkAppM ``List.subset_append_of_subset_left #[right, proof])
  let some proof ← subset? part right | return none
  return some (← mkAppM ``List.subset_append_of_subset_right #[left, proof])

/-- The parts of the list of contracts `list`, which appends them. -/
partial def partsOf (list : Expr) : Array Expr :=
  if list.isAppOfArity ``List.nil 1 then #[] else
    if list.isAppOfArity ``HAppend.hAppend 6 then partsOf (list.getArg! 4) ++ partsOf (list.getArg! 5) else #[list]

open CompCert.V318.Concrete.Runtime.Contract in
/-- The contracts of one part of the list that a claim asks for, in words. None for a part that has no words here. -/
private def contractName? (part : Expr) : Option String :=
  match part.getAppFnArgs with
  | (`CertiLean.CompCert.V318.Concrete.Runtime.FloatData.entries, #[]) =>
      some "`lean_float_array_data` on a readable owned array, with fresh boxes for the binary64 words \
        and a decrement of the array after copying"
  | (``ArrayLinear.entries, _) =>
      some "`lean_array_mark_linear` on an exclusive array (single-threaded count one)"
  | (``OwnedCall.entries, _) =>
      some "`lean_array_set` at a tagged index below the original array size, with the counted copy and release rules"
  | (``registry, _) => some "the comparisons of numbers"
  | (``layerRegistry, _) => some "the comparisons of numbers and `Int.ofNat`"
  | (``BigWord.entries, _) => some "`lean_intN_of_big_int` and `lean_big_uint64_to_nat`"
  | (``List.cons, #[_, entry, rest]) =>
      if !rest.isAppOfArity ``List.nil 1 then none
      else if entry.isConstOf ``cstrToNatEntry then some "`lean_cstr_to_nat`"
      else if entry.isConstOf `CertiLean.CompCert.V318.Concrete.Runtime.Contract.floatArrayPushEntry then
        some "`lean_float_array_push` with its allocation, copying and reference count rules"
      else none
  | (``Family.entries, arguments) =>
      match arguments.back?.bind (·.constName?) with
      | some ``NatArith.family => some "the `Nat` arithmetic"
      | some ``IntArith.family => some "the `Int` arithmetic"
      | _ => none
  | _ => none

/-- The contracts of the list `asked` of a claim, in words. None when a part of the list has no words. -/
def contractNames? (asked : Expr) : Option (List String) :=
  (partsOf asked).toList.mapM contractName?

/-- The contracts of all lists `lists`, appended without repetition of a part. -/
def appended (lists : Array Expr) : MetaM Expr := do
  let parts := (lists.flatMap partsOf).foldl (init := #[]) fun parts part =>
    if parts.contains part then parts else parts.push part
  match parts.toList with
  | [] => mkListLit (mkConst ``CompCert.V318.Concrete.Runtime.Contract.Entry) []
  | first :: rest => rest.foldlM (fun all part => mkAppM ``HAppend.hAppend #[all, part]) first

/-- The proof that every contract of `part` is one of `whole` (`subset?`). -/
def subsetE (part whole : Expr) : MetaM Expr := do
  let some proof ← subset? part whole
    | throwError "the runtime of the claim is not asked for the contracts{indentExpr part}"
  return proof

/-- The proof that the base runtime meets the contracts `part`, at every ghost. -/
def Runtime.contracts (runtime : Runtime) (part : Expr) : MetaM Expr := do
  if part == runtime.asked then return runtime.fact ``RouteRuntime.contracts
  mkAppM ``RouteRuntime.part #[runtime.proof, ← subsetE part runtime.asked]

/-- The premise `RouteRuntime` for a theorem that asks for the contracts `asked`, which the scope has. The switch
`externs` is that of the scope, or the theorem has no calls of the tables. -/
def Runtime.asking (runtime : Runtime) (externs asked : Expr) : MetaM Expr := do
  if externs == runtime.externs && asked == runtime.asked then return runtime.proof
  let same ← if externs == runtime.externs then
      withLocalDeclD `on (← mkEq (mkApp (mkConst ``Externs.on) externs) (mkConst ``Bool.true)) fun on => do
        mkLambdaFVars #[on] (← mkEqRefl externs)
    else
      withLocalDeclD `on (← mkEq (mkApp (mkConst ``Externs.on) externs) (mkConst ``Bool.true)) fun on => do
        mkLambdaFVars #[on] (← mkAbsurd (← mkEq runtime.externs externs) on (mkConst ``Bool.false_ne_true))
  mkAppOptM ``RouteRuntime.any #[none, none, some externs, none, none, none, some runtime.proof, some same,
    some (← subsetE asked runtime.asked)]

/-- How many quantifiers over a relation of answers, a base runtime and its premise the statement `type` starts with. -/
def leading (type : Expr) : Nat :=
  (leastArguments emptyE type).1.size

/-- The variables of the scope for the quantifiers at the start of the statement `type`, and the statement at them. -/
def argumentsOf (type : Expr) : MetaM (Array Expr × Expr) := do
  let mut (arguments, type) := (#[], type)
  if quantified type then
    let gives ← current
    (arguments, type) := (#[gives], type.consumeMData.bindingBody!.instantiate1 gives)
  if let some (_, externs, asked, body) := overRuntimes? type then
    let runtime ← runtime
    let own := #[runtime.base, ← runtime.asking externs asked]
    (arguments, type) := (arguments ++ own, body.instantiateRev own)
  return (arguments, type)

/-- The constant `name`, at the variables of the scope when it holds for every relation of answers or for every base
runtime. -/
def constE (name : Name) : MetaM Expr := do
  return mkAppN (mkConst name) (← argumentsOf (← getConstInfo name).type).1

/-- The constant `name` at the relation of answers of the scope, when it holds for every one. A quantifier over the base
runtimes stays. -/
def atAnswers (name : Name) : MetaM Expr := do
  if quantified (← getConstInfo name).type then return mkApp (mkConst name) (← current)
  return mkConst name

/-- The proof `claim` of a claim whose definition has the quantifier over the base runtimes
(`EndToEnd.HeaderRouteModuleCallRefines` and the other claims `refines`), at the base runtime of the scope. -/
def atRuntime (claim : Expr) : MetaM Expr := do
  let type ← inferType claim
  let some stated ← unfoldDefinition? type | throwError "no claim for every base runtime{indentExpr type}"
  let (arguments, _) ← argumentsOf stated
  if arguments.isEmpty then throwError "no claim for every base runtime{indentExpr type}"
  return mkAppN claim arguments

/-- The claim `refines` of a module with closed terms (`EndToEnd.HeaderRouteTablesModuleCallRefines` and the other
ones), at every value of its once cells with the proof of their types and at the base runtime of the scope, with
`change` applied to its proof at each value. -/
def valuesAt (refines : Name) (change : Expr → MetaM Expr := pure) : MetaM Expr := do
  let ref ← constE refines
  forallBoundedTelescope (← inferType ref) (some 2) fun binders _ => do
    mkLambdaFVars binders (← change (← atRuntime (mkAppN ref binders)))

/-- The proof `fun base runtime => …` of a claim whose definition has the quantifier over the base runtimes, at the
runtime with the contracts that it asks for and no other ones (`RouteRuntime.least`). Another proof stays as it is. -/
def valueAtLeast (proof : Expr) : Expr :=
  match proof with
  | .lam _ _ (.lam _ premise body _) _ =>
      if premise.isAppOfArity ``RouteRuntime 4 then
        let (program, externs, asked) := (premise.getArg! 0, premise.getArg! 2, premise.getArg! 3)
        body.instantiateRev #[mkApp3 (mkConst ``headerRouteBaseAt) asked externs program,
          mkApp3 (mkConst ``RouteRuntime.least) asked externs program]
      else proof
  | _ => proof

/-- The statement and the proof of a theorem at the variables of the scope. -/
def theoremAt (info : TheoremVal) : MetaM (Expr × Expr) := do
  let (arguments, type) ← argumentsOf info.type
  return (type, info.value.beta arguments)

/-- The statement and the proof of the theorem `name` at the relation of answers of the scope and at the base runtime
with the contracts that it asks for and no other ones. What it says without naming the runtime is a fact about the
module, also in a scope with fewer contracts. -/
def atLeast (name : Name) : MetaM (Expr × Expr) := do
  let info ← getConstInfo name
  let gives ← if quantified info.type then current else pure emptyE
  let (arguments, type) := leastArguments gives info.type
  return (type, mkAppN (mkConst name) arguments)

/-- The switch of a claim: the tables of standard externs at the variable of `scope`, or no table. -/
def externsE (on : Bool) : MetaM Expr := do
  if on then return mkApp (mkConst ``Externs.tables) (← current)
  return mkConst ``Externs.none

/-- Whether the switch `externs` of a claim has the tables of standard externs. -/
def tablesOn (externs : Expr) : Bool := externs.consumeMData.isAppOfArity ``Externs.tables 1

/-- The variable at which `fixed` reads a statement. No statement names it. -/
private def marker : Expr := .fvar ⟨`CertiLean.Tactic.Certify.Answers.marker⟩

/-- The statement or the value `e` at `marker`, when it starts with a relation of answers. -/
private def atMarker (e : Expr) : Expr :=
  match e.consumeMData with
  | .forallE _ domain body _ | .lam _ domain body _ =>
      if domain.isConstOf ``ForeignAnswers then body.instantiate1 marker else e
  | _ => e

/-- Whether `e` is a constant applied to a relation of answers other than `marker`, or to a switch that is
neither `Externs.none` nor `Externs.tables` at some relation. The types of the parameters of the constant
say which arguments are relations and switches. -/
private def misplaced (env : Environment) (e : Expr) : Bool := Id.run do
  let some info := e.getAppFn.constName?.bind env.find? | return false
  let mut type := info.type
  for argument in e.getAppArgs do
    let .forallE _ domain rest _ := type.consumeMData | return false
    type := rest
    let domain := domain.cleanupAnnotations
    let mut argument := argument.consumeMData
    -- `(Externs.tables gives).gives` is `gives`.
    if argument.isAppOfArity ``Externs.gives 1 && tablesOn argument.appArg! then
      argument := argument.appArg!.consumeMData.appArg!.consumeMData
    if domain.isConstOf ``ForeignAnswers && argument != marker then return true
    if domain.isConstOf ``Externs && !argument.isConstOf ``Externs.none && !tablesOn argument then
      return true
  return false

/-- **Whether the statement `type` is about one relation of answers and not about every one**: it names a
relation other than the variable of its quantifier, itself or in a definition of certify that it uses.
A claim at the relation that gives nothing says nothing about a run with a foreign call, and `opened` gives
it the form of a claim for every relation. A program has no relation of answers in it. -/
partial def fixed (env : Environment) (type : Expr) : Bool := go [atMarker type] {}
where
  go : List Expr → NameSet → Bool
    | [], _ => false
    | e :: rest, seen =>
        if (e.find? (misplaced env)).isSome then true else
          let (rest, seen) := e.getUsedConstants.foldl (init := (rest, seen)) fun (rest, seen) name =>
            if seen.contains name || !name.components.contains `certified then (rest, seen) else
              match env.find? name with
              | some (.defnInfo info) =>
                  if info.type.isConstOf ``CertiLean.CompCert.V318.Concrete.CheckedProgram then
                    (rest, seen.insert name)
                  else (atMarker info.value :: rest, seen.insert name)
              | _ => (rest, seen.insert name)
          go rest seen

/-- Runs `body` with a relation of answers `gives` as a local variable, the one in scope if there is
one. -/
def scope {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n] {α : Type}
    (body : n α) : n α := do
  if (← current?).isSome then body else withLocalDeclD `gives typeE fun _ => body

/-- Runs `body` with a base runtime that meets the premise `RouteRuntime program base externs asked`, as local
variables. The innermost one is that of the scope. -/
def withRuntime {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n] {α : Type}
    (program externs asked : Expr) (body : Runtime → n α) : n α :=
  withLocalDeclD `base baseTypeE fun base =>
    withLocalDeclD `runtime (mkApp4 (mkConst ``RouteRuntime) program base externs asked) fun proof =>
      body { base, proof, program, externs, asked }

/-- Runs `body` with a base runtime that has what the claim `type` asks for, below the quantifiers over its values
(`EndToEnd.HeaderRouteModuleCallRefines` and the other claims `refines`). -/
def withOwnRuntime {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n] [MonadError n] {α : Type}
    (type : Expr) (body : Runtime → n α) : n α := do
  let stated? ← liftM (unfoldDefinition? type.getForallBody : MetaM _)
  let some (program, externs, asked, _) := stated?.bind overRuntimes?
    | throwError "no claim for every base runtime{indentExpr type}"
  withRuntime program externs asked body

/-- Runs `body` with a base runtime that also has the contracts of the lists `more`, and with the change of a term about
the base runtime of the scope to this one. When `more` is empty the scope stays. -/
def widened {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n] {α : Type} (more : Array Expr)
    (body : (Expr → Expr) → n α) : n α := do
  if more.isEmpty then return ← body id
  let outer ← liftM (runtime : MetaM Runtime)
  withRuntime outer.program outer.externs (← liftM (appended (#[outer.asked] ++ more) : MetaM Expr)) fun inner => do
    let proof ← liftM (inner.asking outer.externs outer.asked : MetaM Expr)
    body (·.replaceFVars #[outer.base, outer.proof] #[inner.base, proof])

/-- Runs `body` with the variables over which the theorem `name` is quantified: a relation of answers, and a base
runtime with the contracts that this theorem asks for. In `body` the theorem is `constE name`. -/
def scopeOf {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n] {α : Type} (name : Name)
    (body : n α) : n α := do
  let type := (← liftM (getConstInfo name : MetaM _)).type
  let over (type : Expr) : n α := match overRuntimes? type with
    | some (program, externs, asked, _) => withRuntime program externs asked fun _ => body
    | none => body
  if quantified type then
    scope do over (type.consumeMData.bindingBody!.instantiate1 (← liftM (current : MetaM Expr)))
  else over type

/-- The declaration `type`, `value` without the base runtime of the scope: quantified over it when the statement of a
theorem names it, or the type or the value of a definition. The proof of another theorem is at the runtime with the
contracts of the scope and no other ones. -/
def closedRuntime (definition : Bool) (type value : Expr) : MetaM (Expr × Expr) := do
  let some { base, proof, program, externs, asked } ← runtime? | return (type, value)
  let names (e : Expr) : Bool := e.containsFVar base.fvarId! || e.containsFVar proof.fvarId!
  if names type || definition && names value then
    return (← mkForallFVars #[base, proof] type, ← mkLambdaFVars #[base, proof] value)
  return (type, value.replaceFVars #[base, proof] #[mkApp3 (mkConst ``headerRouteBaseAt) asked externs program,
    mkApp3 (mkConst ``RouteRuntime.least) asked externs program])

/-- The declaration `type`, `value` without the variables of the scope (`closedRuntime`). A theorem is quantified over
the relation of answers when its statement names it, and a definition when its type or its value names it. These
variables are the only ones that a declaration can have. -/
def closed (definition : Bool) (type value : Expr) : MetaM (Expr × Expr) := do
  let (type, value) := (← instantiateMVars type, ← instantiateMVars value)
  unless type.hasFVar || value.hasFVar do return (type, value)
  let (type, value) ← closedRuntime definition type value
  unless type.hasFVar || value.hasFVar do return (type, value)
  let gives ← current
  if type.hasFVar || definition then
    return (← mkForallFVars #[gives] type, ← mkLambdaFVars #[gives] value)
  return (type, value.replaceFVar gives emptyE)

/-- `scope body`, with hooks that close each declaration over the variables of its scope (`closed`). -/
def within {α : Type} (hooks : Module.Hooks) (body : Module.Hooks → TermElabM α) : TermElabM α :=
  scope <| body {
    addDefinition := fun name type value doc => do
      let (type, value) ← closed true type value
      hooks.addDefinition name type value doc
    addTheorem := fun name type value doc => do
      let (type, value) ← closed false type value
      hooks.addTheorem name type value doc }

/-- Adds a theorem, closed over the variables of the scope. -/
def addTheorem (name : Name) (type value : Expr) (doc : String) : MetaM KernelCost := do
  let (type, value) ← closed false type value
  Certify.addTheorem name type value doc

/-- `action`, which runs later and perhaps outside this scope, with the variables of this scope. -/
def later {α : Type} (action : TermElabM α) : MetaM (TermElabM α) := do
  let (variables, instances) := (← getLCtx, ← getLocalInstances)
  return withLCtx variables instances action

/-- `optional`, whose steps run later and outside the scope of `within`, with the variables of this
scope in each step. -/
def deferred (optional : String → TermElabM Unit → TermElabM Unit) :
    MetaM (String → TermElabM Unit → TermElabM Unit) := do
  let (variables, instances) := (← getLCtx, ← getLocalInstances)
  return fun step action => optional step (withLCtx variables instances action)

end CertiLean.Tactic.Certify.Answers
