/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Completed
public import CertiLean.EndToEnd.Closing.Closure.EveryWorld
public import CertiLean.Tactic.Certify.Route.ClosedTerms

/-!
# The claim of a certified function over all worlds

`certilean f` states for a function whose module applies closures the claim
`f.certified.refines : HeaderRouteClosuresModuleCallRefines …`. It is about one program, that of the
certificate (`Closing.Input.whole`), and it has a premise on the closures of functions that the
module does not build (`RouteForeignClosuresAt`). This program is the C file of `f`, and for a
module with a natural literal `n`, `2 ^ 32 ≤ n < 2 ^ 63`, the C file together with
`lean_uint64_to_nat` of `lean.h` and the declaration of `lean_big_uint64_to_nat`
(`Closing.Input.withWords`). `addClaims` adds, from this certificate, the claims in every program
that contains the program of the certificate:

* `f.certified.route_function`: `f` with the data of its claims (`EndToEnd.RouteFunction`), at every
  value of its closed terms;
* `f.certified.refines_in`: its claim in every such program and at every larger
  tie (`EndToEnd.RouteFunction.RefinesIn`), by `EndToEnd.Closing.Input.refinesIn`;
* `f.certified.refines_over_worlds`: **its claim over all worlds**
  (`EndToEnd.RouteFunction.RefinesOverWorlds`). For every such program and every closed world of
  certified functions of this program that has every function which the module of `f` partially
  applies, `f` refines from every caller where the arguments, the closed terms of `f`, those of the
  functions of the world and the values that other threads store reach only closures of functions of the
  world. It has no premise on runs. It
  keeps the binders of the certificate: the values of the closed terms, and the premise that each
  has the type of its cell;
* `f.certified.runs_in` and `f.certified.runs_over_worlds` apply these two claims to
  **any runtime**. For each source execution and caller they cover, either the C function
  returns as claimed, or it reaches a runtime call with an unmet contract
  (`EndToEnd.RouteCallRuns`). The first form keeps the condition on other closures.
  The second uses a closed world of certified functions. Both carry the binders of the
  original claim, including the conditions on closed terms.
* `f.certified.certified_in`: `f` may be a function of such a world
  (`EndToEnd.RouteFunction.CertifiedIn`), when `lean_apply_n` may call its C function
  (`RouteWorld.callable`);
* `f.certified.refines_over_every_world`: **its claim over every closed world**
  (`EndToEnd.RouteFunction.RefinesOverEveryWorld`), also over the one without functions. The claim
  over all worlds is about those that have the functions which the module of `f` partially applies.
  This one is about those that have only the functions among them which the certificate does not
  certify (`f.certified.certifies_built`, `EndToEnd.Closing.builtOwnCheck`). When there is no such
  function, the usual case, the claim asks for nothing about the closures of `f` itself;
* `f.certified.worlds.refines_over_every_caller`: **this claim with the closed terms of `f` as the
  program computes them** (`EndToEnd.RouteFunction.RefinesOverEveryCaller`). In place of the
  condition on the closures of the closed terms of `f` it has the premise that they have the
  contents which the C file lays out and which their initializers compute
  (`EndToEnd.ClosedTerms.Computed`). It is there when the module reads closed terms and no initializer
  applies a closure (`addTerms`, `RouteClosedTerms`). The world has to have the functions of the
  closures that they can hold and that the certificate does not certify;
* `f.certified.worlds.refines_over_every_state`: **this claim in every state that the program
  reaches** (`EndToEnd.RouteFunction.RefinesOverEveryState`), where the premise of the last one holds.
  The program starts with the static objects of the C file and runs the initializers, and every call of
  a certified function keeps the closed terms (`EndToEnd.ClosedTerms.Reached.call`). What it asks of all
  other code is that after it the objects that the closed terms of `f` reach are the same as before.

The bodies have been checked for all these programs (`CountedRoute.checkedBody`). Everything else is
a fact about the program of the certificate and four checks by the kernel: the C file declares the
standard externs that it names, its wide constructors are filled, the checks of `callable`, and
`builtOwnCheck`. The last two claims also have the checks of `EndToEnd.ClosedTerms.of_tables` and
`EndToEnd.ClosedTerms.inPlace_ofTables`. With calls of the tables of standard externs all of them hold
for every relation of answers of the foreign calls (`Answers`), and so do `route_function` and the
claims.

The older closure routes come before the counted route in `certilean f`, and a function that applies
no closure has a claim of another form. For these `buildClosures` checks the module once more by the
counted route, as one that applies closures. So every function that this route takes can have its
claim over all worlds, and be a function of a world when `lean_apply_n` may call its C function. The
command is `certilean_everywhere f`.
-/

public meta section

namespace CertiLean.Tactic.Certify.RouteEverywhere

open Lean Meta Elab
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open Lean.Compiler.LCNF (Decl Purity)
open StaticInitial (atNames namedArguments)

/-- The proof `map` that a function map is one in every program, without contracts when the map has no
function of `lean.h` that calls the runtime for big numbers (`FunctionsEverywhere.unused`). The claim
then asks for no contract of the arithmetic. -/
def withoutUnusedContracts (map : Expr) : MetaM Expr := do
  let #[input, members, externs, contracts, excluded, functions] := (← inferType map).getAppArgs
    | throwError "unexpected function map"
  let_expr Closing.selectedContracts selection ints nats arith := contracts | return map
  let none := mkApp4 (mkConst ``Closing.ContractSelection.usesNone) selection ints nats arith
  unless ← Body.kernelTrue none do return map
  return mkAppN (mkConst ``Closing.Input.FunctionsEverywhere.unused)
    #[input, members, externs, selection, ints, nats, arith, excluded, functions, RunCheck.trueRefl, map]

/-- The function map of a module in every program that contains the program of its certificate
(`Closing.Input.FunctionsEverywhere`), from the proof `map` that it is one in that program.
`externs` is the switch of the claim. -/
partial def mapEverywhere (externs map : Expr) : MetaM Expr := do
  let arguments := (`externs, externs) :: (← namedArguments map)
  -- The rule `rule` over the inner map, with the arguments `own` of the outer one.
  let overInner (rule : Name) (own : List Name) : MetaM Expr := do
    let some inner := arguments.lookup `map | throwError "no inner function map"
    let inner ← mapEverywhere externs inner
    let #[input, members, externs, contracts, excluded, functions] := (← inferType inner).getAppArgs
      | throwError "unexpected function map"
    atNames rule <|
      [(`input, input), (`members, members), (`externs, externs), (`contracts, contracts),
        (`excluded, excluded), (`functions, functions), (`map, inner)] ++
        arguments.filter fun (name, _) => own.contains name
  match map.getAppFn.constName! with
  | ``Closing.Input.CalleeEntryReady.routeFunctions =>
    withoutUnusedContracts (← atNames ``Closing.Input.CalleeEntryReady.functionsEverywhere arguments)
  | ``Closing.Input.CalleeEntryReady.routeFunctions_natAbs =>
    withoutUnusedContracts
      (← atNames ``Closing.Input.CalleeEntryReady.functionsEverywhere_natAbs arguments)
  | ``RouteFunctions.withoutTables =>
    overInner ``Closing.Input.FunctionsEverywhere.withoutTables [`pointers, `cells]
  | ``RouteFunctions.withConversions =>
    overInner ``Closing.Input.FunctionsEverywhere.withConversions
      [`selected, `slices, `notExtern, `pointers, `cells]
  | other => throwError "unexpected function map {other}"

/-- The proof of `checkE = true` by the kernel, or `reason`. -/
def checked (checkE : Expr) (reason : String) : MetaM Expr := do
  unless ← Body.kernelTrue checkE do throwError reason
  return RunCheck.trueRefl

/-- The constants that the terms `terms` of a claim use, with those of the proofs `body_ready` among
them. -/
def usedConstants (terms : List Expr) : MetaM (Array Name) := do
  let direct := (terms.map (·.getUsedConstants)).toArray.flatten
  let bodies ← direct.filterMapM fun name => do
    unless name matches .str _ "body_ready" do return none
    return (← getConstInfo name).value? (allowOpaque := true)
  return direct ++ (bodies.map (·.getUsedConstants)).flatten

/-- The facts of a certificate about the member with the input `input`: its entry checks
(`RouteCalleeReady`) and its body in every program (`body_ready_everywhere`). They are among the
constants `used` of the claim and are recognized by what they state: beside an earlier certificate a
claim has the same inputs, and some of its facts have other names (`graftAudited`). -/
def memberFacts (used : Array Name) (input : Expr) : MetaM (Expr × Expr) := do
  let entry := mkApp (mkConst ``Closing.Input.RouteCalleeReady) input
  let some ready ← used.findM? fun name => return (← getConstInfo name).type == entry
    | throwError "no entry checks of the member{indentExpr input}"
  let some body ← used.findM? fun name => do
      unless name matches .str _ "body_ready_everywhere" do return false
      return (← getConstInfo name).type.getUsedConstants.contains ready
    | throwError "the certificate does not have the body of the member{indentExpr input}\nin every \
        program"
  return (mkConst ready, mkConst body)

/-- The claim `RefinesIn` of the function of the closed claim with the arguments `closed`
(`Closing.Input.refinesIn`): the facts of the C file are those of the closed claim, and the bodies
those of `CountedRoute.checkedBody`. -/
def refinesIn (closed : List (Name × Expr)) : MetaM Expr := do
  let argument (name : Name) : MetaM Expr := do
    let some argument := closed.lookup name | throwError "no argument {name} of the claim"
    return argument
  let inputType := mkConst ``Closing.Input
  let input ← argument `input
  let members ← argument `members
  let need ← argument `need
  let externs ← argument `externs
  let excluded ← argument `excluded
  let some (_, inputs) := members.listLit? | throwError "unexpected module{indentExpr members}"
  let used ← usedConstants (closed.map (·.2))
  let bool := mkConst ``Bool.true
  -- The tables of standard externs.
  let common := [(`input, input), (`members, members), (`need, need), (`excluded, excluded)]
  let onE := mkApp (mkConst ``Source.Model.Externs.on) externs
  let tables ← withLocalDeclD `on (← mkEq onE bool) fun on => do
    unless Answers.tablesOn externs do
      return ← mkLambdaFVars #[on]
        (← atNames ``Closing.Input.TablesFile.none (common ++ [(`never, on)]))
    let ready := (← argument `tables).getLambdaBody.appArg!
    let #[gives, _, _, base, _, _] := (← inferType ready).getAppArgs
      | throwError "unexpected facts of the tables{indentExpr ready}"
    let proof ← atNames ``Closing.Input.TablesFile.of_ready
      (common ++ [(`gives, gives), (`base, base), (`ready, ready), (`checked, RunCheck.trueRefl)])
    let some (_, check, _) :=
        (← ContractModule.binderAt (← inferType proof.getAppFn) proof.getAppArgs.pop).eq?
      | throwError "unexpected premise of the tables"
    discard <| checked check "the C file does not declare a standard extern of its function table"
    mkLambdaFVars #[on] proof
  -- The C functions of the closures that the module builds.
  let checks := (← argument `builtCode).getLambdaBody.appArg!
  if checks.hasLooseBVars then throwError "unexpected premise on the closures of the module"
  let builtCode ← atNames ``Closing.Input.BuiltEverywhere.of_checks (closed ++ [(`checks, checks)])
  let wide := mkApp2 (mkConst ``or) (← mkProjection need `scalars)
    (mkApp (mkConst ``RouteWitness.wideChecks)
      (← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, members]))
  let map ← mapEverywhere externs (← argument `map)
  let given := [(`inline, RunCheck.trueRefl), (`closures, bool), (`tables, tables),
    (`contracts, (← inferType map).getAppArgs[3]!), (`map, map), (`builtCode, builtCode),
    (`wide, ← checked wide "a constructor with a full word of scalar data is not filled at once"),
    (`callees, RunCheck.trueRefl)] ++ closed
  -- The bodies.
  let partialE ← atNames ``Closing.Input.refinesIn given
  let names ← StaticInitial.argumentNames ``Closing.Input.refinesIn
  let some position := names.idxOf? `callees | throwError "no premise on the bodies"
  let stated ← ContractModule.binderAt (← inferType partialE.getAppFn)
    (partialE.getAppArgs.extract 0 position)
  let some stated ← unfoldDefinition? stated | throwError "unexpected premise on the bodies"
  let callees ← forallBoundedTelescope stated (some 6) fun worlds claim => do
    let declarationOf := mkConst ``Closing.Input.declaration
    let predicate ← Module.memPredicate claim
    let ofMember ← withLocalDeclD `member inputType fun member =>
      mkLambdaFVars #[member] (mkApp predicate (mkApp declarationOf member)).headBeta
    let #[whole, contains, starts, runtime, ghost, _] := worlds
      | throwError "unexpected premise on the bodies"
    let proofs ← inputs.mapIdxM fun position member => do
      let (ready, body) ← memberFacts used member
      let body := mkAppN body worlds
      let check (name : Name) (table : Expr) : MetaM Expr :=
        WarmModule.boolCheck (mkApp2 (mkConst name) member table)
      let own := [(`input, member), (`ready, ready),
        (`mem, ← Module.memOf members position), (`whole, whole), (`contains, contains),
        (`starts, starts), (`runtime, runtime), (`ghost, ghost),
        (`projectionIds, ← argument `projectionIds), (`lookup, Module.lookupInput member),
        (`staticChecked, ← check ``Closing.Input.staticTableCheck (← argument `pointers)),
        (`cellsChecked, ← check ``Closing.Input.onceCellsCheck (← argument `cells)),
        (`bodyReady, body)]
      return (member, ← atNames ``Closing.Input.RouteCalleeReady.closureCallee (own ++ given))
    let mapped ← mkAppOptM ``List.forall_mem_map
      #[none, none, some declarationOf, some members, some predicate]
    mkLambdaFVars worlds
      (← mkAppM ``Iff.mpr #[mapped, ← Module.forallMem inputType ofMember proofs])
  return mkAppN partialE.getAppFn (partialE.getAppArgs.set! position callees)

/-- What the claim over every closed world has about the closed terms of its function. -/
inductive ClosedTermsClaim where
  /-- Nothing: its module reads no closed term (`EndToEnd.RouteFunction.not_stored`). -/
  | none
  /-- By the theorem `claim` (`refines_over_every_state`) that the caller is in a state that the program
  reaches (`EndToEnd.ClosedTerms.Reached`), where they have the contents that it computes, without a
  condition on closures. The world has the functions `needs`: those of `Claims.needs`, and those of the
  closures that the closed terms can hold and that the certificate does not certify. -/
  | program (claim : Name) (needs : List Name)
  /-- The condition that they reach only closures of certified functions. `reason` says why there is
  no claim `program`. -/
  | domain (reason : String)

/-- The theorem of `ClosedTermsClaim.program`. -/
def ClosedTermsClaim.claim? : ClosedTermsClaim → Option Name
  | .program claim _ => some claim
  | _ => Option.none

/-- The functions that a world for this theorem has to have. -/
def ClosedTermsClaim.needs? : ClosedTermsClaim → Option (List Name)
  | .program _ needs => some needs
  | _ => Option.none

/-- The claims of a function in every program that contains the program of its certificate. -/
structure Claims where
  /-- Their namespace. -/
  scope : Name
  /-- Whether the function may be one of a world (`certified_in`). -/
  member : Bool := false
  /-- The functions that its module partially applies and that the certificate does not certify. -/
  needs : List Name
  /-- Whether there is its claim over every closed world that has the functions `needs`
  (`refines_over_every_world`). -/
  everyWorld : Bool := false
  /-- What this claim has about its closed terms. -/
  closedTerms : ClosedTermsClaim

/-- The world claims and both consequences for arbitrary runtimes to audit. -/
def Claims.theorems (claims : Claims) : List Name :=
  (claims.scope ++ if claims.everyWorld then `refines_over_every_world else `refines_over_worlds) ::
    (if claims.member then [claims.scope ++ `certified_in] else []) ++
      claims.closedTerms.claim?.toList ++
      [claims.scope ++ `runs_in, claims.scope ++ `runs_over_worlds]

/-- A function of the module of a certificate with the terms of its claim in every program. -/
private structure Part where
  member : Module.Member
  /-- The proof of its claim (`EndToEnd.RouteFunction.RefinesIn`). -/
  claim : Expr
  /-- Its data (`EndToEnd.RouteFunction`), as the claim states them. -/
  data : Expr
  declaration : Expr
  /-- The proof that `declaration` is one of the module. -/
  declared : Expr
  code : Expr
  /-- The proof that `code` is the body of `declaration`. -/
  isCode : Expr
  /-- The proof of the check of the setters and the deletions of the module (`Runtime.declsInPlace`). -/
  inPlace : Expr
  function : Expr
  /-- Its call target in the program of the certificate. -/
  target : Expr

/-- Whether the module of the function `functionE` (`EndToEnd.RouteFunction`) reads closed terms:
static objects or once cells. -/
private def readsClosedTerms (functionE : Expr) : MetaM Bool := do
  let isEmpty (field : Name) : MetaM Bool :=
    return (← whnf (← mkProjection functionE field)).isAppOf ``List.nil
  return !((← isEmpty `pointers) && (← isEmpty `cells))

/-- The closed terms of the module of a certificate as the program computes them. -/
private structure Terms where
  /-- The data (`EndToEnd.ClosedTerms`). -/
  data : Expr
  /-- The proof that they are those of the C file (`EndToEnd.ClosedTerms.Of`). -/
  source : Expr
  /-- The proof that the setters and the deletions of their initializers act on counted objects
  (`EndToEnd.ClosedTerms.inPlace_ofTables`). -/
  inPlace : Expr
  /-- The functions that the module partially applies and those of the closures that the closed terms
  can hold. -/
  names : Expr
  /-- Those that the certificate does not certify. -/
  needs : List Name
  /-- The proof that the certificate certifies the others
  (`EndToEnd.RouteFunction.Certifies`). -/
  certifies : Expr

/-- Why there is no claim over every closed world (`certifiesBuilt?`). -/
def notCallableText : String :=
  "lean_apply_n may not call the C function of a function that the module of the certificate has and \
    partially applies"

/-- What a claim says of the functions `needs`, in words. -/
private def needsText (needs : List Name) : String :=
  if needs.isEmpty then "" else
    s!" The world has to have {needs}: these the certificate does not certify."

/-- Adds `ns.route_function`, the function `f` with the data `functionE` of its claims, and returns it.
It is a function of those of the `binders` of the certificate that the data use. -/
private def addData (binders : Array Expr) (ns f : Name) (functionE : Expr) : MetaM Expr := do
  let used := binders.filter fun binder => functionE.containsFVar binder.fvarId!
  let answers := (← Answers.current?).any used.contains
  let data := ["its module", "its C function", "its body"] ++
    (if used.size > answers.toNat then ["the values of its closed terms"] else []) ++
    if answers then ["the answers of its foreign calls"] else []
  let name := ns ++ `route_function
  addDefinition name (← mkForallFVars used (mkConst ``RouteFunction)) (← mkLambdaFVars used functionE)
    s!"`{f}` with the data of its claims (`EndToEnd.RouteFunction`): {", ".intercalate data}."
  return mkAppN (mkConst name) used

/-- Adds `ns.certifies_built`: the program of the certificate certifies every function that the module
of `f` partially applies, except the functions `needs`, which are those among them that the module does
not have (`EndToEnd.Closing.Input.certifiesBuilt`). `functionC` is `f` with the data of its claims,
`claims` proves the claims of all functions of the module, and `arguments` are those of one of them
(`Closing.Input.refinesIn`). Returns the theorem at the `binders` of the certificate. When
`lean_apply_n` may not call the C function of a function that the module has and partially applies
(`EndToEnd.Closing.builtOwnCheck`), it adds nothing. A check that the kernel does not decide is an
error (`RouteWorld.kernelDecides`). -/
private def certifiesBuilt? (binders : Array Expr) (ns f : Name) (functionC claims : Expr)
    (arguments : List (Name × Expr)) (needs : List Name) : MetaM (Option Expr) := do
  let declarations ← mkProjection functionC `P
  unless ← RouteWorld.kernelDecides <| mkApp3 (mkConst ``Closing.builtOwnCheck) declarations
      (← mkProjection functionC `built) (toExpr needs) do return none
  let proof ← atNames ``Closing.Input.certifiesBuilt <|
    [(`f, functionC), (`context, ← mkEqRefl (← mkProjection functionC `context)),
      (`module, ← mkEqRefl declarations), (`claims, claims), (`needs, toExpr needs),
      (`checked, RunCheck.trueRefl)] ++ arguments
  let some file := arguments.lookup `input | throwError "no input of the claims of {f}"
  let some need := arguments.lookup `need | throwError "no switches of the claims of {f}"
  let name := ns ++ `certifies_built
  discard <| addTheorem name
    (← mkForallFVars binders <| mkApp4 (mkConst ``RouteFunction.CertifiesBuilt) functionC
      (mkApp (mkConst ``Closing.Input.whole) file) need (toExpr needs))
    (← mkLambdaFVars binders proof)
    s!"The certificate of `{f}` certifies every function that its module partially applies\
      {if needs.isEmpty then "" else s!", except {needs}"}, in every program that contains the program \
      of the certificate (`EndToEnd.RouteFunction.CertifiesBuilt`)."
  return some (mkAppN (mkConst name) binders)

/-- The proof that the function `part` may be called through its closures
(`EndToEnd.RouteFunction.CertifiedIn`), when `lean_apply_n` may call its C function
(`RouteWorld.callable`). `functionE` are its data and `claim` proves its `RefinesIn`, `root` is the
input of the certificate and `functions` are its call targets. -/
private def certifiedIn? (root functions needE functionE claim : Expr) (part : Part) :
    MetaM (Option Expr) := do
  unless ← RouteWorld.callable (← mkProjection part.data `context) part.member.input do return none
  some <$> atNames ``Closing.Input.certifiedIn
    [(`input, root), (`f, functionE), (`need, needE), (`refines, claim), (`declared, part.declared),
      (`isCode, part.isCode), (`inPlace, part.inPlace), (`functions, functions),
      (`target, part.target), (`same, ← mkEqRefl part.function), (`checked, RunCheck.trueRefl),
      (`type, ← mkEqRefl (mkApp (mkConst ``ClightSemantics.functionType) part.function))]

/-- Adds the closed terms of the module of `f` as the program computes them, under the namespace `ns`,
over the binders `binders` of the certificate:

* `closed_terms`: the static objects of the C file and the initializers from which they come
  (`EndToEnd.ClosedTerms`), by the recording `recording` with the evaluation `evaluation`;
* `closed_terms_source`: these data are those of the C file (`EndToEnd.ClosedTerms.Of`);
* `closed_terms_in_place`: the setters and the deletions of these initializers act on counted objects,
  so that a call of a certified function keeps the closed terms;
* `certifies_held`: the certificate certifies the functions that the module partially applies and those
  of the closures that the closed terms can hold, except the ones that the module does not have. For
  the first ones this is `built`, with the exceptions `needs`.

`certificate` is the namespace of the certificate, which can have the checks of the static objects.
`functionC` is `f` with the data of its claims, `members` are the positions of the functions of the
module among the definitions of `evaluation`, `names` are their names and `part position` is one of
them. It throws when there are no such data (`RouteClosedTerms.originOf`), or when `lean_apply_n` may
not call the C function of a function of the module that a closed term can hold a closure of. -/
private def addTerms (binders : Array Expr) (ns certificate f : Name) (recording : Recording)
    (evaluation : Evaluation) (members : List Nat) (names : List Name) (part : Nat → MetaM Part)
    (root functions needE functionC built : Expr) (needs : List Name) : MetaM Terms := do
  let origin ← match RouteClosedTerms.originOf recording evaluation members with
    | .ok origin => pure origin
    | .error reason => throwError "{reason}"
  let file := mkApp (mkConst ``Closing.Input.whole) root
  let nameType := mkConst ``Name
  let declarations ← mkProjection functionC `P
  let paps := mkApp (mkConst ``CertiLean.modulePaps) declarations
  -- The functions that a world for the claims has to have.
  let all := (needs ++ origin.held.filter (!names.contains ·)).eraseDups
  let first := #[functionC, paps, toExpr origin.held, toExpr needs, toExpr all, file, needE, built,
    CountedRoute.subsetE nameType (toExpr all) (List.range needs.length),
    mkApp3 (mkConst ``Closing.of_absentCheck) declarations (toExpr all) RunCheck.trueRefl]
  let rule := mkConst ``RouteFunction.Certifies.append
  let predicate ← Module.memPredicate (← ContractModule.binderAt (← inferType rule) first)
  let held ← origin.held.mapM fun name => do
    if let some position := all.idxOf? name then
      let_expr Or needed own := predicate.beta #[toExpr name]
        | throwError "unexpected premise on the functions of closures{indentExpr predicate}"
      return (toExpr name, mkApp3 (mkConst ``Or.inl) needed own
        (← Module.memAt nameType (all.map toExpr) position))
    let some position := names.idxOf? name | throwError "no function {name} in the module"
    let part ← part position
    let some certified ← certifiedIn? root functions needE part.data part.claim part
      | throwError "lean_apply_n may not call the C function of {name}, and the closed terms can hold \
          closures of it"
    return (toExpr name, mkAppN (mkConst ``RouteFunction.CertifiedIn.named)
      #[functionC, part.function, part.declaration, part.code, file, needE, certified, toExpr name,
        ← mkEqRefl (toExpr name), toExpr all])
  let dataName := ns ++ `closed_terms
  addDefinition dataName (mkConst ``ClosedTerms) (← origin.termsE recording evaluation root)
    s!"The closed terms of the module of `{f}` (`EndToEnd.ClosedTerms`): \
      {origin.tables.positions.length} static objects of the C file, {origin.cells.size} constants \
      that an initializer computes, and {origin.held.length} functions of closures that they can hold."
  let data := mkConst dataName
  let add (name : Name) (type proof : Expr) (doc : String) : MetaM Expr := do
    discard <| addTheorem (ns ++ name) (← mkForallFVars binders type) (← mkLambdaFVars binders proof)
      doc
    return mkAppN (mkConst (ns ++ name)) binders
  let source ← add `closed_terms_source (mkApp3 (mkConst ``ClosedTerms.Of) data root functionC)
    (← origin.sourceE certificate data functionC root)
    s!"The data `{dataName}` are those of the C file of this certificate, for the closed terms of \
      `{f}` (`EndToEnd.ClosedTerms.Of`)."
  let inPlace ← origin.inPlaceE recording evaluation data
  let inPlaceName := ns ++ `closed_terms_in_place
  discard <| addTheorem inPlaceName (← inferType inPlace) inPlace
    s!"The setters and the deletions of the initializers of `{dataName}` act on counted objects \
      (`EndToEnd.ClosedTerms.inPlace_ofTables`)."
  let both ← mkAppM ``HAppend.hAppend #[paps, mkApp (mkConst ``ClosedTerms.held) data]
  let certifies ← add `certifies_held
    (mkApp5 (mkConst ``RouteFunction.Certifies) functionC both file needE (toExpr all))
    (mkAppN rule (first.push (← Module.forallMem nameType predicate held)))
    s!"The certificate of `{f}` certifies every function that its module partially applies and every \
      function of a closure that its closed terms can hold (`{dataName}`)\
      {if all.isEmpty then "" else s!", except {all}"}, in every program that contains the program of \
      the certificate (`EndToEnd.RouteFunction.Certifies`)."
  return { data, source, inPlace := mkConst inPlaceName, names := both, needs := all, certifies }

/-- Adds the claims of the function `part` of a module in every program that contains the program of
the certificate, whose input is `root`, under the namespace `ns`, over the binders `binders` of the
certificate: `refines_in`, `refines_over_worlds`, their consequences `runs_in` and `runs_over_worlds`
for arbitrary runtimes, `refines_over_every_world` when the certificate
certifies every function that the module partially applies except `needs` (`built?`, a proof of
`EndToEnd.RouteFunction.CertifiesBuilt`), and `certified_in` when `lean_apply_n` may call its C
function (`certifiedIn?`). With the closed terms `terms` of the module it adds
`refines_over_every_caller` and from it `refines_over_every_state` under the namespace `callers`. An
error of `terms` is what the claims have in their place. `functionC` is the function with the data of
its claims (`addData`) and `functions` are the call targets of the certificate. -/
private def addFunction (binders : Array Expr) (ns callers : Name) (root functions : Expr)
    (part : Part) (functionC : Expr) (needs : List Name) (built? : Option Expr)
    (terms : Except ClosedTermsClaim Terms) : MetaM Claims := do
  let f := part.member.name
  let #[_, fileE, needE] := (← inferType part.claim).getAppArgs
    | throwError "unexpected claim of {f}"
  let addAs (name : Name) (type proof : Expr) (doc : String) : MetaM Expr := do
    discard <| addTheorem name (← mkForallFVars binders type) (← mkLambdaFVars binders proof) doc
    return mkAppN (mkConst name) binders
  let add (name : Name) := addAs (ns ++ name)
  let program ← CountedRoute.programText root
  let claimE ← add `refines_in (mkApp3 (mkConst ``RouteFunction.RefinesIn) functionC fileE needE)
    part.claim
    s!"The claim of `{f}` in every program that contains the program of its certificate and at \
      every larger tie (`EndToEnd.RouteFunction.RefinesIn`). {program}"
  let overWorlds ← add `refines_over_worlds
    (mkApp3 (mkConst ``RouteFunction.RefinesOverWorlds) functionC fileE needE)
    (mkAppN (mkConst ``RouteFunction.RefinesIn.overWorlds)
      #[functionC, fileE, needE, claimE, part.declared, part.isCode])
    s!"The claim of `{f}` over all worlds. In every program that contains the program of its \
      certificate, for every closed world of certified functions of this larger program that has \
      every function which the module of `{f}` partially applies, `{f}` refines from every caller of \
      this kind: its arguments, the closed terms of `{f}`, the closed terms of the functions of \
      the world and the values that other threads store reach only closures of functions of the world, \
      at any depth of fields and captured \
      values (`EndToEnd.RouteFunction.RefinesOverWorlds`). It has no premise on runs. A callback \
      runs with the source primitives of its own certificate. {program}"
  -- Specialize the library theorem to the claim just checked. The omitted binders
  -- include the caller and source execution and stay in the generated statement.
  let runs (name rule : Name) (claim : Expr) (scope : String) : MetaM Unit := do
    let proof := mkApp4 (mkConst rule) functionC fileE needE claim
    discard <| add name (← inferType proof) proof
      s!"For any runtime, {scope}, each covered source execution of `{f}` gives a silent C \
        return with the specified result and final state or a reached runtime call missing \
        a required silent outcome (`EndToEnd.RouteCallRuns`). {program}"
  runs `runs_in ``RouteFunction.RefinesIn.runs claimE
    "under the condition on other closures"
  runs `runs_over_worlds ``RouteFunction.RefinesOverWorlds.runs overWorlds
    "over a closed world of certified functions"
  if let some built := built? then
    discard <| add `refines_over_every_world
      (mkApp4 (mkConst ``RouteFunction.RefinesOverEveryWorld) functionC fileE needE (toExpr needs))
      (mkAppN (mkConst ``RouteFunction.RefinesOverWorlds.everyWorld)
        #[functionC, fileE, needE, overWorlds, toExpr needs, built])
      s!"The claim of `{f}` over every closed world\
        {if needs.isEmpty then ", also over the one without functions" else ""} \
        (`EndToEnd.RouteFunction.RefinesOverEveryWorld`).{needsText needs} The certificate certifies \
        every {if needs.isEmpty then "" else "other "}function that the module of `{f}` partially \
        applies, so the world does not need {if needs.isEmpty then "them" else "these"}. `{f}` refines \
        from every caller of this kind: its arguments, the closed terms of `{f}`, the closed \
        terms of the functions of the world and the values that other threads store reach only \
        closures of these functions and of functions \
        of the world. It has no premise on runs. {program}"
  let closedTerms ← match terms with
    | .error without => pure without
    | .ok { data, source, inPlace, needs, certifies, .. } => do
    let needsE := toExpr needs
    let everyCaller ← addAs (callers ++ `refines_over_every_caller)
      (mkApp5 (mkConst ``RouteFunction.RefinesOverEveryCaller) functionC data root needE needsE)
      (mkAppN (mkConst ``RouteFunction.RefinesOverWorlds.everyCaller)
        #[functionC, root, needE, overWorlds, data, source, needsE, certifies])
      s!"The claim of `{f}` over every closed world with its closed terms as the program computes them \
        (`EndToEnd.RouteFunction.RefinesOverEveryCaller`).{needsText needs} The certificate certifies \
        every {if needs.isEmpty then "" else "other "}function of a closure that they can hold and \
        every {if needs.isEmpty then "" else "other "}function that the module of `{f}` partially \
        applies. \
        So `{f}` refines from every caller for which the closed terms of `{f}` have the contents that \
        the C file lays out and that their initializers compute (`EndToEnd.ClosedTerms.Computed`), and \
        for which the arguments, the closed terms of the functions of the world and the values that \
        other threads store reach only closures \
        of these functions and of functions of the world. That the closed terms have these contents is \
        a premise on the caller: each initializer has an execution in the source model, and the \
        contents agree at the recorded states. It has no premise on runs of callbacks. {program}"
    let name := callers ++ `refines_over_every_state
    let moduleE := mkApp4 (mkConst ``RouteFunction.source_inPlace) functionC part.declared part.isCode
      part.inPlace
    discard <| addAs name
      (mkApp5 (mkConst ``RouteFunction.RefinesOverEveryState) functionC data root needE needsE)
      (mkAppN (mkConst ``RouteFunction.RefinesOverEveryCaller.everyState)
        #[functionC, data, root, needE, needsE, everyCaller, moduleE, inPlace])
      s!"The claim of `{f}` over every closed world in every state that the program reaches \
        (`EndToEnd.RouteFunction.RefinesOverEveryState`).{needsText needs} The program starts with the \
        static objects \
        as the C file lays them out. The initializer of each other closed term of `{f}` has an \
        execution in the source model, after those of the closed terms that it reads, and \
        `lean_mark_persistent` marks its value. A value that another thread stores while it runs is \
        new, or these closed terms before it reach it. After anything else that happens the objects that \
        these closed terms reach are the same as before. After every call of a certified function \
        they are (`EndToEnd.RouteFunction.RefinesOverEveryState.next`, \
        `EndToEnd.World.keepObjects`). In each of these states `{f}` refines from every caller where \
        the arguments, the closed terms of the functions of the world and the values that other \
        threads store reach only closures of functions that the certificate certifies and of functions \
        of the world. It has no premise on runs of callbacks. {program}"
    pure (.program name needs)
  -- Whether its closures may be in a world.
  let claims : Claims := { scope := ns, needs, everyWorld := built?.isSome, closedTerms }
  let some certified ← certifiedIn? root functions needE functionC claimE part | return claims
  discard <| add `certified_in
    (mkApp3 (mkConst ``RouteFunction.CertifiedIn) functionC fileE needE) certified
    s!"`{f}` may be called through its closures in every program that contains the program of its \
      certificate, so it may be a function of a world (`EndToEnd.RouteFunction.CertifiedIn`, \
      `EndToEnd.World.ofFiles`). {program}"
  return { claims with member := true }

/-- The functions of a module of the counted route, from the list `membersE` of their inputs. -/
private def membersOf (membersE : Expr) : MetaM (List Module.Member) := do
  let some (_, inputs) := membersE.listLit? | throwError "unexpected module{indentExpr membersE}"
  inputs.mapM fun input => do
    let some name ← Body.decodeName
        (← mkProjection (mkApp (mkConst ``Closing.Input.declaration) input) `name)
      | throwError "no name for the member{indentExpr input}"
    return { (default : Module.Member) with name, input }

/-- Adds the claims of `f` in every program that contains the program of its certificate under the
namespace `ns`, from the certificate `refines` of a module that applies closures. With `all` it also
adds those of every other member `g` of the module, under `ns.callee.g`. They are the cases of one
theorem, `ns.members_refine_in`. `recording` is the recording of `f`. From it come the closed terms of
the module as the program computes them (`addTerms`). They and the claims about them are under
`ns.worlds`, or under `ns` when this is the namespace of a second certificate (`addBeside`). Returns
the claims, those of `f` first. It throws when `f` has no such certificate or its module does not pass
the checks. -/
def addClaims (f ns refines : Name) (recording : Recording) (all : Bool := false) :
    MetaM (List Claims) := do
  let some info := (← getEnv).find? refines | throwError "{f} has no certificate"
  let some (_, value) ← RouteWorld.claimBody? info | throwError "{refines} has no proof term"
  -- Read the original proof at a base runtime supplying the required contracts.
  -- The two runs theorems use this certificate through the derived refinement claims.
  lambdaBoundedTelescope value info.type.getNumHeadForalls fun binders body => do
    let proof := Answers.valueAtLeast body
    unless proof.isAppOf RouteWorld.claimTheorem do
      throwError "{refines} is not the claim of the counted route for a module that applies closures"
    let closed ← namedArguments proof
    let argument (name : Name) : MetaM Expr := do
      let some argument := closed.lookup name | throwError "no argument {name} of the claim of {f}"
      return argument
    let root ← argument `input
    let functions ← argument `functions
    let needE ← argument `need
    let inPlace ← argument `inPlace
    let members ← membersOf (← argument `members)
    let inputs := members.map (·.input)
    let nodup ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) root]
    let targets := (← Module.memberTargets members.toArray functions nodup)
      (mkApp (mkConst ``Closing.Input.program) root)
    unless targets.length == members.length do throwError "no call target of a member of {f}"
    -- The claim of every member: the proof without the arguments that name `f`.
    let claim ← refinesIn closed
    let shared := ns ++ `members_refine_in
    let arguments := claim.getAppArgs
    let everyE := mkAppN claim.getAppFn
      (arguments.extract 0 (arguments.size - RouteWorld.memberArguments))
    discard <| addTheorem shared (← mkForallFVars binders (← inferType everyE))
      (← mkLambdaFVars binders everyE)
      s!"Every function of the module of `{f}` has its claim in every program that contains the \
        program of the certificate (`EndToEnd.Closing.Input.refinesIn`). \
        {← CountedRoute.programText root}"
    let everyE := mkAppN (mkConst shared) binders
    let declarations := inputs.map (mkApp (mkConst ``Closing.Input.declaration))
    let used ← usedConstants (closed.map (·.2))
    let part (position : Nat) : MetaM Part := do
      let member := members[position]!
      let input := member.input
      let entry := mkApp2 (mkConst ``Closing.Input.RouteCalleeReady.toCalleeEntryReady) input
        (← memberFacts used input).1
      let isCode := mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.value) input entry
      let declared ← Module.memAt (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) declarations
        position
      let declaration := declarations[position]!
      let function := mkApp (mkConst ``Closing.Input.function) input
      let code := mkApp (mkConst ``Closing.Input.code) input
      let claim := mkAppN everyE
        #[declaration, declared, code, isCode, function, Module.lookupInput input]
      return { member, claim, data := (← inferType claim).getAppArgs[0]!, declaration, declared, code,
               isCode, inPlace, function, target := targets[position]! }
    let callers := if ns matches .str _ "worlds" then ns else ns ++ `worlds
    let first ← part 0
    let functionC ← addData binders ns first.member.name first.data
    let .ok evaluation := evaluate Config.lp64InlineClosure recording
      | throwError "no evaluation of the recording of {f}"
    let names := members.map (·.name)
    let positions := names.filterMap fun name =>
      evaluation.definitions.findIdx? (·.declaration.name == name)
    let needs := (CountedRoute.partiallyApplied <|
      bodiesOf (CountedRoute.declarationsOf evaluation positions)).filter (!names.contains ·)
    let built? ← certifiesBuilt? binders ns f functionC everyE (← namedArguments claim) needs
    let terms : Except ClosedTermsClaim Terms ← do
      if !(← readsClosedTerms functionC) then pure (.error .none) else
        let some built := built? | pure (.error (.domain notCallableText))
        attemptOr (.ok <$> addTerms binders callers ns f recording evaluation positions names part root
            functions needE functionC built needs)
          fun error => return .error (.domain (← error.toMessageData.toString))
    let claims ← addFunction binders ns callers root functions first functionC needs built? terms
    unless all do return [claims]
    let others ← (List.range' 1 (members.length - 1)).mapM fun position => do
      let part ← part position
      let inside (scope : Name) := scope ++ `callee ++ part.member.name
      let own := #[part.function, part.declaration, part.code]
      let file := mkApp (mkConst ``Closing.Input.whole) root
      -- The facts about the module are those of `f`, for another function of it.
      let certifies (names : Expr) (needs : List Name) (proof : Expr) :=
        mkAppN (mkConst ``RouteFunction.Certifies.member)
          (#[functionC, names, toExpr needs, file, needE, proof] ++ own)
      let paps := mkApp (mkConst ``CertiLean.modulePaps)
        (← mkProjection functionC `P)
      addFunction binders (inside ns) (inside callers) root functions part
        (← addData binders (inside ns) part.member.name part.data) needs
        (built?.map (certifies paps needs))
        (terms.map fun terms => { terms with
          source := mkAppN (mkConst ``ClosedTerms.Of.member)
            (#[terms.data, root, functionC, terms.source] ++ own)
          certifies := certifies terms.names terms.needs terms.certifies })
    return claims :: others

/-- The claim `ns.refines : HeaderRouteClosuresModuleCallRefines …` of `f` by the counted route,
with the certificates of the members and no other claim. The module is that of `f` and of the
functions `roots`, and it is checked as one that applies closures, also when it has no application:
the claims over all worlds follow for its functions too. A function that the module only partially
applies and that the route cannot take is not a member (`RouteClosedTerms.outsideOf`), so a world for
these claims has to get it from another certificate (`World.Closed`). `recording` is the recording
`ns.record`.

The module also has the functions of the closures that its closed terms can hold, as far as the route
takes them (`RouteClosedTerms.completed`), so that a world does not have to get these from other
certificates. When this certificate fails, the report gets the reason, and the certificate is that of the
module without them. -/
def buildClosures (f ns : Name) (recording : Recording) (roots : List Name := []) :
    DecisionM Unit := do
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | reject "K (kernel evaluation)" "the counted route: the evaluation at the inline-closure \
        header fails"
  let step := ns.str "functions of the closures in closed terms"
  let all ← match RouteClosedTerms.completed f recording evaluation roots with
    | .ok all => pure all
    | .error reason =>
      noteDropped step reason
      pure roots
  if all.length != roots.length then
    let attempt : TermElabM (Except Rejection Unit) :=
      attemptOr (keep := (·.isOk)) (build evaluation all).run fun error =>
        return .error (← Rejection.ofError "G (counted route)" error)
    match ← ExceptT.lift attempt with
    | .ok () => return
    | .error why =>
      noteDropped step why.summary
      if why.timedOut then noteStopped step why.reason
  build evaluation roots
where
  /-- The certificate of the module with the functions `roots`. -/
  build (evaluation : Evaluation) (roots : List Name) : DecisionM Unit := do
  let members ← match CountedRoute.candidate f recording evaluation roots (applies := true)
      (outside := RouteClosedTerms.outsideOf f recording evaluation roots) with
    | .ok members => pure members
    | .error reason => reject "S (selection)" s!"the counted route: {reason}"
  let words := CountedRoute.callsWords (bodiesOf (evaluation.definitions.map (·.declaration)))
  discard <| Forward.checkMembers f ns "G (counted route)" evaluation members (words := words)
    fun hooks _ context input => Answers.within hooks fun hooks => do
      let declarations := CountedRoute.declarationsOf evaluation members
      let bodies := CertiLean.bodiesOf declarations
      let reads := CountedRoute.readsOf recording evaluation members
      discard <| CountedRoute.certifyModule hooks context recording ns input
        (CountedRoute.needsOf evaluation bodies (applies := true)) (!reads.isEmpty)
        (CountedRoute.takesTables bodies) (CountedRoute.takesDefaults declarations)
        (applies := true)

/-- Adds the claims of `f` in every program that contains the program of the certificate they come
from, beside the certificate of `f`, whose names start with `ns`: from the claim `source?` of the
counted route for a module that applies closures, or without one from a second certificate, which
`buildClosures` checks in the namespace `ns.worlds`. When the module does not have a function that it
partially applies, or one of a closure that its closed terms can hold, the claims over every closed
world name it, and the world has to have it. `certilean f` gives such functions to the first
certificate when its claims ask the same of a caller with them (`RouteClosedTerms.further`). `all` and
the result are those of `addClaims`. It audits the axioms of the claims. -/
def addBeside (f ns : Name) (source? : Option Name) (all : Bool := false) :
    Term.TermElabM (List Claims) := do
  let recording ← evalRecording (ns ++ `record)
  let source ← match source? with
    | some source => pure source
    | none =>
      let scope := ns ++ `worlds
      let record := mkConst (ns ++ `record)
      addDefinition (scope ++ `record) (← inferType record) record
        s!"The recording of `{f}` in its certificate for all worlds."
      if let .error { phase, reason, .. } ← (buildClosures f scope recording).run then
        throwError "{phase}: {reason}"
      pure (scope ++ `refines)
  let claims ← addClaims f (source.modifyBase Name.getPrefix) source recording all
  if let .error { reason, .. } ← (auditedAxioms (claims.flatMap Claims.theorems)).run then
    throwError "the claims over all worlds fail the axiom audit: {reason}"
  return claims

/-- The claim `refines`, when it is that of the counted route for a module that applies closures: the claims over
worlds come from it without a second certificate (`addBeside`). A claim with the premise of this route on the runs of
closures under another predicate is recorded (`noteOtherForm`). -/
def closureSource? (refines : Name) : CoreM (Option Name) := do
  let env ← getEnv
  let some info := env.find? refines | return none
  let claim := info.type.getForallBody
  if claim.isAppOf ``HeaderRouteClosuresModuleCallRefines then return some refines
  let closures (e : Expr) := e.getUsedConstants.any [``HeaderRouteClosuresModuleCallRefines,
    ``RouteClosuresModuleCallRefines, ``RouteForeignClosures, ``RouteForeignClosuresAt].contains
  if closures claim || (((claim.getAppFn.constName?).bind env.find?).bind (·.value?)).any closures then
    noteOtherForm (refines.modifyBase Name.getPrefix ++ `refines_over_worlds) (toString refines) claim
  return none

/-- `certilean_everywhere f` adds the claims of `f` in every program that contains the program of
its certificate (`addClaims`), among them `refines_over_worlds`, its claim over all worlds of
certified functions, `runs_in` and `runs_over_worlds` for calls in any runtime, and
`refines_over_every_world`, the claim over every closed world that has the
functions which the module of `f` partially applies and which the certificate does not certify. In most
cases there is no such function. The program of the certificate is the C file of `f`. When the module
has a natural literal `n` with `2 ^ 32 ≤ n < 2 ^ 63`, it also has `lean_uint64_to_nat` of `lean.h`,
which the literal calls, and the declaration of `lean_big_uint64_to_nat`. The docstring of each claim
says which one it is.

After `certilean f` they are beside its certificate: under `f.certified` when this is the claim of
the counted route for a module that applies closures, and else under `f.certified.worlds`, from a
second certificate by the counted route (`addBeside`). Without a certificate it decides `f` by the
counted route alone, in one module with the functions `g, …` of the current file with
`certilean_everywhere f with_members [g, …]` and with the boxed versions of all of them, which their
closures have (`RouteWorld.certifyWith`). It adds the claims of every function of the module, those of
a member `g` under `callee.g` in the same namespace. It works for functions that apply no closure
too. A function has `certified_in`, and so can be a function of a world, when `lean_apply_n` may
call its C function (`RouteWorld.callable`). One with a scalar or void parameter or a scalar result
has no such C function, and its boxed version goes into the world in its place.

It runs `#assert_axioms` on the world claims and both runs theorems of every function
(`Claims.theorems`). When it fails it adds nothing. -/
syntax (name := certileanEverywhere)
  "certilean_everywhere " ident (" with_members " "[" ident,* "]")? : command

elab_rules : command
  | `(certilean_everywhere $id $[with_members [$members,*]]?) => do
    let f ← Command.liftCoreM <| resolveConst id
    let members ← ((members.map (·.getElems)).getD #[]).toList.mapM fun member =>
      Command.liftCoreM (resolveConst member)
    let saved ← getEnv
    let ns := certileanNamespace saved f
    let code := codeName saved f
    let refines := ns ++ `refines
    try
      let claims ← Command.liftTermElabM do
        if saved.contains refines then
          unless members.isEmpty do
            throwError "certilean_everywhere: with_members asks for a new certificate, and {refines} \
              exists"
          return ← addBeside code ns (← closureSource? refines) (all := true)
        match ← (RouteWorld.certifyWith (fun f recording roots => buildClosures f ns recording roots) f
            members).run with
        | .error { phase, reason, .. } => throwError "certilean_everywhere: {phase}: {reason}"
        | .ok _ => addClaims code ns refines (← evalRecording (ns ++ `record)) (all := true)
      Axioms.assertAxioms (claims.flatMap Claims.theorems).toArray Axioms.defaultAllowed
    catch error =>
      setEnv saved
      throw error

end CertiLean.Tactic.Certify.RouteEverywhere
