/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ContractsLayout
public import CertiLean.EndToEnd.Closing.Closure.OwnedInitial
public import CertiLean.EndToEnd.Closing.Closure.RootsReached
public import CertiLean.EndToEnd.Concrete.Closure.OwnedPapCasesAt
public import CertiLean.EndToEnd.Concrete.Closure.OwnedPapPaths
public import CertiLean.Tactic.Certify.Closure.Steps

/-!
# The owned calls of the counted route at the pointed closure relation

The counted route certifies a body that calls a callee of its module which releases owned
parameters (`ownedCalls`) by `ClosureCasesReady` of the body and of each callee at the last index
`fun _ _ _ _ => True` (`ownedAfterDefault`), with the claim
`Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines`. When no function of the
module is partially applied, the route takes the pointed form instead: every certificate at the
last index `PointedClosureRelation program runtime callee.directContext` of its own callee
(`pointedIndex`, `lastIndex`, `casesOwned`), the call by `ClosureOwnedBodyReady.ofCheckCallAt`
(`ofCheckCallHead`, `pointedValues`, `pointedAfter`) or, for a callee that is one `cases` block
or a tree of them, `ClosureOwnedBodyReady.papCallNodeCasesAt` (`casesNode`) or
`papCallNodeTaggedAt` (`pathsNode`), the claim
`headerEntryClosureOwnedCallsRefinesAt` (`ownedCallsHead`, `splitBodyReady`, `withRefinesAt`), and
the theorem `ModuleEntryClosureOwnedRefinesAt.initial` at the initial world of the input
(`initialClaim`), whose statement `ModuleEntryClosureOwnedInitialRefines` adds a witness that the
caller conditions (the counts and the closure heap relation) are satisfiable at the initial memory
of the program, at a source heap with no object; they stay premises of every call. A body with an owned head and no call takes
the same form when its head reads no spine positions (`pointedBody`), with or without partial
applications and with or without a head `cases` block or tree of them (`casesAt`): its
certificate at the pointed last index of its callee and the claim
`headerEntryClosureOwnedPapRefinesAt` (`ownedPapHead`). So does a body of the line route, with or
without partial applications, by the claim `entryClosureRefinesAt` (`lineRoute`) or, when it calls
callees whose bodies apply closures, `entryClosureCalleesRefinesAt` (`calleesHead`,
`calleeReady`), whose certificates `ClosureBodyReady` are unchanged, and
`ModuleEntryClosureCountedRefinesAt.initial`, whose statement
`ModuleEntryClosureCountedInitialRefines` adds the same witness. Each of these claims is stated at
reached memories (`reachedClaim`): `ModuleEntryClosureOwnedReachedRefines` and its counted and
spine forms add the run from every memory reached from the initial memory by emitted closure
placements, with no premise on that memory (`ModuleEntryClosureOwnedInitialRefines.reachedRefines`);
when the body keeps no parameter, the owned and spine forms drop `ArgumentsReady` at those memories
(`ModuleEntryClosureOwnedUnkeptRefines`, `ModuleEntryClosureSpinesUnkeptRefines`), and otherwise
they add the run at kept arguments held as roots by emitted constructor and closure allocations, with
no `ArgumentsReady` premise there (`ModuleEntryClosureOwnedRootsRefines`,
`ModuleEntryClosureSpinesRootsRefines`). The claim of a body whose arms call the functions of a
contract map (`ModuleEntryClosureContractsRefines`, not pointed) is stated at reached memories too
(`ModuleEntryClosureContractsReachedRefines`): the run from every reached memory at the runtime of
the ghost of the caller's world and heap, with no premise on that memory, on the counts or on the
tie of the world (`ModuleEntryClosureContractsRefines.reachedRefines`).

Every constructor of `ClosureOwnedBodyReady` takes the last index as an argument that only the
owned call nodes constrain, so the certificate of a callee with no call, built at the default
index, is one at every index once that argument is replaced (`reindex`), and so is the certificate
of a `cases` block once its theorems at the default index are replaced by the constructors of
`ClosureCasesReadyOn` (`casesAt`); the kernel checks every theorem the route adds.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The owned call node of a callee that is one `cases` block and its arguments after the section
parameters (`values`, those of `ClosureOwnedBodyReady.papCallNodeCases`): when `refinesAt?` is
some, `ClosureOwnedBodyReady.papCallNodeCasesAt` with the last index `after` after the borrowed
locals and `refinesAt` after `refines`. -/
def casesNode {β : Type} (after : β) (refinesAt? : Option β) (values : Array β) :
    Name × Array β :=
  match refinesAt? with
  | some refinesAt => (``ClosureOwnedBodyReady.papCallNodeCasesAt,
    (values.extract 0 7).push after ++ (values.extract 7 8).push refinesAt ++
      values.extract 8 values.size)
  | none => (``ClosureOwnedBodyReady.papCallNodeCases, values)

/-- The owned call node of a callee whose body is a tree of `cases` blocks and its arguments after
the section parameters, from those of `ClosureOwnedBodyReady.papCallNodePaths` (`values`): when
`refinesAt?` is some, `ClosureOwnedBodyReady.papCallNodeTaggedAt` with the last index `after` in
place of the decrement refinement, `refinesAt` after `refines`, no `taggedPaths` and `nodup`, and
the premise `tags` last. -/
def pathsNode {β : Type} (after : β) (refinesAt? : Option β) (tags : β) (values : Array β) :
    Name × Array β :=
  match refinesAt? with
  | some refinesAt => (``ClosureOwnedBodyReady.papCallNodeTaggedAt,
    ((values.extract 0 6).push after ++ (values.extract 7 8).push refinesAt ++
      values.extract 8 15 ++ values.extract 16 19 ++ values.extract 20 21).push tags)
  | none => (``ClosureOwnedBodyReady.papCallNodePaths, values)

/-- The owned call node with pointers of a callee with partial applications and its arguments
after the section parameters, from those of `ClosureOwnedBodyReady.papCallNode` (`values`): when
`refinesAt?` is some, `ClosureOwnedBodyReady.papCallNodeTaggedAt` at no tagged parameter
(`untagged`), with the last index `after` after the borrowed locals, `refinesAt` after `refines`,
and the premises `notPrimitive` and `tags` last. -/
def papNode {β : Type} (after : β) (refinesAt? : Option β) (untagged notPrimitive tags : β)
    (values : Array β) : Name × Array β :=
  match refinesAt? with
  | some refinesAt => (``ClosureOwnedBodyReady.papCallNodeTaggedAt,
    (values.extract 0 6).push after ++ (values.extract 6 7).push refinesAt ++
      (values.extract 7 10).push untagged ++ values.extract 10 16 ++ #[notPrimitive, tags])
  | none => (``ClosureOwnedBodyReady.papCallNode, values)

/-- The selection `fun _ => false` of no parameter, at its type `type`. -/
def noneSelected (type : Expr) : TermElabM Expr := do
  let value ← Term.elabTermEnsuringType (← `(fun _ => false)) type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/-- The premise `tags` of `ClosureOwnedBodyReady.papCallNodeTaggedAt` at no tagged parameter, of
type `type`: the typed arguments keep none (`keptArguments_false`). -/
def untaggedTags (type : Expr) : TermElabM Expr := do
  let value ← Term.elabTermEnsuringType (← `(fun _ typed _ _ member => by
    rw [CertiLean.CompCert.V318.Concrete.Runtime.keptArguments_false typed] at member
    exact nomatch member)) type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/-- The last index `PointedClosureRelation program runtime callee.directContext` of the generated
callee `calleeE` over `programE` and `runtimeE`. -/
def pointedIndex (programE runtimeE calleeE : Expr) : Expr :=
  mkApp3 (mkConst ``PointedClosureRelation) programE runtimeE
    (mkApp3 (mkConst ``JoinedCallee.directContext) programE runtimeE
      (mkApp3 (mkConst ``GeneratedCallee.toJoinedCallee) programE runtimeE calleeE))

/-- The last index of the certificate of the generated callee `calleeE`: `pointedIndex` when
`pointed`, the default `afterDefault ``ClosureCasesReady` otherwise. -/
def lastIndex (pointed : Bool) (programE runtimeE calleeE : Expr) : MetaM Expr :=
  if pointed then pure (pointedIndex programE runtimeE calleeE)
  else afterDefault ``ClosureCasesReady

/-- The certificate `proof`, built at the default last index, at the last index `after`: every
occurrence of the default index replaced. -/
def reindex (after proof : Expr) : MetaM Expr := do
  let defaults := #[← ownedAfterDefault, ← afterDefault ``ClosureCasesReady,
    ← afterDefault ``ClosureCasesReadyOn 1]
  return proof.replace fun sub => if defaults.any (· == sub) then some after else none

/-- The premise `bodyReady` of the owned-calls claim split into the closed calls as
`ClosureOwnedCallsRefine`, at the pointed claim also as `ClosureOwnedCallsRefineAt`, and the
certificate of the body. -/
def splitBodyReady (pointed : Bool) (claim bodyReady : Expr) :
    MetaM (Expr × Option Expr × Expr) := do
  let .forallE _ refines body _ := bodyReady
    | throwError "counted: unexpected statement of {claim}"
  let (refinesAt?, body) ← if pointed then
      match body with
      | .forallE _ refinesAt body _ =>
        if body.hasLooseBVars then throwError "counted: unexpected statement of {claim}"
        pure (some refinesAt, body)
      | _ => throwError "counted: unexpected statement of {claim}"
    else pure (none, body)
  if refinesAt?.any (·.hasLooseBVars) || body.hasLooseBVars then
    throwError "counted: unexpected statement of {claim}"
  return (refines, refinesAt?, body)

/-- The owned-calls claim: `headerEntryClosureOwnedCallsRefinesAt` when `pointed`,
`headerEntryClosureOwnedCallsRefines` otherwise. -/
def ownedCallsHead (pointed : Bool) : Name :=
  if pointed then ``Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefinesAt
  else ``Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines

/-- `ClosureOwnedBodyReady.ofCheckCallAt` when `pointed`, `ClosureOwnedBodyReady.ofCheckCall`
otherwise. -/
def ofCheckCallHead (pointed : Bool) : Name :=
  if pointed then ``ClosureOwnedBodyReady.ofCheckCallAt else ``ClosureOwnedBodyReady.ofCheckCall

/-- The theorems `ClosureCasesReadyWith.owned`, `objectCases`, `decrementShared`, `apply`,
`applyCases`, `increment`, `decrementOwned`, `projection` and `decrementOwnedKnown`: each is stated
at the default last index and proved by one constructor of `ClosureCasesReadyOn`, generic in the
last index, at fixed arguments. -/
def casesWrappers : Array Name :=
  #[``ClosureCasesReadyWith.owned, ``ClosureCasesReadyWith.objectCases,
    ``ClosureCasesReadyWith.decrementShared, ``ClosureCasesReadyWith.apply,
    ``ClosureCasesReadyWith.applyCases, ``ClosureCasesReadyWith.increment,
    ``ClosureCasesReadyWith.decrementOwned, ``ClosureCasesReadyWith.projection,
    ``ClosureCasesReadyWith.decrementOwnedKnown]

/-- The term `proof` with every full application of a theorem of `casesWrappers` replaced by the
body of that theorem at its arguments (one delta and beta step each, inside out): the constructor
of `ClosureCasesReadyOn` that proves it, in which the default last index is an argument. -/
partial def unfoldCases (env : Environment) (proof : Expr) : Expr :=
  proof.replace fun sub =>
    match sub.getAppFn with
    | .const name levels =>
      if casesWrappers.contains name then
        match env.find? name with
        | some (.thmInfo info) =>
          let value := info.value.instantiateLevelParams info.levelParams levels
          let arguments := sub.getAppArgs
          if arguments.size == value.getNumHeadLambdas then
            some (value.beta (arguments.map (unfoldCases env)))
          else none
        | _ => none
      else none
    | _ => none

/-- The certificate `proof` of a body of `ClosureCasesReadyOn`, built at the default last index
from the constructors of `ClosureCasesReadyOn` and the theorems of `casesWrappers`, at the last
index `after`: each of those theorems replaced by its constructor (`unfoldCases`), then every
occurrence of the default index (`reindex`). The kernel checks the result. -/
def casesAt (after proof : Expr) : MetaM Expr := do
  reindex after (unfoldCases (← getEnv) proof)

/-- `ClosureCasesReadyWith … applies … code` of the certificate `proof` of `ClosureOwnedBodyReady`
at the section parameters `parameters` and the indices `indices` (owned, borrowed, tagged, shared,
code): `ClosureCasesReadyWith.owned` at the default last index, or when `pointed`
`ClosureCasesReadyOn.owned` at the last index `after` (no kinded local, no tail, no spine, no
contract function) of `proof` at `after` (`reindex`). When `cases`, `proof` is the certificate of a
`cases` block, `ClosureCasesReadyWith.objectCases`, itself, or when `pointed` the same at `after`
(`casesAt`). When `contracts?` is some (and not `cases`), `ClosureCasesReadyOn.owned` at the
contract functions `contracts` and the default last index, of `proof` at the Nat call map
`contracts` (`ClosureOwnedBodyReady.anyNats`, or `proof` itself when it is already at that map,
`atContracts`). -/
def casesOwned (pointed cases : Bool) (parameters : Array Expr) (applies : Expr)
    (indices : Array Expr) (after proof : Expr) (contracts? : Option Expr := none)
    (atContracts : Bool := false) : MetaM Expr := do
  if cases then return ← if pointed then casesAt after proof else pure proof
  let spines ← mkAppM ``Prod #[mkConst ``FVarId, mkApp (mkConst ``List [0]) (mkConst ``Nat)]
  if let some contracts := contracts? then
    return mkAppN (mkConst ``ClosureCasesReadyOn.owned) (parameters ++
      #[applies, ← mkListLit (mkConst ``FVarId) [], mkConst ``Bool.false, ← mkListLit spines [],
        contracts, mkConst ``Bool.false, after] ++ indices ++
      #[← if atContracts then pure proof
          else mkAppM ``ClosureOwnedBodyReady.anyNats #[contracts, proof],
        ← mkEqRefl (mkConst ``Bool.false)])
  unless pointed do
    return mkAppN (mkConst ``ClosureCasesReadyWith.owned) (parameters.push applies ++
      indices.push proof)
  return mkAppN (mkConst ``ClosureCasesReadyOn.owned) (parameters ++
    #[applies, ← mkListLit (mkConst ``FVarId) [], mkConst ``Bool.false, ← mkListLit spines [],
      mkLambda `_ .default (mkConst ``Name)
        (mkApp (mkConst ``Option.none [0]) (mkConst ``Clight.Function)), mkConst ``Bool.false, after] ++ indices ++
      #[← reindex after proof, ← mkEqRefl (mkConst ``Bool.false)])

/-- Runs `k` with a local `refinesAt` of type `type` when it is some, with none otherwise. -/
def withRefinesAt {β : Type} (type? : Option Expr) (k : Option Expr → Term.TermElabM β) :
    Term.TermElabM β :=
  match type? with
  | some type => withLocalDeclD `refinesAt type fun refinesAt => k (some refinesAt)
  | none => k none

/-- The arguments of `ClosureOwnedBodyReady.ofCheckCall` after the section parameters
(`values`), as those of `ClosureOwnedBodyReady.ofCheckCallAt` when `refinesAt?` is some: the
last index `after` after the borrowed locals, `refinesAt` after `refines` and `callerBase` (by
`reflexive`) after `baseContext_eq`. -/
def pointedValues {β : Type} (after : β) (refinesAt? : Option β) (reflexive : β)
    (values : Array β) : Array β :=
  match refinesAt? with
  | some refinesAt =>
    (values.extract 0 10).push after ++ (values.extract 10 13).push refinesAt ++
      (values.extract 13 18).push reflexive ++ values.extract 18 values.size
  | none => values

/-- The last index `fun callee => PointedClosureRelation program runtime callee.directContext` of
the callees of `ClosureOwnedBodyReady.ofCheckCallAt`, over `programE` and `runtimeE`. -/
def pointedAfter (programE runtimeE : Expr) : MetaM Expr :=
  withLocalDeclD `callee (mkApp2 (mkConst ``GeneratedCallee) programE runtimeE) fun callee =>
    mkLambdaFVars #[callee] (pointedIndex programE runtimeE callee)

/-- The proof of `1 + room < 2 ^ 31` at the room argument `room?` of a claim
(`ClosureEntryReached.room_fits`, which the kernel decides), when it is a numeral below
`2 ^ 31 - 1`; `none` otherwise. -/
def roomFits? (room? : Option Expr) : Option Expr := do
  let room ← room?
  let value ← room.nat?
  guard (value + 1 < 2 ^ 31)
  pure (mkApp2 (mkConst ``ClosureEntryReached.room_fits) room
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)))

/-- The proof `fun param => rfl` of `∀ param, keep param = false` when the selector `keep` of a
claim is the one of no parameter, `fun param => List.elem param.fvarId.name []` (the selector
`keepE` of the counted route at no kept name); `none` otherwise. -/
def keepsNone? (keep? : Option Expr) : Option Expr := do
  let .lam name type body info ← keep? | none
  guard (body.isAppOfArity ``List.elem 4 && body.appArg!.isAppOfArity ``List.nil 1)
  pure (.lam name type
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)) info)

/-- The claim at reached memories of an initial closure claim
(`ModuleEntryClosureOwnedReachedRefines`, `ModuleEntryClosureCountedReachedRefines`,
`ModuleEntryClosureSpinesReachedRefines`) and its proof from a proof of the initial claim
(`….reachedRefines`, the owned and spine forms with the bound of the room, `roomFits?`); for the
owned and spine forms whose selector `keep` keeps no parameter (`keepsNone?`), the claim without
`ArgumentsReady` at reached memories (`….unkept`: `ModuleEntryClosureOwnedUnkeptRefines`,
`ModuleEntryClosureSpinesUnkeptRefines`), and for the others the claim that adds the run at kept
arguments held as roots by emitted allocations (`….rootsRefines`:
`ModuleEntryClosureOwnedRootsRefines`, `ModuleEntryClosureSpinesRootsRefines`); the claim with
contract calls at reached memories of a claim with contract calls, by
`ModuleEntryClosureContractsRefines.reachedRefines` with the bound of the room, with the run at
kept arguments laid out from the initial memory (`ModuleEntryClosureContractsLayoutRefines`, by
`ModuleEntryClosureContractsReachedRefines.layoutRefines`); any other claim, or an owned, spine or contract claim whose room is not a numeral
below `2 ^ 31 - 1`, and its proof unchanged. -/
def reachedClaim (claim : Expr) (proof : Expr → Expr) : Expr × (Expr → Expr) :=
  let arguments := claim.getAppArgs
  let wrap (reached strengthen : Name) (extra : Array Expr) : Expr × (Expr → Expr) :=
    (mkAppN (mkConst reached) arguments, fun p =>
      mkAppN (mkConst strengthen) (arguments.push (proof p) ++ extra))
  -- At no kept parameter, the claim without `ArgumentsReady` and its proof by `….unkept`;
  -- otherwise the claim at kept arguments held as roots and its proof by `….rootsRefines`.
  let unkept (reached : Expr × (Expr → Expr)) (head weaken roots strengthen : Name) :
      Expr × (Expr → Expr) :=
    match keepsNone? arguments[9]? with
    | some unselected => (mkAppN (mkConst head) arguments, fun p =>
        mkAppN (mkConst weaken) (arguments ++ #[reached.2 p, unselected]))
    | none => (mkAppN (mkConst roots) arguments, fun p =>
        mkAppN (mkConst strengthen) (arguments.push (reached.2 p)))
  match claim.getAppFn.constName? with
  | some ``ModuleEntryClosureOwnedInitialRefines =>
    match roomFits? arguments[12]? with
    | some fits =>
      unkept (wrap ``ModuleEntryClosureOwnedReachedRefines
          ``ModuleEntryClosureOwnedInitialRefines.reachedRefines #[fits])
        ``ModuleEntryClosureOwnedUnkeptRefines ``ModuleEntryClosureOwnedReachedRefines.unkept
        ``ModuleEntryClosureOwnedRootsRefines ``ModuleEntryClosureOwnedReachedRefines.rootsRefines
    | none => (claim, proof)
  | some ``ModuleEntryClosureCountedInitialRefines =>
    wrap ``ModuleEntryClosureCountedReachedRefines
      ``ModuleEntryClosureCountedInitialRefines.reachedRefines #[]
  | some ``ModuleEntryClosureSpinesInitialRefines =>
    match roomFits? arguments[13]? with
    | some fits =>
      unkept (wrap ``ModuleEntryClosureSpinesReachedRefines
          ``ModuleEntryClosureSpinesInitialRefines.reachedRefines #[fits])
        ``ModuleEntryClosureSpinesUnkeptRefines ``ModuleEntryClosureSpinesReachedRefines.unkept
        ``ModuleEntryClosureSpinesRootsRefines ``ModuleEntryClosureSpinesReachedRefines.rootsRefines
    | none => (claim, proof)
  | some ``ModuleEntryClosureContractsRefines =>
    match roomFits? arguments[13]? with
    | some fits =>
      let reached := wrap ``ModuleEntryClosureContractsReachedRefines
        ``ModuleEntryClosureContractsRefines.reachedRefines #[fits]
      (mkAppN (mkConst ``ModuleEntryClosureContractsLayoutRefines) arguments, fun p =>
        mkAppN (mkConst ``ModuleEntryClosureContractsReachedRefines.layoutRefines)
          (arguments.push (reached.2 p)))
    | none => (claim, proof)
  | _ => (claim, proof)

/-- The claim `conclusion` and the map of its proofs: when `pointed`, at the arguments of
`conclusion` (an application of `ModuleEntryClosureOwnedRefinesAt`, of
`ModuleEntryClosureSpinesRefinesTo` at no spine, read as the former by
`ModuleEntryClosureSpinesRefinesTo.owned`, or of `ModuleEntryClosureCountedRefinesAt`),
`ModuleEntryClosureOwnedInitialRefines` by
`ModuleEntryClosureOwnedRefinesAt.initial`, or `ModuleEntryClosureCountedInitialRefines` by
`ModuleEntryClosureCountedRefinesAt.initial`, at the initial world of the input `inputE`:
`Closing.Input.emptyInitialWorld_header` when `inline?` is the proof that the input is evaluated
with the inline-closure header, `Closing.Input.emptyInitialWorld` otherwise; at
`ModuleEntryClosureSpinesRefinesTo` with spines, `ModuleEntryClosureSpinesInitialRefines`, the
proof paired with `ClosureHeapInitial.of_world` at that world; each of the three then stated at
reached memories (`reachedClaim`); otherwise, when not `pointed`, `reachedClaim` of `conclusion`
and the identity (the claim with contract calls at reached memories), else `conclusion` and the
identity. -/
def initialClaim {α : Type} (pointed : Bool) (inputE : Expr) (inline? : Option (Name × α))
    (conclusion : Expr) : Expr × (Expr → Expr) :=
  if !pointed then reachedClaim conclusion id else
  let world := match inline? with
    | some (inline, _) =>
      mkApp2 (mkConst ``Closing.Input.emptyInitialWorld_header) inputE (mkConst inline)
    | none => mkApp (mkConst ``Closing.Input.emptyInitialWorld) inputE
  -- At no spine, `ModuleEntryClosureSpinesRefinesTo … []` read as
  -- `ModuleEntryClosureOwnedRefinesAt` (`ModuleEntryClosureSpinesRefinesTo.owned`).
  let spinesArguments := conclusion.getAppArgs
  let (conclusion, owned) :=
    if conclusion.isAppOfArity ``ModuleEntryClosureSpinesRefinesTo 16 &&
        spinesArguments[12]!.isAppOf ``List.nil then
      let arguments := spinesArguments.extract 0 12 ++ spinesArguments.extract 13 16
      (mkAppN (mkConst ``ModuleEntryClosureOwnedRefinesAt) arguments, fun proof =>
        mkAppN (mkConst ``ModuleEntryClosureSpinesRefinesTo.owned) (arguments.push proof))
    else (conclusion, id)
  if conclusion.isAppOfArity ``ModuleEntryClosureSpinesRefinesTo 16 then
    let arguments := conclusion.getAppArgs
    let (program, ids, code) := (arguments[0]!, arguments[2]!, arguments[8]!)
    reachedClaim (mkAppN (mkConst ``ModuleEntryClosureSpinesInitialRefines) arguments) fun proof =>
      mkApp4 (mkConst ``And.intro) (mkApp3 (mkConst ``ClosureHeapInitial) program ids code)
        conclusion (mkApp4 (mkConst ``ClosureHeapInitial.of_world) program world ids code) proof
  else
  let (claim, initial) := if conclusion.isAppOf ``ModuleEntryClosureCountedRefinesAt then
      (``ModuleEntryClosureCountedInitialRefines, ``ModuleEntryClosureCountedRefinesAt.initial)
    else (``ModuleEntryClosureOwnedInitialRefines, ``ModuleEntryClosureOwnedRefinesAt.initial)
  let arguments := conclusion.getAppArgs
  reachedClaim (mkAppN (mkConst claim) arguments) fun proof =>
    mkAppN (mkConst initial) (arguments ++ #[world, owned proof])

/-- Whether a body with no owned call (`ownedCalls`) is certified at the pointed closure relation:
a body with an owned head (`owned`) or a closure application in front of its `cases` part
(`applyCases`), no call of a callee that applies closures (`calls`), at the inline-closure header
(`header`), with or without partial applications, spine positions and a head `cases` block or a
head tree of them, with its certificate at the pointed last index of its callee (`casesOwned`,
`casesAt`) and the claim `headerEntryClosureOwnedPapRefinesAt` (`ownedPapHead`) or, with spines
or `applyCases`, `headerEntryClosureSpinesPapRefinesTo` (`spinesPapHead`); a body of the line route (no owned head),
whose certificate `ClosureBodyReady` and those of its callees have no last index, with the claim
`entryClosureRefinesAt` (`lineRoute`) or, with calls, `entryClosureCalleesRefinesAt`
(`calleesHead`). -/
def pointedBody (owned applyCases calls ownedCalls header : Bool) : Bool :=
  !ownedCalls && (!owned && !applyCases || !calls && header)

/-- The claim of a body of the line route that calls callees whose bodies apply closures:
`entryClosureCalleesRefinesAt` when `pointed`, `entryClosureCalleesRefines` otherwise. -/
def calleesHead (pointed : Bool) : Name :=
  if pointed then ``Closing.Input.CalleeEntryReady.entryClosureCalleesRefinesAt
  else ``Closing.Input.CalleeEntryReady.entryClosureCalleesRefines

/-- The fact `ClosureBodyReady …` of a callee among `others` (the end `rest` of its premise
`closureCallees`) from its body theorem `ready`: `ready` itself when `pointed` (the claim
`entryClosureCalleesRefinesAt`, whose callee facts end in the certificate); otherwise `rest` is
`ClosureBodyReady … ∧ pointers` of the partially applied functions, none here, and the proof
is the pair of `ready` and `noPaps`. -/
def calleeReady (pointed : Bool) (rest ready : Expr) (noPaps : Expr → Term.TermElabM Expr) :
    Term.TermElabM Expr := do
  if pointed then return ready
  let some (readyType, pointersType) := rest.and?
    | throwError "counted: unexpected callee statement {rest}"
  return mkApp4 (mkConst ``And.intro) readyType pointersType ready (← noPaps pointersType)

/-- The claim of a body of the line route, at the input, its line facts `readyE`, their entry
facts `entryE` and body facts `bodyE`, the program arguments `claimAt` (program, `SameInput`, base
runtime, projection identifiers, links, linked, members, globals) and the partially applied
functions `papsE`: `Closing.Input.CalleeEntryReady.entryClosureRefinesAt` when `pointed`, else
`Closing.Input.CalleeEntryReady.entryClosurePapRefines` when `papsSome`, else
`Closing.Input.LineCalleeReady.entryClosureCountedRefines`. -/
def lineRoute (pointed papsSome : Bool) (inputE readyE entryE bodyE : Expr) (claimAt : Array Expr)
    (papsE : Expr) : Expr × Array Expr :=
  if pointed || papsSome then
    (mkConst (if pointed then ``Closing.Input.CalleeEntryReady.entryClosureRefinesAt
      else ``Closing.Input.CalleeEntryReady.entryClosurePapRefines),
      #[inputE, entryE, bodyE] ++ claimAt ++ #[papsE])
  else (mkConst ``Closing.Input.LineCalleeReady.entryClosureCountedRefines,
    #[inputE, readyE] ++ claimAt)

/-- The claim of a body with an owned head and no call at the pointed closure relation, or with
partial applications: `headerEntryClosureOwnedPapRefinesAt` when `pointed`,
`headerEntryClosureOwnedPapRefines` otherwise. -/
def ownedPapHead (pointed : Bool) : Name :=
  if pointed then ``Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefinesAt
  else ``Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines

/-- The claim of a body at the pointed closure relation with an owned head or a closure
application in front of its `cases` part, no call and spine positions or `applies`:
`headerEntryClosureSpinesPapRefinesTo` at the arguments `owned` of `ownedPapHead`, then the
spines `spines`, `applies` and `untagged`. -/
def spinesPapHead (owned : Array Expr) (spines : Expr) (applies : Bool) (untagged : Expr) :
    Expr × Array Expr :=
  (mkConst ``Closing.Input.CalleeEntryReady.headerEntryClosureSpinesPapRefinesTo,
    owned ++ #[spines, toExpr applies, untagged])

/-- The claim of a body with an owned head, no call and no partial application off the pointed
closure relation, or with a closure application in front of its `cases` part, at the arguments
`head` (input, line facts, header, links, members, globals, `keep`, `tagged`, `shared`) and `tail`
(room, `closures`, `sharedClosures`): `headerEntryClosureSpinesRefines` at the spines `spines`
between them and at `applies` and `untagged` after them. -/
def casesClaim (head tail : Array Expr) (spines : Expr) (applies : Bool) (untagged : Expr) :
    Expr × Array Expr :=
  (mkConst ``Closing.Input.LineCalleeReady.headerEntryClosureSpinesRefines,
    head ++ #[spines] ++ tail ++ #[toExpr applies, untagged])

end CertiLean.Tactic.Certify.Counted
