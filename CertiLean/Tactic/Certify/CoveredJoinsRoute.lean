/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.CallRoute
import CertiLean.Tactic.Certify.CoveredRoute
import CertiLean.Tactic.Certify.Verdict.JoinShaped
import CertiLean.EndToEnd.Closing.CoveredJoinsEntry
import CertiLean.EndToEnd.Closing.CoveredScalarJoinsEntry
import CertiLean.EndToEnd.Closing.CoveredJoinsMembers

/-!
# The covered route with reset blocks

A body of the line route with join points (`Closing.Input.JoinLineCalleeReady`) whose object `cases`
on parameters may declare the reset blocks of Lean's `expandResetReuse` and that passes
`checkCoveredJoins` is certified by `Closing.Input.coveredJoinsMembersRefines` when the other
definitions it reaches are the members of its module (`Module.members?`) and candidates of the
covered route (`CoveredRoute.candidate`, at the costs `CoveredRoute.costs?`; `members?`), and
otherwise by `Closing.Input.coveredJoinsEntryRefines`, which takes no call: the claim
`CoveredJoinsEntryRefines` at the inline-closure header, at the layouts of all the constructors of
the inductive types of the parameters that its `cases` are on (the claims of the join route,
`JoinShaped.claims?`), or, with no such `cases`, of the parameters whose fields it reads before a
reset block of them (`resetClaims`), and at a cost, the least budget of increments at which the
check accepts the body. A body that `checkCoveredJoins` rejects at every budget and that passes
`checkScalarJoinsWith … true`, which takes scalar field reads before its join points and its reset
blocks, whose reset blocks may hold boxed scalar `let`s (such as nullary constructors) and
releases, is certified by `Closing.Input.coveredScalarJoinsEntryRefinesWith`, or with other members
by `Closing.Input.coveredScalarJoinsMembersRefinesWith`: the claim
`CoveredScalarJoinsEntryRefines`, which states its call once the world of the boundary relates the
scalar fields of the source heap to the placed memory (`ScalarHeapReady`), a claim at level 1
under that premise at the entry. The theorems hold for every program; the route decides
one declaration by three kernel evaluations (`Closing.Input.joinLineCalleeCheck`,
`checkCoveredJoins` or `checkScalarJoinsWith`, and the test that no modeled extern takes the name),
and with members one more per other member (its line readiness and `checkCoveredBody`).

With the field claims of the join route (`JoinFields.candidate?`) and no claim on a parameter, the
check is `checkCoveredJoinsOn` at their field layouts (`fieldLayoutsOf`): the positions of each
parameter out of whose fields the body reads the discriminant of an object `cases`, with the
layouts of all the constructors of its inductive type, and the claim takes them too.

* `context?`: the emitter context of a declaration of a recording, `Closing.Input.directContext`
  of its inputs;
* `layoutsOf` and `layoutsOfE`: the layouts of the claimed parameters, and that function as a
  term whose comparisons are `FVarId.bytesBEq`; `fieldLayoutsOf` and `fieldLayoutsOfE`: the same
  for the field layouts of the field claims of the join route;
* `members?` and `memberCall`: the other members of the module and the call check of the budget
  search at them;
* `Budget`, `budgetWith?`, `budget?`, `scalarBudgetWith?`, `scalarBudget?` and `candidate?`: the
  least budget at which the check accepts the body of a candidate of the join route, and whether
  the check is `checkScalarJoinsWith … true`, run before the kernel steps;
* `readsBeforeReset`, `resetReads`, `resetClaims` and `resetCandidate?`: the parameters whose
  fields a body reads before a reset block of them, their claims at the types of the parameters of
  the mono phase, and the bodies with no join point that the check accepts at them;
* `premise`, `fieldsPremise` and `scalarPremise`: the premises of the claims, as the report states
  them;
* `membersTerms` and `membersRefines`: the claim at a module of several members;
* `certify`: the input, `f.certified.inline_closure`, `f.certified.ready`, `f.certified.layouts`,
  `f.certified.fieldLayouts` (with field claims) and `f.certified.refines` of the route, or the
  rejection of the decision extended by the reason.

It is meta code and states no theorem itself.
-/

namespace CertiLean.Tactic.Certify.CoveredJoinsRoute

open Lean Meta
open Lean.Elab
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

/-- The emitter context of the declaration `declaration` of the recording `recording` when its
function table resolves: the context `Closing.Input.directContext` of an input of the recording
with that declaration. -/
def context? (recording : Recording) (declaration : Decl .impure) : Option Direct.Context :=
  match resolved : Resolve.resolveFunctionTable recording.emitEnvironment
      recording.internalized.declarations recording.otherModuleDeclarations with
  | .error _ => none
  | .ok functions => some (FunctionContext.forDeclaration
      ((recording.functionSection functions resolved).context recording.runtime) declaration)

/-- The layouts of the claimed locals of `claims` (the constructors of the inductive type of
each, in order), the first claim of a local first; none for another local. -/
def layoutsOf (claims : List (FVarId × Name × List CtorInfo)) (localId : FVarId) :
    Option (List ConstructorLayout) :=
  (claims.find? (·.1 == localId)).map fun (_, _, constructors) =>
    constructors.map fun info => ⟨info.cidx, info.size, info.usize, info.ssize⟩

/-- `layoutsOf claims` as a term: `fun localId => cond (localId == x₁) (some l₁) (… none)`, with
the layouts of `Module.layoutsE` and the comparisons of `FVarId.bytesBEq`, which is the default
`BEq FVarId` (`FVarId.bytesBEq_eq`) and which the kernel evaluates on the bytes of the names. -/
def layoutsOfE (claims : List (FVarId × Name × List CtorInfo)) : MetaM Expr :=
  withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
    let layoutsType := mkApp (mkConst ``List [.zero]) (mkConst ``ConstructorLayout)
    let mut value := mkApp (mkConst ``Option.none [.zero]) layoutsType
    for (localId', _, constructors) in claims.reverse do
      let test ← mkAppOptM ``BEq.beq #[mkConst ``FVarId, mkConst ``Utf8.FVarId.bytesBEq, localId,
        mkApp (mkConst ``FVarId.mk) (toExpr localId'.name)]
      value ← mkAppM ``cond
        #[test, mkApp2 (mkConst ``Option.some [.zero]) layoutsType
          (← Module.layoutsE constructors), value]
    mkLambdaFVars #[localId] value

/-- The field layouts of the field claims `fields` of the join route (`JoinFields.candidate?`): the
positions of the fields shape (`ObjectShape.fields`) of a local, the first such claim of a local
first; none for another local. -/
def fieldLayoutsOf (fields : List (FVarId × ObjectShape)) (localId : FVarId) :
    Option (List (Nat × List ConstructorLayout)) :=
  fields.findSome? fun
    | (other, .fields positions) => if other == localId then some positions else none
    | _ => none

/-- `fieldLayoutsOf fields` as a term, as `layoutsOfE` builds `layoutsOf`: `fun localId => cond
(localId == x₁) (some p₁) (… none)` over the fields shapes of `fields`, with the positions of
`ContractShaped.objectShapeE` and the comparisons of `FVarId.bytesBEq`; `fun _ => none` when
`fields` has no fields shape. -/
def fieldLayoutsOfE (fields : List (FVarId × ObjectShape)) : MetaM Expr :=
  withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
    let positionsType := mkApp (mkConst ``List [.zero]) (mkApp2 (mkConst ``Prod [.zero, .zero])
      (mkConst ``Nat) (mkApp (mkConst ``List [.zero]) (mkConst ``ConstructorLayout)))
    let mut value := mkApp (mkConst ``Option.none [.zero]) positionsType
    for (localId', shape) in fields.reverse do
      let .fields _ := shape | continue
      let test ← mkAppOptM ``BEq.beq #[mkConst ``FVarId, mkConst ``Utf8.FVarId.bytesBEq, localId,
        mkApp (mkConst ``FVarId.mk) (toExpr localId'.name)]
      value ← mkAppM ``cond
        #[test, mkApp2 (mkConst ``Option.some [.zero]) positionsType
          (← ContractShaped.objectShapeE shape).appArg!, value]
    mkLambdaFVars #[localId] value

/-- The fuel of the check on `code`, one more than its number of nodes. -/
def fuel (code : Code .impure) : Nat :=
  code.size + 1

/-- The least budget `b` at most `most` at which `checkCoveredJoins` accepts the body `code` of
`declaration` in the emitter context `context`, with the call check `call`, the layouts of
`claims` (`layoutsOf`) and the field layouts of `fields` (`fieldLayoutsOf`, the check
`checkCoveredJoinsOn` at `resetCalls = true` and `whole = true`), at the parameters and the owned
parameters of the declaration, no selected arm and the fuel `fuel code`; `none` when there is
none. -/
def budgetWith? (context : Direct.Context) (declaration : Decl .impure) (code : Code .impure)
    (claims : List (FVarId × Name × List CtorInfo)) (fields : List (FVarId × ObjectShape))
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (most : Nat) : Option Nat :=
  let parameters := declaration.params.toList
  let shaped := parameters.map (·.fvarId)
  let owned := CertiLean.Runtime.ownedArguments (parameters.map (·.borrow)) shaped
  (List.range (most + 1)).find? fun budget =>
    checkCoveredJoinsOn context call true true budget shaped (layoutsOf claims)
      (fieldLayoutsOf fields) owned [] (fuel code) code

/-- `budgetWith?` with the call check that accepts no call, at most the number of nodes of
`code`. -/
def budget? (context : Direct.Context) (declaration : Decl .impure) (code : Code .impure)
    (claims : List (FVarId × Name × List CtorInfo)) (fields : List (FVarId × ObjectShape)) :
    Option Nat :=
  budgetWith? context declaration code claims fields (fun _ _ => none) code.size

/-- The least budget `b` at most `most` at which `checkScalarJoinsWith` at `resetCalls = true`
accepts the body `code` of `declaration` in the emitter context `context` (its reset blocks may
hold boxed scalar `let`s and releases), with the call check `call`, the layouts of `claims`
(`layoutsOf`), at the parameters and the owned parameters of the declaration, no selected arm and
the fuel `fuel code`; `none` when there is none. -/
def scalarBudgetWith? (context : Direct.Context) (declaration : Decl .impure)
    (code : Code .impure) (claims : List (FVarId × Name × List CtorInfo))
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (most : Nat) : Option Nat :=
  let parameters := declaration.params.toList
  let shaped := parameters.map (·.fvarId)
  let owned := CertiLean.Runtime.ownedArguments (parameters.map (·.borrow)) shaped
  (List.range (most + 1)).find? fun budget =>
    checkScalarJoinsWith context call true budget shaped (layoutsOf claims) owned [] (fuel code)
      code

/-- `scalarBudgetWith?` with the call check that accepts no call, at most the number of nodes of
`code`. -/
def scalarBudget? (context : Direct.Context) (declaration : Decl .impure) (code : Code .impure)
    (claims : List (FVarId × Name × List CtorInfo)) : Option Nat :=
  scalarBudgetWith? context declaration code claims (fun _ _ => none) code.size

/-- The budget of the route for a body: the least budget at which its check accepts it, and
whether that check is `checkScalarJoinsWith … true`. -/
structure Budget where
  /-- The least budget of increments at which the check accepts the body. -/
  cost : Nat
  /-- Whether the check is `checkScalarJoinsWith … true` (`scalarBudgetWith?`), for a body that
  `checkCoveredJoins` rejects at every budget: its claim is then
  `CoveredScalarJoinsEntryRefines`, under the premise `ScalarHeapReady` at the entry. -/
  scalar : Bool
  /-- The field claims of the join route (`JoinFields.candidate?`) at whose field layouts
  (`fieldLayoutsOf`) the check accepts the body; none when it is `checkScalarJoins`. -/
  fields : List (FVarId × ObjectShape) := []

/-- The other members of the module of the definition `index` of `evaluation`
(`Module.members?`, in its order), their declarations, their names and impure bodies, and their
costs (`CoveredRoute.costs?`), when `index` reaches other definitions and their bodies are a
candidate of the covered route (`CoveredRoute.candidate`, calls of the other members only);
`none` otherwise. -/
def members? (evaluation : Evaluation) (index : Nat) :
    Option (List Nat × List (Decl .impure) × List (Name × Code .impure) × (Name → Nat)) := do
  let _ :: others ← Module.members? evaluation index | none
  let declarations ← others.mapM fun i => (·.declaration) <$> evaluation.definitions[i]?
  let bodies ← declarations.mapM fun declaration => match declaration.value with
    | .code code => some (declaration.name, code)
    | .extern _ => none
  guard (CoveredRoute.candidate bodies)
  return (others, declarations, bodies, ← CoveredRoute.costs? bodies)

/-- The call check of the budget search at the members `members` of the module, in the emitter
context `context`, at the costs `costs`: a `let` of a full application of a member on locals that
is not a tail call gives the borrow flags of the member's parameters, the locals and the member's
cost. `BodyModule.coveredCallAt`, which the kernel evaluates, also checks the call against the
call table, so the kernel may reject a budget that the search finds. -/
def memberCall (context : Direct.Context) (members : List (Decl .impure)) (costs : Name → Nat)
    (declaration : LetDecl .impure) (next : Code .impure) :
    Option (List Bool × List FVarId × Nat) :=
  match declaration.value with
  | .fap name arguments => do
      let member ← members.find? (·.name == name)
      let ids ← OwnedLocals.ofArguments arguments.toList
      if Direct.isTailCall context (.let declaration next) then none
      else some (member.params.toList.map (·.borrow), ids, costs name)
  | _ => none

/-- The budget of the route for the definition `f` of the evaluation `compiled?` under
`Config.lp64`, a candidate of the join route with the claims `claims` (`JoinShaped.candidate?`) and
the field claims `fields`, in the emitter context of its declaration in `recording` (`context?`):
when it reaches other definitions that are candidates of the covered route (`members?`), the least
budget at their call check (`memberCall`), at most the number of nodes times one more than the
largest cost of a member, of `budgetWith?` and, when it finds none, of `scalarBudgetWith?`
(`scalar` holds, with no field claim); else `budget?`, and when it finds none, `scalarBudget?`
(`scalar` holds, with no field claim). `none` when the check accepts its body at no budget. -/
def candidate? (recording : Recording) (compiled? : Option (Except Evaluation.Error Evaluation))
    (f : Name) (claims : List (FVarId × Name × List CtorInfo))
    (fields : List (FVarId × ObjectShape) := []) : Option Budget := do
  let .ok evaluation ← compiled? | none
  let index ← evaluation.definitions.findIdx? (·.declaration.name == f)
  let definition ← evaluation.definitions[index]?
  let .code code := definition.declaration.value | none
  let context ← context? recording definition.declaration
  match members? evaluation index with
  | none =>
    ((budget? context definition.declaration code claims fields).map
        ({ cost := ·, scalar := false, fields })) <|>
      (scalarBudget? context definition.declaration code claims).map ({ cost := ·, scalar := true })
  | some (_, declarations, _, costs) =>
    let call := memberCall context declarations costs
    let most := code.size * (1 + (declarations.map (costs ·.name)).foldl max 0)
    ((budgetWith? context definition.declaration code claims fields call most).map
      ({ cost := ·, scalar := false, fields })) <|>
      (scalarBudgetWith? context definition.declaration code claims call most).map
        ({ cost := ·, scalar := true })

/-- Whether `code` reads fields of `x` and then declares a reset block of `x`: one or more
`let y := x.i` and scalar field reads `let y := sproj[n, k] z` and then a join point whose
continuation is the `isShared x` switch of `Source.Ownership.resetSwitchOf?` at `fuel`, the shape
that `checkCoveredJoins` takes after the first field read of a local with layouts when it has no
scalar field read, and `checkScalarJoinsWith` otherwise. -/
def readsBeforeReset (fuel : Nat) (x : FVarId) : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .oproj _ objectId => objectId == x
        | .sproj _ _ _ => true
        | _ => false) &&
        (match next with
          | .jp decl rest => (Source.Ownership.resetSwitchOf? fuel decl rest).any (·.origin == x)
          | _ => readsBeforeReset fuel x next)
  | _ => false

/-- The locals whose fields `code` reads before a reset block of them (`readsBeforeReset` at
`fuel`, from a field read or a scalar field read of the local), through the `let`s, increments,
decrements and stores of `code`, the arms of its `cases` and the bodies and continuations of its
join points, in the order of the body. -/
partial def resetReads (fuel : Nat) : Code .impure → List FVarId
  | .let declaration next =>
      (match declaration.value with
        | .oproj _ x | .sproj _ _ x =>
            if readsBeforeReset fuel x (.let declaration next) then [x] else []
        | _ => []) ++ resetReads fuel next
  | .jp decl next => resetReads fuel decl.value ++ resetReads fuel next
  | .cases cases => cases.alts.toList.flatMap (resetReads fuel ·.getCode)
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .oset _ _ _ next _ | .uset _ _ _ next _
  | .sset _ _ _ _ _ next _ | .setTag _ _ next _ | .del _ next _ => resetReads fuel next
  | _ => []

/-- The claims of the parameters of `declaration` whose fields its body `code` reads before a
reset block of them (`resetReads` at `fuel code`): each with the inductive type at the head of its
type in the declaration of the same name of the compiler's mono phase (`getMonoDecl?`, at the same
position, which `toImpure` keeps) and all the constructors of that type
(`Shaped.typeConstructors?`), in the order of the parameters. A parameter whose type has no such
head is left out, and so are all when the mono declaration has other parameters. -/
def resetClaims (declaration : Decl .impure) (code : Code .impure) :
    CoreM (List (FVarId × Name × List CtorInfo)) := do
  let some mono ← getMonoDecl? declaration.name | return []
  unless mono.params.size == declaration.params.size do return []
  let reads := resetReads (fuel code) code
  let mut claims : Array (FVarId × Name × List CtorInfo) := #[]
  for (parameter, monoParameter) in declaration.params.toList.zip mono.params.toList do
    unless reads.contains parameter.fvarId do continue
    let some typeName := monoParameter.type.getAppFn.constName? | continue
    let some constructors ← Shaped.typeConstructors? typeName | continue
    claims := claims.push (parameter.fvarId, typeName, constructors)
  return claims.toList

/-- The claims of the route for the definition `f` of the evaluation `compiled?` under
`Config.lp64` when the join route has none (`JoinShaped.candidate?`): when its body declares a join
point and its parameters are those of the callee route, the claims of the parameters whose fields
it reads before a reset block of them (`resetClaims`), if there is one and `candidate?` finds a
budget at them; `none` otherwise. The selection then takes the body to the join route, whose
readiness check fails at the reset block, and so to this route. -/
def resetCandidate? (recording : Recording) (compiled? : Option (Except Evaluation.Error Evaluation))
    (f : Name) : CoreM (Option (List (FVarId × Name × List CtorInfo))) := do
  let some (.ok evaluation) := compiled? | return none
  let some definition := evaluation.definitions.find? (·.declaration.name == f) | return none
  let .code code := definition.declaration.value | return none
  unless !CodeJoinFree.check code &&
      (calleeParameterRejection definition.declaration.params.toList).isNone do
    return none
  let claims ← resetClaims definition.declaration code
  if claims.isEmpty then return none
  return if (candidate? recording compiled? f claims).isSome then some claims else none

/-- Whether the budget search of `candidate?` for the body of `f` in its evaluation `compiled?`
takes calls of the members of its module (`members?`): the body calls other definitions of its
evaluation, which no header of the join route with call `let`s names, so that route
(`Verdict.joinShapedCallsRefines`) rejects the body and the decision takes the readiness check of
the join route without calls, whose rejection leads to this route. -/
def callsMembers (compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) : Bool :=
  match compiled? with
  | some (.ok evaluation) => (evaluation.definitions.findIdx? (·.declaration.name == f)).any
      fun index => (members? evaluation index).isSome
  | _ => false

/-- The premise of the claim of the route, as the report states it: that of the covered route for
a body that begins with object `cases` (`CoveredRoute.casesPremise`), and the shapes of the
claimed parameters. -/
def premise : String :=
  CoveredRoute.casesPremise ++ "; every argument of a parameter that an object `cases` of the \
    body is on, or whose fields the body reads before a reset block of it, is a constructor \
    object of its inductive type"

/-- The premise of the claim of the route at field claims (`Budget.fields`), as the report states
it: `premise`, and the field shapes of the parameters whose fields the body reads. -/
def fieldsPremise : String :=
  premise ++ "; every argument of a parameter out of whose fields the body reads the discriminant \
    of an object `cases` is an object whose fields there are constructor objects of the inductive \
    type of that `cases`"

/-- The premise of the claim of the route for a body that only `checkScalarJoinsWith` accepts
(`Budget.scalar`), as the report states it: `premise`, and that the world of the boundary relates
the scalar fields of the source heap to the placed memory at the entry (`ScalarHeapReady`). -/
def scalarPremise : String :=
  premise ++ "; the world of the boundary relates the scalar fields of the source heap to the \
    placed memory at the entry (`ScalarHeapReady`)"

/-- The statement and the proof of the covered claim with reset blocks of the input `input`, which
calls the other members `others` of its module, as terms: `CoveredJoinsEntryRefines` at the
inline-closure header `inline`, its function, cost `budget`, the layouts `layouts` and the field
layouts `fields?` (`fun _ => none` at `none`), in the module of the declarations of `input` and
`others`, by `Closing.Input.coveredJoinsMembersRefines` with the
readiness `ready`, the call table `table` (a `BodyModule` over `Closing.moduleFunctions` of the
others), the costs `costs`, per other member its generated callee `callees` with three equations
and one kernel evaluation of `checkCoveredBody` with the fuel and budget of `fuels` and `budgets`,
the kernel's evaluations of `Closing.Input.unboxedCheck`, `Closing.Input.nonvoidCheck` and
`checkCoveredJoins` at `fuel`, `budget` and the parameters `shaped` (`validate_rfl`), and the names
decided to be no modeled extern and distinct and the parameters to be distinct. When `scalar`
holds, `CoveredScalarJoinsEntryRefines` by `Closing.Input.coveredScalarJoinsMembersRefinesWith`
with the same arguments (its premises `Closing.Input.MembersReady`), at `resetCalls = true` and the
evaluation of `checkScalarJoinsWith`, with no field layouts. -/
def membersTerms (inline input ready layouts : Ident) (fields? : Option Ident)
    (others callees : Array Ident) (table costs shaped : Term) (fuels budgets : Array Nat)
    (fuel budget : Nat) (scalar : Bool) : MacroM (Term × Term) := do
  let declarations ← `(List.map Closing.Input.declaration [$input, $others,*])
  let fields ← match fields? with
    | some fields => `($fields)
    | none => `(fun _ => none)
  let head ← if scalar then `(CoveredScalarJoinsEntryRefines) else `(CoveredJoinsEntryRefines)
  let arguments : Array Term := #[← `(($input).headerProgram $inline),
    ← `(($input).headerRuntime $inline),
    ← `(
      CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection),
    ← `(Source.Model.prims.withPartialApply (GlobalInfo.ofDecls $declarations)),
    declarations, ← `(($input).declaration), ← `(($input).function), quote budget, layouts]
  -- `CoveredScalarJoinsEntryRefines` takes no field layouts; the field layouts are an argument of
  -- the same application, since the claim alone takes the default of its optional argument.
  let type := Syntax.mkApp head (if scalar then arguments else arguments.push fields)
  let list ← `([$others,*])
  let nodup := mkIdent `nodup
  let mut proofs : Array Term := #[]
  for i in [0:others.size] do
    let mut mem ← `(List.Mem.head _)
    for _ in [0:i] do mem ← `(List.Mem.tail _ $mem)
    proofs := proofs.push (← `(⟨$(callees[i]!) _ _, rfl, rfl,
      (Closing.moduleFunctions_of_mem $nodup $mem).trans rfl, $(quote fuels[i]!),
      $(quote budgets[i]!), Nat.le_of_ble_eq_true (by validate_rfl), by validate_rfl⟩))
  let calleesProof ← proofs.foldrM (fun proof rest => `(List.forall_mem_cons.mpr ⟨$proof, $rest⟩))
    (← `(List.forall_mem_nil _))
  let profile ← `(BodyProfile.header ($input).programCertificate []
      (($input).inlineHeader_build_eq $inline) (GlobalInfo.ofDecls $declarations))
  let value ← if scalar then
      `(by
        have $nodup : (List.map (·.declaration.name) $list).Nodup := by decide +kernel
        exact Closing.Input.coveredScalarJoinsMembersRefinesWith $input $inline (members := $list)
          ⟨$profile, $table, $costs, $calleesProof, $ready, (by validate_rfl), (by validate_rfl),
            (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩
          (resetCalls := true) (fuel := $(quote fuel)) (budget := $(quote budget))
          (shaped := $shaped) (layoutsOf := $layouts) (by validate_rfl))
    else
      `(by
        have $nodup : (List.map (·.declaration.name) $list).Nodup := by decide +kernel
        exact Closing.Input.coveredJoinsMembersRefines $input $inline (members := $list)
          $profile $table $costs $calleesProof $ready (by validate_rfl) (by validate_rfl)
          (fuel := $(quote fuel)) (budget := $(quote budget)) (shaped := $shaped)
          (layoutsOf := $layouts) (fieldLayoutsOf := $fields) (by validate_rfl)
          (by decide +kernel) (by decide +kernel) (by decide +kernel))
  return (type, value)

/-- The claim `refinesName` (with the docstring `doc`) of the route for `context.f` at a module of
several members (`context.members`, `f`'s definition first), with the other members' names and
bodies `bodies` and costs `costs` (`members?`): the inputs and line readinesses of the other
members (`Module.addMembers` with the inline-closure header), the call table with one target per
other member over `Closing.moduleFunctions`, and the claim of `membersTerms` at the constants
`inlineE`, `readyE`, `layoutsE` and `fieldsE?`, the parameters `shapedE`, the fuel `fuel`, the
budget `budget` and the scalar flag `scalar` of `Budget`, elaborated. The kernel's cost of the claim
and the readinesses of the members with the kernel's heartbeats of each. -/
def membersRefines (context : Module.Context) (bodies : List (Name × Code .impure))
    (costs : Name → Nat) (inlineE readyE layoutsE : Expr) (fieldsE? : Option Expr) (shapedE : Expr)
    (fuel budget : Nat) (scalar : Bool) (refinesName : Name) (doc : String) :
    TermElabM (KernelCost × Array (Name × Nat)) := do
  let hooks : Module.Hooks :=
    ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
  let (others, memberCosts) ← Module.addMembers hooks context true
  let inputName := context.f ++ `certified ++ `input
  let inputE := mkConst inputName
  let programE := mkApp2 (mkConst ``Closing.Input.headerProgram) inputE inlineE
  let othersE ← mkListLit (mkConst ``Closing.Input) (others.toList.map (·.input))
  let functionsE := mkApp (mkConst ``Closing.moduleFunctions) othersE
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) inputE]
  let tableE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
    (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
      ((← Module.memberTargets others functionsE namesNodupE) programE))
  let ident (name : Name) : Ident := mkIdent (`_root_ ++ name)
  let entries ← bodies.toArray.mapM fun (name, _) => `(($(quote name), $(quote (costs name))))
  let costsStx ← `(fun name => (List.lookup name [$entries,*]).getD 0)
  let (typeStx, valueStx) ← liftMacroM <| membersTerms (ident inlineE.constName!)
    (ident inputName) (ident readyE.constName!) (ident layoutsE.constName!)
    (fieldsE?.map (ident ·.constName!)) (others.map (ident ·.input.constName!))
    (others.map (ident <| ·.ready.constName! ++ `callee))
    (← Term.exprToSyntax tableE) costsStx (← Term.exprToSyntax shapedE)
    (bodies.toArray.map (CoveredRoute.fuel ·.2))
    (bodies.toArray.map (CoveredRoute.budget costs ·.2)) fuel budget scalar
  let (type, value) ← Term.withoutErrToSorry do
    let type ← Term.elabType typeStx
    let value ← Term.elabTermEnsuringType valueStx type
    Term.synthesizeSyntheticMVarsNoPostponing
    return (← instantiateMVars type, ← instantiateMVars value)
  if type.hasMVar || value.hasMVar || value.hasSorry then
    throwError "the claim of {context.f} has holes"
  return (← addTheorem refinesName type value doc, memberCosts)

/-- The covered route with reset blocks for `f`, whose definition in the evaluation `evaluation`
under `Config.lp64InlineClosure` (with the constants `recordE`, `evaluationE`, `validE` and
`checksE`) has the budget `budget` of `candidate?` at the claims `claims`: the input
`f.certified.input` (`callsInputOf` with the inline-closure header), `f.certified.inline_closure`
(`Verdict.addInlineClosure`), the program and the function of the input, the readiness
`f.certified.ready` (`Closing.Input.JoinLineCalleeReady`, from the kernel's evaluation of
`Closing.Input.joinLineCalleeCheck` on the input with the evaluation `evaluationBits`, whose
identifiers are computed from character lists, and its proof `evaluationBitsEq`), the layouts
`f.certified.layouts` (`layoutsOfE`), with fields shapes among the field claims of `budget`
(`Budget.fields`) the field layouts `f.certified.fieldLayouts` (`fieldLayoutsOfE`, else `fun _ =>
none`), and the claim `f.certified.refines`
(`Closing.Input.coveredJoinsEntryRefines`, with the kernel's evaluations of
`Closing.Input.unboxedCheck`, `Closing.Input.nonvoidCheck` and `checkCoveredJoins` and the decision
that no modeled extern takes the name of `f`; `Closing.Input.coveredScalarJoinsEntryRefinesWith`,
at `checkScalarJoinsWith … true`, when `budget` is `scalar`), or, when the other members of the
module of `f` are candidates of the covered route (`members?`), the claim of `membersRefines`.
When a step fails, the rejection `rejection` with its reason extended by `coveredJoins: ` and the
step's reason. -/
def certify (spent : IO.Ref (Nat × Array StepCost)) (f : Name) (evaluation : Evaluation)
    (budget : Budget) (claims : List (FVarId × Name × List CtorInfo))
    (recordE evaluationE validE checksE evaluationBits evaluationBitsEq : Expr)
    (kernelHeartbeats : Array (String × Nat)) (rejection : Rejection) : DecisionM Certified := do
  let push (cost : StepCost) : DecisionM Unit :=
    spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  let fail {α : Type} (reason : String) : DecisionM α :=
    throwThe Rejection
      { rejection with reason := s!"{rejection.reason}\n  coveredJoins: {reason}" }
  let attempt {α : Type} (step : String) (action : TermElabM α) : DecisionM α := do
    let result : TermElabM (Except String α) :=
      tryCatchRuntimeEx (Except.ok <$> action) fun error =>
        return .error (← error.toMessageData.toString)
    match ← result with
    | .ok value => pure value
    | .error reason => fail s!"{step}: {reason}"
  let ns := f ++ `certified
  let mut mark ← Mark.now
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f)
    | fail s!"{f} has no C definition in the evaluation"
  let some definition := evaluation.definitions[index]?
    | fail s!"{f} has no C definition in the evaluation"
  let .code code := definition.declaration.value | fail "the declaration is extern"
  let inputName := ns ++ `input
  let inputE := mkConst inputName
  let programName := ns ++ `program
  let functionName := ns ++ `function
  attempt "the input" do
    addDefinition inputName (mkConst ``Closing.Input)
      (← callsInputOf recordE evaluationE validE checksE index true)
      s!"The C definition of `{f}` in `{ns ++ `evaluation}`: the input of the covered route \
        with reset blocks."
    let program := mkApp (mkConst ``Closing.Input.program) inputE
    let function := mkApp (mkConst ``Closing.Input.function) inputE
    addDefinition programName (← inferType program) program
      s!"The CompCert program assembled from the C file of `{ns ++ `record}`, with the \
        checked composite environment of the header of `Config.lp64InlineClosure`."
    addDefinition functionName (← inferType function) function
      s!"The Clight function of the C definition of `{f}`."
  let inlineE ← Verdict.addInlineClosure f ns inputE
  push (← StepCost.since mark "input" [inputName, programName, functionName, inlineE.constName!])
  mark ← Mark.now
  let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let readyName := ns ++ `ready
  let readyKernel ← attempt "the line route with join points" do
    addTheorem readyName (mkApp (mkConst ``Closing.Input.JoinLineCalleeReady) inputE)
      (mkAppN (mkConst ``Closing.Input.of_joinLineCalleeCheck_of_evaluation_eq)
        #[inputE, evaluationBits, evaluationBitsEq, trueRefl])
      s!"The body of `{f}` is ready for the line route with join points \
        (`Closing.Input.JoinLineCalleeReady`): the entry facts of the callee route and a body of \
        `Closing.JoinLineReady`, from the kernel's reduction of \
        `Closing.Input.joinLineCalleeCheck` to `true` on the input with the evaluation's \
        identifiers computed from character lists."
  push (← StepCost.since mark "ready" [readyName] readyKernel)
  mark ← Mark.now
  let layoutsName := ns ++ `layouts
  let fieldsName := ns ++ `fieldLayouts
  let refinesName := ns ++ `refines
  -- The roots of the fields shapes of the field claims, whose field layouts the claim names.
  let roots := budget.fields.filterMap fun
    | (localId, .fields _) => some localId.name
    | _ => none
  let premise := if roots.isEmpty then premise else fieldsPremise
  let (refinesKernel, memberCosts) ← attempt "the covered claim" do
    addDefinition layoutsName
      (← mkArrow (mkConst ``FVarId)
        (mkApp (mkConst ``Option [.zero]) (mkApp (mkConst ``List [.zero])
          (mkConst ``ConstructorLayout))))
      (← layoutsOfE claims)
      s!"The layouts of the parameters {claims.map (·.1.name)} of `{f}` that an object `cases` \
        of its body is on, or whose fields it reads before a reset block of them: those of all \
        the constructors of their inductive types {claims.map (·.2.1)}; none for another local."
    let fieldsE ← fieldLayoutsOfE budget.fields
    unless roots.isEmpty do
      addDefinition fieldsName (← inferType fieldsE) fieldsE
        s!"The field layouts of the parameters {roots} of `{f}` out of whose fields its body reads \
          the discriminants of object `cases`: at each position read, the layouts of all the \
          constructors of the inductive type of those `cases`; none for another local."
    let fieldsE? := if roots.isEmpty then none else some (mkConst fieldsName)
    let fieldsText := if roots.isEmpty then "" else s!", the field layouts `{fieldsName}`"
    let parameters := definition.declaration.params.toList
    let shapedE ← mkListLit (mkConst ``FVarId)
      (parameters.map fun parameter => mkApp (mkConst ``FVarId.mk) (toExpr parameter.fvarId.name))
    if let some (others, _, bodies, costs) := members? evaluation index then
      let members := index :: others
      let context : Module.Context :=
        { f, evaluation, members, recordE, evaluationE, validE := validE, checksE := checksE,
          evaluationBits, evaluationBitsEq }
      let doc := if budget.scalar then
        s!"The Clight function `{functionName}` of the program of the C file of `{f}` checked \
          against the inline-closure header refines the impure LCNF body of `{f}`, which may read \
          scalar fields before its join points and reset blocks and which calls the other members \
          of its module, in the module of the declarations of its members, once the world of the \
          boundary relates the scalar fields of the source heap to the placed memory: \
          `CoveredScalarJoinsEntryRefines` at cost {budget.cost} and the layouts \
          `{layoutsName}` (claim level 1 under the premise `ScalarHeapReady` at the entry, from \
          `Closing.Input.coveredScalarJoinsMembersRefinesWith`, one kernel evaluation of \
          `checkScalarJoinsWith` at fuel {fuel code} and one of `checkCoveredBody` per other \
          member), with the premise {scalarPremise}."
      else
        s!"The Clight function `{functionName}` of the program of the C file of `{f}` checked \
          against the inline-closure header refines the impure LCNF body of `{f}`, whose object \
          `cases` may declare reset blocks and which calls the other members of its module, in \
          the module of the declarations of its members: `CoveredJoinsEntryRefines` at cost \
          {budget.cost} and the layouts `{layoutsName}`{fieldsText} (claim level 1, from \
          `Closing.Input.coveredJoinsMembersRefines`, one kernel evaluation of \
          `checkCoveredJoins` at fuel {fuel code} and one of `checkCoveredBody` per other \
          member), with the premise {premise}."
      return ← withOptions (maxRecDepth.set · recordingRecDepth) <|
        membersRefines context bodies costs inlineE (mkConst readyName) (mkConst layoutsName)
          fieldsE? shapedE (fuel code) budget.cost budget.scalar refinesName doc
    -- The same arguments in the same order for both theorems, with `resetCalls := true` for the
    -- scalar one and the field layouts for the other; `checked` is the kernel's evaluation of
    -- `checkCoveredJoins` or of `checkScalarJoinsWith … true`.
    let applied := if budget.scalar then
        mkAppN (mkConst ``Closing.Input.coveredScalarJoinsEntryRefinesWith)
          #[inputE, inlineE, mkConst readyName, trueRefl, trueRefl, mkConst ``Bool.true,
            mkNatLit (fuel code), mkNatLit budget.cost, shapedE, mkConst layoutsName, trueRefl]
      else
        mkAppN (mkConst ``Closing.Input.coveredJoinsEntryRefines)
          #[inputE, inlineE, mkConst readyName, trueRefl, trueRefl, mkNatLit (fuel code),
            mkNatLit budget.cost, shapedE, mkConst layoutsName, fieldsE?.getD fieldsE, trueRefl]
    let .forallE _ notExternType _ _ ← whnfR (← inferType applied)
      | throwError "the claim of {f} has no premise on its name"
    let value := mkApp applied (← mkDecideProof notExternType)
    let doc := if budget.scalar then
      s!"The Clight function `{functionName}` of the program of the C file of `{f}` checked \
        against the inline-closure header refines the impure LCNF body of `{f}`, which may read \
        scalar fields before its join points and reset blocks, in the module of its declaration, \
        once the world of the boundary relates the scalar fields of the source heap to the placed \
        memory: `CoveredScalarJoinsEntryRefines` at cost {budget.cost} and the layouts \
        `{layoutsName}` (claim level 1 under the premise `ScalarHeapReady` at the entry, from \
        `Closing.Input.coveredScalarJoinsEntryRefinesWith`, one kernel evaluation of \
        `checkScalarJoinsWith` at fuel {fuel code}), with the premise {scalarPremise}."
    else
      s!"The Clight function `{functionName}` of the program of the C file of `{f}` checked \
        against the inline-closure header refines the impure LCNF body of `{f}`, whose object \
        `cases` may declare reset blocks, in the module of its declaration: \
        `CoveredJoinsEntryRefines` at cost {budget.cost} and the layouts \
        `{layoutsName}`{fieldsText} (claim level 1, from `Closing.Input.coveredJoinsEntryRefines`, \
        one kernel evaluation of `checkCoveredJoins` at fuel {fuel code}), with the premise \
        {premise}."
    return (← addTheorem refinesName (← inferType value) value doc, #[])
  push (← StepCost.since mark "covered"
    ([layoutsName] ++ (if roots.isEmpty then [] else [fieldsName]) ++ [refinesName]) refinesKernel)
  mark ← Mark.now
  let theorems := #[readyName] ++ memberCosts.map (·.1) ++ #[refinesName]
  let found ← inPhase "A (audit)" (Axioms.offenders theorems Axioms.defaultAllowed)
  unless found.isEmpty do
    reject "A (audit)" s!"axioms outside {Axioms.defaultAllowed}: \
      {found.toList.map fun (name, axioms) => s!"{name}: {axioms.toList}"}"
  let axioms ← inPhase "A (audit)" do
    let mut all : Array Name := #[]
    for name in theorems do
      for axiomName in ← collectAxioms name do
        unless all.contains axiomName do all := all.push axiomName
    return all
  push (← StepCost.since mark "audit" [])
  return {
    fragment := "covered"
    refines := refinesName
    returns? := none
    totalReason? := some s!"the covered route states no total; {refinesName} has the premise \
      {if budget.scalar then scalarPremise else premise}"
    axioms
    kernelHeartbeats := kernelHeartbeats ++
      #[("ready", readyKernel.heartbeats)] ++
        memberCosts.map (fun (name, heartbeats) =>
          ((name.replacePrefix ns .anonymous).toString, heartbeats)) ++
        #[("refines", refinesKernel.heartbeats)]
    nodes := code.size, costs := (← spent.get).2 }

end CertiLean.Tactic.Certify.CoveredJoinsRoute
